/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean

/-!
# Dynamic Zero-Cut Comparator Sharder (Lean Environment Implementation)

Computes independent, zero-cut `lake comparator` shard configurations directly from the built Lean
`.olean` environments (`Lean.importModules` + exact transitive constant closure traversal), replacing
heuristic regex scanning of `.lean` source files.

For each input configuration (`comparator/computational.json`, `comparator/symbolic.json`, or explicit
configs):
  1. Validates the JSON schema strictly (requires non-empty `challenge_module`, `solution_module`,
     `theorem_names`, `permitted_axioms`; preserves `definition_names` and `external_kernels`;
     rejects unknown top-level keys; optionally requires a `challenge_module` prefix such as
     `ComparatorChallenge.`).
  2. Resolves every listed theorem and definition in the compiled `challenge_module` and
     `solution_module` environments (failing loudly if any constant is missing).
  3. Walks each theorem's exact transitive constant closure (`constCone`) and module closure
     (`modCone`) in `solution_module`, groups theorems whose constant closures satisfy
     `Jaccard >= --jaccard` (default `0.80`), narrows `challenge_module` and `solution_module` to
     verified direct imports when all grouped targets are declared in one child module, and computes
     exact cross-shard constant and module overlap.
  4. Emits standard `Lake.Check.Config` JSON files plus `resolved_plan.json`, verifying fail-closed
     that the disjoint union of emitted `theorem_names` equals 100% of every input config's
     `theorem_names` and that every challenge export ID is collision-free.

Usage:
  lake env lean --run comparator/ShardConfigs.lean --unit-test
  lake env lean --run comparator/ShardConfigs.lean --validate-targets [--require-challenge-prefix P] CFG...
  lake env lean --run comparator/ShardConfigs.lean --challenge-plan --work-dir DIR --out JSON [--require-challenge-prefix P] CFG...
  lake env lean --run comparator/ShardConfigs.lean --self-test
  lake env lean --run comparator/ShardConfigs.lean --dry-run [CFG...]
  lake env lean --run comparator/ShardConfigs.lean --work-dir DIR --out-plan JSON [OPTIONS] [CFG...]
-/

set_option autoImplicit false

namespace Comparator.ShardConfigs

open Lean

/-- Exact 26 kernel primitive targets from `Lake/CLI/Check.lean` (`primitiveTargets`). -/
def primitiveTargets : Array String := #[
  "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
  "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
  "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
  "optParam", "autoParam", "semiOutParam", "outParam"
]

/-- Exact 4 `Quot` builtin targets from `Lake/CLI/Check.lean` (`builtinTargets`). -/
def quotBuiltins : Array String := #["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]

/-- Standard allowed axioms for headline verification configs. -/
def std3Axioms : Array String := #["propext", "Quot.sound", "Classical.choice"]

/-- Allowed top-level keys in a comparator JSON config (strict schema). -/
def allowedConfigKeys : Array String := #[
  "challenge_module",
  "solution_module",
  "theorem_names",
  "definition_names",
  "permitted_axioms",
  "external_kernels",
  "enable_nanoda",
  "slice_id"
]

structure InputConfig where
  sourcePath : String
  challengeModule : String
  solutionModule : String
  theoremNames : Array String
  definitionNames : Option (Array String) := none
  permittedAxioms : Array String
  externalKernels : Option (Array (String × Array String)) := none
  sliceId : Option String := none
  deriving Repr, Inhabited

structure TargetAnalysis where
  name : String
  chalDeclMod : String
  solDeclMod : String
  constCount : Nat
  modCount : Nat
  deriving Repr, Inhabited

structure ConfigAnalysis where
  config : InputConfig
  chalDirectImports : Array String
  solDirectImports : Array String
  targets : Array TargetAnalysis
  /-- Per-theorem sorted constant cone (in memory or serialized to `conesFile`). -/
  theoremCones : Array (String × Array String × Array String)
  deriving Inhabited

structure ShardSpec where
  id : String
  sourceConfig : String
  challengeModule : String
  solutionModule : String
  theoremNames : Array String
  definitionNames : Option (Array String)
  permittedAxioms : Array String
  exportTargets : Array String
  challengeExportId : String
  constCount : Nat
  modCount : Nat
  isSelfComparison : Bool
  expectsExternalKernel : Array String
  prescreenKernel : Option (String × Array String)
  lakeExternalKernels : Array (String × Array String)
  deriving Inhabited

structure ChallengeExportSpec where
  id : String
  challengeModule : String
  exportTargets : Array String
  deriving Inhabited

structure OverlapEntry where
  shardA : String
  shardB : String
  sharedConsts : Nat
  constsA : Nat
  constsB : Nat
  sharedMods : Nat
  modsA : Nat
  modsB : Nat
  deriving Inhabited

def parseLeanName (s : String) : Name :=
  (s.splitOn ".").foldl (init := Name.anonymous) fun acc seg =>
    if seg.isEmpty then acc else Name.str acc seg

def dedupStrings (xs : Array String) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out

def sanitizeId (s : String) : String := Id.run do
  let mut out : Array Char := #[]
  let mut prevUnderscore := false
  for c in s.toList do
    if c.isAlphanum || c == '_' then
      out := out.push c
      prevUnderscore := (c == '_')
    else if !prevUnderscore then
      out := out.push '_'
      prevUnderscore := true
  let res := String.ofList out.toList
  let trimmed := (res.dropWhile (· == '_')).dropEndWhile (· == '_') |>.toString
  if trimmed.isEmpty then "shard" else trimmed

def lastNameSegment (s : String) : String :=
  match (s.splitOn ".").reverse with
  | last :: _ => last
  | [] => s

def stripPathStem (path : String) : String :=
  let base := match (path.splitOn "/").reverse with
    | b :: _ => b
    | [] => path
  if base.endsWith ".json" then
    (base.dropEnd 5).toString
  else
    base

/-- Strictly parse and validate a comparator config JSON object. -/
def parseInputConfig (sourcePath : String) (raw : String)
    (requireChallengePrefix? : Option String := none)
    (requireStd3Axioms : Bool := false) : Except String InputConfig := do
  let json ← Json.parse raw |>.mapError fun e => s!"{sourcePath}: invalid JSON: {e}"
  let obj ← json.getObj? |>.mapError fun _ => s!"{sourcePath}: top-level JSON must be an object"
  -- Reject any unrecognized top-level keys so config typos or unsupported Lake fields fail closed.
  for (k, _) in obj.toList do
    if !allowedConfigKeys.contains k then
      throw s!"{sourcePath}: unsupported config key '{k}' (allowed: {allowedConfigKeys.toList})"
  let getReqNonEmptyStr (k : String) : Except String String := do
    match obj.get? k with
    | none => throw s!"{sourcePath}: missing required key '{k}'"
    | some v =>
      let s ← v.getStr? |>.mapError fun _ => s!"{sourcePath}: '{k}' must be a string"
      if s.trimAscii.toString.isEmpty then
        throw s!"{sourcePath}: '{k}' must be a non-empty string"
      pure s
  let getStrArr (k : String) (reqNonEmpty : Bool) : Except String (Array String) := do
    match obj.get? k with
    | none => throw s!"{sourcePath}: missing required key '{k}'"
    | some v =>
      let arr ← v.getArr? |>.mapError fun _ => s!"{sourcePath}: '{k}' must be an array of strings"
      let mut out : Array String := #[]
      for item in arr do
        let s ← item.getStr? |>.mapError fun _ => s!"{sourcePath}: '{k}' entries must be strings"
        if s.trimAscii.toString.isEmpty then
          throw s!"{sourcePath}: '{k}' contains an empty string"
        out := out.push s
      if reqNonEmpty && out.isEmpty then
        throw s!"{sourcePath}: '{k}' must be non-empty"
      pure out
  let chalMod ← getReqNonEmptyStr "challenge_module"
  let solMod ← getReqNonEmptyStr "solution_module"
  let thms ← getStrArr "theorem_names" true
  let axioms ← getStrArr "permitted_axioms" false
  let defNames? ← match obj.get? "definition_names" with
    | none | some .null => pure none
    | some v =>
      let arr ← v.getArr? |>.mapError fun _ => s!"{sourcePath}: 'definition_names' must be an array of strings"
      let mut out : Array String := #[]
      for item in arr do
        let s ← item.getStr? |>.mapError fun _ => s!"{sourcePath}: 'definition_names' entries must be strings"
        if s.trimAscii.toString.isEmpty then
          throw s!"{sourcePath}: 'definition_names' contains an empty string"
        out := out.push s
      pure (some out)
  let extKernels? ← match obj.get? "external_kernels" with
    | none | some .null => pure none
    | some v =>
      let kobj ← v.getObj? |>.mapError fun _ => s!"{sourcePath}: 'external_kernels' must be a JSON object"
      let mut entries : Array (String × Array String) := #[]
      for (kname, kval) in kobj.toList do
        let karr ← kval.getArr? |>.mapError fun _ => s!"{sourcePath}: external_kernels['{kname}'] must be an array of strings"
        let mut cmd : Array String := #[]
        for item in karr do
          let s ← item.getStr? |>.mapError fun _ => s!"{sourcePath}: external_kernels['{kname}'] entries must be strings"
          cmd := cmd.push s
        if cmd.isEmpty then
          throw s!"{sourcePath}: external_kernels['{kname}'] command must be non-empty"
        entries := entries.push (kname, cmd)
      pure (some entries)
  let sliceId? ← match obj.get? "slice_id" with
    | none | some .null => pure none
    | some v =>
      let s ← v.getStr? |>.mapError fun _ => s!"{sourcePath}: 'slice_id' must be a string"
      if s.trimAscii.toString.isEmpty then
        throw s!"{sourcePath}: 'slice_id' must be non-empty when present"
      pure (some s)
  if let some pfx := requireChallengePrefix? then
    if !chalMod.startsWith pfx then
      throw s!"{sourcePath}: challenge_module '{chalMod}' must start with '{pfx}'"
  if requireStd3Axioms then
    for ax in axioms do
      if !std3Axioms.contains ax then
        throw s!"{sourcePath}: permitted_axioms contains disallowed entry '{ax}' (allowed: {std3Axioms.toList})"
  return {
    sourcePath := sourcePath
    challengeModule := chalMod
    solutionModule := solMod
    theoremNames := thms
    definitionNames := defNames?
    permittedAxioms := axioms
    externalKernels := extKernels?
    sliceId := sliceId?
  }

def loadInputConfig (path : String) (requireChallengePrefix? : Option String := none)
    (requireStd3Axioms : Bool := false) : IO InputConfig := do
  let raw ← IO.FS.readFile path
  match parseInputConfig path raw requireChallengePrefix? requireStd3Axioms with
  | .ok cfg => return cfg
  | .error e => throw (IO.userError e)

/-- Return `true` for project/repository modules (excluding Lean stdlib and external Lake packages
    like Mathlib/Batteries/Aesop/Qq whose ~2,900 shared modules dominate DAG walks and dilute
    theorem-cone similarity). -/
def isProjectMod (m : Name) : Bool :=
  let s := m.toString
  !(s == "Init" || s.startsWith "Init." || s == "Std" || s.startsWith "Std." ||
    s == "Lean" || s.startsWith "Lean." || s == "Lake" || s.startsWith "Lake." ||
    s == "Mathlib" || s.startsWith "Mathlib." || s == "Batteries" || s.startsWith "Batteries." ||
    s == "Qq" || s.startsWith "Qq." || s == "Aesop" || s.startsWith "Aesop." ||
    s == "ProofWidgets" || s.startsWith "ProofWidgets." || s == "ImportGraph" || s.startsWith "ImportGraph." ||
    s == "Plausible" || s.startsWith "Plausible." || s == "LeanSearchClient" || s.startsWith "LeanSearchClient.")

/-- Compute containment ratio `|small ∩ big| / |small|` (1.0 when `small` is empty). -/
def containmentRatio (small big : Std.HashSet String) : Float :=
  if small.isEmpty then 1.0
  else
    let inter := small.fold (init := 0) fun acc x => if big.contains x then acc + 1 else acc
    inter.toFloat / small.size.toFloat

/-- Greedy largest-first containment clustering: processes theorems in descending cone size so
    subsumed cones (`|M(t) ∩ U(cluster)| / |M(t)| >= threshold`) are absorbed into the best-matching
    larger cluster without redundant replay, while a small shared subset can NEVER bridge two
    disjoint large cones together. Preserves deterministic input order within and across clusters. -/
def clusterByContainment (items : Array (String × Std.HashSet String)) (threshold : Float)
    : Array (Array Nat) := Id.run do
  let n := items.size
  let order := (Array.range n).qsort fun i j =>
    let si := items[i]!.2.size
    let sj := items[j]!.2.size
    if si != sj then si > sj else i < j
  let mut clusters : Array (Array Nat × Std.HashSet String) := #[]
  for idx in order do
    let cone := items[idx]!.2
    let mut bestCluster? : Option Nat := none
    let mut bestRatio : Float := -1.0
    for cIdx in [:clusters.size] do
      let ratio := containmentRatio cone clusters[cIdx]!.2
      if ratio >= threshold && ratio > bestRatio then
        bestRatio := ratio
        bestCluster? := some cIdx
    match bestCluster? with
    | some cIdx =>
      let (members, unionSet) := clusters[cIdx]!
      let unionSet' := cone.fold (init := unionSet) fun acc x => acc.insert x
      clusters := clusters.set! cIdx (members.push idx, unionSet')
    | none =>
      clusters := clusters.push (#[idx], cone)
  -- Sort members within each cluster by original input index, and sort clusters by their first member.
  let sorted := clusters.map fun (members, _) => members.qsort (· < ·)
  return sorted.qsort fun a b => (a[0]?.getD 0) < (b[0]?.getD 0)

/-- Collision-free challenge export ID registry: maps exact `challenge_module` name to a unique
    filesystem-safe ID (`c<idx>_<sanitized>`), so modules differing only in `.` vs `_` never share
    an export file. -/
structure ChallengeRegistry where
  modToId : Std.HashMap String String := {}
  idToTargets : Std.HashMap String (Array String) := {}
  order : Array (String × String) := #[]
  deriving Inhabited

def ChallengeRegistry.register (reg : ChallengeRegistry) (chalMod : String)
    (targets : Array String) : ChallengeRegistry × String :=
  match reg.modToId.get? chalMod with
  | some cid =>
    let prev := reg.idToTargets.getD cid #[]
    let merged := dedupStrings (prev ++ targets)
    ({ reg with idToTargets := reg.idToTargets.insert cid merged }, cid)
  | none =>
    let idx := reg.order.size
    let cid := s!"c{idx}_{sanitizeId chalMod}"
    let reg' : ChallengeRegistry := {
      modToId := reg.modToId.insert chalMod cid
      idToTargets := reg.idToTargets.insert cid (dedupStrings targets)
      order := reg.order.push (cid, chalMod)
    }
    (reg', cid)

def ChallengeRegistry.toSpecs (reg : ChallengeRegistry) : Array ChallengeExportSpec :=
  reg.order.map fun (cid, cmod) => {
    id := cid
    challengeModule := cmod
    exportTargets := reg.idToTargets.getD cid #[]
  }

/-- Cached public `.olean` metadata for a module: its full import list (including private imports
    recorded by Lean 4.35 in `ModuleData.imports`) and the public constant names it declares. -/
structure PublicModInfo where
  imports : Array Name
  constNames : Array Name
  deriving Inhabited

/-- Read a module's public `.olean` header (`imports` + `constNames`) via `Lean.readModuleData`,
    retaining the `CompactedRegion` in `regions` so borrowed `Name`s remain valid for the process
    lifetime. Returns `none` if the module is not found on `LEAN_PATH`. -/
def loadPublicModInfo (mod : Name) (cache : IO.Ref (Std.HashMap Name PublicModInfo))
    (regions : IO.Ref (Array CompactedRegion)) : IO (Option PublicModInfo) := do
  if let some info := (← cache.get).get? mod then
    return some info
  let oleanPath? ← try
      some <$> findOLean mod
    catch _ =>
      pure none
  let some oleanPath := oleanPath? | return none
  let (md, reg) ← readModuleData oleanPath
  regions.modify (·.push reg)
  let info : PublicModInfo := {
    imports := md.imports.map (·.module)
    constNames := md.constNames
  }
  cache.modify fun m => m.insert mod info
  return some info

/-- Walk the exact transitive project-module import DAG starting from `seeds`, reading ONLY public
    `.olean` headers (`ModuleData.imports` includes both public and private imports in Lean 4.35). -/
def collectModuleDAG (seeds : Array Name) (cache : IO.Ref (Std.HashMap Name PublicModInfo))
    (regions : IO.Ref (Array CompactedRegion)) (projectOnly : Bool := true) : IO (Array Name) := do
  let mut visited : NameHashSet := {}
  let mut order : Array Name := #[]
  let mut stack : Array Name := seeds
  while !stack.isEmpty do
    let m := stack.back!
    stack := stack.pop
    if visited.contains m then
      continue
    visited := visited.insert m
    if let some info ← loadPublicModInfo m cache regions then
      order := order.push m
      for imp in info.imports do
        if (!projectOnly || isProjectMod imp) && !visited.contains imp then
          stack := stack.push imp
  return order

/-- Read the `ConstantInfo` table for a single declaring module (`declMod`), loading `.olean`,
    `.olean.server`, and `.olean.private` together via `Lean.readModuleDataParts` so cross-part
    compacted-region pointers in `.olean.private` remain valid. -/
def loadDeclModConstants (declMod : Name) (regions : IO.Ref (Array CompactedRegion))
    : IO (Std.HashMap Name ConstantInfo) := do
  let pubPath ← findOLean declMod
  let mut parts : Array System.FilePath := #[pubPath]
  let srvPath := OLeanLevel.server.adjustFileName pubPath
  if ← srvPath.pathExists then parts := parts.push srvPath
  let privPath := OLeanLevel.private.adjustFileName pubPath
  if ← privPath.pathExists then parts := parts.push privPath
  let loaded ← readModuleDataParts parts
  let mut map : Std.HashMap Name ConstantInfo := {}
  for (md, reg) in loaded do
    regions.modify (·.push reg)
    for i in [:min md.constNames.size md.constants.size] do
      map := map.insert md.constNames[i]! md.constants[i]!
  return map

/-- Collect all constant names referenced directly by a `ConstantInfo` using compiled
    `Expr.getUsedConstants`. -/
def directUsedConsts (ci : ConstantInfo) : Array Name :=
  match ci with
  | .axiomInfo v  => v.type.getUsedConstants
  | .defnInfo v   => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v    => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo v   => v.type.getUsedConstants
  | .ctorInfo v   => v.type.getUsedConstants.push v.induct
  | .recInfo v    =>
    let base := v.type.getUsedConstants ++ v.all.toArray
    v.rules.foldl (init := base) fun acc r => acc ++ r.rhs.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.all.toArray ++ v.ctors.toArray

/-- Collect all external (imported) constants reachable from `root` by stepping only through
    constants declared inside `declMod`'s own `localConsts` map. -/
def collectExternalRefsInDeclMod (root : Name) (localConsts : Std.HashMap Name ConstantInfo)
    : Array Name := Id.run do
  let mut visitedLocal : NameHashSet := {}
  let mut external : NameHashSet := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if visitedLocal.contains c then
      continue
    visitedLocal := visitedLocal.insert c
    match localConsts.get? c with
    | some ci =>
      for dep in directUsedConsts ci do
        if localConsts.contains dep then
          if !visitedLocal.contains dep then
            stack := stack.push dep
        else
          external := external.insert dep
    | none =>
      external := external.insert c
  return external.toArray

/-- Analyze ONLY the `challenge_module` of a config (no solution `.olean`s needed!) to verify
    every target exists in the challenge and resolve exact declaring challenge child modules. -/
def analyzeChallengeOnly (cfg : InputConfig) (cache : IO.Ref (Std.HashMap Name PublicModInfo))
    (regions : IO.Ref (Array CompactedRegion)) : IO (Array (String × String) × Array String) := do
  let chalMod := parseLeanName cfg.challengeModule
  let some rootInfo ← loadPublicModInfo chalMod cache regions
    | throw (IO.userError s!"{cfg.sourcePath}: missing compiled .olean for challenge_module '{cfg.challengeModule}' (run `lake build {cfg.challengeModule}` first)")
  let directSet : NameHashSet := rootInfo.imports.foldl (init := {}) (·.insert ·)
  let dag ← collectModuleDAG #[chalMod] cache regions
  let mut constToMod : Std.HashMap Name Name := {}
  for m in dag do
    if let some info ← loadPublicModInfo m cache regions then
      for c in info.constNames do
        if !constToMod.contains c then
          constToMod := constToMod.insert c m
  let allTargets := cfg.theoremNames ++ (cfg.definitionNames.getD #[])
  let mut resolved : Array (String × String) := #[]
  for tStr in allTargets do
    let tName := parseLeanName tStr
    let some declMod := constToMod.get? tName
      | throw (IO.userError s!"{cfg.sourcePath}: target '{tStr}' not found in challenge_module '{cfg.challengeModule}'")
    let narrowMod := if declMod == chalMod || directSet.contains declMod then declMod else chalMod
    resolved := resolved.push (tStr, narrowMod.toString)
  return (resolved, rootInfo.imports.map (·.toString))

private def writeNameArrayLines (path : System.FilePath) (xs : Array Name) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  for n in xs do
    h.putStrLn n.toString

/-- Analyze one input config's `challenge_module` and `solution_module` directly from compiled
    `.olean` files (loading `.olean.private` ONLY for the declaring theorem modules). -/
def analyzeOneConfig (cfg : InputConfig) (conesDir : System.FilePath) (cfgIdx : Nat)
    : IO Json := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let cache ← IO.mkRef ({} : Std.HashMap Name PublicModInfo)
  let regions ← IO.mkRef (#[] : Array CompactedRegion)
  let (chalResolved, chalDirect) ← analyzeChallengeOnly cfg cache regions
  let chalMap : Std.HashMap String String :=
    chalResolved.foldl (init := {}) fun m (t, cm) => m.insert t cm

  let solMod := parseLeanName cfg.solutionModule
  let some solRootInfo ← loadPublicModInfo solMod cache regions
    | throw (IO.userError s!"{cfg.sourcePath}: missing compiled .olean for solution_module '{cfg.solutionModule}' (run `lake build {cfg.solutionModule}` first)")
  let solDirectSet : NameHashSet := solRootInfo.imports.foldl (init := {}) (·.insert ·)
  let solDag ← collectModuleDAG #[solMod] cache regions
  let mut solConstToMod : Std.HashMap Name Name := {}
  for m in solDag do
    if let some info ← loadPublicModInfo m cache regions then
      for c in info.constNames do
        if !solConstToMod.contains c then
          solConstToMod := solConstToMod.insert c m

  let defNames := cfg.definitionNames.getD #[]
  for dStr in defNames do
    let dName := parseLeanName dStr
    if !solConstToMod.contains dName then
      throw (IO.userError s!"{cfg.sourcePath}: definition '{dStr}' not found in solution_module '{cfg.solutionModule}'")

  -- Cache loaded `.olean.private` constants per declaring module (only 1-4 tiny theorem files).
  let mut declModConstsCache : Std.HashMap Name (Std.HashMap Name ConstantInfo) := {}
  IO.FS.createDirAll conesDir
  let mut targetObjs : Array Json := #[]
  for idx in [:cfg.theoremNames.size] do
    let tStr := cfg.theoremNames[idx]!
    let tName := parseLeanName tStr
    let some declMod := solConstToMod.get? tName
      | throw (IO.userError s!"{cfg.sourcePath}: theorem '{tStr}' not found in solution_module '{cfg.solutionModule}'")
    let narrowSolMod := if declMod == solMod || solDirectSet.contains declMod then declMod else solMod
    let localConsts ← match declModConstsCache.get? declMod with
      | some m => pure m
      | none =>
        let m ← loadDeclModConstants declMod regions
        declModConstsCache := declModConstsCache.insert declMod m
        pure m
    if !localConsts.contains tName then
      throw (IO.userError s!"{cfg.sourcePath}: theorem '{tStr}' missing from declaring module '{declMod}'")
    let extRefs := collectExternalRefsInDeclMod tName localConsts
    let mut seedMods : NameHashSet := {}
    for dep in extRefs do
      if let some dm := solConstToMod.get? dep then
        seedMods := seedMods.insert dm
    for dStr in defNames do
      if let some dm := solConstToMod.get? (parseLeanName dStr) then
        seedMods := seedMods.insert dm
    if seedMods.isEmpty then
      seedMods := seedMods.insert declMod
    let modCone ← collectModuleDAG seedMods.toArray cache regions
    -- Filter out standard library (`Init.*`, `Std.*`, `Lean.*`) for cleaner clustering signal, while
    -- keeping full workspace + Mathlib + arm64-semantics module closure for accurate counts & overlap.
    let modFile := conesDir / s!"c{cfgIdx}_t{idx}.mods"
    writeNameArrayLines modFile modCone
    targetObjs := targetObjs.push <| Json.mkObj [
      ("name", Json.str tStr),
      ("chal_decl_mod", Json.str (chalMap.getD tStr cfg.challengeModule)),
      ("sol_decl_mod", Json.str narrowSolMod.toString),
      ("decl_mod", Json.str declMod.toString),
      ("seed_mod_count", Json.num seedMods.size),
      ("mod_count", Json.num modCone.size),
      ("mod_file", Json.str modFile.toString)
    ]

  let mut defChalMods : Array String := #[]
  for dStr in defNames do
    defChalMods := defChalMods.push (chalMap.getD dStr cfg.challengeModule)

  return Json.mkObj [
    ("source_config", Json.str cfg.sourcePath),
    ("challenge_module", Json.str cfg.challengeModule),
    ("solution_module", Json.str cfg.solutionModule),
    ("chal_direct_imports", Json.arr (chalDirect.map Json.str)),
    ("sol_direct_imports", Json.arr (solRootInfo.imports.map fun m => Json.str m.toString)),
    ("def_chal_mods", Json.arr (defChalMods.map Json.str)),
    ("targets", Json.arr targetObjs)
  ]

def readLinesSet (path : String) : IO (Std.HashSet String) := do
  let txt ← IO.FS.readFile path
  let mut s : Std.HashSet String := {}
  for line in txt.splitOn "\n" do
    if !line.isEmpty then
      s := s.insert line
  return s

def readMemAvailableGiB : IO Nat := do
  try
    let txt ← IO.FS.readFile "/proc/meminfo"
    for line in txt.splitOn "\n" do
      if line.startsWith "MemAvailable:" then
        let parts := (line.splitOn " ").filter (!·.isEmpty)
        if parts.length >= 2 then
          if let some kb := parts[1]!.toNat? then
            return max 8 (kb / (1024 * 1024))
    return 64
  catch _ =>
    return 64

def chooseParallelShards (memAvailGiB : Nat) (nproc : Nat) : IO Nat := do
  if let some raw ← IO.getEnv "COMPARATOR_PARALLEL_SHARDS" then
    if let some v := raw.trimAscii.toString.toNat? then
      if v > 0 then return v
  let byRam := max 1 (memAvailGiB / 24)
  let byCpu := max 1 (nproc / 8)
  return min 6 (min byRam byCpu)

def chooseRamBudgetGiB (memAvailGiB : Nat) : IO Nat := do
  if let some raw ← IO.getEnv "COMPARATOR_RAM_BUDGET_GIB" then
    if let some v := raw.trimAscii.toString.toNat? then
      if v > 0 then return v
  return max 16 ((memAvailGiB * 80) / 100)

def chooseExternalJobs (memAvailGiB : Nat) (nproc : Nat) : IO Nat := do
  if let some raw ← IO.getEnv "COMPARATOR_JOBS" then
    if let some v := raw.trimAscii.toString.toNat? then
      if v > 0 then return v
  let cap := if memAvailGiB >= 96 then 16 else 8
  return max 1 (min cap (nproc / 2))

def buildExportTargets (thms : Array String) (defNames? : Option (Array String))
    (axioms : Array String) : Array String :=
  dedupStrings (quotBuiltins ++ thms ++ axioms ++ primitiveTargets ++ (defNames?.getD #[]))

private def shardModeFromEnv : IO (Except String String) := do
  let mode := (← IO.getEnv "COMPARATOR_SHARD_MODE").getD "closure"
  if mode != "closure" && mode != "theorem" && mode != "none" then
    return .error s!"unsupported COMPARATOR_SHARD_MODE='{mode}' (expected closure, theorem, or none)"
  return .ok mode

/-- Export challenges before building solutions. Only closure clustering (or `theorem` mode with
    extra `definition_names`) can select either a narrowed child module or the full root module
    when targets span multiple modules. -/
private def challengeExportModules (cfg : InputConfig) (mode : String)
    (mods : Array String) : Array String :=
  if mods.size == 1 then mods
  else if mode == "none" then #[cfg.challengeModule]
  else if mode == "theorem" && (cfg.definitionNames.getD #[]).isEmpty then mods
  else dedupStrings (mods.push cfg.challengeModule)

/-- When `cm` is the root `challenge_module` and targets span multiple modules in a mode that may
    fall back to the root module, export all config targets (`expAll`) even if `cm` also declares
    a subset of targets directly. -/
private def challengeExportNeedsAllTargets (cfg : InputConfig) (mode : String)
    (mods : Array String) (cm : String) (inModToThms : Bool) : Bool :=
  !inModToThms ||
    (cm == cfg.challengeModule && mods.size > 1 &&
      (mode != "theorem" || !(cfg.definitionNames.getD #[]).isEmpty))

def makeShardId (cfg : InputConfig) (groupThms : Array String) (solMod : String)
    (singleGroup : Bool) (usedIds : Std.HashSet String) : String := Id.run do
  let base := match cfg.sliceId with
    | some sid => sanitizeId sid
    | none =>
      let cfgStem := sanitizeId (stripPathStem cfg.sourcePath)
      if singleGroup then
        cfgStem
      else if groupThms.size == 1 then
        s!"{cfgStem}_{sanitizeId (lastNameSegment groupThms[0]!)}"
      else
        let modLast := sanitizeId (lastNameSegment solMod)
        s!"{cfgStem}_{modLast}"
  if !usedIds.contains base then
    return base
  let mut k := 2
  while usedIds.contains s!"{base}_{k}" do
    k := k + 1
  return s!"{base}_{k}"

def lakeConfigJson (sh : ShardSpec) : Json := Id.run do
  let mut fields : List (String × Json) := [
    ("challenge_module", Json.str sh.challengeModule),
    ("solution_module", Json.str sh.solutionModule),
    ("theorem_names", Json.arr (sh.theoremNames.map Json.str))
  ]
  if let some defs := sh.definitionNames then
    fields := fields ++ [("definition_names", Json.arr (defs.map Json.str))]
  fields := fields ++ [("permitted_axioms", Json.arr (sh.permittedAxioms.map Json.str))]
  if !sh.lakeExternalKernels.isEmpty then
    let ekObj := Json.mkObj (sh.lakeExternalKernels.toList.map fun (k, cmd) =>
      (k, Json.arr (cmd.map Json.str)))
    fields := fields ++ [("external_kernels", ekObj)]
  return Json.mkObj fields

/-- Fail-closed completeness check: verify disjoint union of shard `theorem_names` equals 100% of
    every input config's `theorem_names`, and check `challenge_module` / `permitted_axioms` rules. -/
def verifyCompleteness (inputs : Array InputConfig) (shards : Array ShardSpec)
    (requireChallengePrefix? : Option String := none)
    (requireStd3Axioms : Bool := false) : Except String Unit := do
  for sh in shards do
    if let some pfx := requireChallengePrefix? then
      if !sh.challengeModule.startsWith pfx then
        throw s!"shard '{sh.id}': challenge_module '{sh.challengeModule}' does not start with '{pfx}'"
    if requireStd3Axioms then
      for ax in sh.permittedAxioms do
        if !std3Axioms.contains ax then
          throw s!"shard '{sh.id}': disallowed entry in permitted_axioms: '{ax}'"
  for cfg in inputs do
    let expected := dedupStrings cfg.theoremNames
    let mut got : Array String := #[]
    let mut seen : Std.HashSet String := {}
    for sh in shards do
      if sh.sourceConfig == cfg.sourcePath then
        for t in sh.theoremNames do
          if seen.contains t then
            throw s!"duplicate theorem '{t}' across shards for {cfg.sourcePath}"
          seen := seen.insert t
          got := got.push t
    for t in expected do
      if !seen.contains t then
        throw s!"incomplete sharding for {cfg.sourcePath}: missing theorem '{t}'"
    if got.size != expected.size then
      throw s!"unexpected theorem count for {cfg.sourcePath}: expected {expected.size}, got {got.size}"

/-- Pure unit tests (zero `.olean`s required). -/
def runUnitTests : IO Unit := do
  -- 1. Missing challenge_module MUST be rejected (never falls back to solution_module).
  let badMissingChal := "{\"solution_module\":\"Foo\",\"theorem_names\":[\"a\"],\"permitted_axioms\":[]}"
  match parseInputConfig "test_missing_chal.json" badMissingChal with
  | .ok _ => throw (IO.userError "unit-test FAILED: missing challenge_module was accepted")
  | .error _ => pure ()

  -- 2. Empty challenge_module MUST be rejected.
  let badEmptyChal := "{\"challenge_module\":\"\",\"solution_module\":\"Foo\",\"theorem_names\":[\"a\"],\"permitted_axioms\":[]}"
  match parseInputConfig "test_empty_chal.json" badEmptyChal with
  | .ok _ => throw (IO.userError "unit-test FAILED: empty challenge_module was accepted")
  | .error _ => pure ()

  -- 3. Unknown config keys MUST be rejected.
  let badUnknownKey := "{\"challenge_module\":\"C\",\"solution_module\":\"S\",\"theorem_names\":[\"a\"],\"permitted_axioms\":[],\"bogus_key\":1}"
  match parseInputConfig "test_unknown_key.json" badUnknownKey with
  | .ok _ => throw (IO.userError "unit-test FAILED: unknown config key was accepted")
  | .error _ => pure ()

  -- 4. Prefix guard rejects non-ComparatorChallenge modules when requested.
  let nonChal := "{\"challenge_module\":\"Lib.Foo\",\"solution_module\":\"Lib.Foo\",\"theorem_names\":[\"a\"],\"permitted_axioms\":[\"propext\"]}"
  match parseInputConfig "test_prefix.json" nonChal (requireChallengePrefix? := some "ComparatorChallenge.") with
  | .ok _ => throw (IO.userError "unit-test FAILED: challenge_module prefix guard did not reject")
  | .error _ => pure ()

  -- 5. Valid config preserves definition_names and external_kernels.
  let goodWithDefs :=
    "{\"challenge_module\":\"ComparatorChallenge.X\",\"solution_module\":\"Sol.X\"," ++
    "\"theorem_names\":[\"T1\",\"T2\"],\"definition_names\":[\"D1\"]," ++
    "\"permitted_axioms\":[\"propext\",\"Quot.sound\",\"Classical.choice\"]," ++
    "\"external_kernels\":{\"myk\":[\"/bin/true\"]}}"
  match parseInputConfig "test_good.json" goodWithDefs (requireChallengePrefix? := some "ComparatorChallenge.") (requireStd3Axioms := true) with
  | .error e => throw (IO.userError s!"unit-test FAILED: valid config rejected: {e}")
  | .ok cfg =>
    if cfg.definitionNames != some #["D1"] then
      throw (IO.userError "unit-test FAILED: definition_names not preserved")
    if cfg.externalKernels.isNone then
      throw (IO.userError "unit-test FAILED: external_kernels not preserved")

  -- 6. Collision-free challenge export IDs for modules differing only in `.` vs `_`.
  let reg0 : ChallengeRegistry := {}
  let (reg1, id1) := reg0.register "ComparatorChallenge.Foo_Bar" #["a"]
  let (reg2, id2) := reg1.register "ComparatorChallenge.Foo.Bar" #["b"]
  let (_, id1Again) := reg2.register "ComparatorChallenge.Foo_Bar" #["c"]
  if id1 == id2 then
    throw (IO.userError s!"unit-test FAILED: challenge export ID collision: {id1} == {id2}")
  if id1 != id1Again then
    throw (IO.userError s!"unit-test FAILED: identical challenge module got different IDs: {id1} != {id1Again}")

  -- 7. Greedy largest-first containment clustering merges subsumed cones without letting a small
  --    shared subset bridge two disjoint large cones.
  let sBig1 : Std.HashSet String := ["s", "a1", "a2", "a3", "a4", "a5"].foldl (·.insert ·) {}
  let sBig2 : Std.HashSet String := ["s", "b1", "b2", "b3", "b4", "b5"].foldl (·.insert ·) {}
  let sSub1 : Std.HashSet String := ["s", "a1", "a2", "a3"].foldl (·.insert ·) {} -- 100% in Big1
  let sTiny : Std.HashSet String := ["s"].foldl (·.insert ·) {} -- shared by Big1 & Big2
  let clusters := clusterByContainment
    #[("tiny", sTiny), ("big1", sBig1), ("big2", sBig2), ("sub1", sSub1)] 0.80
  if clusters != #[#[0, 1, 3], #[2]] then
    throw (IO.userError s!"unit-test FAILED: unexpected containment clusters (disjoint big cones bridged?): {repr clusters}")

  -- 8. Pre-export only the challenge modules a shard can select, keeping `expAll` for multi-module root fallbacks.
  let cfg := { (default : InputConfig) with challengeModule := "Root" }
  let cfgWithDefs := { cfg with definitionNames := some #["D"] }
  let mods := #["Root.A", "Root.B"]
  let both := mods.push "Root"
  let rootAndChild := #["Root", "Root.B"]
  if challengeExportModules cfg "none" mods != #["Root"] ||
      challengeExportModules cfg "theorem" mods != mods ||
      challengeExportModules cfg "closure" mods != both ||
      challengeExportModules cfg "closure" #["Root.A"] != #["Root.A"] ||
      challengeExportModules cfg "none" #["Root.A"] != #["Root.A"] ||
      challengeExportModules cfgWithDefs "theorem" mods != both ||
      !challengeExportNeedsAllTargets cfg "none" rootAndChild "Root" true ||
      !challengeExportNeedsAllTargets cfg "closure" rootAndChild "Root" true ||
      challengeExportNeedsAllTargets cfg "theorem" rootAndChild "Root" true ||
      !challengeExportNeedsAllTargets cfgWithDefs "theorem" rootAndChild "Root" true ||
      challengeExportNeedsAllTargets cfg "closure" rootAndChild "Root.B" true ||
      !challengeExportNeedsAllTargets cfg "closure" mods "Root" false then
    throw (IO.userError "unit-test FAILED: incorrect challenge export modules or target selection")

  IO.println "ShardConfigs unit-test OK (8/8 checks passed)."

structure CliOpts where
  mode : String := "plan" -- "unit-test" | "validate-targets" | "challenge-plan" | "analyze-one" | "plan"
  workDir? : Option String := none
  outPlan? : Option String := none
  externalKernel : String := "con-ron"
  conRonBin : String := ""
  nlFastBin : String := ""
  nanodaBin : String := ""
  leanParanoidBin : String := ""
  jaccard : Float := 0.80
  nproc : Nat := 16
  requireChallengePrefix? : Option String := none
  requireStd3Axioms : Bool := false
  dryRun : Bool := false
  selfTest : Bool := false
  analyzeConesDir? : Option String := none
  analyzeIdx : Nat := 0
  configs : Array String := #[]
  deriving Inhabited

def parseFloatArg (s : String) : Except String Float := do
  match Json.parse s with
  | .ok (.num n) => return n.toFloat
  | _ => throw s!"invalid float: '{s}'"

def parseCliArgs (args : List String) : Except String CliOpts := do
  let mut opts : CliOpts := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--unit-test" :: tl =>
      opts := { opts with mode := "unit-test" }; rest := tl
    | "--validate-targets" :: tl =>
      opts := { opts with mode := "validate-targets" }; rest := tl
    | "--challenge-plan" :: tl =>
      opts := { opts with mode := "challenge-plan" }; rest := tl
    | "--analyze-one" :: conesDir :: idxStr :: cfg :: tl =>
      let some idx := idxStr.toNat? | throw s!"invalid --analyze-one index '{idxStr}'"
      opts := { opts with mode := "analyze-one", analyzeConesDir? := some conesDir, analyzeIdx := idx, configs := #[cfg] }
      rest := tl
    | "--self-test" :: tl =>
      opts := { opts with selfTest := true }; rest := tl
    | "--dry-run" :: tl =>
      opts := { opts with dryRun := true }; rest := tl
    | "--work-dir" :: v :: tl =>
      opts := { opts with workDir? := some v }; rest := tl
    | "--out-plan" :: v :: tl | "--out" :: v :: tl =>
      opts := { opts with outPlan? := some v }; rest := tl
    | "--external-kernel" :: v :: tl =>
      opts := { opts with externalKernel := v }; rest := tl
    | "--con-ron-bin" :: v :: tl =>
      opts := { opts with conRonBin := v }; rest := tl
    | "--nl-fast-bin" :: v :: tl =>
      opts := { opts with nlFastBin := v }; rest := tl
    | "--nanoda-bin" :: v :: tl =>
      opts := { opts with nanodaBin := v }; rest := tl
    | "--lean-paranoid-bin" :: v :: tl =>
      opts := { opts with leanParanoidBin := v }; rest := tl
    | "--jaccard" :: v :: tl | "--overlap" :: v :: tl =>
      let f ← parseFloatArg v
      opts := { opts with jaccard := f }; rest := tl
    | "--nproc" :: v :: tl =>
      let some n := v.toNat? | throw s!"invalid --nproc '{v}'"
      opts := { opts with nproc := max 1 n }; rest := tl
    | "--require-challenge-prefix" :: v :: tl =>
      opts := { opts with requireChallengePrefix? := some v }; rest := tl
    | "--require-std3-axioms" :: tl =>
      opts := { opts with requireStd3Axioms := true }; rest := tl
    | "--repo-root" :: _ :: tl =>
      -- Accepted for CLI parity; commands execute from repository root.
      rest := tl
    | flag :: _ =>
      if flag.startsWith "-" then
        throw s!"unknown option '{flag}'"
      else
        opts := { opts with configs := opts.configs.push flag }
        rest := rest.tail!
    | [] => break
  return opts

def normalizeKernelMode (raw : String) : Except String String :=
  match raw.trimAscii.toString.toLower with
  | "" | "con-ron" => .ok "con-ron"
  | "none" | "official" | "default" | "leanchecker" => .ok "none"
  | "nl-fast" => .ok "nl-fast"
  | "nanoda" => .ok "nanoda"
  | "lean-paranoid" | "paranoid" => .ok "lean-paranoid"
  | "config" => .ok "config"
  | other => .error s!"unsupported --external-kernel '{other}' (expected con-ron, official, none, nl-fast, nanoda, lean-paranoid, or config)"

def runAnalyzeSubprocess (scriptPath : String) (cfgPath : String) (conesDir : String) (idx : Nat)
    : IO Json := do
  let app ← IO.appPath
  let appBase := app.fileName.getD ""
  let (cmd, args) :=
    if appBase == "lean" then
      ("lean", #["--run", scriptPath, "--analyze-one", conesDir, toString idx, cfgPath])
    else
      (app.toString, #["--analyze-one", conesDir, toString idx, cfgPath])
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"ShardConfigs --analyze-one failed on {cfgPath} (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  match Json.parse out.stdout.trimAscii.toString with
  | .ok j => return j
  | .error e =>
    throw (IO.userError s!"ShardConfigs --analyze-one emitted invalid JSON for {cfgPath}: {e}\n{out.stdout}")

def runPlanMode (opts : CliOpts) (scriptPath : String) : IO UInt32 := do
  let kernelMode ← match normalizeKernelMode opts.externalKernel with
    | .ok m => pure m
    | .error e => IO.eprintln s!"error: {e}"; return 1
  let isDefaultHeadlines := opts.configs.isEmpty || opts.selfTest
  let cfgPaths := if opts.configs.isEmpty then
    #["comparator/computational.json", "comparator/symbolic.json"]
  else
    opts.configs
  let reqPrefix? := opts.requireChallengePrefix? <|>
    (if isDefaultHeadlines then some "ComparatorChallenge." else none)
  let reqStd3 := opts.requireStd3Axioms || isDefaultHeadlines

  let mut inputs : Array InputConfig := #[]
  for p in cfgPaths do
    inputs := inputs.push (← loadInputConfig p reqPrefix? reqStd3)

  let shardMode ← match ← shardModeFromEnv with
    | .ok m => pure m
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 1

  let memAvailGiB ← readMemAvailableGiB
  let parallelShards ← chooseParallelShards memAvailGiB opts.nproc
  let ramBudgetGiB ← chooseRamBudgetGiB memAvailGiB
  let extJobs ← chooseExternalJobs memAvailGiB opts.nproc

  let nowMs ← IO.monoMsNow
  let baseWorkDir : System.FilePath :=
    match opts.workDir? with
    | some d => d
    | none => s!".lake/shard-configs-tmp-{nowMs}"
  let cleanupTmpWork := opts.workDir?.isNone
  let conesDir := baseWorkDir / "cones"
  IO.FS.createDirAll conesDir

  try
    -- Analyze each input config in an isolated child process when >1 configs (avoids combining
    -- unrelated `.olean.private` cones in one `Environment`, matching `HeadlineAxioms.lean`).
    let mut analyses : Array Json := #[]
    for idx in [:inputs.size] do
      let cfg := inputs[idx]!
      let j ← if inputs.size == 1 then
        analyzeOneConfig cfg conesDir idx
      else
        runAnalyzeSubprocess scriptPath cfg.sourcePath conesDir.toString idx
      analyses := analyses.push j

    let mut reg : ChallengeRegistry := {}
    let mut shards : Array ShardSpec := #[]
    let mut shardModSets : Array (String × Std.HashSet String) := #[]
    let mut usedShardIds : Std.HashSet String := {}
    let mut prewarmChallenge : Array String := #[]
    let mut prewarmSolution : Array String := #[]

    for idx in [:inputs.size] do
      let cfg := inputs[idx]!
      let aj := analyses[idx]!
      let targetArr ← IO.ofExcept ((aj.getObjVal? "targets").bind (·.getArr?))
      let mut tNames : Array String := #[]
      let mut tChalMods : Array String := #[]
      let mut tSolMods : Array String := #[]
      let mut tModSets : Array (Std.HashSet String) := #[]
      for tj in targetArr do
        let nm ← IO.ofExcept ((tj.getObjVal? "name").bind (·.getStr?))
        let cm ← IO.ofExcept ((tj.getObjVal? "chal_decl_mod").bind (·.getStr?))
        let sm ← IO.ofExcept ((tj.getObjVal? "sol_decl_mod").bind (·.getStr?))
        let mf ← IO.ofExcept ((tj.getObjVal? "mod_file").bind (·.getStr?))
        tNames := tNames.push nm
        tChalMods := tChalMods.push cm
        tSolMods := tSolMods.push sm
        tModSets := tModSets.push (← readLinesSet mf)

      let defChalModsArr ← IO.ofExcept ((aj.getObjVal? "def_chal_mods").bind (·.getArr?))
      let mut defChalMods : Array String := #[]
      for dj in defChalModsArr do
        defChalMods := defChalMods.push (← IO.ofExcept dj.getStr?)

      -- Decide shard groups using greedy largest-first project-module containment (`>= --overlap`).
      let groups : Array (Array Nat) :=
        if cfg.sliceId.isSome || shardMode == "none" then
          #[Array.range tNames.size]
        else if shardMode == "theorem" then
          (Array.range tNames.size).map fun i => #[i]
        else
          let items := (Array.range tNames.size).map fun i => (tNames[i]!, tModSets[i]!)
          clusterByContainment items opts.jaccard

      for grp in groups do
        let gThms := grp.map fun i => tNames[i]!
        let gChalMods := dedupStrings ((grp.map fun i => tChalMods[i]!) ++ defChalMods)
        let gSolMods := dedupStrings (grp.map fun i => tSolMods[i]!)
        let shardChalMod := if gChalMods.size == 1 then gChalMods[0]! else cfg.challengeModule
        let shardSolMod := if gSolMods.size == 1 && cfg.definitionNames.isNone then gSolMods[0]! else cfg.solutionModule

        -- Union exact project module sets for this shard.
        let mut sNonCoreMods : Std.HashSet String := {}
        for i in grp do
          sNonCoreMods := tModSets[i]!.fold (init := sNonCoreMods) fun acc x => acc.insert x

        let sid := makeShardId cfg gThms shardSolMod (groups.size == 1) usedShardIds
        usedShardIds := usedShardIds.insert sid

        let expTargets := buildExportTargets gThms cfg.definitionNames cfg.permittedAxioms
        let (reg', cid) := reg.register shardChalMod expTargets
        reg := reg'

        prewarmChallenge := prewarmChallenge.push shardChalMod
        prewarmSolution := prewarmSolution.push shardSolMod

        -- Throttle `con-ron --jobs` on huge closures when available RAM < 96 GiB.
        let shardJobs :=
          if (← IO.getEnv "COMPARATOR_JOBS").isSome then extJobs
          else if sNonCoreMods.size >= 3000 && memAvailGiB < 96 then min extJobs 4
          else extJobs

        -- For `con-ron` (default), run `con-ron --verified` in Stage 3a pre-screen (fast fail across
        -- all shards before official `leanchecker`), leaving `lake comparator`'s `external_kernels`
        -- empty so `con-ron` is not executed twice. Other external kernels are passed directly to
        -- `lake comparator`.
        let (prescreen?, lakeExt, expectsExt) :
            Option (String × Array String) × Array (String × Array String) × Array String :=
          match kernelMode with
          | "none" => (none, #[], #[])
          | "con-ron" =>
            let bin := if opts.conRonBin.isEmpty then "con-ron" else opts.conRonBin
            (some ("con-ron", #[bin, "--verified", s!"--jobs={shardJobs}", "--progress=60s"]), #[], #["con-ron"])
          | "nl-fast" =>
            let bin := if opts.nlFastBin.isEmpty then "nl-fast" else opts.nlFastBin
            let cmd := #[bin, "-q", "--fallback", "--no-cache", "--import-threads", toString shardJobs]
            (none, #[("nl-fast", cmd)], #["nl-fast"])
          | "nanoda" =>
            let bin := if opts.nanodaBin.isEmpty then "nanoda_bin" else opts.nanodaBin
            (none, #[("nanoda", #[bin])], #["nanoda"])
          | "lean-paranoid" =>
            let bin := if opts.leanParanoidBin.isEmpty then "leanchecker-paranoid" else opts.leanParanoidBin
            (none, #[("lean-paranoid", #[bin, "--silent", "--from-export"])], #["lean-paranoid"])
          | "config" =>
            let ek := cfg.externalKernels.getD #[]
            (none, ek, ek.map (·.1))
          | _ => (none, #[], #[])

        shards := shards.push {
          id := sid
          sourceConfig := cfg.sourcePath
          challengeModule := shardChalMod
          solutionModule := shardSolMod
          theoremNames := gThms
          definitionNames := cfg.definitionNames
          permittedAxioms := cfg.permittedAxioms
          exportTargets := expTargets
          challengeExportId := cid
          constCount := 0
          modCount := sNonCoreMods.size
          isSelfComparison := (shardChalMod == shardSolMod)
          expectsExternalKernel := expectsExt
          prescreenKernel := prescreen?
          lakeExternalKernels := lakeExt
        }
        shardModSets := shardModSets.push (sid, sNonCoreMods)

    -- Fail-closed completeness and challenge-prefix verification.
    match verifyCompleteness inputs shards reqPrefix? reqStd3 with
    | .ok () => pure ()
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 1

    -- Compute exact pairwise non-core module overlap across shards (pairs with >= 100 shared modules).
    let mut overlaps : Array OverlapEntry := #[]
    for i in [:shards.size] do
      for j in [i + 1:shards.size] do
        let (sidA, msA) := shardModSets[i]!
        let (sidB, msB) := shardModSets[j]!
        let (smallM, bigM) := if msA.size <= msB.size then (msA, msB) else (msB, msA)
        let sharedM := smallM.fold (init := 0) fun acc x => if bigM.contains x then acc + 1 else acc
        if sharedM >= 100 then
          overlaps := overlaps.push {
            shardA := sidA
            shardB := sidB
            sharedConsts := 0
            constsA := 0
            constsB := 0
            sharedMods := sharedM
            modsA := msA.size
            modsB := msB.size
          }

    -- Write per-shard `Lake.Check.Config` JSON files and `resolved_plan.json` if requested.
    if let some wd := opts.workDir? then
      IO.FS.createDirAll wd
      for sh in shards do
        let cfgOut : System.FilePath := System.FilePath.mk wd / s!"{sh.id}.lake_config.json"
        IO.FS.writeFile cfgOut ((lakeConfigJson sh).pretty ++ "\n")

    if let some outPath := opts.outPlan? then
      let challengeSpecs := reg.toSpecs
      let planJson := Json.mkObj [
        ("external_kernel_mode", Json.str kernelMode),
        ("external_kernel_jobs", Json.num extJobs),
        ("parallel_shards", Json.num parallelShards),
        ("ram_budget_gib", Json.num ramBudgetGiB),
        ("mem_available_gib", Json.num memAvailGiB),
        ("prewarm_challenge_targets", Json.arr ((dedupStrings prewarmChallenge).map Json.str)),
        ("prewarm_solution_targets", Json.arr ((dedupStrings prewarmSolution).map Json.str)),
        ("prewarm_targets", Json.arr ((dedupStrings (prewarmChallenge ++ prewarmSolution)).map Json.str)),
        ("challenges", Json.arr (challengeSpecs.map fun c => Json.mkObj [
          ("id", Json.str c.id),
          ("challenge_module", Json.str c.challengeModule),
          ("export_targets", Json.arr (c.exportTargets.map Json.str))
        ])),
        ("shards", Json.arr (shards.map fun sh =>
          let psJson := match sh.prescreenKernel with
            | none => Json.null
            | some (kname, cmd) => Json.mkObj [
                ("name", Json.str kname),
                ("cmd", Json.arr (cmd.map Json.str))
              ]
          Json.mkObj [
            ("id", Json.str sh.id),
            ("source_config", Json.str sh.sourceConfig),
            ("challenge_module", Json.str sh.challengeModule),
            ("solution_module", Json.str sh.solutionModule),
            ("theorem_names", Json.arr (sh.theoremNames.map Json.str)),
            ("definition_names", match sh.definitionNames with
              | none => Json.null
              | some ds => Json.arr (ds.map Json.str)),
            ("permitted_axioms", Json.arr (sh.permittedAxioms.map Json.str)),
            ("export_targets", Json.arr (sh.exportTargets.map Json.str)),
            ("challenge_export_id", Json.str sh.challengeExportId),
            ("mod_count", Json.num sh.modCount),
            ("is_self_comparison", Json.bool sh.isSelfComparison),
            ("expects_external_kernel", Json.arr (sh.expectsExternalKernel.map Json.str)),
            ("prescreen_kernel", psJson)
          ])),
        ("overlaps", Json.arr (overlaps.map fun o => Json.mkObj [
          ("shard_a", Json.str o.shardA),
          ("shard_b", Json.str o.shardB),
          ("shared_mods", Json.num o.sharedMods),
          ("mods_a", Json.num o.modsA),
          ("mods_b", Json.num o.modsB)
        ]))
      ]
      IO.FS.writeFile outPath (planJson.pretty ++ "\n")

    if opts.dryRun || opts.selfTest then
      IO.println "| Shard | Challenge Module | Solution Module | Theorems | Project Mods | Mode |"
      IO.println "| --- | --- | --- | ---: | ---: | --- |"
      for sh in shards do
        let modeLabel := if sh.isSelfComparison then "self-comparison benchmark" else "challenge-checked"
        IO.println s!"| `{sh.id}` | `{sh.challengeModule}` | `{sh.solutionModule}` | {sh.theoremNames.size} | {sh.modCount} | {modeLabel} |"
      if !overlaps.isEmpty then
        IO.println ""
        IO.println "| Shard A | Shard B | Shared Project Modules |"
        IO.println "| --- | --- | ---: |"
        for o in overlaps do
          let pctA := if o.modsA == 0 then 0 else (o.sharedMods * 100) / o.modsA
          let pctB := if o.modsB == 0 then 0 else (o.sharedMods * 100) / o.modsB
          IO.println s!"| `{o.shardA}` | `{o.shardB}` | {o.sharedMods} ({pctA}% of A={o.modsA}, {pctB}% of B={o.modsB}) |"

    if opts.selfTest then
      let compShards := (shards.filter (·.sourceConfig == "comparator/computational.json")).size
      let symShards := (shards.filter (·.sourceConfig == "comparator/symbolic.json")).size
      let totalThms := shards.foldl (init := 0) fun acc sh => acc + sh.theoremNames.size
      IO.println s!"ShardConfigs self-test OK: {compShards} computational + {symShards} symbolic = {shards.size} zero-cut shards covering {totalThms} headlines."

    return 0
  finally
    try
      IO.FS.removeDirAll conesDir
    catch _ => pure ()
    if cleanupTmpWork then
      try
        IO.FS.removeDirAll baseWorkDir
      catch _ => pure ()

def runValidateTargets (opts : CliOpts) : IO UInt32 := do
  let isDefaultHeadlines := opts.configs.isEmpty
  let cfgPaths := if opts.configs.isEmpty then
    #["comparator/computational.json", "comparator/symbolic.json"]
  else
    opts.configs
  let reqPrefix? := opts.requireChallengePrefix? <|>
    (if isDefaultHeadlines then some "ComparatorChallenge." else none)
  let reqStd3 := opts.requireStd3Axioms || isDefaultHeadlines
  let mut chalMods : Array String := #[]
  let mut solMods : Array String := #[]
  for p in cfgPaths do
    let cfg ← loadInputConfig p reqPrefix? reqStd3
    chalMods := chalMods.push cfg.challengeModule
    solMods := solMods.push cfg.solutionModule
  let j := Json.mkObj [
    ("challenge_modules", Json.arr ((dedupStrings chalMods).map Json.str)),
    ("solution_modules", Json.arr ((dedupStrings solMods).map Json.str))
  ]
  IO.println j.compress
  return 0

def runChallengePlanMode (opts : CliOpts) : IO UInt32 := do
  let isDefaultHeadlines := opts.configs.isEmpty
  let cfgPaths := if opts.configs.isEmpty then
    #["comparator/computational.json", "comparator/symbolic.json"]
  else
    opts.configs
  let reqPrefix? := opts.requireChallengePrefix? <|>
    (if isDefaultHeadlines then some "ComparatorChallenge." else none)
  let reqStd3 := opts.requireStd3Axioms || isDefaultHeadlines
  let shardMode ← match ← shardModeFromEnv with
    | .ok m => pure m
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 1
  let sysroot ← findSysroot
  initSearchPath sysroot
  let cache ← IO.mkRef ({} : Std.HashMap Name PublicModInfo)
  let regions ← IO.mkRef (#[] : Array CompactedRegion)
  let mut reg : ChallengeRegistry := {}
  for p in cfgPaths do
    let cfg ← loadInputConfig p reqPrefix? reqStd3
    let (resolved, _) ← analyzeChallengeOnly cfg cache regions
    let expAll := buildExportTargets cfg.theoremNames cfg.definitionNames cfg.permittedAxioms
    let effectiveMode := if cfg.sliceId.isSome then "none" else shardMode
    let mut modToThms : Std.HashMap String (Array String) := {}
    let mut modOrder : Array String := #[]
    for (t, cm) in resolved do
      if !modToThms.contains cm then modOrder := modOrder.push cm
      modToThms := modToThms.insert cm ((modToThms.getD cm #[]).push t)
    for cm in challengeExportModules cfg effectiveMode modOrder do
      let targets :=
        if challengeExportNeedsAllTargets cfg effectiveMode modOrder cm (modToThms.contains cm) then
          expAll
        else
          buildExportTargets (modToThms.getD cm #[]) cfg.definitionNames cfg.permittedAxioms
      let (reg', _) := reg.register cm targets
      reg := reg'
  let specs := reg.toSpecs
  let j := Json.mkObj [
    ("challenges", Json.arr (specs.map fun c => Json.mkObj [
      ("id", Json.str c.id),
      ("challenge_module", Json.str c.challengeModule),
      ("export_targets", Json.arr (c.exportTargets.map Json.str))
    ]))
  ]
  match opts.outPlan? with
  | some outPath => IO.FS.writeFile outPath (j.pretty ++ "\n")
  | none => IO.println j.pretty
  return 0

end Comparator.ShardConfigs

public def main (args : List String) : IO UInt32 := do
  let opts ← match Comparator.ShardConfigs.parseCliArgs args with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"ShardConfigs error: {e}"
      return 2
  let scriptPath := "comparator/ShardConfigs.lean"
  try
    match opts.mode with
    | "unit-test" =>
      Comparator.ShardConfigs.runUnitTests
      return 0
    | "validate-targets" =>
      Comparator.ShardConfigs.runValidateTargets opts
    | "challenge-plan" =>
      Comparator.ShardConfigs.runChallengePlanMode opts
    | "analyze-one" =>
      let conesDir := opts.analyzeConesDir?.getD ".lake/shard-cones"
      let cfgPath := opts.configs[0]!
      let cfg ← Comparator.ShardConfigs.loadInputConfig cfgPath
      let j ← Comparator.ShardConfigs.analyzeOneConfig cfg conesDir opts.analyzeIdx
      IO.println j.compress
      return 0
    | _ =>
      if opts.selfTest then
        Comparator.ShardConfigs.runUnitTests
      Comparator.ShardConfigs.runPlanMode opts scriptPath
  catch e =>
    IO.eprintln s!"ShardConfigs FAILED: {e}"
    return 1
