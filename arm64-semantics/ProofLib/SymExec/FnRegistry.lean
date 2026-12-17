/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.SymExec.FnRegistryCore
public import ProofLib.Object.Types
public meta import Lean
public meta import ProofLib.SymExec.FnRegistryCore
public meta import ProofLib.Object.Types

/-!
# AArch64 Callee Contract Completeness Lint & Word-Tree Caches (`ProofLib.SymExec.FnRegistry`)

Re-exports the ISA-agnostic `@[fn_spec]` registry and `#fn_specs` command from
`ProofLib.SymExec.FnRegistryCore`, and adds AArch64-specific `.call26` / `.jump26` `CodeAtom`
symbol extraction (`externalCallSymbolsOfAtom`, `externalCallSymbolsOfAtoms`), `#check_fn_specs`,
and per-process `CodeWordTree` caches (`atomWordTreeDataCache`, `atomWordTreeDeclCache`).
-/

@[expose] public section

namespace AtomSep

/-- Extract all external symbol names referenced by `.call26` or `.jump26` relocations in `atom`
    (`TargetRef.sym name _`). Intra-atom or section-local `TargetRef.atom` branches are excluded. -/
def externalCallSymbolsOfAtom (atom : ObjLink.CodeAtom) : List String :=
  atom.relocs.filterMap fun r =>
    match r.kind, r.target with
    | .call26, .sym sym _ => some sym
    | .jump26, .sym sym _ => some sym
    | _, _ => none

/-- Deduplicated external `.call26` / `.jump26` symbol names across `atoms`. -/
def externalCallSymbolsOfAtoms (atoms : List ObjLink.CodeAtom) : List String :=
  (atoms.flatMap externalCallSymbolsOfAtom).eraseDups

end AtomSep

end

@[expose] public meta section

namespace AtomSep

open Lean Elab Command Term Meta

/-- `#check_fn_specs <atoms> [ignoring [<str>, ...]]` checks at elaboration time that every
    external `.call26` / `.jump26` symbol target in `<atoms> : List AtomSep.ObjLink.CodeAtom` has at
    least one registered `@[fn_spec]` theorem in scope (excluding symbols in `ignoring [...]`).
    Use in `Link.lean` before whole-binary linking to catch missing `@[fn_spec]` / `#derive_fn_specs`
    registrations early. -/
syntax (name := checkFnSpecsCmd)
  "#check_fn_specs " term (" ignoring " term)? : command

/-- Command elaborator for `#check_fn_specs`. -/
@[command_elab checkFnSpecsCmd]
def elabCheckFnSpecsCmd : CommandElab := fun stx => do
  let (atomsStx, ignoreStx?) ← match stx with
    | `(command| #check_fn_specs $atomsTerm ignoring $ignTerm) => pure (atomsTerm, some ignTerm)
    | `(command| #check_fn_specs $atomsTerm) => pure (atomsTerm, none)
    | _ => throwUnsupportedSyntax
  let (syms, ignored) ← liftTermElabM do
    let listCodeAtomTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``ObjLink.CodeAtom)
    let atomsExpr ← elabTermEnsuringType atomsStx listCodeAtomTy
    synthesizeSyntheticMVarsNoPostponing
    let atomsExpr ← instantiateMVars atomsExpr
    let callSymsExpr := mkApp (mkConst ``externalCallSymbolsOfAtoms) atomsExpr
    let syms ← reduceStringList callSymsExpr
    let ignored ← match ignoreStx? with
      | none => pure #[]
      | some ignTerm =>
        let listStrTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)
        let ignExpr ← elabTermEnsuringType ignTerm listStrTy
        synthesizeSyntheticMVarsNoPostponing
        let ignExpr ← instantiateMVars ignExpr
        reduceStringList ignExpr
    pure (syms, ignored)
  let env ← getEnv
  let mut missing : Array String := #[]
  for sym in syms do
    unless ignored.contains sym do
      if (lookupFnSpecs env sym).isEmpty then
        missing := missing.push sym
  if !missing.isEmpty then
    let missingFmt := String.intercalate ", " (missing.toList.map fun s => s!"`{s}`")
    throwError "#check_fn_specs failed: missing @[fn_spec] contract(s) for external call target(s): {missingFmt}"

/-- Persistent entry associating a `CodeAtom` declaration with a pre-derived, kernel-verified
    `(treeDef, treeOk)` `CodeWordTree` pair (`#derive_code_word_tree`). -/
structure CodeWordTreeEntry where
  /-- Fully qualified `CodeAtom` declaration name. -/
  atomName : Name
  /-- Fully qualified `ObjLink.CodeWordTree` definition name. -/
  treeDef : Name
  /-- Fully qualified validity theorem name (`CodeWordTree.Valid treeDef atom nWords = true`). -/
  treeOk : Name
  /-- Number of 32-bit instruction words certified by `treeOk`. -/
  nWords : Nat
  /-- Whether `(treeDef, treeOk)` are exported (`public`) and usable by downstream modules. -/
  isPublic : Bool
  deriving Inhabited, Repr, BEq

/-- Persistent environment map from `CodeAtom` declaration name to registered `CodeWordTree`
    entries (ordered with newest/most-local candidates retained without duplicates). -/
abbrev CodeWordTreeMap := Std.HashMap Name (Array CodeWordTreeEntry)

/-- Insert a `CodeWordTreeEntry` into `CodeWordTreeMap` without duplicating `(treeDef, treeOk)`. -/
def CodeWordTreeMap.insertEntry (m : CodeWordTreeMap) (e : CodeWordTreeEntry) : CodeWordTreeMap :=
  let cur := m.getD e.atomName #[]
  if cur.any fun x => x.treeDef == e.treeDef && x.treeOk == e.treeOk then m
  else m.insert e.atomName (cur.push e)

/-- Persistent environment extension storing `#derive_code_word_tree` registrations across async
    theorem branches in the same module and across downstream importing modules. Private entries
    remain module-local and are filtered out when loading imported `.olean`s. -/
initialize codeWordTreeExt : SimplePersistentEnvExtension CodeWordTreeEntry CodeWordTreeMap ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun importedArrays =>
      importedArrays.foldl (fun acc arr =>
        arr.foldl (fun m e => if e.isPublic then CodeWordTreeMap.insertEntry m e else m) acc) {}
    addEntryFn := CodeWordTreeMap.insertEntry
  }

/-- Look up all pre-derived `CodeWordTreeEntry` registrations for `atomName` in `env`. -/
def lookupCodeWordTreeDecls (env : Environment) (atomName : Name) : Array CodeWordTreeEntry :=
  (codeWordTreeExt.getState env).getD atomName #[]

/-- Register a pre-derived `(treeDef, treeOk)` `CodeWordTreeEntry` in the active environment. -/
def registerCodeWordTreeDecl (entry : CodeWordTreeEntry) : CoreM Unit :=
  modifyEnv (codeWordTreeExt.addEntry · entry)

/-- Per-process `MetaM` cache of precomputed `CodeWordTree` word arrays, tree expressions, and word
    counts keyed by `CodeAtom` declaration name. -/
initialize atomWordTreeDataCache :
    IO.Ref (Std.HashMap Name (Option (Array (Option (BitVec 32)) × Expr × Nat))) ← IO.mkRef {}

/-- Per-process `MetaM` cache of synthesized private `(wtreeDef, wtreeOkThm)` auxiliary declaration
    pairs keyed by `CodeAtom` declaration name. -/
initialize atomWordTreeDeclCache :
    IO.Ref (Std.HashMap Name (Array (Name × Name))) ← IO.mkRef {}

end AtomSep

end
