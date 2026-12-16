/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers.BitSchemaLemmas
public import ProofLib.Solvers.EncCursor
public import ProofLib.Solvers.ListSlice
public import ProofLib.Solvers.ListSum
public import ProofLib.Solvers.BoundSolve
public meta import Lean
public meta import ProofLib.Solvers.BitSchemaLemmas
public meta import ProofLib.Solvers.EncCursor
public meta import ProofLib.Solvers.ListSlice
public meta import ProofLib.Solvers.ListSum
public meta import ProofLib.Solvers.BoundSolve

/-!
# Declarative Bit/Byte Wire Schema Solver (`ProofLib.Solvers.BitSchema`)

- **Layer / Role**: Untrusted pure wire-schema solver (`ProofLib:Proof`, zero Mathlib/ISA/Iris
  imports, zero extra axioms).
- **Purpose**: Exports `bit_schema_norm` and `bit_schema_solve` (each accepting an optional
  `[extra, ...]` unfold/lemma list plus extensible `@[bit_schema_simp]` rules) for:
  1. Prefix-free roundtrips (`s.decode (s.encode x ++ rest) = some (x, rest)` and composed
     multi-field cursor roundtrips).
  2. Chained prefix uniqueness & injectivity (`s.encode x ++ r₁ = s.encode y ++ r₂ → x = y ∧ r₁ = r₂`
     and `s.encode x = s.encode y → x = y`).
  3. Exact and bounded encoded bit/byte lengths (`FixedLen`, `BoundLen`, `(encode x).length ≤ ...`),
     bridging seamlessly with `bound_solve`, `cursor_solve`, `list_solve`, and `list_sum_solve`.
-/

set_option autoImplicit false

public section

attribute [bit_schema_simp]
  AtomSep.Solvers.BitSchema.roundtrip
  AtomSep.Solvers.BitSchema.decode_encode
  AtomSep.Solvers.BitSchema.roundtrip_assoc
  AtomSep.Solvers.BitSchema.unit_encode
  AtomSep.Solvers.BitSchema.unit_length
  AtomSep.Solvers.BitSchema.atom_encode
  AtomSep.Solvers.BitSchema.atom_length
  AtomSep.Solvers.BitSchema.bitVec_length
  AtomSep.Solvers.BitSchema.fixedNat_length
  AtomSep.Solvers.BitSchema.framedBits_length
  AtomSep.Solvers.BitSchema.framedNat_length_eq
  AtomSep.Solvers.BitSchema.prod_encode
  AtomSep.Solvers.BitSchema.prod_length
  AtomSep.Solvers.BitSchema.option_encode_none
  AtomSep.Solvers.BitSchema.option_encode_some
  AtomSep.Solvers.BitSchema.option_length_none
  AtomSep.Solvers.BitSchema.option_length_some
  AtomSep.Solvers.BitSchema.sum_encode_inl
  AtomSep.Solvers.BitSchema.sum_encode_inr
  AtomSep.Solvers.BitSchema.sum_length_inl
  AtomSep.Solvers.BitSchema.sum_length_inr
  AtomSep.Solvers.BitSchema.listDelim_encode_nil
  AtomSep.Solvers.BitSchema.listDelim_encode_cons
  AtomSep.Solvers.BitSchema.listDelim_length
  AtomSep.Solvers.BitSchema.listPrefixed_length
  AtomSep.Solvers.BitSchema.encodeMany_length
  AtomSep.Solvers.BitSchema.iso_encode
  AtomSep.Solvers.BitSchema.iso_length
  AtomSep.Solvers.BitSchema.refine_encode
  AtomSep.Solvers.BitSchema.refine_length
  List.append_assoc List.nil_append List.append_nil List.cons_append
  List.length_nil List.length_cons List.length_append List.length_map
  List.length_replicate List.length_ofFn
  Option.some.injEq Prod.mk.injEq

end

public meta section

namespace AtomSep.Solvers

open Lean Meta Elab Tactic Term

/-- Match `BitSchema.encode s x`, returning `(s, x)`. -/
private def matchSchemaEncode? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``AtomSep.Solvers.BitSchema.encode 4 then
    let args := e.getAppArgs
    some (args[2]!, args[3]!)
  else none

/-- Match list append `xs ++ ys` (`HAppend.hAppend` or `List.append`). -/
private def matchSchemaAppend? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if e.isAppOfArity ``List.append 3 then
    return some (e.getAppArgs[1]!, e.getAppArgs[2]!)
  if e.isAppOfArity ``HAppend.hAppend 6 then
    let args := e.getAppArgs
    if args[0]!.isAppOfArity ``List 1 || (← withTransparency .reducible (whnfR args[0]!)).isAppOfArity ``List 1 then
      return some (args[4]!, args[5]!)
  return none

/-- Check whether `prop` already appears in the local context. -/
private def hasSchemaHypType (prop : Expr) : MetaM Bool := do
  for d in (← getLCtx) do
    if !d.isImplementationDetail then
      if (← instantiateMVars d.type) == prop then
        return true
  return false

/-- Run `simp only [bit_schema_simp, extra...]` at `*` without failing. -/
private def runBitSchemaSimp (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  if extra.isEmpty then
    evalTactic (← `(tactic| try simp only [bit_schema_simp] at *))
  else
    evalTactic (← `(tactic| try simp only [bit_schema_simp, $extra,*] at *))

/-- Invert one prefix-uniqueness or injectivity hypothesis `s.encode x ++ r₁ = s.encode y ++ r₂`
    or `s.encode x = s.encode y`, or unpack one `∧`/`∃`/safe `subst`. -/
private def unpackOneSchemaHyp : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  withMainContext do
    for decl in (← getLCtx) do
      if decl.isImplementationDetail || decl.isLet then continue
      let ty ← instantiateMVars decl.type
      if !(← isProp ty) then continue
      let idStx := mkIdent decl.userName
      if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then
        let saved ← saveState
        try
          evalTactic (← `(tactic| rcases $idStx:ident with ⟨_, _⟩))
          return true
        catch _ => restoreState saved
      if let some (_, lhs, rhs) := ty.eq? then
        -- 1. `s.encode x ++ r₁ = s.encode y ++ r₂`
        if let (some (w₁, r₁), some (w₂, r₂)) := (← matchSchemaAppend? lhs, ← matchSchemaAppend? rhs) then
          if let (some (s₁, x), some (s₂, y)) := (matchSchemaEncode? w₁, matchSchemaEncode? w₂) then
            if s₁ == s₂ || (← withTransparency .reducible (isDefEq s₁ s₂)) then
              let eqXY ← mkEq x y
              let eqR ← mkEq r₁ r₂
              if !(x == y || (← hasSchemaHypType eqXY)) || !(r₁ == r₂ || (← hasSchemaHypType eqR)) then
                let saved ← saveState
                try
                  let prf ← mkAppM ``AtomSep.Solvers.BitSchema.prefix_inj #[s₁, mkFVar decl.fvarId]
                  let prfTy ← inferType prf
                  let hName ← mkFreshUserName `hpref
                  let g ← getMainGoal
                  let g' ← g.assert hName prfTy prf
                  let (fvar, g'') ← g'.intro1P
                  replaceMainGoal [g'']
                  let newId := mkIdent ((← g''.getDecl).lctx.get! fvar).userName
                  evalTactic (← `(tactic| rcases $newId:ident with ⟨_, _⟩))
                  return true
                catch _ => restoreState saved
        -- 2. `s.encode x = s.encode y`
        if let (some (s₁, x), some (s₂, y)) := (matchSchemaEncode? lhs, matchSchemaEncode? rhs) then
          if s₁ == s₂ || (← withTransparency .reducible (isDefEq s₁ s₂)) then
            let eqXY ← mkEq x y
            if !(x == y || (← hasSchemaHypType eqXY)) then
              let saved ← saveState
              try
                let prf ← mkAppM ``AtomSep.Solvers.BitSchema.encode_inj #[s₁, mkFVar decl.fvarId]
                let prfTy ← inferType prf
                let hName ← mkFreshUserName `hinj
                let g ← getMainGoal
                let g' ← g.assert hName prfTy prf
                let (_, g'') ← g'.intro1P
                replaceMainGoal [g'']
                return true
              catch _ => restoreState saved
        -- 3. Safe variable substitution `x = e` or `e = x`
        if lhs.isFVar && !rhs.containsFVar lhs.fvarId! then
          let saved ← saveState
          try
            evalTactic (← `(tactic| subst $idStx:ident))
            return true
          catch _ => restoreState saved
        if rhs.isFVar && !lhs.containsFVar rhs.fvarId! then
          let saved ← saveState
          try
            evalTactic (← `(tactic| subst $idStx:ident))
            return true
          catch _ => restoreState saved
    return false

/-- Harvest `BitSchema.natToBits_length_le` and `BitSchema.framedNat_length_le` whenever a bound
    `n < 2 ^ k` is in context. -/
private def harvestSchemaLenFacts : TacticM Unit := do
  if (← getGoals).isEmpty then return
  withMainContext do
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ty.isAppOfArity ``LT.lt 4 then
        let args := ty.getAppArgs
        if args[0]!.isConstOf ``Nat then
          let n := args[2]!
          let rhs := args[3]!
          if rhs.isAppOfArity ``HPow.hPow 6 then
            let pArgs := rhs.getAppArgs
            if pArgs[0]!.isConstOf ``Nat &&
                (pArgs[4]! == mkNatLit 2 || pArgs[4]! == .lit (.natVal 2) ||
                  (pArgs[4]!.isAppOfArity ``OfNat.ofNat 3 &&
                    pArgs[4]!.getAppArgs[1]! == .lit (.natVal 2))) then
              let k := pArgs[5]!
              try
                let prf ← mkAppM ``AtomSep.Solvers.BitSchema.natToBits_length_le #[k, n, mkFVar decl.fvarId]
                let hTy ← inferType prf
                if !(← hasSchemaHypType hTy) then
                  let hName ← mkFreshUserName `hntb_len
                  let g ← getMainGoal
                  let g' ← g.assert hName hTy prf
                  let (_, g'') ← g'.intro1P
                  replaceMainGoal [g'']
              catch _ => pure ()
              try
                let prf ← mkAppM ``AtomSep.Solvers.BitSchema.framedNat_length_le #[mkFVar decl.fvarId]
                let hTy ← inferType prf
                if !(← hasSchemaHypType hTy) then
                  let hName ← mkFreshUserName `hfn_len
                  let g ← getMainGoal
                  let g' ← g.assert hName hTy prf
                  let (_, g'') ← g'.intro1P
                  replaceMainGoal [g'']
              catch _ => pure ()

/-- Non-failing normalizer for `BitSchema` roundtrip, length, and prefix-injectivity goals. -/
def bitSchemaNormCore (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := focus do
  for _ in [:12] do
    if (← getGoals).isEmpty then return
    runBitSchemaSimp extra
    if (← getGoals).isEmpty then return
    if ← unpackOneSchemaHyp then continue
    break
  harvestSchemaLenFacts

/-- Closing solver for `BitSchema` / prefix-free wire schema goals. -/
private partial def bitSchemaSolveClose
    (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) (depth : Nat) : TacticM Unit := do
  bitSchemaNormCore extra
  if (← getGoals).isEmpty then return
  -- 1. Direct cheap closers
  let savedDirect ← saveState
  try
    evalTactic (← `(tactic| first | rfl | assumption | contradiction | omega | decide))
    if (← getGoals).isEmpty then return
    restoreState savedDirect
  catch _ => restoreState savedDirect
  -- 2. Split `∧` / `↔` and introduce top-level `∀` / `→` (`FixedLen` / `BoundLen` goals)
  let tgt ← withMainContext do pure (← instantiateMVars (← getMainTarget)).headBeta
  if tgt.isAppOfArity ``And 2 || tgt.isAppOfArity ``Iff 2 then
    evalTactic (← `(tactic| constructor))
    let gs ← getGoals
    for _ in [:gs.length] do
      focus (bitSchemaSolveClose extra depth)
    return
  if depth > 0 && tgt.isForall then
    let savedIntro ← saveState
    try
      evalTactic (← `(tactic| intro _))
      bitSchemaSolveClose extra (depth - 1)
      if (← getGoals).isEmpty then return
      restoreState savedIntro
    catch _ => restoreState savedIntro
  -- 3. Unfold `FixedLen` / `BoundLen` if head is one of those predicates
  if depth > 0 && (tgt.isAppOf ``AtomSep.Solvers.BitSchema.FixedLen ||
      tgt.isAppOf ``AtomSep.Solvers.BitSchema.BoundLen) then
    let savedPred ← saveState
    try
      evalTactic (← `(tactic|
        dsimp only [AtomSep.Solvers.BitSchema.FixedLen, AtomSep.Solvers.BitSchema.BoundLen];
        intro _))
      bitSchemaSolveClose extra (depth - 1)
      if (← getGoals).isEmpty then return
      restoreState savedPred
    catch _ => restoreState savedPred
  -- 4. Bridge to `bound_solve` (length bounds & `2^k` budgets)
  let savedBound ← saveState
  try
    boundSolveCore extra
    if (← getGoals).isEmpty then return
    restoreState savedBound
  catch _ => restoreState savedBound
  -- 5. Bridge to `enc_cursor_solve` / `cursor_solve` (prefix framing & cursor telescoping)
  let savedCursor ← saveState
  try
    if extra.isEmpty then
      evalTactic (← `(tactic| cursor_solve))
    else
      evalTactic (← `(tactic| cursor_solve [$extra,*]))
    if (← getGoals).isEmpty then return
    restoreState savedCursor
  catch _ => restoreState savedCursor
  -- 6. Bridge to `list_sum_solve` and `list_solve`
  let savedSum ← saveState
  try
    listSumSolveCore
    if (← getGoals).isEmpty then return
    restoreState savedSum
  catch _ => restoreState savedSum
  let savedList ← saveState
  try
    listSolveCore
    if (← getGoals).isEmpty then return
    restoreState savedList
  catch _ => restoreState savedList
  withMainContext do
    throwError "bit_schema_solve: could not close goal\n  {← instantiateMVars (← getMainTarget)}"

/-- Core closing entry point for `bit_schema_solve`. -/
def bitSchemaSolveCore (extra : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit :=
  focus (bitSchemaSolveClose extra 4)

/-- Normalize `BitSchema` roundtrip, encoded length, and prefix-uniqueness obligations without failing. -/
syntax "bit_schema_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| bit_schema_norm) => bitSchemaNormCore #[]
  | `(tactic| bit_schema_norm [ $xs,* ]) => bitSchemaNormCore xs.getElems

/-- Deterministic solver for declarative `BitSchema` / prefix-free wire schema roundtrip,
    injectivity, canonical prefix uniqueness, and exact/bounded length goals. Bridges with
    `bound_solve`, `cursor_solve`, `list_sum_solve`, and `list_solve`. -/
syntax "bit_schema_solve" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

elab_rules : tactic
  | `(tactic| bit_schema_solve) => bitSchemaSolveCore #[]
  | `(tactic| bit_schema_solve [ $xs,* ]) => bitSchemaSolveCore xs.getElems

end AtomSep.Solvers
