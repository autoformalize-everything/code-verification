/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L2.Base

/-!
# ProofLib V4 `L2` Algebraic Simplification & Constant Folding (`ProofLib.Core.V4.L2.Algebraic`)

- **Layer / Role**: ISA-agnostic `L2` raising pass (`prooflib-core`, `Role::Proof`,
  zero `Arm64` and zero target-ISA imports).
- **Exports**:
  - `algebraicPass`: single-pass in-place algebraic simplification, constant folding, and alias
    propagation over `V4Fn` using `Fact` and `rewriteFnWithFacts`.
  - `algebraicPass_refines`: WP refinement soundness in both `LeakModel.erased` and
    `LeakModel.traced` modes (preserving variable-latency division `LeakEvent.divOp` observations
    in `.traced` mode).
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L2

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Constant Lookups & Simplification Engine -/

/-- Result of simplifying a `.pure pop args` operation in the current fact table `st`. -/
inductive PureSimplifyResult where
  /-- Replace the op with a simpler non-dividing pure op `.pure pop' args'`. -/
  | replace (pop' : CorePureOp) (args' : List VarId)
  /-- Keep the alias-mapped op in place and record `Fact.aliasOf target`. -/
  | alias (target : VarId)
  /-- Keep the alias-mapped op with its default `.pureOp pop args` fact. -/
  | keep
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for PureSimplifyResult
end

/-- Resolve `v` to a known boolean constant in `st`, if any. -/
@[expose] def resolveConstBool? (st : List Fact) (v : VarId) : Option Bool :=
  match Fact.resolvePureOp? st v with
  | some (.constBool b, []) => some b
  | _ => none

/-- Resolve `v` to a known width-`w` integer constant in `st`, if any. -/
@[expose] def resolveConstInt? (st : List Fact) (w : W) (v : VarId) : Option (BitVec w.bits) :=
  match Fact.resolvePureOp? st v with
  | some (.const w' c, []) => castBv? w' w c
  | _ => none

/-- Module-reducible check whether an `Option (BitVec n)` equals `some c`. -/
@[expose] def isSomeBv {n : Nat} : Option (BitVec n) → BitVec n → Bool
  | some v, c => v == c
  | none, _ => false

/-- Module-reducible check whether `lm` is `LeakModel.traced`. -/
@[expose] def isTracedLeak : LeakModel → Bool
  | .traced => true
  | .erased => false

/-- Algebraic simplifications for `CorePureOp.select ty`. -/
@[expose] def simplifySelect (st : List Fact) (ty : Ty) (args : List VarId) : PureSimplifyResult :=
  match args with
  | [c, t, f] =>
      if t == f && Fact.isKnownTy st t ty then .alias t
      else match resolveConstBool? st c with
        | some true => if Fact.isKnownTy st t ty then .alias t else .keep
        | some false => if Fact.isKnownTy st f ty then .alias f else .keep
        | none => .keep
  | _ => .keep

/-- Constant folding and double-negation elimination for `CorePureOp.boolNot`. -/
@[expose] def simplifyBoolNot (st : List Fact) (args : List VarId) : PureSimplifyResult :=
  match args with
  | [x] =>
      match resolveConstBool? st x with
      | some b => .replace (.constBool (!b)) []
      | none =>
          match Fact.resolvePureOp? st x with
          | some (.boolNot, [y]) =>
              if Fact.isKnownTy st y .bool then .alias (Fact.resolveAlias st y) else .keep
          | _ => .keep
  | _ => .keep

/-- Constant folding and algebraic identities for `CorePureOp.boolAnd`. -/
@[expose] def simplifyBoolAnd (st : List Fact) (args : List VarId) : PureSimplifyResult :=
  match args with
  | [x, y] =>
      match resolveConstBool? st x, resolveConstBool? st y with
      | some a, some b => .replace (.constBool (a && b)) []
      | some false, _ | _, some false => .replace (.constBool false) []
      | some true, none => if Fact.isKnownTy st y .bool then .alias y else .keep
      | none, some true => if Fact.isKnownTy st x .bool then .alias x else .keep
      | none, none => if x == y && Fact.isKnownTy st x .bool then .alias x else .keep
  | _ => .keep

/-- Constant folding and algebraic identities for `CorePureOp.boolOr`. -/
@[expose] def simplifyBoolOr (st : List Fact) (args : List VarId) : PureSimplifyResult :=
  match args with
  | [x, y] =>
      match resolveConstBool? st x, resolveConstBool? st y with
      | some a, some b => .replace (.constBool (a || b)) []
      | some true, _ | _, some true => .replace (.constBool true) []
      | some false, none => if Fact.isKnownTy st y .bool then .alias y else .keep
      | none, some false => if Fact.isKnownTy st x .bool then .alias x else .keep
      | none, none => if x == y && Fact.isKnownTy st x .bool then .alias x else .keep
  | _ => .keep

/-- Constant folding and algebraic identities for `CorePureOp.boolXor`. -/
@[expose] def simplifyBoolXor (st : List Fact) (args : List VarId) : PureSimplifyResult :=
  match args with
  | [x, y] =>
      match resolveConstBool? st x, resolveConstBool? st y with
      | some a, some b => .replace (.constBool (a != b)) []
      | some false, none => if Fact.isKnownTy st y .bool then .alias y else .keep
      | none, some false => if Fact.isKnownTy st x .bool then .alias x else .keep
      | some true, none => .replace .boolNot [y]
      | none, some true => .replace .boolNot [x]
      | none, none => if x == y then .replace (.constBool false) [] else .keep
  | _ => .keep

/-- Algebraic identities on non-dividing integer binary operators (`add`, `sub`, `xor`, `and`,
    `or`, `mul`). -/
@[expose] def simplifyBinOpAlg (st : List Fact) (bop : BinOp) (w : W)
    (x y : VarId) : PureSimplifyResult :=
  let cx := resolveConstInt? st w x
  let cy := resolveConstInt? st w y
  let zero : BitVec w.bits := 0#w.bits
  let one : BitVec w.bits := 1#w.bits
  match bop with
  | .add =>
      if isSomeBv cy zero && Fact.isKnownTy st x (.int w) then .alias x
      else if isSomeBv cx zero && Fact.isKnownTy st y (.int w) then .alias y
      else .keep
  | .sub =>
      if x == y then .replace (.const w zero) []
      else if isSomeBv cy zero && Fact.isKnownTy st x (.int w) then .alias x
      else .keep
  | .xor =>
      if x == y then .replace (.const w zero) []
      else if isSomeBv cy zero && Fact.isKnownTy st x (.int w) then .alias x
      else if isSomeBv cx zero && Fact.isKnownTy st y (.int w) then .alias y
      else .keep
  | .and =>
      if isSomeBv cx zero || isSomeBv cy zero then .replace (.const w zero) []
      else if x == y && Fact.isKnownTy st x (.int w) then .alias x
      else .keep
  | .or =>
      if isSomeBv cy zero && Fact.isKnownTy st x (.int w) then .alias x
      else if isSomeBv cx zero && Fact.isKnownTy st y (.int w) then .alias y
      else if x == y && Fact.isKnownTy st x (.int w) then .alias x
      else .keep
  | .mul =>
      if isSomeBv cx zero || isSomeBv cy zero then .replace (.const w zero) []
      else if isSomeBv cy one && Fact.isKnownTy st x (.int w) then .alias x
      else if isSomeBv cx one && Fact.isKnownTy st y (.int w) then .alias y
      else .keep
  | _ => .keep

/-- Constant folding and algebraic identities for `CorePureOp.bin bop w`.
    In `.traced` mode, division/remainder operators (`bop.isDiv = true`) are kept untouched so
    their `LeakEvent.divOp` observation is preserved. -/
@[expose] def simplifyBinOp (lm : LeakModel) (st : List Fact) (bop : BinOp) (w : W)
    (args : List VarId) : PureSimplifyResult :=
  if bop.isDiv && isTracedLeak lm then .keep
  else match args with
    | [x, y] =>
        match resolveConstInt? st w x, resolveConstInt? st w y with
        | some a, some b => .replace (.const w (evalBinOp bop w a b)) []
        | _, _ => simplifyBinOpAlg st bop w x y
    | _ => .keep

/-- Constant folding and involution identities (`-(-y)`, `~~~(~~~y)`) for `CorePureOp.un uop w`. -/
@[expose] def simplifyUnOp (st : List Fact) (uop : UnOp) (w : W)
    (args : List VarId) : PureSimplifyResult :=
  match args with
  | [x] =>
      match resolveConstInt? st w x with
      | some a => .replace (.const w (evalUnOp uop w a)) []
      | none =>
          match uop, Fact.resolvePureOp? st x with
          | .neg, some (.un .neg w', [y])
          | .not, some (.un .not w', [y]) =>
              if w' == w && Fact.isKnownTy st y (.int w) then
                .alias (Fact.resolveAlias st y)
              else .keep
          | _, _ => .keep
  | _ => .keep

/-- Main algebraic simplification and constant-folding dispatcher for a `.pure pop args` op. -/
@[expose] def simplifyPure (lm : LeakModel) (st : List Fact) (pop : CorePureOp)
    (args : List VarId) : PureSimplifyResult :=
  match pop with
  | .select ty => simplifySelect st ty args
  | .boolNot => simplifyBoolNot st args
  | .boolAnd => simplifyBoolAnd st args
  | .boolOr => simplifyBoolOr st args
  | .boolXor => simplifyBoolXor st args
  | .bin bop w => simplifyBinOp lm st bop w args
  | .un uop w => simplifyUnOp st uop w args
  | .cmp p w =>
      match args with
      | [x, y] =>
          match resolveConstInt? st w x, resolveConstInt? st w y with
          | some a, some b => .replace (.constBool (evalCmpPred p w a b)) []
          | _, _ => .keep
      | _ => .keep
  | .zext src dst =>
      match args with
      | [x] => match resolveConstInt? st src x with
        | some a => .replace (.const dst (a.zeroExtend dst.bits)) []
        | none => .keep
      | _ => .keep
  | .sext src dst =>
      match args with
      | [x] => match resolveConstInt? st src x with
        | some a => .replace (.const dst (a.signExtend dst.bits)) []
        | none => .keep
      | _ => .keep
  | .trunc src dst =>
      match args with
      | [x] => match resolveConstInt? st src x with
        | some a => .replace (.const dst (a.truncate dst.bits)) []
        | none => .keep
      | _ => .keep
  | _ => .keep

/-- Single-op state transition for `algebraicPass`. -/
@[expose] def stepAlgebraic (lm : LeakModel) (st : List Fact) (op : Op) : Op × List Fact :=
  let op1 := opMapVars (Fact.resolveAlias st) op
  match op1 with
  | .pure pop args =>
      match simplifyPure lm st pop args with
      | .replace pop' args' => (.pure pop' args', .pureOp pop' args' :: st)
      | .alias target => (op1, .aliasOf target :: st)
      | .keep => (op1, .pureOp pop args :: st)
  | _ => (op1, Fact.stepOp st op1)

/-- Leakage-safe algebraic simplification and constant-folding pass over `V4Fn`. -/
@[expose] def algebraicPass (lm : LeakModel) (fn : V4Fn) : V4Fn :=
  rewriteFnWithFacts (stepAlgebraic lm) (fun st t => termMapVars (Fact.resolveAlias st) t) fn

/-! ## 2. Value & Constant-Lookup Soundness Helpers -/

private theorem argAt_envGetList_0 (env : List Val) (x : VarId) (rest : List VarId) :
    argAt (envGetList env (x :: rest)) 0 = envGet env x := rfl

private theorem argAt_envGetList_1 (env : List Val) (x y : VarId) (rest : List VarId) :
    argAt (envGetList env (x :: y :: rest)) 1 = envGet env y := rfl

private theorem argAt_envGetList_2 (env : List Val) (x y z : VarId) (rest : List VarId) :
    argAt (envGetList env (x :: y :: z :: rest)) 2 = envGet env z := rfl

private theorem val_eq_int_asInt {v : Val} {w : W} (h : v.ty = .int w) :
    v = .int w (v.asInt w) := by
  cases v with
  | int w' x => simp only [Val.ty, Ty.int.injEq] at h; subst h; simp [Val.asInt]
  | _ => simp [Val.ty] at h

private theorem val_eq_bool_asBool {v : Val} (h : v.ty = .bool) : v = .bool v.asBool := by
  cases v with | bool _ => rfl | _ => simp [Val.ty] at h

private theorem resolveConstBool_eq {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {v : VarId} {b : Bool}
    (h : resolveConstBool? st v = some b) : envGet env v = .bool b := by
  unfold resolveConstBool? at h
  cases hRes : Fact.resolvePureOp? st v with
  | none => simp [hRes] at h
  | some p =>
      rw [hRes] at h; rcases p with ⟨pop, args⟩
      cases pop <;> try (simp at h)
      cases args with
      | nil => simp only [Option.some.injEq] at h; subst h
               simpa [evalCorePureOp] using hv.resolvePureOp_eq hRes
      | cons _ _ => simp at h

private theorem isSomeBv_eq_true {n : Nat} {o : Option (BitVec n)} {c : BitVec n}
    (h : isSomeBv o c = true) : o = some c := by
  cases o with
  | none => simp [isSomeBv] at h
  | some v => simp only [isSomeBv, beq_iff_eq] at h; subst h; rfl

private theorem resolveConstInt_eq {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {w : W} {v : VarId} {c : BitVec w.bits}
    (h : resolveConstInt? st w v = some c) : envGet env v = .int w c := by
  unfold resolveConstInt? at h
  cases hRes : Fact.resolvePureOp? st v with
  | none => simp [hRes] at h
  | some p =>
      rw [hRes] at h; rcases p with ⟨pop, args⟩
      cases pop <;> try (simp at h)
      cases args with
      | nil =>
          dsimp only at h
          rcases castBv?_eq_some h with ⟨rfl, rfl⟩
          simpa [evalCorePureOp] using hv.resolvePureOp_eq hRes
      | cons _ _ => simp at h

private theorem resolveConstInt_asInt {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {w : W} {v : VarId} {c : BitVec w.bits}
    (h : resolveConstInt? st w v = some c) : (envGet env v).asInt w = c := by
  rw [resolveConstInt_eq hv h, Val.asInt_int]

private def PureResultSound (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (lm : LeakModel) (env : List Val)
    (pop : CorePureOp) (args : List VarId) : PureSimplifyResult → Prop
  | .replace pop' args' =>
      (pop.isDiv = false ∨ lm = .erased) ∧ pop'.isDiv = false ∧
      evalCorePureOp symAddr ab tls pop' (envGetList env args') =
        evalCorePureOp symAddr ab tls pop (envGetList env args)
  | .alias target =>
      evalCorePureOp symAddr ab tls pop (envGetList env args) = envGet env target
  | .keep => True

/-! ## 3. Per-Category Soundness Proofs -/

private theorem evalSelect_same {symAddr ab tls} {ty : Ty} {c v : Val} (h : v.ty = ty) :
    evalCorePureOp symAddr ab tls (.select ty) [c, v, v] = v := by
  cases c with
  | bool b => cases b <;> simp [evalCorePureOp, argAt, h]
  | _ => simp [evalCorePureOp, argAt, h]

private theorem simplifySelect_sound {symAddr ab tls lm} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) (ty : Ty) (args : List VarId) :
    PureResultSound symAddr ab tls lm env (.select ty) args (simplifySelect st ty args) := by
  unfold simplifySelect
  rcases args with _ | ⟨c, _ | ⟨t, _ | ⟨f, _ | _⟩⟩⟩ <;> try trivial
  dsimp only; split
  · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hty⟩; exact evalSelect_same (hv.isKnownTy_eq hty)
  · cases hc : resolveConstBool? st c with
    | none => trivial
    | some b =>
        have hcb := resolveConstBool_eq hv hc
        cases b <;> (dsimp only; split)
        · rename_i hty; simp only [PureResultSound, evalCorePureOp, argAt_envGetList_0,
            argAt_envGetList_2, hcb, Val.asBool, Bool.false_eq_true, ↓reduceIte,
            hv.isKnownTy_eq hty]
        · trivial
        · rename_i hty; simp only [PureResultSound, evalCorePureOp, argAt_envGetList_0,
            argAt_envGetList_1, hcb, Val.asBool, ↓reduceIte, hv.isKnownTy_eq hty]
        · trivial

private theorem simplifyBoolNot_sound {symAddr ab tls lm} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) (args : List VarId) :
    PureResultSound symAddr ab tls lm env .boolNot args (simplifyBoolNot st args) := by
  unfold simplifyBoolNot
  rcases args with _ | ⟨x, _ | _⟩ <;> try trivial
  dsimp only
  cases hx : resolveConstBool? st x with
  | some b =>
      refine ⟨Or.inl rfl, rfl, ?_⟩
      simp only [evalCorePureOp, argAt_envGetList_0, resolveConstBool_eq hv hx, Val.asBool]
  | none =>
      dsimp only
      cases hRes : Fact.resolvePureOp? st x with
      | none => trivial
      | some p =>
          rcases p with ⟨pop, ys⟩; cases pop <;> try trivial
          rcases ys with _ | ⟨y, _ | _⟩ <;> try trivial
          dsimp only; split
          · rename_i hty
            have hEq := hv.resolvePureOp_eq hRes
            simp only [evalCorePureOp, argAt_envGetList_0] at hEq
            simp only [PureResultSound, evalCorePureOp, argAt_envGetList_0, hEq, Val.asBool,
              Bool.not_not, hv.resolveAlias_eq y]
            exact (val_eq_bool_asBool (hv.isKnownTy_eq hty)).symm
          · trivial

private theorem simplifyBoolAnd_sound {symAddr ab tls lm} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) (args : List VarId) :
    PureResultSound symAddr ab tls lm env .boolAnd args (simplifyBoolAnd st args) := by
  unfold simplifyBoolAnd
  rcases args with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try trivial
  dsimp only
  cases hx : resolveConstBool? st x with
  | some a =>
      have hxa := resolveConstBool_eq hv hx
      cases hy : resolveConstBool? st y with
      | some b => refine ⟨Or.inl rfl, rfl, ?_⟩
                  simp only [evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1, hxa,
                    resolveConstBool_eq hv hy, Val.asBool]
      | none =>
          cases a with
          | false => refine ⟨Or.inl rfl, rfl, ?_⟩
                     simp only [evalCorePureOp, argAt_envGetList_0, hxa, Val.asBool, Bool.false_and]
          | true =>
              dsimp only; split
              · rename_i hty
                simp only [PureResultSound, evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1,
                  hxa, Val.asBool, Bool.true_and]
                exact (val_eq_bool_asBool (hv.isKnownTy_eq hty)).symm
              · trivial
  | none =>
      cases hy : resolveConstBool? st y with
      | some b =>
          have hyb := resolveConstBool_eq hv hy
          cases b with
          | false => refine ⟨Or.inl rfl, rfl, ?_⟩
                     simp only [evalCorePureOp, argAt_envGetList_1, hyb, Val.asBool, Bool.and_false]
          | true =>
              dsimp only; split
              · rename_i hty
                simp only [PureResultSound, evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1,
                  hyb, Val.asBool, Bool.and_true]
                exact (val_eq_bool_asBool (hv.isKnownTy_eq hty)).symm
              · trivial
      | none =>
          dsimp only; split
          · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨rfl, hty⟩
            simp only [PureResultSound, evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1,
              Bool.and_self]
            exact (val_eq_bool_asBool (hv.isKnownTy_eq hty)).symm
          · trivial

private theorem simplifyBoolOr_sound {symAddr ab tls lm} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) (args : List VarId) :
    PureResultSound symAddr ab tls lm env .boolOr args (simplifyBoolOr st args) := by
  unfold simplifyBoolOr
  rcases args with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try trivial
  dsimp only
  cases hx : resolveConstBool? st x with
  | some a =>
      have hxa := resolveConstBool_eq hv hx
      cases hy : resolveConstBool? st y with
      | some b => refine ⟨Or.inl rfl, rfl, ?_⟩
                  simp only [evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1, hxa,
                    resolveConstBool_eq hv hy, Val.asBool]
      | none =>
          cases a with
          | true => refine ⟨Or.inl rfl, rfl, ?_⟩
                    simp only [evalCorePureOp, argAt_envGetList_0, hxa, Val.asBool, Bool.true_or]
          | false =>
              dsimp only; split
              · rename_i hty
                simp only [PureResultSound, evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1,
                  hxa, Val.asBool, Bool.false_or]
                exact (val_eq_bool_asBool (hv.isKnownTy_eq hty)).symm
              · trivial
  | none =>
      cases hy : resolveConstBool? st y with
      | some b =>
          have hyb := resolveConstBool_eq hv hy
          cases b with
          | true => refine ⟨Or.inl rfl, rfl, ?_⟩
                    simp only [evalCorePureOp, argAt_envGetList_1, hyb, Val.asBool, Bool.or_true]
          | false =>
              dsimp only; split
              · rename_i hty
                simp only [PureResultSound, evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1,
                  hyb, Val.asBool, Bool.or_false]
                exact (val_eq_bool_asBool (hv.isKnownTy_eq hty)).symm
              · trivial
      | none =>
          dsimp only; split
          · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨rfl, hty⟩
            simp only [PureResultSound, evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1,
              Bool.or_self]
            exact (val_eq_bool_asBool (hv.isKnownTy_eq hty)).symm
          · trivial

private theorem simplifyBoolXor_sound {symAddr ab tls lm} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) (args : List VarId) :
    PureResultSound symAddr ab tls lm env .boolXor args (simplifyBoolXor st args) := by
  unfold simplifyBoolXor
  rcases args with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try trivial
  dsimp only
  cases hx : resolveConstBool? st x with
  | some a =>
      have hxa := resolveConstBool_eq hv hx
      cases hy : resolveConstBool? st y with
      | some b => refine ⟨Or.inl rfl, rfl, ?_⟩
                  simp only [evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1, hxa,
                    resolveConstBool_eq hv hy, Val.asBool]
      | none =>
          cases a with
          | true => refine ⟨Or.inl rfl, rfl, ?_⟩
                    simp only [evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1, hxa,
                      Val.asBool, Bool.true_bne]
          | false =>
              dsimp only; split
              · rename_i hty
                simp only [PureResultSound, evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1,
                  hxa, Val.asBool, Bool.false_bne]
                exact (val_eq_bool_asBool (hv.isKnownTy_eq hty)).symm
              · trivial
  | none =>
      cases hy : resolveConstBool? st y with
      | some b =>
          have hyb := resolveConstBool_eq hv hy
          cases b with
          | true => refine ⟨Or.inl rfl, rfl, ?_⟩
                    simp only [evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1, hyb,
                      Val.asBool, Bool.bne_true]
          | false =>
              dsimp only; split
              · rename_i hty
                simp only [PureResultSound, evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1,
                  hyb, Val.asBool, Bool.bne_false]
                exact (val_eq_bool_asBool (hv.isKnownTy_eq hty)).symm
              · trivial
      | none =>
          dsimp only; split
          · rename_i hxy; simp only [beq_iff_eq] at hxy; subst hxy
            refine ⟨Or.inl rfl, rfl, ?_⟩
            simp only [evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1, bne_self_eq_false]
          · trivial

private theorem simplifyBinOpAlg_sound {symAddr ab tls lm} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) (bop : BinOp) (w : W) (x y : VarId) :
    PureResultSound symAddr ab tls lm env (.bin bop w) [x, y] (simplifyBinOpAlg st bop w x y) := by
  cases bop <;> simp only [simplifyBinOpAlg] <;> try trivial
  · split
    · rename_i h; simp only [Bool.and_eq_true] at h; rcases h with ⟨hy0, hty⟩
      simp only [PureResultSound, evalCorePureOp, evalBinOp, argAt_envGetList_0, argAt_envGetList_1,
        resolveConstInt_asInt hv (isSomeBv_eq_true hy0), BitVec.add_zero]
      exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
    · split
      · rename_i h; simp only [Bool.and_eq_true] at h; rcases h with ⟨hx0, hty⟩
        simp only [PureResultSound, evalCorePureOp, evalBinOp, argAt_envGetList_0,
          argAt_envGetList_1, resolveConstInt_asInt hv (isSomeBv_eq_true hx0), BitVec.zero_add]
        exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
      · trivial
  · split
    · rename_i hxy; simp only [beq_iff_eq] at hxy; subst hxy; refine ⟨Or.inl rfl, rfl, ?_⟩
      simp only [evalCorePureOp, evalBinOp, argAt_envGetList_0, argAt_envGetList_1, BitVec.sub_self]
    · split
      · rename_i h; simp only [Bool.and_eq_true] at h; rcases h with ⟨hy0, hty⟩
        simp only [PureResultSound, evalCorePureOp, evalBinOp, argAt_envGetList_0,
          argAt_envGetList_1, resolveConstInt_asInt hv (isSomeBv_eq_true hy0), BitVec.sub_zero]
        exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
      · trivial
  · split
    · rename_i h; simp only [Bool.or_eq_true] at h; refine ⟨Or.inl rfl, rfl, ?_⟩
      rcases h with hx0 | hy0
      · simp only [evalCorePureOp, evalBinOp, argAt_envGetList_0,
          resolveConstInt_asInt hv (isSomeBv_eq_true hx0), BitVec.zero_mul]
      · simp only [evalCorePureOp, evalBinOp, argAt_envGetList_1,
          resolveConstInt_asInt hv (isSomeBv_eq_true hy0), BitVec.mul_zero]
    · split
      · rename_i h; simp only [Bool.and_eq_true] at h; rcases h with ⟨hy1, hty⟩
        simp only [PureResultSound, evalCorePureOp, evalBinOp, argAt_envGetList_0,
          argAt_envGetList_1, resolveConstInt_asInt hv (isSomeBv_eq_true hy1), BitVec.mul_one]
        exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
      · split
        · rename_i h; simp only [Bool.and_eq_true] at h; rcases h with ⟨hx1, hty⟩
          simp only [PureResultSound, evalCorePureOp, evalBinOp, argAt_envGetList_0,
            argAt_envGetList_1, resolveConstInt_asInt hv (isSomeBv_eq_true hx1), BitVec.one_mul]
          exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
        · trivial
  · split
    · rename_i h; simp only [Bool.or_eq_true] at h; refine ⟨Or.inl rfl, rfl, ?_⟩
      rcases h with hx0 | hy0
      · simp only [evalCorePureOp, evalBinOp, argAt_envGetList_0,
          resolveConstInt_asInt hv (isSomeBv_eq_true hx0), BitVec.zero_and]
      · simp only [evalCorePureOp, evalBinOp, argAt_envGetList_1,
          resolveConstInt_asInt hv (isSomeBv_eq_true hy0), BitVec.and_zero]
    · split
      · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hty⟩
        simp only [PureResultSound, evalCorePureOp, evalBinOp, argAt_envGetList_0,
          argAt_envGetList_1, BitVec.and_self]
        exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
      · trivial
  · split
    · rename_i h; simp only [Bool.and_eq_true] at h; rcases h with ⟨hy0, hty⟩
      simp only [PureResultSound, evalCorePureOp, evalBinOp, argAt_envGetList_0, argAt_envGetList_1,
        resolveConstInt_asInt hv (isSomeBv_eq_true hy0), BitVec.or_zero]
      exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
    · split
      · rename_i h; simp only [Bool.and_eq_true] at h; rcases h with ⟨hx0, hty⟩
        simp only [PureResultSound, evalCorePureOp, evalBinOp, argAt_envGetList_0,
          argAt_envGetList_1, resolveConstInt_asInt hv (isSomeBv_eq_true hx0), BitVec.zero_or]
        exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
      · split
        · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, hty⟩
          simp only [PureResultSound, evalCorePureOp, evalBinOp, argAt_envGetList_0,
            argAt_envGetList_1, BitVec.or_self]
          exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
        · trivial
  · split
    · rename_i hxy; simp only [beq_iff_eq] at hxy; subst hxy; refine ⟨Or.inl rfl, rfl, ?_⟩
      simp only [evalCorePureOp, evalBinOp, argAt_envGetList_0, argAt_envGetList_1, BitVec.xor_self]
    · split
      · rename_i h; simp only [Bool.and_eq_true] at h; rcases h with ⟨hy0, hty⟩
        simp only [PureResultSound, evalCorePureOp, evalBinOp, argAt_envGetList_0,
          argAt_envGetList_1, resolveConstInt_asInt hv (isSomeBv_eq_true hy0), BitVec.xor_zero]
        exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
      · split
        · rename_i h; simp only [Bool.and_eq_true] at h; rcases h with ⟨hx0, hty⟩
          simp only [PureResultSound, evalCorePureOp, evalBinOp, argAt_envGetList_0,
            argAt_envGetList_1, resolveConstInt_asInt hv (isSomeBv_eq_true hx0), BitVec.zero_xor]
          exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
        · trivial

private theorem simplifyBinOp_sound {symAddr ab tls} {lm : LeakModel} {st : List Fact}
    {env : List Val} (hv : FactValid symAddr ab tls st env) (bop : BinOp) (w : W)
    (args : List VarId) :
    PureResultSound symAddr ab tls lm env (.bin bop w) args (simplifyBinOp lm st bop w args) := by
  unfold simplifyBinOp
  split
  · trivial
  · rename_i hGuard
    have hNoLeak : bop.isDiv = false ∨ lm = .erased := by
      cases hDiv : bop.isDiv <;> cases lm <;> simp_all [isTracedLeak]
    rcases args with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try trivial
    dsimp only
    cases hcx : resolveConstInt? st w x with
    | some a =>
        cases hcy : resolveConstInt? st w y with
        | some b =>
            refine ⟨hNoLeak, rfl, ?_⟩
            simp only [evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1,
              resolveConstInt_asInt hv hcx, resolveConstInt_asInt hv hcy]
        | none => exact simplifyBinOpAlg_sound hv bop w x y
    | none => exact simplifyBinOpAlg_sound hv bop w x y

private theorem simplifyUnOp_sound {symAddr ab tls lm} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) (uop : UnOp) (w : W) (args : List VarId) :
    PureResultSound symAddr ab tls lm env (.un uop w) args (simplifyUnOp st uop w args) := by
  unfold simplifyUnOp
  rcases args with _ | ⟨x, _ | _⟩ <;> try trivial
  dsimp only
  cases hx : resolveConstInt? st w x with
  | some a =>
      refine ⟨Or.inl rfl, rfl, ?_⟩
      simp only [evalCorePureOp, argAt_envGetList_0, resolveConstInt_asInt hv hx]
  | none =>
      dsimp only
      cases uop <;> try trivial
      all_goals
        cases hRes : Fact.resolvePureOp? st x with
        | none => trivial
        | some p =>
            rcases p with ⟨pop, ys⟩; cases pop <;> try trivial
            rename_i uop' w'; cases uop' <;> try trivial
            rcases ys with _ | ⟨y, _ | _⟩ <;> try trivial
            dsimp only; split
            · rename_i h; simp only [Bool.and_eq_true, w_beq_eq_true_iff] at h
              rcases h with ⟨rfl, hty⟩
              have hEq := hv.resolvePureOp_eq hRes
              simp only [evalCorePureOp, evalUnOp, argAt_envGetList_0] at hEq
              simp only [PureResultSound, evalCorePureOp, evalUnOp, argAt_envGetList_0, hEq,
                Val.asInt_int, BitVec.neg_neg, BitVec.not_not, hv.resolveAlias_eq y]
              exact (val_eq_int_asInt (hv.isKnownTy_eq hty)).symm
            · trivial

private theorem simplifyPure_sound {symAddr ab tls} {lm : LeakModel} {st : List Fact}
    {env : List Val} (hv : FactValid symAddr ab tls st env)
    (pop : CorePureOp) (args : List VarId) :
    PureResultSound symAddr ab tls lm env pop args (simplifyPure lm st pop args) := by
  cases pop with
  | select ty => exact simplifySelect_sound hv ty args
  | boolNot => exact simplifyBoolNot_sound hv args
  | boolAnd => exact simplifyBoolAnd_sound hv args
  | boolOr => exact simplifyBoolOr_sound hv args
  | boolXor => exact simplifyBoolXor_sound hv args
  | bin bop w => exact simplifyBinOp_sound hv bop w args
  | un uop w => exact simplifyUnOp_sound hv uop w args
  | cmp p w =>
      unfold simplifyPure; rcases args with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try trivial
      dsimp only
      cases hx : resolveConstInt? st w x with
      | none => trivial
      | some a => cases hy : resolveConstInt? st w y with
        | none => trivial
        | some b => refine ⟨Or.inl rfl, rfl, ?_⟩
                    simp only [evalCorePureOp, argAt_envGetList_0, argAt_envGetList_1,
                      resolveConstInt_asInt hv hx, resolveConstInt_asInt hv hy]
  | zext src dst | sext src dst | trunc src dst =>
      unfold simplifyPure; rcases args with _ | ⟨x, _ | _⟩ <;> try trivial
      dsimp only
      cases hx : resolveConstInt? st src x with
      | none => trivial
      | some a => refine ⟨Or.inl rfl, rfl, ?_⟩
                  simp only [evalCorePureOp, argAt_envGetList_0, resolveConstInt_asInt hv hx]
  | _ => trivial

/-! ## 4. WP Refinement Soundness (`algebraicPass_refines`) -/

private theorem wpOp_pure_of_isDiv_false {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val) (k : List Val → Prop_)
    (hDiv : pop.isDiv = false) :
    wpOp A lm envCtx cfg ab onExit (.pure pop args) env k =
      k (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) := by
  cases pop with
  | bin bop w => simp only [CorePureOp.isDiv] at hDiv; simp [wpOp, hDiv]
  | _ => rfl

private theorem wpOp_pure_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val) (k : List Val → Prop_) :
    wpOp A .erased envCtx cfg ab onExit (.pure pop args) env k =
      k (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) := by
  cases pop with
  | bin bop w =>
      simp only [wpOp]
      split
      · rw [A.emitLeak_erased, A.logic.emp_sepConj]
      · rfl
  | _ => rfl

private theorem stepAlgebraic_sound {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (st : List Fact) (op : Op) (env : List Val) (k1 k2 : List Val → Prop_)
    (hValid : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env)
    (hk : ∀ env',
      FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) (stepAlgebraic lm st op).2 env' →
      A.logic.Entails (k1 env') (k2 env')) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit (stepAlgebraic lm st op).1 env k1)
      (wpOp A lm envCtx cfg ab onExit op env k2) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  rw [← wpOp_mapVars_eq A lm envCtx cfg ab onExit (Fact.resolveAlias st) op env k2
      hValid.resolveAlias_eq]
  cases op with
  | pure pop args0 =>
      simp only [stepAlgebraic, opMapVars] at hk ⊢
      have hSound := simplifyPure_sound (lm := lm) hValid pop (args0.map (Fact.resolveAlias st))
      cases hSimp : simplifyPure lm st pop (args0.map (Fact.resolveAlias st)) with
      | replace pop' args' =>
          rw [hSimp] at hSound hk
          rcases hSound with ⟨hNoLeak, hPop', hVal⟩
          have hv' : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg)
              (.pureOp pop' args' :: st)
              (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop'
                (envGetList env args') :: env) :=
            FactValid.cons rfl hValid
          have hk' := hk _ hv'
          rw [wpOp_pure_of_isDiv_false A lm envCtx cfg ab onExit pop' args' env k1 hPop']
          rcases hNoLeak with hPopDiv | rfl
          · rw [wpOp_pure_of_isDiv_false A lm envCtx cfg ab onExit pop _ env k2 hPopDiv, ← hVal]
            exact hk'
          · rw [wpOp_pure_erased_eq A envCtx cfg ab onExit pop _ env k2, ← hVal]
            exact hk'
      | alias target =>
          rw [hSimp] at hSound hk
          have hv' : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg)
              (.aliasOf target :: st)
              (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop
                (envGetList env (args0.map (Fact.resolveAlias st))) :: env) :=
            FactValid.cons hSound hValid
          simp only [wpOp]
          cases pop with
          | bin bop w =>
              simp only; split
              · exact IpmLogic.sepConj_mono_right _ (hk _ hv')
              · exact hk _ hv'
          | _ => exact hk _ hv'
      | keep =>
          rw [hSimp] at hk
          exact wpOp_stepFact_preserve A lm envCtx cfg ab onExit
            (.pure pop (args0.map (Fact.resolveAlias st))) st env k1 k2 hValid hk
  | _ =>
      simp only [stepAlgebraic, opMapVars] at hk ⊢
      exact wpOp_stepFact_preserve A lm envCtx cfg ab onExit _ st env k1 k2 hValid hk

/-- `algebraicPass` refines the original `V4Fn` in both `.erased` and `.traced` leakage modes. -/
theorem algebraicPass_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefines A lm ctx hPers (algebraicPass lm fn) fn := by
  refine rewriteFnWithFacts_refines A lm ctx hPers
    (stepAlgebraic lm) (fun st t => termMapVars (Fact.resolveAlias st) t) ?_ ?_ fn
  · intro envCtx cfg ab onExit st op env k1 k2 hValid hk
    exact stepAlgebraic_sound A lm envCtx cfg ab onExit st op env k1 k2 hValid hk
  · intro envCtx cfg ab blkId jump post tailPost st t env hValid
    rw [wpTerm_mapVars_eq A lm envCtx blkId jump post tailPost (Fact.resolveAlias st) t env
      hValid.resolveAlias_eq]
    exact A.logic.entails_refl _

/-- Total-correctness refinement (`FnRefinesTerm`) for `algebraicPass` in both `.erased` and
    `.traced` leakage modes. -/
theorem algebraicPass_refines_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers (algebraicPass lm fn) fn := by
  refine rewriteFnWithFacts_refines_term A lm ctx hPers
    (stepAlgebraic lm) (fun st t => termMapVars (Fact.resolveAlias st) t) ?_ ?_ fn
  · intro envCtx cfg ab onExit st op env k1 k2 hValid hk
    exact stepAlgebraic_sound A lm envCtx cfg ab onExit st op env k1 k2 hValid hk
  · intro envCtx cfg ab blkId jump post tailPost st t env hValid
    rw [wpTerm_mapVars_eq A lm envCtx blkId jump post tailPost (Fact.resolveAlias st) t env
      hValid.resolveAlias_eq]
    exact A.logic.entails_refl _

/-- Partial-correctness refinement (`FnRefinesPartial`) for `algebraicPass` in both `.erased` and
    `.traced` leakage modes. -/
theorem algebraicPass_refines_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers (algebraicPass lm fn) fn := by
  refine rewriteFnWithFacts_refines_partial A lm ctx hPers
    (stepAlgebraic lm) (fun st t => termMapVars (Fact.resolveAlias st) t) ?_ ?_ fn
  · intro envCtx cfg ab onExit st op env k1 k2 hValid hk
    exact stepAlgebraic_sound A lm envCtx cfg ab onExit st op env k1 k2 hValid hk
  · intro envCtx cfg ab blkId jump post tailPost st t env hValid
    rw [wpTerm_mapVars_eq A lm envCtx blkId jump post tailPost (Fact.resolveAlias st) t env
      hValid.resolveAlias_eq]
    exact A.logic.entails_refl _

end ProofLib.V4.L2
