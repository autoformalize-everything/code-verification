/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L2.Base

/-!
# ProofLib V4 `L2` Exploded-Flag Fusion & Branch Simplification (`ProofLib.Core.V4.L2.ExplodedFlags`)

- **Layer / Role**: ISA-agnostic `L2` raising pass (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports).
- **Exports**:
  - `cmpPredInvert` and `evalCmpPred_invert`.
  - `explodedFlagsPass` and `explodedFlagsPass_refines` (sound in both `LeakModel.erased` and
    `LeakModel.traced`).
- **Rewrites**:
  - Reconstructs direct comparisons (`eq`, `ne`, `ult`, `ule`, `ugt`, `uge`, `slt`, `sle`, `sgt`,
    `sge`) from exploded boolean flag patterns (`boolNot`, `ovf .subU`, `sub == 0`, `ult || eq`,
    `slt || eq`, `uge && ne`, `sge && ne`, signed `N ^ V` via `(a - b <s 0) ^ ovf.subS`).
  - Eliminates double boolean negation via `Fact.aliasOf` when the inner value has known type
    `Ty.bool`.
  - Fuses fixed-polarity `adc`/`sbb` carry/borrow ops with constant `false` carry/borrow-in into
    plain `add`/`sub`/`ovf`/`cmp`.
  - Simplifies `Term.condBr` (identical targets, constant conditions, negated conditions) strictly in
    `LeakModel.erased` mode, preserving `LeakEvent.branch` verbatim in `LeakModel.traced` mode.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L2

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Comparison Predicate Inversion & Bit-Vector Algebraic Lemmas -/

/-- Logical negation of a scalar comparison predicate. -/
@[expose] def cmpPredInvert : CmpPred → CmpPred
  | .eq => .ne
  | .ne => .eq
  | .ult => .uge
  | .ule => .ugt
  | .ugt => .ule
  | .uge => .ult
  | .slt => .sge
  | .sle => .sgt
  | .sgt => .sle
  | .sge => .slt

/-- Negating `evalCmpPred p` equals evaluating `cmpPredInvert p`. -/
theorem evalCmpPred_invert (p : CmpPred) (w : W) (a b : BitVec w.bits) :
    (!evalCmpPred p w a b) = evalCmpPred (cmpPredInvert p) w a b := by
  cases p
  · rfl
  · simp [evalCmpPred, cmpPredInvert, bne]
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [evalCmpPred, cmpPredInvert, BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega

private theorem w_beq_iff (w1 w2 : W) : (w1 == w2) = true ↔ w1 = w2 := by
  cases w1 <;> cases w2 <;> decide

private theorem bv_beq_comm {n : Nat} (a b : BitVec n) : (a == b) = (b == a) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact eq_comm

private theorem bv_bne_comm {n : Nat} (a b : BitVec n) : (a != b) = (b != a) := by
  simp only [bne]; rw [bv_beq_comm]

private theorem bool_bne_comm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

private theorem sub_eq_zero_iff (w : W) (a b : BitVec w.bits) :
    (a - b == BitVec.ofNat w.bits 0) = (a == b) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  have ha := a.isLt; have hb := b.isLt
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; have h0 := congrArg BitVec.toNat h
    cases w <;> simp only [W.bits, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod] at ha hb h0 ⊢ <;> omega
  · intro h; subst h; apply BitVec.eq_of_toNat_eq
    cases w <;> simp only [W.bits, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod] at ha ⊢ <;> omega

private theorem ult_or_eq (w : W) (a b : BitVec w.bits) :
    (evalCmpPred .ult w a b || evalCmpPred .eq w a b) = evalCmpPred .ule w a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalCmpPred, Bool.or_eq_true, beq_iff_eq, BitVec.ult, BitVec.ule, decide_eq_true_eq]
  refine ⟨by rintro (h | rfl) <;> omega, fun h => ?_⟩
  by_cases heq : a.toNat = b.toNat
  · exact Or.inr (BitVec.eq_of_toNat_eq heq)
  · exact Or.inl (by omega)

private theorem slt_or_eq (w : W) (a b : BitVec w.bits) :
    (evalCmpPred .slt w a b || evalCmpPred .eq w a b) = evalCmpPred .sle w a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalCmpPred, Bool.or_eq_true, beq_iff_eq, BitVec.slt, BitVec.sle, decide_eq_true_eq]
  refine ⟨by rintro (h | rfl) <;> omega, fun h => ?_⟩
  by_cases heq : a.toInt = b.toInt
  · exact Or.inr (BitVec.eq_of_toInt_eq heq)
  · exact Or.inl (by omega)

private theorem uge_and_ne (w : W) (a b : BitVec w.bits) :
    (evalCmpPred .uge w a b && evalCmpPred .ne w a b) = evalCmpPred .ugt w a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalCmpPred, Bool.and_eq_true, bne_iff_ne, BitVec.ult, BitVec.ule, decide_eq_true_eq]
  refine ⟨fun ⟨hle, hne⟩ => ?_, fun hlt => ⟨by omega, fun h => by subst h; omega⟩⟩
  have : a.toNat ≠ b.toNat := fun h => hne (BitVec.eq_of_toNat_eq h); omega

private theorem sge_and_ne (w : W) (a b : BitVec w.bits) :
    (evalCmpPred .sge w a b && evalCmpPred .ne w a b) = evalCmpPred .sgt w a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalCmpPred, Bool.and_eq_true, bne_iff_ne, BitVec.slt, BitVec.sle, decide_eq_true_eq]
  refine ⟨fun ⟨hle, hne⟩ => ?_, fun hlt => ⟨by omega, fun h => by subst h; omega⟩⟩
  have : a.toInt ≠ b.toInt := fun h => hne (BitVec.eq_of_toInt_eq h); omega

private theorem sub_slt_zero_xor_subS (w : W) (a b : BitVec w.bits) :
    (evalCmpPred .slt w (a - b) (BitVec.ofNat w.bits 0) != evalOvfPred .subS w a b) =
      evalCmpPred .slt w a b := by
  have ha := a.isLt; have hb := b.isLt; have hsub := (a - b).isLt
  cases w <;>
    simp only [evalCmpPred, evalOvfPred, W.bits, BitVec.slt, BitVec.toInt_eq_toNat_cond,
      BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.zero_mod, bne] at ha hb hsub ⊢ <;>
    (apply Bool.eq_iff_iff.mpr; simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      decide_eq_decide, decide_eq_true_eq]; split <;> split <;> split <;> omega)

private theorem val_eq_bool_of_ty {v : Val} (h : v.ty = .bool) : v = .bool v.asBool := by
  cases v <;> simp [Val.ty, Val.asBool] at h ⊢

private theorem argAt0 (v : Val) (vs : List Val) : argAt (v :: vs) 0 = v := rfl
private theorem argAt1 (v0 v1 : Val) (vs : List Val) : argAt (v0 :: v1 :: vs) 1 = v1 := rfl
private theorem argAt2 (v0 v1 v2 : Val) (vs : List Val) : argAt (v0 :: v1 :: v2 :: vs) 2 = v2 := rfl

/-! ## 2. Pattern Matchers & `explodedFlagsPass` Definition -/

/-- Whether `v` resolves to the integer constant `0` of width `w`. -/
@[expose] def isConstZero (w : W) (st : List Fact) (v : VarId) : Bool :=
  match Fact.resolvePureOp? st v with
  | some (.const w' c, []) => (w' == w) && (c.toNat == 0)
  | _ => false

/-- Whether `v` resolves to `constBool false`. -/
@[expose] def isConstFalse (st : List Fact) (v : VarId) : Bool :=
  match Fact.resolvePureOp? st v with
  | some (.constBool false, []) => true
  | _ => false

/-- Match `v` as `bin .sub w [a, b]`. -/
@[expose] def matchSub? (w : W) (st : List Fact) (v : VarId) : Option (VarId × VarId) :=
  match Fact.resolvePureOp? st v with
  | some (.bin .sub w', [a, b]) => if w' == w then some (a, b) else none
  | _ => none

/-- Match `(x, y)` as `(sub a b, 0)` or `(0, sub a b)` at width `w`. -/
@[expose] def matchSubZeroPair? (w : W) (st : List Fact) (x y : VarId) : Option (VarId × VarId) :=
  match matchSub? w st x with
  | some (a, b) => if isConstZero w st y then some (a, b) else none
  | none => if isConstZero w st x then matchSub? w st y else none

/-- Match `v` as `cmp .slt w [d, z]` where `d = bin .sub w [a, b]` and `z = const w 0`. -/
@[expose] def matchSubSltZero? (st : List Fact) (v : VarId) : Option (W × VarId × VarId) :=
  match Fact.resolvePureOp? st v with
  | some (.cmp .slt w, [d, z]) =>
      if isConstZero w st z then
        (matchSub? w st d).map fun (a, b) => (w, a, b)
      else none
  | _ => none

/-- Whether `(w1, a1, b1)` and `(w2, a2, b2)` have equal width and equal unordered operand pair. -/
@[expose] def sameUnorderedPair (w1 w2 : W) (a1 b1 a2 b2 : VarId) : Bool :=
  w1 == w2 && ((a1 == a2 && b1 == b2) || (a1 == b2 && b1 == a2))

/-- Ordered helper matching `boolOr` of `ult`/`slt` and `eq` on matching operands. -/
@[expose] def matchOrCmpOrdered? (st : List Fact) (ltVar eqVar : VarId) :
    Option (CorePureOp × List VarId) :=
  match Fact.resolvePureOp? st ltVar, Fact.resolvePureOp? st eqVar with
  | some (.cmp .ult w1, [a1, b1]), some (.cmp .eq w2, [a2, b2]) =>
      if sameUnorderedPair w1 w2 a1 b1 a2 b2 then some (.cmp .ule w1, [a1, b1]) else none
  | some (.cmp .slt w1, [a1, b1]), some (.cmp .eq w2, [a2, b2]) =>
      if sameUnorderedPair w1 w2 a1 b1 a2 b2 then some (.cmp .sle w1, [a1, b1]) else none
  | _, _ => none

/-- Ordered helper matching `boolAnd` of `uge`/`sge` and `ne` on matching operands. -/
@[expose] def matchAndCmpOrdered? (st : List Fact) (geVar neVar : VarId) :
    Option (CorePureOp × List VarId) :=
  match Fact.resolvePureOp? st geVar, Fact.resolvePureOp? st neVar with
  | some (.cmp .uge w1, [a1, b1]), some (.cmp .ne w2, [a2, b2]) =>
      if sameUnorderedPair w1 w2 a1 b1 a2 b2 then some (.cmp .ugt w1, [a1, b1]) else none
  | some (.cmp .sge w1, [a1, b1]), some (.cmp .ne w2, [a2, b2]) =>
      if sameUnorderedPair w1 w2 a1 b1 a2 b2 then some (.cmp .sgt w1, [a1, b1]) else none
  | _, _ => none

/-- Ordered helper matching `boolXor` of `(a - b <s 0)` and `ovf .subS [a, b]`. -/
@[expose] def matchXorSltOrdered? (st : List Fact) (nVar vVar : VarId) :
    Option (CorePureOp × List VarId) :=
  match matchSubSltZero? st nVar, Fact.resolvePureOp? st vVar with
  | some (w1, a1, b1), some (.ovf .subS w2, [a2, b2]) =>
      if w1 == w2 && a1 == a2 && b1 == b2 then some (.cmp .slt w1, [a1, b1]) else none
  | _, _ => none

/-- Fold a fixed-polarity carry/borrow op whose carry/borrow-in is constant `false`. -/
@[expose] def foldCarryFalse? : CorePureOp → Option CorePureOp
  | .adc w => some (.bin .add w)
  | .adcCarry w => some (.ovf .addU w)
  | .adcOvf w => some (.ovf .addS w)
  | .sbb w => some (.bin .sub w)
  | .sbbBorrow w => some (.cmp .ult w)
  | .sbbOvf w => some (.ovf .subS w)
  | _ => none

/-- Attempt a value- and leakage-preserving exploded-flag rewrite on a pure op. -/
@[expose] def rewritePureOp? (st : List Fact) (pop : CorePureOp) (args : List VarId) :
    Option (CorePureOp × List VarId) :=
  match pop, args with
  | .boolNot, [x] =>
      match Fact.resolvePureOp? st x with
      | some (.cmp p w, [a, b]) => some (.cmp (cmpPredInvert p) w, [a, b])
      | some (.constBool b, []) => some (.constBool (!b), [])
      | some (.ovf .subU w, [a, b]) => some (.cmp .uge w, [a, b])
      | _ => none
  | .ovf .subU w, [a, b] => some (.cmp .ult w, [a, b])
  | .cmp .eq w, [x, y] => (matchSubZeroPair? w st x y).map fun (a, b) => (.cmp .eq w, [a, b])
  | .cmp .ne w, [x, y] => (matchSubZeroPair? w st x y).map fun (a, b) => (.cmp .ne w, [a, b])
  | .boolOr, [x, y] => matchOrCmpOrdered? st x y <|> matchOrCmpOrdered? st y x
  | .boolAnd, [x, y] => matchAndCmpOrdered? st x y <|> matchAndCmpOrdered? st y x
  | .boolXor, [x, y] => matchXorSltOrdered? st x y <|> matchXorSltOrdered? st y x
  | pop, [a, b, c] =>
      if isConstFalse st c then (foldCarryFalse? pop).map fun pop' => (pop', [a, b]) else none
  | _, _ => none

/-- Match a double boolean negation `boolNot [x]` where `x = boolNot [y]` and `y : bool`. -/
@[expose] def matchDoubleNotAlias? (st : List Fact) (pop : CorePureOp) (args : List VarId) :
    Option VarId :=
  match pop, args with
  | .boolNot, [x] =>
      match Fact.resolvePureOp? st x with
      | some (.boolNot, [y]) =>
          match Fact.knownTy? st y with
          | some .bool => some y
          | _ => none
      | _ => none
  | _, _ => none

/-- Single-operation step for `explodedFlagsPass`. -/
@[expose] def stepExplodedFlags (st : List Fact) (op : Op) : Op × List Fact :=
  let op1 := opMapVars (Fact.resolveAlias st) op
  match op1 with
  | .pure pop args =>
      match rewritePureOp? st pop args with
      | some (pop', args') => (.pure pop' args', .pureOp pop' args' :: st)
      | none =>
          match matchDoubleNotAlias? st pop args with
          | some y => (op1, .aliasOf y :: st)
          | none => (op1, Fact.stepOp st op1)
  | _ => (op1, Fact.stepOp st op1)

/-- Terminator step for `explodedFlagsPass` (only simplifies `condBr` in `.erased` mode). -/
@[expose] def stepExplodedFlagsTerm (lm : LeakModel) (st : List Fact) (t : Term) : Term :=
  let t1 := termMapVars (Fact.resolveAlias st) t
  match lm with
  | .traced => t1
  | .erased =>
      match t1 with
      | .condBr cond tBlk tArgs eBlk eArgs =>
          if tBlk == eBlk && tArgs == eArgs then .br tBlk tArgs
          else
            match Fact.resolvePureOp? st cond with
            | some (.constBool true, []) => .br tBlk tArgs
            | some (.constBool false, []) => .br eBlk eArgs
            | some (.boolNot, [inner]) => .condBr inner eBlk eArgs tBlk tArgs
            | _ => t1
      | _ => t1

/-- L2 exploded-flag reconstruction and branch-simplification pass. -/
@[expose] def explodedFlagsPass (lm : LeakModel) (fn : V4Fn) : V4Fn :=
  rewriteFnWithFacts stepExplodedFlags (stepExplodedFlagsTerm lm) fn

/-! ## 3. Soundness Proof (`explodedFlagsPass_refines`) -/

private def isNoLeak : CorePureOp → Bool
  | .bin bop _ => !bop.isDiv
  | _ => true

private theorem wpOp_pure_noLeak {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val) (k : List Val → Prop_)
    (hNoLeak : isNoLeak pop = true) :
    wpOp A lm envCtx cfg ab onExit (.pure pop args) env k =
      k (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) := by
  cases pop with
  | bin bop w =>
      simp only [isNoLeak, Bool.not_eq_true'] at hNoLeak
      simp only [wpOp, hNoLeak, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

private theorem isConstZero_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {w : W} {v : VarId}
    (h : isConstZero w st v = true) :
    (envGet env v).asInt w = BitVec.ofNat w.bits 0 := by
  unfold isConstZero at h
  split at h
  · rename_i w' c hres
    simp only [Bool.and_eq_true, w_beq_iff, beq_iff_eq] at h; rcases h with ⟨rfl, hc0⟩
    have hev := hv.resolvePureOp_eq hres; simp only [evalCorePureOp] at hev
    rw [hev, Val.asInt_int]; exact BitVec.eq_of_toNat_eq (by simp [hc0])
  · simp at h

private theorem isConstFalse_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {v : VarId}
    (h : isConstFalse st v = true) :
    (envGet env v).asBool = false := by
  unfold isConstFalse at h
  split at h
  · rename_i hres
    have hev := hv.resolvePureOp_eq hres; simp [evalCorePureOp] at hev; simp [hev, Val.asBool]
  · simp at h

private theorem matchSub_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {w : W} {v a b : VarId}
    (h : matchSub? w st v = some (a, b)) :
    (envGet env v).asInt w = (envGet env a).asInt w - (envGet env b).asInt w := by
  unfold matchSub? at h
  split at h
  · rename_i w' a1 b1 hres
    split at h
    · rename_i hw; rw [w_beq_iff] at hw; subst hw
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      have hev := hv.resolvePureOp_eq hres
      simp only [evalCorePureOp, evalBinOp, envGetList, List.map, argAt0, argAt1] at hev
      rw [hev, Val.asInt_int]
    · simp at h
  · simp at h

private theorem matchSubZeroPair_eq_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {w : W} {x y a b : VarId}
    (h : matchSubZeroPair? w st x y = some (a, b)) :
    ((envGet env x).asInt w == (envGet env y).asInt w) =
      ((envGet env a).asInt w == (envGet env b).asInt w) := by
  unfold matchSubZeroPair? at h
  split at h
  · rename_i a1 b1 hsx
    split at h
    · rename_i hzy; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rw [matchSub_sound hv hsx, isConstZero_sound hv hzy, sub_eq_zero_iff]
    · simp at h
  · split at h
    · rename_i hzx
      rw [isConstZero_sound hv hzx, matchSub_sound hv h, bv_beq_comm, sub_eq_zero_iff]
    · simp at h

private theorem matchSubSltZero_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {v : VarId} {w : W} {a b : VarId}
    (h : matchSubSltZero? st v = some (w, a, b)) :
    (envGet env v).asBool =
      evalCmpPred .slt w ((envGet env a).asInt w - (envGet env b).asInt w) (BitVec.ofNat w.bits 0) := by
  unfold matchSubSltZero? at h
  split at h
  · rename_i w' d z hres
    split at h
    · rename_i hz
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨a', b'⟩, hd, hEq⟩
      simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
      rw [hv.resolvePureOp_eq hres]
      simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1, Val.asBool]
      rw [matchSub_sound hv hd, isConstZero_sound hv hz]
    · simp at h
  · simp at h

private theorem matchOrCmpOrdered_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {ltVar eqVar : VarId} {pop' : CorePureOp}
    {args' : List VarId} (h : matchOrCmpOrdered? st ltVar eqVar = some (pop', args')) :
    isNoLeak pop' = true ∧
      evalCorePureOp symAddr ab tls pop' (envGetList env args') =
        .bool ((envGet env ltVar).asBool || (envGet env eqVar).asBool) := by
  unfold matchOrCmpOrdered? at h
  split at h
  · rename_i w1 a1 b1 w2 a2 b2 h1 h2
    split at h
    · rename_i hc
      simp only [sameUnorderedPair, Bool.and_eq_true, Bool.or_eq_true, w_beq_iff, beq_iff_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases hc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (refine ⟨rfl, ?_⟩; rw [hv.resolvePureOp_eq h1, hv.resolvePureOp_eq h2];
         simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1, Val.asBool])
      · rw [ult_or_eq]
      · rw [show evalCmpPred .eq w1 _ _ = evalCmpPred .eq w1 _ _ from bv_beq_comm _ _, ult_or_eq]
    · simp at h
  · rename_i w1 a1 b1 w2 a2 b2 h1 h2
    split at h
    · rename_i hc
      simp only [sameUnorderedPair, Bool.and_eq_true, Bool.or_eq_true, w_beq_iff, beq_iff_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases hc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (refine ⟨rfl, ?_⟩; rw [hv.resolvePureOp_eq h1, hv.resolvePureOp_eq h2];
         simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1, Val.asBool])
      · rw [slt_or_eq]
      · rw [show evalCmpPred .eq w1 _ _ = evalCmpPred .eq w1 _ _ from bv_beq_comm _ _, slt_or_eq]
    · simp at h
  · simp at h

private theorem matchAndCmpOrdered_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {geVar neVar : VarId} {pop' : CorePureOp}
    {args' : List VarId} (h : matchAndCmpOrdered? st geVar neVar = some (pop', args')) :
    isNoLeak pop' = true ∧
      evalCorePureOp symAddr ab tls pop' (envGetList env args') =
        .bool ((envGet env geVar).asBool && (envGet env neVar).asBool) := by
  unfold matchAndCmpOrdered? at h
  split at h
  · rename_i w1 a1 b1 w2 a2 b2 h1 h2
    split at h
    · rename_i hc
      simp only [sameUnorderedPair, Bool.and_eq_true, Bool.or_eq_true, w_beq_iff, beq_iff_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases hc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (refine ⟨rfl, ?_⟩; rw [hv.resolvePureOp_eq h1, hv.resolvePureOp_eq h2];
         simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1, Val.asBool])
      · rw [uge_and_ne]
      · rw [show evalCmpPred .ne w1 _ _ = evalCmpPred .ne w1 _ _ from bv_bne_comm _ _, uge_and_ne]
    · simp at h
  · rename_i w1 a1 b1 w2 a2 b2 h1 h2
    split at h
    · rename_i hc
      simp only [sameUnorderedPair, Bool.and_eq_true, Bool.or_eq_true, w_beq_iff, beq_iff_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases hc with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (refine ⟨rfl, ?_⟩; rw [hv.resolvePureOp_eq h1, hv.resolvePureOp_eq h2];
         simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1, Val.asBool])
      · rw [sge_and_ne]
      · rw [show evalCmpPred .ne w1 _ _ = evalCmpPred .ne w1 _ _ from bv_bne_comm _ _, sge_and_ne]
    · simp at h
  · simp at h

private theorem matchXorSltOrdered_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {nVar vVar : VarId} {pop' : CorePureOp}
    {args' : List VarId} (h : matchXorSltOrdered? st nVar vVar = some (pop', args')) :
    isNoLeak pop' = true ∧
      evalCorePureOp symAddr ab tls pop' (envGetList env args') =
        .bool ((envGet env nVar).asBool != (envGet env vVar).asBool) := by
  unfold matchXorSltOrdered? at h
  split at h
  · rename_i w1 a1 b1 w2 a2 b2 h1 h2
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, w_beq_iff, beq_iff_eq] at hc; rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      rw [matchSubSltZero_sound hv h1, hv.resolvePureOp_eq h2]
      simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1, Val.asBool]
      rw [sub_slt_zero_xor_subS]
    · simp at h
  · simp at h

private theorem foldCarryFalse_sound {symAddr ab tls} {env : List Val}
    {pop pop' : CorePureOp} {a b c : VarId}
    (hc : (envGet env c).asBool = false) (h : foldCarryFalse? pop = some pop') :
    isNoLeak pop = true ∧ isNoLeak pop' = true ∧
      evalCorePureOp symAddr ab tls pop' (envGetList env [a, b]) =
        evalCorePureOp symAddr ab tls pop (envGetList env [a, b, c]) := by
  cases pop <;> simp only [foldCarryFalse?, Option.some.injEq, reduceCtorEq] at h
  all_goals
    subst h; refine ⟨rfl, rfl, ?_⟩
    simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1, argAt2, hc]
    simp [evalAdc, evalAdcCarry, evalAdcOvf, evalSbb, evalSbbBorrow, evalSbbOvf,
      evalBinOp, evalOvfPred, evalCmpPred, BitVec.ult]

private theorem optOr_eq_some {α : Type} {a b : Option α} {x : α}
    (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with
  | some v =>
      simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse_some, Option.some.injEq] at h
      exact Or.inl (congrArg some h)
  | none =>
      simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse_none] at h
      exact Or.inr h

private theorem rewritePureOp_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {pop pop' : CorePureOp} {args args' : List VarId}
    (h : rewritePureOp? st pop args = some (pop', args')) :
    isNoLeak pop = true ∧ isNoLeak pop' = true ∧
      evalCorePureOp symAddr ab tls pop' (envGetList env args') =
        evalCorePureOp symAddr ab tls pop (envGetList env args) := by
  unfold rewritePureOp? at h
  split at h
  · split at h
    · rename_i p w a b hres
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩; simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1]
      rw [hv.resolvePureOp_eq hres]
      simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1, Val.asBool, evalCmpPred_invert]
    · rename_i b hres
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩; simp only [evalCorePureOp, envGetList, List.map, argAt0]
      rw [hv.resolvePureOp_eq hres]; simp only [evalCorePureOp, Val.asBool]
    · rename_i w a b hres
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩; simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1]
      rw [hv.resolvePureOp_eq hres]
      simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1, Val.asBool]
      exact congrArg Val.bool (evalCmpPred_invert .ult w _ _).symm
    · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨⟨a, b⟩, hp, hEq⟩
    simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_⟩; simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1, evalCmpPred]
    rw [matchSubZeroPair_eq_sound hv hp]
  · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨⟨a, b⟩, hp, hEq⟩
    simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_⟩; simp only [evalCorePureOp, envGetList, List.map, argAt0, argAt1, evalCmpPred, bne]
    rw [matchSubZeroPair_eq_sound hv hp]
  · rcases optOr_eq_some h with hm | hm
    · have ⟨hnl, hev⟩ := matchOrCmpOrdered_sound hv hm; exact ⟨rfl, hnl, hev⟩
    · have ⟨hnl, hev⟩ := matchOrCmpOrdered_sound hv hm; refine ⟨rfl, hnl, ?_⟩; rw [hev, Bool.or_comm]; rfl
  · rcases optOr_eq_some h with hm | hm
    · have ⟨hnl, hev⟩ := matchAndCmpOrdered_sound hv hm; exact ⟨rfl, hnl, hev⟩
    · have ⟨hnl, hev⟩ := matchAndCmpOrdered_sound hv hm; refine ⟨rfl, hnl, ?_⟩; rw [hev, Bool.and_comm]; rfl
  · rcases optOr_eq_some h with hm | hm
    · have ⟨hnl, hev⟩ := matchXorSltOrdered_sound hv hm; exact ⟨rfl, hnl, hev⟩
    · have ⟨hnl, hev⟩ := matchXorSltOrdered_sound hv hm; refine ⟨rfl, hnl, ?_⟩; rw [hev, bool_bne_comm]; rfl
  · split at h
    · rename_i hc; simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨pop0, hf, hEq⟩; simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
      exact foldCarryFalse_sound (isConstFalse_sound hv hc) hf
    · simp at h
  · simp at h

private theorem matchDoubleNotAlias_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {pop : CorePureOp} {args : List VarId} {y : VarId}
    (h : matchDoubleNotAlias? st pop args = some y) :
    isNoLeak pop = true ∧
      FactHolds symAddr ab tls (.aliasOf y)
        (evalCorePureOp symAddr ab tls pop (envGetList env args)) env := by
  unfold matchDoubleNotAlias? at h
  split at h
  · split at h
    · rename_i y' hrx
      split at h
      · rename_i hty; simp only [Option.some.injEq] at h; subst h
        refine ⟨rfl, ?_⟩; simp only [FactHolds, evalCorePureOp, envGetList, List.map, argAt0]
        rw [hv.resolvePureOp_eq hrx]
        simp only [evalCorePureOp, envGetList, List.map, argAt0, Val.asBool, Bool.not_not]
        exact (val_eq_bool_of_ty (hv.knownTy_eq hty)).symm
      · simp at h
    · simp at h
  · simp at h

private theorem stepExplodedFlags_sound {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (st : List Fact) (op : Op) (env : List Val) (k1 k2 : List Val → Prop_)
    (hv : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env)
    (hk : ∀ env', FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) (stepExplodedFlags st op).2 env' →
      A.logic.Entails (k1 env') (k2 env')) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit (stepExplodedFlags st op).1 env k1)
      (wpOp A lm envCtx cfg ab onExit op env k2) := by
  rw [← wpOp_mapVars_eq A lm envCtx cfg ab onExit (Fact.resolveAlias st) op env k2 hv.resolveAlias_eq]
  unfold stepExplodedFlags at hk ⊢; dsimp only at hk ⊢
  generalize hop : opMapVars (Fact.resolveAlias st) op = op1 at hk ⊢
  cases op1 with
  | pure pop args =>
      cases hrw : rewritePureOp? st pop args with
      | some res =>
          rcases res with ⟨pop', args'⟩; simp only [hrw] at hk ⊢
          have ⟨hnl1, hnl2, hev⟩ := rewritePureOp_sound hv hrw
          rw [wpOp_pure_noLeak A lm envCtx cfg ab onExit pop' args' env k1 hnl2,
            wpOp_pure_noLeak A lm envCtx cfg ab onExit pop args env k2 hnl1, ← hev]
          exact hk _ (FactValid.cons rfl hv)
      | none =>
          simp only [hrw] at hk ⊢
          cases hdn : matchDoubleNotAlias? st pop args with
          | some y =>
              simp only [hdn] at hk ⊢
              have ⟨hnl, hHold⟩ := matchDoubleNotAlias_sound hv hdn
              rw [wpOp_pure_noLeak A lm envCtx cfg ab onExit pop args env k1 hnl,
                wpOp_pure_noLeak A lm envCtx cfg ab onExit pop args env k2 hnl]
              exact hk _ (FactValid.cons hHold hv)
          | none =>
              simp only [hdn] at hk ⊢
              exact wpOp_stepFact_preserve A lm envCtx cfg ab onExit (.pure pop args) st env k1 k2 hv hk
  | _ => exact wpOp_stepFact_preserve A lm envCtx cfg ab onExit _ st env k1 k2 hv hk

private theorem stepExplodedFlagsTerm_sound {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (st : List Fact) (t : Term) (env : List Val)
    (hv : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env) :
    A.logic.Entails
      (wpTerm A lm envCtx blkId jump post tailPost (stepExplodedFlagsTerm lm st t) env)
      (wpTerm A lm envCtx blkId jump post tailPost t env) := by
  rw [← wpTerm_mapVars_eq A lm envCtx blkId jump post tailPost (Fact.resolveAlias st) t env
    hv.resolveAlias_eq]
  unfold stepExplodedFlagsTerm; dsimp only
  generalize ht : termMapVars (Fact.resolveAlias st) t = t1
  cases lm with
  | traced => exact A.logic.entails_refl _
  | erased =>
      cases t1 with
      | condBr cond tBlk tArgs eBlk eArgs =>
          dsimp only; split
          · rename_i hEq
            simp only [Bool.and_eq_true, beq_iff_eq] at hEq; rcases hEq with ⟨rfl, rfl⟩
            simp only [wpTerm, A.emitLeak_erased, A.logic.emp_sepConj, ite_self]
            exact A.logic.entails_refl _
          · split
            · rename_i hres; have hev := hv.resolvePureOp_eq hres; simp only [evalCorePureOp] at hev
              simp only [wpTerm, hev, Val.asBool, A.emitLeak_erased, A.logic.emp_sepConj, ↓reduceIte]
              exact A.logic.entails_refl _
            · rename_i hres; have hev := hv.resolvePureOp_eq hres; simp only [evalCorePureOp] at hev
              simp only [wpTerm, hev, Val.asBool, A.emitLeak_erased, A.logic.emp_sepConj,
                Bool.false_eq_true, ↓reduceIte]
              exact A.logic.entails_refl _
            · rename_i inner hres
              have hev := hv.resolvePureOp_eq hres
              simp only [evalCorePureOp, envGetList, List.map, argAt0] at hev
              simp only [wpTerm, hev, A.emitLeak_erased, A.logic.emp_sepConj]
              cases hb : (envGet env inner).asBool <;>
                simp only [Val.asBool, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
                exact A.logic.entails_refl _
            · exact A.logic.entails_refl _
      | _ => exact A.logic.entails_refl _

/-- `explodedFlagsPass` refines `fn` in both `LeakModel.erased` and `LeakModel.traced`. -/
theorem explodedFlagsPass_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefines A lm ctx hPers (explodedFlagsPass lm fn) fn :=
  rewriteFnWithFacts_refines A lm ctx hPers stepExplodedFlags (stepExplodedFlagsTerm lm)
    (stepExplodedFlags_sound A lm)
    (stepExplodedFlagsTerm_sound A lm)
    fn

/-- Total-correctness refinement (`FnRefinesTerm`) for `explodedFlagsPass` in both
    `LeakModel.erased` and `LeakModel.traced`. -/
theorem explodedFlagsPass_refines_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers (explodedFlagsPass lm fn) fn :=
  rewriteFnWithFacts_refines_term A lm ctx hPers stepExplodedFlags (stepExplodedFlagsTerm lm)
    (stepExplodedFlags_sound A lm)
    (stepExplodedFlagsTerm_sound A lm)
    fn

/-- Partial-correctness refinement (`FnRefinesPartial`) for `explodedFlagsPass` in both
    `LeakModel.erased` and `LeakModel.traced`. -/
theorem explodedFlagsPass_refines_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers (explodedFlagsPass lm fn) fn :=
  rewriteFnWithFacts_refines_partial A lm ctx hPers stepExplodedFlags (stepExplodedFlagsTerm lm)
    (stepExplodedFlags_sound A lm)
    (stepExplodedFlagsTerm_sound A lm)
    fn

end ProofLib.V4.L2
