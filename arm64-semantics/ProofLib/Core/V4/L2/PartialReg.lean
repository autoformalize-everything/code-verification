/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L2.Base

/-!
# ProofLib V4 `L2` Partial-Register & Cast-Chain Simplification (`ProofLib.Core.V4.L2.PartialReg`)

- **Layer / Role**: ISA-agnostic `L2` raising pass (`prooflib-core`, `Role::Proof`,
  zero `Arm64` and zero target-ISA imports).
- **Exports**:
  - `partialRegPass`: in-place intra-block rewriter simplifying partial-register
    `insertBits` + `trunc` patterns, `trunc`/`zext`/`sext` chains, identity casts,
    redundant `insertBits` writes, and low-bit `and` masks using the `Fact` table.
  - `partialRegPass_refines`: generic `FnRefines` proof holding for any `V4Arch` and
    simultaneously under both `LeakModel.erased` and `LeakModel.traced`.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L2

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Bit-Vector & Value Algebraic Lemmas -/

private theorem val_eq_int_asInt {w : W} {v : Val} (h : v.ty = .int w) :
    v = .int w (v.asInt w) := by
  cases v with
  | int w' x =>
      simp only [Val.ty, Ty.int.injEq] at h
      subst h; simp [Val.asInt]
  | v128 _ => simp [Val.ty] at h
  | bool _ => simp [Val.ty] at h

private theorem bv_zeroExtend_self {n : Nat} (a : BitVec n) : a.zeroExtend n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv_signExtend_self {n : Nat} (a : BitVec n) : a.signExtend n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, ↓reduceIte]

private theorem bv_truncate_self {n : Nat} (a : BitVec n) : a.truncate n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, hi]

private theorem bv_setWidth_setWidth_of_le {s m d : Nat} (hdm : d ≤ m) (a : BitVec s) :
    (a.setWidth m).setWidth d = a.setWidth d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have him : i < m := Nat.lt_of_lt_of_le hi hdm
  simp only [BitVec.getLsbD_setWidth, hi, him, decide_true, Bool.true_and]

private theorem bv_truncate_insertBits_zero {n m k : Nat} (hmk : m ≤ k) (hkn : k ≤ n)
    (base ins : BitVec n) :
    (bvInsertBits 0 k base ins).truncate m = ins.truncate m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hik : i < k := Nat.lt_of_lt_of_le hi hmk
  have hin : i < n := Nat.lt_of_lt_of_le hik hkn
  have hmask : (BitVec.ofNat n (2 ^ k - 1)).getLsbD i = true := by
    rw [BitVec.getLsbD_ofNat]; simp [hin, Nat.testBit_two_pow_sub_one, hik]
  unfold bvInsertBits
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.shiftLeft_zero,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, hin, hmask,
    decide_true, Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true]

private theorem bv_truncate_signExtend_trunc {s m d : Nat} (hds : d ≤ s) (hsm : s ≤ m)
    (a : BitVec s) :
    (a.signExtend m).truncate d = a.truncate d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have his : i < s := Nat.lt_of_lt_of_le hi hds
  have him : i < m := Nat.lt_of_lt_of_le his hsm
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    hi, his, him, decide_true, Bool.true_and, ↓reduceIte]

private theorem bv_truncate_signExtend_sext {s m d : Nat} (hdm : d ≤ m) (a : BitVec s) :
    (a.signExtend m).truncate d = a.signExtend d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have him : i < m := Nat.lt_of_lt_of_le hi hdm
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    hi, him, decide_true, Bool.true_and]

private theorem bv_zeroExtend_zeroExtend {s m d : Nat} (hsm : s ≤ m) (a : BitVec s) :
    (a.zeroExtend m).zeroExtend d = a.zeroExtend d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases him : i < m
  · simp only [BitVec.getLsbD_setWidth, hi, him, decide_true, Bool.true_and]
  · have his : s ≤ i := by omega
    simp only [BitVec.getLsbD_setWidth, hi, him, decide_true, decide_false, Bool.true_and,
      Bool.false_and, BitVec.getLsbD_of_ge a i his]

private theorem bv_msb_signExtend {s m : Nat} (hs : 0 < s) (hsm : s ≤ m) (a : BitVec s) :
    (a.signExtend m).msb = a.msb := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
  have hlt : m - 1 < m := by omega
  rw [BitVec.getLsbD_signExtend]
  simp only [hlt, decide_true, Bool.true_and]
  by_cases h : m - 1 < s
  · have hEq : m - 1 = s - 1 := by omega
    simp only [h, ↓reduceIte]; rw [hEq]
  · simp only [h, ↓reduceIte, BitVec.msb_eq_getLsbD_last]

private theorem bv_signExtend_signExtend {s m d : Nat} (hs : 0 < s) (hsm : s ≤ m) (a : BitVec s) :
    (a.signExtend m).signExtend d = a.signExtend d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases him : i < m
  · simp [him]
  · have hns : ¬(i < s) := by omega
    simp [him, hns, bv_msb_signExtend hs hsm a]

private theorem bv_insertBits_full {n : Nat} (base src : BitVec n) :
    bvInsertBits 0 n base src = src := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : (BitVec.ofNat n (2 ^ n - 1)).getLsbD i = true := by
    rw [BitVec.getLsbD_ofNat]; simp [hi, Nat.testBit_two_pow_sub_one]
  unfold bvInsertBits
  simp only [BitVec.shiftLeft_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hi, hmask, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true]

private theorem bv_insertBits_zero_width {n : Nat} (lo : Nat) (base src : BitVec n) :
    bvInsertBits lo 0 base src = base := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bvInsertBits
  simp only [Nat.pow_zero, Nat.sub_self, BitVec.zero_shiftLeft, BitVec.and_zero, BitVec.or_zero,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.not_false, Bool.and_true]

private theorem bv_insertBits_overwrite {n : Nat} (lo width : Nat)
    (origBase src1 src2 : BitVec n) :
    bvInsertBits lo width (bvInsertBits lo width origBase src1) src2 =
      bvInsertBits lo width origBase src2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bvInsertBits
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  cases decide (i < lo) <;>
    cases (BitVec.ofNat n (2 ^ width - 1)).getLsbD (i - lo) <;>
    cases origBase.getLsbD i <;>
    cases src1.getLsbD (i - lo) <;>
    cases src2.getLsbD (i - lo) <;> rfl

private theorem bv_insertBits_cover_full {n : Nat} (lo1 w1 lo2 w2 : Nat)
    (hCover : (lo1 = 0 ∧ lo2 = w1 ∧ w1 + w2 = n) ∨ (lo2 = 0 ∧ lo1 = w2 ∧ w1 + w2 = n))
    (origBase src1 src2 : BitVec n) :
    bvInsertBits lo2 w2 (bvInsertBits lo1 w1 origBase src1) src2 =
      bvInsertBits lo2 w2 (bvInsertBits lo1 w1 (BitVec.ofNat n 0) src1) src2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bvInsertBits
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  rcases hCover with ⟨rfl, rfl, hSum⟩ | ⟨rfl, rfl, hSum⟩
  · by_cases hlt : i < lo2
    · have hm1 : (BitVec.ofNat n (2 ^ lo2 - 1)).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat]; simp [hi, Nat.testBit_two_pow_sub_one, hlt]
      simp [hlt, hm1]
    · have hlt2 : i - lo2 < w2 := by omega
      have hsubLt : i - lo2 < n := by omega
      have hm2 : (BitVec.ofNat n (2 ^ w2 - 1)).getLsbD (i - lo2) = true := by
        rw [BitVec.getLsbD_ofNat]; simp [hsubLt, Nat.testBit_two_pow_sub_one, hlt2]
      simp [hlt, hm2]
  · by_cases hlt : i < lo1
    · have hm2 : (BitVec.ofNat n (2 ^ lo1 - 1)).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat]; simp [hi, Nat.testBit_two_pow_sub_one, hlt]
      simp [hlt, hm2]
    · have hlt1 : i - lo1 < w1 := by omega
      have hsubLt : i - lo1 < n := by omega
      have hm1 : (BitVec.ofNat n (2 ^ w1 - 1)).getLsbD (i - lo1) = true := by
        rw [BitVec.getLsbD_ofNat]; simp [hsubLt, Nat.testBit_two_pow_sub_one, hlt1]
      simp [hlt, hm1]

private theorem bv_zeroExtend_and_lowMask {s n : Nat} (a : BitVec s) :
    a.zeroExtend n &&& BitVec.ofNat n (2 ^ s - 1) = a.zeroExtend n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases his : i < s
  · have hmask : (BitVec.ofNat n (2 ^ s - 1)).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat]; simp [hi, Nat.testBit_two_pow_sub_one, his]
    simp [hi, hmask]
  · have hge : s ≤ i := by omega
    simp [hi, BitVec.getLsbD_of_ge a i hge]

private theorem bv_insertBits_zero_and_lowMask {n k : Nat} (base ins : BitVec n) :
    bvInsertBits 0 k base ins &&& BitVec.ofNat n (2 ^ k - 1) =
      ins &&& BitVec.ofNat n (2 ^ k - 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold bvInsertBits
  simp only [BitVec.shiftLeft_zero, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases base.getLsbD i <;>
    cases ins.getLsbD i <;>
    cases (BitVec.ofNat n (2 ^ k - 1)).getLsbD i <;> rfl

/-! ## 2. Partial-Register & Cast-Chain Rewriter -/

/-- Fold a bitwise `and` against a low-bit constant mask `m` on operand `x`. -/
@[expose] def foldAndMask (st : List Fact) (w : W) (x m : VarId) : Option (Op × Fact) :=
  match Fact.resolvePureOp? st m with
  | some (.const wm maskVal, _) =>
      match castBv? wm w maskVal with
      | some mask =>
          match Fact.resolvePureOp? st x with
          | some (.zext src w', [_orig]) =>
              if w' == w && decide (src.bits ≤ w.bits) &&
                  mask == BitVec.ofNat w.bits (2 ^ src.bits - 1) then
                some (.pure (.zext w w) [x], .aliasOf x)
              else none
          | some (.insertBits w' 0 k, [_base, ins]) =>
              if w' == w && decide (k ≤ w.bits) &&
                  mask == BitVec.ofNat w.bits (2 ^ k - 1) then
                some (.pure (.bin .and w) [ins, m], .pureOp (.bin .and w) [ins, m])
              else none
          | _ => none
      | none => none
  | _ => none

/-- Fold a `trunc srcW dstW [x]` over an `insertBits` low-slice write. -/
@[expose] def foldTruncInsertBits (st : List Fact) (srcW dstW : W) (x : VarId) :
    Option (Op × Fact) :=
  match Fact.resolvePureOp? st x with
  | some (.insertBits w 0 k, [_base, ins]) =>
      if w == srcW && decide (dstW.bits ≤ k) && decide (k ≤ w.bits) then
        match Fact.resolvePureOp? st ins with
        | some (.zext sW w', [orig]) =>
            if w' == srcW && sW == dstW && Fact.isKnownTy st orig (.int dstW) then
              some (.pure (.zext dstW dstW) [orig], .aliasOf orig)
            else
              some (.pure (.trunc srcW dstW) [ins], .pureOp (.trunc srcW dstW) [ins])
        | _ =>
            some (.pure (.trunc srcW dstW) [ins], .pureOp (.trunc srcW dstW) [ins])
      else none
  | _ => none

/-- Simplify `trunc srcW dstW [x]` via `insertBits` folding, identity removal, or cast chains. -/
@[expose] def rewriteTruncPure (st : List Fact) (srcW dstW : W) (x : VarId) :
    Option (Op × Fact) :=
  match foldTruncInsertBits st srcW dstW x with
  | some res => some res
  | none =>
      if srcW == dstW && Fact.isKnownTy st x (.int dstW) then
        some (.pure (.trunc dstW dstW) [x], .aliasOf x)
      else
        match Fact.resolvePureOp? st x with
        | some (.zext src mid', [orig]) =>
            if mid' == srcW && decide (src.bits ≤ srcW.bits) then
              if dstW == src && Fact.isKnownTy st orig (.int src) then
                some (.pure (.zext src src) [orig], .aliasOf orig)
              else if decide (dstW.bits ≤ src.bits) then
                some (.pure (.trunc src dstW) [orig], .pureOp (.trunc src dstW) [orig])
              else if decide (src.bits ≤ dstW.bits) && decide (dstW.bits ≤ srcW.bits) then
                some (.pure (.zext src dstW) [orig], .pureOp (.zext src dstW) [orig])
              else none
            else none
        | some (.sext src mid', [orig]) =>
            if mid' == srcW && decide (src.bits ≤ srcW.bits) then
              if dstW == src && Fact.isKnownTy st orig (.int src) then
                some (.pure (.zext src src) [orig], .aliasOf orig)
              else if decide (dstW.bits ≤ src.bits) then
                some (.pure (.trunc src dstW) [orig], .pureOp (.trunc src dstW) [orig])
              else if decide (src.bits ≤ dstW.bits) && decide (dstW.bits ≤ srcW.bits) then
                some (.pure (.sext src dstW) [orig], .pureOp (.sext src dstW) [orig])
              else none
            else none
        | some (.trunc src mid', [orig]) =>
            if mid' == srcW && decide (dstW.bits ≤ srcW.bits) && decide (srcW.bits ≤ src.bits) then
              some (.pure (.trunc src dstW) [orig], .pureOp (.trunc src dstW) [orig])
            else none
        | _ => none

/-- Attempt to simplify a single pure op using symbolic facts `st`. -/
@[expose] def rewritePartialRegPure (st : List Fact) :
    CorePureOp → List VarId → Option (Op × Fact)
  | .trunc srcW dstW, [x] => rewriteTruncPure st srcW dstW x
  | .zext mid dst, [x] =>
      if mid == dst && Fact.isKnownTy st x (.int dst) then
        some (.pure (.zext dst dst) [x], .aliasOf x)
      else
        match Fact.resolvePureOp? st x with
        | some (.zext src mid', [orig]) =>
            if mid' == mid && decide (src.bits ≤ mid.bits) && decide (mid.bits ≤ dst.bits) then
              some (.pure (.zext src dst) [orig], .pureOp (.zext src dst) [orig])
            else none
        | _ => none
  | .sext mid dst, [x] =>
      if mid == dst && Fact.isKnownTy st x (.int dst) then
        some (.pure (.sext dst dst) [x], .aliasOf x)
      else
        match Fact.resolvePureOp? st x with
        | some (.sext src mid', [orig]) =>
            if mid' == mid && decide (src.bits ≤ mid.bits) && decide (mid.bits ≤ dst.bits) then
              some (.pure (.sext src dst) [orig], .pureOp (.sext src dst) [orig])
            else none
        | _ => none
  | .insertBits w lo width, [base, src] =>
      if lo == 0 && width == w.bits && Fact.isKnownTy st src (.int w) then
        some (.pure (.zext w w) [src], .aliasOf src)
      else if width == 0 && Fact.isKnownTy st base (.int w) then
        some (.pure (.zext w w) [base], .aliasOf base)
      else if decide (lo + width ≤ w.bits) then
        match Fact.resolvePureOp? st base with
        | some (.insertBits w' lo' width', [origBase, src1]) =>
            if w' == w && lo' == lo && width' == width then
              some (.pure (.insertBits w lo width) [origBase, src],
                    .pureOp (.insertBits w lo width) [origBase, src])
            else if w' == w &&
                ((lo' == 0 && lo == width' && width' + width == w.bits) ||
                 (lo == 0 && lo' == width && width' + width == w.bits)) then
              match Fact.resolvePureOp? st src1, Fact.resolvePureOp? st src with
              | some (.const w1 v1, _), some (.const w2 v2, _) =>
                  match castBv? w1 w v1, castBv? w2 w v2 with
                  | some c1, some c2 =>
                      let combined := bvInsertBits lo width (bvInsertBits lo' width' (BitVec.ofNat w.bits 0) c1) c2
                      some (.pure (.const w combined) [], .pureOp (.const w combined) [])
                  | _, _ => none
              | _, _ => none
            else none
        | _ => none
      else none
  | .bin .and w, [a, b] =>
      match foldAndMask st w a b with
      | some res => some res
      | none => foldAndMask st w b a
  | _, _ => none

/-- Step function for `partialRegPass`: resolve input aliases, simplify partial-register and cast
    patterns, and update the symbolic fact table. -/
@[expose] def stepPartialReg (st : List Fact) (op : Op) : Op × List Fact :=
  let op1 := opMapVars (Fact.resolveAlias st) op
  match op1 with
  | .pure pop args =>
      match rewritePartialRegPure st pop args with
      | some (op', fact) => (op', fact :: st)
      | none => (op1, Fact.stepOp st op1)
  | _ => (op1, Fact.stepOp st op1)

/-- Intra-block L2 pass simplifying partial-register `insertBits` patterns, cast chains, identity
    casts, and low-bit `and` masks. -/
@[expose] def partialRegPass (fn : V4Fn) : V4Fn :=
  rewriteFnWithFacts stepPartialReg (fun st t => termMapVars (Fact.resolveAlias st) t) fn

/-! ## 3. Soundness Proofs -/

private def isDivCorePureOp : CorePureOp → Bool
  | .bin bop _ => bop.isDiv
  | _ => false

private theorem wpOp_pure_nonDiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val) (k : List Val → Prop_)
    (hNonDiv : isDivCorePureOp pop = false) :
    wpOp A lm envCtx cfg ab onExit (.pure pop args) env k =
      k (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) := by
  cases pop with
  | bin bop w => simp [isDivCorePureOp] at hNonDiv; simp [wpOp, hNonDiv]
  | _ => rfl

private def PureRewriteOk (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env : List Val) (pop : CorePureOp) (args : List VarId)
    (res : Op × Fact) : Prop :=
  ∃ pop' args',
    res.1 = .pure pop' args' ∧
    isDivCorePureOp pop = false ∧
    isDivCorePureOp pop' = false ∧
    evalCorePureOp symAddr ab tls pop' (envGetList env args') =
      evalCorePureOp symAddr ab tls pop (envGetList env args) ∧
    FactHolds symAddr ab tls res.2
      (evalCorePureOp symAddr ab tls pop (envGetList env args)) env

private theorem PureRewriteOk.ofPure {symAddr ab tls env pop args pop' args'}
    (h1 : isDivCorePureOp pop = false) (h2 : isDivCorePureOp pop' = false)
    (hEq : evalCorePureOp symAddr ab tls pop' (envGetList env args') =
           evalCorePureOp symAddr ab tls pop (envGetList env args)) :
    PureRewriteOk symAddr ab tls env pop args (.pure pop' args', .pureOp pop' args') :=
  ⟨pop', args', rfl, h1, h2, hEq, by simpa [FactHolds] using hEq.symm⟩

private theorem PureRewriteOk.ofAlias {symAddr ab tls env pop args} {w : W} {u : VarId}
    (h1 : isDivCorePureOp pop = false) (hty : (envGet env u).ty = .int w)
    (hEq : evalCorePureOp symAddr ab tls pop (envGetList env args) = envGet env u) :
    PureRewriteOk symAddr ab tls env pop args (.pure (.zext w w) [u], .aliasOf u) := by
  refine ⟨.zext w w, [u], rfl, h1, rfl, ?_, by simpa [FactHolds] using hEq⟩
  rw [hEq]
  simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
    List.getElem?_cons_zero, Option.getD_some, bv_zeroExtend_self]
  exact (val_eq_int_asInt hty).symm

private theorem PureRewriteOk.ofSelfAlias {symAddr ab tls env pop args} {u : VarId}
    (h1 : isDivCorePureOp pop = false)
    (hEq : evalCorePureOp symAddr ab tls pop (envGetList env args) = envGet env u) :
    PureRewriteOk symAddr ab tls env pop args (.pure pop args, .aliasOf u) :=
  ⟨pop, args, rfl, h1, h1, rfl, by simpa [FactHolds] using hEq⟩

private theorem foldAndMask_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {w : W} {x m : VarId} {res : Op × Fact}
    (h : foldAndMask st w x m = some res) :
    PureRewriteOk symAddr ab tls env (.bin .and w) [x, m] res := by
  unfold foldAndMask at h
  split at h
  · rename_i wm maskVal _ hm
    split at h
    · rename_i mask hCast
      rcases castBv?_eq_some hCast with ⟨rfl, rfl⟩
      have hmVal : envGet env m = .int wm maskVal := by
        simpa [evalCorePureOp] using hv.resolvePureOp_eq hm
      split at h
      · rename_i src w' orig hx
        split at h
        · rename_i hCond
          simp only [Bool.and_eq_true, w_beq_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at hCond
          rcases hCond with ⟨⟨rfl, _hsw⟩, hMask⟩
          simp only [Option.some.injEq] at h; subst h
          have hxVal : envGet env x =
              .int w' (((envGet env orig).asInt src).zeroExtend w'.bits) := by
            simpa [evalCorePureOp, envGetList, argAt] using hv.resolvePureOp_eq hx
          refine PureRewriteOk.ofAlias rfl (by rw [hxVal]) ?_
          simp only [evalCorePureOp, evalBinOp, envGetList, List.map, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            hxVal, hmVal, Val.asInt_int, hMask, bv_zeroExtend_and_lowMask]
        · simp at h
      · rename_i w' k base ins hx
        split at h
        · rename_i hCond
          simp only [Bool.and_eq_true, w_beq_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at hCond
          rcases hCond with ⟨⟨rfl, _hkw⟩, hMask⟩
          simp only [Option.some.injEq] at h; subst h
          have hxVal : envGet env x =
              .int w' (bvInsertBits 0 k ((envGet env base).asInt w') ((envGet env ins).asInt w')) := by
            simpa [evalCorePureOp, envGetList, argAt] using hv.resolvePureOp_eq hx
          refine PureRewriteOk.ofPure rfl rfl ?_
          simp only [evalCorePureOp, evalBinOp, envGetList, List.map, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            hxVal, hmVal, Val.asInt_int, hMask, bv_insertBits_zero_and_lowMask]
        · simp at h
      · simp at h
    · simp at h
  · simp at h

private theorem foldTruncInsertBits_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {srcW dstW : W} {x : VarId} {res : Op × Fact}
    (h : foldTruncInsertBits st srcW dstW x = some res) :
    PureRewriteOk symAddr ab tls env (.trunc srcW dstW) [x] res := by
  unfold foldTruncInsertBits at h
  split at h
  · rename_i w k base ins hx
    split at h
    · rename_i hCond
      simp only [Bool.and_eq_true, w_beq_eq_true_iff, decide_eq_true_eq] at hCond
      rcases hCond with ⟨⟨rfl, hdk⟩, hkw⟩
      have hxVal : envGet env x =
          .int w (bvInsertBits 0 k ((envGet env base).asInt w) ((envGet env ins).asInt w)) := by
        simpa [evalCorePureOp, envGetList, argAt] using hv.resolvePureOp_eq hx
      have hTruncIns :
          evalCorePureOp symAddr ab tls (.trunc w dstW) (envGetList env [ins]) =
          evalCorePureOp symAddr ab tls (.trunc w dstW) (envGetList env [x]) := by
        simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
          List.getElem?_cons_zero, Option.getD_some, hxVal, Val.asInt_int,
          bv_truncate_insertBits_zero hdk hkw]
      split at h
      · rename_i sW w' orig hins
        split at h
        · rename_i hCond2
          simp only [Bool.and_eq_true, w_beq_eq_true_iff] at hCond2
          rcases hCond2 with ⟨⟨rfl, rfl⟩, hTy⟩
          simp only [Option.some.injEq] at h; subst h
          have hinsVal : envGet env ins =
              .int w' (((envGet env orig).asInt sW).zeroExtend w'.bits) := by
            simpa [evalCorePureOp, envGetList, argAt] using hv.resolvePureOp_eq hins
          refine PureRewriteOk.ofAlias rfl (hv.isKnownTy_eq hTy) ?_
          rw [← hTruncIns]
          simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
            List.getElem?_cons_zero, Option.getD_some, hinsVal, Val.asInt_int,
            BitVec.truncate_eq_setWidth,
            bv_setWidth_setWidth_of_le (Nat.le_trans hdk hkw), bv_zeroExtend_self]
          exact (val_eq_int_asInt (hv.isKnownTy_eq hTy)).symm
        · simp only [Option.some.injEq] at h; subst h
          exact PureRewriteOk.ofPure rfl rfl hTruncIns
      · simp only [Option.some.injEq] at h; subst h
        exact PureRewriteOk.ofPure rfl rfl hTruncIns
    · simp at h
  · simp at h

private theorem rewriteTruncPure_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {srcW dstW : W} {x : VarId} {res : Op × Fact}
    (h : rewriteTruncPure st srcW dstW x = some res) :
    PureRewriteOk symAddr ab tls env (.trunc srcW dstW) [x] res := by
  unfold rewriteTruncPure at h
  cases hIns : foldTruncInsertBits st srcW dstW x with
  | some r =>
      simp only [hIns, Option.some.injEq] at h; subst h
      exact foldTruncInsertBits_sound hv hIns
  | none =>
      simp only [hIns] at h
      split at h
      · rename_i hId
        simp only [Bool.and_eq_true, w_beq_eq_true_iff] at hId
        rcases hId with ⟨rfl, hTy⟩
        simp only [Option.some.injEq] at h; subst h
        refine PureRewriteOk.ofSelfAlias rfl ?_
        simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
          List.getElem?_cons_zero, Option.getD_some, bv_truncate_self]
        exact (val_eq_int_asInt (hv.isKnownTy_eq hTy)).symm
      · split at h
        · rename_i src mid' orig hx
          split at h
          · rename_i hCond
            simp only [Bool.and_eq_true, w_beq_eq_true_iff, decide_eq_true_eq] at hCond
            rcases hCond with ⟨rfl, hsm⟩
            have hxVal : envGet env x =
                .int mid' (((envGet env orig).asInt src).zeroExtend mid'.bits) := by
              simpa [evalCorePureOp, envGetList, argAt] using hv.resolvePureOp_eq hx
            split at h
            · rename_i hSame
              simp only [Bool.and_eq_true, w_beq_eq_true_iff] at hSame
              rcases hSame with ⟨rfl, hTy⟩
              simp only [Option.some.injEq] at h; subst h
              refine PureRewriteOk.ofAlias rfl (hv.isKnownTy_eq hTy) ?_
              simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
                List.getElem?_cons_zero, Option.getD_some, hxVal, Val.asInt_int,
                BitVec.truncate_eq_setWidth,
                bv_setWidth_setWidth_of_le hsm, bv_zeroExtend_self]
              exact (val_eq_int_asInt (hv.isKnownTy_eq hTy)).symm
            · split at h
              · rename_i hds
                simp only [decide_eq_true_eq] at hds
                simp only [Option.some.injEq] at h; subst h
                refine PureRewriteOk.ofPure rfl rfl ?_
                simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
                  List.getElem?_cons_zero, Option.getD_some, hxVal, Val.asInt_int,
                  BitVec.truncate_eq_setWidth,
                  bv_setWidth_setWidth_of_le (Nat.le_trans hds hsm)]
              · split at h
                · rename_i hRange
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRange
                  rcases hRange with ⟨_hsd, hdm⟩
                  simp only [Option.some.injEq] at h; subst h
                  refine PureRewriteOk.ofPure rfl rfl ?_
                  simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
                    List.getElem?_cons_zero, Option.getD_some, hxVal, Val.asInt_int,
                    BitVec.truncate_eq_setWidth,
                    bv_setWidth_setWidth_of_le hdm]
                · simp at h
          · simp at h
        · rename_i src mid' orig hx
          split at h
          · rename_i hCond
            simp only [Bool.and_eq_true, w_beq_eq_true_iff, decide_eq_true_eq] at hCond
            rcases hCond with ⟨rfl, hsm⟩
            have hxVal : envGet env x =
                .int mid' (((envGet env orig).asInt src).signExtend mid'.bits) := by
              simpa [evalCorePureOp, envGetList, argAt] using hv.resolvePureOp_eq hx
            split at h
            · rename_i hSame
              simp only [Bool.and_eq_true, w_beq_eq_true_iff] at hSame
              rcases hSame with ⟨rfl, hTy⟩
              simp only [Option.some.injEq] at h; subst h
              refine PureRewriteOk.ofAlias rfl (hv.isKnownTy_eq hTy) ?_
              simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
                List.getElem?_cons_zero, Option.getD_some, hxVal, Val.asInt_int,
                bv_truncate_signExtend_trunc (Nat.le_refl _) hsm, bv_truncate_self]
              exact (val_eq_int_asInt (hv.isKnownTy_eq hTy)).symm
            · split at h
              · rename_i hds
                simp only [decide_eq_true_eq] at hds
                simp only [Option.some.injEq] at h; subst h
                refine PureRewriteOk.ofPure rfl rfl ?_
                simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
                  List.getElem?_cons_zero, Option.getD_some, hxVal, Val.asInt_int,
                  bv_truncate_signExtend_trunc hds hsm]
              · split at h
                · rename_i hRange
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hRange
                  rcases hRange with ⟨_hsd, hdm⟩
                  simp only [Option.some.injEq] at h; subst h
                  refine PureRewriteOk.ofPure rfl rfl ?_
                  simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
                    List.getElem?_cons_zero, Option.getD_some, hxVal, Val.asInt_int,
                    bv_truncate_signExtend_sext hdm]
                · simp at h
          · simp at h
        · rename_i src mid' orig hx
          split at h
          · rename_i hCond
            simp only [Bool.and_eq_true, w_beq_eq_true_iff, decide_eq_true_eq] at hCond
            rcases hCond with ⟨⟨rfl, hdm⟩, _hms⟩
            simp only [Option.some.injEq] at h; subst h
            have hxVal : envGet env x =
                .int mid' (((envGet env orig).asInt src).truncate mid'.bits) := by
              simpa [evalCorePureOp, envGetList, argAt] using hv.resolvePureOp_eq hx
            refine PureRewriteOk.ofPure rfl rfl ?_
            simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
              List.getElem?_cons_zero, Option.getD_some, hxVal, Val.asInt_int,
              BitVec.truncate_eq_setWidth, bv_setWidth_setWidth_of_le hdm]
          · simp at h
        · simp at h

private theorem rewritePartialRegPure_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {pop : CorePureOp} {args : List VarId} {res : Op × Fact}
    (h : rewritePartialRegPure st pop args = some res) :
    PureRewriteOk symAddr ab tls env pop args res := by
  unfold rewritePartialRegPure at h
  split at h
  · exact rewriteTruncPure_sound hv h
  · rename_i mid dst x
    split at h
    · rename_i hId
      simp only [Bool.and_eq_true, w_beq_eq_true_iff] at hId
      rcases hId with ⟨rfl, hTy⟩
      simp only [Option.some.injEq] at h; subst h
      refine PureRewriteOk.ofSelfAlias rfl ?_
      simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
        List.getElem?_cons_zero, Option.getD_some, bv_zeroExtend_self]
      exact (val_eq_int_asInt (hv.isKnownTy_eq hTy)).symm
    · split at h
      · rename_i src mid' orig hx
        split at h
        · rename_i hCond
          simp only [Bool.and_eq_true, w_beq_eq_true_iff, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨rfl, hsm⟩, _hmd⟩
          simp only [Option.some.injEq] at h; subst h
          have hxVal : envGet env x =
              .int mid' (((envGet env orig).asInt src).zeroExtend mid'.bits) := by
            simpa [evalCorePureOp, envGetList, argAt] using hv.resolvePureOp_eq hx
          refine PureRewriteOk.ofPure rfl rfl ?_
          simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
            List.getElem?_cons_zero, Option.getD_some, hxVal, Val.asInt_int,
            bv_zeroExtend_zeroExtend hsm]
        · simp at h
      · simp at h
  · rename_i mid dst x
    split at h
    · rename_i hId
      simp only [Bool.and_eq_true, w_beq_eq_true_iff] at hId
      rcases hId with ⟨rfl, hTy⟩
      simp only [Option.some.injEq] at h; subst h
      refine PureRewriteOk.ofSelfAlias rfl ?_
      simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
        List.getElem?_cons_zero, Option.getD_some, bv_signExtend_self]
      exact (val_eq_int_asInt (hv.isKnownTy_eq hTy)).symm
    · split at h
      · rename_i src mid' orig hx
        split at h
        · rename_i hCond
          simp only [Bool.and_eq_true, w_beq_eq_true_iff, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨rfl, hsm⟩, _hmd⟩
          simp only [Option.some.injEq] at h; subst h
          have hxVal : envGet env x =
              .int mid' (((envGet env orig).asInt src).signExtend mid'.bits) := by
            simpa [evalCorePureOp, envGetList, argAt] using hv.resolvePureOp_eq hx
          refine PureRewriteOk.ofPure rfl rfl ?_
          simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
            List.getElem?_cons_zero, Option.getD_some, hxVal, Val.asInt_int,
            bv_signExtend_signExtend (W.bits_pos src) hsm]
        · simp at h
      · simp at h
  · rename_i w lo width base src
    split at h
    · rename_i hFull
      simp only [Bool.and_eq_true, beq_iff_eq] at hFull
      rcases hFull with ⟨⟨rfl, rfl⟩, hTy⟩
      simp only [Option.some.injEq] at h; subst h
      refine PureRewriteOk.ofAlias rfl (hv.isKnownTy_eq hTy) ?_
      simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, bv_insertBits_full]
      exact (val_eq_int_asInt (hv.isKnownTy_eq hTy)).symm
    · split at h
      · rename_i hZero
        simp only [Bool.and_eq_true, beq_iff_eq] at hZero
        rcases hZero with ⟨rfl, hTy⟩
        simp only [Option.some.injEq] at h; subst h
        refine PureRewriteOk.ofAlias rfl (hv.isKnownTy_eq hTy) ?_
        simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          bv_insertBits_zero_width]
        exact (val_eq_int_asInt (hv.isKnownTy_eq hTy)).symm
      · split at h
        · split at h
          · rename_i w' lo' width' origBase src1 hb
            split at h
            · rename_i hSame
              simp only [Bool.and_eq_true, w_beq_eq_true_iff, beq_iff_eq] at hSame
              rcases hSame with ⟨⟨rfl, rfl⟩, rfl⟩
              simp only [Option.some.injEq] at h; subst h
              have hbVal : envGet env base =
                  .int w' (bvInsertBits lo' width'
                    ((envGet env origBase).asInt w') ((envGet env src1).asInt w')) := by
                simpa [evalCorePureOp, envGetList, argAt] using hv.resolvePureOp_eq hb
              refine PureRewriteOk.ofPure rfl rfl ?_
              simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                hbVal, Val.asInt_int, bv_insertBits_overwrite]
            · split at h
              · rename_i hCover
                simp only [Bool.and_eq_true, Bool.or_eq_true, w_beq_eq_true_iff, beq_iff_eq] at hCover
                rcases hCover with ⟨rfl, hDisj⟩
                have hCoverProp :
                    (lo' = 0 ∧ lo = width' ∧ width' + width = w'.bits) ∨
                    (lo = 0 ∧ lo' = width ∧ width' + width = w'.bits) := by
                  rcases hDisj with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
                  · exact Or.inl ⟨h1, h2, h3⟩
                  · exact Or.inr ⟨h1, h2, h3⟩
                split at h
                · rename_i w1 v1 _ w2 v2 _ hs1 hs2
                  split at h
                  · rename_i c1 c2 hc1 hc2
                    simp only [Option.some.injEq] at h; subst h
                    rcases castBv?_eq_some hc1 with ⟨rfl, rfl⟩
                    rcases castBv?_eq_some hc2 with ⟨rfl, rfl⟩
                    have hbVal : envGet env base =
                        .int w2 (bvInsertBits lo' width'
                          ((envGet env origBase).asInt w2) ((envGet env src1).asInt w2)) := by
                      simpa [evalCorePureOp, envGetList, argAt] using hv.resolvePureOp_eq hb
                    have hs1Val : envGet env src1 = .int w2 v1 := by
                      simpa [evalCorePureOp] using hv.resolvePureOp_eq hs1
                    have hs2Val : envGet env src = .int w2 v2 := by
                      simpa [evalCorePureOp] using hv.resolvePureOp_eq hs2
                    refine PureRewriteOk.ofPure rfl rfl ?_
                    simp only [evalCorePureOp, envGetList, List.map, argAt, List.getD,
                      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                      hbVal, hs1Val, hs2Val, Val.asInt_int]
                    exact congrArg (Val.int w2)
                      (bv_insertBits_cover_full lo' width' lo width hCoverProp _ v1 v2).symm
                  · simp at h
                · simp at h
              · simp at h
          · simp at h
        · simp at h
  · rename_i w a b
    cases h1 : foldAndMask st w a b with
    | some r =>
        simp only [h1, Option.some.injEq] at h; subst h
        exact foldAndMask_sound hv h1
    | none =>
        simp only [h1] at h
        rcases foldAndMask_sound hv h with ⟨pop', args', hOp, hND1, hND2, hEval, hFact⟩
        have hComm :
            evalCorePureOp symAddr ab tls (.bin .and w) (envGetList env [b, a]) =
            evalCorePureOp symAddr ab tls (.bin .and w) (envGetList env [a, b]) := by
          simp only [evalCorePureOp, evalBinOp, envGetList, List.map, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.and_comm]
        rw [hComm] at hEval hFact
        exact ⟨pop', args', hOp, hND1, hND2, hEval, hFact⟩
  · simp at h

private theorem stepPartialReg_sound {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (st : List Fact) (op : Op) (env : List Val) (k1 k2 : List Val → Prop_)
    (hValid : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env)
    (hk : ∀ env', FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) (stepPartialReg st op).2 env' →
      A.logic.Entails (k1 env') (k2 env')) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit (stepPartialReg st op).1 env k1)
      (wpOp A lm envCtx cfg ab onExit op env k2) := by
  have hMapEq := wpOp_mapVars_eq A lm envCtx cfg ab onExit
    (Fact.resolveAlias st) op env k2 hValid.resolveAlias_eq
  rw [← hMapEq]
  unfold stepPartialReg at hk ⊢
  dsimp only at hk ⊢
  generalize hOp1 : opMapVars (Fact.resolveAlias st) op = op1 at hk ⊢
  cases op1 with
  | pure pop args =>
      cases hRw : rewritePartialRegPure st pop args with
      | none =>
          simp only [hRw] at hk ⊢
          exact wpOp_stepFact_preserve A lm envCtx cfg ab onExit
            (.pure pop args) st env k1 k2 hValid hk
      | some res =>
          rcases res with ⟨op', fact⟩
          simp only [hRw] at hk ⊢
          rcases rewritePartialRegPure_sound hValid hRw with
            ⟨pop', args', hOpEq, hNonDiv, hNonDiv', hEval, hFact⟩
          dsimp only at hOpEq hFact
          subst hOpEq
          rw [wpOp_pure_nonDiv A lm envCtx cfg ab onExit pop' args' env k1 hNonDiv',
              wpOp_pure_nonDiv A lm envCtx cfg ab onExit pop args env k2 hNonDiv,
              hEval]
          exact hk _ (FactValid.cons hFact hValid)
  | _ =>
      exact wpOp_stepFact_preserve A lm envCtx cfg ab onExit _ st env k1 k2 hValid hk

/-- Soundness of `partialRegPass` for any `V4Arch` and any `LeakModel` (`.erased` or `.traced`). -/
theorem partialRegPass_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefines A lm ctx hPers (partialRegPass fn) fn := by
  refine rewriteFnWithFacts_refines A lm ctx hPers stepPartialReg
    (fun st t => termMapVars (Fact.resolveAlias st) t) (stepPartialReg_sound A lm) ?_ fn
  intro envCtx cfg ab blkId jump post tailPost st t env hValid
  rw [wpTerm_mapVars_eq A lm envCtx blkId jump post tailPost
    (Fact.resolveAlias st) t env hValid.resolveAlias_eq]
  exact A.logic.entails_refl _

/-- Total-correctness soundness (`FnRefinesTerm`) of `partialRegPass` for any `V4Arch` and any
    `LeakModel` (`.erased` or `.traced`). -/
theorem partialRegPass_refines_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers (partialRegPass fn) fn := by
  refine rewriteFnWithFacts_refines_term A lm ctx hPers stepPartialReg
    (fun st t => termMapVars (Fact.resolveAlias st) t) (stepPartialReg_sound A lm) ?_ fn
  intro envCtx cfg ab blkId jump post tailPost st t env hValid
  rw [wpTerm_mapVars_eq A lm envCtx blkId jump post tailPost
    (Fact.resolveAlias st) t env hValid.resolveAlias_eq]
  exact A.logic.entails_refl _

/-- Partial-correctness soundness (`FnRefinesPartial`) of `partialRegPass` for any `V4Arch` and
    any `LeakModel` (`.erased` or `.traced`). -/
theorem partialRegPass_refines_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers (partialRegPass fn) fn := by
  refine rewriteFnWithFacts_refines_partial A lm ctx hPers stepPartialReg
    (fun st t => termMapVars (Fact.resolveAlias st) t) (stepPartialReg_sound A lm) ?_ fn
  intro envCtx cfg ab blkId jump post tailPost st t env hValid
  rw [wpTerm_mapVars_eq A lm envCtx blkId jump post tailPost
    (Fact.resolveAlias st) t env hValid.resolveAlias_eq]
  exact A.logic.entails_refl _

end ProofLib.V4.L2
