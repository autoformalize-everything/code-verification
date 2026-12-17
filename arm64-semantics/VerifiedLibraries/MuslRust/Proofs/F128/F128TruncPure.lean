/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import VerifiedLibraries.MuslRust.Proofs.F128.F128Pure

/-!
# Pure IEEE-754 `binary128` Narrowing Models & Arithmetic Lemmas (MuslRust)

Pure specifications and bit-level rounding lemmas shared by `__trunctfdf2` and
`__trunctfsf2` (`F128Trunc.lean`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Pure IEEE-754 Narrowing Models & Specs -/

public section

/-- Pure IEEE-754 `binary128` → `binary64` round-to-nearest-even conversion
    (exact bit-level behavior of `compiler-builtins` `__trunctfdf2`). -/
@[expose] def f128ToF64 (x : BitVec 128) : BitVec 64 :=
  let lo := x.extractLsb' 0 64
  let hi := x.extractLsb' 64 64
  let sign64 := hi &&& 0x8000000000000000#64
  let absHi := hi &&& 0x7fffffffffffffff#64
  let exp := (absHi >>> 48).toNat
  if 15361 ≤ exp ∧ exp ≤ 17406 then
    let top := (absHi <<< 4) ||| (lo >>> 60)
    let base := top + 0x4000000000000000#64
    let rem := lo &&& 0x0fffffffffffffff#64
    let mag :=
      if (0x0800000000000000#64 : BitVec 64) < rem then base + 1#64
      else if rem = 0x0800000000000000#64 then base + (top &&& 1#64)
      else base
    mag ||| sign64
  else if 0x7fff000000000000#64 < absHi ∨ (absHi = 0x7fff000000000000#64 ∧ lo ≠ 0#64) then
    let payload := ((absHi <<< 4) ||| (lo >>> 60)) &&& 0x0007ffffffffffff#64
    (0x7ff8000000000000#64 ||| payload) ||| sign64
  else if 17407 ≤ exp then
    0x7ff0000000000000#64 ||| sign64
  else if exp < 15249 then
    sign64
  else
    let sig128 : BitVec 128 := (0x0001000000000000#64 ||| (hi &&& 0x0000ffffffffffff#64)) ++ lo
    let k := (15361 - exp) + 60
    let q := sig128.toNat / 2 ^ k
    let rem := sig128.toNat % 2 ^ k
    let half := 2 ^ (k - 1)
    let inc := if half < rem ∨ (rem = half ∧ q % 2 = 1) then 1 else 0
    BitVec.ofNat 64 (q + inc) ||| sign64

/-- Pure IEEE-754 `binary128` → `binary32` round-to-nearest-even conversion
    (exact bit-level behavior of `compiler-builtins` `__trunctfsf2`). -/
@[expose] def f128ToF32 (x : BitVec 128) : BitVec 32 :=
  let lo := x.extractLsb' 0 64
  let hi := x.extractLsb' 64 64
  let sign32 := BitVec.truncate 32 (hi >>> 32) &&& 0x80000000#32
  let absHi := hi &&& 0x7fffffffffffffff#64
  let exp := (absHi >>> 48).toNat
  if 16257 ≤ exp ∧ exp ≤ 16510 then
    let top32 := BitVec.truncate 32 (absHi >>> 25)
    let base := top32 + 0x40000000#32
    let remHi := absHi &&& 0x01ffffff#64
    let gtHalf := (0x01000000#64 : BitVec 64) < remHi ∨ (remHi = 0x01000000#64 ∧ lo ≠ 0#64)
    let eqHalf := remHi = 0x01000000#64 ∧ lo = 0#64
    let mag :=
      if gtHalf then base + 1#32
      else if eqHalf then base + (top32 &&& 1#32)
      else base
    mag ||| sign32
  else if 0x7fff000000000000#64 < absHi ∨ (absHi = 0x7fff000000000000#64 ∧ lo ≠ 0#64) then
    let payload := BitVec.truncate 32 ((absHi >>> 25) &&& 0x003fffff#64)
    (0x7fc00000#32 ||| payload) ||| sign32
  else if 16511 ≤ exp then
    0x7f800000#32 ||| sign32
  else if exp < 16145 then
    sign32
  else
    let sig128 : BitVec 128 := (0x0001000000000000#64 ||| (hi &&& 0x0000ffffffffffff#64)) ++ lo
    let k := (16257 - exp) + 89
    let q := sig128.toNat / 2 ^ k
    let rem := sig128.toNat % 2 ^ k
    let half := 2 ^ (k - 1)
    let inc := if half < rem ∨ (rem = half ∧ q % 2 = 1) then 1 else 0
    BitVec.ofNat 32 (q + inc) ||| sign32

/-- `AbiSpec` for `__trunctfdf2(long double x) -> double`. -/
@[expose] def trunctfdf2Spec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb0 rb1 =>
    ⌜rb1.simd.v0 = BitVec.zeroExtend 128 (f128ToF64 rb0.simd.v0)⌝

/-- `AbiSpec` for `__trunctfsf2(long double x) -> float`. -/
@[expose] def trunctfsf2Spec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb0 rb1 =>
    ⌜rb1.simd.v0 = BitVec.zeroExtend 128 (f128ToF32 rb0.simd.v0)⌝

/-! ## 2. Pure Bit-Arithmetic Helpers -/

theorem absHi_lt_2_63 (hi : BitVec 64) :
    (hi &&& 0x7fffffffffffffff#64).toNat < 2 ^ 63 := by
  have hm : (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem exp_range_iff (absHi : BitVec 64) (hLt : absHi.toNat < 2 ^ 63)
    (loE hiE : Nat) (hloPos : 0 < loE) (hloE : loE < hiE) (hhiE : hiE < 2 ^ 15) :
    let cLo : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - loE * 2 ^ 48)
    let cHi : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - hiE * 2 ^ 48)
    (absHi + cHi ≤ absHi + cLo) ↔ ¬ (loE ≤ (absHi >>> 48).toNat ∧ (absHi >>> 48).toNat < hiE) := by
  intro cLo cHi
  have hsh : (absHi >>> 48).toNat = absHi.toNat / 2 ^ 48 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hcLo : cLo.toNat = 2 ^ 64 - loE * 2 ^ 48 := by
    simp only [cLo, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcHi : cHi.toNat = 2 ^ 64 - hiE * 2 ^ 48 := by
    simp only [cHi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_add, hcLo, hcHi, hsh]
  omega

theorem f64_normal_range_iff (hi : BitVec 64) :
    ((hi &&& 0x7fffffffffffffff#64) + 0xbc01000000000000#64 ≤
      (hi &&& 0x7fffffffffffffff#64) + 0xc3ff000000000000#64) ↔
      ¬ (15361 ≤ ((hi &&& 0x7fffffffffffffff#64) >>> 48).toNat ∧
        ((hi &&& 0x7fffffffffffffff#64) >>> 48).toNat ≤ 17406) := by
  have h := exp_range_iff (hi &&& 0x7fffffffffffffff#64) (absHi_lt_2_63 hi) 15361 17407
    (by omega) (by omega) (by omega)
  have hc1 : BitVec.ofNat 64 (2 ^ 64 - 15361 * 2 ^ 48) = 0xc3ff000000000000#64 := by decide
  have hc2 : BitVec.ofNat 64 (2 ^ 64 - 17407 * 2 ^ 48) = 0xbc01000000000000#64 := by decide
  dsimp only at h; rw [hc1, hc2] at h; rw [h]; omega

theorem f32_normal_range_iff (hi : BitVec 64) :
    ((hi &&& 0x7fffffffffffffff#64) + 0xbf81000000000000#64 ≤
      (hi &&& 0x7fffffffffffffff#64) + 0xc07f000000000000#64) ↔
      ¬ (16257 ≤ ((hi &&& 0x7fffffffffffffff#64) >>> 48).toNat ∧
        ((hi &&& 0x7fffffffffffffff#64) >>> 48).toNat ≤ 16510) := by
  have h := exp_range_iff (hi &&& 0x7fffffffffffffff#64) (absHi_lt_2_63 hi) 16257 16511
    (by omega) (by omega) (by omega)
  have hc1 : BitVec.ofNat 64 (2 ^ 64 - 16257 * 2 ^ 48) = 0xc07f000000000000#64 := by decide
  have hc2 : BitVec.ofNat 64 (2 ^ 64 - 16511 * 2 ^ 48) = 0xbf81000000000000#64 := by decide
  dsimp only at h; rw [hc1, hc2] at h; rw [h]; omega

theorem sbcs_cs_iff_raw (hiBound absHi lo : BitVec 64) :
    (AsmCore.AddWithCarry64 hiBound (~~~absHi) (decide (lo ≤ 0#64))).2.c =
      decide (¬ (hiBound < absHi ∨ (absHi = hiBound ∧ lo ≠ 0#64))) := by
  have hc0 : decide (lo ≤ 0#64) = !(decide (lo ≠ 0#64)) := by
    by_cases hlo : lo = 0#64
    · subst hlo; decide
    · have hlt : ¬ (lo ≤ 0#64) := by
        rw [BitVec.le_def]; have hne : lo.toNat ≠ (0#64 : BitVec 64).toNat := fun h => hlo (BitVec.eq_of_toNat_eq h)
        simp at hne ⊢; omega
      simp [hlo, hlt]
  rw [hc0]
  have hval := AtomSep.BV.addWithCarry64_sub_val hiBound absHi (decide (lo ≠ 0#64))
  have h1lt := (AsmCore.AddWithCarry64 hiBound (~~~absHi) (!(decide (lo ≠ 0#64)))).1.isLt
  have hblt := hiBound.isLt
  have halt := absHi.isLt
  cases hc : (AsmCore.AddWithCarry64 hiBound (~~~absHi) (!(decide (lo ≠ 0#64)))).2.c
  · rw [hc] at hval; simp only [Bool.not_false, Bool.toNat_true, Nat.one_mul] at hval
    symm; apply decide_eq_false; intro hnot; apply hnot
    by_cases hlo : lo = 0#64
    · simp only [hlo, ne_eq, not_true_eq_false, decide_false, Bool.toNat_false, Nat.add_zero] at hval
      left; rw [BitVec.lt_def]; omega
    · simp only [hlo, ne_eq, not_false_eq_true, decide_true, Bool.toNat_true] at hval
      by_cases heq : absHi = hiBound
      · exact Or.inr ⟨heq, hlo⟩
      · left; rw [BitVec.lt_def]
        have hne : absHi.toNat ≠ hiBound.toNat := fun h => heq (BitVec.eq_of_toNat_eq h); omega
  · rw [hc] at hval; simp only [Bool.not_true, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hval
    symm; apply decide_eq_true; intro hor
    rcases hor with hlt | ⟨heq, hne⟩
    · rw [BitVec.lt_def] at hlt; omega
    · simp only [heq, hne, ne_eq, not_false_eq_true, decide_true, Bool.toNat_true] at hval; omega

theorem evalAddSub_w64_subs_snd (x y : BitVec 64) (c : Bool) :
    (evalAddSub RegWidth.W64 AddSubOp.SUBS x y (some c)).snd =
      some (AsmCore.AddWithCarry64 x (~~~y) c).2 := rfl

theorem subPState_zero_c (lo : BitVec 64) :
    (subPState 0#64 lo).c = decide (lo ≤ 0#64) :=
  conditionHolds_CS_sub64 0#64 lo

theorem sbcs_cs_cond (hiBound absHi lo : BitVec 64) :
    ConditionHolds CondCode.CS (AsmCore.AddWithCarry64 hiBound (~~~absHi) (decide (lo ≤ 0#64))).2 =
      decide (¬ (hiBound < absHi ∨ (absHi = hiBound ∧ lo ≠ 0#64))) :=
  sbcs_cs_iff_raw hiBound absHi lo

theorem sbcs_cc_cond (hiBound absHi lo : BitVec 64) :
    ConditionHolds CondCode.CC (AsmCore.AddWithCarry64 hiBound (~~~absHi) (decide (lo ≤ 0#64))).2 =
      decide (hiBound < absHi ∨ (absHi = hiBound ∧ lo ≠ 0#64)) := by
  simp only [ConditionHolds, sbcs_cs_iff_raw]
  by_cases h : hiBound < absHi ∨ (absHi = hiBound ∧ lo ≠ 0#64) <;> simp [h]

theorem setWidth128_or_sign64 (a hi : BitVec 64) :
    BitVec.setWidth 128 a ||| (BitVec.setWidth 128 hi &&& 0x8000000000000000#128) =
      BitVec.setWidth 128 (a ||| (hi &&& 0x8000000000000000#64)) := by
  have hm : (0x8000000000000000#128 : BitVec 128) = BitVec.setWidth 128 0x8000000000000000#64 := by decide
  rw [hm, ← BitVec.setWidth_and, ← BitVec.setWidth_or]

private theorem getElem_append64 (a b : BitVec 64) (i : Nat) (h : i < 128) :
    (a ++ b)[i]'h = if h64 : i < 64 then b[i]'h64 else a[i - 64]'(by omega) :=
  BitVec.getElem_append h

private theorem getLsbD_append64 (a b : BitVec 64) (i : Nat) :
    (a ++ b).getLsbD i = if i < 64 then b.getLsbD i else a.getLsbD (i - 64) :=
  BitVec.getLsbD_append

theorem setWidth64_extr60 (absHi lo : BitVec 64) :
    BitVec.setWidth 64 ((absHi ++ lo) >>> 60) = (absHi <<< 4) ||| (lo >>> 60) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  by_cases h4 : i < 4
  · simp [getElem_append64, h4, hi_lt, show 60 + i < 64 by omega, show 60 + i < 128 by omega]
  · have hpow : 2 ^ 64 ≤ 2 ^ (60 + i) := Nat.pow_le_pow_right (by omega) (by omega)
    have hf : lo.getLsbD (60 + i) = false := by
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt hpow)]
    simp [getElem_append64, h4, hi_lt, hf, show ¬ (60 + i < 64) by omega,
      show 60 + i < 128 by omega, show 60 + i - 64 = i - 4 by omega]

theorem extr60_eq (hi lo : BitVec 64) :
    (hi <<< 4 ||| lo >>> 60) =
      BitVec.extractLsb' 0 64 ((hi ++ lo) >>> 60) := by
  rw [← setWidth64_extr60 hi lo]
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  simp [hi_lt]

theorem extr60_from_concat (hi lo : BitVec 64) :
    BitVec.extractLsb' 60 64 (hi ++ lo) = (hi <<< 4 ||| lo >>> 60) := by
  rw [extr60_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  simp [hi_lt, Nat.add_comm]

theorem bfxil_51_eq (v : BitVec 64) :
    (0x7ff8000000000000#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 51 - 1) <<< 0) |||
      (v &&& BitVec.ofNat 64 (Nat.shiftLeft 1 51 - 1)) <<< 0) =
      (0x7ff8000000000000#64 ||| (v &&& 0x0007ffffffffffff#64)) := by
  have h1 : (0x7ff8000000000000#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 51 - 1) <<< 0)) =
      0x7ff8000000000000#64 := by decide
  have h2 : BitVec.ofNat 64 (Nat.shiftLeft 1 51 - 1) = 0x0007ffffffffffff#64 := by decide
  rw [h1, h2]; simp

theorem bfxil_48_sig (hi : BitVec 64) :
    (0x0001000000000000#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 48 - 1) <<< 0) |||
      (hi &&& BitVec.ofNat 64 (Nat.shiftLeft 1 48 - 1)) <<< 0) =
      (0x0001000000000000#64 ||| (hi &&& 0x0000ffffffffffff#64)) := by
  have h1 : (0x0001000000000000#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 48 - 1) <<< 0)) =
      0x0001000000000000#64 := by decide
  have h2 : BitVec.ofNat 64 (Nat.shiftLeft 1 48 - 1) = 0x0000ffffffffffff#64 := by decide
  rw [h1, h2]; simp

theorem ubfx_25_22_eq (absHi : BitVec 64) :
    (absHi >>> 25 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 22 - 1)) =
      (absHi >>> 25 &&& 0x003fffff#64) := by
  have h : BitVec.ofNat 64 (Nat.shiftLeft 1 22 - 1) = 0x003fffff#64 := by decide
  rw [h]

theorem add_top_4000_1 (top : BitVec 64) :
    top + 0x4000000000000001#64 = (top + 0x4000000000000000#64) + 1#64 := by bv_omega

theorem add_top32_4000_1 (top : BitVec 32) :
    top + 0x40000001#32 = (top + 0x40000000#32) + 1#32 := by bv_omega

theorem word64_leBytes128_lo_tr (x : BitVec 128) :
    word64OfBytesLE (leBytes128 x) 0 = x.extractLsb' 0 64 := by
  simp

theorem word64_leBytes128_hi_tr (x : BitVec 128) :
    word64OfBytesLE (leBytes128 x) 8 = x.extractLsb' 64 64 := by
  simp

theorem xor_eq_zero_iff_eq (a b : BitVec 64) : (a ^^^ b = 0#64) ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
    cases ha : a.getLsbD i <;> cases hbi : b.getLsbD i <;> simp_all
  · intro h; subst h; exact BitVec.xor_self

theorem or_eq_zero_iff (a b : BitVec 64) : (a ||| b = 0#64) ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun v => v.getLsbD i) h; simp at hb; simp [hb]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun v => v.getLsbD i) h; simp at hb; simp [hb]
  · rintro ⟨ha, hb⟩; rw [ha, hb]; rfl

private theorem bit6_and_64_iff (v : BitVec 64) (hv : v.toNat < 128) :
    (v &&& 64#64 = 0#64) ↔ v.toNat < 64 := by
  have hall6 : ∀ i : Fin 64, (64#64 : BitVec 64).getLsbD i.val = decide (i.val = 6) := by decide
  constructor
  · intro h
    have hb := congrArg (fun x => x.getLsbD 6) h
    simp only [BitVec.getLsbD_and, hall6 ⟨6, by omega⟩, decide_true, Bool.and_true, BitVec.getLsbD_zero] at hb
    have ht : v.toNat / 64 % 2 = 0 := by simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] using hb
    omega
  · intro hlt
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi6 : i = 6
    · subst hi6
      have hb0 : v.getLsbD 6 = false := by
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, show v.toNat / 64 = 0 by omega]
      simp only [BitVec.getLsbD_and, hb0, Bool.false_and, BitVec.getLsbD_zero]
    · simp only [BitVec.getLsbD_and, hall6 ⟨i, hi⟩, decide_eq_false hi6, Bool.and_false, BitVec.getLsbD_zero]

/-- Core 128-bit right-shift-with-sticky equivalence shared by both `__trunctfdf2` and `__trunctfsf2`. -/
theorem shift128_right_sticky
    (sigHi lo : BitVec 64) (exp bias1 : Nat)
    (hbiasMod : bias1 % 128 = 1) (hbiasLo : 128 ≤ bias1) (hbiasHi : bias1 < 2 ^ 15)
    (hexpLo : bias1 - 112 ≤ exp) (hexpHi : exp < bias1) :
    let s := bias1 - exp
    let w10 : BitVec 32 := BitVec.ofNat 32 s
    let w11 : BitVec 32 := BitVec.ofNat 32 (exp - 1)
    let w14 : BitVec 32 := w11 &&& 0x7f#32
    let x14 : BitVec 64 := BitVec.zeroExtend 64 w14
    let x10 : BitVec 64 := BitVec.zeroExtend 64 w10
    let x11inv : BitVec 64 := BitVec.zeroExtend 64 (~~~w11)
    let x15inv : BitVec 64 := BitVec.zeroExtend 64 (~~~w10)
    let stickyHi :=
      let t1 := (lo >>> 1) >>> (x11inv.toNat % 64)
      let t2 := lo <<< (x14.toNat % 64)
      let t3 := sigHi <<< (x14.toNat % 64)
      let p1 := if x14 &&& 64#64 = 0#64 then t2 else 0#64
      let p2 := if x14 &&& 64#64 = 0#64 then t3 ||| t1 else t2
      p1 ||| p2
    let shLo :=
      let t1 := (sigHi <<< 1) <<< (x15inv.toNat % 64)
      let t2 := lo >>> (x10.toNat % 64)
      let t3 := sigHi >>> (x10.toNat % 64)
      if x10 &&& 64#64 = 0#64 then t1 ||| t2 else t3
    let shHi :=
      let t3 := sigHi >>> (x10.toNat % 64)
      if x10 &&& 64#64 = 0#64 then t3 else 0#64
    let sig128 : BitVec 128 := sigHi ++ lo
    (shHi ++ shLo = sig128 >>> s) ∧
    ((stickyHi ≠ 0#64) ↔ (sig128.toNat % 2 ^ s ≠ 0)) := by
  intro s w10 w11 w14 x14 x10 x11inv x15inv stickyHi shLo shHi sig128
  have hs1 : 1 ≤ s := by omega
  have hs112 : s ≤ 112 := by omega
  have hx10Nat : x10.toNat = s := by
    simp only [x10, w10, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hx14Nat : x14.toNat = 128 - s := by
    have hm : (0x7f#32 : BitVec 32).toNat = 2 ^ 7 - 1 := by decide
    simp only [x14, w14, w11, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat, hm, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hx15inv : x15inv.toNat % 64 = (63 + 64 - (s % 64)) % 64 := by
    have hnot : (~~~w10).toNat = 2 ^ 32 - 1 - s := by
      simp only [BitVec.toNat_not, w10, BitVec.toNat_ofNat]; omega
    simp only [x15inv, BitVec.zeroExtend, BitVec.toNat_setWidth, hnot]; omega
  have hx11inv : x11inv.toNat % 64 = (s - 1) % 64 := by
    have hnot : (~~~w11).toNat = 2 ^ 32 - 1 - (exp - 1) := by
      simp only [BitVec.toNat_not, w11, BitVec.toNat_ofNat]; omega
    simp only [x11inv, BitVec.zeroExtend, BitVec.toNat_setWidth, hnot]; omega
  have hbit6_10 := bit6_and_64_iff x10 (by omega)
  have hbit6_14 := bit6_and_64_iff x14 (by omega)
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    by_cases hs64 : s < 64
    · have hc10 : x10 &&& 64#64 = 0#64 := hbit6_10.mpr (by omega)
      have hinv : x15inv.toNat % 64 = 63 - s := by omega
      have hsmod : x10.toNat % 64 = s := by omega
      simp only [shHi, shLo, hc10, ↓reduceIte, hsmod, hinv, sig128]
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight]
      by_cases hi64 : i < 64
      · simp only [hi64, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
        by_cases his : s + i < 64
        · simp only [his, ↓reduceIte]
          by_cases hi63 : i < 63 - s
          · simp [hi63]
          · simp [hi63, show i - (63 - s) = 0 by omega]
        · have hge64 : 64 ≤ s + i := by omega
          have hloF : lo.getLsbD (s + i) = false := by
            simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
              Nat.div_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by omega) hge64))]
          simp [his, hloF, show ¬ (i < 63 - s) by omega, show ¬ (i - (63 - s) < 1) by omega,
            show i - (63 - s) - 1 = s + i - 64 by omega, show i - (63 - s) < 64 by omega]
      · simp only [hi64, ↓reduceIte, show ¬ (s + i < 64) by omega]
        rw [show s + (i - 64) = s + i - 64 by omega]
    · have hc10 : ¬ (x10 &&& 64#64 = 0#64) := fun h => absurd (hbit6_10.mp h) (by omega)
      have hsmod : x10.toNat % 64 = s - 64 := by omega
      simp only [shHi, shLo, hc10, ↓reduceIte, hsmod, sig128]
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight]
      by_cases hi64 : i < 64
      · simp only [hi64, ↓reduceIte, show ¬ (s + i < 64) by omega]
        rw [show s - 64 + i = s + i - 64 by omega]
      · have hge64 : 64 ≤ s + i - 64 := by omega
        have hf : sigHi.getLsbD (s + i - 64) = false := by
          simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le sigHi.isLt (Nat.pow_le_pow_right (by omega) hge64))]
        simp [hi64, show ¬ (s + i < 64) by omega, hf]
  · have hmodNe_iff : (sig128.toNat % 2 ^ s ≠ 0) ↔ ∃ j < s, sig128.getLsbD j = true := by
      constructor
      · intro hne
        have hlt : sig128.toNat % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
        have hlt128 : sig128.toNat % 2 ^ s < 2 ^ 128 :=
          Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
        have hbvNe : BitVec.ofNat 128 (sig128.toNat % 2 ^ s) ≠ 0#128 := by
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128] at this
          exact hne this
        have hex : ∃ j < 128, (BitVec.ofNat 128 (sig128.toNat % 2 ^ s)).getLsbD j = true :=
          Classical.byContradiction fun h => hbvNe (BitVec.eq_of_getLsbD_eq fun j hj => by
            cases hb : (BitVec.ofNat 128 (sig128.toNat % 2 ^ s)).getLsbD j
            · simp
            · exact absurd ⟨j, hj, hb⟩ h)
        obtain ⟨j, _, hjb⟩ := hex
        have htb : Nat.testBit (sig128.toNat % 2 ^ s) j = true := by
          simpa [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt128] using hjb
        rw [Nat.testBit_mod_two_pow] at htb
        have ⟨hjs, htb'⟩ := Bool.and_eq_true _ _ |>.mp htb
        exact ⟨j, of_decide_eq_true hjs, by simpa [BitVec.getLsbD] using htb'⟩
      · rintro ⟨j, hjs, hjb⟩ h0
        have htb : Nat.testBit (sig128.toNat % 2 ^ s) j = true := by
          rw [Nat.testBit_mod_two_pow, decide_eq_true hjs, Bool.true_and]
          simpa [BitVec.getLsbD] using hjb
        rw [h0] at htb; simp at htb
    rw [hmodNe_iff]; clear hmodNe_iff
    have hne64_iff : ∀ v : BitVec 64, (v ≠ 0#64) ↔ ∃ k < 64, v.getLsbD k = true := fun v => by
      constructor
      · intro hne
        exact Classical.byContradiction fun h => hne (BitVec.eq_of_getLsbD_eq fun k hk => by
          cases hb : v.getLsbD k
          · simp
          · exact absurd ⟨k, hk, hb⟩ h)
      · rintro ⟨k, _, hkb⟩ h0; rw [h0] at hkb; simp at hkb
    rw [hne64_iff]; clear hne64_iff
    by_cases hs64 : s ≤ 64
    · have hc14 : ¬ (x14 &&& 64#64 = 0#64) := fun h => absurd (hbit6_14.mp h) (by omega)
      have hsh14 : x14.toNat % 64 = 64 - s := by rw [hx14Nat]; omega
      simp only [stickyHi, hc14, ↓reduceIte, hsh14, BitVec.zero_or, sig128]
      constructor
      · rintro ⟨k, hk64, hkb⟩
        rw [BitVec.getLsbD_shiftLeft] at hkb
        have ⟨⟨_, hge⟩, hlo⟩ : (k < 64 ∧ ¬ (k < 64 - s)) ∧ lo.getLsbD (k - (64 - s)) = true := by
          simpa [Bool.and_eq_true] using hkb
        refine ⟨k - (64 - s), by omega, ?_⟩
        simp [getElem_append64, show k - (64 - s) < 64 by omega, show k - (64 - s) < 128 by omega, hlo]
      · rintro ⟨j, hjs, hjb⟩
        refine ⟨j + (64 - s), by omega, ?_⟩
        have hlo : lo.getLsbD j = true := by
          simpa [getElem_append64, show j < 64 by omega, show j < 128 by omega] using hjb
        simp [show j + (64 - s) < 64 by omega, show ¬ (j + (64 - s) < 64 - s) by omega, hlo]
    · have hc14 : x14 &&& 64#64 = 0#64 := hbit6_14.mpr (by omega)
      have hsh14 : x14.toNat % 64 = 128 - s := by rw [hx14Nat]; omega
      have hinv11 : x11inv.toNat % 64 = s - 65 := by rw [hx11inv]; omega
      simp only [stickyHi, hc14, ↓reduceIte, hsh14, hinv11, sig128]
      constructor
      · rintro ⟨k, hk64, hkb⟩
        simp only [BitVec.getLsbD_or, Bool.or_eq_true] at hkb
        rcases hkb with h1 | h2 | h3
        · rw [BitVec.getLsbD_shiftLeft] at h1
          have ⟨⟨_, hge⟩, hlo⟩ : (k < 64 ∧ ¬ (k < 128 - s)) ∧ lo.getLsbD (k - (128 - s)) = true := by
            simpa [Bool.and_eq_true] using h1
          refine ⟨k - (128 - s), by omega, ?_⟩
          simp [getElem_append64, show k - (128 - s) < 64 by omega, show k - (128 - s) < 128 by omega, hlo]
        · rw [BitVec.getLsbD_shiftLeft] at h2
          have ⟨⟨_, hge⟩, hhi⟩ : (k < 64 ∧ ¬ (k < 128 - s)) ∧ sigHi.getLsbD (k - (128 - s)) = true := by
            simpa [Bool.and_eq_true] using h2
          refine ⟨64 + (k - (128 - s)), by omega, ?_⟩
          simp [getElem_append64, show ¬ (64 + (k - (128 - s)) < 64) by omega,
            show 64 + (k - (128 - s)) < 128 by omega,
            show 64 + (k - (128 - s)) - 64 = k - (128 - s) by omega, hhi]
        · rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight] at h3
          have hlt64 : 1 + (s - 65 + k) < 64 := by
            by_cases hlt : 1 + (s - 65 + k) < 64
            · exact hlt
            · exfalso
              have hge64 : 64 ≤ 1 + (s - 65 + k) := by omega
              have hf : lo.getLsbD (1 + (s - 65 + k)) = false := by
                simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
                  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by omega) hge64))]
              rw [hf] at h3; exact absurd h3 (by decide)
          refine ⟨1 + (s - 65 + k), by omega, ?_⟩
          simp [getElem_append64, hlt64, show 1 + (s - 65 + k) < 128 by omega, h3]
      · rintro ⟨j, hjs, hjb⟩
        by_cases hj64 : j < 64
        · have hlo : lo.getLsbD j = true := by
            simpa [getElem_append64, hj64, show j < 128 by omega] using hjb
          by_cases hsmall : j < s - 64
          · refine ⟨j + (128 - s), by omega, ?_⟩
            simp [show j + (128 - s) < 64 by omega,
              show ¬ (j + (128 - s) < 128 - s) by omega, hlo]
          · refine ⟨j - (s - 64), by omega, ?_⟩
            have hadd : 1 + (s - 65 + (j - (s - 64))) = j := by omega
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, hadd, hlo, Bool.or_true]
        · have hhi : sigHi.getLsbD (j - 64) = true := by
            simpa [getLsbD_append64, hj64] using hjb
          refine ⟨(j - 64) + (128 - s), by omega, ?_⟩
          simp [show (j - 64) + (128 - s) < 64 by omega,
            show ¬ ((j - 64) + (128 - s) < 128 - s) by omega, hhi]

private theorem nat_mod_mul_decomp (n a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    n % (a * b) = (n / a % b) * a + n % a := by
  have h1 := Nat.div_add_mod n a
  have h2 := Nat.div_add_mod (n / a) b
  have hlt1 : n % a < a := Nat.mod_lt n ha
  have hlt2 : n / a % b < b := Nat.mod_lt (n / a) hb
  have hsum : n = (n / a / b) * (a * b) + ((n / a % b) * a + n % a) := by
    calc n = a * (n / a) + n % a := h1.symm
      _ = a * (b * (n / a / b) + n / a % b) + n % a := by rw [h2]
      _ = a * (b * (n / a / b)) + a * (n / a % b) + n % a := by rw [Nat.mul_add]
      _ = (a * b) * (n / a / b) + (n / a % b) * a + n % a := by rw [← Nat.mul_assoc, Nat.mul_comm a (n / a % b)]
      _ = (n / a / b) * (a * b) + ((n / a % b) * a + n % a) := by rw [Nat.mul_comm (a * b), Nat.add_assoc]
  have hremLt : (n / a % b) * a + n % a < a * b := by
    have hle : (n / a % b + 1) * a ≤ b * a := Nat.mul_le_mul_right a (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm b a] at hle; omega
  have hmod : ((n / a / b) * (a * b) + ((n / a % b) * a + n % a)) % (a * b) =
      (n / a % b) * a + n % a := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hremLt]
  rw [← hsum] at hmod; exact hmod

private theorem bv64_or_one_toNat (v : BitVec 64) :
    (v ||| 1#64).toNat = if v.toNat % 2 = 0 then v.toNat + 1 else v.toNat := by
  have hlt := v.isLt
  have hone_succ : ∀ j : Nat, (1#64 : BitVec 64).getLsbD (j + 1) = false := fun j => by
    have hpow : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1lt : 1 < 2 ^ (j + 1) := Nat.lt_of_lt_of_le (by decide) hpow
    simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1lt]
  by_cases hp : v.toNat % 2 = 0
  · simp only [hp, ↓reduceIte]
    have heq : v ||| 1#64 = v + 1#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      cases i with
      | zero =>
        have h1 : (v + 1#64).getLsbD 0 = true := by
          simp [BitVec.getLsbD, Nat.testBit, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : v.toNat + 1 < 2 ^ 64)]; omega
        simp [h1]
      | succ j =>
        have hdiv : (v.toNat + 1) / 2 ^ (j + 1) = v.toNat / 2 ^ (j + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 1; omega
        have hadd : (v + 1#64).getLsbD (j + 1) = v.getLsbD (j + 1) := by
          simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
          have h1 : (1#64 : BitVec 64).toNat = 1 := by decide
          rw [h1, Nat.mod_eq_of_lt (by omega : v.toNat + 1 < 2 ^ 64), hdiv]
        simp [hadd, hone_succ j]
    rw [heq, BitVec.toNat_add]; have h1 : (1#64 : BitVec 64).toNat = 1 := by decide
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  · simp only [hp, ↓reduceIte]
    have heq : v ||| 1#64 = v := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      cases i with
      | zero =>
        have h0 : v.getLsbD 0 = true := by simp [BitVec.getLsbD, Nat.testBit]; omega
        simp [h0]
      | succ j =>
        simp [hone_succ j]
    rw [heq]

/-- Rounding-with-sticky equivalence for subnormal `f64` (`k = s + 60`). -/
theorem f64_subnormal_round_eq (sig128 : BitVec 128) (s : Nat) (hs1 : 1 ≤ s)
    (shHi shLo : BitVec 64) (sticky : Bool)
    (hsh : shHi ++ shLo = sig128 >>> s)
    (hsticky : sticky = decide (sig128.toNat % 2 ^ s ≠ 0)) :
    let qBv := (shHi <<< 4) ||| (shLo >>> 60)
    let remBv := (shLo &&& 0x0fffffffffffffff#64) ||| (if sticky then 1#64 else 0#64)
    let k := s + 60
    let q := sig128.toNat / 2 ^ k
    let rem := sig128.toNat % 2 ^ k
    let half := 2 ^ (k - 1)
    qBv = BitVec.ofNat 64 q ∧
    ((0x0800000000000000#64 < remBv) ↔ half < rem) ∧
    ((remBv = 0x0800000000000000#64) ↔ rem = half) ∧
    (qBv &&& 1#64 = BitVec.ofNat 64 (q % 2)) := by
  intro qBv remBv k q rem half
  have hshNat : shHi.toNat * 2 ^ 64 + shLo.toNat = sig128.toNat / 2 ^ s := by
    have h := congrArg BitVec.toNat hsh
    rw [toNat_append64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; exact h
  have hqEq : qBv = BitVec.ofNat 64 q := by
    dsimp only [qBv, q, k]; rw [extr60_eq, hsh]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  let P := 2 ^ s
  have hPPos : 0 < P := Nat.two_pow_pos s
  let rHi := (sig128.toNat / P) % 2 ^ 60
  let rLo := sig128.toNat % P
  have hrLoLt : rLo < P := Nat.mod_lt _ hPPos
  have hremHi : (shLo &&& 0x0fffffffffffffff#64).toNat = rHi := by
    have hm : (0x0fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 60 - 1 := by decide
    dsimp only [rHi, P]
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, ← hshNat]
    have hpow : 2 ^ 64 = 2 ^ 4 * 2 ^ 60 := by decide
    rw [hpow, ← Nat.mul_assoc, Nat.mul_add_mod_self_right]
  have hdecomp : rem = rHi * P + rLo := by
    dsimp only [rem, k, rHi, rLo, P]
    rw [Nat.pow_add]
    exact nat_mod_mul_decomp sig128.toNat (2 ^ s) (2 ^ 60) hPPos (by decide)
  have hhalfPow : half = 2 ^ 59 * P := by
    dsimp only [half, k, P]; rw [show s + 60 - 1 = 59 + s by omega, Nat.pow_add]
  have hremBvToNat : remBv.toNat =
      if sticky then (if rHi % 2 = 0 then rHi + 1 else rHi) else rHi := by
    dsimp only [remBv]
    cases sticky
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]; exact hremHi
    · simp only [↓reduceIte, bv64_or_one_toNat, hremHi]
  have hhalf64 : (0x0800000000000000#64 : BitVec 64).toNat = 2 ^ 59 := by decide
  have hStickyIff : (sticky = true) ↔ rLo ≠ 0 := by rw [hsticky]; simp [rLo, P]
  refine ⟨hqEq, ?_, ?_, ?_⟩
  · rw [BitVec.lt_def, hhalf64, hremBvToNat, hdecomp, hhalfPow]
    cases hst : sticky
    · have hz : rLo = 0 := Classical.byContradiction fun h => by
        have ht := hStickyIff.mpr h; rw [hst] at ht; exact absurd ht (by decide)
      simp only [Bool.false_eq_true, ↓reduceIte, hz, Nat.add_zero]
      constructor
      · intro h; exact Nat.mul_lt_mul_of_pos_right h hPPos
      · intro h; exact Nat.lt_of_mul_lt_mul_right h
    · have hnz : rLo ≠ 0 := hStickyIff.mp hst
      simp only [↓reduceIte]
      have h259even : (2 ^ 59 : Nat) % 2 = 0 := by decide
      constructor
      · intro h
        by_cases hgt : 2 ^ 59 < rHi
        · have h1 : (2 ^ 59 + 1) * P ≤ rHi * P := Nat.mul_le_mul_right P (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        · by_cases heq : rHi = 2 ^ 59
          · rw [heq]; omega
          · exfalso; split at h <;> omega
      · intro h
        by_cases hge : 2 ^ 59 ≤ rHi
        · by_cases heq : rHi = 2 ^ 59
          · rw [heq, h259even]; simp
          · split <;> omega
        · exfalso
          have h1 : (rHi + 1) * P ≤ 2 ^ 59 * P := Nat.mul_le_mul_right P (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
  · rw [BitVec.toNat_eq, hhalf64, hremBvToNat, hdecomp, hhalfPow]
    cases hst : sticky
    · have hz : rLo = 0 := Classical.byContradiction fun h => by
        have ht := hStickyIff.mpr h; rw [hst] at ht; exact absurd ht (by decide)
      simp only [Bool.false_eq_true, ↓reduceIte, hz, Nat.add_zero]
      constructor
      · intro h; rw [h]
      · intro h; exact Nat.eq_of_mul_eq_mul_right hPPos h
    · have hnz : rLo ≠ 0 := hStickyIff.mp hst
      simp only [↓reduceIte]
      have h259even : (2 ^ 59 : Nat) % 2 = 0 := by decide
      constructor
      · intro h; exfalso; split at h <;> omega
      · intro h; exfalso
        have hdiv : rHi = 2 ^ 59 := by
          have h1 := congrArg (· / P) h
          rw [Nat.mul_comm rHi P, Nat.mul_add_div hPPos, Nat.div_eq_of_lt hrLoLt, Nat.add_zero,
            Nat.mul_div_cancel _ hPPos] at h1
          exact h1
        rw [hdiv] at h; omega
  · rw [hqEq]
    apply BitVec.eq_of_toNat_eq
    have h1 : (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 := by decide
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, h1, Nat.and_two_pow_sub_one_eq_mod]
    have hdvd : 2 ∣ 2 ^ 64 := ⟨2 ^ 63, by decide⟩
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_of_lt (by omega : q % 2 < 2 ^ 64)]

/-- Rounding-with-sticky equivalence for subnormal `f32` (`k = s + 89`). -/
theorem f32_subnormal_round_eq (sig128 : BitVec 128) (s : Nat) (hs1 : 1 ≤ s)
    (shHi shLo : BitVec 64) (sticky : Bool)
    (hsh : shHi ++ shLo = sig128 >>> s)
    (hsticky : sticky = decide (sig128.toNat % 2 ^ s ≠ 0)) :
    let qBv : BitVec 32 := BitVec.truncate 32 (shHi >>> 25)
    let remHi : BitVec 64 := shHi &&& 0x01ffffff#64
    let remLo : BitVec 64 := shLo ||| (if sticky then 1#64 else 0#64)
    let k := s + 89
    let q := sig128.toNat / 2 ^ k
    let rem := sig128.toNat % 2 ^ k
    let half := 2 ^ (k - 1)
    qBv = BitVec.ofNat 32 q ∧
    ((0x01000000#64 < remHi ∨ (remHi = 0x01000000#64 ∧ remLo ≠ 0#64)) ↔ half < rem) ∧
    ((remHi = 0x01000000#64 ∧ remLo = 0#64) ↔ rem = half) ∧
    (qBv &&& 1#32 = BitVec.ofNat 32 (q % 2)) := by
  intro qBv remHi remLo k q rem half
  have hshNat : shHi.toNat * 2 ^ 64 + shLo.toNat = sig128.toNat / 2 ^ s := by
    have h := congrArg BitVec.toNat hsh
    rw [toNat_append64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; exact h
  have hshLoLt : shLo.toNat < 2 ^ 64 := shLo.isLt
  have hshHiDiv : shHi.toNat = sig128.toNat / 2 ^ (s + 64) := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← hshNat]; omega
  have hqEq : qBv = BitVec.ofNat 32 q := by
    apply BitVec.eq_of_toNat_eq
    simp only [qBv, q, k, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hshHiDiv, BitVec.toNat_ofNat]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  let P64 := 2 ^ (s + 64)
  have hP64Pos : 0 < P64 := Nat.two_pow_pos _
  let rLow := shLo.toNat * 2 ^ s + sig128.toNat % 2 ^ s
  have hremHiNat : remHi.toNat = (sig128.toNat / P64) % 2 ^ 25 := by
    have hm : (0x01ffffff#64 : BitVec 64).toNat = 2 ^ 25 - 1 := by decide
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, hshHiDiv]
  have hlowPart : rLow = sig128.toNat % P64 := by
    dsimp only [rLow, P64]
    have hloMod : shLo.toNat = (sig128.toNat / 2 ^ s) % 2 ^ 64 := by rw [← hshNat]; omega
    rw [hloMod, Nat.pow_add]
    exact (nat_mod_mul_decomp sig128.toNat (2 ^ s) (2 ^ 64) (Nat.two_pow_pos s) (by decide)).symm
  have hdecomp : rem = remHi.toNat * P64 + rLow := by
    rw [hlowPart, hremHiNat]
    dsimp only [rem, k, P64]
    rw [show s + 89 = (s + 64) + 25 by omega, Nat.pow_add]
    exact nat_mod_mul_decomp sig128.toNat (2 ^ (s + 64)) (2 ^ 25) hP64Pos (by decide)
  have hlowLt : rLow < P64 := by rw [hlowPart]; exact Nat.mod_lt _ hP64Pos
  have hhalfPow : half = 2 ^ 24 * P64 := by
    dsimp only [half, k, P64]; rw [show s + 89 - 1 = 24 + (s + 64) by omega, Nat.pow_add]
  have hremLoZero : (remLo = 0#64) ↔ (rLow = 0) := by
    have hpowPos : 0 < 2 ^ s := Nat.two_pow_pos s
    dsimp only [remLo, rLow]
    rw [hsticky]
    by_cases hst : sig128.toNat % 2 ^ s = 0
    · simp only [hst, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        BitVec.or_zero, Nat.add_zero]
      constructor
      · intro h; rw [h]; simp
      · intro h; apply BitVec.eq_of_toNat_eq; simp
        exact (Nat.mul_eq_zero.mp h).resolve_right (Nat.ne_of_gt hpowPos)
    · simp only [hst, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      constructor
      · intro h; have hb := congrArg (fun v => v.getLsbD 0) h; simp at hb
      · intro h; omega
  have hhalf64 : (0x01000000#64 : BitVec 64).toNat = 2 ^ 24 := by decide
  refine ⟨hqEq, ?_, ?_, ?_⟩
  · rw [BitVec.lt_def, BitVec.toNat_eq, hhalf64, ne_eq, hremLoZero, hdecomp, hhalfPow]
    constructor
    · rintro (hgt | ⟨heq, hnz⟩)
      · have h1 : (2 ^ 24 + 1) * P64 ≤ remHi.toNat * P64 := Nat.mul_le_mul_right P64 (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · rw [heq]; omega
    · intro hlt
      by_cases hgt : 2 ^ 24 < remHi.toNat
      · exact Or.inl hgt
      · by_cases heq : remHi.toNat = 2 ^ 24
        · exact Or.inr ⟨heq, by rw [heq] at hlt; omega⟩
        · exfalso
          have h1 : (remHi.toNat + 1) * P64 ≤ 2 ^ 24 * P64 := Nat.mul_le_mul_right P64 (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
  · rw [BitVec.toNat_eq, hhalf64, hremLoZero, hdecomp, hhalfPow]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2, Nat.add_zero]
    · intro h
      have hdiv : remHi.toNat = 2 ^ 24 := by
        have h1 := congrArg (· / P64) h
        rw [Nat.mul_comm remHi.toNat P64, Nat.mul_add_div hP64Pos, Nat.div_eq_of_lt hlowLt,
          Nat.add_zero, Nat.mul_div_cancel _ hP64Pos] at h1
        exact h1
      rw [hdiv] at h
      exact ⟨hdiv, by omega⟩
  · rw [hqEq]
    apply BitVec.eq_of_toNat_eq
    have h1 : (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 := by decide
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, h1, Nat.and_two_pow_sub_one_eq_mod]
    have hdvd : 2 ∣ 2 ^ 32 := ⟨2 ^ 31, by decide⟩
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_of_lt (by omega : q % 2 < 2 ^ 32)]

end

end VerifiedLibraries.MuslRust
