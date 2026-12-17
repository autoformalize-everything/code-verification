/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.F128.F128TruncPure
import ProofLib.BV.BitOpsEval
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.F128.F128Pure
import VerifiedLibraries.MuslRust.Proofs.F128.F128TruncD

/-!
# IEEE-754 `binary128` → `binary32` Narrowing (`__trunctfsf2`)

Placement-generic AtomSep machine-code proof for `__trunctfsf2` (`trunctfsf2Atom`, `118` insns).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Local `binary32` Normalizers -/

private theorem setWidth128_and_sign32 (s : BitVec 32) :
    BitVec.setWidth 128 s &&& 2147483648#128 =
      BitVec.setWidth 128 (s &&& 0x80000000#32) := by
  have hm : (2147483648#128 : BitVec 128) = BitVec.setWidth 128 0x80000000#32 := by decide
  rw [hm, ← BitVec.setWidth_and]

private theorem setWidth128_or_sign32 (a s : BitVec 32) :
    BitVec.setWidth 128 a ||| BitVec.setWidth 128 s &&& 2147483648#128 =
      BitVec.setWidth 128 (a ||| s &&& 0x80000000#32) := by
  rw [setWidth128_and_sign32, ← BitVec.setWidth_or]

private theorem f32_inf_128 :
    (2139095040#128 : BitVec 128) = BitVec.setWidth 128 0x7f800000#32 := by decide

private theorem f32_qnan_128 :
    (2143289344#128 : BitVec 128) = BitVec.setWidth 128 0x7fc00000#32 := by decide

private theorem f32_nanmask_128 :
    (4194303#128 : BitVec 128) = BitVec.setWidth 128 0x003fffff#32 := by decide

private theorem f32_nan_payload_comm (a : BitVec 32) :
    (a &&& 0x003fffff#32) ||| 0x7fc00000#32 = 0x7fc00000#32 ||| (a &&& 0x003fffff#32) :=
  BitVec.or_comm _ _

private theorem trunc32_extract_and_22 (absHi : BitVec 64) :
    BitVec.setWidth 32 (absHi >>> 25) &&& 0x003fffff#32 =
      BitVec.truncate 32 (absHi >>> 25 &&& 0x003fffff#64) := by
  have hm : (0x003fffff#32 : BitVec 32) = BitVec.setWidth 32 0x003fffff#64 := by decide
  rw [hm, ← BitVec.setWidth_and]

private theorem eq_of_bne_eq_false {a b : BitVec 64} (h : (a != b) = false) : a = b :=
  Classical.byContradiction fun hne => by
    have ht := bne_iff_ne.mpr hne; rw [h] at ht; exact absurd ht (by decide)

private theorem zeroExtend_trunc32_01000000 :
    BitVec.zeroExtend 64 (BitVec.truncate 32 16777216#64) = 0x01000000#64 := by decide

private theorem zeroExtend_trunc32_00000001 :
    BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide

/-! ## 2. Normal-Range Machine-Code Proof (`+ 0x24`) -/

private theorem trunctfsf2_normal_tail
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (cap : Nat) (hcap : 16 ≤ cap) (hsp_bound : 16 ≤ rb0.sp.toNat)
    (v8 v9 v10 v11 v12 v13 : BitVec 64) (ps : PState) :
    Reaches onExit (pl.atomAddr trunctfsf2Atom.id + 84#64)
      (CodeAtomLoaded trunctfsf2Atom pl ∗
        regsOwn
          { rb0 with
            x8 := v8, x9 := v9, x10 := v10, x11 := v11, x12 := v12, x13 := v13, x14 := 1#64,
            sp := rb0.sp - 16#64, pstate := ps } ∗
        ptsTo (rb0.sp - 16#64) Dfrac.full (leBytes128 rb0.simd.v0) ∗
        StackBelow (rb0.sp - 16#64) (cap - 16))
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.simd.v0 = BitVec.zeroExtend 128
            ((if v13[0] = true then
                BitVec.setWidth 32 v11 + 0x40000001#32
              else if v9 = 0#64 then
                BitVec.setWidth 32 v12 + BitVec.setWidth 32 v10
              else
                BitVec.setWidth 32 v12) |||
              (BitVec.setWidth 32 (v8 >>> 32) &&& 0x80000000#32))⌝ := by
  sym_steps
  sym_stack_free
  sym_ret
  · simp only [bf_ubfm_eq_ubfm, ↓reduceIte, setWidth128_or_sign32]
    apply congrArg (BitVec.setWidth 128)
    split
    · simp
    · split <;> simp

private theorem trunctfsf2_normal_ok
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 : MachineRegs) (cap : Nat) (hcap : 16 ≤ cap) (hsp_bound : 16 ≤ rb0.sp.toNat)
    (lo hi absHi : BitVec 64)
    (hlo : lo = rb0.simd.v0.extractLsb' 0 64)
    (hhi : hi = rb0.simd.v0.extractLsb' 64 64)
    (habs : absHi = hi &&& 0x7fffffffffffffff#64)
    (hIsNorm : 16257 ≤ (absHi >>> 48).toNat ∧ (absHi >>> 48).toNat ≤ 16510) :
    Reaches onExit (pl.atomAddr trunctfsf2Atom.id + 36#64)
      (CodeAtomLoaded trunctfsf2Atom pl ∗
        regsOwn
          { rb0 with
            x8 := hi, x9 := lo, x10 := absHi,
            x11 := absHi + 13870805377324417024#64,
            x12 := absHi + 13799310733239910400#64,
            sp := rb0.sp - 16#64,
            pstate := subPState (absHi + 13870805377324417024#64) (absHi + 13799310733239910400#64) } ∗
        ptsTo (rb0.sp - 16#64) Dfrac.full (leBytes128 rb0.simd.v0) ∗
        StackBelow (rb0.sp - 16#64) (cap - 16))
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.simd.v0 = BitVec.zeroExtend 128 (f128ToF32 rb0.simd.v0)⌝ := by
  sym_steps 12
  simp only [bf_ubfm_eq_ubfm, ↓reduceIte, subPState_zero_c, evalAddSub_w64_subs_snd,
    zeroExtend_trunc32_01000000, zeroExtend_trunc32_zero, zeroExtend_trunc32_00000001,
    sbcs_cs_cond]
  refine Reaches.mono_post ?_
    (trunctfsf2_normal_tail onExit pl rb0 cap hcap hsp_bound _ _ _ _ _ _ _)
  intro pc'
  refine sepConj_mono (Entails.refl _) (sepExists_mono fun rb' =>
    sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (pure_elim fun h => pure_intro ?_))))
  rw [h]; apply congrArg (BitVec.setWidth 128)
  have h1 : f128ToF32 rb0.simd.v0 =
      ((if 0x01000000#64 < (absHi &&& 0x01ffffff#64) ∨
          ((absHi &&& 0x01ffffff#64) = 0x01000000#64 ∧ lo ≠ 0#64) then
          BitVec.truncate 32 (absHi >>> 25) + 0x40000001#32
        else if (absHi &&& 0x01ffffff#64) = 0x01000000#64 ∧ lo = 0#64 then
          (BitVec.truncate 32 (absHi >>> 25) + 0x40000000#32) +
            (BitVec.truncate 32 (absHi >>> 25) &&& 1#32)
        else
          BitVec.truncate 32 (absHi >>> 25) + 0x40000000#32) |||
        (BitVec.truncate 32 (hi >>> 32) &&& 0x80000000#32)) := by
    dsimp only [f128ToF32]
    rw [← hlo, ← hhi, ← habs, ite_eq_left hIsNorm]
    split
    · rw [add_top32_4000_1]
    · rfl
  rw [h1]
  apply congrArg (· ||| (BitVec.setWidth 32 (hi >>> 32) &&& 0x80000000#32))
  simp only [BitVec.truncate, BitVec.zeroExtend]
  by_cases hgt : 0x01000000#64 < (absHi &&& 0x01ffffff#64) ∨
      ((absHi &&& 0x01ffffff#64) = 0x01000000#64 ∧ lo ≠ 0#64)
  · simp [hgt]
  · by_cases heq : (absHi &&& 0x01ffffff#64) = 0x01000000#64 ∧ lo = 0#64
    · simp [heq]
    · have horNe : (lo ||| ((absHi &&& 0x01ffffff#64) ^^^ 0x01000000#64)) ≠ 0#64 := fun hz =>
        heq ⟨(xor_eq_zero_iff_eq _ _).mp ((or_eq_zero_iff _ _).mp hz).2,
          ((or_eq_zero_iff _ _).mp hz).1⟩
      simp [hgt, heq, horNe]

/-! ## 3. Machine-Code Proof: `__trunctfsf2` -/

private theorem trunctfsf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr trunctfsf2Atom.id)
      (CodeAtomLoaded trunctfsf2Atom pl) trunctfsf2Spec := by
  intro rb0 cap hsp hcap
  dsimp only [trunctfsf2Spec] at hcap ⊢
  let x := rb0.simd.v0
  let lo := x.extractLsb' 0 64
  let hi := x.extractLsb' 64 64
  let absHi := hi &&& 0x7fffffffffffffff#64
  let exp := (absHi >>> 48).toNat
  sym_stack_alloc 16
  sym_steps
  have hloW : word64OfBytesLE (leBytes128 x) 0 = lo := word64_leBytes128_lo_tr x
  have hhiW : word64OfBytesLE (leBytes128 x) 8 = hi := word64_leBytes128_hi_tr x
  rw [hloW, hhiW]
  sym_branch hNorm
  · -- Branch taken (`b.hs 0x88`): non-normal (`¬ (16257 ≤ exp ∧ exp ≤ 16510)`)
    have hNotNorm : ¬ (16257 ≤ exp ∧ exp ≤ 16510) := by
      rw [← f32_normal_range_iff hi]; exact of_decide_eq_true hNorm
    sym_steps
    simp only [subPState_zero_c, evalAddSub_w64_subs_snd]
    sym_branch hNotNan
    · -- NOT NaN (`b.hs 0xb8`)
      rw [sbcs_cs_cond] at hNotNan
      have hNoNan : ¬ (0x7fff000000000000#64 < absHi ∨ (absHi = 0x7fff000000000000#64 ∧ lo ≠ 0#64)) :=
        of_decide_eq_true hNotNan
      sym_steps
      sym_branch hLeMax
      · -- `absHi ≤ 0x407effffffffffff` → `exp < 16511`
        have hExpLe : exp < 16511 := by
          have hle := of_decide_eq_true hLeMax
          rw [BitVec.le_def] at hle
          have hc : (0x407effffffffffff#64 : BitVec 64).toNat = 16511 * 2 ^ 48 - 1 := by decide
          rw [hc] at hle
          dsimp only [exp, absHi]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
        sym_steps
        simp only [bf_ubfm_eq_ubfm, ↓reduceIte]
        sym_branch hSubOk
        · -- Subnormal `f32`: `16145 ≤ exp < 16257`
          have hExpHi : exp < 16257 := by omega
          have hExpLo : 16145 ≤ exp := by
            have hle := of_decide_eq_true hSubOk
            rw [BitVec.le_def] at hle
            have h3f81 : (BitVec.truncate 32 16257#64).toNat = 16257 := by decide
            have h70 : (BitVec.truncate 32 112#64).toNat = 112 := by decide
            have hexp32 : (BitVec.truncate 32 ((hi &&& 0x7fffffffffffffff#64) >>> 48)).toNat = exp := by
              simp only [exp, absHi, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
                Nat.shiftRight_eq_div_pow]
              have := absHi_lt_2_63 hi; omega
            rw [BitVec.toNat_sub, h3f81, h70, hexp32] at hle
            omega
          let s := 16257 - exp
          let sigHi := 0x0001000000000000#64 ||| (hi &&& 0x0000ffffffffffff#64)
          let sig128 : BitVec 128 := sigHi ++ lo
          have hShift := shift128_right_sticky sigHi lo exp 16257 (by decide) (by decide) (by decide)
            (by omega) (by omega)
          obtain ⟨hShEq, hStickyIff⟩ := hShift
          have hw10Eq : BitVec.truncate 32 16257#64 -
              BitVec.truncate 32 ((hi &&& 0x7fffffffffffffff#64) >>> 48) = BitVec.ofNat 32 s := by
            apply BitVec.eq_of_toNat_eq
            have h3f81 : (BitVec.truncate 32 16257#64).toNat = 16257 := by decide
            have hexp32 : (BitVec.truncate 32 ((hi &&& 0x7fffffffffffffff#64) >>> 48)).toNat = exp := by
              simp only [exp, absHi, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
                Nat.shiftRight_eq_div_pow]
              have := absHi_lt_2_63 hi; omega
            rw [BitVec.toNat_sub, h3f81, hexp32, BitVec.toNat_ofNat]; omega
          have hw11Eq : BitVec.truncate 32 ((hi &&& 0x7fffffffffffffff#64) >>> 48) -
              BitVec.truncate 32 1#64 = BitVec.ofNat 32 (exp - 1) := by
            apply BitVec.eq_of_toNat_eq
            have h1c : (BitVec.truncate 32 1#64).toNat = 1 := by decide
            have hexp32 : (BitVec.truncate 32 ((hi &&& 0x7fffffffffffffff#64) >>> 48)).toNat = exp := by
              simp only [exp, absHi, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
                Nat.shiftRight_eq_div_pow]
              have := absHi_lt_2_63 hi; omega
            rw [BitVec.toNat_sub, h1c, hexp32, BitVec.toNat_ofNat]; omega
          sym_steps
          simp only [bf_ubfm_eq_ubfm, Bool.true_and, decide_true, ↓reduceIte, bfxil_48_sig_raw,
            hw10Eq, hw11Eq, trunc32_and_7f_mask, zeroExtend_trunc32_zero, trunc32_not_zeroExtend,
            ite_bne_zero64, ite_beq_zero64, zeroExtend_trunc32_ite_01, zeroExtend_trunc32_01000000,
            subPState_zero_c, evalAddSub_w64_subs_snd]
          rw [subnormal_sticky_eq_ite _ _ hStickyIff]
          have hRound := f32_subnormal_round_eq sig128 s (by omega) _ _ (decide (sig128.toNat % 2 ^ s ≠ 0))
            hShEq rfl
          obtain ⟨hqEq, hgtIff, heqIff, hparEq⟩ := hRound
          have hs32 : s < 2 ^ 32 := by omega
          have hNatS := toNat_zeroExtend_ofNat32 s hs32
          dsimp only [s] at hNatS
          simp only [hNatS, BitVec.zeroExtend, BitVec.truncate] at hqEq hparEq
          sym_branch hNotGt
          · -- `¬ (half < rem)` (`b.hs 0x1ac`)
            rw [sbcs_cs_cond] at hNotGt
            have hLeHalf : ¬ (2 ^ (s + 89 - 1) < sig128.toNat % 2 ^ (s + 89)) := by
              intro h; exact of_decide_eq_true hNotGt (hgtIff.mpr h)
            sym_steps
            sym_branch hNeHalf
            · -- `rem ≠ half` (`cbnz x10, 0x70`)
              sym_steps
              sym_stack_free
              sym_ret
              · simp only [bf_ubfm_eq_ubfm, ↓reduceIte, setWidth128_or_sign32]
                apply congrArg (BitVec.setWidth 128)
                have hNotEq : ¬ (sig128.toNat % 2 ^ (s + 89) = 2 ^ (s + 89 - 1)) := by
                  intro h
                  have ⟨h1, h2⟩ := heqIff.mpr h
                  have hz : (_ ||| (_ ^^^ 0x01000000#64)) = 0#64 := (or_eq_zero_iff _ _).mpr ⟨h2, (xor_eq_zero_iff_eq _ _).mpr h1⟩
                  exact bne_iff_ne.mp hNeHalf hz
                have hNotGe : ¬ (16511 ≤ exp) := by omega
                have hNotLt : ¬ (exp < 16145) := by omega
                dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNoNan hNotGe hNotLt
                dsimp only [f128ToF32]
                rw [ite_eq_right hNotNorm, ite_eq_right hNoNan, ite_eq_right hNotGe, ite_eq_right hNotLt]
                change _ ||| (BitVec.truncate 32 (hi >>> 32) &&& 0x80000000#32) =
                  BitVec.ofNat 32 (sig128.toNat / 2 ^ (s + 89) +
                    if 2 ^ (s + 89 - 1) < sig128.toNat % 2 ^ (s + 89) ∨
                      sig128.toNat % 2 ^ (s + 89) = 2 ^ (s + 89 - 1) ∧ (sig128.toNat / 2 ^ (s + 89)) % 2 = 1
                    then 1 else 0) ||| (BitVec.truncate 32 (hi >>> 32) &&& 0x80000000#32)
                simp only [hLeHalf, hNotEq, false_and, or_self, ↓reduceIte, Nat.add_zero]
                rw [hqEq]
            · -- `rem == half` (tie → round-to-even `+ (q &&& 1)`)
              sym_steps
              sym_stack_free
              sym_ret
              · simp only [bf_ubfm_eq_ubfm, ↓reduceIte, setWidth128_or_sign32]
                apply congrArg (BitVec.setWidth 128)
                have hEq0 := eq_of_bne_eq_false hNeHalf
                have ⟨hlo0, hxor0⟩ := (or_eq_zero_iff _ _).mp hEq0
                have hhiEq := (xor_eq_zero_iff_eq _ _).mp hxor0
                have hremHalf : sig128.toNat % 2 ^ (s + 89) = 2 ^ (s + 89 - 1) := heqIff.mp ⟨hhiEq, hlo0⟩
                have hNotGe : ¬ (16511 ≤ exp) := by omega
                have hNotLt : ¬ (exp < 16145) := by omega
                dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNoNan hNotGe hNotLt
                dsimp only [f128ToF32]
                rw [ite_eq_right hNotNorm, ite_eq_right hNoNan, ite_eq_right hNotGe, ite_eq_right hNotLt]
                change _ ||| (BitVec.truncate 32 (hi >>> 32) &&& 0x80000000#32) =
                  BitVec.ofNat 32 (sig128.toNat / 2 ^ (s + 89) +
                    if 2 ^ (s + 89 - 1) < sig128.toNat % 2 ^ (s + 89) ∨
                      sig128.toNat % 2 ^ (s + 89) = 2 ^ (s + 89 - 1) ∧ (sig128.toNat / 2 ^ (s + 89)) % 2 = 1
                    then 1 else 0) ||| (BitVec.truncate 32 (hi >>> 32) &&& 0x80000000#32)
                simp only [hremHalf, Nat.lt_irrefl, true_and, false_or]
                rw [hparEq, hqEq]
                by_cases hp : (sig128.toNat / 2 ^ (s + 89)) % 2 = 1
                · simp [hp, BitVec.ofNat_add, BitVec.add_comm]
                · have hp0 : (sig128.toNat / 2 ^ (s + 89)) % 2 = 0 := by omega
                  simp [hp0]
          · -- `half < rem` (round up `+ 1`)
            rw [sbcs_cs_cond] at hNotGt
            have hGtHalf : 2 ^ (s + 89 - 1) < sig128.toNat % 2 ^ (s + 89) :=
              hgtIff.mp (Classical.byContradiction (of_decide_eq_false hNotGt))
            sym_steps
            sym_stack_free
            sym_ret
            · simp only [bf_ubfm_eq_ubfm, ↓reduceIte, setWidth128_or_sign32]
              apply congrArg (BitVec.setWidth 128)
              have hNotGe : ¬ (16511 ≤ exp) := by omega
              have hNotLt : ¬ (exp < 16145) := by omega
              dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNoNan hNotGe hNotLt
              dsimp only [f128ToF32]
              rw [ite_eq_right hNotNorm, ite_eq_right hNoNan, ite_eq_right hNotGe, ite_eq_right hNotLt]
              change _ ||| (BitVec.truncate 32 (hi >>> 32) &&& 0x80000000#32) =
                BitVec.ofNat 32 (sig128.toNat / 2 ^ (s + 89) +
                  if 2 ^ (s + 89 - 1) < sig128.toNat % 2 ^ (s + 89) ∨
                    sig128.toNat % 2 ^ (s + 89) = 2 ^ (s + 89 - 1) ∧ (sig128.toNat / 2 ^ (s + 89)) % 2 = 1
                  then 1 else 0) ||| (BitVec.truncate 32 (hi >>> 32) &&& 0x80000000#32)
              simp only [hGtHalf, true_or, ↓reduceIte]
              rw [hqEq, BitVec.ofNat_add]
        · -- Underflow to `±0.0`: `exp < 16145`
          have hUnder : exp < 16145 := by
            have hnotle := of_decide_eq_false hSubOk
            rw [BitVec.le_def] at hnotle
            have h3f81 : (BitVec.truncate 32 16257#64).toNat = 16257 := by decide
            have h70 : (BitVec.truncate 32 112#64).toNat = 112 := by decide
            have hexp32 : (BitVec.truncate 32 ((hi &&& 0x7fffffffffffffff#64) >>> 48)).toNat = exp := by
              simp only [exp, absHi, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
                Nat.shiftRight_eq_div_pow]
              have := absHi_lt_2_63 hi; omega
            rw [BitVec.toNat_sub, h3f81, h70, hexp32] at hnotle
            omega
          sym_steps
          sym_stack_free
          sym_ret
          · simp only [bf_ubfm_eq_ubfm, ↓reduceIte, setWidth128_and_sign32]
            apply congrArg (BitVec.setWidth 128)
            have hNotGe : ¬ (16511 ≤ exp) := by omega
            dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNoNan hNotGe hUnder
            dsimp only [f128ToF32]
            rw [ite_eq_right hNotNorm, ite_eq_right hNoNan, ite_eq_right hNotGe, ite_eq_left hUnder]
      · -- Overflow / Inf: `16511 ≤ exp`
        have hOv : 16511 ≤ exp := by
          have hnotle := of_decide_eq_false hLeMax
          rw [BitVec.le_def] at hnotle
          have hc : (0x407effffffffffff#64 : BitVec 64).toNat = 16511 * 2 ^ 48 - 1 := by decide
          rw [hc] at hnotle
          dsimp only [exp, absHi]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
        sym_steps
        sym_stack_free
        sym_ret
        · simp only [bf_ubfm_eq_ubfm, ↓reduceIte, f32_inf_128, setWidth128_or_sign32]
          apply congrArg (BitVec.setWidth 128)
          dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNoNan hOv
          dsimp only [f128ToF32]
          rw [ite_eq_right hNotNorm, ite_eq_right hNoNan, ite_eq_left hOv]
    · -- NaN
      rw [sbcs_cs_cond] at hNotNan
      have hNan : 0x7fff000000000000#64 < absHi ∨ (absHi = 0x7fff000000000000#64 ∧ lo ≠ 0#64) :=
        Classical.byContradiction (of_decide_eq_false hNotNan)
      sym_steps
      sym_stack_free
      sym_ret
      · simp only [bf_ubfm_eq_ubfm, ↓reduceIte, f32_nanmask_128, f32_qnan_128,
          ← BitVec.setWidth_and, ← BitVec.setWidth_or, setWidth128_or_sign32]
        apply congrArg (BitVec.setWidth 128)
        dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNan
        dsimp only [f128ToF32]
        rw [ite_eq_right hNotNorm, ite_eq_left hNan, f32_nan_payload_comm, trunc32_extract_and_22]
  · -- Normal `f32`: `16257 ≤ exp ∧ exp ≤ 16510`
    have hIsNorm : 16257 ≤ exp ∧ exp ≤ 16510 := by
      have hf := of_decide_eq_false hNorm
      rw [f32_normal_range_iff hi] at hf
      exact Classical.byContradiction hf
    exact trunctfsf2_normal_ok onExit pl rb0 cap hcap hsp_bound lo hi absHi rfl rfl rfl hIsNorm

/-! ## 4. Public Interface -/

public section

/-- Persistent code context for `__trunctfsf2`. -/
@[expose] def trunctfsf2CodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded trunctfsf2Atom pl

instance instSepPersistentTrunctfsf2CodeCtx (pl : LinkPlacement) :
    SepPersistent (trunctfsf2CodeCtx pl) := by
  unfold trunctfsf2CodeCtx; infer_instance

/-- Placement condition for `__trunctfsf2`. -/
@[expose] def Trunctfsf2Placement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__trunctfsf2" = pl.atomAddr trunctfsf2Atom.id

/-- Placement-generic contract for `__trunctfsf2`. -/
@[fn_spec "__trunctfsf2"]
theorem trunctfsf2_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : Trunctfsf2Placement pl) :
    AbiCallOk onExit (pl.symAddr "__trunctfsf2") (trunctfsf2CodeCtx pl) trunctfsf2Spec := by
  rw [hPl]; exact trunctfsf2_atom_ok onExit pl

end

end VerifiedLibraries.MuslRust
