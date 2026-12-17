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

/-!
# IEEE-754 `binary128` → `binary64` Narrowing (`__trunctfdf2`)

Placement-generic AtomSep machine-code proof for `__trunctfdf2` (`trunctfdf2Atom`, `108` insns).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Shared Step-Expression Normalizers -/

public section

theorem bfxil_48_sig_raw (hi : BitVec 64) :
    (281474976710656#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 48 - 1) |||
      hi &&& BitVec.ofNat 64 (Nat.shiftLeft 1 48 - 1)) =
      (0x0001000000000000#64 ||| (hi &&& 0x0000ffffffffffff#64)) := by
  have h1 : (281474976710656#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 48 - 1)) =
      0x0001000000000000#64 := by decide
  have h2 : BitVec.ofNat 64 (Nat.shiftLeft 1 48 - 1) = 0x0000ffffffffffff#64 := by decide
  rw [h1, h2]

theorem setWidth32_setWidth64 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem trunc32_and_7f_mask (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w &&& 545460846719#64) = w &&& 0x7f#32 := by
  have hm : BitVec.setWidth 32 545460846719#64 = 0x7f#32 := by decide
  rw [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_and, setWidth32_setWidth64, hm]

theorem trunc32_not_zeroExtend (w : BitVec 32) :
    BitVec.truncate 32 (0#64 ||| ~~~BitVec.zeroExtend 64 w) = ~~~w := by
  rw [BitVec.zero_or]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem zeroExtend_trunc32_zero :
    BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide

theorem ite_bne_zero64 {α : Type} (v : BitVec 64) (a b : α) :
    (if (v != 0#64) = true then a else b) = (if v = 0#64 then b else a) := by
  by_cases h : v = 0#64 <;> simp [h]

theorem ite_beq_zero64 {α : Type} (v : BitVec 64) (a b : α) :
    (if (v == 0#64) = true then a else b) = (if v = 0#64 then a else b) := by
  by_cases h : v = 0#64 <;> simp [h]

theorem zeroExtend_trunc32_ite_01 (c : Prop) [Decidable c] :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if c then (0#64 : BitVec 64) else 0#64 + 1#64)) =
      (if c then 0#64 else 1#64) := by
  by_cases hc : c <;> simp [hc] <;> decide

theorem subnormal_sticky_eq_ite (stickyHi : BitVec 64) (P : Prop) [Decidable P]
    (hIff : (stickyHi ≠ 0#64) ↔ P) :
    (if stickyHi = 0#64 then (0#64 : BitVec 64) else 1#64) =
      (if decide P = true then 1#64 else 0#64) := by
  by_cases hP : P
  · have hne : stickyHi ≠ 0#64 := hIff.mpr hP; simp [hP, hne]
  · have heq : stickyHi = 0#64 := Classical.byContradiction fun hne => hP (hIff.mp hne)
    simp [hP, heq]

theorem bv64_not_lt_of_le {a b : BitVec 64} (h : a ≤ b) : ¬ (b < a) := by
  rw [BitVec.lt_def]; rw [BitVec.le_def] at h; omega

theorem bv64_lt_of_not_le {a b : BitVec 64} (h : ¬ (a ≤ b)) : b < a := by
  rw [BitVec.lt_def]; rw [BitVec.le_def] at h; omega

theorem toNat_zeroExtend_ofNat32 (s : Nat) (hs : s < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 s)).toNat = s := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega)]

theorem toNat_zeroExtend_not_ofNat32 (s : Nat) :
    (BitVec.zeroExtend 64 (~~~BitVec.ofNat 32 s)).toNat = 4294967295 - s % 4294967296 := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
  have : 2 ^ 32 - 1 - s % 2 ^ 32 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]

end

private theorem setWidth128_and_sign64 (hi : BitVec 64) :
    BitVec.setWidth 128 hi &&& 9223372036854775808#128 =
      BitVec.setWidth 128 (hi &&& 0x8000000000000000#64) := by
  have hm : (9223372036854775808#128 : BitVec 128) = BitVec.setWidth 128 0x8000000000000000#64 := by decide
  rw [hm, ← BitVec.setWidth_and]

private theorem f64_inf_128 :
    (9218868437227405312#128 : BitVec 128) = BitVec.setWidth 128 0x7ff0000000000000#64 := by decide

private theorem f64_qnan_128 :
    (9221120237041090560#128 : BitVec 128) = BitVec.setWidth 128 0x7ff8000000000000#64 := by decide

private theorem f64_nanmask_128 :
    (2251799813685247#128 : BitVec 128) = BitVec.setWidth 128 0x0007ffffffffffff#64 := by decide

/-! ## 2. Machine-Code Proof: `__trunctfdf2` -/

private theorem trunctfdf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr trunctfdf2Atom.id)
      (CodeAtomLoaded trunctfdf2Atom pl) trunctfdf2Spec := by
  intro rb0 cap hsp hcap
  dsimp only [trunctfdf2Spec] at hcap ⊢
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
  · -- Branch taken (`b.hs 0x58`): non-normal (`¬ (15361 ≤ exp ∧ exp ≤ 17406)`)
    have hNotNorm : ¬ (15361 ≤ exp ∧ exp ≤ 17406) := by
      rw [← f64_normal_range_iff hi]; exact of_decide_eq_true hNorm
    sym_steps
    simp only [subPState_zero_c, evalAddSub_w64_subs_snd]
    sym_branch hNotNan
    · -- Branch taken (`b.hs 0xb0`): NOT NaN
      rw [sbcs_cs_cond] at hNotNan
      have hNoNan : ¬ (0x7fff000000000000#64 < absHi ∨ (absHi = 0x7fff000000000000#64 ∧ lo ≠ 0#64)) :=
        of_decide_eq_true hNotNan
      sym_steps
      sym_branch hLeMax
      · -- Branch taken (`b.ls 0xd4`): `absHi ≤ 0x43feffffffffffff` → `exp < 17407`
        have hExpLe : exp < 17407 := by
          have hle := of_decide_eq_true hLeMax
          rw [BitVec.le_def] at hle
          have hc : (0x43feffffffffffff#64 : BitVec 64).toNat = 17407 * 2 ^ 48 - 1 := by decide
          rw [hc] at hle
          dsimp only [exp, absHi]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
        sym_steps
        simp only [bf_ubfm_eq_ubfm, ↓reduceIte]
        sym_branch hSubOk
        · -- Branch taken (`b.ls 0xfc`): `1 ≤ 15361 - exp ≤ 112` → subnormal `f64`
          have hExpHi : exp < 15361 := by omega
          have hExpLo : 15249 ≤ exp := by
            have hle := of_decide_eq_true hSubOk
            rw [BitVec.le_def] at hle
            have h3c01 : (BitVec.truncate 32 15361#64).toNat = 15361 := by decide
            have h70 : (BitVec.truncate 32 112#64).toNat = 112 := by decide
            have hexp32 : (BitVec.truncate 32 ((hi &&& 0x7fffffffffffffff#64) >>> 48)).toNat = exp := by
              simp only [exp, absHi, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
                Nat.shiftRight_eq_div_pow]
              have := absHi_lt_2_63 hi; omega
            rw [BitVec.toNat_sub, h3c01, h70, hexp32] at hle
            omega
          let s := 15361 - exp
          let sigHi := 0x0001000000000000#64 ||| (hi &&& 0x0000ffffffffffff#64)
          let sig128 : BitVec 128 := sigHi ++ lo
          have hShift := shift128_right_sticky sigHi lo exp 15361 (by decide) (by decide) (by decide)
            (by omega) (by omega)
          obtain ⟨hShEq, hStickyIff⟩ := hShift
          have hw10Eq : BitVec.truncate 32 15361#64 -
              BitVec.truncate 32 ((hi &&& 0x7fffffffffffffff#64) >>> 48) = BitVec.ofNat 32 s := by
            apply BitVec.eq_of_toNat_eq
            have h3c01 : (BitVec.truncate 32 15361#64).toNat = 15361 := by decide
            have hexp32 : (BitVec.truncate 32 ((hi &&& 0x7fffffffffffffff#64) >>> 48)).toNat = exp := by
              simp only [exp, absHi, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
                Nat.shiftRight_eq_div_pow]
              have := absHi_lt_2_63 hi; omega
            rw [BitVec.toNat_sub, h3c01, hexp32, BitVec.toNat_ofNat]; omega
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
            ite_bne_zero64, ite_beq_zero64, zeroExtend_trunc32_ite_01]
          rw [subnormal_sticky_eq_ite _ _ hStickyIff]
          have hRound := f64_subnormal_round_eq sig128 s (by omega) _ _ (decide (sig128.toNat % 2 ^ s ≠ 0))
            hShEq rfl
          obtain ⟨hqEq, hgtIff, heqIff, hparEq⟩ := hRound
          have hs32 : s < 2 ^ 32 := by omega
          have hNatS := toNat_zeroExtend_ofNat32 s hs32
          have hNatNotS := toNat_zeroExtend_not_ofNat32 s
          dsimp only [s] at hNatS hNatNotS
          simp only [hNatS, hNatNotS, BitVec.zeroExtend] at hqEq hparEq
          sym_branch hLeHalf
          · -- `remBv ≤ half` (`b.ls 0x190`)
            sym_branch hNeHalf
            · -- `remBv ≠ half` (`b.ne 0x44` → no increment!)
              sym_steps
              sym_stack_free
              sym_ret
              · rw [setWidth128_or_sign64]
                apply congrArg (BitVec.setWidth 128)
                have hlt : ¬ (0x0800000000000000#64 < _) := bv64_not_lt_of_le (of_decide_eq_true hLeHalf)
                have h1 : ¬ (2 ^ (s + 60 - 1) < sig128.toNat % 2 ^ (s + 60)) := fun h => hlt (hgtIff.mpr h)
                have h2 : ¬ (sig128.toNat % 2 ^ (s + 60) = 2 ^ (s + 60 - 1)) := by
                  intro h; exact bne_iff_ne.mp hNeHalf (heqIff.mpr h)
                have hNotGe : ¬ (17407 ≤ exp) := by omega
                have hNotLt : ¬ (exp < 15249) := by omega
                dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNoNan hNotGe hNotLt
                dsimp only [f128ToF64]
                rw [ite_eq_right hNotNorm, ite_eq_right hNoNan, ite_eq_right hNotGe, ite_eq_right hNotLt]
                change _ ||| (hi &&& 0x8000000000000000#64) =
                  BitVec.ofNat 64 (sig128.toNat / 2 ^ (s + 60) +
                    if 2 ^ (s + 60 - 1) < sig128.toNat % 2 ^ (s + 60) ∨
                      sig128.toNat % 2 ^ (s + 60) = 2 ^ (s + 60 - 1) ∧ (sig128.toNat / 2 ^ (s + 60)) % 2 = 1
                    then 1 else 0) ||| (hi &&& 0x8000000000000000#64)
                simp only [h1, h2, false_and, or_self, ↓reduceIte, Nat.add_zero]
                rw [setWidth64_extr60, hqEq]
            · -- `remBv == half` (tie → round-to-even `+ (q &&& 1)`)
              sym_steps
              sym_stack_free
              sym_ret
              · rw [setWidth128_or_sign64]
                apply congrArg (BitVec.setWidth 128)
                have hremHalf : sig128.toNat % 2 ^ (s + 60) = 2 ^ (s + 60 - 1) :=
                  heqIff.mp (Classical.byContradiction fun hne => by
                    have ht := bne_iff_ne.mpr hne; rw [hNeHalf] at ht; exact absurd ht (by decide))
                have hNotGe : ¬ (17407 ≤ exp) := by omega
                have hNotLt : ¬ (exp < 15249) := by omega
                dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNoNan hNotGe hNotLt
                dsimp only [f128ToF64]
                rw [ite_eq_right hNotNorm, ite_eq_right hNoNan, ite_eq_right hNotGe, ite_eq_right hNotLt]
                change _ ||| (hi &&& 0x8000000000000000#64) =
                  BitVec.ofNat 64 (sig128.toNat / 2 ^ (s + 60) +
                    if 2 ^ (s + 60 - 1) < sig128.toNat % 2 ^ (s + 60) ∨
                      sig128.toNat % 2 ^ (s + 60) = 2 ^ (s + 60 - 1) ∧ (sig128.toNat / 2 ^ (s + 60)) % 2 = 1
                    then 1 else 0) ||| (hi &&& 0x8000000000000000#64)
                simp only [hremHalf, Nat.lt_irrefl, true_and, false_or]
                rw [setWidth64_extr60, hparEq, hqEq]
                by_cases hp : (sig128.toNat / 2 ^ (s + 60)) % 2 = 1
                · simp [hp, BitVec.ofNat_add, BitVec.add_comm]
                · have hp0 : (sig128.toNat / 2 ^ (s + 60)) % 2 = 0 := by omega
                  simp [hp0]
          · -- `half < remBv` (round up `+ 1`)
            sym_steps
            sym_stack_free
            sym_ret
            · rw [setWidth128_or_sign64]
              apply congrArg (BitVec.setWidth 128)
              have hgt : 0x0800000000000000#64 < _ := bv64_lt_of_not_le (of_decide_eq_false hLeHalf)
              have hremGt : 2 ^ (s + 60 - 1) < sig128.toNat % 2 ^ (s + 60) := hgtIff.mp hgt
              have hNotGe : ¬ (17407 ≤ exp) := by omega
              have hNotLt : ¬ (exp < 15249) := by omega
              dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNoNan hNotGe hNotLt
              dsimp only [f128ToF64]
              rw [ite_eq_right hNotNorm, ite_eq_right hNoNan, ite_eq_right hNotGe, ite_eq_right hNotLt]
              change _ ||| (hi &&& 0x8000000000000000#64) =
                BitVec.ofNat 64 (sig128.toNat / 2 ^ (s + 60) +
                  if 2 ^ (s + 60 - 1) < sig128.toNat % 2 ^ (s + 60) ∨
                    sig128.toNat % 2 ^ (s + 60) = 2 ^ (s + 60 - 1) ∧ (sig128.toNat / 2 ^ (s + 60)) % 2 = 1
                  then 1 else 0) ||| (hi &&& 0x8000000000000000#64)
              simp only [hremGt, true_or, ↓reduceIte]
              rw [setWidth64_extr60, hqEq, BitVec.ofNat_add]
        · -- Fallthrough: `15361 - exp > 112` → `exp < 15249` (underflow to `±0.0`)
          have hUnder : exp < 15249 := by
            have hnotle := of_decide_eq_false hSubOk
            rw [BitVec.le_def] at hnotle
            have h3c01 : (BitVec.truncate 32 15361#64).toNat = 15361 := by decide
            have h70 : (BitVec.truncate 32 112#64).toNat = 112 := by decide
            have hexp32 : (BitVec.truncate 32 ((hi &&& 0x7fffffffffffffff#64) >>> 48)).toNat = exp := by
              simp only [exp, absHi, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
                Nat.shiftRight_eq_div_pow]
              have := absHi_lt_2_63 hi; omega
            rw [BitVec.toNat_sub, h3c01, h70, hexp32] at hnotle
            omega
          sym_steps
          sym_stack_free
          sym_ret
          · rw [setWidth128_and_sign64]
            apply congrArg (BitVec.setWidth 128)
            have hNotGe : ¬ (17407 ≤ exp) := by omega
            dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNoNan hNotGe hUnder
            dsimp only [f128ToF64]
            rw [ite_eq_right hNotNorm, ite_eq_right hNoNan, ite_eq_right hNotGe, ite_eq_left hUnder]
      · -- Fallthrough: `absHi > 0x43feffffffffffff` → `17407 ≤ exp` (Inf / overflow)
        have hOv : 17407 ≤ exp := by
          have hnotle := of_decide_eq_false hLeMax
          rw [BitVec.le_def] at hnotle
          have hc : (0x43feffffffffffff#64 : BitVec 64).toNat = 17407 * 2 ^ 48 - 1 := by decide
          rw [hc] at hnotle
          dsimp only [exp, absHi]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
        sym_steps
        sym_stack_free
        sym_ret
        · rw [f64_inf_128, setWidth128_or_sign64]
          apply congrArg (BitVec.setWidth 128)
          dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNoNan hOv
          dsimp only [f128ToF64]
          rw [ite_eq_right hNotNorm, ite_eq_right hNoNan, ite_eq_left hOv]
    · -- Fallthrough: NaN
      rw [sbcs_cs_cond] at hNotNan
      have hNan : 0x7fff000000000000#64 < absHi ∨ (absHi = 0x7fff000000000000#64 ∧ lo ≠ 0#64) :=
        Classical.byContradiction (of_decide_eq_false hNotNan)
      sym_steps
      sym_stack_free
      sym_ret
      · rw [f64_qnan_128, f64_nanmask_128, ← BitVec.setWidth_and, ← BitVec.setWidth_or,
          setWidth128_or_sign64]
        apply congrArg (BitVec.setWidth 128)
        dsimp only [exp, absHi, hi, lo, x] at hNotNorm hNan
        dsimp only [f128ToF64]
        rw [ite_eq_right hNotNorm, ite_eq_left hNan, setWidth64_extr60]
  · -- Fallthrough: Normal `f64` (`15361 ≤ exp ∧ exp ≤ 17406`)
    have hIsNorm : 15361 ≤ exp ∧ exp ≤ 17406 := by
      have hf := of_decide_eq_false hNorm
      rw [f64_normal_range_iff hi] at hf
      exact Classical.byContradiction hf
    sym_steps
    sym_branch hLeHalf
    · -- `rem ≤ 2^59` (`b.ls 0x88`)
      sym_steps
      sym_stack_free
      sym_ret
      · rw [setWidth128_or_sign64]
        apply congrArg (BitVec.setWidth 128)
        have hnotgt : ¬ ((0x0800000000000000#64 : BitVec 64) < (lo &&& 0x0fffffffffffffff#64)) :=
          bv64_not_lt_of_le (of_decide_eq_true hLeHalf)
        dsimp only [exp, absHi, hi, lo, x] at hIsNorm hnotgt
        dsimp only [f128ToF64]
        rw [ite_eq_left hIsNorm, ite_eq_right hnotgt, setWidth64_extr60]
    · -- `2^59 < rem` (round up `+ 0x4000000000000001`)
      sym_steps
      sym_stack_free
      sym_ret
      · rw [setWidth128_or_sign64]
        apply congrArg (BitVec.setWidth 128)
        have hgt : (0x0800000000000000#64 : BitVec 64) < (lo &&& 0x0fffffffffffffff#64) :=
          bv64_lt_of_not_le (of_decide_eq_false hLeHalf)
        dsimp only [exp, absHi, hi, lo, x] at hIsNorm hgt
        dsimp only [f128ToF64]
        rw [ite_eq_left hIsNorm, ite_eq_left hgt, setWidth64_extr60, add_top_4000_1]

/-! ## 3. Public Interface -/

public section

/-- Persistent code context for `__trunctfdf2`. -/
@[expose] def trunctfdf2CodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded trunctfdf2Atom pl

instance instSepPersistentTrunctfdf2CodeCtx (pl : LinkPlacement) :
    SepPersistent (trunctfdf2CodeCtx pl) := by
  unfold trunctfdf2CodeCtx; infer_instance

/-- Placement condition for `__trunctfdf2`. -/
@[expose] def Trunctfdf2Placement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__trunctfdf2" = pl.atomAddr trunctfdf2Atom.id

/-- Placement-generic contract for `__trunctfdf2`. -/
@[fn_spec "__trunctfdf2"]
theorem trunctfdf2_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : Trunctfdf2Placement pl) :
    AbiCallOk onExit (pl.symAddr "__trunctfdf2") (trunctfdf2CodeCtx pl) trunctfdf2Spec := by
  rw [hPl]; exact trunctfdf2_atom_ok onExit pl

end

end VerifiedLibraries.MuslRust
