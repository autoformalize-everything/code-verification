/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.F128.F128Pure
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Pure.Bytes

/-!
# IEEE 754 `binary128` (`long double`) Sign, Classification, & Comparison Proofs (`F128Cmp`)

Placement-generic `AbiCallOk` proofs for all 9 `musl` / `compiler_builtins` `binary128`
sign, classification, and comparison routines in `MuslRustAtoms`:
- `fabsl` (`7` insns, `0` stack)
- `__signbitl` (`7` insns, `16` B stack)
- `copysignl` (`14` insns, `16` B stack)
- `__fpclassifyl` (`21` insns, `16` B stack)
- `__eqtf2`, `__netf2`, `__lttf2`, `__letf2` (`43` insns each, identical machine code, `64` B stack)
- `__getf2` (`38` insns, `64` B stack)

- **Layer / Role**: Untrusted machine-code proof leaf (`Role::Proof`, `0` TCB).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

public section

/-! ## 1. AAPCS64 `AbiSpec` Contracts -/

@[expose] def fabslSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.simd.v0 = f128Abs rb.simd.v0⌝

@[expose] def signbitlSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = if f128Sign rb.simd.v0 then 1#64 else 0#64⌝

@[expose] def copysignlSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.simd.v0 = f128Copysign rb.simd.v0 rb.simd.v1⌝

@[expose] def fpclassifylSpec : AbiSpec where
  stackNeed := 16
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = f128Classify rb.simd.v0⌝

@[expose] def cmpLeTf2Spec : AbiSpec where
  stackNeed := 64
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = (f128CmpLe rb.simd.v0 rb.simd.v1).zeroExtend 64⌝

@[expose] def getf2Spec : AbiSpec where
  stackNeed := 64
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = (f128CmpGe rb.simd.v0 rb.simd.v1).zeroExtend 64⌝

/-! ## 2. Existential Interface -/

/-- Existential interface bundling verified `AbiCallOk` contracts for all 9 `f128` sign,
    classification, and comparison functions at their linked symbol addresses. -/
structure F128CmpIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  fabsl_ok       : AbiCallOk onExit (pl.symAddr "fabsl") Ctx fabslSpec
  signbitl_ok    : AbiCallOk onExit (pl.symAddr "__signbitl") Ctx signbitlSpec
  copysignl_ok   : AbiCallOk onExit (pl.symAddr "copysignl") Ctx copysignlSpec
  fpclassifyl_ok : AbiCallOk onExit (pl.symAddr "__fpclassifyl") Ctx fpclassifylSpec
  eqtf2_ok       : AbiCallOk onExit (pl.symAddr "__eqtf2") Ctx cmpLeTf2Spec
  netf2_ok       : AbiCallOk onExit (pl.symAddr "__netf2") Ctx cmpLeTf2Spec
  lttf2_ok       : AbiCallOk onExit (pl.symAddr "__lttf2") Ctx cmpLeTf2Spec
  letf2_ok       : AbiCallOk onExit (pl.symAddr "__letf2") Ctx cmpLeTf2Spec
  getf2_ok       : AbiCallOk onExit (pl.symAddr "__getf2") Ctx getf2Spec

attribute [instance] F128CmpIface.isPers

/-- Persistent code context for the 9 `f128` sign, classification, and comparison atoms. -/
@[expose] def f128CmpCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded fabslAtom pl ∗
  CodeAtomLoaded signbitlAtom pl ∗
  CodeAtomLoaded copysignlAtom pl ∗
  CodeAtomLoaded fpclassifylAtom pl ∗
  CodeAtomLoaded eqtf2Atom pl ∗
  CodeAtomLoaded netf2Atom pl ∗
  CodeAtomLoaded lttf2Atom pl ∗
  CodeAtomLoaded letf2Atom pl ∗
  CodeAtomLoaded getf2Atom pl

instance instSepPersistentF128CmpCtx (pl : LinkPlacement) :
    SepPersistent (f128CmpCtx pl) := by
  unfold f128CmpCtx; infer_instance

end

/-! ## 3. Local Bitfield Helpers -/

private theorem f128Abs_bfi_eq (x : BitVec 128) :
    (BitVec.extractLsb' 64 64 x &&& 281474976710655#64 |||
      (BitVec.extractLsb' 64 64 x >>> 48 &&& 32767#64 &&& 65535#64) <<< 48) ++
      BitVec.setWidth 64 x = f128Abs x := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_mask127, toNat_append64, BitVec.toNat_setWidth]
  have hhi := toNat_hi64 x
  have hm48 := toNat_and_mask48 (x.extractLsb' 64 64)
  have hsh : ((x.extractLsb' 64 64 >>> 48 &&& 32767#64 &&& 65535#64) <<< 48).toNat =
      ((x.toNat / 2 ^ 64) / 2 ^ 48 % 2 ^ 15) * 2 ^ 48 := by
    have h1 : (x.extractLsb' 64 64 >>> 48 &&& 32767#64 &&& 65535#64).toNat =
        (x.toNat / 2 ^ 64) / 2 ^ 48 % 2 ^ 15 := by
      rw [BitVec.and_assoc,
          show (32767#64 &&& 65535#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 15 - 1) by decide,
          toNat_and_two_pow_sub_one _ 15 (by decide), BitVec.toNat_ushiftRight, hhi,
          Nat.shiftRight_eq_div_pow]
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
    have := x.isLt; exact Nat.mod_eq_of_lt (by omega)
  have hdisj : ((x.extractLsb' 64 64 &&& 281474976710655#64) |||
      (x.extractLsb' 64 64 >>> 48 &&& 32767#64 &&& 65535#64) <<< 48).toNat =
      (x.extractLsb' 64 64 &&& 281474976710655#64).toNat +
      ((x.extractLsb' 64 64 >>> 48 &&& 32767#64 &&& 65535#64) <<< 48).toNat := by
    apply toNat_or_eq_add_of_and_zero
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h48 : i < 48
    · simp [show ¬(48 ≤ i) by omega]
    · have : (281474976710655#64 : BitVec 64).getLsbD i = false := by
        rw [show (281474976710655#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 48 - 1) by decide,
            BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
        simp [h48]
      simp [this]
  rw [hdisj, show (281474976710655#64 : BitVec 64) = 0xffffffffffff#64 by decide, hm48, hhi, hsh]
  have := x.isLt; omega

private theorem f128Copysign_bfi_eq (x y : BitVec 128) :
    (BitVec.extractLsb' 64 64 x &&& 281474976710655#64 |||
      ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 x >>> 48)) &&& 32767#64 |||
          BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 y >>> 48)) &&&
            4294934528#64) &&&
        65535#64) <<< 48) ++
      BitVec.setWidth 64 x = f128Copysign x y := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  have hrhs : (f128Copysign x y).toNat = x.toNat % 2 ^ 127 + (y.toNat / 2 ^ 127) * 2 ^ 127 := by
    unfold f128Copysign
    have hybit : (y &&& 0x80000000000000000000000000000000#128).toNat = (y.toNat / 2 ^ 127) * 2 ^ 127 := by
      have : y &&& 0x80000000000000000000000000000000#128 =
          if y.toNat ≥ 2 ^ 127 then 0x80000000000000000000000000000000#128 else 0#128 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_and, show (0x80000000000000000000000000000000#128 : BitVec 128) =
            BitVec.ofNat 128 (2 ^ 127) by decide, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
        by_cases h127 : i = 127
        · subst h127
          have hbit : y.getLsbD 127 = decide (y.toNat ≥ 2 ^ 127) := by
            rw [BitVec.getLsbD_eq_getElem (by omega)]
            simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]; omega
          rw [hbit]; by_cases hy1 : y.toNat ≥ 2 ^ 127 <;> simp [hy1]
        · have hne' : ¬(127 = i) := Ne.symm h127
          have h0 : (BitVec.ofNat 128 (2 ^ 127)).getLsbD i = false := by
            rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]; simp [hne']
          split <;> simp [hne', h0]
      rw [this]; split <;> simp only [BitVec.toNat_ofNat] <;> omega
    rw [toNat_or_eq_add_of_and_zero, toNat_and_mask127, hybit]
    unfold f128Abs; rw [BitVec.and_assoc]
    have : (0x7fffffffffffffffffffffffffffffff#128 &&& (y &&& 0x80000000000000000000000000000000#128)) = 0#128 := by
      rw [BitVec.and_comm y, ← BitVec.and_assoc,
          show (0x7fffffffffffffffffffffffffffffff#128 &&& 0x80000000000000000000000000000000#128 : BitVec 128) = 0#128 by decide,
          BitVec.zero_and]
    rw [this, BitVec.and_zero]
  rw [hrhs, toNat_append64, BitVec.toNat_setWidth]
  have hmid : ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 x >>> 48)) &&& 32767#64 |||
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 y >>> 48)) &&& 4294934528#64) &&& 65535#64).toNat =
      (x.toNat / 2 ^ 112) % 2 ^ 15 + (y.toNat / 2 ^ 127) * 2 ^ 15 := by
    have h1 : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 x >>> 48)) &&& 32767#64).toNat =
        (x.toNat / 2 ^ 112) % 2 ^ 15 := by
      rw [show (32767#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 15 - 1) by decide,
          toNat_and_two_pow_sub_one _ 15 (by decide), BitVec.toNat_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_ushiftRight, toNat_hi64, Nat.shiftRight_eq_div_pow]
      omega
    have h2 : ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 y >>> 48)) &&& 4294934528#64) &&& 65535#64).toNat =
        (y.toNat / 2 ^ 127) * 2 ^ 15 := by
      rw [BitVec.and_assoc, show (4294934528#64 &&& 65535#64 : BitVec 64) = 32768#64 by decide]
      have hysh : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 y >>> 48))).toNat = y.toNat / 2 ^ 112 := by
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, toNat_hi64, Nat.shiftRight_eq_div_pow]
        omega
      have hmask : ∀ v : BitVec 64, v.toNat < 2 ^ 16 → (v &&& 32768#64).toNat = (v.toNat / 2 ^ 15) * 2 ^ 15 := by
        intro v hv
        have : v &&& 32768#64 = if v.toNat ≥ 2 ^ 15 then 32768#64 else 0#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [BitVec.getLsbD_and, show (32768#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 15) by decide,
              BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
          by_cases h15 : i = 15
          · subst h15
            have hb : v.getLsbD 15 = decide (v.toNat ≥ 2 ^ 15) := by
              rw [BitVec.getLsbD_eq_getElem (by omega)]
              simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]; omega
            rw [hb]; by_cases hv1 : v.toNat ≥ 2 ^ 15 <;> simp [hv1]
          · have hne' : ¬(15 = i) := Ne.symm h15
            have h0 : (BitVec.ofNat 64 (2 ^ 15)).getLsbD i = false := by
              rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]; simp [hne']
            split <;> simp [hne', h0]
        rw [this]; split <;> simp only [BitVec.toNat_ofNat] <;> omega
      rw [hmask _ (by omega), hysh]; omega
    have hdistrib : ∀ u v m : BitVec 64, (u ||| v) &&& m = (u &&& m) ||| (v &&& m) := by
      intro u v m; bv_bits
    rw [hdistrib,
        show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 x >>> 48)) &&& 32767#64) &&& 65535#64 =
          BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 x >>> 48)) &&& 32767#64 by
          rw [BitVec.and_assoc, show (32767#64 &&& 65535#64 : BitVec 64) = 32767#64 by decide],
        toNat_or_eq_add_of_and_zero, h1, h2]
    rw [BitVec.and_assoc, BitVec.and_assoc,
        show (4294934528#64 &&& 65535#64 : BitVec 64) = 32768#64 by decide,
        BitVec.and_comm _ 32768#64, ← BitVec.and_assoc 32767#64,
        show (32767#64 &&& 32768#64 : BitVec 64) = 0#64 by decide,
        BitVec.zero_and, BitVec.and_zero]
  have hdisj : ((x.extractLsb' 64 64 &&& 281474976710655#64) |||
      ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 x >>> 48)) &&& 32767#64 |||
          BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 y >>> 48)) &&& 4294934528#64) &&& 65535#64) <<< 48).toNat =
      (x.extractLsb' 64 64 &&& 281474976710655#64).toNat +
      (((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 x >>> 48)) &&& 32767#64 |||
          BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.extractLsb' 64 64 y >>> 48)) &&& 4294934528#64) &&& 65535#64) <<< 48).toNat := by
    apply toNat_or_eq_add_of_and_zero
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
    by_cases h48 : i < 48
    · simp [show ¬(48 ≤ i) by omega]
    · have : (281474976710655#64 : BitVec 64).getLsbD i = false := by
        rw [show (281474976710655#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 48 - 1) by decide,
            BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
        simp [h48]
      simp [this]
  rw [hdisj, show (281474976710655#64 : BitVec 64) = 0xffffffffffff#64 by decide,
      toNat_and_mask48, toNat_hi64, BitVec.toNat_shiftLeft, hmid, Nat.shiftLeft_eq]
  have hmod64 : ((x.toNat / 2 ^ 112 % 2 ^ 15 + y.toNat / 2 ^ 127 * 2 ^ 15) * 2 ^ 48) % 2 ^ 64 =
      (x.toNat / 2 ^ 112 % 2 ^ 15 + y.toNat / 2 ^ 127 * 2 ^ 15) * 2 ^ 48 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod64]; omega

/-! ## 4. Machine-Code Proofs -/

private theorem fabsl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr fabslAtom.id) (CodeAtomLoaded fabslAtom pl) fabslSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [fabslSpec]
  sym_steps
  sym_ret
  simp only [bf_bfm_ne_ubfm, Bool.false_eq_true, ↓reduceIte]
  exact f128Abs_bfi_eq rb0.simd.v0

private theorem signbitl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr signbitlAtom.id) (CodeAtomLoaded signbitlAtom pl) signbitlSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [signbitlSpec]
  sym_stack_alloc 16
  sym_steps
  sym_stack_free
  sym_ret
  simp only [bf_ubfm_eq_ubfm, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  unfold f128Sign
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, toNat_hi64, Nat.shiftRight_eq_div_pow]
  have hx := rb0.simd.v0.isLt
  by_cases h : rb0.simd.v0.toNat ≥ 2 ^ 127
  · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_ofNat]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]; omega

private theorem copysignl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr copysignlAtom.id) (CodeAtomLoaded copysignlAtom pl) copysignlSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [copysignlSpec]
  sym_stack_alloc 16
  sym_steps
  sym_stack_free
  sym_ret
  simp only [bf_bfm_ne_ubfm, bf_ubfm_eq_ubfm, ↓reduceIte, Bool.false_eq_true]
  exact f128Copysign_bfi_eq rb0.simd.v0 rb0.simd.v1

private theorem fpclassifyl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr fpclassifylAtom.id) (CodeAtomLoaded fpclassifylAtom pl) fpclassifylSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [fpclassifylSpec]
  sym_stack_alloc 16
  sym_steps
  have hexp : (BitVec.truncate 32 (rb0.simd.v0.extractLsb' 64 64 >>> 48 &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 15 - 1))).toNat = (f128Exp rb0.simd.v0).toNat := by
    rw [show BitVec.ofNat 64 (Nat.shiftLeft 1 15 - 1) = BitVec.ofNat 64 (2 ^ 15 - 1) by decide,
        BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        toNat_and_two_pow_sub_one _ 15 (by decide), BitVec.toNat_ushiftRight,
        toNat_hi64, toNat_f128Exp, Nat.shiftRight_eq_div_pow]
    have := rb0.simd.v0.isLt; omega
  have hmant : (rb0.simd.v0.extractLsb' 64 64 &&& 281474976710655#64 = 0#64 ∧
      rb0.simd.v0.extractLsb' 0 64 = 0#64) ↔ f128Mant rb0.simd.v0 = 0#112 := by
    rw [BitVec.toNat_eq, BitVec.toNat_eq, BitVec.toNat_eq,
        show (281474976710655#64 : BitVec 64) = 0xffffffffffff#64 by decide,
        toNat_and_mask48, toNat_hi64, toNat_lo64, toNat_f128Mant]
    simp only [BitVec.toNat_ofNat]
    have := rb0.simd.v0.isLt; omega
  sym_branch
  · sym_steps
    sym_stack_free
    sym_ret
    simp only [word64OfBytesLE_leBytes128_hi] at hbr
    have he0 : f128Exp rb0.simd.v0 = 0#15 := by
      apply BitVec.eq_of_toNat_eq; rw [← hexp]
      have := congrArg BitVec.toNat (beq_iff_eq.mp hbr); simpa using this
    unfold f128Classify
    simp only [he0, beq_self_eq_true, ↓reduceIte]
    by_cases hm : f128Mant rb0.simd.v0 = 0#112
    · simp only [hm, beq_self_eq_true, ↓reduceIte, hmant.mpr hm, and_self]; decide
    · simp only [beq_eq_false_iff_ne.mpr hm, Bool.false_eq_true, ↓reduceIte,
        show ¬(rb0.simd.v0.extractLsb' 64 64 &&& 281474976710655#64 = 0#64 ∧
          rb0.simd.v0.extractLsb' 0 64 = 0#64) from fun h => hm (hmant.mp h)]; decide
  · sym_steps
    simp only [word64OfBytesLE_leBytes128_hi] at hbr
    have heNe0 : f128Exp rb0.simd.v0 ≠ 0#15 := by
      intro h0
      have hne : BitVec.truncate 32 (rb0.simd.v0.extractLsb' 64 64 >>> 48 &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 15 - 1)) ≠ 0#32 := beq_eq_false_iff_ne.mp hbr
      exact hne (BitVec.eq_of_toNat_eq (by rw [hexp, h0]; rfl))
    sym_branch
    · sym_steps
      sym_stack_free
      sym_ret
      simp only [word64OfBytesLE_leBytes128_hi] at *
      have heMax : f128Exp rb0.simd.v0 = 0x7fff#15 := by
        apply BitVec.eq_of_toNat_eq; rw [← hexp]
        have := congrArg BitVec.toNat (beq_iff_eq.mp hbr); simpa using this
      unfold f128Classify
      rw [beq_eq_false_iff_ne.mpr heNe0, beq_iff_eq.mpr heMax]
      by_cases hm : f128Mant rb0.simd.v0 = 0#112
      · rw [beq_iff_eq.mpr hm]
        have ⟨h1, h2⟩ := hmant.mpr hm
        simp [h1, h2]
      · rw [beq_eq_false_iff_ne.mpr hm]
        have himp : rb0.simd.v0.extractLsb' 64 64 &&& 281474976710655#64 = 0#64 →
            ¬rb0.simd.v0.extractLsb' 0 64 = 0#64 := fun h1 h2 => hm (hmant.mp ⟨h1, h2⟩)
        split
        · decide
        · contradiction
    · sym_steps
      sym_stack_free
      sym_ret
      simp only [word64OfBytesLE_leBytes128_hi] at *
      have heNeMax : f128Exp rb0.simd.v0 ≠ 0x7fff#15 := by
        intro hmax
        have heq32 : BitVec.truncate 32 (rb0.simd.v0.extractLsb' 64 64 >>> 48 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 15 - 1)) =
            BitVec.truncate 32 32767#64 := by
          apply BitVec.eq_of_toNat_eq; rw [hexp, hmax]; rfl
        exact beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr (by simpa using hbr)) heq32
      unfold f128Classify
      simp only [beq_eq_false_iff_ne.mpr heNe0, beq_eq_false_iff_ne.mpr heNeMax, Bool.false_eq_true, ↓reduceIte]

private theorem evalAddSub_W64_SUBS_snd (a b : BitVec 64) (c : Bool) :
    (Arm64.evalAddSub RegWidth.W64 AddSubOp.SUBS a b (some c)).snd =
      some (AsmCore.AddWithCarry64 a (~~~b) c).2 := rfl

private theorem subPState_c_eq (a b : BitVec 64) :
    (AtomSep.subPState a b).c = (AsmCore.AddWithCarry64 a (~~~b) true).2.c := rfl

private theorem condHolds_CC (ps : AsmCore.PState) : ConditionHolds CondCode.CC ps = !ps.c := rfl
private theorem condHolds_GE (ps : AsmCore.PState) : ConditionHolds CondCode.GE ps = (ps.n == ps.v) := rfl
private theorem condHolds_LT (ps : AsmCore.PState) : ConditionHolds CondCode.LT ps = (ps.n != ps.v) := rfl
private theorem condHolds_NE (ps : AsmCore.PState) : ConditionHolds CondCode.NE ps = !ps.z := rfl
private theorem condHolds_EQ (ps : AsmCore.PState) : ConditionHolds CondCode.EQ ps = ps.z := rfl

private theorem bv_msb_eq_getMsbD0 (w : BitVec 64) : w.msb = w.getMsbD 0 := rfl

private theorem bne_eq_not_beq (x y : Bool) : (x != y) = !(x == y) := by
  cases x <;> cases y <;> rfl

private theorem ccmp_cset_eq_cmpLe (a b : BitVec 128)
    (hNaNa : f128IsNaN a = false) (hNaNb : f128IsNaN b = false)
    (hZ : (f128IsZero a && f128IsZero b) = false) (hLt : f128Lt a b = false) :
    BitVec.setWidth 64
      (BitVec.setWidth 32
        (if ConditionHolds CondCode.EQ
            (if a.extractLsb' 0 64 = b.extractLsb' 0 64 then
              AtomSep.subPState (a.extractLsb' 64 64) (b.extractLsb' 64 64)
            else AsmCore.PState.ofBits4 0#4) = true then
          0#64
        else 1#64)) =
      BitVec.setWidth 64 (f128CmpLe a b) := by
  unfold f128CmpLe
  rw [hNaNa, hNaNb, hZ, hLt, f128_eq_iff_lo_hi]
  by_cases hlo : a.extractLsb' 0 64 = b.extractLsb' 0 64
  · simp only [hlo, ↓reduceIte, beq_self_eq_true, Bool.true_and, condHolds_EQ, AtomSep.subPState_z]
    by_cases hhi : a.extractLsb' 64 64 = b.extractLsb' 64 64
    · simp only [hhi, beq_self_eq_true, ↓reduceIte, Bool.or_self, Bool.false_eq_true]; decide
    · simp only [beq_eq_false_iff_ne.mpr hhi, Bool.false_eq_true, ↓reduceIte, Bool.or_self]; decide
  · simp only [hlo, ↓reduceIte, beq_eq_false_iff_ne.mpr hlo, Bool.false_and, Bool.or_self,
      Bool.false_eq_true]
    decide

private theorem eqtf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr eqtf2Atom.id) (CodeAtomLoaded eqtf2Atom pl) cmpLeTf2Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [cmpLeTf2Spec]
  sym_stack_alloc 64
  sym_steps
  simp only [evalAddSub_W64_SUBS_snd, subPState_c_eq,
    word64OfBytesLE_leBytes128_lo, word64OfBytesLE_leBytes128_hi]
  sym_branch
  · -- a is NaN
    rw [condHolds_CC] at hbr
    have ha : f128IsNaN rb0.simd.v0 = true := (f128_isNaN_iff_sbcs rb0.simd.v0).symm.trans hbr
    clear hbr
    sym_steps; sym_stack_free; sym_ret
    unfold f128CmpLe; simp only [ha, Bool.true_or, ↓reduceIte]; decide
  · rw [condHolds_CC] at hbr
    have ha : f128IsNaN rb0.simd.v0 = false := (f128_isNaN_iff_sbcs rb0.simd.v0).symm.trans hbr
    clear hbr
    sym_steps
    simp only [evalAddSub_W64_SUBS_snd, subPState_c_eq,
      word64OfBytesLE_leBytes128_lo, word64OfBytesLE_leBytes128_hi]
    sym_branch
    · -- b is NaN
      rw [condHolds_CC] at hbr
      have hb : f128IsNaN rb0.simd.v1 = true := (f128_isNaN_iff_sbcs rb0.simd.v1).symm.trans hbr
      clear hbr
      sym_steps; sym_stack_free; sym_ret
      unfold f128CmpLe; simp only [ha, hb, Bool.false_or, ↓reduceIte]; decide
    · rw [condHolds_CC] at hbr
      have hb : f128IsNaN rb0.simd.v1 = false := (f128_isNaN_iff_sbcs rb0.simd.v1).symm.trans hbr
      clear hbr
      sym_steps
      sym_branch
      · -- both zero
        have hz : (f128IsZero rb0.simd.v0 && f128IsZero rb0.simd.v1) = true :=
          (f128_bothZero_iff_or rb0.simd.v0 rb0.simd.v1).symm.trans hbr
        clear hbr
        sym_steps; sym_stack_free; sym_ret
        unfold f128CmpLe
        simp only [ha, hb, hz, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; decide
      · have hz : (f128IsZero rb0.simd.v0 && f128IsZero rb0.simd.v1) = false :=
          (f128_bothZero_iff_or rb0.simd.v0 rb0.simd.v1).symm.trans hbr
        clear hbr
        sym_steps
        sym_branch
        · -- both negative
          simp only [word64OfBytesLE_leBytes128_hi, bv_msb_eq_getMsbD0] at hbr
          have hbn : (f128Sign rb0.simd.v0 && f128Sign rb0.simd.v1) = true :=
            (f128_bothNeg_iff_tst rb0.simd.v0 rb0.simd.v1).symm.trans hbr
          clear hbr
          sym_steps
          simp only [evalAddSub_W64_SUBS_snd, subPState_c_eq,
            word64OfBytesLE_leBytes128_lo, word64OfBytesLE_leBytes128_hi]
          sym_branch
          · -- b ≥s a
            rw [condHolds_GE] at hbr
            have h1 : (!f128Lt rb0.simd.v0 rb0.simd.v1) = true :=
              (f128_neg_signed_ge_iff rb0.simd.v0 rb0.simd.v1 hbn hz).symm.trans hbr
            clear hbr
            have hlt : f128Lt rb0.simd.v0 rb0.simd.v1 = false := by
              cases hf : f128Lt rb0.simd.v0 rb0.simd.v1 <;> simp [hf] at h1 ⊢
            sym_steps; sym_step; sym_steps; sym_stack_free; sym_ret
            exact ccmp_cset_eq_cmpLe rb0.simd.v0 rb0.simd.v1 ha hb hz hlt
          · -- b <s a
            rw [condHolds_GE] at hbr
            have h1 : (!f128Lt rb0.simd.v0 rb0.simd.v1) = false :=
              (f128_neg_signed_ge_iff rb0.simd.v0 rb0.simd.v1 hbn hz).symm.trans hbr
            clear hbr
            have hlt : f128Lt rb0.simd.v0 rb0.simd.v1 = true := by
              cases hf : f128Lt rb0.simd.v0 rb0.simd.v1 <;> simp [hf] at h1 ⊢
            sym_steps; sym_stack_free; sym_ret
            unfold f128CmpLe
            simp only [ha, hb, hz, hlt, f128_ne_of_lt hlt, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            decide
        · -- not both negative
          simp only [word64OfBytesLE_leBytes128_hi, bv_msb_eq_getMsbD0] at hbr
          have hbn : (f128Sign rb0.simd.v0 && f128Sign rb0.simd.v1) = false :=
            (f128_bothNeg_iff_tst rb0.simd.v0 rb0.simd.v1).symm.trans hbr
          clear hbr
          sym_steps
          simp only [evalAddSub_W64_SUBS_snd, subPState_c_eq,
            word64OfBytesLE_leBytes128_lo, word64OfBytesLE_leBytes128_hi]
          sym_branch
          · -- a ≥s b
            rw [condHolds_GE] at hbr
            have h1 : (!f128Lt rb0.simd.v0 rb0.simd.v1) = true :=
              (f128_signed_ge_iff rb0.simd.v0 rb0.simd.v1 hbn hz).symm.trans hbr
            clear hbr
            have hlt : f128Lt rb0.simd.v0 rb0.simd.v1 = false := by
              cases hf : f128Lt rb0.simd.v0 rb0.simd.v1 <;> simp [hf] at h1 ⊢
            sym_steps; sym_step; sym_steps; sym_stack_free; sym_ret
            exact ccmp_cset_eq_cmpLe rb0.simd.v0 rb0.simd.v1 ha hb hz hlt
          · -- a <s b
            rw [condHolds_GE] at hbr
            have h1 : (!f128Lt rb0.simd.v0 rb0.simd.v1) = false :=
              (f128_signed_ge_iff rb0.simd.v0 rb0.simd.v1 hbn hz).symm.trans hbr
            clear hbr
            have hlt : f128Lt rb0.simd.v0 rb0.simd.v1 = true := by
              cases hf : f128Lt rb0.simd.v0 rb0.simd.v1 <;> simp [hf] at h1 ⊢
            sym_steps; sym_stack_free; sym_ret
            unfold f128CmpLe
            simp only [ha, hb, hz, hlt, f128_ne_of_lt hlt, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            decide

private theorem netf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr netf2Atom.id) (CodeAtomLoaded netf2Atom pl) cmpLeTf2Spec :=
  abiCallOk_of_same_code (a := eqtf2Atom) rfl (by decide) rfl rfl (eqtf2_atom_ok onExit)

private theorem lttf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr lttf2Atom.id) (CodeAtomLoaded lttf2Atom pl) cmpLeTf2Spec :=
  abiCallOk_of_same_code (a := eqtf2Atom) rfl (by decide) rfl rfl (eqtf2_atom_ok onExit)

private theorem letf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr letf2Atom.id) (CodeAtomLoaded letf2Atom pl) cmpLeTf2Spec :=
  abiCallOk_of_same_code (a := eqtf2Atom) rfl (by decide) rfl rfl (eqtf2_atom_ok onExit)

private theorem getf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr getf2Atom.id) (CodeAtomLoaded getf2Atom pl) getf2Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [getf2Spec]
  sym_stack_alloc 64
  sym_step; sym_step; sym_step; sym_step
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551615#64) = 0xffffffff#64 by decide]
  sym_steps
  simp only [evalAddSub_W64_SUBS_snd, subPState_c_eq,
    word64OfBytesLE_leBytes128_lo, word64OfBytesLE_leBytes128_hi]
  sym_branch
  · -- a is NaN
    rw [condHolds_CC] at hbr
    have ha : f128IsNaN rb0.simd.v0 = true := (f128_isNaN_iff_sbcs rb0.simd.v0).symm.trans hbr
    clear hbr
    sym_steps; sym_stack_free; sym_ret
    unfold f128CmpGe; simp only [ha, Bool.true_or, ↓reduceIte]; decide
  · rw [condHolds_CC] at hbr
    have ha : f128IsNaN rb0.simd.v0 = false := (f128_isNaN_iff_sbcs rb0.simd.v0).symm.trans hbr
    clear hbr
    sym_steps
    simp only [evalAddSub_W64_SUBS_snd, subPState_c_eq,
      word64OfBytesLE_leBytes128_lo, word64OfBytesLE_leBytes128_hi]
    sym_branch
    · -- b is NaN
      rw [condHolds_CC] at hbr
      have hb : f128IsNaN rb0.simd.v1 = true := (f128_isNaN_iff_sbcs rb0.simd.v1).symm.trans hbr
      clear hbr
      sym_steps; sym_stack_free; sym_ret
      unfold f128CmpGe; simp only [ha, hb, Bool.false_or, ↓reduceIte]; decide
    · rw [condHolds_CC] at hbr
      have hb : f128IsNaN rb0.simd.v1 = false := (f128_isNaN_iff_sbcs rb0.simd.v1).symm.trans hbr
      clear hbr
      sym_steps
      sym_branch
      · -- both zero
        have hz : (f128IsZero rb0.simd.v0 && f128IsZero rb0.simd.v1) = true :=
          (f128_bothZero_iff_or rb0.simd.v0 rb0.simd.v1).symm.trans hbr
        clear hbr
        sym_steps; sym_stack_free; sym_ret
        unfold f128CmpGe f128CmpLe
        simp only [ha, hb, hz, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; decide
      · have hz : (f128IsZero rb0.simd.v0 && f128IsZero rb0.simd.v1) = false :=
          (f128_bothZero_iff_or rb0.simd.v0 rb0.simd.v1).symm.trans hbr
        clear hbr
        sym_steps
        sym_branch
        · -- both negative
          simp only [word64OfBytesLE_leBytes128_hi, bv_msb_eq_getMsbD0] at hbr
          have hbn : (f128Sign rb0.simd.v0 && f128Sign rb0.simd.v1) = true :=
            (f128_bothNeg_iff_tst rb0.simd.v0 rb0.simd.v1).symm.trans hbr
          clear hbr
          sym_steps
          simp only [evalAddSub_W64_SUBS_snd, subPState_c_eq,
            word64OfBytesLE_leBytes128_lo, word64OfBytesLE_leBytes128_hi]
          sym_branch
          · -- b ≥s a
            rw [condHolds_GE] at hbr
            have h1 : (!f128Lt rb0.simd.v0 rb0.simd.v1) = true :=
              (f128_neg_signed_ge_iff rb0.simd.v0 rb0.simd.v1 hbn hz).symm.trans hbr
            clear hbr
            have hlt : f128Lt rb0.simd.v0 rb0.simd.v1 = false := by
              cases hf : f128Lt rb0.simd.v0 rb0.simd.v1 <;> simp [hf] at h1 ⊢
            sym_steps; sym_step; sym_steps; sym_stack_free; sym_ret
            unfold f128CmpGe; simp only [ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact ccmp_cset_eq_cmpLe rb0.simd.v0 rb0.simd.v1 ha hb hz hlt
          · -- b <s a
            rw [condHolds_GE] at hbr
            have h1 : (!f128Lt rb0.simd.v0 rb0.simd.v1) = false :=
              (f128_neg_signed_ge_iff rb0.simd.v0 rb0.simd.v1 hbn hz).symm.trans hbr
            clear hbr
            have hlt : f128Lt rb0.simd.v0 rb0.simd.v1 = true := by
              cases hf : f128Lt rb0.simd.v0 rb0.simd.v1 <;> simp [hf] at h1 ⊢
            sym_steps; sym_stack_free; sym_ret
            unfold f128CmpGe f128CmpLe
            simp only [ha, hb, hz, hlt, f128_ne_of_lt hlt, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            decide
        · -- not both negative
          simp only [word64OfBytesLE_leBytes128_hi, bv_msb_eq_getMsbD0] at hbr
          have hbn : (f128Sign rb0.simd.v0 && f128Sign rb0.simd.v1) = false :=
            (f128_bothNeg_iff_tst rb0.simd.v0 rb0.simd.v1).symm.trans hbr
          clear hbr
          sym_steps
          simp only [evalAddSub_W64_SUBS_snd, subPState_c_eq,
            word64OfBytesLE_leBytes128_lo, word64OfBytesLE_leBytes128_hi]
          sym_branch
          · -- a <s b (b.lt taken!)
            rw [condHolds_LT, bne_eq_not_beq] at hbr
            have h1 : (!(!f128Lt rb0.simd.v0 rb0.simd.v1)) = true := by
              rw [← f128_signed_ge_iff rb0.simd.v0 rb0.simd.v1 hbn hz]; exact hbr
            clear hbr
            have hlt : f128Lt rb0.simd.v0 rb0.simd.v1 = true := by
              cases hf : f128Lt rb0.simd.v0 rb0.simd.v1 <;> simp [hf] at h1 ⊢
            sym_steps; sym_stack_free; sym_ret
            unfold f128CmpGe f128CmpLe
            simp only [ha, hb, hz, hlt, f128_ne_of_lt hlt, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            decide
          · -- a ≥s b
            rw [condHolds_LT, bne_eq_not_beq] at hbr
            have h1 : (!(!f128Lt rb0.simd.v0 rb0.simd.v1)) = false := by
              rw [← f128_signed_ge_iff rb0.simd.v0 rb0.simd.v1 hbn hz]; exact hbr
            clear hbr
            have hlt : f128Lt rb0.simd.v0 rb0.simd.v1 = false := by
              cases hf : f128Lt rb0.simd.v0 rb0.simd.v1 <;> simp [hf] at h1 ⊢
            sym_steps; sym_step; sym_steps; sym_stack_free; sym_ret
            unfold f128CmpGe; simp only [ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact ccmp_cset_eq_cmpLe rb0.simd.v0 rb0.simd.v1 ha hb hz hlt

public section

@[fn_spec "fabsl"]
theorem fabsl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "fabsl" = pl.atomAddr fabslAtom.id) :
    AbiCallOk onExit (pl.symAddr "fabsl")
      (CodeAtomLoaded fabslAtom pl) fabslSpec := by
  rw [hsym]; exact fabsl_atom_ok onExit pl

@[fn_spec "__signbitl"]
theorem signbitl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__signbitl" = pl.atomAddr signbitlAtom.id) :
    AbiCallOk onExit (pl.symAddr "__signbitl")
      (CodeAtomLoaded signbitlAtom pl) signbitlSpec := by
  rw [hsym]; exact signbitl_atom_ok onExit pl

@[fn_spec "copysignl"]
theorem copysignl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "copysignl" = pl.atomAddr copysignlAtom.id) :
    AbiCallOk onExit (pl.symAddr "copysignl")
      (CodeAtomLoaded copysignlAtom pl) copysignlSpec := by
  rw [hsym]; exact copysignl_atom_ok onExit pl

@[fn_spec "__fpclassifyl"]
theorem fpclassifyl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__fpclassifyl" = pl.atomAddr fpclassifylAtom.id) :
    AbiCallOk onExit (pl.symAddr "__fpclassifyl")
      (CodeAtomLoaded fpclassifylAtom pl) fpclassifylSpec := by
  rw [hsym]; exact fpclassifyl_atom_ok onExit pl

@[fn_spec "__eqtf2"]
theorem eqtf2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__eqtf2" = pl.atomAddr eqtf2Atom.id) :
    AbiCallOk onExit (pl.symAddr "__eqtf2")
      (CodeAtomLoaded eqtf2Atom pl) cmpLeTf2Spec := by
  rw [hsym]; exact eqtf2_atom_ok onExit pl

@[fn_spec "__netf2"]
theorem netf2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__netf2" = pl.atomAddr netf2Atom.id) :
    AbiCallOk onExit (pl.symAddr "__netf2")
      (CodeAtomLoaded netf2Atom pl) cmpLeTf2Spec := by
  rw [hsym]; exact netf2_atom_ok onExit pl

@[fn_spec "__lttf2"]
theorem lttf2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__lttf2" = pl.atomAddr lttf2Atom.id) :
    AbiCallOk onExit (pl.symAddr "__lttf2")
      (CodeAtomLoaded lttf2Atom pl) cmpLeTf2Spec := by
  rw [hsym]; exact lttf2_atom_ok onExit pl

@[fn_spec "__letf2"]
theorem letf2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__letf2" = pl.atomAddr letf2Atom.id) :
    AbiCallOk onExit (pl.symAddr "__letf2")
      (CodeAtomLoaded letf2Atom pl) cmpLeTf2Spec := by
  rw [hsym]; exact letf2_atom_ok onExit pl

@[fn_spec "__getf2"]
theorem getf2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__getf2" = pl.atomAddr getf2Atom.id) :
    AbiCallOk onExit (pl.symAddr "__getf2")
      (CodeAtomLoaded getf2Atom pl) getf2Spec := by
  rw [hsym]; exact getf2_atom_ok onExit pl

/-- Placement requirements for instantiating `F128CmpIface` on any concrete `LinkPlacement`. -/
@[expose] def F128CmpPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "fabsl" = pl.atomAddr fabslAtom.id ∧
  pl.symAddr "__signbitl" = pl.atomAddr signbitlAtom.id ∧
  pl.symAddr "copysignl" = pl.atomAddr copysignlAtom.id ∧
  pl.symAddr "__fpclassifyl" = pl.atomAddr fpclassifylAtom.id ∧
  pl.symAddr "__eqtf2" = pl.atomAddr eqtf2Atom.id ∧
  pl.symAddr "__netf2" = pl.atomAddr netf2Atom.id ∧
  pl.symAddr "__lttf2" = pl.atomAddr lttf2Atom.id ∧
  pl.symAddr "__letf2" = pl.atomAddr letf2Atom.id ∧
  pl.symAddr "__getf2" = pl.atomAddr getf2Atom.id

/-- Build `F128CmpIface` from `f128CmpCtx pl` and symbol-address resolution. -/
def mkF128CmpIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : F128CmpPlacement pl) : F128CmpIface onExit pl where
  Ctx := f128CmpCtx pl
  fabsl_ok := by
    rw [hPl.1]
    exact AbiCallOk.mono_ctx (by unfold f128CmpCtx; sep_cancel) (fabsl_atom_ok onExit pl)
  signbitl_ok := by
    rw [hPl.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128CmpCtx; sep_cancel) (signbitl_atom_ok onExit pl)
  copysignl_ok := by
    rw [hPl.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128CmpCtx; sep_cancel) (copysignl_atom_ok onExit pl)
  fpclassifyl_ok := by
    rw [hPl.2.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128CmpCtx; sep_cancel) (fpclassifyl_atom_ok onExit pl)
  eqtf2_ok := by
    rw [hPl.2.2.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128CmpCtx; sep_cancel) (eqtf2_atom_ok onExit pl)
  netf2_ok := by
    rw [hPl.2.2.2.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128CmpCtx; sep_cancel) (netf2_atom_ok onExit pl)
  lttf2_ok := by
    rw [hPl.2.2.2.2.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128CmpCtx; sep_cancel) (lttf2_atom_ok onExit pl)
  letf2_ok := by
    rw [hPl.2.2.2.2.2.2.2.1]
    exact AbiCallOk.mono_ctx (by unfold f128CmpCtx; sep_cancel) (letf2_atom_ok onExit pl)
  getf2_ok := by
    rw [hPl.2.2.2.2.2.2.2.2]
    exact AbiCallOk.mono_ctx (by unfold f128CmpCtx; sep_cancel) (getf2_atom_ok onExit pl)

theorem mkF128CmpIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : F128CmpPlacement pl) :
    (mkF128CmpIface onExit pl hPl).Ctx = f128CmpCtx pl := by rfl

end

end VerifiedLibraries.MuslRust
