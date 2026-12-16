/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBignumModel
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBigMulPow2
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBigMulDigits
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBignumV4

/-!
# `Big32x40` Arithmetic & `dragon::mul_pow10` (`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecBignum`)

Machine-code `AbiCallOk` contracts over abstract `pl : LinkPlacement` for Rust
`core::num::imp::bignum::Big32x40` and `core::num::imp::flt2dec::strategy::dragon::mul_pow10`:
1. Canonical base-`2^32` bignum representation (`Flt2DecBignumModel`).
2. `Big32x40::mul_pow2` (`Flt2DecBigMulPow2`).
3. `Big32x40::mul_digits` (`Flt2DecBigMulDigits`).
4. `dragon::mul_pow10` (`Flt2DecBignumV4` over `.rodata` tables `POW10`, `POW5TO{16..256}`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.FloatV4

/-! ## `BignumLoadedCtx` & `dragonMulPow10Spec` -/

/-- Persistent loaded-context bundle for `Big32x40::{mul_pow2, mul_digits}`,
    `dragon::mul_pow10`, and all `.rodata` power-of-5/10 tables (`POW10`, `POW5TO{16..256}`). -/
@[expose] def BignumLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom pl ∗
  CodeAtomLoaded rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom pl ∗
  CodeAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom pl ∗
  RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom pl ∗
  RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom pl ∗
  RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom pl ∗
  RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom pl ∗
  RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom pl ∗
  RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom pl ∗
  ⌜pl.symAddr big32x40MulPow2Sym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id ∧
   pl.symAddr big32x40MulDigitsSym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom.id ∧
   pl.symAddr dragonMulPow10Sym = pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id⌝

instance instSepPersistentBignumLoadedCtx (pl : LinkPlacement) :
    SepPersistent (BignumLoadedCtx pl) := by
  unfold BignumLoadedCtx
  infer_instance

/-- ABI specification for `dragon::mul_pow10(self : &mut Big32x40, n : usize) -> &mut Big32x40`. -/
@[expose] def dragonMulPow10Spec (ptr : BitVec 64) (v n : Nat) : AbiSpec :=
  { stackNeed := 208
    pre := fun rb =>
      ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 n ∧ n < 512 ∧
       (0 < v ∨ n = 0) ∧ v * 10 ^ n < 2 ^ 1280⌝ ∗
      Big32x40Own ptr v
    post := fun _ rb' =>
      ⌜rb'.x0 = ptr⌝ ∗
      Big32x40Own ptr (v * 10 ^ n) }

/-! ## Private `.rodata` & Pure Math Helpers -/

private theorem rodata_u32_extract {atom : ObjDataAtom} {pl : LinkPlacement}
    {ds : List (BitVec 32)}
    (hrelocs : atom.relocs = []) (hsize : atom.size = 4 * ds.length)
    (hbytes : atom.bytes = u32ListBytes ds) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + 4 * ds.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded (u32ListBytes ds) := by
  have hbnd : RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + 4 * ds.length ≤ 2 ^ 64⌝ := by
    refine Entails.trans (roDataAtomLoaded_bounds atom pl) ?_
    apply pure_elim; intro ⟨_, h2⟩
    rw [hsize] at h2; exact pure_intro (Nat.le_trans h2 (by decide))
  have hpts : RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id) .discarded (u32ListBytes ds) := by
    have h := roDataAtomLoaded_noRelocs (atom := atom) (pl := pl) hrelocs
      (by rw [hbytes, u32ListBytes_length, hsize])
    rwa [hbytes] at h
  refine Entails.trans (by sep_perm : RODataAtomLoaded atom pl ⊢
    RODataAtomLoaded atom pl ∗ RODataAtomLoaded atom pl) ?_
  exact sepConj_mono hbnd hpts

private theorem dragonPow10_extract (pl : LinkPlacement) :
    RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom pl ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id).toNat + 4 * dragonPow10Limbs.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id) .discarded (u32ListBytes dragonPow10Limbs) :=
  rodata_u32_extract (by decide) (by decide) dragonPow10_bytes_eq

private theorem dragonPow5To16_extract (pl : LinkPlacement) :
    RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom pl ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id).toNat + 4 * (bigOfNat (5 ^ 16)).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 16))) :=
  rodata_u32_extract (by decide) (by rw [bigOfNat_pow5_lengths.1]; decide) dragonPow5To16_bytes_eq

private theorem dragonPow5To32_extract (pl : LinkPlacement) :
    RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom pl ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id).toNat + 4 * (bigOfNat (5 ^ 32)).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 32))) :=
  rodata_u32_extract (by decide) (by rw [bigOfNat_pow5_lengths.2.1]; decide) dragonPow5To32_bytes_eq

private theorem dragonPow5To64_extract (pl : LinkPlacement) :
    RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom pl ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id).toNat + 4 * (bigOfNat (5 ^ 64)).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 64))) :=
  rodata_u32_extract (by decide) (by rw [bigOfNat_pow5_lengths.2.2.1]; decide) dragonPow5To64_bytes_eq

private theorem dragonPow5To128_extract (pl : LinkPlacement) :
    RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom pl ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id).toNat + 4 * (bigOfNat (5 ^ 128)).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 128))) :=
  rodata_u32_extract (by decide) (by rw [bigOfNat_pow5_lengths.2.2.2.1]; decide) dragonPow5To128_bytes_eq

private theorem dragonPow5To256_extract (pl : LinkPlacement) :
    RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom pl ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id).toNat + 4 * (bigOfNat (5 ^ 256)).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 256))) :=
  rodata_u32_extract (by decide) (by rw [bigOfNat_pow5_lengths.2.2.2.2]; decide) dragonPow5To256_bytes_eq

private theorem dragonPow10Limbs_getElem_val (k : Nat) (hk : k < 8) :
    (dragonPow10Limbs[k]'(by simp [dragonPow10Limbs]; omega)).toNat = 10 ^ k := by
  have h : ∀ m : Fin 8, (dragonPow10Limbs[m.val]'(Nat.lt_trans m.isLt (by decide))).toNat = 10 ^ m.val := by
    decide
  exact h ⟨k, hk⟩

private theorem dragonPow10Limbs_shr_val (k : Nat) (hk : k < 8) :
    ((dragonPow10Limbs[k]'(by simp [dragonPow10Limbs]; omega)) >>> (((BitVec.ofNat 64 k).truncate 32).toNat % 32)).toNat =
      5 ^ k := by
  have h : ∀ m : Fin 8,
      ((dragonPow10Limbs[m.val]'(Nat.lt_trans m.isLt (by decide))) >>>
        (((BitVec.ofNat 64 m.val).truncate 32).toNat % 32)).toNat = 5 ^ m.val := by
    decide
  exact h ⟨k, hk⟩

private theorem bv64_and7_eq (n : Nat) (hn : n < 512) :
    (BitVec.ofNat 64 n) &&& 0x7#64 = BitVec.ofNat 64 (n % 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 by decide,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show n % 8 < 2 ^ 64 by omega)]

private theorem bv64_and_bit_eq_zero (n k : Nat) (hn : n < 512) (hk : k < 10) :
    ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k)) == 0#64) = !(n.testBit k) := by
  have h2k : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hbit : ∀ j : Nat, (n &&& 2 ^ k).testBit j = (decide (j = k) && n.testBit k) := by
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have hzero : (n &&& 2 ^ k = 0) ↔ n.testBit k = false := by
    constructor
    · intro hz
      have := hbit k
      rw [hz, Nat.zero_testBit] at this
      simpa using this.symm
    · intro hbf
      apply Nat.eq_of_testBit_eq
      intro j
      rw [hbit j, hbf, Bool.and_false, Nat.zero_testBit]
  have hbv : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k) = 0#64) ↔ n.testBit k = false := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_zero, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt h2k]
    exact hzero
  cases hb : n.testBit k
  · simp [hbv.mpr hb]
  · have hne : BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k) ≠ 0#64 := fun h => by
      have := hbv.mp h; rw [hb] at this; cases this
    simp [beq_false_of_ne hne]

private theorem bv64_and_bit_ne_zero (n k : Nat) (hn : n < 512) (hk : k < 10) :
    ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k)) != 0#64) = n.testBit k := by
  simp only [bne, bv64_and_bit_eq_zero n k hn hk, Bool.not_not]

private theorem testBit_eq_div_mod2 (n k : Nat) :
    (if n.testBit k then 1 else 0) = (n / 2 ^ k) % 2 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  split <;> rename_i h
  · simp only [bne_iff_ne, ne_eq] at h; omega
  · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h; omega

private theorem testBit_ite_mul (n k c : Nat) :
    (if n.testBit k then c else 0) = c * ((n / 2 ^ k) % 2) := by
  have h := testBit_eq_div_mod2 n k
  cases ht : n.testBit k <;> simp [ht] at h ⊢ <;> rw [← h] <;> simp

private theorem pow5_bit_decomp (n : Nat) (hn : n < 512) :
    n = n % 8 +
        (if n.testBit 3 then 8 else 0) +
        (if n.testBit 4 then 16 else 0) +
        (if n.testBit 5 then 32 else 0) +
        (if n.testBit 6 then 64 else 0) +
        (if n.testBit 7 then 128 else 0) +
        (if n.testBit 8 then 256 else 0) := by
  rw [testBit_ite_mul, testBit_ite_mul, testBit_ite_mul,
      testBit_ite_mul, testBit_ite_mul, testBit_ite_mul]
  omega

private theorem pow5_mul_pow2_eq_pow10 (n : Nat) : 5 ^ n * 2 ^ n = 10 ^ n := by
  rw [← Nat.mul_pow]

private theorem pow5_le_pow10 (e n : Nat) (hle : e ≤ n) : 5 ^ e ≤ 10 ^ n := by
  calc 5 ^ e ≤ 5 ^ n := Nat.pow_le_pow_right (by decide) hle
    _ ≤ 10 ^ n := Nat.pow_le_pow_left (by decide) n

private theorem bv32_insertBits_5f5e1 :
    (bvInsertBits 16 16 (0x0000f5e1#32 : BitVec 32) 0x00000005#32).zeroExtend 64 =
      (0x5f5e1#32 : BitVec 32).zeroExtend 64 := by
  decide

private theorem dragon_bigBuf_to_own {ptr : BitVec 64} {arr : List (BitVec 32)} {val : Nat}
    (hptr_bnd : ptr.toNat + 168 ≤ 2 ^ 64) (harr : arr.length = 40)
    (htake : arr.take (bigOfNat val).length = bigOfNat val)
    (hzero : ∀ t, (bigOfNat val).length ≤ t → (ht2 : t < 40) → arr[t]'(by omega) = 0#32) :
    ptsTo ptr .full (bigBufBytes arr (BitVec.ofNat 64 (bigOfNat val).length)) ⊢
      Big32x40Own ptr val := by
  unfold bigBufBytes Big32x40Own ptsToU64
  have h1 := ptsTo_append (addr := ptr) (dq := .full)
    (bs1 := u32ListBytes arr) (bs2 := Arm64.leBytes64 (BitVec.ofNat 64 (bigOfNat val).length))
    (by rw [u32ListBytes_length, harr]; simp [Arm64.leBytes64])
  rw [u32ListBytes_length, harr] at h1
  have hle : (bigOfNat val).length ≤ 40 := by
    have := congrArg List.length htake
    simp only [List.length_take, harr] at this; omega
  have hsplit : arr = bigOfNat val ++ List.replicate (40 - (bigOfNat val).length) 0#32 :=
    arr_eq_append_replicate_zero harr htake hzero
  have h160 : BitVec.ofNat 64 (4 * 40) = 0xa0#64 := rfl
  rw [h160] at h1
  rw [h1, hsplit]
  refine Entails.trans (by sep_perm :
    ptsTo ptr .full (u32ListBytes (bigOfNat val ++ List.replicate (40 - (bigOfNat val).length) 0#32)) ∗
    ptsTo (ptr + 0xa0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 (bigOfNat val).length)) ⊢
    emp ∗ (ptsTo ptr .full (u32ListBytes (bigOfNat val ++ List.replicate (40 - (bigOfNat val).length) 0#32)) ∗
           ptsTo (ptr + 0xa0#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 (bigOfNat val).length)))) ?_
  exact sepConj_mono (pure_intro ⟨hptr_bnd, hle⟩) Entails.rfl

private theorem dragon_mul_small_step_math {sz rem' : Nat} {m : BitVec 32}
    {orig arr : List (BitVec 32)} {carry : BitVec 64}
    (hsz40 : sz ≤ 40) (hrem_le : rem' + 1 ≤ sz)
    (horig : orig.length = 40) (harr : arr.length = 40)
    (hhi : ∀ t (_ht1 : sz - (rem' + 1) ≤ t) (ht2 : t < 40), arr[t]'(by omega) = orig[t]'(by omega))
    (hc_lt : carry.toNat < 2 ^ 32)
    (hinv : bigVal (arr.take (sz - (rem' + 1))) + carry.toNat * 2 ^ (32 * (sz - (rem' + 1))) =
      bigVal (orig.take (sz - (rem' + 1))) * m.toNat) :
    let i := sz - (rem' + 1)
    let d := arr[i]'(by omega)
    let prod64 := carry + d.zeroExtend 64 * m.zeroExtend 64
    let carry' := prod64 >>> 32
    let lo := prod64.truncate 32
    carry'.toNat < 2 ^ 32 ∧
    bigVal ((arr.set i lo).take (i + 1)) + carry'.toNat * 2 ^ (32 * (i + 1)) =
      bigVal (orig.take (i + 1)) * m.toNat := by
  intro i d prod64 carry' lo
  have hi_lt : i < sz := by omega
  have hi_40 : i < 40 := by omega
  have hd_eq : d = orig[i]'(by omega) := hhi i (by omega) hi_40
  have hstep_arith :
      lo.toNat + 2 ^ 32 * carry'.toNat = d.toNat * m.toNat + carry.toNat ∧
      carry'.toNat < 2 ^ 32 := by
    have hc_eq : (carry.truncate 32).zeroExtend 64 = carry := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate_eq_setWidth, Nat.mod_eq_of_lt hc_lt]; omega
    have hct : (carry.truncate 32).toNat = carry.toNat := by
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hc_lt]
    have h := mul_small_step_arith d m (carry.truncate 32)
    dsimp only at h
    rw [hc_eq, hct, Nat.mul_comm _ (2 ^ 32)] at h
    exact h
  refine ⟨hstep_arith.2, ?_⟩
  have htk_next : (arr.set i lo).take (i + 1) = arr.take i ++ [lo] := by
    rw [List.take_succ_eq_append_getElem (by simp [harr]; omega)]
    simp only [List.getElem_set_self]
    congr 1
    apply List.ext_getElem
    · simp [List.length_take, harr]
    · intro j hj1 hj2
      simp only [List.getElem_take]
      simp only [List.length_take, List.length_set, harr] at hj1
      rw [List.getElem_set_ne (by omega)]
  rw [htk_next, bigVal_append, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero,
      List.length_take, Nat.min_eq_left (by omega),
      bigVal_take_succ orig (by omega), Nat.add_mul, ← hinv, ← hd_eq]
  have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
    rw [Nat.mul_succ, Nat.pow_add]
  rw [hpow]
  have hlin : (lo.toNat + 2 ^ 32 * carry'.toNat) * 2 ^ (32 * i) =
      (d.toNat * m.toNat + carry.toNat) * 2 ^ (32 * i) :=
    congrArg (· * 2 ^ (32 * i)) hstep_arith.1
  rw [Nat.add_mul, Nat.add_mul] at hlin
  have hm1 : 2 ^ (32 * i) * lo.toNat = lo.toNat * 2 ^ (32 * i) := Nat.mul_comm _ _
  have hm2 : carry'.toNat * (2 ^ (32 * i) * 2 ^ 32) = 2 ^ 32 * carry'.toNat * 2 ^ (32 * i) := by
    rw [Nat.mul_comm (2 ^ (32 * i)) (2 ^ 32), ← Nat.mul_assoc, Nat.mul_comm carry'.toNat (2 ^ 32)]
  have hm3 : d.toNat * 2 ^ (32 * i) * m.toNat = d.toNat * m.toNat * 2 ^ (32 * i) :=
    Nat.mul_right_comm _ _ _
  rw [hm1, hm2, hm3]
  have hre : bigVal (arr.take i) + lo.toNat * 2 ^ (32 * i) + 2 ^ 32 * carry'.toNat * 2 ^ (32 * i) =
      bigVal (arr.take i) + (lo.toNat * 2 ^ (32 * i) + 2 ^ 32 * carry'.toNat * 2 ^ (32 * i)) :=
    Nat.add_assoc _ _ _
  rw [hre, hlin]
  dsimp only [i]
  omega

/-! ## Private V4 WP Loop Lemmas (`blk 4`, `blk 13`, `blk 22`) -/

private theorem dragon_blk4_loop_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {m : BitVec 32} {sz : Nat} {F : SepProp}
    (hsz40 : sz ≤ 40) (orig : List (BitVec 32)) (horig : orig.length = 40)
    (rem : Nat) (hrem1 : 1 ≤ rem) (hrem_le : rem ≤ sz)
    (arr : List (BitVec 32)) (harr : arr.length = 40)
    (hhi : ∀ t (_ht1 : sz - rem ≤ t) (ht2 : t < 40), arr[t]'(by omega) = orig[t]'(by omega))
    (carry : BitVec 64) (hc_lt : carry.toNat < 2 ^ 32)
    (hinv : bigVal (arr.take (sz - rem)) + carry.toNat * 2 ^ (32 * (sz - rem)) =
      bigVal (orig.take (sz - rem)) * m.toNat)
    (hk : ∀ (arr' : List (BitVec 32)) (carry' : BitVec 64),
      (harr' : arr'.length = 40) → carry'.toNat < 2 ^ 32 →
      bigVal (arr'.take sz) + carry'.toNat * 2 ^ (32 * sz) = bigVal (orig.take sz) * m.toNat →
      (∀ t, sz ≤ t → (ht2 : t < 40) → arr'[t]'(by omega) = orig[t]'(by omega)) →
      (ptsTo ptr .full (bigBufBytes arr' (BitVec.ofNat 64 sz)) ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg dragonMulPow10_l2 ab post tailPost onExit 5
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 sz), .int .w64 carry']) :
    (ptsTo ptr .full (bigBufBytes arr (BitVec.ofNat 64 sz)) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg dragonMulPow10_l2 ab post tailPost onExit 4
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 sz), .int .w64 carry,
         .int .w64 (m.zeroExtend 64), .int .w64 (BitVec.ofNat 64 (4 * rem)),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (sz - rem)))] := by
  induction rem generalizing arr carry with
  | zero => omega
  | succ rem' ih =>
    let i := sz - (rem' + 1)
    have hi_40 : i < 40 := by omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 4 _ _ rfl _ ?_
    refine wpOps_cons_load_ro_erased _ _ _ _ .w32 _ _ _ _ _ ptr .full
      (bigBufBytes arr (BitVec.ofNat 64 sz)) (4 * i) (Arm64.leBytes32 (arr[i]'(by omega))) rfl
      (by simp only [MemW.bytes, bigBufBytes_length harr]; omega)
      (readSlice_big_limb harr hi_40) ?_
    rw [decodeLE_w32_leBytes32]
    v4_skip_pure
    rw [bv32_zext64_trunc32]
    let d := arr[i]'(by omega)
    let prod64 := carry + d.zeroExtend 64 * m.zeroExtend 64
    let carry' := prod64 >>> 32
    let lo := prod64.truncate 32
    have hmath := dragon_mul_small_step_math hsz40 hrem_le horig harr hhi hc_lt hinv
    refine wpOps_cons_store_slice_erased _ _ _ _ .w32 _ _ _ _ _ _ ptr
      (bigBufBytes arr (BitVec.ofNat 64 sz)) (4 * i) rfl
      (by simp only [MemW.bytes, bigBufBytes_length harr]; omega) ?_
    v4_eval_simp
    rw [encodeLE_w32_int32, writeSlice_big_limb harr hi_40 lo]
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    cases rem' with
    | zero =>
      have hcond : (BitVec.ofNat 64 (4 * 1) != 0x4#64) = false := by decide
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
      have hi1_eq : i + 1 = sz := by omega
      exact hk (arr.set i lo) carry' (by simp [harr]) hmath.1 (by rw [← hi1_eq]; exact hmath.2)
        (fun t ht1 ht2 => by rw [List.getElem_set_ne (by omega)]; exact hhi t (by omega) ht2)
    | succ rem'' =>
      have hcond : (BitVec.ofNat 64 (4 * (rem'' + 2)) != 0x4#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
      have hptr_next : ptr + BitVec.ofNat 64 (4 * i) + 0x4#64 =
          ptr + BitVec.ofNat 64 (4 * (sz - (rem'' + 1))) := by
        rw [BitVec.add_assoc, show (0x4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
            bv64_ofNat_add, show 4 * i + 4 = 4 * (sz - (rem'' + 1)) by omega]
      have hrem_next : BitVec.ofNat 64 (4 * (rem'' + 2)) - 0x4#64 =
          BitVec.ofNat 64 (4 * (rem'' + 1)) := by
        rw [show (0x4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
            bv64_ofNat_sub (by omega) (by omega),
            show 4 * (rem'' + 2) - 4 = 4 * (rem'' + 1) by omega]
      rw [hptr_next, hrem_next]
      have hi_eq' : sz - (rem'' + 1) = i + 1 := by omega
      exact ih (by omega) (by omega) (arr.set i lo) (by simp [harr])
        (fun t ht1 ht2 => by rw [List.getElem_set_ne (by omega)]; exact hhi t (by omega) ht2)
        carry' hmath.1 (by rw [hi_eq']; exact hmath.2) hk

private theorem dragon_blk13_loop_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {m : BitVec 32} {sz n : Nat} {F : SepProp}
    (hsz40 : sz ≤ 40) (orig : List (BitVec 32)) (horig : orig.length = 40)
    (rem : Nat) (hrem1 : 1 ≤ rem) (hrem_le : rem ≤ sz)
    (arr : List (BitVec 32)) (harr : arr.length = 40)
    (hhi : ∀ t (_ht1 : sz - rem ≤ t) (ht2 : t < 40), arr[t]'(by omega) = orig[t]'(by omega))
    (carry : BitVec 64) (hc_lt : carry.toNat < 2 ^ 32)
    (hinv : bigVal (arr.take (sz - rem)) + carry.toNat * 2 ^ (32 * (sz - rem)) =
      bigVal (orig.take (sz - rem)) * m.toNat)
    (hk : ∀ (arr' : List (BitVec 32)) (carry' : BitVec 64),
      (harr' : arr'.length = 40) → carry'.toNat < 2 ^ 32 →
      bigVal (arr'.take sz) + carry'.toNat * 2 ^ (32 * sz) = bigVal (orig.take sz) * m.toNat →
      (∀ t, sz ≤ t → (ht2 : t < 40) → arr'[t]'(by omega) = orig[t]'(by omega)) →
      (ptsTo ptr .full (bigBufBytes arr' (BitVec.ofNat 64 sz)) ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg dragonMulPow10_l2 ab post tailPost onExit 14
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 sz), .int .w64 carry', .int .w64 (BitVec.ofNat 64 n)]) :
    (ptsTo ptr .full (bigBufBytes arr (BitVec.ofNat 64 sz)) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg dragonMulPow10_l2 ab post tailPost onExit 13
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 sz), .int .w64 carry,
         .int .w64 (m.zeroExtend 64), .int .w64 (BitVec.ofNat 64 (4 * rem)),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (sz - rem))), .int .w64 (BitVec.ofNat 64 n)] := by
  induction rem generalizing arr carry with
  | zero => omega
  | succ rem' ih =>
    let i := sz - (rem' + 1)
    have hi_40 : i < 40 := by omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 13 _ _ rfl _ ?_
    refine wpOps_cons_load_ro_erased _ _ _ _ .w32 _ _ _ _ _ ptr .full
      (bigBufBytes arr (BitVec.ofNat 64 sz)) (4 * i) (Arm64.leBytes32 (arr[i]'(by omega))) rfl
      (by simp only [MemW.bytes, bigBufBytes_length harr]; omega)
      (readSlice_big_limb harr hi_40) ?_
    rw [decodeLE_w32_leBytes32]
    v4_skip_pure
    rw [bv32_zext64_trunc32]
    let d := arr[i]'(by omega)
    let prod64 := carry + d.zeroExtend 64 * m.zeroExtend 64
    let carry' := prod64 >>> 32
    let lo := prod64.truncate 32
    have hmath := dragon_mul_small_step_math hsz40 hrem_le horig harr hhi hc_lt hinv
    refine wpOps_cons_store_slice_erased _ _ _ _ .w32 _ _ _ _ _ _ ptr
      (bigBufBytes arr (BitVec.ofNat 64 sz)) (4 * i) rfl
      (by simp only [MemW.bytes, bigBufBytes_length harr]; omega) ?_
    v4_eval_simp
    rw [encodeLE_w32_int32, writeSlice_big_limb harr hi_40 lo]
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    cases rem' with
    | zero =>
      have hcond : (BitVec.ofNat 64 (4 * 1) != 0x4#64) = false := by decide
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
      have hi1_eq : i + 1 = sz := by omega
      exact hk (arr.set i lo) carry' (by simp [harr]) hmath.1 (by rw [← hi1_eq]; exact hmath.2)
        (fun t ht1 ht2 => by rw [List.getElem_set_ne (by omega)]; exact hhi t (by omega) ht2)
    | succ rem'' =>
      have hcond : (BitVec.ofNat 64 (4 * (rem'' + 2)) != 0x4#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
      have hptr_next : ptr + BitVec.ofNat 64 (4 * i) + 0x4#64 =
          ptr + BitVec.ofNat 64 (4 * (sz - (rem'' + 1))) := by
        rw [BitVec.add_assoc, show (0x4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
            bv64_ofNat_add, show 4 * i + 4 = 4 * (sz - (rem'' + 1)) by omega]
      have hrem_next : BitVec.ofNat 64 (4 * (rem'' + 2)) - 0x4#64 =
          BitVec.ofNat 64 (4 * (rem'' + 1)) := by
        rw [show (0x4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
            bv64_ofNat_sub (by omega) (by omega),
            show 4 * (rem'' + 2) - 4 = 4 * (rem'' + 1) by omega]
      rw [hptr_next, hrem_next]
      have hi_eq' : sz - (rem'' + 1) = i + 1 := by omega
      exact ih (by omega) (by omega) (arr.set i lo) (by simp [harr])
        (fun t ht1 ht2 => by rw [List.getElem_set_ne (by omega)]; exact hhi t (by omega) ht2)
        carry' hmath.1 (by rw [hi_eq']; exact hmath.2) hk

private theorem dragon_blk22_loop_wp {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {m : BitVec 32} {sz n : Nat} {F : SepProp}
    (hsz40 : sz ≤ 40) (orig : List (BitVec 32)) (horig : orig.length = 40)
    (rem : Nat) (hrem1 : 1 ≤ rem) (hrem_le : rem ≤ sz)
    (arr : List (BitVec 32)) (harr : arr.length = 40)
    (hhi : ∀ t (_ht1 : sz - rem ≤ t) (ht2 : t < 40), arr[t]'(by omega) = orig[t]'(by omega))
    (carry : BitVec 64) (hc_lt : carry.toNat < 2 ^ 32)
    (hinv : bigVal (arr.take (sz - rem)) + carry.toNat * 2 ^ (32 * (sz - rem)) =
      bigVal (orig.take (sz - rem)) * m.toNat)
    (hk : ∀ (arr' : List (BitVec 32)) (carry' : BitVec 64),
      (harr' : arr'.length = 40) → carry'.toNat < 2 ^ 32 →
      bigVal (arr'.take sz) + carry'.toNat * 2 ^ (32 * sz) = bigVal (orig.take sz) * m.toNat →
      (∀ t, sz ≤ t → (ht2 : t < 40) → arr'[t]'(by omega) = orig[t]'(by omega)) →
      (ptsTo ptr .full (bigBufBytes arr' (BitVec.ofNat 64 sz)) ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg dragonMulPow10_l2 ab post tailPost onExit 23
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 sz), .int .w64 carry', .int .w64 (BitVec.ofNat 64 n)]) :
    (ptsTo ptr .full (bigBufBytes arr (BitVec.ofNat 64 sz)) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg dragonMulPow10_l2 ab post tailPost onExit 22
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 sz), .int .w64 carry,
         .int .w64 (BitVec.ofNat 64 (4 * rem)), .int .w64 (m.zeroExtend 64),
         .int .w64 (ptr + BitVec.ofNat 64 (4 * (sz - rem))), .int .w64 (BitVec.ofNat 64 n)] := by
  induction rem generalizing arr carry with
  | zero => omega
  | succ rem' ih =>
    let i := sz - (rem' + 1)
    have hi_40 : i < 40 := by omega
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 22 _ _ rfl _ ?_
    refine wpOps_cons_load_ro_erased _ _ _ _ .w32 _ _ _ _ _ ptr .full
      (bigBufBytes arr (BitVec.ofNat 64 sz)) (4 * i) (Arm64.leBytes32 (arr[i]'(by omega))) rfl
      (by simp only [MemW.bytes, bigBufBytes_length harr]; omega)
      (readSlice_big_limb harr hi_40) ?_
    rw [decodeLE_w32_leBytes32]
    v4_skip_pure
    rw [bv32_zext64_trunc32]
    let d := arr[i]'(by omega)
    let prod64 := carry + d.zeroExtend 64 * m.zeroExtend 64
    let carry' := prod64 >>> 32
    let lo := prod64.truncate 32
    have hmath := dragon_mul_small_step_math hsz40 hrem_le horig harr hhi hc_lt hinv
    refine wpOps_cons_store_slice_erased _ _ _ _ .w32 _ _ _ _ _ _ ptr
      (bigBufBytes arr (BitVec.ofNat 64 sz)) (4 * i) rfl
      (by simp only [MemW.bytes, bigBufBytes_length harr]; omega) ?_
    v4_eval_simp
    rw [encodeLE_w32_int32, writeSlice_big_limb harr hi_40 lo]
    v4_skip_pure
    refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
    cases rem' with
    | zero =>
      have hcond : (BitVec.ofNat 64 (4 * 1) != 0x4#64) = false := by decide
      refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
      have hi1_eq : i + 1 = sz := by omega
      exact hk (arr.set i lo) carry' (by simp [harr]) hmath.1 (by rw [← hi1_eq]; exact hmath.2)
        (fun t ht1 ht2 => by rw [List.getElem_set_ne (by omega)]; exact hhi t (by omega) ht2)
    | succ rem'' =>
      have hcond : (BitVec.ofNat 64 (4 * (rem'' + 2)) != 0x4#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq
        have ht := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
      have hptr_next : ptr + BitVec.ofNat 64 (4 * i) + 0x4#64 =
          ptr + BitVec.ofNat 64 (4 * (sz - (rem'' + 1))) := by
        rw [BitVec.add_assoc, show (0x4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
            bv64_ofNat_add, show 4 * i + 4 = 4 * (sz - (rem'' + 1)) by omega]
      have hrem_next : BitVec.ofNat 64 (4 * (rem'' + 2)) - 0x4#64 =
          BitVec.ofNat 64 (4 * (rem'' + 1)) := by
        rw [show (0x4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
            bv64_ofNat_sub (by omega) (by omega),
            show 4 * (rem'' + 2) - 4 = 4 * (rem'' + 1) by omega]
      rw [hptr_next, hrem_next]
      have hi_eq' : sz - (rem'' + 1) = i + 1 := by omega
      exact ih (by omega) (by omega) (arr.set i lo) (by simp [harr])
        (fun t ht1 ht2 => by rw [List.getElem_set_ne (by omega)]; exact hhi t (by omega) ht2)
        carry' hmath.1 (by rw [hi_eq']; exact hmath.2) hk

/-! ## Private V4 Call Specs & End-to-End Proof -/

private def mulDigitsV4Spec (ptr otherPtr : BitVec 64) (dq : Dfrac) (v : Nat)
    (other : List (BitVec 32)) : V4CallSpec SepProp where
  cc := 16
  pre := fun args =>
    ⌜args = [.int .w64 ptr, .int .w64 otherPtr, .int .w64 (BitVec.ofNat 64 other.length)] ∧
      BigCanon other ∧ other.length ≤ 40 ∧
      otherPtr.toNat + 4 * other.length ≤ 2 ^ 64 ∧
      v * bigVal other < 2 ^ 1280⌝ ∗
    Big32x40Own ptr v ∗
    ptsTo otherPtr dq (u32ListBytes other)
  post := fun _ rets =>
    ⌜rets = [.int .w64 ptr]⌝ ∗
    Big32x40Own ptr (v * bigVal other) ∗
    ptsTo otherPtr dq (u32ListBytes other)

private def mulPow2V4Spec (ptr : BitVec 64) (v n : Nat) : V4CallSpec SepProp where
  cc := 11
  pre := fun args =>
    ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] ∧ n < 1280 ∧
      (0 < v ∨ n = 0) ∧ v * 2 ^ n < 2 ^ 1280⌝ ∗
    Big32x40Own ptr v
  post := fun _ rets =>
    ⌜rets = [.int .w64 ptr]⌝ ∗
    Big32x40Own ptr (v * 2 ^ n)

private def dragonMulPow10V4Spec (ptr : BitVec 64) (v n : Nat) : V4CallSpec SepProp where
  cc := 11
  pre := fun args =>
    ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] ∧ n < 512 ∧
      (0 < v ∨ n = 0) ∧ v * 10 ^ n < 2 ^ 1280⌝ ∗
    Big32x40Own ptr v
  post := fun _ rets =>
    ⌜rets = [.int .w64 ptr]⌝ ∗
    Big32x40Own ptr (v * 10 ^ n)

private instance sepNoTpidr_big32x40Own_bn (ptr : BitVec 64) (v : Nat) :
    SepNoTpidr (Big32x40Own ptr v) := by
  unfold Big32x40Own; infer_instance

private instance sepNoTpidr_dragonMulPow10V4_pre (ptr : BitVec 64) (v n : Nat) (args : List Val) :
    SepNoTpidr ((dragonMulPow10V4Spec ptr v n).pre args) := by
  unfold dragonMulPow10V4Spec; infer_instance

private instance sepNoTpidr_dragonMulPow10V4_post (ptr : BitVec 64) (v n : Nat) (args rets : List Val) :
    SepNoTpidr ((dragonMulPow10V4Spec ptr v n).post args rets) := by
  unfold dragonMulPow10V4Spec; infer_instance

/-- End-to-end `AbiCallOk` contract for `dragon::mul_pow10`. -/
theorem dragon_mul_pow10_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (hven_mp2 : pl.veneerAt rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id 0x74 = none)
    (hven_mp10 : ∀ off ∈ [0x158, 0x160, 0x17c, 0x190, 0x1a4, 0x1b8],
      pl.veneerAt rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id off = none)
    (hctx_bignum : Ctx ⊢ BignumLoadedCtx pl)
    (hmemset : ∀ oldBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memset") Ctx (memsetSpec oldBs))
    (ptr : BitVec 64) (v n : Nat) :
    AbiCallOk onExit (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id) Ctx (dragonMulPow10Spec ptr v n) := by
  have hctx_mp2 : Ctx ⊢ CodeAtomLoaded rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom pl :=
    Entails.trans hctx_bignum (by unfold BignumLoadedCtx; sep_perm : BignumLoadedCtx pl ⊢ CodeAtomLoaded rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom pl ∗ _)
      |>.trans (sepConj_elim_left _ _)
  have hctx_md : Ctx ⊢ CodeAtomLoaded rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom pl :=
    Entails.trans hctx_bignum (by unfold BignumLoadedCtx; sep_perm : BignumLoadedCtx pl ⊢ CodeAtomLoaded rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom pl ∗ _)
      |>.trans (sepConj_elim_left _ _)
  have hctx_code : Ctx ⊢ CodeAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom pl :=
    Entails.trans hctx_bignum (by unfold BignumLoadedCtx; sep_perm : BignumLoadedCtx pl ⊢ CodeAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom pl ∗ _)
      |>.trans (sepConj_elim_left _ _)
  have hctx_syms : Ctx ⊢
      ⌜pl.symAddr big32x40MulPow2Sym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id ∧
       pl.symAddr big32x40MulDigitsSym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom.id ∧
       pl.symAddr dragonMulPow10Sym = pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id⌝ :=
    Entails.trans hctx_bignum (by unfold BignumLoadedCtx; sep_perm : BignumLoadedCtx pl ⊢
      ⌜pl.symAddr big32x40MulPow2Sym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id ∧
       pl.symAddr big32x40MulDigitsSym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom.id ∧
       pl.symAddr dragonMulPow10Sym = pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id⌝ ∗ _)
      |>.trans (sepConj_elim_left _ _)
  have hctx_p10 : Ctx ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id).toNat + 4 * dragonPow10Limbs.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id) .discarded (u32ListBytes dragonPow10Limbs) :=
    Entails.trans hctx_bignum
      (Entails.trans (by unfold BignumLoadedCtx; sep_perm : BignumLoadedCtx pl ⊢ RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom pl ∗ _)
        (Entails.trans (sepConj_elim_left _ _) (dragonPow10_extract pl)))
  have hctx_p5_16 : Ctx ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id).toNat + 4 * (bigOfNat (5 ^ 16)).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 16))) :=
    Entails.trans hctx_bignum
      (Entails.trans (by unfold BignumLoadedCtx; sep_perm : BignumLoadedCtx pl ⊢ RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom pl ∗ _)
        (Entails.trans (sepConj_elim_left _ _) (dragonPow5To16_extract pl)))
  have hctx_p5_32 : Ctx ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id).toNat + 4 * (bigOfNat (5 ^ 32)).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 32))) :=
    Entails.trans hctx_bignum
      (Entails.trans (by unfold BignumLoadedCtx; sep_perm : BignumLoadedCtx pl ⊢ RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom pl ∗ _)
        (Entails.trans (sepConj_elim_left _ _) (dragonPow5To32_extract pl)))
  have hctx_p5_64 : Ctx ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id).toNat + 4 * (bigOfNat (5 ^ 64)).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 64))) :=
    Entails.trans hctx_bignum
      (Entails.trans (by unfold BignumLoadedCtx; sep_perm : BignumLoadedCtx pl ⊢ RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom pl ∗ _)
        (Entails.trans (sepConj_elim_left _ _) (dragonPow5To64_extract pl)))
  have hctx_p5_128 : Ctx ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id).toNat + 4 * (bigOfNat (5 ^ 128)).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 128))) :=
    Entails.trans hctx_bignum
      (Entails.trans (by unfold BignumLoadedCtx; sep_perm : BignumLoadedCtx pl ⊢ RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom pl ∗ _)
        (Entails.trans (sepConj_elim_left _ _) (dragonPow5To128_extract pl)))
  have hctx_p5_256 : Ctx ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id).toNat + 4 * (bigOfNat (5 ^ 256)).length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 256))) :=
    Entails.trans hctx_bignum
      (Entails.trans (by unfold BignumLoadedCtx; sep_perm : BignumLoadedCtx pl ⊢ RODataAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom pl ∗ _)
        (Entails.trans (sepConj_elim_left _ _) (dragonPow5To256_extract pl)))
  let tablesOwn : SepProp :=
    ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id) .discarded (u32ListBytes dragonPow10Limbs) ∗
    ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 16))) ∗
    ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 32))) ∗
    ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 64))) ∗
    ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 128))) ∗
    ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 256)))
  have hctx_tables : Ctx ⊢ Ctx ∗
      ⌜pl.symAddr big32x40MulPow2Sym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id ∧
       pl.symAddr big32x40MulDigitsSym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom.id ∧
       pl.symAddr dragonMulPow10Sym = pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id⌝ ∗
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id).toNat + 4 * dragonPow10Limbs.length ≤ 2 ^ 64 ∧
       (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id).toNat + 4 * (bigOfNat (5 ^ 16)).length ≤ 2 ^ 64 ∧
       (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id).toNat + 4 * (bigOfNat (5 ^ 32)).length ≤ 2 ^ 64 ∧
       (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id).toNat + 4 * (bigOfNat (5 ^ 64)).length ≤ 2 ^ 64 ∧
       (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id).toNat + 4 * (bigOfNat (5 ^ 128)).length ≤ 2 ^ 64 ∧
       (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id).toNat + 4 * (bigOfNat (5 ^ 256)).length ≤ 2 ^ 64⌝ ∗
      tablesOwn := by
    have hdup8 : Ctx ⊢ Ctx ∗ Ctx ∗ Ctx ∗ Ctx ∗ Ctx ∗ Ctx ∗ Ctx ∗ Ctx := by sep_perm
    refine Entails.trans hdup8 ?_
    refine Entails.trans
      (sepConj_mono Entails.rfl (sepConj_mono hctx_syms (sepConj_mono hctx_p10
        (sepConj_mono hctx_p5_16 (sepConj_mono hctx_p5_32
          (sepConj_mono hctx_p5_64 (sepConj_mono hctx_p5_128 hctx_p5_256))))))) ?_
    apply Entails.trans (by dsimp only [tablesOwn]; sep_perm :
      Ctx ∗
      ⌜pl.symAddr big32x40MulPow2Sym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id ∧
       pl.symAddr big32x40MulDigitsSym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom.id ∧
       pl.symAddr dragonMulPow10Sym = pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id⌝ ∗
      (⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id).toNat + 4 * dragonPow10Limbs.length ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id) .discarded (u32ListBytes dragonPow10Limbs)) ∗
      (⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id).toNat + 4 * (bigOfNat (5 ^ 16)).length ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 16)))) ∗
      (⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id).toNat + 4 * (bigOfNat (5 ^ 32)).length ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 32)))) ∗
      (⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id).toNat + 4 * (bigOfNat (5 ^ 64)).length ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 64)))) ∗
      (⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id).toNat + 4 * (bigOfNat (5 ^ 128)).length ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 128)))) ∗
      (⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id).toNat + 4 * (bigOfNat (5 ^ 256)).length ≤ 2 ^ 64⌝ ∗
       ptsTo (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id) .discarded (u32ListBytes (bigOfNat (5 ^ 256)))) ⊢
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id).toNat + 4 * dragonPow10Limbs.length ≤ 2 ^ 64⌝ ∗
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id).toNat + 4 * (bigOfNat (5 ^ 16)).length ≤ 2 ^ 64⌝ ∗
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id).toNat + 4 * (bigOfNat (5 ^ 32)).length ≤ 2 ^ 64⌝ ∗
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id).toNat + 4 * (bigOfNat (5 ^ 64)).length ≤ 2 ^ 64⌝ ∗
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id).toNat + 4 * (bigOfNat (5 ^ 128)).length ≤ 2 ^ 64⌝ ∗
      ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id).toNat + 4 * (bigOfNat (5 ^ 256)).length ≤ 2 ^ 64⌝ ∗
      (Ctx ∗
       ⌜pl.symAddr big32x40MulPow2Sym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id ∧
        pl.symAddr big32x40MulDigitsSym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom.id ∧
        pl.symAddr dragonMulPow10Sym = pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id⌝ ∗
       tablesOwn))
    apply pure_sepConj_elim_left; intro hb10
    apply pure_sepConj_elim_left; intro hb16
    apply pure_sepConj_elim_left; intro hb32
    apply pure_sepConj_elim_left; intro hb64
    apply pure_sepConj_elim_left; intro hb128
    apply pure_sepConj_elim_left; intro hb256
    refine Entails.trans ?_ (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono (pure_intro (P := emp) ⟨hb10, hb16, hb32, hb64, hb128, hb256⟩) Entails.rfl)))
    sep_perm
  -- Pull persistent pure facts & `.rodata` tables out of `Ctx` before invoking V4 bridge
  intro rb cap hsp hcap
  refine Reaches.mono_pre
    (P' := ⌜pl.symAddr big32x40MulPow2Sym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id ∧
            pl.symAddr big32x40MulDigitsSym = pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom.id ∧
            pl.symAddr dragonMulPow10Sym = pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id⌝ ∗
           ⌜(pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id).toNat + 4 * dragonPow10Limbs.length ≤ 2 ^ 64 ∧
            (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id).toNat + 4 * (bigOfNat (5 ^ 16)).length ≤ 2 ^ 64 ∧
            (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id).toNat + 4 * (bigOfNat (5 ^ 32)).length ≤ 2 ^ 64 ∧
            (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id).toNat + 4 * (bigOfNat (5 ^ 64)).length ≤ 2 ^ 64 ∧
            (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id).toNat + 4 * (bigOfNat (5 ^ 128)).length ≤ 2 ^ 64 ∧
            (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id).toNat + 4 * (bigOfNat (5 ^ 256)).length ≤ 2 ^ 64⌝ ∗
           (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (dragonMulPow10Spec ptr v n).pre rb ∗ tablesOwn))
    (by
      refine Entails.trans (sepConj_mono hctx_tables Entails.rfl) ?_
      sep_perm) ?_
  apply Reaches.pure_left; rintro ⟨hsym_mp2, hsym_md, _hsym_mp10⟩
  apply Reaches.pure_left; rintro ⟨hb10, hb16, hb32, hb64, hb128, hb256⟩
  -- Build an augmented AbiSpec carrying `tablesOwn` in its precondition
  let augSpec : AbiSpec :=
    { stackNeed := 208
      pre := fun rb' => (dragonMulPow10Spec ptr v n).pre rb' ∗ tablesOwn
      post := (dragonMulPow10Spec ptr v n).post }
  let augV4Spec : V4CallSpec SepProp :=
    { cc := 11
      pre := fun args => (dragonMulPow10V4Spec ptr v n).pre args ∗ tablesOwn
      post := (dragonMulPow10V4Spec ptr v n).post }
  have hNoTpidrPre : ∀ args, SepNoTpidr (augV4Spec.pre args) := fun args => by
    dsimp only [augV4Spec, tablesOwn]; infer_instance
  have hNoTpidrPost : ∀ args rets, SepNoTpidr (augV4Spec.post args rets) := fun args rets => by
    dsimp only [augV4Spec]; infer_instance
  -- Build Arm64EnvCtx for `dragon::mul_pow10`
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        match s with
        | 2 => pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id
        | 3 => pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id
        | 4 => pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id
        | 5 => pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id
        | 6 => pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id
        | 7 => pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id
        | _ => 0#64
      calls := fun s ccId spec =>
        (s = 0 ∧ ccId = 16 ∧ ∃ p op dq val oth, spec = mulDigitsV4Spec p op dq val oth) ∨
        (s = 1 ∧ ccId = 11 ∧ ∃ p val m, spec = mulPow2V4Spec p val m)
      callsInd := fun _ _ _ => False }
  have hCodeLive : Ctx ⊢ CodeAtomLoaded
      (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom 452) pl :=
    Entails.trans hctx_code (codeAtomLoaded_prefix (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hVenLive : Ctx ⊢ AtomVeneersLoaded
      (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom 452) pl := by
    have hrelCheck : (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom 452).relocs.all
        (fun r => !(r.kind == .call26 || r.kind == .jump26) || r.offset ∈ [0x158, 0x160, 0x17c, 0x190, 0x1a4, 0x1b8]) = true := by
      decide +kernel
    refine Entails.trans (Entails.trans (by sep_perm : Ctx ⊢ emp ∗ Ctx) (sepConj_elim_left _ _))
      (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
    have hall := List.all_eq_true.mp hrelCheck r hr
    have hmem : r.offset ∈ [0x158, 0x160, 0x17c, 0x190, 0x1a4, 0x1b8] := by
      rcases hkind with hk | hk <;> simpa [hk] using hall
    exact hven_mp10 r.offset hmem
  have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
      (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ dragonMulPow10_callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (Ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)) := by
    intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [dragonMulPow10_callees, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · rcases hcall with ⟨_, _, p, op, dq, val, oth, rfl⟩ | ⟨h01, _⟩
      · have hcc_eq : calleeCc = cc3_1 := by
          have : rustStdCallConvTable.lookup 16 = some cc3_1 := rfl
          rw [this] at hcc; exact Option.some.inj hcc.symm
        subst hcc_eq
        refine ⟨rfl, ?_⟩
        have hres : pl.resolveTarget (.sym big32x40MulDigitsSym false) 0 =
            pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digitsAtom.id := by
          simp [LinkPlacement.resolveTarget, hsym_md]
        rw [hres]
        refine fnSpecAt_of_abiCallOk_v4 hsig (Nat.le_refl 176) ?_ ?_
          (big32x40_mul_digits_atom_ok hctx_md p op dq val oth)
        · intro rb'
          dsimp only [mulDigitsV4Spec, big32x40MulDigitsSpec]
          refine pure_sepConj_elim_left fun ⟨hargs, hc, hl, hb, hf⟩ => ?_
          change [Val.int .w64 rb'.x0, Val.int .w64 rb'.x1, Val.int .w64 rb'.x2] = _ at hargs
          injection hargs with h0 hrest; injection h0 with _ hx0
          injection hrest with h1 hrest2; injection h1 with _ hx1
          injection hrest2 with h2 _; injection h2 with _ hx2
          refine Entails.trans (by sep_perm :
            Big32x40Own p val ∗ ptsTo op dq (u32ListBytes oth) ⊢
            emp ∗ (Big32x40Own p val ∗ ptsTo op dq (u32ListBytes oth))) ?_
          exact sepConj_mono (pure_intro ⟨hx0, hx1, hx2, hc, hl, hb, hf⟩) Entails.rfl
        · intro rb' rb''
          dsimp only [mulDigitsV4Spec, big32x40MulDigitsSpec]
          refine pure_sepConj_elim_left fun hx0 => ?_
          refine Entails.trans (by sep_perm :
            Big32x40Own p (val * bigVal oth) ∗ ptsTo op dq (u32ListBytes oth) ⊢
            emp ∗ (Big32x40Own p (val * bigVal oth) ∗ ptsTo op dq (u32ListBytes oth))) ?_
          exact sepConj_mono (pure_intro (show readCallConvRets cc3_1 rb'' = [Val.int .w64 p] by
            change [Val.int .w64 rb''.x0] = _; rw [hx0])) Entails.rfl
      · cases h01
    · rcases hcall with ⟨h10, _⟩ | ⟨_, _, p, val, m, rfl⟩
      · cases h10
      · have hcc_eq : calleeCc = cc2_1 := by
          have : rustStdCallConvTable.lookup 11 = some cc2_1 := rfl
          rw [this] at hcc; exact Option.some.inj hcc.symm
        subst hcc_eq
        refine ⟨rfl, ?_⟩
        have hres : pl.resolveTarget (.sym big32x40MulPow2Sym false) 0 =
            pl.atomAddr rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom.id := by
          simp [LinkPlacement.resolveTarget, hsym_mp2]
        rw [hres]
        refine fnSpecAt_of_abiCallOk_v4 hsig (by dsimp only [big32x40MulPow2Spec]; omega) ?_ ?_
          (big32x40_mul_pow2_atom_ok hven_mp2 hctx_mp2 hmemset p val m)
        · intro rb'
          dsimp only [mulPow2V4Spec, big32x40MulPow2Spec]
          refine pure_sepConj_elim_left fun ⟨hargs, hm, hv, hf⟩ => ?_
          change [Val.int .w64 rb'.x0, Val.int .w64 rb'.x1] = _ at hargs
          injection hargs with h0 hrest; injection h0 with _ hx0
          injection hrest with h1 _; injection h1 with _ hx1
          refine Entails.trans (by sep_perm : Big32x40Own p val ⊢ emp ∗ Big32x40Own p val) ?_
          exact sepConj_mono (pure_intro ⟨hx0, hx1, hm, hv, hf⟩) Entails.rfl
        · intro rb' rb''
          dsimp only [mulPow2V4Spec, big32x40MulPow2Spec]
          refine pure_sepConj_elim_left fun hx0 => ?_
          refine Entails.trans (by sep_perm : Big32x40Own p (val * 2 ^ m) ⊢ emp ∗ Big32x40Own p (val * 2 ^ m)) ?_
          exact sepConj_mono (pure_intro (show readCallConvRets cc2_1 rb'' = [Val.int .w64 p] by
            change [Val.int .w64 rb''.x0] = _; rw [hx0])) Entails.rfl
  have hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ dragonMulPow10_dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
    intro desc hmem
    simp only [dragonMulPow10_dataRefs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [envCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase_atom_zero]; rfl)
  have hLower := dragonMulPow10_lower_l2 onExit pl Ctx envCtx hCodeLive hVenLive hCalls hDataRefs
  have hAugOk : AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom.id) Ctx augSpec := by
    refine @abiCallOk_of_v4_tpidr onExit _ Ctx _ envCtx cc2_1 208 .sysv dragonMulPow10_l2 augSpec augV4Spec
      hNoTpidrPre hNoTpidrPost (Nat.le_refl 208) ?_ ?_ hLower ?_
    · intro rb'
      dsimp only [augSpec, augV4Spec, dragonMulPow10Spec, dragonMulPow10V4Spec]
      refine Entails.trans (by sep_perm :
        (⌜rb'.x0 = ptr ∧ rb'.x1 = BitVec.ofNat 64 n ∧ n < 512 ∧ (0 < v ∨ n = 0) ∧ v * 10 ^ n < 2 ^ 1280⌝ ∗
          Big32x40Own ptr v) ∗ tablesOwn ⊢
        ⌜rb'.x0 = ptr ∧ rb'.x1 = BitVec.ofNat 64 n ∧ n < 512 ∧ (0 < v ∨ n = 0) ∧ v * 10 ^ n < 2 ^ 1280⌝ ∗
          (Big32x40Own ptr v ∗ tablesOwn)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, hv0, hfit⟩ => ?_
      have hargs : readCallConvArgs cc2_1 rb' = [Val.int .w64 ptr, Val.int .w64 (BitVec.ofNat 64 n)] := by
        change [Val.int .w64 rb'.x0, Val.int .w64 rb'.x1] = _; rw [hx0, hx1]
      refine Entails.trans (by sep_perm :
        Big32x40Own ptr v ∗ tablesOwn ⊢ (emp ∗ Big32x40Own ptr v) ∗ tablesOwn) ?_
      exact sepConj_mono (sepConj_mono (pure_intro ⟨hargs, hn, hv0, hfit⟩) Entails.rfl) Entails.rfl
    · intro rb' rb''
      dsimp only [augSpec, augV4Spec, dragonMulPow10Spec, dragonMulPow10V4Spec]
      refine pure_sepConj_elim_left fun hret => ?_
      have hx0 : rb''.x0 = ptr := by
        change [Val.int .w64 rb''.x0] = [Val.int .w64 ptr] at hret
        cases hret; rfl
      refine Entails.trans (by sep_perm : Big32x40Own ptr (v * 10 ^ n) ⊢ emp ∗ Big32x40Own ptr (v * 10 ^ n)) ?_
      exact sepConj_mono (pure_intro hx0) Entails.rfl
    · intro tp args ab
      dsimp only [augV4Spec, dragonMulPow10V4Spec]
      have halloc_nil : allocaRes dragonMulPow10_l2.allocas ab = emp := allocaRes_nil ab
      rw [halloc_nil]
      refine Entails.trans (by sep_perm :
        ((⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] ∧ n < 512 ∧
          (0 < v ∨ n = 0) ∧ v * 10 ^ n < 2 ^ 1280⌝ ∗ Big32x40Own ptr v) ∗ tablesOwn) ∗ emp ⊢
        ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] ∧ n < 512 ∧
          (0 < v ∨ n = 0) ∧ v * 10 ^ n < 2 ^ 1280⌝ ∗ (Big32x40Own ptr v ∗ tablesOwn)) ?_
      refine pure_sepConj_elim_left fun ⟨hargs, hn, hv0, hfit⟩ => ?_
      subst hargs
      unfold Big32x40Own
      refine Entails.trans (by sep_perm :
        (⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat v).length ≤ 40⌝ ∗
          ptsTo ptr .full (u32ListBytes (bigOfNat v ++ List.replicate (40 - (bigOfNat v).length) 0#32)) ∗
          ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat v).length)) ∗ tablesOwn ⊢
        ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ (bigOfNat v).length ≤ 40⌝ ∗
          ((ptsTo ptr .full (u32ListBytes (bigOfNat v ++ List.replicate (40 - (bigOfNat v).length) 0#32)) ∗
            ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 (bigOfNat v).length)) ∗ tablesOwn)) ?_
      refine pure_sepConj_elim_left fun ⟨hptr_bnd, hsz_le'⟩ => ?_
      let ds := bigOfNat v
      have hsz_le : ds.length ≤ 40 := hsz_le'
      let arr0 := ds ++ List.replicate (40 - ds.length) 0#32
      have harr0 : arr0.length = 40 := by simp [arr0, ds, List.length_append, List.length_replicate]; omega
      have harr0_zero : ∀ t, ds.length ≤ t → (ht2 : t < 40) → arr0[t]'(by omega) = 0#32 := by
        intro t ht1 ht2
        simp only [arr0]
        rw [List.getElem_append_right ht1, List.getElem_replicate]
      have hjoin0 : ptsTo ptr .full (u32ListBytes arr0) ∗
          ptsToU64 (ptr + 0xa0#64) .full (BitVec.ofNat 64 ds.length) ⊢
          ptsTo ptr .full (bigBufBytes arr0 (BitVec.ofNat 64 ds.length)) := by
        unfold bigBufBytes ptsToU64
        have h1 := ptsTo_append (addr := ptr) (dq := .full) (bs1 := u32ListBytes arr0)
          (bs2 := Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
          (by rw [u32ListBytes_length, harr0]; simp [Arm64.leBytes64])
        rw [u32ListBytes_length, harr0] at h1
        exact Entails.of_eq h1.symm
      refine wpBlockTerm_conseq (sepConj_mono hjoin0 Entails.rfl) ?_
      -- Step blk 0: branch on `8 ≤ n`
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
      v4_skip_pure
      refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
      by_cases hn8 : n < 8
      · -- Fast path: `n < 8`
        have hge8 : (0x8#64 : BitVec 64).ule (BitVec.ofNat 64 n) = false := by
          simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hge8 rfl ?_; v4_norm_args
        rw [BitVec.zero_or]
        -- blk 1: load size at ptr + 0xa0, check 40 < size
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ ptr .full
          (bigBufBytes arr0 (BitVec.ofNat 64 ds.length)) 160 (Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
          rfl (by simp only [MemW.bytes, bigBufBytes_length harr0]; omega)
          (readSlice_big_size harr0) ?_
        rw [decodeLE_w64_leBytes64]
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        have hgt40 : (0x28#64 : BitVec 64).ult (BitVec.ofNat 64 ds.length) = false := by
          simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hgt40 rfl ?_; v4_norm_args
        -- blk 2: check size == 0
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        by_cases hv_zero : v = 0
        · have hds0 : ds.length = 0 := by simp [ds, hv_zero, bigOfNat_zero]
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, val_asBool_bool]; rw [hds0]; rfl) rfl ?_; v4_norm_args
          -- blk 8: store size at ptr + 0xa0, return ptr
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 8 _ _ rfl _ ?_
          v4_skip_pure
          refine wpOps_cons_store_slice_erased _ _ _ _ .w64 _ _ _ _ _ _ ptr
            (bigBufBytes arr0 (BitVec.ofNat 64 ds.length)) 160 rfl
            (by simp only [MemW.bytes, bigBufBytes_length harr0]; omega) ?_
          v4_eval_simp
          rw [encodeLE_w64_int64, writeSlice_big_size harr0]
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_; v4_norm_args
          have hres0 : (bigOfNat (v * 10 ^ n)).length = ds.length := by simp [hv_zero, hds0, bigOfNat_zero]
          rw [← hres0]
          refine Entails.trans (sepConj_mono (dragon_bigBuf_to_own hptr_bnd harr0 (by simp [hv_zero, bigOfNat_zero])
            (fun t ht1 ht2 => harr0_zero t (by omega) ht2)) Entails.rfl) ?_
          refine Entails.trans (sepConj_elim_left _ _) ?_
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans (by sep_perm :
            Big32x40Own ptr (v * 10 ^ n) ⊢ emp ∗ (emp ∗ Big32x40Own ptr (v * 10 ^ n))) ?_
          exact sepConj_mono Entails.rfl (sepConj_mono (pure_intro rfl) Entails.rfl)
        · have hv_pos : 0 < v := Nat.pos_of_ne_zero hv_zero
          have hds_ne : ds ≠ [] := by simp only [ds]; rw [bigOfNat_pos hv_pos]; exact List.cons_ne_nil _ _
          have hds_pos : 1 ≤ ds.length := by
            cases h : ds with | nil => exact absurd h hds_ne | cons _ _ => simp
          have hds_ne0 : (BitVec.ofNat 64 ds.length == 0#64) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
            have ht := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hds_ne0 rfl ?_; v4_norm_args
          -- blk 3: load POW10[n], jump to blk 4
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 3 _ _ rfl _ ?_
          v4_skip_pure
          have hn_lt10 : n < dragonPow10Limbs.length := by simp [dragonPow10Limbs]; omega
          have hp10_addr : envCtx.symAddr 2 + BitVec.ofInt 64 0 + (BitVec.ofNat 64 n <<< 2) =
              pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id + BitVec.ofNat 64 (4 * n) := by
            simp only [envCtx, bv64_add_ofInt_0, BitVec.add_zero, bv64_ofNat_shl2]
          refine wpOps_conseq (by dsimp only [tablesOwn]; sep_perm)
            (wpOps_cons_load_ro_erased _ _ _ _ .w32 _ _ _ _ _
              (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id)
              .discarded (u32ListBytes dragonPow10Limbs) (4 * n)
              (Arm64.leBytes32 (dragonPow10Limbs[n]'hn_lt10)) hp10_addr
              (by simp only [MemW.bytes, u32ListBytes_length]; omega)
              (readSlice_u32_limb hn_lt10) ?_)
          rw [decodeLE_w32_leBytes32]
          v4_skip_pure
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
          rw [bv64_ofNat_shl2, BitVec.zero_or]
          have hloop := @dragon_blk4_loop_wp envCtx { tlsBase := tp } ab
            (fun rets => |==> (emp ∗ (⌜rets = [.int .w64 ptr]⌝ ∗ Big32x40Own ptr (v * 10 ^ n))))
            (fun rets => |==> (emp ∗ (⌜rets = [.int .w64 ptr]⌝ ∗ Big32x40Own ptr (v * 10 ^ n))))
            (fun out _ => onExit out) ptr (dragonPow10Limbs[n]'hn_lt10) ds.length tablesOwn
            hsz_le arr0 harr0 ds.length hds_pos (Nat.le_refl _) arr0 harr0
            (fun _ _ _ => rfl) 0#64 (by decide) (by simp [Nat.sub_self, bigVal_nil]) ?_
          · rw [Nat.sub_self, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at hloop
            exact wpBlockTerm_conseq (sepConj_elim_right _ _) hloop
          · intro arr1 carry1 harr1 hc1_lt hval1 harr1_hi
            have htk0 : arr0.take ds.length = ds := by simp only [arr0, List.take_left]
            rw [htk0, show bigVal ds = v from bigVal_bigOfNat v, dragonPow10Limbs_getElem_val n hn8] at hval1
            have hv_ge : 2 ^ (32 * (ds.length - 1)) ≤ v := by
              have := bigCanon_val_ge_pow (bigCanon_bigOfNat v) hds_ne
              rwa [bigVal_bigOfNat] at this
            have hfin := mul_small_finish_canon harr1 hds_pos hsz_le hv_ge (Nat.pow_pos (by decide))
              hval1 hc1_lt hfit
            -- blk 5: check carry1 == 0
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 5 _ _ rfl _ ?_
            v4_skip_pure
            refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
            by_cases hc0 : carry1 = 0#64
            · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_iff_eq.mpr hc0) rfl ?_; v4_norm_args
              -- blk 8
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 8 _ _ rfl _ ?_
              v4_skip_pure
              refine wpOps_cons_store_slice_erased _ _ _ _ .w64 _ _ _ _ _ _ ptr
                (bigBufBytes arr1 (BitVec.ofNat 64 ds.length)) 160 rfl
                (by simp only [MemW.bytes, bigBufBytes_length harr1]; omega) ?_
              v4_eval_simp
              rw [encodeLE_w64_int64, writeSlice_big_size harr1]
              refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
              refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_; v4_norm_args
              have htk_eq := hfin.1 hc0
              have hlen_res : (bigOfNat (v * 10 ^ n)).length = ds.length := by
                rw [← htk_eq, List.length_take, Nat.min_eq_left (by omega)]
              rw [← hlen_res]
              refine Entails.trans (sepConj_mono (dragon_bigBuf_to_own hptr_bnd harr1 (by rwa [hlen_res])
                (fun t ht1 ht2 => by rw [harr1_hi t (by omega) ht2]; exact harr0_zero t (by omega) ht2)) Entails.rfl) ?_
              refine Entails.trans (sepConj_elim_left _ _) ?_
              refine Entails.trans ?_ (bupd_intro _)
              refine Entails.trans (by sep_perm :
                Big32x40Own ptr (v * 10 ^ n) ⊢ emp ∗ (emp ∗ Big32x40Own ptr (v * 10 ^ n))) ?_
              exact sepConj_mono Entails.rfl (sepConj_mono (pure_intro rfl) Entails.rfl)
            · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_false_of_ne hc0) rfl ?_; v4_norm_args
              rcases hfin.2 hc0 with ⟨hds_lt40, htk_eq⟩
              -- blk 6: check ds.length == 40
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 6 _ _ rfl _ ?_
              v4_skip_pure
              refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
              have hne40 : (BitVec.ofNat 64 ds.length == 0x28#64) = false := by
                simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
                have ht := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
              refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hne40 rfl ?_; v4_norm_args
              -- blk 7: store carry1.trunc32 at ptr + 4 * ds.length -> blk 8
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 7 _ _ rfl _ ?_
              v4_skip_pure
              refine wpOps_cons_store_slice_erased _ _ _ _ .w32 _ _ _ _ _ _ ptr
                (bigBufBytes arr1 (BitVec.ofNat 64 ds.length)) (4 * ds.length)
                (by rw [bv64_ofNat_shl2]; rfl)
                (by simp only [MemW.bytes, bigBufBytes_length harr1]; omega) ?_
              v4_eval_simp
              rw [encodeLE_w32_int32, writeSlice_big_limb harr1 hds_lt40 (carry1.truncate 32)]
              v4_skip_pure
              refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
              refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
              rw [bv64_ofNat_add1]
              have harr2_len : (arr1.set ds.length (carry1.truncate 32)).length = 40 := by simp [harr1]
              -- blk 8
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 8 _ _ rfl _ ?_
              v4_skip_pure
              refine wpOps_cons_store_slice_erased _ _ _ _ .w64 _ _ _ _ _ _ ptr
                (bigBufBytes (arr1.set ds.length (carry1.truncate 32)) (BitVec.ofNat 64 ds.length)) 160 rfl
                (by simp only [MemW.bytes, bigBufBytes_length harr2_len]; omega) ?_
              v4_eval_simp
              rw [encodeLE_w64_int64, writeSlice_big_size harr2_len]
              refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
              refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_; v4_norm_args
              have hlen_res : (bigOfNat (v * 10 ^ n)).length = ds.length + 1 := by
                rw [← htk_eq, List.length_take, Nat.min_eq_left (by omega)]
              rw [← hlen_res]
              refine Entails.trans (sepConj_mono (dragon_bigBuf_to_own hptr_bnd harr2_len (by rwa [hlen_res])
                (fun t ht1 ht2 => by
                  rw [List.getElem_set_ne (by omega), harr1_hi t (by omega) ht2]
                  exact harr0_zero t (by omega) ht2)) Entails.rfl) ?_
              refine Entails.trans (sepConj_elim_left _ _) ?_
              refine Entails.trans ?_ (bupd_intro _)
              refine Entails.trans (by sep_perm :
                Big32x40Own ptr (v * 10 ^ n) ⊢ emp ∗ (emp ∗ Big32x40Own ptr (v * 10 ^ n))) ?_
              exact sepConj_mono Entails.rfl (sepConj_mono (pure_intro rfl) Entails.rfl)
      · -- General path: `8 ≤ n < 512`, so `0 < v`
        have hv_pos : 0 < v := by omega
        have hge8 : (0x8#64 : BitVec 64).ule (BitVec.ofNat 64 n) = true := by
          simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hge8 rfl ?_; v4_norm_args
        rw [BitVec.zero_or]
        let e0 := n % 8
        let e1 := e0 + (if n.testBit 3 then 8 else 0)
        let e2 := e1 + (if n.testBit 4 then 16 else 0)
        let e3 := e2 + (if n.testBit 5 then 32 else 0)
        let e4 := e3 + (if n.testBit 6 then 64 else 0)
        let e5 := e4 + (if n.testBit 7 then 128 else 0)
        let e6 := e5 + (if n.testBit 8 then 256 else 0)
        have he6_eq : e6 = n := (pow5_bit_decomp n hn).symm
        have he_le : e0 ≤ e1 ∧ e1 ≤ e2 ∧ e2 ≤ e3 ∧ e3 ≤ e4 ∧ e4 ≤ e5 ∧ e5 ≤ n := by
          dsimp only [e0, e1, e2, e3, e4, e5, e6] at he6_eq ⊢; omega
        have hfit_e : ∀ e, e ≤ n → v * 5 ^ e < 2 ^ 1280 := fun e hle =>
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left v (pow5_le_pow10 e n hle)) hfit
        have hlen5 := bigOfNat_pow5_lengths
        let wpPost : List Val → SepProp := fun rets =>
          |==> (emp ∗ ⌜rets = [Val.int .w64 ptr]⌝ ∗ Big32x40Own ptr (v * 10 ^ n))
        -- Reusable call helper for `Op.call 0 16` (`Big32x40::mul_digits`) on a `POW5TO*` table
        have hcall_pow5 : ∀ (cur exp : Nat) (otherPtr : BitVec 64) (argVars : List VarId)
            (rest : List Op) (env : List Val) (k : List Val → SepProp),
            envGetList env argVars = [Val.int .w64 ptr, Val.int .w64 otherPtr, Val.int .w64 (BitVec.ofNat 64 (bigOfNat (5 ^ exp)).length)] →
            otherPtr.toNat + 4 * (bigOfNat (5 ^ exp)).length ≤ 2 ^ 64 →
            (bigOfNat (5 ^ exp)).length ≤ 40 →
            cur * 5 ^ exp < 2 ^ 1280 →
            (tablesOwn ⊢ tablesOwn ∗ ptsTo otherPtr .discarded (u32ListBytes (bigOfNat (5 ^ exp)))) →
            ((Big32x40Own ptr (cur * 5 ^ exp) ∗ tablesOwn) ⊢
              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } ab (fun out _ => onExit out) rest (Val.int .w64 ptr :: env) k) →
            (Big32x40Own ptr cur ∗ tablesOwn) ⊢
              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } ab (fun out _ => onExit out)
                (Op.call 0 16 argVars :: rest) env k := by
          intro cur exp otherPtr argVars rest env k hargEq hobnd hole hfitc htbl hcont
          have hcall0 : envCtx.calls 0 16 (mulDigitsV4Spec ptr otherPtr .discarded cur (bigOfNat (5 ^ exp))) :=
            Or.inl ⟨rfl, rfl, ptr, otherPtr, .discarded, cur, bigOfNat (5 ^ exp), rfl⟩
          refine wpOps_conseq ?_ (wpOps_cons_call_erased envCtx { tlsBase := tp } ab (fun out _ => onExit out)
            0 16 argVars rest env k (mulDigitsV4Spec ptr otherPtr .discarded cur (bigOfNat (5 ^ exp))) tablesOwn hcall0 ?_)
          · dsimp only [mulDigitsV4Spec]
            rw [hargEq]
            have hfit' : cur * bigVal (bigOfNat (5 ^ exp)) < 2 ^ 1280 := by rwa [bigVal_bigOfNat]
            refine Entails.trans (sepConj_mono Entails.rfl htbl) ?_
            refine Entails.trans (by sep_perm :
              Big32x40Own ptr cur ∗ (tablesOwn ∗ ptsTo otherPtr .discarded (u32ListBytes (bigOfNat (5 ^ exp)))) ⊢
              (emp ∗ Big32x40Own ptr cur ∗ ptsTo otherPtr .discarded (u32ListBytes (bigOfNat (5 ^ exp)))) ∗ tablesOwn) ?_
            exact sepConj_mono (sepConj_mono (pure_intro ⟨rfl, bigCanon_bigOfNat _, hole, hobnd, hfit'⟩) Entails.rfl) Entails.rfl
          · intro retVals
            dsimp only [mulDigitsV4Spec]
            rw [bigVal_bigOfNat]
            refine wpOps_conseq (by sep_perm :
              tablesOwn ∗ (⌜retVals = [Val.int .w64 ptr]⌝ ∗ Big32x40Own ptr (cur * 5 ^ exp) ∗
                ptsTo otherPtr .discarded (u32ListBytes (bigOfNat (5 ^ exp)))) ⊢
              ⌜retVals = [Val.int .w64 ptr]⌝ ∗
                ((Big32x40Own ptr (cur * 5 ^ exp) ∗ tablesOwn) ∗
                  ptsTo otherPtr .discarded (u32ListBytes (bigOfNat (5 ^ exp))))) ?_
            refine pure_sepConj_elim_left fun hret => ?_
            subst hret
            exact wpOps_conseq (sepConj_elim_left _ _) hcont
        -- Bottom-up block continuations: blk 33 -> blk 38 -> blk 32 -> blk 31 -> blk 37 -> blk 30 -> blk 36 -> blk 29 -> blk 35 -> blk 28 -> blk 34 -> blk 27 -> blk 18
        have hblk33 :
            (Big32x40Own ptr (v * 5 ^ n) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 33
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 33 _ _ rfl _ ?_
          v4_skip_pure
          rw [BitVec.zero_or]
          have hcall1 : envCtx.calls 1 11 (mulPow2V4Spec ptr (v * 5 ^ n) n) :=
            Or.inr ⟨rfl, rfl, ptr, v * 5 ^ n, n, rfl⟩
          refine wpOps_conseq ?_ (wpOps_cons_call_erased envCtx { tlsBase := tp } ab (fun out _ => onExit out)
            1 11 [3, 0] [] _ _ (mulPow2V4Spec ptr (v * 5 ^ n) n) tablesOwn hcall1 ?_)
          · dsimp only [mulPow2V4Spec]
            have hpos' : 0 < v * 5 ^ n := Nat.mul_pos hv_pos (Nat.pow_pos (by decide))
            have hfit' : v * 5 ^ n * 2 ^ n < 2 ^ 1280 := by rw [Nat.mul_assoc, pow5_mul_pow2_eq_pow10]; exact hfit
            refine Entails.trans (by sep_perm :
              Big32x40Own ptr (v * 5 ^ n) ∗ tablesOwn ⊢ (emp ∗ Big32x40Own ptr (v * 5 ^ n)) ∗ tablesOwn) ?_
            exact sepConj_mono (sepConj_mono (pure_intro ⟨rfl, by omega, Or.inl hpos', hfit'⟩) Entails.rfl) Entails.rfl
          · intro retVals
            dsimp only [mulPow2V4Spec]
            rw [Nat.mul_assoc, pow5_mul_pow2_eq_pow10]
            refine wpOps_conseq (by sep_perm :
              tablesOwn ∗ (⌜retVals = [Val.int .w64 ptr]⌝ ∗ Big32x40Own ptr (v * 10 ^ n)) ⊢
              ⌜retVals = [Val.int .w64 ptr]⌝ ∗ (Big32x40Own ptr (v * 10 ^ n) ∗ tablesOwn)) ?_
            refine pure_sepConj_elim_left fun hret => ?_
            subst hret
            refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
            refine wpTerm_ret_erased _ _ _ _ _ _ _ _ ?_; v4_norm_args
            refine Entails.trans (sepConj_elim_left _ _) ?_
            refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans (by sep_perm :
              Big32x40Own ptr (v * 10 ^ n) ⊢ emp ∗ (emp ∗ Big32x40Own ptr (v * 10 ^ n))) ?_
            exact sepConj_mono Entails.rfl (sepConj_mono (pure_intro rfl) Entails.rfl)
        have hblk38 :
            (Big32x40Own ptr (v * 5 ^ n) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 38
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 38 _ _ rfl _ ?_
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
          exact hblk33
        have hblk32 : n.testBit 8 = true →
            (Big32x40Own ptr (v * 5 ^ e5) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 32
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          intro hb8
          have he_add : e5 + 256 = n := by dsimp only [e6] at he6_eq; simp [hb8] at he6_eq; omega
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 32 _ _ rfl _ ?_
          v4_skip_pure
          refine hcall_pow5 (v * 5 ^ e5) 256
            (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO256Atom.id)
            [4, 2, 0] [] _ _ ?_ hb256 (by omega)
            (by rw [Nat.mul_assoc, ← Nat.pow_add, he_add]; exact hfit_e n (Nat.le_refl _))
            (by dsimp only [tablesOwn]; sep_perm) ?_
          · simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, envCtx, BitVec.add_zero]
            rw [show (0x13#64 : BitVec 64) = BitVec.ofNat 64 (bigOfNat (5 ^ 256)).length by rw [hlen5.2.2.2.2]]
          · rw [Nat.mul_assoc, ← Nat.pow_add, he_add]
            refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
            refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
            exact hblk33
        have hblk31 :
            (Big32x40Own ptr (v * 5 ^ e5) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 31
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 31 _ _ rfl _ ?_
          v4_skip_pure
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          cases hb8 : n.testBit 8
          · have hcond : ((BitVec.ofNat 64 n &&& 0x100#64) == 0#64) = true := by
              have := bv64_and_bit_eq_zero n 8 hn (by decide); rw [hb8] at this; exact this
            refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            have he5n : e5 = n := by dsimp only [e6] at he6_eq; simp [hb8] at he6_eq; omega
            rw [he5n]; exact hblk33
          · have hcond : ((BitVec.ofNat 64 n &&& 0x100#64) == 0#64) = false := by
              have := bv64_and_bit_eq_zero n 8 hn (by decide); rw [hb8] at this; exact this
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            exact hblk32 hb8
        have hblk37 : n.testBit 7 = true →
            (Big32x40Own ptr (v * 5 ^ e4) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 37
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          intro hb7
          have he_add : e4 + 128 = e5 := by dsimp only [e5]; simp [hb7]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 37 _ _ rfl _ ?_
          v4_skip_pure
          refine hcall_pow5 (v * 5 ^ e4) 128
            (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9POW5TO128Atom.id)
            [4, 2, 0] _ _ _ ?_ hb128 (by omega)
            (by rw [Nat.mul_assoc, ← Nat.pow_add, he_add]; exact hfit_e e5 he_le.2.2.2.2.2)
            (by dsimp only [tablesOwn]; sep_perm) ?_
          · simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, envCtx, BitVec.add_zero]
            rw [show (0xa#64 : BitVec 64) = BitVec.ofNat 64 (bigOfNat (5 ^ 128)).length by rw [hlen5.2.2.2.1]]
          · rw [Nat.mul_assoc, ← Nat.pow_add, he_add]
            v4_skip_pure
            refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
            cases hb8 : n.testBit 8
            · have hcond : ((BitVec.ofNat 64 n &&& 0x100#64) != 0#64) = false := by
                have := bv64_and_bit_ne_zero n 8 hn (by decide); rw [hb8] at this; exact this
              refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
              have he5n : e5 = n := by dsimp only [e6] at he6_eq; simp [hb8] at he6_eq; omega
              rw [he5n]; exact hblk38
            · have hcond : ((BitVec.ofNat 64 n &&& 0x100#64) != 0#64) = true := by
                have := bv64_and_bit_ne_zero n 8 hn (by decide); rw [hb8] at this; exact this
              refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
              exact hblk32 hb8
        have hblk30 :
            (Big32x40Own ptr (v * 5 ^ e4) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 30
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 30 _ _ rfl _ ?_
          v4_skip_pure
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          cases hb7 : n.testBit 7
          · have hcond : ((BitVec.ofNat 64 n &&& 0x80#64) != 0#64) = false := by
              have := bv64_and_bit_ne_zero n 7 hn (by decide); rw [hb7] at this; exact this
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            have he45 : e4 = e5 := by dsimp only [e5]; simp [hb7]
            rw [he45]; exact hblk31
          · have hcond : ((BitVec.ofNat 64 n &&& 0x80#64) != 0#64) = true := by
              have := bv64_and_bit_ne_zero n 7 hn (by decide); rw [hb7] at this; exact this
            refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            exact hblk37 hb7
        have hblk36 : n.testBit 6 = true →
            (Big32x40Own ptr (v * 5 ^ e3) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 36
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          intro hb6
          have he_add : e3 + 64 = e4 := by dsimp only [e4]; simp [hb6]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 36 _ _ rfl _ ?_
          v4_skip_pure
          refine hcall_pow5 (v * 5 ^ e3) 64
            (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO64Atom.id)
            [4, 2, 0] _ _ _ ?_ hb64 (by omega)
            (by rw [Nat.mul_assoc, ← Nat.pow_add, he_add]; exact hfit_e e4 (by omega))
            (by dsimp only [tablesOwn]; sep_perm) ?_
          · simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, envCtx, BitVec.add_zero]
            rw [show (0x5#64 : BitVec 64) = BitVec.ofNat 64 (bigOfNat (5 ^ 64)).length by rw [hlen5.2.2.1]]
          · rw [Nat.mul_assoc, ← Nat.pow_add, he_add]
            v4_skip_pure
            refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
            cases hb7 : n.testBit 7
            · have hcond : ((BitVec.ofNat 64 n &&& 0x80#64) == 0#64) = true := by
                have := bv64_and_bit_eq_zero n 7 hn (by decide); rw [hb7] at this; exact this
              refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
              have he45 : e4 = e5 := by dsimp only [e5]; simp [hb7]
              rw [he45]; exact hblk31
            · have hcond : ((BitVec.ofNat 64 n &&& 0x80#64) == 0#64) = false := by
                have := bv64_and_bit_eq_zero n 7 hn (by decide); rw [hb7] at this; exact this
              refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
              exact hblk37 hb7
        have hblk29 :
            (Big32x40Own ptr (v * 5 ^ e3) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 29
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 29 _ _ rfl _ ?_
          v4_skip_pure
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          cases hb6 : n.testBit 6
          · have hcond : ((BitVec.ofNat 64 n &&& 0x40#64) != 0#64) = false := by
              have := bv64_and_bit_ne_zero n 6 hn (by decide); rw [hb6] at this; exact this
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            have he34 : e3 = e4 := by dsimp only [e4]; simp [hb6]
            rw [he34]; exact hblk30
          · have hcond : ((BitVec.ofNat 64 n &&& 0x40#64) != 0#64) = true := by
              have := bv64_and_bit_ne_zero n 6 hn (by decide); rw [hb6] at this; exact this
            refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            exact hblk36 hb6
        have hblk35 : n.testBit 5 = true →
            (Big32x40Own ptr (v * 5 ^ e2) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 35
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          intro hb5
          have he_add : e2 + 32 = e3 := by dsimp only [e3]; simp [hb5]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 35 _ _ rfl _ ?_
          v4_skip_pure
          refine hcall_pow5 (v * 5 ^ e2) 32
            (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO32Atom.id)
            [4, 2, 0] _ _ _ ?_ hb32 (by omega)
            (by rw [Nat.mul_assoc, ← Nat.pow_add, he_add]; exact hfit_e e3 (by omega))
            (by dsimp only [tablesOwn]; sep_perm) ?_
          · simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, envCtx, BitVec.add_zero]
            rw [show (0x3#64 : BitVec 64) = BitVec.ofNat 64 (bigOfNat (5 ^ 32)).length by rw [hlen5.2.1]]
          · rw [Nat.mul_assoc, ← Nat.pow_add, he_add]
            v4_skip_pure
            refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
            cases hb6 : n.testBit 6
            · have hcond : ((BitVec.ofNat 64 n &&& 0x40#64) == 0#64) = true := by
                have := bv64_and_bit_eq_zero n 6 hn (by decide); rw [hb6] at this; exact this
              refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
              have he34 : e3 = e4 := by dsimp only [e4]; simp [hb6]
              rw [he34]; exact hblk30
            · have hcond : ((BitVec.ofNat 64 n &&& 0x40#64) == 0#64) = false := by
                have := bv64_and_bit_eq_zero n 6 hn (by decide); rw [hb6] at this; exact this
              refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
              exact hblk36 hb6
        have hblk28 :
            (Big32x40Own ptr (v * 5 ^ e2) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 28
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 28 _ _ rfl _ ?_
          v4_skip_pure
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          cases hb5 : n.testBit 5
          · have hcond : ((BitVec.ofNat 64 n &&& 0x20#64) != 0#64) = false := by
              have := bv64_and_bit_ne_zero n 5 hn (by decide); rw [hb5] at this; exact this
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            have he23 : e2 = e3 := by dsimp only [e3]; simp [hb5]
            rw [he23]; exact hblk29
          · have hcond : ((BitVec.ofNat 64 n &&& 0x20#64) != 0#64) = true := by
              have := bv64_and_bit_ne_zero n 5 hn (by decide); rw [hb5] at this; exact this
            refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            exact hblk35 hb5
        have hblk34 : n.testBit 4 = true →
            (Big32x40Own ptr (v * 5 ^ e1) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 34
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          intro hb4
          have he_add : e1 + 16 = e2 := by dsimp only [e2]; simp [hb4]
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 34 _ _ rfl _ ?_
          v4_skip_pure
          refine hcall_pow5 (v * 5 ^ e1) 16
            (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon8POW5TO16Atom.id)
            [4, 2, 0] _ _ _ ?_ hb16 (by omega)
            (by rw [Nat.mul_assoc, ← Nat.pow_add, he_add]; exact hfit_e e2 (by omega))
            (by dsimp only [tablesOwn]; sep_perm) ?_
          · simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, envCtx, BitVec.add_zero]
            rw [show (0x2#64 : BitVec 64) = BitVec.ofNat 64 (bigOfNat (5 ^ 16)).length by rw [hlen5.1]]
          · rw [Nat.mul_assoc, ← Nat.pow_add, he_add]
            v4_skip_pure
            refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
            cases hb5 : n.testBit 5
            · have hcond : ((BitVec.ofNat 64 n &&& 0x20#64) == 0#64) = true := by
                have := bv64_and_bit_eq_zero n 5 hn (by decide); rw [hb5] at this; exact this
              refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
              have he23 : e2 = e3 := by dsimp only [e3]; simp [hb5]
              rw [he23]; exact hblk29
            · have hcond : ((BitVec.ofNat 64 n &&& 0x20#64) == 0#64) = false := by
                have := bv64_and_bit_eq_zero n 5 hn (by decide); rw [hb5] at this; exact this
              refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
              exact hblk35 hb5
        have hblk27 : ∀ (arr2 : List (BitVec 32)) (harr2 : arr2.length = 40),
            arr2.take (bigOfNat (v * 5 ^ e1)).length = bigOfNat (v * 5 ^ e1) →
            (∀ t, (bigOfNat (v * 5 ^ e1)).length ≤ t → (ht2 : t < 40) → arr2[t]'(by omega) = 0#32) →
            (ptsTo ptr .full (bigBufBytes arr2 (BitVec.ofNat 64 (bigOfNat (v * 5 ^ e1)).length)) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 27
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          intro arr2 harr2 htk2 hzero2
          refine wpBlockTerm_conseq (sepConj_mono (dragon_bigBuf_to_own hptr_bnd harr2 htk2 hzero2) Entails.rfl) ?_
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 27 _ _ rfl _ ?_
          v4_skip_pure
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          cases hb4 : n.testBit 4
          · have hcond : ((BitVec.ofNat 64 n &&& 0x10#64) != 0#64) = false := by
              have := bv64_and_bit_ne_zero n 4 hn (by decide); rw [hb4] at this; exact this
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            have he12 : e1 = e2 := by dsimp only [e2]; simp [hb4]
            rw [he12]; exact hblk28
          · have hcond : ((BitVec.ofNat 64 n &&& 0x10#64) != 0#64) = true := by
              have := bv64_and_bit_ne_zero n 4 hn (by decide); rw [hb4] at this; exact this
            refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            exact hblk34 hb4
        -- blk 18 (bit 3: 5^8 = 0x5f5e1)
        have hblk18 : ∀ (arr1 : List (BitVec 32)) (harr1 : arr1.length = 40),
            arr1.take (bigOfNat (v * 5 ^ e0)).length = bigOfNat (v * 5 ^ e0) →
            (∀ t, (bigOfNat (v * 5 ^ e0)).length ≤ t → (ht2 : t < 40) → arr1[t]'(by omega) = 0#32) →
            (ptsTo ptr .full (bigBufBytes arr1 (BitVec.ofNat 64 (bigOfNat (v * 5 ^ e0)).length)) ∗ tablesOwn) ⊢
              wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } dragonMulPow10_l2 ab wpPost wpPost (fun out _ => onExit out) 18
                [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 n)] := by
          intro arr1 harr1 htk1 hzero1
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 18 _ _ rfl _ ?_
          v4_skip_pure
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          cases hb3 : n.testBit 3
          · have hcond : ((BitVec.ofNat 64 n &&& 0x8#64) == 0#64) = true := by
              have := bv64_and_bit_eq_zero n 3 hn (by decide); rw [hb3] at this; exact this
            refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            have he01 : e0 = e1 := by dsimp only [e1]; simp [hb3]
            rw [he01] at htk1 hzero1 ⊢
            exact hblk27 arr1 harr1 htk1 hzero1
          · have hcond : ((BitVec.ofNat 64 n &&& 0x8#64) == 0#64) = false := by
              have := bv64_and_bit_eq_zero n 3 hn (by decide); rw [hb3] at this; exact this
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
            -- blk 19
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 19 _ _ rfl _ ?_
            v4_skip_pure
            refine wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ ptr .full
              (bigBufBytes arr1 (BitVec.ofNat 64 (bigOfNat (v * 5 ^ e0)).length)) 160
              (Arm64.leBytes64 (BitVec.ofNat 64 (bigOfNat (v * 5 ^ e0)).length)) rfl
              (by simp only [MemW.bytes, bigBufBytes_length harr1]; omega)
              (readSlice_big_size harr1) ?_
            rw [decodeLE_w64_leBytes64]
            v4_skip_pure
            refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
            let v1 := v * 5 ^ e0
            let ds1 := bigOfNat v1
            have hv1_pos : 0 < v1 := Nat.mul_pos hv_pos (Nat.pow_pos (by decide))
            have hds1_ne : ds1 ≠ [] := by simp only [ds1]; rw [bigOfNat_pos hv1_pos]; exact List.cons_ne_nil _ _
            have hds1_pos : 1 ≤ ds1.length := by
              cases h : ds1 with | nil => exact absurd h hds1_ne | cons _ _ => simp
            have hds1_le40 : ds1.length ≤ 40 := by
              refine (bigOfNat_length_le_iff (v := v1) (k := 40)).mpr ?_
              have h32 : 32 * 40 = 1280 := rfl
              rw [h32]; exact hfit_e e0 (by omega)
            have hgt40_1 : (0x28#64 : BitVec 64).ult (BitVec.ofNat 64 (bigOfNat (v * 5 ^ e0)).length) = false := by
              dsimp only [ds1, v1] at hds1_le40
              simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hgt40_1 rfl ?_; v4_norm_args
            -- blk 20
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 20 _ _ rfl _ ?_
            v4_skip_pure
            refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
            have hds1_ne0 : (BitVec.ofNat 64 (bigOfNat (v * 5 ^ e0)).length == 0#64) = false := by
              dsimp only [ds1, v1] at hds1_pos hds1_le40
              simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
              have ht := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hds1_ne0 rfl ?_; v4_norm_args
            -- blk 21 -> blk 22
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 21 _ _ rfl _ ?_
            v4_skip_pure
            refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
            refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
            rw [bv64_ofNat_shl2, BitVec.zero_or, bv32_insertBits_5f5e1]
            have hloop2 := @dragon_blk22_loop_wp envCtx { tlsBase := tp } ab wpPost wpPost
              (fun out _ => onExit out) ptr 0x5f5e1#32 ds1.length n tablesOwn
              hds1_le40 arr1 harr1 ds1.length hds1_pos (Nat.le_refl _) arr1 harr1
              (fun _ _ _ => rfl) 0#64 (by decide) (by simp [Nat.sub_self, bigVal_nil]) ?_
            · rw [Nat.sub_self, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at hloop2
              exact hloop2
            · intro arr2 carry2 harr2 hc2_lt hval2 harr2_hi
              have he_add3 : e0 + 8 = e1 := by dsimp only [e1]; simp [hb3]
              have hm58_val : (0x5f5e1#32 : BitVec 32).toNat = 5 ^ 8 := by decide
              rw [htk1, show bigVal ds1 = v1 from bigVal_bigOfNat v1, hm58_val] at hval2
              have hv1_ge : 2 ^ (32 * (ds1.length - 1)) ≤ v1 := by
                have := bigCanon_val_ge_pow (bigCanon_bigOfNat v1) hds1_ne
                rwa [bigVal_bigOfNat] at this
              have hprod1 : v1 * 5 ^ 8 = v * 5 ^ e1 := by
                dsimp only [v1]; rw [Nat.mul_assoc, ← Nat.pow_add, he_add3]
              have hfin2 := mul_small_finish_canon harr2 hds1_pos hds1_le40 hv1_ge (Nat.pow_pos (by decide))
                hval2 hc2_lt (by rw [hprod1]; exact hfit_e e1 (by omega))
              -- blk 23
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 23 _ _ rfl _ ?_
              v4_skip_pure
              refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
              by_cases hc0 : carry2 = 0#64
              · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_iff_eq.mpr hc0) rfl ?_; v4_norm_args
                -- blk 26 -> blk 27
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 26 _ _ rfl _ ?_
                v4_skip_pure
                refine wpOps_cons_store_slice_erased _ _ _ _ .w64 _ _ _ _ _ _ ptr
                  (bigBufBytes arr2 (BitVec.ofNat 64 ds1.length)) 160 rfl
                  (by simp only [MemW.bytes, bigBufBytes_length harr2]; omega) ?_
                v4_eval_simp
                rw [encodeLE_w64_int64, writeSlice_big_size harr2]
                refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
                refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
                have htk_eq : arr2.take ds1.length = bigOfNat (v * 5 ^ e1) := by
                  rw [← hprod1]; exact hfin2.1 hc0
                have hlen_res : (bigOfNat (v * 5 ^ e1)).length = ds1.length := by
                  rw [← htk_eq, List.length_take, Nat.min_eq_left (by omega)]
                rw [← hlen_res]
                exact hblk27 arr2 harr2 (by rwa [hlen_res])
                  (fun t ht1 ht2 => by
                    rw [harr2_hi t (by omega) ht2]
                    exact hzero1 t (by dsimp only [ds1, v1] at hlen_res; omega) ht2)
              · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_false_of_ne hc0) rfl ?_; v4_norm_args
                rcases hfin2.2 hc0 with ⟨hds1_lt40, htk_eq⟩
                rw [hprod1] at htk_eq
                -- blk 24
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 24 _ _ rfl _ ?_
                v4_skip_pure
                refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
                have hne40 : (BitVec.ofNat 64 ds1.length == 0x28#64) = false := by
                  simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
                  have ht := congrArg BitVec.toNat heq
                  simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
                refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hne40 rfl ?_; v4_norm_args
                -- blk 25
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 25 _ _ rfl _ ?_
                v4_skip_pure
                refine wpOps_cons_store_slice_erased _ _ _ _ .w32 _ _ _ _ _ _ ptr
                  (bigBufBytes arr2 (BitVec.ofNat 64 ds1.length)) (4 * ds1.length)
                  (by rw [bv64_ofNat_shl2]; rfl)
                  (by simp only [MemW.bytes, bigBufBytes_length harr2]; omega) ?_
                v4_eval_simp
                rw [encodeLE_w32_int32, writeSlice_big_limb harr2 hds1_lt40 (carry2.truncate 32)]
                v4_skip_pure
                refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
                refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
                rw [bv64_ofNat_add1]
                have harr3_len : (arr2.set ds1.length (carry2.truncate 32)).length = 40 := by simp [harr2]
                -- blk 26 -> blk 27
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 26 _ _ rfl _ ?_
                v4_skip_pure
                refine wpOps_cons_store_slice_erased _ _ _ _ .w64 _ _ _ _ _ _ ptr
                  (bigBufBytes (arr2.set ds1.length (carry2.truncate 32)) (BitVec.ofNat 64 ds1.length)) 160 rfl
                  (by simp only [MemW.bytes, bigBufBytes_length harr3_len]; omega) ?_
                v4_eval_simp
                rw [encodeLE_w64_int64, writeSlice_big_size harr3_len]
                refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
                refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
                have hlen_res : (bigOfNat (v * 5 ^ e1)).length = ds1.length + 1 := by
                  rw [← htk_eq, List.length_take, Nat.min_eq_left (by omega)]
                rw [← hlen_res]
                exact hblk27 _ harr3_len (by rwa [hlen_res])
                  (fun t ht1 ht2 => by
                    rw [List.getElem_set_ne (by omega), harr2_hi t (by omega) ht2]
                    exact hzero1 t (by dsimp only [ds1, v1] at hlen_res; omega) ht2)
        -- Now step blk 9 (low 3 bits `n % 8`: `5 ^ (n % 8)`)
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 9 _ _ rfl _ ?_
        v4_skip_pure
        refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
        by_cases he0_zero : n % 8 = 0
        · have hcond : ((BitVec.ofNat 64 n &&& 0x7#64) == 0#64) = true := by
            rw [bv64_and7_eq n hn, he0_zero]; rfl
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
          have hv_e0 : v * 5 ^ e0 = v := by simp [e0, he0_zero]
          have hlen_e0 : (bigOfNat (v * 5 ^ e0)).length = ds.length := by rw [hv_e0]
          rw [← hlen_e0]
          exact hblk18 arr0 harr0 (by rw [hv_e0]; simp [arr0, ds])
            (fun t ht1 ht2 => harr0_zero t (by omega) ht2)
        · have he0_ne0 : (BitVec.ofNat 64 (n % 8) == 0#64) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
            have ht := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
          have hcond : ((BitVec.ofNat 64 n &&& 0x7#64) == 0#64) = false := by
            rw [bv64_and7_eq n hn]; exact he0_ne0
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hcond rfl ?_; v4_norm_args
          rw [bv64_and7_eq n hn]
          -- blk 10
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 10 _ _ rfl _ ?_
          v4_skip_pure
          refine wpOps_cons_load_ro_erased _ _ _ _ .w64 _ _ _ _ _ ptr .full
            (bigBufBytes arr0 (BitVec.ofNat 64 ds.length)) 160 (Arm64.leBytes64 (BitVec.ofNat 64 ds.length))
            rfl (by simp only [MemW.bytes, bigBufBytes_length harr0]; omega)
            (readSlice_big_size harr0) ?_
          rw [decodeLE_w64_leBytes64]
          v4_skip_pure
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          have hgt40 : (0x28#64 : BitVec 64).ult (BitVec.ofNat 64 ds.length) = false := by
            simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hgt40 rfl ?_; v4_norm_args
          -- blk 11
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
          v4_skip_pure
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          have hds_ne : ds ≠ [] := by simp only [ds]; rw [bigOfNat_pos hv_pos]; exact List.cons_ne_nil _ _
          have hds_pos : 1 ≤ ds.length := by
            cases h : ds with | nil => exact absurd h hds_ne | cons _ _ => simp
          have hds_ne0 : (BitVec.ofNat 64 ds.length == 0#64) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
            have ht := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hds_ne0 rfl ?_; v4_norm_args
          -- blk 12
          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 12 _ _ rfl _ ?_
          v4_skip_pure
          have he0_lt10 : e0 < dragonPow10Limbs.length := by simp [dragonPow10Limbs]; omega
          have hp10_addr : envCtx.symAddr 2 + BitVec.ofInt 64 0 + (BitVec.ofNat 64 e0 <<< 2) =
              pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id + BitVec.ofNat 64 (4 * e0) := by
            simp only [envCtx, bv64_add_ofInt_0, BitVec.add_zero, bv64_ofNat_shl2]
          refine wpOps_conseq (by dsimp only [tablesOwn]; sep_perm)
            (wpOps_cons_load_ro_erased _ _ _ _ .w32 _ _ _ _ _
              (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon5POW10Atom.id)
              .discarded (u32ListBytes dragonPow10Limbs) (4 * e0)
              (Arm64.leBytes32 (dragonPow10Limbs[e0]'he0_lt10)) hp10_addr
              (by simp only [MemW.bytes, u32ListBytes_length]; omega)
              (readSlice_u32_limb he0_lt10) ?_)
          rw [decodeLE_w32_leBytes32]
          v4_skip_pure
          refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
          refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
          rw [bv64_ofNat_shl2, BitVec.zero_or]
          let m5 := (dragonPow10Limbs[e0]'he0_lt10) >>> (((BitVec.ofNat 64 e0).truncate 32).toNat % 32)
          have hloop1 := @dragon_blk13_loop_wp envCtx { tlsBase := tp } ab wpPost wpPost
            (fun out _ => onExit out) ptr m5 ds.length n tablesOwn
            hsz_le arr0 harr0 ds.length hds_pos (Nat.le_refl _) arr0 harr0
            (fun _ _ _ => rfl) 0#64 (by decide) (by simp [Nat.sub_self, bigVal_nil]) ?_
          · rw [Nat.sub_self, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at hloop1
            exact wpBlockTerm_conseq (sepConj_elim_right _ _) hloop1
          · intro arr1 carry1 harr1 hc1_lt hval1 harr1_hi
            have htk0 : arr0.take ds.length = ds := by simp only [arr0, List.take_left]
            have hm5_val : m5.toNat = 5 ^ e0 := dragonPow10Limbs_shr_val e0 (by omega)
            rw [htk0, show bigVal ds = v from bigVal_bigOfNat v, hm5_val] at hval1
            have hv_ge : 2 ^ (32 * (ds.length - 1)) ≤ v := by
              have := bigCanon_val_ge_pow (bigCanon_bigOfNat v) hds_ne
              rwa [bigVal_bigOfNat] at this
            have hfin1 := mul_small_finish_canon harr1 hds_pos hsz_le hv_ge (Nat.pow_pos (by decide))
              hval1 hc1_lt (hfit_e e0 (by omega))
            -- blk 14
            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 14 _ _ rfl _ ?_
            v4_skip_pure
            refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
            by_cases hc0 : carry1 = 0#64
            · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_iff_eq.mpr hc0) rfl ?_; v4_norm_args
              -- blk 17 -> blk 18
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 17 _ _ rfl _ ?_
              v4_skip_pure
              refine wpOps_cons_store_slice_erased _ _ _ _ .w64 _ _ _ _ _ _ ptr
                (bigBufBytes arr1 (BitVec.ofNat 64 ds.length)) 160 rfl
                (by simp only [MemW.bytes, bigBufBytes_length harr1]; omega) ?_
              v4_eval_simp
              rw [encodeLE_w64_int64, writeSlice_big_size harr1]
              refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
              refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
              have htk_eq := hfin1.1 hc0
              have hlen_res : (bigOfNat (v * 5 ^ e0)).length = ds.length := by
                rw [← htk_eq, List.length_take, Nat.min_eq_left (by omega)]
              rw [← hlen_res]
              exact hblk18 arr1 harr1 (by rwa [hlen_res])
                (fun t ht1 ht2 => by rw [harr1_hi t (by omega) ht2]; exact harr0_zero t (by omega) ht2)
            · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ (beq_false_of_ne hc0) rfl ?_; v4_norm_args
              rcases hfin1.2 hc0 with ⟨hds_lt40, htk_eq⟩
              -- blk 15
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 15 _ _ rfl _ ?_
              v4_skip_pure
              refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
              have hne40 : (BitVec.ofNat 64 ds.length == 0x28#64) = false := by
                simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
                have ht := congrArg BitVec.toNat heq
                simp only [BitVec.toNat_ofNat] at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
              refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ hne40 rfl ?_; v4_norm_args
              -- blk 16
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 16 _ _ rfl _ ?_
              v4_skip_pure
              refine wpOps_cons_store_slice_erased _ _ _ _ .w32 _ _ _ _ _ _ ptr
                (bigBufBytes arr1 (BitVec.ofNat 64 ds.length)) (4 * ds.length)
                (by rw [bv64_ofNat_shl2]; rfl)
                (by simp only [MemW.bytes, bigBufBytes_length harr1]; omega) ?_
              v4_eval_simp
              rw [encodeLE_w32_int32, writeSlice_big_limb harr1 hds_lt40 (carry1.truncate 32)]
              v4_skip_pure
              refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
              refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
              rw [bv64_ofNat_add1]
              have harr2_len : (arr1.set ds.length (carry1.truncate 32)).length = 40 := by simp [harr1]
              -- blk 17 -> blk 18
              refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 17 _ _ rfl _ ?_
              v4_skip_pure
              refine wpOps_cons_store_slice_erased _ _ _ _ .w64 _ _ _ _ _ _ ptr
                (bigBufBytes (arr1.set ds.length (carry1.truncate 32)) (BitVec.ofNat 64 ds.length)) 160 rfl
                (by simp only [MemW.bytes, bigBufBytes_length harr2_len]; omega) ?_
              v4_eval_simp
              rw [encodeLE_w64_int64, writeSlice_big_size harr2_len]
              refine wpOps_nil_erased _ _ _ _ _ _ _ ?_
              refine wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_; v4_norm_args
              have hlen_res : (bigOfNat (v * 5 ^ e0)).length = ds.length + 1 := by
                rw [← htk_eq, List.length_take, Nat.min_eq_left (by omega)]
              rw [← hlen_res]
              exact hblk18 _ harr2_len (by rwa [hlen_res])
                (fun t ht1 ht2 => by
                  rw [List.getElem_set_ne (by omega), harr1_hi t (by omega) ht2]
                  exact harr0_zero t (by omega) ht2)
  refine Reaches.mono_pre (by dsimp only [augSpec]; sep_perm) (hAugOk rb cap hsp hcap)

#derive_fn_specs sym "_RNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2"
  from big32x40_mul_pow2_atom_ok as big32x40_mul_pow2_sym_ok

#derive_fn_specs sym "_RNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2"
  from big32x40_mul_pow2_raw_atom_ok as big32x40_mul_pow2_raw_sym_ok

#derive_fn_specs sym "_RNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digits"
  from big32x40_mul_digits_atom_ok as big32x40_mul_digits_sym_ok

#derive_fn_specs sym "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10"
  from dragon_mul_pow10_atom_ok as dragon_mul_pow10_sym_ok

end VerifiedLibraries.RustStd

end
