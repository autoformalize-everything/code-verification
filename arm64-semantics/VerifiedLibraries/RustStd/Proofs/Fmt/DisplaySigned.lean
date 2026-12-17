/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralSigned
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.FmtInnerU64
import VerifiedLibraries.RustStd.Proofs.Fmt.DisplaySignedV4

/-!
# Signed Integer `core::fmt::Display` (`VerifiedLibraries.RustStd.Proofs.Fmt.DisplaySigned`)

Verifies three signed decimal formatters via ProofLib V4 Shallow on the unpadded fast path
(`SIGN_PLUS = 0`, `ALTERNATE = 0`, `width = 0#16`) for all two's-complement values including
`INT_MIN`, delegating sign-character and digit emission to `pad_integral_signed_sym_ok`:

1. `<i64 / isize as Display>::fmt` (`rNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmtAtom`,
   exporting both `_RNvXse_...x...` and ICF alias `_RNvXsj_...i...`)
2. `<i16 as Display>::fmt` (`rNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmtAtom`)
3. `<i32 as Display>::fmt` (`rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Signed Magnitude & Sign Helpers -/

/-- Non-negativity predicate for a two's-complement 64-bit signed integer (`v ≥ 0`). -/
@[expose] def i64IsNonNeg (v : BitVec 64) : Bool := !v.msb

/-- Unsigned magnitude `|v|` of a two's-complement 64-bit signed integer (`INT64_MIN ↦ 2^63`). -/
@[expose] def i64Mag (v : BitVec 64) : Nat := (if v.msb then -v else v).toNat

/-- Non-negativity predicate for a two's-complement 32-bit signed integer (`v ≥ 0`). -/
@[expose] def i32IsNonNeg (v : BitVec 32) : Bool := !v.msb

/-- Unsigned magnitude `|v|` of a two's-complement 32-bit signed integer (`INT32_MIN ↦ 2^31`). -/
@[expose] def i32Mag (v : BitVec 32) : Nat := (if v.msb then -v else v).toNat

/-- Non-negativity predicate for a two's-complement 16-bit signed integer (`v ≥ 0`). -/
@[expose] def i16IsNonNeg (v : BitVec 16) : Bool := !v.msb

/-- Unsigned magnitude `|v|` of a two's-complement 16-bit signed integer (`INT16_MIN ↦ 2^15`). -/
@[expose] def i16Mag (v : BitVec 16) : Nat := (if v.msb then -v else v).toNat

/-! ## 2. Specifications -/

/-- AAPCS64 contract for `<i64 / isize as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`SIGN_PLUS = 0`, `ALTERNATE = 0`, `width = 0#16`). -/
@[expose] def displayI64Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 80 + Nat.max (160 + vt.writeCharStackNeed) vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      valPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜PadIntegralSignedRel vt.onWrite (i64IsNonNeg v) (formatDecimalNat (i64Mag v)) s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames displayI64Spec

/-- AAPCS64 contract for `<i16 as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`SIGN_PLUS = 0`, `ALTERNATE = 0`, `width = 0#16`). -/
@[expose] def displayI16Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max (160 + vt.writeCharStackNeed) vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU16 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU16 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜PadIntegralSignedRel vt.onWrite (i16IsNonNeg v) (formatDecimalNat (i16Mag v)) s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames displayI16Spec

/-- AAPCS64 contract for `<i32 as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`SIGN_PLUS = 0`, `ALTERNATE = 0`, `width = 0#16`). -/
@[expose] def displayI32Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max (160 + vt.writeCharStackNeed) vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧
      flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsToU32 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU32 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜PadIntegralSignedRel vt.onWrite (i32IsNonNeg v) (formatDecimalNat (i32Mag v)) s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames displayI32Spec

/-! ## 3. Shared Pure, Memory & Shallow V4 Helpers -/

open ProofLib.V4 ProofLib.V4.Tactics ProofLib.V4.Shallow ProofLib.Arm64.V4
  ProofLib.Arm64.V4.Bridges

private abbrev decLutAtom : ObjDataAtom :=
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom

private theorem lut_atom_bytes_eq : decLutAtom.bytes = Pure.decDigitsLut := by
  decide +kernel

private def decLutMem (pl : LinkPlacement) : MemState :=
  memStateSingleImmut .discarded (pl.atomAddr decLutAtom.id) Pure.decDigitsLut

private theorem decLutMem_wellSized (pl : LinkPlacement) : (decLutMem pl).WellSized :=
  memStateSingleImmut_wellSized .discarded (pl.atomAddr decLutAtom.id) Pure.decDigitsLut

private theorem decLutMem_loadVal_w16 (pl : LinkPlacement) {k : Nat} (hk : k < 100) :
    (decLutMem pl).loadVal .w16 ⟨0, 2 * k, 2⟩ = Val.decodeLE .w16 (Pure.twoDigitsAscii k) := by
  have hslice : (decLutMem pl).readSlice ⟨0, 2 * k, 2⟩ = Pure.twoDigitsAscii k := by
    simp only [decLutMem, memStateSingleImmut, memStateOfEntries, MemState.readSlice,
      List.getElem?_cons_zero]
    exact Pure.decDigitsLut_pair hk
  simp [MemState.loadVal, hslice]

private theorem decLutMem_loadVal_w8_odd (pl : LinkPlacement) {d : Nat} (hd : d < 10) :
    (decLutMem pl).loadVal .w8 ⟨0, 2 * d + 1, 1⟩ = .int .w8 (Pure.digitAscii d) := by
  refine loadVal_w8_eq ?_
  have hlen : 2 * d + 1 < Pure.decDigitsLut.length := by rw [Pure.decDigitsLut_length]; omega
  simp only [decLutMem, memStateSingleImmut, memStateOfEntries, MemState.readSlice,
    List.getElem?_cons_zero]
  apply List.ext_getElem
  · simp [Pure.decDigitsLut_length]; omega
  · intro i _ h2
    have hi : i = 0 := by simp at h2; omega
    subst hi
    have hodd := Pure.decDigitsLut_odd (by omega : d < 100)
    rw [Nat.mod_eq_of_lt hd] at hodd
    simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
    simpa [List.getD_eq_getElem?_getD, hlen] using hodd

private theorem lut_extract_shallow {pl : LinkPlacement} :
    RODataAtomLoaded decLutAtom pl ⊢
      ⌜(pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut := by
  refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
  refine sepConj_mono (Entails.trans (roDataAtomLoaded_bounds decLutAtom pl) ?_)
    (by rw [← lut_atom_bytes_eq]; exact roData_ptsTo_discarded decLutAtom pl (hlen := by decide +kernel))
  exact pure_elim fun ⟨_, hle⟩ =>
    pure_intro (by change (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 48 at hle; omega)

private theorem wpOps_store_uninit_arm64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : (ptsTo a .full (Val.encodeLE w (envGet env valVar)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit a w.bytes ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  wpOps_store_uninit_erased (A := arm64V4Arch) hAddr hCont

private theorem formatDecimalNat_twoDigits {n : Nat} (hn : 10 ≤ n) :
    formatDecimalNat n =
      (if n / 100 = 0 then [] else formatDecimalNat (n / 100)) ++ Pure.twoDigitsAscii (n % 100) := by
  have h1 := Pure.formatDecimalNat_ge_10 hn
  rw [h1]
  unfold Pure.twoDigitsAscii
  have hm1 : (n % 100) / 10 = (n / 10) % 10 := by omega
  have hm2 : (n % 100) % 10 = n % 10 := by omega
  rw [hm1, hm2]
  by_cases h100 : n / 100 = 0
  · simp only [h100, ↓reduceIte, List.nil_append]
    have hlt10 : n / 10 < 10 := by omega
    rw [Pure.formatDecimalNat_lt_10 hlt10, Nat.mod_eq_of_lt hlt10]; rfl
  · simp only [h100, ↓reduceIte]
    have hge10 : 10 ≤ n / 10 := by omega
    rw [Pure.formatDecimalNat_ge_10 hge10, show (n / 10) / 10 = n / 100 by omega]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem formatDecimalNat_fourDigits {n : Nat} (hn : 1000 ≤ n) :
    formatDecimalNat n =
      (if n / 10000 = 0 then [] else formatDecimalNat (n / 10000)) ++
        Pure.twoDigitsAscii ((n % 10000) / 100) ++ Pure.twoDigitsAscii ((n % 10000) % 100) := by
  rw [formatDecimalNat_twoDigits (by omega : 10 ≤ n)]
  have h100 : n / 100 ≠ 0 := by omega
  simp only [h100, ↓reduceIte]
  rw [formatDecimalNat_twoDigits (by omega : 10 ≤ n / 100)]
  have hdiv : n / 100 / 100 = n / 10000 := by omega
  have hr1 : n / 100 % 100 = n % 10000 / 100 := by omega
  have hr2 : n % 100 = n % 10000 % 100 := by omega
  rw [hdiv, hr1, hr2]

private theorem reclaim_alloca {N off : Nat} (base : BitVec 64) (digits : List (BitVec 8))
    (hsum : off + digits.length = N) (hN : N ≤ 2 ^ 64) :
    ptsToUninit base off ∗ ptsTo (base + BitVec.ofNat 64 off) .full digits ⊢
      |==> ptsToUninit base N := by
  have h1 : ptsTo (base + BitVec.ofNat 64 off) .full digits ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) digits.length :=
    stackFrame_ptsTo_to_uninit_len rfl
  refine Entails.trans (sepConj_mono_right _ h1) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  refine bupd_mono ?_
  rw [← hsum]
  exact Entails.of_eq (ptsToUninit_add (addr := base) (m := off) (n := digits.length) (by omega)).symm

private theorem alloca_tail_bound {N : Nat} {base : BitVec 64} {len : Nat}
    (hbnd : base.toNat + N ≤ 2 ^ 64) (hlen : len ≤ N) (hpos : 1 ≤ len) :
    (base + BitVec.ofNat 64 (N - len)).toNat + len ≤ 2 ^ 64 := by
  have hbase : base.toNat + (N - len) < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : N - len < 2 ^ 64), Nat.mod_eq_of_lt hbase]
  omega

private theorem ptsTo_cons_merge (addr : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8))
    (hbnd : 1 + bs.length ≤ 2 ^ 64) :
    ptsTo addr .full [b] ∗ ptsTo (addr + 1#64) .full bs ⊢ ptsTo addr .full (b :: bs) := by
  have h := ptsTo_append (addr := addr) (dq := .full) (bs1 := [b]) (bs2 := bs) hbnd
  simp only [List.length_singleton, List.singleton_append] at h
  exact Entails.of_eq h.symm

private theorem ptsToUninit_split_tail (base : BitVec 64) {n k : Nat} (hk : k ≤ n) (hn : n ≤ 2 ^ 64) :
    ptsToUninit base n ⊢ ptsToUninit base (n - k) ∗ ptsToUninit (base + BitVec.ofNat 64 (n - k)) k := by
  have h := ptsToUninit_add (addr := base) (m := n - k) (n := k) (by omega)
  rw [Nat.sub_add_cancel hk] at h
  exact Entails.of_eq h

private theorem i64_mag_lt (v : BitVec 64) : i64Mag v < 2 ^ 64 :=
  (if v.msb then -v else v).isLt

private theorem zero_sle_eq_not_msb {w : Nat} (v : BitVec w) :
    (BitVec.ofNat w 0).sle v = !v.msb := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.sle_iff_toInt_le]
  have h0 : (BitVec.ofNat w 0).toInt = 0 := by
    rw [BitVec.toInt_eq_toNat_cond]; simp
  rw [h0]
  cases hm : v.msb
  · have hnn : 0 ≤ v.toInt := by
      rw [BitVec.toInt_eq_msb_cond, hm]; simp
    simp [hnn]
  · have hneg : v.toInt < 0 := by
      have hv : (v.toNat : Int) < (2 ^ w : Nat) := Int.ofNat_lt.mpr v.isLt
      rw [BitVec.toInt_eq_msb_cond, hm]; simp only [ite_true]; omega
    simp [show ¬ (0 : Int) ≤ v.toInt by omega]

private theorem i64_csneg_eq (v : BitVec 64) :
    (if (0#64).sle v = true then v else -v) = BitVec.ofNat 64 (i64Mag v) := by
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, zero_sle_eq_not_msb,
    i64Mag, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  cases v.msb <;> rfl

private theorem i64_sign_bit_eq (v : BitVec 64) :
    BitVec.truncate 32 (v >>> 63) ^^^ 1#32 = if i64IsNonNeg v then 1#32 else 0#32 := by
  have hv := v.isLt
  have hsh : BitVec.truncate 32 (v >>> 63) = if v.msb then 1#32 else 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    by_cases h : 2 ^ 63 ≤ v.toNat
    · simp only [h, decide_true, ite_true, BitVec.toNat_ofNat]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]; omega
  rw [hsh]
  cases hm : v.msb <;> simp [i64IsNonNeg, hm]

private theorem i16_mag_le (v : BitVec 16) : i16Mag v ≤ 32768 := by
  unfold i16Mag
  rw [BitVec.msb_eq_decide]
  have hv := v.isLt
  by_cases h : 2 ^ 15 ≤ v.toNat
  · simp only [h, decide_true, ite_true, BitVec.toNat_neg]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

private theorem i16_signExtend_msb (v : BitVec 16) : (v.signExtend 32).msb = v.msb := by
  simp [BitVec.msb_signExtend]

private theorem i16_csneg_eq (v : BitVec 16) :
    (if (0#32).sle (v.signExtend 32) = true then v.signExtend 32 else -(v.signExtend 32)) =
      BitVec.ofNat 32 (i16Mag v) := by
  rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl, zero_sle_eq_not_msb,
    i16_signExtend_msb, i16Mag]
  have hv := v.isLt
  cases hm : v.msb
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    apply BitVec.eq_of_toNat_eq
    have hlt : v.toNat < 2 ^ 15 := by rw [BitVec.msb_eq_decide, decide_eq_false_iff_not] at hm; omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hm, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    apply BitVec.eq_of_toNat_eq
    have hge : 2 ^ 15 ≤ v.toNat := by rwa [BitVec.msb_eq_decide, decide_eq_true_eq] at hm
    have hse : (v.signExtend 32).toNat = 2 ^ 32 - 2 ^ 16 + v.toNat := by
      have hi : (v.signExtend 32).toInt = v.toInt := BitVec.toInt_signExtend_of_le (by decide)
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hi
      have h32 : 2 * (v.signExtend 32).toNat ≥ 2 ^ 32 := by
        have hm32 : (v.signExtend 32).msb = true := by rw [i16_signExtend_msb]; exact hm
        rw [BitVec.msb_eq_decide, decide_eq_true_eq] at hm32; omega
      have h16 : 2 * v.toNat ≥ 2 ^ 16 := by omega
      simp only [show ¬ 2 * (v.signExtend 32).toNat < 2 ^ 32 by omega, ite_false,
        show ¬ 2 * v.toNat < 2 ^ 16 by omega] at hi
      omega
    rw [BitVec.toNat_neg, hse, BitVec.toNat_ofNat, BitVec.toNat_neg]
    have : (2 ^ 16 - v.toNat) % 2 ^ 16 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this]
    omega

private theorem i16_sign_bit_eq (v : BitVec 16) :
    ((v.signExtend 32 >>> 15) &&& 1#32) ^^^ 1#32 = if i16IsNonNeg v then 1#32 else 0#32 := by
  have hv := v.isLt
  cases hm : v.msb
  · simp only [i16IsNonNeg, hm, Bool.not_false, ite_true]
    have hlt : v.toNat < 2 ^ 15 := by rw [BitVec.msb_eq_decide, decide_eq_false_iff_not] at hm; omega
    have hse : (v.signExtend 32).toNat = v.toNat := by
      rw [BitVec.signExtend_eq_setWidth_of_msb_false hm, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ushiftRight, hse,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    rw [Nat.div_eq_of_lt (by omega : v.toNat < 2 ^ 15)]; decide
  · simp only [i16IsNonNeg, hm, Bool.not_true, Bool.false_eq_true, ite_false]
    have hge : 2 ^ 15 ≤ v.toNat := by rwa [BitVec.msb_eq_decide, decide_eq_true_eq] at hm
    have hse : (v.signExtend 32).toNat = 2 ^ 32 - 2 ^ 16 + v.toNat := by
      have hi : (v.signExtend 32).toInt = v.toInt := BitVec.toInt_signExtend_of_le (by decide)
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at hi
      have hm32 : (v.signExtend 32).msb = true := by rw [i16_signExtend_msb]; exact hm
      rw [BitVec.msb_eq_decide, decide_eq_true_eq] at hm32
      simp only [show ¬ 2 * (v.signExtend 32).toNat < 2 ^ 32 by omega, ite_false,
        show ¬ 2 * v.toNat < 2 ^ 16 by omega] at hi
      omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ushiftRight, hse,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hdiv : (2 ^ 32 - 2 ^ 16 + v.toNat) / 2 ^ 15 = 131071 := by omega
    rw [hdiv]; decide

private theorem i16_signExtend_eq_zero_iff (v : BitVec 16) :
    v.signExtend 32 = 0#32 ↔ i16Mag v = 0 := by
  have hv := v.isLt
  constructor
  · intro h
    have hm : v.msb = false := by
      have := congrArg BitVec.msb h; rw [i16_signExtend_msb] at this; exact this
    have ht := congrArg BitVec.toNat h
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hm, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] at ht
    simp [i16Mag, hm, ht]
  · intro h
    unfold i16Mag at h
    rw [BitVec.msb_eq_decide] at h
    by_cases hge : 2 ^ 15 ≤ v.toNat
    · simp only [hge, decide_true, ite_true, BitVec.toNat_neg] at h; omega
    · simp only [hge, decide_false, Bool.false_eq_true, ite_false] at h
      have hv0 : v = 0#16 := BitVec.eq_of_toNat_eq h
      subst hv0; decide

private theorem i32_mag_le (v : BitVec 32) : i32Mag v ≤ 2 ^ 31 := by
  unfold i32Mag
  rw [BitVec.msb_eq_decide]
  have hv := v.isLt
  by_cases h : 2 ^ 31 ≤ v.toNat
  · simp only [h, decide_true, ite_true, BitVec.toNat_neg]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

private theorem i32_csneg_eq (v : BitVec 32) :
    (if (0#32).sle v = true then v else -v) = BitVec.ofNat 32 (i32Mag v) := by
  rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl, zero_sle_eq_not_msb,
    i32Mag, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  cases v.msb <;> rfl

private theorem i32_sign_bit_eq (v : BitVec 32) :
    (~~~v) >>> 31 = if i32IsNonNeg v then 1#32 else 0#32 := by
  have hv := v.isLt
  cases hm : v.msb
  · simp only [i32IsNonNeg, hm, Bool.not_false, ite_true]
    have hlt : v.toNat < 2 ^ 31 := by rw [BitVec.msb_eq_decide, decide_eq_false_iff_not] at hm; omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_not, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  · simp only [i32IsNonNeg, hm, Bool.not_true, Bool.false_eq_true, ite_false]
    have hge : 2 ^ 31 ≤ v.toNat := by rwa [BitVec.msb_eq_decide, decide_eq_true_eq] at hm
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_not, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega

private theorem i32_eq_zero_iff (v : BitVec 32) : v = 0#32 ↔ i32Mag v = 0 := by
  constructor
  · intro h; subst h; decide
  · intro h
    unfold i32Mag at h
    rw [BitVec.msb_eq_decide] at h
    have hv := v.isLt
    apply BitVec.eq_of_toNat_eq
    by_cases hm : 2 ^ 31 ≤ v.toNat
    · simp only [hm, decide_true, ite_true, BitVec.toNat_neg] at h; omega
    · simp only [hm, decide_false, Bool.false_eq_true, ite_false] at h; exact h

private theorem i16_div10000_magic {m : Nat} (hm : m ≤ 32768) :
    (((BitVec.ofNat 32 m >>> 4 &&& 0xfff#32) * 0x347#32) >>> 19) = BitVec.ofNat 32 (m / 10000) := by
  have h1 : (BitVec.ofNat 32 m >>> 4 &&& 0xfff#32).toNat = m / 16 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32),
      show (0xfff : Nat) % 2 ^ 32 = 2 ^ 12 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 4 = 16 by decide,
      Nat.mod_eq_of_lt (by omega : m / 16 < 2 ^ 12)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, h1, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [show (0x347 : Nat) % 2 ^ 32 = 839 by decide,
    Nat.mod_eq_of_lt (by omega : m / 16 * 839 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : m / 10000 < 2 ^ 32)]
  omega

private theorem div100_magic {r : Nat} (hr : r < 10000) :
    (((BitVec.ofNat 32 r >>> 2 &&& 0x3fff#32) * 0x147b#32) >>> 17) = BitVec.ofNat 32 (r / 100) := by
  have h1 : (BitVec.ofNat 32 r >>> 2 &&& 0x3fff#32).toNat = r / 4 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
      show (0x3fff : Nat) % 2 ^ 32 = 2 ^ 14 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 2 = 4 by decide,
      Nat.mod_eq_of_lt (by omega : r / 4 < 2 ^ 14)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, h1, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [show (0x147b : Nat) % 2 ^ 32 = 5243 by decide,
    Nat.mod_eq_of_lt (by omega : r / 4 * 5243 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r / 100 < 2 ^ 32)]
  omega

private theorem rem100_magic {r : Nat} (hr : r < 10000) :
    BitVec.ofNat 32 r - BitVec.ofNat 32 (r / 100) * 0x64#32 = BitVec.ofNat 32 (r % 100) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r / 100 < 2 ^ 32),
    show (0x64 : Nat) % 2 ^ 32 = 100 by decide,
    Nat.mod_eq_of_lt (by omega : r / 100 * 100 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r % 100 < 2 ^ 32)]
  omega

private theorem div_10000_magic_u32 {n : Nat} (hn : n ≤ 2 ^ 31) :
    (n * 0xd1b71759) / 2 ^ 45 = n / 10000 := by
  have hq : n / 10000 < 214749 := by omega
  have hr : n % 10000 < 10000 := Nat.mod_lt n (by decide)
  have hdecomp : n = 10000 * (n / 10000) + n % 10000 := (Nat.div_add_mod n 10000).symm
  have hconst : 10000 * 0xd1b71759 = 2 ^ 45 + 1168 := by decide
  have hmul : n * 0xd1b71759 =
      (n / 10000) * 2 ^ 45 + (1168 * (n / 10000) + (n % 10000) * 0xd1b71759) := by
    calc
      n * 0xd1b71759 = (10000 * (n / 10000) + n % 10000) * 0xd1b71759 := by rw [← hdecomp]
      _ = (n / 10000) * (10000 * 0xd1b71759) + (n % 10000) * 0xd1b71759 := by
        rw [Nat.add_mul, Nat.mul_comm 10000, Nat.mul_assoc]
      _ = (n / 10000) * (2 ^ 45 + 1168) + (n % 10000) * 0xd1b71759 := by rw [hconst]
      _ = (n / 10000) * 2 ^ 45 + (1168 * (n / 10000) + (n % 10000) * 0xd1b71759) := by
        rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm (n / 10000) 1168]
  have hrem_lt : 1168 * (n / 10000) + (n % 10000) * 0xd1b71759 < 2 ^ 45 := by omega
  rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hrem_lt,
    Nat.zero_add]

private theorem i32_div10000_magic64 {n : Nat} (hn : n ≤ 2 ^ 31) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n) * BitVec.zeroExtend 64 0xd1b71759#32) >>> 45 =
      BitVec.ofNat 64 (n / 10000) := by
  have hz_n : BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  have hz_c : BitVec.zeroExtend 64 0xd1b71759#32 = 0xd1b71759#64 := by decide
  rw [hz_n, hz_c]
  apply BitVec.eq_of_toNat_eq
  have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have hm : (0xd1b71759#64 : BitVec 64).toNat = 0xd1b71759 := rfl
  have hprod_lt : n * 0xd1b71759 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, hm, BitVec.toNat_ofNat,
    hp64, Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt hprod_lt,
    Nat.mod_eq_of_lt (show n / 10000 < 18446744073709551616 by omega),
    Nat.shiftRight_eq_div_pow]
  exact div_10000_magic_u32 hn

private theorem trunc32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx]

private theorem trunc32_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

private theorem zext64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem shl1_ofNat64 {r : Nat} (hr : r < 100) :
    BitVec.ofNat 64 r <<< 1 = BitVec.ofNat 64 (2 * r) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * r < 2 ^ 64),
    Nat.shiftLeft_eq]
  omega

private theorem and_ffff_ofNat64 {r : Nat} (hr : r < 100) :
    BitVec.ofNat 64 r &&& 0xffff#64 = BitVec.ofNat 64 r := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
    show (0xffff : Nat) % 2 ^ 64 = 2 ^ 16 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : r < 2 ^ 16)]

private theorem single_digit_lut_off {d : Nat} (hd : d < 10) :
    BitVec.zeroExtend 64 ((BitVec.ofNat 32 d &&& 0xf#32) <<< 1) = BitVec.ofNat 64 (2 * d) := by
  have h1 : BitVec.ofNat 32 d &&& 0xf#32 = BitVec.ofNat 32 d := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
      show (0xf : Nat) % 2 ^ 32 = 2 ^ 4 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : d < 2 ^ 4)]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : d * 2 ^ 1 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : d * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * d < 2 ^ 64)]
  omega

private theorem sub_N_sub_len {N len : Nat} (hlen : len ≤ N) (hN : N < 2 ^ 64) :
    BitVec.ofNat 64 N - BitVec.ofNat 64 (N - len) = BitVec.ofNat 64 len := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt (by omega : N - len < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
  omega

private theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private def padSignedV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (isNonNeg : Bool)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (digits : List (BitVec 8)) (s : σ) :
    V4CallSpec SepProp where
  cc := ccId_gpr 6 1
  pre := fun args =>
    ⌜args = [.int .w64 fmtPtr, .int .w64 (if isNonNeg then 1#64 else 0#64),
             .int .w64 1#64, .int .w64 0#64,
             .int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 digits.length)] ∧
      fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      digitsPtr.toNat + digits.length ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr .full digits ∗
    vt.recv dataPtr s false
  post := fun _ rets =>
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ptsTo digitsPtr .full digits ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜PadIntegralSignedRel vt.onWrite isNonNeg digits s s' failed ∧
        ∃ r0 : BitVec 64, rets = [.int .w64 r0] ∧
          r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

private theorem padSignedV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ) (isNonNeg : Bool)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digitsPtr : BitVec 64) (digits : List (BitVec 8)) (s : σ)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none)
    {sig : AtomSep.ABI.V2.CallSig}
    (hSig : callConvToCallSig? cc6_1 (Nat.max (160 + vt.writeCharStackNeed) vt.stackNeed) .sysv = some sig) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.resolveTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) 0)
      (V4CallSpec.toCallSpec sig
        (padSignedV4Spec vt isNonNeg fmtPtr dataPtr fdq flags prec digitsPtr digits s)) := by
  have haddr : pl.resolveTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) 0 =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hsym_pad]
  rw [haddr]
  refine fnSpecAt_of_abiCallOk_v4 (cc := cc6_1)
    (stackNeed := Nat.max (160 + vt.writeCharStackNeed) vt.stackNeed) hSig (Nat.le_refl _) ?_ ?_
    (pad_integral_signed_atom_ok onExit pl ctx vt isNonNeg fmtPtr dataPtr fdq flags prec
      digitsPtr .full digits s hcode_pad hcode_wp hven_wp)
  · intro rb
    dsimp only [padSignedV4Spec, padIntegralSignedSpec]
    refine pure_sepConj_elim_left fun ⟨hargs, hfa, hfb, hdb, hf21, hf23⟩ => ?_
    have hargs' : [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2,
        Val.int .w64 rb.x3, Val.int .w64 rb.x4, Val.int .w64 rb.x5] =
        [.int .w64 fmtPtr, .int .w64 (if isNonNeg then 1#64 else 0#64),
         .int .w64 1#64, .int .w64 0#64,
         .int .w64 digitsPtr, .int .w64 (BitVec.ofNat 64 digits.length)] := hargs
    have hx0 : rb.x0 = fmtPtr := by injection hargs' with h1; injection h1
    have hx1 : rb.x1 = (if isNonNeg then 1#64 else 0#64) := by
      injection hargs' with _ h2; injection h2 with h3; injection h3
    have hx4 : rb.x4 = digitsPtr := by
      injection hargs' with _ h2; injection h2 with _ h3; injection h3 with _ h4
      injection h4 with _ h5; injection h5 with h6; injection h6
    have hx5 : rb.x5 = BitVec.ofNat 64 digits.length := by
      injection hargs' with _ h2; injection h2 with _ h3; injection h3 with _ h4
      injection h4 with _ h5; injection h5 with _ h6; injection h6 with h7; injection h7
    exact pure_sepConj_intro_left ⟨hx0, by rw [hx1]; cases isNonNeg <;> decide,
      hx4, hx5, hfa, hfb, hdb, hf21, hf23⟩ (Entails.refl _)
  · intro rb rb'
    dsimp only [padSignedV4Spec, padIntegralSignedSpec]
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine sepExists_elim fun failed => sepExists_elim fun s' => ?_
    refine pure_sepConj_elim_left fun ⟨hrel, hret⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ failed)
    refine Entails.trans ?_ (sepExists_intro _ s')
    exact pure_sepConj_intro_left ⟨hrel, rb'.x0, rfl, hret⟩ (Entails.refl _)

private abbrev signedRetPost {σ : Type}
    (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (recv : BitVec 64 → σ → Bool → SepProp)
    (isNonNeg : Bool) (digits : List (BitVec 8))
    (valRes fmtRes : SepProp) (dataPtr : BitVec 64) (s : σ)
    (fn : V4Fn) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (allocaRes fn.allocas ab ∗
      (valRes ∗ fmtRes ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜PadIntegralSignedRel onWrite isNonNeg digits s s' failed ∧
            ∃ r0 : BitVec 64, rets = [.int .w64 r0] ∧
              r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          recv dataPtr s' failed))

private theorem finish_signed_ret_r0 {N off : Nat} {σ : Type}
    {onWrite : σ → List (BitVec 8) → σ → Bool → Prop}
    {recv : BitVec 64 → σ → Bool → SepProp}
    {isNonNeg : Bool} {digits : List (BitVec 8)}
    {valRes fmtRes : SepProp} {dataPtr : BitVec 64} {s s' : σ} {failed : Bool} {r0 : BitVec 64}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    (hAllocas : fn.allocas = [{ size := N, align := 8 }])
    (hBnd : (ab 0).toNat + N ≤ 2 ^ 64)
    (hSum : off + digits.length = N)
    (hrel : PadIntegralSignedRel onWrite isNonNeg digits s s' failed)
    (htrunc : r0.truncate 32 = if failed then 1#32 else 0#32) :
    (valRes ∗ ptsToUninit (ab 0) off ∗ fmtRes ∗
      ptsTo (ab 0 + BitVec.ofNat 64 off) .full digits ∗ recv dataPtr s' failed) ⊢
      signedRetPost onWrite recv isNonNeg digits valRes fmtRes dataPtr s fn ab [.int .w64 r0] := by
  refine Entails.trans (Q := (ptsToUninit (ab 0) off ∗ ptsTo (ab 0 + BitVec.ofNat 64 off) .full digits) ∗
      (valRes ∗ fmtRes ∗ recv dataPtr s' failed)) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (reclaim_alloca (ab 0) digits hSum (by omega))) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  dsimp only [allocaRes, allocaResAux]
  rw [hAllocas]
  dsimp only [allocaResAux]
  rw [sepConj_emp]
  refine sepConj_mono (pure_sepConj_intro_left hBnd (Entails.refl _)) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ failed)
  refine Entails.trans ?_ (sepExists_intro _ s')
  exact pure_sepConj_intro_left ⟨hrel, r0, rfl, htrunc⟩ (Entails.refl _)

/-! ## 4. `<i64 / isize as core::fmt::Display>::fmt` -/

private theorem displayI64_reloc_offsets :
    ∀ r ∈ rNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmtAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → (r.offset = 0x34 ∨ r.offset = 0x54) := by
  decide +kernel

/-- Atom-level verification of `<i64 / isize as core::fmt::Display>::fmt`. -/
theorem display_i64_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢
      CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt
      rNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmtAtom.id 0x34 = none)
    (hven_pad : pl.veneerAt
      rNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmtAtom.id 0x54 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmtAtom.id)
      ctx
      (displayI64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  let padStack := Nat.max (160 + vt.writeCharStackNeed) vt.stackNeed
  have h16 : 16 ≤ padStack := Nat.le_trans (by omega : 16 ≤ 160 + vt.writeCharStackNeed) (Nat.le_max_left _ _)
  let absV : BitVec 64 := BitVec.ofNat 64 (i64Mag v)
  let digits := formatDecimalNat (i64Mag v)
  have habs_toNat : absV.toNat = i64Mag v := by
    simp only [absV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (i64_mag_lt v)]
  have hlen1 : 1 ≤ digits.length := (Pure.formatDecimalNat_u64_length (i64_mag_lt v)).1
  have hlen20 : digits.length ≤ 20 := (Pure.formatDecimalNat_u64_length (i64_mag_lt v)).2
  let innerV4Spec (bufPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 absV, .int .w64 bufPtr, .int .w64 20#64] ∧ bufPtr.toNat + 20 ≤ 2 ^ 64⌝ ∗
        ptsToUninit bufPtr 20
      post := fun _ rets =>
        ⌜rets = [.int .w64 (BitVec.ofNat 64 (20 - digits.length))]⌝ ∗
        ptsToUninit bufPtr (20 - digits.length) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (20 - digits.length)) .full digits }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = ccId_gpr 3 1 ∧ ∃ bufPtr : BitVec 64, spec = innerV4Spec bufPtr) ∨
        (sym = 1 ∧ ccId = ccId_gpr 6 1 ∧ ∃ digitsPtr : BitVec 64,
          spec = padSignedV4Spec vt (i64IsNonNeg v) fmtPtr dataPtr fdq flags prec digitsPtr digits s)
      callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmtAtom pl :=
    Entails.trans (affine_elim ctx) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hkind => by
      rcases displayI64_reloc_offsets r hr hkind with h34 | h54
      · rw [h34]; exact hven_inner
      · rw [h54]; exact hven_pad)
  have hLower := displayI64_lower_l2 pl ctx envCtx padStack h16 hcode_disp hVen
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, _, bufPtr, rfl⟩ | ⟨h01, _⟩
      · refine ⟨rfl, ?_⟩
        have haddr : pl.resolveTarget (.atom rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtomId 0) 0 =
            pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id := by
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
            show rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtomId =
              rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id from rfl]
        rw [haddr]
        refine fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 16) hSig (Nat.le_refl _) ?_ ?_
          (fmt_inner_atom_ok onExit pl ctx absV bufPtr hcode_inner hlut)
        · intro rb
          dsimp only [innerV4Spec, fmtInnerU64Spec]
          refine pure_sepConj_elim_left fun ⟨hargs, hbnd⟩ => ?_
          have hargs' : [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] =
              [.int .w64 absV, .int .w64 bufPtr, .int .w64 20#64] := hargs
          have hx0 : rb.x0 = absV := by injection hargs' with h1; injection h1
          have hx1 : rb.x1 = bufPtr := by injection hargs' with _ h2; injection h2 with h3; injection h3
          have hx2 : rb.x2 = 20#64 := by
            injection hargs' with _ h2; injection h2 with _ h3; injection h3 with h4; injection h4
          exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hbnd⟩ (Entails.refl _)
        · intro rb rb'
          dsimp only [innerV4Spec, fmtInnerU64Spec]
          rw [habs_toNat]
          refine pure_sepConj_elim_left fun hr0 => ?_
          exact pure_sepConj_intro_left (by change [Val.int .w64 rb'.x0] = _; rw [hr0]) (Entails.refl _)
      · cases h01)
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨h10, _⟩ | ⟨_, _, digitsPtr, rfl⟩
      · cases h10
      · exact ⟨rfl, padSignedV4Spec_fnSpecAt vt (i64IsNonNeg v) fmtPtr dataPtr fdq flags prec
          digitsPtr digits s hsym_pad hcode_pad hcode_wp hven_wp hSig⟩)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧
          valPtr.toNat % 8 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
        ptsToU64 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false
      post := fun _ rets =>
        ptsToU64 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜PadIntegralSignedRel vt.onWrite (i64IsNonNeg v) digits s s' failed ∧
            ∃ r0 : BitVec 64, rets = [.int .w64 r0] ∧
              r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed }
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc2_1)
    (stackNeed := 80 + padStack) (fn := displayI64_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun args ab => ?_)
  · dsimp only [displayI64Spec, v4Spec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hva, hfa, hfb, h21, h23⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨by change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _; rw [hx0, hx1],
       hva, hfa, hfb, h21, h23⟩ (Entails.refl _)
  · dsimp only [displayI64Spec, v4Spec]
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine sepExists_elim fun failed => sepExists_elim fun s' => ?_
    refine pure_sepConj_elim_left fun ⟨hrel, r0, hr0, htrunc⟩ => ?_
    have h0 : rb'.x0 = r0 := by
      have h : [Val.int .w64 rb'.x0] = [Val.int .w64 r0] := hr0
      injection h with h1; injection h1
    subst h0
    refine Entails.trans ?_ (sepExists_intro _ failed)
    refine Entails.trans ?_ (sepExists_intro _ s')
    exact pure_sepConj_intro_left ⟨hrel, htrunc⟩ (Entails.refl _)
  · dsimp only [v4Spec]
    have hAll : allocaRes displayI64_l2.allocas ab =
        (⌜(ab 0).toNat + 20 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 20) := by
      dsimp only [allocaRes, allocaResAux, displayI64_l2]; rw [sepConj_emp]
    rw [hAll]
    refine Entails.trans (Q :=
        ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧ valPtr.toNat % 8 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧
         fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
        ⌜(ab 0).toNat + 20 ≤ 2 ^ 64⌝ ∗
        ptsTo valPtr vdq (leBytes64 v) ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗
        ptsToUninit (ab 0) 20) (by dsimp only [ptsToU64]; sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hargs, hva, hfmt_align, hfmt_bnd, hf21, hf23⟩ => ?_
    refine pure_sepConj_elim_left fun hbuf_bnd => ?_
    subst hargs
    have hValNw : valPtr.toNat + 8 ≤ 2 ^ 64 := by have := valPtr.isLt; omega
    let valMem := memStateSingleImmut vdq valPtr (leBytes64 v)
    have hValWs : valMem.WellSized := memStateSingleImmut_wellSized vdq valPtr (leBytes64 v)
    have hLoadVal : valMem.loadVal .w64 ⟨0, 0, 8⟩ = .int .w64 v := by
      refine loadVal_w64_eq ?_
      simp [valMem, memStateSingleImmut, memStateOfEntries, MemState.readSlice, leBytes64]
    let world0 : WorldState SepProp :=
      { mem := valMem
        user := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 20 }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
      (by
        dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
        change _ ⊢ ((ptsTo valPtr vdq (leBytes64 v) ∗ emp) ∗ _) ∗ emp; sep_perm) ?_
    wp_erased_steps
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
      (oid := 0) (off := 0) rfl hValNw hValWs (by simp) (by change 0 + 8 ≤ 8; decide) ?_
    rw [hLoadVal]
    wp_erased_steps
    -- Call 0: `_fmt_inner(absV, ab 0, 20)`
    refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world0)
      (spec := innerV4Spec (ab 0))
      (F' := ptsTo valPtr vdq (leBytes64 v) ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false)
      (Or.inl ⟨rfl, rfl, ab 0, rfl⟩)
      (by
        dsimp only [innerV4Spec, Shallow.interpWorld, shallowStateOfSep, world0]
        change ((ptsTo valPtr vdq (leBytes64 v) ∗ emp) ∗ _) ∗ emp ⊢ _
        refine Entails.trans (Q := ptsToUninit (ab 0) 20 ∗
          (ptsTo valPtr vdq (leBytes64 v) ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false)) (by sep_perm) ?_
        have hsel : (if (0#64).sle v = true then v else -v) = absV := by
          dsimp only [absV]; exact i64_csneg_eq v
        exact sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by simp only [hsel]; rfl, hbuf_bnd⟩ (Entails.refl _)))
      fun rets0 => ?_
    dsimp only [innerV4Spec]
    refine Entails.trans (Q := ⌜rets0 = [.int .w64 (BitVec.ofNat 64 (20 - digits.length))]⌝ ∗
       (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (20 - digits.length)) .full digits ∗
        vt.recv dataPtr s false ∗
        ptsTo valPtr vdq (leBytes64 v) ∗ ptsToUninit (ab 0) (20 - digits.length)))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hrets0 => ?_
    subst hrets0
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    let dPtr := ab 0 + BitVec.ofNat 64 (20 - digits.length)
    let pSpec := padSignedV4Spec vt (i64IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr digits s
    let world1 : WorldState SepProp :=
      { mem := memStateEmpty
        user := ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ptsTo dPtr .full digits ∗ vt.recv dataPtr s false ∗
          ptsTo valPtr vdq (leBytes64 v) ∗ ptsToUninit (ab 0) (20 - digits.length) }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world1 ∗ emp)
      (by
        dsimp only [Shallow.interpWorld, shallowStateOfSep, world1, dPtr]
        change _ ⊢ (emp ∗ _) ∗ emp; sep_perm) ?_
    wp_erased_steps
    -- Call 1: `pad_integral`
    refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world1)
      (spec := pSpec)
      (F' := ptsTo valPtr vdq (leBytes64 v) ∗ ptsToUninit (ab 0) (20 - digits.length))
      (Or.inr ⟨rfl, rfl, dPtr, rfl⟩)
      (by
        dsimp only [pSpec, padSignedV4Spec, Shallow.interpWorld, shallowStateOfSep, world1]
        change (emp ∗ _) ∗ emp ⊢ _
        refine Entails.trans (Q := (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ptsTo dPtr .full digits ∗ vt.recv dataPtr s false) ∗
            (ptsTo valPtr vdq (leBytes64 v) ∗ ptsToUninit (ab 0) (20 - digits.length))) (by sep_perm) ?_
        have hsign : BitVec.zeroExtend 64 (BitVec.truncate 32 (v >>> 63) ^^^ 1#32) =
            if i64IsNonNeg v then 1#64 else 0#64 := by
          rw [i64_sign_bit_eq v]; cases i64IsNonNeg v <;> rfl
        exact sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by
            simp only [BitVec.zero_or, hsign, sub_N_sub_len hlen20 (by decide : 20 < 2 ^ 64)]
            rfl,
           hfmt_align, hfmt_bnd, alloca_tail_bound hbuf_bnd hlen20 hlen1, hf21, hf23⟩
          (Entails.refl _)))
      fun rets1 => ?_
    dsimp only [pSpec, padSignedV4Spec]
    refine Entails.trans (Q := (∃ₛ failed : Bool, ∃ₛ s' : σ,
        ⌜PadIntegralSignedRel vt.onWrite (i64IsNonNeg v) digits s s' failed ∧
          ∃ r0 : BitVec 64, rets1 = [.int .w64 r0] ∧
            r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed) ∗
      (ptsTo valPtr vdq (leBytes64 v) ∗ ptsToUninit (ab 0) (20 - digits.length) ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       ptsTo dPtr .full digits)) (by sep_perm) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun failed => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun s' => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
    rintro ⟨hrel, r0, rfl, htrunc⟩
    wp_erased_steps
    rw [← hAll]
    refine Entails.trans (Q := ptsToU64 valPtr vdq v ∗ ptsToUninit (ab 0) (20 - digits.length) ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (20 - digits.length)) .full digits ∗
        vt.recv dataPtr s' failed) (by dsimp only [ptsToU64, dPtr]; sep_perm) ?_
    exact finish_signed_ret_r0 (N := 20) (off := 20 - digits.length) (fn := displayI64_l2)
      rfl hbuf_bnd (by omega) hrel htrunc

#derive_fn_specs sym "_RNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmt"
  from display_i64_atom_ok as display_isize_sym_ok

#derive_fn_specs sym "_RNvXsj_NtNtNtCs2kXltWtc1W_4core3fmt3num3impiNtB9_7Display3fmt"
  from display_i64_atom_ok as display_i64_sym_ok

/-! ## 5. `<i16 as core::fmt::Display>::fmt` -/

private theorem i16_sub5_cancel (base : BitVec 64) : (base + 5#64) - 5#64 = base :=
  BitVec.add_sub_cancel base 5#64

private theorem i16_add5_m4 (base : BitVec 64) : (base + 5#64) + 0xfffffffffffffffc#64 = base + 1#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem i16_add5_m2 (base : BitVec 64) : (base + 5#64) + 0xfffffffffffffffe#64 = base + 3#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem i16_sub_mul10000 {m : Nat} (_hm : m ≤ 32768) :
    BitVec.ofNat 32 m - BitVec.ofNat 32 (m / 10000) * 0x2710#32 = BitVec.ofNat 32 (m % 10000) := by
  have h1 : BitVec.ofNat 32 m = BitVec.ofNat 32 (m / 10000) * 0x2710#32 + BitVec.ofNat 32 (m % 10000) := by
    rw [show (0x2710#32 : BitVec 32) = BitVec.ofNat 32 10000 from rfl,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm, Nat.div_add_mod]
  rw [h1, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv32_and_ffff_small {n : Nat} (hn : n < 65536) :
    BitVec.ofNat 32 n &&& 0xffff#32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0xffff#32 : BitVec 32).toNat = 2 ^ 16 - 1 by rfl,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]

private theorem displayI16_blk9_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hab_bnd : (ab 0).toNat + 5 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : ∀ dPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padSignedV4Spec vt (i16IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr
        (formatDecimalNat (i16Mag v)) s))
    (curr : Nat) (hcurr : curr + (formatDecimalNat (i16Mag v)).length = 5) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU16 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗
     ptsTo (ab 0 + BitVec.ofNat 64 curr) .full (formatDecimalNat (i16Mag v))) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayI16_l2 ab
        (signedRetPost vt.onWrite vt.recv (i16IsNonNeg v) (formatDecimalNat (i16Mag v))
          (ptsToU16 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI16_l2 ab)
        (signedRetPost vt.onWrite vt.recv (i16IsNonNeg v) (formatDecimalNat (i16Mag v))
          (ptsToU16 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI16_l2 ab)
        (fun out _ => onExit out) 9
        [.int .w64 fmtPtr, .int .w64 (BitVec.zeroExtend 64 (v.signExtend 32)),
         .int .w64 (BitVec.ofNat 64 curr), .int .w64 (ab 0 + 5#64)] := by
  let digits := formatDecimalNat (i16Mag v)
  have hlen1 : 1 ≤ digits.length := (Pure.formatDecimalNat_u64_length
    (Nat.lt_of_le_of_lt (i16_mag_le v) (by decide))).1
  have hcurr_le : curr ≤ 5 := by omega
  have h5_sub : 5 - curr = digits.length := by dsimp only [digits]; omega
  let dPtr := ab 0 + BitVec.ofNat 64 curr
  let pSpec := padSignedV4Spec vt (i16IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr digits s
  have hdb : dPtr.toNat + digits.length ≤ 2 ^ 64 := by
    have hlen5 : digits.length ≤ 5 := by dsimp only [digits]; omega
    have heq : curr = 5 - digits.length := by dsimp only [digits]; omega
    rw [show dPtr = ab 0 + BitVec.ofNat 64 (5 - digits.length) by rw [← heq]]
    exact alloca_tail_bound hab_bnd hlen5 hlen1
  let world0 : WorldState SepProp :=
    { mem := memStateEmpty
      user := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
        ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗ ptsTo dPtr .full digits }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, dPtr, digits]
      change _ ⊢ (emp ∗ _) ∗ emp; sep_perm) ?_
  wp_erased_steps
  refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world0)
    (spec := pSpec)
    (F' := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
      ptsToU16 valPtr vdq v ∗ ptsToUninit (ab 0) curr)
    (hCallPad dPtr)
    (by
      dsimp only [pSpec, padSignedV4Spec, Shallow.interpWorld, shallowStateOfSep, world0]
      change (emp ∗ _) ∗ emp ⊢ _
      refine Entails.trans (Q := (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ptsTo dPtr .full digits ∗ vt.recv dataPtr s false) ∗
          (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
           ptsToU16 valPtr vdq v ∗ ptsToUninit (ab 0) curr)) (by sep_perm) ?_
      have hsign : BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.zeroExtend 64 (v.signExtend 32)) >>> 15 &&& 1#32) ^^^ 1#32) =
          if i16IsNonNeg v then 1#64 else 0#64 := by
        rw [trunc32_zext64, i16_sign_bit_eq v]
        cases i16IsNonNeg v <;> rfl
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by
          simp only [BitVec.zero_or, hsign, i16_sub5_cancel, bv64_sub_ofNat hcurr_le (by decide), h5_sub]
          rfl,
         hfa, hfb, hdb, hf21, hf23⟩ (Entails.refl _)))
    fun rets1 => ?_
  dsimp only [pSpec, padSignedV4Spec]
  refine Entails.trans (Q := (∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜PadIntegralSignedRel vt.onWrite (i16IsNonNeg v) digits s s' failed ∧
        ∃ r0 : BitVec 64, rets1 = [.int .w64 r0] ∧
          r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed) ∗
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
     ptsToU16 valPtr vdq v ∗ ptsToUninit (ab 0) curr ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     ptsTo dPtr .full digits)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun failed => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun s' => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
  rintro ⟨hrel, r0, rfl, htrunc⟩
  wp_erased_steps
  refine Entails.trans (Q := (ptsToU16 valPtr vdq v ∗ ptsToUninit (ab 0) curr ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 curr) .full digits ∗ vt.recv dataPtr s' failed) ∗
      ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut) (by dsimp only [dPtr]; sep_perm) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  exact finish_signed_ret_r0 (N := 5) (off := curr) (fn := displayI16_l2)
    rfl hab_bnd hcurr hrel htrunc

private theorem displayI16_blk8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 5 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : ∀ dPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padSignedV4Spec vt (i16IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr
        (formatDecimalNat (i16Mag v)) s))
    (curr d : Nat) (suf : List (BitVec 8))
    (h1 : 1 ≤ curr) (h5 : curr + suf.length = 5) (hd : d < 10)
    (hfmt : Pure.digitAscii d :: suf = formatDecimalNat (i16Mag v)) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU16 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗
     ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayI16_l2 ab
        (signedRetPost vt.onWrite vt.recv (i16IsNonNeg v) (formatDecimalNat (i16Mag v))
          (ptsToU16 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI16_l2 ab)
        (signedRetPost vt.onWrite vt.recv (i16IsNonNeg v) (formatDecimalNat (i16Mag v))
          (ptsToU16 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI16_l2 ab)
        (fun out _ => onExit out) 8
        [.int .w64 fmtPtr, .int .w64 (BitVec.zeroExtend 64 (v.signExtend 32)),
         .int .w64 (pl.atomAddr decLutAtom.id), .int .w64 (BitVec.ofNat 64 curr),
         .int .w64 (BitVec.ofNat 64 d), .int .w64 (ab 0 + 5#64)] := by
  let world0 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗
        ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
      sep_perm) ?_
  wp_erased_steps
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
    (oid := 0) (off := 2 * d + 1) rfl hlut_nw (decLutMem_wellSized pl)
    (by
      change (pl.atomAddr decLutAtom.id +
        BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 d) &&& 15#32) <<< 1)) + 1#64 =
        pl.atomAddr decLutAtom.id + BitVec.ofNat 64 (2 * d + 1)
      rw [trunc32_ofNat64 (by omega), single_digit_lut_off hd, BitVec.add_assoc, ← BitVec.ofNat_add])
    (by change 2 * d + 1 + 1 ≤ 200; omega) ?_
  rw [decLutMem_loadVal_w8_odd pl hd]
  wp_erased_steps
  have hsplit := ptsToUninit_split_tail (ab 0) (n := curr) (k := 1) h1 (by omega)
  refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 (curr - 1)) 1 ∗
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU16 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (curr - 1) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf))
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
      refine Entails.trans (Q := ptsToUninit (ab 0) curr ∗
          (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU16 valPtr vdq v ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false ∗ ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf)) (by sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ hsplit) (by sep_perm)) ?_
  refine wpOps_store_uninit_arm64 (w := .w8) (a := ab 0 + BitVec.ofNat 64 (curr - 1)) ?_ ?_
  · change ((ab 0 + 5#64) - 5#64) + (BitVec.ofNat 64 curr - 1#64) = ab 0 + BitVec.ofNat 64 (curr - 1)
    rw [i16_sub5_cancel, bv64_sub_ofNat h1 (by omega)]
  wp_erased_steps
  rw [bv64_sub_ofNat h1 (by omega)]
  have hnext_ptr : ab 0 + BitVec.ofNat 64 (curr - 1) + 1#64 = ab 0 + BitVec.ofNat 64 curr := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.sub_add_cancel h1]
  have hmerge : ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full [Pure.digitAscii d] ∗
      ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full (formatDecimalNat (i16Mag v)) := by
    rw [← hnext_ptr, ← hfmt]
    exact ptsTo_cons_merge _ _ _ (by omega)
  refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full [Pure.digitAscii d] ∗
        ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf) ∗
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU16 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (curr - 1))) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hmerge) ?_
  refine Entails.trans (Q := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
      ptsToU16 valPtr vdq v ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (curr - 1) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full (formatDecimalNat (i16Mag v))) (by sep_perm) ?_
  exact displayI16_blk9_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
    hab_bnd hfa hfb hf21 hf23 hCallPad (curr - 1) (by rw [← hfmt]; simp; omega)

private theorem displayI16_blk7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 5 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : ∀ dPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padSignedV4Spec vt (i16IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr
        (formatDecimalNat (i16Mag v)) s))
    (curr d : Nat) (suf : List (BitVec 8))
    (h1 : 1 ≤ curr) (h5 : curr + suf.length = 5) (hd : d < 10)
    (hfmt : (if d = 0 then [] else [Pure.digitAscii d]) ++ suf = formatDecimalNat (i16Mag v)) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU16 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗
     ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayI16_l2 ab
        (signedRetPost vt.onWrite vt.recv (i16IsNonNeg v) (formatDecimalNat (i16Mag v))
          (ptsToU16 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI16_l2 ab)
        (signedRetPost vt.onWrite vt.recv (i16IsNonNeg v) (formatDecimalNat (i16Mag v))
          (ptsToU16 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI16_l2 ab)
        (fun out _ => onExit out) 7
        [.int .w64 fmtPtr, .int .w64 (BitVec.zeroExtend 64 (v.signExtend 32)),
         .int .w64 (pl.atomAddr decLutAtom.id), .int .w64 (BitVec.ofNat 64 curr),
         .int .w64 (BitVec.ofNat 64 d), .int .w64 (ab 0 + 5#64)] := by
  wp_erased_steps
  rw [trunc32_ofNat64 (by omega), bv32_and_ffff_small (by omega)]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [show (BitVec.ofNat 32 0 == 0#32) = true from rfl, ↓reduceIte]
    simp only [ite_true, List.nil_append] at hfmt
    rw [hfmt]
    exact displayI16_blk9_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
      hab_bnd hfa hfb hf21 hf23 hCallPad curr (by rw [← hfmt]; exact h5)
  · have hf : (BitVec.ofNat 32 d == 0#32) = false := by
      rw [beq_eq_false_iff_ne]
      intro h; apply hd0
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)] at ht; omega
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    simp only [hd0, ite_false, List.singleton_append] at hfmt
    exact displayI16_blk8_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
      hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad curr d suf h1 h5 hd hfmt

private theorem displayI16_reloc_offsets :
    ∀ r ∈ rNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmtAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x108 := by
  decide +kernel

/-- Atom-level verification of `<i16 as core::fmt::Display>::fmt`. -/
theorem display_i16_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmtAtom.id 0x108 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmtAtom.id)
      ctx
      (displayI16Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  let padStack := Nat.max (160 + vt.writeCharStackNeed) vt.stackNeed
  let digits := formatDecimalNat (i16Mag v)
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr decLutAtom.id
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = ccId_gpr 6 1 ∧ ∃ dPtr : BitVec 64,
          spec = padSignedV4Spec vt (i16IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr digits s
      callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmtAtom pl :=
    Entails.trans (affine_elim ctx) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hkind => by
      rw [displayI16_reloc_offsets r hr hkind]; exact hven_pad)
  have hLower := displayI16_lower_l2 pl ctx envCtx padStack hcode_disp hVen rfl
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, _, dPtr, rfl⟩
      exact ⟨rfl, padSignedV4Spec_fnSpecAt vt (i16IsNonNeg v) fmtPtr dataPtr fdq flags prec
        dPtr digits s hsym_pad hcode_pad hcode_wp hven_wp hSig⟩)
  let extSpec : AbiSpec :=
    { stackNeed := (displayI16Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s).stackNeed
      pre := fun rb => RODataAtomLoaded decLutAtom pl ∗
        (displayI16Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s).pre rb
      post := (displayI16Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s).post }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
        RODataAtomLoaded decLutAtom pl ∗
        ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false
      post := fun _ rets =>
        ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜PadIntegralSignedRel vt.onWrite (i16IsNonNeg v) digits s s' failed ∧
            ∃ r0 : BitVec 64, rets = [.int .w64 r0] ∧
              r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed }
  have hCallPad : ∀ dPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padSignedV4Spec vt (i16IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr digits s) :=
    fun dPtr => ⟨rfl, rfl, dPtr, rfl⟩
  have hOk : AbiCallOk onExit
      (pl.atomAddr rNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmtAtom.id) ctx extSpec := by
    refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc2_1)
      (stackNeed := 32 + padStack) (fn := displayI16_l2) (v4Spec := v4Spec)
      (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun args ab => ?_)
    · dsimp only [extSpec, displayI16Spec, v4Spec]
      refine Entails.trans (Q := ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
          (RODataAtomLoaded decLutAtom pl ∗ ptsToU16 valPtr vdq v ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfa, hfb, hf21, hf23⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨by change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _; rw [hx0, hx1],
         hfa, hfb, hf21, hf23⟩ (Entails.refl _)
    · dsimp only [extSpec, displayI16Spec, v4Spec]
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine sepExists_elim fun failed => sepExists_elim fun s' => ?_
      refine pure_sepConj_elim_left fun ⟨hrel, r0, hr0, htrunc⟩ => ?_
      have h0 : rb'.x0 = r0 := by
        have h : [Val.int .w64 rb'.x0] = [Val.int .w64 r0] := hr0
        injection h with h1; injection h1
      subst h0
      refine Entails.trans ?_ (sepExists_intro _ failed)
      refine Entails.trans ?_ (sepExists_intro _ s')
      exact pure_sepConj_intro_left ⟨hrel, htrunc⟩ (Entails.refl _)
    · dsimp only [v4Spec]
      have hAll : allocaRes displayI16_l2.allocas ab =
          (⌜(ab 0).toNat + 5 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 5) := by
        dsimp only [allocaRes, allocaResAux, displayI16_l2]; rw [sepConj_emp]
      rw [hAll]
      refine Entails.trans (Q := ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
          ⌜(ab 0).toNat + 5 ≤ 2 ^ 64⌝ ∗
          RODataAtomLoaded decLutAtom pl ∗
          ptsTo valPtr vdq (leBytes16 v) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 5)
        (by dsimp only [ptsToU16]; sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hargs, hfa, hfb, hf21, hf23⟩ => ?_
      refine pure_sepConj_elim_left fun hab_bnd => ?_
      subst hargs
      refine Entails.trans (Q := ⌜(pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64⌝ ∗
          (ptsTo valPtr vdq (leBytes16 v) ∗
           ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 5))
        (by
          refine Entails.trans (sepConj_mono_left _ lut_extract_shallow) ?_
          sep_perm) ?_
      refine pure_sepConj_elim_left fun hlut_nw => ?_
      wp_erased_steps
      rw [← hAll, show arm64V4Arch.symAddr envCtx 1 = pl.atomAddr decLutAtom.id from rfl]
      let m := i16Mag v
      have hm_le : m ≤ 32768 := i16_mag_le v
      have hsel : (if (0#32).sle (v.signExtend 32) = true then v.signExtend 32
          else -(v.signExtend 32)) = BitVec.ofNat 32 m := i16_csneg_eq v
      simp only [hsel, zext64_ofNat32 (by omega : m < 2 ^ 32), BitVec.zero_or]
      by_cases hm1000 : m < 1000
      · have hlt : (BitVec.ofNat 32 m).ult 1000#32 = true := by
          rw [BitVec.ult, decide_eq_true_iff]
          simp only [BitVec.toNat_ofNat]; omega
        simp only [hlt, ↓reduceIte]
        -- Block 3: `m < 1000`
        wp_erased_steps
        rw [trunc32_ofNat64 (by omega), bv32_and_ffff_small (by omega)]
        by_cases hm10 : m < 10
        · have ht10 : (BitVec.ofNat 32 m).ult 10#32 = true := by
            rw [BitVec.ult, decide_eq_true_iff]
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)]; omega
          simp only [ht10, ↓reduceIte]
          -- Block 6: `m < 10`
          wp_erased_steps
          rw [trunc32_zext64, trunc32_ofNat64 (by omega), zext64_ofNat32 (by omega)]
          have hnil : emp = ptsTo (ab 0 + BitVec.ofNat 64 5) .full [] := (ptsTo_nil _ _).symm
          by_cases hm0 : m = 0
          · have hs0 : v.signExtend 32 = 0#32 := (i16_signExtend_eq_zero_iff v).mpr hm0
            have hbeq : (v.signExtend 32 == 0#32) = true := by rw [hs0]; rfl
            simp only [hbeq, ↓reduceIte]
            refine Entails.trans (Q := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
                ptsToU16 valPtr vdq v ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 5 ∗
                ptsTo (ab 0 + BitVec.ofNat 64 5) .full [])
              (by dsimp only [ptsToU16]; rw [← hnil]; sep_perm) ?_
            exact displayI16_blk8_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
              hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad 5 m [] (by decide) rfl hm10
              (by rw [Pure.formatDecimalNat_lt_10 hm10])
          · have hsne : v.signExtend 32 ≠ 0#32 := fun h => hm0 ((i16_signExtend_eq_zero_iff v).mp h)
            have hbeq : (v.signExtend 32 == 0#32) = false := beq_eq_false_iff_ne.mpr hsne
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            refine Entails.trans (Q := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
                ptsToU16 valPtr vdq v ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 5 ∗
                ptsTo (ab 0 + BitVec.ofNat 64 5) .full [])
              (by dsimp only [ptsToU16]; rw [← hnil]; sep_perm) ?_
            exact displayI16_blk7_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
              hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad 5 m [] (by decide) rfl hm10
              (by simp [hm0]; exact (Pure.formatDecimalNat_lt_10 hm10).symm)
        · have hf10 : (BitVec.ofNat 32 m).ult 10#32 = false := by
            rw [BitVec.ult, decide_eq_false_iff_not]
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)]; omega
          simp only [hf10, Bool.false_eq_true, ↓reduceIte]
          -- Block 4: `10 ≤ m < 1000`
          let world4 : WorldState SepProp :=
            { mem := decLutMem pl
              user := ptsToU16 valPtr vdq v ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 5 }
          refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world4 ∗ emp)
            (by
              dsimp only [Shallow.interpWorld, shallowStateOfSep, world4, ptsToU16]
              change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
              sep_perm) ?_
          wp_erased_steps
          have hmod_lt : m % 100 < 100 := Nat.mod_lt m (by decide)
          rw [trunc32_ofNat64 (by omega), div100_magic (by omega), rem100_magic (by omega),
              zext64_ofNat32 (by omega : m / 100 < 2 ^ 32),
              zext64_ofNat32 (by omega : m % 100 < 2 ^ 32),
              and_ffff_ofNat64 hmod_lt, shl1_ofNat64 hmod_lt]
          refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world4)
            (oid := 0) (off := 2 * (m % 100)) rfl hlut_nw (decLutMem_wellSized pl)
            (by simp) (by change 2 * (m % 100) + 2 ≤ 200; omega) ?_
          rw [decLutMem_loadVal_w16 pl hmod_lt]
          wp_erased_steps
          have hsplit := ptsToUninit_split_tail (ab 0) (n := 5) (k := 2) (by decide) (by decide)
          refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 3) 2 ∗
              (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU16 valPtr vdq v ∗
               ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
               vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 3))
            (by
              dsimp only [Shallow.interpWorld, shallowStateOfSep, world4]
              change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
              refine Entails.trans (Q := ptsToUninit (ab 0) 5 ∗
                  (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU16 valPtr vdq v ∗
                   ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                   vt.recv dataPtr s false)) (by sep_perm) ?_
              exact Entails.trans (sepConj_mono_left _ hsplit) (by sep_perm)) ?_
          refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + BitVec.ofNat 64 3) ?_ ?_
          · exact i16_add5_m2 (ab 0)
          wp_erased_steps
          rw [trunc32_zext64]
          have hsne : v.signExtend 32 ≠ 0#32 := fun h => by
            have := (i16_signExtend_eq_zero_iff v).mp h; omega
          have hne : (v.signExtend 32 != 0#32) = true := bne_iff_ne.mpr hsne
          simp only [hne, ↓reduceIte]
          have henc : Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (m % 100))) =
              Pure.twoDigitsAscii (m % 100) := Val.encodeLE_decodeLE .w16 (by simp [Pure.twoDigitsAscii])
          change (ptsTo (ab 0 + BitVec.ofNat 64 3) .full (Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (m % 100)))) ∗ _) ⊢ _
          rw [henc]
          exact Entails.trans (by sep_perm) (displayI16_blk7_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
            hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad 3 (m / 100) (Pure.twoDigitsAscii (m % 100))
            (by decide) (by simp [Pure.twoDigitsAscii]) (by omega)
            (by
              rw [formatDecimalNat_twoDigits (by omega : 10 ≤ m)]
              by_cases hq0 : m / 100 = 0
              · simp [hq0]
              · simp [hq0, Pure.formatDecimalNat_lt_10 (by omega : m / 100 < 10)]))
      · have hge : (BitVec.ofNat 32 m).ult 1000#32 = false := by
          rw [BitVec.ult, decide_eq_false_iff_not]
          simp only [BitVec.toNat_ofNat]; omega
        simp only [hge, Bool.false_eq_true, ↓reduceIte]
        -- Block 1: `1000 ≤ m ≤ 32768`
        let r := m % 10000
        have hr_lt : r < 10000 := Nat.mod_lt m (by decide)
        have hhi_lt : r / 100 < 100 := by omega
        have hlo_lt : r % 100 < 100 := Nat.mod_lt r (by decide)
        have hsplit1 : ptsToUninit (ab 0) 5 ⊢
            ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 1#64) 2 ∗ ptsToUninit (ab 0 + 3#64) 2 := by
          have hs1 := ptsToUninit_add (addr := ab 0) (m := 1) (n := 4) (by decide)
          have hs2 := ptsToUninit_add (addr := ab 0 + 1#64) (m := 2) (n := 2) (by decide)
          rw [BitVec.add_assoc] at hs2
          rw [show (1 + 4 : Nat) = 5 from rfl, show BitVec.ofNat 64 1 = 1#64 from rfl] at hs1
          rw [show (2 + 2 : Nat) = 4 from rfl, show (1#64 : BitVec 64) + BitVec.ofNat 64 2 = 3#64 from rfl] at hs2
          rw [hs1, hs2]
          exact Entails.refl _
        let world1 : WorldState SepProp :=
          { mem := decLutMem pl
            user := ptsToU16 valPtr vdq v ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1 ∗
              ptsToUninit (ab 0 + 1#64) 2 ∗ ptsToUninit (ab 0 + 3#64) 2 }
        refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world1 ∗ emp)
          (by
            dsimp only [Shallow.interpWorld, shallowStateOfSep, world1, ptsToU16]
            change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
            refine Entails.trans (Q := ptsToUninit (ab 0) 5 ∗
              (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
               ptsTo valPtr vdq (leBytes16 v) ∗
               ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
               vt.recv dataPtr s false)) (by sep_perm) ?_
            exact Entails.trans (sepConj_mono_left _ hsplit1) (by sep_perm)) ?_
        wp_erased_steps
        rw [trunc32_ofNat64 (by omega), i16_div10000_magic hm_le,
            zext64_ofNat32 (by omega : m / 10000 < 2 ^ 32),
            i16_sub_mul10000 hm_le, div100_magic hr_lt, rem100_magic hr_lt,
            zext64_ofNat32 (by omega : r / 100 < 2 ^ 32),
            zext64_ofNat32 (by omega : r % 100 < 2 ^ 32),
            shl1_ofNat64 hhi_lt]
        refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world1)
          (oid := 0) (off := 2 * (r / 100)) rfl hlut_nw (decLutMem_wellSized pl)
          (by simp) (by change 2 * (r / 100) + 2 ≤ 200; omega) ?_
        rw [decLutMem_loadVal_w16 pl hhi_lt]
        wp_erased_steps
        refine Entails.trans (Q := ptsToUninit (ab 0 + 1#64) 2 ∗
            (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU16 valPtr vdq v ∗
             ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
             vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 3#64) 2))
          (by
            dsimp only [Shallow.interpWorld, shallowStateOfSep, world1]
            change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
            sep_perm) ?_
        refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + 1#64) ?_ ?_
        · exact i16_add5_m4 (ab 0)
        wp_erased_steps
        have henc1 : Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (r / 100))) =
            Pure.twoDigitsAscii (r / 100) := Val.encodeLE_decodeLE .w16 (by simp [Pure.twoDigitsAscii])
        change (ptsTo (ab 0 + 1#64) .full (Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (r / 100)))) ∗ _) ⊢ _
        rw [henc1, and_ffff_ofNat64 hlo_lt, shl1_ofNat64 hlo_lt]
        let world1b : WorldState SepProp :=
          { mem := decLutMem pl
            user := ptsTo (ab 0 + 1#64) .full (Pure.twoDigitsAscii (r / 100)) ∗
              ptsToU16 valPtr vdq v ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 3#64) 2 }
        refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world1b ∗ emp)
          (by
            dsimp only [Shallow.interpWorld, shallowStateOfSep, world1b]
            change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
            sep_perm) ?_
        refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world1b)
          (oid := 0) (off := 2 * (r % 100)) rfl hlut_nw (decLutMem_wellSized pl)
          (by simp) (by change 2 * (r % 100) + 2 ≤ 200; omega) ?_
        rw [decLutMem_loadVal_w16 pl hlo_lt]
        wp_erased_steps
        refine Entails.trans (Q := ptsToUninit (ab 0 + 3#64) 2 ∗
            (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU16 valPtr vdq v ∗
             ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
             vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1 ∗
             ptsTo (ab 0 + 1#64) .full (Pure.twoDigitsAscii (r / 100))))
          (by
            dsimp only [Shallow.interpWorld, shallowStateOfSep, world1b]
            change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
            sep_perm) ?_
        refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + 3#64) ?_ ?_
        · exact i16_add5_m2 (ab 0)
        wp_erased_steps
        rw [trunc32_zext64]
        have hsne : v.signExtend 32 ≠ 0#32 := fun h => by
          have := (i16_signExtend_eq_zero_iff v).mp h; omega
        have hne : (v.signExtend 32 != 0#32) = true := bne_iff_ne.mpr hsne
        simp only [hne, ↓reduceIte]
        have henc2 : Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (r % 100))) =
            Pure.twoDigitsAscii (r % 100) := Val.encodeLE_decodeLE .w16 (by simp [Pure.twoDigitsAscii])
        change (ptsTo (ab 0 + 3#64) .full (Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (r % 100)))) ∗ _) ⊢ _
        rw [henc2]
        have hmerge : ptsTo (ab 0 + 1#64) .full (Pure.twoDigitsAscii (r / 100)) ∗
            ptsTo (ab 0 + 3#64) .full (Pure.twoDigitsAscii (r % 100)) ⊢
            ptsTo (ab 0 + 1#64) .full (Pure.twoDigitsAscii (r / 100) ++ Pure.twoDigitsAscii (r % 100)) := by
          have h := ptsTo_append (addr := ab 0 + 1#64) (dq := .full)
            (bs1 := Pure.twoDigitsAscii (r / 100)) (bs2 := Pure.twoDigitsAscii (r % 100))
            (by simp [Pure.twoDigitsAscii])
          simp only [Pure.twoDigitsAscii_length, BitVec.add_assoc] at h
          exact Entails.of_eq h.symm
        refine Entails.trans (Q := (ptsTo (ab 0 + 1#64) .full (Pure.twoDigitsAscii (r / 100)) ∗
              ptsTo (ab 0 + 3#64) .full (Pure.twoDigitsAscii (r % 100))) ∗
            (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU16 valPtr vdq v ∗
             ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
             vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1)) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ hmerge) ?_
        refine Entails.trans (Q := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
            ptsToU16 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 1 ∗
            ptsTo (ab 0 + BitVec.ofNat 64 1) .full
              (Pure.twoDigitsAscii (r / 100) ++ Pure.twoDigitsAscii (r % 100))) (by sep_perm) ?_
        exact displayI16_blk7_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
          hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad 1 (m / 10000)
          (Pure.twoDigitsAscii (r / 100) ++ Pure.twoDigitsAscii (r % 100))
          (by decide) (by simp [Pure.twoDigitsAscii]) (by omega)
          (by
            rw [formatDecimalNat_fourDigits (by omega : 1000 ≤ m), List.append_assoc]
            by_cases hq0 : m / 10000 = 0
            · simp [hq0, r]
            · simp [hq0, r, Pure.formatDecimalNat_lt_10 (by omega : m / 10000 < 10)])
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hOk rb cap hsp hcap)
  have hdup : ctx ⊢ ctx ∗ RODataAtomLoaded decLutAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hlut)
  dsimp only [extSpec]
  exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

#derive_fn_specs sym "_RNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmt"
  from display_i16_atom_ok as display_i16_sym_ok

/-! ## 6. `<i32 as core::fmt::Display>::fmt` -/

private theorem bv64_loop_slot6 (buf : BitVec 64) {pos : Nat} (h4 : 4 ≤ pos) (h10 : pos ≤ 10) :
    (buf + (BitVec.ofNat 64 pos - 10#64)) + 6#64 = buf + BitVec.ofNat 64 (pos - 4) := by
  have h : (BitVec.ofNat 64 pos - 10#64) + 6#64 = BitVec.ofNat 64 (pos - 4) := by
    have h10' : (10#64 : BitVec 64) = 4#64 + 6#64 := rfl
    rw [h10', ← BitVec.sub_sub, BitVec.sub_add_cancel]
    exact bv64_sub_ofNat h4 (by omega)
  rw [BitVec.add_assoc, h]

private theorem bv64_loop_slot8 (buf : BitVec 64) {pos : Nat} (h4 : 4 ≤ pos) (h10 : pos ≤ 10) :
    (buf + (BitVec.ofNat 64 pos - 10#64)) + 8#64 = buf + BitVec.ofNat 64 (pos - 2) := by
  have h : (BitVec.ofNat 64 pos - 10#64) + 8#64 = BitVec.ofNat 64 (pos - 2) := by
    have h10' : (10#64 : BitVec 64) = 2#64 + 8#64 := rfl
    rw [h10', ← BitVec.sub_sub, BitVec.sub_add_cancel]
    exact bv64_sub_ofNat (by omega) (by omega)
  rw [BitVec.add_assoc, h]

private theorem bv64_sub10_sub4 {pos : Nat} (h4 : 4 ≤ pos) (h10 : pos ≤ 10) :
    (BitVec.ofNat 64 pos - 10#64) - 4#64 = BitVec.ofNat 64 (pos - 4) - 10#64 := by
  have h : BitVec.ofNat 64 (pos - 4) = BitVec.ofNat 64 pos - 4#64 :=
    (bv64_sub_ofNat h4 (by omega)).symm
  rw [h, BitVec.sub_sub, BitVec.sub_sub, BitVec.add_comm (10#64) (4#64)]

private theorem mod10000_msub_w32 (n : Nat) :
    BitVec.ofNat 32 n - BitVec.ofNat 32 (n / 10000) * 10000#32 = BitVec.ofNat 32 (n % 10000) := by
  have h1 : BitVec.ofNat 32 n = BitVec.ofNat 32 (n / 10000) * 10000#32 + BitVec.ofNat 32 (n % 10000) := by
    rw [show (10000#32 : BitVec 32) = BitVec.ofNat 32 10000 from rfl,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm, Nat.div_add_mod]
  rw [h1, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem displayI32_blk10_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hab_bnd : (ab 0).toNat + 10 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : ∀ dPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padSignedV4Spec vt (i32IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr
        (formatDecimalNat (i32Mag v)) s))
    (curr : Nat) (hcurr : curr + (formatDecimalNat (i32Mag v)).length = 10) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗
     ptsTo (ab 0 + BitVec.ofNat 64 curr) .full (formatDecimalNat (i32Mag v))) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayI32_l2 ab
        (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
          (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI32_l2 ab)
        (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
          (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI32_l2 ab)
        (fun out _ => onExit out) 10
        [.int .w64 fmtPtr, .int .w64 (v.zeroExtend 64), .int .w64 (BitVec.ofNat 64 curr)] := by
  let digits := formatDecimalNat (i32Mag v)
  have hlen1 : 1 ≤ digits.length := (Pure.formatDecimalNat_u64_length
    (Nat.lt_of_le_of_lt (i32_mag_le v) (by decide))).1
  have hcurr_le : curr ≤ 10 := by omega
  have h10_sub : 10 - curr = digits.length := by dsimp only [digits]; omega
  let dPtr := ab 0 + BitVec.ofNat 64 curr
  let pSpec := padSignedV4Spec vt (i32IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr digits s
  have hdb : dPtr.toNat + digits.length ≤ 2 ^ 64 := by
    have hlen10 : digits.length ≤ 10 := by dsimp only [digits]; omega
    have heq : curr = 10 - digits.length := by dsimp only [digits]; omega
    rw [show dPtr = ab 0 + BitVec.ofNat 64 (10 - digits.length) by rw [← heq]]
    exact alloca_tail_bound hab_bnd hlen10 hlen1
  let world0 : WorldState SepProp :=
    { mem := memStateEmpty
      user := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
        ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗ ptsTo dPtr .full digits }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0, dPtr, digits]
      change _ ⊢ (emp ∗ _) ∗ emp; sep_perm) ?_
  wp_erased_steps
  refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world0)
    (spec := pSpec)
    (F' := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
      ptsToU32 valPtr vdq v ∗ ptsToUninit (ab 0) curr)
    (hCallPad dPtr)
    (by
      dsimp only [pSpec, padSignedV4Spec, Shallow.interpWorld, shallowStateOfSep, world0]
      change (emp ∗ _) ∗ emp ⊢ _
      refine Entails.trans (Q := (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          ptsTo dPtr .full digits ∗ vt.recv dataPtr s false) ∗
          (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
           ptsToU32 valPtr vdq v ∗ ptsToUninit (ab 0) curr)) (by sep_perm) ?_
      have hsign : BitVec.zeroExtend 64 (~~~BitVec.truncate 32 (v.zeroExtend 64) >>> 31) =
          if i32IsNonNeg v then 1#64 else 0#64 := by
        rw [trunc32_zext64, i32_sign_bit_eq v]
        cases i32IsNonNeg v <;> rfl
      exact sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨by
          simp only [BitVec.zero_or, hsign, bv64_sub_ofNat hcurr_le (by decide), h10_sub]
          rfl,
         hfa, hfb, hdb, hf21, hf23⟩ (Entails.refl _)))
    fun rets1 => ?_
  dsimp only [pSpec, padSignedV4Spec]
  refine Entails.trans (Q := (∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜PadIntegralSignedRel vt.onWrite (i32IsNonNeg v) digits s s' failed ∧
        ∃ r0 : BitVec 64, rets1 = [.int .w64 r0] ∧
          r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed) ∗
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
     ptsToU32 valPtr vdq v ∗ ptsToUninit (ab 0) curr ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     ptsTo dPtr .full digits)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun failed => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun s' => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
  rintro ⟨hrel, r0, rfl, htrunc⟩
  wp_erased_steps
  refine Entails.trans (Q := (ptsToU32 valPtr vdq v ∗ ptsToUninit (ab 0) curr ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 curr) .full digits ∗ vt.recv dataPtr s' failed) ∗
      ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut) (by dsimp only [dPtr]; sep_perm) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  exact finish_signed_ret_r0 (N := 10) (off := curr) (fn := displayI32_l2)
    rfl hab_bnd hcurr hrel htrunc

private theorem displayI32_blk9_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 10 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : ∀ dPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padSignedV4Spec vt (i32IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr
        (formatDecimalNat (i32Mag v)) s))
    (curr d : Nat) (suf : List (BitVec 8))
    (h1 : 1 ≤ curr) (h10 : curr + suf.length = 10) (hd : d < 10)
    (hfmt : Pure.digitAscii d :: suf = formatDecimalNat (i32Mag v)) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗
     ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayI32_l2 ab
        (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
          (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI32_l2 ab)
        (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
          (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI32_l2 ab)
        (fun out _ => onExit out) 9
        [.int .w64 fmtPtr, .int .w64 (v.zeroExtend 64), .int .w64 (pl.atomAddr decLutAtom.id),
         .int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofNat 64 curr)] := by
  let world0 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗
        ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
      sep_perm) ?_
  wp_erased_steps
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
    (oid := 0) (off := 2 * d + 1) rfl hlut_nw (decLutMem_wellSized pl)
    (by
      change (pl.atomAddr decLutAtom.id +
        BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 d) &&& 15#32) <<< 1)) + 1#64 =
        pl.atomAddr decLutAtom.id + BitVec.ofNat 64 (2 * d + 1)
      rw [trunc32_ofNat64 (by omega), single_digit_lut_off hd, BitVec.add_assoc, ← BitVec.ofNat_add])
    (by change 2 * d + 1 + 1 ≤ 200; omega) ?_
  rw [decLutMem_loadVal_w8_odd pl hd]
  wp_erased_steps
  have hsplit := ptsToUninit_split_tail (ab 0) (n := curr) (k := 1) h1 (by omega)
  refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 (curr - 1)) 1 ∗
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (curr - 1) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf))
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
      refine Entails.trans (Q := ptsToUninit (ab 0) curr ∗
          (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false ∗ ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf)) (by sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ hsplit) (by sep_perm)) ?_
  refine wpOps_store_uninit_arm64 (w := .w8) (a := ab 0 + BitVec.ofNat 64 (curr - 1)) ?_ ?_
  · change ab 0 + (BitVec.ofNat 64 curr - 1#64) = ab 0 + BitVec.ofNat 64 (curr - 1)
    rw [bv64_sub_ofNat h1 (by omega)]
  wp_erased_steps
  rw [bv64_sub_ofNat h1 (by omega)]
  have hnext_ptr : ab 0 + BitVec.ofNat 64 (curr - 1) + 1#64 = ab 0 + BitVec.ofNat 64 curr := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.sub_add_cancel h1]
  have hmerge : ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full [Pure.digitAscii d] ∗
      ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full (formatDecimalNat (i32Mag v)) := by
    rw [← hnext_ptr, ← hfmt]
    exact ptsTo_cons_merge _ _ _ (by omega)
  refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full [Pure.digitAscii d] ∗
        ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf) ∗
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (curr - 1))) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hmerge) ?_
  refine Entails.trans (Q := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
      ptsToU32 valPtr vdq v ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (curr - 1) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (curr - 1)) .full (formatDecimalNat (i32Mag v))) (by sep_perm) ?_
  exact displayI32_blk10_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
    hab_bnd hfa hfb hf21 hf23 hCallPad (curr - 1) (by rw [← hfmt]; simp; omega)

private theorem displayI32_blk7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 10 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : ∀ dPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padSignedV4Spec vt (i32IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr
        (formatDecimalNat (i32Mag v)) s))
    (d curr : Nat) (suf : List (BitVec 8))
    (hd : d < 10) (h10 : curr + suf.length = 10)
    (hcases :
      (v = 0#32 ∧ d = 0 ∧ curr = 10 ∧ suf = []) ∨
      (v ≠ 0#32 ∧ d = 0 ∧ suf = formatDecimalNat (i32Mag v)) ∨
      (v ≠ 0#32 ∧ 1 ≤ d ∧ 1 ≤ curr ∧ Pure.digitAscii d :: suf = formatDecimalNat (i32Mag v))) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗ ptsToUninit (ab 0) curr ∗
     ptsTo (ab 0 + BitVec.ofNat 64 curr) .full suf) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayI32_l2 ab
        (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
          (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI32_l2 ab)
        (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
          (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI32_l2 ab)
        (fun out _ => onExit out) 7
        [.int .w64 fmtPtr, .int .w64 (v.zeroExtend 64), .int .w64 (pl.atomAddr decLutAtom.id),
         .int .w64 (BitVec.ofNat 64 d), .int .w64 (BitVec.ofNat 64 curr)] := by
  wp_erased_steps
  rw [trunc32_zext64]
  rcases hcases with ⟨hv0, hd0, hcurr10, hsuf⟩ | ⟨hvne, hd0, hfmt⟩ | ⟨hvne, hdpos, h1, hfmt⟩
  · subst hv0; subst hd0; subst hcurr10; subst hsuf
    simp only [beq_self_eq_true, ↓reduceIte]
    exact displayI32_blk9_ok vt valPtr vdq 0#32 fmtPtr dataPtr fdq flags prec s
      hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad 10 0 [] (by decide) rfl (by decide)
      (by
        have hm0 : i32Mag 0#32 = 0 := by decide
        rw [hm0, Pure.formatDecimalNat_lt_10 (by decide : 0 < 10)])
  · simp only [beq_false_of_ne hvne, Bool.false_eq_true, ↓reduceIte]
    -- Block 8: `d = 0` -> Block 10
    wp_erased_steps
    subst hd0
    rw [trunc32_ofNat64 (by decide)]
    simp only [show (BitVec.ofNat 32 0 == 0#32) = true from rfl, ↓reduceIte, hfmt]
    exact displayI32_blk10_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
      hab_bnd hfa hfb hf21 hf23 hCallPad curr (by rw [← hfmt]; exact h10)
  · simp only [beq_false_of_ne hvne, Bool.false_eq_true, ↓reduceIte]
    -- Block 8: `d ≠ 0` -> Block 9
    wp_erased_steps
    rw [trunc32_ofNat64 (by omega)]
    have hf2 : (BitVec.ofNat 32 d == 0#32) = false := by
      rw [beq_eq_false_iff_ne]
      intro h; have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 32)] at ht; omega
    simp only [hf2, Bool.false_eq_true, ↓reduceIte]
    exact displayI32_blk9_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
      hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad curr d suf h1 h10 hd hfmt

private theorem displayI32_blk6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 10 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : ∀ dPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padSignedV4Spec vt (i32IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr
        (formatDecimalNat (i32Mag v)) s))
    (n pos : Nat) (suf : List (BitVec 8))
    (hn_lo : 10 ≤ n) (hn_hi : n < 1000) (hv_ne : v ≠ 0#32)
    (hpos_min : if 100 ≤ n then 3 ≤ pos else 2 ≤ pos)
    (h10 : pos + suf.length = 10)
    (hfmt : formatDecimalNat n ++ suf = formatDecimalNat (i32Mag v)) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗ ptsToUninit (ab 0) pos ∗
     ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayI32_l2 ab
        (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
          (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI32_l2 ab)
        (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
          (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI32_l2 ab)
        (fun out _ => onExit out) 6
        [.int .w64 fmtPtr, .int .w64 (v.zeroExtend 64), .int .w64 (pl.atomAddr decLutAtom.id),
         .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 pos)] := by
  have h2 : 2 ≤ pos := by split at hpos_min <;> omega
  let world0 : WorldState SepProp :=
    { mem := decLutMem pl
      user := ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) pos ∗
        ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf }
  refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
      sep_perm) ?_
  wp_erased_steps
  have hmod_lt : n % 100 < 100 := Nat.mod_lt n (by decide)
  rw [trunc32_ofNat64 (by omega), div100_magic (by omega), rem100_magic (by omega),
      zext64_ofNat32 (by omega : n % 100 < 2 ^ 32),
      and_ffff_ofNat64 hmod_lt, shl1_ofNat64 hmod_lt,
      bv64_sub_ofNat h2 (by omega)]
  refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
    (oid := 0) (off := 2 * (n % 100)) rfl hlut_nw (decLutMem_wellSized pl)
    (by simp) (by change 2 * (n % 100) + 2 ≤ 200; omega) ?_
  rw [decLutMem_loadVal_w16 pl hmod_lt]
  wp_erased_steps
  have hsplit := ptsToUninit_split_tail (ab 0) (n := pos) (k := 2) h2 (by omega)
  refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 2)) 2 ∗
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (pos - 2) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf))
    (by
      dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
      change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
      refine Entails.trans (Q := ptsToUninit (ab 0) pos ∗
          (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false ∗ ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf)) (by sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ hsplit) (by sep_perm)) ?_
  refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + BitVec.ofNat 64 (pos - 2)) ?_ ?_
  · rfl
  wp_erased_steps
  rw [zext64_ofNat32 (by omega)]
  have henc : Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (n % 100))) =
      Pure.twoDigitsAscii (n % 100) := Val.encodeLE_decodeLE .w16 (by simp [Pure.twoDigitsAscii])
  change (ptsTo (ab 0 + BitVec.ofNat 64 (pos - 2)) .full (Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (n % 100)))) ∗ _) ⊢ _
  rw [henc]
  have hmerge : ptsTo (ab 0 + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii (n % 100)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf ⊢
      ptsTo (ab 0 + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii (n % 100) ++ suf) := by
    have h := ptsTo_append (addr := ab 0 + BitVec.ofNat 64 (pos - 2)) (dq := .full)
      (bs1 := Pure.twoDigitsAscii (n % 100)) (bs2 := suf) (by simp [Pure.twoDigitsAscii]; omega)
    rw [Pure.twoDigitsAscii_length, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel h2] at h
    exact Entails.of_eq h.symm
  have hcases :
      (v = 0#32 ∧ n / 100 = 0 ∧ pos - 2 = 10 ∧ Pure.twoDigitsAscii (n % 100) ++ suf = []) ∨
      (v ≠ 0#32 ∧ n / 100 = 0 ∧ Pure.twoDigitsAscii (n % 100) ++ suf = formatDecimalNat (i32Mag v)) ∨
      (v ≠ 0#32 ∧ 1 ≤ n / 100 ∧ 1 ≤ pos - 2 ∧
        Pure.digitAscii (n / 100) :: (Pure.twoDigitsAscii (n % 100) ++ suf) = formatDecimalNat (i32Mag v)) := by
    rw [formatDecimalNat_twoDigits hn_lo] at hfmt
    by_cases h100 : n / 100 = 0
    · right; left; refine ⟨hv_ne, h100, ?_⟩
      simpa [h100] using hfmt
    · right; right
      have hge100 : 100 ≤ n := by omega
      simp only [hge100, ite_true] at hpos_min
      refine ⟨hv_ne, by omega, by omega, ?_⟩
      simp only [h100, ite_false, Pure.formatDecimalNat_lt_10 (by omega : n / 100 < 10),
        List.singleton_append] at hfmt
      exact hfmt
  refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii (n % 100)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf) ∗
      (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
       ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
       vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (pos - 2))) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hmerge) ?_
  refine Entails.trans (Q := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
      ptsToU32 valPtr vdq v ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (pos - 2) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii (n % 100) ++ suf)) (by sep_perm) ?_
  exact displayI32_blk7_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
    hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad (n / 100) (pos - 2)
    (Pure.twoDigitsAscii (n % 100) ++ suf) (by omega)
    (by simp [Pure.twoDigitsAscii]; omega) hcases

private theorem displayI32_blk3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 10 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : ∀ dPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padSignedV4Spec vt (i32IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr
        (formatDecimalNat (i32Mag v)) s))
    (n pos : Nat) (suf : List (BitVec 8))
    (hn_hi : n < 1000) (hv_ne : v ≠ 0#32)
    (hpos_min : (if n = 0 then 0 else (formatDecimalNat n).length) ≤ pos)
    (h10 : pos + suf.length = 10)
    (hfmt : (if n = 0 then [] else formatDecimalNat n) ++ suf = formatDecimalNat (i32Mag v)) :
    (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
     ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
     vt.recv dataPtr s false ∗ ptsToUninit (ab 0) pos ∗
     ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayI32_l2 ab
        (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
          (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI32_l2 ab)
        (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
          (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
          dataPtr s displayI32_l2 ab)
        (fun out _ => onExit out) 3
        [.int .w64 fmtPtr, .int .w64 (v.zeroExtend 64), .int .w64 (pl.atomAddr decLutAtom.id),
         .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 pos - 10#64)] := by
  wp_erased_steps
  rw [BitVec.sub_add_cancel, trunc32_ofNat64 (by omega)]
  by_cases hn9 : 10 ≤ n
  · have hgt : (9#32 : BitVec 32).ult (BitVec.ofNat 32 n) = true := by
      rw [BitVec.ult, decide_eq_true_iff]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; omega
    simp only [hgt, ↓reduceIte]
    have hlen_le : (formatDecimalNat n).length ≤ pos := by simpa [show n ≠ 0 by omega] using hpos_min
    have hpos_m : if 100 ≤ n then 3 ≤ pos else 2 ≤ pos := by
      rw [formatDecimalNat_twoDigits hn9] at hlen_le
      by_cases h100 : 100 ≤ n
      · simp only [h100, ite_true]
        have hq0 : n / 100 ≠ 0 := by omega
        have hq1 : 1 ≤ (formatDecimalNat (n / 100)).length :=
          (Pure.formatDecimalNat_u64_length (by omega)).1
        simp only [hq0, ite_false, List.length_append, Pure.twoDigitsAscii_length] at hlen_le
        omega
      · simp only [h100, ite_false]
        simp only [List.length_append, Pure.twoDigitsAscii_length] at hlen_le
        omega
    exact displayI32_blk6_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
      hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad n pos suf hn9 hn_hi hv_ne hpos_m
      h10 (by simpa [show n ≠ 0 by omega] using hfmt)
  · have hle : (9#32 : BitVec 32).ult (BitVec.ofNat 32 n) = false := by
      rw [BitVec.ult, decide_eq_false_iff_not]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; omega
    simp only [hle, Bool.false_eq_true, ↓reduceIte]
    -- Block 4 -> Block 7
    wp_erased_steps
    have hcases :
        (v = 0#32 ∧ n = 0 ∧ pos = 10 ∧ suf = []) ∨
        (v ≠ 0#32 ∧ n = 0 ∧ suf = formatDecimalNat (i32Mag v)) ∨
        (v ≠ 0#32 ∧ 1 ≤ n ∧ 1 ≤ pos ∧ Pure.digitAscii n :: suf = formatDecimalNat (i32Mag v)) := by
      by_cases hn0 : n = 0
      · right; left; exact ⟨hv_ne, hn0, by simpa [hn0] using hfmt⟩
      · right; right
        have hpos1 : 1 ≤ pos := by
          have hle1 : (formatDecimalNat n).length ≤ pos := by simpa [hn0] using hpos_min
          rw [Pure.formatDecimalNat_lt_10 (by omega : n < 10)] at hle1
          simp at hle1; omega
        refine ⟨hv_ne, by omega, hpos1, ?_⟩
        simpa [hn0, Pure.formatDecimalNat_lt_10 (by omega : n < 10)] using hfmt
    exact displayI32_blk7_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
      hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad n pos suf (by omega) h10 hcases

private theorem displayI32_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hlut_nw : (pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 10 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32)
    (hCallPad : ∀ dPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padSignedV4Spec vt (i32IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr
        (formatDecimalNat (i32Mag v)) s))
    (hv_ne : v ≠ 0#32) :
    ∀ (n : Nat),
      1000 ≤ n → n ≤ 2 ^ 31 →
      ∀ (pos : Nat) (suf : List (BitVec 8)),
        (formatDecimalNat n).length ≤ pos →
        pos + suf.length = 10 →
        formatDecimalNat n ++ suf = formatDecimalNat (i32Mag v) →
        (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false ∗ ptsToUninit (ab 0) pos ∗
         ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } displayI32_l2 ab
            (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
              (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
              dataPtr s displayI32_l2 ab)
            (signedRetPost vt.onWrite vt.recv (i32IsNonNeg v) (formatDecimalNat (i32Mag v))
              (ptsToU32 valPtr vdq v) (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec))
              dataPtr s displayI32_l2 ab)
            (fun out _ => onExit out) 2
            [.int .w64 fmtPtr, .int .w64 (v.zeroExtend 64), .int .w64 (pl.atomAddr decLutAtom.id),
             .int .w64 (BitVec.ofNat 64 n), .int .w64 (BitVec.ofNat 64 pos - 10#64),
             .int .w64 0xd1b71759#64, .int .w64 0x2710#64, .int .w64 0x147b#64,
             .int .w64 0x64#64, .int .w64 (ab 0), .int .w64 0x98967f#64] := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn_lo hn_hi pos suf hpos_min h10 hfmt
    have h4_decomp : (if n / 10000 = 0 then 0 else (formatDecimalNat (n / 10000)).length) + 4 ≤ pos := by
      have h := hpos_min
      rw [formatDecimalNat_fourDigits hn_lo] at h
      simp only [List.length_append, Pure.twoDigitsAscii_length] at h
      by_cases hq : n / 10000 = 0 <;> simp [hq] at h ⊢ <;> omega
    have h4 : 4 ≤ pos := by omega
    let r := n % 10000
    have hr_lt : r < 10000 := Nat.mod_lt n (by decide)
    have hhi_lt : r / 100 < 100 := by omega
    have hlo_lt : r % 100 < 100 := Nat.mod_lt r (by decide)
    have hsplit : ptsToUninit (ab 0) pos ⊢
        ptsToUninit (ab 0) (pos - 4) ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 4)) 2 ∗
        ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 2)) 2 := by
      have hs1 := ptsToUninit_add (addr := ab 0) (m := pos - 4) (n := 4) (by omega)
      have hs2 := ptsToUninit_add (addr := ab 0 + BitVec.ofNat 64 (pos - 4)) (m := 2) (n := 2) (by decide)
      rw [Nat.sub_add_cancel h4] at hs1
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show pos - 4 + 2 = pos - 2 by omega,
        show (2 + 2 : Nat) = 4 from rfl] at hs2
      rw [hs1, hs2]; exact Entails.refl _
    let world0 : WorldState SepProp :=
      { mem := decLutMem pl
        user := ptsToU32 valPtr vdq v ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (pos - 4) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 4)) 2 ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 2)) 2 ∗
          ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
      (by
        dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
        change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
        refine Entails.trans (Q := ptsToUninit (ab 0) pos ∗
          (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false ∗ ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf)) (by sep_perm) ?_
        exact Entails.trans (sepConj_mono_left _ hsplit) (by sep_perm)) ?_
    wp_erased_steps
    have hq10000 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) *
        BitVec.zeroExtend 64 (BitVec.truncate 32 0xd1b71759#64)) >>> 45 =
        BitVec.ofNat 64 (n / 10000) := by
      rw [trunc32_ofNat64 (by omega)]
      exact i32_div10000_magic64 hn_hi
    have hrem4 : BitVec.truncate 32 (BitVec.ofNat 64 n) -
        BitVec.truncate 32 (BitVec.ofNat 64 (n / 10000)) * BitVec.truncate 32 0x2710#64 =
        BitVec.ofNat 32 r := by
      rw [trunc32_ofNat64 (by omega), trunc32_ofNat64 (by omega)]
      exact mod10000_msub_w32 n
    have hhi32 : (((BitVec.ofNat 32 r >>> 2) &&& 0x3fff#32) * BitVec.truncate 32 0x147b#64) >>> 17 =
        BitVec.ofNat 32 (r / 100) := div100_magic hr_lt
    have hlo32 : BitVec.ofNat 32 r - BitVec.ofNat 32 (r / 100) * BitVec.truncate 32 0x64#64 =
        BitVec.ofNat 32 (r % 100) := rem100_magic hr_lt
    rw [hq10000, hrem4, hhi32, hlo32,
        zext64_ofNat32 (by omega : r / 100 < 2 ^ 32),
        zext64_ofNat32 (by omega : r % 100 < 2 ^ 32),
        shl1_ofNat64 hhi_lt, bv64_sub10_sub4 h4 (by omega)]
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
      (oid := 0) (off := 2 * (r / 100)) rfl hlut_nw (decLutMem_wellSized pl)
      (by simp) (by change 2 * (r / 100) + 2 ≤ 200; omega) ?_
    rw [decLutMem_loadVal_w16 pl hhi_lt]
    wp_erased_steps
    refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 4)) 2 ∗
        (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (pos - 4) ∗
         ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 2)) 2 ∗
         ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf))
      (by
        dsimp only [Shallow.interpWorld, shallowStateOfSep, world0]
        change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
        sep_perm) ?_
    refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + BitVec.ofNat 64 (pos - 4)) ?_ ?_
    · exact bv64_loop_slot6 (ab 0) h4 (by omega)
    wp_erased_steps
    have henc1 : Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (r / 100))) =
        Pure.twoDigitsAscii (r / 100) := Val.encodeLE_decodeLE .w16 (by simp [Pure.twoDigitsAscii])
    change (ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full (Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (r / 100)))) ∗ _) ⊢ _
    rw [henc1, and_ffff_ofNat64 hlo_lt, shl1_ofNat64 hlo_lt]
    let world1 : WorldState SepProp :=
      { mem := decLutMem pl
        user := ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full (Pure.twoDigitsAscii (r / 100)) ∗
          ptsToU32 valPtr vdq v ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (pos - 4) ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 2)) 2 ∗
          ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world1 ∗ emp)
      (by
        dsimp only [Shallow.interpWorld, shallowStateOfSep, world1]
        change _ ⊢ ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp
        sep_perm) ?_
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world1)
      (oid := 0) (off := 2 * (r % 100)) rfl hlut_nw (decLutMem_wellSized pl)
      (by simp) (by change 2 * (r % 100) + 2 ≤ 200; omega) ?_
    rw [decLutMem_loadVal_w16 pl hlo_lt]
    wp_erased_steps
    refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 (pos - 2)) 2 ∗
        (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (pos - 4) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full (Pure.twoDigitsAscii (r / 100)) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf))
      (by
        dsimp only [Shallow.interpWorld, shallowStateOfSep, world1]
        change ((ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ emp) ∗ _) ∗ emp ⊢ _
        sep_perm) ?_
    refine wpOps_store_uninit_arm64 (w := .w16) (a := ab 0 + BitVec.ofNat 64 (pos - 2)) ?_ ?_
    · exact bv64_loop_slot8 (ab 0) h4 (by omega)
    wp_erased_steps
    have henc2 : Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (r % 100))) =
        Pure.twoDigitsAscii (r % 100) := Val.encodeLE_decodeLE .w16 (by simp [Pure.twoDigitsAscii])
    change (ptsTo (ab 0 + BitVec.ofNat 64 (pos - 2)) .full (Val.encodeLE .w16 (Val.decodeLE .w16 (Pure.twoDigitsAscii (r % 100)))) ∗ _) ⊢ _
    rw [henc2, show BitVec.truncate 32 (0x98967f#64 : BitVec 64) = 0x98967f#32 from rfl,
        trunc32_ofNat64 (by omega)]
    let suf' := Pure.twoDigitsAscii (r / 100) ++ Pure.twoDigitsAscii (r % 100) ++ suf
    have hmerge : ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full (Pure.twoDigitsAscii (r / 100)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii (r % 100)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf ⊢
        ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full suf' := by
      have hm1 := ptsTo_append (addr := ab 0 + BitVec.ofNat 64 (pos - 4)) (dq := .full)
        (bs1 := Pure.twoDigitsAscii (r / 100)) (bs2 := Pure.twoDigitsAscii (r % 100))
        (by simp [Pure.twoDigitsAscii])
      rw [Pure.twoDigitsAscii_length, BitVec.add_assoc, ← BitVec.ofNat_add,
        show pos - 4 + 2 = pos - 2 by omega] at hm1
      have hm2 := ptsTo_append (addr := ab 0 + BitVec.ofNat 64 (pos - 4)) (dq := .full)
        (bs1 := Pure.twoDigitsAscii (r / 100) ++ Pure.twoDigitsAscii (r % 100)) (bs2 := suf)
        (by simp [Pure.twoDigitsAscii]; omega)
      simp only [List.length_append, Pure.twoDigitsAscii_length] at hm2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show pos - 4 + (2 + 2) = pos by omega] at hm2
      refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full (Pure.twoDigitsAscii (r / 100)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii (r % 100))) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf) (by sep_perm) ?_
      rw [← hm1, ← hm2]; exact Entails.refl _
    have hsuf'_len : (pos - 4) + suf'.length = 10 := by
      simp [suf', Pure.twoDigitsAscii]; omega
    have hfmt' : (if n / 10000 = 0 then [] else formatDecimalNat (n / 10000)) ++ suf' =
        formatDecimalNat (i32Mag v) := by
      rw [formatDecimalNat_fourDigits hn_lo] at hfmt
      simpa [suf', r, List.append_assoc] using hfmt
    refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full (Pure.twoDigitsAscii (r / 100)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (pos - 2)) .full (Pure.twoDigitsAscii (r % 100)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 pos) .full suf) ∗
        (ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗ ptsToU32 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (pos - 4))) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hmerge) ?_
    refine Entails.trans (Q := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
        ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false ∗ ptsToUninit (ab 0) (pos - 4) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (pos - 4)) .full suf') (by sep_perm) ?_
    by_cases hgt : 9999999 < n
    · have ht : (0x98967f#32 : BitVec 32).ult (BitVec.ofNat 32 n) = true := by
        rw [BitVec.ult, decide_eq_true_iff]
        rw [show (0x98967f#32 : BitVec 32).toNat = 9999999 by rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
        exact hgt
      simp only [ht, ↓reduceIte]
      have hq_min : (formatDecimalNat (n / 10000)).length ≤ pos - 4 := by
        have hq0 : n / 10000 ≠ 0 := by omega
        simp only [hq0, ite_false] at h4_decomp; omega
      exact ih (n / 10000) (by omega) (by omega) (by omega) (pos - 4) suf'
        hq_min hsuf'_len (by simpa [show n / 10000 ≠ 0 by omega] using hfmt')
    · have hf : (0x98967f#32 : BitVec 32).ult (BitVec.ofNat 32 n) = false := by
        rw [BitVec.ult, decide_eq_false_iff_not]
        rw [show (0x98967f#32 : BitVec 32).toNat = 9999999 by rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
        exact hgt
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact displayI32_blk3_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
        hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad (n / 10000) (pos - 4) suf'
        (by omega) hv_ne (by omega) hsuf'_len hfmt'

private theorem displayI32_reloc_offsets :
    ∀ r ∈ rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x124 := by
  decide +kernel

/-- Atom-level verification of `<i32 as core::fmt::Display>::fmt`. -/
theorem display_i32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteStrCharVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id 0x124 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id)
      ctx
      (displayI32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  let padStack := Nat.max (160 + vt.writeCharStackNeed) vt.stackNeed
  let digits := formatDecimalNat (i32Mag v)
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => pl.atomAddr decLutAtom.id
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = ccId_gpr 6 1 ∧ ∃ dPtr : BitVec 64,
          spec = padSignedV4Spec vt (i32IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr digits s
      callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom pl :=
    Entails.trans (affine_elim ctx) (AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hkind => by
      rw [displayI32_reloc_offsets r hr hkind]; exact hven_pad)
  have hLower := displayI32_lower_l2 pl ctx envCtx padStack hcode_disp hVen rfl
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, _, dPtr, rfl⟩
      exact ⟨rfl, padSignedV4Spec_fnSpecAt vt (i32IsNonNeg v) fmtPtr dataPtr fdq flags prec
        dPtr digits s hsym_pad hcode_pad hcode_wp hven_wp hSig⟩)
  let extSpec : AbiSpec :=
    { stackNeed := (displayI32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s).stackNeed
      pre := fun rb => RODataAtomLoaded decLutAtom pl ∗
        (displayI32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s).pre rb
      post := (displayI32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s).post }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
        RODataAtomLoaded decLutAtom pl ∗
        ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false
      post := fun _ rets =>
        ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜PadIntegralSignedRel vt.onWrite (i32IsNonNeg v) digits s s' failed ∧
            ∃ r0 : BitVec 64, rets = [.int .w64 r0] ∧
              r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed }
  have hCallPad : ∀ dPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padSignedV4Spec vt (i32IsNonNeg v) fmtPtr dataPtr fdq flags prec dPtr digits s) :=
    fun dPtr => ⟨rfl, rfl, dPtr, rfl⟩
  have hOk : AbiCallOk onExit
      (pl.atomAddr rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id) ctx extSpec := by
    refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc2_1)
      (stackNeed := 32 + padStack) (fn := displayI32_l2) (v4Spec := v4Spec)
      (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hLower (fun args ab => ?_)
    · dsimp only [extSpec, displayI32Spec, v4Spec]
      refine Entails.trans (Q := ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
          (RODataAtomLoaded decLutAtom pl ∗ ptsToU32 valPtr vdq v ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hfa, hfb, hf21, hf23⟩ => ?_
      exact pure_sepConj_intro_left
        ⟨by change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _; rw [hx0, hx1],
         hfa, hfb, hf21, hf23⟩ (Entails.refl _)
    · dsimp only [extSpec, displayI32Spec, v4Spec]
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine sepExists_elim fun failed => sepExists_elim fun s' => ?_
      refine pure_sepConj_elim_left fun ⟨hrel, r0, hr0, htrunc⟩ => ?_
      have h0 : rb'.x0 = r0 := by
        have h : [Val.int .w64 rb'.x0] = [Val.int .w64 r0] := hr0
        injection h with h1; injection h1
      subst h0
      refine Entails.trans ?_ (sepExists_intro _ failed)
      refine Entails.trans ?_ (sepExists_intro _ s')
      exact pure_sepConj_intro_left ⟨hrel, htrunc⟩ (Entails.refl _)
    · dsimp only [v4Spec]
      have hAll : allocaRes displayI32_l2.allocas ab =
          (⌜(ab 0).toNat + 10 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 10) := by
        dsimp only [allocaRes, allocaResAux, displayI32_l2]; rw [sepConj_emp]
      rw [hAll]
      refine Entails.trans (Q := ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
          ⌜(ab 0).toNat + 10 ≤ 2 ^ 64⌝ ∗
          RODataAtomLoaded decLutAtom pl ∗
          ptsTo valPtr vdq (leBytes32 v) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 10)
        (by dsimp only [ptsToU32]; sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hargs, hfa, hfb, hf21, hf23⟩ => ?_
      refine pure_sepConj_elim_left fun hab_bnd => ?_
      subst hargs
      refine Entails.trans (Q := ⌜(pl.atomAddr decLutAtom.id).toNat + 200 ≤ 2 ^ 64⌝ ∗
          (ptsTo valPtr vdq (leBytes32 v) ∗
           ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
           ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
           vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 10))
        (by
          refine Entails.trans (sepConj_mono_left _ lut_extract_shallow) ?_
          sep_perm) ?_
      refine pure_sepConj_elim_left fun hlut_nw => ?_
      wp_erased_steps
      rw [← hAll, show arm64V4Arch.symAddr envCtx 1 = pl.atomAddr decLutAtom.id from rfl]
      let m := i32Mag v
      have hm_le : m ≤ 2 ^ 31 := i32_mag_le v
      have hsel : (if (0#32).sle v = true then v else -v) = BitVec.ofNat 32 m := i32_csneg_eq v
      simp only [hsel, zext64_ofNat32 (by omega : m < 2 ^ 32), BitVec.zero_or]
      have hnil : emp = ptsTo (ab 0 + BitVec.ofNat 64 10) .full [] := (ptsTo_nil _ _).symm
      by_cases hm1000 : m < 1000
      · have hlt : (BitVec.ofNat 32 m).ult 1000#32 = true := by
          rw [BitVec.ult, decide_eq_true_iff]
          simp only [BitVec.toNat_ofNat]; omega
        simp only [hlt, ↓reduceIte]
        -- Block 5: `m < 1000`
        wp_erased_steps
        rw [trunc32_ofNat64 (by omega)]
        by_cases hm9 : m ≤ 9
        · have hle9 : (BitVec.ofNat 32 m).ule 9#32 = true := by
            rw [BitVec.ule, decide_eq_true_iff]
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)]; omega
          simp only [hle9, ↓reduceIte]
          have hcases :
              (v = 0#32 ∧ m = 0 ∧ 10 = 10 ∧ ([] : List (BitVec 8)) = []) ∨
              (v ≠ 0#32 ∧ m = 0 ∧ ([] : List (BitVec 8)) = formatDecimalNat m) ∨
              (v ≠ 0#32 ∧ 1 ≤ m ∧ 1 ≤ 10 ∧ Pure.digitAscii m :: [] = formatDecimalNat m) := by
            by_cases hv0 : v = 0#32
            · left; refine ⟨hv0, (i32_eq_zero_iff v).mp hv0, rfl, rfl⟩
            · right; right
              have hm_nz : m ≠ 0 := fun h => hv0 ((i32_eq_zero_iff v).mpr h)
              exact ⟨hv0, by omega, by decide, (Pure.formatDecimalNat_lt_10 (by omega)).symm⟩
          refine Entails.trans (Q := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
              ptsToU32 valPtr vdq v ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 10 ∗
              ptsTo (ab 0 + BitVec.ofNat 64 10) .full [])
            (by dsimp only [ptsToU32]; rw [← hnil]; sep_perm) ?_
          exact displayI32_blk7_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
            hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad m 10 [] (by omega) rfl hcases
        · have hle9 : (BitVec.ofNat 32 m).ule 9#32 = false := by
            rw [BitVec.ule, decide_eq_false_iff_not]
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)]; omega
          simp only [hle9, Bool.false_eq_true, ↓reduceIte]
          have hv_ne : v ≠ 0#32 := fun h => by have := (i32_eq_zero_iff v).mp h; omega
          refine Entails.trans (Q := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
              ptsToU32 valPtr vdq v ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 10 ∗
              ptsTo (ab 0 + BitVec.ofNat 64 10) .full [])
            (by dsimp only [ptsToU32]; rw [← hnil]; sep_perm) ?_
          exact displayI32_blk6_ok vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
            hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad m 10 [] (by omega) hm1000 hv_ne
            (by split <;> omega) rfl (List.append_nil _)
      · have hge : (BitVec.ofNat 32 m).ult 1000#32 = false := by
          rw [BitVec.ult, decide_eq_false_iff_not]
          simp only [BitVec.toNat_ofNat]; omega
        simp only [hge, Bool.false_eq_true, ↓reduceIte]
        have hv_ne : v ≠ 0#32 := fun h => by have := (i32_eq_zero_iff v).mp h; omega
        -- Block 1 -> Block 2
        wp_erased_steps
        rw [show BitVec.zeroExtend 64 (bvInsertBits 16 16 0x1759#32 0xd1b7#32) = 0xd1b71759#64 from rfl,
            show BitVec.zeroExtend 64 (bvInsertBits 16 16 0x967f#32 0x98#32) = 0x98967f#64 from rfl]
        have hlen10 : (formatDecimalNat m).length ≤ 10 := by
          have hle : ∀ (k x : Nat), x < 10 ^ k → 1 ≤ k → (formatDecimalNat x).length ≤ k := by
            intro k
            induction k with
            | zero => intro _ _ h; omega
            | succ k ih =>
              intro x hx _
              by_cases h10 : x < 10
              · rw [Pure.formatDecimalNat_lt_10 h10]; simp
              · rw [Pure.formatDecimalNat_ge_10 (by omega)]; simp
                have := ih (x / 10) (by rw [Nat.pow_succ] at hx; omega)
                  (by cases k with | zero => omega | succ _ => omega)
                omega
          exact hle 10 m (by omega) (by decide)
        have hloop := displayI32_loop_ok (onExit := onExit) (pl := pl) (envCtx := envCtx) (ab := ab)
          vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
          hlut_nw hab_bnd hfa hfb hf21 hf23 hCallPad hv_ne
          m (by omega) hm_le 10 [] hlen10 rfl (List.append_nil _)
        rw [show BitVec.ofNat 64 10 - 10#64 = 0#64 by decide] at hloop
        refine Entails.trans (Q := ptsTo (pl.atomAddr decLutAtom.id) .discarded Pure.decDigitsLut ∗
            ptsToU32 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 10 ∗
            ptsTo (ab 0 + BitVec.ofNat 64 10) .full [])
          (by dsimp only [ptsToU32]; rw [← hnil]; sep_perm) hloop
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hOk rb cap hsp hcap)
  have hdup : ctx ⊢ ctx ∗ RODataAtomLoaded decLutAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ hlut)
  dsimp only [extSpec]
  exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

#derive_fn_specs sym "_RNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmt"
  from display_i32_atom_ok as display_i32_sym_ok

end VerifiedLibraries.RustStd
