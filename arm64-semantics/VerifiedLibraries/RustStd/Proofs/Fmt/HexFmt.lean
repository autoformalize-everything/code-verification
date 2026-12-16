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

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.HexFmtV4

/-!
# Hexadecimal `core::fmt::{UpperHex, LowerHex}` Formatters (`VerifiedLibraries.RustStd.Proofs.Fmt.HexFmt`)

ProofLib V4 machine-code verification of three unsigned hexadecimal formatters on the unpadded
non-alternate fast path (`SIGN_PLUS = 0`, `ALTERNATE = 0`, `width = 0#16`), delegating to
`pad_integral_unpadded_sym_ok`:

1. `<u64 / usize as UpperHex>::fmt` (`rNvXs8_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8UpperHex3fmtAtom`,
   exporting both `_RNvXs8_...j...` and ICF alias `_RNvXsE_...y...`)
2. `<u32 as UpperHex>::fmt` (`rNvXsw_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_8UpperHex3fmtAtom`)
3. `<u16 as LowerHex>::fmt` (`rNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmtAtom`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

public section

/-! ## 1. Pure Hexadecimal Formatting Model -/

/-- Uppercase ASCII hexadecimal digit lookup table (`"0123456789ABCDEF"`). -/
@[expose] def upperHexLut : List (BitVec 8) :=
  [0x30#8, 0x31#8, 0x32#8, 0x33#8, 0x34#8, 0x35#8, 0x36#8, 0x37#8,
   0x38#8, 0x39#8, 0x41#8, 0x42#8, 0x43#8, 0x44#8, 0x45#8, 0x46#8]

/-- Lowercase ASCII hexadecimal digit lookup table (`"0123456789abcdef"`). -/
@[expose] def lowerHexLut : List (BitVec 8) :=
  [0x30#8, 0x31#8, 0x32#8, 0x33#8, 0x34#8, 0x35#8, 0x36#8, 0x37#8,
   0x38#8, 0x39#8, 0x61#8, 0x62#8, 0x63#8, 0x64#8, 0x65#8, 0x66#8]

/-- Recursive base-16 digit encoder for positive naturals using lookup table `lut`. -/
@[expose] def formatHexNatAux (lut : List (BitVec 8)) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => formatHexNatAux lut ((n + 1) / 16) ++ [lut.getD ((n + 1) % 16) 0#8]

/-- Base-16 ASCII byte encoder parameterized by 16-byte digit table `lut` (`0 ↦ ['0']`). -/
@[expose] def formatHexNat (lut : List (BitVec 8)) (n : Nat) : List (BitVec 8) :=
  if n = 0 then [lut.getD 0 0#8] else formatHexNatAux lut n

/-- Uppercase hexadecimal ASCII formatting (`0 ↦ "0"`, `255 ↦ "FF"`). -/
@[expose] def formatUpperHexNat (n : Nat) : List (BitVec 8) :=
  formatHexNat upperHexLut n

/-- Lowercase hexadecimal ASCII formatting (`0 ↦ "0"`, `255 ↦ "ff"`). -/
@[expose] def formatLowerHexNat (n : Nat) : List (BitVec 8) :=
  formatHexNat lowerHexLut n

/-! ## 2. Specifications -/

/-- AAPCS64 contract for `<u64 / usize as core::fmt::UpperHex>::fmt` on an unpadded,
    non-alternate `Formatter` (`SIGN_PLUS = 0`, `ALTERNATE = 0`, `width = 0#16`). -/
@[expose] def upperHexU64Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max 160 vt.stackNeed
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
      ⌜vt.onWrite s (formatUpperHexNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames upperHexU64Spec

/-- AAPCS64 contract for `<u32 as core::fmt::UpperHex>::fmt` on an unpadded,
    non-alternate `Formatter` (`SIGN_PLUS = 0`, `ALTERNATE = 0`, `width = 0#16`). -/
@[expose] def upperHexU32Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max 160 vt.stackNeed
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
      ⌜vt.onWrite s (formatUpperHexNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames upperHexU32Spec

/-- AAPCS64 contract for `<u16 as core::fmt::LowerHex>::fmt` on an unpadded,
    non-alternate `Formatter` (`SIGN_PLUS = 0`, `ALTERNATE = 0`, `width = 0#16`). -/
@[expose] def lowerHexU16Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 32 + Nat.max 160 vt.stackNeed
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
      ⌜vt.onWrite s (formatLowerHexNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames lowerHexU16Spec

end

/-! ## 3. Shared Private Helpers -/

private theorem abiCallOk_intro_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec} {flavor : AbiFlavor}
    (h : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed, pre := fun rb => ctx ∗ spec.pre rb, post := spec.post } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (h rb cap hsp hcap)
  dsimp only
  have hdup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

private theorem formatHexNat_step_zero (lut : List (BitVec 8)) {n : Nat} (h : n / 16 = 0)
    (acc : List (BitVec 8)) :
    formatHexNat lut n ++ acc = lut.getD (n % 16) 0#8 :: acc := by
  cases n with
  | zero => simp [formatHexNat]
  | succ m =>
    have hm : (m + 1) / 16 = 0 := h
    simp [formatHexNat, formatHexNatAux, hm]

private theorem formatHexNat_step_pos (lut : List (BitVec 8)) {n : Nat} (h : n / 16 ≠ 0)
    (acc : List (BitVec 8)) :
    formatHexNat lut n ++ acc = formatHexNat lut (n / 16) ++ (lut.getD (n % 16) 0#8 :: acc) := by
  cases n with
  | zero => simp at h
  | succ m =>
    simp [formatHexNat, formatHexNatAux, h]

private theorem upperHexLut_atom_eq : cst16_offf0Atom.bytes = upperHexLut := by decide +kernel
private theorem lowerHexLut_atom_eq : cst16_off80Atom.bytes = lowerHexLut := by decide +kernel

private theorem upperHexLut_readSlice1 (d : Nat) (hd : d < 16) :
    readSlice upperHexLut d 1 = [upperHexLut.getD d 0#8] := by
  have hall : ∀ x : Fin 16, readSlice upperHexLut x.val 1 = [upperHexLut.getD x.val 0#8] := by
    decide +kernel
  exact hall ⟨d, hd⟩

private theorem lowerHexLut_readSlice1 (d : Nat) (hd : d < 16) :
    readSlice lowerHexLut d 1 = [lowerHexLut.getD d 0#8] := by
  have hall : ∀ x : Fin 16, readSlice lowerHexLut x.val 1 = [lowerHexLut.getD x.val 0#8] := by
    decide +kernel
  exact hall ⟨d, hd⟩

private theorem decodeLE_w64_leBytes64 (w : BitVec 64) :
    ProofLib.V4.Val.decodeLE .w64 (leBytes64 w) = .int .w64 w := by
  have h := ProofLib.V4.Val.decodeLE_encodeLE .w64 (v := .int .w64 w) rfl
  have henc : ProofLib.V4.Val.encodeLE .w64 (.int .w64 w) = leBytes64 w := rfl
  rwa [henc] at h

private theorem decodeLE_w32_leBytes32 (w : BitVec 32) :
    ProofLib.V4.Val.decodeLE .w32 (leBytes32 w) = .int .w32 w := by
  have h := ProofLib.V4.Val.decodeLE_encodeLE .w32 (v := .int .w32 w) rfl
  have henc : ProofLib.V4.Val.encodeLE .w32 (.int .w32 w) = leBytes32 w := rfl
  rwa [henc] at h

private theorem decodeLE_w16_leBytes16 (w : BitVec 16) :
    ProofLib.V4.Val.decodeLE .w16 (leBytes16 w) = .int .w16 w := by
  have h := ProofLib.V4.Val.decodeLE_encodeLE .w16 (v := .int .w16 w) rfl
  have henc : ProofLib.V4.Val.encodeLE .w16 (.int .w16 w) = leBytes16 w := rfl
  rwa [henc] at h

private theorem decodeLE_w8_singleton (b : BitVec 8) :
    ProofLib.V4.Val.decodeLE .w8 [b] = .int .w8 b := by
  simp [ProofLib.V4.Val.decodeLE]

private theorem encodeLE_w8_singleton (b : BitVec 8) :
    ProofLib.V4.Val.encodeLE .w8 (.int .w8 b) = [b] := rfl

private theorem reclaim_scratch {N : Nat} (s : BitVec 64) {off : Nat} (bs : List (BitVec 8))
    (hsum : off + bs.length = N) (hN : N ≤ 2 ^ 64) :
    (ptsToUninit s off ∗ ptsTo (s + BitVec.ofNat 64 off) .full bs) ⊢ |==> ptsToUninit s N := by
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ bs)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [← ptsToUninit_add (by omega : off + bs.length ≤ 2 ^ 64), hsum]
  exact Entails.refl _

private theorem bv64_neg_sub1 (w : Nat) :
    (0#64 - BitVec.ofNat 64 w) - 1#64 = 0#64 - BitVec.ofNat 64 (w + 1) := by
  bv_solve

private theorem bv64_neg_neg (w : Nat) :
    0#64 - (0#64 - BitVec.ofNat 64 w) = BitVec.ofNat 64 w := by
  bv_solve

private theorem bv64_store_addr {N : Nat} (base : BitVec 64) (written fuel' : Nat)
    (hsum : written + (fuel' + 1) = N) :
    base + (0#64 - BitVec.ofNat 64 written) + BitVec.ofNat 64 (N - 1) =
      base + BitVec.ofNat 64 fuel' := by
  have hw : (0#64 - BitVec.ofNat 64 written) + BitVec.ofNat 64 (N - 1) =
      BitVec.ofNat 64 fuel' := by
    have hN1 : N - 1 = written + fuel' := by omega
    rw [hN1, BitVec.ofNat_add]
    bv_solve
  rw [BitVec.add_assoc, hw]

private theorem bv64_exit_addr {N : Nat} (base : BitVec 64) (written fuel' : Nat)
    (hsum : written + (fuel' + 1) = N) :
    base + (0#64 - BitVec.ofNat 64 (written + 1)) + BitVec.ofNat 64 N =
      base + BitVec.ofNat 64 fuel' := by
  have hw : (0#64 - BitVec.ofNat 64 (written + 1)) + BitVec.ofNat 64 N =
      BitVec.ofNat 64 fuel' := by
    have hN : N = (written + 1) + fuel' := by omega
    rw [hN, BitVec.ofNat_add]
    bv_solve
  rw [BitVec.add_assoc, hw]

private theorem ptsTo_cons_from_split (base : BitVec 64) (fuel' : Nat) (b : BitVec 8)
    (acc : List (BitVec 8)) (hbnd : base.toNat + (fuel' + 1 + acc.length) ≤ 2 ^ 64) :
    (ptsTo (base + BitVec.ofNat 64 fuel') .full [b] ∗
      ptsTo (base + BitVec.ofNat 64 (fuel' + 1)) .full acc) ⊢
      ptsTo (base + BitVec.ofNat 64 fuel') .full (b :: acc) := by
  have hf_lt : fuel' < 2 ^ 64 := by have := base.isLt; omega
  have hbase_f : (base + BitVec.ofNat 64 fuel').toNat = base.toNat + fuel' := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf_lt,
      Nat.mod_eq_of_lt (by omega)]
  have haddr : base + BitVec.ofNat 64 fuel' + BitVec.ofNat 64 1 =
      base + BitVec.ofNat 64 (fuel' + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have happ := AtomSep.ptsTo_append (addr := base + BitVec.ofNat 64 fuel') (dq := .full)
    (bs1 := [b]) (bs2 := acc) (by simp only [List.length_cons, List.length_nil]; omega)
  simp only [List.length_cons, List.length_nil, List.singleton_append] at happ
  rw [haddr] at happ
  exact Entails.of_eq happ.symm

section V4Proofs

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges AtomSep.ABI.V2

private def padUnpaddedV4Spec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digits : List (BitVec 8)) (s : σ) (bufPtr : BitVec 64) : V4CallSpec SepProp where
  cc := ccId_gpr 6 1
  pre args :=
    match args with
    | [Val.int .w64 fp, Val.int .w64 nonneg, Val.int .w64 _, Val.int .w64 _, Val.int .w64 bp, Val.int .w64 bl] =>
        ⌜fp = fmtPtr ∧ nonneg.truncate 32 = 1#32 ∧
          bp = bufPtr ∧ bl = BitVec.ofNat 64 digits.length ∧
          fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
          bufPtr.toNat + digits.length ≤ 2 ^ 64 ∧
          flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ptsTo bufPtr .full digits ∗
        vt.recv dataPtr s false
    | _ => ⌜False⌝
  post _ rets :=
    match rets with
    | [Val.int .w64 ret] =>
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        ptsTo bufPtr .full digits ∗
        ∃ₛ failed : Bool, ∃ₛ s' : σ,
          ⌜vt.onWrite s digits s' failed ∧
            ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s' failed
    | _ => ⌜False⌝

private theorem padUnpaddedV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (digits : List (BitVec 8)) (s : σ) (bufPtr : BitVec 64)
    {sig : CallSig} (hSig : callConvToCallSig? cc6_1 (Nat.max 160 vt.stackNeed) .sysv = some sig)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    ctx ⊢ FnSpecAt onExit
      (pl.resolveTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) 0)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig
        (padUnpaddedV4Spec vt fmtPtr dataPtr fdq flags prec digits s bufPtr)) := by
  have hPad := pad_integral_unpadded_atom_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
    bufPtr .full digits s hcode_pad hcode_wp hven_wp
  simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hsym_pad] using
    fnSpecAt_of_abiCallOk_v4 (cc := cc6_1) (stackNeed := Nat.max 160 vt.stackNeed) hSig
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hPad

/-! ## 4. `<u64 / usize as core::fmt::UpperHex>::fmt` -/

private theorem upper_hex_u64_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hCallPad : ∀ bufPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padUnpaddedV4Spec vt fmtPtr dataPtr fdq flags prec (formatUpperHexNat v.toNat) s bufPtr))
    (hab_bnd : (ab 0).toNat + 16 ≤ 2 ^ 64)
    (hlut_bnd : (pl.atomAddr cst16_offf0AtomId).toNat + 16 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32) :
    let post : List Val → SepProp := fun rets =>
      |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗
        match rets with
        | [Val.int .w64 ret] =>
            ptsToU64 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s (formatUpperHexNat v.toNat) s' failed ∧
                ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝)
    ∀ (fuel : Nat) (curV : BitVec 64) (written : Nat) (acc : List (BitVec 8)),
      written + fuel = 16 →
      0 < fuel →
      acc.length = written →
      curV.toNat < 16 ^ fuel →
      (written = 0 → curV = v ∧ acc = []) →
      (0 < written → curV ≠ 0#64 ∧
        formatUpperHexNat v.toNat = formatUpperHexNat curV.toNat ++ acc) →
      (ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
        ptsToUninit (ab 0) fuel ∗
        ptsTo (ab 0 + BitVec.ofNat 64 fuel) .full acc ∗
        ptsToU64 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } upperHexU64_l2 ab
        post post (fun out _ => onExit out) 1
        [Val.int .w64 fmtPtr, Val.int .w64 (0#64 - BitVec.ofNat 64 written),
         Val.int .w64 curV, Val.int .w64 (ab 0), Val.int .w64 (pl.atomAddr cst16_offf0AtomId)] := by
  intro post fuel
  induction fuel with
  | zero => intro _ _ _ _ hpos; omega
  | succ fuel' ih =>
    intro curV written acc hsum _ hacclen hcurLt hw0 hwpos
    have hmod : (curV &&& 0xf#64).toNat = curV.toNat % 16 := by
      rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod curV.toNat 4
    have hd_lt : curV.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have hbv_mod : curV &&& 0xf#64 = BitVec.ofNat 64 (curV.toNat % 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [hmod, BitVec.toNat_ofNat,
        show (curV.toNat % 16) % 2 ^ 64 = curV.toNat % 16 by omega]
    let dig : BitVec 8 := upperHexLut.getD (curV.toNat % 16) 0#8
    let w0 : WorldState SepProp :=
      ⟨memStateSingleImmut .discarded (pl.atomAddr cst16_offf0AtomId) upperHexLut,
       ptsToUninit (ab 0) (fuel' + 1) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
         ptsToU64 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false⟩
    have hWs0 : w0.mem.WellSized :=
      memStateSingleImmut_wellSized .discarded (pl.atomAddr cst16_offf0AtomId) upperHexLut
    have hNw0 : (⟨pl.atomAddr cst16_offf0AtomId, upperHexLut.length⟩ : Extent).NoWrap := hlut_bnd
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp)
      (by
        change _ ⊢ ((ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗ emp) ∗
          (ptsToUninit (ab 0) (fuel' + 1) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
            ptsToU64 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)) ∗ emp
        sep_perm) ?_
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_world_off_erased (oid := 0) (off := curV.toNat % 16)
      rfl hNw0 hWs0
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, hbv_mod])
      (by change curV.toNat % 16 + 1 ≤ 16; omega) ?_
    have hL : w0.mem.readSlice ⟨0, curV.toNat % 16, MemW.w8.bytes⟩ = [dig] :=
      upperHexLut_readSlice1 (curV.toNat % 16) hd_lt
    rw [loadVal_w8_eq hL]
    wp_erased_pure
    have hsplit : ptsToUninit (ab 0) (fuel' + 1) =
        ptsToUninit (ab 0) fuel' ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 fuel') 1 :=
      ptsToUninit_add (by change fuel' + 1 ≤ 2 ^ 64; omega)
    refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 fuel') 1 ∗
        (ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
          ptsToUninit (ab 0) fuel' ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
          ptsToU64 valPtr vdq v ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false))
      (by
        change ((ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗ emp) ∗
          (ptsToUninit (ab 0) (fuel' + 1) ∗ _)) ∗ emp ⊢ _
        rw [hsplit]; sep_perm) ?_
    refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := ab 0 + BitVec.ofNat 64 fuel')
      (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]
      exact bv64_store_addr (N := 16) (ab 0) written fuel' hsum
    · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
        envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
        encodeLE_w8_singleton]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      have hacc_join : (ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ⊢
          ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full (dig :: acc) :=
        ptsTo_cons_from_split (ab 0) fuel' dig acc (by omega)
      have hdiv : (curV >>> 4#64).toNat = curV.toNat / 16 := by
        change (curV >>> 4).toNat = curV.toNat / 16
        rw [BitVec.toNat_ushiftRight]; exact Nat.shiftRight_eq_div_pow curV.toNat 4
      have hfmt_eq : formatUpperHexNat v.toNat =
          (if curV.toNat / 16 = 0 then dig :: acc
           else formatUpperHexNat (curV.toNat / 16) ++ (dig :: acc)) := by
        by_cases hwz : written = 0
        · obtain ⟨hcv, hacc⟩ := hw0 hwz; subst hcv hacc
          by_cases hq : curV.toNat / 16 = 0
          · simp only [hq, ↓reduceIte]; simpa [formatUpperHexNat, dig] using formatHexNat_step_zero upperHexLut hq []
          · simp only [hq, ↓reduceIte]; simpa [formatUpperHexNat, dig] using formatHexNat_step_pos upperHexLut hq []
        · obtain ⟨_, hinv⟩ := hwpos (by omega); rw [hinv]
          by_cases hq : curV.toNat / 16 = 0
          · simp only [hq, ↓reduceIte]; exact formatHexNat_step_zero upperHexLut hq acc
          · simp only [hq, ↓reduceIte]; exact formatHexNat_step_pos upperHexLut hq acc
      cases hnext : ((curV >>> 4#64) != 0#64)
      · have hq0 : curV.toNat / 16 = 0 := by
          have hzero : curV >>> 4#64 = 0#64 := by simpa using hnext
          have h0 : (curV >>> 4#64).toNat = 0 := by rw [hzero]; rfl
          omega
        have hfmt_done : formatUpperHexNat v.toNat = dig :: acc := by
          simpa [hq0] using hfmt_eq
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            exact hnext) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [bv64_neg_sub1]
        wp_erased_enter; wp_erased_pure
        let bufPtr : BitVec 64 := ab 0 + BitVec.ofNat 64 fuel'
        have hbuf_bnd : bufPtr.toNat + (formatUpperHexNat v.toNat).length ≤ 2 ^ 64 := by
          have hf_lt : fuel' < 2 ^ 64 := by have := (ab 0).isLt; omega
          have hbt : bufPtr.toNat = (ab 0).toNat + fuel' := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf_lt,
              Nat.mod_eq_of_lt (by omega)]
          rw [hfmt_done]; simp only [List.length_cons]; omega
        refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
          (F := ptsToUninit (ab 0) fuel' ∗ ptsToU64 valPtr vdq v) (hCallPad bufPtr) ?_ fun retVals => ?_
        · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          rw [BitVec.zero_or, bv64_neg_neg, bv64_exit_addr (N := 16) (ab 0) written fuel' hsum]
          dsimp only [padUnpaddedV4Spec]
          have hlen_eq : (formatUpperHexNat v.toNat).length = written + 1 := by
            rw [hfmt_done]; simp only [List.length_cons]; omega
          rw [hlen_eq, hfmt_done]
          have hpure : fmtPtr = fmtPtr ∧ (1#64 : BitVec 64).truncate 32 = 1#32 ∧
              bufPtr = bufPtr ∧ BitVec.ofNat 64 (written + 1) = BitVec.ofNat 64 (written + 1) ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              bufPtr.toNat + (written + 1) ≤ 2 ^ 64 ∧
              flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32 :=
            ⟨rfl, rfl, rfl, rfl, hfa, hfb, by rw [← hlen_eq]; exact hbuf_bnd, hf21, hf23⟩
          refine Entails.trans (Q := ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full (dig :: acc) ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false ∗
              (ptsToUninit (ab 0) fuel' ∗ ptsToU64 valPtr vdq v)) ?_ ?_
          · refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                vt.recv dataPtr s false ∗
                (ptsToUninit (ab 0) fuel' ∗ ptsToU64 valPtr vdq v)) ?_
              (sepConj_mono_left _ hacc_join)
            refine Entails.trans (Q := ((ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                vt.recv dataPtr s false ∗
                (ptsToUninit (ab 0) fuel' ∗ ptsToU64 valPtr vdq v)) ∗
                ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut) (by sep_perm) ?_
            exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
          · exact Entails.trans (pure_sepConj_intro_left hpure (Entails.refl _)) (by sep_perm)
        · refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_ret_erased (A := arm64V4Arch) ?_
          simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
          dsimp only [padUnpaddedV4Spec]
          split
          · rename_i r0
            rw [show envGetList ([Val.int .w64 r0].reverse ++ _) [0] = [Val.int .w64 r0] from rfl]
            dsimp only [post]
            have hrec := reclaim_scratch (N := 16) (ab 0) (off := fuel')
              (formatUpperHexNat v.toNat) (by rw [hfmt_done]; simp only [List.length_cons]; omega)
              (by decide)
            refine Entails.trans (Q := (ptsToUninit (ab 0) fuel' ∗
                ptsTo bufPtr .full (formatUpperHexNat v.toNat)) ∗
                (ptsToU64 valPtr vdq v ∗
                 ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                 ∃ₛ failed : Bool, ∃ₛ s' : σ,
                   ⌜vt.onWrite s (formatUpperHexNat v.toNat) s' failed ∧
                     r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
                   vt.recv dataPtr s' failed)) (by sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _ hrec) ?_
            refine Entails.trans (bupd_frame_r _ _) ?_
            refine bupd_mono ?_
            exact Entails.trans (pure_sepConj_intro_left hab_bnd (Entails.refl _)) (by sep_perm)
          · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left (fun h => False.elim h))
      · have hqne : curV.toNat / 16 ≠ 0 := by
          intro hq0
          have hzero : curV >>> 4#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hdiv, hq0]; rfl)
          simp [hzero] at hnext
        have hfuel'_pos : 0 < fuel' := by
          cases h0 : fuel' with
          | zero =>
            subst h0
            have hlt : curV.toNat < 16 := by simpa using hcurLt
            omega
          | succ _ => exact Nat.zero_lt_succ _
        have hcur'_lt : (curV >>> 4#64).toNat < 16 ^ fuel' := by
          rw [hdiv]; have h16 : 16 ^ (fuel' + 1) = 16 ^ fuel' * 16 := Nat.pow_succ 16 fuel'; omega
        have hcur'_ne : curV >>> 4#64 ≠ 0#64 := by
          intro hz
          have h0 : (curV >>> 4#64).toNat = 0 := by rw [hz]; rfl
          omega
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            exact hnext) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [bv64_neg_sub1]
        refine Entails.trans (Q := ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
            ptsToUninit (ab 0) fuel' ∗
            ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full (dig :: acc) ∗
            ptsToU64 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false) ?_ ?_
        · refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ∗
              (ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
               ptsToUninit (ab 0) fuel' ∗
               ptsToU64 valPtr vdq v ∗
               ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
               vt.recv dataPtr s false)) (by sep_perm) ?_
          exact Entails.trans (sepConj_mono_left _ hacc_join) (by sep_perm)
        · exact ih (curV >>> 4#64) (written + 1) (dig :: acc) (by omega) hfuel'_pos
            (by simp [hacclen]) hcur'_lt (by omega)
            (fun _ => ⟨hcur'_ne, by rw [hdiv]; simpa [hqne] using hfmt_eq⟩)

private theorem upperHexU64_veneers (pl : LinkPlacement)
    (hven_pad : pl.veneerAt
      rNvXs8_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8UpperHex3fmtAtom.id 0x60 = none) :
    (emp : SepProp) ⊢ AtomVeneersLoaded
      rNvXs8_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8UpperHex3fmtAtom pl := by
  have hall : rNvXs8_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8UpperHex3fmtAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || decide (r.offset = 0x60)) = true := by
    decide +kernel
  refine atomVeneersLoaded_of_relocs (fun r hr hkind => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  have hoff : r.offset = 0x60 := by simpa [hk] using h1
  rw [hoff]; exact hven_pad

/-- Atom-level verification of `<u64 / usize as core::fmt::UpperHex>::fmt`. -/
public theorem upper_hex_u64_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_hex : ctx ⊢
      CodeAtomLoaded rNvXs8_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded cst16_offf0Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXs8_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8UpperHex3fmtAtom.id 0x60 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs8_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8UpperHex3fmtAtom.id)
      ctx
      (upperHexU64Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        if sym = 1 then pl.atomAddr cst16_offf0AtomId
        else pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_401AtomId
      calls := fun sym cc sp =>
        sym = 0 ∧ cc = ccId_gpr 6 1 ∧
        ∃ bufPtr, sp = padUnpaddedV4Spec vt fmtPtr dataPtr fdq flags prec (formatUpperHexNat v.toNat) s bufPtr
      callsInd := fun _ _ _ => False }
  have hLower := upperHexU64_lower_l2 (onExit := onExit) pl ctx envCtx
    (Nat.max 160 vt.stackNeed) hcode_hex
    (Entails.trans (affine_elim ctx) (upperHexU64_veneers pl hven_pad)) rfl rfl
    (fun sig sp hSig hCall => by
      rcases hCall with ⟨_, _, bufPtr, rfl⟩
      exact ⟨rfl, padUnpaddedV4Spec_fnSpecAt vt fmtPtr dataPtr fdq flags prec
        (formatUpperHexNat v.toNat) s bufPtr hSig hsym_pad hcode_pad hcode_wp hven_wp⟩)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [Val.int .w64 vp, Val.int .w64 fp] =>
            ctx ∗
            ⌜vp = valPtr ∧ fp = fmtPtr ∧ valPtr.toNat % 8 = 0 ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
            ptsToU64 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [Val.int .w64 ret] =>
            ptsToU64 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s (formatUpperHexNat v.toNat) s' failed ∧
                ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc2_1)
    (stackNeed := 32 + Nat.max 160 vt.stackNeed) (fn := upperHexU64_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, upperHexU64_l2, allocaRes, allocaResAux, wpFnTerm]
  rw [sepConj_emp]
  split
  · rename_i vp fp
    refine Entails.trans (Q := ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
      (⌜vp = valPtr ∧ fp = fmtPtr ∧ valPtr.toNat % 8 = 0 ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
      (ctx ∗ ptsToUninit (ab 0) 16 ∗ ptsToU64 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false))) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    refine pure_sepConj_elim_left fun ⟨hvp, hfp, _, hfa, hfb, hf21, hf23⟩ => ?_
    rw [hvp, hfp]
    have hlutPts : ctx ⊢ ⌜(pl.atomAddr cst16_offf0AtomId).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut := by
      have h1 : ctx ⊢ ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut := by
        rw [← upperHexLut_atom_eq]
        exact Entails.trans hlut (roDataAtomLoaded_noRelocs (by decide))
      have hdup : ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ⊢
          ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
          ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans h1 (Entails.trans hdup (sepConj_mono_left _ ?_))
      exact Entails.trans (ptsTo_va_bound (by decide)) (pure_elim fun h =>
        pure_intro (Nat.le_trans h (by decide)))
    refine Entails.trans (sepConj_mono_left _ hlutPts) ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hlut_bnd => ?_
    wp_erased_enter
    refine Entails.trans (Q := ptsTo valPtr vdq (leBytes64 v) ∗
        (ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
         ptsToUninit (ab 0) 16 ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false)) (by dsimp only [ptsToU64]; sep_perm) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
      (a := valPtr) (dq := vdq) (bs := leBytes64 v)
      rfl (by simp [MemW.bytes, leBytes64]) ?_
    rw [decodeLE_w64_leBytes64]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hsym1 : arm64V4Arch.symAddr envCtx 1 = pl.atomAddr cst16_offf0AtomId := rfl
    rw [hsym1]
    have hnil : (emp : SepProp) ⊢ ptsTo (ab 0 + BitVec.ofNat 64 16) .full [] :=
      Entails.of_eq (ptsTo_nil _ _).symm
    refine Entails.trans (Q := ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
        ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + BitVec.ofNat 64 16) .full [] ∗
        ptsToU64 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false)
      (Entails.trans (Q := emp ∗
        (ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
         ptsToUninit (ab 0) 16 ∗ ptsToU64 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false)) (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hnil) (by sep_perm))) ?_
    exact upper_hex_u64_loop vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
      (fun bp => ⟨rfl, rfl, bp, rfl⟩) hab_bnd hlut_bnd hfa hfb hf21 hf23 16 v 0 []
      rfl (by decide) rfl (by have := v.isLt; exact this) (fun _ => ⟨rfl, rfl⟩) (by omega)
  · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left (fun h => False.elim h))

/-! ## 5. `<u32 as core::fmt::UpperHex>::fmt` -/

private theorem upper_hex_u32_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hCallPad : ∀ bufPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padUnpaddedV4Spec vt fmtPtr dataPtr fdq flags prec (formatUpperHexNat v.toNat) s bufPtr))
    (hab_bnd : (ab 0).toNat + 8 ≤ 2 ^ 64)
    (hlut_bnd : (pl.atomAddr cst16_offf0AtomId).toNat + 16 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32) :
    let post : List Val → SepProp := fun rets =>
      |==> ((⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8) ∗
        match rets with
        | [Val.int .w64 ret] =>
            ptsToU32 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s (formatUpperHexNat v.toNat) s' failed ∧
                ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝)
    ∀ (fuel : Nat) (curV : BitVec 32) (written : Nat) (acc : List (BitVec 8)),
      written + fuel = 8 →
      0 < fuel →
      acc.length = written →
      curV.toNat < 16 ^ fuel →
      (written = 0 → curV = v ∧ acc = []) →
      (0 < written → curV ≠ 0#32 ∧
        formatUpperHexNat v.toNat = formatUpperHexNat curV.toNat ++ acc) →
      (ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
        ptsToUninit (ab 0) fuel ∗
        ptsTo (ab 0 + BitVec.ofNat 64 fuel) .full acc ∗
        ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } upperHexU32_l2 ab
        post post (fun out _ => onExit out) 1
        [Val.int .w64 fmtPtr, Val.int .w64 (0#64 - BitVec.ofNat 64 written),
         Val.int .w64 (ab 0), Val.int .w64 (pl.atomAddr cst16_offf0AtomId),
         Val.int .w64 (curV.zeroExtend 64)] := by
  intro post fuel
  induction fuel with
  | zero => intro _ _ _ _ hpos; omega
  | succ fuel' ih =>
    intro curV written acc hsum _ hacclen hcurLt hw0 hwpos
    have hcur64 : (curV.zeroExtend 64).toNat = curV.toNat := by
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := curV.isLt; omega)
    have hmod : (curV.zeroExtend 64 &&& 0xf#64).toNat = curV.toNat % 16 := by
      rw [BitVec.toNat_and, hcur64]; exact Nat.and_two_pow_sub_one_eq_mod curV.toNat 4
    have hd_lt : curV.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have hbv_mod : curV.zeroExtend 64 &&& 0xf#64 = BitVec.ofNat 64 (curV.toNat % 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [hmod, BitVec.toNat_ofNat,
        show (curV.toNat % 16) % 2 ^ 64 = curV.toNat % 16 by omega]
    have htrunc : (curV.zeroExtend 64).truncate 32 = curV := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
    let dig : BitVec 8 := upperHexLut.getD (curV.toNat % 16) 0#8
    let w0 : WorldState SepProp :=
      ⟨memStateSingleImmut .discarded (pl.atomAddr cst16_offf0AtomId) upperHexLut,
       ptsToUninit (ab 0) (fuel' + 1) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
         ptsToU32 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false⟩
    have hWs0 : w0.mem.WellSized :=
      memStateSingleImmut_wellSized .discarded (pl.atomAddr cst16_offf0AtomId) upperHexLut
    have hNw0 : (⟨pl.atomAddr cst16_offf0AtomId, upperHexLut.length⟩ : Extent).NoWrap := hlut_bnd
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp)
      (by
        change _ ⊢ ((ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗ emp) ∗
          (ptsToUninit (ab 0) (fuel' + 1) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
            ptsToU32 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)) ∗ emp
        sep_perm) ?_
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_world_off_erased (oid := 0) (off := curV.toNat % 16)
      rfl hNw0 hWs0
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, hbv_mod])
      (by change curV.toNat % 16 + 1 ≤ 16; omega) ?_
    have hL : w0.mem.readSlice ⟨0, curV.toNat % 16, MemW.w8.bytes⟩ = [dig] :=
      upperHexLut_readSlice1 (curV.toNat % 16) hd_lt
    rw [loadVal_w8_eq hL]
    wp_erased_pure
    have hsplit : ptsToUninit (ab 0) (fuel' + 1) =
        ptsToUninit (ab 0) fuel' ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 fuel') 1 :=
      ptsToUninit_add (by change fuel' + 1 ≤ 2 ^ 64; omega)
    refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 fuel') 1 ∗
        (ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
          ptsToUninit (ab 0) fuel' ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
          ptsToU32 valPtr vdq v ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false))
      (by
        change ((ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗ emp) ∗
          (ptsToUninit (ab 0) (fuel' + 1) ∗ _)) ∗ emp ⊢ _
        rw [hsplit]; sep_perm) ?_
    refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := ab 0 + BitVec.ofNat 64 fuel')
      (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]
      exact bv64_store_addr (N := 8) (ab 0) written fuel' hsum
    · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
        envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
        encodeLE_w8_singleton]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      have hacc_join : (ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ⊢
          ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full (dig :: acc) :=
        ptsTo_cons_from_split (ab 0) fuel' dig acc (by omega)
      have hdiv : (curV >>> 4#32).toNat = curV.toNat / 16 := by
        change (curV >>> 4).toNat = curV.toNat / 16
        rw [BitVec.toNat_ushiftRight]; exact Nat.shiftRight_eq_div_pow curV.toNat 4
      have hfmt_eq : formatUpperHexNat v.toNat =
          (if curV.toNat / 16 = 0 then dig :: acc
           else formatUpperHexNat (curV.toNat / 16) ++ (dig :: acc)) := by
        by_cases hwz : written = 0
        · obtain ⟨hcv, hacc⟩ := hw0 hwz; subst hcv hacc
          by_cases hq : curV.toNat / 16 = 0
          · simp only [hq, ↓reduceIte]; simpa [formatUpperHexNat, dig] using formatHexNat_step_zero upperHexLut hq []
          · simp only [hq, ↓reduceIte]; simpa [formatUpperHexNat, dig] using formatHexNat_step_pos upperHexLut hq []
        · obtain ⟨_, hinv⟩ := hwpos (by omega); rw [hinv]
          by_cases hq : curV.toNat / 16 = 0
          · simp only [hq, ↓reduceIte]; exact formatHexNat_step_zero upperHexLut hq acc
          · simp only [hq, ↓reduceIte]; exact formatHexNat_step_pos upperHexLut hq acc
      cases hnext : ((curV >>> 4#32) != 0#32)
      · have hq0 : curV.toNat / 16 = 0 := by
          have hz : curV >>> 4#32 = 0#32 := by simpa using hnext
          have h0 : (curV >>> 4#32).toNat = 0 := by rw [hz]; rfl
          omega
        have hfmt_done : formatUpperHexNat v.toNat = dig :: acc := by
          simpa [hq0] using hfmt_eq
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            change (((curV.zeroExtend 64).truncate 32 >>> 4#32) != 0#32) = false
            rw [htrunc, hnext]) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [bv64_neg_sub1]
        wp_erased_enter; wp_erased_pure
        let bufPtr : BitVec 64 := ab 0 + BitVec.ofNat 64 fuel'
        have hbuf_bnd : bufPtr.toNat + (formatUpperHexNat v.toNat).length ≤ 2 ^ 64 := by
          have hf_lt : fuel' < 2 ^ 64 := by have := (ab 0).isLt; omega
          have hbt : bufPtr.toNat = (ab 0).toNat + fuel' := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf_lt,
              Nat.mod_eq_of_lt (by omega)]
          rw [hfmt_done]; simp only [List.length_cons]; omega
        refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
          (F := ptsToUninit (ab 0) fuel' ∗ ptsToU32 valPtr vdq v) (hCallPad bufPtr) ?_ fun retVals => ?_
        · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          rw [BitVec.zero_or, bv64_neg_neg, bv64_exit_addr (N := 8) (ab 0) written fuel' hsum]
          dsimp only [padUnpaddedV4Spec]
          have hlen_eq : (formatUpperHexNat v.toNat).length = written + 1 := by
            rw [hfmt_done]; simp only [List.length_cons]; omega
          rw [hlen_eq, hfmt_done]
          have hpure : fmtPtr = fmtPtr ∧ (1#64 : BitVec 64).truncate 32 = 1#32 ∧
              bufPtr = bufPtr ∧ BitVec.ofNat 64 (written + 1) = BitVec.ofNat 64 (written + 1) ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              bufPtr.toNat + (written + 1) ≤ 2 ^ 64 ∧
              flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32 :=
            ⟨rfl, rfl, rfl, rfl, hfa, hfb, by rw [← hlen_eq]; exact hbuf_bnd, hf21, hf23⟩
          refine Entails.trans (Q := ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full (dig :: acc) ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false ∗
              (ptsToUninit (ab 0) fuel' ∗ ptsToU32 valPtr vdq v)) ?_ ?_
          · refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                vt.recv dataPtr s false ∗
                (ptsToUninit (ab 0) fuel' ∗ ptsToU32 valPtr vdq v)) ?_
              (sepConj_mono_left _ hacc_join)
            refine Entails.trans (Q := ((ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                vt.recv dataPtr s false ∗
                (ptsToUninit (ab 0) fuel' ∗ ptsToU32 valPtr vdq v)) ∗
                ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut) (by sep_perm) ?_
            exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
          · exact Entails.trans (pure_sepConj_intro_left hpure (Entails.refl _)) (by sep_perm)
        · refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_ret_erased (A := arm64V4Arch) ?_
          simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
          dsimp only [padUnpaddedV4Spec]
          split
          · rename_i r0
            rw [show envGetList ([Val.int .w64 r0].reverse ++ _) [0] = [Val.int .w64 r0] from rfl]
            dsimp only [post]
            have hrec := reclaim_scratch (N := 8) (ab 0) (off := fuel')
              (formatUpperHexNat v.toNat) (by rw [hfmt_done]; simp only [List.length_cons]; omega)
              (by decide)
            refine Entails.trans (Q := (ptsToUninit (ab 0) fuel' ∗
                ptsTo bufPtr .full (formatUpperHexNat v.toNat)) ∗
                (ptsToU32 valPtr vdq v ∗
                 ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                 ∃ₛ failed : Bool, ∃ₛ s' : σ,
                   ⌜vt.onWrite s (formatUpperHexNat v.toNat) s' failed ∧
                     r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
                   vt.recv dataPtr s' failed)) (by sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _ hrec) ?_
            refine Entails.trans (bupd_frame_r _ _) ?_
            refine bupd_mono ?_
            exact Entails.trans (pure_sepConj_intro_left hab_bnd (Entails.refl _)) (by sep_perm)
          · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left (fun h => False.elim h))
      · have hqne : curV.toNat / 16 ≠ 0 := by
          intro hq0
          have hz : curV >>> 4#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [hdiv, hq0]; rfl)
          simp [hz] at hnext
        have hfuel'_pos : 0 < fuel' := by
          cases h0 : fuel' with
          | zero =>
            subst h0
            have hlt : curV.toNat < 16 := by simpa using hcurLt
            omega
          | succ _ => exact Nat.zero_lt_succ _
        have hcur'_lt : (curV >>> 4#32).toNat < 16 ^ fuel' := by
          rw [hdiv]; have h16 : 16 ^ (fuel' + 1) = 16 ^ fuel' * 16 := Nat.pow_succ 16 fuel'; omega
        have hcur'_ne : curV >>> 4#32 ≠ 0#32 := by
          intro hz
          have h0 : (curV >>> 4#32).toNat = 0 := by rw [hz]; rfl
          omega
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            change (((curV.zeroExtend 64).truncate 32 >>> 4#32) != 0#32) = true
            rw [htrunc, hnext]) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [bv64_neg_sub1, htrunc]
        refine Entails.trans (Q := ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
            ptsToUninit (ab 0) fuel' ∗
            ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full (dig :: acc) ∗
            ptsToU32 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false) ?_ ?_
        · refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ∗
              (ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
               ptsToUninit (ab 0) fuel' ∗
               ptsToU32 valPtr vdq v ∗
               ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
               vt.recv dataPtr s false)) (by sep_perm) ?_
          exact Entails.trans (sepConj_mono_left _ hacc_join) (by sep_perm)
        · exact ih (curV >>> 4#32) (written + 1) (dig :: acc) (by omega) hfuel'_pos
            (by simp [hacclen]) hcur'_lt (by omega)
            (fun _ => ⟨hcur'_ne, by rw [hdiv]; simpa [hqne] using hfmt_eq⟩)

private theorem upperHexU32_veneers (pl : LinkPlacement)
    (hven_pad : pl.veneerAt
      rNvXsw_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_8UpperHex3fmtAtom.id 0x64 = none) :
    (emp : SepProp) ⊢ AtomVeneersLoaded
      rNvXsw_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_8UpperHex3fmtAtom pl := by
  have hall : rNvXsw_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_8UpperHex3fmtAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || decide (r.offset = 0x64)) = true := by
    decide +kernel
  refine atomVeneersLoaded_of_relocs (fun r hr hkind => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  have hoff : r.offset = 0x64 := by simpa [hk] using h1
  rw [hoff]; exact hven_pad

/-- Atom-level verification of `<u32 as core::fmt::UpperHex>::fmt`. -/
public theorem upper_hex_u32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_hex : ctx ⊢
      CodeAtomLoaded rNvXsw_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_8UpperHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded cst16_offf0Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXsw_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_8UpperHex3fmtAtom.id 0x64 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsw_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_8UpperHex3fmtAtom.id)
      ctx
      (upperHexU32Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        if sym = 1 then pl.atomAddr cst16_offf0AtomId
        else pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_401AtomId
      calls := fun sym cc sp =>
        sym = 0 ∧ cc = ccId_gpr 6 1 ∧
        ∃ bufPtr, sp = padUnpaddedV4Spec vt fmtPtr dataPtr fdq flags prec (formatUpperHexNat v.toNat) s bufPtr
      callsInd := fun _ _ _ => False }
  have hLower := upperHexU32_lower_l2 (onExit := onExit) pl ctx envCtx
    (Nat.max 160 vt.stackNeed) hcode_hex
    (Entails.trans (affine_elim ctx) (upperHexU32_veneers pl hven_pad)) rfl rfl
    (fun sig sp hSig hCall => by
      rcases hCall with ⟨_, _, bufPtr, rfl⟩
      exact ⟨rfl, padUnpaddedV4Spec_fnSpecAt vt fmtPtr dataPtr fdq flags prec
        (formatUpperHexNat v.toNat) s bufPtr hSig hsym_pad hcode_pad hcode_wp hven_wp⟩)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [Val.int .w64 vp, Val.int .w64 fp] =>
            ctx ∗
            ⌜vp = valPtr ∧ fp = fmtPtr ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
            ptsToU32 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [Val.int .w64 ret] =>
            ptsToU32 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s (formatUpperHexNat v.toNat) s' failed ∧
                ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc2_1)
    (stackNeed := 32 + Nat.max 160 vt.stackNeed) (fn := upperHexU32_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, upperHexU32_l2, allocaRes, allocaResAux, wpFnTerm]
  rw [sepConj_emp]
  split
  · rename_i vp fp
    refine Entails.trans (Q := ⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗
      (⌜vp = valPtr ∧ fp = fmtPtr ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
      (ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false))) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    refine pure_sepConj_elim_left fun ⟨hvp, hfp, hfa, hfb, hf21, hf23⟩ => ?_
    rw [hvp, hfp]
    have hlutPts : ctx ⊢ ⌜(pl.atomAddr cst16_offf0AtomId).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut := by
      have h1 : ctx ⊢ ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut := by
        rw [← upperHexLut_atom_eq]
        exact Entails.trans hlut (roDataAtomLoaded_noRelocs (by decide))
      have hdup : ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ⊢
          ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
          ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans h1 (Entails.trans hdup (sepConj_mono_left _ ?_))
      exact Entails.trans (ptsTo_va_bound (by decide)) (pure_elim fun h =>
        pure_intro (Nat.le_trans h (by decide)))
    refine Entails.trans (sepConj_mono_left _ hlutPts) ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hlut_bnd => ?_
    wp_erased_enter
    refine Entails.trans (Q := ptsTo valPtr vdq (leBytes32 v) ∗
        (ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
         ptsToUninit (ab 0) 8 ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false)) (by dsimp only [ptsToU32]; sep_perm) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
      (a := valPtr) (dq := vdq) (bs := leBytes32 v)
      rfl (by simp [MemW.bytes, leBytes32]) ?_
    rw [decodeLE_w32_leBytes32]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hsym1 : arm64V4Arch.symAddr envCtx 1 = pl.atomAddr cst16_offf0AtomId := rfl
    rw [hsym1]
    have hnil : (emp : SepProp) ⊢ ptsTo (ab 0 + BitVec.ofNat 64 8) .full [] :=
      Entails.of_eq (ptsTo_nil _ _).symm
    refine Entails.trans (Q := ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
        ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + BitVec.ofNat 64 8) .full [] ∗
        ptsToU32 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false)
      (Entails.trans (Q := emp ∗
        (ptsTo (pl.atomAddr cst16_offf0AtomId) .discarded upperHexLut ∗
         ptsToUninit (ab 0) 8 ∗ ptsToU32 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false)) (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hnil) (by sep_perm))) ?_
    exact upper_hex_u32_loop vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
      (fun bp => ⟨rfl, rfl, bp, rfl⟩) hab_bnd hlut_bnd hfa hfb hf21 hf23 8 v 0 []
      rfl (by decide) rfl (by have := v.isLt; exact this) (fun _ => ⟨rfl, rfl⟩) (by omega)
  · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left (fun h => False.elim h))

/-! ## 6. `<u16 as core::fmt::LowerHex>::fmt` -/

private theorem lower_hex_u16_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (hCallPad : ∀ bufPtr, envCtx.calls 0 (ccId_gpr 6 1)
      (padUnpaddedV4Spec vt fmtPtr dataPtr fdq flags prec (formatLowerHexNat v.toNat) s bufPtr))
    (hab_bnd : (ab 0).toNat + 4 ≤ 2 ^ 64)
    (hlut_bnd : (pl.atomAddr cst16_off80AtomId).toNat + 16 ≤ 2 ^ 64)
    (hfa : fmtPtr.toNat % 8 = 0) (hfb : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hf21 : flags &&& 0x200000#32 = 0#32) (hf23 : flags &&& 0x800000#32 = 0#32) :
    let post : List Val → SepProp := fun rets =>
      |==> ((⌜(ab 0).toNat + 4 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4) ∗
        match rets with
        | [Val.int .w64 ret] =>
            ptsToU16 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s (formatLowerHexNat v.toNat) s' failed ∧
                ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝)
    ∀ (fuel : Nat) (curV : BitVec 32) (written : Nat) (acc : List (BitVec 8)),
      written + fuel = 4 →
      0 < fuel →
      acc.length = written →
      curV.toNat < 16 ^ fuel →
      (written = 0 → curV = v.zeroExtend 32 ∧ acc = []) →
      (0 < written → curV ≠ 0#32 ∧
        formatLowerHexNat v.toNat = formatLowerHexNat curV.toNat ++ acc) →
      (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut ∗
        ptsToUninit (ab 0) fuel ∗
        ptsTo (ab 0 + BitVec.ofNat 64 fuel) .full acc ∗
        ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } lowerHexU16_l2 ab
        post post (fun out _ => onExit out) 1
        [Val.int .w64 fmtPtr, Val.int .w64 (0#64 - BitVec.ofNat 64 written),
         Val.int .w64 (ab 0), Val.int .w64 (pl.atomAddr cst16_off80AtomId),
         Val.int .w64 (curV.zeroExtend 64), Val.int .w64 (ab 0 + 4#64)] := by
  intro post fuel
  induction fuel with
  | zero => intro _ _ _ _ hpos; omega
  | succ fuel' ih =>
    intro curV written acc hsum _ hacclen hcurLt hw0 hwpos
    have hcur64 : (curV.zeroExtend 64).toNat = curV.toNat := by
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := curV.isLt; omega)
    have hmod : (curV.zeroExtend 64 &&& 0xf#64).toNat = curV.toNat % 16 := by
      rw [BitVec.toNat_and, hcur64]; exact Nat.and_two_pow_sub_one_eq_mod curV.toNat 4
    have hd_lt : curV.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have hbv_mod : curV.zeroExtend 64 &&& 0xf#64 = BitVec.ofNat 64 (curV.toNat % 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [hmod, BitVec.toNat_ofNat,
        show (curV.toNat % 16) % 2 ^ 64 = curV.toNat % 16 by omega]
    have htrunc : (curV.zeroExtend 64).truncate 32 = curV := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend]
    let dig : BitVec 8 := lowerHexLut.getD (curV.toNat % 16) 0#8
    let w0 : WorldState SepProp :=
      ⟨memStateSingleImmut .discarded (pl.atomAddr cst16_off80AtomId) lowerHexLut,
       ptsToUninit (ab 0) (fuel' + 1) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
         ptsToU16 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false⟩
    have hWs0 : w0.mem.WellSized :=
      memStateSingleImmut_wellSized .discarded (pl.atomAddr cst16_off80AtomId) lowerHexLut
    have hNw0 : (⟨pl.atomAddr cst16_off80AtomId, lowerHexLut.length⟩ : Extent).NoWrap := hlut_bnd
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp)
      (by
        change _ ⊢ ((ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut ∗ emp) ∗
          (ptsToUninit (ab 0) (fuel' + 1) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
            ptsToU16 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)) ∗ emp
        sep_perm) ?_
    wp_erased_enter; wp_erased_pure
    refine wpOps_cons_load_world_off_erased (oid := 0) (off := curV.toNat % 16)
      rfl hNw0 hWs0
      (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64, hbv_mod])
      (by change curV.toNat % 16 + 1 ≤ 16; omega) ?_
    have hL : w0.mem.readSlice ⟨0, curV.toNat % 16, MemW.w8.bytes⟩ = [dig] :=
      lowerHexLut_readSlice1 (curV.toNat % 16) hd_lt
    rw [loadVal_w8_eq hL]
    wp_erased_pure
    have hsplit : ptsToUninit (ab 0) (fuel' + 1) =
        ptsToUninit (ab 0) fuel' ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 fuel') 1 :=
      ptsToUninit_add (by change fuel' + 1 ≤ 2 ^ 64; omega)
    refine Entails.trans (Q := ptsToUninit (ab 0 + BitVec.ofNat 64 fuel') 1 ∗
        (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut ∗
          ptsToUninit (ab 0) fuel' ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc ∗
          ptsToU16 valPtr vdq v ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false))
      (by
        change ((ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut ∗ emp) ∗
          (ptsToUninit (ab 0) (fuel' + 1) ∗ _)) ∗ emp ⊢ _
        rw [hsplit]; sep_perm) ?_
    refine wpOps_store_uninit_pulled_erased (A := arm64V4Arch) (a := ab 0 + BitVec.ofNat 64 fuel')
      (by simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsToUninit, MemW.bytes]; rfl) ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.as64]
      exact bv64_store_addr (N := 4) (ab 0) written fuel' hsum
    · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
        envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
        encodeLE_w8_singleton]
      wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      have hacc_join : (ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ⊢
          ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full (dig :: acc) :=
        ptsTo_cons_from_split (ab 0) fuel' dig acc (by omega)
      have hdiv : (curV >>> 4#32).toNat = curV.toNat / 16 := by
        change (curV >>> 4).toNat = curV.toNat / 16
        rw [BitVec.toNat_ushiftRight]; exact Nat.shiftRight_eq_div_pow curV.toNat 4
      have hfmt_eq : formatLowerHexNat v.toNat =
          (if curV.toNat / 16 = 0 then dig :: acc
           else formatLowerHexNat (curV.toNat / 16) ++ (dig :: acc)) := by
        by_cases hwz : written = 0
        · obtain ⟨hcv, hacc⟩ := hw0 hwz; subst hcv hacc
          have hvn : (v.zeroExtend 32).toNat = v.toNat := by
            simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (by have := v.isLt; omega)
          rw [hvn]
          by_cases hq : v.toNat / 16 = 0
          · simp only [hq, ↓reduceIte]; simpa [formatLowerHexNat, dig] using formatHexNat_step_zero lowerHexLut hq []
          · simp only [hq, ↓reduceIte]; simpa [formatLowerHexNat, dig] using formatHexNat_step_pos lowerHexLut hq []
        · obtain ⟨_, hinv⟩ := hwpos (by omega); rw [hinv]
          by_cases hq : curV.toNat / 16 = 0
          · simp only [hq, ↓reduceIte]; exact formatHexNat_step_zero lowerHexLut hq acc
          · simp only [hq, ↓reduceIte]; exact formatHexNat_step_pos lowerHexLut hq acc
      cases hnext : ((curV >>> 4#32) != 0#32)
      · have hq0 : curV.toNat / 16 = 0 := by
          have hz : curV >>> 4#32 = 0#32 := by simpa using hnext
          have h0 : (curV >>> 4#32).toNat = 0 := by rw [hz]; rfl
          omega
        have hfmt_done : formatLowerHexNat v.toNat = dig :: acc := by
          simpa [hq0] using hfmt_eq
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            change (((curV.zeroExtend 64).truncate 32 >>> 4#32) != 0#32) = false
            rw [htrunc, hnext]) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [bv64_neg_sub1]
        wp_erased_enter; wp_erased_pure
        let bufPtr : BitVec 64 := ab 0 + BitVec.ofNat 64 fuel'
        have hbuf_bnd : bufPtr.toNat + (formatLowerHexNat v.toNat).length ≤ 2 ^ 64 := by
          have hf_lt : fuel' < 2 ^ 64 := by have := (ab 0).isLt; omega
          have hbt : bufPtr.toNat = (ab 0).toNat + fuel' := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf_lt,
              Nat.mod_eq_of_lt (by omega)]
          rw [hfmt_done]; simp only [List.length_cons]; omega
        refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
          (F := ptsToUninit (ab 0) fuel' ∗ ptsToU16 valPtr vdq v) (hCallPad bufPtr) ?_ fun retVals => ?_
        · simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
          dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          have hsub4 : ab 0 + 4#64 - 4#64 = ab 0 := by bv_solve
          rw [BitVec.zero_or, bv64_neg_neg, hsub4, bv64_exit_addr (N := 4) (ab 0) written fuel' hsum]
          dsimp only [padUnpaddedV4Spec]
          have hlen_eq : (formatLowerHexNat v.toNat).length = written + 1 := by
            rw [hfmt_done]; simp only [List.length_cons]; omega
          rw [hlen_eq, hfmt_done]
          have hpure : fmtPtr = fmtPtr ∧ (1#64 : BitVec 64).truncate 32 = 1#32 ∧
              bufPtr = bufPtr ∧ BitVec.ofNat 64 (written + 1) = BitVec.ofNat 64 (written + 1) ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              bufPtr.toNat + (written + 1) ≤ 2 ^ 64 ∧
              flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32 :=
            ⟨rfl, rfl, rfl, rfl, hfa, hfb, by rw [← hlen_eq]; exact hbuf_bnd, hf21, hf23⟩
          refine Entails.trans (Q := ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full (dig :: acc) ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false ∗
              (ptsToUninit (ab 0) fuel' ∗ ptsToU16 valPtr vdq v)) ?_ ?_
          · refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                vt.recv dataPtr s false ∗
                (ptsToUninit (ab 0) fuel' ∗ ptsToU16 valPtr vdq v)) ?_
              (sepConj_mono_left _ hacc_join)
            refine Entails.trans (Q := ((ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ∗
                ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                vt.recv dataPtr s false ∗
                (ptsToUninit (ab 0) fuel' ∗ ptsToU16 valPtr vdq v)) ∗
                ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut) (by sep_perm) ?_
            exact Entails.trans (sepConj_mono_right _ (affine_elim _)) (by sep_perm)
          · exact Entails.trans (pure_sepConj_intro_left hpure (Entails.refl _)) (by sep_perm)
        · refine wpOps_nil_erased (A := arm64V4Arch) ?_
          refine wpTerm_ret_erased (A := arm64V4Arch) ?_
          simp only [arm64V4Arch_logic_entails, arm64V4Arch_logic_sepConj]
          dsimp only [padUnpaddedV4Spec]
          split
          · rename_i r0
            rw [show envGetList ([Val.int .w64 r0].reverse ++ _) [0] = [Val.int .w64 r0] from rfl]
            dsimp only [post]
            have hrec := reclaim_scratch (N := 4) (ab 0) (off := fuel')
              (formatLowerHexNat v.toNat) (by rw [hfmt_done]; simp only [List.length_cons]; omega)
              (by decide)
            refine Entails.trans (Q := (ptsToUninit (ab 0) fuel' ∗
                ptsTo bufPtr .full (formatLowerHexNat v.toNat)) ∗
                (ptsToU16 valPtr vdq v ∗
                 ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
                 ∃ₛ failed : Bool, ∃ₛ s' : σ,
                   ⌜vt.onWrite s (formatLowerHexNat v.toNat) s' failed ∧
                     r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
                   vt.recv dataPtr s' failed)) (by sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _ hrec) ?_
            refine Entails.trans (bupd_frame_r _ _) ?_
            refine bupd_mono ?_
            exact Entails.trans (pure_sepConj_intro_left hab_bnd (Entails.refl _)) (by sep_perm)
          · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left (fun h => False.elim h))
      · have hqne : curV.toNat / 16 ≠ 0 := by
          intro hq0
          have hz : curV >>> 4#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [hdiv, hq0]; rfl)
          simp [hz] at hnext
        have hfuel'_pos : 0 < fuel' := by
          cases h0 : fuel' with
          | zero =>
            subst h0
            have hlt : curV.toNat < 16 := by simpa using hcurLt
            omega
          | succ _ => exact Nat.zero_lt_succ _
        have hcur'_lt : (curV >>> 4#32).toNat < 16 ^ fuel' := by
          rw [hdiv]; have h16 : 16 ^ (fuel' + 1) = 16 ^ fuel' * 16 := Nat.pow_succ 16 fuel'; omega
        have hcur'_ne : curV >>> 4#32 ≠ 0#32 := by
          intro hz
          have h0 : (curV >>> 4#32).toNat = 0 := by rw [hz]; rfl
          omega
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by
            simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool]
            change (((curV.zeroExtend 64).truncate 32 >>> 4#32) != 0#32) = true
            rw [htrunc, hnext]) ?_
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        rw [bv64_neg_sub1, htrunc]
        refine Entails.trans (Q := ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut ∗
            ptsToUninit (ab 0) fuel' ∗
            ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full (dig :: acc) ∗
            ptsToU16 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false) ?_ ?_
        · refine Entails.trans (Q := (ptsTo (ab 0 + BitVec.ofNat 64 fuel') .full [dig] ∗
              ptsTo (ab 0 + BitVec.ofNat 64 (fuel' + 1)) .full acc) ∗
              (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut ∗
               ptsToUninit (ab 0) fuel' ∗
               ptsToU16 valPtr vdq v ∗
               ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
               vt.recv dataPtr s false)) (by sep_perm) ?_
          exact Entails.trans (sepConj_mono_left _ hacc_join) (by sep_perm)
        · exact ih (curV >>> 4#32) (written + 1) (dig :: acc) (by omega) hfuel'_pos
            (by simp [hacclen]) hcur'_lt (by omega)
            (fun _ => ⟨hcur'_ne, by rw [hdiv]; simpa [hqne] using hfmt_eq⟩)

private theorem lowerHexU16_veneers (pl : LinkPlacement)
    (hven_pad : pl.veneerAt
      rNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmtAtom.id 0x64 = none) :
    (emp : SepProp) ⊢ AtomVeneersLoaded
      rNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmtAtom pl := by
  have hall : rNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmtAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || decide (r.offset = 0x64)) = true := by
    decide +kernel
  refine atomVeneersLoaded_of_relocs (fun r hr hkind => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  have hoff : r.offset = 0x64 := by simpa [hk] using h1
  rw [hoff]; exact hven_pad

/-- Atom-level verification of `<u16 as core::fmt::LowerHex>::fmt`. -/
public theorem lower_hex_u16_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 16)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hcode_hex : ctx ⊢
      CodeAtomLoaded rNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmtAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded cst16_off80Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢
      CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_pad : pl.veneerAt
      rNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmtAtom.id 0x64 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmtAtom.id)
      ctx
      (lowerHexU16Spec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        if sym = 1 then pl.atomAddr cst16_off80AtomId
        else pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_401AtomId
      calls := fun sym cc sp =>
        sym = 0 ∧ cc = ccId_gpr 6 1 ∧
        ∃ bufPtr, sp = padUnpaddedV4Spec vt fmtPtr dataPtr fdq flags prec (formatLowerHexNat v.toNat) s bufPtr
      callsInd := fun _ _ _ => False }
  have hLower := lowerHexU16_lower_l2 (onExit := onExit) pl ctx envCtx
    (Nat.max 160 vt.stackNeed) hcode_hex
    (Entails.trans (affine_elim ctx) (lowerHexU16_veneers pl hven_pad)) rfl rfl
    (fun sig sp hSig hCall => by
      rcases hCall with ⟨_, _, bufPtr, rfl⟩
      exact ⟨rfl, padUnpaddedV4Spec_fnSpecAt vt fmtPtr dataPtr fdq flags prec
        (formatLowerHexNat v.toNat) s bufPtr hSig hsym_pad hcode_pad hcode_wp hven_wp⟩)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [Val.int .w64 vp, Val.int .w64 fp] =>
            ctx ∗
            ⌜vp = valPtr ∧ fp = fmtPtr ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
            ptsToU16 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [Val.int .w64 ret] =>
            ptsToU16 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s (formatLowerHexNat v.toNat) s' failed ∧
                ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc2_1)
    (stackNeed := 32 + Nat.max 160 vt.stackNeed) (fn := lowerHexU16_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, lowerHexU16_l2, allocaRes, allocaResAux, wpFnTerm]
  rw [sepConj_emp]
  split
  · rename_i vp fp
    refine Entails.trans (Q := ⌜(ab 0).toNat + 4 ≤ 2 ^ 64⌝ ∗
      (⌜vp = valPtr ∧ fp = fmtPtr ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        flags &&& 0x200000#32 = 0#32 ∧ flags &&& 0x800000#32 = 0#32⌝ ∗
      (ctx ∗ ptsToUninit (ab 0) 4 ∗ ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false))) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    refine pure_sepConj_elim_left fun ⟨hvp, hfp, hfa, hfb, hf21, hf23⟩ => ?_
    rw [hvp, hfp]
    have hlutPts : ctx ⊢ ⌜(pl.atomAddr cst16_off80AtomId).toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut := by
      have h1 : ctx ⊢ ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut := by
        rw [← lowerHexLut_atom_eq]
        exact Entails.trans hlut (roDataAtomLoaded_noRelocs (by decide))
      have hdup : ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut ⊢
          ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut ∗
          ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut :=
        Entails.of_eq (pers_dup _)
      refine Entails.trans h1 (Entails.trans hdup (sepConj_mono_left _ ?_))
      exact Entails.trans (ptsTo_va_bound (by decide)) (pure_elim fun h =>
        pure_intro (Nat.le_trans h (by decide)))
    refine Entails.trans (sepConj_mono_left _ hlutPts) ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hlut_bnd => ?_
    wp_erased_enter; wp_erased_pure
    refine Entails.trans (Q := ptsTo valPtr vdq (leBytes16 v) ∗
        (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut ∗
         ptsToUninit (ab 0) 4 ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false)) (by dsimp only [ptsToU16]; sep_perm) ?_
    refine wpOps_load_ptsTo_erased (A := arm64V4Arch)
      (a := valPtr) (dq := vdq) (bs := leBytes16 v)
      rfl (by simp [MemW.bytes, leBytes16]) ?_
    rw [decodeLE_w16_leBytes16]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_br_erased (A := arm64V4Arch) ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hab4 : ab 0 + 4#64 - 4#64 = ab 0 := by bv_solve
    have hze : v.zeroExtend 64 = (v.zeroExtend 32).zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
      have hv := v.isLt
      rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]
    have hsym1 : arm64V4Arch.symAddr envCtx 1 = pl.atomAddr cst16_off80AtomId := rfl
    rw [hab4, hze, hsym1]
    have hnil : (emp : SepProp) ⊢ ptsTo (ab 0 + BitVec.ofNat 64 4) .full [] :=
      Entails.of_eq (ptsTo_nil _ _).symm
    refine Entails.trans (Q := ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut ∗
        ptsToUninit (ab 0) 4 ∗ ptsTo (ab 0 + BitVec.ofNat 64 4) .full [] ∗
        ptsToU16 valPtr vdq v ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false)
      (Entails.trans (Q := emp ∗
        (ptsTo (pl.atomAddr cst16_off80AtomId) .discarded lowerHexLut ∗
         ptsToUninit (ab 0) 4 ∗ ptsToU16 valPtr vdq v ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
         vt.recv dataPtr s false)) (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hnil) (by sep_perm))) ?_
    exact lower_hex_u16_loop vt valPtr vdq v fmtPtr dataPtr fdq flags prec s envCtx ab
      (fun bp => ⟨rfl, rfl, bp, rfl⟩) hab_bnd hlut_bnd hfa hfb hf21 hf23 4 (v.zeroExtend 32) 0 []
      rfl (by decide) rfl
      (by simp [BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by have := v.isLt; omega : v.toNat < 2 ^ 32)]; exact v.isLt)
      (fun _ => ⟨rfl, rfl⟩) (by omega)
  · exact Entails.trans (by sep_perm) (pure_sepConj_elim_left (fun h => False.elim h))

end V4Proofs

#derive_fn_specs sym "_RNvXs8_NtNtCs2kXltWtc1W_4core3fmt3numjNtB7_8UpperHex3fmt"
  from upper_hex_u64_atom_ok as upper_hex_u64_sym_ok

#derive_fn_specs sym "_RNvXsE_NtNtCs2kXltWtc1W_4core3fmt3numyNtB7_8UpperHex3fmt"
  from upper_hex_u64_atom_ok as upper_hex_usize_sym_ok

#derive_fn_specs sym "_RNvXsw_NtNtCs2kXltWtc1W_4core3fmt3nummNtB7_8UpperHex3fmt"
  from upper_hex_u32_atom_ok as upper_hex_u32_sym_ok

#derive_fn_specs sym "_RNvXsm_NtNtCs2kXltWtc1W_4core3fmt3numtNtB7_8LowerHex3fmt"
  from lower_hex_u16_atom_ok as lower_hex_u16_sym_ok

end VerifiedLibraries.RustStd
