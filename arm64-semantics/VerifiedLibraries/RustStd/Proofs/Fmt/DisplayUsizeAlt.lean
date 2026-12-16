/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix
public import VerifiedLibraries.RustStd.Proofs.Fmt.PadIntegralAlt
public import VerifiedLibraries.RustStd.Proofs.Pure.Decimal

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.FmtInnerU64
import VerifiedLibraries.RustStd.Proofs.Fmt.DisplayUsizeV4

/-!
# `<usize / u64 as core::fmt::Display>::fmt` With Arbitrary `ALTERNATE` Flag (`{:#}`)

ProofLib V4 port extending `VerifiedLibraries.RustStd.Proofs.Fmt.DisplayUsize` to drop the
`flags &&& 0x800000#32 = 0#32` (`ALTERNATE = 0`) precondition by delegating to
`pad_integral_alt_sym_ok` under `EmptyWriteNeutral vt.onWrite s (formatDecimalNat v.toNat)`.

Provides both AAPCS64 V1 (`AbiCallOk` against `displayU64AltSpec`) and V2 (`FnSpecAt` against
`displayU64AltCallSpec`) contracts for both `<usize as Display>::fmt` and `<u64 as Display>::fmt`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

public section

/-- AAPCS64 contract for `<usize / u64 as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`SIGN_PLUS` bit 21 = 0, `width = 0#16`), supporting both `ALTERNATE = 0` and `ALTERNATE = 1`. -/
@[expose] def displayU64AltSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AbiSpec where
  stackNeed := 80 + (112 + Nat.max 48 vt.stackNeed)
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      valPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x200000#32 = 0#32⌝ ∗
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU64 valPtr vdq v ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

/-- V2 `CallSpec` for `<usize / u64 as core::fmt::Display>::fmt` matching `displayU64AltSpec`. -/
@[expose] def displayU64AltCallSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16)
    (s : σ) : AtomSep.ABI.V2.CallSpec :=
  .fn2 (stackNeed := 80 + (112 + Nat.max 48 vt.stackNeed))
    (pre := fun vp fp =>
      ⌜vp = valPtr ∧ fp = fmtPtr ∧
        valPtr.toNat % 8 = 0 ∧
        fmtPtr.toNat % 8 = 0 ∧
        fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        flags &&& 0x200000#32 = 0#32⌝ ∗
      ptsToU64 valPtr vdq v ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      vt.recv dataPtr s false)
    (post := fun _ _ ret =>
      ptsToU64 valPtr vdq v ∗
      ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
      ∃ₛ failed : Bool, ∃ₛ s' : σ,
        ⌜vt.onWrite s (formatDecimalNat v.toNat) s' failed ∧
          ret.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed)

end

#derive_abi_frames displayU64AltSpec

/-! ## Private Helpers -/

private theorem sub_twenty_sub_len {L : Nat} (hL : L ≤ 20) :
    20#64 - BitVec.ofNat 64 (20 - L) = BitVec.ofNat 64 L := by
  have hsum : BitVec.ofNat 64 (20 - L) + BitVec.ofNat 64 L = 20#64 := by
    rw [← BitVec.ofNat_add, show (20 - L) + L = 20 by omega]
  rw [← hsum, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem reclaim_scratch20 (s : BitVec 64) {off : Nat} (bs : List (BitVec 8))
    (hsum : off + bs.length = 20) :
    (ptsToUninit s off ∗ ptsTo (s + BitVec.ofNat 64 off) .full bs) ⊢ |==> ptsToUninit s 20 := by
  refine Entails.trans (sepConj_mono_right _ (ptsTo_uninit_of_full _ bs)) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  rw [← ptsToUninit_add (by omega : off + bs.length ≤ 2 ^ 64), hsum]
  exact Entails.refl _

/-! ## Atom, Symbol, & V2 `FnSpecAt` Contracts -/

public section

/-- Atom-level V4 verification of `<usize / u64 as core::fmt::Display>::fmt` supporting both
    `ALTERNATE = 0` and `ALTERNATE = 1`. -/
theorem display_u64_alt_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hEmpty : flags &&& 0x800000#32 ≠ 0#32 →
      EmptyWriteNeutral vt.onWrite s (formatDecimalNat v.toNat))
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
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
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
      ctx
      (displayU64AltSpec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
  let digits := formatDecimalNat v.toNat
  let off := 20 - digits.length
  let innerV4Spec (bufPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
            ⌜x0 = v ∧ x1 = bufPtr ∧ x2 = 20#64 ∧ bufPtr.toNat + 20 ≤ 2 ^ 64⌝ ∗
            ptsToUninit bufPtr 20
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] =>
            ⌜r0 = BitVec.ofNat 64 off⌝ ∗
            ptsToUninit bufPtr off ∗
            ptsTo (bufPtr + BitVec.ofNat 64 off) .full digits
        | _ => ⌜False⌝ }
  let padV4Spec (digPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 6 1
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 _, .int .w64 x3, .int .w64 x4, .int .w64 x5] =>
            ⌜x0 = fmtPtr ∧ x1.truncate 32 = 1#32 ∧ x3 = 0#64 ∧
              x4 = digPtr ∧ x5 = BitVec.ofNat 64 digits.length ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              digPtr.toNat + digits.length ≤ 2 ^ 64 ∧
              flags &&& 0x200000#32 = 0#32⌝ ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ptsTo digPtr .full digits ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ptsTo digPtr .full digits ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s digits s' failed ∧
                r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc sp =>
        (sym = 0 ∧ cc = ccId_gpr 3 1 ∧ ∃ bufPtr, sp = innerV4Spec bufPtr) ∨
        (sym = 1 ∧ cc = ccId_gpr 6 1 ∧ ∃ digPtr, sp = padV4Spec digPtr)
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [.int .w64 vp, .int .w64 fp] =>
            ⌜vp = valPtr ∧ fp = fmtPtr ∧
              valPtr.toNat % 8 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧
              fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              flags &&& 0x200000#32 = 0#32⌝ ∗
            ptsToU64 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] =>
            ptsToU64 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s digits s' failed ∧
                r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  have h16 : 16 ≤ 112 + Nat.max 48 vt.stackNeed := by omega
  have hLower := displayUsize_lower_l2 (onExit := onExit) pl ctx envCtx
    (112 + Nat.max 48 vt.stackNeed) h16 hcode_disp hven_inner hven_pad
    (fun sig sp hSig hCall => by
      rcases hCall with ⟨_, _, bufPtr, rfl⟩ | ⟨h0, _⟩
      · have hInner := fmt_inner_atom_ok onExit pl ctx v bufPtr hcode_inner hlut
        exact fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 16) hSig (Nat.le_refl _)
          (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hInner
      · exact nomatch h0)
    (fun sig sp hSig hCall => by
      rcases hCall with ⟨h0, _⟩ | ⟨_, _, digPtr, rfl⟩
      · exact nomatch h0
      · refine ⟨rfl, ?_⟩
        have hPad := pad_integral_alt_sym_ok onExit pl ctx vt fmtPtr dataPtr fdq flags prec
          digPtr .full digits s hEmpty hsym_pad hcode_pad hcode_wp hven_wp
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
          fnSpecAt_of_abiCallOk_v4 (cc := cc6_1) (stackNeed := 112 + Nat.max 48 vt.stackNeed) hSig
            (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hPad)
  refine abiCallOk_of_v4_noTpidr (envCtx := envCtx) (cc := cc2_1)
    (stackNeed := 80 + (112 + Nat.max 48 vt.stackNeed)) (fn := displayUsize_l2) (v4Spec := v4Spec)
    (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec]
  have hAll : allocaRes displayUsize_l2.allocas ab =
      (⌜(ab 0).toNat + 20 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 20) := by
    dsimp only [allocaRes, allocaResAux, displayUsize_l2]
    rw [sepConj_emp]
  rw [hAll]
  split
  · rename_i vp fp
    refine Entails.trans (Q := ⌜vp = valPtr ∧ fp = fmtPtr ∧
        valPtr.toNat % 8 = 0 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
        flags &&& 0x200000#32 = 0#32⌝ ∗
        (⌜(ab 0).toNat + 20 ≤ 2 ^ 64⌝ ∗
          (ptsTo valPtr vdq (leBytes64 v) ∗ ptsToUninit (ab 0) 20 ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false))) (by dsimp only [ptsToU64]; sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hvp, hfp, hva, hfa, hfb, hf21⟩ => ?_
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    rw [hvp, hfp]
    have hlen1 : 1 ≤ digits.length := (Pure.formatDecimalNat_u64_length v.isLt).1
    have hlen20 : digits.length ≤ 20 := (Pure.formatDecimalNat_u64_length v.isLt).2
    have hValNw : valPtr.toNat + 8 ≤ 2 ^ 64 := by have := valPtr.isLt; omega
    let mem0 := memStateSingleImmut vdq valPtr (leBytes64 v)
    let world0 : WorldState SepProp :=
      { mem := mem0
        user := ptsToUninit (ab 0) 20 ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
          vt.recv dataPtr s false }
    have hWs0 : mem0.WellSized := memStateSingleImmut_wellSized vdq valPtr (leBytes64 v)
    have hLoadVal : mem0.loadVal .w64 ⟨0, 0, 8⟩ = .int .w64 v := by
      refine loadVal_w64_eq ?_
      simp [mem0, memStateSingleImmut, memStateOfEntries, MemState.readSlice, leBytes64]
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
      (by
        change _ ⊢ ((ptsTo valPtr vdq (leBytes64 v) ∗ emp) ∗
          (ptsToUninit (ab 0) 20 ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)) ∗ emp
        sep_perm) ?_
    wp_erased_steps
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
      (oid := 0) (off := 0) rfl hValNw hWs0 (by simp) (by change 0 + 8 ≤ 8; decide) ?_
    rw [hLoadVal]
    wp_erased_steps
    refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world0)
      (spec := innerV4Spec (ab 0))
      (F' := Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
        ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
        vt.recv dataPtr s false)
      (Or.inl ⟨rfl, rfl, ab 0, rfl⟩)
      (by
        dsimp only [innerV4Spec]
        change (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
          (ptsToUninit (ab 0) 20 ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)) ∗ emp ⊢ _
        refine Entails.trans (Q := ptsToUninit (ab 0) 20 ∗
            (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false)) (by sep_perm) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left (by simp [hab_bnd]) (Entails.refl _)))
      fun retVals0 => ?_
    dsimp only [innerV4Spec]
    split
    · rename_i r0
      refine Entails.trans (Q := ⌜r0 = BitVec.ofNat 64 off⌝ ∗
          (ptsToUninit (ab 0) off ∗ ptsTo (ab 0 + BitVec.ofNat 64 off) .full digits ∗
            Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hr0 => ?_
      rw [hr0]
      wp_erased_steps
      have hdig_bnd : (ab 0 + BitVec.ofNat 64 off).toNat + digits.length ≤ 2 ^ 64 := by
        have hoff_lt : off < 2 ^ 64 := by change 20 - digits.length < 18446744073709551616; omega
        have hadd : (ab 0 + BitVec.ofNat 64 off).toNat = (ab 0).toNat + off := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
            Nat.mod_eq_of_lt (by change (ab 0).toNat + (20 - digits.length) < 2 ^ 64; omega)]
        omega
      let digPtr := ab 0 + BitVec.ofNat 64 off
      let world1 : WorldState SepProp :=
        { mem := mem0
          user := ptsToUninit (ab 0) off ∗ ptsTo digPtr .full digits ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            vt.recv dataPtr s false }
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world1 ∗ emp)
        (by
          change _ ⊢ (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
            (ptsToUninit (ab 0) off ∗ ptsTo digPtr .full digits ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false)) ∗ emp
          sep_perm) ?_
      refine wpOps_cons_call_world_sep_erased (stSpec := shallowStateOfSep) (world := world1)
        (spec := padV4Spec digPtr)
        (F' := Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ ptsToUninit (ab 0) off)
        (Or.inr ⟨rfl, rfl, digPtr, rfl⟩)
        (by
          dsimp only [padV4Spec]
          change (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
            (ptsToUninit (ab 0) off ∗ ptsTo digPtr .full digits ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              vt.recv dataPtr s false)) ∗ emp ⊢ _
          refine Entails.trans (Q := (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              ptsTo digPtr .full digits ∗ vt.recv dataPtr s false) ∗
              (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ ptsToUninit (ab 0) off)) (by sep_perm) ?_
          exact sepConj_mono_left _ (pure_sepConj_intro_left
            (by
              change (0#64 ||| (0#64 ||| fmtPtr)) = fmtPtr ∧
                (1#64 : BitVec 64).truncate 32 = 1#32 ∧ (0#64 : BitVec 64) = 0#64 ∧
                (ab 0 + BitVec.ofNat 64 off) = digPtr ∧
                (20#64 - BitVec.ofNat 64 off) = BitVec.ofNat 64 digits.length ∧
                fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
                digPtr.toNat + digits.length ≤ 2 ^ 64 ∧
                flags &&& 0x200000#32 = 0#32
              exact ⟨by simp [BitVec.zero_or], rfl, rfl, rfl,
                sub_twenty_sub_len hlen20, hfa, hfb, hdig_bnd, hf21⟩)
            (Entails.refl _)))
        fun retVals1 => ?_
      dsimp only [padV4Spec]
      split
      · rename_i r1
        wp_erased_steps
        change _ ⊢ |==> ((⌜(ab 0).toNat + 20 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 20) ∗
          (ptsToU64 valPtr vdq v ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
            ∃ₛ failed s', ⌜vt.onWrite s digits s' failed ∧
                r1.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed))
        refine Entails.trans (Q := (ptsToUninit (ab 0) off ∗ ptsTo digPtr .full digits) ∗
            (ptsToU64 valPtr vdq v ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags 0#16 prec) ∗
              ∃ₛ failed s', ⌜vt.onWrite s digits s' failed ∧
                  r1.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
                vt.recv dataPtr s' failed))
          (by
            change _ ⊢ _
            rw [memStateSingleImmut_interp_eq]
            dsimp only [ptsToU64]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _
          (reclaim_scratch20 (ab 0) digits (by omega))) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine bupd_mono ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left hab_bnd (Entails.refl _))
      · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  · exact pure_sepConj_elim_left False.elim

/-- Symbol-level `AbiCallOk` for `<usize as core::fmt::Display>::fmt`
    (`_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt`)
    supporting both `ALTERNATE = 0` and `ALTERNATE = 1`. -/
theorem display_usize_alt_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hEmpty : flags &&& 0x800000#32 ≠ 0#32 →
      EmptyWriteNeutral vt.onWrite s (formatDecimalNat v.toNat))
    (hsym : pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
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
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt")
      ctx
      (displayU64AltSpec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact display_u64_alt_atom_ok onExit pl ctx vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
    hEmpty hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp hven_inner hven_pad hven_wp

/-- Symbol-level `AbiCallOk` for `<u64 as core::fmt::Display>::fmt`
    (`_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt`)
    supporting both `ALTERNATE = 0` and `ALTERNATE = 1`. -/
theorem display_u64_alt_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hEmpty : flags &&& 0x800000#32 ≠ 0#32 →
      EmptyWriteNeutral vt.onWrite s (formatDecimalNat v.toNat))
    (hsym : pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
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
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt")
      ctx
      (displayU64AltSpec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  rw [hsym]
  exact display_u64_alt_atom_ok onExit pl ctx vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
    hEmpty hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp hven_inner hven_pad hven_wp

/-- V2 `FnSpecAt` verification for `<usize as core::fmt::Display>::fmt`
    (`_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt`)
    against `displayU64AltCallSpec`. -/
theorem display_usize_alt_fn_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hEmpty : flags &&& 0x800000#32 ≠ 0#32 →
      EmptyWriteNeutral vt.onWrite s (formatDecimalNat v.toNat))
    (hsym : pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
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
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt")
      (displayU64AltCallSpec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  exact AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_conseq
    (spec := displayU64AltCallSpec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s)
    (Nat.le_refl _)
    (fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
    (display_usize_alt_sym_ok onExit pl ctx vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
      hEmpty hsym hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp
      hven_inner hven_pad hven_wp)

/-- V2 `FnSpecAt` verification for `<u64 as core::fmt::Display>::fmt`
    (`_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt`)
    against `displayU64AltCallSpec`. -/
theorem display_u64_alt_fn_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac) (flags : BitVec 32) (prec : BitVec 16) (s : σ)
    (hEmpty : flags &&& 0x800000#32 ≠ 0#32 →
      EmptyWriteNeutral vt.onWrite s (formatDecimalNat v.toNat))
    (hsym : pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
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
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt")
      (displayU64AltCallSpec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s) := by
  exact AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_conseq
    (spec := displayU64AltCallSpec vt valPtr vdq v fmtPtr dataPtr fdq flags prec s)
    (Nat.le_refl _)
    (fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
    (display_u64_alt_sym_ok onExit pl ctx vt valPtr vdq v fmtPtr dataPtr fdq flags prec s
      hEmpty hsym hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp
      hven_inner hven_pad hven_wp)

end

end VerifiedLibraries.RustStd
