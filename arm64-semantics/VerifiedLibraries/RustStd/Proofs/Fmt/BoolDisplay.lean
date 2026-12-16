/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.StrDisplay

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.BoolDisplayV4

/-!
# `<bool as core::fmt::Display>::fmt` (`VerifiedLibraries.RustStd.Proofs.Fmt.BoolDisplay`)

ProofLib V4 verification of `rNvXsg_NtCs2kXltWtc1W_4core3fmtbNtB5_7Display3fmtAtom`
(`@[fn_spec "_RNvXsg_NtCs2kXltWtc1W_4core3fmtbNtB5_7Display3fmt"]`): loads the `bool` byte at
`valPtr` and tail-calls `Formatter::pad` with `"true"` (`4` bytes) or `"false"` (`5` bytes).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- ASCII bytes emitted by `<bool as core::fmt::Display>::fmt`: `"true"` or `"false"`. -/
@[expose] def formatBoolBytes (b : Bool) : List (BitVec 8) :=
  if b then [0x74#8, 0x72#8, 0x75#8, 0x65#8]
  else [0x66#8, 0x61#8, 0x6c#8, 0x73#8, 0x65#8]

/-- AAPCS64 contract for `<bool as core::fmt::Display>::fmt` on an unpadded `Formatter`
    (`flags &&& 0x18000000#32 = 0#32`). -/
@[expose] def displayBoolSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (b : Bool)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ) : AbiSpec where
  stackNeed := Nat.max 80 vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧
      rb.x1 = fmtPtr ∧
      fmtPtr.toNat % 8 = 0 ∧
      fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
      flags &&& 0x18000000#32 = 0#32⌝ ∗
    ptsToU8 valPtr vdq (if b then 1#8 else 0#8) ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsToU8 valPtr vdq (if b then 1#8 else 0#8) ∗
    ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s (formatBoolBytes b) s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames displayBoolSpec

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

private theorem trueLit_bytes_eq :
    cst4_off2cAtom.bytes = [0x74#8, 0x72#8, 0x75#8, 0x65#8] := by
  decide

private theorem falseLit_bytes_eq :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_469Atom.bytes =
      [0x66#8, 0x61#8, 0x6c#8, 0x73#8, 0x65#8] := by
  decide

/-- Atom-level V4 verification of `<bool as core::fmt::Display>::fmt`. -/
theorem display_bool_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ)
    (valPtr : BitVec 64) (vdq : Dfrac) (b : Bool)
    (fmtPtr dataPtr : BitVec 64) (fdq : Dfrac)
    (flags : BitVec 32) (width prec : BitVec 16) (s : σ)
    (hcode_disp : ctx ⊢
      CodeAtomLoaded rNvXsg_NtCs2kXltWtc1W_4core3fmtbNtB5_7Display3fmtAtom pl)
    (htrue : ctx ⊢ RODataAtomLoaded cst4_off2cAtom pl)
    (hfalse : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_469Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id)
    (hcode_pad : ctx ⊢
      CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl)
    (hven_true : pl.veneerAt
      rNvXsg_NtCs2kXltWtc1W_4core3fmtbNtB5_7Display3fmtAtom.id 0x18 = none)
    (hven_false : pl.veneerAt
      rNvXsg_NtCs2kXltWtc1W_4core3fmtbNtB5_7Display3fmtAtom.id 0x28 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsg_NtCs2kXltWtc1W_4core3fmtbNtB5_7Display3fmtAtom.id)
      ctx
      (displayBoolSpec vt valPtr vdq b fmtPtr dataPtr fdq flags width prec s) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges in
  let strPtr : BitVec 64 :=
    if b then pl.atomAddr cst4_off2cAtomId
    else pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_469AtomId
  let bs : List (BitVec 8) := formatBoolBytes b
  let padV4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [.int .w64 fp, .int .w64 sp, .int .w64 sl] =>
            ⌜fp = fmtPtr ∧ sp = strPtr ∧ sl = BitVec.ofNat 64 bs.length ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ flags &&& 0x18000000#32 = 0#32⌝ ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr .discarded bs ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] =>
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr .discarded bs ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s bs s' failed ∧
                r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym =>
        if sym == 1 then pl.atomAddr cst4_off2cAtomId
        else if sym == 2 then pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_469AtomId
        else 0#64
      calls := fun sym cc sp => sym = 0 ∧ cc = ccId_gpr 3 1 ∧ sp = padV4Spec
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [.int .w64 vp, .int .w64 fp] =>
            ctx ∗
            ⌜vp = valPtr ∧ fp = fmtPtr ∧
              fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧
              flags &&& 0x18000000#32 = 0#32⌝ ∗
            ptsToU8 valPtr vdq (if b then 1#8 else 0#8) ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s false
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0] =>
            ptsToU8 valPtr vdq (if b then 1#8 else 0#8) ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ∃ₛ failed : Bool, ∃ₛ s' : σ,
              ⌜vt.onWrite s bs s' failed ∧
                r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
              vt.recv dataPtr s' failed
        | _ => ⌜False⌝ }
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvXsg_NtCs2kXltWtc1W_4core3fmtbNtB5_7Display3fmtAtom.id)
      ctx envCtx cc2_1 (Nat.max 80 vt.stackNeed) .sysv boolDisplay_l2 := by
    simpa [Nat.zero_add] using boolDisplay_lower_l2 (onExit := onExit) pl ctx envCtx
      (Nat.max 80 vt.stackNeed) hcode_disp hven_true hven_false rfl rfl (fun sig sp hSig hCall => by
        rcases hCall with ⟨_, _, rfl⟩
        refine ⟨rfl, ?_⟩
        have hPad := formatter_pad_unpadded_sym_ok ctx hsym_pad vt fmtPtr dataPtr fdq flags width
          prec strPtr .discarded bs s hcode_pad
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
          fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := Nat.max 80 vt.stackNeed) hSig
            (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hPad)
  refine abiCallOk_intro_ctx ?_
  refine abiCallOk_of_v4_noTpidr_noAllocas (envCtx := envCtx) (cc := cc2_1)
    (stackNeed := Nat.max 80 vt.stackNeed) (fn := boolDisplay_l2) (v4Spec := v4Spec)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  dsimp only [v4Spec, wpFnTerm]
  split
  · rename_i vp fp
    refine Entails.trans (Q := ⌜vp = valPtr ∧ fp = fmtPtr ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ flags &&& 0x18000000#32 = 0#32⌝ ∗
        (ctx ∗ ptsToU8 valPtr vdq (if b then 1#8 else 0#8) ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr s false)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hvp, hfp, hfa, hfb, hfl⟩ => ?_
    rw [hvp, hfp]
    have hro : ctx ⊢ ⌜strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo strPtr .discarded bs := by
      cases b
      · have hpts : ctx ⊢ ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_469Atom.id)
            .discarded [0x66#8, 0x61#8, 0x6c#8, 0x73#8, 0x65#8] := by
          rw [← falseLit_bytes_eq]
          exact Entails.trans hfalse (roDataAtomLoaded_noRelocs (by decide))
        have hbnd : ctx ⊢ ⌜(pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_469Atom.id).toNat + 5 ≤ 2 ^ 64⌝ :=
          Entails.trans hfalse (Entails.trans (roDataAtomLoaded_bounds _ pl)
            (pure_elim fun h => pure_intro (by
              have hsz : lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_469Atom.size = 5 := by decide
              have h2 := h.2; rw [hsz] at h2; omega)))
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) ?_
        exact sepConj_mono hbnd hpts
      · have hpts : ctx ⊢ ptsTo (pl.atomAddr cst4_off2cAtom.id)
            .discarded [0x74#8, 0x72#8, 0x75#8, 0x65#8] := by
          rw [← trueLit_bytes_eq]
          exact Entails.trans htrue (roDataAtomLoaded_noRelocs (by decide))
        have hbnd : ctx ⊢ ⌜(pl.atomAddr cst4_off2cAtom.id).toNat + 4 ≤ 2 ^ 64⌝ :=
          Entails.trans htrue (Entails.trans (roDataAtomLoaded_bounds _ pl)
            (pure_elim fun h => pure_intro (by
              have hsz : cst4_off2cAtom.size = 4 := by decide
              have h2 := h.2; rw [hsz] at h2; omega)))
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) ?_
        exact sepConj_mono hbnd hpts
    refine Entails.trans (sepConj_mono_left _ hro) ?_
    refine Entails.trans (Q := ⌜strPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        (ptsTo valPtr vdq [if b then 1#8 else 0#8] ∗
          ptsTo strPtr .discarded bs ∗
          ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
          vt.recv dataPtr s false)) (by dsimp only [ptsToU8]; sep_perm) ?_
    refine pure_sepConj_elim_left fun hsb => ?_
    let valBs : Bytes := [if b then 1#8 else 0#8]
    let w0 : WorldState SepProp :=
      ⟨memStateSingleImmut vdq valPtr valBs,
       ptsTo strPtr .discarded bs ∗
         ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
         vt.recv dataPtr s false⟩
    have hWs : w0.mem.WellSized := memStateSingleImmut_wellSized vdq valPtr valBs
    have hNwVal : (⟨valPtr, 1⟩ : Extent).NoWrap := by
      change valPtr.toNat + 1 ≤ 2 ^ 64; exact valPtr.isLt
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w0 ∗ emp)
      (by
        change _ ⊢ ((ptsTo valPtr vdq valBs ∗ emp) ∗
          (ptsTo strPtr .discarded bs ∗
            ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            vt.recv dataPtr s false)) ∗ emp
        sep_perm) ?_
    wp_erased_enter
    refine wpOps_cons_load_world_off_erased (oid := 0) (off := 0) rfl hNwVal hWs
      (by simp [envGet]) (by simp [MemW.bytes, valBs]) ?_
    have hLv : w0.mem.readSlice ⟨0, 0, MemW.w8.bytes⟩ = [if b then 1#8 else 0#8] := rfl
    rw [loadVal_w8_eq hLv]
    wp_erased_pure
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    cases b with
    | true =>
      refine wpTerm_condBr_false_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_
      simp only [envGetList, BitVec.zero_or]
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_tailCall_world_erased (spec := padV4Spec) (F' := ptsToU8 valPtr vdq 1#8)
        ⟨rfl, rfl, rfl⟩ ?_ ?_
      · change ((ptsTo valPtr vdq [1#8] ∗ emp) ∗
            (ptsTo strPtr .discarded [0x74#8, 0x72#8, 0x75#8, 0x65#8] ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              vt.recv dataPtr s false)) ∗ emp ⊢ _
        dsimp only [padV4Spec, ptsToU8, bs, formatBoolBytes, envGetList, envGet]
        refine Entails.trans (Q := (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr .discarded [0x74#8, 0x72#8, 0x75#8, 0x65#8] ∗ vt.recv dataPtr s false) ∗
            ptsTo valPtr vdq [1#8]) (by sep_perm) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hfa, hfb, hsb, hfl⟩ (Entails.refl _))
      · intro retVals
        dsimp only [padV4Spec, bs, formatBoolBytes]
        split
        · rename_i r0
          refine Entails.trans (Q := (ptsToU8 valPtr vdq 1#8 ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              (∃ₛ failed s', ⌜vt.onWrite s [0x74#8, 0x72#8, 0x75#8, 0x65#8] s' failed ∧
                  r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
                vt.recv dataPtr s' failed)) ∗
              ptsTo strPtr .discarded [0x74#8, 0x72#8, 0x75#8, 0x65#8]) (by sep_perm) ?_
          exact sepConj_elim_left _ _
        · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    | false =>
      refine wpTerm_condBr_true_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_
      simp only [envGetList, BitVec.zero_or]
      wp_erased_enter; wp_erased_pure
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_tailCall_world_erased (spec := padV4Spec) (F' := ptsToU8 valPtr vdq 0#8)
        ⟨rfl, rfl, rfl⟩ ?_ ?_
      · change ((ptsTo valPtr vdq [0#8] ∗ emp) ∗
            (ptsTo strPtr .discarded [0x66#8, 0x61#8, 0x6c#8, 0x73#8, 0x65#8] ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              vt.recv dataPtr s false)) ∗ emp ⊢ _
        dsimp only [padV4Spec, ptsToU8, bs, formatBoolBytes, envGetList, envGet]
        refine Entails.trans (Q := (ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
            ptsTo strPtr .discarded [0x66#8, 0x61#8, 0x6c#8, 0x73#8, 0x65#8] ∗ vt.recv dataPtr s false) ∗
            ptsTo valPtr vdq [0#8]) (by sep_perm) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hfa, hfb, hsb, hfl⟩ (Entails.refl _))
      · intro retVals
        dsimp only [padV4Spec, bs, formatBoolBytes]
        split
        · rename_i r0
          refine Entails.trans (Q := (ptsToU8 valPtr vdq 0#8 ∗
              ptsTo fmtPtr fdq (formatterBytes dataPtr vt.vtablePtr flags width prec) ∗
              (∃ₛ failed s', ⌜vt.onWrite s [0x66#8, 0x61#8, 0x6c#8, 0x73#8, 0x65#8] s' failed ∧
                  r0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
                vt.recv dataPtr s' failed)) ∗
              ptsTo strPtr .discarded [0x66#8, 0x61#8, 0x6c#8, 0x73#8, 0x65#8]) (by sep_perm) ?_
          exact sepConj_elim_left _ _
        · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  · exact pure_elim False.elim

#derive_fn_specs sym "_RNvXsg_NtCs2kXltWtc1W_4core3fmtbNtB5_7Display3fmt"
  from display_bool_atom_ok as display_bool_sym_ok

end VerifiedLibraries.RustStd

end
