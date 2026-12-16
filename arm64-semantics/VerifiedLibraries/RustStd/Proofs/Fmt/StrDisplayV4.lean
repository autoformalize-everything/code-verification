/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.Fmt.StrDisplayV4
import ProofLib.Core.V4.L2.Raise

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

public section

end

public section

end

public section

end

private theorem formatterWriteStr_noTls : fnUsesTlsBase formatterWriteStr_l1 = false := by
  decide +kernel

private theorem formatterPad_noTls : fnUsesTlsBase formatterPad_l1 = false := by
  decide +kernel

private theorem formatterPad_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom formatterPad_hints pl :=
  atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => by
    exfalso
    have hnone : (rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.relocs.all fun r =>
        !((r.kind == .call26 || r.kind == .jump26) &&
          formatterPad_hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
      decide +kernel
    have h1 := List.all_eq_true.mp hnone r hr
    rcases hlive with ⟨b, hb, hnd, hle, hlt⟩
    have hany : (formatterPad_hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
      List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hle, hlt]⟩
    rcases hkind with hk | hk <;> simp [hk, hany] at h1

private theorem strDisplay_noTls : fnUsesTlsBase strDisplay_l1 = false := by
  decide +kernel

public section

theorem formatterWriteStr_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl)
    (hCallsInd : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.id)
      ctx envCtx cc3_1 (0 + indStack) .sysv formatterWriteStr_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom formatterWriteStr_hints pl :=
    Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_relocs (fun r hr => by
        have hnil : rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom.relocs = [] := by decide
        rw [hnil] at hr; cases hr))
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9write_strAtom pl ctx
    rustStdCallConvTable cc3_1 formatterWriteStr_hints formatterWriteStr_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) formatterWriteStr_noTls hCode hVen
    formatterWriteStr_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [formatterWriteStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCallsInd sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      formatterWriteStr_l2 formatterWriteStr_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      formatterWriteStr_l1 formatterWriteStr_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) formatterWriteStr_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := formatterWriteStr_l1) rfl
    (affine_elim ctx) hRef hL1

theorem formatterPad_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl)
    (hCallsInd : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom.id)
      ctx envCtx cc3_1 (80 + (indStack - 80)) .sysv formatterPad_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom formatterPad_hints pl :=
    Entails.trans (affine_elim ctx) (formatterPad_liveVeneers pl)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3padAtom pl ctx
    rustStdCallConvTable cc3_1 formatterPad_hints formatterPad_l1 envCtx
    (indStack - 80) (fun _ => 0) rfl (fun _ h => h) formatterPad_noTls hCode hVen
    formatterPad_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ => indStack)
    (fun d h hle => by
      simp only [formatterPad_hints, List.mem_cons, List.not_mem_nil, or_false] at h hle
      subst h
      simp at hle)
    (fun _ _ _ => by dsimp only [formatterPad_hints]; omega)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [formatterPad_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCallsInd sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      formatterPad_l2 formatterPad_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      formatterPad_l1 formatterPad_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) formatterPad_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := formatterPad_l1) rfl
    (affine_elim ctx) hRef hL1

theorem strDisplay_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (padStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl)
    (hVenPad : pl.veneerAt rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id 0x10 = none)
    (hPad : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 padStack .sysv = some sig →
      envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" false) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" false) 0)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.id)
      ctx envCtx cc3_1 (0 + padStack) .sysv strDisplay_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom strDisplay_hints pl :=
    Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs fun r hr _ _ => by
      have hrel : rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom.relocs =
          [{ offset := 0x10, kind := .jump26,
             target := .sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter3pad" false, addend := 0 }] := by
        decide
      rw [hrel] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact hVenPad)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNvXsi_NtCs2kXltWtc1W_4core3fmteNtB5_7Display3fmtAtom pl ctx
    rustStdCallConvTable cc3_1 strDisplay_hints strDisplay_l1 envCtx
    padStack (fun _ => padStack) rfl (fun _ h => h) strDisplay_noTls hCode hVen
    strDisplay_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [strDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hPad sig spec hSig hCall)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      strDisplay_l2 strDisplay_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      strDisplay_l1 strDisplay_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) strDisplay_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := strDisplay_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
