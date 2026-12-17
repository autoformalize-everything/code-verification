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
public import VerifiedLibraries.RustStd.Generated.Fmt.WriteCharV4
import ProofLib.Core.V4.L2.Raise

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

public section

end

public section

end

private theorem coreFmtWriteChar_noTls : fnUsesTlsBase coreFmtWriteChar_l1 = false := by
  decide +kernel

private theorem coreFmtCharDisplay_noTls : fnUsesTlsBase coreFmtCharDisplay_l1 = false := by
  decide +kernel

private theorem coreFmtCharDisplay_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded
      rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom coreFmtCharDisplay_hints pl :=
  atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => by
    exfalso
    have hnone : (rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom.relocs.all fun r =>
        !((r.kind == .call26 || r.kind == .jump26) &&
          coreFmtCharDisplay_hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
      decide +kernel
    have h1 := List.all_eq_true.mp hnone r hr
    rcases hlive with ⟨b, hb, hnd, hle, hlt⟩
    have hany : (coreFmtCharDisplay_hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
      List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hle, hlt]⟩
    rcases hkind with hk | hk <;> simp [hk, hany] at h1

public section

theorem coreFmtWriteChar_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_charAtom pl)
    (hCallsInd : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 2 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_charAtom.id)
      ctx envCtx cc2_1 (0 + indStack) .sysv coreFmtWriteChar_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_charAtom
      coreFmtWriteChar_hints pl :=
    Entails.trans (affine_elim ctx)
      (atomLiveVeneersLoaded_of_relocs (fun r hr => by
        have hnil : rNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_charAtom.relocs = [] := by decide
        rw [hnil] at hr; cases hr))
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvXsb_NtCs2kXltWtc1W_4core3fmtNtB5_9FormatterNtB5_5Write10write_charAtom pl ctx
    rustStdCallConvTable cc2_1 coreFmtWriteChar_hints coreFmtWriteChar_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) coreFmtWriteChar_noTls hCode hVen
    coreFmtWriteChar_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [coreFmtWriteChar_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc2_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCallsInd sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      coreFmtWriteChar_l2 coreFmtWriteChar_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      coreFmtWriteChar_l1 coreFmtWriteChar_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) coreFmtWriteChar_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := coreFmtWriteChar_l1) rfl
    (affine_elim ctx) hRef hL1

theorem coreFmtCharDisplay_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom pl)
    (hCallsInd : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 2 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom.id)
      ctx envCtx cc2_1 (0 + indStack) .sysv coreFmtCharDisplay_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom coreFmtCharDisplay_hints pl :=
    Entails.trans (affine_elim ctx) (coreFmtCharDisplay_liveVeneers pl)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvXsk_NtCs2kXltWtc1W_4core3fmtcNtB5_7Display3fmtAtom pl ctx
    rustStdCallConvTable cc2_1 coreFmtCharDisplay_hints coreFmtCharDisplay_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) coreFmtCharDisplay_noTls hCode hVen
    coreFmtCharDisplay_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ h => by cases h)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [coreFmtCharDisplay_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc2_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCallsInd sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      coreFmtCharDisplay_l2 coreFmtCharDisplay_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      coreFmtCharDisplay_l1 coreFmtCharDisplay_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) coreFmtCharDisplay_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := coreFmtCharDisplay_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
