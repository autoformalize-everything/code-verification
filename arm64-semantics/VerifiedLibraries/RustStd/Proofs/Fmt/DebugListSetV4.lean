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
public import VerifiedLibraries.RustStd.Generated.Fmt.DebugListSetV4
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

public section

end

public section

end

private theorem debugList_noTls : fnUsesTlsBase debugList_l1 = false := by
  decide +kernel

private theorem debugList_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter10debug_listAtom debugList_hints pl := by
  have hall : rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter10debug_listAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !debugList_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs (fun r hr hkind hlive => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hbMem, hbLive, hlo, hhi⟩
  have hany : debugList_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbLive, hlo, hhi]⟩
  simp [hk, hany] at h1

private theorem debugSet_noTls : fnUsesTlsBase debugSet_l1 = false := by
  decide +kernel

private theorem debugSet_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_setAtom debugSet_hints pl := by
  have hall : rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_setAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !debugSet_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs (fun r hr hkind hlive => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hbMem, hbLive, hlo, hhi⟩
  have hany : debugSet_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbLive, hlo, hhi]⟩
  simp [hk, hany] at h1

private theorem debugSetEntry_noTls : fnUsesTlsBase debugSetEntry_l1 = false := by
  decide +kernel

private theorem debugSetEntry_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet5entryAtom debugSetEntry_hints pl := by
  have hall : rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet5entryAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !debugSetEntry_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs (fun r hr hkind hlive => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hbMem, hbLive, hlo, hhi⟩
  have hany : debugSetEntry_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbLive, hlo, hhi]⟩
  simp [hk, hany] at h1

private theorem debugListFinish_noTls : fnUsesTlsBase debugListFinish_l1 = false := by
  decide +kernel

private theorem debugListFinish_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded rNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList6finishAtom debugListFinish_hints pl := by
  have hall : rNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList6finishAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !debugListFinish_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs (fun r hr hkind hlive => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hbMem, hbLive, hlo, hhi⟩
  have hany : debugListFinish_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbLive, hlo, hhi]⟩
  simp [hk, hany] at h1

private theorem debugSetFinish_noTls : fnUsesTlsBase debugSetFinish_l1 = false := by
  decide +kernel

private theorem debugSetFinish_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet6finishAtom debugSetFinish_hints pl := by
  have hall : rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet6finishAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !debugSetFinish_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs (fun r hr hkind hlive => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hbMem, hbLive, hlo, hhi⟩
  have hany : debugSetFinish_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbLive, hlo, hhi]⟩
  simp [hk, hany] at h1

public section

theorem debugList_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter10debug_listAtom pl)
    (hData : envCtx.symAddr 0 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_207AtomId)
    (hCallsInd : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter10debug_listAtom.id)
      ctx envCtx ccSret1 (32 + indStack) .sysv debugList_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter10debug_listAtom debugList_hints pl :=
    Entails.trans (affine_elim ctx) (debugList_liveVeneers pl)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter10debug_listAtom pl ctx rustStdCallConvTable ccSret1 debugList_hints debugList_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) debugList_noTls hCode hVen
    debugList_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun desc hMem => by
      simp only [debugList_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_207AtomId] using hData)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [debugList_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCallsInd sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      debugList_l2 debugList_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      debugList_l1 debugList_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) debugList_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := debugList_l1) rfl
    (affine_elim ctx) hRef hL1

theorem debugSet_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_setAtom pl)
    (hData : envCtx.symAddr 0 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_206AtomId)
    (hCallsInd : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_setAtom.id)
      ctx envCtx ccSret1 (32 + indStack) .sysv debugSet_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_setAtom debugSet_hints pl :=
    Entails.trans (affine_elim ctx) (debugSet_liveVeneers pl)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_setAtom pl ctx rustStdCallConvTable ccSret1 debugSet_hints debugSet_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) debugSet_noTls hCode hVen
    debugSet_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun desc hMem => by
      simp only [debugSet_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_206AtomId] using hData)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [debugSet_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCallsInd sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      debugSet_l2 debugSet_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      debugSet_l1 debugSet_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) debugSet_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := debugSet_l1) rfl
    (affine_elim ctx) hRef hL1

theorem debugSetEntry_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet5entryAtom pl)
    (hComma : envCtx.symAddr 0 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_35AtomId)
    (hWriteStr : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hFmt : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 2 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet5entryAtom.id)
      ctx envCtx cc3_1 (128 + indStack) .sysv debugSetEntry_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet5entryAtom debugSetEntry_hints pl :=
    Entails.trans (affine_elim ctx) (debugSetEntry_liveVeneers pl)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet5entryAtom pl ctx
    rustStdCallConvTable cc3_1 debugSetEntry_hints debugSetEntry_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) debugSetEntry_noTls hCode hVen
    debugSetEntry_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun desc hMem => by
      simp only [debugSetEntry_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_35AtomId] using hComma)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [debugSetEntry_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · have hcc : calleeCc = cc3_1 := by
          simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc
        exact hWriteStr sig fnPtr spec hSig hInd
      · have hcc : calleeCc = cc2_1 := by
          simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc
        exact hFmt sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      debugSetEntry_l2 debugSetEntry_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      debugSetEntry_l1 debugSetEntry_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) debugSetEntry_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := debugSetEntry_l1) rfl
    (affine_elim ctx) hRef hL1

theorem debugListFinish_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList6finishAtom pl)
    (hData : envCtx.symAddr 0 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_63AtomId)
    (hCallsInd : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList6finishAtom.id)
      ctx envCtx cc1_1 (32 + indStack) .sysv debugListFinish_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList6finishAtom debugListFinish_hints pl :=
    Entails.trans (affine_elim ctx) (debugListFinish_liveVeneers pl)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMs5_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_9DebugList6finishAtom pl ctx rustStdCallConvTable cc1_1 debugListFinish_hints debugListFinish_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) debugListFinish_noTls hCode hVen
    debugListFinish_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun desc hMem => by
      simp only [debugListFinish_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_63AtomId] using hData)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [debugListFinish_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCallsInd sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      debugListFinish_l2 debugListFinish_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      debugListFinish_l1 debugListFinish_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) debugListFinish_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := debugListFinish_l1) rfl
    (affine_elim ctx) hRef hL1

theorem debugSetFinish_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet6finishAtom pl)
    (hData : envCtx.symAddr 0 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_54AtomId)
    (hCallsInd : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet6finishAtom.id)
      ctx envCtx cc1_1 (32 + indStack) .sysv debugSetFinish_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet6finishAtom debugSetFinish_hints pl :=
    Entails.trans (affine_elim ctx) (debugSetFinish_liveVeneers pl)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMs4_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugSet6finishAtom pl ctx rustStdCallConvTable cc1_1 debugSetFinish_hints debugSetFinish_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) debugSetFinish_noTls hCode hVen
    debugSetFinish_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun desc hMem => by
      simp only [debugSetFinish_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_54AtomId] using hData)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [debugSetFinish_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCallsInd sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      debugSetFinish_l2 debugSetFinish_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      debugSetFinish_l1 debugSetFinish_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) debugSetFinish_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := debugSetFinish_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
