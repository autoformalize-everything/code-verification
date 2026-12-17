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
public import VerifiedLibraries.RustStd.Generated.Fmt.DebugMapCoreV4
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

private theorem debugMap_noTls : fnUsesTlsBase debugMap_l1 = false := by
  decide +kernel

private theorem debugMap_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_mapAtom debugMap_hints pl := by
  have hall : rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_mapAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !debugMap_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs (fun r hr hkind hlive => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hbMem, hbLive, hlo, hhi⟩
  have hany : debugMap_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbLive, hlo, hhi]⟩
  simp [hk, hany] at h1

private theorem debugMapValue_noTls : fnUsesTlsBase debugMapValue_l1 = false := by
  decide +kernel

private theorem debugMapValue_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5valueAtom debugMapValue_hints pl := by
  have hall : rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5valueAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !debugMapValue_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs (fun r hr hkind hlive => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hbMem, hbLive, hlo, hhi⟩
  have hany : debugMapValue_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbLive, hlo, hhi]⟩
  simp [hk, hany] at h1

private theorem debugMapFinish_noTls : fnUsesTlsBase debugMapFinish_l1 = false := by
  decide +kernel

private theorem debugMapFinish_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finishAtom debugMapFinish_hints pl := by
  have hall : rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finishAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !debugMapFinish_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs (fun r hr hkind hlive => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hbMem, hbLive, hlo, hhi⟩
  have hany : debugMapFinish_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbLive, hlo, hhi]⟩
  simp [hk, hany] at h1

public section

theorem debugMap_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_mapAtom pl)
    (hData : envCtx.symAddr 0 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_206AtomId)
    (hCallsInd : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_mapAtom.id)
      ctx envCtx ccSret1 (48 + indStack) .sysv debugMap_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_mapAtom debugMap_hints pl :=
    Entails.trans (affine_elim ctx) (debugMap_liveVeneers pl)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter9debug_mapAtom pl ctx rustStdCallConvTable ccSret1 debugMap_hints debugMap_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) debugMap_noTls hCode hVen
    debugMap_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun desc hMem => by
      simp only [debugMap_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_206AtomId] using hData)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [debugMap_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCallsInd sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      debugMap_l2 debugMap_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      debugMap_l1 debugMap_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) debugMap_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := debugMap_l1) rfl
    (affine_elim ctx) hRef hL1

theorem debugMapValue_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5valueAtom pl)
    (hCallsInd : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 2 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5valueAtom.id)
      ctx envCtx cc3_1 (80 + indStack) .sysv debugMapValue_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5valueAtom debugMapValue_hints pl :=
    Entails.trans (affine_elim ctx) (debugMapValue_liveVeneers pl)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5valueAtom pl ctx rustStdCallConvTable cc3_1 debugMapValue_hints debugMapValue_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) debugMapValue_noTls hCode hVen
    debugMapValue_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun _ h => by cases h)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [debugMapValue_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc2_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCallsInd sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      debugMapValue_l2 debugMapValue_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      debugMapValue_l1 debugMapValue_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) debugMapValue_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := debugMapValue_l1) rfl
    (affine_elim ctx) hRef hL1

theorem debugMapFinish_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finishAtom pl)
    (hData : envCtx.symAddr 0 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_54AtomId)
    (hCallsInd : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finishAtom.id)
      ctx envCtx cc1_1 (32 + indStack) .sysv debugMapFinish_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finishAtom debugMapFinish_hints pl :=
    Entails.trans (affine_elim ctx) (debugMapFinish_liveVeneers pl)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap6finishAtom pl ctx rustStdCallConvTable cc1_1 debugMapFinish_hints debugMapFinish_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) debugMapFinish_noTls hCode hVen
    debugMapFinish_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun desc hMem => by
      simp only [debugMapFinish_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_54AtomId] using hData)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [debugMapFinish_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCallsInd sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      debugMapFinish_l2 debugMapFinish_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      debugMapFinish_l1 debugMapFinish_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) debugMapFinish_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := debugMapFinish_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
