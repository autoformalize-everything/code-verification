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
public import VerifiedLibraries.RustStd.Generated.Fmt.DebugMapV4
import ProofLib.Core.V4.L2.Raise

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

public section

end

public section

end

private theorem debugMapKey_noTls : fnUsesTlsBase debugMapKey_l1 = false := by
  decide +kernel

private theorem debugMapKey_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom debugMapKey_hints pl := by
  have hall : rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !debugMapKey_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs (fun r hr hkind hlive => ?_)
  have h1 := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  rcases hlive with ⟨b, hbMem, hbLive, hlo, hhi⟩
  have hany : debugMapKey_hints.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
    List.any_eq_true.mpr ⟨b, hbMem, by simp [hbLive, hlo, hhi]⟩
  simp [hk, hany] at h1

private theorem debugMapEntry_noTls : fnUsesTlsBase debugMapEntry_l1 = false := by
  decide +kernel

public section

theorem debugMapKey_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (indStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom pl)
    (hComma : envCtx.symAddr 0 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_35AtomId)
    (hColon : envCtx.symAddr 1 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_36AtomId)
    (hWriteStr : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hFmt : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 indStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 2 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom.id)
      ctx envCtx cc3_1 (112 + indStack) .sysv debugMapKey_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom debugMapKey_hints pl :=
    Entails.trans (affine_elim ctx) (debugMapKey_liveVeneers pl)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3keyAtom pl ctx
    rustStdCallConvTable cc3_1 debugMapKey_hints debugMapKey_l1 envCtx
    indStack (fun _ => 0) rfl (fun _ h => h) debugMapKey_noTls hCode hVen
    debugMapKey_cert1
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun desc hMem => by
      simp only [debugMapKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_35AtomId] using hComma
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_36AtomId] using hColon)
    (fun _ => indStack)
    (fun _ _ _ => Nat.le_refl _) (fun _ _ _ => Nat.le_add_left _ _)
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [debugMapKey_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · have hcc : calleeCc = cc3_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hWriteStr sig fnPtr spec hSig hInd
      · have hcc : calleeCc = cc2_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hFmt sig fnPtr spec hSig hInd
      · have hcc : calleeCc = cc3_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hWriteStr sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      debugMapKey_l2 debugMapKey_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      debugMapKey_l1 debugMapKey_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) debugMapKey_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := debugMapKey_l1) rfl
    (affine_elim ctx) hRef hL1

theorem debugMapEntry_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (calleeMaxStack keyStack valStack : Nat)
    (hKeyLe : keyStack ≤ calleeMaxStack) (hValLe : valStack ≤ calleeMaxStack)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5entryAtom pl)
    (hVenKey : pl.veneerAt
      rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5entryAtom.id 0x20 = none)
    (hKey : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 keyStack .sysv = some sig →
      envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3key" false) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap3key" false) 0)
        (V4CallSpec.toCallSpec sig spec)))
    (hVal : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 valStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 2 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5entryAtom.id)
      ctx envCtx cc5_1 (96 + calleeMaxStack) .sysv debugMapEntry_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5entryAtom debugMapEntry_hints pl := by
    have hall : rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5entryAtom.relocs.all (fun r =>
        !(r.kind == .call26 || r.kind == .jump26) ||
        decide (r.offset = 0x20) ||
        !debugMapEntry_hints.blocks.any (fun b =>
          !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
      decide +kernel
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs (fun r hr hkind hlive => ?_))
    have h1 := List.all_eq_true.mp hall r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hkind with h | h <;> simp [h]
    rcases hlive with ⟨b, hbMem, hbLive, hlo, hhi⟩
    have hany : debugMapEntry_hints.blocks.any (fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
      List.any_eq_true.mpr ⟨b, hbMem, by simp [hbLive, hlo, hhi]⟩
    have hoff : r.offset = 0x20 := by simpa [hk, hany] using h1
    rw [hoff]
    exact hVenKey
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMs6_NtNtCs2kXltWtc1W_4core3fmt8buildersNtB5_8DebugMap5entryAtom pl ctx
    rustStdCallConvTable cc5_1 debugMapEntry_hints debugMapEntry_l1 envCtx
    calleeMaxStack (fun _ => keyStack) rfl (fun _ h => h) debugMapEntry_noTls hCode hVen
    debugMapEntry_cert1
    (fun _ _ _ => hKeyLe) (fun _ _ _ => Nat.le_trans hKeyLe (Nat.le_add_left _ _))
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [debugMapEntry_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hKey sig spec hSig hCall)
    (fun _ h => by cases h)
    (fun _ => valStack)
    (fun _ _ _ => hValLe) (fun _ _ _ => Nat.le_trans hValLe (Nat.le_add_left _ _))
    (fun desc calleeCc sig fnPtr spec hMem hCc hSig hInd => by
      simp only [debugMapEntry_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc2_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hVal sig fnPtr spec hSig hInd)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      debugMapEntry_l2 debugMapEntry_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      debugMapEntry_l1 debugMapEntry_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) debugMapEntry_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := debugMapEntry_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
