/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Generated.Rt.CleanupV4

import ProofLib.Core.V4.L2.Raise
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Certificates for `Cleanup` (`CleanupV4`)

Certifies L0→L1 (`checkArm64Atom`) and L1→L2 (`checkRaise`) lowering for:
- `rtCleanupVtableShimAtom` (`40` B, `32` B frame, 1 local 8-byte alloca → `rtCleanupClosureAtom`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open AsmCore Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.V4.Tactics ProofLib.Arm64.V4

private theorem cleanup_ctx_entails_emp (ctx : SepProp) [SepPersistent ctx] : ctx ⊢ emp :=
  affine_elim ctx

public section

theorem rtCleanupVtableShim_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (closureStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom pl)
    (hVen : pl.veneerAt
      rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom.id 0x18 = none)
    (hCall : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 1 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtomId)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 closureStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom.id)
      ctx envCtx cc1_0 (32 + closureStack) .sysv
      (FrameChunksAbLayout 32 [.pad 8, .localAlloca 0 8, .saved, .saved])
      rtCleanupVtableShim_l2 := by
  have hVenLoaded : ctx ⊢ AtomLiveVeneersLoaded
      rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom
      rtCleanupVtableShim_hints pl :=
    Entails.trans (cleanup_ctx_entails_emp ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hmem hk _ => by
        have hoff : r.offset = 0x18 :=
          (by decide : ∀ r ∈ rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x18) r hmem hk
        rw [hoff]; exact hVen)
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom
    pl ctx rustStdCallConvTable cc1_0 rtCleanupVtableShim_hints rtCleanupVtableShim_l1
    envCtx closureStack (fun _ => closureStack)
    rfl (fun l hl => hl) (by decide) hCode hVenLoaded rtCleanupVtableShim_cert1
    (fun _ _ => Nat.le_refl closureStack)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      have hdesc : desc = {
          sym := 0,
          target := .atom rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtomId 0,
          addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv } := by
        simpa [rtCleanupVtableShim_hints,
          rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtomId] using hmem
      subst hdesc
      have hcc' : calleeCc = cc1_0 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
      subst hcc'
      have hsig' : sig = CallSig.c 1 0 closureStack .sysv := by simpa using hsig.symm
      subst hsig'
      refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCall spec hcall)
    (by intro desc hmem; simp [rtCleanupVtableShim_hints] at hmem)
    (fun d => d.stackNeed)
    (by intro desc hmem; simp [rtCleanupVtableShim_hints] at hmem)
    (by intro desc _ _ _ _ hmem; simp [rtCleanupVtableShim_hints] at hmem)
    (by intro desc hmem; simp [rtCleanupVtableShim_hints] at hmem)
    (by intro desc hmem; simp [rtCleanupVtableShim_hints] at hmem)
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines rfl (cleanup_ctx_entails_emp ctx)
    (checkRaise_sound_term arm64V4Arch .erased emp (inferInstance : SepPersistent emp)
      rtCleanupVtableShim_l1 rtCleanupVtableShim_l2 L2Hints.default
      (fun _ _ hmem => nomatch hmem) (fun _ _ hlu => by simp [rawTableLookup, L2Hints.default] at hlu)
      rtCleanupVtableShim_cert2)
    hL1

/-- V4 WP proof for `rtCleanupVtableShim_l2`. -/
theorem rtCleanupVtableShim_wpFn {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {shimPtr optPtr : BitVec 64} {dqShim : Dfrac}
    {bodyPre bodyPost : SepProp}
    (hCall : envCtx.calls 0 (ccId_gpr 1 0) {
      cc := ccId_gpr 1 0,
      pre := fun args => ⌜args = [.int .w64 (ab 0)]⌝ ∗ ptsToU64 (ab 0) .full optPtr ∗ bodyPre,
      post := fun _ _ => ptsToU64 (ab 0) .full optPtr ∗ bodyPost
    }) :
    ((ptsToU64 shimPtr dqShim optPtr ∗ bodyPre) ∗ allocaRes rtCleanupVtableShim_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg rtCleanupVtableShim_l2 ab
        (fun _ => |==> (allocaRes rtCleanupVtableShim_l2.allocas ab ∗ (ptsToU64 shimPtr dqShim optPtr ∗ bodyPost)))
        (fun _ => |==> (allocaRes rtCleanupVtableShim_l2.allocas ab ∗ (ptsToU64 shimPtr dqShim optPtr ∗ bodyPost)))
        (fun out _ => onExit out) [.int .w64 shimPtr] := by
  refine Entails.trans (by
    dsimp only [allocaRes, allocaResAux, rtCleanupVtableShim_l2, ptsToU64]
    sep_cancel : _ ⊢ ⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ (ptsTo shimPtr dqShim (leBytes64 optPtr) ∗ bodyPre ∗ ptsToUninit (ab 0) 8)) ?_
  apply pure_sepConj_elim_left; intro hBound
  apply wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := rtCleanupVtableShim_l2.blocks[0]!) rfl
  wp_erased_pure
  apply wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := shimPtr) (dq := dqShim) (bs := leBytes64 optPtr) rfl
    (by simp [MemW.bytes])
  rw [arm64V4Arch_logic_sepConj]
  wp_erased_pure
  refine Entails.trans (by sep_cancel : _ ⊢ ptsToUninit (ab 0) MemW.w64.bytes ∗ (bodyPre ∗ ptsTo shimPtr dqShim (leBytes64 optPtr))) ?_
  refine wpOps_store_uninit_erased (A := arm64V4Arch) (a := ab 0) ?_ ?_
  · simp [Val.as64]
  rw [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo]
  have hdec : Val.encodeLE .w64 (Val.decodeLE .w64 (leBytes64 optPtr)) = leBytes64 optPtr :=
    Val.encodeLE_decodeLE .w64 (by simp [MemW.bytes])
  simp only [envGet, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hdec]
  let callSpec : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0,
    pre := fun args => ⌜args = [.int .w64 (ab 0)]⌝ ∗ ptsToU64 (ab 0) .full optPtr ∗ bodyPre,
    post := fun _ _ => ptsToU64 (ab 0) .full optPtr ∗ bodyPost
  }
  refine wpOps_call_erased_rule (A := arm64V4Arch) (spec := callSpec)
    (F := ptsTo shimPtr dqShim (leBytes64 optPtr)) (hCall := hCall) (hPre := ?_) (hCont := fun _ => ?_)
  · rw [arm64V4Arch_logic_sepConj]
    change _ ⊢ _
    simp only [callSpec, ptsToU64, envGetList, envGet, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, List.map]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left trivial Entails.rfl))
    sep_cancel
  rw [arm64V4Arch_logic_sepConj]
  apply wpOps_nil_erased (A := arm64V4Arch)
  apply wpTerm_ret_erased (A := arm64V4Arch)
  dsimp only [callSpec, allocaRes, allocaResAux, rtCleanupVtableShim_l2, ptsToU64]
  refine Entails.trans ?_ (bupd_mono (by
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hBound Entails.rfl))
    sep_cancel : ptsToUninit (ab 0) 8 ∗ (ptsTo shimPtr dqShim (leBytes64 optPtr) ∗ bodyPost) ⊢ _))
  refine Entails.trans ?_ (bupd_frame_r (ptsToUninit (ab 0) 8) (ptsTo shimPtr dqShim (leBytes64 optPtr) ∗ bodyPost))
  refine Entails.trans ?_ (sepConj_mono_left _ (by
    simpa only [length_leBytes64] using ptsTo_uninit_of_full (ab 0) (leBytes64 optPtr)))
  sep_cancel

end

public section

theorem rtCleanupClosureUninit_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (initStack dropStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom pl)
    (hven_1bc : pl.veneerAt
      rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom.id 0x1bc = none)
    (hven_18c : pl.veneerAt
      rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom.id 0x18c = none)
    (hSym0 : envCtx.symAddr 0 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId)
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId)
    (hCall0 : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 1 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_7cleanup0E0zEB7AtomId)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 initStack .sysv) spec))
    (hCall1 : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 1 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtomId)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 dropStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom.id)
      ctx envCtx cc1_0 (96 + Nat.max initStack dropStack) .sysv
      (FrameChunksAbLayout 96 [.localAlloca 0 32, .saved, .saved, .saved, .localAlloca 1 8, .saved, .saved, .saved, .saved])
      rtCleanupClosureUninit_l2 := by
  have hVenLoaded : ctx ⊢ AtomLiveVeneersLoaded
      rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom
      rtCleanupClosureUninit_hints pl :=
    Entails.trans (cleanup_ctx_entails_emp ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hmem hk hlive => by
        have hor : r.offset = 0x1bc ∨ r.offset = 0x18c :=
          (by decide : ∀ r ∈ rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) →
            (∃ b ∈ rtCleanupClosureUninit_hints.blocks, b.dead = false ∧ b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4) →
            r.offset = 0x1bc ∨ r.offset = 0x18c) r hmem hk hlive
        rcases hor with h | h <;> rw [h]
        · exact hven_1bc
        · exact hven_18c)
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom
    pl ctx rustStdCallConvTable cc1_0 rtCleanupClosureUninit_hints rtCleanupClosureUninit_l1
    envCtx (Nat.max initStack dropStack) (fun d => if d.sym == 0 then initStack else dropStack)
    rfl (fun l hl => hl) (by decide) hCode hVenLoaded rtCleanupClosureUninit_cert1
    (by
      intro d hd
      simp only [rtCleanupClosureUninit_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [rtCleanupClosureUninit_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have hcc' : calleeCc = cc1_0 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 1 0 initStack .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall0 spec hcall
      · have hcc' : calleeCc = cc1_0 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 1 0 dropStack .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall1 spec hcall)
    (by
      intro desc hmem
      simp only [rtCleanupClosureUninit_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
        rw [hSym0]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
        rw [hSym1]; rfl)
    (fun d => d.stackNeed)
    (by intro desc hmem; simp [rtCleanupClosureUninit_hints] at hmem)
    (by intro desc _ _ _ _ hmem; simp [rtCleanupClosureUninit_hints] at hmem)
    (by intro desc hmem; simp [rtCleanupClosureUninit_hints] at hmem)
    (by intro desc hmem; simp [rtCleanupClosureUninit_hints] at hmem)
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := rtCleanupClosureUninit_l1) rfl
    (cleanup_ctx_entails_emp ctx)
    (checkRaise_sound_term arm64V4Arch .erased emp (inferInstance : SepPersistent emp)
      rtCleanupClosureUninit_l1 rtCleanupClosureUninit_l2 L2Hints.default
      (fun _ _ hmem => nomatch hmem) (fun _ _ hlu => by simp [rawTableLookup, L2Hints.default] at hlu)
      rtCleanupClosureUninit_cert2)
    hL1

end

end VerifiedLibraries.RustStd
