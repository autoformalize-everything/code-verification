/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionBase
import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibc
import VerifiedLibraries.MuslRust.Proofs.V4.SigactionLibcV4
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Pure.Bytes

/-!
# `__libc_sigaction` Public Specifications (`VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibcSpecs`)

Assembles the ProofLib V4 lowering certificate (`libc_sigaction_lower_l2`) and modular block proofs
(`SigactionLibc`) into the seven `AbiCallOk` contracts on `libc_sigactionAtom` and registers all
seven `@[fn_spec "__libc_sigaction"]` entrypoints.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.Reaches AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust.V4 VerifiedLibraries.MuslRust.SigactionLibcV4Proof

/-! ## Private Shared V4 Infrastructure -/

private instance sepNoTpidr_muslSigactionGlobals (pl : LinkPlacement) :
    SepNoTpidr (MuslSigactionGlobals pl) := by
  unfold MuslSigactionGlobals
  infer_instance

private theorem cc3_args_eq (rb : MachineRegs) :
    readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl

private theorem cc3_rets_eq (rb' : MachineRegs) :
    readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl

private theorem val3_eq_iff {a0 a1 a2 b0 b1 b2 : BitVec 64} :
    ([.int .w64 a0, .int .w64 a1, .int .w64 a2] : List Val) =
      [.int .w64 b0, .int .w64 b1, .int .w64 b2] ↔
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem val1_eq_iff {a b : BitVec 64} :
    ([.int .w64 a] : List Val) = [.int .w64 b] ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; rfl

private def sigactionEnvCtx (pl : LinkPlacement)
    (allowMemcpy138 allowMemcpy1a0 allowSvc20 : Prop)
    (svc21Pred : V4CallSpec SepProp → Prop) : Arm64EnvCtx where
  symAddr := fun s =>
    match s with
    | 10 => pl.atomAddr handler_setAtom.id
    | 11 => pl.symAddr "__libc" + 1#64
    | 12 => pl.atomAddr unmask_doneAtom.id
    | 13 => pl.symAddr "__eintr_valid_flag"
    | 14 => pl.symAddr "__restore"
    | 15 => pl.symAddr "__restore_rt"
    | _ => 0#64
  calls := fun sym ccId spec =>
    (sym = 1 ∧ ccId = 7 ∧ allowMemcpy138 ∧ ∃ dq bs, spec = memcpyUninit8V4Spec dq bs) ∨
    (sym = 2 ∧ ccId = 3 ∧ spec = syscallRetFastV4Spec) ∨
    (sym = 3 ∧ ccId = 7 ∧ allowMemcpy1a0 ∧ ∃ dq bs, spec = memcpyUninit8V4Spec dq bs) ∨
    (sym = 20 ∧ ccId = 1 ∧ allowSvc20 ∧ ∃ dq bs, spec = svcSigprocmaskUnblockV4Spec dq bs) ∨
    (sym = 21 ∧ ccId = 1 ∧ svc21Pred spec)
  callsInd := fun _ _ _ => False

private theorem mk_sigaction_lower_l2 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {allowMemcpy138 allowMemcpy1a0 allowSvc20 : Prop}
    {svc21Pred : V4CallSpec SepProp → Prop}
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (h138 : allowMemcpy138 →
      pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id ∧
      pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (h1a0 : allowMemcpy1a0 →
      pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id ∧
      pl.veneerAt libc_sigactionAtom.id 0x1a0 = none)
    (hSvc21 : ∀ spec, svc21Pred spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64), pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (libcSigactionCodeCtx pl ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
                [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl)
      (sigactionEnvCtx pl allowMemcpy138 allowMemcpy1a0 allowSvc20 svc21Pred)
      cc3_1 144 .sysv (MuslFrameChunksAbLayout 112 144 libcSigactionChunks) libcSigaction_l2 := by
  refine libc_sigaction_lower_l2 pl (libcSigactionCodeCtx pl)
    (sigactionEnvCtx pl allowMemcpy138 allowMemcpy1a0 allowSvc20 svc21Pred)
    (by unfold libcSigactionCodeCtx; sep_cancel) hven_170
    (fun spec h => by
      rcases h with ⟨_, _, hAllow, dq, bs, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · obtain ⟨hsym_m, hven⟩ := h138 hAllow
        rw [hven]; exact fnSpecAt_memcpyUninit8 pl dq bs hsym_m
      all_goals cases h1)
    (fun spec h => by
      rcases h with ⟨h2, _⟩ | ⟨_, _, rfl⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
      · cases h2
      · exact fnSpecAt_syscallRetFast pl hsym_ret
      all_goals cases h2)
    (fun spec h => by
      rcases h with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, _, hAllow, dq, bs, rfl⟩ | ⟨h3, _⟩ | ⟨h3, _⟩
      · cases h3
      · cases h3
      · obtain ⟨hsym_m, hven⟩ := h1a0 hAllow
        rw [hven]; exact fnSpecAt_memcpyUninit8 pl dq bs hsym_m
      all_goals cases h3)
    rfl rfl rfl rfl rfl rfl
    (fun spec h pc0 rb tp0 hAl => by
      rcases h with ⟨h20, _⟩ | ⟨h20, _⟩ | ⟨h20, _⟩ | ⟨_, _, _, dq, bs, rfl⟩ | ⟨h20, _⟩
      · cases h20
      · cases h20
      · cases h20
      · exact svc20_sigprocmask_ok pc0 rb tp0 hAl
      · cases h20)
    (fun spec h pc0 rb tp0 hAl => by
      rcases h with ⟨h21, _⟩ | ⟨h21, _⟩ | ⟨h21, _⟩ | ⟨h21, _⟩ | ⟨_, _, hP⟩
      · cases h21
      · cases h21
      · cases h21
      · cases h21
      · exact hSvc21 spec hP pc0 rb tp0 hAl)

private theorem alloca64_open (ab : AllocaId → BitVec 64) :
    allocaRes libcSigaction_l2.allocas ab ⊢
      ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 :=
  split_alloca64 ab

private theorem alloca64_close {ab : AllocaId → BitVec 64} (hnw : (ab 0).toNat + 64 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32) ⊢
      allocaRes libcSigaction_l2.allocas ab :=
  join_alloca64 hnw

private theorem alloca64_close_uninit_oldSa {ab : AllocaId → BitVec 64} (oldSa : SigAction)
    (hnw : (ab 0).toNat + 64 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 32 ∗ ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa)) ⊢
      |==> allocaRes libcSigaction_l2.allocas ab := by
  have hlen : (SigAction.toBytes oldSa).length = 32 := sigAction_toBytes_length oldSa
  have hu : ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa) ⊢ |==> ptsToUninit (ab 0 + 32#64) 32 := by
    rw [← hlen]; exact ptsTo_uninit_of_full _ _
  refine Entails.trans (sepConj_mono_right _ hu) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono (alloca64_close hnw))

private theorem alloca64_close_pts_ksaOld {ab : AllocaId → BitVec 64} {ksaBs : List (BitVec 8)}
    (hnw : (ab 0).toNat + 64 ≤ 2 ^ 64) (hlen : ksaBs.length = 32) :
    (ptsTo (ab 0) .full ksaBs ∗ KsaOldSlot (ab 0 + 32#64)) ⊢
      |==> allocaRes libcSigaction_l2.allocas ab := by
  have hu1 : ptsTo (ab 0) .full ksaBs ⊢ |==> ptsToUninit (ab 0) 32 := by
    rw [← hlen]; exact ptsTo_uninit_of_full _ _
  have hu2 : KsaOldSlot (ab 0 + 32#64) ⊢ |==> ptsToUninit (ab 0 + 32#64) 32 :=
    ksaOldSlot_to_uninit (ab 0 + 32#64)
  refine Entails.trans (sepConj_mono hu1 hu2) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono (alloca64_close hnw))

private theorem alloca64_close_pts_oldSa {ab : AllocaId → BitVec 64} {ksaBs : List (BitVec 8)}
    (oldSa : SigAction) (hnw : (ab 0).toNat + 64 ≤ 2 ^ 64) (hlen : ksaBs.length = 32) :
    (ptsTo (ab 0) .full ksaBs ∗ ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa)) ⊢
      |==> allocaRes libcSigaction_l2.allocas ab := by
  have hu1 : ptsTo (ab 0) .full ksaBs ⊢ |==> ptsToUninit (ab 0) 32 := by
    rw [← hlen]; exact ptsTo_uninit_of_full _ _
  have h32 : (SigAction.toBytes oldSa).length = 32 := sigAction_toBytes_length oldSa
  have hu2 : ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa) ⊢ |==> ptsToUninit (ab 0 + 32#64) 32 := by
    rw [← h32]; exact ptsTo_uninit_of_full _ _
  refine Entails.trans (sepConj_mono hu1 hu2) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono (alloca64_close hnw))

/-! ## 1. `QueryNull` (`act = 0`, `oldact = 0`) -/

private def queryNullV4Spec : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    ∃ₛ sig : BitVec 64,
      ⌜args = [.int .w64 sig, .int .w64 0#64, .int .w64 0#64] ∧ ValidMuslSignum (sig.truncate 32)⌝
  post := fun _ rets => ⌜rets = [.int .w64 0#64]⌝

private instance (args : List Val) : SepNoTpidr (queryNullV4Spec.pre args) := by
  dsimp only [queryNullV4Spec]; infer_instance

private instance (args rets : List Val) : SepNoTpidr (queryNullV4Spec.post args rets) := by
  dsimp only [queryNullV4Spec]; infer_instance

public section

/-- `libc_sigactionAtom` satisfies `libcSigactionQueryNullSpec`. -/
theorem libc_sigaction_query_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl) libcSigactionQueryNullSpec := by
  let envCtx := sigactionEnvCtx pl False False False (fun s => s = svcRtSigactionQueryNullV4Spec)
  have hLower := mk_sigaction_lower_l2 (onExit := onExit) pl
    (allowMemcpy138 := False) (allowMemcpy1a0 := False) (allowSvc20 := False)
    (svc21Pred := fun s => s = svcRtSigactionQueryNullV4Spec)
    hsym_ret hven_170 (fun h => h.elim) (fun h => h.elim)
    (fun spec hP pc0 rb tp0 hAl => by subst hP; exact svc21_query_null_ok pc0 rb tp0 hAl)
  have hV4 := abiCallOk_of_abiLowerSoundTermTpidrWith (spec := queryNullV4Spec) hLower
    (fun tp args ab _ => by
      dsimp only [queryNullV4Spec]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun sig => pure_sepConj_elim_left fun ⟨hargs, hvalid⟩ => ?_
      subst hargs
      refine wp_blk0_query fun x21 hsig => ?_
      refine wp_blk18_null (svcSpec := svcRtSigactionQueryNullV4Spec)
        (F := allocaRes libcSigaction_l2.allocas ab) (PostBody := emp)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_ ?_ ?_ ?_
      · refine Entails.trans (by sep_perm : allocaRes libcSigaction_l2.allocas ab ⊢ emp ∗ allocaRes libcSigaction_l2.allocas ab)
          (sepConj_mono_left _ ?_)
        dsimp only [svcRtSigactionQueryNullV4Spec]
        refine Entails.trans ?_ (sepExists_intro _ x21)
        exact pure_intro ⟨rfl, by rw [hsig]; exact hvalid⟩
      · intro rv
        dsimp only [svcRtSigactionQueryNullV4Spec]
        exact pure_elim fun h => pure_sepConj_intro_left (val1_eq_iff.mp h) (Entails.refl emp)
      · intro rets hne
        dsimp only [svcRtSigactionQueryNullV4Spec]
        exact pure_elim fun h => pure_intro (hne 0#64 h)
      · refine Entails.trans ?_ (bupd_intro _)
        rw [emp_sepConj]
        exact Entails.trans (by sep_perm : _ ⊢ allocaRes libcSigaction_l2.allocas ab ∗ emp)
          (sepConj_mono_right _ (pure_intro rfl)))
  refine AbiCallOk.conseq (Nat.le_refl 144) ?_ ?_ hV4
  · intro rb
    dsimp only [V4CallSpec.toAbiSpec]; rw [cc3_args_eq]; dsimp only [libcSigactionQueryNullSpec, queryNullV4Spec]
    refine pure_elim fun ⟨hvalid, hx1, hx2⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    exact pure_intro ⟨by rw [hx1, hx2], hvalid⟩
  · intro rb rb'
    dsimp only [V4CallSpec.toAbiSpec]; rw [cc3_rets_eq]; dsimp only [libcSigactionQueryNullSpec, queryNullV4Spec]
    exact pure_elim fun h => pure_intro (val1_eq_iff.mp h)

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_query_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) libcSigactionQueryNullSpec := by
  rw [hsym]
  exact libc_sigaction_query_null_atom_ok onExit pl hsym_ret hven_170

end -- public section

/-! ## 2. `QueryOldUninit`, `QueryOldOwnUninit`, & `QueryOld` (`act = 0`, `oldact ≠ 0`) -/

private def queryOldUninitV4Spec : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    ∃ₛ sig oldact : BitVec 64,
      ⌜args = [.int .w64 sig, .int .w64 0#64, .int .w64 oldact] ∧
        ValidMuslSignum (sig.truncate 32) ∧ oldact ≠ 0#64 ∧ oldact.toNat + 152 ≤ 2 ^ 64⌝ ∗
      ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4
  post := fun args rets =>
    ∃ₛ sig oldact : BitVec 64, ∃ₛ oldSa : SigAction,
      ⌜args = [.int .w64 sig, .int .w64 0#64, .int .w64 oldact] ∧ rets = [.int .w64 0#64]⌝ ∗
      ptsTo oldact .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask) ∗
      ptsTo (oldact + 0x88#64) .full (leBytes32 (oldSa.flags.truncate 32))

private instance (args : List Val) : SepNoTpidr (queryOldUninitV4Spec.pre args) := by
  dsimp only [queryOldUninitV4Spec]; infer_instance

private instance (args rets : List Val) : SepNoTpidr (queryOldUninitV4Spec.post args rets) := by
  dsimp only [queryOldUninitV4Spec]; infer_instance

private def queryOldOwnUninitV4Spec (acts : BitVec 32 → SigAction) : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    ∃ₛ sig oldact : BitVec 64,
      ⌜args = [.int .w64 sig, .int .w64 0#64, .int .w64 oldact] ∧
        ValidMuslSignum (sig.truncate 32) ∧ oldact ≠ 0#64 ∧ oldact.toNat + 152 ≤ 2 ^ 64⌝ ∗
      sigActionsOwn acts ∗ ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4
  post := fun args rets =>
    ∃ₛ sig oldact : BitVec 64,
      ⌜args = [.int .w64 sig, .int .w64 0#64, .int .w64 oldact] ∧ rets = [.int .w64 0#64]⌝ ∗
      sigActionsOwn acts ∗
      ptsTo oldact .full (leBytes64 (acts (sig.truncate 32)).handler ++
        leBytes64 (acts (sig.truncate 32)).mask) ∗
      ptsTo (oldact + 0x88#64) .full (leBytes32 ((acts (sig.truncate 32)).flags.truncate 32))

private instance (acts : BitVec 32 → SigAction) (args : List Val) :
    SepNoTpidr ((queryOldOwnUninitV4Spec acts).pre args) := by
  dsimp only [queryOldOwnUninitV4Spec]; infer_instance

private instance (acts : BitVec 32 → SigAction) (args rets : List Val) :
    SepNoTpidr ((queryOldOwnUninitV4Spec acts).post args rets) := by
  dsimp only [queryOldOwnUninitV4Spec]; infer_instance

public section

/-- `libc_sigactionAtom` satisfies `libcSigactionQueryOldUninitSpec`. -/
theorem libc_sigaction_query_old_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl) libcSigactionQueryOldUninitSpec := by
  have hLower := mk_sigaction_lower_l2 (onExit := onExit) pl
    (allowMemcpy138 := False) (allowMemcpy1a0 := True) (allowSvc20 := False)
    (svc21Pred := fun s => s = svcRtSigactionQueryOldV4Spec)
    hsym_ret hven_170 (fun h => h.elim) (fun _ => ⟨hsym_memcpy, hven_1a0⟩)
    (fun spec hP pc0 rb tp0 hAl => by subst hP; exact svc21_query_old_ok pc0 rb tp0 hAl)
  have hV4 := abiCallOk_of_abiLowerSoundTermTpidrWith (spec := queryOldUninitV4Spec) hLower
    (fun tp args ab hab => by
      obtain ⟨_, hab64_nw, _, hab32_ne, hab32_nw, hab56_nw⟩ := libcSigaction_ab_bounds hab
      dsimp only [queryOldUninitV4Spec]
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun sig => sepExists_elim fun oldact => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hargs, hvalid, hold_ne, hold_nw⟩ => ?_
      subst hargs
      refine Entails.trans (sepConj_mono_right _ (alloca64_open ab)) ?_
      refine wp_blk0_query fun x21 hsig => ?_
      refine wp_blk18_old (svcSpec := svcRtSigactionQueryOldV4Spec)
        (F := ptsToUninit (ab 0) 32 ∗ ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4)
        (oldSaPred := fun oldSa => ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa))
        hold_ne (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) ?_ ?_ ?_ ?_
      · refine Entails.trans (Q := ptsToUninit (ab 0 + 32#64) 32 ∗
            (ptsToUninit (ab 0) 32 ∗ ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4))
          (by sep_perm) (sepConj_mono_left _ ?_)
        dsimp only [svcRtSigactionQueryOldV4Spec]
        refine Entails.trans ?_ (sepExists_intro _ x21)
        refine Entails.trans ?_ (sepExists_intro _ (ab 0 + 32#64))
        exact pure_sepConj_intro_left ⟨rfl, by rw [hsig]; exact hvalid, hab32_ne, hab32_nw⟩ (Entails.refl _)
      · intro rv
        dsimp only [svcRtSigactionQueryOldV4Spec]
        refine sepExists_elim fun s' => sepExists_elim fun p' => sepExists_elim fun oldSa =>
          pure_sepConj_elim_left fun ⟨hargs, hrv⟩ => ?_
        have hp : p' = ab 0 + 32#64 := by
          have h := List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hargs).2).2).2
          exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
        subst hp
        refine pure_sepConj_intro_left (val1_eq_iff.mp hrv) ?_
        exact sepExists_intro
          (fun sa => ptsTo (ab 0 + 32#64) .full (SigAction.toBytes sa)) oldSa
      · intro rets hne
        dsimp only [svcRtSigactionQueryOldV4Spec]
        refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨_, hr⟩ =>
            Entails.trans (by sep_cancel : _ ⊢ emp) (pure_intro (hne 0#64 hr))
      · intro oldSa
        refine Entails.trans (by sep_perm)
          (wp_blk20_copy_old (R := ptsToUninit (ab 0) 32)
            (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial, .full, leBytes64 oldSa.mask, rfl⟩)))
            hold_nw hab56_nw ?_)
        refine Entails.trans
          (Q := (ptsToUninit (ab 0) 32 ∗ ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa)) ∗
            (ptsTo oldact .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask) ∗
             ptsTo (oldact + 0x88#64) .full (leBytes32 (oldSa.flags.truncate 32))))
          (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (alloca64_close_uninit_oldSa oldSa hab64_nw)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
        refine Entails.trans ?_ (sepExists_intro _ sig)
        refine Entails.trans ?_ (sepExists_intro _ oldact)
        refine Entails.trans ?_ (sepExists_intro _ oldSa)
        exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _))
  refine AbiCallOk.conseq (Nat.le_refl 144) ?_ ?_ hV4
  · intro rb
    dsimp only [V4CallSpec.toAbiSpec]; rw [cc3_args_eq]; dsimp only [libcSigactionQueryOldUninitSpec, queryOldUninitV4Spec]
    refine pure_sepConj_elim_left fun ⟨hvalid, hx1, hold_ne, hold_nw⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    refine Entails.trans ?_ (sepExists_intro _ rb.x2)
    exact pure_sepConj_intro_left ⟨by rw [hx1], hvalid, hold_ne, hold_nw⟩ (Entails.refl _)
  · intro rb rb'
    dsimp only [V4CallSpec.toAbiSpec]; rw [cc3_args_eq, cc3_rets_eq]; dsimp only [libcSigactionQueryOldUninitSpec, queryOldUninitV4Spec]
    refine sepExists_elim fun sig => sepExists_elim fun oldact => sepExists_elim fun oldSa =>
      pure_sepConj_elim_left fun ⟨hargs, hrets⟩ => ?_
    rcases val3_eq_iff.mp hargs with ⟨_, _, hold⟩
    rw [← hold]
    refine Entails.trans ?_ (sepExists_intro _ oldSa)
    exact pure_sepConj_intro_left (val1_eq_iff.mp hrets) (Entails.refl _)

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_query_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) libcSigactionQueryOldUninitSpec := by
  rw [hsym]
  exact libc_sigaction_query_old_uninit_atom_ok onExit pl hsym_memcpy hsym_ret hven_170 hven_1a0

/-- `libc_sigactionAtom` satisfies `libcSigactionQueryOldOwnUninitSpec acts`. -/
theorem libc_sigaction_query_old_own_uninit_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (acts : BitVec 32 → SigAction)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl) (libcSigactionQueryOldOwnUninitSpec acts) := by
  have hLower := mk_sigaction_lower_l2 (onExit := onExit) pl
    (allowMemcpy138 := False) (allowMemcpy1a0 := True) (allowSvc20 := False)
    (svc21Pred := fun s => s = svcRtSigactionQueryOldOwnV4Spec acts)
    hsym_ret hven_170 (fun h => h.elim) (fun _ => ⟨hsym_memcpy, hven_1a0⟩)
    (fun spec hP pc0 rb tp0 hAl => by subst hP; exact svc21_query_old_own_ok pc0 rb tp0 hAl)
  have hV4 := abiCallOk_of_abiLowerSoundTermTpidrWith (spec := queryOldOwnUninitV4Spec acts) hLower
    (fun tp args ab hab => by
      obtain ⟨_, hab64_nw, _, hab32_ne, hab32_nw, hab56_nw⟩ := libcSigaction_ab_bounds hab
      dsimp only [queryOldOwnUninitV4Spec]
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun sig => sepExists_elim fun oldact => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hargs, hvalid, hold_ne, hold_nw⟩ => ?_
      subst hargs
      refine Entails.trans (sepConj_mono_right _ (alloca64_open ab)) ?_
      refine wp_blk0_query fun x21 hsig => ?_
      refine wp_blk18_old (svcSpec := svcRtSigactionQueryOldOwnV4Spec acts)
        (F := ptsToUninit (ab 0) 32 ∗ ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4)
        (oldSaPred := fun oldSa =>
          ⌜oldSa = acts (sig.truncate 32)⌝ ∗ sigActionsOwn acts ∗
          ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa))
        hold_ne (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))) ?_ ?_ ?_ ?_
      · refine Entails.trans (Q := (sigActionsOwn acts ∗ ptsToUninit (ab 0 + 32#64) 32) ∗
            (ptsToUninit (ab 0) 32 ∗ ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4))
          (by sep_perm) (sepConj_mono_left _ ?_)
        dsimp only [svcRtSigactionQueryOldOwnV4Spec]
        refine Entails.trans ?_ (sepExists_intro _ x21)
        refine Entails.trans ?_ (sepExists_intro _ (ab 0 + 32#64))
        exact pure_sepConj_intro_left ⟨rfl, by rw [hsig]; exact hvalid, hab32_ne, hab32_nw⟩ (Entails.refl _)
      · intro rv
        dsimp only [svcRtSigactionQueryOldOwnV4Spec]
        refine sepExists_elim fun s' => sepExists_elim fun p' =>
          pure_sepConj_elim_left fun ⟨hargs, hrv⟩ => ?_
        have hs : s' = x21 := by
          have h := List.cons.inj (List.cons.inj hargs).2
          exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
        have hp : p' = ab 0 + 32#64 := by
          have h := List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hargs).2).2).2
          exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
        subst hs; subst hp; rw [hsig]
        refine pure_sepConj_intro_left (val1_eq_iff.mp hrv) ?_
        refine Entails.trans ?_ (sepExists_intro _ (acts (sig.truncate 32)))
        exact pure_sepConj_intro_left rfl (Entails.refl _)
      · intro rets hne
        dsimp only [svcRtSigactionQueryOldOwnV4Spec]
        refine sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨_, hr⟩ =>
            Entails.trans (by sep_cancel : _ ⊢ emp) (pure_intro (hne 0#64 hr))
      · intro oldSa
        refine Entails.trans (Q := ⌜oldSa = acts (sig.truncate 32)⌝ ∗
            (ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa) ∗
              ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4 ∗
              (ptsToUninit (ab 0) 32 ∗ sigActionsOwn acts))) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hEq => ?_
        subst hEq
        refine wp_blk20_copy_old (R := ptsToUninit (ab 0) 32 ∗ sigActionsOwn acts)
          (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial, .full, leBytes64 (acts (sig.truncate 32)).mask, rfl⟩)))
          hold_nw hab56_nw ?_
        refine Entails.trans
          (Q := (ptsToUninit (ab 0) 32 ∗ ptsTo (ab 0 + 32#64) .full (SigAction.toBytes (acts (sig.truncate 32)))) ∗
            (sigActionsOwn acts ∗
             ptsTo oldact .full (leBytes64 (acts (sig.truncate 32)).handler ++
               leBytes64 (acts (sig.truncate 32)).mask) ∗
             ptsTo (oldact + 0x88#64) .full (leBytes32 ((acts (sig.truncate 32)).flags.truncate 32))))
          (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (alloca64_close_uninit_oldSa (acts (sig.truncate 32)) hab64_nw)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
        refine Entails.trans ?_ (sepExists_intro _ sig)
        refine Entails.trans ?_ (sepExists_intro _ oldact)
        exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _))
  refine AbiCallOk.conseq (Nat.le_refl 144) ?_ ?_ hV4
  · intro rb
    dsimp only [V4CallSpec.toAbiSpec]; rw [cc3_args_eq]; dsimp only [libcSigactionQueryOldOwnUninitSpec, queryOldOwnUninitV4Spec]
    refine pure_sepConj_elim_left fun ⟨hvalid, hx1, hold_ne, hold_nw⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    refine Entails.trans ?_ (sepExists_intro _ rb.x2)
    exact pure_sepConj_intro_left ⟨by rw [hx1], hvalid, hold_ne, hold_nw⟩ (Entails.refl _)
  · intro rb rb'
    dsimp only [V4CallSpec.toAbiSpec]; rw [cc3_args_eq, cc3_rets_eq]; dsimp only [libcSigactionQueryOldOwnUninitSpec, queryOldOwnUninitV4Spec]
    refine sepExists_elim fun sig => sepExists_elim fun oldact =>
      pure_sepConj_elim_left fun ⟨hargs, hrets⟩ => ?_
    rcases val3_eq_iff.mp hargs with ⟨hsig, _, hold⟩
    rw [← hsig, ← hold]
    exact pure_sepConj_intro_left (val1_eq_iff.mp hrets) (Entails.refl _)

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_query_old_own_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (acts : BitVec 32 → SigAction)
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) (libcSigactionQueryOldOwnUninitSpec acts) := by
  rw [hsym]
  exact libc_sigaction_query_old_own_uninit_atom_ok onExit pl acts
    hsym_memcpy hsym_ret hven_170 hven_1a0

/-- `libc_sigactionAtom` satisfies `libcSigactionQueryOldSpec oldBs`. -/
theorem libc_sigaction_query_old_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl) (libcSigactionQueryOldSpec oldBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcSigactionQueryOldSpec]
  apply Reaches.mono_pre (P' :=
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧ oldBs.length = 152⌝ ∗
      (ptsTo rb.x2 .full oldBs ∗ (libcSigactionCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 144)))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hvalid, hx1, hold_ne, hold_nw, hold_len⟩
  refine Reaches.bupd_left
    (Entails.trans
      (sepConj_mono (split_old_sigaction_buf rb.x2 oldBs hold_len) Entails.rfl)
      (bupd_frame_r _ _)) ?_
  let remSlice : SepProp :=
    ptsTo (rb.x2 + 16#64) .full ((oldBs.drop 16).take 120) ∗
    ptsTo (rb.x2 + 140#64) .full (oldBs.drop 140)
  have hframed :=
    AbiCallOk.frame remSlice
      (libc_sigaction_query_old_uninit_atom_ok onExit pl hsym_memcpy hsym_ret hven_170 hven_1a0)
      rb 144 hsp (Nat.le_refl 144)
  dsimp only [AbiSpec.frame, libcSigactionQueryOldUninitSpec] at hframed
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hframed)
  · intro pc'
    apply sepConj_mono Entails.rfl
    apply sepExists_mono
    intro rb'
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    rw [sepExists_sepConj_left]
    apply sepExists_mono
    intro oldSa
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (merge_old_sigaction_buf rb.x2 oldBs oldSa hold_len))
    dsimp only [remSlice]
    sep_perm
  · have hpure : ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧
        rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 := ⟨hvalid, hx1, hold_ne, hold_nw⟩
    dsimp only [remSlice]
    sep_cancel

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_query_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl) (libcSigactionQueryOldSpec oldBs) := by
  rw [hsym]
  exact libc_sigaction_query_old_atom_ok onExit pl oldBs hsym_memcpy hsym_ret hven_170 hven_1a0

end -- public section

/-! ## 3. `SetNull`, `SetOldUninit`, & `SetOld` (`act ≠ 0`) -/

private def setNullV4Spec (pl : LinkPlacement) (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
    (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    ∃ₛ sig act : BitVec 64,
      ⌜args = [.int .w64 sig, .int .w64 act, .int .w64 0#64] ∧
        act ≠ 0#64 ∧ act.toNat + 152 ≤ 2 ^ 64 ∧
        ValidMuslSigactionSet (sig.truncate 32) actBs⌝ ∗
      sigActionsOwn acts ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo act dqAct actBs
  post := fun args rets =>
    ∃ₛ sig act : BitVec 64, ∃ₛ newSa : SigAction,
      ⌜args = [.int .w64 sig, .int .w64 act, .int .w64 0#64] ∧ rets = [.int .w64 0#64]⌝ ∗
      sigActionsOwn (updateSigActions acts (sig.truncate 32) newSa) ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo act dqAct actBs

private instance (pl : LinkPlacement) (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
    (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) (args : List Val) :
    SepNoTpidr ((setNullV4Spec pl dqThr dqAct thrByte acts actBs).pre args) := by
  dsimp only [setNullV4Spec]; infer_instance

private instance (pl : LinkPlacement) (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
    (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) (args rets : List Val) :
    SepNoTpidr ((setNullV4Spec pl dqThr dqAct thrByte acts actBs).post args rets) := by
  dsimp only [setNullV4Spec]; infer_instance

private def setOldUninitV4Spec (pl : LinkPlacement) (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
    (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 7
  pre := fun args =>
    ∃ₛ sig act oldact : BitVec 64,
      ⌜args = [.int .w64 sig, .int .w64 act, .int .w64 oldact] ∧
        act ≠ 0#64 ∧ act.toNat + 152 ≤ 2 ^ 64 ∧
        oldact ≠ 0#64 ∧ oldact.toNat + 152 ≤ 2 ^ 64 ∧
        ValidMuslSigactionSet (sig.truncate 32) actBs⌝ ∗
      sigActionsOwn acts ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo act dqAct actBs ∗
      ptsToUninit oldact 16 ∗
      ptsToUninit (oldact + 0x88#64) 4
  post := fun args rets =>
    ∃ₛ sig act oldact : BitVec 64, ∃ₛ newSa : SigAction,
      ⌜args = [.int .w64 sig, .int .w64 act, .int .w64 oldact] ∧ rets = [.int .w64 0#64]⌝ ∗
      sigActionsOwn (updateSigActions acts (sig.truncate 32) newSa) ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo act dqAct actBs ∗
      ptsTo oldact .full (leBytes64 (acts (sig.truncate 32)).handler ++
        leBytes64 (acts (sig.truncate 32)).mask) ∗
      ptsTo (oldact + 0x88#64) .full (leBytes32 ((acts (sig.truncate 32)).flags.truncate 32))

private instance (pl : LinkPlacement) (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
    (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) (args : List Val) :
    SepNoTpidr ((setOldUninitV4Spec pl dqThr dqAct thrByte acts actBs).pre args) := by
  dsimp only [setOldUninitV4Spec]; infer_instance

private instance (pl : LinkPlacement) (dqThr dqAct : Dfrac) (thrByte : BitVec 8)
    (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) (args rets : List Val) :
    SepNoTpidr ((setOldUninitV4Spec pl dqThr dqAct thrByte acts actBs).post args rets) := by
  dsimp only [setOldUninitV4Spec]; infer_instance

public section

/-- `libc_sigactionAtom` satisfies `libcSigactionSetNullSpec`. -/
theorem libc_sigaction_set_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl)
      (libcSigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  have hLower := mk_sigaction_lower_l2 (onExit := onExit) pl
    (allowMemcpy138 := True) (allowMemcpy1a0 := False) (allowSvc20 := True)
    (svc21Pred := fun s => ∃ ksaBs, s = svcRtSigactionSetNullV4Spec acts ksaBs)
    hsym_ret hven_170 (fun _ => ⟨hsym_memcpy, hven_138⟩) (fun h => h.elim)
    (fun spec hP pc0 rb tp0 hAl => by rcases hP with ⟨ksaBs, rfl⟩; exact svc21_set_null_ok pc0 rb tp0 hAl)
  have hV4 := abiCallOk_of_abiLowerSoundTermTpidrWith
    (spec := setNullV4Spec pl dqThr dqAct thrByte acts actBs) hLower
    (fun tp args ab hab => by
      obtain ⟨hab0_ne, hab64_nw, hab24_nw, hab32_ne, hab32_nw, _⟩ := libcSigaction_ab_bounds hab
      have hab0_32_nw : (ab 0).toNat + 32 ≤ 2 ^ 64 := by omega
      dsimp only [setNullV4Spec]
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun sig => sepExists_elim fun act => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hargs, hact_ne, hact_nw, hvalid⟩ => ?_
      subst hargs
      refine Entails.trans (Q := ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗
          sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsTo act dqAct actBs ∗
          sigActionsOwn acts)
        (Entails.trans (sepConj_mono_right _ (alloca64_open ab)) (by sep_perm)) ?_
      refine wp_blk0_set hact_ne fun x21 hsig => ?_
      refine wp_blk1_prepare_ksa (R := sigActionsOwn acts) hsig
        rfl rfl rfl hsym_eintr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial, .full, leBytes64 0x300000000#64, rfl⟩))))
        hab32_ne hact_nw hab24_nw (by rw [hsig]; exact hvalid)
        (Or.inl ⟨rfl, rfl, trivial, dqAct, (actBs.drop 8).take 8, rfl⟩)
        fun ksaBs hvalidKsa => ?_
      have hksa_len : ksaBs.length = 32 := hvalidKsa.1
      have hnoabrt : x21.truncate 32 ≠ LINUX_SIGABRT := by rw [hsig]; exact hvalid.2.1.2.2.1
      refine wp_blk18_null (svcSpec := svcRtSigactionSetNullV4Spec acts ksaBs)
        (F := KsaOldSlot (ab 0 + 32#64) ∗ sigMaskOwn 0#64 ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl)
        (PostBody := ∃ₛ newSa : SigAction,
          sigActionsOwn (updateSigActions acts (sig.truncate 32) newSa) ∗
          ptsTo (ab 0) .full ksaBs)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ksaBs, rfl⟩))))
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ?_ ?_ ?_ ?_
      · refine Entails.trans (Q := (sigActionsOwn acts ∗ ptsTo (ab 0) .full ksaBs) ∗
            (KsaOldSlot (ab 0 + 32#64) ∗ sigMaskOwn 0#64 ∗
              ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
              ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl))
          (by sep_perm) (sepConj_mono_left _ ?_)
        dsimp only [svcRtSigactionSetNullV4Spec]
        refine Entails.trans ?_ (sepExists_intro _ x21)
        refine Entails.trans ?_ (sepExists_intro _ (ab 0))
        exact pure_sepConj_intro_left ⟨rfl, hab0_ne, hab0_32_nw, hvalidKsa, hnoabrt⟩ (Entails.refl _)
      · intro rv
        dsimp only [svcRtSigactionSetNullV4Spec]
        refine sepExists_elim fun s' => sepExists_elim fun p' => sepExists_elim fun newSa =>
          pure_sepConj_elim_left fun ⟨hargs, hrv⟩ => ?_
        have hs : s' = x21 := by
          have h := List.cons.inj (List.cons.inj hargs).2
          exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
        have hp : p' = ab 0 := by
          have h := List.cons.inj (List.cons.inj (List.cons.inj hargs).2).2
          exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
        subst hs; subst hp; rw [hsig]
        refine pure_sepConj_intro_left (val1_eq_iff.mp hrv) ?_
        exact sepExists_intro
          (fun sa => sigActionsOwn (updateSigActions acts (sig.truncate 32) sa) ∗
            ptsTo (ab 0) .full ksaBs) newSa
      · intro rets hne
        dsimp only [svcRtSigactionSetNullV4Spec]
        refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          pure_sepConj_elim_left fun ⟨_, hr⟩ =>
            Entails.trans (by sep_cancel : _ ⊢ emp) (pure_intro (hne 0#64 hr))
      · rw [sepExists_sepConj_left]
        refine sepExists_elim fun newSa => ?_
        refine Entails.trans
          (Q := (ptsTo (ab 0) .full ksaBs ∗ KsaOldSlot (ab 0 + 32#64)) ∗
            (sigActionsOwn (updateSigActions acts (sig.truncate 32) newSa) ∗
             sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
             ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsTo act dqAct actBs))
          (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (alloca64_close_pts_ksaOld hab64_nw hksa_len)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
        refine Entails.trans ?_ (sepExists_intro _ sig)
        refine Entails.trans ?_ (sepExists_intro _ act)
        refine Entails.trans ?_ (sepExists_intro _ newSa)
        exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _))
  refine AbiCallOk.conseq (Nat.le_refl 144) ?_ ?_ hV4
  · intro rb
    dsimp only [V4CallSpec.toAbiSpec]; rw [cc3_args_eq]; dsimp only [libcSigactionSetNullSpec, setNullV4Spec]
    refine pure_sepConj_elim_left fun ⟨hact_ne, hact_nw, hx2, hvalid⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    refine Entails.trans ?_ (sepExists_intro _ rb.x1)
    exact pure_sepConj_intro_left ⟨by rw [hx2], hact_ne, hact_nw, hvalid⟩ (Entails.refl _)
  · intro rb rb'
    dsimp only [V4CallSpec.toAbiSpec]; rw [cc3_args_eq, cc3_rets_eq]; dsimp only [libcSigactionSetNullSpec, setNullV4Spec]
    refine sepExists_elim fun sig => sepExists_elim fun act => sepExists_elim fun newSa =>
      pure_sepConj_elim_left fun ⟨hargs, hrets⟩ => ?_
    rcases val3_eq_iff.mp hargs with ⟨hsig, hact, _⟩
    rw [← hsig, ← hact]
    refine pure_sepConj_intro_left (val1_eq_iff.mp hrets) ?_
    exact sepConj_mono_left _
      (sepExists_intro (fun sa => sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) sa)) newSa)

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_set_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl)
      (libcSigactionSetNullSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact libc_sigaction_set_null_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170

/-- `libc_sigactionAtom` satisfies `libcSigactionSetOldUninitSpec`. -/
theorem libc_sigaction_set_old_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl)
      (libcSigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  have hLower := mk_sigaction_lower_l2 (onExit := onExit) pl
    (allowMemcpy138 := True) (allowMemcpy1a0 := True) (allowSvc20 := True)
    (svc21Pred := fun s => ∃ ksaBs, s = svcRtSigactionSetOldV4Spec acts ksaBs)
    hsym_ret hven_170 (fun _ => ⟨hsym_memcpy, hven_138⟩) (fun _ => ⟨hsym_memcpy, hven_1a0⟩)
    (fun spec hP pc0 rb tp0 hAl => by rcases hP with ⟨ksaBs, rfl⟩; exact svc21_set_old_ok pc0 rb tp0 hAl)
  have hV4 := abiCallOk_of_abiLowerSoundTermTpidrWith
    (spec := setOldUninitV4Spec pl dqThr dqAct thrByte acts actBs) hLower
    (fun tp args ab hab => by
      obtain ⟨hab0_ne, hab64_nw, hab24_nw, hab32_ne, hab32_nw, hab56_nw⟩ := libcSigaction_ab_bounds hab
      have hab0_32_nw : (ab 0).toNat + 32 ≤ 2 ^ 64 := by omega
      dsimp only [setOldUninitV4Spec]
      simp only [sepExists_sepConj_left]
      refine sepExists_elim fun sig => sepExists_elim fun act => sepExists_elim fun oldact => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hargs, hact_ne, hact_nw, hold_ne, hold_nw, hvalid⟩ => ?_
      subst hargs
      refine Entails.trans (Q := ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32 ∗
          sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsTo act dqAct actBs ∗
          (sigActionsOwn acts ∗ ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4))
        (Entails.trans (sepConj_mono_right _ (alloca64_open ab)) (by sep_perm)) ?_
      refine wp_blk0_set hact_ne fun x21 hsig => ?_
      refine wp_blk1_prepare_ksa
        (R := sigActionsOwn acts ∗ ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4)
        hsig rfl rfl rfl hsym_eintr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial, .full, leBytes64 0x300000000#64, rfl⟩))))
        hab32_ne hact_nw hab24_nw (by rw [hsig]; exact hvalid)
        (Or.inl ⟨rfl, rfl, trivial, dqAct, (actBs.drop 8).take 8, rfl⟩)
        fun ksaBs hvalidKsa => ?_
      have hksa_len : ksaBs.length = 32 := hvalidKsa.1
      have hnoabrt : x21.truncate 32 ≠ LINUX_SIGABRT := by rw [hsig]; exact hvalid.2.1.2.2.1
      refine wp_blk18_old (svcSpec := svcRtSigactionSetOldV4Spec acts ksaBs)
        (F := sigMaskOwn 0#64 ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl ∗
          ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4)
        (oldSaPred := fun oldSa =>
          ⌜oldSa = acts (sig.truncate 32)⌝ ∗
          (∃ₛ newSa : SigAction,
            sigActionsOwn (updateSigActions acts (sig.truncate 32) newSa)) ∗
          ptsTo (ab 0) .full ksaBs ∗
          ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa))
        hold_ne (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ksaBs, rfl⟩)))) ?_ ?_ ?_ ?_
      · refine Entails.trans (Q := (sigActionsOwn acts ∗ ptsTo (ab 0) .full ksaBs ∗ KsaOldSlot (ab 0 + 32#64)) ∗
            (sigMaskOwn 0#64 ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
              ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl ∗
              ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4))
          (by sep_perm) (sepConj_mono_left _ ?_)
        dsimp only [svcRtSigactionSetOldV4Spec]
        refine Entails.trans ?_ (sepExists_intro _ x21)
        refine Entails.trans ?_ (sepExists_intro _ (ab 0))
        refine Entails.trans ?_ (sepExists_intro _ (ab 0 + 32#64))
        exact pure_sepConj_intro_left
          ⟨rfl, hab0_ne, hab0_32_nw, hab32_ne, hab32_nw, hvalidKsa, hnoabrt⟩ (Entails.refl _)
      · intro rv
        dsimp only [svcRtSigactionSetOldV4Spec]
        refine sepExists_elim fun s' => sepExists_elim fun ap' => sepExists_elim fun op' =>
          sepExists_elim fun newSa => pure_sepConj_elim_left fun ⟨hargs, hrv⟩ => ?_
        have hs : s' = x21 := by
          have h := List.cons.inj (List.cons.inj hargs).2
          exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
        have hap : ap' = ab 0 := by
          have h := List.cons.inj (List.cons.inj (List.cons.inj hargs).2).2
          exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
        have hop : op' = ab 0 + 32#64 := by
          have h := List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hargs).2).2).2
          exact (Val.int.inj h.1 |>.2 |> eq_of_heq).symm
        subst hs; subst hap; subst hop; rw [hsig]
        refine pure_sepConj_intro_left (val1_eq_iff.mp hrv) ?_
        refine Entails.trans ?_ (sepExists_intro _ (acts (sig.truncate 32)))
        refine pure_sepConj_intro_left rfl ?_
        exact sepConj_mono_left _
          (sepExists_intro (fun sa => sigActionsOwn (updateSigActions acts (sig.truncate 32) sa)) newSa)
      · intro rets hne
        dsimp only [svcRtSigactionSetOldV4Spec]
        refine sepExists_elim fun _ => sepExists_elim fun _ => sepExists_elim fun _ =>
          sepExists_elim fun _ => pure_sepConj_elim_left fun ⟨_, hr⟩ =>
            Entails.trans (by sep_cancel : _ ⊢ emp) (pure_intro (hne 0#64 hr))
      · intro oldSa
        refine Entails.trans (Q := ⌜oldSa = acts (sig.truncate 32)⌝ ∗
            ((∃ₛ newSa : SigAction,
                sigActionsOwn (updateSigActions acts (sig.truncate 32) newSa)) ∗
              (ptsTo (ab 0 + 32#64) .full (SigAction.toBytes oldSa) ∗
                ptsToUninit oldact 16 ∗ ptsToUninit (oldact + 0x88#64) 4 ∗
                (ptsTo (ab 0) .full ksaBs ∗ sigMaskOwn 0#64 ∗
                  ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
                  ptsTo act dqAct actBs ∗ MuslSigactionGlobals pl)))) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hEq => ?_
        subst hEq
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun newSa => ?_
        refine Entails.trans (by sep_perm)
          (wp_blk20_copy_old
            (R := ptsTo (ab 0) .full ksaBs ∗
              sigActionsOwn (updateSigActions acts (sig.truncate 32) newSa) ∗
              sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
              ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsTo act dqAct actBs)
            (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, trivial, .full, leBytes64 (acts (sig.truncate 32)).mask, rfl⟩)))
            hold_nw hab56_nw ?_)
        refine Entails.trans
          (Q := (ptsTo (ab 0) .full ksaBs ∗
                ptsTo (ab 0 + 32#64) .full (SigAction.toBytes (acts (sig.truncate 32)))) ∗
            (sigActionsOwn (updateSigActions acts (sig.truncate 32) newSa) ∗
             sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
             ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsTo act dqAct actBs ∗
             ptsTo oldact .full (leBytes64 (acts (sig.truncate 32)).handler ++
               leBytes64 (acts (sig.truncate 32)).mask) ∗
             ptsTo (oldact + 0x88#64) .full (leBytes32 ((acts (sig.truncate 32)).flags.truncate 32))))
          (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _
          (alloca64_close_pts_oldSa (acts (sig.truncate 32)) hab64_nw hksa_len)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono (sepConj_mono_right _ ?_))
        refine Entails.trans ?_ (sepExists_intro _ sig)
        refine Entails.trans ?_ (sepExists_intro _ act)
        refine Entails.trans ?_ (sepExists_intro _ oldact)
        refine Entails.trans ?_ (sepExists_intro _ newSa)
        exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (Entails.refl _))
  refine AbiCallOk.conseq (Nat.le_refl 144) ?_ ?_ hV4
  · intro rb
    dsimp only [V4CallSpec.toAbiSpec]; rw [cc3_args_eq]; dsimp only [libcSigactionSetOldUninitSpec, setOldUninitV4Spec]
    refine pure_sepConj_elim_left fun ⟨hact_ne, hact_nw, hold_ne, hold_nw, hvalid⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    refine Entails.trans ?_ (sepExists_intro _ rb.x1)
    refine Entails.trans ?_ (sepExists_intro _ rb.x2)
    exact pure_sepConj_intro_left ⟨rfl, hact_ne, hact_nw, hold_ne, hold_nw, hvalid⟩ (Entails.refl _)
  · intro rb rb'
    dsimp only [V4CallSpec.toAbiSpec]; rw [cc3_args_eq, cc3_rets_eq]; dsimp only [libcSigactionSetOldUninitSpec, setOldUninitV4Spec]
    refine sepExists_elim fun sig => sepExists_elim fun act => sepExists_elim fun oldact =>
      sepExists_elim fun newSa => pure_sepConj_elim_left fun ⟨hargs, hrets⟩ => ?_
    rcases val3_eq_iff.mp hargs with ⟨hsig, hact, hold⟩
    rw [← hsig, ← hact, ← hold]
    refine Entails.trans ?_ (sepExists_intro _ newSa)
    exact pure_sepConj_intro_left (val1_eq_iff.mp hrets) (Entails.refl _)

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_set_old_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8))
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl)
      (libcSigactionSetOldUninitSpec pl dqThr dqAct thrByte acts actBs) := by
  rw [hsym]
  exact libc_sigaction_set_old_uninit_atom_ok onExit pl dqThr dqAct thrByte acts actBs
    hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0

/-- `libc_sigactionAtom` satisfies `libcSigactionSetOldSpec`. -/
theorem libc_sigaction_set_old_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.atomAddr libc_sigactionAtom.id)
      (libcSigactionCodeCtx pl)
      (libcSigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcSigactionSetOldSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧
      oldBs.length = 152 ∧
      ValidMuslSigactionSet (rb.x0.truncate 32) actBs⌝ ∗
      (ptsTo rb.x2 .full oldBs ∗
        (libcSigactionCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
         sigActionsOwn acts ∗
         sigMaskOwn 0#64 ∗
         MuslSigactionGlobals pl ∗
         ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
         ptsTo rb.x1 dqAct actBs)))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hact_ne, hact_nw, hold_ne, hold_nw, hold_len, hvalid⟩
  refine Reaches.bupd_left
    (Entails.trans
      (sepConj_mono (split_old_sigaction_buf rb.x2 oldBs hold_len) Entails.rfl)
      (bupd_frame_r _ _)) ?_
  let remSlice : SepProp :=
    ptsTo (rb.x2 + 16#64) .full ((oldBs.drop 16).take 120) ∗
    ptsTo (rb.x2 + 140#64) .full (oldBs.drop 140)
  have hframed :=
    AbiCallOk.frame remSlice
      (libc_sigaction_set_old_uninit_atom_ok onExit pl dqThr dqAct thrByte acts actBs
        hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0)
      rb 144 hsp (Nat.le_refl 144)
  dsimp only [AbiSpec.frame, libcSigactionSetOldUninitSpec] at hframed
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hframed)
  · intro pc'
    apply sepConj_mono Entails.rfl
    apply sepExists_mono
    intro rb'
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    rw [sepExists_sepConj_left]
    apply sepExists_mono
    intro newSa
    refine Entails.trans ?_
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (merge_old_sigaction_buf rb.x2 oldBs (acts (rb.x0.truncate 32)) hold_len)))))))
    dsimp only [remSlice]
    sep_perm
  · have hpure : rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧
        rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧
        ValidMuslSigactionSet (rb.x0.truncate 32) actBs :=
      ⟨hact_ne, hact_nw, hold_ne, hold_nw, hvalid⟩
    dsimp only [remSlice]
    sep_cancel

@[fn_spec "__libc_sigaction"]
theorem libc_sigaction_set_old_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8))
    (hsym : pl.symAddr "__libc_sigaction" = pl.atomAddr libc_sigactionAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none) :
    AbiCallOk onExit (pl.symAddr "__libc_sigaction")
      (libcSigactionCodeCtx pl)
      (libcSigactionSetOldSpec pl dqThr dqAct thrByte acts actBs oldBs) := by
  rw [hsym]
  exact libc_sigaction_set_old_atom_ok onExit pl dqThr dqAct thrByte acts actBs oldBs
    hsym_memcpy hsym_eintr hsym_ret hven_138 hven_170 hven_1a0

end -- public section

end VerifiedLibraries.MuslRust
