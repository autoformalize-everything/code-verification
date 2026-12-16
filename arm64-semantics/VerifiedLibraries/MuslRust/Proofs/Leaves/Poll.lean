/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallCp
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.PollDecomp

/-!
# Musl `poll` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Poll`)

Verifies `pollAtom` (`poll(fds, nfds, 0)` with zero timeout, used by Rust's
`sanitize_standard_fds` in `lang_start_internal` on `{0, 1, 2}`) via ProofLib V4 (`IoSyscallsV4`):
1. `pollZeroSpec` (`nfds = 0`, `timeout = 0`): returns `0#64`.
2. `pollStdioSpec` (`0 < nfds ≤ FsState.maxOpenFds`, `ValidPpollStdioBuf nfds ufdsBs`, `timeout = 0`):
   clears `revents` in `ufdsBs` via `ppollClearRevents` and returns `0#64`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.PollDecomp

/-! ## 1. `poll` Contracts (`nfds = 0` & Standard Descriptors `{0, 1, 2}`) -/

public section

/-- Contract for `poll(fds, 0, 0)` (`nfds = 0`, `timeout = 0`, `stackNeed := 64`). -/
@[expose] def pollZeroSpec : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜(rb.x1.truncate 32).toNat = 0 ∧ rb.x2.truncate 32 = 0#32 ∧ rb.x0.toNat ≤ USER_VA_LIMIT⌝
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝

#derive_abi_frames pollZeroSpec

/-- Contract for `poll(fds, nfds, 0)` (`0 < nfds ≤ FsState.maxOpenFds`, `timeout = 0`,
    `ValidPpollStdioBuf nfds ufdsBs`, `stackNeed := 64`, e.g. `poll(fds, 3, 0)` on `{0, 1, 2}`). -/
@[expose] def pollStdioSpec (ufdsBs rem : List (BitVec 8))
    (dq1 dq2 : Dfrac) (e1 e2 : FdEntry) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜0 < (rb.x1.truncate 32).toNat ∧
      (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds ∧
      rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
      ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs ∧
      rb.x2.truncate 32 = 0#32 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
    ptsTo rb.x0 .full ufdsBs ∗
    stdinStream rem ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo rb.x0 .full (ppollClearRevents ufdsBs) ∗
    stdinStream rem ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2

#derive_abi_frames pollStdioSpec

end -- public section

/-! ## 2. Stack `timespec` Bounds & Shared V4 Proof Helper -/

private theorem pollCtx_entails_cp (pl : LinkPlacement) :
    (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl) :=
  Entails.trans (sepConj_elim_right _ _)
    (sepConj_mono_right _ (sepConj_elim_left _ _))

private theorem pollCtx_entails_ret (pl : LinkPlacement) :
    (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
      CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
    CodeAtomLoaded syscall_retAtom pl :=
  Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))

private theorem poll_ab0_bounds {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayoutMin 64 32 [.saved, .saved, .localAlloca 0 16] ab) :
    ab 0 ≠ 0#64 ∧ (ab 0).toNat + 16 ≤ 2 ^ 64 := by
  rcases hAb with ⟨sp0, _, hMin, rfl⟩
  have hMin' : 64 ≤ sp0.toNat := hMin (by decide)
  have hOff : frameChunksAb sp0 32 [.saved, .saved, .localAlloca 0 16] 0 = sp0 - 16#64 := by
    change sp0 + BitVec.ofInt 64 (-16) = sp0 - 16#64
    bv_omega
  rw [hOff]
  have hLt : sp0.toNat < 2 ^ 64 := sp0.isLt
  have hSub : (sp0 - 16#64).toNat = sp0.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 16 ≤ sp0.toNat; omega)]
    rfl
  refine ⟨?_, by omega⟩
  intro h0
  have : (sp0 - 16#64).toNat = 0 := by rw [h0]; rfl
  omega

private def pollV4Spec
    (Φ : BitVec 64 → BitVec 64 → Prop)
    (P Q : BitVec 64 → BitVec 64 → SepProp) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 ufds, .int .w64 nfds, .int .w64 tmo] =>
      ⌜Φ ufds nfds ∧ tmo.truncate 32 = 0#32⌝ ∗ P ufds nfds
    | _ => ⌜False⌝
  post := fun args rets =>
    match rets with
    | [v] =>
      match args, v with
      | [.int .w64 ufds, .int .w64 nfds, .int .w64 _], .int .w64 r =>
        ⌜r = 0#64⌝ ∗ Q ufds nfds
      | _, _ => ⌜False⌝
    | _ => ⌜False⌝

private def sccpPpollV4Spec
    (Φ : BitVec 64 → BitVec 64 → Prop)
    (P Q : BitVec 64 → BitVec 64 → SepProp) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 nr, .int .w64 ufds, .int .w64 nfds, .int .w64 tsp, .int .w64 sigm,
       .int .w64 _, .int .w64 _] =>
      ⌜nr = SYS_PPOLL ∧ Φ ufds nfds ∧ tsp ≠ 0#64 ∧ tsp.toNat + 16 ≤ 2 ^ 64 ∧ sigm = 0#64⌝ ∗
      ptsTo tsp .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ P ufds nfds
    | _ => ⌜False⌝
  post := fun args rets =>
    match rets with
    | [v] =>
      match args, v with
      | [.int .w64 _, .int .w64 ufds, .int .w64 nfds, .int .w64 tsp, .int .w64 _,
         .int .w64 _, .int .w64 _], .int .w64 r =>
        ⌜r = 0#64⌝ ∗ ptsTo tsp .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ Q ufds nfds
      | _, _ => ⌜False⌝
    | _ => ⌜False⌝

private def pollSyscallRetOkV4Spec : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    match args with
    | [.int .w64 x0] => ⌜x0 < syscallErrThreshold⌝
    | _ => ⌜False⌝
  post := fun args rets =>
    match rets with
    | [v] =>
      match args, v with
      | [.int .w64 x0], .int .w64 r => ⌜r = x0⌝
      | _, _ => ⌜False⌝
    | _ => ⌜False⌝

set_option maxRecDepth 16384 in
private theorem poll_v4_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {abiSpec : AbiSpec}
    (Φ : BitVec 64 → BitVec 64 → Prop)
    (P Q : BitVec 64 → BitVec 64 → SepProp)
    (hStack : 64 ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ ⌜Φ rb.x0 rb.x1 ∧ rb.x2.truncate 32 = 0#32⌝ ∗ P rb.x0 rb.x1)
    (hPost : ∀ rb rb' : MachineRegs, ⌜rb'.x0 = 0#64⌝ ∗ Q rb.x0 rb.x1 ⊢ abiSpec.post rb rb')
    (hCallCp : (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
      FnSpecAt onExit (pl.symAddr "__syscall_cp")
        (V4CallSpec.toCallSpec (CallSig.c 7 1 0 .sysv) (sccpPpollV4Spec Φ P Q)))
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp : pl.veneerAt pollAtom.id 0x64 = none)
    (hven_ret : pl.veneerAt pollAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr pollAtom.id)
      (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      abiSpec := by
  let ctx := CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
    CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl
  let cpSpec := sccpPpollV4Spec Φ P Q
  let retSpec := pollSyscallRetOkV4Spec
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = cpSpec) ∨ (sym = 1 ∧ cc = 2 ∧ spec = retSpec)
      callsInd := fun _ _ _ => False }
  have hVenLive : ctx ⊢ AtomLiveVeneersLoaded pollAtom poll_hints pl := by
    refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hk _ => ?_)
    have hall : ∀ r ∈ pollAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x64 ∨ r.offset = 0x68 := by decide
    rcases hall r hr hk with h64 | h68
    · rw [h64]; exact hven_cp
    · rw [h68]; exact hven_ret
  have hNoTls : fnUsesTlsBase poll_l1 = false := by decide
  have hLower : Arm64AbiLowerSoundTermNoTpidrWithMin onExit (pl.atomAddr pollAtom.id) ctx envCtx
      poll_cc 64 .sysv (FrameChunksAbLayoutMin 64 32 [.saved, .saved, .localAlloca 0 16]) poll_l2 :=
    Arm64AbiLowerSoundTermNoTpidrWithMin.of_refines (fnHi := poll_l2) (fnLo := poll_l1)
      (hPers := (inferInstance : SepPersistent ctx)) rfl (Entails.refl _)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
        (inferInstance : SepPersistent ctx) poll_l1 ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers onExit pollAtom pl ctx
        poll_ccTable poll_cc poll_hints poll_l1 envCtx 32 (fun d => d.stackNeed)
        rfl (fun _ h => h) hNoTls (sepConj_elim_left _ _) hVenLive poll_atom_ok
        (by intro d hd; simp only [poll_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> decide)
        (by
          intro desc calleeCc sig spec hMem hCc hSig hCall
          simp only [poll_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl
          · change some cc7_1 = some calleeCc at hCc; cases hCc
            rw [callConvToCallSig?_cc7_1] at hSig; cases hSig
            rcases hCall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
            · refine ⟨rfl, ?_⟩
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using hCallCp
            · cases h01
          · change some cc1_1 = some calleeCc at hCc; cases hCc
            rw [callConvToCallSig?_cc1_1] at hSig; cases hSig
            rcases hCall with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩
            · cases h10
            · refine ⟨rfl, ?_⟩
              simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
                BitVec.add_zero] using
                fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32)
                  (callConvToCallSig?_cc1_1 32) rfl (Nat.le_refl 32)
                  (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
                  (AbiCallOk.mono_ctx (pollCtx_entails_ret pl) (syscall_ret_sym_fast_ok hsym_ret))))
  have hOkV4 : AbiCallOk onExit (pl.atomAddr pollAtom.id) ctx
      (V4CallSpec.toAbiSpec poll_cc 64 (pollV4Spec Φ P Q)) .sysv := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidrWithMin hLower ?_
    intro args ab hAb
    have ⟨hAbNe, hAbNoWrap⟩ := poll_ab0_bounds hAb
    have hAlloc : poll_l2.allocas = [{ size := 16, align := 16 }] := by
      rw [poll_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
    rw [hAlloc]
    dsimp only [pollV4Spec, allocaRes, allocaResAux]
    split
    · rename_i ufds nfds tmo
      refine Entails.trans (Q := ⌜Φ ufds nfds ∧ tmo.truncate 32 = 0#32⌝ ∗
          (ptsToUninit (ab 0) 16 ∗ P ufds nfds))
        (by sep_perm) (pure_sepConj_elim_left fun ⟨hPhi, htmo⟩ => ?_)
      -- Block 0: test sign bit of `tmo` (bit 31 = 0 since `tmo.truncate 32 = 0#32`) → branch to Block 1
      wp_erased_enter_l2
      wp_erased_steps
      rw [htmo]
      wp_erased_split hneg
      · exact False.elim (by simp [BitVec.zeroExtend] at hneg)
      · -- Block 1: `tmo = 0`, compute `tv_sec = 0`, `tv_nsec = 0`, store into `[ab 0 .. ab 0 + 16)`
        wp_erased_enter_l2
        wp_erased_steps
        have hSec0 :
            ((BitVec.zeroExtend 64
                    (BitVec.truncate 32
                        ((BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 0#32)) *
                              BitVec.signExtend 64 (bvInsertBits 16 16 19923#32 4194#32)).sshiftRight
                          38) -
                      (BitVec.truncate 32 (BitVec.zeroExtend 64 0#32)).sshiftRight 31) <<<
                  32).sshiftRight 32) = 0#64 := by decide
        have hNsec0 :
            ((BitVec.zeroExtend 64
                  ((BitVec.truncate 32 (BitVec.zeroExtend 64 0#32) -
                      (BitVec.truncate 32
                            ((BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 0#32)) *
                                  BitVec.signExtend 64 (bvInsertBits 16 16 19923#32 4194#32)).sshiftRight
                              38) -
                          (BitVec.truncate 32 (BitVec.zeroExtend 64 0#32)).sshiftRight 31) *
                        1000#32) *
                    bvInsertBits 16 16 16960#32 15#32) <<<
                32).sshiftRight 32) = 0#64 := by decide
        rw [hSec0, hNsec0, BitVec.zero_or]
        -- Combine the two 8-byte stores into `ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 0#64)`
        have hMergeTsp : (ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 0#64)) =
            ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 0#64) := by
          have hlen8 : (leBytes64 0#64).length = 8 := rfl
          rw [ptsTo_append (by rw [hlen8]; decide), hlen8]
        refine Entails.trans (Q := ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ P ufds nfds)
          (by rw [← hMergeTsp]; sep_perm) ?_
        -- Block 2: call `__syscall_cp(73, ufds, nfds, ab 0, 0, 8, 0)` and `__syscall_ret(0)`
        wp_erased_enter_l2
        wp_erased_steps
        refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := cpSpec) (F := emp)
          (postBody := fun r => ⌜r = 0#64⌝ ∗ ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ Q ufds nfds)
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (by
            simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
              BitVec.zero_or, cpSpec, sccpPpollV4Spec]
            exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
              (sepConj_mono_left emp (pure_sepConj_intro_left ⟨rfl, hPhi, hAbNe, hAbNoWrap, trivial⟩ (Entails.refl _))))
          (fun r => by
            simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
              BitVec.zero_or, cpSpec, sccpPpollV4Spec]
            exact Entails.refl _)
          (fun rets hne => by
            simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
              BitVec.zero_or, cpSpec, sccpPpollV4Spec]
            rcases rets with _ | ⟨v, _ | _⟩
            · exact Entails.refl _
            · cases v with
              | int w rv => cases w <;> first | exact False.elim (hne rv rfl) | exact Entails.refl _
              | bool _ => exact Entails.refl _
              | v128 _ => exact Entails.refl _
            · exact Entails.refl _)
          (fun r => ?_)
        refine Entails.trans (Entails.of_eq (sepConj_emp _)) (pure_sepConj_elim_left fun hr => ?_)
        subst hr
        have h0lt : (0#64 : BitVec 64) < syscallErrThreshold := by decide
        refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := retSpec)
          (F := ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ Q ufds nfds)
          (postBody := fun r2 => ⌜r2 = 0#64⌝)
          (Or.inr ⟨rfl, rfl, rfl⟩)
          (by
            simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
              List.getElem?_cons_zero, Option.getD_some, retSpec, pollSyscallRetOkV4Spec]
            exact pure_sepConj_intro_left h0lt (Entails.refl _))
          (fun r2 => by
            simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
              List.getElem?_cons_zero, Option.getD_some, retSpec, pollSyscallRetOkV4Spec]
            exact Entails.refl _)
          (fun rets hne => by
            simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
              List.getElem?_cons_zero, Option.getD_some, retSpec, pollSyscallRetOkV4Spec]
            rcases rets with _ | ⟨v, _ | _⟩
            · exact Entails.refl _
            · cases v with
              | int w rv => cases w <;> first | exact False.elim (hne rv rfl) | exact Entails.refl _
              | bool _ => exact Entails.refl _
              | v128 _ => exact Entails.refl _
            · exact Entails.refl _)
          (fun r2 => ?_)
        refine pure_sepConj_elim_left fun hr2 => ?_
        subst hr2
        wp_erased_steps
        have hUn : ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 0#64) ⊢ |==> ptsToUninit (ab 0) 16 :=
          ptsTo_uninit_of_full (ab 0) (leBytes64 0#64 ++ leBytes64 0#64)
        refine Entails.trans (sepConj_mono_left (Q ufds nfds) hUn) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        refine Entails.trans (Q := (ptsToUninit (ab 0) 16 ∗ emp) ∗ Q ufds nfds) (by sep_perm) ?_
        exact sepConj_mono (pure_sepConj_intro_left hAbNoWrap (Entails.refl _))
          (pure_sepConj_intro_left trivial (Entails.refl _))
    · exact pure_sepConj_elim_left False.elim
  exact AbiCallOk.conseq hStack (fun rb => hPre rb) (fun rb rb' => hPost rb rb') hOkV4

/-! ## 3. `pollAtom` Proofs -/

public section

/-- `pollAtom` satisfies `pollZeroSpec`. -/
theorem poll_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt pollAtom.id 0x64 = none)
    (hven_ret : pl.veneerAt pollAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr pollAtom.id)
      (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      pollZeroSpec := by
  let Φ : BitVec 64 → BitVec 64 → Prop := fun ufds nfds =>
    (nfds.truncate 32).toNat = 0 ∧ ufds.toNat ≤ USER_VA_LIMIT
  have hCallCp : (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
      FnSpecAt onExit (pl.symAddr "__syscall_cp")
        (V4CallSpec.toCallSpec (CallSig.c 7 1 0 .sysv)
          (sccpPpollV4Spec Φ (fun _ _ => emp) (fun _ _ => emp))) := by
    refine fnSpecAt_of_abiCallOk_v4 (cc := cc7_1) (stackNeed := 0)
      (callConvToCallSig?_cc7_1 0) rfl (Nat.le_refl 0)
      (fun rb => by
        dsimp only [sccpPpollV4Spec, sccpPpollZeroSpec, Φ, readCallConvArgs, cc7_1,
          aapcs64CallConv, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
        refine pure_sepConj_elim_left fun ⟨hnr, ⟨hnfds0, hufds_va⟩, htsp_ne, htsp_nw, hsig⟩ => ?_
        exact Entails.trans (by sep_perm)
          (pure_sepConj_intro_left ⟨hnr, hnfds0, htsp_ne, htsp_nw, rfl, by decide, by decide, hsig, hufds_va⟩
            (Entails.refl _)))
      (fun rb rb' => by
        change (⌜rb'.x0 = 0#64⌝ ∗ ptsTo rb.x3 .full (leBytes64 0#64 ++ leBytes64 0#64)) ⊢
          (⌜rb'.x0 = 0#64⌝ ∗ ptsTo rb.x3 .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ emp)
        sep_perm)
      (AbiCallOk.mono_ctx (pollCtx_entails_cp pl)
        (syscall_cp_ppoll_zero_sym_ok .full (leBytes64 0#64 ++ leBytes64 0#64)
          hsym_cp hsym_cp_c hndef_cp_c hven_cp_c))
  exact poll_v4_atom_ok Φ (fun _ _ => emp) (fun _ _ => emp) (Nat.le_refl 64)
    (fun rb => by
      dsimp only [pollZeroSpec, Φ]
      refine pure_elim fun ⟨h1, h2, h3⟩ => ?_
      exact pure_sepConj_intro_left ⟨⟨h1, h3⟩, h2⟩ (Entails.refl _))
    (fun _ _ => by dsimp only [pollZeroSpec]; sep_perm)
    hCallCp hsym_ret hven_cp hven_ret

@[fn_spec "poll"]
theorem poll_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "poll" = pl.atomAddr pollAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt pollAtom.id 0x64 = none)
    (hven_ret : pl.veneerAt pollAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "poll")
      (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      pollZeroSpec := by
  rw [hsym]
  exact poll_zero_atom_ok onExit pl hsym_cp hsym_cp_c hndef_cp_c hsym_ret
    hven_cp_c hven_cp hven_ret

/-- `pollAtom` satisfies `pollStdioSpec`. -/
theorem poll_stdio_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ufdsBs rem : List (BitVec 8))
    (dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt pollAtom.id 0x64 = none)
    (hven_ret : pl.veneerAt pollAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.atomAddr pollAtom.id)
      (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (pollStdioSpec ufdsBs rem dq1 dq2 e1 e2) := by
  let Φ : BitVec 64 → BitVec 64 → Prop := fun ufds nfds =>
    0 < (nfds.truncate 32).toNat ∧
    (nfds.truncate 32).toNat ≤ FsState.maxOpenFds ∧
    ufds.toNat + (nfds.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
    ValidPpollStdioBuf (nfds.truncate 32).toNat ufdsBs ∧
    (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
    (e2.kind = .stdio ∨ e2.kind = .localFile)
  let P : BitVec 64 → BitVec 64 → SepProp := fun ufds _ =>
    ptsTo ufds .full ufdsBs ∗ stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2
  let Q : BitVec 64 → BitVec 64 → SepProp := fun ufds _ =>
    ptsTo ufds .full (ppollClearRevents ufdsBs) ∗ stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2
  have hCallCp : (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl) ⊢
      FnSpecAt onExit (pl.symAddr "__syscall_cp")
        (V4CallSpec.toCallSpec (CallSig.c 7 1 0 .sysv) (sccpPpollV4Spec Φ P Q)) := by
    refine fnSpecAt_of_abiCallOk_v4 (cc := cc7_1) (stackNeed := 0)
      (callConvToCallSig?_cc7_1 0) rfl (Nat.le_refl 0)
      (fun rb => by
        dsimp only [sccpPpollV4Spec, sccpPpollStdioSpec, Φ, P, readCallConvArgs, cc7_1,
          aapcs64CallConv, Arm64Loc.readMachineRegs, MachineRegs.readGpr]
        refine pure_sepConj_elim_left fun ⟨hnr, ⟨h1, h2, h3, h4, he1, he2⟩, htsp_ne, htsp_nw, hsig⟩ => ?_
        refine Entails.trans (Q := ptsTo rb.x1 .full ufdsBs ∗
            ptsTo rb.x3 .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2) (by sep_perm) ?_
        exact pure_sepConj_intro_left
          ⟨hnr, h1, h2, h3, h4, htsp_ne, htsp_nw, rfl, by decide, by decide, hsig, he1, he2⟩
          (Entails.refl _))
      (fun rb rb' => by
        change (⌜rb'.x0 = 0#64⌝ ∗ ptsTo rb.x1 .full (ppollClearRevents ufdsBs) ∗
            ptsTo rb.x3 .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
            stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2) ⊢
          (⌜rb'.x0 = 0#64⌝ ∗ ptsTo rb.x3 .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ Q rb.x1 rb.x2)
        dsimp only [Q]
        sep_perm)
      (AbiCallOk.mono_ctx (pollCtx_entails_cp pl)
        (syscall_cp_ppoll_stdio_sym_ok ufdsBs (leBytes64 0#64 ++ leBytes64 0#64) rem
          .full dq1 dq2 e1 e2 hsym_cp hsym_cp_c hndef_cp_c hven_cp_c))
  exact poll_v4_atom_ok Φ P Q (Nat.le_refl 64)
    (fun rb => by
      dsimp only [pollStdioSpec, Φ, P]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, htmo, he1, he2⟩ => ?_
      exact pure_sepConj_intro_left ⟨⟨h1, h2, h3, h4, he1, he2⟩, htmo⟩ (Entails.refl _))
    (fun _ _ => by dsimp only [pollStdioSpec, Q]; exact Entails.refl _)
    hCallCp hsym_ret hven_cp hven_ret

@[fn_spec "poll"]
theorem poll_stdio_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ufdsBs rem : List (BitVec 8))
    (dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hsym : pl.symAddr "poll" = pl.atomAddr pollAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt pollAtom.id 0x64 = none)
    (hven_ret : pl.veneerAt pollAtom.id 0x68 = none) :
    AbiCallOk onExit (pl.symAddr "poll")
      (CodeAtomLoaded pollAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (pollStdioSpec ufdsBs rem dq1 dq2 e1 e2) := by
  rw [hsym]
  exact poll_stdio_atom_ok onExit pl ufdsBs rem dq1 dq2 e1 e2
    hsym_cp hsym_cp_c hndef_cp_c hsym_ret hven_cp_c hven_cp hven_ret

end -- public section

end VerifiedLibraries.MuslRust
