/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.SyscallCp
import VerifiedLibraries.Musl.Proofs.SyscallRet
import VerifiedLibraries.Musl.Generated.ReadV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# Musl `read` Proof (`VerifiedLibraries.Musl.Proofs.Read`)

Verifies `readAtom` (`read(0, buf, count)` on standard input) against `muslStdinReadSpec rem`
using the out-of-source generated `NoTpidr` V4 certificate (`Generated/ReadV4`) and
`ProofLib.V4.Shallow` (`WorldState (FdTable × UninitBuf)`, `V4CallSpec.ofShallowWorldAt`,
`wp_erased_call`, `RegionLiftTerm`), composing `syscall_cp_read_sym_ok` (`bl __syscall_cp`) and
`syscall_ret_sym_fast_ok` (`b __syscall_ret` tail-call).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.ReadV4

private theorem abiCallOk_of_regionLiftTerm_noTpidr_noAllocas_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → List Val → WorldState U → Prop} {exitPost : RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hAlloc : fn.allocas = []) (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : WorldState U, ⌜pre args args w⌝ ∗ interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => callSpec.post args rets)
        (fun rets => callSpec.post args rets)
        (fun out _ => onExit out) stSpec rv (pre args) exitPost) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_noAllocas hAlloc hLower fun args ab => ?_
  refine Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
  exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab) hPreW)

private def stdinOnlyFdState : ShallowState FdTable SepProp where
  interpState := fun tbl => stdinStream ((tbl 0#32).map fdStreamRemaining |>.getD [])

private def readWorldState : ShallowState (FdTable × UninitBuf) SepProp :=
  ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep) stdinOnlyFdState uninitBufState

private def readV4Spec (rem : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 fd, .int .w64 buf, .int .w64 cnt] =>
        ⌜fd.truncate 32 = 0#32 ∧ cnt < Pure.syscallErrThreshold ∧
          (cnt = 0#64 → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
        ptsToUninit buf cnt.toNat ∗
        stdinStream rem
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 buf, .int .w64 cnt] =>
        match rets with
        | [.int .w64 ret] =>
            let n := min cnt.toNat MAX_RW_COUNT
            let chunk := rem.take n
            ⌜ret = BitVec.ofNat 64 chunk.length⌝ ∗
            ptsTo buf .full chunk ∗
            ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length) ∗
            stdinStream (rem.drop n)
        | _ => ⌜False⌝
    | _ => ⌜False⌝

private def sccpReadWorldV4Spec (ccId : CallConvId) (rem : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 nr, .int .w64 fd, .int .w64 buf, .int .w64 cnt, _, _, _] =>
        ⌜nr = 63#64 ∧ fd.truncate 32 = 0#32 ∧ (cnt = 0#64 → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
        interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) readWorldState
          ⟨⟨[], fun _ => []⟩, (mkStdinFdTable rem, ⟨buf, cnt.toNat⟩)⟩
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [_, _, .int .w64 buf, .int .w64 cnt, _, _, _] =>
        match rets with
        | [.int .w64 ret] =>
            let n := min cnt.toNat MAX_RW_COUNT
            let res := (mkStdinFdTable rem).readFd 0#32 n
            ⌜ret = BitVec.ofNat 64 res.2.length⌝ ∗
            interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) readWorldState
              ⟨MemState.ofSingleMut buf res.2,
                (res.1, ⟨buf + BitVec.ofNat 64 res.2.length, cnt.toNat - res.2.length⟩)⟩
        | _ => ⌜False⌝
    | _ => ⌜False⌝

private def syscallRetOkSummary : CallSummary Arm64.RegWidth where
  params := []
  consumed := []
  pre := fun args _ _ =>
    match args with
    | [.int .w64 r] => r < Pure.syscallErrThreshold
    | _ => False
  post := fun args _ _ rets outs fresh =>
    outs = [] ∧ fresh = [] ∧ rets = args

private theorem mkStdinFdTable_readFd_eq (rem : List (BitVec 8)) (n : Nat) :
    ((mkStdinFdTable rem).readFd 0#32 n).2 = rem.take n ∧
    (((mkStdinFdTable rem).readFd 0#32 n).1 0#32 |>.map fdStreamRemaining |>.getD []) =
      rem.drop n := by
  have hRead : (mkStdinFdTable rem).readFd 0#32 n =
      ((mkStdinFdTable rem).setFd 0#32
        (some { stdinFdStream rem with pos := min n rem.length }), rem.take n) := by
    simp only [FdTable.readFd, FdStream.readChunk, mkStdinFdTable, openFd_eq, stdinFdStream,
      Option.map_some, Option.getD_some, Bool.not_true, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, Nat.sub_zero, Nat.zero_add, List.drop_zero]
    have hTake : rem.take (min n rem.length) = rem.take n := by
      rw [List.take_eq_take_iff]; omega
    rw [hTake]
  refine ⟨by rw [hRead], ?_⟩
  rw [hRead]
  simp only [setFd_eq, Option.map_some, Option.getD_some, fdStreamRemaining, stdinFdStream]
  by_cases hle : n ≤ rem.length
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by omega),
      List.drop_eq_nil_of_le (by omega)]

private theorem truncate32_sxtw (fd : BitVec 64) :
    (BitVec.sshiftRight (fd <<< (32#64).toNat) (32#64).toNat).truncate 32 = fd.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  have h32 : (32#64).toNat = 32 := rfl
  rw [h32]
  have hLt : 32 + i < 64 := by omega
  have hNotGe : ¬ (64 ≤ i) := by omega
  have hNotLt : ¬ (32 + i < 32) := by omega
  simp [hLt, hNotGe, hNotLt]

private theorem take_clamped_len_lt_syscallErrThreshold (rem : List (BitVec 8)) {cnt : BitVec 64}
    (hcnt : cnt < Pure.syscallErrThreshold) :
    BitVec.ofNat 64 (rem.take (min cnt.toNat MAX_RW_COUNT)).length < Pure.syscallErrThreshold := by
  rw [BitVec.lt_def] at hcnt ⊢
  rw [List.length_take, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := Pure.syscallErrThreshold.isLt; omega)]
  omega

public section

/-- `readAtom` satisfies `muslStdinReadSpec rem`. -/
theorem read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8))
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt readAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr readAtom.id)
      (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdinReadSpec rem) := by
  let ctx :=
    CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
    CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = sccpReadWorldV4Spec 1 rem) ∨
        (sym = 1 ∧ cc = 2 ∧ ∃ w : WorldState (FdTable × UninitBuf),
          spec = V4CallSpec.ofShallowWorldAt 2 readWorldState syscallRetOkSummary w [])
      callsInd := fun _ _ _ => False
      callConvs := read_ccTable }
  have hCode : ctx ⊢ CodeAtomLoaded readAtom pl := sepConj_elim_left _ _
  have hVen : ctx ⊢ AtomVeneersLoaded readAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      dsimp only [readAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption)
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidr
    onExit readAtom pl ctx read_ccTable read_cc read_hints read_l1 envCtx
    rfl (fun _ h => h) hCode hVen Generated.ReadV4.read_atom_ok read_no_tpidr
    (fun desc calleeCc sig s hMem hLu hSig hCall => by
      dsimp only [read_hints] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · dsimp only [envCtx] at hCall
        rcases hCall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
        · refine ⟨by rfl, ?_⟩
          have hTarget : pl.resolveTarget (.sym "__syscall_cp" false) 0 =
              pl.symAddr "__syscall_cp" := by
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [hTarget]
          have hCcEq : calleeCc = aapcs64CallConv 7 1 0 0 false := by
            have := Option.some.inj hLu; rw [← this]; rfl
          subst hCcEq
          have hArgs7 : ∀ rb, readCallConvArgs (aapcs64CallConv 7 1 0 0 false) rb =
              [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3,
               .int .w64 rb.x4, .int .w64 rb.x5, .int .w64 rb.x6] := fun _ => rfl
          have hRets1 : ∀ rb', readCallConvRets (aapcs64CallConv 7 1 0 0 false) rb' =
              [.int .w64 rb'.x0] := fun _ => rfl
          refine fnSpecAt_of_abiCallOk_v4 hSig (abiSpec := sccpReadSpec rem) (Nat.le_refl 0)
            (fun rb => by
              rw [hArgs7]
              dsimp only [sccpReadWorldV4Spec, sccpReadSpec]
              simp only [readWorldState, interpWorld, ShallowState.prod, stdinOnlyFdState,
                uninitBufState, mkStdinFdTable, openFd_eq, stdinFdStream, fdStreamRemaining,
                interp, interpFrom, ipm_atomsep_sepConj, ipm_atomsep_emp, Option.map_some,
                Option.getD_some, List.drop_zero, emp_sepConj]
              sep_perm)
            (fun rb rb' => by
              rw [hArgs7, hRets1]
              dsimp only [sccpReadWorldV4Spec, sccpReadSpec]
              obtain ⟨hChunk, hRem⟩ := mkStdinFdTable_readFd_eq rem (min rb.x3.toNat MAX_RW_COUNT)
              simp only [readWorldState, interpWorld, ShallowState.prod, stdinOnlyFdState,
                uninitBufState, ipm_atomsep_sepConj, interp_ofSingleMut, hChunk, hRem]
              sep_perm)
            ((syscall_cp_read_sym_ok rem hsym_cp hsym_cp_c hndef_cp_c hven_cp_c).mono_ctx
              (Entails.trans (sepConj_elim_right _ _) (by
                rw [← sepConj_assoc]; exact sepConj_elim_left _ _)))
        · cases h01
      · dsimp only [envCtx] at hCall
        rcases hCall with ⟨h10, _, _⟩ | ⟨_, _, w, rfl⟩
        · cases h10
        · refine ⟨by rfl, ?_⟩
          have hTarget : pl.resolveTarget (.sym "__syscall_ret" false) 0 =
              pl.symAddr "__syscall_ret" := by
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [hTarget]
          have hCcEq : calleeCc = aapcs64CallConv 1 1 0 0 false := by
            have := Option.some.inj hLu; rw [← this]; rfl
          subst hCcEq
          have hArgs1 : ∀ rb, readCallConvArgs (aapcs64CallConv 1 1 0 0 false) rb =
              [.int .w64 rb.x0] := fun _ => rfl
          have hRets1 : ∀ rb', readCallConvRets (aapcs64CallConv 1 1 0 0 false) rb' =
              [.int .w64 rb'.x0] := fun _ => rfl
          have hFramed := (syscall_ret_sym_fast_ok (onExit := onExit) hsym_ret).frame
            (R := interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) readWorldState w)
          refine fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl 0)
            (fun rb => by
              rw [hArgs1]
              dsimp only [V4CallSpec.ofShallowWorldAt, syscallRetOkSummary, AbiSpec.frame,
                syscallRetOkSpec]
              refine pure_sepConj_elim_left fun ⟨_, hlt⟩ => ?_
              exact pure_sepConj_intro_left hlt (Entails.refl _))
            (fun rb rb' => by
              rw [hArgs1, hRets1]
              dsimp only [V4CallSpec.ofShallowWorldAt, syscallRetOkSummary, AbiSpec.frame,
                syscallRetOkSpec]
              refine pure_sepConj_elim_left fun hEq => ?_
              refine Entails.trans ?_ (sepExists_intro _ [])
              refine Entails.trans ?_ (sepExists_intro _ [])
              refine pure_sepConj_intro_left ⟨rfl, rfl, by rw [hEq]⟩ ?_
              simp only [MemState.applyCall, WorldState.withMem]
              exact Entails.refl _)
            (hFramed.mono_ctx
              (Entails.trans (sepConj_elim_right _ _)
                (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))))
  let prePred : List Val → List Val → WorldState (FdTable × UninitBuf) → Prop :=
    fun args args' w =>
      args' = args ∧
      ∃ fd buf cnt : BitVec 64,
        args = [.int .w64 fd, .int .w64 buf, .int .w64 cnt] ∧
        fd.truncate 32 = 0#32 ∧ cnt < Pure.syscallErrThreshold ∧
        (cnt = 0#64 → buf.toNat ≤ USER_VA_LIMIT) ∧
        w = ⟨⟨[], fun _ => []⟩, (mkStdinFdTable rem, ⟨buf, cnt.toNat⟩)⟩
  have hAbi : AbiCallOk onExit (pl.atomAddr readAtom.id) ctx
      (V4CallSpec.toAbiSpec read_cc 16 (readV4Spec rem)) := by
    refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas_args (stSpec := readWorldState)
      (rv := { entry := 0, bodyBlocks := [0], exits := [] })
      (pre := prePred) (exitPost := fun _ _ _ => False)
      rfl rfl rfl hLower (fun args => ?_) (fun args ab => ?_)
    · dsimp only [readV4Spec, prePred]
      split
      · rename_i fd buf cnt
        refine pure_sepConj_elim_left fun ⟨hfd, hcnt, hzero⟩ => ?_
        let w0 : WorldState (FdTable × UninitBuf) :=
          ⟨⟨[], fun _ => []⟩, (mkStdinFdTable rem, ⟨buf, cnt.toNat⟩)⟩
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨rfl, fd, buf, cnt, rfl, hfd, hcnt, hzero, rfl⟩ ?_
        simp only [w0, readWorldState, interpWorld, ShallowState.prod, stdinOnlyFdState,
          uninitBufState, mkStdinFdTable, openFd_eq, stdinFdStream, fdStreamRemaining,
          interp, interpFrom, ipm_atomsep_sepConj, ipm_atomsep_emp, Option.map_some,
          Option.getD_some, List.drop_zero, emp_sepConj]
        sep_perm
      · exact pure_elim False.elim
    · intro args' w F hPreW _
      simp only [arm64_logic_entails, arm64_logic_sepConj]
      rcases hPreW with ⟨rfl, fd, buf, cnt, rfl, hfd, hcnt, hzero, rfl⟩
      wp_erased_steps
      simp only [BitVec.zero_or]
      wp_erased_call (Or.inl ⟨rfl, rfl, rfl⟩ : envCtx.calls 0 1 (sccpReadWorldV4Spec 1 rem)) with F
      · dsimp only [sccpReadWorldV4Spec]
        refine sepConj_mono_left F (pure_sepConj_intro_left ?_ (Entails.refl _))
        exact ⟨rfl, (truncate32_sxtw fd).trans hfd, hzero⟩
      · intro rets
        dsimp only [sccpReadWorldV4Spec]
        split
        · rename_i ret
          refine Entails.trans (Q := ⌜ret = BitVec.ofNat 64 ((mkStdinFdTable rem).readFd 0#32
              (min cnt.toNat MAX_RW_COUNT)).2.length⌝ ∗
            (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) readWorldState
              ⟨MemState.ofSingleMut buf ((mkStdinFdTable rem).readFd 0#32
                (min cnt.toNat MAX_RW_COUNT)).2,
                (((mkStdinFdTable rem).readFd 0#32 (min cnt.toNat MAX_RW_COUNT)).1,
                  ⟨buf + BitVec.ofNat 64 ((mkStdinFdTable rem).readFd 0#32
                    (min cnt.toNat MAX_RW_COUNT)).2.length,
                    cnt.toNat - ((mkStdinFdTable rem).readFd 0#32
                      (min cnt.toNat MAX_RW_COUNT)).2.length⟩)⟩ ∗ F)) (by sep_perm) ?_
          refine pure_sepConj_elim_left fun hret => ?_
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          let res := (mkStdinFdTable rem).readFd 0#32 (min cnt.toNat MAX_RW_COUNT)
          let w1 : WorldState (FdTable × UninitBuf) :=
            ⟨MemState.ofSingleMut buf res.2,
              (res.1, ⟨buf + BitVec.ofNat 64 res.2.length, cnt.toNat - res.2.length⟩)⟩
          have hCallRet : envCtx.calls 1 2
              (V4CallSpec.ofShallowWorldAt 2 readWorldState syscallRetOkSummary w1 []) :=
            Or.inr ⟨rfl, rfl, w1, rfl⟩
          refine wpTerm_tailCall_erased (A := arm64V4Arch) (F := F) hCallRet ?_ (fun tailRets => ?_)
          · simp only [arm64_logic_entails, arm64_logic_sepConj, V4CallSpec.ofShallowWorldAt,
              syscallRetOkSummary, envGetList, envGet, List.map_cons, List.map_nil,
              List.getD_cons_zero]
            obtain ⟨hChunk, _⟩ := mkStdinFdTable_readFd_eq rem (min cnt.toNat MAX_RW_COUNT)
            refine sepConj_mono_left F (pure_sepConj_intro_left ?_ (Entails.refl _))
            refine ⟨InstOk.of_all_immut rfl rfl rfl, ?_⟩
            rw [hret, show res.2 = rem.take (min cnt.toNat MAX_RW_COUNT) from hChunk]
            exact take_clamped_len_lt_syscallErrThreshold rem hcnt
          · simp only [arm64_logic_entails, arm64_logic_sepConj, V4CallSpec.ofShallowWorldAt,
              syscallRetOkSummary, envGetList, envGet, List.map_cons, List.map_nil,
              List.getD_cons_zero]
            refine Entails.trans (sepConj_elim_left _ _) ?_
            refine sepExists_elim fun outs => sepExists_elim fun fresh =>
              pure_sepConj_elim_left fun ⟨hOuts, hFresh, hRets⟩ => ?_
            subst hOuts; subst hFresh; subst hRets
            obtain ⟨hChunk, hRem⟩ := mkStdinFdTable_readFd_eq rem (min cnt.toNat MAX_RW_COUNT)
            simp only [readV4Spec, MemState.applyCall, MemState.applyWrites, MemState.applyConsumed,
              MemState.applyFresh, WorldState.withMem, w1, readWorldState, interpWorld,
              ShallowState.prod, stdinOnlyFdState, uninitBufState, ipm_atomsep_sepConj, hret,
              show res.2 = rem.take (min cnt.toNat MAX_RW_COUNT) from hChunk,
              show (res.1 0#32 |>.map fdStreamRemaining |>.getD []) =
                rem.drop (min cnt.toNat MAX_RW_COUNT) from hRem]
            rw [show interp (L := AtomSep.IPM.instIpmLogicAtomSep)
                (MemState.ofSingleMut buf (rem.take (min cnt.toNat MAX_RW_COUNT))) =
              ptsTo buf .full (rem.take (min cnt.toNat MAX_RW_COUNT)) from interp_ofSingleMut _ _]
            refine pure_sepConj_intro_left (by rw [hChunk]) ?_
            sep_perm
        · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  exact AbiCallOk.conseq (Nat.le_refl 16) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "read"]
theorem read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8))
    (hsym : pl.symAddr "read" = pl.atomAddr readAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt readAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt readAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "read")
      (CodeAtomLoaded readAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdinReadSpec rem) := by
  rw [hsym]
  exact read_atom_ok onExit pl rem hsym_cp hsym_cp_c hndef_cp_c hsym_ret
    hven_cp_c hven_cp hven_ret

end

end VerifiedLibraries.Musl
