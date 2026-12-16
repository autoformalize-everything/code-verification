/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.Read
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.SyscallCp
import VerifiedLibraries.Musl.Proofs.SyscallRet
import VerifiedLibraries.Musl.Generated.WriteV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# Musl `write` Proof & `MuslStdioIface` Packaging (`VerifiedLibraries.Musl.Proofs.Write`)

Verifies `writeAtom` (`write(1, buf, count)` on standard output) against
`muslStdoutWriteSpec dq bs outBytes` using the out-of-source generated `NoTpidr` V4 certificate
(`Generated/WriteV4`) and `ProofLib.V4.Shallow` (`WorldState FdTable`, `Origins`
`MemState.ofSingleImmut`, `V4CallSpec.ofShallowWorldAt`, `wp_erased_call`, `RegionLiftTerm`),
composing `syscall_cp_write_sym_ok` (`bl __syscall_cp`) and `syscall_ret_sym_fast_ok`
(`b __syscall_ret` tail-call), and packages `read_sym_ok` and `write_sym_ok` into `MuslStdioIface`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.WriteV4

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

private def stdoutOnlyFdState : ShallowState FdTable SepProp where
  interpState := fun tbl => stdoutStream ((tbl 1#32).map FdStream.buf |>.getD [])

private def writeV4Spec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 fd, .int .w64 buf, .int .w64 cnt] =>
        ⌜fd.truncate 32 = 1#32 ∧ cnt.toNat = bs.length ∧ cnt < Pure.syscallErrThreshold ∧
          (bs = [] → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
        ptsTo buf dq bs ∗
        stdoutStream outBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 buf, .int .w64 _] =>
        match rets with
        | [.int .w64 ret] =>
            let n := min bs.length MAX_RW_COUNT
            ⌜ret = BitVec.ofNat 64 n⌝ ∗
            ptsTo buf dq bs ∗
            stdoutStream (outBytes ++ bs.take n)
        | _ => ⌜False⌝
    | _ => ⌜False⌝

private def sccpWriteWorldV4Spec (ccId : CallConvId) (dq : Dfrac) (bs outBytes : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 nr, .int .w64 fd, .int .w64 buf, .int .w64 cnt, _, _, _] =>
        ⌜nr = 64#64 ∧ fd.truncate 32 = 1#32 ∧ cnt.toNat = bs.length ∧
          (bs = [] → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
        interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stdoutOnlyFdState
          ⟨MemState.ofSingleImmut buf dq bs, mkStdoutFdTable outBytes⟩
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [_, _, .int .w64 buf, _, _, _, _] =>
        match rets with
        | [.int .w64 ret] =>
            let n := min bs.length MAX_RW_COUNT
            let res := (mkStdoutFdTable outBytes).writeFd 1#32 (bs.take n)
            ⌜ret = BitVec.ofNat 64 res.2⌝ ∗
            interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stdoutOnlyFdState
              ⟨MemState.ofSingleImmut buf dq bs, res.1⟩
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

private theorem mkStdoutFdTable_writeFd_eq (bs outBytes : List (BitVec 8)) :
    let n := min bs.length MAX_RW_COUNT
    ((mkStdoutFdTable outBytes).writeFd 1#32 (bs.take n)).2 = n ∧
    (((mkStdoutFdTable outBytes).writeFd 1#32 (bs.take n)).1 1#32 |>.map FdStream.buf |>.getD []) =
      outBytes ++ bs.take n := by
  intro n
  have hWrite : (mkStdoutFdTable outBytes).writeFd 1#32 (bs.take n) =
      ((mkStdoutFdTable outBytes).setFd 1#32
        (some { stdoutFdStream outBytes with
          pos := outBytes.length + (bs.take n).length,
          buf := outBytes ++ bs.take n }),
        (bs.take n).length) := by
    simp only [FdTable.writeFd, FdStream.writeChunk, mkStdoutFdTable, openFd_eq, stdoutFdStream,
      Option.map_some, Option.getD_some, Bool.not_true, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, Nat.sub_self, List.replicate_zero, List.take_length, List.append_nil,
      List.drop_eq_nil_of_le (Nat.le_add_right _ _)]
  have hTakeLen : (bs.take n).length = n := by simp [n]
  refine ⟨by rw [hWrite, hTakeLen], ?_⟩
  rw [hWrite]; simp [setFd_eq, stdoutFdStream]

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

private theorem clamped_len_lt_syscallErrThreshold {len : Nat} {cnt : BitVec 64}
    (hlen : cnt.toNat = len) (hcnt : cnt < Pure.syscallErrThreshold) :
    BitVec.ofNat 64 (min len MAX_RW_COUNT) < Pure.syscallErrThreshold := by
  rw [BitVec.lt_def] at hcnt ⊢
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := Pure.syscallErrThreshold.isLt; omega)]
  omega

public section

/-- `writeAtom` satisfies `muslStdoutWriteSpec dq bs outBytes`. -/
theorem write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.atomAddr writeAtom.id)
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdoutWriteSpec dq bs outBytes) := by
  let ctx :=
    CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
    CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = sccpWriteWorldV4Spec 1 dq bs outBytes) ∨
        (sym = 1 ∧ cc = 2 ∧ ∃ w : WorldState FdTable,
          spec = V4CallSpec.ofShallowWorldAt 2 stdoutOnlyFdState syscallRetOkSummary w [])
      callsInd := fun _ _ _ => False
      callConvs := write_ccTable }
  have hCode : ctx ⊢ CodeAtomLoaded writeAtom pl := sepConj_elim_left _ _
  have hVen : ctx ⊢ AtomVeneersLoaded writeAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      dsimp only [writeAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> assumption)
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidr
    onExit writeAtom pl ctx write_ccTable write_cc write_hints write_l1 envCtx
    rfl (fun _ h => h) hCode hVen Generated.WriteV4.write_atom_ok write_no_tpidr
    (fun desc calleeCc sig s hMem hLu hSig hCall => by
      dsimp only [write_hints] at hMem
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
          refine fnSpecAt_of_abiCallOk_v4 hSig (abiSpec := sccpWriteSpec dq bs outBytes)
            (Nat.le_refl 0)
            (fun rb => by
              rw [hArgs7]
              dsimp only [sccpWriteWorldV4Spec, sccpWriteSpec]
              simp only [stdoutOnlyFdState, interpWorld, mkStdoutFdTable, openFd_eq, stdoutFdStream,
                ipm_atomsep_sepConj, Option.map_some, Option.getD_some, interp_ofSingleImmut]
              sep_perm)
            (fun rb rb' => by
              rw [hArgs7, hRets1]
              dsimp only [sccpWriteWorldV4Spec, sccpWriteSpec]
              obtain ⟨hWritten, hOut⟩ := mkStdoutFdTable_writeFd_eq bs outBytes
              simp only [stdoutOnlyFdState, interpWorld, ipm_atomsep_sepConj,
                interp_ofSingleImmut, hWritten, hOut]
              sep_perm)
            ((syscall_cp_write_sym_ok dq bs outBytes hsym_cp hsym_cp_c hndef_cp_c hven_cp_c).mono_ctx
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
            (R := interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stdoutOnlyFdState w)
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
  let prePred : List Val → List Val → WorldState FdTable → Prop :=
    fun args args' w =>
      args' = args ∧
      ∃ fd buf cnt : BitVec 64,
        args = [.int .w64 fd, .int .w64 buf, .int .w64 cnt] ∧
        fd.truncate 32 = 1#32 ∧ cnt.toNat = bs.length ∧ cnt < Pure.syscallErrThreshold ∧
        (bs = [] → buf.toNat ≤ USER_VA_LIMIT) ∧
        w = ⟨MemState.ofSingleImmut buf dq bs, mkStdoutFdTable outBytes⟩
  have hAbi : AbiCallOk onExit (pl.atomAddr writeAtom.id) ctx
      (V4CallSpec.toAbiSpec write_cc 16 (writeV4Spec dq bs outBytes)) := by
    refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas_args (stSpec := stdoutOnlyFdState)
      (rv := { entry := 0, bodyBlocks := [0], exits := [] })
      (pre := prePred) (exitPost := fun _ _ _ => False)
      rfl rfl rfl hLower (fun args => ?_) (fun args ab => ?_)
    · dsimp only [writeV4Spec, prePred]
      split
      · rename_i fd buf cnt
        refine pure_sepConj_elim_left fun ⟨hfd, hlen, hcnt, hzero⟩ => ?_
        let w0 : WorldState FdTable :=
          ⟨MemState.ofSingleImmut buf dq bs, mkStdoutFdTable outBytes⟩
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨rfl, fd, buf, cnt, rfl, hfd, hlen, hcnt, hzero, rfl⟩ ?_
        simp only [w0, stdoutOnlyFdState, interpWorld, mkStdoutFdTable, openFd_eq, stdoutFdStream,
          ipm_atomsep_sepConj, Option.map_some, Option.getD_some, interp_ofSingleImmut]
        exact Entails.refl _
      · exact pure_elim False.elim
    · intro args' w F hPreW _
      simp only [arm64_logic_entails, arm64_logic_sepConj]
      rcases hPreW with ⟨rfl, fd, buf, cnt, rfl, hfd, hlen, hcnt, hzero, rfl⟩
      wp_erased_steps
      simp only [BitVec.zero_or]
      wp_erased_call
        (Or.inl ⟨rfl, rfl, rfl⟩ : envCtx.calls 0 1 (sccpWriteWorldV4Spec 1 dq bs outBytes)) with F
      · dsimp only [sccpWriteWorldV4Spec]
        refine sepConj_mono_left F (pure_sepConj_intro_left ?_ (Entails.refl _))
        exact ⟨rfl, (truncate32_sxtw fd).trans hfd, hlen, hzero⟩
      · intro rets
        dsimp only [sccpWriteWorldV4Spec]
        split
        · rename_i ret
          let n := min bs.length MAX_RW_COUNT
          let res := (mkStdoutFdTable outBytes).writeFd 1#32 (bs.take n)
          refine Entails.trans (Q := ⌜ret = BitVec.ofNat 64 res.2⌝ ∗
            (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stdoutOnlyFdState
              ⟨MemState.ofSingleImmut buf dq bs, res.1⟩ ∗ F)) (by sep_perm) ?_
          refine pure_sepConj_elim_left fun hret => ?_
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          refine wpOps_nil_erased (A := arm64V4Arch) ?_
          let w1 : WorldState FdTable := ⟨MemState.ofSingleImmut buf dq bs, res.1⟩
          have hCallRet : envCtx.calls 1 2
              (V4CallSpec.ofShallowWorldAt 2 stdoutOnlyFdState syscallRetOkSummary w1 []) :=
            Or.inr ⟨rfl, rfl, w1, rfl⟩
          refine wpTerm_tailCall_erased (A := arm64V4Arch) (F := F) hCallRet ?_ (fun tailRets => ?_)
          · simp only [arm64_logic_entails, arm64_logic_sepConj, V4CallSpec.ofShallowWorldAt,
              syscallRetOkSummary, envGetList, envGet, List.map_cons, List.map_nil,
              List.getD_cons_zero]
            obtain ⟨hWritten, _⟩ := mkStdoutFdTable_writeFd_eq bs outBytes
            refine sepConj_mono_left F (pure_sepConj_intro_left ?_ (Entails.refl _))
            refine ⟨InstOk.of_all_immut rfl rfl rfl, ?_⟩
            rw [hret, show res.2 = n from hWritten]
            exact clamped_len_lt_syscallErrThreshold hlen hcnt
          · simp only [arm64_logic_entails, arm64_logic_sepConj, V4CallSpec.ofShallowWorldAt,
              syscallRetOkSummary, envGetList, envGet, List.map_cons, List.map_nil,
              List.getD_cons_zero]
            refine Entails.trans (sepConj_elim_left _ _) ?_
            refine sepExists_elim fun outs => sepExists_elim fun fresh =>
              pure_sepConj_elim_left fun ⟨hOuts, hFresh, hRets⟩ => ?_
            subst hOuts; subst hFresh; subst hRets
            obtain ⟨hWritten, hOut⟩ := mkStdoutFdTable_writeFd_eq bs outBytes
            simp only [writeV4Spec, MemState.applyCall, MemState.applyWrites,
              MemState.applyConsumed, MemState.applyFresh, WorldState.withMem, w1,
              stdoutOnlyFdState, interpWorld, ipm_atomsep_sepConj, hret,
              show (res.1 1#32 |>.map FdStream.buf |>.getD []) = outBytes ++ bs.take n from hOut]
            rw [show interp (L := AtomSep.IPM.instIpmLogicAtomSep) (MemState.ofSingleImmut buf dq bs) =
              ptsTo buf dq bs from interp_ofSingleImmut _ _ _]
            refine pure_sepConj_intro_left (by rw [show res.2 = n from hWritten]) ?_
            exact Entails.refl _
        · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  exact AbiCallOk.conseq (Nat.le_refl 16) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "write"]
theorem write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "write" = pl.atomAddr writeAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "write")
      (CodeAtomLoaded writeAtom pl ∗ CodeAtomLoaded syscall_cpAtom pl ∗
        CodeAtomLoaded syscall_cp_cAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
      (muslStdoutWriteSpec dq bs outBytes) := by
  rw [hsym]
  exact write_atom_ok onExit pl dq bs outBytes hsym_cp hsym_cp_c hndef_cp_c hsym_ret
    hven_cp_c hven_cp hven_ret

/-! ## Existential `MuslStdioIface` Instance (`muslStdioCtx`, `muslStdioIface`) -/

/-- Combined persistent code-atom footprint for musl's `read` and `write` standard-stream wrappers. -/
@[expose] def muslStdioCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded syscall_cpAtom pl ∗
  CodeAtomLoaded syscall_cp_cAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentMuslStdioCtx (pl : LinkPlacement) : SepPersistent (muslStdioCtx pl) := by
  unfold muslStdioCtx
  infer_instance

/-- Existential `MuslStdioIface` packaging `read_sym_ok` and `write_sym_ok` behind `muslStdioCtx pl`. -/
@[expose] def muslStdioIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hsym_read : pl.symAddr "read" = pl.atomAddr readAtom.id := by rfl)
    (hsym_write : pl.symAddr "write" = pl.atomAddr writeAtom.id := by rfl)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id := by rfl)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id := by rfl)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false := by rfl)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by rfl)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none := by rfl)
    (hven_read_cp : pl.veneerAt readAtom.id 0x28 = none := by rfl)
    (hven_read_ret : pl.veneerAt readAtom.id 0x30 = none := by rfl)
    (hven_write_cp : pl.veneerAt writeAtom.id 0x28 = none := by rfl)
    (hven_write_ret : pl.veneerAt writeAtom.id 0x30 = none := by rfl) :
    MuslStdioIface onExit (pl.symAddr "read") (pl.symAddr "write") where
  Ctx := muslStdioCtx pl
  read_ok := fun rem =>
    AbiCallOk.mono_ctx (sepConj_mono_right _ (sepConj_elim_right _ _))
      (read_sym_ok rem hsym_read hsym_cp hsym_cp_c hndef_cp_c hsym_ret
        hven_cp_c hven_read_cp hven_read_ret)
  write_ok := fun dq bs outBytes =>
    AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (write_sym_ok dq bs outBytes hsym_write hsym_cp hsym_cp_c hndef_cp_c hsym_ret
        hven_cp_c hven_write_cp hven_write_ret)

end

end VerifiedLibraries.Musl
