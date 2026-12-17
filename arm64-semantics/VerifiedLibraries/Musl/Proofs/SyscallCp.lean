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
import VerifiedLibraries.Musl.Generated.SyscallCpCV4
import VerifiedLibraries.Musl.Generated.SyscallCpV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# Musl `__syscall_cp` / `sccp` Proofs (`VerifiedLibraries.Musl.Proofs.SyscallCp`)

Verifies `syscall_cp_cAtom` (`sccp`) and the `.jump26` trampoline `syscall_cpAtom` (`__syscall_cp`)
for Linux `SYS_read` (`fd = 0`) and `SYS_write` (`fd = 1`) using out-of-source generated V4
certificates (`Generated/{SyscallCpCV4,SyscallCpV4}`) and `ProofLib.V4.Shallow`
(`WorldState`, `FdTable`, `UninitBuf`, `sysReadStdinTransition`, `sysWriteStdoutTransition`,
`wpSyscall_of_shallowTransition`, `RegionLiftTerm`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.SyscallCpCV4
open VerifiedLibraries.Musl.Generated.SyscallCpV4

private def sccpReadV4Spec (ccId : CallConvId) (rem : List (BitVec 8)) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
       .int .w64 _, .int .w64 _, .int .w64 _] =>
        ⌜x0 = 63#64 ∧ x1.truncate 32 = 0#32 ∧ (x3 = 0#64 → x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
        ptsToUninit x2 x3.toNat ∗
        stdinStream rem
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 _, .int .w64 x2, .int .w64 x3,
       .int .w64 _, .int .w64 _, .int .w64 _] =>
        match rets with
        | [.int .w64 ret] =>
            let n := min x3.toNat MAX_RW_COUNT
            let chunk := rem.take n
            ⌜ret = BitVec.ofNat 64 chunk.length⌝ ∗
            ptsTo x2 .full chunk ∗
            ptsToUninit (x2 + BitVec.ofNat 64 chunk.length) (x3.toNat - chunk.length) ∗
            stdinStream (rem.drop n)
        | _ => ⌜False⌝
    | _ => ⌜False⌝

private def sccpWriteV4Spec (ccId : CallConvId) (dq : Dfrac) (bs outBytes : List (BitVec 8)) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
       .int .w64 _, .int .w64 _, .int .w64 _] =>
        ⌜x0 = 64#64 ∧ x1.truncate 32 = 1#32 ∧ x3.toNat = bs.length ∧
          (bs = [] → x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
        ptsTo x2 dq bs ∗
        stdoutStream outBytes
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 _, .int .w64 x2, .int .w64 _,
       .int .w64 _, .int .w64 _, .int .w64 _] =>
        match rets with
        | [.int .w64 ret] =>
            let n := min bs.length MAX_RW_COUNT
            ⌜ret = BitVec.ofNat 64 n⌝ ∗
            ptsTo x2 dq bs ∗
            stdoutStream (outBytes ++ bs.take n)
        | _ => ⌜False⌝
    | _ => ⌜False⌝

private instance sepNoTpidr_sccpReadV4Spec_pre (ccId : CallConvId) (rem : List (BitVec 8))
    (args : List Val) :
    SepNoTpidr ((sccpReadV4Spec ccId rem).pre args) := by
  dsimp only [sccpReadV4Spec]; split <;> infer_instance

private instance sepNoTpidr_sccpReadV4Spec_post (ccId : CallConvId) (rem : List (BitVec 8))
    (args rets : List Val) :
    SepNoTpidr ((sccpReadV4Spec ccId rem).post args rets) := by
  dsimp only [sccpReadV4Spec]
  split
  · split <;> infer_instance
  · infer_instance

private instance sepNoTpidr_sccpWriteV4Spec_pre (ccId : CallConvId) (dq : Dfrac)
    (bs outBytes : List (BitVec 8)) (args : List Val) :
    SepNoTpidr ((sccpWriteV4Spec ccId dq bs outBytes).pre args) := by
  dsimp only [sccpWriteV4Spec]; split <;> infer_instance

private instance sepNoTpidr_sccpWriteV4Spec_post (ccId : CallConvId) (dq : Dfrac)
    (bs outBytes : List (BitVec 8)) (args rets : List Val) :
    SepNoTpidr ((sccpWriteV4Spec ccId dq bs outBytes).post args rets) := by
  dsimp only [sccpWriteV4Spec]
  split
  · split <;> infer_instance
  · infer_instance

private theorem wpOps_syscall_erased_step {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {nrVar : VarId} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ arm64V4Arch.wpSyscall .erased cfg onExit (envGet env nrVar).as64
      (envGetList env argVars) fun ret =>
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (ret :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.syscall nrVar argVars :: rest) env k := by
  change P ⊢ emp ∗ arm64V4Arch.wpSyscall .erased cfg onExit (envGet env nrVar).as64
    (envGetList env argVars) fun ret =>
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (ret :: env) k
  rw [emp_sepConj]
  exact h

/-- Entry-argument-indexed `RegionLiftTerm` → `AbiCallOk` bridge for `Tpidr` erased-syscall atoms
    with `fn.allocas = []` (allows `pre args` to relate `RegionLiftTerm`'s `args'` to `args`). -/
private theorem abiCallOk_of_regionLiftTerm_tpidr_effErased_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → List Val → WorldState U → Prop} {exitPost : RegionPost U}
    {callSpec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (callSpec.pre args)] [∀ args rets, SepNoTpidr (callSpec.post args rets)]
    (hAlloc : fn.allocas = []) (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, (effErased ∗ callSpec.pre args) ⊢
      ∃ₛ w : WorldState U, ⌜pre args args w⌝ ∗ interpWorld stSpec w)
    (hLift : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre args) exitPost) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine reaches_elim_tpidr_discarded fun tp => ?_
  refine reaches_elim_effErased ?_
  obtain ⟨ab, hReach⟩ := hLower tp rb cap (callSpec.post args) (callSpec.post args) hsp hcap
  refine Reaches.conseq ?_
    (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  · refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (effErased ∗ callSpec.pre args)) ∗
        tpidrOwn .discarded tp) (by sep_perm) ?_
    refine sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepImp_intro ?_))))
    rw [hAlloc, allocaRes_nil, sepConj_emp]
    refine Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
    have hLiftW := wpFnTerm_of_regionLiftTerm (F := emp) hEntry hExits (hLift tp args ab) hPreW
    rw [hAlloc, allocaRes_nil] at hLiftW
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) hLiftW
  · refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Entry-argument-indexed `RegionLiftTerm` → `AbiCallOk` bridge for `NoTpidr` zero-alloca atoms. -/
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

public section

/-! ## 1. `sccp` / `__syscall_cp` Specifications (`SYS_read` & `SYS_write`) -/

/-- Contract for `__syscall_cp(SYS_read, 0, buf, count, ...)` reading from `stdinStream rem` into
    `ptsToUninit buf count`, clamped to `MAX_RW_COUNT`. -/
@[expose] def sccpReadSpec (rem : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = 63#64 ∧ rb.x1.truncate 32 = 0#32 ∧ (rb.x3 = 0#64 → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsToUninit rb.x2 rb.x3.toNat ∗
    stdinStream rem
  post := fun rb rb' =>
    let n := min rb.x3.toNat MAX_RW_COUNT
    let chunk := rem.take n
    ⌜rb'.x0 = BitVec.ofNat 64 chunk.length⌝ ∗
    ptsTo rb.x2 .full chunk ∗
    ptsToUninit (rb.x2 + BitVec.ofNat 64 chunk.length) (rb.x3.toNat - chunk.length) ∗
    stdinStream (rem.drop n)

#derive_abi_frames sccpReadSpec

/-- Contract for `__syscall_cp(SYS_write, 1, buf, count, ...)` writing `ptsTo buf dq bs`
    (`count = bs.length`) to `stdoutStream outBytes`, clamped to `MAX_RW_COUNT`. -/
@[expose] def sccpWriteSpec (dq : Dfrac) (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = 64#64 ∧ rb.x1.truncate 32 = 1#32 ∧ rb.x3.toNat = bs.length ∧
      (bs = [] → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsTo rb.x2 dq bs ∗
    stdoutStream outBytes
  post := fun rb rb' =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rb'.x0 = BitVec.ofNat 64 n⌝ ∗
    ptsTo rb.x2 dq bs ∗
    stdoutStream (outBytes ++ bs.take n)

#derive_abi_frames sccpWriteSpec

/-! ## 2. `syscall_cp_cAtom` (`sccp`) Proofs via `Shallow` `SyscallTransition` -/

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpReadSpec rem`. -/
theorem syscall_cp_c_read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpReadSpec rem) := by
  let ctx := CodeAtomLoaded syscall_cp_cAtom pl
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) syscallCpC_ccTable
  let stSpec := ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep) stdinFdState uninitBufState
  let prePred : List Val → List Val → WorldState (FdTable × UninitBuf) → Prop :=
    fun args args' w =>
      args' = args ∧
      ∃ x0 x1 x2 x3 x4 x5 x6 : BitVec 64,
        args = [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
                .int .w64 x4, .int .w64 x5, .int .w64 x6] ∧
        x0 = 63#64 ∧ x1.truncate 32 = 0#32 ∧ (x3 = 0#64 → x2.toNat ≤ USER_VA_LIMIT) ∧
        w = ⟨⟨[], fun _ => []⟩, (mkStdinFdTable rem, ⟨x2, x3.toNat⟩)⟩
  have hLower := syscallCpC_lowerSound onExit pl ctx envCtx (Entails.refl _)
    (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
  have hAbi : AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id) ctx
      (V4CallSpec.toAbiSpec syscallCpC_cc 0 (sccpReadV4Spec 0 rem)) := by
    refine abiCallOk_of_regionLiftTerm_tpidr_effErased_args (stSpec := stSpec)
      (rv := { entry := 0, bodyBlocks := [0], exits := [] })
      (pre := prePred) (exitPost := fun _ _ _ => False)
      rfl rfl rfl hLower (fun args => ?_) (fun tp args ab => ?_)
    · dsimp only [sccpReadV4Spec, prePred]
      split
      · rename_i x0 x1 x2 x3 x4 x5 x6
        refine Entails.trans (by sep_perm :
          (effErased ∗
            ⌜x0 = 63#64 ∧ x1.truncate 32 = 0#32 ∧ (x3 = 0#64 → x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
            ptsToUninit x2 x3.toNat ∗ stdinStream rem) ⊢
          ⌜x0 = 63#64 ∧ x1.truncate 32 = 0#32 ∧ (x3 = 0#64 → x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (effErased ∗ ptsToUninit x2 x3.toNat ∗ stdinStream rem)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hzero⟩ => ?_
        let w0 : WorldState (FdTable × UninitBuf) :=
          ⟨⟨[], fun _ => []⟩, (mkStdinFdTable rem, ⟨x2, x3.toNat⟩)⟩
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨rfl, x0, x1, x2, x3, x4, x5, x6, rfl, hx0, hx1, hzero, rfl⟩ ?_
        have hW : interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w0 =
            (emp ∗ ((effErased ∗ stdinStream rem) ∗ ptsToUninit x2 x3.toNat)) := by
          simp only [w0, stSpec, interpWorld, ShallowState.prod, stdinFdState, uninitBufState,
            mkStdinFdTable, openFd_eq, stdinFdStream, fdStreamRemaining, interp, interpFrom,
            ipm_atomsep_sepConj, ipm_atomsep_emp, Option.map_some, Option.getD_some, List.drop_zero]
        rw [hW, emp_sepConj]; sep_perm
      · exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
    · refine regionLiftTerm_single_erased (hBlk := rfl) fun args' w F hPreW _ => ?_
      rcases hPreW with ⟨rfl, x0, x1, x2, x3, x4, x5, x6, rfl, hx0, hx1, hzero, rfl⟩
      dsimp only [V4Block.ops, V4Block.term]
      wp_erased_steps
      refine wpOps_syscall_erased_step ?_
      simp only [envGet, envGetList, List.map_cons, List.map_nil, Val.as64,
        List.getD_cons_zero, List.getD_cons_succ, BitVec.zero_or, hx0]
      refine wpSyscall_of_shallowTransition (sysReadStdinTransition_sound tp) ?_ ?_
      · refine ⟨hx1, rfl, rfl, hzero, stdinFdStream rem,
          openFd_eq (fun _ => none) 0#32 (stdinFdStream rem), rfl, rfl⟩
      · simp only [arm64_logic_entails, arm64_logic_sepConj]
        wp_erased_steps
        refine Entails.trans ?_ (bupd_intro _)
        rw [show syscallCpC_l2.allocas = [] from rfl, allocaRes_nil, emp_sepConj]
        let n := min x3.toNat MAX_RW_COUNT
        let chunk := rem.take n
        have hRead : (mkStdinFdTable rem).readFd 0#32 n =
            ((mkStdinFdTable rem).setFd 0#32
              (some { stdinFdStream rem with pos := min n rem.length }), chunk) := by
          simp only [FdTable.readFd, FdStream.readChunk, mkStdinFdTable, openFd_eq,
            stdinFdStream, Option.map_some, Option.getD_some, Bool.not_true, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.zero_add, List.drop_zero, chunk]
          have hTake : rem.take (min n rem.length) = rem.take n := by
            rw [List.take_eq_take_iff]; omega
          rw [hTake]
        have hRemAfter :
            (((mkStdinFdTable rem).readFd 0#32 n).1 0#32 |>.map fdStreamRemaining |>.getD []) =
            rem.drop n := by
          rw [hRead]
          simp only [setFd_eq, Option.map_some, Option.getD_some, fdStreamRemaining, stdinFdStream]
          by_cases hle : n ≤ rem.length
          · rw [Nat.min_eq_left hle]
          · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by omega),
              List.drop_eq_nil_of_le (by omega)]
        have hChunk : ((mkStdinFdTable rem).readFd 0#32 n).2 = chunk := by rw [hRead]
        simp only [sysReadStdinTransition, sccpReadV4Spec, Val.as64, envGetList, envGet,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
          List.getD_cons_zero]
        have hW' : interpWorld (L := arm64V4Arch.logic) stSpec
              ⟨((⟨[], fun _ => []⟩ : MemState).alloc ⟨.mut, ⟨x2, chunk.length⟩⟩ chunk).1,
                (((mkStdinFdTable rem).readFd 0#32 n).1,
                  ⟨x2 + BitVec.ofNat 64 chunk.length, x3.toNat - chunk.length⟩)⟩ =
            ((emp ∗ ptsTo x2 .full chunk) ∗
              ((effErased ∗ stdinStream (rem.drop n)) ∗
                ptsToUninit (x2 + BitVec.ofNat 64 chunk.length) (x3.toNat - chunk.length))) := by
          simp only [stSpec, interpWorld, ShallowState.prod, stdinFdState, uninitBufState,
            arm64_logic_sepConj, ipm_atomsep_sepConj, hRemAfter]
          rw [show interp (L := arm64V4Arch.logic) _ =
              (emp ∗ ptsTo x2 .full chunk) from by
            rw [show interp (L := arm64V4Arch.logic) _ =
                interp (L := AtomSep.IPM.instIpmLogicAtomSep) _ from rfl,
              interp_alloc_eq (L := AtomSep.IPM.instIpmLogicAtomSep)]
            simp only [interp, interpFrom, ipm_atomsep_sepConj, ipm_atomsep_emp, ipm_atomsep_ptsTo]]
        rw [hChunk, hW', emp_sepConj]
        refine Entails.trans (Q := (effErased ∗ F) ∗
            (ptsTo x2 .full chunk ∗
              ptsToUninit (x2 + BitVec.ofNat 64 chunk.length) (x3.toNat - chunk.length) ∗
              stdinStream (rem.drop n))) (by sep_perm) ?_
        exact Entails.trans (sepConj_elim_right _ _) (pure_sepConj_intro_left rfl (Entails.refl _))
  exact AbiCallOk.conseq (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpReadSpec rem) := by
  rw [hsym]; exact syscall_cp_c_read_atom_ok onExit pl rem

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpWriteSpec dq bs outBytes`. -/
theorem syscall_cp_c_write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpWriteSpec dq bs outBytes) := by
  let ctx := CodeAtomLoaded syscall_cp_cAtom pl
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) syscallCpC_ccTable
  let s0 : Slice := ⟨0, 0, bs.length⟩
  let prePred : List Val → List Val → WorldState FdTable → Prop :=
    fun args args' w =>
      args' = args ∧
      ∃ x0 x1 x2 x3 x4 x5 x6 : BitVec 64,
        args = [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
                .int .w64 x4, .int .w64 x5, .int .w64 x6] ∧
        x0 = 64#64 ∧ x1.truncate 32 = 1#32 ∧ x3.toNat = bs.length ∧
        (bs = [] → x2.toNat ≤ USER_VA_LIMIT) ∧
        x2.toNat + bs.length ≤ 2 ^ 64 ∧
        w = ⟨MemState.ofSingleImmut x2 dq bs, mkStdoutFdTable outBytes⟩
  have hLower := syscallCpC_lowerSound onExit pl ctx envCtx (Entails.refl _)
    (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
  have hAbi : AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id) ctx
      (V4CallSpec.toAbiSpec syscallCpC_cc 0 (sccpWriteV4Spec 0 dq bs outBytes)) := by
    refine abiCallOk_of_regionLiftTerm_tpidr_effErased_args (stSpec := stdoutFdState)
      (rv := { entry := 0, bodyBlocks := [0], exits := [] })
      (pre := prePred) (exitPost := fun _ _ _ => False)
      rfl rfl rfl hLower (fun args => ?_) (fun tp args ab => ?_)
    · dsimp only [sccpWriteV4Spec, prePred]
      split
      · rename_i x0 x1 x2 x3 x4 x5 x6
        have hNoWrap : ptsTo x2 dq bs ⊢ ⌜x2.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo x2 dq bs := by
          refine assert_pure_left ?_
          by_cases hne : bs = []
          · subst hne; exact pure_intro (by simp; exact Nat.le_of_lt x2.isLt)
          · have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
            exact Entails.trans (ptsTo_va_bound hne) (pure_elim fun h => pure_intro (by omega))
        refine Entails.trans (Q :=
          ⌜x0 = 64#64 ∧ x1.truncate 32 = 1#32 ∧ x3.toNat = bs.length ∧
            (bs = [] → x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
          (ptsTo x2 dq bs ∗ (effErased ∗ stdoutStream outBytes))) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hlen, hzero⟩ => ?_
        refine Entails.trans (sepConj_mono_left _ hNoWrap) ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hnw => ?_
        let w0 : WorldState FdTable := ⟨MemState.ofSingleImmut x2 dq bs, mkStdoutFdTable outBytes⟩
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left
          ⟨rfl, x0, x1, x2, x3, x4, x5, x6, rfl, hx0, hx1, hlen, hzero, hnw, rfl⟩ ?_
        have hW : interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stdoutFdState w0 =
            (ptsTo x2 dq bs ∗ (effErased ∗ stdoutStream outBytes)) := by
          simp only [w0, interpWorld, stdoutFdState, mkStdoutFdTable, openFd_eq, stdoutFdStream,
            ipm_atomsep_sepConj, Option.map_some, Option.getD_some, interp_ofSingleImmut]
        rw [hW]; exact Entails.refl _
      · exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
    · refine regionLiftTerm_single_erased (hBlk := rfl) fun args' w F hPreW _ => ?_
      rcases hPreW with ⟨rfl, x0, x1, x2, x3, x4, x5, x6, rfl, hx0, hx1, hlen, hzero, hnw, rfl⟩
      dsimp only [V4Block.ops, V4Block.term]
      wp_erased_steps
      refine wpOps_syscall_erased_step ?_
      simp only [envGet, envGetList, List.map_cons, List.map_nil, Val.as64,
        List.getD_cons_zero, List.getD_cons_succ, BitVec.zero_or, hx0]
      refine wpSyscall_of_shallowTransition (sysWriteStdoutTransition_sound s0 tp) ?_ ?_
      · refine ⟨hx1, hlen, MemState.wellSized_ofSingleImmut x2 dq bs, ?_,
          fun h0 => hzero (List.eq_nil_of_length_eq_zero h0),
          stdoutFdStream outBytes, openFd_eq (fun _ => none) 1#32 (stdoutFdStream outBytes),
          rfl, rfl, rfl⟩
        exact ⟨rfl, ⟨.immut dq, ⟨x2, bs.length⟩⟩, rfl, hnw, by simp [s0], by simp [s0]⟩
      · simp only [arm64_logic_entails, arm64_logic_sepConj]
        wp_erased_steps
        refine Entails.trans ?_ (bupd_intro _)
        rw [show syscallCpC_l2.allocas = [] from rfl, allocaRes_nil, emp_sepConj]
        let n := min bs.length MAX_RW_COUNT
        have hReadS0 : (MemState.ofSingleImmut x2 dq bs).readSlice s0 = bs := by
          simp [MemState.readSlice, MemState.ofSingleImmut, s0]
        have hWrite : (mkStdoutFdTable outBytes).writeFd 1#32 (bs.take n) =
            ((mkStdoutFdTable outBytes).setFd 1#32
              (some { stdoutFdStream outBytes with
                pos := outBytes.length + (bs.take n).length,
                buf := outBytes ++ bs.take n }),
              (bs.take n).length) := by
          simp only [FdTable.writeFd, FdStream.writeChunk, mkStdoutFdTable, openFd_eq,
            stdoutFdStream, Option.map_some, Option.getD_some, Bool.not_true, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, Nat.sub_self, List.replicate_zero, List.take_length,
            List.append_nil, List.drop_eq_nil_of_le (Nat.le_add_right _ _)]
        have hTakeLen : (bs.take n).length = n := by simp [n]
        have hOutAfter :
            (((mkStdoutFdTable outBytes).writeFd 1#32 (bs.take n)).1 1#32 |>.map FdStream.buf |>.getD []) =
            outBytes ++ bs.take n := by
          rw [hWrite]; simp [setFd_eq, stdoutFdStream]
        have hWritten : ((mkStdoutFdTable outBytes).writeFd 1#32 (bs.take n)).2 = n := by
          rw [hWrite, hTakeLen]
        simp only [sysWriteStdoutTransition, sccpWriteV4Spec, Val.as64, envGetList, envGet,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
          List.getD_cons_zero, hlen, hReadS0]
        have hW' : interpWorld (L := arm64V4Arch.logic) stdoutFdState
              ⟨MemState.ofSingleImmut x2 dq bs,
                ((mkStdoutFdTable outBytes).writeFd 1#32 (bs.take n)).1⟩ =
            (ptsTo x2 dq bs ∗ (effErased ∗ stdoutStream (outBytes ++ bs.take n))) := by
          simp only [interpWorld, stdoutFdState, arm64_logic_sepConj, hOutAfter]
          rw [show interp (L := arm64V4Arch.logic) (MemState.ofSingleImmut x2 dq bs) =
              ptsTo x2 dq bs from interp_ofSingleImmut x2 dq bs]
        rw [hW']
        refine Entails.trans (Q := (effErased ∗ F) ∗
            (ptsTo x2 dq bs ∗ stdoutStream (outBytes ++ bs.take n))) (by sep_perm) ?_
        exact Entails.trans (sepConj_elim_right _ _)
          (pure_sepConj_intro_left (by rw [hWritten]) (Entails.refl _))
  exact AbiCallOk.conseq (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpWriteSpec dq bs outBytes) := by
  rw [hsym]; exact syscall_cp_c_write_atom_ok onExit pl dq bs outBytes

/-! ## 3. `syscall_cpAtom` (`__syscall_cp` `.jump26` Trampoline) Proofs via `NoTpidr` `RegionLiftTerm` -/

private theorem syscall_cp_trampoline_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAbiEq : V4CallSpec.toAbiSpec syscallCp_cc 0 v4Spec = spec)
    (hPreLen : ∀ args, args.length ≠ 7 → v4Spec.pre args ⊢ ⌜False⌝)
    (hCallee : AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) spec)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl) spec := by
  let ctx := CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc s => sym = 0 ∧ cc = 1 ∧ s = v4Spec
      callsInd := fun _ _ _ => False
      callConvs := syscallCp_ccTable }
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_cpAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr _ => by
      dsimp only [syscall_cpAtom] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; exact hven)
  have hLower := syscallCp_lowerSound onExit pl ctx envCtx (sepConj_elim_left _ _) hVen
    (fun desc calleeCc sig s hMem hLu hSig hCall => by
      simp only [syscallCp_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      dsimp only [envCtx] at hCall
      rcases hCall with ⟨_, _, rfl⟩
      have hCcEq : calleeCc = syscallCp_cc :=
        (by simpa [syscallCp_ccTable, syscallCp_ccEntries, syscallCp_cc] using hLu :
          syscallCp_cc = calleeCc).symm
      subst hCcEq
      refine ⟨hndef, ?_⟩
      have hTarget : pl.resolveTarget (.sym "__syscall_cp_c" true) 0 = pl.symAddr "__syscall_cp_c" := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hTarget]
      refine fnSpecAt_of_abiCallOk_v4 hSig (abiSpec := spec)
        (by rw [← hAbiEq]; exact Nat.le_refl _)
        (fun rb => by rw [← hAbiEq]; exact Entails.refl _)
        (fun rb rb' => by rw [← hAbiEq]; exact Entails.refl _)
        (hCallee.mono_ctx (sepConj_elim_right _ _)))
  rw [← hAbiEq]
  let stSpec : ShallowState (List Val) SepProp := ⟨fun xs => v4Spec.pre xs⟩
  let blk0 : V4Block :=
    { params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64]
      ops := []
      term := .tailCall 0 1 [6, 5, 4, 3, 2, 1, 0] }
  have hBlk0 : syscallCp_l2.blocks[0]? = some blk0 := rfl
  refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas_args (stSpec := stSpec)
    (rv := { entry := 0, bodyBlocks := [0], exits := [] })
    (pre := fun args args' w => args' = args ∧ args.length = 7 ∧ w = ⟨⟨[], fun _ => []⟩, args⟩)
    (exitPost := fun _ _ _ => False)
    rfl rfl rfl hLower (fun args => ?_) (fun args ab => ?_)
  · by_cases hLen : args.length = 7
    · let w0 : WorldState (List Val) := ⟨⟨[], fun _ => []⟩, args⟩
      refine Entails.trans ?_ (sepExists_intro _ w0)
      refine pure_sepConj_intro_left ⟨rfl, hLen, rfl⟩ ?_
      simp only [w0, stSpec, interpWorld, interp, interpFrom, ipm_atomsep_sepConj, ipm_atomsep_emp,
        emp_sepConj]
      exact Entails.refl _
    · exact Entails.trans (hPreLen args hLen) (pure_elim False.elim)
  · refine regionLiftTerm_single_erased hBlk0 fun args' w F hPreW _ => ?_
    rcases hPreW with ⟨rfl, hLen, rfl⟩
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, rfl⟩ :
        ∃ v0 v1 v2 v3 v4 v5 v6, args' = [v0, v1, v2, v3, v4, v5, v6] := by
      rcases args' with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | _⟩⟩⟩⟩⟩⟩⟩
      all_goals simp at hLen
      exact ⟨v0, v1, v2, v3, v4, v5, v6, rfl⟩
    dsimp only [blk0, V4Block.ops, V4Block.term]
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    have hArgs : envGetList ([v0, v1, v2, v3, v4, v5, v6].reverse) [6, 5, 4, 3, 2, 1, 0] =
        [v0, v1, v2, v3, v4, v5, v6] := rfl
    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := v4Spec) (F := F)
      ⟨rfl, rfl, rfl⟩ ?_ (fun retVals => ?_)
    · simp only [arm64_logic_entails, arm64_logic_sepConj, stSpec, interpWorld, interp, interpFrom,
        ipm_atomsep_sepConj, ipm_atomsep_emp, emp_sepConj, hArgs]
      exact Entails.refl _
    · simp only [arm64_logic_entails, arm64_logic_sepConj, hArgs]
      exact sepConj_elim_left _ _

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpReadSpec rem`. -/
theorem syscall_cp_read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8))
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpReadSpec rem) :=
  syscall_cp_trampoline_ok (v4Spec := sccpReadV4Spec 1 rem) rfl
    (fun args hne => by
      dsimp only [sccpReadV4Spec]; split
      · exact absurd rfl hne
      · exact Entails.refl _)
    (syscall_cp_c_read_sym_ok (onExit := onExit) rem hsym_c) hndef hven

@[fn_spec "__syscall_cp"]
theorem syscall_cp_read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpReadSpec rem) := by
  rw [hsym]; exact syscall_cp_read_atom_ok onExit pl rem hsym_c hndef hven

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpWriteSpec dq bs outBytes`. -/
theorem syscall_cp_write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpWriteSpec dq bs outBytes) :=
  syscall_cp_trampoline_ok (v4Spec := sccpWriteV4Spec 1 dq bs outBytes) rfl
    (fun args hne => by
      dsimp only [sccpWriteV4Spec]; split
      · exact absurd rfl hne
      · exact Entails.refl _)
    (syscall_cp_c_write_sym_ok (onExit := onExit) dq bs outBytes hsym_c) hndef hven

@[fn_spec "__syscall_cp"]
theorem syscall_cp_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpWriteSpec dq bs outBytes) := by
  rw [hsym]; exact syscall_cp_write_atom_ok onExit pl dq bs outBytes hsym_c hndef hven

end

end VerifiedLibraries.Musl
