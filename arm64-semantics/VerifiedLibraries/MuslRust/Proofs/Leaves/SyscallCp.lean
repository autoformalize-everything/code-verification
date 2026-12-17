/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Proofs.V4.IoSyscallsV4
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.SyscallCpDecomp

/-!
# Musl `__syscall_cp` / `sccp` Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallCp`)

Verifies `syscall_cp_cAtom` (`sccp`, shifting `x8 := x0, x0 := x1, ..., x5 := x6`, executing
`svc #0` at `+0x1c`, and returning at `+0x20`) and the `.jump26` trampoline `syscall_cpAtom`
(`__syscall_cp` jumping to `__syscall_cp_c`) via ProofLib V4 (`IoSyscallsV4`) for:
1. `SYS_read` (`63` on `fd = 0`),
2. `SYS_write` (`64` on `fd = 1`),
3. `SYS_ppoll` (`73` with zero timeout, both `nfds = 0` and standard descriptors `{0, 1, 2}`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.SyscallCpDecomp

/-! ## 1. `sccp` / `__syscall_cp` Specifications (`SYS_read`, `SYS_write`, `SYS_ppoll`) -/

public section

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

/-- Contract for `__syscall_cp(SYS_ppoll, ufds, 0, tsp, 0, ...)` with `nfds = 0` and zero
    16-byte `timespec` at `tsp ≠ 0`. -/
@[expose] def sccpPpollZeroSpec (dqTsp : Dfrac) (tspBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = SYS_PPOLL ∧
      (rb.x2.truncate 32).toNat = 0 ∧
      rb.x3 ≠ 0#64 ∧
      rb.x3.toNat + 16 ≤ 2 ^ 64 ∧
      tspBs.length = 16 ∧
      word64OfBytesLE tspBs 0 = 0#64 ∧
      word64OfBytesLE tspBs 8 = 0#64 ∧
      rb.x4 = 0#64 ∧
      rb.x1.toNat ≤ USER_VA_LIMIT⌝ ∗
    ptsTo rb.x3 dqTsp tspBs
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo rb.x3 dqTsp tspBs

#derive_abi_frames sccpPpollZeroSpec

/-- Contract for `__syscall_cp(SYS_ppoll, ufds, nfds, tsp, 0, ...)` probing standard descriptors
    `{0, 1, 2}` (`0 < nfds ≤ FsState.maxOpenFds`, `ValidPpollStdioBuf nfds ufdsBs`, zero `timespec`
    at `tsp ≠ 0`). -/
@[expose] def sccpPpollStdioSpec (ufdsBs tspBs rem : List (BitVec 8))
    (dqTsp dq1 dq2 : Dfrac) (e1 e2 : FdEntry) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = SYS_PPOLL ∧
      0 < (rb.x2.truncate 32).toNat ∧
      (rb.x2.truncate 32).toNat ≤ FsState.maxOpenFds ∧
      rb.x1.toNat + (rb.x2.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
      ValidPpollStdioBuf (rb.x2.truncate 32).toNat ufdsBs ∧
      rb.x3 ≠ 0#64 ∧
      rb.x3.toNat + 16 ≤ 2 ^ 64 ∧
      tspBs.length = 16 ∧
      word64OfBytesLE tspBs 0 = 0#64 ∧
      word64OfBytesLE tspBs 8 = 0#64 ∧
      rb.x4 = 0#64 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
      (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
    ptsTo rb.x1 .full ufdsBs ∗
    ptsTo rb.x3 dqTsp tspBs ∗
    stdinStream rem ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo rb.x1 .full (ppollClearRevents ufdsBs) ∗
    ptsTo rb.x3 dqTsp tspBs ∗
    stdinStream rem ∗
    fdOwn 1#64 dq1 e1 ∗
    fdOwn 2#64 dq2 e2

#derive_abi_frames sccpPpollStdioSpec

end -- public section

/-! ## 2. Shared V4 Helpers for `syscall_cp_cAtom` and `syscall_cpAtom` -/

private def v4Spec7_1 (ccId : CallConvId)
    (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (Q : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6] =>
      P a0 a1 a2 a3 a4 a5 a6
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5, .int .w64 a6],
      [.int .w64 r] => Q a0 a1 a2 a3 a4 a5 a6 r
    | _, _ => ⌜False⌝

private instance instSepNoTpidr_v4Spec7_1_pre (ccId : CallConvId)
    (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (Q : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    [∀ a0 a1 a2 a3 a4 a5 a6, SepNoTpidr (P a0 a1 a2 a3 a4 a5 a6)]
    (args : List Val) : SepNoTpidr ((v4Spec7_1 ccId P Q).pre args) := by
  dsimp only [v4Spec7_1]
  split <;> infer_instance

private instance instSepNoTpidr_v4Spec7_1_post (ccId : CallConvId)
    (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (Q : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    [∀ a0 a1 a2 a3 a4 a5 a6 r, SepNoTpidr (Q a0 a1 a2 a3 a4 a5 a6 r)]
    (args rets : List Val) : SepNoTpidr ((v4Spec7_1 ccId P Q).post args rets) := by
  dsimp only [v4Spec7_1]
  split <;> infer_instance

private theorem syscall_cp_c_v4_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {abiSpec : AbiSpec}
    (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (Q : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    [∀ a0 a1 a2 a3 a4 a5 a6, SepNoTpidr (P a0 a1 a2 a3 a4 a5 a6)]
    [∀ a0 a1 a2 a3 a4 a5 a6 r, SepNoTpidr (Q a0 a1 a2 a3 a4 a5 a6 r)]
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ P rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6)
    (hPost : ∀ rb rb' : MachineRegs, Q rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb'.x0 ⊢ abiSpec.post rb rb')
    (hSvcStep : ∀ (pc0 : BitVec 64) (rb : MachineRegs),
      pc0.toNat % 4 = 0 →
      Reaches onExit pc0
        (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗
          P rb.x8 rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5)
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
          ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
            Q rb.x8 rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 r)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) abiSpec := by
  let v4Spec := v4Spec7_1 12 P Q
  let svcSpec := v4Spec7_1 1 P Q
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 1 ∧ cc = 1 ∧ spec = svcSpec
      callsInd := fun _ _ _ => False }
  have hLower := syscall_cp_c_lower_l2 (onExit := onExit) pl (CodeAtomLoaded syscall_cp_cAtom pl) envCtx
    (Entails.refl _)
    (fun spec ⟨_, _, hEq⟩ pc0 rb tp0 hAl => by
      subst hEq
      have hStep := Reaches.frame (CodeAtomLoaded syscall_cp_cAtom pl ∗ tpidrOwn .discarded tp0)
        (hSvcStep pc0 rb hAl)
      refine Reaches.conseq ?_ (fun pc' => ?_) hStep
      · dsimp only [svcSpec, v4Spec7_1]
        sep_perm
      · dsimp only [svcSpec, v4Spec7_1]
        refine Entails.trans (Q := CodeAtomLoaded syscall_cp_cAtom pl ∗
          (⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              Q rb.x8 rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 r)) (by sep_perm) (sepConj_elim_right _ _))
  refine abiCallOk_of_v4_tpidr (cc := cc7_1) (v4Spec := v4Spec) (Nat.zero_le _)
    (fun rb => hPre rb) (fun rb rb' => hPost rb rb') hLower ?_
  intro tp args ab
  dsimp only [v4Spec, v4Spec7_1]
  split
  · rename_i a0 a1 a2 a3 a4 a5 a6
    dsimp only [allocaRes]
    wp_erased_enter
    wp_erased_steps
    refine wpOps_call_ret64_erased (A := arm64V4Arch) (spec := svcSpec) (F := emp)
      (postBody := fun r => Q a0 a1 a2 a3 a4 a5 a6 r)
      ⟨rfl, rfl, rfl⟩
      (by simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
            BitVec.zero_or, svcSpec, v4Spec7_1]
          exact Entails.refl _)
      (fun r => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, svcSpec, v4Spec7_1]
        exact Entails.refl _)
      (fun rets hne => by
        simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          BitVec.zero_or, svcSpec, v4Spec7_1]
        split
        · exact False.elim (hne _ rfl)
        · exact Entails.refl _)
      (fun r => ?_)
    wp_erased_steps
    dsimp only [syscall_cp_c_l2, allocaResAux]
    exact Entails.trans (by sep_perm) (bupd_intro _)
  · exact pure_sepConj_elim_left False.elim

private theorem syscall_cp_trampoline_v4_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {abiSpec : AbiSpec}
    (P : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (Q : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    [∀ a0 a1 a2 a3 a4 a5 a6, SepNoTpidr (P a0 a1 a2 a3 a4 a5 a6)]
    [∀ a0 a1 a2 a3 a4 a5 a6 r, SepNoTpidr (Q a0 a1 a2 a3 a4 a5 a6 r)]
    (hStack : abiSpec.stackNeed = 0)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ P rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6)
    (hPreRev : ∀ rb : MachineRegs, P rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, Q rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb'.x0 ⊢ abiSpec.post rb rb')
    (hPostRev : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ Q rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb'.x0)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hAtomC : AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) abiSpec) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl) abiSpec := by
  let ctx := CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl
  let v4Spec := v4Spec7_1 0 P Q
  let calleeSpec := v4Spec7_1 1 P Q
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = 1 ∧ spec = calleeSpec
      callsInd := fun _ _ _ => False }
  have hVen : ctx ⊢ AtomVeneersLoaded syscall_cpAtom pl := by
    refine Entails.trans (affine_elim _) (atomVeneersLoaded_of_relocs fun r hr hk => ?_)
    have hall : ∀ r ∈ syscall_cpAtom.relocs,
        (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x00 := by decide
    rw [hall r hr hk]; exact hven
  have hLower := syscallCp_lowerSound onExit pl ctx envCtx
    (sepConj_elim_left _ _) hVen
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [syscallCp_hints, List.mem_singleton] at hMem
      subst hMem
      change some cc7_1 = some calleeCc at hCc; cases hCc
      rw [callConvToCallSig?_cc7_1] at hSig; cases hSig
      rcases hCall with ⟨_, _, rfl⟩
      refine ⟨hndef, ?_⟩
      simpa only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.ofInt_ofNat,
        BitVec.add_zero, hsym_c] using
        fnSpecAt_of_abiCallOk_v4 (cc := cc7_1) (stackNeed := 0)
          (callConvToCallSig?_cc7_1 0) rfl (by omega)
          (fun rb => hPreRev rb) (fun rb rb' => hPostRev rb rb')
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hAtomC))
  have hAlloc : syscallCp_l2.allocas = [] := by
    rw [syscallCp_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  refine abiCallOk_of_v4_noTpidr_noAllocas (cc := syscallCp_cc) (v4Spec := v4Spec) hAlloc
    (Nat.zero_le _) (fun rb => hPre rb) (fun rb rb' => hPost rb rb') hLower ?_
  intro args ab
  dsimp only [v4Spec, v4Spec7_1]
  split
  · rename_i a0 a1 a2 a3 a4 a5 a6
    wp_erased_enter
    wp_erased_steps
    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := calleeSpec) (F := emp) ⟨rfl, rfl, rfl⟩
      (by exact Entails.of_eq (sepConj_emp _).symm)
      (fun rets => by exact Entails.of_eq (sepConj_emp _))
  · exact pure_elim False.elim

/-! ## 3. `syscall_cp_cAtom` (`sccp`) Proofs -/

public section

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpReadSpec rem`. -/
theorem syscall_cp_c_read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpReadSpec rem) := by
  refine syscall_cp_c_v4_atom_ok
    (fun nr fd buf cnt _ _ _ =>
      ⌜nr = 63#64 ∧ fd.truncate 32 = 0#32 ∧ (cnt = 0#64 → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
      ptsToUninit buf cnt.toNat ∗ stdinStream rem)
    (fun _ _ buf cnt _ _ _ r =>
      let n := min cnt.toNat MAX_RW_COUNT
      let chunk := rem.take n
      ⌜r = BitVec.ofNat 64 chunk.length⌝ ∗
      ptsTo buf .full chunk ∗
      ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length) ∗
      stdinStream (rem.drop n))
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro pc0 rb hAl
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = 63#64 ∧ rb.x0.truncate 32 = 0#32 ∧ (rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
      (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗
        ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem))
    (by sep_perm) (Reaches.pure_left fun ⟨hnr, hfd, hzero⟩ => ?_)
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.step_sys_read_stdin_clamped (onExit := onExit) (rem := rem) hAl hnr hfd hzero)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 (rem.take (min rb.x2.toNat MAX_RW_COUNT)).length))
  refine sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_read_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rem : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpReadSpec rem) := by
  rw [hsym]
  exact syscall_cp_c_read_atom_ok onExit pl rem

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpWriteSpec dq bs outBytes`. -/
theorem syscall_cp_c_write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpWriteSpec dq bs outBytes) := by
  refine syscall_cp_c_v4_atom_ok
    (fun nr fd buf cnt _ _ _ =>
      ⌜nr = 64#64 ∧ fd.truncate 32 = 1#32 ∧ cnt.toNat = bs.length ∧
        (bs = [] → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
      ptsTo buf dq bs ∗ stdoutStream outBytes)
    (fun _ _ buf _ _ _ _ r =>
      let n := min bs.length MAX_RW_COUNT
      ⌜r = BitVec.ofNat 64 n⌝ ∗ ptsTo buf dq bs ∗ stdoutStream (outBytes ++ bs.take n))
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro pc0 rb hAl
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = 64#64 ∧ rb.x0.truncate 32 = 1#32 ∧ rb.x2.toNat = bs.length ∧
        (bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
      (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗
        ptsTo rb.x1 dq bs ∗ stdoutStream outBytes))
    (by sep_perm) (Reaches.pure_left fun ⟨hnr, hfd, hlen, hzero⟩ => ?_)
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.step_sys_write_stdout_clamped (onExit := onExit) (dq := dq) (bs := bs) (outBytes := outBytes)
      hAl hnr hfd hlen hzero)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 (min bs.length MAX_RW_COUNT)))
  refine sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_write_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpWriteSpec dq bs outBytes) := by
  rw [hsym]
  exact syscall_cp_c_write_atom_ok onExit pl dq bs outBytes

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpPpollZeroSpec dqTsp tspBs`. -/
theorem syscall_cp_c_ppoll_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqTsp : Dfrac) (tspBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpPpollZeroSpec dqTsp tspBs) := by
  refine syscall_cp_c_v4_atom_ok
    (fun nr ufds nfds tsp sigmask _ _ =>
      ⌜nr = SYS_PPOLL ∧
        (nfds.truncate 32).toNat = 0 ∧
        tsp ≠ 0#64 ∧
        tsp.toNat + 16 ≤ 2 ^ 64 ∧
        tspBs.length = 16 ∧
        word64OfBytesLE tspBs 0 = 0#64 ∧
        word64OfBytesLE tspBs 8 = 0#64 ∧
        sigmask = 0#64 ∧
        ufds.toNat ≤ USER_VA_LIMIT⌝ ∗
      ptsTo tsp dqTsp tspBs)
    (fun _ _ _ tsp _ _ _ r => ⌜r = 0#64⌝ ∗ ptsTo tsp dqTsp tspBs)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro pc0 rb hAl
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = SYS_PPOLL ∧ (rb.x1.truncate 32).toNat = 0 ∧ rb.x2 ≠ 0#64 ∧
        rb.x2.toNat + 16 ≤ 2 ^ 64 ∧ tspBs.length = 16 ∧
        word64OfBytesLE tspBs 0 = 0#64 ∧ word64OfBytesLE tspBs 8 = 0#64 ∧
        rb.x3 = 0#64 ∧ rb.x0.toNat ≤ USER_VA_LIMIT⌝ ∗
      (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ ptsTo rb.x2 dqTsp tspBs))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hnr, hnfds0, htsp_ne, htsp_nw, htsp_len, htsp_sec, htsp_nsec, hsig, hufds_va⟩ => ?_)
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.step_sys_ppoll_zero (onExit := onExit) (dqTsp := dqTsp) (tspBs := tspBs)
      hAl hnr hnfds0 htsp_ne htsp_nw htsp_len htsp_sec htsp_nsec hsig hufds_va)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_ppoll_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqTsp : Dfrac) (tspBs : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl) (sccpPpollZeroSpec dqTsp tspBs) := by
  rw [hsym]
  exact syscall_cp_c_ppoll_zero_atom_ok onExit pl dqTsp tspBs

/-- `syscall_cp_cAtom` (`sccp`) satisfies `sccpPpollStdioSpec`. -/
theorem syscall_cp_c_ppoll_stdio_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ufdsBs tspBs rem : List (BitVec 8))
    (dqTsp dq1 dq2 : Dfrac) (e1 e2 : FdEntry) :
    AbiCallOk onExit (pl.atomAddr syscall_cp_cAtom.id)
      (CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollStdioSpec ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2) := by
  refine syscall_cp_c_v4_atom_ok
    (fun nr ufds nfds tsp sigmask _ _ =>
      ⌜nr = SYS_PPOLL ∧
        0 < (nfds.truncate 32).toNat ∧
        (nfds.truncate 32).toNat ≤ FsState.maxOpenFds ∧
        ufds.toNat + (nfds.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
        ValidPpollStdioBuf (nfds.truncate 32).toNat ufdsBs ∧
        tsp ≠ 0#64 ∧
        tsp.toNat + 16 ≤ 2 ^ 64 ∧
        tspBs.length = 16 ∧
        word64OfBytesLE tspBs 0 = 0#64 ∧
        word64OfBytesLE tspBs 8 = 0#64 ∧
        sigmask = 0#64 ∧
        (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
        (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
      ptsTo ufds .full ufdsBs ∗ ptsTo tsp dqTsp tspBs ∗
      stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2)
    (fun _ ufds _ tsp _ _ _ r =>
      ⌜r = 0#64⌝ ∗ ptsTo ufds .full (ppollClearRevents ufdsBs) ∗
      ptsTo tsp dqTsp tspBs ∗ stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro pc0 rb hAl
  refine Reaches.mono_pre
    (P' := ⌜rb.x8 = SYS_PPOLL ∧
        0 < (rb.x1.truncate 32).toNat ∧
        (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds ∧
        rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
        ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs ∧
        rb.x2 ≠ 0#64 ∧
        rb.x2.toNat + 16 ≤ 2 ^ 64 ∧
        tspBs.length = 16 ∧
        word64OfBytesLE tspBs 0 = 0#64 ∧
        word64OfBytesLE tspBs 8 = 0#64 ∧
        rb.x3 = 0#64 ∧
        (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
        (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
      (codeAt pc0 (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full ufdsBs ∗ ptsTo rb.x2 dqTsp tspBs ∗
          stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2)))
    (by sep_perm)
    (Reaches.pure_left fun ⟨hnr, hnfds_pos, hnfds_max, hufds_nw, hufds_val,
        htsp_ne, htsp_nw, htsp_len, htsp_sec, htsp_nsec, hsig, he1, he2⟩ => ?_)
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.step_sys_ppoll_stdio (onExit := onExit) (ufdsBs := ufdsBs) (tspBs := tspBs) (rem := rem)
      (dqTsp := dqTsp) (dq1 := dq1) (dq2 := dq2) (e1 := e1) (e2 := e2)
      hAl hnr hnfds_pos hnfds_max hufds_nw hufds_val htsp_ne htsp_nw htsp_len htsp_sec htsp_nsec
      hsig he1 he2)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.refl _))

@[fn_spec "__syscall_cp_c"]
theorem syscall_cp_c_ppoll_stdio_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ufdsBs tspBs rem : List (BitVec 8))
    (dqTsp dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hsym : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp_c")
      (CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollStdioSpec ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2) := by
  rw [hsym]
  exact syscall_cp_c_ppoll_stdio_atom_ok onExit pl ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2

/-! ## 4. `syscall_cpAtom` (`__syscall_cp` `.jump26` Trampoline) Proofs -/

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpReadSpec rem`. -/
theorem syscall_cp_read_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rem : List (BitVec 8))
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpReadSpec rem) :=
  syscall_cp_trampoline_v4_atom_ok
    (fun nr fd buf cnt _ _ _ =>
      ⌜nr = 63#64 ∧ fd.truncate 32 = 0#32 ∧ (cnt = 0#64 → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
      ptsToUninit buf cnt.toNat ∗ stdinStream rem)
    (fun _ _ buf cnt _ _ _ r =>
      let n := min cnt.toNat MAX_RW_COUNT
      let chunk := rem.take n
      ⌜r = BitVec.ofNat 64 chunk.length⌝ ∗
      ptsTo buf .full chunk ∗
      ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (cnt.toNat - chunk.length) ∗
      stdinStream (rem.drop n))
    rfl (fun _ => Entails.refl _) (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _) (fun _ _ => Entails.refl _)
    hsym_c hndef hven (syscall_cp_c_read_atom_ok onExit pl rem)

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
  rw [hsym]
  exact syscall_cp_read_atom_ok onExit pl rem hsym_c hndef hven

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpWriteSpec dq bs outBytes`. -/
theorem syscall_cp_write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpWriteSpec dq bs outBytes) :=
  syscall_cp_trampoline_v4_atom_ok
    (fun nr fd buf cnt _ _ _ =>
      ⌜nr = 64#64 ∧ fd.truncate 32 = 1#32 ∧ cnt.toNat = bs.length ∧
        (bs = [] → buf.toNat ≤ USER_VA_LIMIT)⌝ ∗
      ptsTo buf dq bs ∗ stdoutStream outBytes)
    (fun _ _ buf _ _ _ _ r =>
      let n := min bs.length MAX_RW_COUNT
      ⌜r = BitVec.ofNat 64 n⌝ ∗ ptsTo buf dq bs ∗ stdoutStream (outBytes ++ bs.take n))
    rfl (fun _ => Entails.refl _) (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _) (fun _ _ => Entails.refl _)
    hsym_c hndef hven (syscall_cp_c_write_atom_ok onExit pl dq bs outBytes)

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
  rw [hsym]
  exact syscall_cp_write_atom_ok onExit pl dq bs outBytes hsym_c hndef hven

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpPpollZeroSpec dqTsp tspBs`. -/
theorem syscall_cp_ppoll_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqTsp : Dfrac) (tspBs : List (BitVec 8))
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollZeroSpec dqTsp tspBs) :=
  syscall_cp_trampoline_v4_atom_ok
    (fun nr ufds nfds tsp sigmask _ _ =>
      ⌜nr = SYS_PPOLL ∧
        (nfds.truncate 32).toNat = 0 ∧
        tsp ≠ 0#64 ∧
        tsp.toNat + 16 ≤ 2 ^ 64 ∧
        tspBs.length = 16 ∧
        word64OfBytesLE tspBs 0 = 0#64 ∧
        word64OfBytesLE tspBs 8 = 0#64 ∧
        sigmask = 0#64 ∧
        ufds.toNat ≤ USER_VA_LIMIT⌝ ∗
      ptsTo tsp dqTsp tspBs)
    (fun _ _ _ tsp _ _ _ r => ⌜r = 0#64⌝ ∗ ptsTo tsp dqTsp tspBs)
    rfl (fun _ => Entails.refl _) (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _) (fun _ _ => Entails.refl _)
    hsym_c hndef hven (syscall_cp_c_ppoll_zero_atom_ok onExit pl dqTsp tspBs)

@[fn_spec "__syscall_cp"]
theorem syscall_cp_ppoll_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqTsp : Dfrac) (tspBs : List (BitVec 8))
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollZeroSpec dqTsp tspBs) := by
  rw [hsym]
  exact syscall_cp_ppoll_zero_atom_ok onExit pl dqTsp tspBs hsym_c hndef hven

/-- `syscall_cpAtom` (`__syscall_cp`) satisfies `sccpPpollStdioSpec`. -/
theorem syscall_cp_ppoll_stdio_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ufdsBs tspBs rem : List (BitVec 8))
    (dqTsp dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.atomAddr syscall_cpAtom.id)
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollStdioSpec ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2) :=
  syscall_cp_trampoline_v4_atom_ok
    (fun nr ufds nfds tsp sigmask _ _ =>
      ⌜nr = SYS_PPOLL ∧
        0 < (nfds.truncate 32).toNat ∧
        (nfds.truncate 32).toNat ≤ FsState.maxOpenFds ∧
        ufds.toNat + (nfds.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
        ValidPpollStdioBuf (nfds.truncate 32).toNat ufdsBs ∧
        tsp ≠ 0#64 ∧
        tsp.toNat + 16 ≤ 2 ^ 64 ∧
        tspBs.length = 16 ∧
        word64OfBytesLE tspBs 0 = 0#64 ∧
        word64OfBytesLE tspBs 8 = 0#64 ∧
        sigmask = 0#64 ∧
        (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
        (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
      ptsTo ufds .full ufdsBs ∗ ptsTo tsp dqTsp tspBs ∗
      stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2)
    (fun _ ufds _ tsp _ _ _ r =>
      ⌜r = 0#64⌝ ∗ ptsTo ufds .full (ppollClearRevents ufdsBs) ∗
      ptsTo tsp dqTsp tspBs ∗ stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2)
    rfl (fun _ => Entails.refl _) (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _) (fun _ _ => Entails.refl _)
    hsym_c hndef hven
    (syscall_cp_c_ppoll_stdio_atom_ok onExit pl ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2)

@[fn_spec "__syscall_cp"]
theorem syscall_cp_ppoll_stdio_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ufdsBs tspBs rem : List (BitVec 8))
    (dqTsp dq1 dq2 : Dfrac) (e1 e2 : FdEntry)
    (hsym : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef : pl.undefWeak "__syscall_cp_c" = false)
    (hven : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp")
      (CodeAtomLoaded syscall_cpAtom pl ∗ CodeAtomLoaded syscall_cp_cAtom pl)
      (sccpPpollStdioSpec ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2) := by
  rw [hsym]
  exact syscall_cp_ppoll_stdio_atom_ok onExit pl ufdsBs tspBs rem dqTsp dq1 dq2 e1 e2
    hsym_c hndef hven

end -- public section

end VerifiedLibraries.MuslRust
