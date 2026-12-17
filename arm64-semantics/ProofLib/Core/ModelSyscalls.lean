/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.World
public import ProofLib.Core.VaSlots
public import ProofLib.Core.SyscallDefs
public import ProofLib.Core.SyscallArch
public import Iris.BI.DerivedLaws
import ProofLib.Core.Model
import ProofLib.Core.ModelSignalSyscallsCore

/-!
# Raw Linux AArch64 Syscall Step Soundness (`ProofLib.Core.ModelSyscalls`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core` with zero `Iris` or `Model` leakage into public `ProofLib.Logic`).
- **Purpose**: Provides shared `rawStepAt4_of_*` constructors, the AArch64 `LinuxSyscallEnv` /
  `rawStepAt4_of_linuxSyscallStep` bridge lifting architecture-neutral `LinuxSyscallStep` rules
  into `RawStepAt4`, and `RawStepAt4` signal-control syscall wrappers (`SYS_rt_sigaction`,
  `SYS_sigaltstack`, `SYS_rt_sigprocmask`, blocked `SYS_tkill`/`SYS_tgkill`) delegating to
  `ProofLib.Core.ModelSignalSyscallsCore`.
-/

set_option autoImplicit false

@[expose] public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

local infixr:65 " ⊙ " => Iris.ORA.op

/-- Single-instruction `pc -> pc + 4#64` raw relational transition contract over `WorldUR`,
    decoupling per-syscall (deterministic or non-deterministic) and per-atomic `MachineRelProp`
    proofs from `ExecAtRaw` and `SepProp`. -/
def RawStepAt4 (word : BitVec 32) (pc : BitVec 64)
    (P Q : Iris.UPred WorldUR) : Prop :=
  pc.toNat % 4 = 0 ∧
  ∃ inst : Instr, Arm64.decode word = some inst ∧
    ∀ s : State, s.status = .Running → s.pc = pc →
      Program.pureMem.fetchMem s.mem s.pc = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                  StateInterp s' ∗
                  (⌜nextPc = pc + 4#64⌝ ∗ Q))

/-- OOM-aware single-instruction `pc -> pc + 4#64` raw relational transition contract over
    `WorldUR`, parameterized by `allowOom : Bool`: when `allowOom = true`, transitioning to
    `s'.status = .OutOfMemory` is discharged immediately; otherwise `s'` must stay `.Running` at
    `pc + 4#64` with `StateInterpOom allowOom s' ∗ Q`. -/
def RawStepAt4Oom (word : BitVec 32) (pc : BitVec 64)
    (P Q : Iris.UPred WorldUR) : Prop :=
  pc.toNat % 4 = 0 ∧
  ∃ inst : Instr, Arm64.decode word = some inst ∧
    ∀ (allowOom : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchMem s.mem s.pc = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> (iprop(⌜allowOom = true ∧ s'.status = .OutOfMemory⌝) ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                    StateInterpOom allowOom s' ∗
                    (⌜nextPc = pc + 4#64⌝ ∗ Q)))

/-- Prove `RawStepAt4` for a non-`SVC #0` instruction (`execInstPure`) from a pure
    `MachineFrag` / `MachineRelProp` frame-preserving update with access to both
    `UserVaMapped s.mem` and `SigStateInv s`. -/
theorem rawStepAt4_of_frag_va_sig {word : BitVec 32} {inst : Instr} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, UserVaMapped s.mem → SigStateInv s → s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
      ∃ b' : MachineFrag,
        (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
        (ownFrag b' ⊢ Q))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    RawStepAt4 word pc P Q := by
  refine ⟨halign, inst, hdec, fun s hrun hpc hfetch s' hmstep => ?_⟩
  rw [step_pureMem_non_svc_eq hfetch h_not_svc hmstep]
  have hdrop :
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
      iprop(StateInterp s ∗ ownFrag b) :=
    Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans hP)
  refine hdrop.trans ?_
  have hextract :
      iprop(StateInterp s ∗ ownFrag b) ⊢
      iprop(⌜UserVaMapped s.mem ∧ SigStateInv s ∧ MachineRelProp s b⌝ ∗ (StateInterp s ∗ ownFrag b)) :=
    assert_pure_l (stateInterp_ownFrag_rel_va_sig s b)
  refine hextract.trans ?_
  refine pure_sep_elim_l fun ⟨hva, hsig, hrel_b⟩ => ?_
  obtain ⟨hrun', hpc', b', hupd, hQ⟩ := hstep s hva hsig hrun hpc hrel_b
  refine (stateInterp_ownFrag_bupd_update hupd (execInstPure_userVaMapped inst)
    (execInstPure_sigStateInv inst hrun')).trans ?_
  apply Iris.BIUpdate.mono
  refine (Iris.BI.sep_mono .rfl hQ).trans ?_
  refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
  exact pure_sep_intro_l ⟨hrun', hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Prove `RawStepAt4` for a non-`SVC #0` instruction (`execInstPure`) from a pure
    `MachineFrag` / `MachineRelProp` frame-preserving update with access to `UserVaMapped s.mem`. -/
theorem rawStepAt4_of_frag_va {word : BitVec 32} {inst : Instr} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, UserVaMapped s.mem → s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
      ∃ b' : MachineFrag,
        (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
        (ownFrag b' ⊢ Q))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    RawStepAt4 word pc P Q :=
  rawStepAt4_of_frag_va_sig halign hdec hP
    (fun s hva _ hrun hpc hrel => hstep s hva hrun hpc hrel) h_not_svc

/-- Prove `RawStepAt4` for a non-`SVC #0` instruction (`execInstPure`) from a pure
    `MachineFrag` / `MachineRelProp` frame-preserving update (supporting deterministic,
    existential, and disjunctive postconditions `Q`). -/
theorem rawStepAt4_of_frag {word : BitVec 32} {inst : Instr} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
      ∃ b' : MachineFrag,
        (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
        (ownFrag b' ⊢ Q))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    RawStepAt4 word pc P Q :=
  rawStepAt4_of_frag_va halign hdec hP
    (fun s _ hrun hpc hrel => hstep s hrun hpc hrel) h_not_svc

/-- Prove `RawStepAt4` for a relational `SVC #0` syscall over `Syscall.standard` with access to
    both `UserVaMapped s.mem` and `SigStateInv s`, producing a post-fragment `b'` and proof
    `ownFrag b' ⊢ Q` for every possible `sRaw` satisfying `Syscall.standard s sRaw`.
    Totality (`syscall_standard_total`) is handled automatically by `step_exec_rel_raw`. -/
theorem rawStepAt4_of_rel_svc_va_sig {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, UserVaMapped s.mem → SigStateInv s → s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
          (ownFrag b' ⊢ Q)) :
    RawStepAt4 0xd4000001#32 pc P Q := by
  refine ⟨halign, .system false 0#16, decode_svc0Word, fun s hrun hpc hfetch s' hmstep => ?_⟩
  have hsvc : evalSvcRel Syscall.standard s s' := (step_pureMem_svc_iff hrun hfetch).mp hmstep
  rcases hsvc with ⟨sRaw, sve', hsRaw, hvl, rfl⟩
  have hsvc' : evalSvcRel Syscall.standard s { wrapSvcState s sRaw with sve := sve' } :=
    ⟨sRaw, sve', hsRaw, hvl, rfl⟩
  have hdrop :
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 0xd4000001#32)) ∗ P) ⊢
      iprop(StateInterp s ∗ ownFrag b) :=
    Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans hP)
  refine hdrop.trans ?_
  have hextract :
      iprop(StateInterp s ∗ ownFrag b) ⊢
      iprop(⌜UserVaMapped s.mem ∧ SigStateInv s ∧ MachineRelProp s b⌝ ∗ (StateInterp s ∗ ownFrag b)) :=
    assert_pure_l (stateInterp_ownFrag_rel_va_sig s b)
  refine hextract.trans ?_
  refine pure_sep_elim_l fun ⟨hva, hsig, hrel_b⟩ => ?_
  obtain ⟨hrun', hpc', b', hupd, hQ⟩ := hstep s hva hsig hrun hpc hrel_b sRaw hsRaw
  refine (stateInterp_ownFrag_bupd_update (s' := { wrapSvcState s sRaw with sve := sve' })
    (fun bf hrel => hupd bf hrel)
    (evalSvcRel_standard_userVaMapped hsvc')
    (evalSvcRel_standard_sigStateInv hsvc' hrun')).trans ?_
  apply Iris.BIUpdate.mono
  refine (Iris.BI.sep_mono .rfl hQ).trans ?_
  refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
  exact pure_sep_intro_l ⟨hrun', hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Prove `RawStepAt4Oom` for a relational `SVC #0` syscall over `Syscall.standard` with access to
    both `UserVaMapped s.mem` and `SigStateInv s`, allowing either `.OutOfMemory` termination when
    `allowOom = true` or a normal `.Running` post-fragment transition `b'` entailing `Q`. -/
theorem rawStepAt4Oom_of_rel_svc_va_sig {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ (allowOom : Bool) (s : State),
      UserVaMapped s.mem → SigStateInv s → s.status = .Running → s.pc = pc →
      MachineRelPropOom allowOom s b →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        (allowOom = true ∧ s'.status = .OutOfMemory) ∨
        (s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
          ∃ b' : MachineFrag,
            (∀ bf, MachineRelPropOom allowOom s (b • bf) →
              MachineRelPropOom allowOom s' (b' • bf)) ∧
            (ownFrag b' ⊢ Q))) :
    RawStepAt4Oom 0xd4000001#32 pc P Q := by
  refine ⟨halign, .system false 0#16, decode_svc0Word,
    fun allowOom s hrun hpc hfetch s' hmstep => ?_⟩
  have hsvc : evalSvcRel Syscall.standard s s' := (step_pureMem_svc_iff hrun hfetch).mp hmstep
  rcases hsvc with ⟨sRaw, sve', hsRaw, hvl, rfl⟩
  have hsvc' : evalSvcRel Syscall.standard s { wrapSvcState s sRaw with sve := sve' } :=
    ⟨sRaw, sve', hsRaw, hvl, rfl⟩
  have hdrop :
      iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 0xd4000001#32)) ∗ P) ⊢
      iprop(StateInterpOom allowOom s ∗ ownFrag b) :=
    Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans hP)
  refine hdrop.trans ?_
  have hextract :
      iprop(StateInterpOom allowOom s ∗ ownFrag b) ⊢
      iprop(⌜UserVaMapped s.mem ∧ SigStateInv s ∧ MachineRelPropOom allowOom s b⌝ ∗
        (StateInterpOom allowOom s ∗ ownFrag b)) :=
    assert_pure_l (stateInterpOom_ownFrag_rel_va_sig s b)
  refine hextract.trans ?_
  refine pure_sep_elim_l fun ⟨hva, hsig, hrel_b⟩ => ?_
  rcases hstep allowOom s hva hsig hrun hpc hrel_b sRaw hsRaw with
    ⟨hallow, hoom⟩ | ⟨hrun', hpc', b', hupd, hQ⟩
  · exact (Iris.BI.pure_intro ⟨hallow, hoom⟩).trans (Iris.BI.or_intro_l.trans Iris.BIUpdate.intro)
  · refine (stateInterpOom_ownFrag_bupd_update (s' := { wrapSvcState s sRaw with sve := sve' })
      (fun bf hrel => hupd bf hrel)
      (evalSvcRel_standard_userVaMapped hsvc')
      (evalSvcRel_standard_sigStateInv hsvc' hrun')).trans ?_
    apply Iris.BIUpdate.mono
    refine (Iris.BI.sep_mono .rfl hQ).trans ?_
    refine (Iris.BI.exists_intro_trans (pc + 4#64) ?_).trans Iris.BI.or_intro_r
    exact pure_sep_intro_l ⟨hrun', hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Prove `RawStepAt4` for a relational `SVC #0` syscall over `Syscall.standard` with access to
    `UserVaMapped s.mem`. -/
theorem rawStepAt4_of_rel_svc_va {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, UserVaMapped s.mem → s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
          (ownFrag b' ⊢ Q)) :
    RawStepAt4 0xd4000001#32 pc P Q :=
  rawStepAt4_of_rel_svc_va_sig halign hP fun s hva _ hrun hpc hrel sRaw hsRaw =>
    hstep s hva hrun hpc hrel sRaw hsRaw

/-- Prove `RawStepAt4` for a relational `SVC #0` syscall over `Syscall.standard`. -/
theorem rawStepAt4_of_rel_svc {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
          (ownFrag b' ⊢ Q)) :
    RawStepAt4 0xd4000001#32 pc P Q :=
  rawStepAt4_of_rel_svc_va halign hP fun s _ hrun hpc hrel sRaw hsRaw =>
    hstep s hrun hpc hrel sRaw hsRaw

/-- Prove `RawStepAt4` for a deterministic `SVC #0` syscall over `Syscall.standard` where every
    relational successor `sRaw` equals `sDet` and `wrapSvcState s sDet = sDet`, with access to
    both `UserVaMapped s.mem` and `SigStateInv s`. -/
theorem rawStepAt4_of_det_svc_va_sig {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, UserVaMapped s.mem → SigStateInv s → s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∃ sDet : State,
        (∀ sRaw, Syscall.standard s sRaw → sRaw = sDet) ∧
        wrapSvcState s sDet = sDet ∧
        sDet.status = .Running ∧ sDet.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp sDet (b' • bf)) ∧
          (ownFrag b' ⊢ Q)) :
    RawStepAt4 0xd4000001#32 pc P Q :=
  rawStepAt4_of_rel_svc_va_sig halign hP fun s hva hsig hrun hpc hrel sRaw hsRaw => by
    obtain ⟨sDet, hdet, hwrap, hrun', hpc', b', hupd, hQ⟩ := hstep s hva hsig hrun hpc hrel
    have hsRaw_eq : sRaw = sDet := hdet sRaw hsRaw
    dsimp only
    rw [hsRaw_eq, hwrap]
    exact ⟨hrun', hpc', b', hupd, hQ⟩

/-- Prove `RawStepAt4` for a deterministic `SVC #0` syscall over `Syscall.standard` with access to
    `UserVaMapped s.mem`. -/
theorem rawStepAt4_of_det_svc_va {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, UserVaMapped s.mem → s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∃ sDet : State,
        (∀ sRaw, Syscall.standard s sRaw → sRaw = sDet) ∧
        wrapSvcState s sDet = sDet ∧
        sDet.status = .Running ∧ sDet.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp sDet (b' • bf)) ∧
          (ownFrag b' ⊢ Q)) :
    RawStepAt4 0xd4000001#32 pc P Q :=
  rawStepAt4_of_det_svc_va_sig halign hP fun s hva _ hrun hpc hrel => hstep s hva hrun hpc hrel

/-- Prove `RawStepAt4` for a deterministic `SVC #0` syscall over `Syscall.standard`. -/
theorem rawStepAt4_of_det_svc {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∃ sDet : State,
        (∀ sRaw, Syscall.standard s sRaw → sRaw = sDet) ∧
        wrapSvcState s sDet = sDet ∧
        sDet.status = .Running ∧ sDet.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp sDet (b' • bf)) ∧
          (ownFrag b' ⊢ Q)) :
    RawStepAt4 0xd4000001#32 pc P Q :=
  rawStepAt4_of_det_svc_va halign hP fun s _ hrun hpc hrel => hstep s hrun hpc hrel

/-! ## 1. Shared Byte-Offset Readers & `SVC #0` Helpers -/

theorem syscall_standard_of_find {s sRaw : State} {nr : BitVec 64} {rel : Syscall.SyscallRel}
    (hx8 : s.readReg64 Reg.x8 = nr)
    (hfind : Syscall.standardTable.find? (·.1 == nr) = some (nr, rel)) :
    Syscall.standard s sRaw ↔ rel s sRaw := by
  unfold Syscall.standard Syscall.dispatch
  rw [hx8, hfind]

theorem syscall_standard_of_det_fn {s sRaw : State} {nr : BitVec 64} {hnd : State → State}
    (hx8 : s.readReg64 Reg.x8 = nr)
    (hfind : Syscall.standardTable.find? (·.1 == nr) = some (nr, SvcRel.ofFn hnd))
    (hsRaw : Syscall.standard s sRaw) :
    sRaw = hnd s :=
  (syscall_standard_of_find hx8 hfind).mp hsRaw

theorem wrapSvcState_nomem {s sOut : State}
    (hmem : sOut.mem = s.mem)
    (htpidr : sOut.tpidrEl0 = s.tpidrEl0) :
    wrapSvcState s sOut = sOut :=
  wrapSvcState_eq_of_preserves_frozen (fun _ _ => by rw [hmem]) htpidr

theorem wrapSvcState_writeBytes {s sOut : State} {ea : BitVec 64} {bs : List (BitVec 8)}
    (hcw : s.mem.canWrite ea bs.length = true)
    (hmem : sOut.mem = s.mem.writeBytes ea bs)
    (htpidr : sOut.tpidrEl0 = s.tpidrEl0) :
    wrapSvcState s sOut = sOut :=
  wrapSvcState_eq_of_preserves_frozen
    (fun a hfr => by rw [hmem]; exact writeBytes_preserves_frozen hcw a hfr)
    htpidr

theorem bv_add_ofNat_add_local (base : BitVec 64) (m n : Nat) :
    base + BitVec.ofNat 64 m + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem list_getD_eq_getElem_local {α : Type} (xs : List α) (d : α) (i : Nat)
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD, hi]

theorem mem_read8_at_local (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8))
    (hread8 : ∀ (i : Nat) (hi : i < bs.length), m.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi)
    {off : Nat} (hoff : off + 1 ≤ bs.length) :
    m.read8 (ea + BitVec.ofNat 64 off) = bs.getD off 0#8 := by
  rw [hread8 off (by omega), list_getD_eq_getElem_local bs 0#8 off (by omega)]

theorem mem_read16_at_local (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8))
    (hread8 : ∀ (i : Nat) (hi : i < bs.length), m.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi)
    {off : Nat} (hoff : off + 2 ≤ bs.length) :
    m.read16 (ea + BitVec.ofNat 64 off) = word16OfBytesLE bs off := by
  simp only [Mem.read16, word16OfBytesLE]
  have h0 : ea + BitVec.ofNat 64 off + 0#64 = ea + BitVec.ofNat 64 off := BitVec.add_zero _
  have h1 : ea + BitVec.ofNat 64 off + 1#64 = ea + BitVec.ofNat 64 (off + 1) :=
    bv_add_ofNat_add_local ea off 1
  rw [h0, h1, mem_read8_at_local m ea bs hread8 (by omega),
      mem_read8_at_local m ea bs hread8 (by omega)]

theorem mem_read32_at_local (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8))
    (hread8 : ∀ (i : Nat) (hi : i < bs.length), m.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi)
    {off : Nat} (hoff : off + 4 ≤ bs.length) :
    m.read32 (ea + BitVec.ofNat 64 off) = word32OfBytesLE bs off := by
  simp only [Mem.read32, word32OfBytesLE]
  have h0 : ea + BitVec.ofNat 64 off + 0#64 = ea + BitVec.ofNat 64 off := BitVec.add_zero _
  have h1 : ea + BitVec.ofNat 64 off + 1#64 = ea + BitVec.ofNat 64 (off + 1) :=
    bv_add_ofNat_add_local ea off 1
  have h2 : ea + BitVec.ofNat 64 off + 2#64 = ea + BitVec.ofNat 64 (off + 2) :=
    bv_add_ofNat_add_local ea off 2
  have h3 : ea + BitVec.ofNat 64 off + 3#64 = ea + BitVec.ofNat 64 (off + 3) :=
    bv_add_ofNat_add_local ea off 3
  rw [h0, h1, h2, h3,
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega),
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega)]

private theorem append32_4x8_eq_local (hi32 : BitVec 32) (b3 b2 b1 b0 : BitVec 8) :
    (hi32 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64) =
      (hi32 ++ (b3 ++ b2 ++ b1 ++ b0 : BitVec 32)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp only [show i - 8 - 8 - 8 < 8 by omega, h32, ↓reduceIte]
  · simp only [show ¬(i < 8) by omega,
               show ¬(i - 8 < 8) by omega,
               show ¬(i - 8 - 8 < 8) by omega,
               show ¬(i - 8 - 8 - 8 < 8) by omega,
               h32, ↓reduceIte]
    exact congrArg hi32.getLsbD (by omega)

theorem mem_read64_at_local (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8))
    (hread8 : ∀ (i : Nat) (hi : i < bs.length), m.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi)
    {off : Nat} (hoff : off + 8 ≤ bs.length) :
    m.read64 (ea + BitVec.ofNat 64 off) = word64OfBytesLE bs off := by
  simp only [Mem.read64, append32_4x8_eq_local ( _ ++ _ ++ _ ++ _ ), word64OfBytesLE, word32OfBytesLE]
  have h0 : ea + BitVec.ofNat 64 off + 0#64 = ea + BitVec.ofNat 64 off := BitVec.add_zero _
  have h1 : ea + BitVec.ofNat 64 off + 1#64 = ea + BitVec.ofNat 64 (off + 1) := bv_add_ofNat_add_local ea off 1
  have h2 : ea + BitVec.ofNat 64 off + 2#64 = ea + BitVec.ofNat 64 (off + 2) := bv_add_ofNat_add_local ea off 2
  have h3 : ea + BitVec.ofNat 64 off + 3#64 = ea + BitVec.ofNat 64 (off + 3) := bv_add_ofNat_add_local ea off 3
  have h4 : ea + BitVec.ofNat 64 off + 4#64 = ea + BitVec.ofNat 64 (off + 4) := bv_add_ofNat_add_local ea off 4
  have h5 : ea + BitVec.ofNat 64 off + 5#64 = ea + BitVec.ofNat 64 (off + 4 + 1) := bv_add_ofNat_add_local ea off 5
  have h6 : ea + BitVec.ofNat 64 off + 6#64 = ea + BitVec.ofNat 64 (off + 4 + 2) := bv_add_ofNat_add_local ea off 6
  have h7 : ea + BitVec.ofNat 64 off + 7#64 = ea + BitVec.ofNat 64 (off + 4 + 3) := bv_add_ofNat_add_local ea off 7
  rw [h0, h1, h2, h3, h4, h5, h6, h7,
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega),
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega),
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega),
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega)]

theorem regs_of_fragRegs {s : State} {rb : MachineRegs} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragRegs rb • bf)) :
    MachineRegs.ofState s = rb := by
  have hr : MachineRelProp s (fragRegs rb) := machineRelProp_mono hrel ⟨bf, rfl⟩
  exact hr.1

theorem readReg64_x0 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x0 = rb.x0 := by rw [← h]; rfl
theorem readReg64_x1 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x1 = rb.x1 := by rw [← h]; rfl
theorem readReg64_x2 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x2 = rb.x2 := by rw [← h]; rfl
theorem readReg64_x3 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x3 = rb.x3 := by rw [← h]; rfl
theorem readReg64_x4 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x4 = rb.x4 := by rw [← h]; rfl
theorem readReg64_x5 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x5 = rb.x5 := by rw [← h]; rfl
theorem readReg64_x8 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x8 = rb.x8 := by rw [← h]; rfl
theorem readReg32_x0 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg32 Reg.x0 = rb.x0.truncate 32 := by
  change (s.readReg64 Reg.x0).truncate 32 = _; rw [readReg64_x0 h]
theorem readReg32_x1 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg32 Reg.x1 = rb.x1.truncate 32 := by
  change (s.readReg64 Reg.x1).truncate 32 = _; rw [readReg64_x1 h]
theorem sp_of_fragRegs {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.sp = rb.sp := by rw [← h]; rfl

private local instance : Std.Associative (α := MachineFrag) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := MachineFrag) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩
private local instance : Std.Associative (α := LinuxMemFrag) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := LinuxMemFrag) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩

theorem rel_perm {s : State} {f1 f2 : MachineFrag} (h : f1 = f2)
    (hrel : MachineRelProp s f1) : MachineRelProp s f2 := h ▸ hrel

theorem upd_regs {s s' : State} {rb rb' : MachineRegs} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragRegs rb ⊙ bf))
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hbrk : s'.brkStart = s.brkStart ∧ s'.brk = s.brk)
    (hphys : s'.physMemAvail = s.physMemAvail)
    (hfs : s'.fs = s.fs)
    (htrace : s'.trace = s.trace)
    (hsa : s'.sigActions = s.sigActions)
    (hsas : s'.sigAltStack = s.sigAltStack)
    (hexcl : s'.exclFails = s.exclFails)
    (hsm : s'.sigMask = s.sigMask := by rfl)
    (hsp : s'.sigPending = s.sigPending := by rfl) :
    MachineRelProp s' (fragRegs rb' ⊙ bf) :=
  machineRelProp_update_regs hrb' hmem htpidr hbrk hphys hfs htrace hsa hsas hexcl hrel hsm hsp

/-! ## 2. Architecture-Neutral Linux Syscall Bridge (`arm64SyscallEnv` & `rawStepAt4_of_linuxSyscallStep`) -/

/-- Linux AArch64 `LinuxSyscallEnv` connecting `arm64VaSlotConfig` and `Arm64.arm64Abi`. -/
def arm64SyscallEnv : LinuxSyscallEnv where
  cfg := arm64VaSlotConfig
  abi := Arm64.arm64Abi
  vaLimit_eq := by decide
  untag_of_le := fun x hx => untaggedAddr_of_le_userVaLimit hx
  statLen := 128
  length_encodeStat := fun e => by
    cases e <;> simp [Arm64.encodeLinuxStat, AsmCore.encodeGenericStat, leBytes64, leBytes32]

/-- Extract `AsmCore.SyscallArgs` from an AArch64 `MachineRegs` bank (`X0..X5`, `SP`). -/
def arm64ArgsOfRegs (rb : MachineRegs) : AsmCore.SyscallArgs where
  a0 := rb.x0
  a1 := rb.x1
  a2 := rb.x2
  a3 := rb.x3
  a4 := rb.x4
  a5 := rb.x5
  sp := rb.sp

theorem arm64Args_eq_of_regs {s : State} {rb : MachineRegs}
    (h : MachineRegs.ofState s = rb) :
    Arm64.arm64Args s = arm64ArgsOfRegs rb := by
  subst h
  rfl

/-- `wrapSvcState s sRaw = sRaw` whenever `KeepsFrozen s.mem sRaw.mem` and `tpidrEl0` is preserved. -/
theorem wrapSvcState_eq_of_keepsFrozen {s sRaw : State}
    (hf : KeepsFrozen s.mem sRaw.mem)
    (htpidr : sRaw.tpidrEl0 = s.tpidrEl0) :
    wrapSvcState s sRaw = sRaw :=
  wrapSvcState_eq_of_preserves_frozen hf htpidr

/-- Discharge the `Syscall.standard` dispatch premise for any deterministic `AsmCore.SyscallHandler`
    wrapped by `Arm64.applySyscallResult`. -/
theorem syscall_standard_det_dispatch {nr : BitVec 64} {h : AsmCore.SyscallHandler}
    {hnd : State → State}
    (hfind : Syscall.standardTable.find? (·.1 == nr) = some (nr, SvcRel.ofFn hnd))
    (heq : ∀ s : State, hnd s = Arm64.applySyscallResult s (h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os)) :
    ∀ s s' : State, s.readReg64 .x8 = nr →
      Syscall.standard s s' →
      AsmCore.SyscallHandlerRel.ofFn h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
        (fun r => s' = Arm64.applySyscallResult s r) := fun s s' hx8 hs' => by
  rw [syscall_standard_of_det_fn hx8 hfind hs', heq s]
  rfl

/-- Frame an unused `LinuxMemFrag` on the left of a `LinuxSyscallStep`. -/
theorem linuxSyscallStep_frame_left
    {env : LinuxSyscallEnv} {h : AsmCore.SyscallHandlerRel} {args : AsmCore.SyscallArgs}
    {fFrame fPre : LinuxMemFrag} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} {post : BitVec 64 → LinuxMemFrag → Prop}
    (hs : LinuxSyscallStep env h args fPre onExit onOom post) :
    LinuxSyscallStep env h args (fFrame • fPre) onExit onOom
      (fun ret f => ∃ fPost, f = fFrame • fPost ∧ post ret fPost) := by
  intro m os hva hsig hrel
  have hrelPre : LinuxMemRel env.cfg m os fPre :=
    linuxMemRel_mono_left (by rwa [Iris.ORA.comm] at hrel)
  obtain ⟨htot, hsafety⟩ := hs m os hva hsig hrelPre
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hf, hout⟩ := hsafety P hP
  refine ⟨r, hPr, hf, ?_⟩
  rcases hout with hExit | hOom | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hpost⟩
  · exact Or.inl hExit
  · exact Or.inr (Or.inl hOom)
  · refine Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fFrame • fPost, fun frame hfr => ?_,
      fPost, rfl, hpost⟩)
    have hfr' : LinuxMemRel env.cfg m os (fPre • (fFrame • frame)) := by
      have heq : (fFrame • fPre) • frame = fPre • (fFrame • frame) := by ac_rfl
      exact heq ▸ hfr
    have hpost' := hupd (fFrame • frame) hfr'
    have heq' : fPost • (fFrame • frame) = (fFrame • fPost) • frame := by ac_rfl
    exact heq' ▸ hpost'

/-- Lift an architecture-neutral normal-returning `LinuxSyscallStep` over `arm64SyscallEnv` into
    an AArch64 `RawStepAt4` over `Syscall.standard`. -/
theorem rawStepAt4_of_linuxSyscallStep
    {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {pc : BitVec 64} {rb : MachineRegs} {fPre : LinuxMemFrag}
    {postCore : BitVec 64 → LinuxMemFrag → Prop}
    {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = nr)
    (hdisp : ∀ s s' : State, s.readReg64 .x8 = nr →
      Syscall.standard s s' →
      h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os (fun r => s' = Arm64.applySyscallResult s r))
    (hstep : LinuxSyscallStep arm64SyscallEnv h (arm64ArgsOfRegs rb) fPre
      (fun _ => False) (fun _ _ => False) postCore)
    (hpost : ∀ ret fPost, postCore ret fPost →
      ownFrag (fragRegs { rb with x0 := ret } • ofLinux fPost) ⊢ Q) :
    RawStepAt4 0xd4000001#32 pc (ownFrag (fragRegs rb • ofLinux fPre)) Q := by
  refine rawStepAt4_of_rel_svc_va_sig halign .rfl
    fun s hva hsig hrun hpc hrel_b sRaw hsRaw => ?_
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hrel_b
  have hlin : LinuxMemRel arm64VaSlotConfig s.mem s.os fPre := by
    have h1 := (machineRelProp_iff_linux s (fragRegs rb • ofLinux fPre)).mp hrel_b
    have h2 := h1.2.2.2
    simp only [toLinux_op, toLinux_fragRegs, toLinux_ofLinux, LinuxMemFrag.empty_op] at h2
    exact h2
  have hh := hdisp s sRaw (readReg64_x8 hrb ▸ hnr) hsRaw
  rw [arm64Args_eq_of_regs hrb] at hh
  obtain ⟨_, hsafety⟩ := hstep s.mem s.os hva ((sigStateInv_iff_core s).mp hsig) hlin
  obtain ⟨r, hsRaw_eq, hf, hout⟩ := hsafety _ hh
  rcases hout with ⟨_, _, hFalse⟩ | ⟨_, hFalse⟩ |
      ⟨hrun_r, hwr_r, hadv_r, _hva', _hsig', fPost, hupd, hpost_r⟩
  · exact False.elim hFalse
  · exact False.elim hFalse
  · have hwrap : wrapSvcState s sRaw = sRaw :=
      wrapSvcState_eq_of_keepsFrozen (by rw [hsRaw_eq]; exact hf) (by rw [hsRaw_eq])
    dsimp only
    rw [hwrap]
    have hrun' : sRaw.status = .Running := by
      rw [hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hrun_r]; exact hrun
    have hpc' : sRaw.pc = pc + 4#64 := by
      rw [hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hadv_r, hpc]; rfl
    have hregs' : MachineRegs.ofState sRaw = { rb with x0 := r.ret } := by
      have h1 : MachineRegs.ofState sRaw = MachineRegs.ofState (s.writeReg64 Reg.x0 r.ret) := by
        rw [hsRaw_eq]
        dsimp only [Arm64.applySyscallResult]
        rw [hwr_r]
        rfl
      rw [h1, MachineRegs.ofState_writeReg64, hrb]
      rfl
    refine ⟨hrun', hpc', fragRegs { rb with x0 := r.ret } • ofLinux fPost,
      machineRelProp_upd_linux hregs' (by rw [hsRaw_eq]) (by rw [hsRaw_eq])
        (by rw [hsRaw_eq]; exact hupd),
      hpost r.ret fPost hpost_r⟩

/-- Convenience variant of `rawStepAt4_of_linuxSyscallStep` accepting an arbitrary precondition `P`
    entailing `ownFrag (fragRegs rb • ofLinux fPre)`. -/
theorem rawStepAt4_of_linuxSyscallStep_eq
    {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {pc : BitVec 64} {rb : MachineRegs} {fPre : LinuxMemFrag}
    {postCore : BitVec 64 → LinuxMemFrag → Prop}
    {P Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag (fragRegs rb • ofLinux fPre))
    (hnr : rb.x8 = nr)
    (hdisp : ∀ s s' : State, s.readReg64 .x8 = nr →
      Syscall.standard s s' →
      h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os (fun r => s' = Arm64.applySyscallResult s r))
    (hstep : LinuxSyscallStep arm64SyscallEnv h (arm64ArgsOfRegs rb) fPre
      (fun _ => False) (fun _ _ => False) postCore)
    (hpost : ∀ ret fPost, postCore ret fPost →
      ownFrag (fragRegs { rb with x0 := ret } • ofLinux fPost) ⊢ Q) :
    RawStepAt4 0xd4000001#32 pc P Q := by
  have hbase := rawStepAt4_of_linuxSyscallStep halign hnr hdisp hstep hpost
  rcases hbase with ⟨hal, inst, hdec, htr⟩
  refine ⟨hal, inst, hdec, fun s hrun hpc hfetch s' hmstep => ?_⟩
  exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hP)).trans
    (htr s hrun hpc hfetch s' hmstep)

theorem ofLinux_fragOomAllowed :
    ofLinux LinuxMemFrag.fragOomAllowed = fragOomAllowed := rfl

/-- Lift an architecture-neutral `LinuxMemRelOom arm64VaSlotConfig allowOom` frame-preserving
    update to `MachineRelPropOom allowOom`. -/
theorem machineRelPropOom_upd_linux {allowOom : Bool} {s s' : State} {rb rb' : MachineRegs}
    {fPre fPost : LinuxMemFrag}
    (hregs' : MachineRegs.ofState s' = rb')
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hexcl : s'.exclFails = s.exclFails)
    (hupd : ∀ lbf : LinuxMemFrag,
      LinuxMemRelOom arm64VaSlotConfig allowOom s.mem s.os (fPre • lbf) →
      LinuxMemRelOom arm64VaSlotConfig allowOom s'.mem s'.os (fPost • lbf)) :
    ∀ bf : MachineFrag,
      MachineRelPropOom allowOom s ((fragRegs rb • ofLinux fPre) • bf) →
      MachineRelPropOom allowOom s' ((fragRegs rb' • ofLinux fPost) • bf) :=
  machineRelPropOomCore_upd_linux arm64LinuxCpuView hregs' htpidr hexcl hupd

/-- Lift an architecture-neutral OOM-aware `LinuxSyscallStepOom` over `arm64SyscallEnv` into
    an AArch64 `RawStepAt4Oom` over `Syscall.standard`. -/
theorem rawStepAt4Oom_of_linuxSyscallStepOom
    {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {pc : BitVec 64} {rb : MachineRegs} {fPre : LinuxMemFrag}
    {postCore : BitVec 64 → LinuxMemFrag → Prop}
    {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = nr)
    (hdisp : ∀ s s' : State, s.readReg64 .x8 = nr →
      Syscall.standard s s' →
      h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os (fun r => s' = Arm64.applySyscallResult s r))
    (hstep : ∀ allowOom : Bool,
      LinuxSyscallStepOom arm64SyscallEnv allowOom h (arm64ArgsOfRegs rb) fPre
        (fun _ => False) (fun _ _ => False) postCore)
    (hpost : ∀ ret fPost, postCore ret fPost →
      ownFrag (fragRegs { rb with x0 := ret } • ofLinux fPost) ⊢ Q) :
    RawStepAt4Oom 0xd4000001#32 pc (ownFrag (fragRegs rb • ofLinux fPre)) Q := by
  refine rawStepAt4Oom_of_rel_svc_va_sig halign .rfl
    fun allowOom s hva hsig hrun hpc hrel_b sRaw hsRaw => ?_
  have hrb : MachineRegs.ofState s = rb := by
    have h1 := (machineRelPropOomCore_iff_linux arm64LinuxCpuView allowOom s
      (fragRegs rb • ofLinux fPre)).mp hrel_b
    exact h1.1
  have hlin : LinuxMemRelOom arm64VaSlotConfig allowOom s.mem s.os fPre := by
    have h1 := (machineRelPropOomCore_iff_linux arm64LinuxCpuView allowOom s
      (fragRegs rb • ofLinux fPre)).mp hrel_b
    have h2 := h1.2.2.2
    simp only [toLinuxCore_op, toLinuxCore_ofLinuxCore] at h2
    have hfr : toLinuxCore (fragRegs rb) = {} := rfl
    rw [hfr, LinuxMemFrag.empty_op] at h2
    exact h2
  have hh := hdisp s sRaw (readReg64_x8 hrb ▸ hnr) hsRaw
  rw [arm64Args_eq_of_regs hrb] at hh
  obtain ⟨_, hsafety⟩ := hstep allowOom s.mem s.os hva ((sigStateInv_iff_core s).mp hsig) hlin
  obtain ⟨r, hsRaw_eq, hf, hout⟩ := hsafety _ hh
  rcases hout with ⟨_, _, hFalse⟩ | ⟨hoom_r, hallow | hFalse⟩ |
      ⟨hrun_r, hwr_r, hadv_r, _hva', _hsig', fPost, hupd, hpost_r⟩
  · exact False.elim hFalse
  · refine Or.inl ⟨hallow, ?_⟩
    dsimp only [wrapSvcState]
    rw [hsRaw_eq]
    dsimp only [Arm64.applySyscallResult]
    rw [hoom_r]
  · exact False.elim hFalse
  · refine Or.inr ?_
    have hwrap : wrapSvcState s sRaw = sRaw :=
      wrapSvcState_eq_of_keepsFrozen (by rw [hsRaw_eq]; exact hf) (by rw [hsRaw_eq])
    rw [hwrap]
    have hrun' : sRaw.status = .Running := by
      rw [hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hrun_r]; exact hrun
    have hpc' : sRaw.pc = pc + 4#64 := by
      rw [hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hadv_r, hpc]; rfl
    have hregs' : MachineRegs.ofState sRaw = { rb with x0 := r.ret } := by
      have h1 : MachineRegs.ofState sRaw = MachineRegs.ofState (s.writeReg64 Reg.x0 r.ret) := by
        rw [hsRaw_eq]
        dsimp only [Arm64.applySyscallResult]
        rw [hwr_r]
        rfl
      rw [h1, MachineRegs.ofState_writeReg64, hrb]
      rfl
    refine ⟨hrun', hpc', fragRegs { rb with x0 := r.ret } • ofLinux fPost,
      machineRelPropOom_upd_linux hregs' (by rw [hsRaw_eq]) (by rw [hsRaw_eq])
        (by rw [hsRaw_eq]; exact hupd),
      hpost r.ret fPost hpost_r⟩

/-- Convenience variant of `rawStepAt4Oom_of_linuxSyscallStepOom` accepting an arbitrary precondition
    `P` entailing `ownFrag (fragRegs rb • ofLinux fPre)`. -/
theorem rawStepAt4Oom_of_linuxSyscallStepOom_eq
    {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {pc : BitVec 64} {rb : MachineRegs} {fPre : LinuxMemFrag}
    {postCore : BitVec 64 → LinuxMemFrag → Prop}
    {P Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag (fragRegs rb • ofLinux fPre))
    (hnr : rb.x8 = nr)
    (hdisp : ∀ s s' : State, s.readReg64 .x8 = nr →
      Syscall.standard s s' →
      h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os (fun r => s' = Arm64.applySyscallResult s r))
    (hstep : ∀ allowOom : Bool,
      LinuxSyscallStepOom arm64SyscallEnv allowOom h (arm64ArgsOfRegs rb) fPre
        (fun _ => False) (fun _ _ => False) postCore)
    (hpost : ∀ ret fPost, postCore ret fPost →
      ownFrag (fragRegs { rb with x0 := ret } • ofLinux fPost) ⊢ Q) :
    RawStepAt4Oom 0xd4000001#32 pc P Q := by
  have hbase := rawStepAt4Oom_of_linuxSyscallStepOom halign hnr hdisp hstep hpost
  rcases hbase with ⟨hal, inst, hdec, htr⟩
  refine ⟨hal, inst, hdec, fun allowOom s hrun hpc hfetch s' hmstep => ?_⟩
  exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hP)).trans
    (htr allowOom s hrun hpc hfetch s' hmstep)

/-! ## 3. `SYS_rt_sigaction` (`134`) -/

/-- `SYS_rt_sigaction` (`134`) query with `act = 0` and `oldact = 0` (`sigsetsize = 8`). -/
theorem step_sys_rt_sigaction_query_null_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      (ownFrag (fragRegs rb))
      (ownFrag (fragRegs { rb with x0 := 0#64 })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq (fPre := {}) halign
    (by simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]; exact Iris.BI.sep_emp.mpr)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_query_null hsig_pos hsig_le hact hold hsz)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]
      exact Iris.BI.sep_emp.mp)

/-- `SYS_rt_sigaction` (`134`) with non-null `act` (`rb.x1 ≠ 0`), null `oldact` (`rb.x2 = 0`), and
    `sigsetsize = 8`: installs `evalRtSigactionUpdate actBs` in `fragSigActions` and returns `0`.
    Does not require `fragSigPending` when `signum ≠ SIGABRT` or `handler ≠ SIG_IGN`. -/
theorem step_sys_rt_sigaction_set_null_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnoflush : rb.x0.truncate 32 ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide) | assumption) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigActions
              (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs))) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs)) := by
  have _ := hact_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_set_null hact_ne hvalid hold hsz hnoflush)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigaction` (`134`) with non-null `act` (`rb.x1 ≠ 0`), non-null `oldact` (`rb.x2 ≠ 0`),
    and `sigsetsize = 8`: installs `evalRtSigactionUpdate actBs` in `fragSigActions`, writes the
    previous 32-byte `struct k_sigaction` into `oldact`, and returns `0`. -/
theorem step_sys_rt_sigaction_set_old_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64)
    (hnoflush : rb.x0.truncate 32 ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide) | assumption) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs) ∗ ownFrag (fragPtsToUninit rb.x2 32))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigActions
              (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs))) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs) ∗
            ownFrag (fragPtsTo rb.x2 (.own 1) (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  have _ := hact_nowrap
  have _ := hold_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsTo,
          ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_set_old hact_ne hvalid hold_ne hsz hnoflush)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigaction` (`134`) query with `act = 0`, non-null `oldact` (`rb.x2 ≠ 0`), and
    `sigsetsize = 8`, writing some 32-byte `SigAction.toBytes oldSa` without requiring
    `fragSigActions`. -/
theorem step_sys_rt_sigaction_query_old_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x2 32))
      iprop(∃ oldSa : SigAction,
        ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
        ownFrag (fragPtsTo rb.x2 (.own 1) (SigAction.toBytes oldSa))) := by
  have _ := hold_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_query_old hsig_pos hsig_le hact hold_ne hsz)
    (by rintro ret fPost ⟨rfl, oldSa, rfl⟩
        refine Iris.BI.exists_intro_trans oldSa ?_
        simp only [ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigaction` (`134`) query with `act = 0`, non-null `oldact` (`rb.x2 ≠ 0`), and
    `sigsetsize = 8` while owning `fragSigActions acts`: writes the exact recorded
    `SigAction.toBytes (acts signum)` into `oldact`. -/
theorem step_sys_rt_sigaction_query_old_own_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragPtsToUninit rb.x2 32))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragPtsTo rb.x2 (.own 1) (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  have _ := hold_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsToUninit, ownFrag_op]
        exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_query_old_own hsig_pos hsig_le hact hold_ne hsz)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-! ## 4. `SYS_sigaltstack` (`132`) -/

/-- `SYS_sigaltstack` (`132`) query with `uss = 0` and `uoss = 0`. -/
theorem step_sys_sigaltstack_query_null_raw {pc : BitVec 64} {rb : MachineRegs}
    {sas : SigAltStack}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss : rb.x0 = 0#64)
    (huoss : rb.x1 = 0#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigAltStack sas))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigAltStack sas)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq
    (fPre := LinuxMemFrag.fragSigAltStack sas • {}) halign
    (by simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_unit, ownFrag_op, ownFrag_unit]
        exact Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxSyscallStep_frame_left (linuxStep_sigaltstack_query_null huss huoss))
    (fun ret fPost ⟨fInner, hf, hret, hfInner⟩ => by
      subst hret; subst hfInner; subst hf
      simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_unit, ownFrag_op, ownFrag_unit]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp)

/-- `SYS_sigaltstack` (`132`) query with `uss = 0` and non-null `uoss` (`rb.x1 ≠ 0`), writing
    `sas.toBytes rb.sp` into `uoss`. -/
theorem step_sys_sigaltstack_query_uoss_raw {pc : BitVec 64} {rb : MachineRegs}
    {sas : SigAltStack}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss : rb.x0 = 0#64)
    (huoss_ne : rb.x1 ≠ 0#64)
    (huoss_nowrap : rb.x1.toNat + 24 ≤ 2 ^ 64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigAltStack sas) ∗
            ownFrag (fragPtsToUninit rb.x1 24))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigAltStack sas) ∗
            ownFrag (fragPtsTo rb.x1 (.own 1) (sas.toBytes rb.sp))) := by
  have _ := huoss_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsToUninit, ownFrag_op]
        exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_sigaltstack_query_uoss huss huoss_ne)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_sigaltstack` (`132`) with non-null `uss` (`rb.x0 ≠ 0`) and null `uoss` (`rb.x1 = 0`):
    updates `fragSigAltStack` to `evalSigAltStackUpdate ussBs` and returns `0`. -/
theorem step_sys_sigaltstack_set_null_raw {pc : BitVec 64} {rb : MachineRegs}
    {sas : SigAltStack} {dq : Iris.DFrac} {ussBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss_ne : rb.x0 ≠ 0#64)
    (huss_nowrap : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (hvalid : ValidSigAltStackSet sas rb.sp ussBs)
    (huoss : rb.x1 = 0#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigAltStack sas) ∗
            ownFrag (fragPtsTo rb.x0 dq ussBs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigAltStack (evalSigAltStackUpdate ussBs)) ∗
            ownFrag (fragPtsTo rb.x0 dq ussBs)) := by
  have _ := huss_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_sigaltstack_set_null huss_ne hvalid huoss)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_sigaltstack` (`132`) with non-null `uss` (`rb.x0 ≠ 0`) and non-null `uoss` (`rb.x1 ≠ 0`):
    writes the previous `sas.toBytes rb.sp` into `uoss`, updates `fragSigAltStack` to
    `evalSigAltStackUpdate ussBs`, and returns `0`. -/
theorem step_sys_sigaltstack_set_uoss_raw {pc : BitVec 64} {rb : MachineRegs}
    {sas : SigAltStack} {dq : Iris.DFrac} {ussBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss_ne : rb.x0 ≠ 0#64)
    (huss_nowrap : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (hvalid : ValidSigAltStackSet sas rb.sp ussBs)
    (huoss_ne : rb.x1 ≠ 0#64)
    (huoss_nowrap : rb.x1.toNat + 24 ≤ 2 ^ 64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigAltStack sas) ∗
            ownFrag (fragPtsTo rb.x0 dq ussBs) ∗ ownFrag (fragPtsToUninit rb.x1 24))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigAltStack (evalSigAltStackUpdate ussBs)) ∗
            ownFrag (fragPtsTo rb.x0 dq ussBs) ∗
            ownFrag (fragPtsTo rb.x1 (.own 1) (sas.toBytes rb.sp))) := by
  have _ := huss_nowrap
  have _ := huoss_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsTo,
          ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_sigaltstack_set_uoss huss_ne hvalid huoss_ne)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-! ## 5. Signal Mask, Pending Signals, & Blocked `tkill`/`tgkill` -/

/-- `SYS_rt_sigaction` (`134`) with non-null `act`, null `oldact`, and `sigsetsize = 8` while
    owning `fragSigPending pend` (handles `SIG_IGN` pending-`SIGABRT` flushing). -/
theorem step_sys_rt_sigaction_set_null_pending_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {pend : BitVec 64} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigPending pend) ∗ ownFrag (fragPtsTo rb.x1 dq actBs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigActions
              (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs))) ∗
            ownFrag (fragSigPending (evalRtSigactionPending (rb.x0.truncate 32) pend actBs)) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs)) := by
  have _ := hact_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_set_null_pending hact_ne hvalid hold hsz)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigaction` (`134`) with non-null `act`, non-null `oldact`, and `sigsetsize = 8` while
    owning `fragSigPending pend`. -/
theorem step_sys_rt_sigaction_set_old_pending_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {pend : BitVec 64} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigPending pend) ∗ ownFrag (fragPtsTo rb.x1 dq actBs) ∗
            ownFrag (fragPtsToUninit rb.x2 32))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigActions
              (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs))) ∗
            ownFrag (fragSigPending (evalRtSigactionPending (rb.x0.truncate 32) pend actBs)) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs) ∗
            ownFrag (fragPtsTo rb.x2 (.own 1) (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  have _ := hact_nowrap
  have _ := hold_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_set_old_pending hact_ne hvalid hold_ne hsz)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigprocmask` (`135`) query (`set = 0`, `oldset ≠ 0`, `sigsetsize = 8`) writing some
    8-byte `leBytes64 mask` into `oldset` without requiring `sigMaskOwn` or `sigPendingOwn`. -/
theorem step_sys_rt_sigprocmask_query_old_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x2 8))
      iprop(∃ mask : BitVec 64,
        ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
        ownFrag (fragPtsTo rb.x2 (.own 1) (leBytes64 mask))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigprocmask_query_old hset hold_ne hsz)
    (fun ret fPost ⟨hret, mask, hf⟩ => by
      subst hret; subst hf
      refine Iris.BI.exists_intro_trans mask ?_
      simp only [ofLinux_fragPtsTo, ownFrag_op]
      exact .rfl)

/-- `SYS_rt_sigprocmask` (`135`) query (`set = 0`, `oldset ≠ 0`, `sigsetsize = 8`) while owning
    `fragSigMask mask`. -/
theorem step_sys_rt_sigprocmask_query_old_own_raw {pc : BitVec 64} {rb : MachineRegs}
    {mask : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigMask mask) ∗ ownFrag (fragPtsToUninit rb.x2 8))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigMask mask) ∗
            ownFrag (fragPtsTo rb.x2 (.own 1) (leBytes64 mask))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragPtsToUninit, ownFrag_op]
        exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigprocmask_query_old_own hset hold_ne hsz)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigprocmask` (`135`) update (`set ≠ 0`, `oldset = 0`, `sigsetsize = 8`) when no
    pending signal becomes deliverable (`(pend &&& ~~~newMask) = 0#64`). -/
theorem step_sys_rt_sigprocmask_set_mask_raw {pc : BitVec 64} {rb : MachineRegs}
    {mask pend : BitVec 64} {dq : Iris.DFrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnodeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = 0#64 := by
      first | simp | decide | assumption) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigMask mask) ∗
            ownFrag (fragSigPending pend) ∗ ownFrag (fragPtsTo rb.x1 dq setBs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigMask (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs)) ∗
            ownFrag (fragSigPending pend) ∗
            ownFrag (fragPtsTo rb.x1 dq setBs)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigprocmask_set_mask hhow hset_ne hset_len hold hsz hnodeliv)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigprocmask` (`135`) update (`set ≠ 0`, `oldset ≠ 0`, `sigsetsize = 8`) when no
    pending signal becomes deliverable (`(pend &&& ~~~newMask) = 0#64`), writing `leBytes64 mask`
    to `rb.x2` and updating `sigMaskOwn`. -/
theorem step_sys_rt_sigprocmask_set_mask_old_raw {pc : BitVec 64} {rb : MachineRegs}
    {mask pend : BitVec 64} {dq : Iris.DFrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64)
    (hnodeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = 0#64 := by
      first | simp | decide | assumption) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigMask mask) ∗
            ownFrag (fragSigPending pend) ∗ ownFrag (fragPtsTo rb.x1 dq setBs) ∗
            ownFrag (fragPtsToUninit rb.x2 8))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigMask (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs)) ∗
            ownFrag (fragSigPending pend) ∗
            ownFrag (fragPtsTo rb.x1 dq setBs) ∗
            ownFrag (fragPtsTo rb.x2 (.own 1) (leBytes64 mask))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigprocmask_set_mask_old hhow hset_ne hset_len hold_ne hsz hnodeliv)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigprocmask` (`135`) `SIG_UNBLOCK` (`how = 1`) with `set ≠ 0`, `oldset = 0` on a set
    that does not clear `SIGABRT_BIT` (`(word64OfBytesLE setBs 0 &&& SIGABRT_BIT) = 0#64`):
    updates `sigMaskOwn` without requiring `sigPendingOwn` (via `SigStateInv`). -/
theorem step_sys_rt_sigprocmask_unblock_nonabrt_raw {pc : BitVec 64} {rb : MachineRegs}
    {mask : BitVec 64} {dq : Iris.DFrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : rb.x0.truncate 32 = 1#32)
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnoabrt : (word64OfBytesLE setBs 0 &&& SIGABRT_BIT) = 0#64 := by decide) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigMask mask) ∗ ownFrag (fragPtsTo rb.x1 dq setBs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigMask ((mask &&& ~~~word64OfBytesLE setBs 0) &&& ~~~SIG_UNBLOCKABLE_MASK)) ∗
            ownFrag (fragPtsTo rb.x1 dq setBs)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigprocmask_unblock_nonabrt hhow hset_ne hset_len hold hsz hnoabrt)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_tkill` (`130`) targeting `tid = 1` with `sig = SIGABRT` (`6`) when `SIGABRT` has `SIG_DFL`
    disposition and is blocked (`(mask &&& SIGABRT_BIT) ≠ 0#64`): queues `SIGABRT_BIT` in
    `sigPendingOwn`, returns `0#64` in `x0`, and advances PC by 4. -/
theorem step_sys_tkill_sigabrt_blocked_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TKILL)
    (htid : rb.x0.truncate 32 = 1#32)
    (hsig : rb.x1.truncate 32 = LINUX_SIGABRT)
    (_hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hblk : (mask &&& SIGABRT_BIT) ≠ 0#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigMask mask) ∗ ownFrag (fragSigPending pend))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigMask mask) ∗ ownFrag (fragSigPending (pend ||| SIGABRT_BIT))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq
    (fPre := LinuxMemFrag.fragSigActions acts •
      (LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragSigPending pend)) halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigMask,
          ofLinux_fragSigPending, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxSyscallStep_frame_left (linuxStep_tkill_sigabrt_blocked htid hsig hblk))
    (fun ret fPost ⟨fInner, hf, hret, hfInner⟩ => by
      subst hret; subst hfInner; subst hf
      simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigMask,
        ofLinux_fragSigPending, ownFrag_op]
      exact .rfl)

/-- `SYS_tgkill` (`131`) targeting `tgid = 1`, `tid = 1` with `sig = SIGABRT` (`6`) when `SIGABRT`
    has `SIG_DFL` disposition and is blocked (`(mask &&& SIGABRT_BIT) ≠ 0#64`). -/
theorem step_sys_tgkill_sigabrt_blocked_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TGKILL)
    (htgid : rb.x0.truncate 32 = 1#32)
    (htid : rb.x1.truncate 32 = 1#32)
    (hsig : rb.x2.truncate 32 = LINUX_SIGABRT)
    (_hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hblk : (mask &&& SIGABRT_BIT) ≠ 0#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigMask mask) ∗ ownFrag (fragSigPending pend))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigMask mask) ∗ ownFrag (fragSigPending (pend ||| SIGABRT_BIT))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq
    (fPre := LinuxMemFrag.fragSigActions acts •
      (LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragSigPending pend)) halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigMask,
          ofLinux_fragSigPending, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxSyscallStep_frame_left (linuxStep_tgkill_sigabrt_blocked htgid htid hsig hblk))
    (fun ret fPost ⟨fInner, hf, hret, hfInner⟩ => by
      subst hret; subst hfInner; subst hf
      simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigMask,
        ofLinux_fragSigPending, ownFrag_op]
      exact .rfl)

end AtomSep
