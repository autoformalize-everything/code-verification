/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.World
public import ProofLib.Core.ModelEffectsCore
import ProofLib.Core.Model

/-!
# Effect-Trace Operational Model, Step Rules, & Adequacy (`ProofLib.Core.ModelEffects`)

- **Layer / Role**: Internal engine model (`ProofLib:Proof`, imported privately by
  `ProofLib.Logic.Core`).
- **Purpose**: Specializes the ISA-neutral effect-traced operational model
  (`ProofLib.Core.ModelEffectsCore`) to AArch64 (`arm64EffArch`) and proves the AArch64-specific
  traced instruction and `SVC #0` syscall step rules:
  1. Backward-compatible specializations of `SafeRunEff`, `ExecAtEffRaw`, `EffFragStep`,
     `RawSlotSpec`, `CtSlotSpec`, `SyscSlotSpec`, `MemSlotSpec`, `DitSlotSpec`, `EffExitObsRaw`,
     `initEffFrag`, and budgeted traced adequacy delegating to `ProofLib.Core.ModelEffectsCore`.
  2. Traced primitive AArch64 step rules (`step_msr_dit_imm_eff_frag`, `step_pure_instr_eff_frag`,
     `step_mrs_tpidr_eff_frag`, `step_mem_read_eff_frag`, `step_mem_write_uninit_eff_frag`,
     `step_mem_write_eff_frag`, `step_sys_write_stdout*_eff_frag`, `step_sys_read_stdin*_eff_frag`,
     `step_sys_tid_eff_frag`, `step_sys_exit_eff_obs`) and `loadState_dit`.
-/

set_option autoImplicit false

@[expose] public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

/-! ## 1. AArch64 Traced Architecture Bundle & `SafeRunEff` -/

/-- AArch64 instantiation of `LinuxEffArch` connecting `Arm64.Step Program.pureMem` and
    `Arm64.stepEffects Program.pureMem` to `arm64LinuxCpuView`. -/
def arm64EffArch : LinuxEffArch State MachineRegs RegWidth where
  view := arm64LinuxCpuView
  statePc := fun s => s.pc
  stateDit := fun s => s.dit
  stepRel := Step Program.pureMem
  stepEffects := Arm64.stepEffects Program.pureMem

/-- Inductive total-correctness witness over `Step Program.pureMem` accumulating the exact
    `stepEffects Program.pureMem s s'` trace prefix `eff`. -/
abbrev SafeRunEff (onExit : ProcessOutcome → List Effect → Prop) :
    List Effect → State → Prop :=
  SafeRunEffCore (fun s : State => s.status) (fun s : State => s.os)
    (Step Program.pureMem) (Arm64.stepEffects Program.pureMem) onExit

namespace SafeRunEff

abbrev exited {onExit : ProcessOutcome → List Effect → Prop}
    {eff : List Effect} {s : State} {code : BitVec 64}
    (hst : s.status = .Exited code) (hout : onExit (ProcessOutcome.ofState code s) eff) :
    SafeRunEff onExit eff s :=
  SafeRunEffCore.exited hst hout

abbrev signaled {onExit : ProcessOutcome → List Effect → Prop}
    {eff : List Effect} {s : State} {sig : BitVec 7}
    (hst : s.status = .Signaled sig) (hout : onExit (ProcessOutcome.ofSignal sig s) eff) :
    SafeRunEff onExit eff s :=
  SafeRunEffCore.signaled hst hout

abbrev step {onExit : ProcessOutcome → List Effect → Prop} {eff : List Effect} {s : State}
    (hrun : s.status = .Running)
    (hprog : ∃ s', Step Program.pureMem s s')
    (hnext : ∀ s', Step Program.pureMem s s' →
      SafeRunEff onExit (eff ++ stepEffects Program.pureMem s s') s') :
    SafeRunEff onExit eff s :=
  SafeRunEffCore.step hrun hprog hnext

theorem mono {onExit1 onExit2 : ProcessOutcome → List Effect → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) {eff : List Effect} {s : State}
    (h : SafeRunEff onExit1 eff s) : SafeRunEff onExit2 eff s :=
  SafeRunEffCore.mono himp h

theorem to_exits {onExit : ProcessOutcome → List Effect → Prop} {eff : List Effect} {s0 : State}
    (h : SafeRunEff onExit eff s0) :
    ∃ out tr, ProcessExitsWithTrace Program.pureMem s0 out tr ∧ onExit out (eff ++ tr) :=
  SafeRunEffCore.to_exits arm64MachineOpLaws h

theorem stepsTrace_inv {onExit : ProcessOutcome → List Effect → Prop}
    {eff tr : List Effect} {s0 s' : State}
    (h : SafeRunEff onExit eff s0) (hsteps : StepsTrace Program.pureMem s0 s' tr) :
    SafeRunEff onExit (eff ++ tr) s' :=
  SafeRunEffCore.stepsTrace_inv arm64MachineOpLaws h hsteps

theorem to_processPartialRunsTo {onExit : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} {s0 : State}
    (h : SafeRunEff (fun out tr => onExit out ∧ tracePost out tr) [] s0) :
    ProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => False) tracePost :=
  SafeRunEffCore.to_processPartialRunsTo arm64MachineOpLaws h

theorem to_processRunsTo {onExit : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} {s0 : State}
    (h : SafeRunEff (fun out tr => onExit out ∧ tracePost out tr) [] s0) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => False) tracePost :=
  SafeRunEffCore.to_processRunsTo arm64MachineOpLaws h

end SafeRunEff

/-! ## 2. Traced Execution Anchor `ExecAtEffRaw`, `EffFragStep`, & Generic Step Rule -/

/-- Continuation-passing traced execution anchor at `pc` in `UPred WorldUR`. -/
abbrev ExecAtEffRaw (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) :
    Iris.UPred WorldUR :=
  ExecAtEffRawCore arm64EffArch onExit pc

theorem bupd_execAtEffRaw {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64} :
    (|==> ExecAtEffRaw onExit pc) ⊢ ExecAtEffRaw onExit pc :=
  bupd_execAtEffRawCore arm64EffArch

theorem execAtEffRaw_mono {onExit1 onExit2 : ProcessOutcome → List Effect → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) (pc : BitVec 64) :
    ExecAtEffRaw onExit1 pc ⊢ ExecAtEffRaw onExit2 pc :=
  execAtEffRawCore_mono arm64EffArch himp pc

/-- Materialize `ownFrag (fragPtsToUninit addr len)` into `ownFrag (fragPtsTo addr (.own 1) bs)`
    on demand under traced execution (`ExecAtEffRaw`). -/
theorem execAtEffRaw_materialize_uninit {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {P : Iris.UPred WorldUR} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownFrag (fragPtsTo addr (.own 1) bs) ∗ P) ⊢ ExecAtEffRaw onExit pc) :
    iprop(ownFrag (fragPtsToUninit addr len) ∗ P) ⊢ ExecAtEffRaw onExit pc :=
  execAtEffRawCore_materialize_uninit arm64EffArch addr len h

/-! ### Composable Channel Specifications (`EffFragStep` & `EffExitObsRaw`) -/

abbrev EffFragStep (Pdelta : List Effect → Prop) (Pdit : Bool → Prop)
    (ditNext : Bool → Bool) (fPre fPost : EffFrag) : Prop :=
  EffFragStepCore Pdelta Pdit ditNext fPre fPost

abbrev RawSlotSpec (Pdelta : List Effect → Prop) :
    TrackSlot (List Effect) → TrackSlot (List Effect) → Prop :=
  RawSlotSpecCore Pdelta

abbrev CtSlotSpec (Pdelta : List Effect → Prop) :
    TrackSlot (List Effect) → TrackSlot (List Effect) → Prop :=
  CtSlotSpecCore Pdelta

abbrev SyscSlotSpec (Pdelta : List Effect → Prop) :
    TrackSlot (List SyscallEvent) → TrackSlot (List SyscallEvent) → Prop :=
  SyscSlotSpecCore Pdelta

abbrev MemSlotSpec (Pdelta : List Effect → Prop) :
    MemCredit → NatAdd → MemCredit → NatAdd → Prop :=
  MemSlotSpecCore Pdelta

abbrev DitSlotSpec :
    (Bool → Prop) → (Bool → Bool) →
    Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)) →
    Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)) → Prop :=
  DitSlotSpecCore

theorem EffFragStep.of_channels {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {ditNext : Bool → Bool}
    {r1 r2 : TrackSlot (List Effect)} {c1 c2 : TrackSlot (List Effect)}
    {s1 s2 : TrackSlot (List SyscallEvent)}
    {mc1 mc2 : MemCredit} {ms1 ms2 : NatAdd}
    {d1 d2 : Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool))}
    (hr : RawSlotSpec Pdelta r1 r2)
    (hc : CtSlotSpec Pdelta c1 c2)
    (hs : SyscSlotSpec Pdelta s1 s2)
    (hm : MemSlotSpec Pdelta mc1 ms1 mc2 ms2)
    (hd : DitSlotSpec Pdit ditNext d1 d2) :
    EffFragStep Pdelta Pdit ditNext
      { eff := r1, ct := c1, sysc := s1, dit := d1, memCred := mc1, memSpent := ms1 }
      { eff := r2, ct := c2, sysc := s2, dit := d2, memCred := mc2, memSpent := ms2 } :=
  EffFragStepCore.of_channels hr hc hs hm hd

abbrev EffExitObsRaw (fObs : EffFrag) (Pobs : List Effect → Prop) : Prop :=
  EffExitObsRawCore fObs Pobs

namespace EffExitObsRaw

theorem emp : EffExitObsRaw ({} : EffFrag) (fun _ => True) :=
  EffExitObsRawCore.emp

theorem raw (eff : List Effect) :
    EffExitObsRaw { eff := .own eff } (fun e => e = eff) :=
  EffExitObsRawCore.raw eff

theorem ct (ct : List Effect) :
    EffExitObsRaw { ct := .own ct } (fun e => ctTrace? e = some ct) :=
  EffExitObsRawCore.ct ct

theorem sysc (st : List SyscallEvent) :
    EffExitObsRaw { sysc := .own st } (fun e => syscallTrace e = st) :=
  EffExitObsRawCore.sysc st

theorem memBound (B : Nat) :
    EffExitObsRaw { memCap := some (Iris.toAgree ⟨some B⟩) }
      (fun e => memAccessBytes e ≤ B) :=
  EffExitObsRawCore.memBound B

theorem memBoundCredits (B r : Nat) :
    EffExitObsRaw { memCap := some (Iris.toAgree ⟨some B⟩), memCred := .finite r }
      (fun e => memAccessBytes e + r ≤ B) :=
  EffExitObsRawCore.memBoundCredits B r

theorem memSpent (k : Nat) :
    EffExitObsRaw { memSpent := ⟨k⟩ } (fun e => k ≤ memAccessBytes e) :=
  EffExitObsRawCore.memSpent k

theorem sep {f1 f2 : EffFrag} {P1 P2 : List Effect → Prop}
    (h1 : EffExitObsRaw f1 P1) (h2 : EffExitObsRaw f2 P2) :
    EffExitObsRaw (f1 • f2) (fun e => P1 e ∧ P2 e) :=
  EffExitObsRawCore.sep h1 h2

end EffExitObsRaw

private theorem cont_fixed_pc_eff {onExit : ProcessOutcome → List Effect → Prop}
    {nextPc : BitVec 64} {R Q : Iris.UPred WorldUR} :
    iprop((R ∗ Q) -∗ ExecAtEffRaw onExit nextPc) ⊢
      iprop(∀ pc' : BitVec 64, (R ∗ (⌜pc' = nextPc⌝ ∗ Q)) -∗ ExecAtEffRaw onExit pc') :=
  cont_fixed_pc_eff_core arm64EffArch

/-- Unified relational single-step traced transition rule over any
    `EffFragStep Pdelta Pdit ditNext fPre fPost`. -/
theorem step_exec_eff_frag_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [hQ : ∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit ditNext fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      Program.pureMem.fetchMem s.mem s.pc = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧
                   Pdelta (.pc pc :: instEffects s s' inst)⌝ ∗
                  StateInterp s' ∗ Q nextPc)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  @step_exec_eff_frag_raw_core _ _ _ arm64EffArch onExit pc Pdelta Pdit ditNext fPre fPost
    (ownFrag (fragCodeAt pc (leBytes32 word))) P Q
    (instNoOomUPredCore_ownFrag_arm64 _) hP hQ
    step_pureMem_exists_of_running heff fun s hrun hpc hdit s' hmstep => by
    change s.pc = pc at hpc
    have hfetch_pre :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        iprop(⌜Program.pureMem.fetchMem s.mem s.pc = some inst⌝ ∗
          (StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
      refine assert_pure_l ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono (stateInterp_ownFrag_rel s (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
      refine pure_sep_elim_l fun hrel_code => ?_
      apply Iris.BI.pure_intro
      rw [hpc]
      exact fetchMem_of_fragCodeAt_word (bf := Iris.UORA.unit) halign hdec (by
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact hrel_code)
    refine hfetch_pre.trans (pure_sep_elim_l fun hfetch => ?_)
    have hdelta_eq : Arm64.stepEffects Program.pureMem s s' = .pc pc :: instEffects s s' inst := by
      unfold Arm64.stepEffects
      rw [hfetch, hpc]
    change iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
      |==> ∃ nextPc : BitVec 64,
        iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧
               Pdelta (Arm64.stepEffects Program.pureMem s s')⌝ ∗
              StateInterp s' ∗ Q nextPc)
    rw [hdelta_eq]
    exact hstep s hrun hpc hdit hfetch s' hmstep

/-- OOM-aware AArch64 single-step traced transition rule over `EffFragStep`: does not require
    `NoOomUPredCore` on `P` or `Q`, and allows `s'.status = .OutOfMemory` when `allowOom = true`. -/
theorem step_exec_eff_frag_oom_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit ditNext fPre fPost)
    (hstep : ∀ (allowOom : Bool) (s : State),
      s.status = .Running → s.pc = pc → Pdit s.dit →
      Program.pureMem.fetchMem s.mem s.pc = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> (⌜allowOom = true ∧ s'.status = .OutOfMemory⌝ ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧
                     Pdelta (.pc pc :: instEffects s s' inst)⌝ ∗
                    StateInterpOom allowOom s' ∗ Q nextPc))) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  @step_exec_eff_frag_oom_raw_core _ _ _ arm64EffArch onExit pc Pdelta Pdit ditNext fPre fPost
    (ownFrag (fragCodeAt pc (leBytes32 word))) P Q
    step_pureMem_exists_of_running heff fun allowOom s hrun hpc hdit s' hmstep => by
    change s.pc = pc at hpc
    have hfetch_pre :
        iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        iprop(⌜Program.pureMem.fetchMem s.mem s.pc = some inst⌝ ∗
          (StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
      refine assert_pure_l ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono (stateInterpOom_ownFrag_rel_va_sig (allowOom := allowOom) s
        (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
      refine pure_sep_elim_l fun ⟨_, _, hrel_code⟩ => ?_
      apply Iris.BI.pure_intro
      rw [hpc]
      exact fetchMem_of_fragCodeAt_word (bf := Iris.UORA.unit) halign hdec (by
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_code)
    refine hfetch_pre.trans (pure_sep_elim_l fun hfetch => ?_)
    have hdelta_eq : Arm64.stepEffects Program.pureMem s s' = .pc pc :: instEffects s s' inst := by
      unfold Arm64.stepEffects
      rw [hfetch, hpc]
    change iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
      |==> (⌜allowOom = true ∧ s'.status = .OutOfMemory⌝ ∨
        ∃ nextPc : BitVec 64,
          iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧
                 Pdelta (Arm64.stepEffects Program.pureMem s s')⌝ ∗
                StateInterpOom allowOom s' ∗ Q nextPc))
    rw [hdelta_eq]
    exact hstep allowOom s hrun hpc hdit hfetch s' hmstep

/-- Deterministic non-`SVC #0` traced step rule over any `EffFragStep`. -/
theorem step_exec_eff_frag_det_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit ditNext fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ∃ nextPc : BitVec 64,
          iprop(⌜(execInstPure inst s).status = .Running ∧
                 (execInstPure inst s).pc = nextPc ∧
                 (execInstPure inst s).dit = ditNext s.dit ∧
                 Pdelta (.pc pc :: instEffects s (execInstPure inst s) inst)⌝ ∗
                StateInterp (execInstPure inst s) ∗ Q nextPc))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_exec_eff_frag_raw halign hdec heff fun s hrun hpc hdit hfetch s' hmstep => by
    rw [step_pureMem_non_svc_eq hfetch h_not_svc hmstep]
    exact hstep s hrun hpc hdit

/-- Two-branch deterministic non-`SVC #0` traced step rule splitting on `cond s` so each branch
    may use its own `EffFragStep` (e.g. `STXR` commit vs spurious failure). -/
private theorem step_exec_eff_frag_if_det_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} (cond : State → Bool)
    {PdeltaF PdeltaT : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPreF fPostF fPreT fPostT : EffFrag}
    {Rpre P QF QT : Iris.UPred WorldUR}
    [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [hQF : NoOomUPredCore arm64LinuxCpuView RegWidth QF]
    [hQT : NoOomUPredCore arm64LinuxCpuView RegWidth QT]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hpreF : Rpre ⊢ ownEffFrag fPreF)
    (heffF : EffFragStep PdeltaF Pdit ditNext fPreF fPostF)
    (hpreT : Rpre ⊢ ownEffFrag fPreT)
    (heffT : EffFragStep PdeltaT Pdit ditNext fPreT fPostT)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> iprop(⌜(execInstPure inst s).status = .Running ∧
                    (execInstPure inst s).pc = nextPc ∧
                    (execInstPure inst s).dit = ditNext s.dit ∧
                    (if cond s then PdeltaT (.pc pc :: instEffects s (execInstPure inst s) inst)
                     else PdeltaF (.pc pc :: instEffects s (execInstPure inst s) inst))⌝ ∗
                   StateInterp (execInstPure inst s) ∗ (if cond s then QT else QF)))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ Rpre ∗ P ∗
      (((ownEffFrag fPostF ∗ QF) ∨ (ownEffFrag fPostT ∗ QT)) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  @step_exec_eff_frag_if_core _ _ _ arm64EffArch onExit pc nextPc cond
    PdeltaF PdeltaT Pdit ditNext fPreF fPostF fPreT fPostT
    (ownFrag (fragCodeAt pc (leBytes32 word))) Rpre P QF QT
    (instNoOomUPredCore_ownFrag_arm64 _) hP hQF hQT
    step_pureMem_exists_of_running
    hpreF heffF hpreT heffT fun s hrun hpc hdit s' hmstep => by
      change s.pc = pc at hpc
      have hfetch_pre :
          iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          iprop(⌜Program.pureMem.fetchMem s.mem s.pc = some inst⌝ ∗
            (StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
        refine assert_pure_l ?_
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono (stateInterp_ownFrag_rel s (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
        refine pure_sep_elim_l fun hrel_code => ?_
        apply Iris.BI.pure_intro
        rw [hpc]
        exact fetchMem_of_fragCodeAt_word (bf := Iris.UORA.unit) halign hdec (by
          rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
          exact hrel_code)
      refine hfetch_pre.trans (pure_sep_elim_l fun hfetch => ?_)
      have hs' := step_pureMem_non_svc_eq hfetch h_not_svc hmstep
      have hdelta_eq : Arm64.stepEffects Program.pureMem s s' = .pc pc :: instEffects s s' inst := by
        unfold Arm64.stepEffects; rw [hfetch, hpc]
      change iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧
                    (if cond s then PdeltaT (Arm64.stepEffects Program.pureMem s s')
                     else PdeltaF (Arm64.stepEffects Program.pureMem s s'))⌝ ∗
                   StateInterp s' ∗ (if cond s then QT else QF))
      rw [hdelta_eq, hs']
      exact hstep s hrun hpc hdit

/-- Machine-code word encoding `SVC #0` (`0xd4000001`). -/
abbrev svc0WordEff : BitVec 32 := 0xd4000001#32

/-- Relational traced `SVC #0` step rule over any `EffFragStep`. -/
theorem step_exec_svc_eff_frag_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = s.dit ∧
                   Pdelta (.pc pc :: instEffects s s' (.system false 0#16))⌝ ∗
                  StateInterp s' ∗ Q nextPc)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_exec_eff_frag_raw halign decode_svc0Word heff fun s hrun hpc hdit hfetch s' hmstep => by
    obtain ⟨sRaw, sve', hsRaw, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hmstep
    refine (hstep s hrun hpc hdit sRaw hsRaw).trans ?_
    refine (Iris.BIUpdate.mono (Iris.BI.exists_elim fun nextPc => ?_)).trans Iris.BIUpdate.trans
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (stateInterp_setSve _ sve') .rfl)).trans ?_
    refine (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right).trans ?_
    refine (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))).trans ?_
    exact Iris.BIUpdate.mono (Iris.BI.exists_intro_trans nextPc .rfl)

/-- Deterministic traced `SVC #0` step rule over any `EffFragStep`. -/
theorem step_exec_det_svc_eff_frag_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ P) ⊢
        ∃ s' : State,
          iprop(⌜∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s'⌝ ∗
            |==> ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = s.dit ∧
                     Pdelta (.pc pc :: instEffects s s' (.system false 0#16))⌝ ∗
                    StateInterp s' ∗ Q nextPc))) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_exec_svc_eff_frag_raw halign heff fun s hrun hpc hdit sRaw hsRaw => by
    refine (hstep s hrun hpc hdit).trans ?_
    refine Iris.BI.exists_elim fun s' => ?_
    refine pure_sep_elim_l fun hdet => ?_
    rw [hdet sRaw hsRaw]

/-! ## 3. Traced Primitive Step Rules -/

private theorem stateInterp_setDit_advancePC (s : State) (d : Bool) :
    StateInterp s ⊢ |==> StateInterp ((s.setDit d).advancePC) := by
  have h0 : StateInterp s ⊢ iprop(StateInterp s ∗ ownFrag ({} : MachineFrag)) := by
    rw [ownFrag_unit]; exact Iris.BI.sep_emp.mpr
  have h1 : iprop(StateInterp s ∗ ownFrag ({} : MachineFrag)) ⊢
      iprop(|==> (StateInterp ((s.setDit d).advancePC) ∗ ownFrag ({} : MachineFrag))) :=
    stateInterp_ownFrag_bupd_update (fun _ hrel => hrel) (fun h => h) (fun h => h)
  exact h0.trans (h1.trans (Iris.BIUpdate.mono Iris.BI.sep_elim_left))

/-- Traced `MSR DIT, #<imm4>` (`Instr.msrDitImm imm4`) step over any `EffFragStep` updating `PSTATE.DIT`
    to `imm4.getLsbD 0` and emitting `[.pc pc]`. -/
theorem step_msr_dit_imm_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {imm4 : BitVec 4}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.msrDitImm imm4))
    (heff : EffFragStep Pdelta Pdit (fun _ => imm4.getLsbD 0) fPre fPost)
    (hpd : Pdelta [.pc pc]) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownEffFrag fPost -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .msrDitImm imm4) (P := iprop(emp))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ emp))
    halign hdec heff ?_
  · have hcont :
        iprop(ownEffFrag fPost -∗ ExecAtEffRaw onExit (pc + 4#64)) ⊢
        iprop(∀ pc' : BitVec 64, (ownEffFrag fPost ∗ (⌜pc' = pc + 4#64⌝ ∗ emp)) -∗
          ExecAtEffRaw onExit pc') := by
      have h0 : iprop(ownEffFrag fPost -∗ ExecAtEffRaw onExit (pc + 4#64)) ⊢
          iprop((ownEffFrag fPost ∗ emp) -∗ ExecAtEffRaw onExit (pc + 4#64)) := by
        apply Iris.BI.wand_intro
        exact (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp).trans (Iris.BI.wand_elim .rfl)
      exact h0.trans cont_fixed_pc_eff
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)).trans h
    exact Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono .rfl hcont)
  · intro s hrun hpc _
    have hdrop : iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ emp) ⊢
        StateInterp s := Iris.BI.sep_elim_left
    refine hdrop.trans ((stateInterp_setDit_advancePC s (imm4.getLsbD 0)).trans ?_)
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    have hie : instEffects s (execInstPure (.msrDitImm imm4) s) (.msrDitImm imm4) = [] := by
      rw [instEffects]
      have hb : instEffectsBase s (execInstPure (.msrDitImm imm4) s) (.msrDitImm imm4) = [] := rfl
      have hnd : nonDitDataVals s (execInstPure (.msrDitImm imm4) s) (.msrDitImm imm4) [] = [] := rfl
      rw [hb]
      cases s.dit <;> simp [hnd]
    refine pure_sep_intro_l ⟨hrun, by simp [execInstPure, CpuState.advancePC, CpuState.setDit, hpc],
      rfl, by rw [hie]; exact hpd⟩ ?_
    exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Traced pure/branching register-only instruction step over any `EffFragStep`. -/
theorem step_pure_instr_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      ownFrag (fragRegs rb) ∗
      ((ownEffFrag fPost ∗ ownFrag (fragRegs rb')) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb')))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    have hrel_pre :
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) ⊢
        iprop(⌜MachineRegs.ofState s = rb⌝ ∗ (StateInterp s ∗ ownFrag (fragRegs rb))) := by
      refine assert_pure_l ?_
      refine (stateInterp_ownFrag_rel s (fragRegs rb)).trans ?_
      exact Iris.BI.pure_mono fun hr => hr.1
    refine hrel_pre.trans (pure_sep_elim_l fun hrb => ?_)
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit'⟩ := heval s hrun hpc hrb hdit
    refine (stateInterp_ownFrag_bupd_update (fun bf hrel =>
      machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa'
        hsas' hexcl' hrel hsm' hsp')
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Value observed in destination register `rt` immediately after writing `v` via `MRS`. -/
def mrsWriteResult (rt : Reg) (v : BitVec 64) : BitVec 64 :=
  match rt with
  | .xzr => 0#64
  | .gpr idx => if idx == 31#5 then 0#64 else v
  | .sp => v

/-- Traced `MRS Xt, TPIDR_EL0` (`Instr.sysReg true 0x5e82#15 rt`) step over
    `ownFrag (fragTpidr dqTp tp)` and any `EffFragStep`. -/
theorem step_mrs_tpidr_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rt : Reg} {rb : MachineRegs}
    {dqTp : Iris.DFrac} {tp : BitVec 64}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt))
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : ∀ d, Pdit d →
      Pdelta [.pc pc, .nonDit [tp]]) :
    let rb' := rb.writeReg64 rt tp
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dqTp tp)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragTpidr dqTp tp))) -∗
        ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro rb'
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .sysReg true 0x5e82#15 rt)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dqTp tp)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragTpidr dqTp tp))))
    halign hdec heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dqTp tp))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragTpidr dqTp tp)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have htp : s.tpidrEl0 = tp := by
      have ht := hrel0.2.1
      have heq : (⟨tp⟩ : DiscreteVal (BitVec 64)) = ⟨s.tpidrEl0⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) ht.2)
      exact (congrArg DiscreteVal.val heq).symm
    have hs'_eq : execInstPure (.sysReg true 0x5e82#15 rt) s = (s.writeReg64 rt tp).advancePC := by
      simp [execInstPure, htp]
    have hst' : (execInstPure (.sysReg true 0x5e82#15 rt) s).status = .Running := by
      rw [hs'_eq]; exact hrun
    have hpc' : (execInstPure (.sysReg true 0x5e82#15 rt) s).pc = pc + 4#64 := by
      simp [hs'_eq, CpuState.advancePC, CpuState.writeReg64, hpc]
    have hrb' : MachineRegs.ofState (execInstPure (.sysReg true 0x5e82#15 rt) s) = rb' := by
      simp only [hs'_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb, rb']
    have hdit' : (execInstPure (.sysReg true 0x5e82#15 rt) s).dit = s.dit := by
      rw [hs'_eq]; rfl
    have hie' : Pdelta (.pc pc :: instEffects s (execInstPure (.sysReg true 0x5e82#15 rt) s)
        (.sysReg true 0x5e82#15 rt)) := by
      have hie_eq :
          instEffects s (execInstPure (.sysReg true 0x5e82#15 rt) s) (.sysReg true 0x5e82#15 rt) =
            [.nonDit [tp]] := by
        simp [instEffects, instEffectsBase, isDitCovered, nonDitDataVals, sysRegReadVal?, htp]
      rw [hie_eq]
      exact hpd s.dit hdit
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragTpidr dqTp tp)
      (b' := fragRegs rb' • fragTpidr dqTp tp) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
          ⟨by rw [hs'_eq]; rfl, by rw [hs'_eq]; rfl⟩ (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
          (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
          hrel (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

private theorem syscallTrace_filterMap_no_syscall {α : Type} (xs : List α)
    (f : α → Option Effect)
    (h : ∀ x e, f x = some e → ∀ ev, e ≠ .syscall ev) :
    syscallTrace (xs.filterMap f) = [] := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filterMap_cons]
    cases hf : f a with
    | none => exact ih
    | some e =>
      have hne := h a e hf
      cases e with
      | syscall ev => exact absurd rfl (hne ev)
      | pc _ | branch _ | memRead _ _ | memWrite _ _ | nonDit _ | divOp _ _ _ _ | varTime | svcObs _ _ =>
        exact ih

/-- Every non-`SVC #0` instruction emits zero `SyscallEvent`s (`syscallTrace (instEffects ...) = []`),
    regardless of `PSTATE.DIT`. -/
theorem syscallTrace_instEffects_non_svc (s s' : State) (inst : Instr)
    (h_not_svc : inst ≠ .system false 0#16) :
    syscallTrace (instEffects s s' inst) = [] := by
  have hbase : syscallTrace (instEffectsBase s s' inst) = [] := by
    cases inst <;>
      first
      | rfl
      | (rename_i _ op _ _ _; cases op <;> rfl)
      | (rename_i isHalt imm
         have hcond : (!isHalt && imm == 0#16) = false := by
           cases isHalt with
           | true => rfl
           | false =>
             by_cases himm : imm = 0#16
             · exact absurd (by subst himm; rfl) h_not_svc
             · simp [Bool.eq_false_iff, beq_iff_eq, himm]
         simp [instEffectsBase, hcond, syscallTrace])
      | (rename_i op; cases op <;> first
          | rfl
          | (dsimp only [instEffectsBase]; split <;> first
              | rfl
              | (dsimp only [syscallTrace];
                 exact syscallTrace_filterMap_no_syscall _ _ (fun _ _ hf _ => by
                   repeat (first | (cases hf; intro h; cases h) | cases hf | split at hf))))
          | (dsimp only [instEffectsBase, syscallTrace];
             exact syscallTrace_filterMap_no_syscall _ _ (fun _ _ hf _ => by
               repeat (first | (cases hf; intro h; cases h) | cases hf | split at hf))))
      | (simp only [instEffectsBase]; repeat (first | rfl | (split <;> try rfl)))
  have happ : ∀ xs ys : List Effect, syscallTrace (xs ++ ys) = syscallTrace xs ++ syscallTrace ys := by
    intro xs ys; simp [syscallTrace, List.filterMap_append]
  unfold instEffects
  split
  · exact hbase
  · dsimp only
    split
    · exact hbase
    · rw [happ, hbase]; rfl


/-- Traced memory load instruction step (`LDR*`, `LDP*`, `LDR` literal, `LDR`/`LDP` SIMD) over
    `fragPtsTo ea dq bs` and any `EffFragStep`. -/
theorem step_mem_read_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs))))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea dq bs • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcan, hrbytes, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit'⟩ := heval s hrun hpc hrb hdit hcan hrbytes hr8
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragPtsTo ea dq bs)
      (b' := fragRegs rb' • fragPtsTo ea dq bs) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hrel hsm' hsp')
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced pair-load instruction step over two adjacent byte ranges with independent fractional
    permissions `dq1` and `dq2` (`LDP` 64-bit / SIMD pair loads). -/
theorem step_mem_read_pair_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq1 dq2 : Iris.DFrac} {bs1 bs2 : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea (bs1 ++ bs2).length = true →
      s.mem.readBytes ea (bs1 ++ bs2).length = bs1 ++ bs2 →
      (∀ (i : Nat) (hi : i < (bs1 ++ bs2).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs1 ++ bs2)[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
      ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
      ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2))))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    let fPair : MachineFrag := fragPtsTo ea dq1 bs1 • fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
            ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fPair)) := by
      have hjoin :
          iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
            ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) =
          ownFrag (fragRegs rb • fPair) := by
        dsimp only [fPair]
        rw [ownFrag_op, ownFrag_op]
      rw [hjoin]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_1 : MachineRelProp s (fragPtsTo ea dq1 bs1 • (fragRegs rb • fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) := by
      have hp : fragRegs rb • fPair = fragPtsTo ea dq1 bs1 • (fragRegs rb • fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) := by
        dsimp only [fPair]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb) (y := fragPtsTo ea dq1 bs1), ← Iris.ORA.assoc]
      exact hp ▸ hrel0
    have hrel_2 : MachineRelProp s (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2 • (fragRegs rb • fragPtsTo ea dq1 bs1)) := by
      have hp : fragRegs rb • fPair = fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2 • (fragRegs rb • fragPtsTo ea dq1 bs1) := by
        dsimp only [fPair]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb • fragPtsTo ea dq1 bs1)]
      exact hp ▸ hrel0
    obtain ⟨_, hcan1, hrbytes1, hr8_1⟩ := canRead_and_readBytes_of_fragPtsTo hrel_1
    obtain ⟨_, hcan2, hrbytes2, hr8_2⟩ := canRead_and_readBytes_of_fragPtsTo hrel_2
    have hallPerm_add : ∀ {V : Type} (m : AsmCore.Mem V) (p : Option AsmCore.Perm → Bool)
        (a : BitVec 64) (n1 n2 : Nat),
        m.allPerm p a (n1 + n2) = (m.allPerm p a n1 && m.allPerm p (a + BitVec.ofNat 64 n1) n2) := by
      intro V m p a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.allPerm]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.allPerm, AsmCore.Mem.allPerm, ih, Bool.and_assoc]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hallMeta_add : ∀ {V : Type} [AsmCore.VmMeta V] (m : AsmCore.Mem V)
        (a : BitVec 64) (n1 n2 : Nat),
        m.allMetaReadable a (n1 + n2) = (m.allMetaReadable a n1 && m.allMetaReadable (a + BitVec.ofNat 64 n1) n2) := by
      intro V _ m a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.allMetaReadable]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.allMetaReadable, AsmCore.Mem.allMetaReadable, ih, Bool.and_assoc]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hreadBytes_add : ∀ {V : Type} (m : AsmCore.Mem V) (a : BitVec 64) (n1 n2 : Nat),
        m.readBytes a (n1 + n2) = m.readBytes a n1 ++ m.readBytes (a + BitVec.ofNat 64 n1) n2 := by
      intro V m a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.readBytes]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.readBytes, AsmCore.Mem.readBytes, List.cons_append, ih]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hcan : s.mem.canRead ea (bs1 ++ bs2).length = true := by
      rw [List.length_append]
      simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at hcan1 hcan2 ⊢
      rw [hallPerm_add, hallMeta_add, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hcan1.1, hcan2.1⟩, ⟨hcan1.2, hcan2.2⟩⟩
    have hrbytes : s.mem.readBytes ea (bs1 ++ bs2).length = bs1 ++ bs2 := by
      rw [List.length_append, hreadBytes_add, hrbytes1, hrbytes2]
    have hr8 : ∀ (i : Nat) (hi : i < (bs1 ++ bs2).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs1 ++ bs2)[i]'hi := by
      intro i hi
      by_cases h1 : i < bs1.length
      · rw [List.getElem_append_left h1]
        exact hr8_1 i h1
      · have h2 : i - bs1.length < bs2.length := by rw [List.length_append] at hi; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
        have haddr : ea + BitVec.ofNat 64 i = (ea + BitVec.ofNat 64 bs1.length) + BitVec.ofNat 64 (i - bs1.length) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (Nat.le_of_not_lt h1)]
        rw [haddr]
        exact hr8_2 (i - bs1.length) h2
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit'⟩ := heval s hrun hpc hrb hdit hcan hrbytes hr8
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fPair)
      (b' := fragRegs rb' • fPair) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hrel hsm' hsp')
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    have hsplit : ownFrag (fragRegs rb' • fPair) =
        iprop(ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
          ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) := by
      dsimp only [fPair]
      rw [ownFrag_op, ownFrag_op]
    rw [hsplit]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced quad-load instruction step over four adjacent byte ranges with independent fractional
    permissions `dq0`..`dq3` (`LD4` 64-byte quad loads). -/
theorem step_mem_read_quad_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq0 dq1 dq2 dq3 : Iris.DFrac} {bs0 bs1 bs2 bs3 : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = true →
      s.mem.readBytes ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = bs0 ++ bs1 ++ bs2 ++ bs3 →
      (∀ (i : Nat) (hi : i < (bs0 ++ bs1 ++ bs2 ++ bs3).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs0 ++ bs1 ++ bs2 ++ bs3)[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq0 bs0) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq0 bs0) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  let f0 : MachineFrag := fragPtsTo ea dq0 bs0
  let f1 : MachineFrag := fragPtsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1
  let f2 : MachineFrag := fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2
  let f3 : MachineFrag := fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag f0 ∗ ownFrag f1 ∗ ownFrag f2 ∗ ownFrag f3))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗
      (ownFrag (fragRegs rb') ∗ ownFrag f0 ∗ ownFrag f1 ∗ ownFrag f2 ∗ ownFrag f3)))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    let fQuad : MachineFrag := f0 • (f1 • (f2 • f3))
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag f0 ∗ ownFrag f1 ∗ ownFrag f2 ∗ ownFrag f3)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fQuad)) := by
      have hjoin :
          iprop(ownFrag (fragRegs rb) ∗ ownFrag f0 ∗ ownFrag f1 ∗ ownFrag f2 ∗ ownFrag f3) =
          ownFrag (fragRegs rb • fQuad) := by
        dsimp only [fQuad]
        rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
      rw [hjoin]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_0 : MachineRelProp s (f0 • (fragRegs rb • (f1 • (f2 • f3)))) := by
      have hp : fragRegs rb • fQuad = f0 • (fragRegs rb • (f1 • (f2 • f3))) := by
        dsimp only [fQuad]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb) (y := f0), ← Iris.ORA.assoc]
      exact hp ▸ hrel0
    have hrel_1 : MachineRelProp s (f1 • (fragRegs rb • (f0 • (f2 • f3)))) := by
      have hp : fragRegs rb • fQuad = f1 • (fragRegs rb • (f0 • (f2 • f3))) := by
        dsimp only [fQuad]
        rw [Iris.ORA.assoc (x := f0), Iris.ORA.comm (x := f0) (y := f1), ← Iris.ORA.assoc (x := f1)]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb) (y := f1), ← Iris.ORA.assoc]
      exact hp ▸ hrel0
    have hrel_2 : MachineRelProp s (f2 • (fragRegs rb • (f0 • (f1 • f3)))) := by
      have hp : fragRegs rb • fQuad = f2 • (fragRegs rb • (f0 • (f1 • f3))) := by
        dsimp only [fQuad]
        rw [Iris.ORA.assoc (x := f1), Iris.ORA.comm (x := f1) (y := f2), ← Iris.ORA.assoc (x := f2)]
        rw [Iris.ORA.assoc (x := f0), Iris.ORA.comm (x := f0) (y := f2), ← Iris.ORA.assoc (x := f2)]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb) (y := f2), ← Iris.ORA.assoc]
      exact hp ▸ hrel0
    have hrel_3 : MachineRelProp s (f3 • (fragRegs rb • (f0 • (f1 • f2)))) := by
      have hp : fragRegs rb • fQuad = f3 • (fragRegs rb • (f0 • (f1 • f2))) := by
        dsimp only [fQuad]
        rw [Iris.ORA.comm (x := f2) (y := f3)]
        rw [Iris.ORA.assoc (x := f1), Iris.ORA.comm (x := f1) (y := f3), ← Iris.ORA.assoc (x := f3)]
        rw [Iris.ORA.assoc (x := f0), Iris.ORA.comm (x := f0) (y := f3), ← Iris.ORA.assoc (x := f3)]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb) (y := f3), ← Iris.ORA.assoc]
      exact hp ▸ hrel0
    obtain ⟨_, hcan0, hrbytes0, hr8_0⟩ := canRead_and_readBytes_of_fragPtsTo hrel_0
    obtain ⟨_, hcan1, hrbytes1, hr8_1⟩ := canRead_and_readBytes_of_fragPtsTo hrel_1
    obtain ⟨_, hcan2, hrbytes2, hr8_2⟩ := canRead_and_readBytes_of_fragPtsTo hrel_2
    obtain ⟨_, hcan3, hrbytes3, hr8_3⟩ := canRead_and_readBytes_of_fragPtsTo hrel_3
    have hallPerm_add : ∀ {V : Type} (m : AsmCore.Mem V) (p : Option AsmCore.Perm → Bool)
        (a : BitVec 64) (n1 n2 : Nat),
        m.allPerm p a (n1 + n2) = (m.allPerm p a n1 && m.allPerm p (a + BitVec.ofNat 64 n1) n2) := by
      intro V m p a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.allPerm]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.allPerm, AsmCore.Mem.allPerm, ih, Bool.and_assoc]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hallMeta_add : ∀ {V : Type} [AsmCore.VmMeta V] (m : AsmCore.Mem V)
        (a : BitVec 64) (n1 n2 : Nat),
        m.allMetaReadable a (n1 + n2) = (m.allMetaReadable a n1 && m.allMetaReadable (a + BitVec.ofNat 64 n1) n2) := by
      intro V _ m a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.allMetaReadable]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.allMetaReadable, AsmCore.Mem.allMetaReadable, ih, Bool.and_assoc]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hreadBytes_add : ∀ {V : Type} (m : AsmCore.Mem V) (a : BitVec 64) (n1 n2 : Nat),
        m.readBytes a (n1 + n2) = m.readBytes a n1 ++ m.readBytes (a + BitVec.ofNat 64 n1) n2 := by
      intro V m a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.readBytes]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.readBytes, AsmCore.Mem.readBytes, List.cons_append, ih]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hcan_add : ∀ {V : Type} [AsmCore.VmMeta V] (m : AsmCore.Mem V) (a : BitVec 64) (n1 n2 : Nat),
        m.canRead a n1 = true → m.canRead (a + BitVec.ofNat 64 n1) n2 = true →
        m.canRead a (n1 + n2) = true := by
      intro V _ m a n1 n2 hc1 hc2
      simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at hc1 hc2 ⊢
      rw [hallPerm_add, hallMeta_add, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hc1.1, hc2.1⟩, ⟨hc1.2, hc2.2⟩⟩
    have hAddr2 : (ea + BitVec.ofNat 64 bs0.length) + BitVec.ofNat 64 bs1.length =
        ea + BitVec.ofNat 64 (bs0.length + bs1.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hAddr3 : (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) + BitVec.ofNat 64 bs2.length =
        ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hcan01 : s.mem.canRead ea (bs0.length + bs1.length) = true :=
      hcan_add s.mem ea bs0.length bs1.length hcan0 hcan1
    have hcan012 : s.mem.canRead ea (bs0.length + bs1.length + bs2.length) = true :=
      hcan_add s.mem ea (bs0.length + bs1.length) bs2.length hcan01 hcan2
    have hcan : s.mem.canRead ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = true := by
      have hlen : (bs0 ++ bs1 ++ bs2 ++ bs3).length =
          bs0.length + bs1.length + bs2.length + bs3.length := by
        simp [List.length_append, Nat.add_assoc]
      rw [hlen]
      exact hcan_add s.mem ea (bs0.length + bs1.length + bs2.length) bs3.length hcan012 hcan3
    have hrbytes : s.mem.readBytes ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = bs0 ++ bs1 ++ bs2 ++ bs3 := by
      have hlen : (bs0 ++ bs1 ++ bs2 ++ bs3).length =
          ((bs0.length + bs1.length) + bs2.length) + bs3.length := by
        simp [List.length_append]; omega
      rw [hlen, hreadBytes_add, hreadBytes_add, hreadBytes_add,
        hrbytes0, hrbytes1, hrbytes2, hrbytes3]
    have hr8 : ∀ (i : Nat) (hi : i < (bs0 ++ bs1 ++ bs2 ++ bs3).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs0 ++ bs1 ++ bs2 ++ bs3)[i]'hi := by
      intro i hi
      have hlen01 : (bs0 ++ bs1).length = bs0.length + bs1.length := List.length_append
      have hlen012 : (bs0 ++ bs1 ++ bs2).length = bs0.length + bs1.length + bs2.length := by
        simp [List.length_append]; omega
      have hlenAll : (bs0 ++ bs1 ++ bs2 ++ bs3).length =
          bs0.length + bs1.length + bs2.length + bs3.length := by
        simp [List.length_append]; omega
      by_cases h2 : i < (bs0 ++ bs1 ++ bs2).length
      · rw [List.getElem_append_left h2]
        by_cases h1 : i < (bs0 ++ bs1).length
        · rw [List.getElem_append_left h1]
          by_cases h0 : i < bs0.length
          · rw [List.getElem_append_left h0]
            exact hr8_0 i h0
          · have hk : i - bs0.length < bs1.length := by omega
            have haddr : ea + BitVec.ofNat 64 i =
                (ea + BitVec.ofNat 64 bs0.length) + BitVec.ofNat 64 (i - bs0.length) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (Nat.le_of_not_lt h0)]
            rw [List.getElem_append_right (Nat.le_of_not_lt h0), haddr]
            exact hr8_1 (i - bs0.length) hk
        · have hk : i - (bs0 ++ bs1).length < bs2.length := by omega
          have haddr : ea + BitVec.ofNat 64 i =
              (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) +
                BitVec.ofNat 64 (i - (bs0 ++ bs1).length) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hlen01,
              Nat.add_sub_of_le (Nat.le_of_not_lt h1)]
          rw [List.getElem_append_right (Nat.le_of_not_lt h1), haddr]
          exact hr8_2 (i - (bs0 ++ bs1).length) hk
      · have hk : i - (bs0 ++ bs1 ++ bs2).length < bs3.length := by omega
        have haddr : ea + BitVec.ofNat 64 i =
            (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) +
              BitVec.ofNat 64 (i - (bs0 ++ bs1 ++ bs2).length) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hlen012,
            Nat.add_sub_of_le (Nat.le_of_not_lt h2)]
        rw [List.getElem_append_right (Nat.le_of_not_lt h2), haddr]
        exact hr8_3 (i - (bs0 ++ bs1 ++ bs2).length) hk
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit'⟩ := heval s hrun hpc hrb hdit hcan hrbytes hr8
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fQuad)
      (b' := fragRegs rb' • fQuad) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hrel hsm' hsp')
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    have hsplit : ownFrag (fragRegs rb' • fQuad) =
        iprop(ownFrag (fragRegs rb') ∗ ownFrag f0 ∗ ownFrag f1 ∗ ownFrag f2 ∗ ownFrag f3) := by
      dsimp only [fQuad]
      rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    rw [hsplit]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced memory store instruction step (`STR*`, `STP`, `STR`/`STP` SIMD) onto uninitialized
    writable bytes over any `EffFragStep`. -/
theorem step_mem_write_uninit_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_uninit : MachineRelProp s (fragPtsToUninit ea newBs.length • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_uninit
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit'⟩ := heval s hrun hpc hrb hdit hcw
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragPtsToUninit ea newBs.length)
      (b' := fragRegs rb' • fragPtsTo ea (.own 1) newBs) (fun bf hrel => by
        have hrel_comm : MachineRelProp s (fragPtsToUninit ea newBs.length • (fragRegs rb • bf)) := by
          have heq : (fragRegs rb • fragPtsToUninit ea newBs.length) • bf =
              fragPtsToUninit ea newBs.length • (fragRegs rb • bf) := by
            rw [Iris.ORA.comm (x := fragRegs rb) (y := fragPtsToUninit ea newBs.length),
                ← Iris.ORA.assoc]
          rwa [← heq]
        have hmem_upd := machineRelProp_setMem_writeBytes_uninit hrel_comm
        have hcomm_out : (fragRegs rb' • fragPtsTo ea (.own 1) newBs) • bf =
            fragRegs rb' • (fragPtsTo ea (.own 1) newBs • bf) :=
          Iris.ORA.assoc.symm
        rw [hcomm_out]
        have hcomm_in : fragPtsTo ea (.own 1) newBs • (fragRegs rb • bf) =
            fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf) := by
          rw [Iris.ORA.comm (x := fragPtsTo ea (.own 1) newBs) (y := fragRegs rb • bf),
              ← Iris.ORA.assoc,
              Iris.ORA.comm (x := bf) (y := fragPtsTo ea (.own 1) newBs)]
        rw [hcomm_in] at hmem_upd
        exact machineRelProp_update_regs (s := s.setMem (s.mem.writeBytes ea newBs))
          hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hmem_upd hsm' hsp')
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced memory store instruction step (`STR*`, `STP`, `STR`/`STP` SIMD) overwriting initialized
    writable bytes over any `EffFragStep`. -/
theorem step_mem_write_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have huninit :
      ownFrag (fragPtsTo ea (.own 1) oldBs) ⊢ |==> ownFrag (fragPtsToUninit ea newBs.length) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full ea oldBs
  have hinner :
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ⊢
      iprop(|==> (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) :=
    (Iris.BI.sep_mono .rfl huninit).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  have h1 :
      iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
        ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
          ExecAtEffRaw onExit nextPc)) ⊢
      iprop(|==> (ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
        ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
          ExecAtEffRaw onExit nextPc))) := by
    have hmid :
        iprop((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
          ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
            ExecAtEffRaw onExit nextPc)) ⊢
        iprop(|==> ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
          ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
            ExecAtEffRaw onExit nextPc))) :=
      (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
    have hmid1 :
        iprop(ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
            ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
              ExecAtEffRaw onExit nextPc))) ⊢
        iprop(|==> (ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
            ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
              ExecAtEffRaw onExit nextPc)))) :=
      (Iris.BI.sep_mono .rfl hmid).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    exact (Iris.BI.sep_mono .rfl hmid1).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  exact h1.trans ((Iris.BIUpdate.mono (step_mem_write_uninit_eff_frag halign hdec heff heval h_not_svc)).trans bupd_execAtEffRaw)

private theorem cmra_swap12 {α : Type _} [Iris.CMRA α] (a b c : α) :
    a • (b • c) = b • (a • c) := by
  rw [Iris.ORA.assoc, Iris.ORA.comm (x := a) (y := b), ← Iris.ORA.assoc]

private theorem cmra_pull2_of3_frame {α : Type _} [Iris.CMRA α] (a b c d : α) :
    (a • (b • c)) • d = b • (a • (c • d)) := by
  rw [cmra_swap12 a b c, ← Iris.ORA.assoc, ← Iris.ORA.assoc]

private theorem cmra_push1_to2_frame {α : Type _} [Iris.CMRA α] (a b c d : α) :
    b • (a • (c • d)) = a • ((b • c) • d) := by
  rw [cmra_swap12 b a (c • d), Iris.ORA.assoc (x := b) (y := c) (z := d)]

private theorem cmra_pair13_frame {α : Type _} [Iris.CMRA α] (a b c d : α) :
    (a • (b • c)) • d = (a • c) • (b • d) := by
  rw [Iris.ORA.comm (x := b) (y := c), Iris.ORA.assoc (x := a) (y := c) (z := b),
      ← Iris.ORA.assoc (x := a • c) (y := b) (z := d)]

private theorem state_writeReg32_status (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).status = s.status := by cases r <;> rfl

private theorem state_writeReg32_pc (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).pc = s.pc := by cases r <;> rfl

private theorem state_writeReg32_mem (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).mem = s.mem := by cases r <;> rfl

private theorem state_writeReg32_tpidr (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).tpidrEl0 = s.tpidrEl0 := by cases r <;> rfl

private theorem state_writeReg32_brkStart (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).brkStart = s.brkStart := by cases r <;> rfl

private theorem state_writeReg32_brk (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).brk = s.brk := by cases r <;> rfl

private theorem state_writeReg32_phys (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).physMemAvail = s.physMemAvail := by cases r <;> rfl

private theorem state_writeReg32_fs (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).fs = s.fs := by cases r <;> rfl

private theorem state_writeReg32_trace (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).trace = s.trace := by cases r <;> rfl

private theorem state_writeReg32_sa (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).sigActions = s.sigActions := by cases r <;> rfl

private theorem state_writeReg32_sas (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).sigAltStack = s.sigAltStack := by cases r <;> rfl

private theorem state_writeReg32_sm (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).sigMask = s.sigMask := by cases r <;> rfl

private theorem state_writeReg32_sp (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).sigPending = s.sigPending := by cases r <;> rfl

private theorem state_writeReg32_excl (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).exclFails = s.exclFails := by cases r <;> rfl

private theorem state_writeReg32_dit (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).dit = s.dit := by cases r <;> rfl

private theorem machineRelProp_update_regs_excl_le {s s' : State} {rb rb' : MachineRegs}
    {bf : MachineFrag}
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hbrk : s'.brkStart = s.brkStart ∧ s'.brk = s.brk)
    (hphys : s'.physMemAvail = s.physMemAvail)
    (hfs : s'.fs = s.fs)
    (htrace : s'.trace = s.trace)
    (hsa : s'.sigActions = s.sigActions)
    (hsas : s'.sigAltStack = s.sigAltStack)
    (hexcl : s'.exclFails.length ≤ s.exclFails.length)
    (hrel : MachineRelProp s (fragRegs rb • bf))
    (hsm : s'.sigMask = s.sigMask)
    (hsp : s'.sigPending = s.sigPending) :
    MachineRelProp s' (fragRegs rb' • bf) := by
  rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                    hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                    hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom⟩
  dsimp only [arm64LinuxCpuView] at *
  obtain ⟨hbf_regs, _⟩ := exclOptRel_op_some_frame_none hr_regs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr_oom⟩
  · show ExclOptRel (fun r => MachineRegs.ofState s' = r) (some (Iris.Excl.excl ⟨rb'⟩) • bf.regs)
    rw [hbf_regs]
    exact hrb'
  · dsimp only [arm64LinuxCpuView]; rw [htpidr]; exact hr_tpidr
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_data
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_code
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_anon
  · dsimp only [arm64LinuxCpuView]; rcases hbrk with ⟨hbs, hb⟩
    rw [show s'.os.brkStart = s.os.brkStart from hbs, show s'.os.brk = s.os.brk from hb]; exact hr_brk
  · dsimp only [arm64LinuxCpuView]; show s'.physMemAvail ≥ _; rw [hphys]; exact hr_phys
  · dsimp only [arm64LinuxCpuView]; rw [show s'.os.fs = s.os.fs from hfs]; exact hr_fds
  · dsimp only [arm64LinuxCpuView]; change _ ≤ freeDynamicFds s'.fs; rw [hfs]; exact hr_fdc
  · have hfs' : s'.os.fs = s.os.fs := hfs
    show ExclOptRel (StdinViewRel s'.os bf.stdout) bf.stdin
    change ExclOptRel (StdinViewRel s.os bf.stdout) bf.stdin at hr_stdin
    cases h : bf.stdin with
    | none => trivial
    | some e => rw [h] at hr_stdin; cases e with
      | invalid => exact False.elim hr_stdin
      | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdinViewRel, hfs'] using hr_stdin
  · have hfs' : s'.os.fs = s.os.fs := hfs
    have htr' : s'.os.trace = s.os.trace := htrace
    show ExclOptRel (StdoutViewRel s'.os bf.stderr) bf.stdout
    change ExclOptRel (StdoutViewRel s.os bf.stderr) bf.stdout at hr_stdout
    cases h : bf.stdout with
    | none => trivial
    | some e => rw [h] at hr_stdout; cases e with
      | invalid => exact False.elim hr_stdout
      | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdoutViewRel, hfs', htr'] using hr_stdout
  · have hfs' : s'.os.fs = s.os.fs := hfs
    have htr' : s'.os.trace = s.os.trace := htrace
    show ExclOptRel (StderrViewRel s'.os) bf.stderr
    change ExclOptRel (StderrViewRel s.os) bf.stderr at hr_stderr
    cases h : bf.stderr with
    | none => trivial
    | some e => rw [h] at hr_stderr; cases e with
      | invalid => exact False.elim hr_stderr
      | excl v => rcases v with ⟨v⟩; cases v with
        | inChannel => trivial
        | batch _ => simpa [ExclOptRel, StderrViewRel, hfs', htr'] using hr_stderr
  · dsimp only [arm64LinuxCpuView]; change DfracAgreeOptRel s'.fs.entries _; rw [hfs]; exact hr_fs
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_vas
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun acts => s'.sigActions = acts) _; rw [hsa]; exact hr_sa
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun sas => s'.sigAltStack = sas) _; rw [hsas]; exact hr_sas
  · intro k0 hk0
    dsimp only [arm64LinuxCpuView]
    exact Nat.le_trans hexcl (hr_excl k0 hk0)
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun mask => s'.sigMask = mask) _; rw [hsm]; exact hr_sm
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun pend => s'.sigPending = pend) _; rw [hsp]; exact hr_sp

private theorem machineRelProp_update_regs_excl_dec {s s' : State} {rb rb' : MachineRegs}
    {k : Nat} {bf : MachineFrag}
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hbrk : s'.brkStart = s.brkStart ∧ s'.brk = s.brk)
    (hphys : s'.physMemAvail = s.physMemAvail)
    (hfs : s'.fs = s.fs)
    (htrace : s'.trace = s.trace)
    (hsa : s'.sigActions = s.sigActions)
    (hsas : s'.sigAltStack = s.sigAltStack)
    (hpos : 0 < s.exclFails.length)
    (hexcl : s'.exclFails.length = s.exclFails.length - 1)
    (hrel : MachineRelProp s ((fragRegs rb • fragExclFuel k) • bf))
    (hsm : s'.sigMask = s.sigMask)
    (hsp : s'.sigPending = s.sigPending) :
    MachineRelProp s' ((fragRegs rb' • fragExclFuel (k - 1)) • bf) := by
  rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                    hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                    hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom⟩
  dsimp only [arm64LinuxCpuView] at *
  have hregs_lhs :
      ((fragRegs rb • fragExclFuel k) • bf).regs = some (Iris.Excl.excl ⟨rb⟩) • bf.regs := rfl
  rw [hregs_lhs] at hr_regs
  obtain ⟨hbf_regs, _⟩ := exclOptRel_op_some_frame_none hr_regs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr_oom⟩
  · show ExclOptRel (fun r => MachineRegs.ofState s' = r) (some (Iris.Excl.excl ⟨rb'⟩) • bf.regs)
    rw [hbf_regs]
    exact hrb'
  · dsimp only [arm64LinuxCpuView]; rw [htpidr]; exact hr_tpidr
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_data
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_code
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_anon
  · dsimp only [arm64LinuxCpuView]; rcases hbrk with ⟨hbs, hb⟩
    rw [show s'.os.brkStart = s.os.brkStart from hbs, show s'.os.brk = s.os.brk from hb]; exact hr_brk
  · dsimp only [arm64LinuxCpuView]; show s'.physMemAvail ≥ _; rw [hphys]; exact hr_phys
  · dsimp only [arm64LinuxCpuView]; rw [show s'.os.fs = s.os.fs from hfs]; exact hr_fds
  · dsimp only [arm64LinuxCpuView]; change _ ≤ freeDynamicFds s'.fs; rw [hfs]; exact hr_fdc
  · have hfs' : s'.os.fs = s.os.fs := hfs
    show ExclOptRel (StdinViewRel s'.os bf.stdout) bf.stdin
    change ExclOptRel (StdinViewRel s.os bf.stdout) bf.stdin at hr_stdin
    cases h : bf.stdin with
    | none => trivial
    | some e => rw [h] at hr_stdin; cases e with
      | invalid => exact False.elim hr_stdin
      | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdinViewRel, hfs'] using hr_stdin
  · have hfs' : s'.os.fs = s.os.fs := hfs
    have htr' : s'.os.trace = s.os.trace := htrace
    show ExclOptRel (StdoutViewRel s'.os bf.stderr) bf.stdout
    change ExclOptRel (StdoutViewRel s.os bf.stderr) bf.stdout at hr_stdout
    cases h : bf.stdout with
    | none => trivial
    | some e => rw [h] at hr_stdout; cases e with
      | invalid => exact False.elim hr_stdout
      | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdoutViewRel, hfs', htr'] using hr_stdout
  · have hfs' : s'.os.fs = s.os.fs := hfs
    have htr' : s'.os.trace = s.os.trace := htrace
    show ExclOptRel (StderrViewRel s'.os) bf.stderr
    change ExclOptRel (StderrViewRel s.os) bf.stderr at hr_stderr
    cases h : bf.stderr with
    | none => trivial
    | some e => rw [h] at hr_stderr; cases e with
      | invalid => exact False.elim hr_stderr
      | excl v => rcases v with ⟨v⟩; cases v with
        | inChannel => trivial
        | batch _ => simpa [ExclOptRel, StderrViewRel, hfs', htr'] using hr_stderr
  · dsimp only [arm64LinuxCpuView]; change DfracAgreeOptRel s'.fs.entries _; rw [hfs]; exact hr_fs
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_vas
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun acts => s'.sigActions = acts) _; rw [hsa]; exact hr_sa
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun sas => s'.sigAltStack = sas) _; rw [hsas]; exact hr_sas
  · intro k0 hk0
    dsimp only [arm64LinuxCpuView]
    change ExclBound.opOpt (some (k - 1)) bf.exclBound.bound = some k0 at hk0
    cases hbfx : bf.exclBound.bound with
    | none =>
      rw [hbfx] at hk0
      injection hk0 with hk0_eq; subst hk0_eq
      have hle_k : s.exclFails.length ≤ k := by
        apply hr_excl k
        show ExclBound.opOpt (some k) bf.exclBound.bound = some k
        rw [hbfx]; rfl
      omega
    | some k2 =>
      rw [hbfx] at hk0
      injection hk0 with hk0_eq; subst hk0_eq
      have hle_min : s.exclFails.length ≤ Nat.min k k2 := by
        apply hr_excl (Nat.min k k2)
        show ExclBound.opOpt (some k) bf.exclBound.bound = some (Nat.min k k2)
        rw [hbfx]; rfl
      have hle_k : s.exclFails.length ≤ k := Nat.le_trans hle_min (Nat.min_le_left k k2)
      have hle_k2 : s.exclFails.length ≤ k2 := Nat.le_trans hle_min (Nat.min_le_right k k2)
      exact Nat.le_min.mpr ⟨by omega, by omega⟩
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun mask => s'.sigMask = mask) _; rw [hsm]; exact hr_sm
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun pend => s'.sigPending = pend) _; rw [hsp]; exact hr_sp

private theorem machineRelProp_ptsTo_full_to_uninit {s : State} {addr : BitVec 64}
    {bs : List (BitVec 8)} {bf : MachineFrag}
    (hlen : bs.length ≤ 2 ^ 64)
    (hrel : MachineRelProp s (fragPtsTo addr (.own 1) bs • bf)) :
    MachineRelProp s (fragPtsToUninit addr bs.length • bf) := by
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin,
                    hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  refine ⟨hregs, htpidr, ?_, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin,
          hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  intro a c hc
  change ((fragPtsToUninit addr bs.length).dataMem a) • (bf.dataMem a) = some c at hc
  by_cases hidx : (a - addr).toNat < bs.length
  · let b := bs[(a - addr).toNat]'hidx
    have hfrag_q : (fragPtsTo addr (.own 1) bs).dataMem a =
        some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b))) := by
      simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
    have hcell : ∀ c0,
        Iris.ORA.op (some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b)) : DataCellUR))
          (bf.dataMem a) = some c0 → DataCellRel s.mem a c0 := by
      intro c0 hc0
      apply hdata a c0
      change (fragPtsTo addr (.own 1) bs).dataMem a • bf.dataMem a = some c0
      rw [hfrag_q]; exact hc0
    obtain ⟨hbfa, hperm, hnlf, _⟩ := dataCellRel_op_own_one_frame_none hcell
    have hfrag_u : (fragPtsToUninit addr bs.length).dataMem a =
        some (.inl (.excl (DiscreteVal.mk .uninit))) := by
      simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
    rw [hfrag_u, hbfa] at hc
    injection hc with hc_eq
    subst hc_eq
    exact ⟨hperm, hnlf⟩
  · have hfrag_u : (fragPtsToUninit addr bs.length).dataMem a = none := by
      simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
    have hfrag_q : (fragPtsTo addr (.own 1) bs).dataMem a = none := by
      simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
    apply hdata a c
    change (fragPtsTo addr (.own 1) bs).dataMem a • bf.dataMem a = some c
    rw [hfrag_q]; rw [hfrag_u] at hc; exact hc

/-- Traced atomic read-modify-write instruction step (`CAS*`, `SWP*`, `LD<op>*`, `ST<op>*`)
    over `fragPtsTo ea (.own 1) oldBs` and any `EffFragStep`. -/
theorem step_mem_rmw_ptsTo_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea oldBs.length = true →
      s.mem.canWrite ea oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      ((s'.mem = s.mem ∧ newBs = oldBs) ∨ s'.mem = s.mem.writeBytes ea newBs) ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsTo ea (.own 1) oldBs)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨hlen64, hcr, _, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit (machineRelProp_ptsTo_full_to_uninit hlen64 hrel_pts)
    obtain ⟨hst', hpc', hrb', hie', hmem_or, htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit'⟩ := heval s hrun hpc hrb hdit hcr hcw hr8
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragPtsTo ea (.own 1) oldBs)
      (b' := fragRegs rb' • fragPtsTo ea (.own 1) newBs) (fun bf hrel => by
        rcases hmem_or with ⟨hmem_eq, hnew_eq⟩ | hmem_wr
        · subst hnew_eq
          rw [← Iris.ORA.assoc] at hrel ⊢
          exact machineRelProp_update_regs hrb' hmem_eq htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
            hsa' hsas' hexcl' hrel hsm' hsp'
        · have hrel_comm : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • (fragRegs rb • bf)) := by
            rw [cmra_swap12 (fragPtsTo ea (.own 1) oldBs) (fragRegs rb) bf, Iris.ORA.assoc]
            exact hrel
          have hrel_u := machineRelProp_ptsTo_full_to_uninit hlen64 hrel_comm
          rw [hlen] at hrel_u
          have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_u
          have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
              (fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf)) := by
            rw [cmra_swap12 (fragRegs rb)]; exact hstep1
          have hstep2 := machineRelProp_update_regs (s := s.setMem (s.mem.writeBytes ea newBs))
            (s' := execInstPure inst s) (rb := rb) (rb' := rb')
            hrb' hmem_wr htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1'
            hsm' hsp'
          rw [← Iris.ORA.assoc]
          exact hstep2)
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

private theorem instEffects_stxr {s s' : State} {ea : BitVec 64}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    (hsp_s : checkRegSPAligned s rn = true)
    (hrn : s.readReg64 rn = ea)
    (hal : sz.isAligned ea = true)
    (hcw : s.mem.canWrite ea sz.bytes = true) :
    instEffects s s' (.stxr sz rel rs rn rt) =
      if s.dit then [.memWrite ea (if s.exclWillFail then 0 else sz.bytes)]
      else [.memWrite ea (if s.exclWillFail then 0 else sz.bytes),
            .nonDit (s.readReg64 rt ::
              memDataWords s s' [.memWrite ea (if s.exclWillFail then 0 else sz.bytes)])] := by
  have hbase : instEffectsBase s s' (.stxr sz rel rs rn rt) =
      [.memWrite ea (if s.exclWillFail then 0 else sz.bytes)] := by
    simp [instEffectsBase, hsp_s, hrn, hal, hcw]
  have hcov : isDitCovered (.stxr sz rel rs rn rt) = true := rfl
  unfold instEffects
  rw [hbase, hcov, Bool.and_true]
  cases s.dit <;> simp [nonDitDataVals]

private theorem pdelta_stxr {s s' : State} {pc ea : BitVec 64}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {n : Nat}
    (hsp_s : checkRegSPAligned s rn = true)
    (hrn : s.readReg64 rn = ea)
    (hal : sz.isAligned ea = true)
    (hcw : s.mem.canWrite ea sz.bytes = true)
    (hn : (if s.exclWillFail then 0 else sz.bytes) = n)
    (hdit : Pdit s.dit)
    (hpd : ∀ d, Pdit d →
      if d then Pdelta [.pc pc, .memWrite ea n]
      else ∀ vals : List (BitVec 64), Pdelta [.pc pc, .memWrite ea n, .nonDit vals]) :
    Pdelta (.pc pc :: instEffects s s' (.stxr sz rel rs rn rt)) := by
  rw [instEffects_stxr hsp_s hrn hal hcw, hn]
  cases hd : s.dit with
  | true =>
    have hpd_s := hpd true (hd ▸ hdit)
    simpa using hpd_s
  | false =>
    have hpd_s := hpd false (hd ▸ hdit)
    simp only [Bool.false_eq_true, ↓reduceIte] at hpd_s ⊢
    exact hpd_s _

/-- Traced `STXR*` / `STLXR*` step on uninitialized writable memory `fragPtsToUninit ea sz.bytes`
    with persistent failure fuel `fragExclFuel k`, allowing separate `EffFragStep` transitions for
    commit (`.memWrite ea sz.bytes`, `Ws = 0`) and spurious failure (`.memWrite ea 0`, `Ws = 1`). -/
theorem step_stxr_uninit_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {newBs : List (BitVec 8)} {k : Nat}
    {PdeltaOk PdeltaFail : List Effect → Prop} {Pdit : Bool → Prop}
    {fPreOk fPostOk fPreFail fPostFail : EffFrag} {Rpre : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs)
    (hpreOk : Rpre ⊢ ownEffFrag fPreOk)
    (heffOk : EffFragStep PdeltaOk Pdit id fPreOk fPostOk)
    (hpreFail : Rpre ⊢ ownEffFrag fPreFail)
    (heffFail : EffFragStep PdeltaFail Pdit id fPreFail fPostFail)
    (hpdOk : ∀ d, Pdit d →
      if d then PdeltaOk [.pc pc, .memWrite ea sz.bytes]
      else ∀ vals : List (BitVec 64), PdeltaOk [.pc pc, .memWrite ea sz.bytes, .nonDit vals])
    (hpdFail : ∀ d, Pdit d →
      if d then PdeltaFail [.pc pc, .memWrite ea 0]
      else ∀ vals : List (BitVec 64), PdeltaFail [.pc pc, .memWrite ea 0, .nonDit vals]) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      Rpre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea sz.bytes) ∗ ownFrag (fragExclFuel k)) ∗
      (((ownEffFrag fPostOk ∗
          (ownFrag (fragRegs (rb.writeReg .W32 rs 0#64)) ∗
           ownFrag (fragPtsTo ea (.own 1) newBs) ∗
           ownFrag (fragExclFuel k))) ∨
        (ownEffFrag fPostFail ∗
          (⌜0 < k⌝ ∗
           ownFrag (fragRegs (rb.writeReg .W32 rs 1#64)) ∗
           ownFrag (fragPtsToUninit ea sz.bytes) ∗
           ownFrag (fragExclFuel (k - 1))))) -∗
        ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  refine step_exec_eff_frag_if_det_raw (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (word := word) (inst := .stxr sz rel rs rn rt) CpuState.exclWillFail
    halign hdec hpreOk heffOk hpreFail heffFail ?_
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea sz.bytes) ∗ ownFrag (fragExclFuel k))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsToUninit ea sz.bytes • fragExclFuel k))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel_b => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel_b.1).2
    have hrn : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
    have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hsp_s : checkRegSPAligned s rn = true := by
      cases rn <;> simp only [checkRegSPAligned] at hsp ⊢
      all_goals try rfl
      change (MachineRegs.ofState s).spAligned = true
      rw [hrb]; exact hsp
    have hrel_u0 : MachineRelProp s (fragPtsToUninit ea sz.bytes • (fragRegs rb • fragExclFuel k)) := by
      rw [← cmra_swap12]; exact hrel_b
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_u0
    cases hfail : s.exclWillFail
    · -- Success (`s.exclWillFail = false`, `Ws := 0`)
      have heval_eq :
          execInstPure (.stxr sz rel rs rn rt) s =
            (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).advancePC := by
        dsimp only [execInstPure]
        simp only [hsp_s, hrn, hal, hcw, hrt, hfail, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwrite]
      let s' := execInstPure (.stxr sz rel rs rn rt) s
      have hrun' : s'.status = .Running := by
        dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).status = .Running
        rw [state_writeReg32_status]; exact hrun
      have hpc' : s'.pc = pc + 4#64 := by
        dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).pc + 4#64 = pc + 4#64
        rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
      have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 0#64 := by
        dsimp only [s']
        rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg,
            MachineRegs.ofState_setMem, MachineRegs.ofState_stepExclOracle, hrb]
      have hdit' : s'.dit = s.dit := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_dit _ rs 0#64
      have hie' : PdeltaOk (.pc pc :: instEffects s s' (.stxr sz rel rs rn rt)) :=
        pdelta_stxr hsp_s hrn hal hcw (by simp [hfail]) hdit hpdOk
      refine (stateInterp_ownFrag_bupd_update
        (b := fragRegs rb • (fragPtsToUninit ea sz.bytes • fragExclFuel k))
        (b' := fragRegs (rb.writeReg .W32 rs 0#64) • (fragPtsTo ea (.own 1) newBs • fragExclFuel k))
        (fun bf hrel => by
          have hrel_comm : MachineRelProp s
              (fragPtsToUninit ea newBs.length • (fragRegs rb • (fragExclFuel k • bf))) := by
            rw [hlen_new, ← cmra_pull2_of3_frame]; exact hrel
          have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_comm
          have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
              (fragRegs rb • ((fragPtsTo ea (.own 1) newBs • fragExclFuel k) • bf)) := by
            rw [← cmra_push1_to2_frame]; exact hstep1
          have hmem' : s'.mem = (s.setMem (s.mem.writeBytes ea newBs)).mem := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_mem _ rs 0#64
          have htpidr' : s'.tpidrEl0 = s.tpidrEl0 := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_tpidr _ rs 0#64
          have hbrks' : s'.brkStart = s.brkStart := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brkStart _ rs 0#64
          have hbrk' : s'.brk = s.brk := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brk _ rs 0#64
          have hphys' : s'.physMemAvail = s.physMemAvail := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_phys _ rs 0#64
          have hfs' : s'.fs = s.fs := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_fs _ rs 0#64
          have htrace' : s'.trace = s.trace := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_trace _ rs 0#64
          have hsa' : s'.sigActions = s.sigActions := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sa _ rs 0#64
          have hsas' : s'.sigAltStack = s.sigAltStack := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sas _ rs 0#64
          have hexcl' : s'.exclFails.length ≤ s.exclFails.length := by
            have heq_f : s'.exclFails = s.exclFails.tail := by
              dsimp only [s']; rw [heval_eq]; exact state_writeReg32_excl _ rs 0#64
            rw [heq_f, List.length_tail]; omega
          have hstep2 := machineRelProp_update_regs_excl_le
            (s := s.setMem (s.mem.writeBytes ea newBs)) (s' := s')
            hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1'
            (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sm _ rs 0#64)
            (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sp _ rs 0#64)
          rw [← Iris.ORA.assoc]
          exact hstep2)
        (fun h => execInstPure_userVaMapped _ h)
        (execInstPure_sigStateInv _ hrun')).trans ?_
      rw [ownFrag_op, ownFrag_op]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Iris.BIUpdate.mono
      exact pure_sep_intro_l ⟨hrun', hpc', hdit', hie'⟩ .rfl
    · -- Spurious failure (`s.exclWillFail = true`, `Ws := 1`)
      have hlen_pos : 0 < s.exclFails.length := by
        cases hf : s.exclFails with
        | nil => simp [CpuState.exclWillFail, hf] at hfail
        | cons _ _ => simp
      have hk_pos : 0 < k := by
        have hrel_ex : MachineRelProp s (fragExclFuel k) :=
          machineRelProp_mono hrel_b ⟨fragRegs rb • fragPtsToUninit ea sz.bytes, by
            rw [Iris.ORA.comm (x := fragExclFuel k), ← Iris.ORA.assoc]⟩
        have hle : s.exclFails.length ≤ k := hrel_ex.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k rfl
        omega
      have heval_eq :
          execInstPure (.stxr sz rel rs rn rt) s =
            ((s.stepExclOracle).writeReg .W32 rs 1#64).advancePC := by
        dsimp only [execInstPure]
        simp only [hsp_s, hrn, hal, hcw, hfail, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let s' := execInstPure (.stxr sz rel rs rn rt) s
      have hrun' : s'.status = .Running := by
        dsimp only [s']; rw [heval_eq]
        show ((s.stepExclOracle).writeReg .W32 rs 1#64).status = .Running
        rw [state_writeReg32_status]; exact hrun
      have hpc' : s'.pc = pc + 4#64 := by
        dsimp only [s']; rw [heval_eq]
        show ((s.stepExclOracle).writeReg .W32 rs 1#64).pc + 4#64 = pc + 4#64
        rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
      have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 1#64 := by
        dsimp only [s']
        rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg,
            MachineRegs.ofState_stepExclOracle, hrb]
      have hdit' : s'.dit = s.dit := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_dit _ rs 1#64
      have hie' : PdeltaFail (.pc pc :: instEffects s s' (.stxr sz rel rs rn rt)) :=
        pdelta_stxr hsp_s hrn hal hcw (by simp [hfail]) hdit hpdFail
      refine (stateInterp_ownFrag_bupd_update
        (b := fragRegs rb • (fragPtsToUninit ea sz.bytes • fragExclFuel k))
        (b' := fragRegs (rb.writeReg .W32 rs 1#64) • (fragPtsToUninit ea sz.bytes • fragExclFuel (k - 1)))
        (fun bf hrel => by
          have hrel_re : MachineRelProp s
              ((fragRegs rb • fragExclFuel k) • (fragPtsToUninit ea sz.bytes • bf)) := by
            rw [← cmra_pair13_frame]; exact hrel
          have hmem' : s'.mem = s.mem := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_mem _ rs 1#64
          have htpidr' : s'.tpidrEl0 = s.tpidrEl0 := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_tpidr _ rs 1#64
          have hbrks' : s'.brkStart = s.brkStart := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brkStart _ rs 1#64
          have hbrk' : s'.brk = s.brk := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brk _ rs 1#64
          have hphys' : s'.physMemAvail = s.physMemAvail := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_phys _ rs 1#64
          have hfs' : s'.fs = s.fs := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_fs _ rs 1#64
          have htrace' : s'.trace = s.trace := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_trace _ rs 1#64
          have hsa' : s'.sigActions = s.sigActions := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sa _ rs 1#64
          have hsas' : s'.sigAltStack = s.sigAltStack := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sas _ rs 1#64
          have hexcl' : s'.exclFails.length = s.exclFails.length - 1 := by
            have heq_f : s'.exclFails = s.exclFails.tail := by
              dsimp only [s']; rw [heval_eq]; exact state_writeReg32_excl _ rs 1#64
            rw [heq_f, List.length_tail]
          have hstep := machineRelProp_update_regs_excl_dec
            hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hlen_pos hexcl' hrel_re
            (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sm _ rs 1#64)
            (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sp _ rs 1#64)
          rw [cmra_pair13_frame]
          exact hstep)
        (fun h => execInstPure_userVaMapped _ h)
        (execInstPure_sigStateInv _ hrun')).trans ?_
      rw [ownFrag_op, ownFrag_op]
      simp only [↓reduceIte]
      apply Iris.BIUpdate.mono
      refine pure_sep_intro_l ⟨hrun', hpc', hdit', hie'⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l hk_pos .rfl)

/-- Traced `STXR*` / `STLXR*` step on initialized writable memory `fragPtsTo ea (.own 1) oldBs`
    (`oldBs.length = sz.bytes`) with persistent failure fuel `fragExclFuel k`, allowing separate
    `EffFragStep` transitions for commit (`.memWrite ea sz.bytes`, `Ws = 0`) and spurious failure
    (`.memWrite ea 0`, `Ws = 1`, preserving `oldBs`). -/
theorem step_stxr_ptsTo_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {oldBs newBs : List (BitVec 8)} {k : Nat}
    {PdeltaOk PdeltaFail : List Effect → Prop} {Pdit : Bool → Prop}
    {fPreOk fPostOk fPreFail fPostFail : EffFrag} {Rpre : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_old : oldBs.length = sz.bytes)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs)
    (hpreOk : Rpre ⊢ ownEffFrag fPreOk)
    (heffOk : EffFragStep PdeltaOk Pdit id fPreOk fPostOk)
    (hpreFail : Rpre ⊢ ownEffFrag fPreFail)
    (heffFail : EffFragStep PdeltaFail Pdit id fPreFail fPostFail)
    (hpdOk : ∀ d, Pdit d →
      if d then PdeltaOk [.pc pc, .memWrite ea sz.bytes]
      else ∀ vals : List (BitVec 64), PdeltaOk [.pc pc, .memWrite ea sz.bytes, .nonDit vals])
    (hpdFail : ∀ d, Pdit d →
      if d then PdeltaFail [.pc pc, .memWrite ea 0]
      else ∀ vals : List (BitVec 64), PdeltaFail [.pc pc, .memWrite ea 0, .nonDit vals]) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      Rpre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs) ∗ ownFrag (fragExclFuel k)) ∗
      (((ownEffFrag fPostOk ∗
          (ownFrag (fragRegs (rb.writeReg .W32 rs 0#64)) ∗
           ownFrag (fragPtsTo ea (.own 1) newBs) ∗
           ownFrag (fragExclFuel k))) ∨
        (ownEffFrag fPostFail ∗
          (⌜0 < k⌝ ∗
           ownFrag (fragRegs (rb.writeReg .W32 rs 1#64)) ∗
           ownFrag (fragPtsTo ea (.own 1) oldBs) ∗
           ownFrag (fragExclFuel (k - 1))))) -∗
        ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  refine step_exec_eff_frag_if_det_raw (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (word := word) (inst := .stxr sz rel rs rn rt) CpuState.exclWillFail
    halign hdec hpreOk heffOk hpreFail heffFail ?_
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs) ∗ ownFrag (fragExclFuel k))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsTo ea (.own 1) oldBs • fragExclFuel k))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel_b => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel_b.1).2
    have hrn : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
    have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hsp_s : checkRegSPAligned s rn = true := by
      cases rn <;> simp only [checkRegSPAligned] at hsp ⊢
      all_goals try rfl
      change (MachineRegs.ofState s).spAligned = true
      rw [hrb]; exact hsp
    have hlen64 : oldBs.length ≤ 2 ^ 64 := by
      rw [hlen_old]; cases sz <;> simp [MemWidth.bytes]
    have hrel_p0 : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • (fragRegs rb • fragExclFuel k)) := by
      rw [← cmra_swap12]; exact hrel_b
    obtain ⟨_, hcw0⟩ := canWrite_of_fragPtsToUninit (machineRelProp_ptsTo_full_to_uninit hlen64 hrel_p0)
    have hcw : s.mem.canWrite ea sz.bytes = true := by rwa [← hlen_old]
    cases hfail : s.exclWillFail
    · -- Success (`s.exclWillFail = false`, `Ws := 0`)
      have heval_eq :
          execInstPure (.stxr sz rel rs rn rt) s =
            (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).advancePC := by
        dsimp only [execInstPure]
        simp only [hsp_s, hrn, hal, hcw, hrt, hfail, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwrite]
      let s' := execInstPure (.stxr sz rel rs rn rt) s
      have hrun' : s'.status = .Running := by
        dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).status = .Running
        rw [state_writeReg32_status]; exact hrun
      have hpc' : s'.pc = pc + 4#64 := by
        dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).pc + 4#64 = pc + 4#64
        rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
      have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 0#64 := by
        dsimp only [s']
        rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg,
            MachineRegs.ofState_setMem, MachineRegs.ofState_stepExclOracle, hrb]
      have hdit' : s'.dit = s.dit := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_dit _ rs 0#64
      have hie' : PdeltaOk (.pc pc :: instEffects s s' (.stxr sz rel rs rn rt)) :=
        pdelta_stxr hsp_s hrn hal hcw (by simp [hfail]) hdit hpdOk
      refine (stateInterp_ownFrag_bupd_update
        (b := fragRegs rb • (fragPtsTo ea (.own 1) oldBs • fragExclFuel k))
        (b' := fragRegs (rb.writeReg .W32 rs 0#64) • (fragPtsTo ea (.own 1) newBs • fragExclFuel k))
        (fun bf hrel => by
          have hrel_comm : MachineRelProp s
              (fragPtsTo ea (.own 1) oldBs • (fragRegs rb • (fragExclFuel k • bf))) := by
            rw [← cmra_pull2_of3_frame]; exact hrel
          have hrel_u := machineRelProp_ptsTo_full_to_uninit hlen64 hrel_comm
          rw [hlen_old, ← hlen_new] at hrel_u
          have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_u
          have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
              (fragRegs rb • ((fragPtsTo ea (.own 1) newBs • fragExclFuel k) • bf)) := by
            rw [← cmra_push1_to2_frame]; exact hstep1
          have hmem' : s'.mem = (s.setMem (s.mem.writeBytes ea newBs)).mem := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_mem _ rs 0#64
          have htpidr' : s'.tpidrEl0 = s.tpidrEl0 := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_tpidr _ rs 0#64
          have hbrks' : s'.brkStart = s.brkStart := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brkStart _ rs 0#64
          have hbrk' : s'.brk = s.brk := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brk _ rs 0#64
          have hphys' : s'.physMemAvail = s.physMemAvail := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_phys _ rs 0#64
          have hfs' : s'.fs = s.fs := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_fs _ rs 0#64
          have htrace' : s'.trace = s.trace := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_trace _ rs 0#64
          have hsa' : s'.sigActions = s.sigActions := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sa _ rs 0#64
          have hsas' : s'.sigAltStack = s.sigAltStack := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sas _ rs 0#64
          have hexcl' : s'.exclFails.length ≤ s.exclFails.length := by
            have heq_f : s'.exclFails = s.exclFails.tail := by
              dsimp only [s']; rw [heval_eq]; exact state_writeReg32_excl _ rs 0#64
            rw [heq_f, List.length_tail]; omega
          have hstep2 := machineRelProp_update_regs_excl_le
            (s := s.setMem (s.mem.writeBytes ea newBs)) (s' := s')
            hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1'
            (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sm _ rs 0#64)
            (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sp _ rs 0#64)
          rw [← Iris.ORA.assoc]
          exact hstep2)
        (fun h => execInstPure_userVaMapped _ h)
        (execInstPure_sigStateInv _ hrun')).trans ?_
      rw [ownFrag_op, ownFrag_op]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Iris.BIUpdate.mono
      exact pure_sep_intro_l ⟨hrun', hpc', hdit', hie'⟩ .rfl
    · -- Spurious failure (`s.exclWillFail = true`, `Ws := 1`)
      have hlen_pos : 0 < s.exclFails.length := by
        cases hf : s.exclFails with
        | nil => simp [CpuState.exclWillFail, hf] at hfail
        | cons _ _ => simp
      have hk_pos : 0 < k := by
        have hrel_ex : MachineRelProp s (fragExclFuel k) :=
          machineRelProp_mono hrel_b ⟨fragRegs rb • fragPtsTo ea (.own 1) oldBs, by
            rw [Iris.ORA.comm (x := fragExclFuel k), ← Iris.ORA.assoc]⟩
        have hle : s.exclFails.length ≤ k := hrel_ex.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k rfl
        omega
      have heval_eq :
          execInstPure (.stxr sz rel rs rn rt) s =
            ((s.stepExclOracle).writeReg .W32 rs 1#64).advancePC := by
        dsimp only [execInstPure]
        simp only [hsp_s, hrn, hal, hcw, hfail, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let s' := execInstPure (.stxr sz rel rs rn rt) s
      have hrun' : s'.status = .Running := by
        dsimp only [s']; rw [heval_eq]
        show ((s.stepExclOracle).writeReg .W32 rs 1#64).status = .Running
        rw [state_writeReg32_status]; exact hrun
      have hpc' : s'.pc = pc + 4#64 := by
        dsimp only [s']; rw [heval_eq]
        show ((s.stepExclOracle).writeReg .W32 rs 1#64).pc + 4#64 = pc + 4#64
        rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
      have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 1#64 := by
        dsimp only [s']
        rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg,
            MachineRegs.ofState_stepExclOracle, hrb]
      have hdit' : s'.dit = s.dit := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_dit _ rs 1#64
      have hie' : PdeltaFail (.pc pc :: instEffects s s' (.stxr sz rel rs rn rt)) :=
        pdelta_stxr hsp_s hrn hal hcw (by simp [hfail]) hdit hpdFail
      refine (stateInterp_ownFrag_bupd_update
        (b := fragRegs rb • (fragPtsTo ea (.own 1) oldBs • fragExclFuel k))
        (b' := fragRegs (rb.writeReg .W32 rs 1#64) • (fragPtsTo ea (.own 1) oldBs • fragExclFuel (k - 1)))
        (fun bf hrel => by
          have hrel_re : MachineRelProp s
              ((fragRegs rb • fragExclFuel k) • (fragPtsTo ea (.own 1) oldBs • bf)) := by
            rw [← cmra_pair13_frame]; exact hrel
          have hmem' : s'.mem = s.mem := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_mem _ rs 1#64
          have htpidr' : s'.tpidrEl0 = s.tpidrEl0 := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_tpidr _ rs 1#64
          have hbrks' : s'.brkStart = s.brkStart := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brkStart _ rs 1#64
          have hbrk' : s'.brk = s.brk := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brk _ rs 1#64
          have hphys' : s'.physMemAvail = s.physMemAvail := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_phys _ rs 1#64
          have hfs' : s'.fs = s.fs := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_fs _ rs 1#64
          have htrace' : s'.trace = s.trace := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_trace _ rs 1#64
          have hsa' : s'.sigActions = s.sigActions := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sa _ rs 1#64
          have hsas' : s'.sigAltStack = s.sigAltStack := by
            dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sas _ rs 1#64
          have hexcl' : s'.exclFails.length = s.exclFails.length - 1 := by
            have heq_f : s'.exclFails = s.exclFails.tail := by
              dsimp only [s']; rw [heval_eq]; exact state_writeReg32_excl _ rs 1#64
            rw [heq_f, List.length_tail]
          have hstep := machineRelProp_update_regs_excl_dec
            hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hlen_pos hexcl' hrel_re
            (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sm _ rs 1#64)
            (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sp _ rs 1#64)
          rw [cmra_pair13_frame]
          exact hstep)
        (fun h => execInstPure_userVaMapped _ h)
        (execInstPure_sigStateInv _ hrun')).trans ?_
      rw [ownFrag_op, ownFrag_op]
      simp only [↓reduceIte]
      apply Iris.BIUpdate.mono
      refine pure_sep_intro_l ⟨hrun', hpc', hdit', hie'⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l hk_pos .rfl)

private theorem instEffects_svc0 (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  unfold instEffects
  split <;> simp [instEffectsBase, nonDitDataVals]

private theorem canWrite_prefix' {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (h : m.canWrite addr n = true) : m.canWrite addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem allPerm_prefix' {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (h : m.allPerm p addr n = true) : m.allPerm p addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Mem.allPerm, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem allMetaReadable_prefix' {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (h : m.allMetaReadable addr n = true) : m.allMetaReadable addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Mem.allMetaReadable, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem canRead_prefix' {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (h : m.canRead addr n = true) : m.canRead addr k = true := by
  simp only [Mem.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨allPerm_prefix' hle h.1, allMetaReadable_prefix' hle h.2⟩

private theorem readBytes_take_of_le' (m : Memory) :
    ∀ (addr : BitVec 64) (k m0 : Nat), k ≤ m0 → m.readBytes addr k = (m.readBytes addr m0).take k
  | _, 0, _, _ => rfl
  | _, _ + 1, 0, h => by omega
  | addr, k + 1, m0 + 1, h =>
    congrArg (m.read8 addr :: ·) (readBytes_take_of_le' m (addr + 1#64) k m0 (by omega))

private theorem freeDynamicFds_setFd_zero' (fs : FsState) (e : Option FdEntry) :
    freeDynamicFds (fs.setFd 0#64 e) = freeDynamicFds fs := by
  unfold freeDynamicFds
  apply List.countP_congr
  intro i hi
  have hlt : i < FsState.maxOpenFds - 3 := List.mem_range.mp hi
  have hne : BitVec.ofNat 64 (i + 3) ≠ 0#64 := by
    intro heq
    have hval : (BitVec.ofNat 64 (i + 3)).toNat = (0#64).toNat :=
      congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, FsState.maxOpenFds] at hlt hval
    omega
  simp [FsState.setFd, hne]

private theorem ofNat64_slt_zero_false (k : Nat) (hk : k ≤ MAX_RW_COUNT) :
    (BitVec.ofNat 64 k).slt 0#64 = false := by
  have hmax : MAX_RW_COUNT < 2 ^ 63 := by decide
  have hlt64 : k < 2 ^ 64 := by omega
  have htoNat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have htoInt : (BitVec.ofNat 64 k).toInt = (k : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, htoNat]
    simp [show 2 * k < 2 ^ 64 by omega]
  simp only [BitVec.slt, decide_eq_false_iff_not, htoInt, BitVec.toInt_zero]
  omega

/-- Traced `SYS_write` (`64`) on `stdout` (`W0 = 1`), clamped to `MAX_RW_COUNT`, over any
    `EffFragStep` accepting `delta`. -/
theorem step_sys_write_stdout_clamped_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Iris.DFrac} {bs outBytes : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd :
      let n := min bs.length MAX_RW_COUNT
      Pdelta
        (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if n > 0 then [.memRead rb.x1 n] else []) ++
           [.syscall (.write 1#32 (some (bs.take n)) (BitVec.ofNat 64 n))])))
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
         ownFrag (fragPtsTo rb.x1 dq bs) ∗
         ownFrag (fragStdout (outBytes ++ bs.take n)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro n
  let delta : List Effect :=
    .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
      ((if n > 0 then [.memRead rb.x1 n] else []) ++
       [.syscall (.write 1#32 (some (bs.take n)) (BitVec.ofNat 64 n))])
  have h := step_exec_det_svc_eff_frag_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
       ownFrag (fragPtsTo rb.x1 dq bs) ∗
       ownFrag (fragStdout (outBytes ++ bs.take n)))))
    halign heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc _
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsTo rb.x1 dq bs • fragStdout outBytes))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans ?_
    refine pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_pts_op : MachineRelProp s (fragPtsTo rb.x1 dq bs • fragStdout outBytes) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    obtain ⟨hlen_u64, hcanRead, hreadBytes, _⟩ := canRead_and_readBytes_of_fragPtsTo hr_pts_op
    have hva_le : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT := by
      rw [hlen]
      cases bs with
      | nil => have h0 := hzero rfl; simp only [List.length_nil]; omega
      | cons _ _ => exact va_bound_of_canRead hva (by simp) hlen_u64 hcanRead
    have hn_le : n ≤ bs.length := Nat.min_le_left _ _
    have hn_max : n ≤ MAX_RW_COUNT := Nat.min_le_right _ _
    have hcr_n : s.mem.canRead rb.x1 n = true := canRead_prefix' hn_le hcanRead
    have hrb_n : s.mem.readBytes rb.x1 n = bs.take n := by
      rw [readBytes_take_of_le' s.mem rb.x1 n bs.length hn_le, hreadBytes]
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = 1#32 := by
      change (s.readReg64 Reg.x0).truncate 32 = 1#32
      rw [hx0]; exact hfd
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    have hopen : s.fs.isStdioClosed 1#64 = false :=
      (machineRelProp_mono hr_pts_op ⟨_, Iris.ORA.comm⟩).2.2.2.2.2.2.2.2.2.2.1.1
    have hfd1 : ∃ d : FdEntry, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true :=
      (machineRelProp_mono hr_pts_op ⟨_, Iris.ORA.comm⟩).2.2.2.2.2.2.2.2.2.2.1.2.1
    let s_post := ((s.appendTrace (TraceEvent.ofBytes .stdout (bs.take n))).writeReg64
      Reg.x0 (BitVec.ofNat 64 n)).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execWrite s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_post := by
        rw [hd.mp hsRaw]
        unfold execWrite AsmCore.execWrite
        dsimp only
        obtain ⟨d1, hfd1_eq, hdk1, hdw1⟩ := hfd1
        dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hopen hfd1_eq
        rw [hx0_32, hx1, hx2]
        have hgt : decide (rb.x1.toNat + rb.x2.toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
          decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
        have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
        simp only [show ((1#32 : BitVec 32).slt 0#32) = false from rfl,
          show ((1#32 : BitVec 32).zeroExtend 64) = 1#64 from rfl,
          hfd1_eq, hdk1, hst, hdw1, hopen, beq_self_eq_true, Bool.true_or, Bool.true_and,
          Bool.not_true, hgt, Bool.false_eq_true, ↓reduceIte]
        by_cases hc0 : (rb.x2 == 0#64) = true
        · have hx2_eq : rb.x2 = 0#64 := eq_of_beq hc0
          have hbs0 : bs.length = 0 := by rw [← hlen, hx2_eq]; rfl
          have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hbs0
          subst hbs_nil
          simp [hc0, s_post, n, CpuState.appendTrace, TraceEvent.ofBytes, AsmCore.SyscallResult.retVal]
          rfl
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte, hlen, hcr_n, hrb_n,
            OutputStream.ofFd, s_post, n, AsmCore.SyscallResult.retVal]
          rfl
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    have hinstEff :
        .pc pc :: instEffects s s_post (.system false 0#16) = delta := by
      have hgt : decide (rb.x1.toNat + rb.x2.toNat > USER_VA_LIMIT) = false :=
        decide_eq_false (by omega)
      have hret_eq : s_post.readReg64 Reg.x0 = BitVec.ofNat 64 n := by
        simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.write, RegFile.read]
      have hret_toNat : (BitVec.ofNat 64 n).toNat = n := by
        have hlt : n < 2 ^ 64 := by
          have : MAX_RW_COUNT < 2 ^ 64 := by decide
          omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hret_slt : (BitVec.ofNat 64 n).slt 0#64 = false :=
        ofNat64_slt_zero_false n hn_max
      have hpost_run : s_post.status = .Running := hrun
      have hnr_nat : rb.x8.toNat = 64 := by rw [hnr]; rfl
      have hreadBuf : readLogicalWriteBuf s.mem rb.x1 rb.x2 = some (bs.take n) := by
        unfold readLogicalWriteBuf AsmCore.readLogicalWriteBuf
        rw [hgt]
        simp only [Bool.false_eq_true, ↓reduceIte, hlen]
        change (if s.mem.canRead rb.x1 n then some (s.mem.readBytes rb.x1 n) else none) = some (bs.take n)
        simp only [hcr_n, hrb_n, ↓reduceIte]
      simp only [instEffects_svc0,
        linuxSvcEffects, hpost_run, hx8, hx0, hx0_32, hx1, hx2, hret_eq, hnr_nat,
        hreadBuf, hret_slt, hret_toNat, delta]
      by_cases hpos : n > 0
      · simp [hpos]
      · simp [hpos]
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb • (fragPtsTo rb.x1 dq bs • fragStdout outBytes))
      (b' := fragRegs { rb with x0 := BitVec.ofNat 64 n } •
        (fragPtsTo rb.x1 dq bs • fragStdout (outBytes ++ bs.take n))) (fun bf hrel => by
        rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se,
          hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
          (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_r)
        obtain ⟨hbf_so, hso_open, hso_fd, hso_eq⟩ := exclOptRel_op_some_frame_none
          (show ExclOptRel (StdoutViewRel s.os bf.stderr)
            ((fragStdout outBytes).stdout • bf.stdout) from hr_so)
        refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, ?_, ?_, ?_, hr_fs, hr_vas,
          hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
            ((fragRegs { rb with x0 := BitVec.ofNat 64 n }).regs • bf.regs)
          rw [hbf_r]
          show MachineRegs.ofState s_post = { rb with x0 := BitVec.ofNat 64 n }
          simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
          have htr : MachineRegs.ofState (s.appendTrace (TraceEvent.ofBytes .stdout (bs.take n))) =
              MachineRegs.ofState s := rfl
          rw [htr, hrb]; rfl
        · show ExclOptRel (StdinViewRel s_post.os ((fragStdout (outBytes ++ bs.take n)).stdout • bf.stdout)) bf.stdin
          change ExclOptRel (StdinViewRel s.os ((fragStdout outBytes).stdout • bf.stdout)) bf.stdin at hr_si
          cases hbfi : bf.stdin with
          | none => trivial
          | some e =>
            rw [hbfi] at hr_si
            cases e with
            | invalid => exact False.elim hr_si
            | excl w =>
              rcases w with ⟨w⟩
              cases w with
              | interactive _ _ _ _ _ _ => exact hr_si
              | batch _ => refine ⟨(fun evs hch => by rw [hbf_so] at hch; cases hch), hr_si.2⟩
        · show ExclOptRel (StdoutViewRel s_post.os bf.stderr)
            ((fragStdout (outBytes ++ bs.take n)).stdout • bf.stdout)
          rw [hbf_so]
          refine ⟨hso_open, hso_fd, ?_⟩
          show ProcessOutcome.traceStreamBytes .stdout (s.os.trace ++ TraceEvent.ofBytes .stdout (bs.take n)) =
            outBytes ++ bs.take n
          rw [traceStreamBytes_append, hso_eq, traceStreamBytes_ofBytes_self]
        · show ExclOptRel (StderrViewRel s_post.os) bf.stderr
          change ExclOptRel (StderrViewRel s.os) bf.stderr at hr_se
          cases hbfe : bf.stderr with
          | none => trivial
          | some e =>
            rw [hbfe] at hr_se
            cases e with
            | invalid => exact False.elim hr_se
            | excl w =>
              rcases w with ⟨w⟩
              cases w with
              | inChannel => trivial
              | batch _ =>
                refine ⟨hr_se.1, hr_se.2.1, ?_⟩
                show ProcessOutcome.traceStreamBytes .stderr (s.os.trace ++ TraceEvent.ofBytes .stdout (bs.take n)) = _
                rw [traceStreamBytes_append, traceStreamBytes_ofBytes_ne rfl, List.append_nil]
                exact hr_se.2.2)
      (fun h => h)
      (fun h => h)).trans ?_
    rw [ownFrag_op, ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun,
      by simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.appendTrace, hpc],
      rfl, by rw [hinstEff]; exact hpd⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced `SYS_write` (`64`) on `stdout` (`W0 = 1`) over any `EffFragStep` accepting `delta`. -/
theorem step_sys_write_stdout_eff_frag {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs outBytes : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta
      (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
        ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
         [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))])))
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 bs.length }) ∗
         ownFrag (fragPtsTo rb.x1 dq bs) ∗
         ownFrag (fragStdout (outBytes ++ bs)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  have hn_eq : min bs.length MAX_RW_COUNT = bs.length := Nat.min_eq_left hmax
  have hcl := step_sys_write_stdout_clamped_eff_frag (onExit := onExit) (pc := pc) (rb := rb)
    (dq := dq) (bs := bs) (outBytes := outBytes) halign hnr hfd hlen heff
    (by dsimp only; rw [hn_eq, List.take_length]; exact hpd) hzero
  dsimp only at hcl
  rwa [hn_eq, List.take_length] at hcl

/-- Traced `SYS_read` (`63`) on `stdin` (`W0 = 0`), clamped to `MAX_RW_COUNT`, over
    `fragPtsToUninit rb.x1 rb.x2.toNat` and any `EffFragStep`. -/
theorem step_sys_read_stdin_clamped_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd :
      let n := min rb.x2.toNat MAX_RW_COUNT
      let chunk := rem.take n
      Pdelta
        (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if chunk.length > 0 then [.memWrite rb.x1 chunk.length] else []) ++
           [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length))])))
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
         ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
         ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
         ownFrag (fragStdin (rem.drop n)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro n chunk
  let delta : List Effect :=
    .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
      ((if chunk.length > 0 then [.memWrite rb.x1 chunk.length] else []) ++
       [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length))])
  have h := step_exec_det_svc_eff_frag_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗
      ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
      ownFrag (fragStdin rem)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
       ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
       ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
       ownFrag (fragStdin (rem.drop n)))))
    halign heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc _
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsToUninit rb.x1 rb.x2.toNat • fragStdin rem))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans ?_
    refine pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_uninit_op : MachineRelProp s (fragPtsToUninit rb.x1 rb.x2.toNat • fragStdin rem) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    obtain ⟨hlen_u64, hcw_full⟩ := canWrite_of_fragPtsToUninit hr_uninit_op
    have hva_le : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT := by
      by_cases hc0 : rb.x2 = 0#64
      · have h0 := hzero hc0; rw [hc0]; simp only [BitVec.toNat_ofNat]; omega
      · have hpos : 0 < rb.x2.toNat := by
          apply Nat.pos_of_ne_zero; intro hz; exact hc0 (BitVec.eq_of_toNat_eq hz)
        exact va_bound_of_canWrite hva hpos hlen_u64 hcw_full
    have hr_stdin : MachineRelProp s (fragStdin rem) :=
      machineRelProp_mono hr_uninit_op ⟨_, Iris.ORA.comm⟩
    obtain ⟨hstd0, pos, hfd0, hposEq, hq, hdrop_pos⟩ :
        s.fs.stdioClosed = 0#3 ∧ ∃ pos : Nat, s.fs.fds 0#64 = some (stdioStdinFd pos) ∧
          s.fs.stdinPos = pos ∧ s.fs.stdinQueue = [] ∧ s.fs.stdin.drop pos = rem :=
      hr_stdin.2.2.2.2.2.2.2.2.2.1.2
    have hchunk_le : chunk.length ≤ rb.x2.toNat := by
      simp only [chunk, n, List.length_take]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    have hchunk_max : chunk.length ≤ MAX_RW_COUNT := by
      simp only [chunk, n, List.length_take]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    have hcw_chunk : s.mem.canWrite rb.x1 chunk.length = true :=
      canWrite_prefix' hchunk_le hcw_full
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = 0#32 := by
      change (s.readReg64 Reg.x0).truncate 32 = 0#32
      rw [hx0]; exact hfd
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    have hsplit_uninit :
        fragPtsToUninit rb.x1 rb.x2.toNat =
          fragPtsToUninit rb.x1 chunk.length •
            fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) := by
      have hsum : chunk.length + (rb.x2.toNat - chunk.length) = rb.x2.toNat :=
        Nat.add_sub_of_le hchunk_le
      rw [← fragPtsToUninit_add (by omega), hsum]
    rw [hsplit_uninit]
    let remUninit := fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)
    by_cases hempty : (rem.isEmpty && decide (n > 0)) = true
    · have hremNil : rem = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp hempty).1
      have hchunkNil : chunk = [] := by simp [chunk, hremNil]
      let s_post := (s.writeReg64 Reg.x0 0#64).advancePC
      have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
        intro sRaw hsRaw
        have hd : Syscall.standard s sRaw ↔ sRaw = execRead s := by
          unfold Syscall.standard Syscall.dispatch
          rw [hx8, hnr]; rfl
        have hsRaw_eq : sRaw = s_post := by
          rw [hd.mp hsRaw]
          unfold execRead AsmCore.execRead AsmCore.execReadCommon
          dsimp only
          dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hfd0 hposEq hq hdrop_pos
          rw [hx0_32, hx1, hx2]
          have hfd_zero : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := rfl
          have hcond2 : ((0#32 : BitVec 32).slt 0#32) = false := rfl
          have hcw0 : s.mem.canWrite rb.x1 0 = true := rfl
          rw [hcond2, hfd_zero, hfd0]
          have hdir : (FdKind.stdio == FdKind.localDir) = false := rfl
          have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
          have hlf : (FdKind.stdio == FdKind.localFile) = false := rfl
          have hgt : decide (rb.x1.toNat + rb.x2.toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
            decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
          simp only [stdioStdinFd, FdAccessMode.canRead, hdir, hst, hlf, hgt, hposEq,
            hdrop_pos, hempty, hq, hcw0, Bool.true_and, Bool.or_true, Bool.not_false,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, s_post, n, AsmCore.SyscallResult.retVal]
          rfl
        rw [hsRaw_eq]
        exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
      have hinstEff :
          .pc pc :: instEffects s s_post (.system false 0#16) = delta := by
        have hret_eq : s_post.readReg64 Reg.x0 = 0#64 := by
          simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
            RegFile.write, RegFile.read]
        have hpost_run : s_post.status = .Running := hrun
        have hnr_nat : rb.x8.toNat = 63 := by rw [hnr]; rfl
        simp only [instEffects_svc0, linuxSvcEffects, hpost_run, hx8, hx0, hx0_32, hx1, hx2,
          hret_eq, hnr_nat, delta, hchunkNil]
        rfl
      refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
      refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
        (b := fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem))
        (b' := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
          (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) (fun bf hrel => by
          have hreassoc1 :
              (fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem)) • bf =
                fragPtsToUninit rb.x1 chunk.length •
                  (fragRegs rb • (remUninit • (fragStdin rem • bf))) := by
            simp only [Iris.ORA.assoc]
            rw [Iris.ORA.comm (x := fragRegs rb) (y := fragPtsToUninit rb.x1 chunk.length)]
          rw [hreassoc1] at hrel
          have hmem_upd := machineRelProp_setMem_writeBytes_uninit (s := s) (ea := rb.x1)
            (newBs := chunk) (bf := fragRegs rb • (remUninit • (fragStdin rem • bf))) hrel
          have hreassoc2 :
              (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
                (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) • bf =
                fragPtsTo rb.x1 (.own 1) chunk •
                  (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
                    (remUninit • (fragStdin (rem.drop n) • bf))) := by
            simp only [Iris.ORA.assoc]
            rw [Iris.ORA.comm (x := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length })
              (y := fragPtsTo rb.x1 (.own 1) chunk)]
          rw [hreassoc2]
          rw [hchunkNil, hremNil] at hmem_upd ⊢
          have hs_mem : s.setMem (s.mem.writeBytes rb.x1 []) = s := by cases s; rfl
          rw [hs_mem] at hmem_upd
          rcases hmem_upd with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so,
            hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          have hregs_eq :
              (fragPtsTo rb.x1 (.own 1) [] •
                (fragRegs rb • (remUninit • (fragStdin [] • bf)))).regs =
              (fragRegs rb).regs • bf.regs := rfl
          rw [hregs_eq] at hr_r
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none hr_r
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, ?_, hr_so, hr_se, hr_fs, hr_vas,
            hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 [].length }).regs • bf.regs)
            rw [hbf_r]
            simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl
          · rw [List.drop_nil]; exact hr_si)
        (fun h => evalSvcRel_standard_userVaMapped (evalSvcRel_standard_of_det hdet) h)
        (fun h => h)).trans ?_
      rw [ownFrag_op, ownFrag_op, ownFrag_op]
      apply Iris.BIUpdate.mono
      refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
      refine pure_sep_intro_l ⟨hrun,
        by simp [s_post, CpuState.advancePC, CpuState.writeReg64, hpc],
        rfl, by rw [hinstEff]; exact hpd⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)
    · let s1 := s.setMem (s.mem.writeBytes rb.x1 chunk)
      let s_post := ((((s1.setFs ({ s1.fs with stdinPos := pos + chunk.length }.setFd 0#64
        (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk)).writeReg64
        Reg.x0 (BitVec.ofNat 64 chunk.length))).advancePC
      have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
        intro sRaw hsRaw
        have hd : Syscall.standard s sRaw ↔ sRaw = execRead s := by
          unfold Syscall.standard Syscall.dispatch
          rw [hx8, hnr]; rfl
        have hsRaw_eq : sRaw = s_post := by
          rw [hd.mp hsRaw]
          unfold execRead AsmCore.execRead AsmCore.execReadCommon
          dsimp only
          dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hfd0 hposEq hdrop_pos
          rw [hx0_32, hx1, hx2]
          have hfd_zero : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := rfl
          have hcond2 : ((0#32 : BitVec 32).slt 0#32) = false := rfl
          rw [hcond2, hfd_zero, hfd0]
          have hdir : (FdKind.stdio == FdKind.localDir) = false := rfl
          have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
          have hlf : (FdKind.stdio == FdKind.localFile) = false := rfl
          have hgt : decide (rb.x1.toNat + rb.x2.toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
            decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
          have hempty' : (rem.isEmpty && decide (min rb.x2.toNat MAX_RW_COUNT > 0)) = false :=
            Bool.eq_false_iff.mpr hempty
          simp only [stdioStdinFd, FdAccessMode.canRead, hdir, hst, hlf, hgt, hposEq,
            Bool.true_and, Bool.or_true, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, hdrop_pos, hempty']
          simp only [hcw_chunk, ↓reduceIte, s_post, s1, chunk, n, stdioStdinFd,
            AsmCore.SyscallResult.retVal]
          rfl
        rw [hsRaw_eq]
        exact wrapSvcState_eq_of_preserves_frozen (fun a hf => writeBytes_preserves_frozen hcw_chunk a hf) rfl
      have hinstEff :
          .pc pc :: instEffects s s_post (.system false 0#16) = delta := by
        have hret_eq : s_post.readReg64 Reg.x0 = BitVec.ofNat 64 chunk.length := by
          simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
            RegFile.write, RegFile.read]
        have hret_toNat : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := by
          have hlt : chunk.length < 2 ^ 64 := by
            have : MAX_RW_COUNT < 2 ^ 64 := by decide
            omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        have hret_slt : (BitVec.ofNat 64 chunk.length).slt 0#64 = false :=
          ofNat64_slt_zero_false chunk.length hchunk_max
        have hpost_run : s_post.status = .Running := hrun
        have hnr_nat : rb.x8.toNat = 63 := by rw [hnr]; rfl
        simp only [instEffects_svc0,
          linuxSvcEffects, hpost_run, hx8, hx0, hx0_32, hx1, hx2, hret_eq, hnr_nat,
          hret_slt, hret_toNat, delta]
        by_cases hpos : chunk.length > 0
        · simp [hpos]
        · simp [hpos]
      refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
      refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
        (b := fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem))
        (b' := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
          (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) (fun bf hrel => by
          have hreassoc1 :
              (fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem)) • bf =
                fragPtsToUninit rb.x1 chunk.length •
                  (fragRegs rb • (remUninit • (fragStdin rem • bf))) := by
            simp only [Iris.ORA.assoc]
            rw [Iris.ORA.comm (x := fragRegs rb) (y := fragPtsToUninit rb.x1 chunk.length)]
          rw [hreassoc1] at hrel
          have hmem_upd := machineRelProp_setMem_writeBytes_uninit (s := s) (ea := rb.x1)
            (newBs := chunk) (bf := fragRegs rb • (remUninit • (fragStdin rem • bf))) hrel
          have hreassoc2 :
              (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
                (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) • bf =
                fragPtsTo rb.x1 (.own 1) chunk •
                  (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
                    (remUninit • (fragStdin (rem.drop n) • bf))) := by
            simp only [Iris.ORA.assoc]
            rw [Iris.ORA.comm (x := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length })
              (y := fragPtsTo rb.x1 (.own 1) chunk)]
          rw [hreassoc2]
          rcases hmem_upd with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so,
            hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          have hregs_eq :
              (fragPtsTo rb.x1 (.own 1) chunk •
                (fragRegs rb • (remUninit • (fragStdin rem • bf)))).regs =
              (fragRegs rb).regs • bf.regs := rfl
          rw [hregs_eq] at hr_r
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none hr_r
          have hsi_eq :
              (fragPtsTo rb.x1 (.own 1) chunk •
                (fragRegs rb • (remUninit • (fragStdin rem • bf)))).stdin =
              (fragStdin rem).stdin • bf.stdin := rfl
          rw [hsi_eq] at hr_si
          obtain ⟨hbf_si, hnoCh, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (StdinViewRel s1.os bf.stdout) ((fragStdin rem).stdin • bf.stdin) from hr_si)
          have hts : ∀ st : OutputStream,
              ProcessOutcome.traceStreamBytes st (s1.trace ++ TraceEvent.ofStdinBytes chunk) =
                ProcessOutcome.traceStreamBytes st s1.trace := fun st => by
            have hnil : ProcessOutcome.traceStreamBytes st (TraceEvent.ofStdinBytes chunk) = [] := by
              induction chunk with
              | nil => rfl
              | cons _ _ ih => exact ih
            unfold ProcessOutcome.traceStreamBytes at hnil ⊢
            rw [List.filterMap_append, hnil, List.append_nil]
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ?_, ?_, ?_, ?_, ?_, hr_fs, hr_vas,
            hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }).regs • bf.regs)
            rw [hbf_r]
            show MachineRegs.ofState s_post = { rb with x0 := BitVec.ofNat 64 chunk.length }
            simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
            have hs1_r : MachineRegs.ofState (((s1.setFs ({ s1.fs with stdinPos := pos + chunk.length }.setFd 0#64
                (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk))) = MachineRegs.ofState s := rfl
            rw [hs1_r, hrb]; rfl
          · intro fd x hfd_x
            obtain ⟨hne0, hdq_x, entry, hag_x, hsfd⟩ := hr_f fd x hfd_x
            refine ⟨hne0, hdq_x, entry, hag_x, ?_⟩
            show ({ s1.fs with stdinPos := pos + chunk.length }.setFd 0#64
              (some (stdioStdinFd (pos + chunk.length)))).fds fd = some entry
            have hbeq_f : (fd == 0#64) = false := Bool.eq_false_iff.mpr fun h => hne0 (eq_of_beq h)
            simp only [FsState.setFd, hbeq_f]
            exact hsfd
          · exact (freeDynamicFds_setFd_zero' { s1.fs with stdinPos := pos + chunk.length }
              (some (stdioStdinFd (pos + chunk.length)))).symm ▸ hr_fc
          · show ExclOptRel (StdinViewRel s_post.os bf.stdout)
              ((fragStdin (rem.drop n)).stdin • bf.stdin)
            rw [hbf_si]
            refine ⟨hnoCh, hstd0, pos + chunk.length, rfl, rfl, hq, ?_⟩
            show s.fs.stdin.drop (pos + chunk.length) = rem.drop n
            rw [← List.drop_drop, hdrop_pos]
            simp only [chunk, List.length_take]
            by_cases hle : n ≤ rem.length
            · rw [Nat.min_eq_left hle]
            · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_of_length_le (by omega)]
          · show ExclOptRel (StdoutViewRel s_post.os bf.stderr) bf.stdout
            change ExclOptRel (StdoutViewRel s1.os bf.stderr) bf.stdout at hr_so
            cases hbfo : bf.stdout with
            | none => trivial
            | some e =>
              rw [hbfo] at hr_so
              cases e with
              | invalid => exact False.elim hr_so
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | batch _ =>
                  refine ⟨hr_so.1, ?_, ?_⟩
                  · obtain ⟨d1, hget1, hk1, ha1⟩ := hr_so.2.1
                    exact ⟨d1, hget1, hk1, ha1⟩
                  · show ProcessOutcome.traceStreamBytes .stdout (s1.trace ++ TraceEvent.ofStdinBytes chunk) = _
                    rw [hts .stdout]; exact hr_so.2.2
                | channel evs => exact False.elim (hnoCh evs hbfo)
          · show ExclOptRel (StderrViewRel s_post.os) bf.stderr
            change ExclOptRel (StderrViewRel s1.os) bf.stderr at hr_se
            cases hbfe : bf.stderr with
            | none => trivial
            | some e =>
              rw [hbfe] at hr_se
              cases e with
              | invalid => exact False.elim hr_se
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | inChannel => trivial
                | batch _ =>
                  refine ⟨hr_se.1, ?_, ?_⟩
                  · obtain ⟨d2, hget2, hk2, ha2⟩ := hr_se.2.1
                    exact ⟨d2, hget2, hk2, ha2⟩
                  · show ProcessOutcome.traceStreamBytes .stderr (s1.trace ++ TraceEvent.ofStdinBytes chunk) = _
                    rw [hts .stderr]; exact hr_se.2.2)
        (fun h => evalSvcRel_standard_userVaMapped (evalSvcRel_standard_of_det hdet) h)
        (fun h => h)).trans ?_
      rw [ownFrag_op, ownFrag_op, ownFrag_op]
      apply Iris.BIUpdate.mono
      refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
      refine pure_sep_intro_l ⟨hrun,
        by simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.appendTrace, CpuState.setFs, s1, CpuState.setMem, hpc],
        rfl, by rw [hinstEff]; exact hpd⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced `SYS_read` (`63`) on `stdin` (`W0 = 0`) over `fragPtsToUninit rb.x1 rb.x2.toNat` and any
    `EffFragStep`. -/
theorem step_sys_read_stdin_eff_frag {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta
      (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
        ((if (rem.take rb.x2.toNat).length > 0 then [.memWrite rb.x1 (rem.take rb.x2.toNat).length] else []) ++
         [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 (rem.take rb.x2.toNat).length))])))
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
         ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
         ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
         ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro chunk
  have hmin_eq : min rb.x2.toNat MAX_RW_COUNT = rb.x2.toNat := Nat.min_eq_left hmax
  have hcl := step_sys_read_stdin_clamped_eff_frag (onExit := onExit) (pc := pc) (rb := rb)
    (rem := rem) halign hnr hfd heff
    (by dsimp only; rw [hmin_eq]; exact hpd) hzero
  dsimp only at hcl
  rwa [hmin_eq] at hcl

/-- Traced `SYS_read` (`63`) on `stdin` (`W0 = 0`) over initialized writable buffer `fragPtsTo`
    and any `EffFragStep`. -/
theorem step_sys_read_stdin_ptsTo_eff_frag {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta
      (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
        ((if (rem.take rb.x2.toNat).length > 0 then [.memWrite rb.x1 (rem.take rb.x2.toNat).length] else []) ++
         [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 (rem.take rb.x2.toNat).length))])))
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
         ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
         ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
         ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro chunk
  have huninit :
      ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ⊢ |==> ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full rb.x1 oldBs
  have hinner :
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ⊢
      iprop(|==> (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem))) := by
    have h1 :
        iprop(ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ⊢
        iprop(|==> (ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem))) :=
      (Iris.BI.sep_mono huninit .rfl).trans Iris.BIUpdate.frame_right
    exact (Iris.BI.sep_mono .rfl h1).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  have hstep := step_sys_read_stdin_eff_frag (onExit := onExit) (pc := pc) (rb := rb) (rem := rem)
    halign hnr hfd heff hpd hmax hzero
  have hlift :
      iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ∗
        ((ownEffFrag fPost ∗
          (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
           ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
           ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
           ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      iprop(|==> (ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)) ∗
        ((ownEffFrag fPost ∗
          (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
           ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
           ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
           ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64)))) := by
    have hmid :
        iprop((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ∗
          ((ownEffFrag fPost ∗
            (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
             ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
             ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
             ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
        iprop(|==> ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)) ∗
          ((ownEffFrag fPost ∗
            (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
             ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
             ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
             ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64)))) :=
      (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
    have hmid2 :
        iprop(ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ∗
            ((ownEffFrag fPost ∗
              (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
               ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
               ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
               ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64)))) ⊢
        iprop(|==> (ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)) ∗
            ((ownEffFrag fPost ∗
              (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
               ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
               ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
               ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))))) :=
      (Iris.BI.sep_mono .rfl hmid).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    exact (Iris.BI.sep_mono .rfl hmid2).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  exact hlift.trans ((Iris.BIUpdate.mono hstep).trans bupd_execAtEffRaw)

/-- Traced `SYS_set_tid_address` (`96`), `SYS_getpid` (`172`), and `SYS_gettid` (`178`) returning
    `SIM_TID = 1` in `X0` over any `EffFragStep`. -/
theorem step_sys_tid_eff_frag {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SET_TID_ADDRESS ∨ rb.x8 = SYS_GETPID ∨ rb.x8 = SYS_GETTID)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta
      [.pc pc, .svcObs rb.x8 (if rb.x8 = SYS_SET_TID_ADDRESS then [rb.x0, SIM_TID] else [SIM_TID])]) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      ownFrag (fragRegs rb) ∗
      ((ownEffFrag fPost ∗
        ownFrag (fragRegs { rb with x0 := SIM_TID })) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  let delta : List Effect :=
    [.pc pc, .svcObs rb.x8 (if rb.x8 = SYS_SET_TID_ADDRESS then [rb.x0, SIM_TID] else [SIM_TID])]
  have h := step_exec_det_svc_eff_frag_raw (onExit := onExit) (pc := pc)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ ownFrag (fragRegs { rb with x0 := SIM_TID })))
    halign heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc _
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s (fragRegs rb))).trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    let s_post := (s.writeReg64 Reg.x0 SIM_TID).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hsRaw_eq : sRaw = s_post := by
        unfold Syscall.standard Syscall.dispatch at hsRaw
        rcases hnr with h | h | h <;> (rw [hx8, h] at hsRaw; exact hsRaw)
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    have hinstEff :
        .pc pc :: instEffects s s_post (.system false 0#16) = delta := by
      have hpost_run : s_post.status = .Running := hrun
      have hret_eq : s_post.readReg64 Reg.x0 = SIM_TID := by
        simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.write, RegFile.read]
      rcases hnr with h | h | h
      · have hnr_nat : SYS_SET_TID_ADDRESS.toNat = 96 := rfl
        simp only [instEffects_svc0, linuxSvcEffects, hpost_run, hx8, hx0, hret_eq, delta, h,
          hnr_nat, ↓reduceIte]
      · have hnr_nat : rb.x8.toNat = 172 := by rw [h]; rfl
        have hne : rb.x8 ≠ SYS_SET_TID_ADDRESS := by rw [h]; decide
        simp only [instEffects_svc0, linuxSvcEffects, hpost_run, hx8, hret_eq, hnr_nat,
          delta, hne, ↓reduceIte]
      · have hnr_nat : rb.x8.toNat = 178 := by rw [h]; rfl
        have hne : rb.x8 ≠ SYS_SET_TID_ADDRESS := by rw [h]; decide
        simp only [instEffects_svc0, linuxSvcEffects, hpost_run, hx8, hret_eq, hnr_nat,
          delta, hne, ↓reduceIte]
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb) (b' := fragRegs { rb with x0 := SIM_TID }) (fun bf hrel => by
        refine machineRelProp_update_regs (s := s) (s' := s_post) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
        simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl)
      (fun h => h)
      (fun h => h)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun,
      by simp [s_post, CpuState.advancePC, CpuState.writeReg64, hpc],
      rfl, by rw [hinstEff]; exact hpd⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- General traced `SYS_exit` (`93`) and `SYS_exit_group` (`94`) rule parameterized by any
    `EffExitObsRaw fObs Pobs`, extracting `Pobs eff` for the trace prefix before termination and
    appending `[.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit rb.x0)]`. -/
theorem step_sys_exit_eff_obs {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fObs : EffFrag} {Pobs : List Effect → Prop}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hobs : EffExitObsRaw fObs Pobs)
    (hexit : ∀ (fs : FsState) (eff : List Effect), fs.entries = entries → Pobs eff →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }
        (eff ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit (rb.x0 &&& 0xff#64))])) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fObs ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dq entries)) ⊢
      ExecAtEffRaw onExit pc := by
  let fAll : MachineFrag :=
    fragCodeAt pc (leBytes32 svc0WordEff) •
      (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)))
  have hpack :
      iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
        ownEffFrag fObs ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dq entries)) ⊢
      iprop(ownFrag fAll ∗ ownEffFrag fObs) := by
    dsimp only [fAll]
    rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_symm
  have hexit_step : ∀ (s : State) (eff0 : List Effect),
      s.status = .Running → s.pc = pc → MachineRelProp s fAll → Pobs eff0 →
      ∀ s', Step Program.pureMem s s' →
        ∃ code, s'.status = .Exited code ∧
          onExit (ProcessOutcome.ofState code s') (eff0 ++ stepEffects Program.pureMem s s') := by
    intro s eff0 hrun hpc hrel hpobs s' hstep
    have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
      machineRelProp_mono hrel ⟨_, rfl⟩
    have hrest1 : MachineRelProp s (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries))) :=
      machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
    have hrb : MachineRegs.ofState s = rb :=
      (exclOptRel_op_some_frame_none hrest1.1).2
    have hrest2 : MachineRelProp s (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)) :=
      machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
    have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
      (exclOptRel_op_some_frame_none (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries) |> fun _ => hrest2.2.2.2.2.2.2.2.2.2.2.1)).2.2.2
    have hrest3 : MachineRelProp s (fragStderr errBytes • fragFsEntries dq entries) :=
      machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
    have herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes :=
      (exclOptRel_op_some_frame_none hrest3.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
    have hrest4 : MachineRelProp s (fragFsEntries dq entries) :=
      machineRelProp_mono hrest3 ⟨_, Iris.ORA.comm⟩
    have hent : s.fs.entries = entries := by
      rcases hrest4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _, _, _⟩
      have heq : (⟨entries⟩ : DiscreteVal (FsPath → Option FsEntry)) = ⟨s.fs.entries⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hr_fs4.2)
      cases heq; rfl
    have hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16) := by
      rw [hpc]
      exact fetchMem_of_fragCodeAt_word (bf := Iris.UORA.unit) halign decode_svc0Word (by
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact hr_code)
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    have hstd : ∀ sRaw, Syscall.standard s sRaw → sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := by
      intro sRaw hrel_svc
      have hd : Syscall.standard s sRaw ↔ sRaw = execExit s := by
        unfold Syscall.standard Syscall.dispatch
        rcases hnr with h | h <;> (rw [hx8, h]; rfl)
      rw [hd.mp hrel_svc, execExit, AsmCore.execExit]; dsimp only; rw [hx0]; rfl
    have hstepeff : stepEffects Program.pureMem s (s.setStatus (.Exited (rb.x0 &&& 0xff#64))) =
        [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit (rb.x0 &&& 0xff#64))] := by
      unfold stepEffects
      rw [hfetch, hpc]
      rcases hnr with h | h <;> (
        simp only [instEffects_svc0,
          linuxSvcEffects, hx8, hx0, h, SYS_EXIT, SYS_EXIT_GROUP]
        rfl)
    obtain ⟨sRaw, sve', hsRaw, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hstep
    have hsRaw_eq : sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := hstd sRaw hsRaw
    have hwrap : wrapSvcState s sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := by
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    rw [hwrap]
    refine ⟨rb.x0 &&& 0xff#64, rfl, ?_⟩
    have hstepeff' : stepEffects Program.pureMem s { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with sve := sve' } =
        stepEffects Program.pureMem s (s.setStatus (.Exited (rb.x0 &&& 0xff#64))) := by
      unfold stepEffects; rw [hfetch, hpc]; rfl
    rw [hstepeff', hstepeff]
    have htr : ({ s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with sve := sve' } : State).trace = s.trace := rfl
    have hfs : ({ s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with sve := sve' } : State).fs = s.fs := rfl
    simp only [ProcessOutcome.ofState, htr, hfs, hout, herr]
    exact hexit s.fs eff0 hent hpobs
  unfold ExecAtEffRaw ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff0 => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hcomb :
        iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
            ownEffFrag fObs ∗
            ownFrag (fragRegs rb) ∗
            ownFrag (fragStdout outBytes) ∗
            ownFrag (fragStderr errBytes) ∗
            ownFrag (fragFsEntries dq entries)) ∗
          ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
          (StateInterp s ∗ StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon)) ⊢
        iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ ∗
          ((StateInterp s ∗ ownFrag fAll) ∗
           (StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon ∗ ownEffFrag fObs))) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hpack .rfl) .rfl).trans ?_
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine Iris.BI.sep_mono .rfl ?_
      refine Iris.BI.sep_symm.trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
      refine Iris.BI.sep_symm.trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
    refine hcomb.trans ?_
    refine pure_sep_elim_l fun ⟨hrun, hpc, _⟩ => ?_
    refine (Iris.BI.sep_mono (stateInterp_ownFrag_rel s fAll)
      (stopTraceEffInterpCore_ownEffFrag_extract arm64LinuxCpuView RegWidth box.val tr eff0 s.dit memCap fObs
        (fun hr => hobs.extract eff0 s.dit memCap hr) horizon)).trans ?_
    refine pure_sep_elim_l fun hrel => ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
    intro hpobs
    refine SafeRunTraceEffCore.step hrun (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
    obtain ⟨_, hst, hout⟩ := hexit_step s eff0 hrun hpc hrel hpobs s' hstep
    exact SafeRunTraceEffCore.exited hst hout
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have hcomb :
          iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
              ownEffFrag fObs ∗
              ownFrag (fragRegs rb) ∗
              ownFrag (fragStdout outBytes) ∗
              ownFrag (fragStderr errBytes) ∗
              ownFrag (fragFsEntries dq entries)) ∗
            ⌜s.status = .Running ∧ s.pc = pc⌝) ∗
            (StateInterpOom true s ∗ StopTraceEffInterpOom oomBox.val true eff0 s.dit memCap)) ⊢
          iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
            ((StateInterpOom true s ∗ ownFrag fAll) ∗
             (StopTraceEffInterpOom oomBox.val true eff0 s.dit memCap ∗ ownEffFrag fObs))) := by
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono hpack .rfl) .rfl).trans ?_
        refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
        refine Iris.BI.sep_mono .rfl ?_
        refine Iris.BI.sep_symm.trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
      refine hcomb.trans ?_
      refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
      refine (Iris.BI.sep_mono (stateInterpOom_ownFrag_rel_va_sig s fAll)
        (stopTraceEffInterpOomCore_ownEffFrag_extract arm64LinuxCpuView RegWidth oomBox.val eff0 s.dit memCap fObs
          (fun hr => hobs.extract eff0 s.dit memCap hr))).trans ?_
      refine pure_sep_elim_l fun ⟨_, _, hrel_oom⟩ => ?_
      refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
      intro hpobs
      have hrel : MachineRelProp s fAll := by
        have h := machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_oom
        rwa [stripOom_of_neutral] at h
      refine SafeRunEffOomOrCore.step hrun (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
      obtain ⟨_, hst, hout⟩ := hexit_step s eff0 hrun hpc hrel hpobs s' hstep
      exact SafeRunEffOomOrCore.exited hst hout
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have hcomb :
          iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
              ownEffFrag fObs ∗
              ownFrag (fragRegs rb) ∗
              ownFrag (fragStdout outBytes) ∗
              ownFrag (fragStderr errBytes) ∗
              ownFrag (fragFsEntries dq entries)) ∗
            ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOom true s ∗ StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon)) ⊢
          iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ ∗
            ((StateInterpOom true s ∗ ownFrag fAll) ∗
             (StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon ∗ ownEffFrag fObs))) := by
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono hpack .rfl) .rfl).trans ?_
        refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
        refine Iris.BI.sep_mono .rfl ?_
        refine Iris.BI.sep_symm.trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
      refine hcomb.trans ?_
      refine pure_sep_elim_l fun ⟨hrun, hpc, _⟩ => ?_
      refine (Iris.BI.sep_mono (stateInterpOom_ownFrag_rel_va_sig s fAll)
        (stopTraceEffInterpCore_ownEffFrag_extract arm64LinuxCpuView RegWidth box.val tr eff0 s.dit memCap fObs
          (fun hr => hobs.extract eff0 s.dit memCap hr) horizon)).trans ?_
      refine pure_sep_elim_l fun ⟨_, _, hrel_oom⟩ => ?_
      refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
      intro hpobs
      have hrel : MachineRelProp s fAll := by
        have h := machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_oom
        rwa [stripOom_of_neutral] at h
      refine SafeRunTraceEffOomCore.step hrun (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
      obtain ⟨_, hst, hout⟩ := hexit_step s eff0 hrun hpc hrel hpobs s' hstep
      exact SafeRunTraceEffOomCore.exited hst hout

/-! ## 4. Traced Adequacy (`adequacy_safeRunEff_raw_budget`, `adequacy_processRunsTo_eff_raw_budget`) -/

/-- `ElfImage.loadState` initializes `PSTATE.DIT = false` (`0`), matching Linux `start_thread`. -/
theorem loadState_dit {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) : s0.dit = false := by
  unfold ElfImage.loadState at hload
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hload
  split at hload
  · cases hload
  · split at hload
    · cases hload
    · split at hload
      · cases hload
      · cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          rfl


/-- Initial orthogonal effect-channel fragment for adequacy at optional memory-access cap `memCap`. -/
abbrev initEffFrag (dit : Bool) (memCap : Option Nat) : EffFrag :=
  initEffFragCore dit memCap

/-- Decompose `ownEffFrag (initEffFrag dit memCap)` into individual channel resources. -/
theorem ownEffFrag_initEffFrag (dit : Bool) (memCap : Option Nat) :
    ownEffFrag (initEffFrag dit memCap) =
      iprop(ownEffects [] ∗ ownCtTrace [] ∗ ownSyscallTrace [] ∗
        ownDit (.own 1) dit ∗ ownMemCap memCap ∗
        match memCap with | none => ownMemCreditsUnbounded | some B => ownMemCredits B) :=
  ownEffFragCore_initEffFragCore arm64LinuxCpuView RegWidth dit memCap

/-- Core traced adequacy theorem for `ExecAtEffRaw` with optional memory-access cap `memCap`. -/
theorem adequacy_safeRunEff_raw_budget {onExit : ProcessOutcome → List Effect → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag} (memCap : Option Nat)
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap)) ⊢ ExecAtEffRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide) :
    SafeRunEff onExit [] s0 :=
  adequacy_safeRunEff_raw_budget_core arm64EffArch memCap hrun hpc hva hrel hexec hsig

/-- Process-level traced adequacy corollary with optional memory-access cap `memCap`. -/
theorem adequacy_processRunsTo_eff_raw_budget {onExit : ProcessOutcome → Prop}
    {oom : State → Prop} {tracePost : ProcessOutcome → List Effect → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag} (memCap : Option Nat)
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap)) ⊢
      ExecAtEffRaw (fun out tr => onExit out ∧ tracePost out tr) entryPc)
    (hsig : SigStateInv s0 := by decide) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost :=
  processRunsTo_mono_oom
    (SafeRunEff.to_processRunsTo (adequacy_safeRunEff_raw_budget memCap hrun hpc hva hrel hexec hsig))

end AtomSep

end
