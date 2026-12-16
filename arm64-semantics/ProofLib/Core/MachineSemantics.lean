/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.MachineSemanticsCore
public import Arm64.Trusted.ISA.Semantics
public import ProofLib.BV.Regs
public import ProofLib.BV.EvalPure

/-!
# Pluggable OS Resource Algebra & AArch64 Machine Semantics Interface (`ProofLib.Core.MachineSemantics`)

- **Layer / Role**: Untrusted verification-engine core interface (`ProofLib:Proof`, zero `Iris`
  imports).
- **Purpose**: Specializes `ProofLib.Core.MachineSemanticsCore` to AArch64 (`MachineRegs`,
  `Arm64.decode`, `evalPureInstr?`, `TPIDR_EL0`) so `AtomSep`'s AArch64 separation logic and
  execution judgments decouple from Linux process state (`Arm64.State`, `Step Program.pureMem`)
  without modifying the TCB:
  1. `CpuView`: architectural AArch64 CPU projection (`CpuViewFor MachineRegs`).
  2. `WorldModel`: AArch64 resource-layer model (`WorldModelFor MachineRegs`).
  3. `MachineSemantics`: extends `MachineSemanticsFor` with pure architectural AArch64 step
     obligations (`step_pure`, `step_mrs_tpidr`, `step_msr_tpidr`).
  4. `MachineModel`: `MachineModelFor MachineRegs MachineSemantics` consumed by OS-portable
     `SafeRunUntil`, `SafeForN`, `SafeForeverState`, `Reachable`, `ReachesFor`,
     `ReachesOrRunsForever`, `SafeForever`, and `AbiCallOkFor`.
-/

public section

set_option autoImplicit false

namespace AtomSep

open Arm64

/-! ## 1. Universal AArch64 Architectural CPU Projection (`CpuView`) -/

/-- Architectural AArch64 CPU state common to all targets (Linux user-space, bare-metal,
    EL1/EL2 kernels, and hypervisors), parameterized by optional per-byte VM metadata `V`
    (defaulting to pure architectural `Unit`). -/
abbrev CpuView (V : Type := Unit) := CpuViewFor MachineRegs V

/-- Extensionality lemma for AArch64 `CpuView`. -/
abbrev CpuView.ext {V : Type} := @CpuViewFor.ext MachineRegs V

/-! ## 2. Pluggable AArch64 OS Resource Model (`WorldModel`) -/

/-- Resource-layer model pairing a target machine `State` with an AArch64 `CpuView` projection
    (over optional per-byte VM metadata `VmExt`, defaulting to pure architectural `Unit`) and a
    pluggable OS resource algebra `OsUR`. -/
abbrev WorldModel := WorldModelFor MachineRegs

/-! ## 3. Relational AArch64 Machine Transition Semantics (`MachineSemantics` & `MachineModel`) -/

/-- Relational 1-step AArch64 operational semantics over a `WorldModel`, emitting optional
    observable `Event`s and terminating with `Outcome`.

    Non-determinism (hardware interrupts, MMIO responses, peer agents, kernel schedulers) is
    modeled natively via relational `step : W.State → Option Event → W.State → Prop`.
    Architectural AArch64 CPU instructions (`step_pure`, `step_mrs_tpidr`, `step_msr_tpidr`) are
    silent (`ev = none`), preserve `W.stateInv` and frozen `codeMem`/`.ro` memory, and frame all
    untouched `CpuFrag` and `W.OsUR` resources. OS-specific transitions (syscalls, hypercalls,
    MMIO, IRQs) plug in directly via the generic event-step rules in `ProofLib.Core.GenericModel`. -/
class MachineSemantics (W : WorldModel) (Event Outcome : Type)
    extends MachineSemanticsFor MachineRegs W Event Outcome where
  /-- Pure architectural AArch64 instructions evaluated by `evalPureInstr?` step silently,
      update only `(pc, regs)` in `cpuOf`, preserve `W.stateInv` and `mem` (including all frozen
      `codeMem` / `.ro` bytes), and frame every `W.osRel` fragment. -/
  step_pure : ∀ s word inst nextPc rb',
    W.stateInv s →
    isRunning s →
    (W.cpuOf s).pc.toNat % 4 = 0 →
    (W.cpuOf s).mem.canExec (W.cpuOf s).pc 4 = true →
    (W.cpuOf s).mem.read32 (W.cpuOf s).pc = word →
    Arm64.decode word = some inst →
    evalPureInstr? (W.cpuOf s).pc inst (W.cpuOf s).regs = some (nextPc, rb') →
    (∃ s', step s none s') ∧
    ∀ ev s', step s ev s' →
      ev = none ∧
      isRunning s' ∧
      W.stateInv s' ∧
      W.cpuOf s' = { W.cpuOf s with pc := nextPc, regs := rb' } ∧
      (∀ os, W.osRel s os → W.osRel s' os)
  /-- `MRS Xt, TPIDR_EL0` reads `tpidrEl0` into `rt`, advances `pc` by 4, and frames `mem`/`osRel`. -/
  step_mrs_tpidr : ∀ s word rt,
    W.stateInv s →
    isRunning s →
    (W.cpuOf s).pc.toNat % 4 = 0 →
    (W.cpuOf s).mem.canExec (W.cpuOf s).pc 4 = true →
    (W.cpuOf s).mem.read32 (W.cpuOf s).pc = word →
    Arm64.decode word = some (.sysReg true 0x5e82#15 rt) →
    (∃ s', step s none s') ∧
    ∀ ev s', step s ev s' →
      ev = none ∧
      isRunning s' ∧
      W.stateInv s' ∧
      W.cpuOf s' = { W.cpuOf s with
        pc := (W.cpuOf s).pc + 4#64
        regs := (W.cpuOf s).regs.writeReg64 rt (W.cpuOf s).tpidrEl0 } ∧
      (∀ os, W.osRel s os → W.osRel s' os)
  /-- `MSR TPIDR_EL0, Xt` writes `rt` to `tpidrEl0`, advances `pc` by 4, and frames `mem`/`osRel`. -/
  step_msr_tpidr : ∀ s word rt,
    W.stateInv s →
    isRunning s →
    (W.cpuOf s).pc.toNat % 4 = 0 →
    (W.cpuOf s).mem.canExec (W.cpuOf s).pc 4 = true →
    (W.cpuOf s).mem.read32 (W.cpuOf s).pc = word →
    Arm64.decode word = some (.sysReg false 0x5e82#15 rt) →
    (∃ s', step s none s') ∧
    ∀ ev s', step s ev s' →
      ev = none ∧
      isRunning s' ∧
      W.stateInv s' ∧
      W.cpuOf s' = { W.cpuOf s with
        pc := (W.cpuOf s).pc + 4#64
        tpidrEl0 := (W.cpuOf s).regs.readReg64 rt } ∧
      (∀ os, W.osRel s os → W.osRel s' os)

instance : HasMachineSemanticsFor MachineRegs MachineSemantics where
  toMachineSemanticsFor s := s.toMachineSemanticsFor

/-- Bundled OS-portable AArch64 machine model pairing a `WorldModel` with its `Event`/`Outcome`
    types and `MachineSemantics` instance. -/
abbrev MachineModel := MachineModelFor MachineRegs MachineSemantics

end AtomSep

end
