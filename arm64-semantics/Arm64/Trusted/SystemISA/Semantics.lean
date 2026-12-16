/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.SystemISA.State
public import Arm64.Trusted.SystemISA.Syntax
public import Arm64.Trusted.SystemISA.Decode
public import Arm64.Trusted.SystemISA.Eval

/-!
# Privileged AArch64 Small-Step Operational Semantics (`Arm64.Trusted.SystemISA.Semantics`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Small-step transition relation `SystemStep (bus : SystemBus Hw)` (and
  executable single-step evaluator `stepSystem?`) over `(SystemCpuState × Hw)`, plus multi-step
  closures `SystemSteps`, `SystemStepsUntil`, and demonic reachability `SystemStepReaches`:
  0. Fail-closed `EL3` guard (`ExecStatus.Exception`) because `SP_EL3`/`ELR_EL3`/`SPSR_EL3`/`VBAR_EL3`
     are unmodeled;
  1. Asynchronous `IRQ` preemption (`VBAR_EL1 + irqOffset`) when `irqPreempts bus cpu hw`;
  2. 4-byte `PC` alignment check (`EC = 0x22`, `FAR_EL1 = cpu.pc` on misaligned `PC`);
  3. Instruction fetch via `bus.fetch cpu.pc cpu.el hw` (`IABORT` `EC = 0x20`/`0x21` with `FAR_EL1`
     on `.fault`);
  4. Synchronous `PSTATE.IL` Illegal Execution state check (`AArch64_CheckIllegalState`,
     `EC = 0x0e`, `ELR_EL1 = cpu.pc`, `SPSR_EL1.IL = 1`) after a successful aligned fetch and
     before decode: per the Arm ARM synchronous-exception priority, PC alignment faults and
     Instruction Aborts outrank Illegal Execution state (QEMU `translate-a64.c` likewise raises
     the IL trap only after instruction-abort checks);
  5. Architectural `UNDEFINED` trap (`EC = 0x00`) when `SystemISA.decode word = none`;
  6. Decoded instruction execution (`execSystemInst`), enforcing `UNDEFINED` (`EC = 0x00`) on fixed
     privilege/read-only/unallocated encodings, `CPACR_EL1.ZEN` (`EC = 0x19`, SVE only) then
     `CPACR_EL1.FPEN` (`EC = 0x07`), configurable system-access traps (`EC = 0x18`), and
     `bus.load`/`bus.store` `DABORT` (`EC = 0x24`/`0x25`, `FAR_EL1`).
-/

@[expose] public section

namespace Arm64

namespace SystemISA

/-- True when an asynchronous physical `IRQ` targeted at `EL1` preempts `cpu`: `EL1`-targeted
    physical `IRQ`s are implicitly masked above `EL1` (`EL2`/`EL3`; `HCR_EL2.IMO` routing is not
    modeled) and masked by `PSTATE.I` (`cpu.daif.i`) at `EL0`/`EL1`. -/
@[inline] def irqPreempts {Hw : Type} (bus : SystemBus Hw) (cpu : SystemCpuState) (hw : Hw) :
    Bool :=
  cpu.el.le .EL1 && bus.pendingIrq hw && !cpu.daif.i

/-- Executable single-step transition `stepSystem? bus (cpu, hw)` returning `some (cpu', hw')` when
    `cpu.status == .Running`, or `none` when halted/terminated/faulted. Execution at unmodeled
    `EL3` fails closed into `ExecStatus.Exception` before instruction fetch. -/
def stepSystem? {Hw : Type} (bus : SystemBus Hw) (st : SystemCpuState × Hw) :
    Option (SystemCpuState × Hw) :=
  let (cpu, hw) := st
  if cpu.status ≠ .Running then
    none
  else if cpu.el = .EL3 then
    some (cpu.setStatus (.Exception "EL3 execution not modeled in SystemISA"), hw)
  else if irqPreempts bus cpu hw then
    some (takeIrqException cpu, hw)
  else if (cpu.pc &&& 0b11#64) != 0#64 then
    some (takePcAlignException cpu, hw)
  else
    match bus.fetch cpu.pc cpu.el hw with
    | .fault (iss, far) =>
      some (takeIAbortException cpu iss far, hw)
    | .ok word =>
      if cpu.il then
        some (takeIllegalStateException cpu, hw)
      else
        match decode word with
        | none =>
          some (takeUndefException cpu, hw)
        | some inst =>
          some (execSystemInst bus inst cpu hw)

/-- Execute up to `fuel` deterministic steps of `stepSystem?`. -/
def runSystemSteps {Hw : Type} (bus : SystemBus Hw) (fuel : Nat) (st : SystemCpuState × Hw) :
    SystemCpuState × Hw :=
  match fuel with
  | 0 => st
  | k + 1 =>
    match stepSystem? bus st with
    | none => st
    | some st' => runSystemSteps bus k st'

/-- Trusted privileged AArch64 small-step operational semantics `SystemStep bus (cpu, hw) (cpu', hw')`. -/
inductive SystemStep {Hw : Type} (bus : SystemBus Hw) :
    SystemCpuState × Hw → SystemCpuState × Hw → Prop where
  /-- Fail closed on unmodeled `EL3` execution (no `SP_EL3`, `ELR_EL3`, `SPSR_EL3`, or `VBAR_EL3`). -/
  | el3_unmodeled {cpu : SystemCpuState} {hw : Hw}
      (h_run : cpu.status = .Running)
      (h_el3 : cpu.el = .EL3) :
      SystemStep bus (cpu, hw) (cpu.setStatus (.Exception "EL3 execution not modeled in SystemISA"), hw)
  /-- Take an unmasked asynchronous physical `IRQ` exception (`VBAR_EL1 + irqOffset`) before
      fetching the next instruction. -/
  | irq {cpu : SystemCpuState} {hw : Hw}
      (h_run : cpu.status = .Running)
      (h_not_el3 : cpu.el ≠ .EL3)
      (h_irq : irqPreempts bus cpu hw = true) :
      SystemStep bus (cpu, hw) (takeIrqException cpu, hw)
  /-- Take a synchronous `PC` alignment fault (`EC = 0x22`, `FAR_EL1 = cpu.pc`) when `cpu.pc` is not
      4-byte aligned (outranks Illegal Execution state). -/
  | pc_align {cpu : SystemCpuState} {hw : Hw}
      (h_run : cpu.status = .Running)
      (h_not_el3 : cpu.el ≠ .EL3)
      (h_no_irq : irqPreempts bus cpu hw = false)
      (h_misaligned : ((cpu.pc &&& 0b11#64) != 0#64) = true) :
      SystemStep bus (cpu, hw) (takePcAlignException cpu, hw)
  /-- Take a synchronous Instruction Abort (`EC = 0x20`/`0x21`, `FAR_EL1 = far`) when `bus.fetch`
      reports `.fault (iss, far)` (outranks Illegal Execution state). -/
  | fetch_fault {cpu : SystemCpuState} {hw : Hw} {iss : BitVec 25} {far : BitVec 64}
      (h_run : cpu.status = .Running)
      (h_not_el3 : cpu.el ≠ .EL3)
      (h_no_irq : irqPreempts bus cpu hw = false)
      (h_aligned : ((cpu.pc &&& 0b11#64) != 0#64) = false)
      (h_fetch : bus.fetch cpu.pc cpu.el hw = .fault (iss, far)) :
      SystemStep bus (cpu, hw) (takeIAbortException cpu iss far, hw)
  /-- Take a synchronous Illegal Execution State exception (`AArch64_CheckIllegalState`,
      `EC = 0x0e`, `ELR_EL1 = cpu.pc`) when `PSTATE.IL = 1` after an aligned, non-faulting fetch and
      before decoding the fetched word. -/
  | illegal_state {cpu : SystemCpuState} {hw : Hw} {word : BitVec 32}
      (h_run : cpu.status = .Running)
      (h_not_el3 : cpu.el ≠ .EL3)
      (h_no_irq : irqPreempts bus cpu hw = false)
      (h_aligned : ((cpu.pc &&& 0b11#64) != 0#64) = false)
      (h_fetch : bus.fetch cpu.pc cpu.el hw = .ok word)
      (h_il : cpu.il = true) :
      SystemStep bus (cpu, hw) (takeIllegalStateException cpu, hw)
  /-- Take a synchronous Undefined Instruction exception (`EC = 0x00`) when the fetched 32-bit word
      does not decode to a valid A64 instruction. -/
  | undef {cpu : SystemCpuState} {hw : Hw} {word : BitVec 32}
      (h_run : cpu.status = .Running)
      (h_not_el3 : cpu.el ≠ .EL3)
      (h_no_irq : irqPreempts bus cpu hw = false)
      (h_no_il : cpu.il = false)
      (h_aligned : ((cpu.pc &&& 0b11#64) != 0#64) = false)
      (h_fetch : bus.fetch cpu.pc cpu.el hw = .ok word)
      (h_decode : decode word = none) :
      SystemStep bus (cpu, hw) (takeUndefException cpu, hw)
  /-- Execute one fetched and decoded `SystemInstr` via `execSystemInst`. -/
  | exec {cpu : SystemCpuState} {hw : Hw} {word : BitVec 32} {inst : SystemInstr}
      (h_run : cpu.status = .Running)
      (h_not_el3 : cpu.el ≠ .EL3)
      (h_no_irq : irqPreempts bus cpu hw = false)
      (h_no_il : cpu.il = false)
      (h_aligned : ((cpu.pc &&& 0b11#64) != 0#64) = false)
      (h_fetch : bus.fetch cpu.pc cpu.el hw = .ok word)
      (h_decode : decode word = some inst) :
      SystemStep bus (cpu, hw) (execSystemInst bus inst cpu hw)

/-- Reflexive-transitive closure of `SystemStep`. -/
inductive SystemSteps {Hw : Type} (bus : SystemBus Hw) :
    SystemCpuState × Hw → SystemCpuState × Hw → Prop where
  | refl (st : SystemCpuState × Hw) : SystemSteps bus st st
  | step {st1 st2 st3 : SystemCpuState × Hw}
      (h1 : SystemStep bus st1 st2)
      (h2 : SystemSteps bus st2 st3) :
      SystemSteps bus st1 st3

/-- Reflexive-transitive execution of `SystemStep` stopping as soon as `stop st` holds. -/
inductive SystemStepsUntil {Hw : Type} (bus : SystemBus Hw)
    (stop : SystemCpuState × Hw → Prop) :
    SystemCpuState × Hw → SystemCpuState × Hw → Prop where
  | refl (st : SystemCpuState × Hw) : SystemStepsUntil bus stop st st
  | step {st1 st2 st3 : SystemCpuState × Hw}
      (h_cont : ¬ stop st1)
      (h_step : SystemStep bus st1 st2)
      (h_rest : SystemStepsUntil bus stop st2 st3) :
      SystemStepsUntil bus stop st1 st3

/-- Demonic total-correctness reachability (`AF done` with step-totality) over `SystemStep`. -/
inductive SystemStepReaches {Hw : Type} (bus : SystemBus Hw)
    (done : SystemCpuState × Hw → Prop) :
    SystemCpuState × Hw → Prop where
  | here {st : SystemCpuState × Hw} (h_done : done st) :
      SystemStepReaches bus done st
  | step {st : SystemCpuState × Hw}
      (h_run : st.1.status = .Running)
      (h_prog : ∃ st', SystemStep bus st st')
      (h_next : ∀ st', SystemStep bus st st' → SystemStepReaches bus done st') :
      SystemStepReaches bus done st

end SystemISA

export SystemISA (
  stepSystem?
  runSystemSteps
  SystemStep
  SystemSteps
  SystemStepsUntil
  SystemStepReaches
)

end Arm64
