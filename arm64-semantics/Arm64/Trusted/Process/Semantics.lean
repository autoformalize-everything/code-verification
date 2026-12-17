/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import Arm64.Trusted.Process.Loader
public import Arm64.Trusted.Process.Assumptions
public import Arm64.Trusted.Syscalls
public import Arm64.Trusted.Linux.Effects

/-!
# Whole-Binary ELF Process Semantics & Safety/Correctness Specifications (`Arm64.Trusted.Process.Semantics`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Defines `Program.pureWithSvc` / `Program.pureMem`, instantiates
  `AsmCore.Process.Machine` for AArch64 Linux (`arm64Machine`, with `Arm64.Effect`, `Arm64.Steps`,
  `Arm64.StepsTrace`, and demonic `Arm64.StepReachesTrace`), and re-exports process-level and
  whole-binary specifications (`ProcessTerminatedOutcome`, `ProcessExitsWith`,
  `ProcessExitsWithTrace`, partial-correctness `ProcessPartialRunsTo`, demonic total-correctness
  `ProcessRunsTo`, `ElfRunsTo`, `ElfPartialRunsTo`, per-point server responsiveness
  `Responsive`, `ElfCorrect`, `ElfSafe`) with optional effect-trace postcondition `tracePost` and
  every-step property `always` (both defaulting to `True`) and all default arguments preserved.
- **When to read**: Read when auditing a whole-binary theorem statement (`ElfRunsTo`,
  `ElfPartialRunsTo`, `ElfCorrect`, `ElfSafe`). Proof rules, per-image stepping stones, and
  executable runners live in `ProofLib/Process.lean`.
-/

@[expose] public section

namespace Arm64

/-- `Program` executing supervisor calls via relation `svc`. Passing a minimal bundle (such as
    `Program.stdioCli` or `Program.fileIo`) to `ElfSafe`, `ElfCorrect`, or `ElfRunsTo` excludes
    unused syscall families from the specification's constant closure. -/
def Program.pureWithSvc (svc : Syscall.SyscallRel) : Program :=
  CpuProgram.ofSvc svc

/-- `Program` trapping on every supervisor call (`Syscall.none`). -/
def Program.noSyscalls : Program := Program.pureWithSvc Syscall.none

/-- Hook-free `Program` permitting only `write` (`Syscall.stdioWrite`). -/
def Program.stdioWrite : Program := Program.pureWithSvc Syscall.stdioWrite

/-- Hook-free `Program` permitting only `read`, `write`, `exit`, and `exit_group`
    (`Syscall.stdioCli`). -/
def Program.stdioCli : Program := Program.pureWithSvc Syscall.stdioCli

/-- Hook-free `Program` permitting stream/file-descriptor syscalls (`Syscall.fileIo`). -/
def Program.fileIo : Program := Program.pureWithSvc Syscall.fileIo

/-- Hook-free `Program` permitting virtual-memory allocator syscalls (`Syscall.alloc`). -/
def Program.alloc : Program := Program.pureWithSvc Syscall.alloc

/-- Default hook-free `Program` running the full modeled Linux syscall table (`Syscall.standard`).
    Under `Step Program.pureMem`, every instruction is fetched directly from executable memory
    `s.mem` (`Program.fetchMem`) with zero external hook assumptions. -/
abbrev Program.pureMem : Program := Program.pureWithSvc Syscall.standard

namespace Process

/-- Linux AArch64 instantiation of the ISA-agnostic `AsmCore.Process.Machine` interface. -/
abbrev arm64Machine : AsmCore.Process.Machine where
  State := Arm64.State
  Program := Arm64.Program
  defaultProg := Program.pureMem
  Step := Arm64.Step
  Steps := Arm64.Steps
  StepReaches := Arm64.StepReaches
  Effect := Arm64.Effect
  StepsTrace := Arm64.StepsTrace
  StepReachesTrace := Arm64.StepReachesTrace
  statusOf := fun s => s.status
  osOf := fun s => s.os
  parseElf := ElfImage.parse
  loadState := fun img inputs => img.loadState inputs
  inputsValid := ProcessInputs.Valid

/-- State `sf` has terminated normally (`SYS_exit` / `SYS_exit_group` with `signal = none`) or
    by fatal signal (`ExecStatus.Signaled sig` with `exitCode = 128 + sig.toNat` and
    `signal = some sig.toNat`), yielding observable outcome `out`. -/
abbrev ProcessTerminatedOutcome (sf : State) (out : ProcessOutcome) : Prop :=
  AsmCore.Process.ProcessTerminatedOutcome arm64Machine sf out

/-- Execution of `prog` from initial state `s0` reaches a terminated state `sf` (`.Exited` or
    `.Signaled`) whose observable outcome (`exitCode`, `signal`, `stdout`, `stderr`, `fs`) is
    `out`. -/
def ProcessExitsWith (prog : Program) (s0 : State) (out : ProcessOutcome) : Prop :=
  ∃ sf,
    Steps prog s0 sf ∧
    ProcessTerminatedOutcome sf out

/-- Trace-recording variant of `ProcessExitsWith`: execution of `prog` from initial state `s0`
    reaches a terminated state `sf` (`.Exited` or `.Signaled`) whose observable outcome
    (`exitCode`, `signal`, `stdout`, `stderr`, `fs`) is `out` and whose emitted effect trace is
    `tr`. -/
abbrev ProcessExitsWithTrace (prog : Program) (s0 : State) (out : ProcessOutcome)
    (tr : List Effect) : Prop :=
  AsmCore.Process.ProcessExitsWith arm64Machine prog s0 out tr

/-- Partial correctness (step safety) of the process run of `prog` from initial state `s0`. -/
abbrev ProcessPartialRunsTo (prog : Program) (s0 : State)
    (post : ProcessOutcome → Prop)
    (oom : State → Prop := fun _ => False)
    (tracePost : ProcessOutcome → List Effect → Prop := fun _ _ => True)
    (always : State → List Effect → Prop := fun _ _ => True) : Prop :=
  AsmCore.Process.ProcessPartialRunsTo arm64Machine prog s0 post oom tracePost always

/-- Responsiveness at `(s, tr)` (`AsmCore.Process.Responsive`): every request `req` accepted by
    `requestReady s tr` is handled (`requestHandled s tr req`) on every execution branch of `prog`
    in finitely many steps. Use as (part of) `always` in `ProcessPartialRunsTo` /
    `ElfPartialRunsTo`. -/
abbrev Responsive (prog : Program) {Request : Type}
    (requestReady : State → List Effect → Request → Prop)
    (requestHandled : State → List Effect → Request → State → List Effect → Prop)
    (s : State) (tr : List Effect) : Prop :=
  AsmCore.Process.Responsive arm64Machine prog requestReady requestHandled s tr

/-- Total correctness (demonic reachability, `StepReachesTrace`) of the process run of `prog` from
    initial state `s0`. -/
abbrev ProcessRunsTo (prog : Program) (s0 : State)
    (post : ProcessOutcome → Prop)
    (oom : State → Prop := fun _ => False)
    (tracePost : ProcessOutcome → List Effect → Prop := fun _ _ => True) : Prop :=
  AsmCore.Process.ProcessRunsTo arm64Machine prog s0 post oom tracePost

/-- Whole-binary specification over raw AArch64 ELF64 `ET_EXEC` bytes. -/
abbrev ElfRunsTo (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → State → Prop := fun _ _ => False)
    (prog : Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop := fun _ _ _ => True) : Prop :=
  AsmCore.Process.ElfRunsTo arm64Machine elfBytes pre post oom prog tracePost

/-- Whole-binary **partial-correctness** specification over raw AArch64 ELF64 `ET_EXEC` bytes. -/
abbrev ElfPartialRunsTo (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → State → Prop := fun _ _ => False)
    (prog : Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop := fun _ _ _ => True)
    (always : ProcessInputs → State → List Effect → Prop := fun _ _ _ => True) : Prop :=
  AsmCore.Process.ElfPartialRunsTo arm64Machine elfBytes pre post oom prog tracePost always

/-- Whole-binary functional correctness over raw AArch64 ELF64 `ET_EXEC` bytes. -/
abbrev ElfCorrect (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (prog : Program := Program.pureMem)
    (minPhysMem : ProcessInputs → Nat := fun _ => 2 ^ 30) : Prop :=
  AsmCore.Process.ElfCorrect arm64Machine elfBytes pre post prog minPhysMem

/-- Whole-binary safety and clean exit over raw AArch64 ELF64 `ET_EXEC` bytes. -/
abbrev ElfSafe (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop := ProcessInputs.Valid)
    (prog : Program := Program.pureMem)
    (minPhysMem : ProcessInputs → Nat := fun _ => 2 ^ 30) : Prop :=
  AsmCore.Process.ElfSafe arm64Machine elfBytes pre prog minPhysMem

end Process

end Arm64
