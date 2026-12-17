/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.FastExec
public import ProofLib.Arm64.FastExec.DecCache
public import ProofLib.Arm64.FastExec.HoareHookBridge
public import ProofLib.Arm64.FastExec.State
public import ProofLib.Arm64.FastExec.EvalHotAlu
public import ProofLib.Arm64.FastExec.EvalHotMem
public import ProofLib.Arm64.FastExec.FastSimdPure
public import ProofLib.Arm64.FastExec.EvalFallback
public import ProofLib.Arm64.FastExec.FastSyscallsSignal
public import ProofLib.Arm64.FastExec.FastSyscalls
public import ProofLib.Arm64.FastExec.ReconvergentDiamond
public import ProofLib.Arm64.FastExec.Runner
public import ProofLib.Arm64.FastExec.Chunked

/-!
# AArch64 Fast Concrete & Partial Execution Framework (`ProofLib.Arm64.FastExec`)

Umbrella module re-exporting `ProofLib.Core.FastExec` and the complete AArch64 fast-execution
library (`ProofLibFastExecArm64`):
- `DecCache`: 2-level octal frozen instruction decode cache and constant-time `.varTime`
  classifiers.
- `HoareHookBridge`: masked-substate non-syscall frame theorem, verified subroutine hook bridges,
  and compact ELF carving.
- `State`: closure-free `Arm64FastState`, byte-granular partial overlay `Arm64PartialFastState`,
  extensional agreement `Agrees`, partial memory accessors, and `applyHookReturn`.
- `EvalHotAlu`: Tier 1 hot AArch64 scalar ALU, branch, and system partial evaluator.
- `EvalHotMem`: Tier 1 hot AArch64 memory load/store partial evaluator.
- `EvalFallback`: Tier 2/2.5/3 pure footprint, atomic/exclusive, and AdvSIMD structure fallback
  evaluators.
- `FastSyscallsSignal`: partial signal/abort and futex Linux AArch64 syscall evaluators (`tkill`,
  `tgkill`, `sigaltstack`, `rt_sigaction`, `rt_sigprocmask`, `futex`).
- `FastSyscalls`: closure-free partial and relocatable-`mmap` Linux AArch64 syscall evaluator.
- `ReconvergentDiamond`: sound read-only zero-slack reconvergent branch-diamond merge step.
- `Runner`: cached fetch/decode, unified single-step and balanced binary-tree multi-step runners,
  ELF initialization from `FastElfDesc`, and turnkey `ProcessRunsTo` / `ElfRunsTo` whole-binary
  composition theorems.
- `Chunked`: demonic safety-along-all-runs (`StepReachesSafe`), guarded & `DecCache`-avoiding
  chunk runners, multi-file checkpoint composition (`PartialReachable`), and terminal checkers.
-/
