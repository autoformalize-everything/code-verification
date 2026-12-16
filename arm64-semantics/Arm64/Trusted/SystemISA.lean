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
public import Arm64.Trusted.SystemISA.Semantics

/-!
# Privileged AArch64 System ISA Umbrella (`Arm64.Trusted.SystemISA`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems, 0 OS/SoC/MMU policy imports).
- **Purpose & Key Exports**: Re-exports privileged AArch64 CPU core state (`ExceptionLevel`,
  `ExceptionMode`, `DaifFlags`, `SysRegId`, `SystemCpuState`), system instruction syntax and
  decoder (`SystemInstr`, `SystemISA.decode` / `decodeSystem`), system interconnect
  (`BusResult`, `SysAccessResult`, `SysMaintResult`, `SystemBus`, `SystemBus.flatMem`), ARMv8-A exception entry and
  return (`takeException`, `execEret`), and small-step operational semantics (`SystemStep`,
  `SystemSteps`, `SystemStepsUntil`, `SystemStepReaches`).
-/

public section
