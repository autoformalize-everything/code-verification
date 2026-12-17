/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Assumptions
public import Arm64.Trusted.Process.Types
public import Arm64.Trusted.Syscalls.FileIo

/-!
# Shared Linux `execve(2)` Input Validity (`Arm64.Trusted.Process.Assumptions`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Linux-faithful, decidable preconditions on `ProcessInit` and
  `ProcessInputs` (`ArgsValid` `A1`–`A5`, `AuxvValid` `X1`–`X5`, `StackValid` `S1`–`S5`,
  `ProcessInit.Valid` incl. loader environment assumption `E1`, `SegValid`, `InputPathValid`,
  `FsValid` `F1`–`F6`, `ProcessInputs.Valid`) and their kernel `Decidable` instances. Every limit
  constant cites its Linux kernel source. Program-specific hypotheses (`stdin` budgets, `argv`
  shapes, file-size budgets, engine-scope argument path bounds) and `exclFails` are deliberately
  excluded. Loader/filesystem consequences live in `ProofLib.Process`.
- **When to read**: Read when writing or auditing whole-binary process specifications
  (`∀ inputs, inputs.Valid → …`).
-/

@[expose] public section

namespace Arm64.Process

export AsmCore.Process (
  ArchAssumptions MAX_ARG_STRLEN ARG_MAX STK_LIM STACK_SIZE_MAX STACK_BASE_MIN
  argLimit argBytes ArgsValid AuxvValidFor StackValidFor RlimitsValid SegValid InputPathValid FsValid
)

namespace AuxvTag
export AsmCore.Process.AuxvTag (fixedTags)
end AuxvTag

/-- Canonical 48-bit user virtual-address ceiling on AArch64 (`2 ^ 48 = 256 TiB`;
    `arch/arm64/include/asm/processor.h` `TASK_SIZE_64` under `VA_BITS = 48`). -/
def TASK_SIZE : Nat := 2 ^ 48

/-- Linux AArch64 architecture parameters for `AsmCore.Process.Assumptions`:
    - `taskSize = 2 ^ 48` (`TASK_SIZE_64`),
    - `hwcapMask = 0x3` (`HWCAP_FP | HWCAP_ASIMD`),
    - `minsigstkszMax = 524288` (`512 KiB`, covering `SIGFRAME_MAXSZ + 32`). -/
def arm64Assumptions : ArchAssumptions where
  taskSize       := TASK_SIZE
  hwcapMask      := 0x3#64
  minsigstkszMax := 524288

/-- `X1`–`X5`: Linux `create_elf_tables` and AArch64 CPU feature invariants on `AuxvConfig`. -/
abbrev AuxvValid (a : AuxvConfig) : Prop :=
  AuxvValidFor arm64Assumptions a

/-- Compatibility projection alias for `AuxvValid.hwcap_required` (`HWCAP_FP | HWCAP_ASIMD`). -/
abbrev _root_.AsmCore.Process.AuxvValidFor.hwcap_fp_asimd {a : AuxvConfig} (h : AuxvValid a) :
    a.hwcap &&& 0x3#64 = 0x3#64 :=
  h.hwcap_required

/-- `S1`–`S5`: Linux AArch64 user stack geometry invariants on `ProcessInit`. -/
abbrev StackValid (init : ProcessInit) : Prop :=
  StackValidFor arm64Assumptions init

end Arm64.Process

namespace AsmCore.Process

/-- Shared trusted Linux AArch64 validity predicate on `init : ProcessInit`
    (`AuxvValid init.auxv ∧ StackValid init`). -/
abbrev ProcessInit.Valid (init : ProcessInit) : Prop :=
  init.ValidFor Arm64.Process.arm64Assumptions

/-- Shared trusted Linux AArch64 validity predicate on `execve(2)` `ProcessInputs`. -/
abbrev ProcessInputs.Valid (i : ProcessInputs) : Prop :=
  i.ValidFor Arm64.Process.arm64Assumptions

end AsmCore.Process

namespace Arm64.Process

namespace ProcessInit
export AsmCore.Process.ProcessInit (Valid ValidFor)
end ProcessInit

namespace ProcessInputs
export AsmCore.Process.ProcessInputs (Valid ValidFor)
end ProcessInputs

end Arm64.Process
