/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure
public import AsmCore.Memory
public import AsmCore.ExecStatus
public import AsmCore.Linux.State
public import AsmCore.Linux.Effects
public import AsmCore.Syscalls
public import AsmCore.Process.Semantics
public import AsmCore.Spec.AsciiNum
public import AsmCore.Surface.Ascii
public import AsmCore.Surface.IncludeBytes
public import AsmCore.Surface.FileBytes

/-!
# ISA-Agnostic Trusted Core Umbrella (`AsmCore`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, barrel module, 0 theorems).
- **Purpose**: Re-exports all ISA-agnostic trusted definitions: pure helpers (`AsmCore.Pure`),
  64-bit byte-addressable virtual memory (`AsmCore.Memory`), execution status
  (`AsmCore.ExecStatus`), Linux user-space OS state (`AsmCore.Linux.State`), Linux 7.3 syscall
  handlers (`AsmCore.Syscalls`), ELF64 loader and process semantics (`AsmCore.Process.*`), ASCII
  spec helpers (`AsmCore.Spec.AsciiNum`), and surface literal macros (`AsmCore.Surface.*`).
-/

@[expose] public section
