/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Common
public import AsmCore.Syscalls.Fs.ReadWrite
public import AsmCore.Syscalls.Fs.ReadWritev
public import AsmCore.Syscalls.Fs.Open
public import AsmCore.Syscalls.Fs.Stat
public import AsmCore.Syscalls.Fs.Fcntl
public import AsmCore.Syscalls.Fs.Ioctl
public import AsmCore.Syscalls.Fs.Select
public import AsmCore.Syscalls.Mm.Mmap
public import AsmCore.Syscalls.Mm.Mprotect
public import AsmCore.Syscalls.Mm.Mremap
public import AsmCore.Syscalls.Mm.Madvise
public import AsmCore.Syscalls.Kernel.Exit
public import AsmCore.Syscalls.Kernel.Signal
public import AsmCore.Syscalls.Kernel.Sys
public import AsmCore.Syscalls.Kernel.Time
public import AsmCore.Syscalls.Drivers.Random

/-!
# ISA-Agnostic Linux Syscalls Umbrella (`AsmCore.Syscalls`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, barrel module,
  0 theorems).
- **Purpose**: Re-exports all ISA-neutral Linux 7.3 syscall handlers under `AsmCore/Syscalls/`.
-/

@[expose] public section
