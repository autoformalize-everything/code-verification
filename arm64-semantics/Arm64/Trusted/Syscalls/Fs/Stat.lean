/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Fs.Stat
public import Arm64.Trusted.Syscalls.Include.Uapi

/-!
# Linux `fstat` Syscall (`Arm64.Trusted.Syscalls.Fs.Stat`)

Linux AArch64 syscall number (`SYS_FSTAT = 80`) and `State`-level adapter delegating to
`AsmCore.Syscalls.Fs.Stat` with the 128-byte `asm-generic` `struct stat` layout.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_fstat` (`80`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_FSTAT : BitVec 64 := 80#64

/-- Execute `fstat(fd, statbuf)` (`SYS_FSTAT = 80`). -/
def execFstat (s : State) : State :=
  applySyscallResult s (AsmCore.execFstat arm64Abi (arm64Args s) s.mem s.os)

end Arm64
