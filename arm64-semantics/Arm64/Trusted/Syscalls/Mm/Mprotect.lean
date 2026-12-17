/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Mm.Mprotect
public import Arm64.Trusted.Syscalls.Include.Uapi
public import Arm64.Trusted.Syscalls.Mm.Mmap

/-!
# Linux `mprotect` Syscall (`Arm64.Trusted.Syscalls.Mm.Mprotect`)

Linux AArch64 syscall number (`SYS_MPROTECT = 226`), re-export of `MMAP_PROT_RX`, and
`State`-level adapter delegating to `AsmCore.Syscalls.Mm.Mprotect`.
-/

@[expose] public section

namespace Arm64

export AsmCore (MMAP_PROT_RX)

/-- Linux AArch64 `__NR_mprotect` (`226`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_MPROTECT : BitVec 64 := 226#64

/-- `mprotect(addr, len, prot)` (`SYS_MPROTECT = 226`). -/
def execMprotect (s : State) : State :=
  applySyscallResult s (AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os)

end Arm64
