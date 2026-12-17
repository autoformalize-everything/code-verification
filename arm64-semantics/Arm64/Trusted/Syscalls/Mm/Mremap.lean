/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Mm.Mremap
public import Arm64.Trusted.Syscalls.Include.Uapi
public import Arm64.Trusted.Syscalls.Mm.Mmap

/-!
# Linux Virtual Memory `mremap` Syscall (`Arm64.Trusted.Syscalls.Mm.Mremap`)

Linux AArch64 syscall number (`SYS_MREMAP = 216`), re-exports of `Mem.remapRw` and
`MREMAP_MAYMOVE`, and `State`-level adapter delegating to `AsmCore.Syscalls.Mm.Mremap`.
-/

@[expose] public section

namespace Arm64

namespace Mem
export AsmCore.Mem (remapRw)
end Mem

/-- Linux AArch64 `__NR_mremap` (`216`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_MREMAP : BitVec 64 := 216#64

export AsmCore (MREMAP_MAYMOVE)

/-- Relational `mremap(old_address, old_size, new_size, flags)` (`SYS_MREMAP = 216`). -/
def execMremapRel (s s' : State) : Prop :=
  AsmCore.execMremapRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

end Arm64
