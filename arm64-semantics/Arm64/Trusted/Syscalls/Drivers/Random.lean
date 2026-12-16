/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Drivers.Random
public import Arm64.Trusted.Syscalls.Include.Uapi

/-!
# Entropy Syscalls (`Arm64.Trusted.Syscalls.Drivers.Random`)

Linux AArch64 syscall number (`SYS_GETRANDOM = 278`), re-exports of `GRND_*` flag constants, and
`State`-level adapter delegating to `AsmCore.Syscalls.Drivers.Random`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_getrandom` (`278`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_GETRANDOM : BitVec 64 := 278#64

export AsmCore (GRND_NONBLOCK GRND_RANDOM GRND_INSECURE GRND_KNOWN_MASK)

/-- Relational `getrandom(buf, count, flags)` (`SYS_GETRANDOM = 278`). -/
def execGetrandomRel (s s' : State) : Prop :=
  AsmCore.execGetrandomRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

namespace Syscall

/-- Dispatch table for kernel randomness (`getrandom`). -/
def randomTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_GETRANDOM, execGetrandomRel)]

/-- Syscall bundle permitting `getrandom`. -/
def random : SyscallRel := dispatch randomTable

end Syscall

end Arm64
