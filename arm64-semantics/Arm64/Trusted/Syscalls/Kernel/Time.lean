/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Kernel.Time
public import Arm64.Trusted.Syscalls.Include.Uapi

/-!
# Clock and Time Syscalls (`Arm64.Trusted.Syscalls.Kernel.Time`)

Linux AArch64 syscall number (`SYS_CLOCK_GETTIME = 113`), re-export of `encodeTimespec`, and
`State`-level adapter delegating to `AsmCore.Syscalls.Kernel.Time`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_clock_gettime` (`113`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_CLOCK_GETTIME : BitVec 64 := 113#64

export AsmCore (encodeTimespec)

/-- Relational `clock_gettime(clk_id, tp)` (`SYS_CLOCK_GETTIME = 113`). -/
def execClockGettimeRel (s s' : State) : Prop :=
  AsmCore.execClockGettimeRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

namespace Syscall

/-- Dispatch table for POSIX clock queries (`clock_gettime`). -/
def timeTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_CLOCK_GETTIME, execClockGettimeRel)]

/-- Syscall dispatch handler for `clock_gettime`. -/
def time : SyscallRel := dispatch timeTable

end Syscall

end Arm64
