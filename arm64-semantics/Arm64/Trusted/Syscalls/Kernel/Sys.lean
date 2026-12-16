/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Kernel.Sys
public import Arm64.Trusted.Syscalls.Include.Uapi

/-!
# Thread Identity, Futex Wake, and Affinity Syscalls (`Arm64.Trusted.Syscalls.Kernel.Sys`)

Linux AArch64 syscall numbers (`SYS_SET_TID_ADDRESS = 96`, `SYS_FUTEX = 98`,
`SYS_SCHED_GETAFFINITY = 123`, `SYS_GETPID = 172`, `SYS_GETTID = 178`), re-exports of shared
constants and mask encoders, and `State`-level adapters delegating to `AsmCore.Syscalls.Kernel.Sys`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_set_tid_address` (`96`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_SET_TID_ADDRESS : BitVec 64 := 96#64

/-- Linux AArch64 `__NR_futex` (`98`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_FUTEX : BitVec 64 := 98#64

/-- Linux AArch64 `__NR_sched_getaffinity` (`123`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_SCHED_GETAFFINITY : BitVec 64 := 123#64

/-- Linux AArch64 `__NR_getpid` (`172`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_GETPID : BitVec 64 := 172#64

/-- Linux AArch64 `__NR_gettid` (`178`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_GETTID : BitVec 64 := 178#64

export AsmCore (
  FUTEX_WAKE FUTEX_PRIVATE_FLAG FUTEX_WAKE_PRIVATE
  encodeSchedAffinityMask
)

/-- `set_tid_address(tidptr)` (`SYS_SET_TID_ADDRESS = 96`). -/
def execSetTidAddress (s : State) : State :=
  applySyscallResult s (AsmCore.execSetTidAddress arm64Abi (arm64Args s) s.mem s.os)

/-- `getpid()` (`SYS_GETPID = 172`) and `gettid()` (`SYS_GETTID = 178`). -/
def execGetpid (s : State) : State :=
  applySyscallResult s (AsmCore.execGetpid arm64Abi (arm64Args s) s.mem s.os)

/-- Relational `sched_getaffinity(pid, cpusetsize, mask)` (`SYS_SCHED_GETAFFINITY = 123`). -/
def execSchedGetaffinityRel (s s' : State) : Prop :=
  AsmCore.execSchedGetaffinityRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- `futex(uaddr, futex_op, val, ...)` (`SYS_FUTEX = 98`). -/
def execFutex (s : State) : State :=
  applySyscallResult s (AsmCore.execFutex arm64Abi (arm64Args s) s.mem s.os)

namespace Syscall

/-- Dispatch table for single-thread identity, futex-wake, and CPU-affinity syscalls
    (`set_tid_address`, `futex`, `sched_getaffinity`, `getpid`, `gettid`). -/
def miscTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_SET_TID_ADDRESS, SvcRel.ofFn execSetTidAddress),
   (SYS_FUTEX, SvcRel.ofFn execFutex),
   (SYS_SCHED_GETAFFINITY, execSchedGetaffinityRel),
   (SYS_GETPID, SvcRel.ofFn execGetpid),
   (SYS_GETTID, SvcRel.ofFn execGetpid)]

/-- Syscall dispatcher for `miscTable`. -/
def misc : SyscallRel := dispatch miscTable

end Syscall

end Arm64
