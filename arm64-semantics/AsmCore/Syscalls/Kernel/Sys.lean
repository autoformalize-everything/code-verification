/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Common

/-!
# Thread Identity, Futex Wake, and Affinity Syscalls (`AsmCore.Syscalls.Kernel.Sys`)

Linux transition functions for `set_tid_address`, `futex` (`FUTEX_WAKE` / `FUTEX_WAKE_PRIVATE`),
`sched_getaffinity`, `getpid`, and `gettid`, modeled after Linux `kernel/fork.c`, `kernel/futex/`,
`kernel/sched/syscalls.c`, and `kernel/sys.c` in a single-process, single-thread environment.
-/

@[expose] public section

namespace AsmCore

/-- `futex` command `FUTEX_WAKE` (`1`, `include/uapi/linux/futex.h:12`). -/
def FUTEX_WAKE : BitVec 32 := 1#32

/-- `futex` private-process flag `FUTEX_PRIVATE_FLAG` (`128`, `include/uapi/linux/futex.h:26`). -/
def FUTEX_PRIVATE_FLAG : BitVec 32 := 128#32

/-- `futex` private wake operation `FUTEX_WAKE_PRIVATE` (`FUTEX_WAKE | FUTEX_PRIVATE_FLAG = 129`, `include/uapi/linux/futex.h:59`). -/
def FUTEX_WAKE_PRIVATE : BitVec 32 := 129#32

/-- Serialize `numWords` 64-bit little-endian `cpumask_t` words masked to `[0, nrCpuIds)` bits,
    ensuring at least CPU 0 is active when `words` masks to all-zero (`cpumask_and(&p->cpus_mask,
    cpu_active_mask)` on a running thread always contains at least one active CPU). -/
def encodeSchedAffinityMask (nrCpuIds : Nat) (words : List (BitVec 64)) (numWords : Nat) :
    List (BitVec 8) :=
  let masked := (List.range numWords).map fun i =>
    let rem := nrCpuIds - i * 64
    let mask64 : BitVec 64 :=
      if rem == 0 then 0#64
      else if rem ≥ 64 then BitVec.allOnes 64
      else (1#64 <<< rem) - 1#64
    (words.getD i 0#64) &&& mask64
  let nonEmpty :=
    if masked.all (· == 0#64) then
      match masked with
      | [] => []
      | w0 :: ws => (w0 ||| 1#64) :: ws
    else
      masked
  nonEmpty.flatMap leBytes64

/-- `set_tid_address(tidptr)` (`kernel/fork.c:1866`): records `clear_child_tid`
    (`[INTENTIONAL_SCOPE]`: no-op in single-threaded execution without `CLONE_CHILD_CLEARTID`)
    without dereferencing `tidptr`, and always succeeds returning `SIM_TID = 1`. -/
def execSetTidAddress (_abi : SyscallAbi) (_args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  SyscallResult.retVal mem os SIM_TID

/-- `getpid()` (`kernel/sys.c:966`) and `gettid()` (`kernel/sys.c:979`): return `SIM_TID = 1`
    in the single-process, single-thread model (`[INTENTIONAL_SCOPE]`). -/
def execGetpid (_abi : SyscallAbi) (_args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  SyscallResult.retVal mem os SIM_TID

/-- Relational `sched_getaffinity(pid, cpusetsize, mask)` (`kernel/sched/syscalls.c:1278,1307`),
    non-deterministically quantifying over host CPU counts `nrCpuIds ∈ [1, 8192]`, active CPU
    mask words `words`, and optional `-ENOMEM` / `-EPERM` kernel refusals. -/
def execSchedGetaffinityRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory)
    (os : LinuxOsState) (post : SyscallResult → Prop) : Prop :=
  let pid   := args.a0.truncate 32
  let len32 := args.a1.truncate 32
  let mask  := args.a2
  let vaLim := abi.userVaLimit.toNat
  if (len32 * 8#32) == 0#32 || (len32 &&& 7#32) != 0#32 then
    post (SyscallResult.retVal mem os (-EINVAL))
  else
    ∃ nrCpuIds : Nat, 1 ≤ nrCpuIds ∧ nrCpuIds ≤ 8192 ∧
      if (len32 * 8#32).toNat < nrCpuIds then
        post (SyscallResult.retVal mem os (-EINVAL))
      else
        post (SyscallResult.retVal mem os (-ENOMEM)) ∨
        if pid.slt 0#32 then
          post (SyscallResult.retVal mem os (-ESRCH))
        else if pid != 0#32 && pid != 1#32 then
          post (SyscallResult.trap mem os "unmodeled sched_getaffinity pid")
        else
          post (SyscallResult.retVal mem os (-EPERM)) ∨
          let cpumaskSize := ((nrCpuIds + 63) / 64) * 8
          let retlen := min len32.toNat cpumaskSize
          if !decide (mask.toNat + retlen ≤ vaLim) || !mem.canWrite mask retlen then
            if !decide (mask.toNat + retlen ≤ vaLim) || !mem.canWrite mask 1 then
              post (SyscallResult.retVal mem os EFAULT_RET)
            else
              post (SyscallResult.trap mem os "unmodeled sched_getaffinity partial-fault copy_to_user")
          else
            ∃ words : List (BitVec 64),
              let outBytes := encodeSchedAffinityMask nrCpuIds words (retlen / 8)
              post (SyscallResult.retVal (mem.writeBytes mask outBytes) os (BitVec.ofNat 64 retlen))

/-- `futex(uaddr, futex_op, val, ...)` (`kernel/futex/syscalls.c:108,191` ->
    `kernel/futex/waitwake.c:178` -> `kernel/futex/core.c:514`), modeled for `FUTEX_WAKE` (`1`)
    and `FUTEX_WAKE_PRIVATE` (`129`) in a single-process, single-thread environment. -/
def execFutex (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let uaddr := args.a0
  let op    := args.a1.truncate 32
  let vaLim := abi.userVaLimit.toNat
  if (op &&& 0xffffff7f#32) != FUTEX_WAKE then
    SyscallResult.trap mem os "unmodeled futex op"
  else if uaddr.toNat % 4 != 0 then
    SyscallResult.retVal mem os (-EINVAL)
  else if !decide (uaddr.toNat + 4 ≤ vaLim) then
    SyscallResult.retVal mem os EFAULT_RET
  else if (op &&& FUTEX_PRIVATE_FLAG) != 0#32 || mem.canWrite uaddr 4 then
    SyscallResult.retVal mem os 0#64
  else if !mem.allPerm (·.r) uaddr 4 then
    SyscallResult.retVal mem os EFAULT_RET
  else
    SyscallResult.trap mem os "unmodeled shared futex on non-writable memory"

end AsmCore
