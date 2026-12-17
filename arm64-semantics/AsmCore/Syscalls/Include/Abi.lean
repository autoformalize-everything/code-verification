/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.ExecStatus
public import AsmCore.Linux.State
public import AsmCore.Syscalls.Include.Errno
public import AsmCore.Pure.Bytes

/-!
# ISA-Agnostic Linux Syscall ABI & Result Types (`AsmCore.Syscalls.Include.Abi`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose & Key Exports**: Shared Linux UAPI limits (`SIM_TID`, `MAX_RW_COUNT`, `PATH_MAX`,
  `NAME_MAX`), architecture-parameterized ABI record (`SyscallAbi`), register-neutral argument and
  result records (`SyscallArgs`, `SyscallResult`), deterministic and relational handler
  abbreviations (`SyscallHandler`, `SyscallHandlerRel`), and explicit `(nr, rel)` table dispatch
  (`Syscall.dispatch`).
-/

@[expose] public section

namespace AsmCore

/-- Deterministic process and thread ID (`1`) returned by single-thread identity syscalls
    (`[INTENTIONAL_SCOPE]`: `kernel/sys.c:966` `sys_getpid`, `kernel/sys.c:979` `sys_gettid`). -/
def SIM_TID : BitVec 64 := 1#64

/-- Largest byte count a single read or write transfers (`MAX_RW_COUNT = INT_MAX & PAGE_MASK =
    0x7ffff000`, `include/linux/fs.h:2447`). -/
def MAX_RW_COUNT : Nat := 0x7ffff000

/-- Maximum user pathname scan length including NUL (`PATH_MAX = 4096`;
    `include/uapi/linux/limits.h:13`, `fs/namei.c` `getname_flags`). -/
def PATH_MAX : Nat := 4096

/-- Maximum length in bytes of one pathname component (`NAME_MAX = 255`,
    `include/uapi/linux/limits.h:12`), enforced per component at lookup time. -/
def NAME_MAX : Nat := 255

/-- Architecture-specific Linux UAPI parameters consumed by the ISA-neutral syscall handlers:
    - `userVaLimit`: upper bound of the user virtual address space (`TASK_SIZE` / `access_ok`).
    - `untagAddr`: pointer-untagging transform applied by VM syscalls (`untagged_addr`, e.g. TBI
      stripping on AArch64 or identity on ISAs without address tagging).
    - `oDirectory`, `oNofollow`, `oLargefile`: architecture-specific `openat` flag bits
      (`include/uapi/asm-generic/fcntl.h` vs per-arch `uapi/asm/fcntl.h`).
    - `encodeStat`: architecture-specific `struct stat` byte serializer (e.g. `128` bytes on
      `asm-generic/stat.h`).
    - `minSigStkSz`: architecture minimum alternate signal stack size (`MINSIGSTKSZ`).
    - `uapiSaFlags`: architecture `UAPI_SA_FLAGS` mask kept by `do_sigaction`. -/
structure SyscallAbi where
  userVaLimit : BitVec 64
  untagAddr   : BitVec 64 → BitVec 64
  oDirectory  : BitVec 64
  oNofollow   : BitVec 64
  oLargefile  : BitVec 64
  encodeStat  : FsEntry → List (BitVec 8)
  minSigStkSz : BitVec 64
  uapiSaFlags : BitVec 64

/-- ISA-neutral Linux 6-argument syscall invocation frame plus current stack pointer `sp`
    (needed by `sigaltstack` to compute `on_sig_stack`). -/
structure SyscallArgs where
  a0 : BitVec 64 := 0#64
  a1 : BitVec 64 := 0#64
  a2 : BitVec 64 := 0#64
  a3 : BitVec 64 := 0#64
  a4 : BitVec 64 := 0#64
  a5 : BitVec 64 := 0#64
  sp : BitVec 64 := 0#64
  deriving DecidableEq, Repr, Inhabited, BEq

/-- ISA-neutral outcome of a Linux kernel syscall handler. Architecture adapters apply `mem`, `os`,
    and `status`, write `ret` to the ABI return register when `writeRet = true`, and advance the
    program counter past the syscall instruction when `advancePc = true`. -/
structure SyscallResult where
  mem       : Memory
  os        : LinuxOsState
  status    : ExecStatus := .Running
  ret       : BitVec 64 := 0#64
  writeRet  : Bool := true
  advancePc : Bool := true

namespace SyscallResult

/-- Normal syscall return with return register value `ret`, `status := .Running`, and PC advance. -/
def retVal (mem : Memory) (os : LinuxOsState) (ret : BitVec 64) : SyscallResult :=
  { mem, os, status := .Running, ret, writeRet := true, advancePc := true }

/-- Fail-closed trap (`.Exception msg`) without writing the return register or advancing PC. -/
def trap (mem : Memory) (os : LinuxOsState) (msg : String) : SyscallResult :=
  { mem, os, status := .Exception msg, ret := 0#64, writeRet := false, advancePc := false }

/-- Physical or virtual memory exhaustion (`.OutOfMemory`) without writing return or advancing PC. -/
def oom (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  { mem, os, status := .OutOfMemory, ret := 0#64, writeRet := false, advancePc := false }

/-- Terminal status transition (`.Exited`, `.Signaled`, etc.) without writing return or advancing PC. -/
def halt (mem : Memory) (os : LinuxOsState) (status : ExecStatus) : SyscallResult :=
  { mem, os, status, ret := 0#64, writeRet := false, advancePc := false }

end SyscallResult

/-- Signature of a deterministic ISA-neutral Linux syscall handler. -/
abbrev SyscallHandler := SyscallAbi → SyscallArgs → Memory → LinuxOsState → SyscallResult

/-- Signature of a relational ISA-neutral Linux syscall handler in continuation form:
    `h abi args mem os post` holds iff some non-deterministic `SyscallResult` outcome satisfies
    `post`. Instantiating `post := fun r => s' = applySyscallResult s r` yields a direct
    `State → State → Prop` transition relation without an intermediate existential wrapper. -/
abbrev SyscallHandlerRel :=
  SyscallAbi → SyscallArgs → Memory → LinuxOsState → (SyscallResult → Prop) → Prop

/-- Lift a deterministic `SyscallHandler` to a relational `SyscallHandlerRel`. -/
def SyscallHandlerRel.ofFn (h : SyscallHandler) : SyscallHandlerRel :=
  fun abi args mem os post => post (h abi args mem os)

namespace Syscall

/-- Dispatch a Linux syscall number `nr` over an explicit `(nr, rel)` table.
    - `[INTENTIONAL_SCOPE]`: Any syscall number absent from `table` fails closed with
      `.Exception "unmodeled syscall"`. -/
def dispatch (table : List (BitVec 64 × SyscallHandlerRel)) (abi : SyscallAbi)
    (nr : BitVec 64) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  match table.find? (·.1 == nr) with
  | some (_, h) => h abi args mem os post
  | none        => post (SyscallResult.trap mem os "unmodeled syscall")

end Syscall

end AsmCore
