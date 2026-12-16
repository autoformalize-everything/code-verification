/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Common
public import AsmCore.Syscalls.Mm.Mmap

/-!
# Linux `mprotect` Syscall (`AsmCore.Syscalls.Mm.Mprotect`)

Defines `MMAP_PROT_RX` (`0x5`) and `execMprotect`, modeling Linux 7.3 `do_mprotect_pkey`
(`mm/mprotect.c:871`) for `PROT_NONE` and `PROT_READ | PROT_WRITE` on non-frozen mapped memory
and idempotent `PROT_READ | PROT_EXEC` on already-`Perm.rx` executable code pages.
-/

@[expose] public section

namespace AsmCore

/-- `mprotect` `prot` argument `PROT_READ | PROT_EXEC` (`0x5`,
    `include/uapi/asm-generic/mman-common.h:10,12`). -/
def MMAP_PROT_RX : BitVec 64 := 0x5#64

/-- Minimal `mprotect(addr, len, prot)` (`mm/mprotect.c:871` `do_mprotect_pkey`) for `PROT_NONE`
    (`0x0`) and `PROT_READ | PROT_WRITE` (`0x3`) on non-frozen mapped memory, plus idempotent
    `PROT_READ | PROT_EXEC` (`0x5`) on already-`Perm.rx` executable code pages. -/
def execMprotect (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let addr  := abi.untagAddr args.a0
  let len   := args.a1.toNat
  let prot  := args.a2
  let size  := pageAlignUp len
  let vaLim := abi.userVaLimit.toNat
  if prot != MMAP_PROT_NONE && prot != MMAP_PROT_RW && prot != MMAP_PROT_RX then
    SyscallResult.trap mem os
      "unmodeled mprotect (only PROT_NONE, PROT_READ|PROT_WRITE, and PROT_READ|PROT_EXEC)"
  else if addr.toNat % PAGE_SIZE != 0 then
    SyscallResult.retVal mem os (-EINVAL)
  else if len == 0 then
    SyscallResult.retVal mem os 0#64
  else if !decide (len ≤ 2 ^ 64 - PAGE_SIZE) || !decide (addr.toNat + size < 2 ^ 64) then
    SyscallResult.retVal mem os (-ENOMEM)
  else if !decide (addr.toNat + size ≤ vaLim) then
    SyscallResult.trap mem os "mprotect range exceeds user VA space"
  else if prot == MMAP_PROT_RX then
    if mem.allPerm (· == some Perm.rx) addr size then
      SyscallResult.retVal mem os 0#64
    else if mem.canMap addr size then
      SyscallResult.retVal mem os (-ENOMEM)
    else if !mem.allPerm (·.mapped) addr size then
      SyscallResult.trap mem os "mprotect on partially mapped range"
    else
      SyscallResult.trap mem os "mprotect PROT_READ|PROT_EXEC on non-RX memory"
  else if !mem.allPerm (fun p => !p.frozen) addr size then
    SyscallResult.trap mem os "mprotect on frozen memory"
  else if !mem.allPerm (·.mapped) addr size then
    if mem.canMap addr size then
      SyscallResult.retVal mem os (-ENOMEM)
    else
      SyscallResult.trap mem os "mprotect on partially mapped range"
  else
    if prot == MMAP_PROT_NONE then
      let oldData := mem.countDataRw os.isStackByte addr size
      SyscallResult.retVal (mem.setPermNonFrozen addr size Perm.protNone)
        (os.setVmAccounting os.totalVm (os.dataVm - oldData)) 0#64
    else
      let oldRw := mem.countRw addr size
      let needed := size - oldRw
      let oldData := mem.countDataRw os.isStackByte addr size
      let newData := mem.countDataMapped os.isStackByte addr size
      let dataGrow := newData - oldData
      if decide (dataGrow > 0) && os.rlimitDataExceeded dataGrow then
        SyscallResult.retVal mem os (-ENOMEM)
      else if !decide (needed ≤ os.physMemAvail) then
        SyscallResult.oom mem os
      else
        SyscallResult.retVal (mem.setPermNonFrozen addr size Perm.rw)
          ((os.setPhysMemAvail (os.physMemAvail - needed)).setVmAccounting os.totalVm (os.dataVm + dataGrow)) 0#64

end AsmCore
