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
# Linux Virtual Memory `madvise` Syscall (`AsmCore.Syscalls.Mm.Madvise`)

Models the Linux `7.3` `madvise` syscall (`mm/madvise.c:2003` `do_madvise`), including upfront
`madvise_behavior_valid` validation (`mm/madvise.c:1527-1568`, `2003-2004`), synchronous
`MADV_DONTNEED` zero-fill (`Mem.zeroNonFrozen`), asynchronous `MADV_FREE` lazy-reclaim marking
(`Mem.madvFreeNonFrozen`, `mm/madvise.c:808` and `mm/rmap.c:2078`), fork-inheritance
`MADV_WIPEONFORK` / `MADV_KEEPONFORK` (`mm/madvise.c:1398-1408`), and no-op behavioral,
transparent-hugepage, and coredump advice constants (`mm/madvise.c:1381-1430`,
`include/uapi/asm-generic/mman-common.h:45-83`).
-/

@[expose] public section

namespace AsmCore

namespace Mem

/-- Zero-fill all non-frozen mapped bytes in `[base, base + len)`, clearing `lazyFree := false` and
    preserving their protection bits (`m.perm`) and `anon` state; frozen and unmapped bytes (and
    bytes outside the range) are unchanged. Used for `madvise(..., MADV_DONTNEED)` on private
    anonymous memory (`mm/madvise.c:936` `madvise_dontneed_free`, which synchronously zaps PTEs so
    subsequent faults allocate fresh zero pages). Never touches frozen bytes. -/
def zeroNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) : Memory :=
  ⟨fun a =>
    if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
      some ((m.perm a).map (fun p => (p, { lazyFree := false, anon := m.isAnon a })), 0#8)
    else
      m.cells a⟩

/-- Mark all non-frozen mapped bytes in `[base, base + len)` with `lazyFree := true`, preserving
    their protection bits (`m.perm`), `anon` state, and byte values; frozen and unmapped bytes (and
    bytes outside the range) are unchanged. Used for `madvise(..., MADV_FREE)` on private anonymous
    memory (`mm/madvise.c:808` `madvise_free_single_vma`, where Linux `7.3` marks folios `lazyfree`
    so `ttu_anon_lazyfree_folio` may asynchronously reclaim unwritten pages to zero at any later
    point until dirtied by a store). Never touches frozen bytes. -/
def madvFreeNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) : Memory :=
  ⟨fun a =>
    if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
      some ((m.perm a).map (fun p => (p, { lazyFree := true, anon := m.isAnon a })), m.read8 a)
    else
      m.cells a⟩

end Mem

/-- Linux `madvise` `advice` constants (`include/uapi/asm-generic/mman-common.h:45-83`). -/
def MADV_NORMAL     : BitVec 64 := 0#64
def MADV_RANDOM     : BitVec 64 := 1#64
def MADV_SEQUENTIAL : BitVec 64 := 2#64
def MADV_WILLNEED   : BitVec 64 := 3#64
def MADV_DONTNEED   : BitVec 64 := 4#64
def MADV_FREE       : BitVec 64 := 8#64
def MADV_HUGEPAGE   : BitVec 64 := 14#64
def MADV_NOHUGEPAGE : BitVec 64 := 15#64
def MADV_DONTDUMP   : BitVec 64 := 16#64
def MADV_DODUMP     : BitVec 64 := 17#64
def MADV_WIPEONFORK : BitVec 64 := 18#64
def MADV_KEEPONFORK : BitVec 64 := 19#64

/-- `madvise(addr, len, advice)` (`mm/madvise.c:2003` `do_madvise`) on non-frozen mapped memory. -/
def execMadvise (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let rawStart := args.a0
  let addr     := abi.untagAddr rawStart
  let len      := args.a1.toNat
  let advice   := (args.a2.truncate 32).signExtend 64
  let size     := pageAlignUp len
  let vaLim    := abi.userVaLimit.toNat
  let isBehaviorValid :=
    BitVec.ult advice 5#64 ||
    (!BitVec.ult advice 8#64 && BitVec.ult advice 26#64) ||
    (!BitVec.ult advice 100#64 && BitVec.ult advice 104#64)
  let isNoopHint :=
    advice == MADV_NORMAL || advice == MADV_RANDOM || advice == MADV_SEQUENTIAL ||
    advice == MADV_WILLNEED || advice == MADV_HUGEPAGE || advice == MADV_NOHUGEPAGE ||
    advice == MADV_DONTDUMP || advice == MADV_DODUMP || advice == MADV_KEEPONFORK
  if !isBehaviorValid then
    SyscallResult.retVal mem os (-EINVAL)
  else if advice != MADV_DONTNEED && advice != MADV_FREE &&
      advice != MADV_WIPEONFORK && !isNoopHint then
    SyscallResult.trap mem os "unmodeled madvise advice"
  else if rawStart.toNat % PAGE_SIZE != 0 || !decide (len ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (rawStart.toNat + size < 2 ^ 64) then
    SyscallResult.retVal mem os (-EINVAL)
  else if len == 0 then
    SyscallResult.retVal mem os 0#64
  else if !decide (addr.toNat + size ≤ vaLim) then
    SyscallResult.trap mem os "madvise range exceeds user VA space"
  else if !mem.allPerm (fun p => !p.frozen) addr size then
    SyscallResult.trap mem os "madvise on frozen memory"
  else if !mem.allPerm (·.mapped) addr size then
    if mem.canMap addr size then
      SyscallResult.retVal mem os (-ENOMEM)
    else
      SyscallResult.trap mem os "madvise on partially mapped range"
  else if (advice == MADV_DONTNEED || advice == MADV_FREE) && !mem.allAnon addr size then
    SyscallResult.trap mem os "madvise on non-anonymous memory"
  else if advice == MADV_WIPEONFORK && !mem.allAnon addr size then
    SyscallResult.retVal mem os (-EINVAL)
  else if advice == MADV_DONTNEED then
    SyscallResult.retVal (mem.zeroNonFrozen addr size) os 0#64
  else if advice == MADV_FREE then
    SyscallResult.retVal (mem.madvFreeNonFrozen addr size) os 0#64
  else
    SyscallResult.retVal mem os 0#64

end AsmCore
