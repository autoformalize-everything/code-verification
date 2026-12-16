/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ModelVmProtect
import ProofLib.Core.Model
import ProofLib.Core.ModelVmMadviseCore

/-!
# Raw Virtual-Memory Syscall Soundness: Exclusive `brk`, Zero-Filled `MAP_FIXED` `mmap`, & `madvise` (`ProofLib.Core.ModelVmBrkMadvise`)

- **Layer / Role**: Internal engine VM syscall model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core`).
- **Purpose**:
  1. Exclusive deterministic `SYS_brk` (`214`) rules (`step_sys_brk_same_det_raw`,
     `step_sys_brk_grow_zero_det_raw`) delegating to `ProofLib.Core.ModelVmSyscallsCore`.
  2. Zero-filled `MAP_FIXED` anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) rule
     (`step_sys_mmap_fixed_rw_zero_raw`) delegating to `ProofLib.Core.ModelVmSyscallsCore`.
  3. `SYS_madvise` (`233`) rules (`step_sys_madvise_invalid_advice_raw`, `step_sys_madvise_zero_raw`,
     `step_sys_madvise_noop_raw`, `step_sys_madvise_wipeonfork_raw`, `step_sys_madvise_dontneed_raw`,
     `step_sys_madvise_free_raw`) delegating to `ProofLib.Core.ModelVmMadviseCore`.
  4. Lazy-free store recovery (`canWrite_of_fragLazyFree`,
     `machineRelProp_setMem_writeBytes_lazyFree`, `step_mem_write_lazyFree_bupd`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64
open Arm64.Process hiding pageAlignUp

local infixr:65 " ⊙ " => Iris.ORA.op
private local instance : Std.Associative (α := MachineFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := MachineFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

/-! ## 1. Shared `mapZero`, `countPerm`, `zeroNonFrozen`, & `madvFreeNonFrozen` Helpers -/

theorem zeroNonFrozen_preserves_frozen (m : Memory) (base : BitVec 64) (len : Nat) :
    ∀ a, (m.perm a).frozen = true → (m.zeroNonFrozen base len).cells a = m.cells a :=
  LinuxMem.zeroNonFrozen_keepsFrozen m base len

theorem madvFreeNonFrozen_preserves_frozen (m : Memory) (base : BitVec 64) (len : Nat) :
    ∀ a, (m.perm a).frozen = true → (m.madvFreeNonFrozen base len).cells a = m.cells a :=
  LinuxMem.madvFreeNonFrozen_keepsFrozen m base len

theorem countPerm_le (m : Memory) (p : Option Perm → Bool) (addr : BitVec 64) (n : Nat) :
    m.countPerm p addr n ≤ n :=
  LinuxMem.countPerm_le m p addr n

theorem pointwise_of_countPerm_eq_len {m : Memory} {p : Option Perm → Bool}
    {addr : BitVec 64} {n : Nat}
    (h : m.countPerm p addr n = n) {i : Nat} (hi : i < n) :
    p (m.perm (addr + BitVec.ofNat 64 i)) = true :=
  LinuxMem.pointwise_of_countPerm_eq_len h hi

/-- Upgrade any `MachineRelProp (s.setMem (m0.mapZero base size))` assertion from `fragPtsToUninit`
    to zero-filled `fragPtsTo base (.own 1) (List.replicate size 0#8)` when `m0.canMap base size = true`. -/
theorem machineRelProp_upgrade_mapZero_zero {s : State} {m0 : Memory}
    {base : BitVec 64} {size : Nat} {bf : MachineFrag}
    (hsize64 : size ≤ 2 ^ 64)
    (hmap : m0.canMap base size = true)
    (hm1 : MachineRelProp (s.setMem (m0.mapZero base size))
      (fragPtsToUninit base size ⊙ fragAnonRange base size ⊙ bf)) :
    MachineRelProp (s.setMem (m0.mapZero base size))
      (fragPtsTo base (.own 1) (List.replicate size 0#8) ⊙ fragAnonRange base size ⊙ bf) := by
  rw [machineRelProp_iff_linux] at hm1 ⊢
  refine ⟨hm1.1, hm1.2.1, hm1.2.2.1, ?_⟩
  have hlin := hm1.2.2.2
  simp only [toLinux_op, ← ofLinux_fragPtsToUninit, ← ofLinux_fragPtsTo, toLinux_ofLinux] at hlin ⊢
  exact linuxMemRel_upgrade_mapZero_zero hsize64 hmap hlin

/-! ## 2. Exclusive `SYS_brk` (`214`) Rules -/

/-- Deterministic same-page `SYS_brk` (`214`) adjustment (`rb.x0 ≠ 0#64`, `rb.x0 ≥ brkStart`,
    `pageAlignUp rb.x0.toNat = pageAlignUp curBrk.toNat`): updates `fragBrk` to `rb.x0` and returns
    `x0 = rb.x0` with zero physical-memory or VA-slot cost. -/
theorem step_sys_brk_same_det_raw {pc : BitVec 64} {rb : MachineRegs}
    {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hsame_pg : pageAlignUp rb.x0.toNat = pageAlignUp curBrk.toNat) :
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragBrk brkStart curBrk))
      iprop(ownFrag (fragRegs { rb with x0 := rb.x0 }) ∗ ownFrag (fragBrk brkStart rb.x0)) := by
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_fragBrk, ownFrag_op]; exact .rfl)
    hnr syscall_standard_brk_dispatch
    (fun _ => linuxStep_brk_same_det_oom arm64SyscallEnv hne0 hge_start hsame_pg)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_fragBrk, ownFrag_op]
      exact .rfl)

/-- Exclusive deterministic zero-filled `SYS_brk` (`214`) growth: when `lo ≤ oldPage`,
    `oldPage < newPage`, and `newPage + BRK_GUARD_GAP ≤ hi` inside `fragBrkUnmapped lo hi`,
    `SYS_brk(rb.x0)` deterministically succeeds (returning `x0 = rb.x0`, updating `fragBrk` to
    `rb.x0`, advancing the unmapped window to `fragBrkUnmapped newPage hi`, consuming
    `fragPhysMem growBytes`, and yielding exclusive RW zero-initialized bytes
    `fragPtsTo (BitVec.ofNat 64 oldPage) (.own 1) (List.replicate growBytes 0#8)` + `fragAnonRange`). -/
theorem step_sys_brk_grow_zero_det_raw {pc : BitVec 64} {rb : MachineRegs}
    {brkStart curBrk : BitVec 64} {lo hi : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hlo : lo ≤ pageAlignUp curBrk.toNat)
    (hgrow : pageAlignUp curBrk.toNat < pageAlignUp rb.x0.toNat)
    (hhi : pageAlignUp rb.x0.toNat + BRK_GUARD_GAP ≤ hi) :
    let oldPage := pageAlignUp curBrk.toNat
    let newPage := pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragBrk brkStart curBrk) ∗
            ownFrag (fragBrkUnmapped lo hi) ∗ ownFrag (fragPhysMem growBytes))
      iprop(ownFrag (fragRegs { rb with x0 := rb.x0 }) ∗
            ownFrag (fragBrk brkStart rb.x0) ∗
            ownFrag (fragBrkUnmapped newPage hi) ∗
            ownFrag (fragPtsTo (BitVec.ofNat 64 oldPage) (.own 1) (List.replicate growBytes 0#8)) ∗
            ownFrag (fragAnonRange (BitVec.ofNat 64 oldPage) growBytes)) := by
  intro oldPage newPage growBytes
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragBrk, ofLinux_fragBrkUnmapped, ofLinux_fragPhysMem,
          ownFrag_op]; exact .rfl)
    hnr syscall_standard_brk_dispatch
    (fun _ => linuxStep_brk_grow_zero_det_oom arm64SyscallEnv hne0 hge_start hlo hgrow hhi)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragBrk, ofLinux_fragBrkUnmapped, ofLinux_fragPtsTo,
        ofLinux_fragAnonRange, ownFrag_op]
      exact .rfl)

/-! ## 3. Zero-Filled `MAP_FIXED` Anonymous `SYS_mmap` (`222`) -/

/-- `MAP_FIXED` anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` overwriting an owned
    `RawMunmapRegion f rb.x0 size refund` and net commitment `fragPhysMem (size - refund)`:
    consumes `0` `vaSlots`, produces zero-initialized
    `fragPtsTo rb.x0 (.own 1) (List.replicate size 0#8) ∗ fragAnonRange rb.x0 size`, and returns
    `rb.x0` (or terminates with `.OutOfMemory` when `allowOom = true` and physical memory is
    exhausted). -/
theorem step_sys_mmap_fixed_rw_zero_raw {pc : BitVec 64} {rb : MachineRegs}
    {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗ ownFrag (fragPhysMem (size - refund)))
      iprop(ownFrag (fragRegs { rb with x0 := rb.x0 }) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) (List.replicate size 0#8)) ∗
            ownFrag (fragAnonRange rb.x0 size)) := by
  intro size
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPhysMem, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_fixed_rw_zero_oom arm64SyscallEnv hprot hflags hoff0 hpg hmin hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragAnonRange, ownFrag_op]
      exact .rfl)

/-! ## 4. `SYS_madvise` (`233`) Rules -/

private theorem syscall_standard_madvise_dispatch :
    ∀ s s' : State, s.readReg64 .x8 = SYS_MADVISE →
      Syscall.standard s s' →
      AsmCore.SyscallHandlerRel.ofFn AsmCore.execMadvise Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
        (fun r => s' = Arm64.applySyscallResult s r) :=
  syscall_standard_det_dispatch rfl fun _ => rfl

/-- `SYS_madvise` (`233`) with any `advice` whose sign-extended 32-bit `W2` value fails Linux `7.3`'s
    upfront `madvise_behavior_valid` check (`isMadviseBehaviorValid ((rb.x2.truncate 32).signExtend 64) = false`):
    returns `-EINVAL` immediately before alignment, length, or VMA checks, preserving memory and `physMemAvail`. -/
theorem step_sys_madvise_invalid_advice_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hinv : isMadviseBehaviorValid ((rb.x2.truncate 32).signExtend 64) = false) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb))
      iprop(ownFrag (fragRegs { rb with x0 := -EINVAL })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq (fPre := {}) halign
    (by simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]; exact Iris.BI.sep_emp.mpr)
    hnr syscall_standard_madvise_dispatch
    (linuxStep_madvise_invalid_advice arm64SyscallEnv hinv)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]
      exact Iris.BI.sep_emp.mp)

/-- `SYS_madvise` (`233`) with `len = 0` (`rb.x1 = 0#64`) and any modeled `advice`: returns `0`
    without modifying memory or `physMemAvail`. -/
theorem step_sys_madvise_zero_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_DONTNEED ∨ rb.x2 = MADV_FREE ∨ rb.x2 = MADV_WIPEONFORK ∨
      isMadviseNoopHint rb.x2 = true)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen0 : rb.x1 = 0#64)
    (hlim : rb.x0.toNat ≤ USER_VA_LIMIT) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq (fPre := {}) halign
    (by simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]; exact Iris.BI.sep_emp.mpr)
    hnr syscall_standard_madvise_dispatch
    (linuxStep_madvise_zero arm64SyscallEnv hadv hpg hlen0 hlim)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]
      exact Iris.BI.sep_emp.mp)

/-- `SYS_madvise` (`233`) with any behavioral, transparent-hugepage (`MADV_HUGEPAGE = 14`,
    `MADV_NOHUGEPAGE = 15`), or coredump hint (`isMadviseNoopHint rb.x2 = true`) on an owned
    `RawMunmapRegion f rb.x0 size refund`: returns `0` and preserves `ownFrag f` and `physMemAvail`. -/
theorem step_sys_madvise_noop_raw {pc : BitVec 64} {rb : MachineRegs}
    {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : isMadviseNoopHint rb.x2 = true)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f)
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag f) := by
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ownFrag_op]; exact .rfl)
    hnr syscall_standard_madvise_dispatch
    (linuxStep_madvise_noop arm64SyscallEnv hadv hpg hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ownFrag_op]
      exact .rfl)

/-- `SYS_madvise` (`233`) with `MADV_WIPEONFORK` (`18`) on an owned anonymous mapped region
    `RawMunmapRegion f rb.x0 size refund ∗ fragAnonRange rb.x0 size`: returns `0` and preserves
    `ownFrag f`, `fragAnonRange rb.x0 size`, and `physMemAvail`. -/
theorem step_sys_madvise_wipeonfork_raw {pc : BitVec 64} {rb : MachineRegs}
    {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_WIPEONFORK)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗ ownFrag (fragAnonRange rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag f ∗
            ownFrag (fragAnonRange rb.x0 size)) := by
  intro size
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragAnonRange, ownFrag_op]; exact .rfl)
    hnr syscall_standard_madvise_dispatch
    (linuxStep_madvise_wipeonfork arm64SyscallEnv hadv hpg hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragAnonRange, ownFrag_op]
      exact .rfl)

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED` (`4`) on an owned RW anonymous region
    `RawMunmapRegion f rb.x0 size size ∗ fragAnonRange rb.x0 size`: synchronously zero-fills
    `[rb.x0, rb.x0 + size)` to `fragPtsTo rb.x0 (.own 1) (List.replicate size 0#8)` (clearing any
    prior `lazyFree` state), preserves `fragAnonRange rb.x0 size` and `physMemAvail`, and returns `0`. -/
theorem step_sys_madvise_dontneed_raw {pc : BitVec 64} {rb : MachineRegs}
    {f : MachineFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_DONTNEED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) (pageAlignUp rb.x1.toNat)) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗ ownFrag (fragAnonRange rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) (List.replicate size 0#8)) ∗
            ownFrag (fragAnonRange rb.x0 size)) := by
  intro size
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragAnonRange, ownFrag_op]; exact .rfl)
    hnr syscall_standard_madvise_dispatch
    (linuxStep_madvise_dontneed arm64SyscallEnv hadv hpg hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragAnonRange, ownFrag_op]
      exact .rfl)

/-- `SYS_madvise` (`233`) with `MADV_FREE` (`8`) on an owned RW anonymous region
    `RawMunmapRegion f rb.x0 size size ∗ fragAnonRange rb.x0 size`: marks `[rb.x0, rb.x0 + size)`
    as `fragLazyFree rb.x0 size` (write-only until dirtied by a store, or reclaimable/re-zeroable
    via `munmap` / `MAP_FIXED` / `MADV_DONTNEED`), preserves `fragAnonRange rb.x0 size` and
    `physMemAvail`, and returns `0`. -/
theorem step_sys_madvise_free_raw {pc : BitVec 64} {rb : MachineRegs}
    {f : MachineFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_FREE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) (pageAlignUp rb.x1.toNat)) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗ ownFrag (fragAnonRange rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragLazyFree rb.x0 size) ∗
            ownFrag (fragAnonRange rb.x0 size)) := by
  intro size
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragAnonRange, ownFrag_op]; exact .rfl)
    hnr syscall_standard_madvise_dispatch
    (linuxStep_madvise_free arm64SyscallEnv hadv hpg hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragLazyFree, ofLinux_fragAnonRange, ownFrag_op]
      exact .rfl)

/-! ## 5. Store Instruction Recovery Across `fragLazyFree` (`MADV_FREE`) -/

theorem canWrite_of_fragLazyFree {s : State} {ea : BitVec 64} {len : Nat} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragLazyFree ea len • bf)) :
    len ≤ 2 ^ 64 ∧ s.mem.canWrite ea len = true := by
  have hr_lf : MachineRelProp s (fragLazyFree ea len) := machineRelProp_mono hrel ⟨bf, rfl⟩
  have hlen : len ≤ 2 ^ 64 :=
    Classical.byContradiction fun hgt => by
      have hc0 : (fragLazyFree ea len).dataMem 0#64 = some .invalid := by
        simp [fragLazyFree, hgt]
      exact hr_lf.2.2.1 0#64 .invalid hc0
  refine ⟨hlen, ?_⟩
  apply allPerm_of_pointwise
  intro i hi
  let a := ea + BitVec.ofNat 64 i
  have hsub : (a - ea).toNat = i := by
    have hd : a - ea = BitVec.ofNat 64 i := by
      dsimp only [a]; rw [BitVec.add_comm ea, BitVec.add_sub_cancel]
    rw [hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (a - ea).toNat < len := by omega
  have hda : (fragLazyFree ea len).dataMem a = some (.inl (.excl ⟨.lazyFree⟩)) := by
    simp only [fragLazyFree, hlen, hlt, ↓reduceIte]
  have hp : s.mem.perm a = some Perm.rw := hr_lf.2.2.1 a _ hda
  rw [hp]; rfl

theorem machineRelProp_setMem_writeBytes_lazyFree {s : State} {ea : BitVec 64}
    {newBs : List (BitVec 8)} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragLazyFree ea newBs.length • bf)) :
    MachineRelProp (s.setMem (s.mem.writeBytes ea newBs)) (fragPtsTo ea (.own 1) newBs • bf) := by
  obtain ⟨hlen, _⟩ := canWrite_of_fragLazyFree hrel
  rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                    hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                    hr_vas, hr_sa, hr_sas, hr_excl, hr_oracle, hr_oracleIdx⟩
  let m' := s.mem.writeBytes ea newBs
  have hregs_eq : MachineRegs.ofState (s.setMem m') = MachineRegs.ofState s :=
    MachineRegs.ofState_setMem s m'
  refine ⟨by
            show ExclOptRel (fun rb => MachineRegs.ofState (s.setMem m') = rb) (none • bf.regs)
            simp only [hregs_eq]
            exact hr_regs,
          hr_tpidr, ?_, ?_, ?_, hr_brk, hr_phys, hr_fds, hr_fdc,
          hr_stdin, hr_stdout, hr_stderr, hr_fs, ?_, hr_sa, hr_sas, hr_excl,
          hr_oracle, hr_oracleIdx⟩
  · -- `dataMem`
    intro a c hc
    have hpw := writeBytes_pointwise s.mem ea newBs hlen a
    by_cases hidx : (a - ea).toNat < newBs.length
    · simp only [hidx, ↓reduceDIte] at hpw
      have hfl : (fragLazyFree ea newBs.length).dataMem a = some (.inl (.excl ⟨.lazyFree⟩)) := by
        simp only [fragLazyFree, hlen, hidx, ↓reduceIte]
      have hframe := dataCellRel_op_lazyFree_frame_none (m := s.mem) (a := a) (fc := bf.dataMem a)
        fun c0 hc0 => hr_data a c0 (by
          change (fragLazyFree ea newBs.length).dataMem a • bf.dataMem a = some c0
          rw [hfl]; exact hc0)
      obtain ⟨hbf_none, hperm_rw⟩ := hframe
      have hfp : (fragPtsTo ea (.own 1) newBs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (newBs[(a - ea).toNat]'hidx)))) := by
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      change (fragPtsTo ea (.own 1) newBs).dataMem a • bf.dataMem a = some c at hc
      rw [hfp, hbf_none] at hc
      injection hc with hc_eq; subst hc_eq
      refine ⟨Iris.DFrac.valid_own_one, newBs[(a - ea).toNat]'hidx, rfl, hpw.2, hpw.1, ?_⟩
      show m'.perm a = some Perm.rw
      rw [perm_writeBytes]; exact hperm_rw
    · simp only [hidx, ↓reduceDIte] at hpw
      have hfl : (fragLazyFree ea newBs.length).dataMem a = none := by
        simp only [fragLazyFree, hlen, hidx, ↓reduceIte]
      have hfp : (fragPtsTo ea (.own 1) newBs).dataMem a = none := by
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      change (fragPtsTo ea (.own 1) newBs).dataMem a • bf.dataMem a = some c at hc
      rw [hfp] at hc
      have hprev : (fragLazyFree ea newBs.length • bf).dataMem a = some c := by
        change (fragLazyFree ea newBs.length).dataMem a • bf.dataMem a = some c
        rw [hfl]; exact hc
      exact dataCellRel_congr_cells hpw (hr_data a c hprev)
  · -- `codeMem`
    intro a ag hc
    obtain ⟨b, hag, hperm_rx, hnlf, hr8⟩ := hr_code a ag hc
    have hpw := writeBytes_pointwise s.mem ea newBs hlen a
    by_cases hidx : (a - ea).toNat < newBs.length
    · exfalso
      have hfl : (fragLazyFree ea newBs.length).dataMem a = some (.inl (.excl ⟨.lazyFree⟩)) := by
        simp only [fragLazyFree, hlen, hidx, ↓reduceIte]
      have hframe := dataCellRel_op_lazyFree_frame_none (m := s.mem) (a := a) (fc := bf.dataMem a)
        fun c0 hc0 => hr_data a c0 (by
          change (fragLazyFree ea newBs.length).dataMem a • bf.dataMem a = some c0
          rw [hfl]; exact hc0)
      change s.mem.perm a = some Perm.rx at hperm_rx
      rw [hframe.2] at hperm_rx
      cases hperm_rx
    · simp only [hidx, ↓reduceDIte] at hpw
      refine ⟨b, hag, ?_, ?_, ?_⟩
      · show m'.perm a = some Perm.rx; rw [perm_writeBytes]; exact hperm_rx
      · show m'.isLazyFree a = false; simp only [Mem.isLazyFree, m', hpw]; exact hnlf
      · show m'.read8 a = b; simp only [Mem.read8, m', hpw]; exact hr8
  · -- `anonMem`
    intro a ag hc
    obtain ⟨hag, hanon⟩ := hr_anon a ag hc
    refine ⟨hag, fun hmap' => ?_⟩
    have hmap : (s.mem.perm a).mapped = true := by
      change (m'.perm a).mapped = true at hmap'
      rwa [perm_writeBytes] at hmap'
    show m'.isAnon a = true
    rw [isAnon_writeBytes]
    exact hanon hmap
  · -- `vaSlots`
    exact vaSlotsRel_mono_mem hr_vas fun a hp => by
      show m'.perm a = none
      rw [perm_writeBytes]; exact hp

/-- `StateInterp` basic-update step for a memory store onto `MADV_FREE` writable bytes
    `fragLazyFree ea newBs.length`, dirtying the PTE (`lazyFree := false`) and initializing them
    to `fragPtsTo ea (.own 1) newBs`. -/
theorem step_mem_write_lazyFree_bupd {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails) :
    ∀ s : State, s.status = .Running → s.pc = pc →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragLazyFree ea newBs.length))) ⊢
      |==> ∃ nextPc' : BitVec 64,
        iprop(⌜(execInstPure inst s).status = .Running ∧
               (execInstPure inst s).pc = nextPc'⌝ ∗
              StateInterp (execInstPure inst s) ∗
              (⌜nextPc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)))) := by
  intro s hrun hpc
  have hdrop :
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragLazyFree ea newBs.length))) ⊢
      iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragLazyFree ea newBs.length)) := by
    rw [ownFrag_op]
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
  refine hdrop.trans ?_
  have hrel_pre :
      iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragLazyFree ea newBs.length)) ⊢
      iprop(⌜MachineRelProp s (fragRegs rb • fragLazyFree ea newBs.length)⌝ ∗
        (StateInterp s ∗ ownFrag (fragRegs rb • fragLazyFree ea newBs.length))) :=
    assert_pure_l (stateInterp_ownFrag_rel s _)
  refine hrel_pre.trans ?_
  refine pure_sep_elim_l fun hrel0 => ?_
  have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
  have hrel_lf : MachineRelProp s (fragLazyFree ea newBs.length • fragRegs rb) := by
    rw [Iris.ORA.comm]; exact hrel0
  obtain ⟨_, hcw⟩ := canWrite_of_fragLazyFree hrel_lf
  obtain ⟨hst', hpc', hrb', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
    heval s hrun hpc hrb hcw
  refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragLazyFree ea newBs.length)
    (b' := fragRegs rb' • fragPtsTo ea (.own 1) newBs) (fun bf hrel => by
      have hrel_comm : MachineRelProp s (fragLazyFree ea newBs.length • (fragRegs rb • bf)) := by
        have heq : (fragRegs rb • fragLazyFree ea newBs.length) • bf =
            fragLazyFree ea newBs.length • (fragRegs rb • bf) := by ac_rfl
        rw [← heq]; exact hrel
      have hstep1 := machineRelProp_setMem_writeBytes_lazyFree hrel_comm
      have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
          (fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf)) := by
        have heq : fragPtsTo ea (.own 1) newBs • (fragRegs rb • bf) =
            fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf) := by ac_rfl
        rw [← heq]; exact hstep1
      have hstep2 := machineRelProp_update_regs (s := s.setMem (s.mem.writeBytes ea newBs))
        (s' := execInstPure inst s) (rb := rb) (rb' := rb')
        hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1' hsm' hsp'
      rw [← Iris.ORA.assoc]
      exact hstep2)
    (fun h => execInstPure_userVaMapped inst h)
    (execInstPure_sigStateInv inst hst')).trans ?_
  rw [ownFrag_op]
  apply Iris.BIUpdate.mono
  refine Iris.BI.exists_intro_trans nextPc ?_
  refine pure_sep_intro_l ⟨hst', hpc'⟩ ?_
  exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

end AtomSep
