/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ModelSyscalls
public import ProofLib.Core.ModelVmSyscallsCore
import ProofLib.Core.Model

/-!
# Raw Virtual-Memory Syscall Soundness: `brk` & Anonymous `mmap` (`ProofLib.Core.ModelVmSyscalls`)

- **Layer / Role**: Internal engine VM syscall model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core`).
- **Purpose**: AArch64 `RawStepAt4Oom` soundness wrappers for `SYS_brk` (`214`) and anonymous
  `SYS_mmap` (`222`), delegating all memory and VA-slot transitions to the architecture-neutral
  `ProofLib.Core.ModelVmSyscallsCore` `*_oom` rules via `rawStepAt4Oom_of_linuxSyscallStepOom_eq`,
  together with spatial disjointness lemmas for `fragProtNone` and `fragPtsToUninit`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64

local infixr:65 " ⊙ " => Iris.ORA.op

/-! ## 1. Shared Syscall Dispatch & Cell Helpers -/

theorem dataCellRel_congr_cells {m m' : Memory} {a : BitVec 64} {c : DataCellUR}
    (hcells : m'.cells a = m.cells a) (h : DataCellRel m a c) : DataCellRel m' a c :=
  LinuxMem.dataCellRel_congr_cells hcells h

/-- Dispatch premise for `SYS_BRK` (`214`) over `Syscall.standard`. -/
theorem syscall_standard_brk_dispatch :
    ∀ s s' : State, s.readReg64 .x8 = SYS_BRK →
      Syscall.standard s s' →
      AsmCore.SyscallHandlerRel.ofFn AsmCore.execBrk Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
        (fun r => s' = Arm64.applySyscallResult s r) :=
  syscall_standard_det_dispatch rfl fun _ => rfl

/-- Dispatch premise for `SYS_MMAP` (`222`) over `Syscall.standard`. -/
theorem syscall_standard_mmap_dispatch :
    ∀ s s' : State, s.readReg64 .x8 = SYS_MMAP →
      Syscall.standard s s' →
      AsmCore.execMmapRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
        (fun r => s' = Arm64.applySyscallResult s r) :=
  fun _ _ hx8 hs' => (syscall_standard_of_find hx8 rfl).mp hs'

/-! ## 2. `SYS_brk` (`214`) -/

/-- `SYS_brk` (`214`) query (`rb.x0 = 0#64` or `rb.x0 < brkStart`): returns `curBrk` in `X0` with
    memory and `brkOwn` unchanged. -/
theorem step_sys_brk_query_raw {pc : BitVec 64} {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hq : rb.x0 = 0#64 ∨ rb.x0.ult brkStart = true) :
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragBrk brkStart curBrk))
      iprop(ownFrag (fragRegs { rb with x0 := curBrk }) ∗ ownFrag (fragBrk brkStart curBrk)) := by
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_fragBrk, ownFrag_op]; exact .rfl)
    hnr syscall_standard_brk_dispatch
    (fun _ => linuxStep_brk_query_oom arm64SyscallEnv (curBrk := curBrk) hq)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_fragBrk, ownFrag_op]
      exact .rfl)

/-- `SYS_brk` (`214`) non-shrinking adjustment (`brkStart ≤ rb.x0`, `pageAlignUp curBrk ≤ pageAlignUp rb.x0`,
    `growBytes ≤ g.slotBytes`): disjunctively either succeeds (updating `fragBrk` to `rb.x0`, mapping
    `[oldPage, newPage)` as `fragPtsToUninit ∗ fragAnonRange`, and returning `x0 = rb.x0`) OR fails
    if the `[oldPage, newPage + BRK_GUARD_GAP)` guard range collides with an existing mapping
    (preserving `fragBrk`, `fragPhysMem`, and `fragVaSlotsAt g 2` and returning `x0 = curBrk`) — with
    zero `allUnmapped` precondition. -/
theorem step_sys_brk_raw_at (g : VaGranularity) {pc : BitVec 64} {rb : MachineRegs}
    {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hnosh : pageAlignUp curBrk.toNat ≤ pageAlignUp rb.x0.toNat)
    (hgrow_le : pageAlignUp rb.x0.toNat - pageAlignUp curBrk.toNat ≤ g.slotBytes) :
    let oldPage := pageAlignUp curBrk.toNat
    let newPage := pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragBrk brkStart curBrk) ∗
            ownFrag (fragPhysMem growBytes) ∗ ownFrag (fragVaSlotsAt g 2))
      iprop((ownFrag (fragRegs { rb with x0 := rb.x0 }) ∗
             ownFrag (fragBrk brkStart rb.x0) ∗
             ownFrag (fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes) ∗
             ownFrag (fragAnonRange (BitVec.ofNat 64 oldPage) growBytes)) ∨
            (ownFrag (fragRegs { rb with x0 := curBrk }) ∗
             ownFrag (fragBrk brkStart curBrk) ∗
             ownFrag (fragPhysMem growBytes) ∗
             ownFrag (fragVaSlotsAt g 2))) := by
  intro oldPage newPage growBytes
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragBrk, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt,
          ownFrag_op]; exact .rfl)
    hnr syscall_standard_brk_dispatch
    (fun _ => linuxStep_brk_at_oom arm64SyscallEnv g hne0 hge_start hnosh
      (Nat.le_trans hgrow_le g.slotBytes_le_maxVmaBytes))
    (fun ret fPost h => by
      rcases h with ⟨hret, hf⟩ | ⟨hret, hf⟩
      · subst hret; subst hf
        simp only [ofLinux_op, ofLinux_fragBrk, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
          ownFrag_op]
        exact Iris.BI.or_intro_l
      · subst hret; subst hf
        simp only [ofLinux_op, ofLinux_fragBrk, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt,
          ownFrag_op]
        exact Iris.BI.or_intro_r)

theorem step_sys_brk_raw {pc : BitVec 64} {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hnosh : pageAlignUp curBrk.toNat ≤ pageAlignUp rb.x0.toNat)
    (hgrow36 : pageAlignUp rb.x0.toNat - pageAlignUp curBrk.toNat ≤ 2 ^ 36) :
    let oldPage := pageAlignUp curBrk.toNat
    let newPage := pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragBrk brkStart curBrk) ∗
            ownFrag (fragPhysMem growBytes) ∗ ownFrag (fragVaSlots 2))
      iprop((ownFrag (fragRegs { rb with x0 := rb.x0 }) ∗
             ownFrag (fragBrk brkStart rb.x0) ∗
             ownFrag (fragPtsToUninit (BitVec.ofNat 64 oldPage) growBytes) ∗
             ownFrag (fragAnonRange (BitVec.ofNat 64 oldPage) growBytes)) ∨
            (ownFrag (fragRegs { rb with x0 := curBrk }) ∗
             ownFrag (fragBrk brkStart curBrk) ∗
             ownFrag (fragPhysMem growBytes) ∗
             ownFrag (fragVaSlots 2))) :=
  step_sys_brk_raw_at .gib64 halign hnr hne0 hge_start hnosh hgrow36

/-! ## 3. Anonymous `SYS_mmap` (`222`) -/

/-- Unlimited-size OOM-mode anonymous `SYS_mmap` (`222`) with `PROT_NONE`: requires
    `fragOomAllowed ∗ fragVaSlotsAt .gib64 1` (zero physical memory, zero VA slot consumption, no
    upper bound on `rb.x1.toNat`), returning `fragOomAllowed ∗ fragVaSlotsAt .gib64 1 ∗
    fragProtNone base size ∗ fragAnonRange base size` on success or transitioning to
    `.OutOfMemory` on virtual-address exhaustion. -/
theorem step_sys_mmap_anon_protNone_oom_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag fragOomAllowed ∗ ownFrag (fragVaSlotsAt .gib64 1))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag fragOomAllowed ∗
        ownFrag (fragVaSlotsAt .gib64 1) ∗
        ownFrag (fragProtNone base size) ∗
        ownFrag (fragAnonRange base size)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragOomAllowed, ofLinux_fragVaSlotsAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_anon_protNone_oom arm64SyscallEnv hlen_pos hprot hflags hoff0)
    (fun ret fPost ⟨hmin, hpg, hlim, hf⟩ => by
      subst hf
      simp only [ofLinux_op, ofLinux_fragOomAllowed, ofLinux_fragVaSlotsAt, ofLinux_fragProtNone,
        ofLinux_fragAnonRange, ownFrag_op]
      exact Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg, hlim⟩ .rfl))

/-- Anonymous `SYS_mmap` (`222`) with `PROT_NONE` (`0` physical memory charged, `fragVaSlotsAt g 2`
    consumed): always succeeds (`∃ base, ValidMmapAddr s.mem base size`) when `0 < len` and
    `pageAlignUp len ≤ g.maxVmaBytes`. -/
theorem step_sys_mmap_anon_protNone_raw_at (g : VaGranularity) {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragVaSlotsAt g 2))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragProtNone base size) ∗
        ownFrag (fragAnonRange base size)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_fragVaSlotsAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_anon_protNone_at_oom arm64SyscallEnv g hlen_pos hsize hprot hflags hoff0)
    (fun ret fPost ⟨hmin, hpg, hlim, hf⟩ => by
      subst hf
      simp only [ofLinux_op, ofLinux_fragProtNone, ofLinux_fragAnonRange, ownFrag_op]
      exact Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg, hlim⟩ .rfl))

theorem step_sys_mmap_anon_protNone_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragVaSlots 2))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragProtNone base size) ∗
        ownFrag (fragAnonRange base size)) :=
  step_sys_mmap_anon_protNone_raw_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` (`fragPhysMem size` charged,
    `fragVaSlotsAt g 2` consumed): always succeeds (`∃ base, ValidMmapAddr s.mem base size` and
    `.OutOfMemory` unreachable) when `0 < len` and `pageAlignUp len ≤ g.maxVmaBytes`. -/
theorem step_sys_mmap_anon_rw_raw_at (g : VaGranularity) {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗ ownFrag (fragVaSlotsAt g 2))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsToUninit base size) ∗
        ownFrag (fragAnonRange base size)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_anon_rw_at_oom arm64SyscallEnv g hlen_pos hsize hprot hflags hoff0)
    (fun ret fPost ⟨hmin, hpg, hlim, hf⟩ => by
      subst hf
      simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ownFrag_op]
      exact Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg, hlim⟩ .rfl))

theorem step_sys_mmap_anon_rw_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗ ownFrag (fragVaSlots 2))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsToUninit base size) ∗
        ownFrag (fragAnonRange base size)) :=
  step_sys_mmap_anon_rw_raw_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` (`fragPhysMem size` charged,
    `fragVaSlotsAt g 2` consumed), exposing Linux's zero-filled
    `fragPtsTo base (.own 1) (List.replicate size 0#8)` pages. -/
theorem step_sys_mmap_anon_rw_zero_raw_at (g : VaGranularity) {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗ ownFrag (fragVaSlotsAt g 2))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsTo base (.own 1) (List.replicate size 0#8)) ∗
        ownFrag (fragAnonRange base size)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_anon_rw_zero_at_oom arm64SyscallEnv g hlen_pos hsize hprot hflags hoff0)
    (fun ret fPost ⟨hmin, hpg, hlim, hf⟩ => by
      subst hf
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragAnonRange, ownFrag_op]
      exact Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg, hlim⟩ .rfl))

theorem step_sys_mmap_anon_rw_zero_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗ ownFrag (fragVaSlots 2))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsTo base (.own 1) (List.replicate size 0#8)) ∗
        ownFrag (fragAnonRange base size)) :=
  step_sys_mmap_anon_rw_zero_raw_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

theorem step_sys_mmap_anon_rw_vma_raw_at (g : VaGranularity) {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗ ownFrag (fragVaSlotsAt g 2))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsToUninit base size) ∗
        ownFrag (fragAnonRange base size) ∗
        ownFrag (fragVmaTokenAt g base size)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_anon_rw_vma_at_oom arm64SyscallEnv g hlen_pos hsize hprot hflags hoff0)
    (fun ret fPost ⟨hmin, hpg, hlim, hf⟩ => by
      subst hf
      simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
        ofLinux_fragVmaTokenAt, ownFrag_op]
      exact Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg, hlim⟩ .rfl))

theorem step_sys_mmap_anon_rw_vma_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗ ownFrag (fragVaSlots 2))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsToUninit base size) ∗
        ownFrag (fragAnonRange base size) ∗
        ownFrag (fragVmaToken base size)) :=
  step_sys_mmap_anon_rw_vma_raw_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

theorem step_sys_mmap_anon_rw_zero_vma_raw_at (g : VaGranularity) {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗ ownFrag (fragVaSlotsAt g 2))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsTo base (.own 1) (List.replicate size 0#8)) ∗
        ownFrag (fragAnonRange base size) ∗
        ownFrag (fragVmaTokenAt g base size)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_anon_rw_zero_vma_at_oom arm64SyscallEnv g hlen_pos hsize hprot hflags hoff0)
    (fun ret fPost ⟨hmin, hpg, hlim, hf⟩ => by
      subst hf
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragAnonRange,
        ofLinux_fragVmaTokenAt, ownFrag_op]
      exact Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg, hlim⟩ .rfl))

theorem step_sys_mmap_anon_rw_zero_vma_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗ ownFrag (fragVaSlots 2))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsTo base (.own 1) (List.replicate size 0#8)) ∗
        ownFrag (fragAnonRange base size) ∗
        ownFrag (fragVmaToken base size)) :=
  step_sys_mmap_anon_rw_zero_vma_raw_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- Anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) up to `g.maxLargeVmaBytes` with
    redeemable `vmaTokenAt g`: consumes `vmaTokenSlotCost g size` slots out of
    `k + vmaTokenSlotCost g size` (requiring `g.largeMmapReserve size ≤ k + vmaTokenSlotCost g size`),
    returning `fragVaSlotsAt g k` alongside `fragVmaTokenAt g base size`. -/
theorem step_sys_mmap_anon_rw_vma_large_raw_at (g : VaGranularity) {pc : BitVec 64}
    {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : pageAlignUp rb.x1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk_res : g.largeMmapReserve (pageAlignUp rb.x1.toNat) ≤
      k + vmaTokenSlotCost g (pageAlignUp rb.x1.toNat)) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗
            ownFrag (fragVaSlotsAt g (k + vmaTokenSlotCost g size)))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsToUninit base size) ∗
        ownFrag (fragAnonRange base size) ∗
        ownFrag (fragVmaTokenAt g base size) ∗
        ownFrag (fragVaSlotsAt g k)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_anon_rw_vma_large_at_oom arm64SyscallEnv g (fun _ => ⟨by decide, by decide⟩)
      hlen_pos hsize hprot hflags hoff0 hk_res)
    (fun ret fPost ⟨hmin, hpg, hlim, hf⟩ => by
      subst hf
      simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
        ofLinux_fragVmaTokenAt, ofLinux_fragVaSlotsAt, ownFrag_op]
      exact Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg, hlim⟩ .rfl))

/-- Zero-filled anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) up to `g.maxLargeVmaBytes`
    with redeemable `vmaTokenAt g`: consumes `vmaTokenSlotCost g size` slots out of
    `k + vmaTokenSlotCost g size` (requiring `g.largeMmapReserve size ≤ k + vmaTokenSlotCost g size`),
    returning `fragVaSlotsAt g k` alongside `fragVmaTokenAt g base size`. -/
theorem step_sys_mmap_anon_rw_zero_vma_large_raw_at (g : VaGranularity) {pc : BitVec 64}
    {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : pageAlignUp rb.x1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk_res : g.largeMmapReserve (pageAlignUp rb.x1.toNat) ≤
      k + vmaTokenSlotCost g (pageAlignUp rb.x1.toNat)) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗
            ownFrag (fragVaSlotsAt g (k + vmaTokenSlotCost g size)))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsTo base (.own 1) (List.replicate size 0#8)) ∗
        ownFrag (fragAnonRange base size) ∗
        ownFrag (fragVmaTokenAt g base size) ∗
        ownFrag (fragVaSlotsAt g k)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_anon_rw_zero_vma_large_at_oom arm64SyscallEnv g (fun _ => ⟨by decide, by decide⟩)
      hlen_pos hsize hprot hflags hoff0 hk_res)
    (fun ret fPost ⟨hmin, hpg, hlim, hf⟩ => by
      subst hf
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragAnonRange,
        ofLinux_fragVmaTokenAt, ofLinux_fragVaSlotsAt, ownFrag_op]
      exact Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg, hlim⟩ .rfl))

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` up to `3 * VaGranularity.gib2.slotBytes`
    (`6 GiB`) under `87380 ≤ k + 4` `.gib2` pigeonhole reserve: consumes `4` `.gib2` slots (leaving
    `fragVaSlotsAt .gib2 k`) and produces `fragPtsToUninit base size ⊙ fragAnonRange base size`. -/
theorem step_sys_mmap_anon_rw_gib2_triple_raw {pc : BitVec 64} {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : pageAlignUp rb.x1.toNat ≤ 3 * VaGranularity.gib2.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk : 87380 ≤ k + 4) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗
            ownFrag (fragVaSlotsAt .gib2 (k + 4)))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsToUninit base size) ∗
        ownFrag (fragAnonRange base size) ∗
        ownFrag (fragVaSlotsAt .gib2 k)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_anon_rw_gib2_triple_oom arm64SyscallEnv (by decide) (by decide)
      hlen_pos hsize hprot hflags hoff0 hk)
    (fun ret fPost ⟨hmin, hpg, hlim, hf⟩ => by
      subst hf
      simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
        ofLinux_fragVaSlotsAt, ownFrag_op]
      exact Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg, hlim⟩ .rfl))

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` up to `3 * VaGranularity.gib2.slotBytes`
    (`6 GiB`) under `87380 ≤ k + 4` `.gib2` pigeonhole reserve: consumes `4` `.gib2` slots (leaving
    `fragVaSlotsAt .gib2 k`) and exposes zero-filled `fragPtsTo base (.own 1) (List.replicate size 0#8)`. -/
theorem step_sys_mmap_anon_rw_zero_gib2_triple_raw {pc : BitVec 64} {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : pageAlignUp rb.x1.toNat ≤ 3 * VaGranularity.gib2.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk : 87380 ≤ k + 4) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPhysMem size) ∗
            ownFrag (fragVaSlotsAt .gib2 (k + 4)))
      iprop(∃ base : BitVec 64,
        ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
         base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
        ownFrag (fragRegs { rb with x0 := base }) ∗
        ownFrag (fragPtsTo base (.own 1) (List.replicate size 0#8)) ∗
        ownFrag (fragAnonRange base size) ∗
        ownFrag (fragVaSlotsAt .gib2 k)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_anon_rw_zero_gib2_triple_oom arm64SyscallEnv (by decide) (by decide)
      hlen_pos hsize hprot hflags hoff0 hk)
    (fun ret fPost ⟨hmin, hpg, hlim, hf⟩ => by
      subst hf
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragAnonRange,
        ofLinux_fragVaSlotsAt, ownFrag_op]
      exact Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg, hlim⟩ .rfl))

/-! ## 4. Spatial Range Disjointness (`ownFrag_*`) -/

private def fragDataExcl (tag : Bool) (addr : BitVec 64) (size : Nat) : MachineFrag :=
  if tag then fragProtNone addr size else fragPtsToUninit addr size

private local instance (tag : Bool) (addr : BitVec 64) (size : Nat) :
    FragOomNeutral (fragDataExcl tag addr size) := by
  cases tag <;> simp only [fragDataExcl, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

private def dataExclTagOfBool (tag : Bool) : DataExclTag :=
  if tag then .protNone else .uninit

private theorem bv64_toNat_sub_of_le_vm {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.toNat_sub]
  have heq : 2 ^ 64 - y.toNat + x.toNat = (x.toNat - y.toNat) + 1 * 2 ^ 64 := by omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Pairwise spatial disjointness for exclusive byte ranges (`fragProtNone` / `fragPtsToUninit`). -/
private theorem ownFrag_fragDataExcl_disjoint {tag1 tag2 : Bool} {a1 a2 : BitVec 64}
    {n1 n2 : Nat} :
    iprop(ownFrag (fragDataExcl tag1 a1 n1) ∗ ownFrag (fragDataExcl tag2 a2 n2)) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ := by
  rw [← ownFrag_op]
  apply ownFrag_pure_of_rel
  intro s hrel
  by_cases hn1 : n1 = 0
  · exact Or.inl hn1
  · by_cases hn2 : n2 = 0
    · exact Or.inr (Or.inl hn2)
    · by_cases h12 : a1.toNat + n1 ≤ a2.toNat
      · exact Or.inr (Or.inr (Or.inl h12))
      · by_cases h21 : a2.toNat + n2 ≤ a1.toNat
        · exact Or.inr (Or.inr (Or.inr h21))
        · exfalso
          have hr1 : MachineRelProp s (fragDataExcl tag1 a1 n1) :=
            machineRelProp_mono hrel ⟨_, rfl⟩
          have hr2 : MachineRelProp s (fragDataExcl tag2 a2 n2) :=
            machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
          by_cases hlen1 : n1 ≤ 2 ^ 64
          · by_cases hlen2 : n2 ≤ 2 ^ 64
            · let a : BitVec 64 := if a1.toNat ≤ a2.toNat then a2 else a1
              have hidx1 : (a - a1).toNat < n1 := by
                dsimp only [a]
                by_cases hle : a1.toNat ≤ a2.toNat
                · simp only [hle, ↓reduceIte]
                  rw [bv64_toNat_sub_of_le_vm hle]; omega
                · simp only [hle, ↓reduceIte, BitVec.sub_self]
                  change 0 < n1; omega
              have hidx2 : (a - a2).toNat < n2 := by
                dsimp only [a]
                by_cases hle : a1.toNat ≤ a2.toNat
                · simp only [hle, ↓reduceIte, BitVec.sub_self]
                  change 0 < n2; omega
                · simp only [hle, ↓reduceIte]
                  rw [bv64_toNat_sub_of_le_vm (by omega)]; omega
              have hf1 : (fragDataExcl tag1 a1 n1).dataMem a =
                  some (.inl (.excl ⟨dataExclTagOfBool tag1⟩)) := by
                cases tag1 <;>
                  simp only [fragDataExcl, dataExclTagOfBool, fragProtNone, fragPtsToUninit,
                    Bool.false_eq_true, hlen1, hidx1, ↓reduceIte]
              have hf2 : (fragDataExcl tag2 a2 n2).dataMem a =
                  some (.inl (.excl ⟨dataExclTagOfBool tag2⟩)) := by
                cases tag2 <;>
                  simp only [fragDataExcl, dataExclTagOfBool, fragProtNone, fragPtsToUninit,
                    Bool.false_eq_true, hlen2, hidx2, ↓reduceIte]
              have hv : ✓ ((fragDataExcl tag1 a1 n1 • fragDataExcl tag2 a2 n2).dataMem a) :=
                (machineRelProp_valid hrel).2.2.1 a
              change ✓ ((fragDataExcl tag1 a1 n1).dataMem a • (fragDataExcl tag2 a2 n2).dataMem a) at hv
              rw [hf1, hf2] at hv
              exact hv
            · have hd0 : (fragDataExcl tag2 a2 n2).dataMem 0#64 = some .invalid := by
                cases tag2 <;> simp [fragDataExcl, fragProtNone, fragPtsToUninit, hlen2]
              exact hr2.2.2.1 0#64 .invalid hd0
          · have hd0 : (fragDataExcl tag1 a1 n1).dataMem 0#64 = some .invalid := by
              cases tag1 <;> simp [fragDataExcl, fragProtNone, fragPtsToUninit, hlen1]
            exact hr1.2.2.1 0#64 .invalid hd0

theorem ownFrag_fragProtNone_disjoint {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    iprop(ownFrag (fragProtNone a1 n1) ∗ ownFrag (fragProtNone a2 n2)) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ :=
  ownFrag_fragDataExcl_disjoint (tag1 := true) (tag2 := true)

theorem ownFrag_fragPtsToUninit_disjoint_protNone {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    iprop(ownFrag (fragPtsToUninit a1 n1) ∗ ownFrag (fragProtNone a2 n2)) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ :=
  ownFrag_fragDataExcl_disjoint (tag1 := false) (tag2 := true)

theorem ownFrag_fragPtsToUninit_disjoint_uninit {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    iprop(ownFrag (fragPtsToUninit a1 n1) ∗ ownFrag (fragPtsToUninit a2 n2)) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ :=
  ownFrag_fragDataExcl_disjoint (tag1 := false) (tag2 := false)

theorem ownFrag_fragPtsTo_disjoint_protNone {a1 a2 : BitVec 64} {dq : Iris.DFrac}
    {bs : List (BitVec 8)} {n2 : Nat} :
    iprop(ownFrag (fragPtsTo a1 dq bs) ∗ ownFrag (fragProtNone a2 n2)) ⊢
      ⌜bs.length = 0 ∨ n2 = 0 ∨ a1.toNat + bs.length ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ := by
  rw [← ownFrag_op]
  apply ownFrag_pure_of_rel
  intro s hrel
  by_cases hbs : bs.length = 0
  · exact Or.inl hbs
  · by_cases hn2 : n2 = 0
    · exact Or.inr (Or.inl hn2)
    · by_cases h12 : a1.toNat + bs.length ≤ a2.toNat
      · exact Or.inr (Or.inr (Or.inl h12))
      · by_cases h21 : a2.toNat + n2 ≤ a1.toNat
        · exact Or.inr (Or.inr (Or.inr h21))
        · exfalso
          have hr1 : MachineRelProp s (fragPtsTo a1 dq bs) :=
            machineRelProp_mono hrel ⟨_, rfl⟩
          have hr2 : MachineRelProp s (fragProtNone a2 n2) :=
            machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
          obtain ⟨hlen1, _⟩ := machineRelProp_fragPtsTo_read8 hr1
          by_cases hlen2 : n2 ≤ 2 ^ 64
          · let a : BitVec 64 := if a1.toNat ≤ a2.toNat then a2 else a1
            have hidx1 : (a - a1).toNat < bs.length := by
              dsimp only [a]
              by_cases hle : a1.toNat ≤ a2.toNat
              · simp only [hle, ↓reduceIte]
                rw [bv64_toNat_sub_of_le_vm hle]; omega
              · simp only [hle, ↓reduceIte, BitVec.sub_self]
                change 0 < bs.length; omega
            have hidx2 : (a - a2).toNat < n2 := by
              dsimp only [a]
              by_cases hle : a1.toNat ≤ a2.toNat
              · simp only [hle, ↓reduceIte, BitVec.sub_self]
                change 0 < n2; omega
              · simp only [hle, ↓reduceIte]
                rw [bv64_toNat_sub_of_le_vm (by omega)]; omega
            have hf1 : (fragPtsTo a1 dq bs).dataMem a =
                some (.inr (dq, Iris.toAgree (DiscreteVal.mk (bs[(a - a1).toNat]'hidx1)))) := by
              simp only [fragPtsTo, hlen1, hidx1, ↓reduceIte, ↓reduceDIte]
            have hf2 : (fragProtNone a2 n2).dataMem a =
                some (.inl (.excl (DiscreteVal.mk .protNone))) := by
              simp only [fragProtNone, hlen2, hidx2, ↓reduceIte]
            have hv : ✓ ((fragPtsTo a1 dq bs • fragProtNone a2 n2).dataMem a) :=
              (machineRelProp_valid hrel).2.2.1 a
            change ✓ ((fragPtsTo a1 dq bs).dataMem a • (fragProtNone a2 n2).dataMem a) at hv
            rw [hf1, hf2] at hv
            exact hv
          · have hd0 : (fragProtNone a2 n2).dataMem 0#64 = some .invalid := by
              simp [fragProtNone, hlen2]
            exact hr2.2.2.1 0#64 .invalid hd0

end AtomSep
