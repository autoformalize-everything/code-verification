/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ModelVmSyscalls
public import ProofLib.Core.ModelSyscallsPpoll
import ProofLib.Core.ModelVmProtectCore

/-!
# Raw Virtual-Memory Syscall Soundness: `mprotect` & `munmap` (`ProofLib.Core.ModelVmProtect`)

- **Layer / Role**: Internal engine VM syscall model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core`).
- **Purpose**: AArch64 `RawStepAt4Oom` soundness wrappers for `SYS_mprotect` (`226`) and
  `SYS_munmap` (`215` via composable `RawMunmapRegion`), delegating all memory and VA-slot
  transitions to the architecture-neutral `ProofLib.Core.ModelVmProtectCore` `*_oom` rules via
  `rawStepAt4Oom_of_linuxSyscallStepOom_eq`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64

local infixr:65 " ⊙ " => Iris.ORA.op

/-! ## 1. `SYS_mprotect` (`226`) -/

private theorem syscall_standard_mprotect_dispatch :
    ∀ s s' : State, s.readReg64 .x8 = SYS_MPROTECT →
      Syscall.standard s s' →
      AsmCore.SyscallHandlerRel.ofFn AsmCore.execMprotect Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
        (fun r => s' = Arm64.applySyscallResult s r) :=
  syscall_standard_det_dispatch rfl fun _ => rfl

/-- `SYS_mprotect` (`226`) with `len = 0`: returns `0` without modifying memory when `addr` is
    page-aligned within `[0, USER_VA_LIMIT]` and `prot ∈ {PROT_NONE, PROT_READ | PROT_WRITE}`. -/
theorem step_sys_mprotect_zero_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_NONE ∨ rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen0 : rb.x1 = 0#64)
    (hlim : rb.x0.toNat ≤ USER_VA_LIMIT) :
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 })) := by
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq (fPre := {}) halign
    (by simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]; exact Iris.BI.sep_emp.mpr)
    hnr syscall_standard_mprotect_dispatch
    (fun _ => linuxStep_mprotect_zero_oom hprot hpg hlen0 hlim)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]
      exact Iris.BI.sep_emp.mp)

/-- `SYS_mprotect` (`226`) setting `PROT_NONE` on `fragPtsToUninit rb.x0 size`: charges `0`
    physical memory, refunds `0` physical memory, and produces `fragProtNone rb.x0 size`. -/
theorem step_sys_mprotect_uninit_to_protNone_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragProtNone rb.x0 size)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mprotect_dispatch
    (fun _ => linuxStep_mprotect_uninit_to_protNone_oom hprot hpg hlen_pos hlim)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_fragProtNone, ownFrag_op]
      exact .rfl)

/-- `SYS_mprotect` (`226`) setting `PROT_READ | PROT_WRITE` on `fragProtNone rb.x0 size`: charges
    `fragPhysMem size` (`countRw = 0`) and produces `fragPtsToUninit rb.x0 size` (or terminates
    with `.OutOfMemory` when `allowOom = true` and physical memory is exhausted). -/
theorem step_sys_mprotect_protNone_to_uninit_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragProtNone rb.x0 size) ∗ ownFrag (fragPhysMem size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPtsToUninit rb.x0 size)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragProtNone, ofLinux_fragPhysMem, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mprotect_dispatch
    (fun _ => linuxStep_mprotect_protNone_to_uninit_oom hprot hpg hlen_pos hlim)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_fragPtsToUninit, ownFrag_op]
      exact .rfl)

/-- `SYS_mprotect` (`226`) setting `PROT_READ | PROT_WRITE` on already-writable
    `fragPtsToUninit rb.x0 size`: charges `0` physical memory (`countRw = size`) and preserves
    `fragPtsToUninit rb.x0 size`. -/
theorem step_sys_mprotect_uninit_to_uninit_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPtsToUninit rb.x0 size)) := by
  intro size
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mprotect_dispatch
    (fun _ => linuxStep_mprotect_uninit_to_uninit_oom hprot hpg hlen_pos hlim)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_fragPtsToUninit, ownFrag_op]
      exact .rfl)

/-- `SYS_mprotect` (`226`) with `PROT_READ | PROT_EXEC` (`0x5`) on `fragCodeAt rb.x0 bs`
    (`bs.length = pageAlignUp rb.x1.toNat`): returns `0` without modifying memory or charging
    `physMem` (handles both `rb.x1 = 0` and `0 < rb.x1.toNat`). -/
theorem step_sys_mprotect_rx_raw {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RX)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_len : bs.length = pageAlignUp rb.x1.toNat) :
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragCodeAt rb.x0 bs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragCodeAt rb.x0 bs)) := by
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_fragCodeAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mprotect_dispatch
    (fun _ => linuxStep_mprotect_rx_oom hprot hpg hlim hbs_len)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_fragCodeAt, ownFrag_op]
      exact .rfl)

/-! ## 2. Composable `RawMunmapRegion` & `SYS_munmap` (`215`) -/

/-- Composable region witness over `[addr, addr + size)` with writable physical-byte count `refund`
    (`countRw addr size = refund`), covering `ptsToUninit`, `ptsToLazyFree`, `protNoneRange`,
    `ptsTo .full`, and contiguous concatenations. -/
inductive RawMunmapRegion : MachineFrag → BitVec 64 → Nat → Nat → Prop where
  | zero (addr : BitVec 64) :
      RawMunmapRegion {} addr 0 0
  | uninit (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      RawMunmapRegion (fragPtsToUninit addr len) addr len len
  | lazyFree (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      RawMunmapRegion (fragLazyFree addr len) addr len len
  | protNone (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      RawMunmapRegion (fragProtNone addr len) addr len 0
  | ptsTo (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
      RawMunmapRegion (fragPtsTo addr (.own 1) bs) addr bs.length bs.length
  | sep {f1 f2 : MachineFrag} {addr : BitVec 64} {n1 n2 r1 r2 : Nat}
      (h1 : RawMunmapRegion f1 addr n1 r1)
      (h2 : RawMunmapRegion f2 (addr + BitVec.ofNat 64 n1) n2 r2)
      (hsum : n1 + n2 ≤ 2 ^ 64) :
      RawMunmapRegion (f1 ⊙ f2) addr (n1 + n2) (r1 + r2)

/-- Lift an AArch64 `RawMunmapRegion` witness into its architecture-neutral `RawMunmapRegionCore`
    preimage under `ofLinux`. -/
theorem RawMunmapRegion.toCore {f : MachineFrag} {addr : BitVec 64} {size refund : Nat}
    (h : RawMunmapRegion f addr size refund) :
    ∃ fCore : LinuxMemFrag, ofLinux fCore = f ∧ RawMunmapRegionCore fCore addr size refund := by
  induction h with
  | zero addr => exact ⟨{}, rfl, .zero addr⟩
  | uninit addr len hlen => exact ⟨LinuxMemFrag.fragPtsToUninit addr len, rfl, .uninit addr len hlen⟩
  | lazyFree addr len hlen => exact ⟨LinuxMemFrag.fragLazyFree addr len, rfl, .lazyFree addr len hlen⟩
  | protNone addr len hlen => exact ⟨LinuxMemFrag.fragProtNone addr len, rfl, .protNone addr len hlen⟩
  | ptsTo addr bs hlen => exact ⟨LinuxMemFrag.fragPtsTo addr (.own 1) bs, rfl, .ptsTo addr bs hlen⟩
  | sep _ _ hsum ih1 ih2 =>
    rcases ih1 with ⟨c1, rfl, hc1⟩
    rcases ih2 with ⟨c2, rfl, hc2⟩
    exact ⟨c1 ⊙ c2, rfl, .sep hc1 hc2 hsum⟩

theorem rawMunmapRegion_bounds {f : MachineFrag} {addr : BitVec 64} {size refund : Nat}
    (h : RawMunmapRegion f addr size refund) :
    size ≤ 2 ^ 64 ∧ refund ≤ size := by
  rcases h.toCore with ⟨_, _, hc⟩
  exact rawMunmapRegionCore_bounds hc

private theorem syscall_standard_munmap_dispatch :
    ∀ s s' : State, s.readReg64 .x8 = SYS_MUNMAP →
      Syscall.standard s s' →
      AsmCore.SyscallHandlerRel.ofFn AsmCore.execMunmap Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
        (fun r => s' = Arm64.applySyscallResult s r) :=
  syscall_standard_det_dispatch rfl fun _ => rfl

/-- `SYS_munmap` (`215`) over any owned `RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund`:
    unmaps `[rb.x0, rb.x0 + size)`, refunds `fragPhysMem refund`, and sets `X0 := 0`. -/
theorem step_sys_munmap_raw {pc : BitVec 64} {rb : MachineRegs} {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f)
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPhysMem refund)) := by
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ownFrag_op]; exact .rfl)
    hnr syscall_standard_munmap_dispatch
    (fun _ => linuxStep_munmap_oom hpg hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_fragPhysMem, ownFrag_op]
      exact .rfl)

/-- `SYS_munmap` (`215`) over an owned `RawMunmapRegion f rb.x0 size refund` paired with its
    redeemable `fragVmaTokenAt g rb.x0 size`: unmaps `[rb.x0, rb.x0 + size)`, refunds both
    `fragPhysMem refund` and `fragVaSlotsAt g 2`, and sets `X0 := 0`. -/
theorem step_sys_munmap_vma_raw_at (g : VaGranularity) {pc : BitVec 64} {rb : MachineRegs}
    {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗ ownFrag (fragVmaTokenAt g rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPhysMem refund) ∗
            ownFrag (fragVaSlotsAt g 2)) := by
  intro size
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragVmaTokenAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_munmap_dispatch
    (fun _ => linuxStep_munmap_vma_at_oom g hpg hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]
      exact .rfl)

theorem step_sys_munmap_vma_exact_raw_at (g : VaGranularity) {pc : BitVec 64} {rb : MachineRegs}
    {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗ ownFrag (fragVmaTokenAt g rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPhysMem refund) ∗
            ownFrag (fragVaSlotsAt g (vmaTokenSlotCost g size))) := by
  intro size
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragVmaTokenAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_munmap_dispatch
    (fun _ => linuxStep_munmap_vma_exact_at_oom g hpg hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]
      exact .rfl)

theorem step_sys_munmap_vma_raw {pc : BitVec 64} {rb : MachineRegs} {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗ ownFrag (fragVmaToken rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPhysMem refund) ∗
            ownFrag (fragVaSlots 2)) :=
  step_sys_munmap_vma_raw_at .gib64 halign hnr hpg hlen_pos hlim hreg

end AtomSep
