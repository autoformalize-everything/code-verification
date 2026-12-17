/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Mm.Mprotect
public import AsmCore.Syscalls.Mm.Mmap
public import ProofLib.Core.ModelVmSyscallsCore

/-!
# Architecture-Neutral Virtual-Memory Syscall Core: `mprotect` & `munmap` (`ProofLib.Core.ModelVmProtectCore`)

- **Layer / Role**: Internal engine VM syscall library (`ProofLib:Core`, zero ISA-specific
  imports).
- **Purpose**: ISA-agnostic `LinuxSyscallStep` soundness theorems over `LinuxMemFrag` /
  `LinuxMemRel` for:
  1. `AsmCore.execMprotect` (`len = 0`, `fragPtsToUninit` → `fragProtNone`, `fragProtNone` →
     `fragPtsToUninit`, idempotent `fragPtsToUninit`, and idempotent `PROT_READ | PROT_EXEC` on
     `fragCodeAt`).
  2. `AsmCore.execMunmap` over any composable `RawMunmapRegionCore` (without VMA token, redeeming
     `fragVmaTokenAt` for `2` VA slots, or redeeming `fragVmaTokenAt` for exact
     `vmaTokenSlotCost g size` VA slots).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore
open AsmCore.Process hiding pageAlignUp

local infixr:65 " ⊙ " => Iris.ORA.op
private local instance : Std.Associative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

/-! ## Private Helpers -/

private theorem allPerm_rx_of_fragCodeAt {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragCodeAt addr bs)) :
    m.allPerm (· == some Perm.rx) addr bs.length = true := by
  refine LinuxMem.allPerm_of_pointwise fun i hi => ?_
  let a := addr + BitVec.ofNat 64 i
  have hsub : (a - addr).toNat = i := LinuxMem.sub_add_ofNat64_toNat (by omega)
  have hidx : (a - addr).toNat < bs.length := by rw [hsub]; exact hi
  have hfrag : (LinuxMemFrag.fragCodeAt addr bs).codeMem a =
      some (Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx))) := by
    simp only [LinuxMemFrag.fragCodeAt, hlen, hidx, ↓reduceIte, ↓reduceDIte]
  obtain ⟨_, _, hperm, _, _⟩ := hrel.2.1 a _ hfrag
  simpa [a] using hperm

private theorem setPhysMemAvail_sub_zero (os : LinuxOsState) :
    os.setPhysMemAvail (os.physMemAvail - 0) = os := by
  cases os
  rfl

private theorem linuxMemRel_insert_vaSlots_at {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {frame : LinuxMemFrag} (g : VaGranularity) (n : Nat)
    (hrel : LinuxMemRel cfg m os frame)
    (hvas : VaSlotsRelCore cfg m ((LinuxMemFrag.fragVaSlotsAt g n).os.vaSlots • frame.os.vaSlots)) :
    LinuxMemRel cfg m os (LinuxMemFrag.fragVaSlotsAt g n ⊙ frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, _, hsa, hsas, hsm, hsp, hoom⟩
  have hdata_eq : (LinuxMemFrag.fragVaSlotsAt g n ⊙ frame).dataMem = frame.dataMem := by
    funext a; rfl
  have hcode_eq : (LinuxMemFrag.fragVaSlotsAt g n ⊙ frame).codeMem = frame.codeMem := by
    funext a; rfl
  have hanon_eq : (LinuxMemFrag.fragVaSlotsAt g n ⊙ frame).os.anonMem = frame.os.anonMem := by
    funext a; rfl
  have hfds_eq : (LinuxMemFrag.fragVaSlotsAt g n ⊙ frame).os.fds = frame.os.fds := by
    funext fd; rfl
  refine ⟨by rw [hdata_eq]; exact hd,
    by rw [hcode_eq]; exact hc,
    by rw [hanon_eq]; exact ha,
    hbrk,
    by show 0 + frame.os.physBudget.val ≤ os.physMemAvail; have h : frame.os.physBudget.val ≤ os.physMemAvail := hphys; omega,
    by rw [hfds_eq]; exact hfds,
    by show 0 + frame.os.fdCredit.val ≤ freeDynamicFds os.fs; omega,
    hsi, hso, hse, hfs,
    hvas,
    hsa, hsas, hsm, hsp, hoom⟩

/-! ## 1. `mprotect` (`AsmCore.execMprotect`) -/

/-- `mprotect` with `len = 0` when the untagged address is page-aligned and
    `prot ∈ {PROT_NONE, PROT_READ | PROT_WRITE, PROT_READ | PROT_EXEC}`: returns `0` without
    modifying memory or OS state. -/
theorem linuxStep_mprotect_zero_untagged {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE ∨ args.a2 = MMAP_PROT_RW ∨ args.a2 = MMAP_PROT_RX)
    (hpg : (env.abi.untagAddr args.a0).toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  unfold AsmCore.execMprotect
  dsimp only
  have hp_ok :
      (args.a2 != MMAP_PROT_NONE && args.a2 != MMAP_PROT_RW && args.a2 != MMAP_PROT_RX) = false := by
    rcases hprot with h | h | h <;> (rw [h]; decide)
  have hpg_ok : ((env.abi.untagAddr args.a0).toNat % PAGE_SIZE != 0) = false := by
    simp [hpg]
  simp only [hp_ok, hpg_ok, hlen0, BitVec.toNat_ofNat, Nat.zero_mod, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte]

/-- `mprotect` with `len = 0`: returns `0` without modifying memory when `args.a0` is page-aligned
    within `[0, env.cfg.vaLimit]` and `prot ∈ {PROT_NONE, PROT_READ | PROT_WRITE}`. -/
theorem linuxStep_mprotect_zero {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE ∨ args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64)
    (hlim : args.a0.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) :=
  linuxStep_mprotect_zero_untagged
    (hprot.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (by rw [env.untag_of_le args.a0 hlim]; exact hpg)
    hlen0

/-- `mprotect` setting `PROT_NONE` on `fragPtsToUninit args.a0 size`: charges `0` and refunds `0`
    physical memory, leaves OS state unchanged, produces `fragProtNone args.a0 size`, and returns
    `0`. -/
theorem linuxStep_mprotect_uninit_to_protNone {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragPtsToUninit args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragProtNone args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : size ≤ 2 ^ 64 := by dsimp only [size] at *; omega
  have hrel0 : LinuxMemRel env.cfg m os (fragDataExclCore false args.a0 size ⊙ {}) := by
    simpa [fragDataExclCore, LinuxMemFrag.op_empty] using hrel
  obtain ⟨hall_nf, hall_mp, _, _⟩ :=
    linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := true) hsize64 hrel0
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hlen_bound : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
    have := le_pageAlignUp args.a1.toNat
    unfold PAGE_SIZE
    omega
  have hsum_lt64 : args.a0.toNat + size < 2 ^ 64 := by omega
  have hres : AsmCore.execMprotect env.abi args m os =
      SyscallResult.retVal (m.setPermNonFrozen args.a0 size Perm.protNone)
        (os.setVmAccounting os.totalVm (os.dataVm - m.countDataRw os.isStackByte args.a0 size)) 0#64 := by
    unfold AsmCore.execMprotect
    dsimp only
    rw [huntag, hprot, env.vaLimit_eq]
    have hp_ok :
        (MMAP_PROT_NONE != MMAP_PROT_NONE && MMAP_PROT_NONE != MMAP_PROT_RW &&
          MMAP_PROT_NONE != MMAP_PROT_RX) = false := by
      decide
    have hp_rx : (MMAP_PROT_NONE == MMAP_PROT_RX) = false := by decide
    have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
    have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    dsimp only [size] at hall_nf hall_mp hsum_lt64
    simp only [hp_ok, hp_rx, hpg_ok, hlen_ne, hlen_bound, hsum_lt64, hlim, hall_nf, hall_mp,
      beq_self_eq_true, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hres]
  refine ⟨LinuxMem.setPermNonFrozen_keepsFrozen m args.a0 size Perm.protNone,
    rfl, rfl, rfl,
    LinuxMem.setPermNonFrozen_userVaMapped hva args.a0 size Perm.protNone,
    hsig,
    LinuxMemFrag.fragProtNone args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  have hfr' : LinuxMemRel env.cfg m os (fragDataExclCore false args.a0 size ⊙ frame) := by
    simpa [fragDataExclCore] using hfr
  exact (linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := true) hsize64 hfr').2.2.2

/-- `mprotect` setting `PROT_READ | PROT_WRITE` on `fragProtNone args.a0 size`: charges
    `fragPhysMem size` (`countRw = 0`, `.OutOfMemory` unreachable), produces
    `fragPtsToUninit args.a0 size`, and returns `0`. -/
theorem linuxStep_mprotect_protNone_to_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragPhysMem size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPtsToUninit args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : size ≤ 2 ^ 64 := by dsimp only [size] at *; omega
  have hphys_le : size ≤ os.physMemAvail :=
    linuxMemRel_physBudget_le (linuxMemRel_mono_right hrel)
  have hrel0 : LinuxMemRel env.cfg m os
      (fragDataExclCore true args.a0 size ⊙ LinuxMemFrag.fragPhysMem size) := by
    simpa [fragDataExclCore] using hrel
  obtain ⟨hall_nf, hall_mp, hcnt, _⟩ :=
    linuxMemRel_setPermNonFrozen_excl (inTag := true) (outTag := false) hsize64 hrel0
  simp only [↓reduceIte] at hcnt
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hlen_bound : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
    have := le_pageAlignUp args.a1.toNat
    unfold PAGE_SIZE
    omega
  have hsum_lt64 : args.a0.toNat + size < 2 ^ 64 := by omega
  have hres : AsmCore.execMprotect env.abi args m os =
      SyscallResult.retVal (m.setPermNonFrozen args.a0 size Perm.rw)
        ((os.setPhysMemAvail (os.physMemAvail - size)).setVmAccounting os.totalVm
          (os.dataVm + (m.countDataMapped os.isStackByte args.a0 size -
            m.countDataRw os.isStackByte args.a0 size))) 0#64 := by
    unfold AsmCore.execMprotect LinuxOsState.rlimitDataExceeded
    dsimp only
    rw [huntag, hprot, env.vaLimit_eq]
    have hp_ok :
        (MMAP_PROT_RW != MMAP_PROT_NONE && MMAP_PROT_RW != MMAP_PROT_RW &&
          MMAP_PROT_RW != MMAP_PROT_RX) = false := by
      decide
    have hp_rx : (MMAP_PROT_RW == MMAP_PROT_RX) = false := by decide
    have hp_none : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
    have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
    have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    dsimp only [size] at hall_nf hall_mp hcnt hphys_le hsum_lt64
    simp only [hp_ok, hp_rx, hp_none, hpg_ok, hlen_ne, hlen_bound, hsum_lt64, hlim, hall_nf,
      hall_mp, hcnt, Nat.sub_zero, hsig.2.2, hphys_le, decide_true, Bool.not_true, Bool.and_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hres]
  refine ⟨LinuxMem.setPermNonFrozen_keepsFrozen m args.a0 size Perm.rw,
    rfl, rfl, rfl,
    LinuxMem.setPermNonFrozen_userVaMapped hva args.a0 size Perm.rw,
    hsig,
    LinuxMemFrag.fragPtsToUninit args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 : LinuxMemRel env.cfg m os
      (fragDataExclCore true args.a0 size ⊙ (LinuxMemFrag.fragPhysMem size ⊙ frame)) := by
    rwa [show fragDataExclCore true args.a0 size ⊙ (LinuxMemFrag.fragPhysMem size ⊙ frame) =
      (LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragPhysMem size) ⊙ frame by
        simp only [fragDataExclCore, ↓reduceIte]; ac_rfl]
  have h2 := (linuxMemRel_setPermNonFrozen_excl (inTag := true) (outTag := false) hsize64 h1).2.2.2
  exact (linuxMemRel_sub_physBudget (n := size) (by
    rwa [show LinuxMemFrag.fragPhysMem size ⊙ (LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ frame) =
      fragDataExclCore false args.a0 size ⊙ (LinuxMemFrag.fragPhysMem size ⊙ frame) by
        simp only [fragDataExclCore, Bool.false_eq_true, ↓reduceIte]; ac_rfl])).2

/-- Idempotent `mprotect` setting `PROT_READ | PROT_WRITE` on already-writable
    `fragPtsToUninit args.a0 size`: charges `0` physical memory (`countRw = size`), preserves
    `fragPtsToUninit args.a0 size`, and returns `0`. -/
theorem linuxStep_mprotect_uninit_to_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragPtsToUninit args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPtsToUninit args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : size ≤ 2 ^ 64 := by dsimp only [size] at *; omega
  have hrel0 : LinuxMemRel env.cfg m os (fragDataExclCore false args.a0 size ⊙ {}) := by
    simpa [fragDataExclCore, LinuxMemFrag.op_empty] using hrel
  obtain ⟨hall_nf, hall_mp, hcnt, _⟩ :=
    linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := false) hsize64 hrel0
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnt
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hlen_bound : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
    have := le_pageAlignUp args.a1.toNat
    unfold PAGE_SIZE
    omega
  have hsum_lt64 : args.a0.toNat + size < 2 ^ 64 := by omega
  have hres : AsmCore.execMprotect env.abi args m os =
      SyscallResult.retVal (m.setPermNonFrozen args.a0 size Perm.rw)
        (os.setVmAccounting os.totalVm
          (os.dataVm + (m.countDataMapped os.isStackByte args.a0 size -
            m.countDataRw os.isStackByte args.a0 size))) 0#64 := by
    unfold AsmCore.execMprotect LinuxOsState.rlimitDataExceeded
    dsimp only
    rw [huntag, hprot, env.vaLimit_eq]
    have hp_ok :
        (MMAP_PROT_RW != MMAP_PROT_NONE && MMAP_PROT_RW != MMAP_PROT_RW &&
          MMAP_PROT_RW != MMAP_PROT_RX) = false := by
      decide
    have hp_rx : (MMAP_PROT_RW == MMAP_PROT_RX) = false := by decide
    have hp_none : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
    have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
    have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    dsimp only [size] at hall_nf hall_mp hcnt hsum_lt64
    simp only [hp_ok, hp_rx, hp_none, hpg_ok, hlen_ne, hlen_bound, hsum_lt64, hlim, hall_nf,
      hall_mp, hcnt, Nat.sub_self, Nat.zero_le, setPhysMemAvail_sub_zero, hsig.2.2,
      decide_true, Bool.not_true, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hres]
  refine ⟨LinuxMem.setPermNonFrozen_keepsFrozen m args.a0 size Perm.rw,
    rfl, rfl, rfl,
    LinuxMem.setPermNonFrozen_userVaMapped hva args.a0 size Perm.rw,
    hsig,
    LinuxMemFrag.fragPtsToUninit args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  have hfr' : LinuxMemRel env.cfg m os (fragDataExclCore false args.a0 size ⊙ frame) := by
    simpa [fragDataExclCore] using hfr
  exact (linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := false) hsize64 hfr').2.2.2

/-- Idempotent `mprotect` with `PROT_READ | PROT_EXEC` (`0x5`) on `fragCodeAt args.a0 bs`
    (`bs.length = pageAlignUp args.a1.toNat`): returns `0` without modifying memory or charging
    physical memory (handles both `args.a1 = 0` and `0 < args.a1.toNat`). -/
theorem linuxStep_mprotect_rx {env : LinuxSyscallEnv} {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RX)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_len : bs.length = pageAlignUp args.a1.toNat) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragCodeAt args.a0 bs) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragCodeAt args.a0 bs) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hres : AsmCore.execMprotect env.abi args m os = SyscallResult.retVal m os 0#64 := by
    unfold AsmCore.execMprotect
    dsimp only
    rw [huntag, hprot, env.vaLimit_eq]
    have hp_ok :
        (MMAP_PROT_RX != MMAP_PROT_NONE && MMAP_PROT_RX != MMAP_PROT_RW &&
          MMAP_PROT_RX != MMAP_PROT_RX) = false := by
      decide
    have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
    rw [hp_ok, hpg_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlen0 : args.a1.toNat = 0
    · simp [hlen0]
    · have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr hlen0
      have hlim48 := env.cfg.vaLimit_le
      have hlen_bound : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
        have := le_pageAlignUp args.a1.toNat
        unfold PAGE_SIZE
        omega
      have hsum_lt64 : args.a0.toNat + pageAlignUp args.a1.toNat < 2 ^ 64 := by omega
      have hbs64 : bs.length ≤ 2 ^ 64 := by omega
      have hall_rx : m.allPerm (· == some Perm.rx) args.a0 (pageAlignUp args.a1.toNat) = true := by
        rw [← hbs_len]
        exact allPerm_rx_of_fragCodeAt hbs64 hrel
      simp only [hlen_ne, hlen_bound, hsum_lt64, hlim, beq_self_eq_true, hall_rx,
        decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragCodeAt args.a0 bs, fun _ h => h, rfl, rfl⟩

/-! ## 2. `munmap` (`AsmCore.execMunmap`) -/

/-- Lift an exclusive `fragDataExclCore inTag addr size` fragment (`fragPtsToUninit` when
    `inTag = false`, `fragProtNone` when `inTag = true`) into `RawMunmapRegionCore`. -/
theorem rawMunmapRegionCore_dataExcl (inTag : Bool) (addr : BitVec 64) (size : Nat)
    (hsize64 : size ≤ 2 ^ 64) :
    RawMunmapRegionCore (fragDataExclCore inTag addr size) addr size (if inTag then 0 else size) := by
  cases inTag with
  | false => exact RawMunmapRegionCore.uninit addr size hsize64
  | true => exact RawMunmapRegionCore.protNone addr size hsize64

private theorem execMunmap_eq_retVal {env : LinuxSyscallEnv} {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {refund : Nat}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hall_nf : m.allPerm (fun p => !p.frozen) args.a0 (pageAlignUp args.a1.toNat) = true)
    (hcnt : m.countRw args.a0 (pageAlignUp args.a1.toNat) = refund) :
    let size := pageAlignUp args.a1.toNat
    AsmCore.execMunmap env.abi args m os =
      SyscallResult.retVal (m.unmapNonFrozen args.a0 size)
        (((os.setPhysMemAvail (os.physMemAvail + refund)).setVmAccounting
          (os.totalVm - m.countPerm (·.mapped) args.a0 size)
          (os.dataVm - m.countDataRw os.isStackByte args.a0 size)).clearStackRange args.a0 size) 0#64 := by
  unfold AsmCore.execMunmap
  dsimp only
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
  have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  rw [huntag, env.vaLimit_eq]
  simp only [hpg_ok, hlen_ne, hlim, hall_nf, hcnt, decide_true, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- `munmap` over any owned `RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund`:
    unmaps `[args.a0, args.a0 + size)`, drops `f`, refunds `fragPhysMem refund`, and returns `0`. -/
theorem linuxStep_munmap {env : LinuxSyscallEnv} {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      f onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPhysMem refund) := by
  let size := pageAlignUp args.a1.toNat
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrel0 : LinuxMemRel env.cfg m os (f ⊙ {}) := by simpa [LinuxMemFrag.op_empty] using hrel
  obtain ⟨_, _, hall_nf, _, hcnt, _, _, _, _, _⟩ :=
    linuxMemRel_unmapNonFrozen_region hreg hrel0
  rw [execMunmap_eq_retVal hpg hlen_pos hlim hall_nf hcnt]
  refine ⟨LinuxMem.unmapNonFrozen_keepsFrozen m args.a0 size,
    rfl, rfl, rfl,
    LinuxMem.unmapNonFrozen_userVaMapped hva args.a0 size,
    hsig,
    LinuxMemFrag.fragPhysMem refund,
    fun frame hfr => ?_, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hm1⟩ := linuxMemRel_unmapNonFrozen_region hreg hfr
  exact linuxMemRel_add_physBudget (n := refund) hm1

private theorem linuxStep_munmap_vma_core {env : LinuxSyscallEnv} (g : VaGranularity) (slots : Nat)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund)
    (hredeem : ∀ {m m' : Memory} {va : VaAccount},
      VaSlotsRelCore env.cfg m
        ((LinuxMemFrag.fragVmaTokenAt g args.a0 (pageAlignUp args.a1.toNat)).os.vaSlots • va) →
      (∀ a : BitVec 64, (a - args.a0).toNat < pageAlignUp args.a1.toNat → m'.perm a = none) →
      (∀ a : BitVec 64, m.perm a = none → m'.perm a = none) →
      VaSlotsRelCore env.cfg m' ((LinuxMemFrag.fragVaSlotsAt g slots).os.vaSlots • va)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g slots) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hall_nf, _, hcnt, _, _, _, _, _⟩ :=
    linuxMemRel_unmapNonFrozen_region hreg hrel
  rw [execMunmap_eq_retVal hpg hlen_pos hlim hall_nf hcnt]
  refine ⟨LinuxMem.unmapNonFrozen_keepsFrozen m args.a0 size,
    rfl, rfl, rfl,
    LinuxMem.unmapNonFrozen_userVaMapped hva args.a0 size,
    hsig,
    LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g slots,
    fun frame hfr => ?_, rfl, rfl⟩
  have hfr' : LinuxMemRel env.cfg m os
      (f ⊙ (LinuxMemFrag.fragVmaTokenAt g args.a0 size ⊙ frame)) := by
    rwa [show f ⊙ (LinuxMemFrag.fragVmaTokenAt g args.a0 size ⊙ frame) =
      (f ⊙ LinuxMemFrag.fragVmaTokenAt g args.a0 size) ⊙ frame by ac_rfl]
  obtain ⟨_, _, _, _, _, _, hunmap_in, hunmap_mono, hvas0, hm1⟩ :=
    linuxMemRel_unmapNonFrozen_region hreg hfr'
  have hm1_base : LinuxMemRel env.cfg (m.unmapNonFrozen args.a0 size) os frame :=
    linuxMemRel_mono_right hm1
  have hvas_out : VaSlotsRelCore env.cfg (m.unmapNonFrozen args.a0 size)
      ((LinuxMemFrag.fragVaSlotsAt g slots).os.vaSlots • frame.os.vaSlots) :=
    hredeem hvas0 hunmap_in hunmap_mono
  have hm1_va := linuxMemRel_insert_vaSlots_at g slots hm1_base hvas_out
  have hm2 := linuxMemRel_add_physBudget (n := refund) hm1_va
  rwa [show (LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g slots) ⊙ frame =
    LinuxMemFrag.fragPhysMem refund ⊙ (LinuxMemFrag.fragVaSlotsAt g slots ⊙ frame) by ac_rfl]

/-- `munmap` over an owned `RawMunmapRegionCore f args.a0 size refund` paired with its redeemable
    `fragVmaTokenAt g args.a0 size`: unmaps `[args.a0, args.a0 + size)`, refunds both
    `fragPhysMem refund` and `fragVaSlotsAt g 2`, and returns `0`. -/
theorem linuxStep_munmap_vma_at {env : LinuxSyscallEnv} (g : VaGranularity)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g 2) :=
  linuxStep_munmap_vma_core g 2 hpg hlen_pos hlim hreg fun hvas0 hunmap_in hunmap_mono =>
    vaSlotsRelCore_redeem_vmaToken_at g hvas0 (pageAlignUp_pos hlen_pos) hunmap_in hunmap_mono

/-- `munmap` over an owned `RawMunmapRegionCore f args.a0 size refund` paired with its redeemable
    `fragVmaTokenAt g args.a0 size`: unmaps `[args.a0, args.a0 + size)`, refunds both
    `fragPhysMem refund` and exact `fragVaSlotsAt g (vmaTokenSlotCost g size)`, and returns `0`. -/
theorem linuxStep_munmap_vma_exact_at {env : LinuxSyscallEnv} (g : VaGranularity)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          LinuxMemFrag.fragVaSlotsAt g (vmaTokenSlotCost g size)) :=
  linuxStep_munmap_vma_core g (vmaTokenSlotCost g (pageAlignUp args.a1.toNat))
    hpg hlen_pos hlim hreg fun hvas0 hunmap_in hunmap_mono =>
      vaSlotsRelCore_redeem_vmaToken_exact_at g hvas0 (pageAlignUp_pos hlen_pos) hunmap_in hunmap_mono

/-- `.gib64` specialization of `linuxStep_munmap_vma_at`. -/
theorem linuxStep_munmap_vma {env : LinuxSyscallEnv}
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragVmaToken args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlots 2) :=
  linuxStep_munmap_vma_at .gib64 hpg hlen_pos hlim hreg

/-- Unified `munmap` over any `RawMunmapRegionCore`, optionally redeeming `fragVmaTokenAt g` into
    `fragVaSlotsAt g 2` when `withVma = true`. -/
theorem linuxStep_munmap_region_gen {env : LinuxSyscallEnv} (g : VaGranularity) (withVma : Bool)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 size else {})) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          (if withVma then LinuxMemFrag.fragVaSlotsAt g 2 else {})) := by
  cases withVma with
  | false =>
    simpa [LinuxMemFrag.op_empty] using
      linuxStep_munmap (env := env) (onExit := onExit) (onOom := onOom) hpg hlen_pos hlim hreg
  | true =>
    exact linuxStep_munmap_vma_at g hpg hlen_pos hlim hreg

/-- `munmap` over an exclusive data range (`fragPtsToUninit` when `inTag = false`, refunding
    `size`, or `fragProtNone` when `inTag = true`, refunding `0`), optionally redeeming
    `fragVmaTokenAt g` into `fragVaSlotsAt g 2`. -/
theorem linuxStep_munmap_excl_gen {env : LinuxSyscallEnv} (g : VaGranularity) (inTag withVma : Bool)
    {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    let refund := if inTag then 0 else size
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (fragDataExclCore inTag args.a0 size ⊙
        (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 size else {})) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          (if withVma then LinuxMemFrag.fragVaSlotsAt g 2 else {})) := by
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : pageAlignUp args.a1.toNat ≤ 2 ^ 64 := by omega
  exact linuxStep_munmap_region_gen g withVma hpg hlen_pos hlim
    (rawMunmapRegionCore_dataExcl inTag args.a0 (pageAlignUp args.a1.toNat) hsize64)

/-! ## 3. OOM-Mode-Parameterized `LinuxSyscallStepOom` Rules (`mprotect` & `munmap`) -/

private theorem vaAccount_empty_op_prot (x : VaAccount) : ({} : VaAccount) ⊙ x = x :=
  Iris.UORA.unit_left_id

/-- `AsmCore.execMprotect` is monotonic under increasing `os.physMemAvail`. -/
theorem physOomMono_execMprotect (abi : SyscallAbi) (args : SyscallArgs) :
    PhysOomMono abi (SyscallHandlerRel.ofFn AsmCore.execMprotect) args := by
  refine PhysOomMono.ofDet fun m os big hle => ?_
  unfold AsmCore.execMprotect
  have hrda : ∀ n, (os.setPhysMemAvail big).rlimitDataExceeded n = os.rlimitDataExceeded n := fun _ => rfl
  have hist : (os.setPhysMemAvail big).isStackByte = os.isStackByte := rfl
  have hpa : (os.setPhysMemAvail big).physMemAvail = big := rfl
  by_cases h1 : (args.a2 != MMAP_PROT_NONE && args.a2 != MMAP_PROT_RW && args.a2 != MMAP_PROT_RX) = true
  · simp only [h1, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((abi.untagAddr args.a0).toNat % PAGE_SIZE != 0) = true
    · simp only [h2, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (args.a1.toNat == 0) = true
      · simp only [h3, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (!decide (args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
            !decide ((abi.untagAddr args.a0).toNat + pageAlignUp args.a1.toNat < 2 ^ 64)) = true
        · simp only [h4, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (!decide ((abi.untagAddr args.a0).toNat + pageAlignUp args.a1.toNat ≤ abi.userVaLimit.toNat)) = true
          · simp only [h5, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (args.a2 == MMAP_PROT_RX) = true
            · simp only [h6, ↓reduceIte]
              split
              · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              · split
                · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                · split <;> exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              by_cases h7 : (!m.allPerm (fun p => !p.frozen) (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat)) = true
              · simp only [h7, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              · simp only [h7, Bool.false_eq_true, ↓reduceIte]
                by_cases h8 : (!m.allPerm (·.mapped) (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat)) = true
                · simp only [h8, ↓reduceIte]
                  split <;> exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                · simp only [h8, Bool.false_eq_true, ↓reduceIte]
                  by_cases h9 : (args.a2 == MMAP_PROT_NONE) = true
                  · simp only [h9, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                  · simp only [h9, Bool.false_eq_true, ↓reduceIte]
                    let dg := m.countDataMapped os.isStackByte (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) -
                      m.countDataRw os.isStackByte (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat)
                    by_cases hrl : (decide (dg > 0) && os.rlimitDataExceeded dg) = true
                    · simp only [hist, hrda, dg, hrl, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                    · simp only [hist, hrda, dg, hrl, Bool.false_eq_true, ↓reduceIte]
                      by_cases hphys : pageAlignUp args.a1.toNat -
                          m.countRw (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) ≤ os.physMemAvail
                      · have hphys_big : pageAlignUp args.a1.toNat -
                            m.countRw (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) ≤ big :=
                          Nat.le_trans hphys hle
                        simp only [hpa, decide_eq_true hphys, decide_eq_true hphys_big,
                          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                      · simp only [decide_eq_false hphys, Bool.not_false, ↓reduceIte]
                        exact Or.inl ⟨keepsFrozen_refl m, rfl⟩

/-- `AsmCore.execMunmap` is monotonic under increasing `os.physMemAvail`. -/
theorem physOomMono_execMunmap (abi : SyscallAbi) (args : SyscallArgs) :
    PhysOomMono abi (SyscallHandlerRel.ofFn AsmCore.execMunmap) args := by
  refine PhysOomMono.ofDet fun m os big _ => ?_
  unfold AsmCore.execMunmap
  dsimp only
  by_cases h1 : ((abi.untagAddr args.a0).toNat % PAGE_SIZE != 0 || args.a1.toNat == 0 ||
      !decide ((abi.untagAddr args.a0).toNat + pageAlignUp args.a1.toNat ≤ abi.userVaLimit.toNat)) = true
  · simp only [h1, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!m.allPerm (fun p => !p.frozen) (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat)) = true
    · simp only [h2, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem execMprotect_perm_none_mono (abi : SyscallAbi) (args : SyscallArgs)
    (m : Memory) (os : LinuxOsState) {a : BitVec 64} (ha : m.perm a = none) :
    (AsmCore.execMprotect abi args m os).mem.perm a = none := by
  unfold AsmCore.execMprotect
  dsimp only
  by_cases h1 : (args.a2 != MMAP_PROT_NONE && args.a2 != MMAP_PROT_RW && args.a2 != MMAP_PROT_RX) = true
  · simp only [h1, ↓reduceIte]; exact ha
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((abi.untagAddr args.a0).toNat % PAGE_SIZE != 0) = true
    · simp only [h2, ↓reduceIte]; exact ha
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (args.a1.toNat == 0) = true
      · simp only [h3, ↓reduceIte]; exact ha
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (!decide (args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
            !decide ((abi.untagAddr args.a0).toNat + pageAlignUp args.a1.toNat < 2 ^ 64)) = true
        · simp only [h4, ↓reduceIte]; exact ha
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (!decide ((abi.untagAddr args.a0).toNat + pageAlignUp args.a1.toNat ≤ abi.userVaLimit.toNat)) = true
          · simp only [h5, ↓reduceIte]; exact ha
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (args.a2 == MMAP_PROT_RX) = true
            · simp only [h6, ↓reduceIte]
              split
              · exact ha
              · split
                · exact ha
                · split <;> exact ha
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              by_cases h7 : (!m.allPerm (fun p => !p.frozen) (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat)) = true
              · simp only [h7, ↓reduceIte]; exact ha
              · simp only [h7, Bool.false_eq_true, ↓reduceIte]
                by_cases h8 : (!m.allPerm (·.mapped) (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat)) = true
                · simp only [h8, ↓reduceIte]
                  split <;> exact ha
                · simp only [h8, Bool.false_eq_true, ↓reduceIte]
                  by_cases h9 : (args.a2 == MMAP_PROT_NONE) = true
                  · simp only [h9, ↓reduceIte]
                    exact LinuxMem.setPermNonFrozen_perm_none_mono m _ _ _ ha
                  · simp only [h9, Bool.false_eq_true, ↓reduceIte]
                    split
                    · exact ha
                    · split
                      · exact ha
                      · exact LinuxMem.setPermNonFrozen_perm_none_mono m _ _ _ ha

private theorem execMunmap_perm_none_mono (abi : SyscallAbi) (args : SyscallArgs)
    (m : Memory) (os : LinuxOsState) {a : BitVec 64} (ha : m.perm a = none) :
    (AsmCore.execMunmap abi args m os).mem.perm a = none := by
  unfold AsmCore.execMunmap
  dsimp only
  split
  · exact ha
  · split
    · exact ha
    · exact LinuxMem.unmapNonFrozen_perm_none_mono m _ _ ha

/-- OOM-mode `mprotect` with `len = 0` (untagged address). -/
theorem linuxStep_mprotect_zero_untagged_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE ∨ args.a2 = MMAP_PROT_RW ∨ args.a2 = MMAP_PROT_RX)
    (hpg : (env.abi.untagAddr args.a0).toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) :=
  (linuxStep_mprotect_zero_untagged hprot hpg hlen0).to_oom_of_det_perm_mono rfl rfl rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]) (fun _ _ ⟨_, hf⟩ => by rw [hf])
    fun m os _ _ _ _ ha => execMprotect_perm_none_mono env.abi args m os ha

/-- OOM-mode `mprotect` with `len = 0`. -/
theorem linuxStep_mprotect_zero_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE ∨ args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64)
    (hlim : args.a0.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) :=
  linuxStep_mprotect_zero_untagged_oom
    (hprot.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (by rw [env.untag_of_le args.a0 hlim]; exact hpg)
    hlen0

/-- OOM-mode `mprotect` setting `PROT_NONE` on `fragPtsToUninit`. -/
theorem linuxStep_mprotect_uninit_to_protNone_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragPtsToUninit args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragProtNone args.a0 size) :=
  (linuxStep_mprotect_uninit_to_protNone hprot hpg hlen_pos hlim).to_oom_of_det_perm_mono rfl rfl rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ ha => execMprotect_perm_none_mono env.abi args m os ha

/-- OOM-mode `mprotect` setting `PROT_READ | PROT_WRITE` on `fragProtNone` (may OOM when
    `allowOom = true` and `os.physMemAvail < size`). -/
theorem linuxStep_mprotect_protNone_to_uninit_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragPhysMem size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPtsToUninit args.a0 size) :=
  (linuxStep_mprotect_protNone_to_uninit hprot hpg hlen_pos hlim).to_oom_of_phys_perm_mono
    (physOomMono_execMprotect env.abi args)
    (by change ({} : VaAccount) ⊙ ({} : VaAccount) = {}; exact vaAccount_empty_op_prot _) rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ hP => ⟨hP, fun _ ha => execMprotect_perm_none_mono env.abi args m os ha⟩

/-- OOM-mode idempotent `mprotect` setting `PROT_READ | PROT_WRITE` on `fragPtsToUninit`. -/
theorem linuxStep_mprotect_uninit_to_uninit_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragPtsToUninit args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPtsToUninit args.a0 size) :=
  (linuxStep_mprotect_uninit_to_uninit hprot hpg hlen_pos hlim).to_oom_of_det_perm_mono rfl rfl rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ ha => execMprotect_perm_none_mono env.abi args m os ha

/-- OOM-mode idempotent `mprotect` with `PROT_READ | PROT_EXEC` on `fragCodeAt`. -/
theorem linuxStep_mprotect_rx_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RX)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_len : bs.length = pageAlignUp args.a1.toNat) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragCodeAt args.a0 bs) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragCodeAt args.a0 bs) :=
  (linuxStep_mprotect_rx hprot hpg hlim hbs_len).to_oom_of_det_perm_mono rfl rfl rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ ha => execMprotect_perm_none_mono env.abi args m os ha

/-- OOM-mode `munmap` over any owned `RawMunmapRegionCore`. -/
theorem linuxStep_munmap_oom {env : LinuxSyscallEnv} {allowOom : Bool} {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      f onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPhysMem refund) := by
  have hfos := rawMunmapRegionCore_os hreg
  exact (linuxStep_munmap hpg hlen_pos hlim hreg).to_oom_of_det_perm_mono
    (by rw [hfos]) (by rw [hfos]) (by rw [hfos])
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ ha => execMunmap_perm_none_mono env.abi args m os ha

private theorem vmaTokenPool_not_empty {addr : BitVec 64} {size : Nat} (hpos : 0 < size) :
    ¬ VaPool.Empty { tokens := fun a sz => if (size != 0) && (a == addr && sz == size) then 1 else 0 } := by
  intro h
  have ht := h.2 addr size
  have hne : (size != 0) = true := bne_iff_ne.mpr (by omega)
  simp only [hne, beq_self_eq_true, Bool.and_self, ↓reduceIte] at ht
  omega

private theorem linuxStep_munmap_vma_core_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    (g : VaGranularity) (slots : Nat)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund)
    (hredeem : ∀ {m m' : Memory} {va : VaAccount},
      VaSlotsRelCore env.cfg m
        ((LinuxMemFrag.fragVmaTokenAt g args.a0 (pageAlignUp args.a1.toNat)).os.vaSlots • va) →
      (∀ a : BitVec 64, (a - args.a0).toNat < pageAlignUp args.a1.toNat → m'.perm a = none) →
      (∀ a : BitVec 64, m.perm a = none → m'.perm a = none) →
      VaSlotsRelCore env.cfg m' ((LinuxMemFrag.fragVaSlotsAt g slots).os.vaSlots • va)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g slots) := by
  intro size
  have hfos := rawMunmapRegionCore_os hreg
  have hsize_pos : 0 < size := pageAlignUp_pos hlen_pos
  cases allowOom with
  | false => exact (linuxStep_munmap_vma_core g slots hpg hlen_pos hlim hreg hredeem).toOomFalse
  | true =>
    by_cases hg : g = .gib64
    · subst hg
      refine LinuxSyscallStepOom.ofDetRunning fun m os hva hsig hrel => ?_
      have hrel0 : LinuxMemRel env.cfg m os (f ⊙ {}) := by
        have hs := linuxMemRelOom_stripOom hrel
        have hfs : f.stripOom = f := by
          apply LinuxMemFrag.ext <;> first | rfl | (rw [LinuxMemFrag.stripOom, hfos])
        rw [LinuxMemFrag.stripOom_op, hfs] at hs
        exact hs
      obtain ⟨_, _, hall_nf, _, hcnt, _, _, _, _, _⟩ :=
        linuxMemRel_unmapNonFrozen_region hreg hrel0
      rw [execMunmap_eq_retVal hpg hlen_pos hlim hall_nf hcnt]
      refine ⟨LinuxMem.unmapNonFrozen_keepsFrozen m args.a0 size,
        rfl, rfl, rfl,
        LinuxMem.unmapNonFrozen_userVaMapped hva args.a0 size,
        hsig,
        LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 slots,
        fun frame hfr => ?_, rfl, rfl⟩
      let pTok : VaPool :=
        { tokens := fun a sz => if (size != 0) && (a == args.a0 && sz == size) then 1 else 0 }
      have hpre_va : (f ⊙ LinuxMemFrag.fragVmaTokenAt .gib64 args.a0 size).os.vaSlots =
          VaAccount.ofPool .gib64 pTok := by
        change f.os.vaSlots ⊙ VaAccount.ofPool .gib64 pTok = _
        rw [hfos]; exact vaAccount_empty_op_prot _
      have hpost_va : (LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 slots).os.vaSlots =
          VaAccount.ofPool .gib64 { val := slots } := by
        change ({} : VaAccount) ⊙ VaAccount.ofPool .gib64 { val := slots } = _
        exact vaAccount_empty_op_prot _
      refine linuxMemRelOom_true_of_gib64_strip_upd (p1 := pTok) (p2 := { val := slots })
        hpre_va (vmaTokenPool_not_empty hsize_pos) hpost_va (Or.inl rfl) (fun hin => ?_) hfr
      have hfs : f.stripOom = f := by
        apply LinuxMemFrag.ext <;> first | rfl | (rw [LinuxMemFrag.stripOom, hfos])
      have hpre_strip : (f ⊙ LinuxMemFrag.fragVmaTokenAt .gib64 args.a0 size).stripOom = f := by
        rw [LinuxMemFrag.stripOom_op, hfs]
        have ht : (LinuxMemFrag.fragVmaTokenAt .gib64 args.a0 size).stripOom = {} := rfl
        rw [ht, LinuxMemFrag.op_empty]
      have hpost_strip : (LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 slots).stripOom = {} := by
        rw [LinuxMemFrag.stripOom_op]; exact LinuxMemFrag.empty_op {}
      rw [hpre_strip] at hin
      rw [hpost_strip, LinuxMemFrag.empty_op]
      obtain ⟨_, _, _, _, _, _, _, _, _, hm1⟩ := linuxMemRel_unmapNonFrozen_region hreg hin
      rcases hm1 with ⟨hd, hc, ha, hbrk', _, hfds, hfdc, hsi, hso, hse, hfs', hva',
        hsa, hsas, hsm, hsp, hoom'⟩
      exact ⟨hd, hc, ha, hbrk', Nat.zero_le _, hfds, hfdc, hsi, hso, hse, hfs', hva',
        hsa, hsas, hsm, hsp, hoom'⟩
    · refine (linuxStep_munmap_vma_core g slots hpg hlen_pos hlim hreg hredeem).to_oom_of_phys_non_gib64
        (physOomMono_execMunmap env.abi args) ?_
        (by change f.os.oomMode ⊙ none = none; rw [hfos]; rfl)
        (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
      refine Or.inr ⟨g, hg, ?_⟩
      let pTok : VaPool :=
        { tokens := fun a sz => if (size != 0) && (a == args.a0 && sz == size) then 1 else 0 }
      change ¬ VaPool.Empty ((f.os.vaSlots ⊙ VaAccount.ofPool g pTok).pool g)
      rw [hfos, show ({} : LinuxUR).vaSlots = {} from rfl, vaAccount_empty_op_prot,
        VaAccount.pool_ofPool_self]
      exact vmaTokenPool_not_empty hsize_pos

theorem linuxStep_munmap_vma_at_oom {env : LinuxSyscallEnv} {allowOom : Bool} (g : VaGranularity)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g 2) :=
  linuxStep_munmap_vma_core_oom g 2 hpg hlen_pos hlim hreg fun hvas0 hunmap_in hunmap_mono =>
    vaSlotsRelCore_redeem_vmaToken_at g hvas0 (pageAlignUp_pos hlen_pos) hunmap_in hunmap_mono

theorem linuxStep_munmap_vma_exact_at_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    (g : VaGranularity) {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          LinuxMemFrag.fragVaSlotsAt g (vmaTokenSlotCost g size)) :=
  linuxStep_munmap_vma_core_oom g (vmaTokenSlotCost g (pageAlignUp args.a1.toNat))
    hpg hlen_pos hlim hreg fun hvas0 hunmap_in hunmap_mono =>
      vaSlotsRelCore_redeem_vmaToken_exact_at g hvas0 (pageAlignUp_pos hlen_pos) hunmap_in hunmap_mono

theorem linuxStep_munmap_vma_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragVmaToken args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlots 2) :=
  linuxStep_munmap_vma_at_oom .gib64 hpg hlen_pos hlim hreg

theorem linuxStep_munmap_region_gen_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    (g : VaGranularity) (withVma : Bool)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 size else {})) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          (if withVma then LinuxMemFrag.fragVaSlotsAt g 2 else {})) := by
  cases withVma with
  | false =>
    simpa [LinuxMemFrag.op_empty] using
      linuxStep_munmap_oom (env := env) (allowOom := allowOom)
        (onExit := onExit) (onOom := onOom) hpg hlen_pos hlim hreg
  | true =>
    exact linuxStep_munmap_vma_at_oom g hpg hlen_pos hlim hreg

theorem linuxStep_munmap_excl_gen_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    (g : VaGranularity) (inTag withVma : Bool) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    let refund := if inTag then 0 else size
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (fragDataExclCore inTag args.a0 size ⊙
        (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 size else {})) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          (if withVma then LinuxMemFrag.fragVaSlotsAt g 2 else {})) := by
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : pageAlignUp args.a1.toNat ≤ 2 ^ 64 := by omega
  exact linuxStep_munmap_region_gen_oom g withVma hpg hlen_pos hlim
    (rawMunmapRegionCore_dataExcl inTag args.a0 (pageAlignUp args.a1.toNat) hsize64)

end AtomSep
