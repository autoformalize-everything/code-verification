/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.BV.Regs
public import ProofLib.Core.SyscallDefs
public import ProofLib.Core.MachineSemantics
public import ProofLib.Core.WorldCore

/-!
# AArch64 Internal Resource Algebra & Machine View Relation (`ProofLib.Core.World`)

- **Layer / Role**: Internal engine algebra (`ProofLib:Proof`, imported privately via
  `ProofLib.Core.Model` into `ProofLib.Logic.Core`).
- **Purpose**: Instantiates the ISA-neutral cameras and view relations from
  `ProofLib.Core.WorldCore` for AArch64 (`MachineRegs`, `Arm64.State`, `Arm64.RegWidth`,
  `arm64VaSlotConfig`, `arm64LinuxCpuView`) and bridges `ProofLib.Core.MachineSemantics`
  (`DiscreteUCMRA.Wrap`, `MachineViewRelFor`, `WorldURFor`, `linuxWorld`).
-/

@[expose] public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

/-! ## AArch64 Virtual-Address Configuration & Invariants -/

/-- AArch64 virtual-address space configuration (`USER_VA_LIMIT = 2 ^ 48`). -/
def arm64VaSlotConfig : VaSlotConfig where
  vaLimit := Arm64.USER_VA_LIMIT
  initSupply := VaGranularity.initSupply
  vaLimit_le := by decide
  vaLimit_ge_base := by decide
  initSupply_ge_one := fun g => by cases g <;> decide
  initSupply_le_numSlots := fun g => by cases g <;> decide
  gap_bound := fun g => by cases g <;> decide

/-- Single-granularity joint invariant tying `p.val` free-slot credits and `p.tokens` redeemable
    VMA tokens to `m` at granularity `g` via interval-gap accounting in `[2 ^ 38, 2 ^ 48)`. -/
abbrev VaPoolRelAt (g : VaGranularity) (m : Memory) (p : VaPool) : Prop :=
  VaPoolRelAtCore arm64VaSlotConfig g m p

/-- Joint invariant tying `va` to `m`: either `brkWin` is inactive (`none`) and at most one
    granularity pool is populated, or `brkWin` exclusively owns an unmapped interval
    `[lo, hi) ⊆ [0, USER_VA_LIMIT)` while every granularity pool is empty. -/
abbrev VaSlotsRel (m : Memory) (va : VaAccount) : Prop :=
  VaSlotsRelCore arm64VaSlotConfig m va

theorem vaPoolRelAt_of_window {g : VaGranularity} {m : Memory} {stackLo stackSize : Nat}
    (hsize : stackSize ≤ 2 * g.slotBytes)
    (hunmap : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < stackLo ∨ stackLo + stackSize ≤ a.toNat) → m.perm a = none) :
    VaPoolRelAt g m { val := g.initSupply } :=
  vaPoolRelAtCore_of_window arm64VaSlotConfig hsize hunmap

theorem vaSlotsRel_of_window (g : VaGranularity) {m : Memory} {stackLo stackSize : Nat}
    (hsize : stackSize ≤ 2 * g.slotBytes)
    (hunmap : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < stackLo ∨ stackLo + stackSize ≤ a.toNat) → m.perm a = none) :
    VaSlotsRel m (VaAccount.ofPool g { val := g.initSupply }) :=
  vaSlotsRelCore_of_window arm64VaSlotConfig g hsize hunmap

theorem vaPoolRelAt_to_gap {g : VaGranularity} {m : Memory} {k : Nat}
    (hk : 0 < k) (hr : VaPoolRelAt g m { val := k }) :
    ∃ (obstacles : List (Nat × Nat)) (stackLo stackSize : Nat),
      stackSize ≤ 2 * g.slotBytes ∧
      (∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat → a.toNat < 2 ^ 48 →
        (a.toNat < stackLo ∨ stackLo + stackSize ≤ a.toNat) →
        (∀ e ∈ obstacles, a.toNat < e.1 ∨ e.1 + e.2 ≤ a.toNat) →
        m.perm a = none) ∧
      (∀ e ∈ obstacles,
        e.2 ≤ g.maxVmaBytes ∨
        (g = .gib2 ∧ e.2 ≤ 3 * g.slotBytes) ∨
        (g = .mib64 ∧ e.2 ≤ VaGranularity.mib64LargeMaxVmaBytes)) ∧
      k + (obstacles.map (fun e => vaObsSlotCost g e.2)).sum ≤ g.initSupply :=
  vaPoolRelAtCore_to_gap arm64VaSlotConfig hk hr

theorem vaSlotsRel_to_gap (g : VaGranularity) {m : Memory} {k : Nat}
    (hk : 0 < k) (hr : VaSlotsRel m (VaAccount.ofPool g { val := k })) :
    ∃ (obstacles : List (Nat × Nat)) (stackLo stackSize : Nat),
      stackSize ≤ 2 * g.slotBytes ∧
      (∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat → a.toNat < 2 ^ 48 →
        (a.toNat < stackLo ∨ stackLo + stackSize ≤ a.toNat) →
        (∀ e ∈ obstacles, a.toNat < e.1 ∨ e.1 + e.2 ≤ a.toNat) →
        m.perm a = none) ∧
      (∀ e ∈ obstacles,
        e.2 ≤ g.maxVmaBytes ∨
        (g = .gib2 ∧ e.2 ≤ 3 * g.slotBytes) ∨
        (g = .mib64 ∧ e.2 ≤ VaGranularity.mib64LargeMaxVmaBytes)) ∧
      k + (obstacles.map (fun e => vaObsSlotCost g e.2)).sum ≤ g.initSupply :=
  vaSlotsRelCore_to_gap arm64VaSlotConfig g hk hr

theorem vaSlotsRel_le_numSlots (g : VaGranularity) {m : Memory} {k : Nat}
    (hr : VaSlotsRel m (VaAccount.ofPool g { val := k })) :
    k ≤ g.numSlots :=
  vaSlotsRelCore_le_numSlots arm64VaSlotConfig g hr

theorem vaSlotsRel_disjoint_granularity {g1 g2 : VaGranularity} {m : Memory} {k1 k2 : Nat}
    (hne : g1 ≠ g2) (h1 : 0 < k1) (h2 : 0 < k2)
    (hr : VaSlotsRel m (VaAccount.ofPool g1 { val := k1 } • VaAccount.ofPool g2 { val := k2 })) :
    False :=
  vaSlotsRelCore_disjoint_granularity arm64VaSlotConfig hne h1 h2 hr

theorem vaSlotsRel_unit (m : Memory) : VaSlotsRel m {} :=
  vaSlotsRelCore_unit arm64VaSlotConfig m

theorem vaPoolRelAt_mono_left {g : VaGranularity} {m : Memory} {p1 p2 : VaPool}
    (hr : VaPoolRelAt g m (VaPool.add p1 p2)) : VaPoolRelAt g m p1 :=
  vaPoolRelAtCore_mono_left hr

theorem vaSlotsRel_mono_left {m : Memory} {va1 va2 : VaAccount}
    (hr : VaSlotsRel m (va1 • va2)) : VaSlotsRel m va1 :=
  vaSlotsRelCore_mono_left hr

/-! ## AArch64 CPU & Machine Fragment Cameras (`CpuFrag`, `MachineFragFor`, `MachineFrag`) -/

/-- Universal AArch64 architectural CPU fragment camera (`CpuFragFor MachineRegs`). -/
abbrev CpuFrag := CpuFragFor MachineRegs

namespace CpuFrag

abbrev ValidProp (f : CpuFrag) : Prop := CpuFragFor.ValidProp f
abbrev coreVal (f : CpuFrag) : CpuFrag := CpuFragFor.coreVal f
abbrev opVal (a b : CpuFrag) : CpuFrag := CpuFragFor.opVal a b

theorem ext {a b : CpuFrag}
    (h1 : a.regs = b.regs) (h2 : a.tpidr = b.tpidr)
    (h3 : a.dataMem = b.dataMem) (h4 : a.codeMem = b.codeMem)
    (h5 : a.exclBound = b.exclBound) : a = b :=
  CpuFragFor.ext h1 h2 h3 h4 h5

@[simp] theorem op_regs (a b : CpuFrag) : (a • b).regs = a.regs • b.regs := rfl
@[simp] theorem op_tpidr (a b : CpuFrag) : (a • b).tpidr = a.tpidr • b.tpidr := rfl
@[simp] theorem op_dataMem (a b : CpuFrag) : (a • b).dataMem = a.dataMem • b.dataMem := rfl
@[simp] theorem op_codeMem (a b : CpuFrag) : (a • b).codeMem = a.codeMem • b.codeMem := rfl
@[simp] theorem op_exclBound (a b : CpuFrag) : (a • b).exclBound = a.exclBound • b.exclBound := rfl
@[simp] theorem unit_eq : (Iris.UORA.unit : CpuFrag) = {} := rfl

end CpuFrag

/-- OS-parameterized AArch64 machine-fragment camera (`MachineFragCore MachineRegs OsUR`). -/
abbrev MachineFragFor (OsUR : Type) := MachineFragCore MachineRegs OsUR

namespace MachineFragFor

export MachineFragCore (regs anonMem brk physBudget fds fdCredit stdin stdout stderr fsEntries
  vaSlots sigActions sigAltStack sigMask sigPending)

@[simp] abbrev cpu {OsUR : Type} (f : MachineFragFor OsUR) : CpuFrag :=
  MachineFragCore.cpu f

@[simp] abbrev ofCpuOs {OsUR : Type} (c : CpuFrag) (o : OsUR) : MachineFragFor OsUR :=
  MachineFragCore.ofCpuOs c o

theorem ext {OsUR : Type} {a b : MachineFragFor OsUR}
    (h1 : MachineFragCore.regs a = MachineFragCore.regs b) (h2 : a.tpidr = b.tpidr)
    (h3 : a.dataMem = b.dataMem) (h4 : a.codeMem = b.codeMem)
    (h5 : a.exclBound = b.exclBound) (h6 : a.os = b.os) : a = b :=
  MachineFragCore.ext h1 h2 h3 h4 h5 h6

theorem ext_cpu_os {OsUR : Type} {a b : MachineFragFor OsUR}
    (hc : a.cpu = b.cpu) (ho : a.os = b.os) : a = b :=
  MachineFragCore.ext_cpu_os hc ho

abbrev ValidProp {OsUR : Type} [Iris.UCMRA OsUR] (f : MachineFragFor OsUR) : Prop :=
  MachineFragCore.ValidProp f

theorem validProp_of_cpu_os {OsUR : Type} [Iris.UCMRA OsUR] {f : MachineFragFor OsUR}
    (hc : ✓ f.cpu) (ho : ✓ f.os) : ValidProp f :=
  MachineFragCore.validProp_of_cpu_os hc ho

theorem validProp_to_cpu {OsUR : Type} [Iris.UCMRA OsUR] {f : MachineFragFor OsUR}
    (hv : ValidProp f) : ✓ f.cpu :=
  MachineFragCore.validProp_to_cpu hv

abbrev coreVal {OsUR : Type} [Iris.UCMRA OsUR] (f : MachineFragFor OsUR) : MachineFragFor OsUR :=
  MachineFragCore.coreVal f

abbrev opVal {OsUR : Type} [Iris.UCMRA OsUR] (a b : MachineFragFor OsUR) : MachineFragFor OsUR :=
  MachineFragCore.opVal a b

@[simp] theorem op_cpu {OsUR : Type} [Iris.UCMRA OsUR]
    (a b : MachineFragFor OsUR) : (a • b).cpu = a.cpu • b.cpu := rfl
@[simp] theorem op_os {OsUR : Type} [Iris.UCMRA OsUR]
    (a b : MachineFragFor OsUR) : (a • b).os = a.os • b.os := rfl
@[simp] theorem unit_cpu {OsUR : Type} [Iris.UCMRA OsUR] :
    (Iris.UORA.unit : MachineFragFor OsUR).cpu = {} := rfl
@[simp] theorem unit_os {OsUR : Type} [Iris.UCMRA OsUR] :
    (Iris.UORA.unit : MachineFragFor OsUR).os = Iris.UORA.unit := rfl

end MachineFragFor

/-- Linux user-space machine fragment (`MachineFragCore MachineRegs LinuxUR`). -/
abbrev MachineFrag := MachineFragCore MachineRegs LinuxUR

namespace MachineFrag

abbrev ValidProp (f : MachineFrag) : Prop := MachineFragFor.ValidProp f
abbrev coreVal (f : MachineFrag) : MachineFrag := MachineFragFor.coreVal f
abbrev opVal (a b : MachineFrag) : MachineFrag := MachineFragFor.opVal a b

/-- Backwards-compatible 19-field extensionality lemma for `MachineFrag`. -/
theorem ext {a b : MachineFrag}
    (h1 : a.regs = b.regs) (h2 : a.tpidr = b.tpidr)
    (h3 : a.dataMem = b.dataMem) (h4 : a.codeMem = b.codeMem)
    (h5 : a.anonMem = b.anonMem) (h6 : a.brk = b.brk)
    (h7 : a.physBudget = b.physBudget) (h8 : a.fds = b.fds)
    (h9 : a.fdCredit = b.fdCredit) (h10 : a.stdin = b.stdin)
    (h11 : a.stdout = b.stdout) (h12 : a.stderr = b.stderr)
    (h13 : a.fsEntries = b.fsEntries) (h14 : a.vaSlots = b.vaSlots)
    (h15 : a.sigActions = b.sigActions) (h16 : a.sigAltStack = b.sigAltStack)
    (h17 : a.exclBound = b.exclBound) (h18 : a.sigMask = b.sigMask)
    (h19 : a.sigPending = b.sigPending) (h20 : a.oomMode = b.oomMode := by rfl) : a = b :=
  MachineFragCore.extLinux h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20

@[simp] theorem op_regs (a b : MachineFrag) : (a • b).regs = a.regs • b.regs := rfl
@[simp] theorem op_tpidr (a b : MachineFrag) : (a • b).tpidr = a.tpidr • b.tpidr := rfl
@[simp] theorem op_dataMem (a b : MachineFrag) : (a • b).dataMem = a.dataMem • b.dataMem := rfl
@[simp] theorem op_codeMem (a b : MachineFrag) : (a • b).codeMem = a.codeMem • b.codeMem := rfl
@[simp] theorem op_anonMem (a b : MachineFrag) : (a • b).anonMem = a.anonMem • b.anonMem := rfl
@[simp] theorem op_brk (a b : MachineFrag) : (a • b).brk = a.brk • b.brk := rfl
@[simp] theorem op_physBudget (a b : MachineFrag) : (a • b).physBudget = a.physBudget • b.physBudget := rfl
@[simp] theorem op_fds (a b : MachineFrag) : (a • b).fds = a.fds • b.fds := rfl
@[simp] theorem op_fdCredit (a b : MachineFrag) : (a • b).fdCredit = a.fdCredit • b.fdCredit := rfl
@[simp] theorem op_stdin (a b : MachineFrag) : (a • b).stdin = a.stdin • b.stdin := rfl
@[simp] theorem op_stdout (a b : MachineFrag) : (a • b).stdout = a.stdout • b.stdout := rfl
@[simp] theorem op_stderr (a b : MachineFrag) : (a • b).stderr = a.stderr • b.stderr := rfl
@[simp] theorem op_fsEntries (a b : MachineFrag) : (a • b).fsEntries = a.fsEntries • b.fsEntries := rfl
@[simp] theorem op_vaSlots (a b : MachineFrag) : (a • b).vaSlots = a.vaSlots • b.vaSlots := rfl
@[simp] theorem op_sigActions (a b : MachineFrag) : (a • b).sigActions = a.sigActions • b.sigActions := rfl
@[simp] theorem op_sigAltStack (a b : MachineFrag) : (a • b).sigAltStack = a.sigAltStack • b.sigAltStack := rfl
@[simp] theorem op_exclBound (a b : MachineFrag) : (a • b).exclBound = a.exclBound • b.exclBound := rfl
@[simp] theorem op_sigMask (a b : MachineFrag) : (a • b).sigMask = a.sigMask • b.sigMask := rfl
@[simp] theorem op_sigPending (a b : MachineFrag) : (a • b).sigPending = a.sigPending • b.sigPending := rfl

@[simp] theorem unit_eq : (Iris.UORA.unit : MachineFrag) = ({} : MachineFrag) := rfl

end MachineFrag

/-! ## `MachineFrag` ↔ `LinuxMemFrag` UCMRA Homomorphisms -/

/-- Project `MachineFrag` onto its architecture-neutral `LinuxMemFrag` (data/code memory + `LinuxUR`). -/
abbrev toLinux (f : MachineFrag) : LinuxMemFrag := toLinuxCore f

/-- Inject an architecture-neutral `LinuxMemFrag` into `MachineFrag` (leaving CPU-only fields empty). -/
abbrev ofLinux (l : LinuxMemFrag) : MachineFrag := ofLinuxCore l

@[simp] theorem toLinux_unit : toLinux ({} : MachineFrag) = {} := rfl
@[simp] theorem toLinux_op (a b : MachineFrag) : toLinux (a • b) = toLinux a • toLinux b := rfl
@[simp] theorem ofLinux_unit : ofLinux ({} : LinuxMemFrag) = {} := rfl
@[simp] theorem ofLinux_op (a b : LinuxMemFrag) : ofLinux (a • b) = ofLinux a • ofLinux b := rfl
@[simp] theorem toLinux_ofLinux (l : LinuxMemFrag) : toLinux (ofLinux l) = l := rfl

/-! ## AArch64 State Projection & `MachineViewRel` -/

/-- Inductive invariant on per-thread blocked/pending signal masks across `.Running` states.
    Definitionally equal to `SigStateInvCore s.os` (`sigStateInv_iff_core`). -/
def SigStateInv (s : State) : Prop :=
  (s.sigPending &&& ~~~s.sigMask) = 0#64 ∧
  (s.sigPending &&& ~~~SIGABRT_BIT) = 0#64 ∧
  s.os.rlimits = {}

theorem sigStateInv_iff_core (s : State) : SigStateInv s ↔ SigStateInvCore s.os := Iff.rfl

/-- Canonical 48-bit user virtual-address mapping invariant: every mapped byte in `m` lies strictly
    below `USER_VA_LIMIT` (`2 ^ 48`). -/
abbrev UserVaMapped (m : Memory) : Prop :=
  UserVaMappedCore USER_VA_LIMIT m

theorem allPerm_at_offset_world {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {n : Nat}
    (hall : m.allPerm p addr n = true) {i : Nat} (hi : i < n) :
    p (m.perm (addr + BitVec.ofNat 64 i)) = true :=
  allPerm_at_offset_core hall hi

theorem va_bound_of_userVaMapped {m : Memory} (hva : UserVaMapped m)
    {addr : BitVec 64} {n : Nat} (hpos : 0 < n) (hn : n ≤ 2 ^ 64)
    (hmapped : m.allPerm (·.mapped) addr n = true) :
    addr.toNat + n ≤ USER_VA_LIMIT :=
  va_bound_of_userVaMappedCore (Nat.le_refl _) hva hpos hn fun _ hi =>
    allPerm_at_offset_core hmapped hi

theorem va_bound_of_canRead {m : Memory} (hva : UserVaMapped m)
    {addr : BitVec 64} {n : Nat} (hpos : 0 < n) (hn : n ≤ 2 ^ 64)
    (hcr : m.canRead addr n = true) :
    addr.toNat + n ≤ USER_VA_LIMIT :=
  va_bound_of_canReadCore (Nat.le_refl _) hva hpos hn hcr

theorem va_bound_of_canWrite {m : Memory} (hva : UserVaMapped m)
    {addr : BitVec 64} {n : Nat} (hpos : 0 < n) (hn : n ≤ 2 ^ 64)
    (hcw : m.canWrite addr n = true) :
    addr.toNat + n ≤ USER_VA_LIMIT :=
  va_bound_of_canWriteCore (Nat.le_refl _) hva hpos hn hcw

/-- AArch64 instantiation of `LinuxCpuView` connecting `Arm64.State` and `MachineRegs` to
    `ProofLib.Core.WorldCore`. -/
def arm64LinuxCpuView : LinuxCpuView State MachineRegs where
  vaCfg          := arm64VaSlotConfig
  stateRegs      := MachineRegs.ofState
  stateTpidr     := fun s => s.tpidrEl0
  stateMem       := fun s => s.mem
  stateOs        := fun s => s.os
  stateStatus    := fun s => s.status
  stateExclFails := fun s => s.exclFails
  initState      := { os := {} }
  initState_va   := fun _ ha => nomatch ha
  initState_sig  := ⟨rfl, rfl, rfl⟩

/-- Authoritative-fragment relation between concrete `Arm64.State` and `MachineFrag`.
    Definitionally equal to `MachineRelPropCore arm64LinuxCpuView s f`. -/
abbrev MachineRelProp (s : State) (f : MachineFrag) : Prop :=
  MachineRelPropCore arm64LinuxCpuView s f

theorem machineRelProp_iff_linux (s : State) (f : MachineFrag) :
    MachineRelProp s f ↔
      ExclOptRel (fun rb => MachineRegs.ofState s = rb) f.regs ∧
      DfracAgreeOptRel s.tpidrEl0 f.tpidr ∧
      (∀ k, f.exclBound.bound = some k → s.exclFails.length ≤ k) ∧
      LinuxMemRel arm64VaSlotConfig s.mem s.os (toLinux f) :=
  machineRelPropCore_iff_linux arm64LinuxCpuView s f

theorem machineRelProp_valid {s : State} {f : MachineFrag} (h : MachineRelProp s f) : ✓ f :=
  machineRelPropCore_valid arm64LinuxCpuView h

theorem machineRelProp_mono {s : State} {b1 b2 : MachineFrag}
    (hrel : MachineRelProp s b1) (hinc : b2 ≼ b1) : MachineRelProp s b2 :=
  machineRelPropCore_mono arm64LinuxCpuView hrel hinc

/-- Step-indexed `Iris.ViewRel` wrapper combining `UserVaMapped`, `SigStateInv`, and `MachineRelPropOom`. -/
abbrev MachineViewRel : Iris.ViewRel (DiscreteVal (State × Bool)) MachineFrag :=
  MachineViewRelCore arm64LinuxCpuView

abbrev instIsViewRelMachine : Iris.IsViewRel MachineViewRel :=
  instIsViewRelMachineCore arm64LinuxCpuView

abbrev instIsViewRelDiscreteMachine : Iris.IsViewRelDiscrete MachineViewRel :=
  instIsViewRelDiscreteMachineCore arm64LinuxCpuView

/-- Authoritative-fragment machine camera. -/
abbrev MachineUR : Type := MachineURCore arm64LinuxCpuView

/-! ## AArch64 Stop-Predicate, Trace, & Effect Camera Specializations -/

abbrev StopPred : Type := StopPredCore State
abbrev EffAuth := EffAuthCore RegWidth
abbrev EffFrag := EffFragCore RegWidth

namespace EffFrag

abbrev opVal (a b : EffFrag) : EffFrag := EffFragCore.opVal a b
abbrev coreVal (f : EffFrag) : EffFrag := EffFragCore.coreVal f
abbrev ValidProp (f : EffFrag) : Prop := EffFragCore.ValidProp f

theorem ext {a b : EffFrag}
    (h1 : a.eff = b.eff) (h2 : a.ct = b.ct) (h3 : a.sysc = b.sysc)
    (h4 : a.dit = b.dit) (h5 : a.memCap = b.memCap) (h6 : a.memCred = b.memCred)
    (h7 : a.memSpent = b.memSpent) (h8 : a.erasedLock = b.erasedLock) : a = b :=
  EffFragCore.ext h1 h2 h3 h4 h5 h6 h7 h8

@[simp] theorem op_eff (a b : EffFrag) : (a • b).eff = a.eff • b.eff := rfl
@[simp] theorem op_ct (a b : EffFrag) : (a • b).ct = a.ct • b.ct := rfl
@[simp] theorem op_sysc (a b : EffFrag) : (a • b).sysc = a.sysc • b.sysc := rfl
@[simp] theorem op_dit (a b : EffFrag) : (a • b).dit = a.dit • b.dit := rfl
@[simp] theorem op_memCap (a b : EffFrag) : (a • b).memCap = a.memCap • b.memCap := rfl
@[simp] theorem op_memCred (a b : EffFrag) : (a • b).memCred = a.memCred • b.memCred := rfl
@[simp] theorem op_memSpent (a b : EffFrag) : (a • b).memSpent = a.memSpent • b.memSpent := rfl
@[simp] theorem op_erasedLock (a b : EffFrag) : (a • b).erasedLock = (a.erasedLock || b.erasedLock) := rfl

theorem eq_unit_of_op_eq_unit {a b : EffFrag} (h : a • b = ({} : EffFrag)) : a = {} :=
  EffFragCore.eq_unit_of_op_eq_unit h

end EffFrag

abbrev EffFragRel (a : EffAuth) (f : EffFrag) : Prop := EffFragRelCore a f

theorem effFragRel_mono {a : EffAuth} {b2 bf : EffFrag}
    (h : EffFragRel a (b2 • bf)) : EffFragRel a b2 :=
  effFragRelCore_mono h

abbrev StopTraceFragUR : Type := StopTraceFragURCore State RegWidth
abbrev StopTraceViewRel := StopTraceViewRelCore State RegWidth
abbrev instIsViewRelStopTrace : Iris.IsViewRel StopTraceViewRel :=
  instIsViewRelStopTraceCore State RegWidth
abbrev instIsViewRelDiscreteStopTrace : Iris.IsViewRelDiscrete StopTraceViewRel :=
  instIsViewRelDiscreteStopTraceCore State RegWidth
abbrev StopTraceUR : Type := StopTraceURCore State RegWidth
abbrev WorldUR : Type := WorldURCore arm64LinuxCpuView RegWidth

def stripStop (w : WorldUR) : WorldUR := stripStopCore arm64LinuxCpuView RegWidth w
abbrev authStateOom (allowOom : Bool) (s : State) : MachineUR := authStateOomCore arm64LinuxCpuView allowOom s
abbrev authState (s : State) : MachineUR := authStateCore arm64LinuxCpuView s

abbrev authStopTraceEff (onStop : StopPred) (tr : List State)
    (trackEff : Bool) (eff : List Effect) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) : StopTraceUR :=
  authStopTraceEffCore onStop tr trackEff eff dit memCap horizon

abbrev authStopTraceEffOom (onOomStop : State → Prop) (trackEff : Bool) (eff : List Effect)
    (dit : Bool := false) (memCap : Option Nat := none) : StopTraceUR :=
  authStopTraceEffOomCore onOomStop trackEff eff dit memCap

abbrev authStopTraceOom (onOomStop : State → Prop) : StopTraceUR :=
  authStopTraceOomCore onOomStop

abbrev fragOomStop (onOomStop : State → Prop) : StopTraceUR :=
  fragOomStopCore onOomStop

abbrev authStopTraceH (onStop : StopPred) (horizon : Option Nat) (tr : List State) : StopTraceUR :=
  authStopTraceEff onStop tr false [] false none horizon

abbrev authStopTrace (onStop : StopPred) (tr : List State) : StopTraceUR :=
  authStopTraceH onStop none tr

def fragStopTrace (onStop : StopPred) : StopTraceUR :=
  fragStopTraceCore onStop

def fragStopAllowed (onStop : State → Prop) : StopTraceUR :=
  fragStopTrace (fun _ s => onStop s)

def fragHorizon (M : Nat) : StopTraceUR :=
  ◯V (((none, some (Iris.toAgree ⟨M⟩)), fun _ => none), {})

def fragTraceAt (idx : Nat) (st : State) : StopTraceUR :=
  ◯V (((none, none), fun k => if k == idx then some (Iris.toAgree ⟨st⟩) else none), {})

def fragEff (f : EffFrag) : StopTraceUR :=
  ◯V (((none, none), fun _ => none), f)

def fragEffects (eff : List Effect) : StopTraceUR := fragEff { eff := .own eff }
def fragEffectsIgnored : StopTraceUR := fragEff { eff := .ignored }
def fragCtTrace (ct : List Effect) : StopTraceUR := fragEff { ct := .own ct }
def fragCtTraceIgnored : StopTraceUR := fragEff { ct := .ignored }
def fragSyscallTrace (st : List SyscallEvent) : StopTraceUR := fragEff { sysc := .own st }
def fragSyscallTraceIgnored : StopTraceUR := fragEff { sysc := .ignored }
def fragDit (dq : Iris.DFrac) (d : Bool) : StopTraceUR := fragEff { dit := some (dq, Iris.toAgree ⟨d⟩) }
def fragMemCap (cap : Option Nat) : StopTraceUR := fragEff { memCap := some (Iris.toAgree ⟨cap⟩) }
def fragMemCredits (k : Nat) : StopTraceUR := fragEff { memCred := .finite k }
def fragMemCreditsUnbounded : StopTraceUR := fragEff { memCred := .unbounded }
def fragMemSpent (k : Nat) : StopTraceUR := fragEff { memSpent := ⟨k⟩ }
def fragEffErased : StopTraceUR := fragEff erasedEffFragCore

def machineFragWorld (f : MachineFrag) : WorldUR := (◯V f, Iris.UORA.unit)
def stopTraceWorld (x : StopTraceUR) : WorldUR := (Iris.UORA.unit, (x, Iris.UORA.unit))
def ghostWorld (g : GhostUR) : WorldUR := (Iris.UORA.unit, (Iris.UORA.unit, g))

abbrev StateInterpOom (allowOom : Bool) (s : State) : Iris.UPred WorldUR :=
  StateInterpOomCore arm64LinuxCpuView RegWidth allowOom s

abbrev StateInterp (s : State) : Iris.UPred WorldUR :=
  StateInterpCore arm64LinuxCpuView RegWidth s

abbrev StopTraceEffInterpOom (onOomStop : State → Prop) (trackEff : Bool) (eff : List Effect)
    (dit : Bool := false) (memCap : Option Nat := none) : Iris.UPred WorldUR :=
  StopTraceEffInterpOomCore arm64LinuxCpuView RegWidth onOomStop trackEff eff dit memCap

abbrev StopTraceInterpOom (onOomStop : State → Prop) : Iris.UPred WorldUR :=
  StopTraceInterpOomCore arm64LinuxCpuView RegWidth onOomStop

abbrev fragOomAllowed : MachineFrag := fragOomAllowedCore

abbrev MachineRelPropOom (allowOom : Bool) (s : State) (f : MachineFrag) : Prop :=
  MachineRelPropOomCore arm64LinuxCpuView allowOom s f

def StopTraceEffInterp (onStop : StopPred) (tr : List State)
    (trackEff : Bool) (eff : List Effect) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (authStopTraceEff onStop tr trackEff eff dit memCap horizon))

def StopTraceInterpH (onStop : StopPred) (horizon : Option Nat) (tr : List State) :
    Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (authStopTraceH onStop horizon tr))

def StopTraceInterp (onStop : StopPred) (tr : List State) : Iris.UPred WorldUR :=
  StopTraceInterpH onStop none tr

def ownStopTrace (onStop : StopPred) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (fragStopTrace onStop))

def ownStopAllowed (onStop : State → Prop) : Iris.UPred WorldUR :=
  ownStopTrace (fun _ s => onStop s)

def ownHorizon (M : Nat) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (fragHorizon M))

def ownTraceAt (idx : Nat) (st : State) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (fragTraceAt idx st))

def ownEffFrag (f : EffFrag) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (fragEff f))

def ownEffects (eff : List Effect) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (fragEffects eff))

def ownEffectsIgnored : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld fragEffectsIgnored)

def ownCtTrace (ct : List Effect) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (fragCtTrace ct))

def ownCtTraceIgnored : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld fragCtTraceIgnored)

def ownSyscallTrace (st : List SyscallEvent) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (fragSyscallTrace st))

def ownSyscallTraceIgnored : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld fragSyscallTraceIgnored)

def ownDit (dq : Iris.DFrac) (d : Bool) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (fragDit dq d))

def ownMemCap (cap : Option Nat) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (fragMemCap cap))

def ownMemCredits (k : Nat) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (fragMemCredits k))

def ownMemCreditsUnbounded : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld fragMemCreditsUnbounded)

def ownMemSpent (k : Nat) : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld (fragMemSpent k))

def ownEffErased : Iris.UPred WorldUR :=
  UPred.ownM (stopTraceWorld fragEffErased)

def ownFrag (f : MachineFrag) : Iris.UPred WorldUR :=
  UPred.ownM (machineFragWorld f)

def ownGhostSlot (s : GhostSchemaRaw) (γ : Nat) (x : GhostSlotCMRA s) : Iris.UPred WorldUR :=
  UPred.ownM (ghostWorld (ghostSingleton s γ x))

theorem machineFragWorld_unit : machineFragWorld ({} : MachineFrag) = Iris.UORA.unit :=
  machineFragWorldCore_unit arm64LinuxCpuView RegWidth

theorem machineFragWorld_op (f1 f2 : MachineFrag) :
    machineFragWorld (f1 • f2) = machineFragWorld f1 • machineFragWorld f2 :=
  machineFragWorldCore_op arm64LinuxCpuView RegWidth f1 f2

theorem ownFrag_unit : ownFrag ({} : MachineFrag) = iprop(emp) :=
  ownFragCore_unit arm64LinuxCpuView RegWidth

theorem ownFrag_op (f1 f2 : MachineFrag) :
    ownFrag (f1 • f2) = iprop(ownFrag f1 ∗ ownFrag f2) :=
  ownFragCore_op arm64LinuxCpuView RegWidth f1 f2

theorem ownFrag_oomAllowed_mint_physMem (n : Nat) :
    ownFrag fragOomAllowed ⊢ |==> iprop(ownFrag fragOomAllowed ∗ ownFrag (fragPhysMemCore n)) :=
  ownFragCore_oomAllowed_mint_physMem arm64LinuxCpuView RegWidth n

theorem ownFrag_oomAllowed_mint_vaSlots {k : Nat} (hk : 0 < k) (n : Nat) :
    iprop(ownFrag fragOomAllowed ∗ ownFrag (fragVaSlotsCore k)) ⊢
      |==> iprop(ownFrag fragOomAllowed ∗ ownFrag (fragVaSlotsCore (k + n))) :=
  ownFragCore_oomAllowed_mint_vaSlots arm64LinuxCpuView RegWidth hk n

theorem stateInterpOom_ownFrag_bupd_update {allowOom : Bool} {s s' : State} {b b' : MachineFrag}
    (hupd : ∀ bf, MachineRelPropOom allowOom s (b • bf) → MachineRelPropOom allowOom s' (b' • bf))
    (hva : UserVaMapped s.mem → UserVaMapped s'.mem)
    (hsig : SigStateInv s → SigStateInv s') :
    iprop(StateInterpOom allowOom s ∗ ownFrag b) ⊢
      |==> iprop(StateInterpOom allowOom s' ∗ ownFrag b') :=
  stateInterpOomCore_ownFragCore_bupd_update arm64LinuxCpuView RegWidth hupd hva hsig

theorem stateInterpOom_ownFrag_rel_va_sig {allowOom : Bool} (s : State) (b : MachineFrag) :
    iprop(StateInterpOom allowOom s ∗ ownFrag b) ⊢
      ⌜UserVaMapped s.mem ∧ SigStateInv s ∧ MachineRelPropOom allowOom s b⌝ :=
  stateInterpOomCore_ownFragCore_rel_va_sig arm64LinuxCpuView RegWidth allowOom s b

/-! ## Raw CPU & Linux Fragment Constructors -/

def cpuFragRegs (rb : MachineRegs) : CpuFrag :=
  { regs := some (.excl ⟨rb⟩) }

def cpuFragTpidr (dq : Iris.DFrac) (tp : BitVec 64) : CpuFrag :=
  { tpidr := some (dq, Iris.toAgree ⟨tp⟩) }

def cpuFragPtsTo (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) : CpuFrag :=
  { dataMem := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (.inr (dq, Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩))
        else
          none
      else
        if a == 0#64 then some (.inr (.discard, badAgreeByte)) else none }

def cpuFragPtsToUninit (addr : BitVec 64) (len : Nat) : CpuFrag :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.uninit⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none }

def cpuFragProtNone (addr : BitVec 64) (len : Nat) : CpuFrag :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.protNone⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none }

def cpuFragLazyFree (addr : BitVec 64) (len : Nat) : CpuFrag :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.lazyFree⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none }

def cpuFragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) : CpuFrag :=
  { codeMem := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩)
        else
          none
      else
        if a == 0#64 then some badAgreeByte else none }

def cpuFragExclFuel (k : Nat) : CpuFrag :=
  { exclBound := ⟨some k⟩ }

def fragRegs (rb : MachineRegs) : MachineFrag :=
  { regs := some (.excl ⟨rb⟩), os := {} }

def fragTpidr (dq : Iris.DFrac) (tp : BitVec 64) : MachineFrag :=
  { tpidr := some (dq, Iris.toAgree ⟨tp⟩), os := {} }

def fragPtsTo (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) : MachineFrag :=
  { dataMem := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (.inr (dq, Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩))
        else
          none
      else
        if a == 0#64 then some (.inr (.discard, badAgreeByte)) else none
    os := {} }

def fragPtsToUninit (addr : BitVec 64) (len : Nat) : MachineFrag :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.uninit⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none
    os := {} }

def fragProtNone (addr : BitVec 64) (len : Nat) : MachineFrag :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.protNone⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none
    os := {} }

def fragLazyFree (addr : BitVec 64) (len : Nat) : MachineFrag :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.lazyFree⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none
    os := {} }

def fragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) : MachineFrag :=
  { codeMem := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩)
        else
          none
      else
        if a == 0#64 then some badAgreeByte else none
    os := {} }

def fragAnonRange (addr : BitVec 64) (len : Nat) : MachineFrag :=
  { os := { anonMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (Iris.toAgree (DiscreteVal.mk true))
        else
          none
      else
        if a == 0#64 then some badAgreeAnon else none } }

def fragBrk (brkStart brk : BitVec 64) : MachineFrag :=
  { os := { brk := some (.excl ⟨(brkStart, brk)⟩) } }

def fragBrkUnmapped (lo hi : Nat) : MachineFrag :=
  { os := { vaSlots := { brkWin := some (.excl ⟨(lo, hi)⟩) } } }

def fragPhysMem (bytes : Nat) : MachineFrag :=
  { os := { physBudget := ⟨bytes⟩ } }

def fragVaSlotsAt (g : VaGranularity) (k : Nat) : MachineFrag :=
  { os := { vaSlots := VaAccount.ofPool g { val := k } } }

abbrev fragVaSlots (k : Nat) : MachineFrag := fragVaSlotsAt .gib64 k

def fragVmaTokenAt (g : VaGranularity) (addr : BitVec 64) (size : Nat) : MachineFrag :=
  let tok : VaPool :=
    { tokens := fun a sz => if (size != 0) && (a == addr && sz == size) then 1 else 0 }
  { os := { vaSlots := VaAccount.ofPool g tok } }

abbrev fragVmaToken (addr : BitVec 64) (size : Nat) : MachineFrag := fragVmaTokenAt .gib64 addr size

def fragSigActions (acts : BitVec 32 → SigAction) : MachineFrag :=
  { os := { sigActions := some (.excl ⟨acts⟩) } }

def fragSigAltStack (sas : SigAltStack) : MachineFrag :=
  { os := { sigAltStack := some (.excl ⟨sas⟩) } }

def fragExclFuel (k : Nat) : MachineFrag :=
  { exclBound := ⟨some k⟩, os := {} }

def fragFdOwn (fd : BitVec 64) (dq : Iris.DFrac) (entry : FdEntry) : MachineFrag :=
  { os := { fds := fun k =>
      if fd == 0#64 then
        if k == 0#64 then some (.discard, badAgreeFd) else none
      else
        if k == fd then some (dq, Iris.toAgree ⟨entry⟩) else none } }

def fragFdCredit (k : Nat) : MachineFrag :=
  { os := { fdCredit := ⟨k⟩ } }

def fragStdin (bs : List (BitVec 8)) : MachineFrag :=
  { os := { stdin := some (.excl ⟨.batch bs⟩) } }

def fragStdinInteractive (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) : MachineFrag :=
  { os := { stdin := some (.excl ⟨.interactive pos avail queue kIn kOut kErr closed allBytes⟩) } }

def fragStdout (bs : List (BitVec 8)) : MachineFrag :=
  { os := { stdout := some (.excl ⟨.batch bs⟩) } }

def fragStderr (bs : List (BitVec 8)) : MachineFrag :=
  { os := { stderr := some (.excl ⟨.batch bs⟩) } }

def fragChannelTrace (evs : List StdioChannelEvent) : MachineFrag :=
  { os := { stdout := some (.excl ⟨.channel evs⟩), stderr := some (.excl ⟨.inChannel⟩) } }

def fragFsEntries (dq : Iris.DFrac) (entries : FsPath → Option FsEntry) : MachineFrag :=
  { os := { fsEntries := some (dq, Iris.toAgree ⟨entries⟩) } }

def fragSigMask (mask : BitVec 64) : MachineFrag :=
  { os := { sigMask := some (.excl ⟨mask⟩) } }

def fragSigPending (pend : BitVec 64) : MachineFrag :=
  { os := { sigPending := some (.excl ⟨pend⟩) } }

@[simp] theorem toLinux_fragRegs (rb : MachineRegs) : toLinux (fragRegs rb) = {} := rfl
@[simp] theorem toLinux_fragTpidr (dq : Iris.DFrac) (tp : BitVec 64) : toLinux (fragTpidr dq tp) = {} := rfl
@[simp] theorem toLinux_fragExclFuel (k : Nat) : toLinux (fragExclFuel k) = {} := rfl

@[simp] theorem ofLinux_fragPtsTo (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    ofLinux (LinuxMemFrag.fragPtsTo addr dq bs) = fragPtsTo addr dq bs := rfl
@[simp] theorem ofLinux_fragPtsToUninit (addr : BitVec 64) (len : Nat) :
    ofLinux (LinuxMemFrag.fragPtsToUninit addr len) = fragPtsToUninit addr len := rfl
@[simp] theorem ofLinux_fragProtNone (addr : BitVec 64) (len : Nat) :
    ofLinux (LinuxMemFrag.fragProtNone addr len) = fragProtNone addr len := rfl
@[simp] theorem ofLinux_fragLazyFree (addr : BitVec 64) (len : Nat) :
    ofLinux (LinuxMemFrag.fragLazyFree addr len) = fragLazyFree addr len := rfl
@[simp] theorem ofLinux_fragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    ofLinux (LinuxMemFrag.fragCodeAt addr bs) = fragCodeAt addr bs := rfl
@[simp] theorem ofLinux_fragAnonRange (addr : BitVec 64) (len : Nat) :
    ofLinux (LinuxMemFrag.fragAnonRange addr len) = fragAnonRange addr len := rfl
@[simp] theorem ofLinux_fragBrk (brkStart brk : BitVec 64) :
    ofLinux (LinuxMemFrag.fragBrk brkStart brk) = fragBrk brkStart brk := rfl
@[simp] theorem ofLinux_fragBrkUnmapped (lo hi : Nat) :
    ofLinux (LinuxMemFrag.fragBrkUnmapped lo hi) = fragBrkUnmapped lo hi := rfl
@[simp] theorem ofLinux_fragPhysMem (bytes : Nat) :
    ofLinux (LinuxMemFrag.fragPhysMem bytes) = fragPhysMem bytes := rfl
@[simp] theorem ofLinux_fragVaSlotsAt (g : VaGranularity) (k : Nat) :
    ofLinux (LinuxMemFrag.fragVaSlotsAt g k) = fragVaSlotsAt g k := rfl
@[simp] theorem ofLinux_fragVaSlots (k : Nat) :
    ofLinux (LinuxMemFrag.fragVaSlots k) = fragVaSlots k := rfl
@[simp] theorem ofLinux_fragVmaTokenAt (g : VaGranularity) (addr : BitVec 64) (size : Nat) :
    ofLinux (LinuxMemFrag.fragVmaTokenAt g addr size) = fragVmaTokenAt g addr size := rfl
@[simp] theorem ofLinux_fragVmaToken (addr : BitVec 64) (size : Nat) :
    ofLinux (LinuxMemFrag.fragVmaToken addr size) = fragVmaToken addr size := rfl
@[simp] theorem ofLinux_fragSigActions (acts : BitVec 32 → SigAction) :
    ofLinux (LinuxMemFrag.fragSigActions acts) = fragSigActions acts := rfl
@[simp] theorem ofLinux_fragSigAltStack (sas : SigAltStack) :
    ofLinux (LinuxMemFrag.fragSigAltStack sas) = fragSigAltStack sas := rfl
@[simp] theorem ofLinux_fragFdOwn (fd : BitVec 64) (dq : Iris.DFrac) (entry : FdEntry) :
    ofLinux (LinuxMemFrag.fragFdOwn fd dq entry) = fragFdOwn fd dq entry := rfl
@[simp] theorem ofLinux_fragFdCredit (k : Nat) :
    ofLinux (LinuxMemFrag.fragFdCredit k) = fragFdCredit k := rfl
@[simp] theorem ofLinux_fragStdin (bs : List (BitVec 8)) :
    ofLinux (LinuxMemFrag.fragStdin bs) = fragStdin bs := rfl
@[simp] theorem ofLinux_fragStdinInteractive (pos : Nat) (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) :
    ofLinux (LinuxMemFrag.fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) =
      fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes := rfl
@[simp] theorem ofLinux_fragStdout (bs : List (BitVec 8)) :
    ofLinux (LinuxMemFrag.fragStdout bs) = fragStdout bs := rfl
@[simp] theorem ofLinux_fragStderr (bs : List (BitVec 8)) :
    ofLinux (LinuxMemFrag.fragStderr bs) = fragStderr bs := rfl
@[simp] theorem ofLinux_fragChannelTrace (evs : List StdioChannelEvent) :
    ofLinux (LinuxMemFrag.fragChannelTrace evs) = fragChannelTrace evs := rfl
@[simp] theorem ofLinux_fragFsEntries (dq : Iris.DFrac) (entries : FsPath → Option FsEntry) :
    ofLinux (LinuxMemFrag.fragFsEntries dq entries) = fragFsEntries dq entries := rfl
@[simp] theorem ofLinux_fragSigMask (mask : BitVec 64) :
    ofLinux (LinuxMemFrag.fragSigMask mask) = fragSigMask mask := rfl
@[simp] theorem ofLinux_fragSigPending (pend : BitVec 64) :
    ofLinux (LinuxMemFrag.fragSigPending pend) = fragSigPending pend := rfl

theorem machineRelProp_upd_linux {s s' : State} {rb rb' : MachineRegs}
    {fPre fPost : LinuxMemFrag}
    (hregs' : MachineRegs.ofState s' = rb')
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hexcl : s'.exclFails = s.exclFails)
    (hupd : ∀ lbf : LinuxMemFrag,
      LinuxMemRel arm64VaSlotConfig s.mem s.os (fPre • lbf) →
      LinuxMemRel arm64VaSlotConfig s'.mem s'.os (fPost • lbf)) :
    ∀ bf : MachineFrag,
      MachineRelProp s ((fragRegs rb • ofLinux fPre) • bf) →
      MachineRelProp s' ((fragRegs rb' • ofLinux fPost) • bf) :=
  machineRelPropCore_upd_linux arm64LinuxCpuView hregs' htpidr hexcl hupd

/-! ## `CoreId` (Persistence) & Frame-Preserving Updates on `WorldUR` -/

theorem coreVal_eq_self_of_fields {f : MachineFrag}
    (h1 : Iris.ORA.core f.regs = f.regs)
    (h2 : Iris.ORA.core f.tpidr = f.tpidr)
    (h3 : ∀ a, Iris.ORA.core (f.dataMem a) = f.dataMem a)
    (h4 : ∀ a, Iris.ORA.core (f.codeMem a) = f.codeMem a)
    (h5 : ∀ a, Iris.ORA.core (f.anonMem a) = f.anonMem a)
    (h6 : Iris.ORA.core f.brk = f.brk)
    (h7 : f.physBudget = ⟨0⟩)
    (h8 : ∀ fd, Iris.ORA.core (f.fds fd) = f.fds fd)
    (h9 : f.fdCredit = ⟨0⟩)
    (h10 : Iris.ORA.core f.stdin = f.stdin)
    (h11 : Iris.ORA.core f.stdout = f.stdout)
    (h12 : Iris.ORA.core f.stderr = f.stderr)
    (h13 : Iris.ORA.core f.fsEntries = f.fsEntries)
    (h14 : f.vaSlots = {})
    (h15 : Iris.ORA.core f.sigActions = f.sigActions)
    (h16 : Iris.ORA.core f.sigAltStack = f.sigAltStack)
    (h17 : Iris.ORA.core f.sigMask = f.sigMask)
    (h18 : Iris.ORA.core f.sigPending = f.sigPending)
    (h19 : Iris.ORA.core f.oomMode = f.oomMode := by rfl) :
    Iris.ORA.CoreId (machineFragWorld f) :=
  coreValCore_eq_self_of_fields arm64LinuxCpuView RegWidth h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19

theorem coreId_fragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (machineFragWorld (fragCodeAt addr bs)) :=
  coreId_fragCodeAtCore arm64LinuxCpuView RegWidth addr bs

theorem coreId_fragPtsTo_discard (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (machineFragWorld (fragPtsTo addr .discard bs)) :=
  coreId_fragPtsToCore_discard arm64LinuxCpuView RegWidth addr bs

theorem coreId_fragTpidr_discard (tp : BitVec 64) :
    Iris.ORA.CoreId (machineFragWorld (fragTpidr .discard tp)) :=
  coreId_fragTpidrCore_discard arm64LinuxCpuView RegWidth tp

theorem coreId_fragFsEntries_discard (entries : FsPath → Option FsEntry) :
    Iris.ORA.CoreId (machineFragWorld (fragFsEntries .discard entries)) :=
  coreId_fragFsEntriesCore_discard arm64LinuxCpuView RegWidth entries

theorem coreId_fragFdOwn_discard (fd : BitVec 64) (entry : FdEntry) :
    Iris.ORA.CoreId (machineFragWorld (fragFdOwn fd .discard entry)) :=
  coreId_fragFdOwnCore_discard arm64LinuxCpuView RegWidth fd entry

theorem coreId_fragExclFuel (k : Nat) :
    Iris.ORA.CoreId (machineFragWorld (fragExclFuel k)) :=
  coreId_fragExclFuelCore arm64LinuxCpuView RegWidth k

theorem coreId_fragAnonRange (addr : BitVec 64) (len : Nat) :
    Iris.ORA.CoreId (machineFragWorld (fragAnonRange addr len)) :=
  coreId_fragAnonRangeCore arm64LinuxCpuView RegWidth addr len

theorem ownFrag_bupd_update {b b' : MachineFrag} [FragOomNeutral b] [FragOomNeutral b']
    (hupd : ∀ s bf, MachineRelProp s (b • bf) → MachineRelProp s (b' • bf)) :
    ownFrag b ⊢ |==> ownFrag b' :=
  ownFragCore_bupd_update arm64LinuxCpuView RegWidth hupd

theorem stateInterp_ownFrag_bupd_update {s s' : State} {b b' : MachineFrag}
    (hupd : ∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf))
    (hva : UserVaMapped s.mem → UserVaMapped s'.mem := by intro h; exact h)
    (hsig : SigStateInv s → SigStateInv s' := by
      intro h; exact ⟨by simpa using h.1, by simpa using h.2⟩) :
    iprop(StateInterp s ∗ ownFrag b) ⊢ |==> iprop(StateInterp s' ∗ ownFrag b') :=
  stateInterpCore_ownFragCore_bupd_update arm64LinuxCpuView RegWidth hupd hva hsig

theorem stateInterp_ownFrag_rel_va_sig (s : State) (b : MachineFrag) :
    iprop(StateInterp s ∗ ownFrag b) ⊢
      ⌜UserVaMapped s.mem ∧ SigStateInv s ∧ MachineRelProp s b⌝ :=
  stateInterpCore_ownFragCore_rel_va_sig arm64LinuxCpuView RegWidth s b

theorem stateInterp_ownFrag_rel_va (s : State) (b : MachineFrag) :
    iprop(StateInterp s ∗ ownFrag b) ⊢ ⌜UserVaMapped s.mem ∧ MachineRelProp s b⌝ :=
  stateInterpCore_ownFragCore_rel_va arm64LinuxCpuView RegWidth s b

theorem stateInterp_ownFrag_rel (s : State) (b : MachineFrag) :
    iprop(StateInterp s ∗ ownFrag b) ⊢ ⌜MachineRelProp s b⌝ :=
  stateInterpCore_ownFragCore_rel arm64LinuxCpuView RegWidth s b

theorem ownFrag_invalid {b : MachineFrag} [FragOomNeutral b] (h : ∀ s, ¬ MachineRelProp s b) :
    ownFrag b ⊢ False :=
  ownFragCore_invalid arm64LinuxCpuView RegWidth h

/-! ## Dynamic Ghost Allocation & Updates in `WorldUR` -/

theorem ownGhostSlot_alloc (s : GhostSchemaRaw) (x : GhostSlotCMRA s) (hv : ✓ x) :
    (iprop(emp) : Iris.UPred WorldUR) ⊢ |==> ∃ γ : Nat, ownGhostSlot s γ x :=
  ownGhostSlotCore_alloc arm64LinuxCpuView RegWidth s x hv

theorem ownGhostSlot_bupd_update {s : GhostSchemaRaw} {γ : Nat} {x y : GhostSlotCMRA s}
    (hupd : x ~~> y) :
    ownGhostSlot s γ x ⊢ |==> ownGhostSlot s γ y :=
  ownGhostSlotCore_bupd_update arm64LinuxCpuView RegWidth hupd

theorem ownGhostSlot_op (s : GhostSchemaRaw) (γ : Nat) (x y : GhostSlotCMRA s) :
    ownGhostSlot s γ (x • y) = iprop(ownGhostSlot s γ x ∗ ownGhostSlot s γ y) :=
  ownGhostSlotCore_op arm64LinuxCpuView RegWidth s γ x y

theorem ownGhostSlot_validN_zero {s : GhostSchemaRaw} {γ : Nat} {x : GhostSlotCMRA s} :
    ownGhostSlot s γ x ⊢ ⌜✓{0} x⌝ :=
  ownGhostSlotCore_validN_zero arm64LinuxCpuView RegWidth

theorem coreId_ownGhostSlot {s : GhostSchemaRaw} {γ : Nat} {x : GhostSlotCMRA s}
    [hx : Iris.ORA.CoreId x] :
    Iris.ORA.CoreId (ghostWorld (ghostSingleton s γ x)) :=
  coreId_ownGhostSlotCore arm64LinuxCpuView RegWidth (hx := hx)

/-! ## `StopTraceUR` Updates, Persistence, Agreement, & `NoStopUPred` -/

theorem stopTraceWorld_op (x y : StopTraceUR) :
    stopTraceWorld (x • y) = stopTraceWorld x • stopTraceWorld y :=
  stopTraceWorldCore_op arm64LinuxCpuView RegWidth x y

theorem coreId_stopTraceWorld_fragStopTrace (onStop : StopPred) :
    Iris.ORA.CoreId (stopTraceWorld (fragStopTrace onStop)) :=
  coreId_stopTraceWorldCore_fragStopTrace arm64LinuxCpuView RegWidth onStop

theorem coreId_stopTraceWorld_fragStopAllowed (onStop : State → Prop) :
    Iris.ORA.CoreId (stopTraceWorld (fragStopAllowed onStop)) :=
  coreId_stopTraceWorldCore_fragStopAllowed arm64LinuxCpuView RegWidth onStop

theorem coreId_stopTraceWorld_fragHorizon (M : Nat) :
    Iris.ORA.CoreId (stopTraceWorld (fragHorizon M)) :=
  coreId_stopTraceWorldCore_fragHorizon arm64LinuxCpuView RegWidth M

theorem coreId_stopTraceWorld_fragTraceAt (idx : Nat) (st : State) :
    Iris.ORA.CoreId (stopTraceWorld (fragTraceAt idx st)) :=
  coreId_stopTraceWorldCore_fragTraceAt arm64LinuxCpuView RegWidth idx st

theorem coreId_stopTraceWorld_fragDit_discard (d : Bool) :
    Iris.ORA.CoreId (stopTraceWorld (fragDit .discard d)) :=
  coreId_stopTraceWorldCore_fragDit_discard arm64LinuxCpuView RegWidth d

theorem coreId_stopTraceWorld_fragEffectsIgnored :
    Iris.ORA.CoreId (stopTraceWorld fragEffectsIgnored) :=
  coreId_stopTraceWorldCore_fragEffectsIgnored arm64LinuxCpuView RegWidth

theorem coreId_stopTraceWorld_fragCtTraceIgnored :
    Iris.ORA.CoreId (stopTraceWorld fragCtTraceIgnored) :=
  coreId_stopTraceWorldCore_fragCtTraceIgnored arm64LinuxCpuView RegWidth

theorem coreId_stopTraceWorld_fragSyscallTraceIgnored :
    Iris.ORA.CoreId (stopTraceWorld fragSyscallTraceIgnored) :=
  coreId_stopTraceWorldCore_fragSyscallTraceIgnored arm64LinuxCpuView RegWidth

theorem coreId_stopTraceWorld_fragMemCap (cap : Option Nat) :
    Iris.ORA.CoreId (stopTraceWorld (fragMemCap cap)) :=
  coreId_stopTraceWorldCore_fragMemCap arm64LinuxCpuView RegWidth cap

theorem coreId_stopTraceWorld_fragMemCreditsUnbounded :
    Iris.ORA.CoreId (stopTraceWorld fragMemCreditsUnbounded) :=
  coreId_stopTraceWorldCore_fragMemCreditsUnbounded arm64LinuxCpuView RegWidth

theorem fragEff_op (f1 f2 : EffFrag) : fragEff (f1 • f2) = fragEff f1 • fragEff f2 :=
  fragEffCore_op f1 f2

theorem ownEffFrag_op (f1 f2 : EffFrag) :
    ownEffFrag (f1 • f2) = iprop(ownEffFrag f1 ∗ ownEffFrag f2) :=
  ownEffFragCore_op arm64LinuxCpuView RegWidth f1 f2

theorem ownEffFrag_unit : ownEffFrag ({} : EffFrag) = iprop(emp) :=
  ownEffFragCore_unit arm64LinuxCpuView RegWidth

theorem ownMemCredits_zero : ownMemCredits 0 = iprop(emp) :=
  ownMemCreditsCore_zero arm64LinuxCpuView RegWidth

theorem ownMemCredits_add (a b : Nat) :
    ownMemCredits (a + b) = iprop(ownMemCredits a ∗ ownMemCredits b) :=
  ownMemCreditsCore_add arm64LinuxCpuView RegWidth a b

theorem ownMemCreditsUnbounded_split (k : Nat) :
    ownMemCreditsUnbounded = iprop(ownMemCreditsUnbounded ∗ ownMemCredits k) :=
  ownMemCreditsUnboundedCore_split arm64LinuxCpuView RegWidth k

theorem ownMemSpent_zero : ownMemSpent 0 = iprop(emp) :=
  ownMemSpentCore_zero arm64LinuxCpuView RegWidth

theorem ownMemSpent_add (a b : Nat) :
    ownMemSpent (a + b) = iprop(ownMemSpent a ∗ ownMemSpent b) :=
  ownMemSpentCore_add arm64LinuxCpuView RegWidth a b

theorem ownDit_split_own (q1 q2 : Iris.Qp) (d : Bool) :
    ownDit (.own (q1 + q2)) d = iprop(ownDit (.own q1) d ∗ ownDit (.own q2) d) :=
  ownDitCore_split_own arm64LinuxCpuView RegWidth q1 q2 d

theorem stopTraceEffInterp_step_update_untracked (onStop : StopPred) (tr : List State)
    (eff delta : List Effect) (s' : State) (horizon : Option Nat := none) :
    StopTraceEffInterp onStop tr false eff false none horizon ⊢
      |==> StopTraceEffInterp onStop (tr ++ [s']) false (eff ++ delta) false none horizon :=
  stopTraceEffInterpCore_step_update_untracked arm64LinuxCpuView RegWidth onStop tr eff delta s' horizon

theorem stopTraceEffInterp_step_update_general (onStop : StopPred) (tr : List State)
    (eff delta : List Effect) (oldDit newDit : Bool) (memCap : Option Nat) (s' : State)
    (fPre fPost : EffFrag)
    (hupd : ∀ bf : EffFrag,
      EffFragRel ⟨eff, oldDit, memCap⟩ (fPre • bf) →
      EffFragRel ⟨eff ++ delta, newDit, memCap⟩ (fPost • bf))
    (horizon : Option Nat := none) :
    iprop(StopTraceEffInterp onStop tr true eff oldDit memCap horizon ∗ ownEffFrag fPre) ⊢
      |==> iprop(StopTraceEffInterp onStop (tr ++ [s']) true (eff ++ delta) newDit memCap horizon ∗
        ownEffFrag fPost) :=
  stopTraceEffInterpCore_step_update_general arm64LinuxCpuView RegWidth onStop tr eff delta
    oldDit newDit memCap s' fPre fPost hupd horizon

theorem stopTraceEffInterp_ownEffFrag_extract (onStop : StopPred) (tr : List State)
    (eff : List Effect) (dit : Bool) (memCap : Option Nat) (f : EffFrag) {φ : Prop}
    (h : EffFragRel ⟨eff, dit, memCap⟩ f → φ) (horizon : Option Nat := none) :
    iprop(StopTraceEffInterp onStop tr true eff dit memCap horizon ∗ ownEffFrag f) ⊢ ⌜φ⌝ :=
  stopTraceEffInterpCore_ownEffFrag_extract arm64LinuxCpuView RegWidth onStop tr eff dit memCap f h horizon

theorem stopTraceEffInterp_ownEffects_agree (onStop : StopPred) (tr : List State)
    (eff1 eff2 : List Effect) (dit : Bool := false) (memCap : Option Nat := none) :
    iprop(StopTraceEffInterp onStop tr true eff1 dit memCap ∗ ownEffects eff2) ⊢ ⌜eff1 = eff2⌝ :=
  stopTraceEffInterpCore_ownEffects_agree arm64LinuxCpuView RegWidth onStop tr eff1 eff2 dit memCap

theorem stopTraceEffInterp_ownCtTrace_agree (onStop : StopPred) (tr : List State)
    (eff ct : List Effect) (dit : Bool := false) (memCap : Option Nat := none) :
    iprop(StopTraceEffInterp onStop tr true eff dit memCap ∗ ownCtTrace ct) ⊢
      ⌜ctTrace? eff = some ct⌝ :=
  stopTraceEffInterpCore_ownCtTrace_agree arm64LinuxCpuView RegWidth onStop tr eff ct dit memCap

theorem stopTraceEffInterp_ownSyscallTrace_agree (onStop : StopPred) (tr : List State)
    (eff : List Effect) (st : List SyscallEvent) (dit : Bool := false) (memCap : Option Nat := none) :
    iprop(StopTraceEffInterp onStop tr true eff dit memCap ∗ ownSyscallTrace st) ⊢
      ⌜syscallTrace eff = st⌝ :=
  stopTraceEffInterpCore_ownSyscallTrace_agree arm64LinuxCpuView RegWidth onStop tr eff st dit memCap

theorem stopTraceEffInterp_ownDit_agree (onStop : StopPred) (tr : List State)
    (eff : List Effect) (d1 : Bool) (dq : Iris.DFrac) (d2 : Bool) (memCap : Option Nat := none) :
    iprop(StopTraceEffInterp onStop tr true eff d1 memCap ∗ ownDit dq d2) ⊢ ⌜d1 = d2⌝ :=
  stopTraceEffInterpCore_ownDit_agree arm64LinuxCpuView RegWidth onStop tr eff d1 dq d2 memCap

theorem stopTraceEffInterp_ownMemCap_agree (onStop : StopPred) (tr : List State)
    (eff : List Effect) (dit : Bool) (memCap1 memCap2 : Option Nat) :
    iprop(StopTraceEffInterp onStop tr true eff dit memCap1 ∗ ownMemCap memCap2) ⊢
      ⌜memCap1 = memCap2⌝ :=
  stopTraceEffInterpCore_ownMemCap_agree arm64LinuxCpuView RegWidth onStop tr eff dit memCap1 memCap2

theorem stopTraceEffInterp_ownMemCap_credits_le (onStop : StopPred) (tr : List State)
    (eff : List Effect) (dit : Bool) (memCap : Option Nat) (B r : Nat) :
    iprop(StopTraceEffInterp onStop tr true eff dit memCap ∗
      (ownMemCap (some B) ∗ ownMemCredits r)) ⊢
      ⌜memAccessBytes eff + r ≤ B⌝ :=
  stopTraceEffInterpCore_ownMemCap_credits_le arm64LinuxCpuView RegWidth onStop tr eff dit memCap B r

theorem stopTraceEffInterp_ownMemCap_le (onStop : StopPred) (tr : List State)
    (eff : List Effect) (dit : Bool) (memCap : Option Nat) (B : Nat) :
    iprop(StopTraceEffInterp onStop tr true eff dit memCap ∗ ownMemCap (some B)) ⊢
      ⌜memAccessBytes eff ≤ B⌝ :=
  stopTraceEffInterpCore_ownMemCap_le arm64LinuxCpuView RegWidth onStop tr eff dit memCap B

theorem stopTraceEffInterp_ownMemSpent_le (onStop : StopPred) (tr : List State)
    (eff : List Effect) (dit : Bool) (memCap : Option Nat) (k : Nat) :
    iprop(StopTraceEffInterp onStop tr true eff dit memCap ∗ ownMemSpent k) ⊢
      ⌜k ≤ memAccessBytes eff⌝ :=
  stopTraceEffInterpCore_ownMemSpent_le arm64LinuxCpuView RegWidth onStop tr eff dit memCap k

theorem stopTraceInterpH_step_update (onStop : StopPred) (horizon : Option Nat)
    (tr : List State) (s' : State) :
    StopTraceInterpH onStop horizon tr ⊢ |==> StopTraceInterpH onStop horizon (tr ++ [s']) :=
  stopTraceInterpHCore_step_update arm64LinuxCpuView RegWidth onStop horizon tr s'

theorem stopTraceInterp_step_update (onStop : StopPred) (tr : List State) (s' : State) :
    StopTraceInterp onStop tr ⊢ |==> StopTraceInterp onStop (tr ++ [s']) :=
  stopTraceInterpCore_step_update arm64LinuxCpuView RegWidth onStop tr s'

theorem stopTraceEffInterp_alloc_traceAt {onStop : StopPred} {tr : List State}
    {trackEff : Bool} {eff : List Effect} {dit : Bool} {memCap : Option Nat}
    {horizon : Option Nat} {idx : Nat} {st : State} (hget : tr[idx]? = some st) :
    StopTraceEffInterp onStop tr trackEff eff dit memCap horizon ⊢
      |==> iprop(StopTraceEffInterp onStop tr trackEff eff dit memCap horizon ∗ ownTraceAt idx st) :=
  stopTraceEffInterpCore_alloc_traceAt arm64LinuxCpuView RegWidth hget

theorem stopTraceInterpH_alloc_traceAt {onStop : StopPred} {horizon : Option Nat}
    {tr : List State} {idx : Nat} {st : State} (hget : tr[idx]? = some st) :
    StopTraceInterpH onStop horizon tr ⊢
      |==> iprop(StopTraceInterpH onStop horizon tr ∗ ownTraceAt idx st) :=
  stopTraceInterpHCore_alloc_traceAt arm64LinuxCpuView RegWidth hget

theorem stopTraceInterp_alloc_traceAt {onStop : StopPred} {tr : List State}
    {idx : Nat} {st : State} (hget : tr[idx]? = some st) :
    StopTraceInterp onStop tr ⊢ |==> iprop(StopTraceInterp onStop tr ∗ ownTraceAt idx st) :=
  stopTraceInterpCore_alloc_traceAt arm64LinuxCpuView RegWidth hget

theorem stopTraceInterpH_alloc_horizon {onStop : StopPred} {M : Nat} {tr : List State} :
    StopTraceInterpH onStop (some M) tr ⊢
      |==> iprop(StopTraceInterpH onStop (some M) tr ∗ ownHorizon M) :=
  stopTraceInterpHCore_alloc_horizon arm64LinuxCpuView RegWidth

theorem stopTraceEffInterp_ownStopTrace_agree (onStop1 onStop2 : StopPred) (tr : List State)
    (trackEff : Bool) (eff : List Effect) (dit : Bool := false) (memCap : Option Nat := none)
    (horizon : Option Nat := none) :
    iprop(StopTraceEffInterp onStop1 tr trackEff eff dit memCap horizon ∗ ownStopTrace onStop2) ⊢
      ⌜onStop1 = onStop2⌝ :=
  stopTraceEffInterpCore_ownStopTrace_agree arm64LinuxCpuView RegWidth onStop1 onStop2 tr trackEff
    eff dit memCap horizon

theorem stopTraceInterpH_ownStopTrace_agree (onStop1 onStop2 : StopPred) (horizon : Option Nat)
    (tr : List State) :
    iprop(StopTraceInterpH onStop1 horizon tr ∗ ownStopTrace onStop2) ⊢ ⌜onStop1 = onStop2⌝ :=
  stopTraceInterpHCore_ownStopTrace_agree arm64LinuxCpuView RegWidth onStop1 onStop2 horizon tr

theorem stopTraceInterp_ownStopTrace_agree (onStop1 onStop2 : StopPred) (tr : List State) :
    iprop(StopTraceInterp onStop1 tr ∗ ownStopTrace onStop2) ⊢ ⌜onStop1 = onStop2⌝ :=
  stopTraceInterpCore_ownStopTrace_agree arm64LinuxCpuView RegWidth onStop1 onStop2 tr

theorem stopTraceInterpH_ownHorizon_agree (onStop : StopPred) (horizon : Option Nat)
    (tr : List State) (M : Nat) :
    iprop(StopTraceInterpH onStop horizon tr ∗ ownHorizon M) ⊢ ⌜horizon = some M⌝ :=
  stopTraceInterpHCore_ownHorizon_agree arm64LinuxCpuView RegWidth onStop horizon tr M

theorem stopTraceEffInterp_ownTraceAt_lookup (onStop : StopPred) (tr : List State)
    (trackEff : Bool) (eff : List Effect) (idx : Nat) (st : State) (dit : Bool := false)
    (memCap : Option Nat := none) (horizon : Option Nat := none) :
    iprop(StopTraceEffInterp onStop tr trackEff eff dit memCap horizon ∗ ownTraceAt idx st) ⊢
      ⌜tr[idx]? = some st⌝ :=
  stopTraceEffInterpCore_ownTraceAt_lookup arm64LinuxCpuView RegWidth onStop tr trackEff eff idx st
    dit memCap horizon

theorem stopTraceInterpH_ownTraceAt_lookup (onStop : StopPred) (horizon : Option Nat)
    (tr : List State) (idx : Nat) (st : State) :
    iprop(StopTraceInterpH onStop horizon tr ∗ ownTraceAt idx st) ⊢ ⌜tr[idx]? = some st⌝ :=
  stopTraceInterpHCore_ownTraceAt_lookup arm64LinuxCpuView RegWidth onStop horizon tr idx st

theorem stopTraceInterp_ownTraceAt_lookup (onStop : StopPred) (tr : List State)
    (idx : Nat) (st : State) :
    iprop(StopTraceInterp onStop tr ∗ ownTraceAt idx st) ⊢ ⌜tr[idx]? = some st⌝ :=
  stopTraceInterpCore_ownTraceAt_lookup arm64LinuxCpuView RegWidth onStop tr idx st

theorem stripStop_validN {n : Nat} {w : WorldUR} (hv : ✓{n} w) : ✓{n} (stripStop w) :=
  stripStopCore_validN arm64LinuxCpuView RegWidth hv

theorem stripStop_op (w1 w2 : WorldUR) :
    stripStop (w1 • w2) = stripStop w1 • stripStop w2 :=
  stripStopCore_op arm64LinuxCpuView RegWidth w1 w2

theorem stripStop_dist {n : Nat} {w1 w2 : WorldUR} (h : Iris.OFE.Dist n w1 w2) :
    Iris.OFE.Dist n (stripStop w1) (stripStop w2) :=
  stripStopCore_dist arm64LinuxCpuView RegWidth h

theorem stripStop_core (w : WorldUR) :
    stripStop (Iris.ORA.core w) = Iris.ORA.core (stripStop w) :=
  rfl

abbrev NoStopUPred (P : Iris.UPred WorldUR) : Prop :=
  NoStopUPredCore arm64LinuxCpuView RegWidth P

theorem noStopUPred_ownM_of_strip_self {a : WorldUR} (ha : stripStop a = a) :
    NoStopUPred (UPred.ownM a) :=
  noStopUPredCore_ownM_of_strip_self arm64LinuxCpuView RegWidth ha

theorem noStopUPred_stateInterp (s : State) : NoStopUPred (StateInterp s) :=
  noStopUPredCore_stateInterp arm64LinuxCpuView RegWidth s

theorem noStopUPred_ownFrag (f : MachineFrag) : NoStopUPred (ownFrag f) :=
  noStopUPredCore_ownFrag arm64LinuxCpuView RegWidth f

theorem noStopUPred_ownGhostSlot (s : GhostSchemaRaw) (γ : Nat) (x : GhostSlotCMRA s) :
    NoStopUPred (ownGhostSlot s γ x) :=
  noStopUPredCore_ownGhostSlot arm64LinuxCpuView RegWidth s γ x

theorem noStopUPred_emp : NoStopUPred (iprop(emp) : Iris.UPred WorldUR) :=
  noStopUPredCore_emp arm64LinuxCpuView RegWidth

theorem noStopUPred_pure (φ : Prop) : NoStopUPred (iprop(⌜φ⌝) : Iris.UPred WorldUR) :=
  noStopUPredCore_pure arm64LinuxCpuView RegWidth φ

theorem noStopUPred_sep {P Q : Iris.UPred WorldUR}
    (hP : NoStopUPred P) (hQ : NoStopUPred Q) : NoStopUPred iprop(P ∗ Q) :=
  noStopUPredCore_sep arm64LinuxCpuView RegWidth hP hQ

theorem noStopUPred_and {P Q : Iris.UPred WorldUR}
    (hP : NoStopUPred P) (hQ : NoStopUPred Q) : NoStopUPred iprop(P ∧ Q) :=
  noStopUPredCore_and arm64LinuxCpuView RegWidth hP hQ

theorem noStopUPred_or {P Q : Iris.UPred WorldUR}
    (hP : NoStopUPred P) (hQ : NoStopUPred Q) : NoStopUPred iprop(P ∨ Q) :=
  noStopUPredCore_or arm64LinuxCpuView RegWidth hP hQ

theorem noStopUPred_exist {α : Sort _} {Φ : α → Iris.UPred WorldUR}
    (hΦ : ∀ x, NoStopUPred (Φ x)) : NoStopUPred (Iris.BI.BIBase.exists Φ) :=
  noStopUPredCore_exist arm64LinuxCpuView RegWidth hΦ

theorem noStopUPred_forall {α : Sort _} {Φ : α → Iris.UPred WorldUR}
    (hΦ : ∀ x, NoStopUPred (Φ x)) : NoStopUPred (Iris.BI.BIBase.forall Φ) :=
  noStopUPredCore_forall arm64LinuxCpuView RegWidth hΦ

theorem noStopUPred_pers {P : Iris.UPred WorldUR} (hP : NoStopUPred P) :
    NoStopUPred (Iris.BI.BIBase.persistently P) :=
  noStopUPredCore_pers arm64LinuxCpuView RegWidth hP

/-! ## Effect Fragment Updates & `MachineFrag` Algebra Specializations -/

theorem ownEffFrag_frag_update {f1 f2 : EffFrag}
    (hupd : ∀ (a : EffAuth) (bf : EffFrag),
      EffFragRel a (f1 • bf) → EffFragRel a (f2 • bf))
    (hnonerased : ¬ f1.isErasedOnly) :
    ownEffFrag f1 ⊢ |==> ownEffFrag f2 :=
  ownEffFragCore_frag_update arm64LinuxCpuView RegWidth hupd hnonerased

theorem ownEffFrag_extract {f : EffFrag} {φ : Prop}
    (hnonerased : ¬ f.isErasedOnly)
    (h : ∀ a : EffAuth, EffFragRel a f → φ) :
    ownEffFrag f ⊢ ⌜φ⌝ :=
  ownEffFragCore_extract arm64LinuxCpuView RegWidth hnonerased h

theorem ownEffects_discard (eff : List Effect) :
    ownEffects eff ⊢ |==> ownEffectsIgnored :=
  ownEffectsCore_discard arm64LinuxCpuView RegWidth eff

theorem ownCtTrace_discard (ct : List Effect) :
    ownCtTrace ct ⊢ |==> ownCtTraceIgnored :=
  ownCtTraceCore_discard arm64LinuxCpuView RegWidth ct

theorem ownSyscallTrace_discard (st : List SyscallEvent) :
    ownSyscallTrace st ⊢ |==> ownSyscallTraceIgnored :=
  ownSyscallTraceCore_discard arm64LinuxCpuView RegWidth st

theorem ownDit_persist (dq : Iris.DFrac) (d : Bool) :
    ownDit dq d ⊢ |==> ownDit .discard d :=
  ownDitCore_persist arm64LinuxCpuView RegWidth dq d

theorem ownEffects_ignored_false (eff : List Effect) :
    iprop(ownEffects eff ∗ ownEffectsIgnored) ⊢ ⌜False⌝ :=
  ownEffectsCore_ignored_false arm64LinuxCpuView RegWidth eff

theorem ownCtTrace_ignored_false (ct : List Effect) :
    iprop(ownCtTrace ct ∗ ownCtTraceIgnored) ⊢ ⌜False⌝ :=
  ownCtTraceCore_ignored_false arm64LinuxCpuView RegWidth ct

theorem ownSyscallTrace_ignored_false (st : List SyscallEvent) :
    iprop(ownSyscallTrace st ∗ ownSyscallTraceIgnored) ⊢ ⌜False⌝ :=
  ownSyscallTraceCore_ignored_false arm64LinuxCpuView RegWidth st

theorem ownMemCap_unbounded_false (B : Nat) :
    iprop(ownMemCap (some B) ∗ ownMemCreditsUnbounded) ⊢ ⌜False⌝ :=
  ownMemCapCore_unbounded_false arm64LinuxCpuView RegWidth B

theorem ownDit_agree {dq1 dq2 : Iris.DFrac} {d1 d2 : Bool} :
    iprop(ownDit dq1 d1 ∗ ownDit dq2 d2) ⊢ ⌜d1 = d2⌝ :=
  ownDitCore_agree arm64LinuxCpuView RegWidth

theorem ownMemCap_agree {c1 c2 : Option Nat} :
    iprop(ownMemCap c1 ∗ ownMemCap c2) ⊢ ⌜c1 = c2⌝ :=
  ownMemCapCore_agree arm64LinuxCpuView RegWidth

@[simp] theorem fragPtsTo_nil (addr : BitVec 64) (dq : Iris.DFrac) :
    fragPtsTo addr dq [] = {} := rfl
@[simp] theorem fragPtsToUninit_zero (addr : BitVec 64) :
    fragPtsToUninit addr 0 = {} := rfl
@[simp] theorem fragProtNone_zero (addr : BitVec 64) :
    fragProtNone addr 0 = {} := rfl
@[simp] theorem fragLazyFree_zero (addr : BitVec 64) :
    fragLazyFree addr 0 = {} := rfl
@[simp] theorem fragCodeAt_nil (addr : BitVec 64) :
    fragCodeAt addr [] = {} := rfl
@[simp] theorem fragAnonRange_zero (addr : BitVec 64) :
    fragAnonRange addr 0 = {} := rfl
@[simp] theorem fragPhysMem_zero : fragPhysMem 0 = {} := rfl
@[simp] theorem fragVaSlotsAt_zero (g : VaGranularity) : fragVaSlotsAt g 0 = {} :=
  fragVaSlotsAtCore_zero g
@[simp] theorem fragVaSlots_zero : fragVaSlots 0 = {} := rfl
@[simp] theorem fragVmaTokenAt_zero (g : VaGranularity) (addr : BitVec 64) :
    fragVmaTokenAt g addr 0 = {} :=
  fragVmaTokenAtCore_zero g addr
@[simp] theorem fragVmaToken_zero (addr : BitVec 64) : fragVmaToken addr 0 = {} := rfl
@[simp] theorem fragFdCredit_zero : fragFdCredit 0 = {} := rfl

theorem fragPhysMem_add (m n : Nat) :
    fragPhysMem (m + n) = fragPhysMem m • fragPhysMem n :=
  fragPhysMemCore_add m n

theorem fragVaSlotsAt_add (g : VaGranularity) (m n : Nat) :
    fragVaSlotsAt g (m + n) = fragVaSlotsAt g m • fragVaSlotsAt g n :=
  fragVaSlotsAtCore_add g m n

theorem fragVaSlots_add (m n : Nat) :
    fragVaSlots (m + n) = fragVaSlots m • fragVaSlots n :=
  fragVaSlotsCore_add m n

theorem fragFdCredit_add (m n : Nat) :
    fragFdCredit (m + n) = fragFdCredit m • fragFdCredit n :=
  fragFdCreditCore_add m n

theorem fragPtsTo_append {addr : BitVec 64} {dq : Iris.DFrac} {bs1 bs2 : List (BitVec 8)}
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    fragPtsTo addr dq (bs1 ++ bs2) =
      fragPtsTo addr dq bs1 • fragPtsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2 :=
  fragPtsToCore_append h

theorem fragPtsToUninit_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    fragPtsToUninit addr (m + n) =
      fragPtsToUninit addr m • fragPtsToUninit (addr + BitVec.ofNat 64 m) n :=
  fragPtsToUninitCore_add h

theorem fragCodeAt_append {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    fragCodeAt addr (bs1 ++ bs2) =
      fragCodeAt addr bs1 • fragCodeAt (addr + BitVec.ofNat 64 bs1.length) bs2 :=
  fragCodeAtCore_append h

theorem fragProtNone_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    fragProtNone addr (m + n) =
      fragProtNone addr m • fragProtNone (addr + BitVec.ofNat 64 m) n :=
  fragProtNoneCore_add h

theorem fragLazyFree_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    fragLazyFree addr (m + n) =
      fragLazyFree addr m • fragLazyFree (addr + BitVec.ofNat 64 m) n :=
  fragLazyFreeCore_add h

theorem fragAnonRange_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    fragAnonRange addr (m + n) =
      fragAnonRange addr m • fragAnonRange (addr + BitVec.ofNat 64 m) n :=
  fragAnonRangeCore_add h

theorem fragPtsTo_op_dfrac (addr : BitVec 64) (dq1 dq2 : Iris.DFrac) (bs : List (BitVec 8)) :
    fragPtsTo addr (dq1 • dq2) bs = fragPtsTo addr dq1 bs • fragPtsTo addr dq2 bs :=
  fragPtsToCore_op_dfrac addr dq1 dq2 bs

theorem fragTpidr_op_dfrac (dq1 dq2 : Iris.DFrac) (tp : BitVec 64) :
    fragTpidr (dq1 • dq2) tp = fragTpidr dq1 tp • fragTpidr dq2 tp :=
  fragTpidrCore_op_dfrac dq1 dq2 tp

theorem fragFdOwn_op_dfrac (fd : BitVec 64) (dq1 dq2 : Iris.DFrac) (entry : FdEntry) :
    fragFdOwn fd (dq1 • dq2) entry = fragFdOwn fd dq1 entry • fragFdOwn fd dq2 entry :=
  fragFdOwnCore_op_dfrac fd dq1 dq2 entry

theorem fragFsEntries_op_dfrac (dq1 dq2 : Iris.DFrac) (entries : FsPath → Option FsEntry) :
    fragFsEntries (dq1 • dq2) entries = fragFsEntries dq1 entries • fragFsEntries dq2 entries :=
  fragFsEntriesCore_op_dfrac dq1 dq2 entries

/-! ## `ownFrag` Pure Extraction, Persistence Updates, Agreement, & Disjointness -/

theorem ownFrag_pure_of_rel_va {b : MachineFrag} {P : Prop} [FragOomNeutral b]
    (h : ∀ s : State, UserVaMapped s.mem → MachineRelProp s b → P) :
    ownFrag b ⊢ ⌜P⌝ :=
  ownFragCore_pure_of_rel_va arm64LinuxCpuView RegWidth h

theorem ownFrag_pure_of_rel {b : MachineFrag} {P : Prop} [FragOomNeutral b]
    (h : ∀ s : State, MachineRelProp s b → P) :
    ownFrag b ⊢ ⌜P⌝ :=
  ownFragCore_pure_of_rel arm64LinuxCpuView RegWidth h

theorem ownFrag_fragPtsTo_persist (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    ownFrag (fragPtsTo addr dq bs) ⊢ |==> ownFrag (fragPtsTo addr .discard bs) :=
  ownFragCore_fragPtsTo_persist arm64LinuxCpuView RegWidth addr dq bs

theorem ownFrag_fragPtsTo_uninit_of_full (addr : BitVec 64) (bs : List (BitVec 8)) :
    ownFrag (fragPtsTo addr (.own 1) bs) ⊢ |==> ownFrag (fragPtsToUninit addr bs.length) :=
  ownFragCore_fragPtsTo_uninit_of_full arm64LinuxCpuView RegWidth addr bs

theorem ownFrag_fragAnonRange_drop (addr : BitVec 64) (len : Nat) :
    ownFrag (fragAnonRange addr len) ⊢ |==> ownFrag {} :=
  ownFragCore_fragAnonRange_drop arm64LinuxCpuView RegWidth addr len

theorem ownFrag_fragPtsToUninit_lazyFree (addr : BitVec 64) (len : Nat) :
    ownFrag (fragPtsToUninit addr len) ⊢ |==> ownFrag (fragLazyFree addr len) :=
  ownFragCore_fragPtsToUninit_lazyFree arm64LinuxCpuView RegWidth addr len

theorem ownFrag_fragPtsTo_lazyFree_of_full (addr : BitVec 64) (bs : List (BitVec 8)) :
    ownFrag (fragPtsTo addr (.own 1) bs) ⊢ |==> ownFrag (fragLazyFree addr bs.length) :=
  ownFragCore_fragPtsTo_lazyFree_of_full arm64LinuxCpuView RegWidth addr bs

theorem ownFrag_fragBrkUnmapped_shrink {lo hi lo' hi' : Nat}
    (hlo : lo ≤ lo') (hmid : lo' ≤ hi') (hhi : hi' ≤ hi) :
    ownFrag (fragBrkUnmapped lo hi) ⊢ |==> ownFrag (fragBrkUnmapped lo' hi') :=
  ownFragCore_fragBrkUnmapped_shrink arm64LinuxCpuView RegWidth hlo hmid hhi

theorem ownFrag_fragTpidr_persist (dq : Iris.DFrac) (tp : BitVec 64) :
    ownFrag (fragTpidr dq tp) ⊢ |==> ownFrag (fragTpidr .discard tp) :=
  ownFragCore_fragTpidr_persist arm64LinuxCpuView RegWidth dq tp

theorem ownFrag_fragFsEntries_persist (dq : Iris.DFrac) (entries : FsPath → Option FsEntry) :
    ownFrag (fragFsEntries dq entries) ⊢ |==> ownFrag (fragFsEntries .discard entries) :=
  ownFragCore_fragFsEntries_persist arm64LinuxCpuView RegWidth dq entries

theorem ownFrag_fragFdOwn_persist (fd : BitVec 64) (dq : Iris.DFrac) (entry : FdEntry) :
    ownFrag (fragFdOwn fd dq entry) ⊢ |==> ownFrag (fragFdOwn fd .discard entry) :=
  ownFragCore_fragFdOwn_persist arm64LinuxCpuView RegWidth fd dq entry

theorem machineRelProp_fragPtsTo_read8 {s : State} {addr : BitVec 64} {dq : Iris.DFrac}
    {bs : List (BitVec 8)} (hrel : MachineRelProp s (fragPtsTo addr dq bs)) :
    bs.length ≤ 2 ^ 64 ∧
      ∀ (i : Nat) (hi : i < bs.length),
        s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi :=
  machineRelPropCore_fragPtsTo_read8 arm64LinuxCpuView hrel

theorem ownFrag_fragPtsTo_agree {addr : BitVec 64} {dq1 dq2 : Iris.DFrac}
    {bs1 bs2 : List (BitVec 8)} (hlen_eq : bs1.length = bs2.length) :
    iprop(ownFrag (fragPtsTo addr dq1 bs1) ∗ ownFrag (fragPtsTo addr dq2 bs2)) ⊢
      ⌜bs1 = bs2⌝ :=
  ownFragCore_fragPtsTo_agree arm64LinuxCpuView RegWidth hlen_eq

theorem ownFrag_fragPtsTo_disjoint_full {addr : BitVec 64} {dq : Iris.DFrac}
    {bs1 bs2 : List (BitVec 8)} (h1 : 0 < bs1.length) (h2 : 0 < bs2.length) :
    iprop(ownFrag (fragPtsTo addr (.own 1) bs1) ∗ ownFrag (fragPtsTo addr dq bs2)) ⊢ False :=
  ownFragCore_fragPtsTo_disjoint_full arm64LinuxCpuView RegWidth h1 h2

theorem ownFrag_fragPtsToUninit_disjoint_ptsTo {a1 a2 : BitVec 64} {n1 : Nat}
    {dq : Iris.DFrac} {bs : List (BitVec 8)} :
    iprop(ownFrag (fragPtsToUninit a1 n1) ∗ ownFrag (fragPtsTo a2 dq bs)) ⊢
      ⌜n1 = 0 ∨ bs.length = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat⌝ :=
  ownFragCore_fragPtsToUninit_disjoint_ptsTo arm64LinuxCpuView RegWidth

theorem ownFrag_fragCodeAt_disjoint_ptsTo_own {addr : BitVec 64} {q : Iris.Qp}
    {bs1 bs2 : List (BitVec 8)} (h1 : 0 < bs1.length) (h2 : 0 < bs2.length) :
    iprop(ownFrag (fragCodeAt addr bs1) ∗ ownFrag (fragPtsTo addr (.own q) bs2)) ⊢ False :=
  ownFragCore_fragCodeAt_disjoint_ptsTo_own arm64LinuxCpuView RegWidth h1 h2

theorem ownFrag_fragCodeAt_disjoint_uninit {addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} (h1 : 0 < bs.length) (h2 : 0 < n) :
    iprop(ownFrag (fragCodeAt addr bs) ∗ ownFrag (fragPtsToUninit addr n)) ⊢ False :=
  ownFragCore_fragCodeAt_disjoint_uninit arm64LinuxCpuView RegWidth h1 h2

theorem ownFrag_fragCodeAt_disjoint_protNone {addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} (h1 : 0 < bs.length) (h2 : 0 < n) :
    iprop(ownFrag (fragCodeAt addr bs) ∗ ownFrag (fragProtNone addr n)) ⊢ False :=
  ownFragCore_fragCodeAt_disjoint_protNone arm64LinuxCpuView RegWidth h1 h2

theorem ownFrag_fragTpidr_agree {dq1 dq2 : Iris.DFrac} {tp1 tp2 : BitVec 64} :
    iprop(ownFrag (fragTpidr dq1 tp1) ∗ ownFrag (fragTpidr dq2 tp2)) ⊢ ⌜tp1 = tp2⌝ :=
  ownFragCore_fragTpidr_agree arm64LinuxCpuView RegWidth

theorem ownFrag_fragFsEntries_agree {dq1 dq2 : Iris.DFrac}
    {e1 e2 : FsPath → Option FsEntry} :
    iprop(ownFrag (fragFsEntries dq1 e1) ∗ ownFrag (fragFsEntries dq2 e2)) ⊢ ⌜e1 = e2⌝ :=
  ownFragCore_fragFsEntries_agree arm64LinuxCpuView RegWidth

theorem ownFrag_fragSigActions_disjoint {a1 a2 : BitVec 32 → SigAction} :
    iprop(ownFrag (fragSigActions a1) ∗ ownFrag (fragSigActions a2)) ⊢ False :=
  ownFragCore_fragSigActions_disjoint arm64LinuxCpuView RegWidth

theorem ownFrag_fragSigAltStack_disjoint {s1 s2 : SigAltStack} :
    iprop(ownFrag (fragSigAltStack s1) ∗ ownFrag (fragSigAltStack s2)) ⊢ False :=
  ownFragCore_fragSigAltStack_disjoint arm64LinuxCpuView RegWidth

theorem ownFrag_fragSigMask_disjoint {m1 m2 : BitVec 64} :
    iprop(ownFrag (fragSigMask m1) ∗ ownFrag (fragSigMask m2)) ⊢ False :=
  ownFragCore_fragSigMask_disjoint arm64LinuxCpuView RegWidth

theorem ownFrag_fragSigPending_disjoint {p1 p2 : BitVec 64} :
    iprop(ownFrag (fragSigPending p1) ∗ ownFrag (fragSigPending p2)) ⊢ False :=
  ownFragCore_fragSigPending_disjoint arm64LinuxCpuView RegWidth

theorem ownFrag_fragFdOwn_agree {fd : BitVec 64} {dq1 dq2 : Iris.DFrac}
    {e1 e2 : FdEntry} :
    iprop(ownFrag (fragFdOwn fd dq1 e1) ∗ ownFrag (fragFdOwn fd dq2 e2)) ⊢ ⌜e1 = e2⌝ :=
  ownFragCore_fragFdOwn_agree arm64LinuxCpuView RegWidth

/-! ## Generic Pluggable OS Resource Algebra (`CpuRelProp`, `WorldURFor`, `linuxWorld`) -/

/-- Universal architectural CPU authoritative-fragment relation (5 fields, OS-independent). -/
def CpuRelProp {V : Type} [VmMeta V] (c : CpuView V) (f : CpuFrag) : Prop :=
  CpuRelPropCore c.regs c.tpidrEl0 c.mem c.exclFails f

/-- Linux-specific authoritative-fragment relation (15 OS fields).
    Definitionally equal to `LinuxRelPropCore arm64VaSlotConfig s.mem s.os os`. -/
abbrev LinuxRelProp (s : State) (os : LinuxUR) : Prop :=
  LinuxRelPropCore arm64VaSlotConfig s.mem s.os os

/-- Architectural `CpuView` projection of a Linux user-space `Arm64.State`. -/
def linuxCpuView (s : State) : CpuView LinuxVmMeta where
  pc        := s.pc
  regs      := MachineRegs.ofState s
  tpidrEl0  := s.tpidrEl0
  mem       := s.mem
  exclFails := s.exclFails

theorem machineRelProp_iff_cpu_linux (s : State) (f : MachineFrag) :
    MachineRelProp s f ↔ CpuRelProp (linuxCpuView s) f.cpu ∧ LinuxRelProp s f.os :=
  machineRelPropCore_iff_cpu_linux arm64LinuxCpuView s f

theorem cpuRelProp_unit {V : Type} [VmMeta V] (c : CpuView V) : CpuRelProp c {} :=
  cpuRelPropCore_unit c.regs c.tpidrEl0 c.mem c.exclFails

theorem cpuRelProp_valid {V : Type} [VmMeta V] {c : CpuView V} {f : CpuFrag}
    (h : CpuRelProp c f) : ✓ f :=
  cpuRelPropCore_valid h

theorem cpuRelProp_mono_left {V : Type} [VmMeta V] {c : CpuView V} {f1 f2 : CpuFrag}
    (h : CpuRelProp c (f1 • f2)) : CpuRelProp c f1 :=
  cpuRelPropCore_mono_left h

theorem cpuRelProp_mono {V : Type} [VmMeta V] {c : CpuView V} {f1 f2 : CpuFrag}
    (h : CpuRelProp c f1) (hle : f2 ≼ f1) : CpuRelProp c f2 :=
  cpuRelPropCore_mono h hle

/-- Iris `UCMRA` wrapper lifting any Iris-free `DiscreteUCMRA` into a genuine `Iris.UCMRA` +
    `Iris.ORA.Discrete` instance without exposing `Iris` in `MachineSemantics`. -/
@[ext]
structure DiscreteUCMRA.Wrap (U : DiscreteUCMRA) where
  val : U.Carrier

namespace DiscreteUCMRA.Wrap

instance (U : DiscreteUCMRA) : Inhabited (Wrap U) := ⟨⟨U.unit⟩⟩
instance (U : DiscreteUCMRA) : Iris.COFE (Wrap U) := Iris.COFE.ofDiscrete (Wrap U)
instance (U : DiscreteUCMRA) : Iris.OFE.Discrete (Wrap U) := ⟨fun h => h⟩
instance (U : DiscreteUCMRA) (x : Wrap U) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

instance (U : DiscreteUCMRA) : Iris.CMRA (Wrap U) :=
  Iris.CMRA.ofDiscreteTotal
    (fun x => ⟨U.core x.val⟩)
    (fun a b => ⟨U.op a.val b.val⟩)
    (fun x => U.Valid x.val)
    (fun x y z => Wrap.ext (U.assoc x.val y.val z.val).symm)
    (fun x y => Wrap.ext (U.comm x.val y.val))
    (fun x => Wrap.ext (U.core_op x.val))
    (fun x => Wrap.ext (U.core_idemp x.val))
    (fun x y hv => U.valid_op_l x.val y.val hv)
    (fun x y => by
      obtain ⟨c, hc⟩ := U.core_mono x.val (U.op x.val y.val) ⟨y.val, rfl⟩
      exact ⟨⟨c⟩, Wrap.ext hc⟩)

instance (U : DiscreteUCMRA) : Iris.ORA.Discrete (Wrap U) where
  discrete_valid h := h

instance (U : DiscreteUCMRA) : Iris.UCMRA (Wrap U) := Iris.UORA.ofUCMRAData {
  unit := ⟨U.unit⟩
  unit_valid := U.unit_valid
  unit_left_id {x} := Wrap.ext (U.unit_left_id x.val)
  pcore_unit := congrArg some (Wrap.ext U.core_unit)
}

@[simp] theorem op_val (U : DiscreteUCMRA) (a b : Wrap U) :
    (a • b).val = U.op a.val b.val := rfl
@[simp] theorem unit_val (U : DiscreteUCMRA) :
    (Iris.UORA.unit : Wrap U).val = U.unit := rfl

end DiscreteUCMRA.Wrap

/-- Generic authoritative-fragment view relation for any pluggable `WorldModel`. -/
def MachineViewRelFor (W : WorldModel) :
    Iris.ViewRel (DiscreteVal W.State) (MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)) :=
  fun _ s f => W.stateInv s.val ∧ CpuRelProp (W.cpuOf s.val) f.cpu ∧ W.osRel s.val f.os.val

instance instIsViewRelMachineFor (W : WorldModel) : Iris.IsViewRel (MachineViewRelFor W) :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha
      subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Iris.OFE.Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      rw [hbf_eq] at hrel
      exact ⟨hrel.1, cpuRelProp_mono_left (f1 := b2.cpu) (f2 := bf.cpu) hrel.2.1, W.osRel_mono _ _ _ hrel.2.2⟩)
    (rel_validN := fun _ a b hrel =>
      MachineFragFor.validProp_of_cpu_os (cpuRelProp_valid hrel.2.1) (W.osRel_valid a.val b.os.val hrel.2.2))
    (rel_unit := fun _ => by
      obtain ⟨s0, hinv⟩ := W.stateInv_inhabited
      exact ⟨⟨s0⟩, hinv, cpuRelProp_unit (W.cpuOf s0), W.osRel_unit s0⟩)

instance instIsViewRelDiscreteMachineFor (W : WorldModel) :
    Iris.IsViewRelDiscrete (MachineViewRelFor W) where
  discrete _ _ _ h := h

/-- OS-parameterized authoritative-fragment machine camera. -/
abbrev MachineURFor (W : WorldModel) : Type := Iris.View (MachineViewRelFor W)

/-- OS-parameterized separation-logic world camera (`MachineURFor W × GhostUR`).
    Intentionally excludes `StopTraceUR` so `ReachesFor` lifts unconditionally into
    reactive/non-terminating `ReachesOrRunsForever` and `SafeForever`. -/
abbrev WorldURFor (W : WorldModel) : Type := MachineURFor W × GhostUR

/-- Authoritative machine state interpretation `●V ⟨s⟩` in `UPred (WorldURFor W)`. -/
def StateInterpFor (W : WorldModel) (s : W.State) : Iris.UPred (WorldURFor W) :=
  UPred.ownM (●V (DiscreteVal.mk s), Iris.UORA.unit)

/-- Embed a `MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)` into `WorldURFor W`. -/
def machineFragWorldFor (W : WorldModel)
    (f : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)) : WorldURFor W :=
  (◯V f, Iris.UORA.unit)

/-- Own a combined CPU+OS fragment in `UPred (WorldURFor W)`. -/
def ownFragFor (W : WorldModel)
    (f : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)) : Iris.UPred (WorldURFor W) :=
  UPred.ownM (machineFragWorldFor W f)

/-- Own a universal AArch64 `CpuFrag` in `UPred (WorldURFor W)`. -/
def ownCpuFragFor (W : WorldModel) (c : CpuFrag) : Iris.UPred (WorldURFor W) :=
  ownFragFor W (MachineFragFor.ofCpuOs c Iris.UORA.unit)

/-- Own a target-specific OS fragment `os : W.OsUR.Carrier` in `UPred (WorldURFor W)`. -/
def ownOsFor (W : WorldModel) (os : W.OsUR.Carrier) : Iris.UPred (WorldURFor W) :=
  ownFragFor W (MachineFragFor.ofCpuOs {} ⟨os⟩)

/-- Own a ghost slot `(s, γ, x)` in `UPred (WorldURFor W)`. -/
def ownGhostSlotFor (W : WorldModel) (s : GhostSchemaRaw) (γ : Nat)
    (x : GhostSlotCMRA s) : Iris.UPred (WorldURFor W) :=
  UPred.ownM (Iris.UORA.unit, ghostSingleton s γ x)

theorem ownFragFor_unit (W : WorldModel) :
    ownFragFor W Iris.UORA.unit = iprop(emp) := by
  unfold ownFragFor machineFragWorldFor
  have h : ((◯V (Iris.UORA.unit : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)),
      (Iris.UORA.unit : GhostUR)) : WorldURFor W) = Iris.UORA.unit :=
    Prod.ext rfl rfl
  rw [h]
  exact UPred.ownM_unit'.to_eq.trans Iris.BI.true_emp.to_eq

theorem ownFragFor_op (W : WorldModel)
    (f1 f2 : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)) :
    ownFragFor W (f1 • f2) = iprop(ownFragFor W f1 ∗ ownFragFor W f2) := by
  unfold ownFragFor machineFragWorldFor
  have h : ((◯V (f1 • f2), (Iris.UORA.unit : GhostUR)) : WorldURFor W) =
      ((◯V f1, (Iris.UORA.unit : GhostUR)) : WorldURFor W) •
      ((◯V f2, (Iris.UORA.unit : GhostUR)) : WorldURFor W) :=
    Prod.ext rfl (Iris.UORA.unit_left_id.symm)
  rw [h]
  exact (UPred.ownM_op _ _).to_eq

theorem ownCpuFragFor_op (W : WorldModel) (c1 c2 : CpuFrag) :
    ownCpuFragFor W (c1 • c2) = iprop(ownCpuFragFor W c1 ∗ ownCpuFragFor W c2) := by
  unfold ownCpuFragFor
  have h : (MachineFragFor.ofCpuOs (c1 • c2) Iris.UORA.unit : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)) =
      (MachineFragFor.ofCpuOs c1 Iris.UORA.unit : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)) •
      (MachineFragFor.ofCpuOs c2 Iris.UORA.unit : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)) :=
    MachineFragFor.ext_cpu_os rfl (Iris.UORA.unit_left_id.symm)
  rw [h, ownFragFor_op]

theorem ownOsFor_op (W : WorldModel) (o1 o2 : W.OsUR.Carrier) :
    ownOsFor W (W.OsUR.op o1 o2) = iprop(ownOsFor W o1 ∗ ownOsFor W o2) := by
  unfold ownOsFor
  have h : (MachineFragFor.ofCpuOs {} ⟨W.OsUR.op o1 o2⟩ : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)) =
      (MachineFragFor.ofCpuOs {} ⟨o1⟩ : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)) •
      (MachineFragFor.ofCpuOs {} ⟨o2⟩ : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)) :=
    MachineFragFor.ext_cpu_os rfl rfl
  rw [h, ownFragFor_op]

theorem coreId_cpuFragCodeAtFor (W : WorldModel) (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (machineFragWorldFor W (MachineFragFor.ofCpuOs (cpuFragCodeAt addr bs) Iris.UORA.unit)) where
  core_id := by
    refine Iris.Prod.pcore_eq_some.mpr ⟨?_, Iris.UORA.pcore_unit⟩
    change some (Iris.View.mk none (MachineFragFor.coreVal (MachineFragFor.ofCpuOs (cpuFragCodeAt addr bs) Iris.UORA.unit)) : MachineURFor W) =
      some (◯V (MachineFragFor.ofCpuOs (cpuFragCodeAt addr bs) Iris.UORA.unit))
    congr 1; congr 1
    refine MachineFragFor.ext_cpu_os ?_ (DiscreteUCMRA.Wrap.ext W.OsUR.core_unit)
    refine CpuFrag.ext rfl rfl (funext fun _ => rfl) (funext fun a => ?_) rfl
    change Iris.ORA.core ((cpuFragCodeAt addr bs).codeMem a) = (cpuFragCodeAt addr bs).codeMem a
    cases (cpuFragCodeAt addr bs).codeMem a <;> rfl

theorem coreId_cpuFragPtsTo_discardFor (W : WorldModel) (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (machineFragWorldFor W (MachineFragFor.ofCpuOs (cpuFragPtsTo addr .discard bs) Iris.UORA.unit)) where
  core_id := by
    refine Iris.Prod.pcore_eq_some.mpr ⟨?_, Iris.UORA.pcore_unit⟩
    change some (Iris.View.mk none (MachineFragFor.coreVal (MachineFragFor.ofCpuOs (cpuFragPtsTo addr .discard bs) Iris.UORA.unit)) : MachineURFor W) =
      some (◯V (MachineFragFor.ofCpuOs (cpuFragPtsTo addr .discard bs) Iris.UORA.unit))
    congr 1; congr 1
    refine MachineFragFor.ext_cpu_os ?_ (DiscreteUCMRA.Wrap.ext W.OsUR.core_unit)
    refine CpuFrag.ext rfl rfl (funext fun a => ?_) (funext fun _ => rfl) rfl
    change Iris.ORA.core ((cpuFragPtsTo addr .discard bs).dataMem a) = (cpuFragPtsTo addr .discard bs).dataMem a
    simp only [cpuFragPtsTo]
    split
    · split <;> rfl
    · split <;> rfl

theorem coreId_cpuFragTpidr_discardFor (W : WorldModel) (tp : BitVec 64) :
    Iris.ORA.CoreId (machineFragWorldFor W (MachineFragFor.ofCpuOs (cpuFragTpidr .discard tp) Iris.UORA.unit)) where
  core_id := by
    refine Iris.Prod.pcore_eq_some.mpr ⟨?_, Iris.UORA.pcore_unit⟩
    change some (Iris.View.mk none (MachineFragFor.coreVal (MachineFragFor.ofCpuOs (cpuFragTpidr .discard tp) Iris.UORA.unit)) : MachineURFor W) =
      some (◯V (MachineFragFor.ofCpuOs (cpuFragTpidr .discard tp) Iris.UORA.unit))
    congr 1; congr 1
    refine MachineFragFor.ext_cpu_os ?_ (DiscreteUCMRA.Wrap.ext W.OsUR.core_unit)
    exact CpuFrag.ext rfl rfl (funext fun _ => rfl) (funext fun _ => rfl) rfl

/-- Extract the authoritative-fragment relation `W.stateInv s ∧ CpuRelProp ∧ W.osRel` from
    `StateInterpFor W s ∗ ownFragFor W f`. -/
theorem stateInterpFor_ownFragFor_rel (W : WorldModel) (s : W.State)
    (f : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)) :
    iprop(StateInterpFor W s ∗ ownFragFor W f) ⊢
      ⌜W.stateInv s ∧ CpuRelProp (W.cpuOf s) f.cpu ∧ W.osRel s f.os.val⌝ := by
  have hcomb : iprop(StateInterpFor W s ∗ ownFragFor W f) =
      UPred.ownM ((Iris.ORA.op (●V (DiscreteVal.mk s) : MachineURFor W) (◯V f),
        (Iris.UORA.unit : GhostUR)) : WorldURFor W) := by
    unfold StateInterpFor ownFragFor machineFragWorldFor
    rw [(UPred.ownM_op _ _).to_eq.symm]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hcomb]
  intro n x hx
  have hv0 : ✓{0} ((Iris.ORA.op (●V (DiscreteVal.mk s) : MachineURFor W) (◯V f),
      (Iris.UORA.unit : GhostUR)) : WorldURFor W) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelFor W) (n := 0)).mp hv0.1

/-- Frame-preserving state + fragment update in `UPred (WorldURFor W)`. -/
theorem stateInterpFor_frame_update (W : WorldModel) (s s' : W.State)
    (f f' : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR))
    (hupd : ∀ bf : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR),
      W.stateInv s →
      CpuRelProp (W.cpuOf s) (f.cpu • bf.cpu) →
      W.osRel s (W.OsUR.op f.os.val bf.os.val) →
      W.stateInv s' ∧
      CpuRelProp (W.cpuOf s') (f'.cpu • bf.cpu) ∧
      W.osRel s' (W.OsUR.op f'.os.val bf.os.val)) :
    iprop(StateInterpFor W s ∗ ownFragFor W f) ⊢
      |==> iprop(StateInterpFor W s' ∗ ownFragFor W f') := by
  have h1 : iprop(StateInterpFor W s ∗ ownFragFor W f) =
      UPred.ownM ((Iris.ORA.op (●V (DiscreteVal.mk s) : MachineURFor W) (◯V f),
        (Iris.UORA.unit : GhostUR)) : WorldURFor W) := by
    unfold StateInterpFor ownFragFor machineFragWorldFor
    rw [(UPred.ownM_op _ _).to_eq.symm]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  have h2 : iprop(StateInterpFor W s' ∗ ownFragFor W f') =
      UPred.ownM ((Iris.ORA.op (●V (DiscreteVal.mk s') : MachineURFor W) (◯V f'),
        (Iris.UORA.unit : GhostUR)) : WorldURFor W) := by
    unfold StateInterpFor ownFragFor machineFragWorldFor
    rw [(UPred.ownM_op _ _).to_eq.symm]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [h1, h2]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  exact Iris.View.auth_one_op_frag_update (R := MachineViewRelFor W) fun _ bf hr =>
    hupd bf hr.1 hr.2.1 hr.2.2

/-- Frame-preserving CPU-only update on `WorldURFor W`: updates `c → c'` while framing EVERY
    untouched `CpuFrag` and `W.OsUR` fragment. -/
theorem stateInterpFor_cpu_update (W : WorldModel) (s s' : W.State)
    (c c' : CpuFrag)
    (hinv : W.stateInv s → W.stateInv s')
    (hos : ∀ os, W.osRel s os → W.osRel s' os)
    (hcpu : ∀ bc : CpuFrag,
      CpuRelProp (W.cpuOf s) (c • bc) →
      CpuRelProp (W.cpuOf s') (c' • bc)) :
    iprop(StateInterpFor W s ∗ ownCpuFragFor W c) ⊢
      |==> iprop(StateInterpFor W s' ∗ ownCpuFragFor W c') := by
  refine stateInterpFor_frame_update W s s'
    (MachineFragFor.ofCpuOs c Iris.UORA.unit) (MachineFragFor.ofCpuOs c' Iris.UORA.unit) ?_
  intro bf hinv_s hcpu_s hos_s
  refine ⟨hinv hinv_s, hcpu bf.cpu hcpu_s, ?_⟩
  change W.osRel s (W.OsUR.op W.OsUR.unit bf.os.val) at hos_s
  change W.osRel s' (W.OsUR.op W.OsUR.unit bf.os.val)
  rw [W.OsUR.unit_left_id] at hos_s ⊢
  exact hos bf.os.val hos_s

/-- Linux OS resource algebra packaged as an Iris-free `DiscreteUCMRA`. -/
def linuxOsUR : DiscreteUCMRA where
  Carrier := LinuxUR
  Valid := LinuxUR.ValidProp
  op := LinuxUR.opVal
  unit := {}
  core := LinuxUR.coreVal
  assoc _ _ _ := Iris.ORA.assoc.symm
  comm _ _ := Iris.ORA.comm
  core_op a := Iris.ORA.core_op a
  core_idemp a := Iris.ORA.core_idem a
  core_mono a b h := by
    have hx : Iris.ORA.pcore a = some (Iris.ORA.core a) := Iris.ORA.pcore_eq_core a
    obtain ⟨cy, hcy, hinc⟩ := Iris.ORA.pcore_mono' (x := a) (y := b) h hx
    have hcy' : cy = Iris.ORA.core b := by
      rw [Iris.ORA.pcore_eq_core b] at hcy
      exact (Option.some.inj hcy).symm
    subst hcy'
    exact hinc
  valid_op_l a b hv := Iris.ORA.valid_op_left (x := a) (y := b) hv
  unit_valid := Iris.UORA.unit_valid (α := LinuxUR)
  unit_left_id _ := Iris.UORA.unit_left_id
  core_unit := Option.some.inj (Iris.UORA.pcore_unit (α := LinuxUR))

/-- Linux user-space `WorldModel` instance (`Arm64.State`, `linuxOsUR`, `UserVaMapped ∧ SigStateInv`,
    and `LinuxRelProp`). -/
def linuxWorld : WorldModel where
  State := State
  VmExt := LinuxVmMeta
  vmMeta := inferInstance
  OsUR := linuxOsUR
  cpuOf := linuxCpuView
  stateInv s := UserVaMapped s.mem ∧ SigStateInv s
  osRel := LinuxRelProp
  osRel_mono s x y h := by
    have hm : MachineRelProp s ((MachineFragFor.ofCpuOs {} x : MachineFrag) • MachineFragFor.ofCpuOs {} y) :=
      (machineRelProp_iff_cpu_linux s ((MachineFragFor.ofCpuOs {} x : MachineFrag) • MachineFragFor.ofCpuOs {} y)).mpr ⟨cpuRelProp_unit _, h⟩
    exact ((machineRelProp_iff_cpu_linux s (MachineFragFor.ofCpuOs {} x)).mp (machineRelProp_mono hm ⟨MachineFragFor.ofCpuOs {} y, rfl⟩)).2
  osRel_valid s x h := by
    have hm : MachineRelProp s (MachineFragFor.ofCpuOs {} x) :=
      (machineRelProp_iff_cpu_linux s (MachineFragFor.ofCpuOs {} x)).mpr ⟨cpuRelProp_unit _, h⟩
    exact (machineRelProp_valid hm).2.2.2.2
  osRel_unit s :=
    ⟨(fun _ _ h => nomatch h), trivial, Nat.zero_le _, (fun _ _ h => nomatch h),
     Nat.zero_le _, trivial, trivial, trivial, trivial, vaSlotsRel_unit s.mem,
     trivial, trivial, trivial, trivial, (fun _ h => nomatch h)⟩
  stateInv_inhabited := ⟨{ os := {} }, (fun _ ha => nomatch ha), ⟨rfl, rfl, rfl⟩⟩

end AtomSep
