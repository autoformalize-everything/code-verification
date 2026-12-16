/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.World
public import ProofLib.Core.GenericModelCore
import ProofLib.Core.Model

/-!
# OS-Portable AArch64 Execution Model & Reactive Safety (`ProofLib.Core.GenericModel`)

- **Layer / Role**: Internal engine model (`ProofLib:Proof`, imported privately by
  `ProofLib.Logic.Generic`).
- **Purpose**: Instantiates the ISA-neutral execution judgments and adequacy theorems from
  `ProofLib.Core.GenericModelCore` for AArch64 (`MachineModel`, `WorldModel`, `WorldURFor`,
  `StateInterpFor`) and supplies AArch64-specific rules:
  1. Thin AArch64 specializations of `ExecAtRawFor`, `ExecAtInfRawFor`, `ReachesRawFor`,
     `ReachesOrRunsForeverRaw`, `SafeForeverRaw`, their structural/coinduction/event-step rules,
     and adequacy (`ReachesRawFor.adequate`, `SafeForeverRaw.adequate`,
     `SafeForeverRaw.adequate_reachable`).
  2. Universal OS-independent architectural AArch64 CPU instruction step rules
     (`cpuRelProp_codeAt_fetch`, `ExecAtRawFor.step_pure`, `ExecAtInfRawFor.step_pure_succ`,
     `ReachesRawFor.step_pure`).
  3. `linuxMachine : MachineModel` instantiation bridging back to `ProcessRunsTo` and
     `ProcessPartialRunsTo`.
-/

@[expose] public section

local stepindex Nat

set_option autoImplicit false

namespace AtomSep

open Arm64 Arm64.Process

/-! ## 1. Polymorphic `UPred (WorldURFor W)` BI Helpers -/

theorem bupd_pure_elim_for {W : WorldModel} {φ : Prop} :
    (|==> (⌜φ⌝ : Iris.UPred (WorldURFor W))) ⊢ ⌜φ⌝ :=
  bupd_pure_elim_gen

theorem pure_sep_intro_l_for {W : WorldModel} {φ : Prop} {P Q : Iris.UPred (WorldURFor W)}
    (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  pure_sep_intro_l_gen hφ h

theorem pure_sep_elim_l_for {W : WorldModel} {φ : Prop} {Q R : Iris.UPred (WorldURFor W)}
    (h : φ → (Q ⊢ R)) : iprop(⌜φ⌝ ∗ Q) ⊢ R :=
  pure_sep_elim_l_gen h

theorem assert_pure_l_for {W : WorldModel} {φ : Prop} {P : Iris.UPred (WorldURFor W)}
    (h : P ⊢ ⌜φ⌝) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  assert_pure_l_gen h

/-! ## 2. Generic Execution Anchors & Separation-Logic Judgments -/

/-- Stopping execution anchor over `WorldURFor M.world`. -/
def ExecAtRawFor (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (onStop : List M.Event → M.world.State → Prop)
    (pc : BitVec 64) : Iris.UPred (WorldURFor M.world) :=
  GenericExecAtRawCore M (StateInterpFor M.world) prefixOk onExit onStop pc

/-- Step-indexed reactive/infinite execution anchor over `WorldURFor M.world`. -/
def ExecAtInfRawFor (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (k : Nat) (pc : BitVec 64) : Iris.UPred (WorldURFor M.world) :=
  GenericExecAtInfRawCore M (StateInterpFor M.world) prefixOk onExit k pc

theorem bupd_execAtRawFor {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {onStop : List M.Event → M.world.State → Prop} {pc : BitVec 64} :
    (|==> ExecAtRawFor M prefixOk onExit onStop pc) ⊢
      ExecAtRawFor M prefixOk onExit onStop pc :=
  bupd_genericExecAtRawCore

theorem bupd_execAtInfRawFor {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64} :
    (|==> ExecAtInfRawFor M prefixOk onExit k pc) ⊢
      ExecAtInfRawFor M prefixOk onExit k pc :=
  bupd_execAtInfRawCore

theorem ExecAtInfRawFor.zero {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64} {P : Iris.UPred (WorldURFor M.world)} :
    P ⊢ ExecAtInfRawFor M prefixOk onExit 0 pc :=
  GenericExecAtInfRawCore.zero

theorem ExecAtInfRawFor.anti_mono {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k1 k2 : Nat} {pc : BitVec 64} (hle : k1 ≤ k2) :
    ExecAtInfRawFor M prefixOk onExit k2 pc ⊢ ExecAtInfRawFor M prefixOk onExit k1 pc :=
  GenericExecAtInfRawCore.anti_mono hle

theorem execAtRawFor_to_execAtInfRawFor (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (k : Nat) (pc : BitVec 64) :
    ExecAtRawFor M prefixOk onExit (SafeForN M prefixOk onExit k) pc ⊢
      ExecAtInfRawFor M prefixOk onExit k pc :=
  genericExecAtRawCore_to_execAtInfRawCore M (StateInterpFor M.world) prefixOk onExit k pc

theorem execAtInfRawFor_to_execAtRawFor (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (k : Nat) (pc : BitVec 64) :
    ExecAtInfRawFor M prefixOk onExit k pc ⊢
      ExecAtRawFor M prefixOk onExit (SafeForN M prefixOk onExit k) pc :=
  execAtInfRawCore_to_execAtRawCore M (StateInterpFor M.world) prefixOk onExit k pc

/-- Terminating / stopping separation-logic reachability over any `MachineModel`. -/
def ReachesRawFor (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (pc : BitVec 64)
    (P : Iris.UPred (WorldURFor M.world))
    (Q : BitVec 64 → Iris.UPred (WorldURFor M.world)) : Prop :=
  GenericReachesRawCore M (StateInterpFor M.world) prefixOk onExit pc P Q

/-- Reactive / partial reachability: either reaches `Q pc'` safely or runs forever preserving
    `prefixOk` (and `onExit` on any terminating branch). -/
def ReachesOrRunsForeverRaw (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (pc : BitVec 64)
    (P : Iris.UPred (WorldURFor M.world))
    (Q : BitVec 64 → Iris.UPred (WorldURFor M.world)) : Prop :=
  GenericReachesOrRunsForeverRawCore M (StateInterpFor M.world) prefixOk onExit pc P Q

/-- Non-terminating / reactive all-horizons safety from `(pc, P)`. -/
def SafeForeverRaw (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (pc : BitVec 64)
    (P : Iris.UPred (WorldURFor M.world)) : Prop :=
  GenericSafeForeverRawCore M (StateInterpFor M.world) prefixOk onExit pc P

/-! ## 3. Structural, Composition, & Coinduction Rules -/

theorem ReachesRawFor.refl {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURFor M.world)} {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (h : P ⊢ Q pc) :
    ReachesRawFor M prefixOk onExit pc P Q :=
  GenericReachesRawCore.refl h

theorem ReachesRawFor.conseq {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P P' : Iris.UPred (WorldURFor M.world)} {Q Q' : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (hpre : P' ⊢ P) (hpost : ∀ pc', Q pc' ⊢ Q' pc')
    (h : ReachesRawFor M prefixOk onExit pc P Q) :
    ReachesRawFor M prefixOk onExit pc P' Q' :=
  GenericReachesRawCore.conseq hpre hpost h

theorem ReachesRawFor.frame {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURFor M.world)} {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (R : Iris.UPred (WorldURFor M.world))
    (h : ReachesRawFor M prefixOk onExit pc P Q) :
    ReachesRawFor M prefixOk onExit pc iprop(P ∗ R) (fun pc' => iprop(Q pc' ∗ R)) :=
  GenericReachesRawCore.frame R h

theorem ReachesRawFor.bind {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURFor M.world)}
    {Q R : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (h1 : ReachesRawFor M prefixOk onExit pc P Q)
    (h2 : ∀ pc', ReachesRawFor M prefixOk onExit pc' (Q pc') R) :
    ReachesRawFor M prefixOk onExit pc P R :=
  GenericReachesRawCore.bind h1 h2

theorem ReachesRawFor.bupd_pre {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURFor M.world)} {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (h : ReachesRawFor M prefixOk onExit pc P Q) :
    ReachesRawFor M prefixOk onExit pc iprop(|==> P) Q :=
  GenericReachesRawCore.bupd_pre h

theorem ReachesRawFor.exists_pre {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64} {α : Type}
    {P : α → Iris.UPred (WorldURFor M.world)} {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (h : ∀ a, ReachesRawFor M prefixOk onExit pc (P a) Q) :
    ReachesRawFor M prefixOk onExit pc iprop(∃ a, P a) Q :=
  GenericReachesRawCore.exists_pre h

theorem ReachesRawFor.pure_pre {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64} {φ : Prop}
    {P : Iris.UPred (WorldURFor M.world)} {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (h : φ → ReachesRawFor M prefixOk onExit pc P Q) :
    ReachesRawFor M prefixOk onExit pc iprop(⌜φ⌝ ∗ P) Q :=
  GenericReachesRawCore.pure_pre h

/-- Unconditional lifting: any terminating `ReachesRawFor` lifts directly into
    `ReachesOrRunsForeverRaw` with zero side conditions. -/
theorem ReachesRawFor.to_reachesOrRunsForever {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURFor M.world)} {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (h : ReachesRawFor M prefixOk onExit pc P Q) :
    ReachesOrRunsForeverRaw M prefixOk onExit pc P Q :=
  GenericReachesRawCore.to_reachesOrRunsForever h

theorem ReachesOrRunsForeverRaw.refl {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURFor M.world)} {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (h : P ⊢ Q pc) :
    ReachesOrRunsForeverRaw M prefixOk onExit pc P Q :=
  GenericReachesOrRunsForeverRawCore.refl h

theorem ReachesOrRunsForeverRaw.conseq {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P P' : Iris.UPred (WorldURFor M.world)} {Q Q' : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (hpre : P' ⊢ P) (hpost : ∀ pc', Q pc' ⊢ Q' pc')
    (h : ReachesOrRunsForeverRaw M prefixOk onExit pc P Q) :
    ReachesOrRunsForeverRaw M prefixOk onExit pc P' Q' :=
  GenericReachesOrRunsForeverRawCore.conseq hpre hpost h

theorem ReachesOrRunsForeverRaw.frame {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURFor M.world)} {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (R : Iris.UPred (WorldURFor M.world))
    (h : ReachesOrRunsForeverRaw M prefixOk onExit pc P Q) :
    ReachesOrRunsForeverRaw M prefixOk onExit pc iprop(P ∗ R) (fun pc' => iprop(Q pc' ∗ R)) :=
  GenericReachesOrRunsForeverRawCore.frame R h

theorem ReachesOrRunsForeverRaw.bind {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURFor M.world)}
    {Q R : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (h1 : ReachesOrRunsForeverRaw M prefixOk onExit pc P Q)
    (h2 : ∀ pc', ReachesOrRunsForeverRaw M prefixOk onExit pc' (Q pc') R) :
    ReachesOrRunsForeverRaw M prefixOk onExit pc P R :=
  GenericReachesOrRunsForeverRawCore.bind h1 h2

/-- Compose a terminating `ReachesRawFor` prefix before a reactive `ReachesOrRunsForeverRaw` tail. -/
theorem ReachesOrRunsForeverRaw.bind_reaches {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURFor M.world)}
    {Q R : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (h1 : ReachesRawFor M prefixOk onExit pc P Q)
    (h2 : ∀ pc', ReachesOrRunsForeverRaw M prefixOk onExit pc' (Q pc') R) :
    ReachesOrRunsForeverRaw M prefixOk onExit pc P R :=
  GenericReachesOrRunsForeverRawCore.bind_reaches h1 h2

/-- Prepend a terminating `ReachesRawFor` segment onto a `SafeForeverRaw` continuation. -/
theorem SafeForeverRaw.prepend_reaches {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred (WorldURFor M.world)} {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (h1 : ReachesRawFor M prefixOk onExit pc P Q)
    (h2 : ∀ pc', SafeForeverRaw M prefixOk onExit pc' (Q pc')) :
    SafeForeverRaw M prefixOk onExit pc P :=
  GenericSafeForeverRawCore.prepend_reaches h1 h2

/-- Coinductive loop rule: if every iteration of an indexed invariant `Inv a pc` takes at least
    one productive step (`k → k + 1`) and re-establishes `Inv a' pc'`, then `SafeForeverRaw`
    holds for all horizons `k : Nat`. -/
theorem SafeForeverRaw.coind_loop {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {α : Type}
    (Inv : α → BitVec 64 → Iris.UPred (WorldURFor M.world))
    (hstep : ∀ k a pc,
      iprop((∀ a' pc', Inv a' pc' -∗ ExecAtInfRawFor M prefixOk onExit k pc') ∗ Inv a pc) ⊢
        ExecAtInfRawFor M prefixOk onExit (k + 1) pc) :
    ∀ a pc, SafeForeverRaw M prefixOk onExit pc (Inv a pc) :=
  GenericSafeForeverRawCore.coind_loop Inv hstep

/-! ## 4. Generic Operational Step Rules (OS Events & Architectural AArch64 CPU Steps) -/

/-- Generic 1-step transition rule for `ExecAtRawFor` supporting arbitrary relational OS, MMIO,
    hypercall, or interrupt transitions `M.sem.step s ev s'`. -/
theorem ExecAtRawFor.step_raw_event {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {onStop : List M.Event → M.world.State → Prop}
    {pc : BitVec 64} {P : Iris.UPred (WorldURFor M.world)}
    {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (hstep : ∀ (tr : List M.Event) (s : M.world.State),
      M.sem.isRunning s → (M.world.cpuOf s).pc = pc → prefixOk tr →
      iprop(StateInterpFor M.world s ∗ P) ⊢
        |==> (⌜(∃ ev s', M.sem.step s ev s') ∧
              ∀ ev s', M.sem.step s ev s' →
                prefixOk (tr ++ ev.toList) ∧
                ((∃ out, M.sem.isTerminated s' out ∧ onExit out) ∨
                 (M.sem.isRunning s' ∧
                  ∃ nextPc, (M.world.cpuOf s').pc = nextPc))⌝ ∗
             (∀ ev s', ⌜M.sem.step s ev s' ∧ M.sem.isRunning s'⌝ -∗
                |==> iprop(StateInterpFor M.world s' ∗ Q (M.world.cpuOf s').pc)))) :
    iprop(P ∗ (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtRawFor M prefixOk onExit onStop nextPc)) ⊢
      ExecAtRawFor M prefixOk onExit onStop pc :=
  GenericExecAtRawCore.step_raw_event hstep

/-- Step-productive 1-step transition rule for `ExecAtInfRawFor` (`k → k + 1`): every step
    decrements the horizon `k + 1 → k`, powering `SafeForeverRaw.coind_loop`. -/
theorem ExecAtInfRawFor.step_raw_event_succ {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat}
    {pc : BitVec 64} {P : Iris.UPred (WorldURFor M.world)}
    {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (hstep : ∀ (tr : List M.Event) (s : M.world.State),
      M.sem.isRunning s → (M.world.cpuOf s).pc = pc → prefixOk tr →
      iprop(StateInterpFor M.world s ∗ P) ⊢
        |==> (⌜(∃ ev s', M.sem.step s ev s') ∧
              ∀ ev s', M.sem.step s ev s' →
                prefixOk (tr ++ ev.toList) ∧
                ((∃ out, M.sem.isTerminated s' out ∧ onExit out) ∨
                 (M.sem.isRunning s' ∧
                  ∃ nextPc, (M.world.cpuOf s').pc = nextPc))⌝ ∗
             (∀ ev s', ⌜M.sem.step s ev s' ∧ M.sem.isRunning s'⌝ -∗
                |==> iprop(StateInterpFor M.world s' ∗ Q (M.world.cpuOf s').pc)))) :
    iprop(P ∗ (∀ nextPc : BitVec 64, Q nextPc -∗ ExecAtInfRawFor M prefixOk onExit k nextPc)) ⊢
      ExecAtInfRawFor M prefixOk onExit (k + 1) pc :=
  GenericExecAtInfRawCore.step_raw_event_succ hstep

/-! ### Universal Architectural AArch64 CPU Step Rules (OS-Independent) -/

theorem cpuRelProp_codeAt_fetch {V : Type} [VmMeta V] {c : CpuView V} {pc : BitVec 64} {word : BitVec 32}
    (hrel : CpuRelProp c (cpuFragCodeAt pc (leBytes32 word))) :
    c.mem.canExec pc 4 = true ∧ c.mem.read32 pc = word := by
  have hbyte : ∀ (i : Nat) (hi : i < 4),
      c.mem.perm (pc + BitVec.ofNat 64 i) = some .rx ∧
      c.mem.read8 (pc + BitVec.ofNat 64 i) = (leBytes32 word)[i]'hi := by
    intro i hi
    have hsub : ((pc + BitVec.ofNat 64 i) - pc).toNat = i := by
      rw [BitVec.add_comm pc, BitVec.add_sub_cancel]
      have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
      simpa [BitVec.toNat_ofNat] using this
    have hcode_at :
        (cpuFragCodeAt pc (leBytes32 word)).codeMem (pc + BitVec.ofNat 64 i) =
          some (Iris.toAgree ⟨(leBytes32 word)[i]'(by simp [leBytes32]; omega)⟩) := by
      simp only [cpuFragCodeAt, leBytes32, List.length_cons, List.length_nil]
      have hlen : 4 ≤ 2 ^ 64 := by decide
      simp only [hlen, ↓reduceIte, hsub, hi, ↓reduceDIte]
    obtain ⟨b, hag, hperm, _, hread⟩ := hrel.2.2.2.1 _ _ hcode_at
    have hbeq : b = (leBytes32 word)[i]'(by simp [leBytes32]; omega) := by
      have hinj := Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
      cases hinj; rfl
    exact ⟨hperm, hread.trans hbeq⟩
  obtain ⟨hp0, hr0⟩ := hbyte 0 (by omega)
  obtain ⟨hp1, hr1⟩ := hbyte 1 (by omega)
  obtain ⟨hp2, hr2⟩ := hbyte 2 (by omega)
  obtain ⟨hp3, hr3⟩ := hbyte 3 (by omega)
  have ha0 : pc + BitVec.ofNat 64 0 = pc := BitVec.add_zero pc
  have ha1 : pc + BitVec.ofNat 64 1 = pc + 1#64 := rfl
  have ha2 : pc + BitVec.ofNat 64 2 = (pc + 1#64) + 1#64 := by
    rw [add_one_add_ofNat64 pc 1]
  have ha3 : pc + BitVec.ofNat 64 3 = ((pc + 1#64) + 1#64) + 1#64 := by
    calc
      pc + BitVec.ofNat 64 3 = (pc + 1#64) + BitVec.ofNat 64 2 := (add_one_add_ofNat64 pc 2).symm
      _ = ((pc + 1#64) + 1#64) + 1#64 := (add_one_add_ofNat64 (pc + 1#64) 1).symm
  have hcan : c.mem.canExec pc 4 = true := by
    simp only [Mem.canExec, Mem.allPerm]
    rw [ha0] at hp0; rw [ha1] at hp1; rw [ha2] at hp2; rw [ha3] at hp3
    simp [hp0, hp1, hp2, hp3, Perm.rx]
  have hread32 : c.mem.read32 pc = word := by
    simp only [Mem.read32]
    have hpc0 : pc + 0#64 = pc + BitVec.ofNat 64 0 := rfl
    have hpc1 : pc + 1#64 = pc + BitVec.ofNat 64 1 := rfl
    have hpc2 : pc + 2#64 = pc + BitVec.ofNat 64 2 := rfl
    have hpc3 : pc + 3#64 = pc + BitVec.ofNat 64 3 := rfl
    rw [hpc0, hr0, hpc1, hr1, hpc2, hr2, hpc3, hr3]
    exact concat_leBytes32 word
  exact ⟨hcan, hread32⟩

private theorem cpuRelProp_update_regs {V : Type} [VmMeta V] {c : CpuView V} {nextPc : BitVec 64} {rb rb' : MachineRegs}
    {bc : CpuFrag}
    (hrel : CpuRelProp c (cpuFragRegs rb • bc)) :
    CpuRelProp { c with pc := nextPc, regs := rb' } (cpuFragRegs rb' • bc) := by
  rcases hrel with ⟨hr, htp, hd, hc, hex⟩
  obtain ⟨hbc_none, _⟩ := exclOptRel_op_some_frame_none
    (show ExclOptRel (fun r => c.regs = r) ((cpuFragRegs rb).regs • bc.regs) from hr)
  refine ⟨?_, htp, hd, hc, hex⟩
  change ExclOptRel (fun r => rb' = r) (some (Iris.Excl.excl (DiscreteVal.mk rb')) • bc.regs)
  rw [hbc_none]
  exact rfl

/-- Shared pure-instruction transition hypothesis for `ExecAtRawFor` and `ExecAtInfRawFor`. -/
private theorem step_pure_hyp {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb')) :
    ∀ (tr : List M.Event) (s : M.world.State),
      M.sem.isRunning s → (M.world.cpuOf s).pc = pc → prefixOk tr →
      iprop(StateInterpFor M.world s ∗
        (ownCpuFragFor M.world (cpuFragCodeAt pc (leBytes32 word)) ∗
         ownCpuFragFor M.world (cpuFragRegs rb))) ⊢
        |==> (⌜(∃ ev s', M.sem.step s ev s') ∧
              ∀ ev s', M.sem.step s ev s' →
                prefixOk (tr ++ ev.toList) ∧
                ((∃ out, M.sem.isTerminated s' out ∧ onExit out) ∨
                 (M.sem.isRunning s' ∧
                  ∃ npc, (M.world.cpuOf s').pc = npc))⌝ ∗
             (∀ ev s', ⌜M.sem.step s ev s' ∧ M.sem.isRunning s'⌝ -∗
                |==> iprop(StateInterpFor M.world s' ∗
                  (⌜(M.world.cpuOf s').pc = nextPc⌝ ∗ ownCpuFragFor M.world (cpuFragRegs rb'))))) := by
  intro tr s hrun hpc hpref
  rw [← ownCpuFragFor_op]
  refine (assert_pure_l_for (stateInterpFor_ownFragFor_rel M.world s _)).trans ?_
  refine pure_sep_elim_l_for fun ⟨hinv, hcpu, _⟩ => ?_
  have hcode_rel : CpuRelProp (M.world.cpuOf s) (cpuFragCodeAt pc (leBytes32 word)) :=
    cpuRelProp_mono_left hcpu
  have hregs_rel : CpuRelProp (M.world.cpuOf s) (cpuFragRegs rb) :=
    cpuRelProp_mono_left (by rwa [Iris.ORA.comm] at hcpu)
  obtain ⟨hcan, hread⟩ := cpuRelProp_codeAt_fetch hcode_rel
  have hrb : (M.world.cpuOf s).regs = rb := hregs_rel.1
  have hpc_align : (M.world.cpuOf s).pc.toNat % 4 = 0 := by rw [hpc]; exact halign
  have hcan' : (M.world.cpuOf s).mem.canExec (M.world.cpuOf s).pc 4 = true := by rw [hpc]; exact hcan
  have hread' : (M.world.cpuOf s).mem.read32 (M.world.cpuOf s).pc = word := by rw [hpc]; exact hread
  have heval' : evalPureInstr? (M.world.cpuOf s).pc inst (M.world.cpuOf s).regs = some (nextPc, rb') := by
    rw [hpc, hrb]; exact heval
  obtain ⟨⟨s1, hs1⟩, hall⟩ := M.sem.step_pure s word inst nextPc rb' hinv hrun hpc_align hcan' hread' hdec heval'
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  refine pure_sep_intro_l_for ⟨⟨none, s1, hs1⟩, fun ev s' hs' => ?_⟩ ?_
  · obtain ⟨rfl, hrun', _, hcpu', _⟩ := hall ev s' hs'
    refine ⟨by simpa using hpref, Or.inr ⟨hrun', nextPc, by rw [hcpu']⟩⟩
  · refine Iris.BI.forall_intro fun ev => Iris.BI.forall_intro fun s' => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_symm.trans (pure_sep_elim_l_for fun ⟨hs', _⟩ => ?_)
    obtain ⟨_, _, hinv', hcpu', hos'⟩ := hall ev s' hs'
    have hdrop :
        iprop(StateInterpFor M.world s ∗ ownCpuFragFor M.world (cpuFragCodeAt pc (leBytes32 word) • cpuFragRegs rb)) ⊢
        iprop(StateInterpFor M.world s ∗ ownCpuFragFor M.world (cpuFragRegs rb)) := by
      rw [ownCpuFragFor_op]
      exact Iris.BI.sep_mono .rfl sep_elim_r_gen
    refine hdrop.trans ?_
    have hupd := stateInterpFor_cpu_update M.world s s' (cpuFragRegs rb) (cpuFragRegs rb')
      (fun _ => hinv') hos' (fun bc hbc => by rw [hcpu']; exact cpuRelProp_update_regs hbc)
    refine hupd.trans (Iris.BIUpdate.mono ?_)
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_for (by rw [hcpu']) .rfl)

/-- Universal OS-independent pure AArch64 instruction step for `ExecAtRawFor` (frames all
    untouched `CpuFrag` and `OsUR` resources automatically). -/
theorem ExecAtRawFor.step_pure {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {onStop : List M.Event → M.world.State → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb')) :
    iprop(ownCpuFragFor M.world (cpuFragCodeAt pc (leBytes32 word)) ∗
      ownCpuFragFor M.world (cpuFragRegs rb) ∗
      (ownCpuFragFor M.world (cpuFragRegs rb') -∗ ExecAtRawFor M prefixOk onExit onStop nextPc)) ⊢
      ExecAtRawFor M prefixOk onExit onStop pc := by
  have h := ExecAtRawFor.step_raw_event (M := M) (prefixOk := prefixOk) (onExit := onExit)
    (onStop := onStop)
    (P := iprop(ownCpuFragFor M.world (cpuFragCodeAt pc (leBytes32 word)) ∗ ownCpuFragFor M.world (cpuFragRegs rb)))
    (Q := fun npc => iprop(⌜npc = nextPc⌝ ∗ ownCpuFragFor M.world (cpuFragRegs rb')))
    (step_pure_hyp halign hdec heval)
  refine (Iris.BI.sep_assoc.mpr.trans ?_).trans h
  refine Iris.BI.sep_mono .rfl (Iris.BI.forall_intro fun npc => Iris.BI.wand_intro ?_)
  refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_for fun heq => ?_))
  subst heq
  exact Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)

/-- Universal OS-independent step-productive (`k → k + 1`) pure AArch64 instruction step for
    `ExecAtInfRawFor`. -/
theorem ExecAtInfRawFor.step_pure_succ {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb')) :
    iprop(ownCpuFragFor M.world (cpuFragCodeAt pc (leBytes32 word)) ∗
      ownCpuFragFor M.world (cpuFragRegs rb) ∗
      (ownCpuFragFor M.world (cpuFragRegs rb') -∗ ExecAtInfRawFor M prefixOk onExit k nextPc)) ⊢
      ExecAtInfRawFor M prefixOk onExit (k + 1) pc := by
  have h := ExecAtInfRawFor.step_raw_event_succ (M := M) (prefixOk := prefixOk) (onExit := onExit)
    (k := k)
    (P := iprop(ownCpuFragFor M.world (cpuFragCodeAt pc (leBytes32 word)) ∗ ownCpuFragFor M.world (cpuFragRegs rb)))
    (Q := fun npc => iprop(⌜npc = nextPc⌝ ∗ ownCpuFragFor M.world (cpuFragRegs rb')))
    (step_pure_hyp halign hdec heval)
  refine (Iris.BI.sep_assoc.mpr.trans ?_).trans h
  refine Iris.BI.sep_mono .rfl (Iris.BI.forall_intro fun npc => Iris.BI.wand_intro ?_)
  refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_for fun heq => ?_))
  subst heq
  exact Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)

/-- Universal OS-independent `ReachesRawFor` pure AArch64 instruction step. -/
theorem ReachesRawFor.step_pure {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {P : Iris.UPred (WorldURFor M.world)} {Q : BitVec 64 → Iris.UPred (WorldURFor M.world)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcont : ReachesRawFor M prefixOk onExit nextPc
      iprop(ownCpuFragFor M.world (cpuFragCodeAt pc (leBytes32 word)) ∗
            ownCpuFragFor M.world (cpuFragRegs rb') ∗ P) Q) :
    ReachesRawFor M prefixOk onExit pc
      iprop(ownCpuFragFor M.world (cpuFragCodeAt pc (leBytes32 word)) ∗
            ownCpuFragFor M.world (cpuFragRegs rb) ∗ P) Q := by
  intro onStop
  let C := ownCpuFragFor M.world (cpuFragCodeAt pc (leBytes32 word))
  have hdup : C ⊢ iprop(C ∗ C) := by
    haveI : Iris.ORA.CoreId (machineFragWorldFor M.world (MachineFragFor.ofCpuOs (cpuFragCodeAt pc (leBytes32 word)) Iris.UORA.unit)) :=
      coreId_cpuFragCodeAtFor M.world pc (leBytes32 word)
    dsimp only [C, ownCpuFragFor, ownFragFor]
    exact (Iris.BI.and_intro (Iris.BI.persistent (P := UPred.ownM _)) .rfl).trans
      (Iris.BI.persistently_and_imp_sep.trans (Iris.BI.sep_mono_left Iris.BI.persistently_elim))
  have h1 :
      iprop((C ∗ ownCpuFragFor M.world (cpuFragRegs rb) ∗ P) ∗
        (∀ pc', Q pc' -∗ ExecAtRawFor M prefixOk onExit onStop pc')) ⊢
      iprop(C ∗ ownCpuFragFor M.world (cpuFragRegs rb) ∗
        (ownCpuFragFor M.world (cpuFragRegs rb') -∗ ExecAtRawFor M prefixOk onExit onStop nextPc)) := by
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono hdup .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine Iris.BI.sep_mono .rfl ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_symm .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine Iris.BI.sep_mono .rfl ?_
    refine Iris.BI.wand_intro ?_
    have hpack :
        iprop(((C ∗ P) ∗ (∀ pc', Q pc' -∗ ExecAtRawFor M prefixOk onExit onStop pc')) ∗
          ownCpuFragFor M.world (cpuFragRegs rb')) ⊢
        iprop((C ∗ ownCpuFragFor M.world (cpuFragRegs rb') ∗ P) ∗
          (∀ pc', Q pc' -∗ ExecAtRawFor M prefixOk onExit onStop pc')) := by
      refine Iris.BI.sep_symm.trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine Iris.BI.sep_mono ?_ .rfl
      refine Iris.BI.sep_symm.trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
    exact hpack.trans (hcont onStop)
  exact h1.trans (ExecAtRawFor.step_pure halign hdec heval)

/-! ## 5. Adequacy Theorems (`ReachesRawFor.adequate` & `SafeForeverRaw.adequate`) -/

private theorem init_world_holds {W : WorldModel} {s0 : W.State}
    {f0 : MachineFragFor (DiscreteUCMRA.Wrap W.OsUR)}
    (hinv : W.stateInv s0) (hcpu : CpuRelProp (W.cpuOf s0) f0.cpu) (hos : W.osRel s0 f0.os.val) :
    ∃ (w0 : WorldURFor W) (hv : ✓{0} w0),
      iprop(StateInterpFor W s0 ∗ ownFragFor W f0) 0 ⟨w0, hv⟩ := by
  let m0 : MachineURFor W := Iris.ORA.op (●V (DiscreteVal.mk s0) : MachineURFor W) (◯V f0)
  let w0 : WorldURFor W := (m0, Iris.UORA.unit)
  have hm0 : ✓{0} m0 :=
    (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelFor W) (n := 0)).mpr ⟨hinv, hcpu, hos⟩
  have hv : ✓{0} w0 := ⟨hm0, Iris.UORA.unit_valid.validN⟩
  refine ⟨w0, hv, ?_⟩
  have hcomb : iprop(StateInterpFor W s0 ∗ ownFragFor W f0) = UPred.ownM w0 := by
    unfold StateInterpFor ownFragFor machineFragWorldFor
    rw [(UPred.ownM_op _ _).to_eq.symm]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hcomb]
  exact Iris.ORA.ordN_refl _

/-- End-to-end adequacy of `ReachesRawFor` to `SafeRunUntil M prefixOk onExit (fun _ _ => False)`. -/
theorem ReachesRawFor.adequate {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {tr0 : List M.Event} {s0 : M.world.State} {pc0 : BitVec 64}
    {f0 : MachineFragFor (DiscreteUCMRA.Wrap M.world.OsUR)}
    {P : Iris.UPred (WorldURFor M.world)}
    (hrun : M.sem.isRunning s0) (hpc : (M.world.cpuOf s0).pc = pc0) (hpref : prefixOk tr0)
    (hinv : M.world.stateInv s0) (hcpu : CpuRelProp (M.world.cpuOf s0) f0.cpu)
    (hos : M.world.osRel s0 f0.os.val)
    (hpre : ownFragFor M.world f0 ⊢ P)
    (hreach : ReachesRawFor M prefixOk onExit pc0 P (fun _ => iprop(⌜False⌝))) :
    SafeRunUntil M prefixOk onExit (fun _ _ => False) tr0 s0 :=
  GenericReachesRawCore.adequate hrun hpc hpref (init_world_holds hinv hcpu hos) hpre hreach

/-- End-to-end adequacy of `SafeForeverRaw` to `SafeForeverState`. -/
theorem SafeForeverRaw.adequate {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {tr0 : List M.Event} {s0 : M.world.State} {pc0 : BitVec 64}
    {f0 : MachineFragFor (DiscreteUCMRA.Wrap M.world.OsUR)}
    {P : Iris.UPred (WorldURFor M.world)}
    (hrun : M.sem.isRunning s0) (hpc : (M.world.cpuOf s0).pc = pc0) (hpref : prefixOk tr0)
    (hinv : M.world.stateInv s0) (hcpu : CpuRelProp (M.world.cpuOf s0) f0.cpu)
    (hos : M.world.osRel s0 f0.os.val)
    (hpre : ownFragFor M.world f0 ⊢ P)
    (hsafe : SafeForeverRaw M prefixOk onExit pc0 P) :
    SafeForeverState M prefixOk onExit tr0 s0 :=
  GenericSafeForeverRawCore.adequate hrun hpc hpref (init_world_holds hinv hcpu hos) hpre hsafe

/-- Reachability adequacy of `SafeForeverRaw`: every state reachable from `(tr0, s0)` preserves
    `prefixOk` and never gets stuck or faults. -/
theorem SafeForeverRaw.adequate_reachable {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {tr0 tr' : List M.Event} {s0 s' : M.world.State} {pc0 : BitVec 64}
    {f0 : MachineFragFor (DiscreteUCMRA.Wrap M.world.OsUR)}
    {P : Iris.UPred (WorldURFor M.world)}
    (hrun : M.sem.isRunning s0) (hpc : (M.world.cpuOf s0).pc = pc0) (hpref : prefixOk tr0)
    (hinv : M.world.stateInv s0) (hcpu : CpuRelProp (M.world.cpuOf s0) f0.cpu)
    (hos : M.world.osRel s0 f0.os.val)
    (hpre : ownFragFor M.world f0 ⊢ P)
    (hsafe : SafeForeverRaw M prefixOk onExit pc0 P)
    (hreach : Reachable M tr0 s0 tr' s') :
    prefixOk tr' ∧
      ((∃ out, M.sem.isTerminated s' out ∧ onExit out) ∨
       (M.sem.isRunning s' ∧ ∃ ev s'', M.sem.step s' ev s'')) :=
  GenericSafeForeverRawCore.adequate_reachable hrun hpc hpref (init_world_holds hinv hcpu hos) hpre hsafe hreach

/-! ## 6. Linux Instantiation (`linuxMachine`) & Bridges to `ProcessRunsTo` / `ProcessPartialRunsTo` -/

private theorem linux_fetch_mem {s : State} {word : BitVec 32} {inst : Instr}
    (halign : s.pc.toNat % 4 = 0)
    (hcan : s.mem.canExec s.pc 4 = true)
    (hread : s.mem.read32 s.pc = word)
    (hdec : Arm64.decode word = some inst) :
    Program.pureMem.fetchMem s.mem s.pc = some inst := by
  show CpuProgram.fetchMem Program.pureMem s.mem s.pc = some inst
  simp [CpuProgram.fetchMem, halign, hcan, hread, hdec]

private theorem linux_eval_os_frame {s s' : State}
    (hmem : s'.mem = s.mem)
    (hbrks : s'.brkStart = s.brkStart) (hbrk : s'.brk = s.brk)
    (hphys : s'.physMemAvail = s.physMemAvail) (hfs : s'.fs = s.fs)
    (htr : s'.trace = s.trace) (hsa : s'.sigActions = s.sigActions)
    (hsas : s'.sigAltStack = s.sigAltStack) (hsm : s'.sigMask = s.sigMask)
    (hsp : s'.sigPending = s.sigPending) :
    ∀ os : LinuxUR, LinuxRelProp s os → LinuxRelProp s' os := by
  intro os hos
  rcases hos with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hbrks' : s'.os.brkStart = s.os.brkStart := hbrks
  have hbrk' : s'.os.brk = s.os.brk := hbrk
  have hphys' : s'.os.physMemAvail = s.os.physMemAvail := hphys
  have hfs' : s'.os.fs = s.os.fs := hfs
  have htr' : s'.os.trace = s.os.trace := htr
  have hsa' : s'.os.sigActions = s.os.sigActions := hsa
  have hsas' : s'.os.sigAltStack = s.os.sigAltStack := hsas
  have hsm' : s'.os.sigMask = s.os.sigMask := hsm
  have hsp' : s'.os.sigPending = s.os.sigPending := hsp
  refine ⟨by rw [hmem]; exact h1, by rw [hbrks', hbrk']; exact h2, by rw [hphys']; exact h3,
          by rw [hfs']; exact h4, by rw [hfs']; exact h5, ?_, ?_, ?_, by rw [hfs']; exact h9,
          by rw [hmem]; exact h10, by rw [hsa']; exact h11, by rw [hsas']; exact h12,
          by rw [hsm']; exact h13, by rw [hsp']; exact h14, h15⟩
  · show ExclOptRel (StdinViewRel s'.os os.stdout) os.stdin
    change ExclOptRel (StdinViewRel s.os os.stdout) os.stdin at h6
    cases h : os.stdin with
    | none => trivial
    | some e => rw [h] at h6; cases e with
      | invalid => exact False.elim h6
      | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdinViewRel, hfs'] using h6
  · show ExclOptRel (StdoutViewRel s'.os os.stderr) os.stdout
    change ExclOptRel (StdoutViewRel s.os os.stderr) os.stdout at h7
    cases h : os.stdout with
    | none => trivial
    | some e => rw [h] at h7; cases e with
      | invalid => exact False.elim h7
      | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdoutViewRel, hfs', htr'] using h7
  · show ExclOptRel (StderrViewRel s'.os) os.stderr
    change ExclOptRel (StderrViewRel s.os) os.stderr at h8
    cases h : os.stderr with
    | none => trivial
    | some e => rw [h] at h8; cases e with
      | invalid => exact False.elim h8
      | excl v => rcases v with ⟨v⟩; cases v with
        | inChannel => trivial
        | batch _ => simpa [ExclOptRel, StderrViewRel, hfs', htr'] using h8

/-- `MachineSemantics` instance for Linux user-space `Step Program.pureMem` over `linuxWorld`. -/
instance linuxMachineSem : MachineSemantics linuxWorld Empty ProcessOutcome where
  step s ev s' := ev = none ∧ Step Program.pureMem s s'
  isRunning s := s.status = .Running
  isTerminated s out := ProcessTerminatedOutcome s out
  step_running _ _ _ h := by
    cases h.2 with
    | exec hrun _ _ | exec_svc hrun _ _ | halt_unmapped hrun _ =>
      exact hrun
  running_not_terminated s out hrun hterm := by
    rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (dsimp only [arm64Machine] at hst; rw [hrun] at hst; cases hst)
  step_pure (s : State) word inst nextPc rb' hinv hrun halign hcan hread hdec heval := by
    have h_not_svc : inst ≠ .system false 0#16 := by
      rintro rfl
      have hnone : evalPureInstr? (linuxWorld.cpuOf s).pc (.system false 0#16)
          (linuxWorld.cpuOf s).regs = none := rfl
      rw [hnone] at heval
      cases heval
    have hfetch := linux_fetch_mem halign hcan hread hdec
    have hstep0 : Step Program.pureMem s (execInstPure inst s) := .exec hrun hfetch h_not_svc
    refine ⟨⟨_, rfl, hstep0⟩, fun ev s' ⟨hev, hst⟩ => ?_⟩
    have hs'_eq : s' = execInstPure inst s := step_pureMem_non_svc_eq hfetch h_not_svc hst
    subst hev; subst hs'_eq
    have heval_st : execInstPure inst s =
        (((rb'.applyToState s).setDit (execInstPure inst s).dit).setSve (execInstPure inst s).sve).setPC nextPc :=
      evalPureInstr?_sound rfl heval
    have hst' : (execInstPure inst s).status = .Running := by
      rw [heval_st]; exact hrun
    have hpc' : (execInstPure inst s).pc = nextPc := by rw [heval_st]; rfl
    have hrb' : MachineRegs.ofState (execInstPure inst s) = rb' := by
      rw [heval_st]
      exact MachineRegs.ofState_applyToState rb' s
    have hmem' : (execInstPure inst s).mem = s.mem := by rw [heval_st]; rfl
    have htp' : (execInstPure inst s).tpidrEl0 = s.tpidrEl0 := by rw [heval_st]; rfl
    have hbrks' : (execInstPure inst s).brkStart = s.brkStart := by rw [heval_st]; rfl
    have hbrk' : (execInstPure inst s).brk = s.brk := by rw [heval_st]; rfl
    have hphys' : (execInstPure inst s).physMemAvail = s.physMemAvail := by rw [heval_st]; rfl
    have hfs' : (execInstPure inst s).fs = s.fs := by rw [heval_st]; rfl
    have htr' : (execInstPure inst s).trace = s.trace := by rw [heval_st]; rfl
    have hsa' : (execInstPure inst s).sigActions = s.sigActions := by rw [heval_st]; rfl
    have hsas' : (execInstPure inst s).sigAltStack = s.sigAltStack := by rw [heval_st]; rfl
    have hsm' : (execInstPure inst s).sigMask = s.sigMask := by rw [heval_st]; rfl
    have hsp' : (execInstPure inst s).sigPending = s.sigPending := by rw [heval_st]; rfl
    have hexcl' : (execInstPure inst s).exclFails = s.exclFails := by rw [heval_st]; rfl
    refine ⟨rfl, hst',
      ⟨step_pureMem_userVaMapped hstep0 hinv.1, step_pureMem_sigStateInv hstep0 hst' hinv.2⟩,
      CpuView.ext hpc' hrb' htp' hmem' hexcl',
      linux_eval_os_frame hmem' hbrks' hbrk' hphys' hfs' htr' hsa' hsas' hsm' hsp'⟩
  step_mrs_tpidr (s : State) word rt hinv hrun halign hcan hread hdec := by
    have hfetch := linux_fetch_mem halign hcan hread hdec
    have h_not_svc : Instr.sysReg true 0x5e82#15 rt ≠ .system false 0#16 := by intro h; cases h
    have hstep0 : Step Program.pureMem s (execInstPure (.sysReg true 0x5e82#15 rt) s) :=
      .exec hrun hfetch h_not_svc
    refine ⟨⟨_, rfl, hstep0⟩, fun ev s' ⟨hev, hst⟩ => ?_⟩
    have hs'_eq : s' = execInstPure (.sysReg true 0x5e82#15 rt) s :=
      step_pureMem_non_svc_eq hfetch h_not_svc hst
    subst hev; subst hs'_eq
    have heval_eq : execInstPure (.sysReg true 0x5e82#15 rt) s =
        (s.writeReg64 rt s.tpidrEl0).advancePC := rfl
    have hst' : (execInstPure (.sysReg true 0x5e82#15 rt) s).status = .Running := by
      rw [heval_eq]; cases rt <;> simpa [CpuState.advancePC, CpuState.writeReg64] using hrun
    refine ⟨rfl, hst',
      ⟨step_pureMem_userVaMapped hstep0 hinv.1, step_pureMem_sigStateInv hstep0 hst' hinv.2⟩,
      CpuView.ext
        (by rw [heval_eq]; cases rt <;> rfl)
        (by
          show MachineRegs.ofState (execInstPure (.sysReg true 0x5e82#15 rt) s) =
            (MachineRegs.ofState s).writeReg64 rt s.tpidrEl0
          rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64])
        (by rw [heval_eq]; cases rt <;> rfl)
        (by rw [heval_eq]; cases rt <;> rfl)
        (by rw [heval_eq]; cases rt <;> rfl),
      linux_eval_os_frame
        (by rw [heval_eq]; cases rt <;> rfl) (by rw [heval_eq]; cases rt <;> rfl)
        (by rw [heval_eq]; cases rt <;> rfl) (by rw [heval_eq]; cases rt <;> rfl)
        (by rw [heval_eq]; cases rt <;> rfl) (by rw [heval_eq]; cases rt <;> rfl)
        (by rw [heval_eq]; cases rt <;> rfl) (by rw [heval_eq]; cases rt <;> rfl)
        (by rw [heval_eq]; cases rt <;> rfl) (by rw [heval_eq]; cases rt <;> rfl)⟩
  step_msr_tpidr (s : State) word rt hinv hrun halign hcan hread hdec := by
    have hfetch := linux_fetch_mem halign hcan hread hdec
    have h_not_svc : Instr.sysReg false 0x5e82#15 rt ≠ .system false 0#16 := by intro h; cases h
    have hstep0 : Step Program.pureMem s (execInstPure (.sysReg false 0x5e82#15 rt) s) :=
      .exec hrun hfetch h_not_svc
    refine ⟨⟨_, rfl, hstep0⟩, fun ev s' ⟨hev, hst⟩ => ?_⟩
    have hs'_eq : s' = execInstPure (.sysReg false 0x5e82#15 rt) s :=
      step_pureMem_non_svc_eq hfetch h_not_svc hst
    subst hev; subst hs'_eq
    have heval_eq : execInstPure (.sysReg false 0x5e82#15 rt) s =
        ({ s with tpidrEl0 := s.readReg64 rt }).advancePC := rfl
    have hst' : (execInstPure (.sysReg false 0x5e82#15 rt) s).status = .Running := by
      rw [heval_eq]; exact hrun
    refine ⟨rfl, hst',
      ⟨step_pureMem_userVaMapped hstep0 hinv.1, step_pureMem_sigStateInv hstep0 hst' hinv.2⟩,
      CpuView.ext
        (by rw [heval_eq]; rfl)
        (by rw [heval_eq]; rfl)
        (by
          show (execInstPure (.sysReg false 0x5e82#15 rt) s).tpidrEl0 =
            (MachineRegs.ofState s).readReg64 rt
          rw [heval_eq]
          exact (MachineRegs.readReg64_ofState s rt).symm)
        (by rw [heval_eq]; rfl)
        (by rw [heval_eq]; rfl),
      linux_eval_os_frame
        (by rw [heval_eq]; rfl) (by rw [heval_eq]; rfl) (by rw [heval_eq]; rfl)
        (by rw [heval_eq]; rfl) (by rw [heval_eq]; rfl) (by rw [heval_eq]; rfl)
        (by rw [heval_eq]; rfl) (by rw [heval_eq]; rfl) (by rw [heval_eq]; rfl)
        (by rw [heval_eq]; rfl)⟩

/-- Bundled Linux user-space `MachineModel` (`linuxWorld` + `Step Program.pureMem`). -/
def linuxMachine : MachineModel where
  world := linuxWorld
  Event := Empty
  Outcome := ProcessOutcome
  sem := linuxMachineSem

private theorem stepsTrace_to_linux_reachable {s0 s' : State} {tr : List Effect}
    (h : StepsTrace Program.pureMem s0 s' tr) :
    Reachable linuxMachine [] s0 [] s' := by
  induction h with
  | refl _ => exact .refl [] _
  | step hs _ ih => exact .step (ev := none) ⟨rfl, hs⟩ ih

/-- Bridge from `linuxMachine` finite safety (`SafeRunUntil ... (fun _ _ => False)`) to
    trusted Linux total correctness `ProcessRunsTo Program.pureMem`. -/
theorem linuxMachine_safeRunUntil_to_processRunsTo {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeRunUntil linuxMachine (fun _ => True) onExit (fun _ _ => False) [] s0) :
    ProcessRunsTo Program.pureMem s0 onExit := by
  have hgen : ∀ tr s, SafeRunUntil linuxMachine (fun _ => True) onExit (fun _ _ => False) tr s →
      SafeRun onExit s := by
    intro tr s hsr
    induction hsr with
    | exited _ hterm hout =>
      rcases hterm with ⟨code, hst, rfl⟩ | ⟨sig, hst, rfl⟩
      · exact .exited hst hout
      · exact .signaled hst hout
    | stop _ _ hf => exact False.elim hf
    | step _ hrun hprog _ ih =>
      rcases hprog with ⟨ev, s', hev, hs'⟩
      subst hev
      exact .step hrun ⟨s', hs'⟩ (fun s'' hs'' => ih none s'' ⟨rfl, hs''⟩)
  exact (hgen [] s0 h).to_processRunsTo

/-- Bridge from `linuxMachine` reactive safety (`SafeForeverState`) to trusted Linux
    partial correctness `ProcessPartialRunsTo Program.pureMem`. -/
theorem linuxMachine_safeForever_to_processPartialRunsTo {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeForeverState linuxMachine (fun _ => True) onExit [] s0) :
    ProcessPartialRunsTo Program.pureMem s0 onExit := by
  intro s' tr hsteps
  refine ⟨trivial, ?_⟩
  obtain ⟨_, hcase⟩ := h.to_all_reachable (stepsTrace_to_linux_reachable hsteps)
  rcases hcase with ⟨out, hterm, hout⟩ | ⟨hrun, ⟨_, s'', _, hs''⟩⟩
  · exact Or.inl ⟨out, hterm, hout, trivial⟩
  · exact Or.inr (Or.inr ⟨hrun, s'', hs''⟩)

end AtomSep
