/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.MachineSemanticsCore
public import Iris.Algebra.UPred
public import Iris.Instances.UPred.Instance
import Iris.BI.DerivedLaws

/-!
# ISA-Neutral OS-Portable Execution Model & Reactive Safety (`ProofLib.Core.GenericModelCore`)

- **Layer / Role**: Internal engine model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Generalizes `AtomSep`'s execution judgments over any ISA- and OS-portable
  `MachineModelFor Regs Sem` (`WorldModelFor Regs` + relational `MachineSemanticsFor` via
  `HasMachineSemanticsFor Regs Sem`) and any unital camera `World` with state interpretation
  `StateInterp : M.world.State → Iris.UPred World`:
  1. Polymorphic `UPred World` BI helpers (`bupd_pure_elim_gen`, `pure_sep_intro_l_gen`,
     `pure_sep_elim_l_gen`, `assert_pure_l_gen`, `sep_elim_l_gen`, `sep_elim_r_gen`).
  2. Generic stopping (`GenericExecAtRawCore`, `GenericReachesRawCore`), partial/reactive
     (`GenericExecAtInfRawCore`, `GenericReachesOrRunsForeverRawCore`), and all-horizons
     (`GenericSafeForeverRawCore`) judgments with unconditional lifting, composition, and coinductive
     loop safety (`GenericSafeForeverRawCore.coind_loop`).
  3. Generic 1-step transition rules (`GenericExecAtRawCore.step_raw_event`,
     `GenericExecAtInfRawCore.step_raw_event_succ`) supporting arbitrary relational OS, MMIO,
     hypercall, or interrupt transitions.
  4. Adequacy theorems (`GenericReachesRawCore.adequate`, `GenericSafeForeverRawCore.adequate`,
     `GenericSafeForeverRawCore.adequate_reachable`) to `SafeRunUntil`, `SafeForeverState`, and
     `Reachable`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore

/-! ## 1. Polymorphic `UPred World` BI Helpers -/

theorem bupd_pure_elim_gen {World : Type} [Iris.UCMRA World] {φ : Prop} :
    (|==> (⌜φ⌝ : Iris.UPred World)) ⊢ ⌜φ⌝ := by
  intro n x h
  have hv : ✓{0} (x.val • (Iris.UORA.unit : World)) := by
    rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
    exact Iris.ORA.validN_of_le (Nat.zero_le n) x.property
  rcases h 0 Iris.UORA.unit (Nat.zero_le n) hv with ⟨_, _, hφ⟩
  exact hφ

theorem pure_sep_intro_l_gen {World : Type} [Iris.UCMRA World] {φ : Prop}
    {P Q : Iris.UPred World} (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Iris.BI.sep_intro_emp_valid_left (Iris.BI.pure_intro hφ) h

theorem pure_sep_elim_l_gen {World : Type} [Iris.UCMRA World] {φ : Prop}
    {Q R : Iris.UPred World} (h : φ → (Q ⊢ R)) : iprop(⌜φ⌝ ∗ Q) ⊢ R :=
  (Iris.BI.sep_mono_left Iris.BI.persistently_pure.2).trans <|
    Iris.BI.persistently_and_iff_sep.2.trans <|
      (Iris.BI.and_mono_left Iris.BI.persistently_elim).trans (Iris.BI.pure_elim_left h)

theorem assert_pure_l_gen {World : Type} [Iris.UCMRA World] {φ : Prop}
    {P : Iris.UPred World} (h : P ⊢ ⌜φ⌝) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  (Iris.BI.and_intro (h.trans Iris.BI.persistently_pure.2) .rfl).trans <|
    Iris.BI.persistently_and_imp_sep.trans (Iris.BI.sep_mono_left Iris.BI.persistently_elim)

theorem sep_elim_l_gen {World : Type} [Iris.UCMRA World] {P Q : Iris.UPred World} :
    iprop(P ∗ Q) ⊢ P := by
  intro n x ⟨x1, x2, hx, hp, _⟩
  exact Iris.UPred.mono P hp ((Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left n x1 x2)).trans hx) (Nat.le_refl n)

theorem sep_elim_r_gen {World : Type} [Iris.UCMRA World] {P Q : Iris.UPred World} :
    iprop(P ∗ Q) ⊢ Q :=
  Iris.BI.sep_symm.trans sep_elim_l_gen

/-! ## 2. Generic Execution Anchors & Separation-Logic Judgments -/

/-- Stopping execution anchor over any `MachineModelFor` and `World` camera. -/
@[expose] def GenericExecAtRawCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    (M : MachineModelFor Regs Sem) (StateInterp : M.world.State → Iris.UPred World)
    (prefixOk : List M.Event → Prop) (onExit : M.Outcome → Prop)
    (onStop : List M.Event → M.world.State → Prop) (pc : BitVec 64) : Iris.UPred World :=
  iprop(∀ (tr : List M.Event) (s : M.world.State),
    ⌜M.baseSem.isRunning s ∧ (M.world.cpuOf s).pc = pc ∧ prefixOk tr⌝ -∗
    StateInterp s -∗
    |==> ⌜SafeRunUntil M prefixOk onExit onStop tr s⌝)

/-- Step-indexed reactive/infinite execution anchor over any `MachineModelFor` and `World` camera. -/
@[expose] def GenericExecAtInfRawCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    (M : MachineModelFor Regs Sem) (StateInterp : M.world.State → Iris.UPred World)
    (prefixOk : List M.Event → Prop) (onExit : M.Outcome → Prop)
    (k : Nat) (pc : BitVec 64) : Iris.UPred World :=
  iprop(∀ (tr : List M.Event) (s : M.world.State),
    ⌜M.baseSem.isRunning s ∧ (M.world.cpuOf s).pc = pc ∧ prefixOk tr⌝ -∗
    StateInterp s -∗
    |==> ⌜SafeForN M prefixOk onExit k tr s⌝)

theorem bupd_genericExecAtRawCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop}
    {onStop : List M.Event → M.world.State → Prop} {pc : BitVec 64} :
    (|==> GenericExecAtRawCore M StateInterp prefixOk onExit onStop pc) ⊢
      GenericExecAtRawCore M StateInterp prefixOk onExit onStop pc := by
  unfold GenericExecAtRawCore
  refine Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun s => ?_
  refine Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine Iris.BIUpdate.frame_right.trans ?_
  refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
  refine (Iris.BI.sep_mono (Iris.BI.forall_elim tr) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.forall_elim s) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mpr.trans ?_
  exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

theorem bupd_execAtInfRawCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop}
    {k : Nat} {pc : BitVec 64} :
    (|==> GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc) ⊢
      GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc := by
  unfold GenericExecAtInfRawCore
  refine Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun s => ?_
  refine Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine Iris.BIUpdate.frame_right.trans ?_
  refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
  refine (Iris.BI.sep_mono (Iris.BI.forall_elim tr) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.forall_elim s) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mpr.trans ?_
  exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

theorem GenericExecAtInfRawCore.zero {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop}
    {pc : BitVec 64} {P : Iris.UPred World} :
    P ⊢ GenericExecAtInfRawCore M StateInterp prefixOk onExit 0 pc := by
  unfold GenericExecAtInfRawCore
  refine Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun s => ?_
  refine Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  exact pure_sep_elim_l_gen fun hcond => (Iris.BI.pure_intro hcond.2.2).trans Iris.BIUpdate.intro

theorem GenericExecAtInfRawCore.anti_mono {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop}
    {k1 k2 : Nat} {pc : BitVec 64} (hle : k1 ≤ k2) :
    GenericExecAtInfRawCore M StateInterp prefixOk onExit k2 pc ⊢
      GenericExecAtInfRawCore M StateInterp prefixOk onExit k1 pc := by
  unfold GenericExecAtInfRawCore
  refine Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun s => ?_
  refine Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono ((Iris.BI.forall_elim tr).trans (Iris.BI.forall_elim s)) .rfl) .rfl).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
  exact (Iris.BI.wand_elim .rfl).trans (Iris.BIUpdate.mono (Iris.BI.pure_mono (SafeForN.anti_mono hle)))

theorem genericExecAtRawCore_to_execAtInfRawCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    (M : MachineModelFor Regs Sem) (StateInterp : M.world.State → Iris.UPred World)
    (prefixOk : List M.Event → Prop) (onExit : M.Outcome → Prop) (k : Nat) (pc : BitVec 64) :
    GenericExecAtRawCore M StateInterp prefixOk onExit (SafeForN M prefixOk onExit k) pc ⊢
      GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc := by
  unfold GenericExecAtRawCore GenericExecAtInfRawCore
  refine Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun s => ?_
  refine Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  have h1 :
      iprop((∀ tr' s', ⌜M.baseSem.isRunning s' ∧ (M.world.cpuOf s').pc = pc ∧ prefixOk tr'⌝ -∗
        StateInterp s' -∗ |==> ⌜SafeRunUntil M prefixOk onExit (SafeForN M prefixOk onExit k) tr' s'⌝) ∗
        ⌜M.baseSem.isRunning s ∧ (M.world.cpuOf s).pc = pc ∧ prefixOk tr⌝ ∗
        StateInterp s) ⊢
      |==> ⌜SafeRunUntil M prefixOk onExit (SafeForN M prefixOk onExit k) tr s⌝ := by
    refine (Iris.BI.sep_mono (Iris.BI.forall_elim tr) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.forall_elim s) .rfl).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
    exact Iris.BI.wand_elim .rfl
  refine (Iris.BI.sep_assoc.mp.trans h1).trans ?_
  refine Iris.BIUpdate.mono ?_
  exact Iris.BI.pure_elim' fun h => Iris.BI.pure_intro h.to_safeForN

theorem execAtInfRawCore_to_execAtRawCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    (M : MachineModelFor Regs Sem) (StateInterp : M.world.State → Iris.UPred World)
    (prefixOk : List M.Event → Prop) (onExit : M.Outcome → Prop) (k : Nat) (pc : BitVec 64) :
    GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc ⊢
      GenericExecAtRawCore M StateInterp prefixOk onExit (SafeForN M prefixOk onExit k) pc := by
  unfold GenericExecAtRawCore GenericExecAtInfRawCore
  refine Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun s => ?_
  refine Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l_gen fun hcond => ?_
  have h1 :
      iprop((∀ tr' s', ⌜M.baseSem.isRunning s' ∧ (M.world.cpuOf s').pc = pc ∧ prefixOk tr'⌝ -∗
        StateInterp s' -∗ |==> ⌜SafeForN M prefixOk onExit k tr' s'⌝) ∗
        StateInterp s) ⊢
      |==> ⌜SafeForN M prefixOk onExit k tr s⌝ := by
    refine (Iris.BI.sep_mono (Iris.BI.forall_elim tr) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.forall_elim s) .rfl).trans ?_
    have hp : iprop((⌜M.baseSem.isRunning s ∧ (M.world.cpuOf s).pc = pc ∧ prefixOk tr⌝ -∗
          StateInterp s -∗ |==> ⌜SafeForN M prefixOk onExit k tr s⌝) ∗
          StateInterp s) ⊢
        iprop(((⌜M.baseSem.isRunning s ∧ (M.world.cpuOf s).pc = pc ∧ prefixOk tr⌝ -∗
          StateInterp s -∗ |==> ⌜SafeForN M prefixOk onExit k tr s⌝) ∗
          ⌜M.baseSem.isRunning s ∧ (M.world.cpuOf s).pc = pc ∧ prefixOk tr⌝) ∗
          StateInterp s) :=
      Iris.BI.sep_mono ((pure_sep_intro_l_gen hcond .rfl).trans Iris.BI.sep_symm) .rfl
    exact hp.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
  exact h1.trans (Iris.BIUpdate.mono (Iris.BI.pure_elim' fun hs =>
    Iris.BI.pure_intro (.stop hcond.2.2 hcond.1 hs)))

/-- Terminating / stopping separation-logic reachability over any `MachineModelFor`. -/
@[expose] def GenericReachesRawCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    (M : MachineModelFor Regs Sem) (StateInterp : M.world.State → Iris.UPred World)
    (prefixOk : List M.Event → Prop) (onExit : M.Outcome → Prop) (pc : BitVec 64)
    (P : Iris.UPred World) (Q : BitVec 64 → Iris.UPred World) : Prop :=
  ∀ onStop : List M.Event → M.world.State → Prop,
    iprop(P ∗ (∀ pc' : BitVec 64, Q pc' -∗ GenericExecAtRawCore M StateInterp prefixOk onExit onStop pc')) ⊢
      GenericExecAtRawCore M StateInterp prefixOk onExit onStop pc

/-- Reactive / partial reachability: either reaches `Q pc'` safely or runs forever preserving
    `prefixOk` (and `onExit` on any terminating branch). -/
@[expose] def GenericReachesOrRunsForeverRawCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    (M : MachineModelFor Regs Sem) (StateInterp : M.world.State → Iris.UPred World)
    (prefixOk : List M.Event → Prop) (onExit : M.Outcome → Prop) (pc : BitVec 64)
    (P : Iris.UPred World) (Q : BitVec 64 → Iris.UPred World) : Prop :=
  ∀ k : Nat,
    iprop(P ∗ (∀ pc' : BitVec 64, Q pc' -∗ GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc')) ⊢
      GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc

/-- Non-terminating / reactive all-horizons safety from `(pc, P)`. -/
@[expose] def GenericSafeForeverRawCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    (M : MachineModelFor Regs Sem) (StateInterp : M.world.State → Iris.UPred World)
    (prefixOk : List M.Event → Prop) (onExit : M.Outcome → Prop) (pc : BitVec 64)
    (P : Iris.UPred World) : Prop :=
  ∀ k : Nat, P ⊢ GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc

/-! ## 3. Structural, Composition, & Coinduction Rules -/

theorem GenericReachesRawCore.refl {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred World} {Q : BitVec 64 → Iris.UPred World}
    (h : P ⊢ Q pc) :
    GenericReachesRawCore M StateInterp prefixOk onExit pc P Q := fun _ =>
  (Iris.BI.sep_mono h (Iris.BI.forall_elim pc)).trans (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))

theorem GenericReachesRawCore.conseq {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P P' : Iris.UPred World} {Q Q' : BitVec 64 → Iris.UPred World}
    (hpre : P' ⊢ P) (hpost : ∀ pc', Q pc' ⊢ Q' pc')
    (h : GenericReachesRawCore M StateInterp prefixOk onExit pc P Q) :
    GenericReachesRawCore M StateInterp prefixOk onExit pc P' Q' := by
  intro onStop
  have hcont :
      iprop(∀ pc', Q' pc' -∗ GenericExecAtRawCore M StateInterp prefixOk onExit onStop pc') ⊢
      iprop(∀ pc', Q pc' -∗ GenericExecAtRawCore M StateInterp prefixOk onExit onStop pc') :=
    Iris.BI.forall_intro fun pc' =>
      Iris.BI.wand_intro ((Iris.BI.sep_mono (Iris.BI.forall_elim pc') (hpost pc')).trans (Iris.BI.wand_elim .rfl))
  exact (Iris.BI.sep_mono hpre hcont).trans (h onStop)

theorem GenericReachesRawCore.frame {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred World} {Q : BitVec 64 → Iris.UPred World}
    (R : Iris.UPred World)
    (h : GenericReachesRawCore M StateInterp prefixOk onExit pc P Q) :
    GenericReachesRawCore M StateInterp prefixOk onExit pc iprop(P ∗ R) (fun pc' => iprop(Q pc' ∗ R)) := by
  intro onStop
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine (Iris.BI.sep_mono .rfl ?_).trans (h onStop)
  refine Iris.BI.forall_intro fun pc' => Iris.BI.wand_intro ?_
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.forall_elim pc') Iris.BI.sep_symm).trans ?_
  exact Iris.BI.wand_elim .rfl

theorem GenericReachesRawCore.bind {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred World} {Q R : BitVec 64 → Iris.UPred World}
    (h1 : GenericReachesRawCore M StateInterp prefixOk onExit pc P Q)
    (h2 : ∀ pc', GenericReachesRawCore M StateInterp prefixOk onExit pc' (Q pc') R) :
    GenericReachesRawCore M StateInterp prefixOk onExit pc P R := by
  intro onStop
  refine (Iris.BI.sep_mono .rfl ?_).trans (h1 onStop)
  refine Iris.BI.forall_intro fun pc' => Iris.BI.wand_intro ?_
  exact Iris.BI.sep_symm.trans (h2 pc' onStop)

theorem GenericReachesRawCore.bupd_pre {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred World} {Q : BitVec 64 → Iris.UPred World}
    (h : GenericReachesRawCore M StateInterp prefixOk onExit pc P Q) :
    GenericReachesRawCore M StateInterp prefixOk onExit pc iprop(|==> P) Q := fun onStop =>
  (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono (h onStop))).trans bupd_genericExecAtRawCore

theorem GenericReachesRawCore.exists_pre {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64} {α : Type}
    {P : α → Iris.UPred World} {Q : BitVec 64 → Iris.UPred World}
    (h : ∀ a, GenericReachesRawCore M StateInterp prefixOk onExit pc (P a) Q) :
    GenericReachesRawCore M StateInterp prefixOk onExit pc iprop(∃ a, P a) Q := fun onStop =>
  Iris.BI.sep_exists_right.mp.trans (Iris.BI.exists_elim fun a => h a onStop)

theorem GenericReachesRawCore.pure_pre {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64} {φ : Prop}
    {P : Iris.UPred World} {Q : BitVec 64 → Iris.UPred World}
    (h : φ → GenericReachesRawCore M StateInterp prefixOk onExit pc P Q) :
    GenericReachesRawCore M StateInterp prefixOk onExit pc iprop(⌜φ⌝ ∗ P) Q := fun onStop =>
  Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_gen fun hφ => h hφ onStop)

/-- Unconditional lifting: any terminating `GenericReachesRawCore` lifts directly into
    `GenericReachesOrRunsForeverRawCore` with zero side conditions. -/
theorem GenericReachesRawCore.to_reachesOrRunsForever {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred World} {Q : BitVec 64 → Iris.UPred World}
    (h : GenericReachesRawCore M StateInterp prefixOk onExit pc P Q) :
    GenericReachesOrRunsForeverRawCore M StateInterp prefixOk onExit pc P Q := by
  intro k
  have hcont :
      iprop(∀ pc', Q pc' -∗ GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc') ⊢
      iprop(∀ pc', Q pc' -∗ GenericExecAtRawCore M StateInterp prefixOk onExit (SafeForN M prefixOk onExit k) pc') :=
    Iris.BI.forall_intro fun pc' =>
      Iris.BI.wand_intro ((Iris.BI.sep_mono (Iris.BI.forall_elim pc') .rfl).trans
        ((Iris.BI.wand_elim .rfl).trans (execAtInfRawCore_to_execAtRawCore M StateInterp prefixOk onExit k pc')))
  exact ((Iris.BI.sep_mono .rfl hcont).trans (h (SafeForN M prefixOk onExit k))).trans
    (genericExecAtRawCore_to_execAtInfRawCore M StateInterp prefixOk onExit k pc)

theorem GenericReachesOrRunsForeverRawCore.refl {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred World} {Q : BitVec 64 → Iris.UPred World}
    (h : P ⊢ Q pc) :
    GenericReachesOrRunsForeverRawCore M StateInterp prefixOk onExit pc P Q := fun _ =>
  (Iris.BI.sep_mono h (Iris.BI.forall_elim pc)).trans (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))

theorem GenericReachesOrRunsForeverRawCore.conseq {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P P' : Iris.UPred World} {Q Q' : BitVec 64 → Iris.UPred World}
    (hpre : P' ⊢ P) (hpost : ∀ pc', Q pc' ⊢ Q' pc')
    (h : GenericReachesOrRunsForeverRawCore M StateInterp prefixOk onExit pc P Q) :
    GenericReachesOrRunsForeverRawCore M StateInterp prefixOk onExit pc P' Q' := by
  intro k
  have hcont :
      iprop(∀ pc', Q' pc' -∗ GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc') ⊢
      iprop(∀ pc', Q pc' -∗ GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc') :=
    Iris.BI.forall_intro fun pc' =>
      Iris.BI.wand_intro ((Iris.BI.sep_mono (Iris.BI.forall_elim pc') (hpost pc')).trans (Iris.BI.wand_elim .rfl))
  exact (Iris.BI.sep_mono hpre hcont).trans (h k)

theorem GenericReachesOrRunsForeverRawCore.frame {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred World} {Q : BitVec 64 → Iris.UPred World}
    (R : Iris.UPred World)
    (h : GenericReachesOrRunsForeverRawCore M StateInterp prefixOk onExit pc P Q) :
    GenericReachesOrRunsForeverRawCore M StateInterp prefixOk onExit pc iprop(P ∗ R)
      (fun pc' => iprop(Q pc' ∗ R)) := by
  intro k
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine (Iris.BI.sep_mono .rfl ?_).trans (h k)
  refine Iris.BI.forall_intro fun pc' => Iris.BI.wand_intro ?_
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.forall_elim pc') Iris.BI.sep_symm).trans ?_
  exact Iris.BI.wand_elim .rfl

theorem GenericReachesOrRunsForeverRawCore.bind {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred World} {Q R : BitVec 64 → Iris.UPred World}
    (h1 : GenericReachesOrRunsForeverRawCore M StateInterp prefixOk onExit pc P Q)
    (h2 : ∀ pc', GenericReachesOrRunsForeverRawCore M StateInterp prefixOk onExit pc' (Q pc') R) :
    GenericReachesOrRunsForeverRawCore M StateInterp prefixOk onExit pc P R := by
  intro k
  refine (Iris.BI.sep_mono .rfl ?_).trans (h1 k)
  refine Iris.BI.forall_intro fun pc' => Iris.BI.wand_intro ?_
  exact Iris.BI.sep_symm.trans (h2 pc' k)

/-- Compose a terminating `GenericReachesRawCore` prefix before a reactive `GenericReachesOrRunsForeverRawCore` tail. -/
theorem GenericReachesOrRunsForeverRawCore.bind_reaches {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred World} {Q R : BitVec 64 → Iris.UPred World}
    (h1 : GenericReachesRawCore M StateInterp prefixOk onExit pc P Q)
    (h2 : ∀ pc', GenericReachesOrRunsForeverRawCore M StateInterp prefixOk onExit pc' (Q pc') R) :
    GenericReachesOrRunsForeverRawCore M StateInterp prefixOk onExit pc P R :=
  GenericReachesOrRunsForeverRawCore.bind h1.to_reachesOrRunsForever h2

/-- Prepend a terminating `GenericReachesRawCore` segment onto a `GenericSafeForeverRawCore` continuation. -/
theorem GenericSafeForeverRawCore.prepend_reaches {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : Iris.UPred World} {Q : BitVec 64 → Iris.UPred World}
    (h1 : GenericReachesRawCore M StateInterp prefixOk onExit pc P Q)
    (h2 : ∀ pc', GenericSafeForeverRawCore M StateInterp prefixOk onExit pc' (Q pc')) :
    GenericSafeForeverRawCore M StateInterp prefixOk onExit pc P := by
  intro k
  have hcont : (iprop(emp) : Iris.UPred World) ⊢
      iprop(∀ pc', Q pc' -∗ GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc') :=
    Iris.BI.forall_intro fun pc' =>
      Iris.BI.wand_intro (Iris.BI.emp_sep.mp.trans (h2 pc' k))
  exact Iris.BI.sep_emp.mpr.trans ((Iris.BI.sep_mono .rfl hcont).trans (h1.to_reachesOrRunsForever k))

/-- Coinductive loop rule: if every iteration of an indexed invariant `Inv a pc` takes at least
    one productive step (`k → k + 1`) and re-establishes `Inv a' pc'`, then `GenericSafeForeverRawCore`
    holds for all horizons `k : Nat`. -/
theorem GenericSafeForeverRawCore.coind_loop {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {α : Type}
    (Inv : α → BitVec 64 → Iris.UPred World)
    (hstep : ∀ k a pc,
      iprop((∀ a' pc', Inv a' pc' -∗ GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc') ∗ Inv a pc) ⊢
        GenericExecAtInfRawCore M StateInterp prefixOk onExit (k + 1) pc) :
    ∀ a pc, GenericSafeForeverRawCore M StateInterp prefixOk onExit pc (Inv a pc) := by
  have hall : ∀ k a pc, Inv a pc ⊢ GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc := by
    intro k
    induction k with
    | zero => intro a pc; exact GenericExecAtInfRawCore.zero
    | succ k ih =>
      intro a pc
      have hih : (iprop(emp) : Iris.UPred World) ⊢
          iprop(∀ a' pc', Inv a' pc' -∗ GenericExecAtInfRawCore M StateInterp prefixOk onExit k pc') :=
        Iris.BI.forall_intro fun a' => Iris.BI.forall_intro fun pc' =>
          Iris.BI.wand_intro (Iris.BI.emp_sep.mp.trans (ih a' pc'))
      exact Iris.BI.emp_sep.mpr.trans ((Iris.BI.sep_mono hih .rfl).trans (hstep k a pc))
  intro a pc k
  exact hall k a pc

/-! ## 4. Generic Operational 1-Step Event Rules -/

/-- Generic 1-step transition rule for `GenericExecAtRawCore` supporting arbitrary relational OS, MMIO,
    hypercall, or interrupt transitions `M.baseSem.step s ev s'`. -/
theorem GenericExecAtRawCore.step_raw_event {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop}
    {onStop : List M.Event → M.world.State → Prop}
    {pc : BitVec 64} {P : Iris.UPred World} {Q : BitVec 64 → Iris.UPred World}
    (hstep : ∀ (tr : List M.Event) (s : M.world.State),
      M.baseSem.isRunning s → (M.world.cpuOf s).pc = pc → prefixOk tr →
      iprop(StateInterp s ∗ P) ⊢
        |==> (⌜(∃ ev s', M.baseSem.step s ev s') ∧
              ∀ ev s', M.baseSem.step s ev s' →
                prefixOk (tr ++ ev.toList) ∧
                ((∃ out, M.baseSem.isTerminated s' out ∧ onExit out) ∨
                 (M.baseSem.isRunning s' ∧
                  ∃ nextPc, (M.world.cpuOf s').pc = nextPc))⌝ ∗
             (∀ ev s', ⌜M.baseSem.step s ev s' ∧ M.baseSem.isRunning s'⌝ -∗
                |==> iprop(StateInterp s' ∗ Q (M.world.cpuOf s').pc)))) :
    iprop(P ∗ (∀ nextPc : BitVec 64, Q nextPc -∗ GenericExecAtRawCore M StateInterp prefixOk onExit onStop nextPc)) ⊢
      GenericExecAtRawCore M StateInterp prefixOk onExit onStop pc := by
  let Cont := iprop(∀ nextPc : BitVec 64, Q nextPc -∗ GenericExecAtRawCore M StateInterp prefixOk onExit onStop nextPc)
  change iprop(P ∗ Cont) ⊢ GenericExecAtRawCore M StateInterp prefixOk onExit onStop pc
  unfold GenericExecAtRawCore
  refine Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun s => ?_
  refine Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l_gen fun ⟨hrun, hpc, hpref⟩ => ?_
  have hrearr :
      iprop((P ∗ Cont) ∗ StateInterp s) ⊢
      iprop((StateInterp s ∗ P) ∗ Cont) :=
    Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
  refine hrearr.trans ?_
  refine ((Iris.BI.sep_mono (hstep tr s hrun hpc hpref) .rfl).trans Iris.BIUpdate.frame_right).trans ?_
  refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l_gen fun ⟨hprog, hnext_all⟩ => ?_
  intro n x hx
  have hsafe : SafeRunUntil M prefixOk onExit onStop tr s := by
    refine .step hpref hrun hprog fun ev s' hs' => ?_
    obtain ⟨hpref', hcase⟩ := hnext_all ev s' hs'
    rcases hcase with ⟨out, hterm, hout⟩ | ⟨hrun', nextPc, hpc'⟩
    · exact .exited hpref' hterm hout
    · have hrun_s' :
          iprop((∀ ev s', ⌜M.baseSem.step s ev s' ∧ M.baseSem.isRunning s'⌝ -∗
              |==> iprop(StateInterp s' ∗ Q (M.world.cpuOf s').pc)) ∗ Cont) ⊢
          |==> ⌜SafeRunUntil M prefixOk onExit onStop (tr ++ ev.toList) s'⌝ := by
        have hupd :
            iprop(∀ ev s', ⌜M.baseSem.step s ev s' ∧ M.baseSem.isRunning s'⌝ -∗
              |==> iprop(StateInterp s' ∗ Q (M.world.cpuOf s').pc)) ⊢
            |==> iprop(StateInterp s' ∗ Q nextPc) := by
          rw [← hpc']
          refine (Iris.BI.forall_elim ev).trans ((Iris.BI.forall_elim s').trans ?_)
          exact (pure_sep_intro_l_gen ⟨hs', hrun'⟩ .rfl).trans
            (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
        refine ((Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right).trans ?_
        refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
        have hcont1 :
            iprop((StateInterp s' ∗ Q nextPc) ∗ Cont) ⊢
            iprop((Cont ∗ Q nextPc) ∗ StateInterp s') := by
          refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
          refine Iris.BI.sep_assoc.mp.trans ?_
          refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
          refine Iris.BI.sep_assoc.mpr.trans ?_
          exact Iris.BI.sep_mono Iris.BI.sep_symm .rfl
        refine hcont1.trans ?_
        have hcont2 : iprop(Cont ∗ Q nextPc) ⊢ GenericExecAtRawCore M StateInterp prefixOk onExit onStop nextPc :=
          (Iris.BI.sep_mono (Iris.BI.forall_elim nextPc) .rfl).trans (Iris.BI.wand_elim .rfl)
        refine (Iris.BI.sep_mono hcont2 .rfl).trans ?_
        unfold GenericExecAtRawCore
        refine (Iris.BI.sep_mono ((Iris.BI.forall_elim (tr ++ ev.toList)).trans (Iris.BI.forall_elim s')) .rfl).trans ?_
        refine (Iris.BI.sep_mono ((pure_sep_intro_l_gen (φ := M.baseSem.isRunning s' ∧ (M.world.cpuOf s').pc = nextPc ∧ prefixOk (tr ++ ev.toList)) ⟨hrun', hpc', hpref'⟩ .rfl).trans Iris.BI.sep_symm) .rfl).trans ?_
        exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
      exact (hrun_s'.trans bupd_pure_elim_gen) n x hx
  exact fun _ _ _ hv => ⟨x.val, hv, hsafe⟩

/-- Step-productive 1-step transition rule for `GenericExecAtInfRawCore` (`k → k + 1`): every step
    decrements the horizon `k + 1 → k`, powering `GenericSafeForeverRawCore.coind_loop`. -/
theorem GenericExecAtInfRawCore.step_raw_event_succ {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop} {k : Nat}
    {pc : BitVec 64} {P : Iris.UPred World} {Q : BitVec 64 → Iris.UPred World}
    (hstep : ∀ (tr : List M.Event) (s : M.world.State),
      M.baseSem.isRunning s → (M.world.cpuOf s).pc = pc → prefixOk tr →
      iprop(StateInterp s ∗ P) ⊢
        |==> (⌜(∃ ev s', M.baseSem.step s ev s') ∧
              ∀ ev s', M.baseSem.step s ev s' →
                prefixOk (tr ++ ev.toList) ∧
                ((∃ out, M.baseSem.isTerminated s' out ∧ onExit out) ∨
                 (M.baseSem.isRunning s' ∧
                  ∃ nextPc, (M.world.cpuOf s').pc = nextPc))⌝ ∗
             (∀ ev s', ⌜M.baseSem.step s ev s' ∧ M.baseSem.isRunning s'⌝ -∗
                |==> iprop(StateInterp s' ∗ Q (M.world.cpuOf s').pc)))) :
    iprop(P ∗ (∀ nextPc : BitVec 64, Q nextPc -∗ GenericExecAtInfRawCore M StateInterp prefixOk onExit k nextPc)) ⊢
      GenericExecAtInfRawCore M StateInterp prefixOk onExit (k + 1) pc := by
  let Cont := iprop(∀ nextPc : BitVec 64, Q nextPc -∗ GenericExecAtInfRawCore M StateInterp prefixOk onExit k nextPc)
  change iprop(P ∗ Cont) ⊢ GenericExecAtInfRawCore M StateInterp prefixOk onExit (k + 1) pc
  unfold GenericExecAtInfRawCore
  refine Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun s => ?_
  refine Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l_gen fun ⟨hrun, hpc, hpref⟩ => ?_
  have hrearr :
      iprop((P ∗ Cont) ∗ StateInterp s) ⊢
      iprop((StateInterp s ∗ P) ∗ Cont) :=
    Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
  refine hrearr.trans ?_
  refine ((Iris.BI.sep_mono (hstep tr s hrun hpc hpref) .rfl).trans Iris.BIUpdate.frame_right).trans ?_
  refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine pure_sep_elim_l_gen fun ⟨hprog, hnext_all⟩ => ?_
  intro n x hx
  have hsafe : SafeForN M prefixOk onExit (k + 1) tr s := by
    refine ⟨hpref, Or.inr ⟨hrun, hprog, fun ev s' hs' => ?_⟩⟩
    obtain ⟨hpref', hcase⟩ := hnext_all ev s' hs'
    rcases hcase with ⟨out, hterm, hout⟩ | ⟨hrun', nextPc, hpc'⟩
    · cases k with
      | zero => exact hpref'
      | succ _ => exact ⟨hpref', Or.inl ⟨out, hterm, hout⟩⟩
    · have hrun_s' :
          iprop((∀ ev s', ⌜M.baseSem.step s ev s' ∧ M.baseSem.isRunning s'⌝ -∗
              |==> iprop(StateInterp s' ∗ Q (M.world.cpuOf s').pc)) ∗ Cont) ⊢
          |==> ⌜SafeForN M prefixOk onExit k (tr ++ ev.toList) s'⌝ := by
        have hupd :
            iprop(∀ ev s', ⌜M.baseSem.step s ev s' ∧ M.baseSem.isRunning s'⌝ -∗
              |==> iprop(StateInterp s' ∗ Q (M.world.cpuOf s').pc)) ⊢
            |==> iprop(StateInterp s' ∗ Q nextPc) := by
          rw [← hpc']
          refine (Iris.BI.forall_elim ev).trans ((Iris.BI.forall_elim s').trans ?_)
          exact (pure_sep_intro_l_gen ⟨hs', hrun'⟩ .rfl).trans
            (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
        refine ((Iris.BI.sep_mono hupd .rfl).trans Iris.BIUpdate.frame_right).trans ?_
        refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
        have hcont1 :
            iprop((StateInterp s' ∗ Q nextPc) ∗ Cont) ⊢
            iprop((Cont ∗ Q nextPc) ∗ StateInterp s') := by
          refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
          refine Iris.BI.sep_assoc.mp.trans ?_
          refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
          refine Iris.BI.sep_assoc.mpr.trans ?_
          exact Iris.BI.sep_mono Iris.BI.sep_symm .rfl
        refine hcont1.trans ?_
        have hcont2 : iprop(Cont ∗ Q nextPc) ⊢ GenericExecAtInfRawCore M StateInterp prefixOk onExit k nextPc :=
          (Iris.BI.sep_mono (Iris.BI.forall_elim nextPc) .rfl).trans (Iris.BI.wand_elim .rfl)
        refine (Iris.BI.sep_mono hcont2 .rfl).trans ?_
        unfold GenericExecAtInfRawCore
        refine (Iris.BI.sep_mono ((Iris.BI.forall_elim (tr ++ ev.toList)).trans (Iris.BI.forall_elim s')) .rfl).trans ?_
        refine (Iris.BI.sep_mono ((pure_sep_intro_l_gen (φ := M.baseSem.isRunning s' ∧ (M.world.cpuOf s').pc = nextPc ∧ prefixOk (tr ++ ev.toList)) ⟨hrun', hpc', hpref'⟩ .rfl).trans Iris.BI.sep_symm) .rfl).trans ?_
        exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
      exact (hrun_s'.trans bupd_pure_elim_gen) n x hx
  exact fun _ _ _ hv => ⟨x.val, hv, hsafe⟩

/-! ## 5. Adequacy Theorems (`GenericReachesRawCore.adequate` & `GenericSafeForeverRawCore.adequate`) -/

/-- End-to-end adequacy of `GenericReachesRawCore` to `SafeRunUntil M prefixOk onExit (fun _ _ => False)`. -/
theorem GenericReachesRawCore.adequate {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop}
    {tr0 : List M.Event} {s0 : M.world.State} {pc0 : BitVec 64}
    {P0 P : Iris.UPred World}
    (hrun : M.baseSem.isRunning s0) (hpc : (M.world.cpuOf s0).pc = pc0) (hpref : prefixOk tr0)
    (hinit : ∃ (w0 : World) (hv : ✓{0} w0), iprop(StateInterp s0 ∗ P0) 0 ⟨w0, hv⟩)
    (hpre : P0 ⊢ P)
    (hreach : GenericReachesRawCore M StateInterp prefixOk onExit pc0 P (fun _ => iprop(⌜False⌝))) :
    SafeRunUntil M prefixOk onExit (fun _ _ => False) tr0 s0 := by
  obtain ⟨w0, hv0, hinit0⟩ := hinit
  have hgoal :
      iprop(StateInterp s0 ∗ P0) ⊢
        ⌜SafeRunUntil M prefixOk onExit (fun _ _ => False) tr0 s0⌝ := by
    have hcont : (iprop(emp) : Iris.UPred World) ⊢
        iprop(∀ pc', ⌜False⌝ -∗ GenericExecAtRawCore M StateInterp prefixOk onExit (fun _ _ => False) pc') :=
      Iris.BI.forall_intro fun _ => Iris.BI.wand_intro (Iris.BI.sep_symm.trans (pure_sep_elim_l_gen False.elim))
    have hex : P0 ⊢ GenericExecAtRawCore M StateInterp prefixOk onExit (fun _ _ => False) pc0 :=
      Iris.BI.sep_emp.mpr.trans ((Iris.BI.sep_mono hpre hcont).trans (hreach (fun _ _ => False)))
    refine (Iris.BI.sep_mono .rfl hex).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    unfold GenericExecAtRawCore
    refine (Iris.BI.sep_mono ((Iris.BI.forall_elim tr0).trans (Iris.BI.forall_elim s0)) .rfl).trans ?_
    refine (Iris.BI.sep_mono ((pure_sep_intro_l_gen (φ := M.baseSem.isRunning s0 ∧ (M.world.cpuOf s0).pc = pc0 ∧ prefixOk tr0) ⟨hrun, hpc, hpref⟩ .rfl).trans Iris.BI.sep_symm) .rfl).trans ?_
    exact ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)).trans bupd_pure_elim_gen
  exact hgoal 0 ⟨w0, hv0⟩ hinit0

/-- End-to-end adequacy of `GenericSafeForeverRawCore` to `SafeForeverState`. -/
theorem GenericSafeForeverRawCore.adequate {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop}
    {tr0 : List M.Event} {s0 : M.world.State} {pc0 : BitVec 64}
    {P0 P : Iris.UPred World}
    (hrun : M.baseSem.isRunning s0) (hpc : (M.world.cpuOf s0).pc = pc0) (hpref : prefixOk tr0)
    (hinit : ∃ (w0 : World) (hv : ✓{0} w0), iprop(StateInterp s0 ∗ P0) 0 ⟨w0, hv⟩)
    (hpre : P0 ⊢ P)
    (hsafe : GenericSafeForeverRawCore M StateInterp prefixOk onExit pc0 P) :
    SafeForeverState M prefixOk onExit tr0 s0 := by
  obtain ⟨w0, hv0, hinit0⟩ := hinit
  change ∀ k, SafeForN M prefixOk onExit k tr0 s0
  intro k
  have hgoal :
      iprop(StateInterp s0 ∗ P0) ⊢
        ⌜SafeForN M prefixOk onExit k tr0 s0⌝ := by
    refine (Iris.BI.sep_mono .rfl (hpre.trans (hsafe k))).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    unfold GenericExecAtInfRawCore
    refine (Iris.BI.sep_mono ((Iris.BI.forall_elim tr0).trans (Iris.BI.forall_elim s0)) .rfl).trans ?_
    refine (Iris.BI.sep_mono ((pure_sep_intro_l_gen (φ := M.baseSem.isRunning s0 ∧ (M.world.cpuOf s0).pc = pc0 ∧ prefixOk tr0) ⟨hrun, hpc, hpref⟩ .rfl).trans Iris.BI.sep_symm) .rfl).trans ?_
    exact ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)).trans bupd_pure_elim_gen
  exact hgoal 0 ⟨w0, hv0⟩ hinit0

/-- Reachability adequacy of `GenericSafeForeverRawCore`: every state reachable from `(tr0, s0)` preserves
    `prefixOk` and never gets stuck or faults. -/
theorem GenericSafeForeverRawCore.adequate_reachable {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {World : Type} [Iris.UCMRA World]
    {M : MachineModelFor Regs Sem} {StateInterp : M.world.State → Iris.UPred World}
    {prefixOk : List M.Event → Prop} {onExit : M.Outcome → Prop}
    {tr0 tr' : List M.Event} {s0 s' : M.world.State} {pc0 : BitVec 64}
    {P0 P : Iris.UPred World}
    (hrun : M.baseSem.isRunning s0) (hpc : (M.world.cpuOf s0).pc = pc0) (hpref : prefixOk tr0)
    (hinit : ∃ (w0 : World) (hv : ✓{0} w0), iprop(StateInterp s0 ∗ P0) 0 ⟨w0, hv⟩)
    (hpre : P0 ⊢ P)
    (hsafe : GenericSafeForeverRawCore M StateInterp prefixOk onExit pc0 P)
    (hreach : Reachable M tr0 s0 tr' s') :
    prefixOk tr' ∧
      ((∃ out, M.baseSem.isTerminated s' out ∧ onExit out) ∨
       (M.baseSem.isRunning s' ∧ ∃ ev s'', M.baseSem.step s' ev s'')) :=
  (GenericSafeForeverRawCore.adequate hrun hpc hpref hinit hpre hsafe).to_all_reachable hreach

end AtomSep
