/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.MachineSemantics
public import ProofLib.Logic.Core
public import ProofLib.Logic.GenericCore
import ProofLib.Core.World
import ProofLib.Core.GenericModel

/-!
# Sealed OS-Portable Separation Logic & Reactive Safety (`ProofLib.Logic.Generic`)

- **Layer / Role**: Sealed public logic boundary (`ProofLib:Proof`, zero `Iris` public exports).
- **Purpose**: Specializes the ISA-neutral sealed OS-portable separation logic
  (`ProofLib.Logic.GenericCore`) to AArch64 (`WorldModel`, `MachineModel`, `MachineRegs`,
  `Arm64.decode`, `evalPureInstr?`), providing:
  1. Universal BI connectives, basic updates, and persistence for any AArch64 `W : WorldModel`.
  2. Universal AArch64 CPU assertions (`regsOwnFor`, `tpidrOwnFor`, `ptsToFor`, `ptsToUninitFor`,
     `codeAtFor`, `StackBelowFor`) alongside pluggable OS ownership (`osOwnFor`).
  3. Sealed finite (`ReachesFor`), partial (`ReachesOrRunsForever`), step-indexed
     (`SafeForHorizon`), and reactive/non-terminating (`SafeForever`) judgments with unconditional
     lifting, coinductive loop safety (`SafeForever.coind_loop`), AArch64 pure-instruction step
     rules, and OS-portable `AbiSpecFor` / `AbiCallOkFor` (composing terminating callees directly
     inside `SafeForever` loops).
  4. End-to-end adequacy (`ReachesFor.adequate_cpu_os`, `SafeForever.adequate_reachable_cpu_os`)
     and bridges back to Linux `ProcessRunsTo` / `ProcessPartialRunsTo`.
-/

public section

set_option autoImplicit false

namespace AtomSep

open Arm64 Arm64.Process

/-! ## 1. Sealed `SepPropFor W` & BI Connectives -/

/-- Sealed separation-logic assertion over any pluggable AArch64 `W : WorldModel`
    (zero `Iris` exposed). -/
abbrev SepPropFor (W : WorldModel) : Type := SepPropForCore W

/-- Entailment between `SepPropFor W` assertions. -/
abbrev EntailsFor {W : WorldModel} (P Q : SepPropFor W) : Prop := EntailsForCore P Q

/-- Propositional equality from mutual entailment. -/
theorem EntailsFor.antisymm {W : WorldModel} {P Q : SepPropFor W}
    (h1 : EntailsFor P Q) (h2 : EntailsFor Q P) : P = Q :=
  EntailsForCore.antisymm h1 h2

theorem EntailsFor.rfl {W : WorldModel} {P : SepPropFor W} : EntailsFor P P :=
  EntailsForCore.rfl

theorem EntailsFor.trans {W : WorldModel} {P Q R : SepPropFor W}
    (h1 : EntailsFor P Q) (h2 : EntailsFor Q R) : EntailsFor P R :=
  EntailsForCore.trans h1 h2

theorem EntailsFor.of_eq {W : WorldModel} {P Q : SepPropFor W} (h : P = Q) :
    EntailsFor P Q :=
  EntailsForCore.of_eq h

/-- Empty spatial assertion `emp`. -/
abbrev empFor (W : WorldModel) : SepPropFor W := empForCore W

/-- Pure assertion `⌜φ⌝`. -/
abbrev pureFor (W : WorldModel) (φ : Prop) : SepPropFor W := pureForCore W φ

/-- Separating conjunction `P ∗ Q`. -/
abbrev sepConjFor {W : WorldModel} (P Q : SepPropFor W) : SepPropFor W := sepConjForCore P Q

/-- Magic wand `P -∗ Q`. -/
abbrev sepImpFor {W : WorldModel} (P Q : SepPropFor W) : SepPropFor W := sepImpForCore P Q

/-- Intuitionistic conjunction `P ∧ Q`. -/
abbrev sepAndFor {W : WorldModel} (P Q : SepPropFor W) : SepPropFor W := sepAndForCore P Q

/-- Intuitionistic disjunction `P ∨ Q`. -/
abbrev sepOrFor {W : WorldModel} (P Q : SepPropFor W) : SepPropFor W := sepOrForCore P Q

/-- Existential quantification `∃ x, Φ x`. -/
abbrev sepExistsFor {W : WorldModel} {α : Sort _} (Φ : α → SepPropFor W) : SepPropFor W :=
  sepExistsForCore Φ

/-- Universal quantification `∀ x, Φ x`. -/
abbrev sepForallFor {W : WorldModel} {α : Sort _} (Φ : α → SepPropFor W) : SepPropFor W :=
  sepForallForCore Φ

/-- Basic update modality `|==> P`. -/
abbrev bupdFor {W : WorldModel} (P : SepPropFor W) : SepPropFor W := bupdForCore P

/-- Persistence witness for a sealed `SepPropFor W` assertion. -/
abbrev SepPersistentFor {W : WorldModel} (P : SepPropFor W) : Prop := SepPersistentForCore P

theorem sepConjFor_comm {W : WorldModel} (P Q : SepPropFor W) :
    sepConjFor P Q = sepConjFor Q P :=
  sepConjForCore_comm P Q

theorem sepConjFor_assoc {W : WorldModel} (P Q R : SepPropFor W) :
    sepConjFor (sepConjFor P Q) R = sepConjFor P (sepConjFor Q R) :=
  sepConjForCore_assoc P Q R

theorem empFor_sepConj {W : WorldModel} (P : SepPropFor W) :
    sepConjFor (empFor W) P = P :=
  empForCore_sepConj P

theorem sepConj_empFor {W : WorldModel} (P : SepPropFor W) :
    sepConjFor P (empFor W) = P :=
  sepConj_empForCore P

theorem sepConjFor_mono {W : WorldModel} {P1 P2 Q1 Q2 : SepPropFor W}
    (h1 : EntailsFor P1 P2) (h2 : EntailsFor Q1 Q2) :
    EntailsFor (sepConjFor P1 Q1) (sepConjFor P2 Q2) :=
  sepConjForCore_mono h1 h2

theorem sepConjFor_elim_left {W : WorldModel} (P Q : SepPropFor W) :
    EntailsFor (sepConjFor P Q) P :=
  sepConjForCore_elim_left P Q

theorem sepConjFor_elim_right {W : WorldModel} (P Q : SepPropFor W) :
    EntailsFor (sepConjFor P Q) Q :=
  sepConjForCore_elim_right P Q

theorem pureFor_sepConj_intro_left {W : WorldModel} {φ : Prop} {P Q : SepPropFor W}
    (hφ : φ) (h : EntailsFor P Q) :
    EntailsFor P (sepConjFor (pureFor W φ) Q) :=
  pureForCore_sepConj_intro_left hφ h

theorem pureFor_sepConj_elim_left {W : WorldModel} {φ : Prop} {P Q : SepPropFor W}
    (h : φ → EntailsFor P Q) :
    EntailsFor (sepConjFor (pureFor W φ) P) Q :=
  pureForCore_sepConj_elim_left h

theorem sepExistsFor_intro {W : WorldModel} {α : Sort _} (Φ : α → SepPropFor W) (x : α) :
    EntailsFor (Φ x) (sepExistsFor Φ) :=
  sepExistsForCore_intro Φ x

theorem sepExistsFor_elim {W : WorldModel} {α : Sort _} {Φ : α → SepPropFor W} {Q : SepPropFor W}
    (h : ∀ x, EntailsFor (Φ x) Q) :
    EntailsFor (sepExistsFor Φ) Q :=
  sepExistsForCore_elim h

theorem sepImpFor_intro {W : WorldModel} {P Q R : SepPropFor W}
    (h : EntailsFor (sepConjFor P Q) R) :
    EntailsFor P (sepImpFor Q R) :=
  sepImpForCore_intro h

theorem sepImpFor_elim {W : WorldModel} {P Q R : SepPropFor W}
    (h : EntailsFor P (sepImpFor Q R)) :
    EntailsFor (sepConjFor P Q) R :=
  sepImpForCore_elim h

theorem bupdFor_intro {W : WorldModel} (P : SepPropFor W) :
    EntailsFor P (bupdFor P) :=
  bupdForCore_intro P

theorem bupdFor_mono {W : WorldModel} {P Q : SepPropFor W} (h : EntailsFor P Q) :
    EntailsFor (bupdFor P) (bupdFor Q) :=
  bupdForCore_mono h

theorem bupdFor_trans {W : WorldModel} (P : SepPropFor W) :
    EntailsFor (bupdFor (bupdFor P)) (bupdFor P) :=
  bupdForCore_trans P

theorem bupdFor_frame_right {W : WorldModel} (P Q : SepPropFor W) :
    EntailsFor (sepConjFor (bupdFor P) Q) (bupdFor (sepConjFor P Q)) :=
  bupdForCore_frame_right P Q

theorem persFor_dup {W : WorldModel} (P : SepPropFor W) [SepPersistentFor P] :
    P = sepConjFor P P :=
  persForCore_dup P

/-! ## 2. Universal CPU & Pluggable OS Resource Assertions -/

/-- Exclusive ownership of the architectural AArch64 register bank (`x0`–`x30`, `sp`, NZCV, SIMD). -/
abbrev regsOwnFor (W : WorldModel) (rb : MachineRegs) : SepPropFor W := regsOwnForCore W rb

/-- Fractional/persistent ownership of `TPIDR_EL0`. -/
abbrev tpidrOwnFor (W : WorldModel) (dq : Dfrac) (tp : BitVec 64) : SepPropFor W :=
  tpidrOwnForCore W dq tp

/-- Fractional/persistent ownership of initialized data bytes `[addr, addr + bs.length)`. -/
abbrev ptsToFor (W : WorldModel) (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepPropFor W :=
  ptsToForCore W addr dq bs

/-- Exclusive ownership of uninitialized writable bytes `[addr, addr + len)`. -/
abbrev ptsToUninitFor (W : WorldModel) (addr : BitVec 64) (len : Nat) : SepPropFor W :=
  ptsToUninitForCore W addr len

/-- Persistent ownership of frozen read-execute instruction bytes `[addr, addr + bs.length)`. -/
abbrev codeAtFor (W : WorldModel) (addr : BitVec 64) (bs : List (BitVec 8)) : SepPropFor W :=
  codeAtForCore W addr bs

/-- Pluggable OS resource ownership for any `os : W.OsUR.Carrier`. -/
abbrev osOwnFor (W : WorldModel) (os : W.OsUR.Carrier) : SepPropFor W := osOwnForCore W os

/-- Exclusive stack space of `n` uninitialized bytes immediately below `sp`. -/
abbrev StackBelowFor (W : WorldModel) (sp : BitVec 64) (n : Nat) : SepPropFor W :=
  StackBelowForCore W sp n

theorem osOwnFor_op (W : WorldModel) (o1 o2 : W.OsUR.Carrier) :
    osOwnFor W (W.OsUR.op o1 o2) = sepConjFor (osOwnFor W o1) (osOwnFor W o2) :=
  osOwnForCore_op W o1 o2

theorem osOwnFor_unit (W : WorldModel) :
    osOwnFor W W.OsUR.unit = empFor W :=
  osOwnForCore_unit W

theorem codeAtFor_append (W : WorldModel) (addr : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    codeAtFor W addr (bs1 ++ bs2) =
      sepConjFor (codeAtFor W addr bs1) (codeAtFor W (addr + BitVec.ofNat 64 bs1.length) bs2) :=
  codeAtForCore_append W addr bs1 bs2 h

theorem ptsToUninitFor_zero (W : WorldModel) (addr : BitVec 64) :
    ptsToUninitFor W addr 0 = empFor W :=
  ptsToUninitForCore_zero W addr

theorem stackBelowFor_zero (W : WorldModel) (sp : BitVec 64) :
    StackBelowFor W sp 0 = empFor W :=
  stackBelowForCore_zero W sp

/-! ## 3. Sealed Execution Judgments (`ReachesFor`, `ReachesOrRunsForever`, `SafeForHorizon`, `SafeForever`) -/

/-- Sealed stopping reachability over any AArch64 `MachineModel`. -/
abbrev ReachesFor (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (pc : BitVec 64)
    (P : SepPropFor M.world) (Q : BitVec 64 → SepPropFor M.world) : Prop :=
  ReachesForCore M prefixOk onExit pc P Q

/-- Sealed reactive/partial reachability over any AArch64 `MachineModel`: either reaches `Q pc'`
    safely or runs forever maintaining `prefixOk` (and `onExit` on any terminating branch). -/
abbrev ReachesOrRunsForever (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (pc : BitVec 64)
    (P : SepPropFor M.world) (Q : BitVec 64 → SepPropFor M.world) : Prop :=
  ReachesOrRunsForeverForCore M prefixOk onExit pc P Q

/-- Sealed step-indexed reactive safety for horizon `k : Nat`. -/
abbrev SafeForHorizon (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (k : Nat) (pc : BitVec 64) (P : SepPropFor M.world) : Prop :=
  SafeForHorizonForCore M prefixOk onExit k pc P

/-- Sealed reactive/non-terminating all-horizons safety (`∀ k, SafeForHorizon ... k pc P`). -/
abbrev SafeForever (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (pc : BitVec 64) (P : SepPropFor M.world) : Prop :=
  SafeForeverForCore M prefixOk onExit pc P

theorem ReachesFor.refl {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropFor M.world} {Q : BitVec 64 → SepPropFor M.world}
    (h : EntailsFor P (Q pc)) :
    ReachesFor M prefixOk onExit pc P Q :=
  ReachesForCore.refl h

theorem ReachesFor.conseq {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P P' : SepPropFor M.world} {Q Q' : BitVec 64 → SepPropFor M.world}
    (hpre : EntailsFor P' P) (hpost : ∀ pc', EntailsFor (Q pc') (Q' pc'))
    (h : ReachesFor M prefixOk onExit pc P Q) :
    ReachesFor M prefixOk onExit pc P' Q' :=
  ReachesForCore.conseq hpre hpost h

theorem ReachesFor.frame {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropFor M.world} {Q : BitVec 64 → SepPropFor M.world}
    (R : SepPropFor M.world)
    (h : ReachesFor M prefixOk onExit pc P Q) :
    ReachesFor M prefixOk onExit pc (sepConjFor P R) (fun pc' => sepConjFor (Q pc') R) :=
  ReachesForCore.frame R h

theorem ReachesFor.bind {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropFor M.world} {Q R : BitVec 64 → SepPropFor M.world}
    (h1 : ReachesFor M prefixOk onExit pc P Q)
    (h2 : ∀ pc', ReachesFor M prefixOk onExit pc' (Q pc') R) :
    ReachesFor M prefixOk onExit pc P R :=
  ReachesForCore.bind h1 h2

theorem ReachesFor.exists_pre {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64} {α : Type}
    {P : α → SepPropFor M.world} {Q : BitVec 64 → SepPropFor M.world}
    (h : ∀ a, ReachesFor M prefixOk onExit pc (P a) Q) :
    ReachesFor M prefixOk onExit pc (sepExistsFor P) Q :=
  ReachesForCore.exists_pre h

theorem ReachesFor.pure_pre {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64} {φ : Prop}
    {P : SepPropFor M.world} {Q : BitVec 64 → SepPropFor M.world}
    (h : φ → ReachesFor M prefixOk onExit pc P Q) :
    ReachesFor M prefixOk onExit pc (sepConjFor (pureFor M.world φ) P) Q :=
  ReachesForCore.pure_pre h

/-- Unconditional lifting of stopping `ReachesFor` into `ReachesOrRunsForever`. -/
theorem ReachesFor.to_reachesOrRunsForever {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropFor M.world} {Q : BitVec 64 → SepPropFor M.world}
    (h : ReachesFor M prefixOk onExit pc P Q) :
    ReachesOrRunsForever M prefixOk onExit pc P Q :=
  ReachesForCore.to_reachesOrRunsForever h

theorem ReachesOrRunsForever.bind_reaches {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropFor M.world} {Q R : BitVec 64 → SepPropFor M.world}
    (h1 : ReachesFor M prefixOk onExit pc P Q)
    (h2 : ∀ pc', ReachesOrRunsForever M prefixOk onExit pc' (Q pc') R) :
    ReachesOrRunsForever M prefixOk onExit pc P R :=
  ReachesOrRunsForeverForCore.bind_reaches h1 h2

theorem SafeForHorizon.zero {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64} {P : SepPropFor M.world} :
    SafeForHorizon M prefixOk onExit 0 pc P :=
  SafeForHorizonForCore.zero

theorem SafeForHorizon.anti_mono {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k1 k2 : Nat} {pc : BitVec 64} {P : SepPropFor M.world}
    (hle : k1 ≤ k2) (h : SafeForHorizon M prefixOk onExit k2 pc P) :
    SafeForHorizon M prefixOk onExit k1 pc P :=
  SafeForHorizonForCore.anti_mono hle h

theorem SafeForHorizon.conseq {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64} {P P' : SepPropFor M.world}
    (hpre : EntailsFor P' P) (h : SafeForHorizon M prefixOk onExit k pc P) :
    SafeForHorizon M prefixOk onExit k pc P' :=
  SafeForHorizonForCore.conseq hpre h

theorem SafeForHorizon.exists_pre {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64} {α : Type}
    {P : α → SepPropFor M.world}
    (h : ∀ a, SafeForHorizon M prefixOk onExit k pc (P a)) :
    SafeForHorizon M prefixOk onExit k pc (sepExistsFor P) :=
  SafeForHorizonForCore.exists_pre h

theorem SafeForHorizon.pure_pre {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64} {φ : Prop}
    {P : SepPropFor M.world}
    (h : φ → SafeForHorizon M prefixOk onExit k pc P) :
    SafeForHorizon M prefixOk onExit k pc (sepConjFor (pureFor M.world φ) P) :=
  SafeForHorizonForCore.pure_pre h

/-- Prepend any terminating `ReachesFor` segment before a horizon-`k` continuation. -/
theorem SafeForHorizon.prepend_reaches {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64}
    {P : SepPropFor M.world} {Q : BitVec 64 → SepPropFor M.world}
    (h1 : ReachesFor M prefixOk onExit pc P Q)
    (h2 : ∀ pc', SafeForHorizon M prefixOk onExit k pc' (Q pc')) :
    SafeForHorizon M prefixOk onExit k pc P :=
  SafeForHorizonForCore.prepend_reaches h1 h2

theorem SafeForever.prepend_reaches {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropFor M.world} {Q : BitVec 64 → SepPropFor M.world}
    (h1 : ReachesFor M prefixOk onExit pc P Q)
    (h2 : ∀ pc', SafeForever M prefixOk onExit pc' (Q pc')) :
    SafeForever M prefixOk onExit pc P :=
  SafeForeverForCore.prepend_reaches h1 h2

/-- Sealed coinductive loop rule: if each iteration of `Inv a pc` takes at least one productive
    step (`k → k + 1`, using `SafeForHorizon.step_pure_succ` or `SafeForHorizon.step_os_event_succ`,
    with any number of terminating `ReachesFor` / `AbiCallOkFor` callees prepended via
    `SafeForHorizon.prepend_reaches`), then `SafeForever` holds for all horizons. -/
theorem SafeForever.coind_loop {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {α : Type}
    (Inv : α → BitVec 64 → SepPropFor M.world)
    (hstep : ∀ k a pc,
      (∀ a' pc', SafeForHorizon M prefixOk onExit k pc' (Inv a' pc')) →
      SafeForHorizon M prefixOk onExit (k + 1) pc (Inv a pc)) :
    ∀ a pc, SafeForever M prefixOk onExit pc (Inv a pc) :=
  SafeForeverForCore.coind_loop Inv hstep

/-! ## 4. Universal AArch64 CPU & Pluggable OS Event Step Rules -/

/-- Universal OS-independent architectural AArch64 pure instruction step for `ReachesFor`. -/
theorem ReachesFor.step_pure {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {P : SepPropFor M.world} {Q : BitVec 64 → SepPropFor M.world}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcont : ReachesFor M prefixOk onExit nextPc
      (sepConjFor (codeAtFor M.world pc (leBytes32 word))
        (sepConjFor (regsOwnFor M.world rb') P)) Q) :
    ReachesFor M prefixOk onExit pc
      (sepConjFor (codeAtFor M.world pc (leBytes32 word))
        (sepConjFor (regsOwnFor M.world rb) P)) Q := by
  refine ReachesForCore.step_code32_pure (fun s hinv hrun hpc hcan hread hrb => ?_) hcont
  exact M.sem.step_pure s word inst nextPc rb' hinv hrun
    (by rw [hpc]; exact halign) (by rw [hpc]; exact hcan) (by rw [hpc]; exact hread)
    hdec (by rw [hpc, hrb]; exact heval)

/-- Universal OS-independent step-productive (`k → k + 1`) pure AArch64 instruction step for
    `SafeForHorizon`. -/
theorem SafeForHorizon.step_pure_succ {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {P : SepPropFor M.world}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcont : SafeForHorizon M prefixOk onExit k nextPc
      (sepConjFor (codeAtFor M.world pc (leBytes32 word))
        (sepConjFor (regsOwnFor M.world rb') P))) :
    SafeForHorizon M prefixOk onExit (k + 1) pc
      (sepConjFor (codeAtFor M.world pc (leBytes32 word))
        (sepConjFor (regsOwnFor M.world rb) P)) := by
  refine SafeForHorizonForCore.step_code32_pure_succ (fun s hinv hrun hpc hcan hread hrb => ?_) hcont
  exact M.sem.step_pure s word inst nextPc rb' hinv hrun
    (by rw [hpc]; exact halign) (by rw [hpc]; exact hcan) (by rw [hpc]; exact hread)
    hdec (by rw [hpc, hrb]; exact heval)

/-- Pluggable OS / MMIO / hypercall / interrupt 1-step transition rule for `SafeForHorizon`
    (`k → k + 1`), updating `(rb, os) ↦ (rb', os')` while framing all untouched `CpuFrag`
    and `M.world.OsUR` resources and checking `prefixOk (tr ++ ev.toList)` across all
    non-deterministic successors `M.sem.step s ev s'`. -/
theorem SafeForHorizon.step_os_event_succ {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64}
    {rb : MachineRegs} {os : M.world.OsUR.Carrier}
    {P : SepPropFor M.world}
    {Q : BitVec 64 → MachineRegs → M.world.OsUR.Carrier → Prop}
    (hstep : ∀ (tr : List M.Event) (s : M.world.State),
      M.world.stateInv s →
      M.sem.isRunning s →
      (M.world.cpuOf s).pc = pc →
      (M.world.cpuOf s).regs = rb →
      M.world.osRel s os →
      prefixOk tr →
      (∃ ev s', M.sem.step s ev s') ∧
      ∀ ev s', M.sem.step s ev s' →
        prefixOk (tr ++ ev.toList) ∧
        ((∃ out, M.sem.isTerminated s' out ∧ onExit out) ∨
         (M.sem.isRunning s' ∧
          M.world.stateInv s' ∧
          (M.world.cpuOf s').mem = (M.world.cpuOf s).mem ∧
          (M.world.cpuOf s').tpidrEl0 = (M.world.cpuOf s).tpidrEl0 ∧
          (M.world.cpuOf s').exclFails = (M.world.cpuOf s).exclFails ∧
          ∃ os', Q (M.world.cpuOf s').pc (M.world.cpuOf s').regs os' ∧
            ∀ bos, M.world.osRel s (M.world.OsUR.op os bos) →
                   M.world.osRel s' (M.world.OsUR.op os' bos))))
    (hcont : ∀ pc' rb' os', Q pc' rb' os' →
      SafeForHorizon M prefixOk onExit k pc'
        (sepConjFor (regsOwnFor M.world rb') (sepConjFor (osOwnFor M.world os') P))) :
    SafeForHorizon M prefixOk onExit (k + 1) pc
      (sepConjFor (regsOwnFor M.world rb) (sepConjFor (osOwnFor M.world os) P)) :=
  SafeForHorizonForCore.step_os_event_succ hstep hcont

/-- Code-bearing OS / MMIO / syscall / hypercall 1-step transition rule for `SafeForHorizon`
    (`k → k + 1`): identical to `step_os_event_succ` except it carries `codeAtFor pc (leBytes32 word)`
    in the precondition, hands `canExec pc 4 = true` and `read32 pc = word` directly to `hstep`,
    and preserves `codeAtFor` into the continuation `hcont`. -/
theorem SafeForHorizon.step_code_os_event_succ {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64} {word : BitVec 32}
    {rb : MachineRegs} {os : M.world.OsUR.Carrier}
    {P : SepPropFor M.world}
    {Q : BitVec 64 → MachineRegs → M.world.OsUR.Carrier → Prop}
    (hstep : ∀ (tr : List M.Event) (s : M.world.State),
      M.world.stateInv s →
      M.sem.isRunning s →
      (M.world.cpuOf s).pc = pc →
      (M.world.cpuOf s).mem.canExec pc 4 = true →
      (M.world.cpuOf s).mem.read32 pc = word →
      (M.world.cpuOf s).regs = rb →
      M.world.osRel s os →
      prefixOk tr →
      (∃ ev s', M.sem.step s ev s') ∧
      ∀ ev s', M.sem.step s ev s' →
        prefixOk (tr ++ ev.toList) ∧
        ((∃ out, M.sem.isTerminated s' out ∧ onExit out) ∨
         (M.sem.isRunning s' ∧
          M.world.stateInv s' ∧
          (M.world.cpuOf s').mem = (M.world.cpuOf s).mem ∧
          (M.world.cpuOf s').tpidrEl0 = (M.world.cpuOf s).tpidrEl0 ∧
          (M.world.cpuOf s').exclFails = (M.world.cpuOf s).exclFails ∧
          ∃ os', Q (M.world.cpuOf s').pc (M.world.cpuOf s').regs os' ∧
            ∀ bos, M.world.osRel s (M.world.OsUR.op os bos) →
                   M.world.osRel s' (M.world.OsUR.op os' bos))))
    (hcont : ∀ pc' rb' os', Q pc' rb' os' →
      SafeForHorizon M prefixOk onExit k pc'
        (sepConjFor (codeAtFor M.world pc (leBytes32 word))
          (sepConjFor (regsOwnFor M.world rb') (sepConjFor (osOwnFor M.world os') P)))) :
    SafeForHorizon M prefixOk onExit (k + 1) pc
      (sepConjFor (codeAtFor M.world pc (leBytes32 word))
        (sepConjFor (regsOwnFor M.world rb) (sepConjFor (osOwnFor M.world os) P))) :=
  SafeForHorizonForCore.step_code_os_event_succ hstep hcont

/-! ## 5. OS-Portable Subroutine Contracts (`AbiSpecFor` & `AbiCallOkFor`) -/

/-- OS-portable AArch64 AAPCS64 subroutine specification parameterized over any `W : WorldModel`. -/
structure AbiSpecFor (W : WorldModel) where
  stackNeed : Nat
  pre       : MachineRegs → SepPropFor W
  post      : MachineRegs → MachineRegs → SepPropFor W

/-- OS-portable subroutine call soundness (`AbiCallOkFor`): calling `entryPc` with `code`,
    `regsOwnFor rb`, `StackBelowFor rb.sp spec.stackNeed`, and `spec.pre rb` returns to `rb.x30`
    preserving callee-saved registers (`CalleeSavedPreserved rb rb'`) and `StackBelowFor`. -/
@[expose] def AbiCallOkFor (M : MachineModel) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (entryPc : BitVec 64)
    (code : SepPropFor M.world) (spec : AbiSpecFor M.world) : Prop :=
  ∀ (rb : MachineRegs) (stackAvail : Nat),
    spec.stackNeed ≤ stackAvail →
    rb.sp.toNat % 16 = 0 →
    ReachesFor M prefixOk onExit entryPc
      (sepConjFor code
        (sepConjFor (regsOwnFor M.world rb)
          (sepConjFor (StackBelowFor M.world rb.sp stackAvail) (spec.pre rb))))
      (fun pc' =>
        sepConjFor (pureFor M.world (pc' = rb.x30))
          (sepExistsFor fun rb' =>
            sepConjFor (pureFor M.world (CalleeSavedPreserved rb rb'))
              (sepConjFor (regsOwnFor M.world rb')
                (sepConjFor (StackBelowFor M.world rb.sp stackAvail) (spec.post rb rb')))))

private local instance {W : WorldModel} : Std.Associative (α := SepPropFor W) sepConjFor :=
  ⟨fun a b c => sepConjFor_assoc a b c⟩

private local instance {W : WorldModel} : Std.Commutative (α := SepPropFor W) sepConjFor :=
  ⟨fun a b => sepConjFor_comm a b⟩

/-- Terminating-callee-in-reactive-loop composition (`AbiCallOkFor.step_bl_horizon`):
    executes a `BL` instruction to a terminating `AbiCallOkFor` callee inside a `SafeForHorizon`
    (and thus `SafeForever.coind_loop`) reactive server loop. -/
theorem AbiCallOkFor.step_bl_horizon {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat}
    {pc target : BitVec 64} {word : BitVec 32} {offset : BitVec 64}
    {rb : MachineRegs} {stackAvail : Nat}
    {code R : SepPropFor M.world} [SepPersistentFor code]
    {spec : AbiSpecFor M.world}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.bl offset))
    (htarget : pc + offset = target)
    (hstk : spec.stackNeed ≤ stackAvail)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcallee : AbiCallOkFor M prefixOk onExit target code spec)
    (hcont : ∀ rb',
      CalleeSavedPreserved { rb with x30 := pc + 4#64 } rb' →
      SafeForHorizon M prefixOk onExit k (pc + 4#64)
        (sepConjFor (codeAtFor M.world pc (leBytes32 word))
          (sepConjFor code
            (sepConjFor (regsOwnFor M.world rb')
              (sepConjFor (StackBelowFor M.world rb.sp stackAvail)
                (sepConjFor (spec.post { rb with x30 := pc + 4#64 } rb') R)))))) :
    SafeForHorizon M prefixOk onExit (k + 1) pc
      (sepConjFor (codeAtFor M.world pc (leBytes32 word))
        (sepConjFor code
          (sepConjFor (regsOwnFor M.world rb)
            (sepConjFor (StackBelowFor M.world rb.sp stackAvail)
              (sepConjFor (spec.pre { rb with x30 := pc + 4#64 }) R))))) := by
  let rbCall : MachineRegs := { rb with x30 := pc + 4#64 }
  have heval : evalPureInstr? pc (.bl offset) rb = some (target, rbCall) := by
    unfold evalPureInstr?
    dsimp only
    rw [htarget]
    rfl
  have hpre_swap :
      EntailsFor
        (sepConjFor (codeAtFor M.world pc (leBytes32 word))
          (sepConjFor code
            (sepConjFor (regsOwnFor M.world rb)
              (sepConjFor (StackBelowFor M.world rb.sp stackAvail)
                (sepConjFor (spec.pre rbCall) R)))))
        (sepConjFor (codeAtFor M.world pc (leBytes32 word))
          (sepConjFor (regsOwnFor M.world rb)
            (sepConjFor code
              (sepConjFor (StackBelowFor M.world rb.sp stackAvail)
                (sepConjFor (spec.pre rbCall) R))))) :=
    EntailsFor.of_eq (by ac_rfl)
  refine SafeForHorizon.conseq hpre_swap ?_
  refine SafeForHorizon.step_pure_succ halign hdec heval ?_
  have hcall_reach :=
    (hcallee rbCall stackAvail hstk hsp).frame
      (sepConjFor (codeAtFor M.world pc (leBytes32 word)) (sepConjFor code R))
  have hpre_call :
      EntailsFor
        (sepConjFor (codeAtFor M.world pc (leBytes32 word))
          (sepConjFor (regsOwnFor M.world rbCall)
            (sepConjFor code
              (sepConjFor (StackBelowFor M.world rb.sp stackAvail)
                (sepConjFor (spec.pre rbCall) R)))))
        (sepConjFor
          (sepConjFor code
            (sepConjFor (regsOwnFor M.world rbCall)
              (sepConjFor (StackBelowFor M.world rbCall.sp stackAvail) (spec.pre rbCall))))
          (sepConjFor (codeAtFor M.world pc (leBytes32 word)) (sepConjFor code R))) := by
    apply EntailsFor.of_eq
    have hdup : code = sepConjFor code code := persFor_dup code
    calc
      sepConjFor (codeAtFor M.world pc (leBytes32 word))
          (sepConjFor (regsOwnFor M.world rbCall)
            (sepConjFor code
              (sepConjFor (StackBelowFor M.world rb.sp stackAvail)
                (sepConjFor (spec.pre rbCall) R))))
        = sepConjFor (codeAtFor M.world pc (leBytes32 word))
            (sepConjFor (regsOwnFor M.world rbCall)
              (sepConjFor (sepConjFor code code)
                (sepConjFor (StackBelowFor M.world rb.sp stackAvail)
                  (sepConjFor (spec.pre rbCall) R)))) := by
            rw [← hdup]
      _ = sepConjFor
            (sepConjFor code
              (sepConjFor (regsOwnFor M.world rbCall)
                (sepConjFor (StackBelowFor M.world rbCall.sp stackAvail) (spec.pre rbCall))))
            (sepConjFor (codeAtFor M.world pc (leBytes32 word)) (sepConjFor code R)) := by
            change _ = sepConjFor
              (sepConjFor code
                (sepConjFor (regsOwnFor M.world rbCall)
                  (sepConjFor (StackBelowFor M.world rb.sp stackAvail) (spec.pre rbCall))))
              (sepConjFor (codeAtFor M.world pc (leBytes32 word)) (sepConjFor code R))
            ac_rfl
  refine SafeForHorizon.conseq hpre_call ?_
  refine SafeForHorizon.prepend_reaches hcall_reach fun pc' => ?_
  have hret1 :
      EntailsFor
        (sepConjFor
          (sepConjFor (pureFor M.world (pc' = rbCall.x30))
            (sepExistsFor fun rb' =>
              sepConjFor (pureFor M.world (CalleeSavedPreserved rbCall rb'))
                (sepConjFor (regsOwnFor M.world rb')
                  (sepConjFor (StackBelowFor M.world rbCall.sp stackAvail) (spec.post rbCall rb')))))
          (sepConjFor (codeAtFor M.world pc (leBytes32 word)) (sepConjFor code R)))
        (sepConjFor (pureFor M.world (pc' = rbCall.x30))
          (sepExistsFor fun rb' =>
            sepConjFor (pureFor M.world (CalleeSavedPreserved rbCall rb'))
              (sepConjFor (codeAtFor M.world pc (leBytes32 word))
                (sepConjFor code
                  (sepConjFor (regsOwnFor M.world rb')
                    (sepConjFor (StackBelowFor M.world rb.sp stackAvail)
                      (sepConjFor (spec.post rbCall rb') R))))))) := by
    rw [sepConjFor_assoc]
    refine sepConjFor_mono EntailsFor.rfl ?_
    refine (EntailsForCore.of_eq (sepExistsForCore_sepConj_left _ _)).trans ?_
    refine sepExistsFor_elim fun rb' => ?_
    have heq :
        sepConjFor
          (sepConjFor (pureFor M.world (CalleeSavedPreserved rbCall rb'))
            (sepConjFor (regsOwnFor M.world rb')
              (sepConjFor (StackBelowFor M.world rbCall.sp stackAvail) (spec.post rbCall rb'))))
          (sepConjFor (codeAtFor M.world pc (leBytes32 word)) (sepConjFor code R)) =
        sepConjFor (pureFor M.world (CalleeSavedPreserved rbCall rb'))
          (sepConjFor (codeAtFor M.world pc (leBytes32 word))
            (sepConjFor code
              (sepConjFor (regsOwnFor M.world rb')
                (sepConjFor (StackBelowFor M.world rb.sp stackAvail)
                  (sepConjFor (spec.post rbCall rb') R))))) := by
      change sepConjFor
          (sepConjFor (pureFor M.world (CalleeSavedPreserved rbCall rb'))
            (sepConjFor (regsOwnFor M.world rb')
              (sepConjFor (StackBelowFor M.world rb.sp stackAvail) (spec.post rbCall rb'))))
          (sepConjFor (codeAtFor M.world pc (leBytes32 word)) (sepConjFor code R)) = _
      ac_rfl
    refine (EntailsFor.of_eq heq).trans
      (sepExistsFor_intro (fun rb'' =>
        sepConjFor (pureFor M.world (CalleeSavedPreserved rbCall rb''))
          (sepConjFor (codeAtFor M.world pc (leBytes32 word))
            (sepConjFor code
              (sepConjFor (regsOwnFor M.world rb'')
                (sepConjFor (StackBelowFor M.world rb.sp stackAvail)
                  (sepConjFor (spec.post rbCall rb'') R)))))) rb')
  refine SafeForHorizon.conseq hret1 ?_
  refine SafeForHorizon.pure_pre fun hpc' => ?_
  have hpc'_eq : pc' = pc + 4#64 := hpc'
  subst hpc'_eq
  refine SafeForHorizon.exists_pre fun rb' => ?_
  refine SafeForHorizon.pure_pre fun hcs => ?_
  exact hcont rb' hcs

/-! ## 6. End-to-End Adequacy & Linux Instantiation Bridges -/

/-- End-to-end adequacy of `ReachesFor` from an initial `(rb0, code, os0)` configuration. -/
theorem ReachesFor.adequate_cpu_os {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {tr0 : List M.Event} {s0 : M.world.State}
    {pc0 : BitVec 64} {rb0 : MachineRegs} {codeAddr : BitVec 64} {codeBytes : List (BitVec 8)}
    {os0 : M.world.OsUR.Carrier} {P : SepPropFor M.world}
    (hrun : M.sem.isRunning s0)
    (hpc : (M.world.cpuOf s0).pc = pc0)
    (hpref : prefixOk tr0)
    (hinv : M.world.stateInv s0)
    (hrb : (M.world.cpuOf s0).regs = rb0)
    (hcode_len : codeBytes.length ≤ 2 ^ 64)
    (hcode : ∀ (i : Nat) (hi : i < codeBytes.length),
      (M.world.cpuOf s0).mem.perm (codeAddr + BitVec.ofNat 64 i) = some .rx ∧
      (M.world.cpuOf s0).mem.metaReadable (codeAddr + BitVec.ofNat 64 i) = true ∧
      (M.world.cpuOf s0).mem.read8 (codeAddr + BitVec.ofNat 64 i) = codeBytes[i]'hi)
    (hos : M.world.osRel s0 os0)
    (hpre : EntailsFor
      (sepConjFor (codeAtFor M.world codeAddr codeBytes)
        (sepConjFor (regsOwnFor M.world rb0) (osOwnFor M.world os0))) P)
    (hreach : ReachesFor M prefixOk onExit pc0 P (fun _ => pureFor M.world False)) :
    SafeRunUntil M prefixOk onExit (fun _ _ => False) tr0 s0 :=
  ReachesForCore.adequate_cpu_os hrun hpc hpref hinv hrb hcode_len hcode hos hpre hreach

/-- End-to-end reachability adequacy of `SafeForever` from an initial `(rb0, code, os0)` state:
    every state reachable from `(tr0, s0)` preserves `prefixOk` and never faults or gets stuck. -/
theorem SafeForever.adequate_reachable_cpu_os {M : MachineModel} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {tr0 tr' : List M.Event} {s0 s' : M.world.State}
    {pc0 : BitVec 64} {rb0 : MachineRegs} {codeAddr : BitVec 64} {codeBytes : List (BitVec 8)}
    {os0 : M.world.OsUR.Carrier} {P : SepPropFor M.world}
    (hrun : M.sem.isRunning s0)
    (hpc : (M.world.cpuOf s0).pc = pc0)
    (hpref : prefixOk tr0)
    (hinv : M.world.stateInv s0)
    (hrb : (M.world.cpuOf s0).regs = rb0)
    (hcode_len : codeBytes.length ≤ 2 ^ 64)
    (hcode : ∀ (i : Nat) (hi : i < codeBytes.length),
      (M.world.cpuOf s0).mem.perm (codeAddr + BitVec.ofNat 64 i) = some .rx ∧
      (M.world.cpuOf s0).mem.metaReadable (codeAddr + BitVec.ofNat 64 i) = true ∧
      (M.world.cpuOf s0).mem.read8 (codeAddr + BitVec.ofNat 64 i) = codeBytes[i]'hi)
    (hos : M.world.osRel s0 os0)
    (hpre : EntailsFor
      (sepConjFor (codeAtFor M.world codeAddr codeBytes)
        (sepConjFor (regsOwnFor M.world rb0) (osOwnFor M.world os0))) P)
    (hsafe : SafeForever M prefixOk onExit pc0 P)
    (hreach : Reachable M tr0 s0 tr' s') :
    prefixOk tr' ∧
      ((∃ out, M.sem.isTerminated s' out ∧ onExit out) ∨
       (M.sem.isRunning s' ∧ ∃ ev s'', M.sem.step s' ev s'')) :=
  SafeForeverForCore.adequate_reachable_cpu_os hrun hpc hpref hinv hrb hcode_len hcode hos hpre hsafe hreach

/-- Sealed Linux OS resource algebra (opaque to callers; zero `Iris` types exposed). -/
noncomputable def linuxOsURSealed : DiscreteUCMRA := linuxOsUR

/-- Sealed Linux `CpuView` projection. -/
def linuxCpuOfSealed (s : State) : CpuView LinuxVmMeta := linuxCpuView s

/-- Sealed Linux machine-state invariant (`UserVaMapped s.mem ∧ SigStateInv s`). -/
def linuxStateInvSealed (s : State) : Prop := linuxWorld.stateInv s

/-- Sealed Linux OS resource relation. -/
def linuxOsRelSealed (s : State) (o : linuxOsURSealed.Carrier) : Prop := linuxWorld.osRel s o

theorem linuxOsRelSealed_mono (s : State) (x y : linuxOsURSealed.Carrier)
    (h : linuxOsRelSealed s (linuxOsURSealed.op x y)) : linuxOsRelSealed s x :=
  linuxWorld.osRel_mono s x y h

theorem linuxOsRelSealed_valid (s : State) (x : linuxOsURSealed.Carrier)
    (h : linuxOsRelSealed s x) : linuxOsURSealed.Valid x :=
  linuxWorld.osRel_valid s x h

theorem linuxOsRelSealed_unit (s : State) : linuxOsRelSealed s linuxOsURSealed.unit :=
  linuxWorld.osRel_unit s

theorem linuxStateInvSealed_inhabited : ∃ s, linuxStateInvSealed s :=
  linuxWorld.stateInv_inhabited

/-- Sealed Linux user-space `WorldModel` exposing `State := Arm64.State` and `VmExt := LinuxVmMeta`
    with zero `Iris` in the public import cone. -/
@[expose] noncomputable def linuxWorldModel : WorldModel where
  State := State
  VmExt := LinuxVmMeta
  vmMeta := inferInstance
  OsUR := linuxOsURSealed
  cpuOf := linuxCpuOfSealed
  stateInv := linuxStateInvSealed
  osRel := linuxOsRelSealed
  osRel_mono := linuxOsRelSealed_mono
  osRel_valid := linuxOsRelSealed_valid
  osRel_unit := linuxOsRelSealed_unit
  stateInv_inhabited := linuxStateInvSealed_inhabited

set_option warn.classDefReducibility false in
/-- Sealed Linux `MachineSemantics` instance over `linuxWorldModel` (`Event := Empty`,
    `Outcome := ProcessOutcome`). -/
noncomputable def linuxMachineSemSealed : MachineSemantics linuxWorldModel Empty ProcessOutcome :=
  linuxMachineSem

/-- Sealed Linux user-space `MachineModel` exposing `world.State = State`, `Event = Empty`, and
    `Outcome = ProcessOutcome` with zero `Iris` types in the public import cone. -/
@[expose] noncomputable def linuxMachineModel : MachineModel where
  world := linuxWorldModel
  Event := Empty
  Outcome := ProcessOutcome
  sem := linuxMachineSemSealed

/-- Bridge from `linuxMachineModel` finite safety to trusted Linux `ProcessRunsTo`. -/
theorem linuxMachineModel_safeRunUntil_to_processRunsTo
    {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeRunUntil linuxMachineModel (fun _ => True) onExit (fun _ _ => False) [] s0) :
    ProcessRunsTo Program.pureMem s0 onExit :=
  linuxMachine_safeRunUntil_to_processRunsTo h

/-- Bridge from `linuxMachineModel` reactive safety to trusted Linux `ProcessPartialRunsTo`. -/
theorem linuxMachineModel_safeForever_to_processPartialRunsTo
    {onExit : ProcessOutcome → Prop} {s0 : State}
    (h : SafeForeverState linuxMachineModel (fun _ => True) onExit [] s0) :
    ProcessPartialRunsTo Program.pureMem s0 onExit :=
  linuxMachine_safeForever_to_processPartialRunsTo h

end AtomSep
