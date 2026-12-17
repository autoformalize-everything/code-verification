/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import AsmCore.Linux.Effects
public import ProofLib.Core.Dfrac
public import ProofLib.IPM.Core

/-!
# ISA-Agnostic Traced Weakest Preconditions, Mode Bundles, & Loop Combinators (`ProofLib.Effects.HoareCore`)

- **Layer / Role**: Untrusted ISA-agnostic verification infrastructure (`ProofLib:Effects`,
  zero ISA-specific imports).
- **Purpose**: Extracts the architecture-neutral effect-Hoare foundation parameterized by
  `EffHoareArch Prop_ Eff`:
  1. Structural `ExecAtEff` and `ReachesEff` rules derived solely from `IpmLogic` and
     `reachesEff_iff_execAtEff`.
  2. First-class weakest precondition `WpAtEffG` (`reachesEffG_iff_wpAtEffG`, `ElimBupd`
     integration with `ProofLib.IPM`) and single-destination `ReachesEffAtG`.
  3. Persistent mode context bundles (`ctModeCtxG`, `ctUnboundedCtxG`, `memOnlyCtxG`,
     `syscOnlyCtxG`) and view-shift entry lemmas (`enter_*G`).
  4. Compositional existential constant-time and additive memory-credit loop combinators
     (`ct_nat_loopG`, `mem_nat_loopG`, `ct_mem_nat_loopG`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open AsmCore AsmCore.Process AtomSep AtomSep.IPM

/-! ## 1. Architecture-Neutral Effect-Hoare Interface (`EffHoareArch`) -/

/-- Minimal architecture-neutral interface over an `IpmLogic Prop_` carrier and effect type `Eff`
    powering traced weakest preconditions (`WpAtEffG`), single-destination judgments
    (`ReachesEffAtG`), persistent mode bundles, and compositional loop combinators. -/
structure EffHoareArch (Prop_ : Type) (Eff : Type) where
  logic : IpmLogic Prop_
  /-- Continuation-passing traced execution anchor at `pc`. -/
  ExecAtEff : (ProcessOutcome → List Eff → Prop) → BitVec 64 → Prop_
  /-- Continuation-passing traced Hoare judgment from `pc` to post-PC predicate `post`. -/
  ReachesEff : (ProcessOutcome → List Eff → Prop) → BitVec 64 → Prop_ → (BitVec 64 → Prop_) → Prop
  /-- `ExecAtEff` absorbs basic updates (`|==>`). -/
  execAtEff_bupd : ∀ {onExit pc},
    logic.Entails (logic.bupd (ExecAtEff onExit pc)) (ExecAtEff onExit pc)
  /-- Characterization of `ReachesEff` in terms of `ExecAtEff`. -/
  reachesEff_iff_execAtEff : ∀ {onExit pc P post},
    ReachesEff onExit pc P post ↔
      logic.Entails
        (logic.sepConj P (logic.sepForallT fun pc' => logic.sepImp (post pc') (ExecAtEff onExit pc')))
        (ExecAtEff onExit pc)
  /-- Raw accumulated effect-trace ownership token. -/
  effectsOwn : List Eff → Prop_
  /-- Persistent token indicating the raw effect-trace channel is discarded. -/
  effectsIgnored : Prop_
  /-- Projected constant-time trace ownership token. -/
  ctTraceOwn : List Eff → Prop_
  /-- Persistent token indicating the constant-time trace channel is discarded. -/
  ctTraceIgnored : Prop_
  /-- Projected syscall-event trace ownership token. -/
  syscallTraceOwn : List SyscallEvent → Prop_
  /-- Persistent token indicating the syscall-trace channel is discarded. -/
  syscallTraceIgnored : Prop_
  /-- Architectural data-independent-timing mode flag ownership token. -/
  ditOwn : Dfrac → Bool → Prop_
  /-- Persistent upper cap `B` on total memory-access bytes. -/
  memBoundCap : Nat → Prop_
  /-- Spendable memory-access credits (`k` bytes). -/
  memCredits : Nat → Prop_
  /-- Persistent token granting unbounded memory-access credits. -/
  memCreditsUnbounded : Prop_
  /-- Receipt for `k` bytes of spent memory-access credits. -/
  memSpent : Nat → Prop_
  effectsIgnored_pers : logic.Persistent effectsIgnored
  ctTraceIgnored_pers : logic.Persistent ctTraceIgnored
  syscallTraceIgnored_pers : logic.Persistent syscallTraceIgnored
  memCreditsUnbounded_pers : logic.Persistent memCreditsUnbounded
  effectsOwn_discard : ∀ tr, logic.Entails (effectsOwn tr) (logic.bupd effectsIgnored)
  ctTraceOwn_discard : ∀ ct, logic.Entails (ctTraceOwn ct) (logic.bupd ctTraceIgnored)
  syscallTraceOwn_discard : ∀ st, logic.Entails (syscallTraceOwn st) (logic.bupd syscallTraceIgnored)
  memCredits_zero : memCredits 0 = logic.emp
  memCredits_add : ∀ a b, memCredits (a + b) = logic.sepConj (memCredits a) (memCredits b)
  memSpent_zero : memSpent 0 = logic.emp
  memSpent_add : ∀ a b, memSpent (a + b) = logic.sepConj (memSpent a) (memSpent b)

/-! ## 2. Structural `ExecAtEff` & `ReachesEff` Rules -/

section Structural

variable {Prop_ Eff : Type} {A : EffHoareArch Prop_ Eff}

theorem execAtEffG_bupd_left {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {P P' : Prop_} (hupd : A.logic.Entails P (A.logic.bupd P'))
    (h : A.logic.Entails P' (A.ExecAtEff onExit pc)) :
    A.logic.Entails P (A.ExecAtEff onExit pc) :=
  A.logic.entails_trans hupd (A.logic.entails_trans (A.logic.bupd_mono h) A.execAtEff_bupd)

theorem execAtEffG_pure_left {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {φ : Prop} {P : Prop_} (h : φ → A.logic.Entails P (A.ExecAtEff onExit pc)) :
    A.logic.Entails (A.logic.sepConj (A.logic.pure φ) P) (A.ExecAtEff onExit pc) :=
  A.logic.pure_sepConj_elim_left h

theorem execAtEffG_frame_drop {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    (R : Prop_) {P : Prop_} (h : A.logic.Entails P (A.ExecAtEff onExit pc)) :
    A.logic.Entails (A.logic.sepConj P R) (A.ExecAtEff onExit pc) :=
  A.logic.entails_trans (A.logic.sepConj_elim_left P R) h

theorem reachesEffG_refl {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64} {P : Prop_} :
    A.ReachesEff onExit pc P (fun pc' => A.logic.sepConj (A.logic.pure (pc' = pc)) P) := by
  letI : IpmLogic Prop_ := A.logic
  rw [A.reachesEff_iff_execAtEff]
  have h1 : A.logic.Entails
      (A.logic.sepConj P (A.logic.sepForallT fun pc' =>
        A.logic.sepImp (A.logic.sepConj (A.logic.pure (pc' = pc)) P) (A.ExecAtEff onExit pc')))
      (A.logic.sepConj (A.logic.sepConj (A.logic.pure (pc = pc)) P)
        (A.logic.sepImp (A.logic.sepConj (A.logic.pure (pc = pc)) P) (A.ExecAtEff onExit pc))) :=
    A.logic.sepConj_mono
      (A.logic.pure_sepConj_intro_left rfl (A.logic.entails_refl P))
      (A.logic.sepForallT_elim _ pc)
  exact A.logic.entails_trans h1 (IpmLogic.sepImp_mp_symm _ _)

theorem reachesEffG_conseq {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {P P' : Prop_} {Q Q' : BitVec 64 → Prop_}
    (hpre : A.logic.Entails P' P)
    (h : A.ReachesEff onExit pc P Q)
    (hpost : ∀ pc', A.logic.Entails (Q pc') (Q' pc')) :
    A.ReachesEff onExit pc P' Q' := by
  letI : IpmLogic Prop_ := A.logic
  rw [A.reachesEff_iff_execAtEff] at h ⊢
  have hcont : A.logic.Entails
      (A.logic.sepForallT fun pc' => A.logic.sepImp (Q' pc') (A.ExecAtEff onExit pc'))
      (A.logic.sepForallT fun pc' => A.logic.sepImp (Q pc') (A.ExecAtEff onExit pc')) :=
    A.logic.sepForallT_intro fun pc' =>
      A.logic.entails_trans (A.logic.sepForallT_elim _ pc')
        (IpmLogic.sepImp_mono (hpost pc') (A.logic.entails_refl _))
  exact A.logic.entails_trans (A.logic.sepConj_mono hpre hcont) h

theorem reachesEffG_frame {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {P : Prop_} {Q : BitVec 64 → Prop_} (R : Prop_)
    (h : A.ReachesEff onExit pc P Q) :
    A.ReachesEff onExit pc (A.logic.sepConj P R) (fun pc' => A.logic.sepConj (Q pc') R) := by
  letI : IpmLogic Prop_ := A.logic
  rw [A.reachesEff_iff_execAtEff] at h ⊢
  have hcont : A.logic.Entails
      (A.logic.sepConj R (A.logic.sepForallT fun pc' =>
        A.logic.sepImp (A.logic.sepConj (Q pc') R) (A.ExecAtEff onExit pc')))
      (A.logic.sepForallT fun pc' => A.logic.sepImp (Q pc') (A.ExecAtEff onExit pc')) := by
    apply A.logic.sepForallT_intro; intro pc'
    apply A.logic.sepImp_intro
    rw [A.logic.sepConj_assoc, A.logic.sepConj_comm _ (Q pc'), ← A.logic.sepConj_assoc]
    have h1 := IpmLogic.sepConj_mono_right (A.logic.sepConj R (Q pc'))
      (A.logic.sepForallT_elim
        (fun pc' => A.logic.sepImp (A.logic.sepConj (Q pc') R) (A.ExecAtEff onExit pc')) pc')
    rw [A.logic.sepConj_comm R (Q pc')] at h1
    exact A.logic.entails_trans (by rw [A.logic.sepConj_comm R (Q pc')]; exact h1)
      (IpmLogic.sepImp_mp_symm _ _)
  rw [A.logic.sepConj_assoc]
  exact A.logic.entails_trans (IpmLogic.sepConj_mono_right P hcont) h

theorem reachesEffG_to_exec {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {P : Prop_} {Q : BitVec 64 → Prop_}
    (h : A.ReachesEff onExit pc P Q)
    (hcont : ∀ pc', A.logic.Entails (Q pc') (A.ExecAtEff onExit pc')) :
    A.logic.Entails P (A.ExecAtEff onExit pc) := by
  letI : IpmLogic Prop_ := A.logic
  rw [A.reachesEff_iff_execAtEff] at h
  have hk : A.logic.Entails A.logic.emp
      (A.logic.sepForallT fun pc' => A.logic.sepImp (Q pc') (A.ExecAtEff onExit pc')) := by
    apply A.logic.sepForallT_intro; intro pc'
    apply A.logic.sepImp_intro
    rw [A.logic.emp_sepConj]
    exact hcont pc'
  rw [← IpmLogic.sepConj_emp P]
  exact A.logic.entails_trans (IpmLogic.sepConj_mono_right P hk) h

theorem reachesEffG_bind {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {P : Prop_} {mid Q : BitVec 64 → Prop_}
    (h1 : A.ReachesEff onExit pc P mid)
    (h2 : ∀ pc', A.ReachesEff onExit pc' (mid pc') Q) :
    A.ReachesEff onExit pc P Q := by
  letI : IpmLogic Prop_ := A.logic
  rw [A.reachesEff_iff_execAtEff] at h1 ⊢
  have hk : A.logic.Entails
      (A.logic.sepForallT fun pc' => A.logic.sepImp (Q pc') (A.ExecAtEff onExit pc'))
      (A.logic.sepForallT fun pc' => A.logic.sepImp (mid pc') (A.ExecAtEff onExit pc')) := by
    apply A.logic.sepForallT_intro; intro pc'
    apply A.logic.sepImp_intro
    rw [A.logic.sepConj_comm]
    exact (A.reachesEff_iff_execAtEff.mp (h2 pc'))
  exact A.logic.entails_trans (IpmLogic.sepConj_mono_right P hk) h1

theorem reachesEffG_bind_at {onExit : ProcessOutcome → List Eff → Prop} {pc pc1 : BitVec 64}
    {P Q : Prop_} {R : BitVec 64 → Prop_}
    (h1 : A.ReachesEff onExit pc P (fun pc' => A.logic.sepConj (A.logic.pure (pc' = pc1)) Q))
    (h2 : A.ReachesEff onExit pc1 Q R) :
    A.ReachesEff onExit pc P R := by
  refine reachesEffG_bind h1 fun pc' => ?_
  rw [A.reachesEff_iff_execAtEff]
  rw [A.logic.sepConj_assoc]
  refine A.logic.pure_sepConj_elim_left fun hpc => ?_
  subst hpc
  exact A.reachesEff_iff_execAtEff.mp h2

theorem reachesEffG_bupd_left {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {P P' : Prop_} {Q : BitVec 64 → Prop_}
    (hupd : A.logic.Entails P (A.logic.bupd P'))
    (h : A.ReachesEff onExit pc P' Q) :
    A.ReachesEff onExit pc P Q := by
  letI : IpmLogic Prop_ := A.logic
  rw [A.reachesEff_iff_execAtEff] at h ⊢
  exact execAtEffG_bupd_left
    (A.logic.entails_trans (IpmLogic.sepConj_mono_left _ hupd) (A.logic.bupd_frame_r _ _)) h

theorem reachesEffG_pure_left {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {φ : Prop} {P : Prop_} {Q : BitVec 64 → Prop_}
    (h : φ → A.ReachesEff onExit pc P Q) :
    A.ReachesEff onExit pc (A.logic.sepConj (A.logic.pure φ) P) Q := by
  rw [A.reachesEff_iff_execAtEff, A.logic.sepConj_assoc]
  exact A.logic.pure_sepConj_elim_left fun hφ => A.reachesEff_iff_execAtEff.mp (h hφ)

theorem reachesEffG_existsT_left {α : Type} {onExit : ProcessOutcome → List Eff → Prop}
    {pc : BitVec 64} {Φ : α → Prop_} {Q : BitVec 64 → Prop_}
    (h : ∀ x, A.ReachesEff onExit pc (Φ x) Q) :
    A.ReachesEff onExit pc (A.logic.sepExistsT Φ) Q := by
  rw [A.reachesEff_iff_execAtEff, A.logic.sepExistsT_sepConj_left]
  exact A.logic.sepExistsT_elim fun x => A.reachesEff_iff_execAtEff.mp (h x)

/-- Universe-polymorphic existential-left rule for `ReachesEff` over any existential combinator `ex`
    satisfying `ex_sepConj_left` and `ex_elim`. -/
theorem reachesEffG_exists_left_poly {α : Sort _} (ex : (α → Prop_) → Prop_)
    (hex_sep : ∀ (Φ : α → Prop_) (R : Prop_),
      A.logic.sepConj (ex Φ) R = ex (fun x => A.logic.sepConj (Φ x) R))
    (hex_elim : ∀ {Φ : α → Prop_} {R : Prop_},
      (∀ x, A.logic.Entails (Φ x) R) → A.logic.Entails (ex Φ) R)
    {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {Φ : α → Prop_} {Q : BitVec 64 → Prop_}
    (h : ∀ x, A.ReachesEff onExit pc (Φ x) Q) :
    A.ReachesEff onExit pc (ex Φ) Q := by
  rw [A.reachesEff_iff_execAtEff, hex_sep]
  exact hex_elim fun x => A.reachesEff_iff_execAtEff.mp (h x)

end Structural

/-! ## 3. Weakest Precondition `WpAtEffG`, IPM Integration, & `ReachesEffAtG` -/

/-- Architecture-neutral first-class weakest precondition for traced execution (`ExecAtEff`). -/
@[expose] def WpAtEffG {Prop_ Eff : Type} (A : EffHoareArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (pc : BitVec 64)
    (Q : BitVec 64 → Prop_) : Prop_ :=
  A.logic.sepImp
    (A.logic.sepForallT fun pc' => A.logic.sepImp (Q pc') (A.ExecAtEff onExit pc'))
    (A.ExecAtEff onExit pc)

section WpAtEffSection

variable {Prop_ Eff : Type} {A : EffHoareArch Prop_ Eff}

theorem reachesEffG_iff_wpAtEffG {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {P : Prop_} {Q : BitVec 64 → Prop_} :
    A.ReachesEff onExit pc P Q ↔ A.logic.Entails P (WpAtEffG A onExit pc Q) := by
  rw [A.reachesEff_iff_execAtEff]
  unfold WpAtEffG
  exact ⟨A.logic.sepImp_intro, A.logic.sepImp_elim⟩

theorem wpAtEffG_of_reachesEffG {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {P : Prop_} {Q : BitVec 64 → Prop_} (h : A.ReachesEff onExit pc P Q) :
    A.logic.Entails P (WpAtEffG A onExit pc Q) :=
  reachesEffG_iff_wpAtEffG.mp h

theorem reachesEffG_of_wpAtEffG {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {P : Prop_} {Q : BitVec 64 → Prop_} (h : A.logic.Entails P (WpAtEffG A onExit pc Q)) :
    A.ReachesEff onExit pc P Q :=
  reachesEffG_iff_wpAtEffG.mpr h

instance instElimBupdExecAtEffG (A : EffHoareArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (pc : BitVec 64) :
    @ElimBupd Prop_ A.logic (A.ExecAtEff onExit pc) :=
  @ElimBupd.mk Prop_ A.logic (A.ExecAtEff onExit pc) A.execAtEff_bupd

instance instElimBupdWpAtEffG (A : EffHoareArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (pc : BitVec 64) (Q : BitVec 64 → Prop_) :
    @ElimBupd Prop_ A.logic (WpAtEffG A onExit pc Q) := by
  letI : IpmLogic Prop_ := A.logic
  unfold WpAtEffG
  exact @instElimBupdSepImp Prop_ A.logic _ _ (instElimBupdExecAtEffG A onExit pc)

theorem wpAtEffG_mono {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {Q1 Q2 : BitVec 64 → Prop_} (h : ∀ pc', A.logic.Entails (Q1 pc') (Q2 pc')) :
    A.logic.Entails (WpAtEffG A onExit pc Q1) (WpAtEffG A onExit pc Q2) :=
  wpAtEffG_of_reachesEffG
    (reachesEffG_conseq (A.logic.entails_refl _)
      (reachesEffG_of_wpAtEffG (A.logic.entails_refl _)) h)

theorem wpAtEffG_frame {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {Q : BitVec 64 → Prop_} (R : Prop_) :
    A.logic.Entails
      (A.logic.sepConj (WpAtEffG A onExit pc Q) R)
      (WpAtEffG A onExit pc (fun pc' => A.logic.sepConj (Q pc') R)) :=
  wpAtEffG_of_reachesEffG
    (reachesEffG_frame R (reachesEffG_of_wpAtEffG (A.logic.entails_refl _)))

theorem wpAtEffG_bind {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {mid Q : BitVec 64 → Prop_} :
    A.logic.Entails
      (A.logic.sepConj (WpAtEffG A onExit pc mid)
        (A.logic.sepForallT fun pc' => A.logic.sepImp (mid pc') (WpAtEffG A onExit pc' Q)))
      (WpAtEffG A onExit pc Q) := by
  letI : IpmLogic Prop_ := A.logic
  refine wpAtEffG_of_reachesEffG ?_
  refine reachesEffG_bind
    (reachesEffG_frame _ (reachesEffG_of_wpAtEffG (A.logic.entails_refl _))) fun pc' => ?_
  refine reachesEffG_of_wpAtEffG ?_
  refine A.logic.entails_trans (IpmLogic.entails_of_eq (A.logic.sepConj_comm (mid pc') _)) ?_
  exact A.logic.entails_trans
    (IpmLogic.sepConj_mono_left _ (A.logic.sepForallT_elim _ pc'))
    (A.logic.sepImp_elim (A.logic.entails_refl _))

theorem wpAtEffG_to_exec {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64}
    {P : Prop_} {Q : BitVec 64 → Prop_}
    (hwp : A.logic.Entails P (WpAtEffG A onExit pc Q))
    (hcont : ∀ pc', A.logic.Entails (Q pc') (A.ExecAtEff onExit pc')) :
    A.logic.Entails P (A.ExecAtEff onExit pc) :=
  reachesEffG_to_exec (reachesEffG_of_wpAtEffG hwp) hcont

end WpAtEffSection

/-- Architecture-neutral single-destination shorthand for `A.ReachesEff`. -/
@[expose] def ReachesEffAtG {Prop_ Eff : Type} (A : EffHoareArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop)
    (pc : BitVec 64) (P : Prop_) (nextPc : BitVec 64) (Q : Prop_) : Prop :=
  A.ReachesEff onExit pc P (fun pc' => A.logic.sepConj (A.logic.pure (pc' = nextPc)) Q)

namespace ReachesEffAtG

variable {Prop_ Eff : Type} {A : EffHoareArch Prop_ Eff}

theorem refl {onExit : ProcessOutcome → List Eff → Prop} {pc : BitVec 64} {P : Prop_} :
    ReachesEffAtG A onExit pc P pc P :=
  reachesEffG_refl

theorem conseq {onExit : ProcessOutcome → List Eff → Prop} {pc nextPc : BitVec 64}
    {P P' Q Q' : Prop_}
    (hpre : A.logic.Entails P' P)
    (h : ReachesEffAtG A onExit pc P nextPc Q)
    (hpost : A.logic.Entails Q Q') :
    ReachesEffAtG A onExit pc P' nextPc Q' := by
  letI : IpmLogic Prop_ := A.logic
  exact reachesEffG_conseq hpre h (fun _ => IpmLogic.sepConj_mono_right _ hpost)

theorem frame {onExit : ProcessOutcome → List Eff → Prop} {pc nextPc : BitVec 64}
    {P Q : Prop_} (R : Prop_) (h : ReachesEffAtG A onExit pc P nextPc Q) :
    ReachesEffAtG A onExit pc (A.logic.sepConj P R) nextPc (A.logic.sepConj Q R) :=
  reachesEffG_conseq (A.logic.entails_refl _) (reachesEffG_frame R h) (fun _ => by
    rw [A.logic.sepConj_assoc]
    exact A.logic.entails_refl _)

theorem bind {onExit : ProcessOutcome → List Eff → Prop} {pc pc1 pc2 : BitVec 64}
    {P Q R : Prop_}
    (h1 : ReachesEffAtG A onExit pc P pc1 Q) (h2 : ReachesEffAtG A onExit pc1 Q pc2 R) :
    ReachesEffAtG A onExit pc P pc2 R :=
  reachesEffG_bind_at h1 h2

theorem to_exec {onExit : ProcessOutcome → List Eff → Prop} {pc nextPc : BitVec 64}
    {P Q : Prop_} (h : ReachesEffAtG A onExit pc P nextPc Q)
    (hcont : A.logic.Entails Q (A.ExecAtEff onExit nextPc)) :
    A.logic.Entails P (A.ExecAtEff onExit pc) :=
  reachesEffG_to_exec h (fun _ => execAtEffG_pure_left fun hpc => hpc ▸ hcont)

theorem bupd_left {onExit : ProcessOutcome → List Eff → Prop} {pc nextPc : BitVec 64}
    {P P' Q : Prop_}
    (hupd : A.logic.Entails P (A.logic.bupd P'))
    (h : ReachesEffAtG A onExit pc P' nextPc Q) :
    ReachesEffAtG A onExit pc P nextPc Q :=
  reachesEffG_bupd_left hupd h

theorem pure_left {onExit : ProcessOutcome → List Eff → Prop} {pc nextPc : BitVec 64}
    {φ : Prop} {P Q : Prop_}
    (h : φ → ReachesEffAtG A onExit pc P nextPc Q) :
    ReachesEffAtG A onExit pc (A.logic.sepConj (A.logic.pure φ) P) nextPc Q :=
  reachesEffG_pure_left h

theorem existsT_left {α : Type} {onExit : ProcessOutcome → List Eff → Prop}
    {pc nextPc : BitVec 64} {Φ : α → Prop_} {Q : Prop_}
    (h : ∀ x, ReachesEffAtG A onExit pc (Φ x) nextPc Q) :
    ReachesEffAtG A onExit pc (A.logic.sepExistsT Φ) nextPc Q :=
  reachesEffG_existsT_left h

theorem exists_left_poly {α : Sort _} (ex : (α → Prop_) → Prop_)
    (hex_sep : ∀ (Φ : α → Prop_) (R : Prop_),
      A.logic.sepConj (ex Φ) R = ex (fun x => A.logic.sepConj (Φ x) R))
    (hex_elim : ∀ {Φ : α → Prop_} {R : Prop_},
      (∀ x, A.logic.Entails (Φ x) R) → A.logic.Entails (ex Φ) R)
    {onExit : ProcessOutcome → List Eff → Prop} {pc nextPc : BitVec 64}
    {Φ : α → Prop_} {Q : Prop_}
    (h : ∀ x, ReachesEffAtG A onExit pc (Φ x) nextPc Q) :
    ReachesEffAtG A onExit pc (ex Φ) nextPc Q :=
  reachesEffG_exists_left_poly ex hex_sep hex_elim h

end ReachesEffAtG

/-! ## 4. Persistent Mode Context Bundles -/

/-- Persistent context for constant-time + memory-access-bounded proofs
    (raw trace and syscall trace discarded; `ctTraceOwn` and `memCredits`/`memSpent` active). -/
@[expose] def ctModeCtxG {Prop_ Eff : Type} (A : EffHoareArch Prop_ Eff) : Prop_ :=
  A.logic.sepConj A.effectsIgnored A.syscallTraceIgnored

/-- Persistent context for constant-time-only proofs (unbounded memory access). -/
@[expose] def ctUnboundedCtxG {Prop_ Eff : Type} (A : EffHoareArch Prop_ Eff) : Prop_ :=
  A.logic.sepConj A.effectsIgnored (A.logic.sepConj A.syscallTraceIgnored A.memCreditsUnbounded)

/-- Persistent context for memory-access-bound-only proofs (raw, CT, and syscall channels discarded;
    no `ditOwn` needed). -/
@[expose] def memOnlyCtxG {Prop_ Eff : Type} (A : EffHoareArch Prop_ Eff) : Prop_ :=
  A.logic.sepConj A.effectsIgnored (A.logic.sepConj A.ctTraceIgnored A.syscallTraceIgnored)

/-- Persistent context for syscall-equivalence proofs (raw and CT channels discarded, memory
    credits unbounded; `syscallTraceOwn` frames automatically across non-syscall instructions). -/
@[expose] def syscOnlyCtxG {Prop_ Eff : Type} (A : EffHoareArch Prop_ Eff) : Prop_ :=
  A.logic.sepConj A.effectsIgnored (A.logic.sepConj A.ctTraceIgnored A.memCreditsUnbounded)

section ModeBundles

variable {Prop_ Eff : Type} (A : EffHoareArch Prop_ Eff)

private theorem persistent_sepConjG {P Q : Prop_}
    (hP : A.logic.Persistent P) (hQ : A.logic.Persistent Q) :
    A.logic.Persistent (A.logic.sepConj P Q) :=
  A.logic.persistent_of_pers_eq _ (by
    rw [A.logic.pers_sepConj, A.logic.pers_eq_self P hP, A.logic.pers_eq_self Q hQ])

theorem ctModeCtxG_pers : A.logic.Persistent (ctModeCtxG A) :=
  persistent_sepConjG A A.effectsIgnored_pers A.syscallTraceIgnored_pers

theorem ctUnboundedCtxG_pers : A.logic.Persistent (ctUnboundedCtxG A) :=
  persistent_sepConjG A A.effectsIgnored_pers
    (persistent_sepConjG A A.syscallTraceIgnored_pers A.memCreditsUnbounded_pers)

theorem memOnlyCtxG_pers : A.logic.Persistent (memOnlyCtxG A) :=
  persistent_sepConjG A A.effectsIgnored_pers
    (persistent_sepConjG A A.ctTraceIgnored_pers A.syscallTraceIgnored_pers)

theorem syscOnlyCtxG_pers : A.logic.Persistent (syscOnlyCtxG A) :=
  persistent_sepConjG A A.effectsIgnored_pers
    (persistent_sepConjG A A.ctTraceIgnored_pers A.memCreditsUnbounded_pers)

instance instIsPersistentCtModeCtxG :
    @IsPersistent Prop_ A.logic (ctModeCtxG A) :=
  @IsPersistent.mk Prop_ A.logic (ctModeCtxG A) (ctModeCtxG_pers A)

instance instIsPersistentCtUnboundedCtxG :
    @IsPersistent Prop_ A.logic (ctUnboundedCtxG A) :=
  @IsPersistent.mk Prop_ A.logic (ctUnboundedCtxG A) (ctUnboundedCtxG_pers A)

instance instIsPersistentMemOnlyCtxG :
    @IsPersistent Prop_ A.logic (memOnlyCtxG A) :=
  @IsPersistent.mk Prop_ A.logic (memOnlyCtxG A) (memOnlyCtxG_pers A)

instance instIsPersistentSyscOnlyCtxG :
    @IsPersistent Prop_ A.logic (syscOnlyCtxG A) :=
  @IsPersistent.mk Prop_ A.logic (syscOnlyCtxG A) (syscOnlyCtxG_pers A)

/-- Enter `ctModeCtxG` from the initial adequacy bundle (discarding `effectsOwn []` and
    `syscallTraceOwn []`). -/
theorem enter_ctModeCtxG {B : Nat} :
    A.logic.Entails
      (A.logic.sepConj (A.effectsOwn [])
        (A.logic.sepConj (A.ctTraceOwn [])
          (A.logic.sepConj (A.syscallTraceOwn [])
            (A.logic.sepConj (A.ditOwn .full false)
              (A.logic.sepConj (A.memBoundCap B) (A.memCredits B))))))
      (A.logic.bupd
        (A.logic.sepConj (ctModeCtxG A)
          (A.logic.sepConj (A.ctTraceOwn [])
            (A.logic.sepConj (A.ditOwn .full false)
              (A.logic.sepConj (A.memBoundCap B) (A.memCredits B)))))) := by
  letI : IpmLogic Prop_ := A.logic
  have h1 : A.logic.Entails
      (A.logic.sepConj (A.effectsOwn []) (A.syscallTraceOwn []))
      (A.logic.bupd (ctModeCtxG A)) :=
    A.logic.entails_trans
      (A.logic.sepConj_mono (A.effectsOwn_discard []) (A.syscallTraceOwn_discard []))
      (A.logic.bupd_sepConj _ _)
  have hrearr1 :
      A.logic.Entails
        (A.logic.sepConj (A.effectsOwn [])
          (A.logic.sepConj (A.ctTraceOwn [])
            (A.logic.sepConj (A.syscallTraceOwn [])
              (A.logic.sepConj (A.ditOwn .full false)
                (A.logic.sepConj (A.memBoundCap B) (A.memCredits B))))))
        (A.logic.sepConj
          (A.logic.sepConj (A.effectsOwn []) (A.syscallTraceOwn []))
          (A.logic.sepConj (A.ctTraceOwn [])
            (A.logic.sepConj (A.ditOwn .full false)
              (A.logic.sepConj (A.memBoundCap B) (A.memCredits B))))) := by
    refine IpmLogic.entails_of_eq ?_
    rw [A.logic.sepConj_comm (A.ctTraceOwn []) _, ← A.logic.sepConj_assoc, ← A.logic.sepConj_assoc,
      A.logic.sepConj_assoc (A.logic.sepConj (A.effectsOwn []) (A.syscallTraceOwn [])),
      A.logic.sepConj_comm
        (A.logic.sepConj (A.ditOwn .full false) (A.logic.sepConj (A.memBoundCap B) (A.memCredits B)))
        (A.ctTraceOwn [])]
  exact A.logic.entails_trans hrearr1
    (A.logic.entails_trans (IpmLogic.sepConj_mono_left _ h1) (A.logic.bupd_frame_r _ _))

/-- Enter `ctUnboundedCtxG` from the initial unbounded adequacy bundle. -/
theorem enter_ctUnboundedCtxG :
    A.logic.Entails
      (A.logic.sepConj (A.effectsOwn [])
        (A.logic.sepConj (A.ctTraceOwn [])
          (A.logic.sepConj (A.syscallTraceOwn [])
            (A.logic.sepConj (A.ditOwn .full false) A.memCreditsUnbounded))))
      (A.logic.bupd
        (A.logic.sepConj (ctUnboundedCtxG A)
          (A.logic.sepConj (A.ctTraceOwn []) (A.ditOwn .full false)))) := by
  letI : IpmLogic Prop_ := A.logic
  have h1 : A.logic.Entails
      (A.logic.sepConj (A.effectsOwn []) (A.syscallTraceOwn []))
      (A.logic.bupd (A.logic.sepConj A.effectsIgnored A.syscallTraceIgnored)) :=
    A.logic.entails_trans
      (A.logic.sepConj_mono (A.effectsOwn_discard []) (A.syscallTraceOwn_discard []))
      (A.logic.bupd_sepConj _ _)
  have hrearr1 :
      A.logic.Entails
        (A.logic.sepConj (A.effectsOwn [])
          (A.logic.sepConj (A.ctTraceOwn [])
            (A.logic.sepConj (A.syscallTraceOwn [])
              (A.logic.sepConj (A.ditOwn .full false) A.memCreditsUnbounded))))
        (A.logic.sepConj
          (A.logic.sepConj (A.effectsOwn []) (A.syscallTraceOwn []))
          (A.logic.sepConj A.memCreditsUnbounded
            (A.logic.sepConj (A.ctTraceOwn []) (A.ditOwn .full false)))) := by
    refine IpmLogic.entails_of_eq ?_
    rw [A.logic.sepConj_comm (A.ctTraceOwn []) _, ← A.logic.sepConj_assoc, ← A.logic.sepConj_assoc,
      A.logic.sepConj_assoc (A.logic.sepConj (A.effectsOwn []) (A.syscallTraceOwn [])),
      A.logic.sepConj_comm (A.ditOwn .full false) A.memCreditsUnbounded,
      A.logic.sepConj_assoc A.memCreditsUnbounded (A.ditOwn .full false) (A.ctTraceOwn []),
      A.logic.sepConj_comm (A.ditOwn .full false) (A.ctTraceOwn [])]
  refine A.logic.entails_trans hrearr1
    (A.logic.entails_trans (IpmLogic.sepConj_mono_left _ h1)
      (A.logic.entails_trans (A.logic.bupd_frame_r _ _) (A.logic.bupd_mono ?_)))
  unfold ctUnboundedCtxG
  exact IpmLogic.entails_of_eq (by simp only [A.logic.sepConj_assoc])

/-- Enter `memOnlyCtxG` from the initial budgeted adequacy bundle (discarding `effectsOwn []`,
    `ctTraceOwn []`, `syscallTraceOwn []`, and dropping `ditOwn`). -/
theorem enter_memOnlyCtxG {B : Nat} :
    A.logic.Entails
      (A.logic.sepConj (A.effectsOwn [])
        (A.logic.sepConj (A.ctTraceOwn [])
          (A.logic.sepConj (A.syscallTraceOwn [])
            (A.logic.sepConj (A.ditOwn .full false)
              (A.logic.sepConj (A.memBoundCap B) (A.memCredits B))))))
      (A.logic.bupd
        (A.logic.sepConj (memOnlyCtxG A)
          (A.logic.sepConj (A.memBoundCap B) (A.memCredits B)))) := by
  letI : IpmLogic Prop_ := A.logic
  have h1 : A.logic.Entails
      (A.logic.sepConj (A.effectsOwn [])
        (A.logic.sepConj (A.ctTraceOwn []) (A.syscallTraceOwn [])))
      (A.logic.bupd (memOnlyCtxG A)) :=
    A.logic.entails_trans
      (A.logic.sepConj_mono (A.effectsOwn_discard [])
        (A.logic.entails_trans
          (A.logic.sepConj_mono (A.ctTraceOwn_discard []) (A.syscallTraceOwn_discard []))
          (A.logic.bupd_sepConj _ _)))
      (A.logic.bupd_sepConj _ _)
  have hdrop :
      A.logic.Entails
        (A.logic.sepConj (A.effectsOwn [])
          (A.logic.sepConj (A.ctTraceOwn [])
            (A.logic.sepConj (A.syscallTraceOwn [])
              (A.logic.sepConj (A.ditOwn .full false)
                (A.logic.sepConj (A.memBoundCap B) (A.memCredits B))))))
        (A.logic.sepConj
          (A.logic.sepConj (A.effectsOwn [])
            (A.logic.sepConj (A.ctTraceOwn []) (A.syscallTraceOwn [])))
          (A.logic.sepConj (A.memBoundCap B) (A.memCredits B))) := by
    refine A.logic.entails_trans
      (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
        (IpmLogic.sepConj_elim_right (A.ditOwn .full false) _)))) ?_
    exact IpmLogic.entails_of_eq (by simp only [A.logic.sepConj_assoc])
  exact A.logic.entails_trans hdrop
    (A.logic.entails_trans (IpmLogic.sepConj_mono_left _ h1) (A.logic.bupd_frame_r _ _))

/-- Enter `syscOnlyCtxG` from the initial unbounded adequacy bundle (discarding `effectsOwn []`
    and `ctTraceOwn []`, dropping `ditOwn`, and keeping `syscallTraceOwn []`). -/
theorem enter_syscOnlyCtxG :
    A.logic.Entails
      (A.logic.sepConj (A.effectsOwn [])
        (A.logic.sepConj (A.ctTraceOwn [])
          (A.logic.sepConj (A.syscallTraceOwn [])
            (A.logic.sepConj (A.ditOwn .full false) A.memCreditsUnbounded))))
      (A.logic.bupd (A.logic.sepConj (syscOnlyCtxG A) (A.syscallTraceOwn []))) := by
  letI : IpmLogic Prop_ := A.logic
  have h1 : A.logic.Entails
      (A.logic.sepConj (A.effectsOwn []) (A.ctTraceOwn []))
      (A.logic.bupd (A.logic.sepConj A.effectsIgnored A.ctTraceIgnored)) :=
    A.logic.entails_trans
      (A.logic.sepConj_mono (A.effectsOwn_discard []) (A.ctTraceOwn_discard []))
      (A.logic.bupd_sepConj _ _)
  have hdrop :
      A.logic.Entails
        (A.logic.sepConj (A.effectsOwn [])
          (A.logic.sepConj (A.ctTraceOwn [])
            (A.logic.sepConj (A.syscallTraceOwn [])
              (A.logic.sepConj (A.ditOwn .full false) A.memCreditsUnbounded))))
        (A.logic.sepConj
          (A.logic.sepConj (A.effectsOwn []) (A.ctTraceOwn []))
          (A.logic.sepConj A.memCreditsUnbounded (A.syscallTraceOwn []))) := by
    refine A.logic.entails_trans
      (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
        (IpmLogic.sepConj_elim_right (A.ditOwn .full false) A.memCreditsUnbounded)))) ?_
    exact IpmLogic.entails_of_eq (by
      simp only [A.logic.sepConj_assoc]
      rw [A.logic.sepConj_comm (A.syscallTraceOwn []) A.memCreditsUnbounded])
  refine A.logic.entails_trans hdrop
    (A.logic.entails_trans (IpmLogic.sepConj_mono_left _ h1)
      (A.logic.entails_trans (A.logic.bupd_frame_r _ _) (A.logic.bupd_mono ?_)))
  unfold syscOnlyCtxG
  exact IpmLogic.entails_of_eq (by simp only [A.logic.sepConj_assoc])

end ModeBundles

/-! ## 5. Compositional Loop Combinators (`ct_nat_loopG`, `mem_nat_loopG`, `ct_mem_nat_loopG`) -/

section Loops

variable {Prop_ Eff : Type} {A : EffHoareArch Prop_ Eff}

/-- Existential constant-time `Nat` loop combinator: if each iteration `i < n` executes from `pc`
    back to `pc` while advancing `A.ctTraceOwn ct0` by a secret-independent `ctStep i`, then `n`
    iterations advance `A.ctTraceOwn ct0` by a single existential public trace `ctDelta`. -/
theorem ct_nat_loopG {Sec : Type} {onExit : ProcessOutcome → List Eff → Prop}
    {pc : BitVec 64} (n : Nat)
    (inv : Nat → Sec → Prop_)
    (stepSec : Nat → Sec → Sec)
    (hstep : ∀ i : Nat, i < n →
      ∃ ctStep : List Eff, ∀ (sec : Sec) (ct0 : List Eff),
        ReachesEffAtG A onExit pc
          (A.logic.sepConj (inv i sec) (A.ctTraceOwn ct0))
          pc
          (A.logic.sepConj (inv (i + 1) (stepSec i sec)) (A.ctTraceOwn (ct0 ++ ctStep)))) :
    ∃ ctDelta : List Eff, ∀ (sec0 : Sec) (ct0 : List Eff),
      ReachesEffAtG A onExit pc
        (A.logic.sepConj (inv 0 sec0) (A.ctTraceOwn ct0))
        pc
        (A.logic.sepConj (inv n ((List.range n).foldl (fun s i => stepSec i s) sec0))
          (A.ctTraceOwn (ct0 ++ ctDelta))) := by
  suffices h : ∀ k (hk : k ≤ n),
      ∃ ctDelta : List Eff, ∀ (sec0 : Sec) (ct0 : List Eff),
        ReachesEffAtG A onExit pc
          (A.logic.sepConj (inv 0 sec0) (A.ctTraceOwn ct0))
          pc
          (A.logic.sepConj (inv k ((List.range k).foldl (fun s i => stepSec i s) sec0))
            (A.ctTraceOwn (ct0 ++ ctDelta))) by
    exact h n (Nat.le_refl n)
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], fun sec0 ct0 => ?_⟩
    simpa using ReachesEffAtG.refl (A := A) (onExit := onExit) (pc := pc)
      (P := A.logic.sepConj (inv 0 sec0) (A.ctTraceOwn ct0))
  | succ k ih =>
    intro hle
    obtain ⟨ctPrev, hprev⟩ := ih (by omega)
    obtain ⟨ctOne, hone⟩ := hstep k (by omega)
    refine ⟨ctPrev ++ ctOne, fun sec0 ct0 => ?_⟩
    have h1 := hprev sec0 ct0
    have h2 := hone ((List.range k).foldl (fun s i => stepSec i s) sec0) (ct0 ++ ctPrev)
    have hfold : (List.range (k + 1)).foldl (fun s i => stepSec i s) sec0 =
        stepSec k ((List.range k).foldl (fun s i => stepSec i s) sec0) := by
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [hfold, ← List.append_assoc]
    exact ReachesEffAtG.bind h1 h2

/-- Additive memory-credit `Nat` loop combinator: if each iteration `i < n` spends `cost` memory
    credits and produces `A.memSpent cost`, then `n` iterations spend `A.memCredits (n * cost)` and
    produce `A.memSpent (n * cost)`. -/
theorem mem_nat_loopG {onExit : ProcessOutcome → List Eff → Prop}
    {pc : BitVec 64} (n cost : Nat)
    (inv : Nat → Prop_)
    (hstep : ∀ i : Nat, i < n →
      ReachesEffAtG A onExit pc
        (A.logic.sepConj (inv i) (A.memCredits cost))
        pc
        (A.logic.sepConj (inv (i + 1)) (A.memSpent cost))) :
    ReachesEffAtG A onExit pc
      (A.logic.sepConj (inv 0) (A.memCredits (n * cost)))
      pc
      (A.logic.sepConj (inv n) (A.memSpent (n * cost))) := by
  letI : IpmLogic Prop_ := A.logic
  suffices h : ∀ k (hk : k ≤ n),
      ReachesEffAtG A onExit pc
        (A.logic.sepConj (inv 0) (A.memCredits (k * cost)))
        pc
        (A.logic.sepConj (inv k) (A.memSpent (k * cost))) by
    exact h n (Nat.le_refl n)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.zero_mul, A.memCredits_zero, A.memSpent_zero]
    exact ReachesEffAtG.refl
  | succ k ih =>
    intro hle
    have hmul : (k + 1) * cost = k * cost + cost := Nat.succ_mul k cost
    rw [hmul, A.memCredits_add, A.memSpent_add]
    have h1 := ReachesEffAtG.frame (A.memCredits cost) (ih (by omega))
    have h2 := ReachesEffAtG.frame (A.memSpent (k * cost)) (hstep k (by omega))
    refine ReachesEffAtG.bind
      (ReachesEffAtG.conseq (IpmLogic.entails_of_eq (by rw [A.logic.sepConj_assoc])) h1
        (IpmLogic.entails_of_eq (by
          rw [A.logic.sepConj_assoc,
            A.logic.sepConj_comm (A.memSpent (k * cost)) (A.memCredits cost),
            ← A.logic.sepConj_assoc]))) ?_
    exact ReachesEffAtG.conseq (A.logic.entails_refl _) h2
      (IpmLogic.entails_of_eq (by
        rw [A.logic.sepConj_assoc,
          A.logic.sepConj_comm (A.memSpent cost) (A.memSpent (k * cost))]))

/-- Joint existential constant-time + additive memory-credit `Nat` loop combinator. -/
theorem ct_mem_nat_loopG {Sec : Type} {onExit : ProcessOutcome → List Eff → Prop}
    {pc : BitVec 64} (n cost : Nat)
    (inv : Nat → Sec → Prop_)
    (stepSec : Nat → Sec → Sec)
    (hstep : ∀ i : Nat, i < n →
      ∃ ctStep : List Eff, ∀ (sec : Sec) (ct0 : List Eff),
        ReachesEffAtG A onExit pc
          (A.logic.sepConj (inv i sec) (A.logic.sepConj (A.ctTraceOwn ct0) (A.memCredits cost)))
          pc
          (A.logic.sepConj (inv (i + 1) (stepSec i sec))
            (A.logic.sepConj (A.ctTraceOwn (ct0 ++ ctStep)) (A.memSpent cost)))) :
    ∃ ctDelta : List Eff, ∀ (sec0 : Sec) (ct0 : List Eff),
      ReachesEffAtG A onExit pc
        (A.logic.sepConj (inv 0 sec0)
          (A.logic.sepConj (A.ctTraceOwn ct0) (A.memCredits (n * cost))))
        pc
        (A.logic.sepConj (inv n ((List.range n).foldl (fun s i => stepSec i s) sec0))
          (A.logic.sepConj (A.ctTraceOwn (ct0 ++ ctDelta)) (A.memSpent (n * cost)))) := by
  letI : IpmLogic Prop_ := A.logic
  suffices h : ∀ k (hk : k ≤ n),
      ∃ ctDelta : List Eff, ∀ (sec0 : Sec) (ct0 : List Eff),
        ReachesEffAtG A onExit pc
          (A.logic.sepConj (inv 0 sec0)
            (A.logic.sepConj (A.ctTraceOwn ct0) (A.memCredits (k * cost))))
          pc
          (A.logic.sepConj (inv k ((List.range k).foldl (fun s i => stepSec i s) sec0))
            (A.logic.sepConj (A.ctTraceOwn (ct0 ++ ctDelta)) (A.memSpent (k * cost)))) by
    exact h n (Nat.le_refl n)
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨[], fun sec0 ct0 => ?_⟩
    simp only [Nat.zero_mul, A.memCredits_zero, A.memSpent_zero, List.append_nil]
    exact ReachesEffAtG.refl
  | succ k ih =>
    intro hle
    obtain ⟨ctPrev, hprev⟩ := ih (by omega)
    obtain ⟨ctOne, hone⟩ := hstep k (by omega)
    refine ⟨ctPrev ++ ctOne, fun sec0 ct0 => ?_⟩
    have hmul : (k + 1) * cost = k * cost + cost := Nat.succ_mul k cost
    rw [hmul, A.memCredits_add, A.memSpent_add]
    have hfold : (List.range (k + 1)).foldl (fun s i => stepSec i s) sec0 =
        stepSec k ((List.range k).foldl (fun s i => stepSec i s) sec0) := by
      rw [List.range_succ, List.foldl_append]; rfl
    rw [hfold, ← List.append_assoc]
    have h1 := ReachesEffAtG.frame (A.memCredits cost) (hprev sec0 ct0)
    have h2 := ReachesEffAtG.frame (A.memSpent (k * cost))
      (hone ((List.range k).foldl (fun s i => stepSec i s) sec0) (ct0 ++ ctPrev))
    refine ReachesEffAtG.bind
      (ReachesEffAtG.conseq (IpmLogic.entails_of_eq (by simp only [A.logic.sepConj_assoc])) h1
        (IpmLogic.entails_of_eq (by
          simp only [A.logic.sepConj_assoc]
          rw [A.logic.sepConj_comm (A.memSpent (k * cost)) (A.memCredits cost)]))) ?_
    exact ReachesEffAtG.conseq (IpmLogic.entails_of_eq (by simp only [A.logic.sepConj_assoc])) h2
      (IpmLogic.entails_of_eq (by
        simp only [A.logic.sepConj_assoc]
        rw [A.logic.sepConj_comm (A.memSpent cost) (A.memSpent (k * cost))]))

end Loops

end AtomSep.Effects

end
