/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.IPM

/-!
# IPM `sepAnd` Application & Nested `ipm goal exists` Tests (`ProofLib.Testing.IpmV3UpgradesTest`)

Positive and negative regression tests for:
1. `sepAnd` (`∧ₛ`) arm selection in `ipm goal apply hyp` / `peelWandToGoal?` (2-exit continuations
   in `Δp` and `Δs`, nested `∧ₛ`, leading `∀ₛ`, per-arm `□`, chained wands, and direct `∧ₛ`
   targets).
2. `ipm goal exists` instantiating `∃ₛ` inside `∗` (`sepConj`) trees (left, right, deeply nested,
   multiple witnesses, and `Prop`-sorted existentials).
-/

set_option autoImplicit false

namespace AtomSep.Testing.IpmV3UpgradesTest

open Arm64 Arm64.Process AtomSep AtomSep.IPM

/-! ## 1. `sepAnd` (`∧ₛ`) support in `ipm goal apply hyp` -/

/-- 1a. Persistent 2-exit continuation: left arm. -/
theorem test_iapply_sepAnd_pers_left (onExit : ProcessOutcome → Prop)
    (pc1 pc2 : BitVec 64) (P1 P2 : BitVec 64 → SepProp) (post : BitVec 64 → SepProp)
    (v : BitVec 64) :
    (□ ((∀ₛ r : BitVec 64, P1 r -∗ WpAt onExit pc1 post) ∧ₛ
        (∀ₛ r : BitVec 64, P2 r -∗ WpAt onExit pc2 post)) ∗ P1 v) ⊢
      WpAt onExit pc1 post := by
  ipm intro [pers hCont, hp1]
  ipm goal apply hyp hCont
  ipm goal exact hp1

/-- 1b. Persistent 2-exit continuation: right arm. -/
theorem test_iapply_sepAnd_pers_right (onExit : ProcessOutcome → Prop)
    (pc1 pc2 : BitVec 64) (P1 P2 : BitVec 64 → SepProp) (post : BitVec 64 → SepProp)
    (v : BitVec 64) :
    (□ ((∀ₛ r : BitVec 64, P1 r -∗ WpAt onExit pc1 post) ∧ₛ
        (∀ₛ r : BitVec 64, P2 r -∗ WpAt onExit pc2 post)) ∗ P2 v) ⊢
      WpAt onExit pc2 post := by
  ipm intro [pers hCont, hp2]
  ipm goal apply hyp hCont
  ipm goal exact hp2

/-- 1c. Same persistent 2-exit continuation reused across both arms of a branch. -/
theorem test_iapply_sepAnd_pers_both_arms (onExit : ProcessOutcome → Prop)
    (pc1 pc2 : BitVec 64) (P1 P2 : BitVec 64 → SepProp) (post : BitVec 64 → SepProp)
    (v1 v2 : BitVec 64) :
    (□ ((∀ₛ r : BitVec 64, P1 r -∗ WpAt onExit pc1 post) ∧ₛ
        (∀ₛ r : BitVec 64, P2 r -∗ WpAt onExit pc2 post)) ∗ P1 v1 ∗ P2 v2) ⊢
      (WpAt onExit pc1 post ∧ₛ WpAt onExit pc2 post) := by
  ipm intro [pers hCont, hp1, hp2]
  ipm goal split
  · ipm goal apply hyp hCont
    ipm goal exact hp1
  · ipm goal apply hyp hCont
    ipm goal exact hp2

/-- 1d. Spatial 2-exit continuation in `Δs`: left and right arms. -/
theorem test_iapply_sepAnd_spatial_left (A1 A2 Q1 Q2 : SepProp) :
    (((A1 -∗ Q1) ∧ₛ (A2 -∗ Q2)) ∗ A1) ⊢ Q1 := by
  ipm intro [hCont, ha1]
  ipm goal apply hyp hCont
  ipm goal exact ha1

theorem test_iapply_sepAnd_spatial_right (A1 A2 Q1 Q2 : SepProp) :
    (((A1 -∗ Q1) ∧ₛ (A2 -∗ Q2)) ∗ A2) ⊢ Q2 := by
  ipm intro [hCont, ha2]
  ipm goal apply hyp hCont
  ipm goal exact ha2

/-- 1e. Nested 3-way `∧ₛ` exit tree. -/
theorem test_iapply_sepAnd_nested_3way (A1 A2 A3 Q1 Q2 Q3 : SepProp) :
    (((A1 -∗ Q1) ∧ₛ ((A2 -∗ Q2) ∧ₛ (A3 -∗ Q3))) ∗ A3) ⊢ Q3 := by
  ipm intro [hCont, ha3]
  ipm goal apply hyp hCont
  ipm goal exact ha3

/-- 1f. Leading `∀ₛ` outside `∧ₛ` with clean metavariable backtracking across arms. -/
theorem test_iapply_sepAnd_outer_forall_backtrack (P1 P2 Q1 Q2 : Nat → SepProp) :
    ((∀ₛ n : Nat, (P1 n -∗ Q1 n) ∧ₛ (P2 n -∗ Q2 n)) ∗ P2 7) ⊢ Q2 7 := by
  ipm intro [hCont, hp2]
  ipm goal apply hyp hCont
  ipm goal exact hp2

/-- 1g. Per-arm `□` wrapper inside `∧ₛ` and chained wand into `∧ₛ`. -/
theorem test_iapply_sepAnd_per_arm_box (A1 A2 Q1 Q2 : SepProp) :
    ((□ (A1 -∗ Q1) ∧ₛ □ (A2 -∗ Q2)) ∗ A2) ⊢ Q2 := by
  ipm intro [hCont, ha2]
  ipm goal apply hyp hCont
  ipm goal exact ha2

theorem test_iapply_wand_into_sepAnd (P0 A1 A2 Q1 Q2 : SepProp) :
    ((P0 -∗ ((A1 -∗ Q1) ∧ₛ (A2 -∗ Q2))) ∗ P0 ∗ A2) ⊢ Q2 := by
  ipm intro [hCont, hp0, ha2]
  ipm goal apply hyp hCont
  ipm frame

/-- 1h. Direct `∧ₛ` exact match (without wand) and wand into direct `∧ₛ`. -/
theorem test_iapply_sepAnd_exact (Q1 Q2 : SepProp) :
    (Q1 ∧ₛ Q2) ⊢ Q2 := by
  ipm intro h
  ipm goal apply hyp h

theorem test_iapply_wand_into_sepAnd_exact (P Q1 Q2 : SepProp) :
    ((P -∗ (Q1 ∧ₛ Q2)) ∗ P) ⊢ Q2 := by
  ipm intro [hw, hp]
  ipm goal apply hyp hw
  ipm goal exact hp

-- 1i. Negative test: `ipm goal apply hyp` on a `∧ₛ` hypothesis whose arms do not match errors cleanly.
/--
error: IPM apply: hypothesis `hCont` has type `(A1 -∗ Q1) ∧ₛ (A2 -∗ Q2)`, expected `Q3`
-/
#guard_msgs in
example (A1 A2 Q1 Q2 Q3 : SepProp) :
    ((A1 -∗ Q1) ∧ₛ (A2 -∗ Q2)) ⊢ Q3 := by
  ipm intro hCont
  ipm goal apply hyp hCont

/-! ## 2. `ipm goal exists` inside `∗` (`sepConj`) goals -/

/-- 2a. Existential on the left of `∗`. -/
theorem test_iexists_sepConj_left (P : Nat → SepProp) (R : SepProp) :
    (P 5 ∗ R) ⊢ ((∃ₛ n : Nat, P n) ∗ R) := by
  ipm intro [hp, hr]
  ipm goal exists 5
  ipm frame

/-- 2b. Existential on the right of `∗`. -/
theorem test_iexists_sepConj_right (P : Nat → SepProp) (R : SepProp) :
    (R ∗ P 5) ⊢ (R ∗ (∃ₛ n : Nat, P n)) := by
  ipm intro [hr, hp]
  ipm goal exists 5
  ipm frame

/-- 2c. Deeply nested `∃ₛ` inside `∗`, preserving surrounding structure. -/
theorem test_iexists_sepConj_nested (A B C : SepProp) (P : BitVec 64 → SepProp) :
    (A ∗ B ∗ P 0x10#64 ∗ C) ⊢ (A ∗ ((B ∗ (∃ₛ x : BitVec 64, P x)) ∗ C)) := by
  ipm intro [ha, hb, hp, hc]
  ipm goal exists 0x10#64
  ipm frame

/-- 2d. Multiple witnesses across nested `∃ₛ` and across separate `∗` conjuncts. -/
theorem test_iexists_sepConj_multi (A B : SepProp) (P : Nat → BitVec 64 → SepProp)
    (Q : Bool → SepProp) :
    (A ∗ P 3 9#64 ∗ B ∗ Q true) ⊢
      (A ∗ (∃ₛ n : Nat, ∃ₛ x : BitVec 64, P n x) ∗ (B ∗ (∃ₛ b : Bool, Q b))) := by
  ipm intro [ha, hp, hb, hq]
  ipm goal exists 3, 9#64, true
  ipm frame

/-- 2e. `Prop`-sorted existential inside `∗` (e.g., pure side-condition witness). -/
theorem test_iexists_sepConj_prop (n : Nat) (hn : n = 42) (P R : SepProp) :
    (R ∗ P) ⊢ (R ∗ (∃ₛ (_ : n = 42), P)) := by
  ipm intro [hr, hp]
  ipm goal exists hn
  ipm frame

-- 2f. Negative test: `ipm goal exists` on a `∗` goal without any `∃ₛ` still errors cleanly.
/-- error: IPM exists: goal is not an existential `∃ₛ`, got `P ∗ Q` -/
#guard_msgs in
example (P Q : SepProp) : (P ∗ Q) ⊢ (P ∗ Q) := by
  ipm intro [hp, hq]
  ipm goal exists 0

end AtomSep.Testing.IpmV3UpgradesTest
