/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRangeHooks  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Uniform shapes for epoch-affine `NatRange` invariants (`NatRangeUnif`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeUnif

open _root_.ReductionDsl (Sig Ty)
open NatRange (Caps Shp)
open NatRangeHooks (ofB)

variable {S : Sig}

@[expose] def Shp.unif (cap : S.Base → Nat → Nat) (B n : Nat) : (t : Ty S) → Shp t
  | .base b => (B, cap b B)
  | .unit | .bool => ()
  | .nat => n
  | .opt t | .tbl t => Shp.unif cap B n t
  | .prod t u | .sum t u => (Shp.unif cap B n t, Shp.unif cap B n u)
  | .list t => (n, Shp.unif cap B n t)

@[expose] def Ty.natFree : Ty S → Bool
  | .base _ | .unit | .bool => true
  | .nat => false
  | .opt t | .list t | .tbl t => Ty.natFree t
  | .prod t u | .sum t u => Ty.natFree t && Ty.natFree u

@[expose] def Ty.maxW (bw : S.Base → Nat) : Ty S → Nat
  | .base b => bw b
  | .unit | .bool | .nat => 0
  | .opt t | .list t | .tbl t => Ty.maxW bw t
  | .prod t u | .sum t u => max (Ty.maxW bw t) (Ty.maxW bw u)

theorem caps_unif_le (w : Nat) (cap : S.Base → Nat → Nat) (B n : Nat) (bw : S.Base → Nat)
    (K : Nat) (hc : ∀ b, bw b ≤ K → cap b B < 2 ^ w) (hn : n < 2 ^ w) :
    ∀ t : Ty S, Ty.maxW bw t ≤ K → Caps w t (Shp.unif cap B n t) := by
  intro t; induction t <;> intro h <;> simp only [Ty.maxW, Shp.unif, Caps] at h ⊢
  all_goals first | trivial | exact hn | exact hc _ h | exact ⟨hn, by apply_assumption; exact h⟩ |
    exact ⟨by apply_assumption; bound_solve, by apply_assumption; bound_solve⟩ | (apply_assumption; exact h)

theorem unif_mono (cap : S.Base → Nat → Nat) (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {B B' n n' : Nat} (hB : B ≤ B') (hn : n ≤ n') :
    ∀ t : Ty S, Shp.Le t (Shp.unif cap B n t) (Shp.unif cap B' n' t) := by
  intro t; induction t <;> simp_all [Shp.unif, Shp.Le]

theorem zero_le_unif (cap : S.Base → Nat → Nat) (B n : Nat) :
    ∀ t : Ty S, Shp.Le t (Shp.zero t) (Shp.unif cap B n t) := by
  intro t; induction t <;> simp_all [Shp.zero, Shp.unif, Shp.Le]

theorem ofB_le_unif (cap : S.Base → Nat → Nat) (hm : ∀ b B B', B ≤ B' → cap b B ≤ cap b B')
    {B' B n : Nat} (hB : B' ≤ B) (hn : B' ≤ n) :
    ∀ t : Ty S, Ty.natFree t = true → Shp.Le t (ofB cap B' t) (Shp.unif cap B n t) := by
  intro t; induction t <;> intro h <;> simp_all [Ty.natFree, ofB, Shp.unif, Shp.Le]

theorem max_le : ∀ (t : Ty S) (a b c : Shp t), Shp.Le t a c → Shp.Le t b c →
    Shp.Le t (Shp.max t a b) c := by
  intro t; induction t <;> intros <;> dsimp only [Shp, Shp.Le, Shp.max] at * <;>
    first | trivial | bound_solve | (apply_assumption <;> simp_all) |
      (constructor <;> first | bound_solve | (apply_assumption <;> simp_all))

theorem caps_of_le (w : Nat) : ∀ (t : Ty S) (a b : Shp t), Shp.Le t a b → Caps w t b → Caps w t a := by
  intro t; induction t <;> intros <;> dsimp only [Shp, Shp.Le, Caps, MainSecurity.Fits] at * <;>
    first | trivial | bound_solve | solve_by_elim |
      ((try (rename_i h1 h2; try (obtain ⟨_, _⟩ : _ ∧ _ := h1); try (obtain ⟨_, _⟩ : _ ∧ _ := h2)));
        constructor <;> first | bound_solve | solve_by_elim)

end Computational.Proofs.WordRAM.Compile.NatRangeUnif
