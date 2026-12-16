/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers

/-!
# Regression & Axiom-Hygiene Tests for `supp_solve`, `supp_solve!`, & `supp_norm` (`ProofLib.Testing.SupportSolveTest`)

- **Layer / Role**: Untrusted tactic regression test suite (`ProofLib:Testing`).
- **Purpose**: Exercises open-term monadic support decomposition (`Option`, `Except`, `StateT`,
  `List`, custom relational support predicates), `@[supp_simp]` and `@[supp_inv]` extensibility,
  invariant propagation across `bind` chains, linear-chain-budgeted `supp_solve!` branch pruning,
  integration with `bound_solve`/`list_solve`/`cond_solve`, negative `#guard_msgs`, and `std3`-only
  axioms.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.SupportSolveTest

/-! ## 1. Custom Relational Support Predicate Extensibility (`@[supp_simp]` & `@[supp_inv]`) -/

/-- Minimal open-term nondeterministic computation model (no Mathlib/VCVio dependency). -/
inductive ToyComp : Type → Type 1 where
  | pure {α : Type} (a : α) : ToyComp α
  | bind {α β : Type} (c : ToyComp α) (k : α → ToyComp β) : ToyComp β
  | pick (n : Nat) : ToyComp Nat

def ToyComp.supp : {α : Type} → ToyComp α → α → Prop
  | _, .pure a, x => x = a
  | _, .bind c k, y => ∃ a, ToyComp.supp c a ∧ ToyComp.supp (k a) y
  | _, .pick n, x => x < n

@[supp_simp] theorem toyComp_supp_pure {α : Type} (a x : α) :
    ToyComp.supp (.pure a) x ↔ x = a := Iff.rfl

@[supp_simp] theorem toyComp_supp_bind {α β : Type} (c : ToyComp α) (k : α → ToyComp β) (y : β) :
    ToyComp.supp (.bind c k) y ↔ ∃ a, ToyComp.supp c a ∧ ToyComp.supp (k a) y := Iff.rfl

@[supp_inv] theorem toyComp_supp_pick_lt {n x : Nat} (h : ToyComp.supp (.pick n) x) : x < n := h

theorem toyComp_bind_inv_transfer (c : ToyComp Nat) (hInv : ∀ y, ToyComp.supp c y → y ≤ 100)
    (res : Nat) (hmem : ToyComp.supp (.bind c (fun y => .pure (y + 5))) res) :
    res ≤ 105 := by
  supp_solve

theorem toyComp_registered_supp_inv (n res : Nat) (hn : n < 2 ^ 30)
    (hmem : ToyComp.supp (.bind (.pick n) (fun a => .pure (a * 25001))) res) :
    res < 2 ^ 60 := by
  supp_solve

/-! ## 2. `StateT` + `Option` / `Except` / `List` Guarded `do`-Block Inversion -/

def guardedStep (limit : Nat) : StateT Nat Option Nat := do
  let s ← get
  if s < limit then
    modify (· + 1)
    let s' ← get
    if s' ≤ limit then
      pure (s' * 2)
    else
      StateT.lift none
  else
    StateT.lift none

theorem guardedStep_sound (limit s r sOut : Nat)
    (h : (guardedStep limit).run s = some (r, sOut)) :
    s < limit ∧ sOut = s + 1 ∧ r = (s + 1) * 2 := by
  supp_solve! [guardedStep]

def linearOptionChain (f g h : Nat → Option Nat) (x : Nat) : Option Nat := do
  if x = 0 then none
  else
    let a ← f x
    let b ← g a
    let c ← h b
    if c < 10 then none else some (c + 1)

theorem linearOptionChain_inv (f g h : Nat → Option Nat) (x r : Nat)
    (hf : ∀ u v, f u = some v → v ≤ u)
    (hg : ∀ u v, g u = some v → v ≤ u)
    (hh : ∀ u v, h u = some v → v ≤ u)
    (hm : linearOptionChain f g h x = some r) :
    10 < r ∧ r ≤ x + 1 := by
  supp_solve! [linearOptionChain]

theorem except_bind_guarded (x r : Nat)
    (h : ((if x < 10 then Except.ok (x + 2) else Except.error "bad") >>= fun a =>
          Except.ok (a + 3)) = Except.ok r) :
    x < 10 ∧ r = x + 5 := by
  supp_solve!

theorem list_bind_filter_inv (xs : List Nat) (y : Nat)
    (h : y ∈ (xs.filter (· < 10)).flatMap fun a => [a + 1, a + 2]) :
    y < 12 := by
  supp_solve!

theorem sum_match_prune_dead {α β : Type} (s : α ⊕ β) (r : α)
    (h : (match s with | .inl a => some a | .inr _ => none) = some r) :
    s = .inl r := by
  supp_solve!

/-! ## 3. Multi-Goal Scoping & Negative `#guard_msgs` Tests -/

theorem supp_multi_goal_scoped (x y : Nat)
    (h1 : (some (x + 1) >>= fun a => some (a + 2)) = some y) :
    y = x + 3 ∧ x < y := by
  constructor
  · supp_solve
  · supp_solve

/--
error: supp_solve: could not close goal
  r ≤ 2
-/
#guard_msgs in
example (c : Prop) [Decidable c] (r : Nat)
    (h : (if c then some 1 else some 2) = some r) : r ≤ 2 := by
  supp_solve

theorem pos_supp_solve_bang_splits (c : Prop) [Decidable c] (r : Nat)
    (h : (if c then some 1 else some 2) = some r) : r ≤ 2 := by
  supp_solve!

theorem supp_large_nat_safe (c : Prop) [Decidable c] (m q B0 r : Nat)
    (hmq : m + 1 ≤ q) (hB0 : (q + 1) * 25001 ≤ B0) (h2 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (h : (if c then some (m + 1) else some q) = some r) :
    r * 25001 ≤ B0 ∧ (q + 1) * 25001 < 2 ^ 60 := by
  supp_solve!

theorem supp_norm_preserves_unrelated_hyps (P Q : Prop) (hPt : ∃ k : Nat, k ≤ 512)
    (hDflt : P ∧ Q) (m : Option Nat) (y : Nat)
    (h : (m >>= fun a => some (a + 1)) = some y) :
    (∃ k : Nat, k ≤ 512) ∧ (P ∧ Q) ∧ 1 ≤ y := by
  supp_norm
  exact ⟨hPt, hDflt, by omega⟩

theorem supp_solve_bang_exists_rfl (c1 c2 : Bool) (f : Nat → Nat) (a b r : Nat)
    (h : (if c1 then some (f (a + 1)) else if c2 then some (f (b + 2)) else none) = some r) :
    ∃ k, r = f k := by
  supp_solve!

/-! ## 4. Strict Axiom Cone Audit (`std3`-only, Zero `ofReduceBool`) -/

/--
info: 'ProofLib.Testing.SupportSolveTest.guardedStep_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms guardedStep_sound

/--
info: 'ProofLib.Testing.SupportSolveTest.linearOptionChain_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms linearOptionChain_inv

/--
info: 'ProofLib.Testing.SupportSolveTest.toyComp_registered_supp_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms toyComp_registered_supp_inv

end ProofLib.Testing.SupportSolveTest

end
