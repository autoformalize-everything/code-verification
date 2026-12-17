/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Solvers

/-!
# Regression & Axiom-Hygiene Tests for `bound_solve` & `bound_norm` (`ProofLib.Testing.BoundSolveTest`)

- **Layer / Role**: Untrusted tactic regression test suite (`ProofLib:Testing`).
- **Purpose**: Exercises monotone congruence (`+`, `*`, `-`, `Nat.pow`, `Nat.div`, `min`, `max`,
  `Nat.log2`), `2 ^ k` power normalization & product-vs-`2^K` bounds (without expanding large
  powers), `BitVec.isLt`/`Fin.isLt`/`List.length` harvesting, `@[bound_simp]` extensibility,
  multi-goal scoping, negative `#guard_msgs`, and `std3`-only axioms.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.BoundSolveTest

/-! ## 1. `2 ^ k` Power Normalization & Large-Power Product Budgets -/

theorem pow2_mul_le (a b c : Nat) (h : a + b ≤ c) :
    2 ^ a * 2 ^ b ≤ 2 ^ c := by
  bound_solve

theorem pow2_large_concrete_lt : (2 : Nat) ^ 58 < 2 ^ 60 := by
  bound_solve

theorem pow2_zero_lt_huge (k : Nat) : 0 < 2 ^ (k + 64) := by
  bound_solve

theorem pow2_const_lt_60 : (25001 : Nat) < 2 ^ 60 := by
  bound_solve

theorem pow2_product_from_linear_hyp (q : Nat) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    (q + 1) * 25001 < 2 ^ 60 := by
  bound_solve

theorem pow2_product_cnt_bound (q cnt : Nat) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hlt : cnt < 2 * q) :
    (cnt + 1) * 25001 < 2 ^ 60 := by
  bound_solve

theorem pow2_factor_extract_lt (u : Nat) (hu : (u + 1) * 25001 < 2 ^ 60) :
    u + 1 < 2 ^ 60 := by
  bound_solve

/-! ## 2. Monotone Congruence Over `+`, `*`, `-`, `Nat.pow`, `Nat.div`, `min`, `max`, `Nat.log2` -/

theorem mono_mul_add_sub (a b c d e f : Nat)
    (h1 : a ≤ c) (h2 : b ≤ d) (h3 : f ≤ e) :
    a * b + (a - e) ≤ c * d + (c - f) := by
  bound_solve

theorem mono_div_both (a b d₁ d₂ : Nat) (hpos : 0 < d₁) (hab : a ≤ b) (hd : d₁ ≤ d₂) :
    a / d₂ ≤ b / d₁ := by
  bound_solve

theorem mono_pow_both (a b m n : Nat) (ha : 1 ≤ a) (hab : a ≤ b) (hmn : m ≤ n) :
    a ^ m ≤ b ^ n := by
  bound_solve

theorem mono_min_max (a b c d : Nat) (h1 : a ≤ c) (h2 : b ≤ d) :
    min a b ≤ min c d ∧ min a b ≤ max c d := by
  bound_solve

theorem mono_log2 (a b : Nat) (h : a ≤ b) : a.log2 ≤ b.log2 := by
  bound_solve

theorem mono_log2_lt (n k : Nat) (hk : 0 < k) (hn : n < 2 ^ k) : n.log2 < k := by
  bound_solve

theorem mono_mul_trans_chain (m q B0 : Nat) (hmq : m + 1 ≤ q)
    (hB0 : (q + 1) * 25001 ≤ B0) :
    (m + 1) * 25001 ≤ B0 := by
  bound_solve

theorem mono_mul_unfolded_add_lit (m q B0 : Nat) (hmq : m + 1 ≤ q)
    (hB0 : (q + 1) * (25000 + 1) ≤ B0) :
    (m + 1) * (25000 + 1) ≤ B0 := by
  bound_solve

theorem mono_mul_succ_expand (a_sum m k : Nat) (h : a_sum ≤ m * k) :
    a_sum + k ≤ (m + 1) * k := by
  bound_solve

/-! ## 3. Automatic Harvesting (`BitVec.isLt`, `Fin.isLt`, `List.length`, `list_sum_solve`) -/

theorem harvest_bv_fin_list (x : BitVec 8) (i : Fin 16) (xs : List Nat) (p : Nat → Bool) :
    x.toNat + i.val + (xs.filter p).length < 256 + 16 + xs.length := by
  bound_solve

theorem harvest_list_sum_leaf (xs : List Nat) (n : Nat) :
    (xs.take n).sum ≤ xs.sum := by
  bound_solve

/-! ## 4. Extensibility (`@[bound_simp]` & `[extra, ...]`) and Scoping -/

def customCap (n : Nat) : Nat := 32 * n + 16

theorem bound_extra_unfold (n : Nat) (h : n ≤ 10) : customCap n ≤ 336 := by
  bound_solve [customCap]

theorem bound_multi_goal_scoped (a b : Nat) (h : a ≤ b) :
    2 ^ a ≤ 2 ^ b ∧ a / 8 ≤ b / 8 := by
  constructor
  · bound_solve
  · bound_solve

theorem postorder_nested_sum_and_mul_comm (q : Nat)
    (h : q * (25000 + 1) + ((100 + 200) + 300) ≤ 2 ^ 40) :
    25001 * q + 600 ≤ 2 ^ 40 := by
  bound_solve

/-! ## 5. Negative Tests (`#guard_msgs`) -/

/--
error: bound_solve: could not close goal
  a ≤ b
-/
#guard_msgs in
example (a b : Nat) : a ≤ b := by
  bound_solve

/-! ## 6. Strict Axiom Cone Audit (`std3`-only, Zero `ofReduceBool`) -/

/--
info: 'ProofLib.Testing.BoundSolveTest.pow2_product_from_linear_hyp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms pow2_product_from_linear_hyp

/--
info: 'ProofLib.Testing.BoundSolveTest.harvest_bv_fin_list' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms harvest_bv_fin_list

end ProofLib.Testing.BoundSolveTest

end
