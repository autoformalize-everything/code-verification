/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# Verified Monotone `Nat` Inequality & `2^k` Budget Lemmas (`ProofLib.Solvers.BoundSolveLemmas`)

- **Layer / Role**: Untrusted pure `Nat` bound foundation (`ProofLib:Proof`, zero Mathlib/ISA/Iris
  imports, zero extra axioms).
- **Purpose**: Registers `@[bound_simp]` and proves Mathlib-free monotone congruence rules over
  `+`, `*`, `-`, `Nat.pow`, `Nat.div`, `min`, `max`, `Nat.log2`, and `2 ^ k` power normalization
  used by `bound_norm` and `bound_solve`.
-/

set_option autoImplicit false

/-- Extensible simplification set for `bound_norm` and `bound_solve`. Downstream proofs may tag
    exact length, capacity, or constant-expansion equations with `@[bound_simp]` or pass them
    locally via `bound_solve [my_len, ...]`. -/
register_simp_attr bound_simp

public section

namespace AtomSep.Solvers

/-! ## 1. Power-of-Two Algebra (Zero Large-Literal Expansion) -/

theorem two_pow_pos (k : Nat) : 0 < 2 ^ k :=
  Nat.pow_pos (by decide)

theorem one_le_two_pow (k : Nat) : 1 ≤ 2 ^ k :=
  two_pow_pos k

theorem two_pow_mul_two_pow (a b : Nat) : 2 ^ a * 2 ^ b = 2 ^ (a + b) :=
  (Nat.pow_add 2 a b).symm

theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

theorem two_pow_le_two_pow_iff (a b : Nat) : 2 ^ a ≤ 2 ^ b ↔ a ≤ b :=
  Nat.pow_le_pow_iff_right (by decide)

theorem two_pow_lt_two_pow_iff (a b : Nat) : 2 ^ a < 2 ^ b ↔ a < b :=
  Nat.pow_lt_pow_iff_right (by decide)

theorem two_pow_mul_le_two_pow {a b c : Nat} (h : a + b ≤ c) :
    2 ^ a * 2 ^ b ≤ 2 ^ c := by
  rw [two_pow_mul_two_pow]
  exact two_pow_le_two_pow h

theorem two_pow_mul_lt_two_pow {a b c : Nat} (h : a + b < c) :
    2 ^ a * 2 ^ b < 2 ^ c := by
  rw [two_pow_mul_two_pow]
  exact two_pow_lt_two_pow h

theorem nat_lt_two_pow_of_lt_of_le {n k m : Nat} (h1 : n < 2 ^ k) (h2 : k ≤ m) :
    n < 2 ^ m :=
  Nat.lt_of_lt_of_le h1 (two_pow_le_two_pow h2)

theorem nat_le_two_pow_of_le_of_le {n k m : Nat} (h1 : n ≤ 2 ^ k) (h2 : k ≤ m) :
    n ≤ 2 ^ m :=
  Nat.le_trans h1 (two_pow_le_two_pow h2)

theorem nat_lt_two_pow_of_le_of_lt {n k m : Nat} (h1 : n ≤ 2 ^ k) (h2 : k < m) :
    n < 2 ^ m :=
  Nat.lt_of_le_of_lt h1 (two_pow_lt_two_pow h2)

theorem nat_lt_two_pow_add_of_div {n m k : Nat} (h : n / 2 ^ m < 2 ^ k) :
    n < 2 ^ (k + m) := by
  have hpos : 0 < 2 ^ m := two_pow_pos m
  have hmod : n % 2 ^ m < 2 ^ m := Nat.mod_lt n hpos
  have hdiv : 2 ^ m * (n / 2 ^ m) + n % 2 ^ m = n := Nat.div_add_mod n (2 ^ m)
  have hmul : 2 ^ m * (n / 2 ^ m + 1) ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_left (2 ^ m) h
  rw [Nat.mul_add, Nat.mul_one] at hmul
  rw [Nat.pow_add, Nat.mul_comm]
  omega

theorem nat_mul_lt_two_pow_of_lt_lt {a b ka kb K : Nat}
    (ha : a < 2 ^ ka) (hb : b < 2 ^ kb) (hk : ka + kb ≤ K) :
    a * b < 2 ^ K := by
  have h1 : a * b < 2 ^ ka * 2 ^ kb := by
    rcases Nat.eq_zero_or_pos b with rfl | hbPos
    · simp only [Nat.mul_zero]
      exact Nat.mul_pos (two_pow_pos ka) (two_pow_pos kb)
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha hbPos)
        (Nat.mul_le_mul_left (2 ^ ka) (Nat.le_of_lt hb))
  rw [two_pow_mul_two_pow] at h1
  exact nat_lt_two_pow_of_lt_of_le h1 hk

theorem nat_mul_lt_two_pow_of_le_lt {a b ka kb K : Nat}
    (ha : a ≤ 2 ^ ka) (hb : b < 2 ^ kb) (hk : ka + kb ≤ K) :
    a * b < 2 ^ K := by
  rcases Nat.eq_zero_or_pos a with rfl | haPos
  · simp only [Nat.zero_mul]
    exact two_pow_pos K
  · have h1 : a * b < a * 2 ^ kb := Nat.mul_lt_mul_of_pos_left hb haPos
    have h2 : a * 2 ^ kb ≤ 2 ^ ka * 2 ^ kb := Nat.mul_le_mul_right (2 ^ kb) ha
    rw [two_pow_mul_two_pow] at h2
    exact nat_lt_two_pow_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) hk

theorem nat_mul_lt_two_pow_of_lt_le {a b ka kb K : Nat}
    (ha : a < 2 ^ ka) (hb : b ≤ 2 ^ kb) (hk : ka + kb ≤ K) :
    a * b < 2 ^ K := by
  rw [Nat.mul_comm]
  exact nat_mul_lt_two_pow_of_le_lt hb ha (by omega)

theorem nat_mul_lt_two_pow_of_le_le_lt {a b ka kb K : Nat}
    (ha : a ≤ 2 ^ ka) (hb : b ≤ 2 ^ kb) (hk : ka + kb < K) :
    a * b < 2 ^ K := by
  have h1 : a * b ≤ 2 ^ ka * 2 ^ kb := Nat.mul_le_mul ha hb
  rw [two_pow_mul_two_pow] at h1
  exact nat_lt_two_pow_of_le_of_lt h1 hk

theorem nat_mul_le_two_pow_of_le_le {a b ka kb K : Nat}
    (ha : a ≤ 2 ^ ka) (hb : b ≤ 2 ^ kb) (hk : ka + kb ≤ K) :
    a * b ≤ 2 ^ K := by
  have h1 : a * b ≤ 2 ^ ka * 2 ^ kb := Nat.mul_le_mul ha hb
  rw [two_pow_mul_two_pow] at h1
  exact nat_le_two_pow_of_le_of_le h1 hk

/-! ## 2. Monotone Congruence Over `+`, `*`, `-`, `Nat.pow`, `Nat.div` -/

theorem add_le_add_mono {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : a + b ≤ c + d :=
  Nat.add_le_add h1 h2

theorem add_lt_add_left_mono {a b c d : Nat} (h1 : a < c) (h2 : b ≤ d) : a + b < c + d :=
  Nat.add_lt_add_of_lt_of_le h1 h2

theorem add_lt_add_right_mono {a b c d : Nat} (h1 : a ≤ c) (h2 : b < d) : a + b < c + d :=
  Nat.add_lt_add_of_le_of_lt h1 h2

theorem mul_le_mul_mono {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : a * b ≤ c * d :=
  Nat.mul_le_mul h1 h2

theorem mul_lt_mul_left_mono {a b c d : Nat} (h1 : a < c) (h2 : b ≤ d) (hd : 0 < d) :
    a * b < c * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a h2) (Nat.mul_lt_mul_of_pos_right h1 hd)

theorem mul_lt_mul_right_mono {a b c d : Nat} (h1 : a ≤ c) (h2 : b < d) (hc : 0 < c) :
    a * b < c * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b h1) (Nat.mul_lt_mul_of_pos_left h2 hc)

theorem mul_lt_mul_both_mono {a b c d : Nat} (h1 : a < c) (h2 : b < d) : a * b < c * d :=
  mul_lt_mul_left_mono h1 (Nat.le_of_lt h2) (Nat.lt_of_le_of_lt (Nat.zero_le b) h2)

theorem le_mul_right_of_pos {a b : Nat} (hb : 0 < b) : a ≤ a * b := by
  have h := Nat.mul_le_mul_left a hb
  rwa [Nat.mul_one] at h

theorem le_mul_left_of_pos {a b : Nat} (ha : 0 < a) : b ≤ a * b := by
  have h := Nat.mul_le_mul_right b ha
  rwa [Nat.one_mul] at h

theorem lt_of_mul_lt_right {a b c : Nat} (hb : 0 < b) (h : a * b < c) : a < c :=
  Nat.lt_of_le_of_lt (le_mul_right_of_pos hb) h

theorem lt_of_mul_lt_left {a b c : Nat} (ha : 0 < a) (h : a * b < c) : b < c :=
  Nat.lt_of_le_of_lt (le_mul_left_of_pos ha) h

theorem le_of_mul_le_right {a b c : Nat} (hb : 0 < b) (h : a * b ≤ c) : a ≤ c :=
  Nat.le_trans (le_mul_right_of_pos hb) h

theorem le_of_mul_le_left {a b c : Nat} (ha : 0 < a) (h : a * b ≤ c) : b ≤ c :=
  Nat.le_trans (le_mul_left_of_pos ha) h

theorem sub_le_sub_mono {a b c d : Nat} (h1 : a ≤ c) (h2 : d ≤ b) : a - b ≤ c - d :=
  Nat.le_trans (Nat.sub_le_sub_right h1 b) (Nat.sub_le_sub_left h2 c)

theorem pow_le_pow_left_mono {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k :=
  Nat.pow_le_pow_left h k

theorem pow_le_pow_right_mono {a m n : Nat} (ha : 1 ≤ a) (h : m ≤ n) : a ^ m ≤ a ^ n :=
  Nat.pow_le_pow_right ha h

theorem pow_lt_pow_right_mono {a m n : Nat} (ha : 2 ≤ a) (h : m < n) : a ^ m < a ^ n :=
  Nat.pow_lt_pow_right ha h

theorem pow_le_pow_both_mono {a b m n : Nat} (ha : 1 ≤ a) (hab : a ≤ b) (hmn : m ≤ n) :
    a ^ m ≤ b ^ n :=
  Nat.le_trans (Nat.pow_le_pow_right ha hmn) (Nat.pow_le_pow_left hab n)

theorem div_le_div_right_mono {a b d : Nat} (h : a ≤ b) : a / d ≤ b / d :=
  Nat.div_le_div_right h

theorem div_le_div_left_mono {a d₁ d₂ : Nat} (hd₁ : 0 < d₁) (h : d₁ ≤ d₂) : a / d₂ ≤ a / d₁ :=
  Nat.div_le_div_left h hd₁

theorem div_le_div_both_mono {a b d₁ d₂ : Nat} (hd₁ : 0 < d₁) (hab : a ≤ b) (hd : d₁ ≤ d₂) :
    a / d₂ ≤ b / d₁ :=
  Nat.le_trans (Nat.div_le_div_left hd hd₁) (Nat.div_le_div_right hab)

/-! ## 3. `min`, `max`, and `Nat.log2` Monotonicity & Bounds -/

theorem min_le_min_mono {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : min a b ≤ min c d := by
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left a b) h1,
    Nat.le_trans (Nat.min_le_right a b) h2⟩

theorem min_le_of_left {a b c : Nat} (h : a ≤ c) : min a b ≤ c :=
  Nat.le_trans (Nat.min_le_left a b) h

theorem min_le_of_right {a b c : Nat} (h : b ≤ c) : min a b ≤ c :=
  Nat.le_trans (Nat.min_le_right a b) h

theorem le_min_intro {a b c : Nat} (h1 : a ≤ b) (h2 : a ≤ c) : a ≤ min b c :=
  Nat.le_min.mpr ⟨h1, h2⟩

theorem min_lt_of_left {a b c : Nat} (h : a < c) : min a b < c :=
  Nat.lt_of_le_of_lt (Nat.min_le_left a b) h

theorem min_lt_of_right {a b c : Nat} (h : b < c) : min a b < c :=
  Nat.lt_of_le_of_lt (Nat.min_le_right a b) h

theorem lt_min_intro {a b c : Nat} (h1 : a < b) (h2 : a < c) : a < min b c :=
  Nat.lt_min.mpr ⟨h1, h2⟩

theorem max_le_max_mono {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : max a b ≤ max c d :=
  Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left c d),
    Nat.le_trans h2 (Nat.le_max_right c d)⟩

theorem max_le_intro {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c :=
  Nat.max_le.mpr ⟨h1, h2⟩

theorem le_max_of_left {a b c : Nat} (h : a ≤ b) : a ≤ max b c :=
  Nat.le_trans h (Nat.le_max_left b c)

theorem le_max_of_right {a b c : Nat} (h : a ≤ c) : a ≤ max b c :=
  Nat.le_trans h (Nat.le_max_right b c)

theorem max_lt_intro {a b c : Nat} (h1 : a < c) (h2 : b < c) : max a b < c :=
  Nat.max_lt.mpr ⟨h1, h2⟩

theorem lt_max_of_left {a b c : Nat} (h : a < b) : a < max b c :=
  Nat.lt_of_lt_of_le h (Nat.le_max_left b c)

theorem lt_max_of_right {a b c : Nat} (h : a < c) : a < max b c :=
  Nat.lt_of_lt_of_le h (Nat.le_max_right b c)

theorem log2_le_of_lt_two_pow_succ {n k : Nat} (h : n < 2 ^ (k + 1)) : n.log2 ≤ k := by
  by_cases h0 : n = 0
  · subst h0; simp [Nat.log2_zero]
  · have hlt : n.log2 < k + 1 := (Nat.log2_lt h0).mpr h
    omega

theorem log2_lt_of_lt_two_pow {n k : Nat} (hk : 0 < k) (h : n < 2 ^ k) : n.log2 < k := by
  cases k with
  | zero => cases hk
  | succ k' =>
    have hle := log2_le_of_lt_two_pow_succ h
    omega

theorem lt_two_pow_log2_succ {n : Nat} (hn : 0 < n) : n < 2 ^ (n.log2 + 1) :=
  (Nat.log2_lt (Nat.ne_of_gt hn)).mp (Nat.lt_succ_self _)

theorem two_pow_log2_le {n : Nat} (hn : 0 < n) : 2 ^ n.log2 ≤ n :=
  (Nat.le_log2 (Nat.ne_of_gt hn)).mp (Nat.le_refl _)

theorem log2_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  rcases Nat.eq_zero_or_pos a with rfl | haPos
  · simp [Nat.log2_zero]
  · have hbPos : 0 < b := Nat.lt_of_lt_of_le haPos h
    have hpow : 2 ^ a.log2 ≤ b := Nat.le_trans (two_pow_log2_le haPos) h
    exact (Nat.le_log2 (Nat.ne_of_gt hbPos)).mpr hpow

theorem log2_le_self (n : Nat) : n.log2 ≤ n :=
  Nat.log2_le_self n

/-! ## 4. `List` Length Bound Helpers -/

theorem list_length_filter_le {α : Type _} (p : α → Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length :=
  List.length_filter_le p xs

theorem list_length_take_le {α : Type _} (n : Nat) (xs : List α) :
    (xs.take n).length ≤ xs.length := by
  rw [List.length_take]
  exact Nat.min_le_right n xs.length

theorem list_length_take_le_left {α : Type _} (n : Nat) (xs : List α) :
    (xs.take n).length ≤ n := by
  rw [List.length_take]
  exact Nat.min_le_left n xs.length

theorem list_length_drop_le {α : Type _} (n : Nat) (xs : List α) :
    (xs.drop n).length ≤ xs.length := by
  rw [List.length_drop]
  omega

end AtomSep.Solvers
