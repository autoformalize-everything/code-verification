/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Lowercase Hexadecimal Formatting Model (`Pure.Hex`)

Pure mathematical foundation for `<u64 / usize as core::fmt::LowerHex>::fmt`:
1. `lowerHexDigit d` — lowercase ASCII byte (`'0'..'9'`, `'a'..'f'`) for `d < 16`.
2. `hexLowerLut` — the 16-byte lookup table `"0123456789abcdef"`.
3. `formatLowerHexNat n` — canonical minimal lowercase hexadecimal encoding of `n : Nat`
   (`"0"` for `0`, otherwise no leading zeros), together with step/unfolding and length lemmas.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd.Pure

/-- Lowercase ASCII hex digit byte (`'0'..'9'`, `'a'..'f'`) for `d < 16`. -/
def lowerHexDigit (d : Nat) : BitVec 8 :=
  if d < 10 then BitVec.ofNat 8 (0x30 + d) else BitVec.ofNat 8 (0x61 + (d - 10))

/-- 16-byte lowercase hex lookup table `"0123456789abcdef"`. -/
def hexLowerLut : List (BitVec 8) :=
  [0x30#8, 0x31#8, 0x32#8, 0x33#8, 0x34#8, 0x35#8, 0x36#8, 0x37#8,
   0x38#8, 0x39#8, 0x61#8, 0x62#8, 0x63#8, 0x64#8, 0x65#8, 0x66#8]

theorem hexLowerLut_length : hexLowerLut.length = 16 := rfl

theorem hexLowerLut_getD {d : Nat} (hd : d < 16) :
    hexLowerLut.getD d 0#8 = lowerHexDigit d := by
  revert hd
  suffices ∀ i : Fin 16, hexLowerLut.getD i.val 0#8 = lowerHexDigit i.val by
    intro hd; exact this ⟨d, hd⟩
  decide +kernel

/-- Fuel-recursive canonical lowercase hex digit list of `n`. -/
def formatLowerHexAux : Nat → Nat → List (BitVec 8)
  | 0, n => [lowerHexDigit (n % 16)]
  | fuel + 1, n =>
    if n < 16 then [lowerHexDigit n]
    else formatLowerHexAux fuel (n / 16) ++ [lowerHexDigit (n % 16)]

/-- Canonical minimal lowercase hexadecimal encoding of `n : Nat` (`"0"` or `[1-9a-f][0-9a-f]*`). -/
def formatLowerHexNat (n : Nat) : List (BitVec 8) :=
  formatLowerHexAux n n

theorem formatLowerHexAux_fuel_irrel {f1 f2 n : Nat} (h1 : n ≤ f1) (h2 : n ≤ f2) :
    formatLowerHexAux f1 n = formatLowerHexAux f2 n := by
  induction n using Nat.strongRecOn generalizing f1 f2 with
  | ind n ih =>
    by_cases hlt : n < 16
    · cases f1 with
      | zero =>
        have hn0 : n = 0 := by omega
        subst hn0
        cases f2 <;> simp [formatLowerHexAux]
      | succ f1' =>
        cases f2 with
        | zero =>
          have hn0 : n = 0 := by omega
          subst hn0
          simp [formatLowerHexAux]
        | succ f2' =>
          simp [formatLowerHexAux, hlt]
    · cases f1 with
      | zero => omega
      | succ f1' =>
        cases f2 with
        | zero => omega
        | succ f2' =>
          simp only [formatLowerHexAux, hlt, ↓reduceIte]
          congr 1
          exact ih (n / 16) (Nat.div_lt_self (by omega) (by decide)) (by omega) (by omega)

theorem formatLowerHexNat_lt16 {n : Nat} (h : n < 16) :
    formatLowerHexNat n = [lowerHexDigit n] := by
  unfold formatLowerHexNat
  cases n with
  | zero => rfl
  | succ k => simp [formatLowerHexAux, h]

theorem formatLowerHexNat_ge16 {n : Nat} (h : 16 ≤ n) :
    formatLowerHexNat n = formatLowerHexNat (n / 16) ++ [lowerHexDigit (n % 16)] := by
  unfold formatLowerHexNat
  cases hn : n with
  | zero => omega
  | succ k =>
    have hnot : ¬(k + 1 < 16) := by omega
    simp only [formatLowerHexAux, hnot, ↓reduceIte]
    congr 1
    exact formatLowerHexAux_fuel_irrel (by omega) (Nat.le_refl _)

theorem formatLowerHexNat_length_pos (n : Nat) : 1 ≤ (formatLowerHexNat n).length := by
  by_cases h : n < 16
  · rw [formatLowerHexNat_lt16 h]; simp
  · rw [formatLowerHexNat_ge16 (by omega)]; simp

theorem formatLowerHexNat_length_le_16 {n : Nat} (hn : n < 2 ^ 64) :
    (formatLowerHexNat n).length ≤ 16 := by
  have haux : ∀ k m, m < 16 ^ k → 1 ≤ k → (formatLowerHexNat m).length ≤ k := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ k' ih =>
      intro m hm _
      by_cases hlt : m < 16
      · rw [formatLowerHexNat_lt16 hlt]; simp
      · rw [formatLowerHexNat_ge16 (by omega), List.length_append, List.length_singleton]
        cases k' with
        | zero => simp at hm; omega
        | succ k'' =>
          have hdiv : m / 16 < 16 ^ (k'' + 1) := by
            rw [Nat.pow_succ] at hm; exact Nat.div_lt_of_lt_mul (by omega)
          have := ih (m / 16) hdiv (by omega)
          omega
  have hpow : (2 ^ 64 : Nat) = 16 ^ 16 := by decide
  exact haux 16 n (by omega) (by decide)

end VerifiedLibraries.RustStd.Pure

end
