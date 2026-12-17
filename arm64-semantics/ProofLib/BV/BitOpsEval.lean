/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.BitVecOps
public import ProofLib.Pure.BitOps
public import ProofLib.Pure.Limbs

/-!
# ISA-to-Pure Scalar Bit-Operation & Carry Bridges (`ProofLib.BV.BitOpsEval`)

- **Layer / Role**: Untrusted bit-vector & pure ISA bridge layer (`ProofLibBV`, zero `Iris`,
  `SepProp`, or `Arm64.Trusted.Process` imports).
- **Purpose**: Explicit (non-`@[simp]`) bridges connecting AArch64 scalar ISA helpers in
  `Arm64.Trusted.ISA.Eval` directly to the generic pure combinators in `AtomSep.Pure`:
  - `AsmCore.AddWithCarry64` ↔ `AtomSep.Pure.adc64` / `AtomSep.Pure.sbb64` (`ADDS`/`ADCS`/`SUBS`/`SBCS`),
  - `AsmCore.rev64` / `AsmCore.rev32_64` / `AsmCore.rev16_64` / `AsmCore.reverseBits` ↔
    `AtomSep.Pure.bswap64` / `AtomSep.Pure.bswap32` / `AtomSep.Pure.bswap16` / `BitVec.reverse`,
  - `AsmCore.countLeadingZeros` bounds and power-of-two characterization (`CLZ`).
-/

set_option autoImplicit false

public section

namespace AtomSep.BV

open AsmCore

private theorem bv_ext_getLsbD {w : Nat} {a b : BitVec w}
    (h : ∀ i, i < w → a.getLsbD i = b.getLsbD i) : a = b := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  exact h i hi

/-! ## 1. Carry & Borrow (`AddWithCarry64` ↔ `adc64` / `sbb64`) -/

private theorem toNat_usum65 (a b : BitVec 64) (cin : Bool) :
    ((if cin then 1#65 else 0#65) + (b.zeroExtend 65 + a.zeroExtend 65)).toNat =
      a.toNat + b.toNat + cin.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  cases cin <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth] <;>
    omega

/-- The 64-bit result of `AsmCore.AddWithCarry64` equals `(AtomSep.Pure.adc64 a b cin).1`. -/
theorem addWithCarry64_fst_eq_adc64 (a b : BitVec 64) (cin : Bool) :
    (AsmCore.AddWithCarry64 a b cin).1 = (AtomSep.Pure.adc64 a b cin).1 := by
  unfold AsmCore.AddWithCarry64 AtomSep.Pure.adc64
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  have hu := toNat_usum65 a b cin
  cases cin <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat, Bool.toNat_false, Bool.toNat_true] at hu ⊢ <;>
    omega

/-- The carry-out flag of `AsmCore.AddWithCarry64` equals `(AtomSep.Pure.adc64 a b cin).2`. -/
theorem addWithCarry64_carry_eq_adc64 (a b : BitVec 64) (cin : Bool) :
    (AsmCore.AddWithCarry64 a b cin).2.c = (AtomSep.Pure.adc64 a b cin).2 := by
  unfold AsmCore.AddWithCarry64 AtomSep.Pure.adc64
  have hu := toNat_usum65 a b cin
  simp only [BitVec.msb_eq_decide, hu]

/-- Exact natural-number value identity for `AsmCore.AddWithCarry64`. -/
theorem addWithCarry64_val (a b : BitVec 64) (cin : Bool) :
    (AsmCore.AddWithCarry64 a b cin).1.toNat + (AsmCore.AddWithCarry64 a b cin).2.c.toNat * 2 ^ 64 =
      a.toNat + b.toNat + cin.toNat := by
  rw [addWithCarry64_fst_eq_adc64, addWithCarry64_carry_eq_adc64]
  exact AtomSep.Pure.adc64_val a b cin

/-- AArch64 `SUBS`/`SBCS` result equals `(AtomSep.Pure.sbb64 a b bin).1`. -/
theorem addWithCarry64_sub_fst_eq_sbb64 (a b : BitVec 64) (bin : Bool) :
    (AsmCore.AddWithCarry64 a (~~~b) (!bin)).1 = (AtomSep.Pure.sbb64 a b bin).1 := by
  rw [addWithCarry64_fst_eq_adc64, AtomSep.Pure.adc64_not_eq_sbb64]

/-- AArch64 `SUBS`/`SBCS` carry flag equals inverted borrow `!(AtomSep.Pure.sbb64 a b bin).2`. -/
theorem addWithCarry64_sub_carry_eq_not_sbb64 (a b : BitVec 64) (bin : Bool) :
    (AsmCore.AddWithCarry64 a (~~~b) (!bin)).2.c = !(AtomSep.Pure.sbb64 a b bin).2 := by
  rw [addWithCarry64_carry_eq_adc64, AtomSep.Pure.adc64_not_eq_sbb64]

/-- Exact natural-number subtraction/borrow identity for AArch64 `SUBS`/`SBCS`. -/
theorem addWithCarry64_sub_val (a b : BitVec 64) (bin : Bool) :
    (AsmCore.AddWithCarry64 a (~~~b) (!bin)).1.toNat + b.toNat + bin.toNat =
      a.toNat + (!(AsmCore.AddWithCarry64 a (~~~b) (!bin)).2.c).toNat * 2 ^ 64 := by
  rw [addWithCarry64_sub_fst_eq_sbb64, addWithCarry64_sub_carry_eq_not_sbb64, Bool.not_not]
  exact AtomSep.Pure.sbb64_val a b bin

/-! ## 2. Byte-Swap & Bit-Reversal (`rev64`, `rev32_64`, `rev16_64`, `reverseBits`) -/

private theorem getLsbD_append8 (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) {i : Nat} (hi : i < 64) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).getLsbD i =
      if i < 8 then b0.getLsbD i
      else if i < 16 then b1.getLsbD (i - 8)
      else if i < 24 then b2.getLsbD (i - 16)
      else if i < 32 then b3.getLsbD (i - 24)
      else if i < 40 then b4.getLsbD (i - 32)
      else if i < 48 then b5.getLsbD (i - 40)
      else if i < 56 then b6.getLsbD (i - 48)
      else b7.getLsbD (i - 56) := by
  simp only [BitVec.getLsbD_append]
  by_cases h0 : i < 8
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : i < 16
    · simp only [h1, show i - 8 < 8 by omega, ↓reduceIte]
    · simp only [h1, show ¬(i - 8 < 8) by omega, ↓reduceIte]
      by_cases h2 : i < 24
      · simp only [h2, show i - 8 - 8 < 8 by omega, ↓reduceIte]; congr 1
      · simp only [h2, show ¬(i - 8 - 8 < 8) by omega, ↓reduceIte]
        by_cases h3 : i < 32
        · simp only [h3, show i - 8 - 8 - 8 < 8 by omega, ↓reduceIte]; congr 1
        · simp only [h3, show ¬(i - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
          by_cases h4 : i < 40
          · simp only [h4, show i - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]; congr 1
          · simp only [h4, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
            by_cases h5 : i < 48
            · simp only [h5, show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]; congr 1
            · simp only [h5, show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
              by_cases h6 : i < 56
              · simp only [h6, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]; congr 1
              · simp only [h6, show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]; congr 1

/-- `AsmCore.rev64` equals `AtomSep.Pure.bswap64`. -/
theorem rev64_eq_bswap64 (v : BitVec 64) :
    AsmCore.rev64 v = AtomSep.Pure.bswap64 v := by
  apply bv_ext_getLsbD
  intro i hi
  rw [AtomSep.Pure.getLsbD_bswap64 v hi]
  unfold AsmCore.rev64
  rw [getLsbD_append8 _ _ _ _ _ _ _ _ hi]
  by_cases h0 : i < 8
  · simp only [h0, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]; congr 1; omega
  · simp only [h0, ↓reduceIte]
    by_cases h1 : i < 16
    · simp only [h1, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i < 24
      · simp only [h2, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 16 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : i < 32
        · simp only [h3, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 24 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
        · simp only [h3, ↓reduceIte]
          by_cases h4 : i < 40
          · simp only [h4, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 32 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
          · simp only [h4, ↓reduceIte]
            by_cases h5 : i < 48
            · simp only [h5, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 40 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
            · simp only [h5, ↓reduceIte]
              by_cases h6 : i < 56
              · simp only [h6, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 48 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
              · simp only [h6, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 56 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega

/-- `AsmCore.rev32_64` byte-swaps each 32-bit half independently. -/
theorem rev32_64_eq_append_bswap32 (v : BitVec 64) :
    AsmCore.rev32_64 v =
      AtomSep.Pure.bswap32 (v.extractLsb' 32 32) ++ AtomSep.Pure.bswap32 (v.truncate 32) := by
  apply bv_ext_getLsbD
  intro i hi
  unfold AsmCore.rev32_64
  rw [getLsbD_append8 _ _ _ _ _ _ _ _ hi, BitVec.getLsbD_append]
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · simp only [show i < 8 by omega, show i < 32 by omega, ↓reduceIte,
      AtomSep.Pure.getLsbD_bswap32 _ (show i < 32 by omega), BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', show (3 - i / 8) * 8 + i % 8 < 32 by omega,
      decide_true, Bool.true_and]; congr 1; omega
  · simp only [show ¬(i < 8) by omega, show i < 16 by omega, show i < 32 by omega, ↓reduceIte,
      AtomSep.Pure.getLsbD_bswap32 _ (show i < 32 by omega), BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', show i - 8 < 8 by omega,
      show (3 - i / 8) * 8 + i % 8 < 32 by omega, decide_true, Bool.true_and]; congr 1; omega
  · simp only [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show i < 24 by omega,
      show i < 32 by omega, ↓reduceIte, AtomSep.Pure.getLsbD_bswap32 _ (show i < 32 by omega),
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', show i - 16 < 8 by omega,
      show (3 - i / 8) * 8 + i % 8 < 32 by omega, decide_true, Bool.true_and]; congr 1; omega
  · simp only [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega,
      show i < 32 by omega, ↓reduceIte, AtomSep.Pure.getLsbD_bswap32 _ (show i < 32 by omega),
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', show i - 24 < 8 by omega,
      show (3 - i / 8) * 8 + i % 8 < 32 by omega, decide_true, Bool.true_and]; congr 1; omega
  · simp only [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega,
      show ¬(i < 32) by omega, show i < 40 by omega, ↓reduceIte,
      AtomSep.Pure.getLsbD_bswap32 _ (show i - 32 < 32 by omega), BitVec.getLsbD_extractLsb',
      show i - 32 < 8 by omega, show (3 - (i - 32) / 8) * 8 + (i - 32) % 8 < 32 by omega,
      decide_true, Bool.true_and]; congr 1; omega
  · simp only [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega,
      show ¬(i < 32) by omega, show ¬(i < 40) by omega, show i < 48 by omega, ↓reduceIte,
      AtomSep.Pure.getLsbD_bswap32 _ (show i - 32 < 32 by omega), BitVec.getLsbD_extractLsb',
      show i - 40 < 8 by omega, show (3 - (i - 32) / 8) * 8 + (i - 32) % 8 < 32 by omega,
      decide_true, Bool.true_and]; congr 1; omega
  · simp only [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega,
      show ¬(i < 32) by omega, show ¬(i < 40) by omega, show ¬(i < 48) by omega,
      show i < 56 by omega, ↓reduceIte, AtomSep.Pure.getLsbD_bswap32 _ (show i - 32 < 32 by omega),
      BitVec.getLsbD_extractLsb', show i - 48 < 8 by omega,
      show (3 - (i - 32) / 8) * 8 + (i - 32) % 8 < 32 by omega, decide_true, Bool.true_and]
    congr 1; omega
  · simp only [show ¬(i < 8) by omega, show ¬(i < 16) by omega, show ¬(i < 24) by omega,
      show ¬(i < 32) by omega, show ¬(i < 40) by omega, show ¬(i < 48) by omega,
      show ¬(i < 56) by omega, ↓reduceIte, AtomSep.Pure.getLsbD_bswap32 _ (show i - 32 < 32 by omega),
      BitVec.getLsbD_extractLsb', show i - 56 < 8 by omega,
      show (3 - (i - 32) / 8) * 8 + (i - 32) % 8 < 32 by omega, decide_true, Bool.true_and]
    congr 1; omega

/-- Truncating `AsmCore.rev32_64 v` to 32 bits equals `AtomSep.Pure.bswap32 (v.truncate 32)`. -/
theorem truncate32_rev32_64 (v : BitVec 64) :
    (AsmCore.rev32_64 v).truncate 32 = AtomSep.Pure.bswap32 (v.truncate 32) := by
  rw [rev32_64_eq_append_bswap32]
  apply bv_ext_getLsbD
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, ↓reduceIte,
    decide_true, Bool.true_and]

private theorem getLsbD_rev16_64 (v : BitVec 64) {i : Nat} (hi : i < 64) :
    (AsmCore.rev16_64 v).getLsbD i = v.getLsbD (16 * (i / 16) + (1 - (i % 16) / 8) * 8 + i % 8) := by
  unfold AsmCore.rev16_64
  rw [getLsbD_append8 _ _ _ _ _ _ _ _ hi]
  by_cases h0 : i < 8
  · simp only [h0, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and]; congr 1; omega
  · simp only [h0, ↓reduceIte]
    by_cases h1 : i < 16
    · simp only [h1, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i < 24
      · simp only [h2, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 16 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : i < 32
        · simp only [h3, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 24 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
        · simp only [h3, ↓reduceIte]
          by_cases h4 : i < 40
          · simp only [h4, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 32 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
          · simp only [h4, ↓reduceIte]
            by_cases h5 : i < 48
            · simp only [h5, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 40 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
            · simp only [h5, ↓reduceIte]
              by_cases h6 : i < 56
              · simp only [h6, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 48 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
              · simp only [h6, ↓reduceIte, BitVec.getLsbD_extractLsb', show i - 56 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega

/-- `AsmCore.rev16_64` byte-swaps each 16-bit lane independently. -/
theorem rev16_64_eq_append_bswap16 (v : BitVec 64) :
    AsmCore.rev16_64 v =
      AtomSep.Pure.bswap16 (v.extractLsb' 48 16) ++
      AtomSep.Pure.bswap16 (v.extractLsb' 32 16) ++
      AtomSep.Pure.bswap16 (v.extractLsb' 16 16) ++
      AtomSep.Pure.bswap16 (v.truncate 16) := by
  apply bv_ext_getLsbD
  intro i hi
  rw [getLsbD_rev16_64 v hi]
  simp only [BitVec.getLsbD_append]
  by_cases h0 : i < 16
  · simp only [h0, ↓reduceIte, AtomSep.Pure.getLsbD_bswap16 _ h0, BitVec.getLsbD_setWidth,
      show (1 - i / 8) * 8 + i % 8 < 16 by omega, decide_true, Bool.true_and]
    congr 1; omega
  · simp only [h0, ↓reduceIte]
    by_cases h1 : i - 16 < 16
    · simp only [h1, ↓reduceIte, AtomSep.Pure.getLsbD_bswap16 _ h1, BitVec.getLsbD_extractLsb',
        show (1 - (i - 16) / 8) * 8 + (i - 16) % 8 < 16 by omega, decide_true, Bool.true_and]
      congr 1; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i - 16 - 16 < 16
      · simp only [h2, ↓reduceIte, AtomSep.Pure.getLsbD_bswap16 _ h2, BitVec.getLsbD_extractLsb',
          show (1 - (i - 16 - 16) / 8) * 8 + (i - 16 - 16) % 8 < 16 by omega, decide_true, Bool.true_and]
        congr 1; omega
      · simp only [h2, ↓reduceIte, AtomSep.Pure.getLsbD_bswap16 _ (show i - 16 - 16 - 16 < 16 by omega),
          BitVec.getLsbD_extractLsb',
          show (1 - (i - 16 - 16 - 16) / 8) * 8 + (i - 16 - 16 - 16) % 8 < 16 by omega,
          decide_true, Bool.true_and]
        congr 1; omega

/-- Truncating `AsmCore.rev16_64 v` to 16 bits equals `AtomSep.Pure.bswap16 (v.truncate 16)`. -/
theorem truncate16_rev16_64 (v : BitVec 64) :
    (AsmCore.rev16_64 v).truncate 16 = AtomSep.Pure.bswap16 (v.truncate 16) := by
  rw [rev16_64_eq_append_bswap16]
  apply bv_ext_getLsbD
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, ↓reduceIte,
    decide_true, Bool.true_and]

private theorem forIn_reverseBits_getLsbD {n : Nat} (x : BitVec n)
    (xs : List Nat) (hxs : ∀ i ∈ xs, i < n) (acc : BitVec n) {j : Nat} (hj : j < n) :
    BitVec.getLsbD
      (forIn (m := Id) xs acc (fun i a =>
        if x.getLsbD i = true then pure (ForInStep.yield (a ||| 1#n <<< (n - 1 - i)))
        else pure (ForInStep.yield a))) j =
      (acc.getLsbD j || (xs.any (fun i => decide (i = n - 1 - j)) && x.getLsbD (n - 1 - j))) := by
  induction xs generalizing acc with
  | nil => simp [pure]
  | cons i rest ih =>
    have hi : i < n := hxs i List.mem_cons_self
    have hrest : ∀ k ∈ rest, k < n := fun k hk => hxs k (List.mem_cons_of_mem i hk)
    simp only [List.forIn_cons, List.any_cons]
    cases hbit : x.getLsbD i
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      rw [ih hrest acc]
      by_cases heq : i = n - 1 - j
      · subst heq; simp [hbit]
      · simp [heq]
    · simp only [↓reduceIte, pure_bind]
      rw [ih hrest (acc ||| 1#n <<< (n - 1 - i))]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
      by_cases heq : i = n - 1 - j
      · subst heq
        have hsub : n - 1 - (n - 1 - j) = j := by omega
        have hnotlt : ¬(j < j) := Nat.lt_irrefl j
        have hn : 0 < n := by omega
        simp [hsub, hnotlt, hbit, hn]
      · have hzero : (!decide (j < n - 1 - i) && (1#n).getLsbD (j - (n - 1 - i))) = false := by
          by_cases hlt : j < n - 1 - i
          · simp [hlt]
          · have htb : Nat.testBit 1 (j - (n - 1 - i)) = false := by
              cases h : Nat.testBit 1 (j - (n - 1 - i))
              · rfl
              · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega
            simp [hlt, BitVec.getLsbD_ofNat, htb]
        rw [hzero]
        simp [heq]

/-- `AsmCore.reverseBits` equals standard `BitVec.reverse` for every bit-width `n`. -/
theorem reverseBits_eq_reverse {n : Nat} (x : BitVec n) :
    AsmCore.reverseBits x = x.reverse := by
  apply bv_ext_getLsbD
  intro j hj
  rw [AtomSep.Pure.getLsbD_reverse_lt x hj]
  unfold AsmCore.reverseBits
  simp only [Id.run, bind_pure, Std.Legacy.Range.forIn_eq_forIn_range']
  have hsize : [:n].size = n := by simp [Std.Legacy.Range.size]
  rw [hsize]
  have hxs : ∀ i ∈ List.range' 0 n 1, i < n := by
    intro i hi
    simp only [List.mem_range'] at hi
    omega
  rw [forIn_reverseBits_getLsbD x (List.range' 0 n 1) hxs 0 hj]
  have hany : (List.range' 0 n 1).any (fun i => decide (i = n - 1 - j)) = true := by
    rw [List.any_eq_true]
    refine ⟨n - 1 - j, ?_, by simp⟩
    simp only [List.mem_range']
    exact ⟨n - 1 - j, by omega, by omega⟩
  simp [hany]

/-! ## 3. Leading-Zero Count (`AsmCore.countLeadingZeros`) Bounds -/

private theorem clz_loop_le {n : Nat} (bv : BitVec n) :
    ∀ k, k ≤ n → AsmCore.countLeadingZeros.loop bv k ≤ n := by
  intro k hk
  induction k with
  | zero => exact Nat.le_refl n
  | succ k' ih =>
    unfold AsmCore.countLeadingZeros.loop
    split
    · omega
    · exact ih (by omega)

/-- `AsmCore.countLeadingZeros bv` (`CLZ`, `clz32`, `clz64`) is always at most the bit-width `n`. -/
theorem countLeadingZeros_le {n : Nat} (bv : BitVec n) :
    AsmCore.countLeadingZeros bv ≤ n :=
  clz_loop_le bv n (Nat.le_refl n)

private theorem clz_loop_eq_n_iff {n : Nat} (bv : BitVec n) :
    ∀ k, k ≤ n → (AsmCore.countLeadingZeros.loop bv k = n ↔ ∀ i < k, bv.getLsbD i = false) := by
  intro k hk
  induction k with
  | zero =>
    unfold AsmCore.countLeadingZeros.loop
    simp
  | succ k' ih =>
    unfold AsmCore.countLeadingZeros.loop
    cases hb : bv.getLsbD k'
    · simp only [Bool.false_eq_true, ↓reduceIte, ih (by omega)]
      constructor
      · intro h i hi
        by_cases heq : i = k'
        · subst heq; exact hb
        · exact h i (by omega)
      · intro h i hi; exact h i (by omega)
    · simp only [↓reduceIte]
      constructor
      · intro h; omega
      · intro h; have := h k' (by omega); simp [hb] at this

/-- `AsmCore.countLeadingZeros bv = n` (`CLZ`, `clz32`, `clz64`) iff `bv = 0`. -/
theorem countLeadingZeros_eq_width_iff {n : Nat} (bv : BitVec n) :
    AsmCore.countLeadingZeros bv = n ↔ bv = 0 := by
  unfold AsmCore.countLeadingZeros
  rw [clz_loop_eq_n_iff bv n (Nat.le_refl n)]
  constructor
  · intro h
    ext i hi
    rw [← BitVec.getLsbD_eq_getElem hi, h i hi]
    simp
  · intro h i hi
    subst h; simp

/-- Nonzero bitvectors have strictly fewer than `n` leading zeros (`CLZ`, `clz32`, `clz64`). -/
theorem countLeadingZeros_lt_of_ne_zero {n : Nat} {bv : BitVec n} (hne : bv ≠ 0) :
    AsmCore.countLeadingZeros bv < n := by
  have hle := countLeadingZeros_le bv
  have hne' : AsmCore.countLeadingZeros bv ≠ n :=
    fun h => hne ((countLeadingZeros_eq_width_iff bv).mp h)
  omega

private theorem clz_loop_spec {n : Nat} (bv : BitVec n) :
    ∀ k, k ≤ n → (∃ i < k, bv.getLsbD i = true) →
      let c := AsmCore.countLeadingZeros.loop bv k
      c < n ∧ n - 1 - c < k ∧ bv.getLsbD (n - 1 - c) = true ∧
        ∀ j, n - 1 - c < j → j < k → bv.getLsbD j = false := by
  intro k hk hex
  induction k with
  | zero =>
    obtain ⟨i, hi, _⟩ := hex; omega
  | succ k' ih =>
    unfold AsmCore.countLeadingZeros.loop
    cases hb : bv.getLsbD k'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ i < k', bv.getLsbD i = true := by
        obtain ⟨i, hi, hbi⟩ := hex
        by_cases heq : i = k'
        · subst heq; simp [hb] at hbi
        · exact ⟨i, by omega, hbi⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) hex'
      refine ⟨h1, by omega, h3, fun j hj1 hj2 => ?_⟩
      by_cases heq : j = k'
      · subst heq; exact hb
      · exact h4 j hj1 (by omega)
    · simp only [↓reduceIte]
      have hsub : n - 1 - (n - 1 - k') = k' := by omega
      refine ⟨by omega, by omega, ?_, fun j hj1 hj2 => by omega⟩
      rw [hsub]; exact hb

private theorem toNat_lt_pow_of_high_bits_false {n : Nat} (bv : BitVec n) {m : Nat} (hm : m ≤ n)
    (h : ∀ j, m ≤ j → j < n → bv.getLsbD j = false) : bv.toNat < 2 ^ m := by
  have hmod : bv.toNat % 2 ^ m = bv.toNat := by
    have heq : (bv.setWidth m).setWidth n = bv := by
      ext i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
      by_cases him : i < m
      · simp [him, hi]
      · simp only [him, hi, decide_true, decide_false, Bool.false_and, Bool.and_false]
        exact (h i (by omega) hi).symm
    have htn := congrArg BitVec.toNat heq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m))
          (Nat.pow_le_pow_right (by decide) hm))] at htn
    exact htn
  rw [← hmod]
  exact Nat.mod_lt _ (Nat.two_pow_pos m)

private theorem pow_le_toNat_of_getLsbD_true {n : Nat} (bv : BitVec n) {i : Nat}
    (hb : bv.getLsbD i = true) : 2 ^ i ≤ bv.toNat := by
  change bv.toNat.testBit i = true at hb
  have hdiv : bv.toNat / 2 ^ i % 2 = 1 := by
    simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using hb
  have hpos : 1 ≤ bv.toNat / 2 ^ i := by
    cases hq : bv.toNat / 2 ^ i
    · rw [hq] at hdiv; simp at hdiv
    · omega
  have h1 := Nat.mul_le_mul_left (2 ^ i) hpos
  rw [Nat.mul_one] at h1
  have h2 := Nat.div_add_mod bv.toNat (2 ^ i)
  omega

/-- Tight power-of-two bracket for `AsmCore.countLeadingZeros` (`CLZ`, `clz32`, `clz64`):
    for any nonzero `bv : BitVec n`, `2 ^ (n - 1 - clz bv) ≤ bv.toNat < 2 ^ (n - clz bv)`. -/
theorem countLeadingZeros_pow2_bounds {n : Nat} {bv : BitVec n} (hne : bv ≠ 0) :
    2 ^ (n - 1 - AsmCore.countLeadingZeros bv) ≤ bv.toNat ∧
      bv.toNat < 2 ^ (n - AsmCore.countLeadingZeros bv) := by
  have hex : ∃ i < n, bv.getLsbD i = true := by
    apply Classical.byContradiction
    intro hno
    apply hne
    apply (countLeadingZeros_eq_width_iff bv).mp
    unfold AsmCore.countLeadingZeros
    rw [clz_loop_eq_n_iff bv n (Nat.le_refl n)]
    intro i hi
    cases hb : bv.getLsbD i
    · rfl
    · exact False.elim (hno ⟨i, hi, hb⟩)
  obtain ⟨hc, _, hset, habove⟩ := clz_loop_spec bv n (Nat.le_refl n) hex
  change 2 ^ (n - 1 - AsmCore.countLeadingZeros.loop bv n) ≤ bv.toNat ∧
      bv.toNat < 2 ^ (n - AsmCore.countLeadingZeros.loop bv n)
  refine ⟨pow_le_toNat_of_getLsbD_true bv hset, ?_⟩
  apply toNat_lt_pow_of_high_bits_false bv (by omega)
  intro j hj1 hj2
  exact habove j (by omega) hj2

end AtomSep.BV
