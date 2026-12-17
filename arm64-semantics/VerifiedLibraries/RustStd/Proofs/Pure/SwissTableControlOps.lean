/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl

/-!
# Pure 8-Lane AArch64 NEON Control-Group Mask & Bitmask Operations (`Pure.SwissTableControlOps`)

Pure bitvector models and kernel-checked identities for 8-byte AArch64 NEON SwissTable control-group
matching, bitmask iteration, and `rehash_in_place` conversion:
1. Pure evaluators (`rbit64`, `clz64`, `clz8`, `lowestSetBit8`, `mkByte8`, `packMask8`,
   `expandByteMask`, `expandHighBitMask`, `pureMapSimdLanes`, `pureZipSimdLanes`,
   `pureCmltZero8b`, `pureCmgeZero8b`, `pureUmaxv8b`),
2. High-level control-group match predicates (`matchByte`, `matchEmpty`, `matchEmptyOrDeleted`,
   `matchFull`) and their equivalence to NEON `CMEQ`, `CMLT #0`, `CMGE #0`, and `UMAXV`,
3. Bitmask iteration (`rbit64`, `clz64`, `(m - 1) &&& m`) and leading/trailing empty-count
   identities, plus `clz64_of_sandwiched` for power-of-two rounding,
4. 8-byte NEON `CMLT + ORR #0x80` control-byte conversion (`rehashCtrlWord64_leBytes64`).

Imports only `ProofLib.Pure` and `VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.SwissTable

/-! ## 1. Pure 8-Lane NEON & Bitmask Evaluators -/

/-- Pure 64-bit bit-reverse (`RBIT Xd, Xn`, matching `Arm64.reverseBits`). -/
@[expose] def rbit64 (bv : BitVec 64) : BitVec 64 :=
  Id.run do
    let mut acc : BitVec 64 := 0
    for i in [0:64] do
      if bv.getLsbD i then
        acc := acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))
    return acc

/-- Pure 64-bit count-leading-zeros (`CLZ Xd, Xn`, matching `Arm64.countLeadingZeros`). -/
@[expose] def clz64 (bv : BitVec 64) : Nat :=
  let rec loop (k : Nat) : Nat :=
    match k with
    | 0 => 64
    | k' + 1 =>
      if bv.getLsbD k' then 64 - 1 - k'
      else loop k'
  loop 64

/-- Pure 8-bit count-leading-zeros (`0..8`) for 8-lane summary masks. -/
@[expose] def clz8 (m8 : BitVec 8) : Nat :=
  if m8.getLsbD 7 then 0
  else if m8.getLsbD 6 then 1
  else if m8.getLsbD 5 then 2
  else if m8.getLsbD 4 then 3
  else if m8.getLsbD 3 then 4
  else if m8.getLsbD 2 then 5
  else if m8.getLsbD 1 then 6
  else if m8.getLsbD 0 then 7
  else 8

/-- Lowest set bit (`0..7`) of an 8-bit lane mask, or `8` when `m8 = 0#8`. -/
@[expose] def lowestSetBit8 (m8 : BitVec 8) : Nat :=
  if m8.getLsbD 0 then 0
  else if m8.getLsbD 1 then 1
  else if m8.getLsbD 2 then 2
  else if m8.getLsbD 3 then 3
  else if m8.getLsbD 4 then 4
  else if m8.getLsbD 5 then 5
  else if m8.getLsbD 6 then 6
  else if m8.getLsbD 7 then 7
  else 8

/-- Pack 8 booleans (`b7` MSB .. `b0` LSB) into an 8-bit mask. -/
@[expose] def mkByte8 (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) : BitVec 8 :=
  BitVec.ofBool b7 ++ BitVec.ofBool b6 ++
  BitVec.ofBool b5 ++ BitVec.ofBool b4 ++
  BitVec.ofBool b3 ++ BitVec.ofBool b2 ++
  BitVec.ofBool b1 ++ BitVec.ofBool b0

/-- Pack a lane predicate `0..7 → Bool` into an 8-bit mask (`bit i = pred i`). -/
@[expose] def packMask8 (pred : Nat → Bool) : BitVec 8 :=
  mkByte8 (pred 7) (pred 6) (pred 5) (pred 4) (pred 3) (pred 2) (pred 1) (pred 0)

/-- Expand an 8-bit lane mask to 8 bytes of `0xff` / `0x00` (`CMEQ` / `CMLT` / `CMGE` output). -/
@[expose] def expandByteMask (m8 : BitVec 8) : BitVec 64 :=
  (if m8.getLsbD 7 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 6 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 5 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 4 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 3 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 2 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 1 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 0 then 0xff#8 else 0x00#8)

/-- Expand an 8-bit lane mask to 8 bytes of `0x80` / `0x00` (`& BITMASK_MASK`). -/
@[expose] def expandHighBitMask (m8 : BitVec 8) : BitVec 64 :=
  (if m8.getLsbD 7 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 6 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 5 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 4 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 3 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 2 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 1 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 0 then 0x80#8 else 0x00#8)

/-- Pure unary SIMD lane mapper (matching `Arm64.mapSimdLanes`). -/
@[expose] def pureMapSimdLanes (q : Bool) (esize : Nat) (v : BitVec 128)
    (f : BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:numLanes] do
      let lane := (v >>> (i * esize)) &&& mask
      let outLane := (f lane) &&& mask
      acc := acc ||| (outLane <<< (i * esize))
    return acc

/-- Pure binary SIMD lane zipper (matching `Arm64.zipSimdLanes`). -/
@[expose] def pureZipSimdLanes (q : Bool) (esize : Nat) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:numLanes] do
      let a := (vn >>> (i * esize)) &&& mask
      let b := (vm >>> (i * esize)) &&& mask
      let outLane := (f a b) &&& mask
      acc := acc ||| (outLane <<< (i * esize))
    return acc

/-- Pure 128-bit `CMLT Vd.8B, Vn.8B, #0` (upper 64 bits zeroed). -/
@[expose] def pureCmltZero8b (vn : BitVec 128) : BitVec 128 :=
  pureMapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)

/-- Pure 128-bit `CMGE Vd.8B, Vn.8B, #0` (upper 64 bits zeroed). -/
@[expose] def pureCmgeZero8b (vn : BitVec 128) : BitVec 128 :=
  pureMapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)

/-- Pure 128-bit `UMAXV Bd, Vn.8B` (unsigned maximum across lanes `0..7`, upper 120 bits zeroed). -/
@[expose] def pureUmaxv8b (vn : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut cur : BitVec 128 := 0#128
    for i in [0:8] do
      let lane := (vn >>> (i * 8)) &&& 0xff#128
      if BitVec.ult cur lane then
        cur := lane
    return cur

/-! ## 2. High-Level Control-Group Match Predicates -/

/-- 8-bit lane mask selecting all lanes of group word `w` equal to `tag`. -/
@[expose] def matchByte (w : BitVec 64) (tag : BitVec 8) : BitVec 8 :=
  packMask8 (fun i => byteLane64 w i == tag)

/-- 8-bit lane mask selecting all `TAG_EMPTY` (`0xff`) lanes of group word `w`. -/
@[expose] def matchEmpty (w : BitVec 64) : BitVec 8 :=
  matchByte w TAG_EMPTY

/-- 8-bit lane mask selecting all special (`TAG_EMPTY` or `TAG_DELETED`, bit 7 set) lanes of `w`. -/
@[expose] def matchEmptyOrDeleted (w : BitVec 64) : BitVec 8 :=
  packMask8 (fun i => (byteLane64 w i).getLsbD 7)

/-- 8-bit lane mask selecting all full (bit 7 clear) lanes of `w`. -/
@[expose] def matchFull (w : BitVec 64) : BitVec 8 :=
  packMask8 (fun i => !(byteLane64 w i).getLsbD 7)

private theorem mkByte8_getLsbD_fin :
    ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 0 = b0 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 1 = b1 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 2 = b2 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 3 = b3 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 4 = b4 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 5 = b5 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 6 = b6 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 7 = b7 := by
  intro b7 b6 b5 b4 b3 b2 b1 b0
  unfold mkByte8
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofBool]
  exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

private theorem mkByte8_surj (m8 : BitVec 8) :
    m8 = mkByte8 (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
                 (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0) := by
  have h := mkByte8_getLsbD_fin
    (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
    (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  match i, hi with
  | 0, _ => exact h.1.symm
  | 1, _ => exact h.2.1.symm
  | 2, _ => exact h.2.2.1.symm
  | 3, _ => exact h.2.2.2.1.symm
  | 4, _ => exact h.2.2.2.2.1.symm
  | 5, _ => exact h.2.2.2.2.2.1.symm
  | 6, _ => exact h.2.2.2.2.2.2.1.symm
  | 7, _ => exact h.2.2.2.2.2.2.2.symm

theorem packMask8_getLsbD (pred : Nat → Bool) {i : Nat} (hi : i < 8) :
    (packMask8 pred).getLsbD i = pred i := by
  have h := mkByte8_getLsbD_fin
    (pred 7) (pred 6) (pred 5) (pred 4) (pred 3) (pred 2) (pred 1) (pred 0)
  unfold packMask8
  match i, hi with
  | 0, _ => exact h.1
  | 1, _ => exact h.2.1
  | 2, _ => exact h.2.2.1
  | 3, _ => exact h.2.2.2.1
  | 4, _ => exact h.2.2.2.2.1
  | 5, _ => exact h.2.2.2.2.2.1
  | 6, _ => exact h.2.2.2.2.2.2.1
  | 7, _ => exact h.2.2.2.2.2.2.2

theorem packMask8_eq_zero_iff (pred : Nat → Bool) :
    packMask8 pred = 0#8 ↔ ∀ i : Nat, i < 8 → pred i = false := by
  constructor
  · intro h i hi
    have hb := congrArg (fun x => x.getLsbD i) h
    simpa [packMask8_getLsbD pred hi] using hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [packMask8_getLsbD pred hi, h i hi]
    simp

theorem packMask8_ne_zero_iff (pred : Nat → Bool) :
    packMask8 pred ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ pred i = true := by
  constructor
  · intro hne
    exact Classical.byContradiction fun hall =>
      hne ((packMask8_eq_zero_iff pred).mpr fun i hi =>
        match hp : pred i with
        | false => rfl
        | true => False.elim (hall ⟨i, hi, hp⟩))
  · rintro ⟨i, hi, hp⟩ h0
    have hf := (packMask8_eq_zero_iff pred).mp h0 i hi
    rw [hp] at hf
    exact Bool.noConfusion hf

theorem matchByte_getLsbD (w : BitVec 64) (tag : BitVec 8) {i : Nat} (hi : i < 8) :
    (matchByte w tag).getLsbD i = (byteLane64 w i == tag) :=
  packMask8_getLsbD _ hi

theorem matchEmpty_getLsbD (w : BitVec 64) {i : Nat} (hi : i < 8) :
    (matchEmpty w).getLsbD i = (byteLane64 w i == TAG_EMPTY) :=
  matchByte_getLsbD w TAG_EMPTY hi

theorem matchEmptyOrDeleted_getLsbD (w : BitVec 64) {i : Nat} (hi : i < 8) :
    (matchEmptyOrDeleted w).getLsbD i = (byteLane64 w i).getLsbD 7 :=
  packMask8_getLsbD _ hi

theorem matchFull_getLsbD (w : BitVec 64) {i : Nat} (hi : i < 8) :
    (matchFull w).getLsbD i = !(byteLane64 w i).getLsbD 7 :=
  packMask8_getLsbD _ hi

theorem matchByte_ne_zero_iff (w : BitVec 64) (tag : BitVec 8) :
    matchByte w tag ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ byteLane64 w i = tag := by
  rw [matchByte, packMask8_ne_zero_iff]
  constructor
  · rintro ⟨i, hi, heq⟩; exact ⟨i, hi, eq_of_beq heq⟩
  · rintro ⟨i, hi, heq⟩; exact ⟨i, hi, by simp [heq]⟩

theorem matchEmpty_ne_zero_iff (w : BitVec 64) :
    matchEmpty w ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ byteLane64 w i = TAG_EMPTY :=
  matchByte_ne_zero_iff w TAG_EMPTY

theorem matchEmptyOrDeleted_ne_zero_iff (w : BitVec 64) :
    matchEmptyOrDeleted w ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ isSpecialTag (byteLane64 w i) = true :=
  packMask8_ne_zero_iff _

theorem matchFull_ne_zero_iff (w : BitVec 64) :
    matchFull w ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ isFullTag (byteLane64 w i) = true :=
  packMask8_ne_zero_iff _

theorem matchFull_eq_not_matchEmptyOrDeleted (w : BitVec 64) :
    matchFull w = ~~~(matchEmptyOrDeleted w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [matchFull_getLsbD w hi, BitVec.getLsbD_not, matchEmptyOrDeleted_getLsbD w hi]
  simp [hi]

/-! ## 3. NEON Instruction-to-Mask Equivalence (`CMEQ`, `CMLT #0`, `CMGE #0`, `UMAXV`) -/

private theorem append8_getLsbD (b7 b6 b5 b4 b3 b2 b1 b0 : BitVec 8) {i : Nat} (hi : i < 64) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).getLsbD i =
      match i / 8 with
      | 0 => b0.getLsbD (i % 8)
      | 1 => b1.getLsbD (i % 8)
      | 2 => b2.getLsbD (i % 8)
      | 3 => b3.getLsbD (i % 8)
      | 4 => b4.getLsbD (i % 8)
      | 5 => b5.getLsbD (i % 8)
      | 6 => b6.getLsbD (i % 8)
      | _ => b7.getLsbD (i % 8) := by
  simp only [BitVec.getLsbD_append]
  have hcases : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
      i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;>
    simp only [h, show i % 8 = i - 8 * (i / 8) by omega] <;>
    (repeat' (first | simp only [show i < 8 by omega, ↓reduceIte]
                    | simp only [show ¬(i < 8) by omega, ↓reduceIte]
                    | simp only [show i - 8 < 8 by omega, ↓reduceIte]
                    | simp only [show ¬(i - 8 < 8) by omega, ↓reduceIte]
                    | simp only [show i - 8 - 8 < 8 by omega, ↓reduceIte]
                    | simp only [show ¬(i - 8 - 8 < 8) by omega, ↓reduceIte]
                    | simp only [show i - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                    | simp only [show ¬(i - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
                    | simp only [show i - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                    | simp only [show ¬(i - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
                    | simp only [show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                    | simp only [show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte]
                    | simp only [show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, ↓reduceIte]
                    | simp only [show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, ↓reduceIte])) <;>
    congr 1 <;> omega

private theorem getLsbD_ff8 {j : Nat} (hj : j < 8) : (0xff#8).getLsbD j = true := by
  have heq : (0xff#8 : BitVec 8) = BitVec.allOnes 8 := rfl
  rw [heq, BitVec.getLsbD_allOnes]; simp [hj]

private theorem getLsbD_808 {j : Nat} (hj : j < 8) : (0x80#8).getLsbD j = decide (j = 7) := by
  have aux : ∀ k : Fin 8, (0x80#8).getLsbD k.val = decide (k.val = 7) := by decide
  exact aux ⟨j, hj⟩

private theorem getLsbD_zero8 (j : Nat) : (0x00#8).getLsbD j = false := BitVec.getLsbD_zero

private theorem getLsbD_ite8 (b : Bool) (t f : BitVec 8) (j : Nat) :
    (if b then t else f).getLsbD j = if b then t.getLsbD j else f.getLsbD j := by
  cases b <;> rfl

private theorem expandByteMask_getLsbD (m8 : BitVec 8) {i : Nat} (hi : i < 64) :
    (expandByteMask m8).getLsbD i = m8.getLsbD (i / 8) := by
  unfold expandByteMask
  rw [append8_getLsbD _ _ _ _ _ _ _ _ hi]
  have hmod : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hcases : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
      i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;>
    (rw [h]; simp only [getLsbD_ite8, getLsbD_ff8 hmod, getLsbD_zero8];
     cases m8.getLsbD _ <;> simp only [Bool.false_eq_true, ↓reduceIte])

private theorem expandHighBitMask_getLsbD (m8 : BitVec 8) {i : Nat} (hi : i < 64) :
    (expandHighBitMask m8).getLsbD i = (decide (i % 8 = 7) && m8.getLsbD (i / 8)) := by
  unfold expandHighBitMask
  rw [append8_getLsbD _ _ _ _ _ _ _ _ hi]
  have hmod : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hcases : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
      i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;>
    (rw [h]; simp only [getLsbD_ite8, getLsbD_808 hmod, getLsbD_zero8];
     cases m8.getLsbD _ <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false])

private theorem BITMASK_MASK_getLsbD {i : Nat} (hi : i < 64) :
    BITMASK_MASK.getLsbD i = decide (i % 8 = 7) := by
  have aux : ∀ k : Fin 64, BITMASK_MASK.getLsbD k.val = decide (k.val % 8 = 7) := by decide
  exact aux ⟨i, hi⟩

@[simp] theorem expandByteMask_and_bitmask (m8 : BitVec 8) :
    expandByteMask m8 &&& BITMASK_MASK = expandHighBitMask m8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, expandByteMask_getLsbD m8 hi, BITMASK_MASK_getLsbD hi,
      expandHighBitMask_getLsbD m8 hi, Bool.and_comm]

@[simp] theorem expandByteMask_eq_zero_iff (m8 : BitVec 8) :
    expandByteMask m8 = 0#64 ↔ m8 = 0#8 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hb := congrArg (fun v => v.getLsbD (k * 8)) h
    rw [expandByteMask_getLsbD m8 (by omega), show k * 8 / 8 = k by omega] at hb
    simpa using hb
  · intro h; subst h; decide

@[simp] theorem expandHighBitMask_eq_zero_iff (m8 : BitVec 8) :
    expandHighBitMask m8 = 0#64 ↔ m8 = 0#8 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hb := congrArg (fun v => v.getLsbD (k * 8 + 7)) h
    rw [expandHighBitMask_getLsbD m8 (by omega),
        show (k * 8 + 7) % 8 = 7 by omega, show (k * 8 + 7) / 8 = k by omega] at hb
    simpa using hb
  · intro h; subst h; decide

private theorem pureMapSimdLanes_false8_unroll (v : BitVec 128) (f : BitVec 128 → BitVec 128) :
    pureMapSimdLanes false 8 v f =
      let m : BitVec 128 := 0xff#128
      let laneOut (i : Nat) := ((f ((v >>> (i * 8)) &&& m)) &&& m) <<< (i * 8)
      (((((((laneOut 0 ||| laneOut 1) ||| laneOut 2) ||| laneOut 3) |||
          laneOut 4) ||| laneOut 5) ||| laneOut 6) ||| laneOut 7) := by
  have h8 : pureMapSimdLanes false 8 v f =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i acc =>
        let lane := (v >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let outLane := (f lane) &&& ((1#128 <<< 8) - 1#128)
        Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) := by
    unfold pureMapSimdLanes
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    rfl
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  rw [h8]
  simp only [hm, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
             Id.run, pure, Pure.pure, bind, Bind.bind, BitVec.zero_or]

private theorem pureZipSimdLanes_false8_unroll (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    pureZipSimdLanes false 8 vn vm f =
      let m : BitVec 128 := 0xff#128
      let laneOut (i : Nat) :=
        ((f ((vn >>> (i * 8)) &&& m) ((vm >>> (i * 8)) &&& m)) &&& m) <<< (i * 8)
      (((((((laneOut 0 ||| laneOut 1) ||| laneOut 2) ||| laneOut 3) |||
          laneOut 4) ||| laneOut 5) ||| laneOut 6) ||| laneOut 7) := by
  have h8 : pureZipSimdLanes false 8 vn vm f =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i acc =>
        let a := (vn >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let b := (vm >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let outLane := (f a b) &&& ((1#128 <<< 8) - 1#128)
        Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) := by
    unfold pureZipSimdLanes
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    rfl
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  rw [h8]
  simp only [hm, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
             Id.run, pure, Pure.pure, bind, Bind.bind, BitVec.zero_or]

private theorem lane128_of_zeroExtend64 (w : BitVec 64) {i : Nat} (hi : i < 8) :
    ((w.zeroExtend 128) >>> (i * 8)) &&& 0xff#128 = (byteLane64 w i).zeroExtend 128 := by
  have _ := hi
  unfold byteLane64
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases hj8 : j < 8
  · have h8_128 : (0xff#128).getLsbD j = true := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hj, hj8]
    have hadd : i * 8 + j < 128 := by omega
    simp only [hj, hj8, hadd, h8_128, decide_true, Bool.true_and, Bool.and_true]
  · have h8_128 : (0xff#128).getLsbD j = false := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hj, hj8]
    simp only [hj, hj8, h8_128, decide_false, Bool.false_and, Bool.and_false]

private theorem getLsbD_lane_shl128 (x : BitVec 128) (sh j : Nat) :
    (((x &&& 0xff#128) <<< sh).getLsbD j) =
      (decide (j < 128) && decide (sh ≤ j) && decide (j - sh < 8) && x.getLsbD (j - sh)) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  by_cases hj : j < 128
  · by_cases hge : sh ≤ j
    · by_cases hlt8 : j - sh < 8
      · have hff : (0xff#128).getLsbD (j - sh) = true := by
          have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
          rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hlt8, show j - sh < 128 by omega]
        simp [hj, hge, hlt8, hff]
      · have hff : (0xff#128).getLsbD (j - sh) = false := by
          have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
          rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hlt8]
        simp [hj, hge, hlt8, hff]
    · simp [hj, hge]
  · simp [hj]

private theorem or_lanes_eq_expandByteMask (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) :
    let f (b : Bool) (sh : Nat) : BitVec 128 :=
      (((if b then 0xff#128 else 0#128) &&& 0xff#128) <<< sh)
    (((((((f p0 0 ||| f p1 8) ||| f p2 16) ||| f p3 24) |||
        f p4 32) ||| f p5 40) ||| f p6 48) ||| f p7 56) =
      (expandByteMask (mkByte8 p7 p6 p5 p4 p3 p2 p1 p0)).zeroExtend 128 := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hj,
    decide_true, Bool.true_and,
    getLsbD_lane_shl128 _ 0 j, getLsbD_lane_shl128 _ 8 j, getLsbD_lane_shl128 _ 16 j,
    getLsbD_lane_shl128 _ 24 j, getLsbD_lane_shl128 _ 32 j, getLsbD_lane_shl128 _ 40 j,
    getLsbD_lane_shl128 _ 48 j, getLsbD_lane_shl128 _ 56 j, Nat.sub_zero]
  have hff8 : ∀ r, r < 8 → (0xff#128).getLsbD r = true := fun r hr => by
    have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
    rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hr, show r < 128 by omega]
  by_cases hj64 : j < 64
  · rw [expandByteMask_getLsbD _ hj64]
    have hmk := mkByte8_getLsbD_fin p7 p6 p5 p4 p3 p2 p1 p0
    have hcases : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨
        j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · rw [h, hmk.1]; cases p0 <;> simp [show j < 8 by omega, show ¬(8 ≤ j) by omega, show ¬(16 ≤ j) by omega,
        show ¬(24 ≤ j) by omega, show ¬(32 ≤ j) by omega, show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega,
        show ¬(56 ≤ j) by omega, hff8 j (by omega)]
    · rw [h, hmk.2.1]; cases p1 <;> simp [show ¬(j < 8) by omega, show 8 ≤ j by omega, show j - 8 < 8 by omega,
        show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega, show ¬(32 ≤ j) by omega, show ¬(40 ≤ j) by omega,
        show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega, hff8 (j - 8) (by omega)]
    · rw [h, hmk.2.2.1]; cases p2 <;> simp [show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega,
        show 16 ≤ j by omega, show j - 16 < 8 by omega, show ¬(24 ≤ j) by omega, show ¬(32 ≤ j) by omega,
        show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega, hff8 (j - 16) (by omega)]
    · rw [h, hmk.2.2.2.1]; cases p3 <;> simp [show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega,
        show ¬(j - 16 < 8) by omega, show 24 ≤ j by omega, show j - 24 < 8 by omega, show ¬(32 ≤ j) by omega,
        show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega, hff8 (j - 24) (by omega)]
    · rw [h, hmk.2.2.2.2.1]; cases p4 <;> simp [show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega,
        show ¬(j - 16 < 8) by omega, show ¬(j - 24 < 8) by omega, show 32 ≤ j by omega, show j - 32 < 8 by omega,
        show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega, hff8 (j - 32) (by omega)]
    · rw [h, hmk.2.2.2.2.2.1]; cases p5 <;> simp [show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega,
        show ¬(j - 16 < 8) by omega, show ¬(j - 24 < 8) by omega, show ¬(j - 32 < 8) by omega,
        show 40 ≤ j by omega, show j - 40 < 8 by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega,
        hff8 (j - 40) (by omega)]
    · rw [h, hmk.2.2.2.2.2.2.1]; cases p6 <;> simp [show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega,
        show ¬(j - 16 < 8) by omega, show ¬(j - 24 < 8) by omega, show ¬(j - 32 < 8) by omega,
        show ¬(j - 40 < 8) by omega, show 48 ≤ j by omega, show j - 48 < 8 by omega, show ¬(56 ≤ j) by omega,
        hff8 (j - 48) (by omega)]
    · rw [h, hmk.2.2.2.2.2.2.2]; cases p7 <;> simp [show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega,
        show ¬(j - 16 < 8) by omega, show ¬(j - 24 < 8) by omega, show ¬(j - 32 < 8) by omega,
        show ¬(j - 40 < 8) by omega, show ¬(j - 48 < 8) by omega, show 56 ≤ j by omega, show j - 56 < 8 by omega,
        hff8 (j - 56) (by omega)]
  · rw [BitVec.getLsbD_of_ge (expandByteMask _) j (by omega)]
    simp [show ¬(j < 8) by omega, show ¬(j - 8 < 8) by omega, show ¬(j - 16 < 8) by omega,
      show ¬(j - 24 < 8) by omega, show ¬(j - 32 < 8) by omega, show ¬(j - 40 < 8) by omega,
      show ¬(j - 48 < 8) by omega, show ¬(j - 56 < 8) by omega]

private theorem getLsbD_lane_shl128_eq (v : BitVec 128) (k i j : Nat) (hi : i < 8) (hj : j < 8) :
    ((v &&& 0xff#128) <<< (k * 8)).getLsbD (i * 8 + j) = (decide (k = i) && v.getLsbD j) := by
  rw [getLsbD_lane_shl128]
  by_cases hki : k = i
  · subst hki; simp [show k * 8 + j < 128 by omega, hj]
  · by_cases h1 : k * 8 ≤ i * 8 + j
    · simp [hki, show ¬(i * 8 + j - k * 8 < 8) by omega]
    · simp [hki, h1]

/-- `CMEQ Vd.8B, Vn.8B, Vm.8B` against `DUP Vm.8B, tag` produces `expandByteMask (matchByte w tag)`. -/
theorem cmeq_dup8b_eq_expandByteMask (w : BitVec 64) (tag : BitVec 8) :
    let dupTag := pureMapSimdLanes false 8 0#128 (fun _ => tag.zeroExtend 128)
    pureZipSimdLanes false 8 (w.zeroExtend 128) dupTag
      (fun a b =>
        let cond := if true then a == b else (a &&& b) != 0#128
        if cond then (1#128 <<< 8) - 1#128 else 0#128) =
      (expandByteMask (matchByte w tag)).zeroExtend 128 := by
  dsimp only [matchByte]
  have hdup_lane : ∀ i : Nat, i < 8 →
      ((pureMapSimdLanes false 8 0#128 (fun _ => tag.zeroExtend 128)) >>> (i * 8)) &&& 0xff#128 =
        tag.zeroExtend 128 := by
    intro i hi
    rw [pureMapSimdLanes_false8_unroll]
    dsimp only
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases hj8 : j < 8
    · have hff : (0xff#128).getLsbD j = true := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj, hj8]
      simp only [hj, hff, decide_true, Bool.true_and, Bool.and_true,
        BitVec.getLsbD_or,
        getLsbD_lane_shl128_eq _ 0 i j hi hj8, getLsbD_lane_shl128_eq _ 1 i j hi hj8,
        getLsbD_lane_shl128_eq _ 2 i j hi hj8, getLsbD_lane_shl128_eq _ 3 i j hi hj8,
        getLsbD_lane_shl128_eq _ 4 i j hi hj8, getLsbD_lane_shl128_eq _ 5 i j hi hj8,
        getLsbD_lane_shl128_eq _ 6 i j hi hj8, getLsbD_lane_shl128_eq _ 7 i j hi hj8,
        BitVec.getLsbD_setWidth]
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · have hff : (0xff#128).getLsbD j = false := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj8]
      have hge8 : tag.getLsbD j = false := BitVec.getLsbD_of_ge tag j (by omega)
      simp [hff, hge8]
  have hbeq128 : ∀ x y : BitVec 8, (x.zeroExtend 128 == y.zeroExtend 128) = (x == y) := by
    intro x y
    cases hxy : (x == y) with
    | true =>
      rw [eq_of_beq hxy]; simp
    | false =>
      have hne : x ≠ y := fun he => by simp [he] at hxy
      apply beq_false_of_ne
      intro he128
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun v => v.getLsbD j) he128
      simpa [BitVec.zeroExtend_eq_setWidth, hj, show j < 128 by omega] using hbit
  rw [pureZipSimdLanes_false8_unroll]
  dsimp only [↓reduceIte]
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  simp only [hm,
    lane128_of_zeroExtend64 w (by omega : 0 < 8), lane128_of_zeroExtend64 w (by omega : 1 < 8),
    lane128_of_zeroExtend64 w (by omega : 2 < 8), lane128_of_zeroExtend64 w (by omega : 3 < 8),
    lane128_of_zeroExtend64 w (by omega : 4 < 8), lane128_of_zeroExtend64 w (by omega : 5 < 8),
    lane128_of_zeroExtend64 w (by omega : 6 < 8), lane128_of_zeroExtend64 w (by omega : 7 < 8),
    hdup_lane 0 (by omega), hdup_lane 1 (by omega), hdup_lane 2 (by omega), hdup_lane 3 (by omega),
    hdup_lane 4 (by omega), hdup_lane 5 (by omega), hdup_lane 6 (by omega), hdup_lane 7 (by omega),
    hbeq128]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

/-- `CMEQ Vd.8B, Vn.8B, Vm.8B` against `MOVI Vm.2D, #0xffffffffffffffff` produces
    `expandByteMask (matchEmpty w)`. -/
theorem cmeq_allOnes8b_eq_expandByteMask (w : BitVec 64) (allOnes : BitVec 128)
    (hall : allOnes.truncate 64 = 0xffffffffffffffff#64) :
    pureZipSimdLanes false 8 (w.zeroExtend 128) allOnes
      (fun a b =>
        let cond := if true then a == b else (a &&& b) != 0#128
        if cond then (1#128 <<< 8) - 1#128 else 0#128) =
      (expandByteMask (matchEmpty w)).zeroExtend 128 := by
  dsimp only [matchEmpty, matchByte]
  have hb_lane : ∀ i : Nat, i < 8 → ((allOnes >>> (i * 8)) &&& 0xff#128) = TAG_EMPTY.zeroExtend 128 := by
    intro i hi
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases hj8 : j < 8
    · have hlt64 : i * 8 + j < 64 := by omega
      have hbit := congrArg (fun v => v.getLsbD (i * 8 + j)) hall
      rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at hbit
      simp only [hlt64, decide_true, Bool.true_and] at hbit
      have h1 : (0xffffffffffffffff#64).getLsbD (i * 8 + j) = true := by
        have heq : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
        rw [heq, BitVec.getLsbD_allOnes]; simp [hlt64]
      have h2 : (0xff#128).getLsbD j = true := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj, hj8]
      have h3 : TAG_EMPTY.getLsbD j = true := by
        have heq : TAG_EMPTY = BitVec.allOnes 8 := rfl
        rw [heq, BitVec.getLsbD_allOnes]; simp [hj8]
      rw [h1] at hbit
      simp only [hj, hbit, h2, h3, decide_true, Bool.true_and]
    · have h2 : (0xff#128).getLsbD j = false := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj, hj8]
      have h3 : TAG_EMPTY.getLsbD j = false := BitVec.getLsbD_of_ge TAG_EMPTY j (by omega)
      simp only [hj, h2, h3, Bool.and_false]
  have hbeq128 : ∀ x : BitVec 8, (x.zeroExtend 128 == TAG_EMPTY.zeroExtend 128) = (x == TAG_EMPTY) := by
    intro x
    cases hx : (x == TAG_EMPTY) with
    | true => rw [eq_of_beq hx]; simp
    | false =>
      have hne : x ≠ TAG_EMPTY := fun he => by simp [he] at hx
      apply beq_false_of_ne
      intro he128
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun v => v.getLsbD j) he128
      simpa [BitVec.zeroExtend_eq_setWidth, hj, show j < 128 by omega] using hbit
  rw [pureZipSimdLanes_false8_unroll]
  dsimp only [↓reduceIte]
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  simp only [hm,
    lane128_of_zeroExtend64 w (by omega : 0 < 8), lane128_of_zeroExtend64 w (by omega : 1 < 8),
    lane128_of_zeroExtend64 w (by omega : 2 < 8), lane128_of_zeroExtend64 w (by omega : 3 < 8),
    lane128_of_zeroExtend64 w (by omega : 4 < 8), lane128_of_zeroExtend64 w (by omega : 5 < 8),
    lane128_of_zeroExtend64 w (by omega : 6 < 8), lane128_of_zeroExtend64 w (by omega : 7 < 8),
    hb_lane 0 (by omega), hb_lane 1 (by omega), hb_lane 2 (by omega), hb_lane 3 (by omega),
    hb_lane 4 (by omega), hb_lane 5 (by omega), hb_lane 6 (by omega), hb_lane 7 (by omega),
    hbeq128]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

/-- `CMLT Vd.8B, Vn.8B, #0` produces `expandByteMask (matchEmptyOrDeleted (vn.truncate 64))`. -/
theorem pureCmltZero8b_eq_expandByteMask (vn : BitVec 128) :
    pureCmltZero8b vn =
      (expandByteMask (matchEmptyOrDeleted (vn.truncate 64))).zeroExtend 128 := by
  have ha_lane : ∀ i : Nat, i < 8 →
      (((vn >>> (i * 8)) &&& 0xff#128).getLsbD 7) =
        (byteLane64 (vn.truncate 64) i).getLsbD 7 := by
    intro i hi
    unfold byteLane64
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    have hlt64 : i * 8 + 7 < 64 := by omega
    have h7 : (0xff#128).getLsbD 7 = true := by decide
    simp only [hlt64, h7, show (7 : Nat) < 8 by omega, decide_true, Bool.true_and, Bool.and_true]
  unfold pureCmltZero8b matchEmptyOrDeleted
  rw [pureMapSimdLanes_false8_unroll]
  dsimp only
  rw [ha_lane 0 (by omega), ha_lane 1 (by omega), ha_lane 2 (by omega), ha_lane 3 (by omega),
      ha_lane 4 (by omega), ha_lane 5 (by omega), ha_lane 6 (by omega), ha_lane 7 (by omega)]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

/-- `CMGE Vd.8B, Vn.8B, #0` produces `expandByteMask (matchFull (vn.truncate 64))`. -/
theorem pureCmgeZero8b_eq_expandByteMask (vn : BitVec 128) :
    pureCmgeZero8b vn =
      (expandByteMask (matchFull (vn.truncate 64))).zeroExtend 128 := by
  have ha_lane : ∀ i : Nat, i < 8 →
      (((vn >>> (i * 8)) &&& 0xff#128).getLsbD 7) =
        (byteLane64 (vn.truncate 64) i).getLsbD 7 := by
    intro i hi
    unfold byteLane64
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    have hlt64 : i * 8 + 7 < 64 := by omega
    have h7 : (0xff#128).getLsbD 7 = true := by decide
    simp only [hlt64, h7, show (7 : Nat) < 8 by omega, decide_true, Bool.true_and, Bool.and_true]
  unfold pureCmgeZero8b matchFull
  rw [pureMapSimdLanes_false8_unroll]
  dsimp only
  rw [ha_lane 0 (by omega), ha_lane 1 (by omega), ha_lane 2 (by omega), ha_lane 3 (by omega),
      ha_lane 4 (by omega), ha_lane 5 (by omega), ha_lane 6 (by omega), ha_lane 7 (by omega)]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

@[simp] theorem truncate64_zeroExtend128 (v : BitVec 64) :
    (v.zeroExtend 128).truncate 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp only [hi, show i < 128 by omega, decide_true, Bool.true_and]

private theorem pureUmaxv8b_eq_range' (vn : BitVec 128) :
    pureUmaxv8b vn =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i cur =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then
          Pure.pure (ForInStep.yield lane)
        else
          Pure.pure (ForInStep.yield cur))) := by
  unfold pureUmaxv8b
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  rfl

private theorem rbit64_eq_range' (bv : BitVec 64) :
    rbit64 bv =
      Id.run (forIn (List.range' 0 64 1) 0#64 (fun i acc =>
        if bv.getLsbD i then
          Pure.pure (ForInStep.yield (acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
        else
          Pure.pure (ForInStep.yield acc))) := by
  unfold rbit64
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  rfl

private theorem expandByteMask_lane128 (m8 : BitVec 8) {i : Nat} (hi : i < 8) :
    (((expandByteMask m8).zeroExtend 128 >>> (i * 8)) &&& 0xff#128) =
      if m8.getLsbD i then 0xff#128 else 0#128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases hj8 : j < 8
  · have hff : (0xff#128).getLsbD j = true := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj, hj8]
    rw [expandByteMask_getLsbD m8 (by omega), show (i * 8 + j) / 8 = i by omega]
    cases m8.getLsbD i <;> simp [show i * 8 + j < 128 by omega, hff]
  · have hff : (0xff#128).getLsbD j = false := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj, hj8]
    cases m8.getLsbD i <;> simp [hff]

/-- `UMAXV Bd, Vn.8B` on an `expandByteMask` returns `0xff#128` iff `m8 ≠ 0#8`, else `0#128`. -/
@[simp] theorem pureUmaxv8b_expandByteMask (m8 : BitVec 8) :
    pureUmaxv8b ((expandByteMask m8).zeroExtend 128) =
      if m8 == 0#8 then 0#128 else 0xff#128 := by
  rw [pureUmaxv8b_eq_range']
  have hstep : ∀ (c b : Bool),
      (if BitVec.ult (if c then 0xff#128 else 0#128) (if b then 0xff#128 else 0#128) then
        (if b then 0xff#128 else 0#128) else (if c then 0xff#128 else 0#128)) =
      if (c || b) then 0xff#128 else 0#128 := by decide
  have hfold : ∀ (xs : List Nat) (cur : BitVec 128),
      Id.run (forIn xs cur (fun i c =>
        let lane := ((expandByteMask m8).zeroExtend 128 >>> (i * 8)) &&& 0xff#128
        if BitVec.ult c lane then Pure.pure (ForInStep.yield lane)
        else Pure.pure (ForInStep.yield c))) =
      xs.foldl (fun c i =>
        let lane := ((expandByteMask m8).zeroExtend 128 >>> (i * 8)) &&& 0xff#128
        if BitVec.ult c lane then lane else c) cur := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a as ih =>
      intro c
      simp only [List.forIn_cons, List.foldl_cons]
      by_cases hlt : c.ult (BitVec.zeroExtend 128 (expandByteMask m8) >>> (a * 8) &&& 255#128) = true
      · simp only [hlt, ↓reduceIte]; exact ih _
      · simp only [hlt]; exact ih _
  rw [hfold]
  simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil,
    expandByteMask_lane128 m8 (by omega : 0 < 8), expandByteMask_lane128 m8 (by omega : 1 < 8),
    expandByteMask_lane128 m8 (by omega : 2 < 8), expandByteMask_lane128 m8 (by omega : 3 < 8),
    expandByteMask_lane128 m8 (by omega : 4 < 8), expandByteMask_lane128 m8 (by omega : 5 < 8),
    expandByteMask_lane128 m8 (by omega : 6 < 8), expandByteMask_lane128 m8 (by omega : 7 < 8)]
  change (let f := fun (cur lane : BitVec 128) => if BitVec.ult cur lane then lane else cur
    f (f (f (f (f (f (f (f (if false then 0xff#128 else 0#128)
      (if m8.getLsbD 0 then 0xff#128 else 0#128))
      (if m8.getLsbD 1 then 0xff#128 else 0#128))
      (if m8.getLsbD 2 then 0xff#128 else 0#128))
      (if m8.getLsbD 3 then 0xff#128 else 0#128))
      (if m8.getLsbD 4 then 0xff#128 else 0#128))
      (if m8.getLsbD 5 then 0xff#128 else 0#128))
      (if m8.getLsbD 6 then 0xff#128 else 0#128))
      (if m8.getLsbD 7 then 0xff#128 else 0#128)) = _
  dsimp only
  simp only [hstep]
  cases hm : (m8 == 0#8)
  · have hne : m8 ≠ 0#8 := fun h => by simp [h] at hm
    have hex : ∃ i, i < 8 ∧ m8.getLsbD i = true := by
      cases h0 : m8.getLsbD 0; case true => exact ⟨0, by omega, h0⟩
      cases h1 : m8.getLsbD 1; case true => exact ⟨1, by omega, h1⟩
      cases h2 : m8.getLsbD 2; case true => exact ⟨2, by omega, h2⟩
      cases h3 : m8.getLsbD 3; case true => exact ⟨3, by omega, h3⟩
      cases h4 : m8.getLsbD 4; case true => exact ⟨4, by omega, h4⟩
      cases h5 : m8.getLsbD 5; case true => exact ⟨5, by omega, h5⟩
      cases h6 : m8.getLsbD 6; case true => exact ⟨6, by omega, h6⟩
      cases h7 : m8.getLsbD 7; case true => exact ⟨7, by omega, h7⟩
      exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_zero]
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    rcases hex with ⟨i, hi, hbit⟩
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hbit]
  · rw [eq_of_beq hm]; decide

/-- `TBNZ Wd, #0` after `UMAXV Bd, Vn.8B; FMOV Wd, Sd` tests `m8 ≠ 0#8`. -/
theorem umaxv_expandByteMask_bit0_iff (m8 : BitVec 8) :
    (((pureUmaxv8b ((expandByteMask m8).zeroExtend 128)).truncate 32).zeroExtend 64).getLsbD 0 = true ↔
      m8 ≠ 0#8 := by
  rw [pureUmaxv8b_expandByteMask]
  cases hm : (m8 == 0#8)
  · have hne : m8 ≠ 0#8 := fun h => by simp [h] at hm
    simp [hne]
  · rw [eq_of_beq hm]
    simp

/-! ## 4. Bitmask Iteration, Leading/Trailing Counts, & 8-Byte Rehash Conversion -/

private theorem rbit64_forIn_getLsbD (bv : BitVec 64) :
    ∀ (start len : Nat) (acc : BitVec 64) {j : Nat},
      start + len ≤ 64 → j < 64 →
      (Id.run (forIn (List.range' start len 1) acc (fun i a =>
        if bv.getLsbD i then
          Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
        else
          Pure.pure (ForInStep.yield a)))).getLsbD j =
      (acc.getLsbD j || (decide (start ≤ 63 - j ∧ 63 - j < start + len) && bv.getLsbD (63 - j)))
  | start, 0, acc, j, _, _ => by
    change acc.getLsbD j = _
    have hnot : ¬(start ≤ 63 - j ∧ 63 - j < start + 0) := by omega
    simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
  | start, len + 1, acc, j, hle, hj => by
    have hstep :
        Id.run (forIn (List.range' start (len + 1) 1) acc (fun i a =>
          if bv.getLsbD i then
            Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
          else
            Pure.pure (ForInStep.yield a))) =
        Id.run (forIn (List.range' (start + 1) len 1)
          (if bv.getLsbD start then acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - start)) else acc)
          (fun i a =>
            if bv.getLsbD i then
              Pure.pure (ForInStep.yield (a ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
            else
              Pure.pure (ForInStep.yield a))) := by
      rw [List.range'_succ, List.forIn_cons]
      cases hbv : bv.getLsbD start <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
    rw [hstep, rbit64_forIn_getLsbD bv (start + 1) len _ (by omega) hj]
    have h1shl : (BitVec.ofNat 64 1 <<< (64 - 1 - start)).getLsbD j = decide (j = 63 - start) := by
      rw [BitVec.getLsbD_shiftLeft]
      by_cases heq : j = 63 - start
      · subst heq
        simp [hj, show 63 - start - (64 - 1 - start) = 0 by omega]
      · by_cases hge : 64 - 1 - start ≤ j
        · have hbit0 : (BitVec.ofNat 64 1).getLsbD (j - (64 - 1 - start)) = false := by
            rw [BitVec.getLsbD_ofNat]
            have : (1 : Nat).testBit (j - (64 - 1 - start)) = false :=
              Nat.testBit_lt_two_pow (by
                have : 2 ≤ 2 ^ (j - (64 - 1 - start)) := by
                  have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ j - (64 - 1 - start) by omega)
                  simpa using this
                omega)
            simp [this]
          simp [heq, hbit0]
        · simp [heq, show ¬(j ≥ 64 - 1 - start) by omega]
    by_cases hhit : 63 - j = start
    · have hj_eq : j = 63 - start := by omega
      have hnot_rest : ¬(start + 1 ≤ 63 - j ∧ 63 - j < start + 1 + len) := by omega
      have hin : start ≤ 63 - j ∧ 63 - j < start + (len + 1) := by omega
      have hbv_eq : bv.getLsbD (63 - j) = bv.getLsbD start := congrArg bv.getLsbD hhit
      rw [hbv_eq, decide_eq_false hnot_rest, decide_eq_true hin]
      cases bv.getLsbD start
      · simp
      · simp [BitVec.getLsbD_or, hj_eq]; exact Or.inr (by omega)
    · have hj_ne : j ≠ 63 - start := by omega
      have hiff : (start + 1 ≤ 63 - j ∧ 63 - j < start + 1 + len) ↔
          (start ≤ 63 - j ∧ 63 - j < start + (len + 1)) := by omega
      cases hbv : bv.getLsbD start <;>
        simp [BitVec.getLsbD_or, h1shl, hj_ne, hiff]

private theorem rbit64_getLsbD (bv : BitVec 64) {j : Nat} (hj : j < 64) :
    (rbit64 bv).getLsbD j = bv.getLsbD (63 - j) := by
  rw [rbit64_eq_range', rbit64_forIn_getLsbD bv 0 64 0#64 (by omega) hj]
  simp [show 0 ≤ 63 - j ∧ 63 - j < 64 by omega]

private theorem clz64_loop_of_topBit (bv : BitVec 64) {k : Nat}
    (hk1 : 1 ≤ k) (hset : bv.getLsbD (k - 1) = true) :
    ∀ m : Nat, k ≤ m → (∀ j : Nat, k ≤ j → j < m → bv.getLsbD j = false) →
      clz64.loop bv m = 64 - k
  | 0, hkm, _ => False.elim (by omega)
  | m' + 1, hkm, hzero => by
    unfold clz64.loop
    by_cases hm : m' + 1 = k
    · have hm' : m' = k - 1 := by omega
      rw [hm', hset]
      simp only [↓reduceIte]
      omega
    · have hkm' : k ≤ m' := by omega
      have hzf : bv.getLsbD m' = false := hzero m' hkm' (by omega)
      rw [hzf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact clz64_loop_of_topBit bv hk1 hset m' hkm' (fun j hkj hjm => hzero j hkj (by omega))

private theorem clz64_zero : clz64 0#64 = 64 := by decide

theorem lowestSetBit8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    lowestSetBit8 m8 < 8 ∧
    m8.getLsbD (lowestSetBit8 m8) = true ∧
    (∀ j : Nat, j < lowestSetBit8 m8 → m8.getLsbD j = false) := by
  unfold lowestSetBit8
  cases h0 : m8.getLsbD 0
  case true => simp only [↓reduceIte]; exact ⟨by omega, h0, fun j hj => by omega⟩
  cases h1 : m8.getLsbD 1
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h1, fun j hj => by
    have : j = 0 := by omega
    subst this; exact h0⟩
  cases h2 : m8.getLsbD 2
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h2, fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> assumption⟩
  cases h3 : m8.getLsbD 3
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h3, fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> assumption⟩
  cases h4 : m8.getLsbD 4
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h4, fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> assumption⟩
  cases h5 : m8.getLsbD 5
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h5, fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption⟩
  cases h6 : m8.getLsbD 6
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h6, fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩
  cases h7 : m8.getLsbD 7
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h7, fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩
  exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_zero]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

@[simp] theorem lowestSetBit8_zero : lowestSetBit8 0#8 = 8 := by decide

theorem lowestSetBit8_le_eight (m8 : BitVec 8) : lowestSetBit8 m8 ≤ 8 := by
  by_cases h : m8 = 0#8
  · rw [h, lowestSetBit8_zero]; exact Nat.le_refl _
  · exact Nat.le_of_lt (lowestSetBit8_spec h).1

theorem lowestSetBit8_eq_eight_iff (m8 : BitVec 8) :
    lowestSetBit8 m8 = 8 ↔ m8 = 0#8 := by
  constructor
  · intro h
    by_cases hz : m8 = 0#8
    · exact hz
    · have := (lowestSetBit8_spec hz).1; omega
  · intro h; rw [h, lowestSetBit8_zero]

theorem clz8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    clz8 m8 < 8 ∧
    m8.getLsbD (7 - clz8 m8) = true ∧
    (∀ j : Nat, j < clz8 m8 → m8.getLsbD (7 - j) = false) := by
  unfold clz8
  cases h7 : m8.getLsbD 7
  case true => simp only [↓reduceIte]; exact ⟨by omega, h7, fun j hj => by omega⟩
  cases h6 : m8.getLsbD 6
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h6, fun j hj => by
    have : j = 0 := by omega
    subst this; exact h7⟩
  cases h5 : m8.getLsbD 5
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h5, fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> assumption⟩
  cases h4 : m8.getLsbD 4
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h4, fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> assumption⟩
  cases h3 : m8.getLsbD 3
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h3, fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> assumption⟩
  cases h2 : m8.getLsbD 2
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h2, fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption⟩
  cases h1 : m8.getLsbD 1
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h1, fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩
  cases h0 : m8.getLsbD 0
  case true => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, h0, fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩
  exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_zero]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

@[simp] theorem clz8_zero : clz8 0#8 = 8 := by decide

theorem clz8_le_eight (m8 : BitVec 8) : clz8 m8 ≤ 8 := by
  by_cases h : m8 = 0#8
  · rw [h, clz8_zero]; exact Nat.le_refl _
  · exact Nat.le_of_lt (clz8_spec h).1

theorem clz8_eq_eight_iff (m8 : BitVec 8) :
    clz8 m8 = 8 ↔ m8 = 0#8 := by
  constructor
  · intro h
    by_cases hz : m8 = 0#8
    · exact hz
    · have := (clz8_spec hz).1; omega
  · intro h; rw [h, clz8_zero]

@[simp] theorem clz64_rbit64_expandHighBitMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (rbit64 (expandHighBitMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  by_cases hm : m8 = 0#8
  · subst hm
    have h0 : rbit64 (expandHighBitMask 0#8) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [rbit64_getLsbD _ hj, expandHighBitMask_getLsbD _ (by omega)]; simp
    rw [h0, clz64_zero, lowestSetBit8_zero]; decide
  · obtain ⟨hl_lt, hl_set, hl_zero⟩ := lowestSetBit8_spec hm
    generalize lowestSetBit8 m8 = l at hl_lt hl_set hl_zero ⊢
    have hclz : clz64 (rbit64 (expandHighBitMask m8)) = 8 * l + 7 := by
      unfold clz64
      have h := clz64_loop_of_topBit (rbit64 (expandHighBitMask m8)) (k := 57 - 8 * l)
        (by omega)
        (by rw [rbit64_getLsbD _ (by omega), expandHighBitMask_getLsbD _ (by omega),
                show (63 - (57 - 8 * l - 1)) % 8 = 7 by omega,
                show (63 - (57 - 8 * l - 1)) / 8 = l by omega]
            simpa using hl_set)
        64 (by omega)
        (by intro j hjlo hjhi
            rw [rbit64_getLsbD _ hjhi, expandHighBitMask_getLsbD _ (by omega)]
            by_cases hmod : (63 - j) % 8 = 7
            · rw [hl_zero ((63 - j) / 8) (by omega), Bool.and_false]
            · simp [hmod])
      omega
    rw [hclz]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : 8 * l + 7 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : l < 2 ^ 64)]
    omega

@[simp] theorem clz64_rbit64_expandByteMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (rbit64 (expandByteMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  by_cases hm : m8 = 0#8
  · subst hm
    have h0 : rbit64 (expandByteMask 0#8) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [rbit64_getLsbD _ hj, expandByteMask_getLsbD _ (by omega)]; simp
    rw [h0, clz64_zero, lowestSetBit8_zero]; decide
  · obtain ⟨hl_lt, hl_set, hl_zero⟩ := lowestSetBit8_spec hm
    generalize lowestSetBit8 m8 = l at hl_lt hl_set hl_zero ⊢
    have hclz : clz64 (rbit64 (expandByteMask m8)) = 8 * l := by
      unfold clz64
      have h := clz64_loop_of_topBit (rbit64 (expandByteMask m8)) (k := 64 - 8 * l)
        (by omega)
        (by rw [rbit64_getLsbD _ (by omega), expandByteMask_getLsbD _ (by omega),
                show (63 - (64 - 8 * l - 1)) / 8 = l by omega]
            exact hl_set)
        64 (by omega)
        (by intro j hjlo hjhi
            rw [rbit64_getLsbD _ hjhi, expandByteMask_getLsbD _ (by omega)]
            exact hl_zero ((63 - j) / 8) (by omega))
      omega
    rw [hclz]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : 8 * l < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : l < 2 ^ 64)]

@[simp] theorem clz64_expandByteMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (expandByteMask m8))) >>> 3 =
      BitVec.ofNat 64 (clz8 m8) := by
  by_cases hm : m8 = 0#8
  · subst hm
    have h0 : expandByteMask 0#8 = 0#64 := (expandByteMask_eq_zero_iff 0#8).mpr rfl
    rw [h0, clz64_zero, clz8_zero]; decide
  · obtain ⟨hc_lt, hc_set, hc_zero⟩ := clz8_spec hm
    generalize clz8 m8 = c at hc_lt hc_set hc_zero ⊢
    have hclz : clz64 (expandByteMask m8) = 8 * c := by
      unfold clz64
      have h := clz64_loop_of_topBit (expandByteMask m8) (k := 64 - 8 * c)
        (by omega)
        (by rw [expandByteMask_getLsbD _ (by omega), show (64 - 8 * c - 1) / 8 = 7 - c by omega]
            exact hc_set)
        64 (by omega)
        (by intro j hjlo hjhi
            rw [expandByteMask_getLsbD _ hjhi]
            have hidx : j / 8 = 7 - (7 - j / 8) := by omega
            rw [hidx]
            exact hc_zero (7 - j / 8) (by omega))
      omega
    rw [hclz]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : 8 * c < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]

private theorem clearLowest_bits {w : Nat} (x : BitVec w) {l : Nat}
    (hl_lt : l < w) (hl_set : x.getLsbD l = true) (hl_zero : ∀ j < l, x.getLsbD j = false) :
    ((x - BitVec.ofNat w 1) &&& x).toNat < x.toNat ∧
    ∀ i < w, ((x - BitVec.ofNat w 1) &&& x).getLsbD i = (decide (i ≠ l) && x.getLsbD i) := by
  have hx_pos : 0 < x.toNat := by
    apply Nat.pos_of_ne_zero; intro h0
    have := BitVec.testBit_toNat x (i := l)
    rw [h0] at this; simp at this; rw [hl_set] at this; exact Bool.noConfusion this
  have hx_lt : x.toNat < 2 ^ w := x.isLt
  have hmod_l : x.toNat % 2 ^ l = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hkl : k < l
    · have hbit := hl_zero k hkl
      rw [← BitVec.testBit_toNat] at hbit
      simp [hkl, hbit]
    · simp [hkl]
  have hbit_l : (x.toNat / 2 ^ l) % 2 = 1 := by
    have hb := hl_set
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq] at hb
    simpa using hb
  let q := x.toNat / 2 ^ (l + 1)
  have hpow_succ : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ 2 l
  have hpos_l : 0 < 2 ^ l := Nat.pow_pos (by decide)
  have hx_eq : x.toNat = q * 2 ^ (l + 1) + 2 ^ l := by
    have h1 := Nat.div_add_mod x.toNat (2 ^ l)
    have h2 := Nat.div_add_mod (x.toNat / 2 ^ l) 2
    rw [hmod_l, Nat.add_zero] at h1
    rw [hbit_l, Nat.div_div_eq_div_mul, ← hpow_succ] at h2
    have : 2 ^ l * (x.toNat / 2 ^ l) = 2 ^ l * (2 * q + 1) := congrArg (2 ^ l * ·) h2.symm
    rw [h1] at this
    rw [this, Nat.mul_add, Nat.mul_one, hpow_succ]
    ac_rfl
  have hsub_toNat : (x - BitVec.ofNat w 1).toNat = q * 2 ^ (l + 1) + (2 ^ l - 1) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have h1lt : 1 < 2 ^ w := by
      have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.mod_eq_of_lt h1lt]
    have hsum : (2 ^ w - 1 + x.toNat) = 2 ^ w + (x.toNat - 1) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have hbits : ∀ i < w, ((x - BitVec.ofNat w 1) &&& x).getLsbD i = (decide (i ≠ l) && x.getLsbD i) := by
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases hilt : i < l
    · rw [hl_zero i hilt]; simp
    · by_cases hieq : i = l
      · subst hieq
        have hsub_bit : (x - BitVec.ofNat w 1).getLsbD i = false := by
          rw [← BitVec.testBit_toNat, hsub_toNat, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (q * 2 ^ (i + 1) + (2 ^ i - 1)) / 2 ^ i = 2 * q := by
            rw [hpow_succ, ← Nat.mul_assoc, Nat.mul_comm q (2 ^ i), Nat.mul_assoc,
                Nat.mul_add_div hpos_l, Nat.div_eq_of_lt (by omega : 2 ^ i - 1 < 2 ^ i), Nat.add_zero]
            exact Nat.mul_comm q 2
          rw [hdiv]; simp
        simp [hsub_bit]
      · have higt : l + 1 ≤ i := by omega
        let r := i - (l + 1)
        have hi_eq : i = (l + 1) + r := by omega
        have hpos_l1 : 0 < 2 ^ (l + 1) := Nat.pow_pos (by decide)
        have hsub_eq : (x - BitVec.ofNat w 1).getLsbD i = x.getLsbD i := by
          rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, hsub_toNat, hx_eq,
              hi_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.pow_add 2 (l + 1) r, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have hd1 : (q * 2 ^ (l + 1) + (2 ^ l - 1)) / 2 ^ (l + 1) = q := by
            rw [Nat.mul_comm q, Nat.mul_add_div hpos_l1,
                Nat.div_eq_of_lt (by omega : 2 ^ l - 1 < 2 ^ (l + 1)), Nat.add_zero]
          have hd2 : (q * 2 ^ (l + 1) + 2 ^ l) / 2 ^ (l + 1) = q := by
            rw [Nat.mul_comm q, Nat.mul_add_div hpos_l1,
                Nat.div_eq_of_lt (by omega : 2 ^ l < 2 ^ (l + 1)), Nat.add_zero]
          rw [hd1, hd2]
        rw [hsub_eq, Bool.and_self]; simp [hieq]
  refine ⟨?_, hbits⟩
  have hand_toNat : ((x - BitVec.ofNat w 1) &&& x).toNat = q * 2 ^ (l + 1) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.testBit_toNat]
    by_cases hi : i < w
    · rw [hbits i hi]
      by_cases hilt : i < l
      · rw [hl_zero i hilt, Bool.and_false]
        have : (q * 2 ^ (l + 1)).testBit i = false := by
          rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬(l + 1 ≤ i) by omega]
        exact this.symm
      · by_cases hieq : i = l
        · subst hieq; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and]
          rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬(i + 1 ≤ i) by omega]
        · have higt : l + 1 ≤ i := by omega
          simp only [ne_eq, hieq, not_false_eq_true, decide_true, Bool.true_and]
          rw [← BitVec.testBit_toNat, hx_eq, Nat.mul_comm q (2 ^ (l + 1)),
              Nat.testBit_two_pow_mul_add _ (show 2 ^ l < 2 ^ (l + 1) by rw [hpow_succ]; omega),
              Nat.testBit_two_pow_mul]
          simp [higt, show ¬(i < l + 1) by omega]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      have hq_lt : q * 2 ^ (l + 1) < 2 ^ i :=
        Nat.lt_of_lt_of_le (show q * 2 ^ (l + 1) < 2 ^ w by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Nat.testBit_lt_two_pow hq_lt).symm
  omega

@[simp] theorem clearLowest_expandHighBitMask (m8 : BitVec 8) :
    (expandHighBitMask m8 - 1#64) &&& expandHighBitMask m8 =
      expandHighBitMask ((m8 - 1#8) &&& m8) := by
  by_cases hm : m8 = 0#8
  · subst hm; decide
  · obtain ⟨hl_lt, hl_set, hl_zero⟩ := lowestSetBit8_spec hm
    have hm8_cl := clearLowest_bits m8 hl_lt hl_set hl_zero
    have h64_cl := clearLowest_bits (expandHighBitMask m8) (l := 8 * lowestSetBit8 m8 + 7)
      (by omega)
      (by rw [expandHighBitMask_getLsbD m8 (by omega),
              show (8 * lowestSetBit8 m8 + 7) % 8 = 7 by omega,
              show (8 * lowestSetBit8 m8 + 7) / 8 = lowestSetBit8 m8 by omega]
          simpa using hl_set)
      (by intro j hj
          rw [expandHighBitMask_getLsbD m8 (by omega)]
          by_cases hmod : j % 8 = 7
          · rw [hl_zero (j / 8) (by omega), Bool.and_false]
          · simp [hmod])
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [h64_cl.2 i hi, expandHighBitMask_getLsbD _ hi, expandHighBitMask_getLsbD _ hi,
        hm8_cl.2 (i / 8) (by omega)]
    by_cases hmod : i % 8 = 7
    · have hiff : (i ≠ 8 * lowestSetBit8 m8 + 7) ↔ (i / 8 ≠ lowestSetBit8 m8) := by omega
      simp [hmod, hiff]
    · simp [hmod]

theorem clearLowest8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    ((m8 - 1#8) &&& m8).toNat < m8.toNat ∧
    ∀ i : Nat, i < 8 →
      ((m8 - 1#8) &&& m8).getLsbD i = (decide (i ≠ lowestSetBit8 m8) && m8.getLsbD i) := by
  obtain ⟨hl_lt, hl_set, hl_zero⟩ := lowestSetBit8_spec hne
  exact clearLowest_bits m8 hl_lt hl_set hl_zero

/-- Exact `clz64` value for any integer `d` sandwiched between `2^(k - 1)` and `2^k`. -/
theorem clz64_of_sandwiched {d k : Nat}
    (hk1 : 1 ≤ k) (hk63 : k ≤ 63) (hlo : 2 ^ (k - 1) ≤ d) (hhi : d < 2 ^ k) :
    clz64 (BitVec.ofNat 64 d) = 64 - k := by
  unfold clz64
  apply clz64_loop_of_topBit (BitVec.ofNat 64 d) hk1
  · rw [BitVec.getLsbD_ofNat]
    have hlt64 : decide (k - 1 < 64) = true := decide_eq_true (by omega)
    rw [hlt64, Bool.true_and]
    have hd_split : d = 2 ^ (k - 1) + (d - 2 ^ (k - 1)) := by omega
    have hrem_lt : d - 2 ^ (k - 1) < 2 ^ (k - 1) := by
      have htwo : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv => lhs; rw [hk_eq, Nat.pow_succ, Nat.mul_comm]
      omega
    rw [hd_split, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hrem_lt]
    rfl
  · omega
  · intro j hkj hj64
    rw [BitVec.getLsbD_ofNat]
    have hlt_j : d < 2 ^ j :=
      Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) hkj)
    rw [Nat.testBit_lt_two_pow hlt_j, Bool.and_false]

private theorem extractByte_expandByteMask_or_bitmask (m8 : BitVec 8) {sh k : Nat} (hk : k < 8) (hsh : sh = k * 8) :
    BitVec.extractLsb' sh 8 (expandByteMask m8 ||| BITMASK_MASK) =
      if m8.getLsbD k then TAG_EMPTY else TAG_DELETED := by
  subst hsh
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      expandByteMask_getLsbD m8 (by omega), BITMASK_MASK_getLsbD (by omega),
      show (k * 8 + j) / 8 = k by omega, show (k * 8 + j) % 8 = j by omega]
  cases m8.getLsbD k
  · simp only [Bool.false_or, hj, decide_true, Bool.true_and]
    exact (getLsbD_808 hj).symm
  · simp only [Bool.true_or, hj, decide_true, Bool.true_and]
    exact (getLsbD_ff8 hj).symm

/-- 8-byte NEON `CMLT Vd.8B, Vn.8B, #0; ORR Vd.8B, Vd.8B, Vmask.8B` (`Vmask.8B = BITMASK_MASK`)
    maps `rehashCtrlByte` lane-wise across all 8 bytes of `w`. -/
theorem rehashCtrlWord64_leBytes64 (w : BitVec 64) :
    Arm64.leBytes64 (((pureCmltZero8b (w.zeroExtend 128)).truncate 64) ||| BITMASK_MASK) =
      (Arm64.leBytes64 w).map rehashCtrlByte := by
  rw [pureCmltZero8b_eq_expandByteMask, truncate64_zeroExtend128, truncate64_zeroExtend128]
  unfold Arm64.leBytes64 rehashCtrlByte
  have hlane : ∀ (sh k : Nat), k < 8 → sh = k * 8 →
      BitVec.extractLsb' sh 8 (expandByteMask (matchEmptyOrDeleted w) ||| BITMASK_MASK) =
        if (BitVec.extractLsb' sh 8 w).getLsbD 7 then TAG_EMPTY else TAG_DELETED := by
    intro sh k hk hsh
    rw [extractByte_expandByteMask_or_bitmask (matchEmptyOrDeleted w) hk hsh,
        matchEmptyOrDeleted_getLsbD w hk, byteLane64_eq_extractLsb' w k, ← hsh]
  simp only [List.map_cons, List.map_nil,
    hlane 0 0 (by decide) rfl, hlane 8 1 (by decide) rfl, hlane 16 2 (by decide) rfl,
    hlane 24 3 (by decide) rfl, hlane 32 4 (by decide) rfl, hlane 40 5 (by decide) rfl,
    hlane 48 6 (by decide) rfl, hlane 56 7 (by decide) rfl]

end VerifiedLibraries.RustStd.Pure.SwissTable

end
