/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.High.NormCore
public import ProofLib.VDec.High.Fuse

/-!
# Comprehensive Bit-Vector & Flag Normalizer (`ProofLib.VDec.High.Norm`)

Re-exports `ProofLib.VDec.High.NormCore` together with ARM64 `CMN` (`addPState`) signed-flag
reductions, `ConditionHolds` `PState` normalizers, `Arm64.evalBitfield` (`UBFM`/`SBFM`)
reductions, and the unified `vdec_norm` tactic.
-/

public section

set_option autoImplicit false

namespace VDec.High

open Arm64 AtomSep

private theorem natCast_two_pow_eq {w : Nat} (hw : 0 < w) :
    ((2 ^ w : Nat) : Int) = 2 * (2 : Int) ^ (w - 1) := by
  cases w with
  | zero => omega
  | succ k => simp [Nat.pow_succ, Int.mul_comm]

private theorem natCast_two_pow_succ (w : Nat) :
    ((2 ^ (w + 1) : Nat) : Int) = 2 * ((2 ^ w : Nat) : Int) := by
  simp [Nat.pow_succ, Int.mul_comm]

private theorem toInt_intMin_eq {w : Nat} [NeZero w] :
    (BitVec.intMin w).toInt = -(2 : Int) ^ (w - 1) := by
  have hw : 0 < w := Nat.pos_of_ne_zero (NeZero.ne w)
  rw [BitVec.toInt_intMin]
  have hlt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt hlt]
  simp

private theorem addPState_ssum_toInt {w : Nat} [NeZero w] (a b : BitVec w) :
    (b.signExtend (w + 1) + a.signExtend (w + 1)).toInt = b.toInt + a.toInt := by
  have hw : 0 < w := Nat.pos_of_ne_zero (NeZero.ne w)
  have hba := BitVec.toInt_signExtend_of_le (x := b) (Nat.le_succ w)
  have haa := BitVec.toInt_signExtend_of_le (x := a) (Nat.le_succ w)
  have hblo := b.le_toInt; have hbhi := b.toInt_lt
  have halo := a.le_toInt; have hahi := a.toInt_lt
  have hpow := natCast_two_pow_eq hw
  have hpow1 := natCast_two_pow_succ w
  rw [BitVec.toInt_add, hba, haa]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem addPState_ssum_msb {w : Nat} [NeZero w] (a b : BitVec w) :
    (b.signExtend (w + 1) + a.signExtend (w + 1)).msb = decide (b.toInt + a.toInt < 0) := by
  rw [BitVec.msb_eq_toInt, addPState_ssum_toInt]

private theorem addPState_res_eq {w : Nat} (a b : BitVec w) :
    (0#(w + 1) + (b.zeroExtend (w + 1) + a.zeroExtend (w + 1))).truncate w = a + b := by
  simpa [AddWithCarry] using (AtomSep.AddWithCarry_add_fst a b)

private theorem toInt_neg_of_ne_intMin {w : Nat} [NeZero w] {b : BitVec w}
    (hb : b ≠ BitVec.intMin w) : (-b).toInt = -b.toInt := by
  have hw : 0 < w := Nat.pos_of_ne_zero (NeZero.ne w)
  have hblo := b.le_toInt; have hbhi := b.toInt_lt
  have hne : b.toInt ≠ -(2 : Int) ^ (w - 1) := by
    intro heq
    apply hb
    apply BitVec.eq_of_toInt_eq
    rw [heq, toInt_intMin_eq]
  have hpow := natCast_two_pow_eq hw
  rw [BitVec.toInt_neg]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Signed `GE` (`N == V`) on `addPState a b` (`ADDS` / `CMN`), including the `b = intMin` corner. -/
theorem fuse_add_GE {w : Nat} [NeZero w] (a b : BitVec w) :
    ConditionHolds .GE (addPState a b) = ((b != BitVec.intMin w) && (-b).sle a) := by
  have key : ∀ x y : Bool, (x == (y != x)) = !y := by decide
  have hge : ConditionHolds .GE (addPState a b) =
      !(b.signExtend (w + 1) + a.signExtend (w + 1)).msb := by
    dsimp only [ConditionHolds, addPState, AddWithCarry]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]
    exact key _ _
  rw [hge, addPState_ssum_msb, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, Int.not_lt, Bool.and_eq_true,
    bne_iff_ne, BitVec.sle_eq_decide, decide_eq_true_eq]
  by_cases hb : b = BitVec.intMin w
  · subst hb
    have ha := a.toInt_lt
    rw [toInt_intMin_eq]
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    omega
  · rw [toInt_neg_of_ne_intMin hb]
    constructor
    · intro h; exact ⟨hb, by omega⟩
    · intro ⟨_, h⟩; omega

/-- Signed `LT` (`N != V`) on `addPState a b` (`ADDS` / `CMN`). -/
theorem fuse_add_LT {w : Nat} [NeZero w] (a b : BitVec w) :
    ConditionHolds .LT (addPState a b) = ((b == BitVec.intMin w) || a.slt (-b)) := by
  have hlt : ConditionHolds .LT (addPState a b) = !ConditionHolds .GE (addPState a b) := by
    dsimp only [ConditionHolds]
    cases (addPState a b).n <;> cases (addPState a b).v <;> rfl
  rw [hlt, fuse_add_GE, Bool.not_and, not_bne_eq_beq]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', BitVec.sle_eq_decide, BitVec.slt_eq_decide,
    decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- Signed `GT` (`!Z && N == V`) on `addPState a b` (`ADDS` / `CMN`). -/
theorem fuse_add_GT {w : Nat} [NeZero w] (a b : BitVec w) :
    ConditionHolds .GT (addPState a b) = ((b != BitVec.intMin w) && (-b).slt a) := by
  have hgt : ConditionHolds .GT (addPState a b) =
      (!ConditionHolds .EQ (addPState a b) && ConditionHolds .GE (addPState a b)) := rfl
  rw [hgt, fuse_add_EQ, fuse_add_GE, add_beq_zero_eq, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne,
    BitVec.sle_eq_decide, BitVec.slt_eq_decide, decide_eq_true_eq]
  have hinj : a ≠ -b ↔ a.toInt ≠ (-b).toInt :=
    not_congr ⟨fun h => by rw [h], BitVec.eq_of_toInt_eq⟩
  rw [hinj]
  constructor
  · intro ⟨hne, hbm, hle⟩; exact ⟨hbm, by omega⟩
  · intro ⟨hbm, hlt⟩; exact ⟨by omega, hbm, by omega⟩

/-- Signed `LE` (`Z || N != V`) on `addPState a b` (`ADDS` / `CMN`). -/
theorem fuse_add_LE {w : Nat} [NeZero w] (a b : BitVec w) :
    ConditionHolds .LE (addPState a b) = ((b == BitVec.intMin w) || a.sle (-b)) := by
  have hle : ConditionHolds .LE (addPState a b) = !ConditionHolds .GT (addPState a b) := rfl
  rw [hle, fuse_add_GT, Bool.not_and, not_bne_eq_beq]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', BitVec.slt_eq_decide, BitVec.sle_eq_decide,
    decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- Signed overflow `VS` (`V`) on `addPState a b` (`ADDS` / `CMN`). -/
theorem fuse_add_VS {w : Nat} [NeZero w] (a b : BitVec w) :
    ConditionHolds .VS (addPState a b) = BitVec.saddOverflow a b := by
  have hvs : ConditionHolds .VS (addPState a b) =
      ((b.signExtend (w + 1) + a.signExtend (w + 1)).msb != (a + b).msb) := by
    have hres := addPState_res_eq a b
    dsimp only [ConditionHolds, addPState, AddWithCarry]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_add] at hres ⊢
    rw [hres]
  rw [hvs, addPState_ssum_msb, BitVec.saddOverflow_eq]
  have hw : 0 < w := Nat.pos_of_ne_zero (NeZero.ne w)
  have hpow := natCast_two_pow_eq hw
  have halo := a.le_toInt; have hahi := a.toInt_lt
  have hblo := b.le_toInt; have hbhi := b.toInt_lt
  have hamsb := BitVec.msb_eq_toInt (x := a)
  have hbmsb := BitVec.msb_eq_toInt (x := b)
  cases ha : a.msb <;> cases hb : b.msb
  · have ha0 : 0 ≤ a.toInt := by rw [ha] at hamsb; simp at hamsb; omega
    have hb0 : 0 ≤ b.toInt := by rw [hb] at hbmsb; simp at hbmsb; omega
    have hsum : ¬ (b.toInt + a.toInt < 0) := by omega
    simp [hsum]
  · have ha0 : 0 ≤ a.toInt := by rw [ha] at hamsb; simp at hamsb; omega
    have hb0 : b.toInt < 0 := by rw [hb] at hbmsb; simp at hbmsb; omega
    have hres : (a + b).toInt = a.toInt + b.toInt := by
      rw [BitVec.toInt_add]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hmsb : (a + b).msb = decide (b.toInt + a.toInt < 0) := by
      rw [BitVec.msb_eq_toInt, hres, Int.add_comm]
    simp [hmsb]
  · have ha0 : a.toInt < 0 := by rw [ha] at hamsb; simp at hamsb; omega
    have hb0 : 0 ≤ b.toInt := by rw [hb] at hbmsb; simp at hbmsb; omega
    have hres : (a + b).toInt = a.toInt + b.toInt := by
      rw [BitVec.toInt_add]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hmsb : (a + b).msb = decide (b.toInt + a.toInt < 0) := by
      rw [BitVec.msb_eq_toInt, hres, Int.add_comm]
    simp [hmsb]
  · have ha0 : a.toInt < 0 := by rw [ha] at hamsb; simp at hamsb; omega
    have hb0 : b.toInt < 0 := by rw [hb] at hbmsb; simp at hbmsb; omega
    have hsum : b.toInt + a.toInt < 0 := by omega
    simp [hsum]

/-- No signed overflow `VC` (`!V`) on `addPState a b` (`ADDS` / `CMN`). -/
theorem fuse_add_VC {w : Nat} [NeZero w] (a b : BitVec w) :
    ConditionHolds .VC (addPState a b) = !BitVec.saddOverflow a b := by
  have hvc : ConditionHolds .VC (addPState a b) = !ConditionHolds .VS (addPState a b) := rfl
  rw [hvc, fuse_add_VS]



/-- Push `ConditionHolds` through a `Prop`-guarded `if` (e.g. `CCMP` / `ccmp32` / `ccmp64`). -/
theorem condHolds_ite_prop (cc : CondCode) (p : Prop) [Decidable p] (ps₁ ps₂ : PState) :
    ConditionHolds cc (if p then ps₁ else ps₂) =
      if p then ConditionHolds cc ps₁ else ConditionHolds cc ps₂ := by
  split <;> rfl

/-- Evaluate `ConditionHolds` on a literal `PState` constructor. -/
theorem condHolds_pstate_mk (cc : CondCode) (n z c v : Bool) :
    ConditionHolds cc { n := n, z := z, c := c, v := v } =
      match cc with
      | .EQ => z | .NE => !z | .CS => c | .CC => !c
      | .MI => n | .PL => !n | .VS => v | .VC => !v
      | .HI => c && !z | .LS => !(c && !z)
      | .GE => (n == v) | .LT => (n != v)
      | .GT => !z && (n == v) | .LE => z || (n != v)
      | .AL | .NV => true := by
  cases cc <;> try rfl
  · cases z <;> cases n <;> cases v <;> rfl

/-- Evaluate `ConditionHolds` on the all-zero processor state `{}`. -/
theorem condHolds_pstate_zero (cc : CondCode) :
    ConditionHolds cc {} =
      match cc with
      | .EQ | .CS | .MI | .VS | .HI | .LT | .LE => false
      | .NE | .CC | .PL | .VC | .LS | .GE | .GT | .AL | .NV => true := by
  cases cc <;> rfl


private theorem bitfieldOp_beq_ubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
private theorem bitfieldOp_beq_ubfm_sbfm : (BitfieldOp.UBFM == BitfieldOp.SBFM) = false := rfl

/-- Symbolic 32-bit `UBFM` (`LSL`) reduction. -/
theorem evalBitfield_w32_ubfm_lsl (dst src : BitVec 64) (immr imms : Nat)
    (h1 : immr < 32) (h2 : imms + 1 = immr) :
    Arm64.evalBitfield .W32 .UBFM dst src immr imms =
      ((src.truncate 32) <<< (32 - immr)).zeroExtend 64 := by
  unfold Arm64.evalBitfield
  have hmod1 : immr % 32 = immr := Nat.mod_eq_of_lt h1
  have hmod2 : imms % 32 = imms := Nat.mod_eq_of_lt (by omega)
  have hne : immr ≠ 32 := by omega
  have hgt : imms < immr := by omega
  simp only [hmod1, hmod2, h2, hne, hgt, bitfieldOp_beq_ubfm, bitfieldOp_beq_ubfm_sbfm,
    Bool.true_and, Bool.false_and, Bool.false_eq_true, beq_iff_eq, ↓reduceIte, decide_true]
  rw [trunc32_shl64, truncate_zeroExtend_32_64]

/-- Symbolic 32-bit `UBFM` (`LSR`) reduction. -/
theorem evalBitfield_w32_ubfm_lsr (dst src : BitVec 64) (immr : Nat) (h1 : immr < 32) :
    Arm64.evalBitfield .W32 .UBFM dst src immr 31 =
      ((src.truncate 32) >>> immr).zeroExtend 64 := by
  unfold Arm64.evalBitfield
  have hmod1 : immr % 32 = immr := Nat.mod_eq_of_lt h1
  simp only [hmod1, bitfieldOp_beq_ubfm, Bool.true_and, beq_iff_eq, ↓reduceIte]
  rw [zeroExtend_ushiftRight_of_le (src.truncate 32) immr (by decide), truncate_zeroExtend_32_64]

/-- Symbolic 64-bit `UBFM` (`LSL`) reduction. -/
theorem evalBitfield_w64_ubfm_lsl (dst src : BitVec 64) (immr imms : Nat)
    (h1 : immr < 64) (h2 : imms + 1 = immr) :
    Arm64.evalBitfield .W64 .UBFM dst src immr imms = src <<< (64 - immr) := by
  unfold Arm64.evalBitfield
  have hmod1 : immr % 64 = immr := Nat.mod_eq_of_lt h1
  have hmod2 : imms % 64 = imms := Nat.mod_eq_of_lt (by omega)
  have hne : immr ≠ 64 := by omega
  have hgt : imms < immr := by omega
  simp only [hmod1, hmod2, h2, hne, hgt, bitfieldOp_beq_ubfm, bitfieldOp_beq_ubfm_sbfm,
    Bool.true_and, Bool.false_and, Bool.false_eq_true, beq_iff_eq, ↓reduceIte, decide_true]

/-- Symbolic 64-bit `UBFM` (`LSR`) reduction. -/
theorem evalBitfield_w64_ubfm_lsr (dst src : BitVec 64) (immr : Nat) (h1 : immr < 64) :
    Arm64.evalBitfield .W64 .UBFM dst src immr 63 = src >>> immr := by
  unfold Arm64.evalBitfield
  have hmod1 : immr % 64 = immr := Nat.mod_eq_of_lt h1
  simp only [hmod1, bitfieldOp_beq_ubfm, Bool.true_and, beq_iff_eq, ↓reduceIte]

private theorem bitfieldOp_beq_sbfm_ubfm : (BitfieldOp.SBFM == BitfieldOp.UBFM) = false := rfl
private theorem bitfieldOp_beq_sbfm : (BitfieldOp.SBFM == BitfieldOp.SBFM) = true := rfl

private theorem testBit_two_pow_sub_one (n i : Nat) :
    (Nat.shiftLeft 1 n - 1).testBit i = decide (i < n) := by
  have hsh : Nat.shiftLeft 1 n = 2 ^ n := by
    change 1 <<< n = 2 ^ n
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hsh]
  exact Nat.testBit_two_pow_sub_one n i

private theorem evalBitfield_w64_sbfm_zero (dst src : BitVec 64) (imms : Nat)
    (h1 : imms + 1 < 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 0 imms = (src.truncate (imms + 1)).signExtend 64 := by
  unfold Arm64.evalBitfield
  have hmod : imms % 64 = imms := Nat.mod_eq_of_lt (by omega)
  have hne : imms + 1 ≠ 64 := by omega
  simp only [hmod, hne, Nat.zero_mod, Nat.sub_zero, Nat.zero_le,
    bitfieldOp_beq_sbfm_ubfm, bitfieldOp_beq_sbfm,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, beq_iff_eq, ↓reduceIte,
    BitVec.ushiftRight_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, testBit_two_pow_sub_one,
    BitVec.getLsbD_signExtend, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.msb_eq_getLsbD_last, Nat.add_sub_cancel]
  by_cases hlt : i < imms + 1
  · simp [hlt]
  · have himms : imms < imms + 1 := by omega
    cases hsign : src.getLsbD imms
    · simp [hlt, himms]
    · have hff : (0xffffffffffffffff#64).getLsbD i = true := by
        have hEq : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
        rw [hEq, BitVec.getLsbD_allOnes]
        exact decide_eq_true hi
      simp [hlt, himms, hff]

private theorem evalBitfield_w32_sbfm_zero (dst src : BitVec 64) (imms : Nat)
    (h1 : imms + 1 < 32) :
    Arm64.evalBitfield .W32 .SBFM dst src 0 imms =
      ((src.truncate (imms + 1)).signExtend 32).zeroExtend 64 := by
  unfold Arm64.evalBitfield
  have hmod : imms % 32 = imms := Nat.mod_eq_of_lt (by omega)
  have hne : imms + 1 ≠ 32 := by omega
  simp only [hmod, hne, Nat.zero_mod, Nat.sub_zero, Nat.zero_le,
    bitfieldOp_beq_sbfm_ubfm, bitfieldOp_beq_sbfm,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, beq_iff_eq, ↓reduceIte,
    BitVec.ushiftRight_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have himms32 : imms < 32 := by omega
  have himms64 : imms < 64 := by omega
  have himms1 : imms < imms + 1 := by omega
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
    Nat.add_sub_cancel, hi, decide_true, Bool.true_and, himms32, himms64, himms1,
    testBit_two_pow_sub_one]
  by_cases hi32 : i < 32
  · simp only [hi32, decide_true, Bool.true_and]
    by_cases hlt : i < imms + 1
    · simp [hlt]
    · cases hsign : src.getLsbD imms
      · simp [hlt]
      · have hff : (0xffffffffffffffff#64).getLsbD i = true := by
          have hEq : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
          rw [hEq, BitVec.getLsbD_allOnes]
          exact decide_eq_true hi
        simp [hlt, hff]
  · simp [hi32]

/-- Symbolic 64-bit `SBFM` (`SXTW`) reduction. -/
theorem evalBitfield_w64_sbfm_sxtw (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 0 31 = (src.truncate 32).signExtend 64 :=
  evalBitfield_w64_sbfm_zero dst src 31 (by decide)

/-- Symbolic 64-bit `SBFM` (`SXTB`) reduction. -/
theorem evalBitfield_w64_sbfm_sxtb (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 0 7 = (src.truncate 8).signExtend 64 :=
  evalBitfield_w64_sbfm_zero dst src 7 (by decide)

/-- Symbolic 64-bit `SBFM` (`SXTH`) reduction. -/
theorem evalBitfield_w64_sbfm_sxth (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 0 15 = (src.truncate 16).signExtend 64 :=
  evalBitfield_w64_sbfm_zero dst src 15 (by decide)

/-- Symbolic 32-bit `SBFM` (`SXTB`) reduction. -/
theorem evalBitfield_w32_sbfm_sxtb (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .SBFM dst src 0 7 = ((src.truncate 8).signExtend 32).zeroExtend 64 :=
  evalBitfield_w32_sbfm_zero dst src 7 (by decide)

/-- Symbolic 32-bit `SBFM` (`SXTH`) reduction. -/
theorem evalBitfield_w32_sbfm_sxth (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .SBFM dst src 0 15 = ((src.truncate 16).signExtend 32).zeroExtend 64 :=
  evalBitfield_w32_sbfm_zero dst src 15 (by decide)


/-! ## 7. Unified `vdec_norm` Tactic -/

/-- Deterministically normalize `ConditionHolds`, cast towers, algebraic identities, `CMN`
    equalities, `-O2` unsigned range-shifts, negation-push, `ite`-bool roundtrips, and `UBFM`
    shifts in the goal without unfolding `AddWithCarry`. -/
macro "vdec_norm" : tactic => `(tactic| (
  try vdec_fuse
  try simp only [
    fuse_add_GE, fuse_add_LT, fuse_add_GT, fuse_add_LE, fuse_add_VS, fuse_add_VC,
    condHolds_ite_prop, condHolds_pstate_mk, condHolds_pstate_zero,
    setWidth_self, signExtend_self, setWidth_setWidth_same,
    zeroExtend_zero, signExtend_zero, truncate_zero,
    truncate_zeroExtend_32_64, truncate_signExtend_32_64, truncate_signExtend_32_64_bv32,
    zeroExtend64_and_mask32, mask32_and_zeroExtend64,
    truncate32_and_mask32, truncate32_mask32_and,
    trunc32_add_zext64, trunc32_add_zext64_right,
    trunc32_sub_zext64, trunc32_sub_zext64_right,
    trunc32_neg_zext64, trunc32_shl64,
    bv_add_zero, bv_zero_add, bv_sub_zero, bv_sub_self,
    bv_ofInt_zero, bv_ofInt_ofNat, BitVec.ofInt_ofNat, BitVec.reduceSetWidth,
    bv_zeroExtend_ofNat, Nat.reducePow, Nat.reduceMod, BitVec.reduceOfNat,
    bv_add_ofNat_assoc, bv_add_ofNat_comm_assoc,
    bv_add_ofInt_add_ofNat, bv_add_ofNat_add_ofInt,
    bv_or_zero, bv_zero_or, bv_xor_zero, bv_zero_xor, bv_xor_self,
    bv_and_zero, bv_zero_and, bv_and_allOnes, bv_allOnes_and,
    bv_or_allOnes, bv_allOnes_or, bv_mul_one, bv_one_mul, bv_mul_zero, bv_zero_mul,
    bv_shl_zero, bv_ushr_zero, bv_not_not,
    bv32_and_allOnes, bv32_allOnes_and, bv64_and_allOnes, bv64_allOnes_and,
    bv32_add_allOnes_eq_sub_one, bv32_allOnes_add_eq_sub_one, bv32_sub_allOnes_eq_add_one,
    bv64_add_allOnes_eq_sub_one, bv64_allOnes_add_eq_sub_one, bv64_sub_allOnes_eq_add_one,
    add_eq_zero_iff_eq_neg, add_ne_zero_iff_ne_neg,
    add_beq_zero_eq, add_bne_zero_eq,
    not_lt_iff_le, not_le_iff_lt,
    not_decide_lt_eq_decide_le, not_decide_le_eq_decide_lt,
    not_ult_eq_ule, not_ule_eq_ult,
    not_slt_eq_sle, not_sle_eq_slt,
    not_beq_eq_bne, not_bne_eq_beq,
    ite_bool_one_zero_bne_zero, ite_bool_one_zero_beq_zero, ite_bool_one_zero_beq_one,
    ite_bool_zero_one_bne_zero, ite_bool_zero_one_beq_zero, ite_bool_zero_one_beq_one,
    ite_bool_one_zero_ne_zero_iff, ite_bool_one_zero_eq_zero_iff,
    ite_bool_one_zero_eq_one_iff, ite_bool_zero_one_ne_zero_iff,
    ite_one_zero_ne_zero_iff, ite_one_zero_eq_zero_iff, ite_one_zero_eq_one_iff,
    ite_zero_one_ne_zero_iff, ite_zero_one_eq_zero_iff, ite_zero_one_eq_one_iff,
    ite_one_zero_bne_zero_eq, ite_one_zero_beq_zero_eq, ite_one_zero_beq_one_eq,
    ite_zero_one_bne_zero_eq, ite_zero_one_beq_zero_eq,
    ite_one_zero_zeroExtend, ite_one_zero_truncate,
    and1_eq_zero_iff_lsb32, and1_eq_zero_iff_lsb64,
    and1_beq_zero_eq_lsb32, and1_bne_zero_eq_lsb32,
    and1_beq_zero_eq_lsb64, and1_bne_zero_eq_lsb64,
    getLsbD_zero_ite_bool_one_zero, decide_bool_eq_true,
    Bool.not_and, Bool.not_or, Bool.not_not, Bool.not_true, Bool.not_false,
    Decidable.not_not, not_true_eq_false, not_false_eq_true, ite_true, ite_false, ite_self,
    evalBitfield_w64_sbfm_sxtw, evalBitfield_w64_sbfm_sxtb, evalBitfield_w64_sbfm_sxth,
    evalBitfield_w32_sbfm_sxtb, evalBitfield_w32_sbfm_sxth]
  try vdec_fuse
  try simp (discharger := first | assumption | decide) only [
    sub_ult_iff_range, sub_ule_iff_range,
    add_neg_ult_iff_range, add_neg_ule_iff_range,
    add_ofNat_ult_iff_range, add_ofNat_ule_iff_range,
    ule_sub_iff_outside, ult_sub_iff_outside,
    decide_sub_ult_eq_range, decide_sub_ule_eq_range,
    decide_add_neg_ult_eq_range, decide_add_neg_ule_eq_range,
    ult_sub_eq_range, ule_sub_eq_range,
    evalBitfield_w32_ubfm_lsl, evalBitfield_w32_ubfm_lsr,
    evalBitfield_w64_ubfm_lsl, evalBitfield_w64_ubfm_lsr]
  try simp only [
    Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, BitVec.reduceOfNat,
    BitVec.reduceOfInt,
    BitVec.reduceOr, BitVec.reduceAnd,
    bv_add_zero, bv_zero_add]))

/-- Run `vdec_norm` on hypothesis `h`. -/
macro "vdec_norm" " at " h:ident : tactic => `(tactic| (
  try vdec_fuse at $h:ident
  try simp only [
    fuse_add_GE, fuse_add_LT, fuse_add_GT, fuse_add_LE, fuse_add_VS, fuse_add_VC,
    condHolds_ite_prop, condHolds_pstate_mk, condHolds_pstate_zero,
    setWidth_self, signExtend_self, setWidth_setWidth_same,
    zeroExtend_zero, signExtend_zero, truncate_zero,
    truncate_zeroExtend_32_64, truncate_signExtend_32_64, truncate_signExtend_32_64_bv32,
    zeroExtend64_and_mask32, mask32_and_zeroExtend64,
    truncate32_and_mask32, truncate32_mask32_and,
    trunc32_add_zext64, trunc32_add_zext64_right,
    trunc32_sub_zext64, trunc32_sub_zext64_right,
    trunc32_neg_zext64, trunc32_shl64,
    bv_add_zero, bv_zero_add, bv_sub_zero, bv_sub_self,
    bv_ofInt_zero, bv_ofInt_ofNat, BitVec.ofInt_ofNat, BitVec.reduceSetWidth,
    bv_zeroExtend_ofNat, Nat.reducePow, Nat.reduceMod, BitVec.reduceOfNat,
    bv_add_ofNat_assoc, bv_add_ofNat_comm_assoc,
    bv_add_ofInt_add_ofNat, bv_add_ofNat_add_ofInt,
    bv_or_zero, bv_zero_or, bv_xor_zero, bv_zero_xor, bv_xor_self,
    bv_and_zero, bv_zero_and, bv_and_allOnes, bv_allOnes_and,
    bv_or_allOnes, bv_allOnes_or, bv_mul_one, bv_one_mul, bv_mul_zero, bv_zero_mul,
    bv_shl_zero, bv_ushr_zero, bv_not_not,
    bv32_and_allOnes, bv32_allOnes_and, bv64_and_allOnes, bv64_allOnes_and,
    bv32_add_allOnes_eq_sub_one, bv32_allOnes_add_eq_sub_one, bv32_sub_allOnes_eq_add_one,
    bv64_add_allOnes_eq_sub_one, bv64_allOnes_add_eq_sub_one, bv64_sub_allOnes_eq_add_one,
    add_eq_zero_iff_eq_neg, add_ne_zero_iff_ne_neg,
    add_beq_zero_eq, add_bne_zero_eq,
    not_lt_iff_le, not_le_iff_lt,
    not_decide_lt_eq_decide_le, not_decide_le_eq_decide_lt,
    not_ult_eq_ule, not_ule_eq_ult,
    not_slt_eq_sle, not_sle_eq_slt,
    not_beq_eq_bne, not_bne_eq_beq,
    ite_bool_one_zero_bne_zero, ite_bool_one_zero_beq_zero, ite_bool_one_zero_beq_one,
    ite_bool_zero_one_bne_zero, ite_bool_zero_one_beq_zero, ite_bool_zero_one_beq_one,
    ite_bool_one_zero_ne_zero_iff, ite_bool_one_zero_eq_zero_iff,
    ite_bool_one_zero_eq_one_iff, ite_bool_zero_one_ne_zero_iff,
    ite_one_zero_ne_zero_iff, ite_one_zero_eq_zero_iff, ite_one_zero_eq_one_iff,
    ite_zero_one_ne_zero_iff, ite_zero_one_eq_zero_iff, ite_zero_one_eq_one_iff,
    ite_one_zero_bne_zero_eq, ite_one_zero_beq_zero_eq, ite_one_zero_beq_one_eq,
    ite_zero_one_bne_zero_eq, ite_zero_one_beq_zero_eq,
    ite_one_zero_zeroExtend, ite_one_zero_truncate,
    and1_eq_zero_iff_lsb32, and1_eq_zero_iff_lsb64,
    and1_beq_zero_eq_lsb32, and1_bne_zero_eq_lsb32,
    and1_beq_zero_eq_lsb64, and1_bne_zero_eq_lsb64,
    getLsbD_zero_ite_bool_one_zero, decide_bool_eq_true,
    Bool.not_and, Bool.not_or, Bool.not_not, Bool.not_true, Bool.not_false,
    Decidable.not_not, not_true_eq_false, not_false_eq_true, ite_true, ite_false, ite_self,
    evalBitfield_w64_sbfm_sxtw, evalBitfield_w64_sbfm_sxtb, evalBitfield_w64_sbfm_sxth,
    evalBitfield_w32_sbfm_sxtb, evalBitfield_w32_sbfm_sxth] at $h:ident
  try vdec_fuse at $h:ident
  try simp (discharger := first | assumption | decide) only [
    sub_ult_iff_range, sub_ule_iff_range,
    add_neg_ult_iff_range, add_neg_ule_iff_range,
    add_ofNat_ult_iff_range, add_ofNat_ule_iff_range,
    ule_sub_iff_outside, ult_sub_iff_outside,
    decide_sub_ult_eq_range, decide_sub_ule_eq_range,
    decide_add_neg_ult_eq_range, decide_add_neg_ule_eq_range,
    ult_sub_eq_range, ule_sub_eq_range,
    evalBitfield_w32_ubfm_lsl, evalBitfield_w32_ubfm_lsr,
    evalBitfield_w64_ubfm_lsl, evalBitfield_w64_ubfm_lsr] at $h:ident
  try simp only [
    Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, BitVec.reduceOfNat,
    BitVec.reduceOfInt,
    BitVec.reduceOr, BitVec.reduceAnd,
    bv_add_zero, bv_zero_add] at $h:ident))

/-- Run `vdec_norm` across the goal and all hypotheses. -/
macro "vdec_norm" " at " "*" : tactic => `(tactic| (
  try vdec_fuse at *
  try simp only [
    fuse_add_GE, fuse_add_LT, fuse_add_GT, fuse_add_LE, fuse_add_VS, fuse_add_VC,
    condHolds_ite_prop, condHolds_pstate_mk, condHolds_pstate_zero,
    setWidth_self, signExtend_self, setWidth_setWidth_same,
    zeroExtend_zero, signExtend_zero, truncate_zero,
    truncate_zeroExtend_32_64, truncate_signExtend_32_64, truncate_signExtend_32_64_bv32,
    zeroExtend64_and_mask32, mask32_and_zeroExtend64,
    truncate32_and_mask32, truncate32_mask32_and,
    trunc32_add_zext64, trunc32_add_zext64_right,
    trunc32_sub_zext64, trunc32_sub_zext64_right,
    trunc32_neg_zext64, trunc32_shl64,
    bv_add_zero, bv_zero_add, bv_sub_zero, bv_sub_self,
    bv_ofInt_zero, bv_ofInt_ofNat, BitVec.ofInt_ofNat, BitVec.reduceSetWidth,
    bv_zeroExtend_ofNat, Nat.reducePow, Nat.reduceMod, BitVec.reduceOfNat,
    bv_add_ofNat_assoc, bv_add_ofNat_comm_assoc,
    bv_add_ofInt_add_ofNat, bv_add_ofNat_add_ofInt,
    bv_or_zero, bv_zero_or, bv_xor_zero, bv_zero_xor, bv_xor_self,
    bv_and_zero, bv_zero_and, bv_and_allOnes, bv_allOnes_and,
    bv_or_allOnes, bv_allOnes_or, bv_mul_one, bv_one_mul, bv_mul_zero, bv_zero_mul,
    bv_shl_zero, bv_ushr_zero, bv_not_not,
    bv32_and_allOnes, bv32_allOnes_and, bv64_and_allOnes, bv64_allOnes_and,
    bv32_add_allOnes_eq_sub_one, bv32_allOnes_add_eq_sub_one, bv32_sub_allOnes_eq_add_one,
    bv64_add_allOnes_eq_sub_one, bv64_allOnes_add_eq_sub_one, bv64_sub_allOnes_eq_add_one,
    add_eq_zero_iff_eq_neg, add_ne_zero_iff_ne_neg,
    add_beq_zero_eq, add_bne_zero_eq,
    not_lt_iff_le, not_le_iff_lt,
    not_decide_lt_eq_decide_le, not_decide_le_eq_decide_lt,
    not_ult_eq_ule, not_ule_eq_ult,
    not_slt_eq_sle, not_sle_eq_slt,
    not_beq_eq_bne, not_bne_eq_beq,
    ite_bool_one_zero_bne_zero, ite_bool_one_zero_beq_zero, ite_bool_one_zero_beq_one,
    ite_bool_zero_one_bne_zero, ite_bool_zero_one_beq_zero, ite_bool_zero_one_beq_one,
    ite_bool_one_zero_ne_zero_iff, ite_bool_one_zero_eq_zero_iff,
    ite_bool_one_zero_eq_one_iff, ite_bool_zero_one_ne_zero_iff,
    ite_one_zero_ne_zero_iff, ite_one_zero_eq_zero_iff, ite_one_zero_eq_one_iff,
    ite_zero_one_ne_zero_iff, ite_zero_one_eq_zero_iff, ite_zero_one_eq_one_iff,
    ite_one_zero_bne_zero_eq, ite_one_zero_beq_zero_eq, ite_one_zero_beq_one_eq,
    ite_zero_one_bne_zero_eq, ite_zero_one_beq_zero_eq,
    ite_one_zero_zeroExtend, ite_one_zero_truncate,
    and1_eq_zero_iff_lsb32, and1_eq_zero_iff_lsb64,
    and1_beq_zero_eq_lsb32, and1_bne_zero_eq_lsb32,
    and1_beq_zero_eq_lsb64, and1_bne_zero_eq_lsb64,
    getLsbD_zero_ite_bool_one_zero, decide_bool_eq_true,
    Bool.not_and, Bool.not_or, Bool.not_not, Bool.not_true, Bool.not_false,
    Decidable.not_not, not_true_eq_false, not_false_eq_true, ite_true, ite_false, ite_self,
    evalBitfield_w64_sbfm_sxtw, evalBitfield_w64_sbfm_sxtb, evalBitfield_w64_sbfm_sxth,
    evalBitfield_w32_sbfm_sxtb, evalBitfield_w32_sbfm_sxth] at *
  try vdec_fuse at *
  try simp (discharger := first | assumption | decide) only [
    sub_ult_iff_range, sub_ule_iff_range,
    add_neg_ult_iff_range, add_neg_ule_iff_range,
    add_ofNat_ult_iff_range, add_ofNat_ule_iff_range,
    ule_sub_iff_outside, ult_sub_iff_outside,
    decide_sub_ult_eq_range, decide_sub_ule_eq_range,
    decide_add_neg_ult_eq_range, decide_add_neg_ule_eq_range,
    ult_sub_eq_range, ule_sub_eq_range,
    evalBitfield_w32_ubfm_lsl, evalBitfield_w32_ubfm_lsr,
    evalBitfield_w64_ubfm_lsl, evalBitfield_w64_ubfm_lsr] at *
  try simp only [
    Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, BitVec.reduceOfNat,
    BitVec.reduceOfInt,
    BitVec.reduceOr, BitVec.reduceAnd,
    bv_add_zero, bv_zero_add] at *))

/-- Unfold generated `*HighBlk*` definitions while zeta-reducing non-dependent `have` bindings
    (`zetaHave := true`) so subsequent `rw [readStateMem_...]` / `mprog_*` steps see concrete
    pointer arithmetic instead of opaque local `have` variables. -/
syntax "vdec_step_blk" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" at " ident)? : tactic

macro_rules
  | `(tactic| vdec_step_blk) =>
      `(tactic| dsimp (config := { zetaHave := true }) only [])
  | `(tactic| vdec_step_blk [$ls,*]) =>
      `(tactic| dsimp (config := { zetaHave := true }) only [$ls,*])
  | `(tactic| vdec_step_blk at $h:ident) =>
      `(tactic| dsimp (config := { zetaHave := true }) only [] at $h:ident)
  | `(tactic| vdec_step_blk [$ls,*] at $h:ident) =>
      `(tactic| dsimp (config := { zetaHave := true }) only [$ls,*] at $h:ident)


/-! ## Sanity Checks -/

private example (a : BitVec 32) (b : BitVec 64) :
    ((a.zeroExtend 64 + b) &&& 0xffffffff#64).truncate 32 = a + b.truncate 32 := by
  vdec_norm

private example (x c : BitVec 32) :
    ConditionHolds .NE (addPState x c) = (x != -c) := by
  vdec_norm

private example (x : BitVec 32) :
    (x - 0x30#32 < 10#32) ↔ (0x30#32 ≤ x ∧ x < 0x30#32 + 10#32) := by
  vdec_norm

private example (a b : BitVec 64) :
    ((if !(a.slt b) then 1#32 else 0#32) != 0#32) = b.sle a := by
  vdec_norm

private example (x : BitVec 32) (h : ¬ (x - 0x30#32 < 10#32)) :
    x < 0x30#32 ∨ 0x30#32 + 10#32 ≤ x := by
  vdec_norm at h
  exact h

private example (x : BitVec 32) (h : x + 0xffffffff#32 = 0#32) :
    x - 1#32 = 0#32 := by
  vdec_norm at *
  exact h

private example (x : BitVec 64) :
    (x + BitVec.ofInt 64 4) + 18446744073709551612#64 = x := by
  vdec_norm

end VDec.High
