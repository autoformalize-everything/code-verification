/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltModel
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4Ops
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltComputeFloatV4
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltCore
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTableProps

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt.PureFp

/-! ## Standalone BitVec & Pure Arithmetic Helpers for `compute_float` -/

private theorem cf_bv64_page_recombine (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have h1 : (a &&& 0xfffffffffffff000#64).toNat = (a.toNat / 4096) * 4096 := by
    have hshift : (a &&& 0xfffffffffffff000#64) = (a >>> 12) <<< 12 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h12 : i < 12
      · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by
          have hf : ∀ k : Fin 12, (0xfffffffffffff000#64 : BitVec 64).getLsbD k.val = false := by decide
          exact hf ⟨i, h12⟩
        simp [hm, BitVec.getLsbD_shiftLeft, h12]
      · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by
          have hf : ∀ k : Fin 64, ¬(k.val < 12) → (0xfffffffffffff000#64 : BitVec 64).getLsbD k.val = true := by decide
          exact hf ⟨i, hi⟩ h12
        rw [BitVec.getLsbD_and, hm, Bool.and_true, BitVec.getLsbD_shiftLeft,
            decide_eq_true hi, decide_eq_false h12, Bool.not_false, Bool.true_and, Bool.true_and,
            BitVec.getLsbD_ushiftRight, show 12 + (i - 12) = i by omega]
    rw [hshift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
        Nat.shiftRight_eq_div_pow, show (2 ^ 12 : Nat) = 4096 from rfl,
        Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  have h2 : (a &&& 0x0000000000000fff#64).toNat = a.toNat % 4096 := by
    rw [BitVec.toNat_and, show (0x0000000000000fff#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, h1, h2]
  have hdm := Nat.div_add_mod a.toNat 4096
  have hlt := a.isLt
  rw [Nat.mul_comm, hdm, Nat.mod_eq_of_lt hlt]

private theorem cf_bv64_addS_xor_slt (x : BitVec 64) (c : BitVec 64) :
    (BitVec.slt (x + c) 0#64 !=
      decide (x.toInt + c.toInt < -9223372036854775808 ∨ 9223372036854775808 ≤ x.toInt + c.toInt)) =
    decide (x.toInt + c.toInt < 0) := by
  have hx := BitVec.toInt_eq_toNat_cond x
  have hc := BitVec.toInt_eq_toNat_cond c
  have hadd := BitVec.toInt_add x c
  rw [BitVec.slt_eq_decide]
  have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
  rw [h0, hadd]
  have hlt_x := x.isLt
  have hlt_c := c.isLt
  have hxb : -9223372036854775808 ≤ x.toInt ∧ x.toInt < 9223372036854775808 := by
    rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl] at hx hlt_x
    split at hx <;> omega
  have hcb : -9223372036854775808 ≤ c.toInt ∧ c.toInt < 9223372036854775808 := by
    rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl] at hc hlt_c
    split at hc <;> omega
  by_cases hov1 : x.toInt + c.toInt < -9223372036854775808
  · have hbm : (x.toInt + c.toInt).bmod (2 ^ 64) = x.toInt + c.toInt + 18446744073709551616 := by
      have h1 : (x.toInt + c.toInt + 18446744073709551616).bmod (2 ^ 64) =
          x.toInt + c.toInt + 18446744073709551616 := by
        rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [← h1]
      exact (Int.add_bmod_right _ _).symm
    rw [hbm]
    have hge0 : ¬(x.toInt + c.toInt + 18446744073709551616 < 0) := by omega
    have hlt0 : x.toInt + c.toInt < 0 := by omega
    simp [hov1, hge0, hlt0]
  · by_cases hov2 : 9223372036854775808 ≤ x.toInt + c.toInt
    · have hbm : (x.toInt + c.toInt).bmod (2 ^ 64) = x.toInt + c.toInt - 18446744073709551616 := by
        have h1 : (x.toInt + c.toInt - 18446744073709551616).bmod (2 ^ 64) =
            x.toInt + c.toInt - 18446744073709551616 := by
          rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl]
          exact Int.bmod_eq_of_le (by omega) (by omega)
        rw [← h1]
        have heq : x.toInt + c.toInt = (x.toInt + c.toInt - 18446744073709551616) + (2 ^ 64 : Nat) := by
          change x.toInt + c.toInt = x.toInt + c.toInt - 18446744073709551616 + 18446744073709551616
          omega
        conv => lhs; rw [heq]
        exact Int.add_bmod_right _ _
      rw [hbm]
      have hlt_b : x.toInt + c.toInt - 18446744073709551616 < 0 := by omega
      have hge0 : ¬(x.toInt + c.toInt < 0) := by omega
      simp [hov1, hov2, hlt_b, hge0]
    · have hbm : (x.toInt + c.toInt).bmod (2 ^ 64) = x.toInt + c.toInt := by
        rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      rw [hbm]
      simp [hov1, hov2]

private theorem cf_bv32_addS_xor_slt (x : BitVec 32) (c : BitVec 32)
    (hlo : -2147483648 ≤ x.toInt + c.toInt) (hhi : x.toInt + c.toInt < 2147483648) :
    (BitVec.slt (x + c) 0#32 !=
      decide (x.toInt + c.toInt < -2147483648 ∨ 2147483648 ≤ x.toInt + c.toInt)) =
    decide (x.toInt + c.toInt < 0) := by
  have hbm : (x.toInt + c.toInt).bmod (2 ^ 32) = x.toInt + c.toInt := by
    rw [show (2 ^ 32 : Nat) = 4294967296 from rfl]
    exact Int.bmod_eq_of_le hlo hhi
  have hno : ¬(x.toInt + c.toInt < -2147483648 ∨ 2147483648 ≤ x.toInt + c.toInt) := by omega
  rw [BitVec.slt_eq_decide, BitVec.toInt_add, hbm, show (0#32 : BitVec 32).toInt = 0 from rfl,
      decide_eq_false hno]
  cases decide (x.toInt + c.toInt < 0) <;> rfl

private theorem cf_bvClz_go_eq_sub_log2 (bv : BitVec 64) (hbv : bv ≠ 0#64) :
    ∀ k : Nat, k ≤ 64 → Nat.log2 bv.toNat < k →
      bvClz.go bv k = 63 - Nat.log2 bv.toNat := by
  have hne : bv.toNat ≠ 0 := fun h0 => hbv (BitVec.eq_of_toNat_eq (by simpa using h0))
  have hk_lt : Nat.log2 bv.toNat < 64 := (Nat.log2_lt hne).mpr bv.isLt
  have hk_bit : bv.getLsbD (Nat.log2 bv.toNat) = true := by
    rw [BitVec.getLsbD_eq_getElem hk_lt, BitVec.getElem_eq_testBit_toNat]
    have hlo : 2 ^ Nat.log2 bv.toNat ≤ bv.toNat := two_pow_log2_le hne
    have hhi : bv.toNat < 2 ^ (Nat.log2 bv.toNat + 1) := lt_two_pow_log2_succ hne
    have hdiv : bv.toNat / 2 ^ Nat.log2 bv.toNat = 1 := by
      have hge1 : 1 ≤ bv.toNat / 2 ^ Nat.log2 bv.toNat :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by simpa using hlo)
      have hlt2 : bv.toNat / 2 ^ Nat.log2 bv.toNat < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
          (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hhi)
      omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    rfl
  intro k hk hlt
  induction k with
  | zero => omega
  | succ k' ih =>
    unfold bvClz.go
    by_cases heq : k' = Nat.log2 bv.toNat
    · rw [heq, hk_bit]; simp
    · have hbit_f : bv.getLsbD k' = false := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le (lt_two_pow_log2_succ hne)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      rw [hbit_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega) (by omega)

private theorem cf_bvClz_eq_sub_log2 {bv : BitVec 64} (hbv : bv ≠ 0#64) :
    bvClz bv = 63 - Nat.log2 bv.toNat := by
  have hne : bv.toNat ≠ 0 := fun h0 => hbv (BitVec.eq_of_toNat_eq (by simpa using h0))
  have hk_lt : Nat.log2 bv.toNat < 64 := (Nat.log2_lt hne).mpr bv.isLt
  exact cf_bvClz_go_eq_sub_log2 bv hbv 64 (Nat.le_refl 64) hk_lt

private theorem cf_wNorm_toNat {w : BitVec 64} (hw : w ≠ 0#64) :
    let lz := 63 - Nat.log2 w.toNat
    (w <<< ((BitVec.ofNat 64 lz).toNat % 64)).toNat = w.toNat * 2 ^ lz ∧
    2 ^ 63 ≤ w.toNat * 2 ^ lz ∧ w.toNat * 2 ^ lz < 2 ^ 64 := by
  intro lz
  have hne : w.toNat ≠ 0 := fun h0 => hw (BitVec.eq_of_toNat_eq (by simpa using h0))
  have hk_lt : Nat.log2 w.toNat < 64 := (Nat.log2_lt hne).mpr w.isLt
  have hlo : 2 ^ Nat.log2 w.toNat ≤ w.toNat := two_pow_log2_le hne
  have hhi : w.toNat < 2 ^ (Nat.log2 w.toNat + 1) := lt_two_pow_log2_succ hne
  have hmul_lo : 2 ^ 63 ≤ w.toNat * 2 ^ lz := by
    calc 2 ^ 63 = 2 ^ Nat.log2 w.toNat * 2 ^ lz := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ w.toNat * 2 ^ lz := Nat.mul_le_mul_right _ hlo
  have hmul_hi : w.toNat * 2 ^ lz < 2 ^ 64 := by
    calc w.toNat * 2 ^ lz < 2 ^ (Nat.log2 w.toNat + 1) * 2 ^ lz :=
          Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))
      _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hlz_mod : (BitVec.ofNat 64 lz).toNat % 64 = lz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lz < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, hmul_lo, hmul_hi⟩
  rw [hlz_mod, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul_hi]

private theorem cf_table_off0 (base x : BitVec 64) (hlo : -342 ≤ x.toInt) (hhi : x.toInt ≤ 308) :
    base + (x <<< 4) + 0x1560#64 = base + BitVec.ofNat 64 (16 * (x.toInt + 342).toNat) := by
  rw [BitVec.add_assoc]
  apply congrArg (base + ·)
  have hx_add : x + 0x156#64 = BitVec.ofNat 64 (x.toInt + 342).toNat := by
    apply BitVec.eq_of_toInt_eq
    have h1 : (BitVec.ofNat 64 (x.toInt + 342).toNat).toInt = x.toInt + 342 := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show (x.toInt + 342).toNat < 18446744073709551616 by omega)]
      have hlt : 2 * (x.toInt + 342).toNat < 18446744073709551616 := by omega
      change (if 2 * (x.toInt + 342).toNat < 18446744073709551616 then _ else _) = _
      simp only [hlt, ↓reduceIte]; omega
    rw [BitVec.toInt_add, h1, show (0x156#64 : BitVec 64).toInt = 342 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hshl_dist : (x <<< 4) + 0x1560#64 = (x + 0x156#64) <<< 4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_add,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    change (x.toNat * 16 % 18446744073709551616 + 5472) % 18446744073709551616 =
      (x.toNat + 342) % 18446744073709551616 * 16 % 18446744073709551616
    have hx_lt := x.isLt
    rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl] at hx_lt
    omega
  rw [hshl_dist, hx_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show (x.toInt + 342).toNat < 18446744073709551616 by omega),
      Nat.shiftLeft_eq, show 2 ^ 4 = 16 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (show 16 * (x.toInt + 342).toNat < 18446744073709551616 by omega)]

private theorem cf_table_off8 (base x : BitVec 64) (hlo : -342 ≤ x.toInt) (hhi : x.toInt ≤ 308) :
    base + (x <<< 4) + 0x1568#64 = base + BitVec.ofNat 64 (16 * (x.toInt + 342).toNat + 8) := by
  have h0 := cf_table_off0 base x hlo hhi
  have hsplit : 0x1568#64 = (0x1560#64 : BitVec 64) + 8#64 := rfl
  rw [hsplit, ← BitVec.add_assoc (base + (x <<< 4)), h0, BitVec.add_assoc,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]

private theorem cf_umulh64_eq_ofNat_div (a b : BitVec 64) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 a * BitVec.zeroExtend 128 b) >>> 64) =
      BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have hprod_lt : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.isLt b.isLt
      _ = 2 ^ 128 := by decide
  have hdiv_lt : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr
      (by simpa [show 2 ^ 64 * 2 ^ 64 = 2 ^ 128 by decide] using hprod_lt)
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth_of_le (by decide),
      Nat.mod_eq_of_lt hprod_lt, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hdiv_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt]

private theorem cf_mul64_eq_ofNat_mod (a b : BitVec 64) :
    a * b = BitVec.ofNat 64 ((a.toNat * b.toNat) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 64))]

private theorem cf_not32_and_1ff_ne0 (u : Nat) (hu : u < 2 ^ 64) :
    ((BitVec.zeroExtend 64 (~~~BitVec.truncate 32 (BitVec.ofNat 64 u)) &&& 0x1ff#64) != 0#64) =
      !(u % 512 == 511) := by
  have hlt512 : u % 512 < 512 := Nat.mod_lt u (by decide)
  have h_eq :
      (BitVec.zeroExtend 64 (~~~BitVec.truncate 32 (BitVec.ofNat 64 u)) &&& 0x1ff#64) =
        BitVec.ofNat 64 (511 - u % 512) := by
    have hlow : (BitVec.ofNat 64 u).truncate 9 = BitVec.ofNat 9 (u % 512) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hu, BitVec.toNat_ofNat,
          show (2 ^ 9 : Nat) = 512 from rfl, Nat.mod_eq_of_lt hlt512]
    have hnot9 : ~~~BitVec.ofNat 9 (u % 512) = BitVec.ofNat 9 (511 - u % 512) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (2 ^ 9 : Nat) = 512 from rfl, Nat.mod_eq_of_lt hlt512,
          Nat.mod_eq_of_lt (by omega : 511 - u % 512 < 512)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi9 : i < 9
    · have hm : (0x1ff#64 : BitVec 64).getLsbD i = true := by
        have hf : ∀ k : Fin 9, (0x1ff#64 : BitVec 64).getLsbD k.val = true := by decide
        exact hf ⟨i, hi9⟩
      have h1 : (BitVec.ofNat 64 u).getLsbD i = (BitVec.ofNat 9 (u % 512)).getLsbD i := by
        rw [← hlow, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi9, Bool.true_and]
      have h2 : (BitVec.ofNat 64 (511 - u % 512)).getLsbD i = (BitVec.ofNat 9 (511 - u % 512)).getLsbD i := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi9,
            BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 511 - u % 512 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 511 - u % 512 < 2 ^ 9)]
      rw [BitVec.getLsbD_and, hm, Bool.and_true, BitVec.zeroExtend_eq_setWidth,
          BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and,
          BitVec.getLsbD_not, decide_eq_true (by omega : i < 32), Bool.true_and,
          BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
          decide_eq_true (by omega : i < 32), Bool.true_and,
          h1, h2, ← hnot9, BitVec.getLsbD_not, decide_eq_true hi9, Bool.true_and]
    · have hm : (0x1ff#64 : BitVec 64).getLsbD i = false := by
        have hf : ∀ k : Fin 64, ¬(k.val < 9) → (0x1ff#64 : BitVec 64).getLsbD k.val = false := by decide
        exact hf ⟨i, hi⟩ hi9
      have hr : (BitVec.ofNat 64 (511 - u % 512)).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 511 - u % 512 < 2 ^ 64)]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by omega : 511 - u % 512 < 2 ^ 9)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      rw [BitVec.getLsbD_and, hm, Bool.and_false, hr]
  rw [h_eq]
  by_cases h511 : u % 512 = 511
  · simp [h511]
  · have hne0 : BitVec.ofNat 64 (511 - u % 512) ≠ 0#64 := by
      intro hc; have ht := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 511 - u % 512 < 2 ^ 64)] at ht
      change 511 - u % 512 = 0 at ht; omega
    simp [bne_iff_ne.mpr hne0, beq_false_of_ne h511]

private theorem cf_q_add_27_ult_83 {x : BitVec 64} (hlo : -342 ≤ x.toInt) (hhi : x.toInt ≤ 308) :
    BitVec.ult (x + 0x1b#64) 0x53#64 = decide (¬(x.toInt < -27 ∨ x.toInt > 55)) := by
  have htoI := BitVec.toInt_eq_toNat_cond x
  have hx_lt := x.isLt
  rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl] at htoI hx_lt
  rw [BitVec.ult, BitVec.toNat_add]
  change decide ((x.toNat + 27) % 18446744073709551616 < 83) = _
  by_cases h : x.toInt < -27 ∨ x.toInt > 55
  · have h1 : ¬((x.toNat + 27) % 18446744073709551616 < 83) := by split at htoI <;> omega
    simp [h, h1]
  · have h1 : (x.toNat + 27) % 18446744073709551616 < 83 := by split at htoI <;> omega
    simp [h, h1]

private theorem cf_q_add_4_uge_28 {x : BitVec 64} (hlo : -342 ≤ x.toInt) (hhi : x.toInt ≤ 308) :
    BitVec.ule 0x1c#64 (x + 4#64) = decide (¬(-4 ≤ x.toInt ∧ x.toInt ≤ 23)) := by
  have htoI := BitVec.toInt_eq_toNat_cond x
  have hx_lt := x.isLt
  rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl] at htoI hx_lt
  rw [BitVec.ule, BitVec.toNat_add]
  change decide (28 ≤ (x.toNat + 4) % 18446744073709551616) = _
  by_cases h : -4 ≤ x.toInt ∧ x.toInt ≤ 23
  · have h1 : ¬(28 ≤ (x.toNat + 4) % 18446744073709551616) := by split at htoI <;> omega
    simp [h, h1]
  · have h1 : 28 ≤ (x.toNat + 4) % 18446744073709551616 := by split at htoI <;> omega
    simp [h, h1]

private theorem cf_int_shiftRight_16_eq_ediv (z : Int) :
    z >>> 16 = Int.ediv z 65536 := by
  cases z with
  | ofNat n =>
    change Int.ofNat (n >>> 16) = Int.ofNat (n / 65536)
    rw [Nat.shiftRight_eq_div_pow]
  | negSucc m =>
    change Int.negSucc (m >>> 16) = Int.ediv (Int.negSucc m) 65536
    rw [Nat.shiftRight_eq_div_pow]; rfl

private theorem cf_asr16_mul_217706 {x : BitVec 64} (hlo : -342 ≤ x.toInt) (hhi : x.toInt ≤ 308) :
    (((BitVec.truncate 32 x) * 0x3526a#32).sshiftRight 16).toInt = Int.ediv (217706 * x.toInt) 65536 := by
  have hx32 : (BitVec.truncate 32 x).toInt = x.toInt := by
    have hx_i := BitVec.toInt_eq_toNat_cond x
    have hx_lt := x.isLt
    have h32_i := BitVec.toInt_eq_toNat_cond (x.setWidth 32)
    rw [BitVec.toNat_setWidth] at h32_i
    rw [show (2 ^ 64 : Nat) = 18446744073709551616 from rfl] at hx_i hx_lt
    rw [show (2 ^ 32 : Nat) = 4294967296 from rfl] at h32_i
    rw [BitVec.truncate_eq_setWidth]
    split at hx_i <;> split at h32_i <;> omega
  have hmul : (BitVec.truncate 32 x * 0x3526a#32).toInt = 217706 * x.toInt := by
    rw [BitVec.toInt_mul, hx32, show (0x3526a#32 : BitVec 32).toInt = 217706 from rfl, Int.mul_comm]
    rw [show (2 ^ 32 : Nat) = 4294967296 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.toInt_sshiftRight, hmul]
  exact cf_int_shiftRight_16_eq_ediv _

private theorem cf_and_clear_low2 {m : Nat} (hm : m < 2 ^ 54) (hmod : m % 4 = 1) :
    (BitVec.ofNat 64 m &&& 0x00fffffffffffffc#64) = BitVec.ofNat 64 (m - 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm64 : m < 2 ^ 64 := Nat.lt_trans hm (by decide)
  have hm1_64 : m - 1 < 2 ^ 64 := by omega
  have htb (n k : Nat) : n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    by_cases h1 : (n / 2 ^ k) % 2 = 1
    · simp [h1]
    · have h0 : (n / 2 ^ k) % 2 = 0 := by omega
      simp [h0]
  by_cases hi2 : i < 2
  · have hm_f : (0x00fffffffffffffc#64 : BitVec 64).getLsbD i = false := by
      rcases i with _ | _ | i' <;> (try omega) <;> decide
    have hr_f : (BitVec.ofNat 64 (m - 1)).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1_64, htb]
      rcases i with _ | _ | i' <;> (try omega) <;>
        (simp only [Nat.pow_zero, Nat.pow_succ, Nat.reduceMul]; apply decide_eq_false; omega)
    rw [BitVec.getLsbD_and, hm_f, Bool.and_false, hr_f]
  · by_cases hi54 : i < 54
    · have hm_t : (0x00fffffffffffffc#64 : BitVec 64).getLsbD i = true := by
        have hf : ∀ k : Fin 54, ¬(k.val < 2) →
            (0x00fffffffffffffc#64 : BitVec 64).getLsbD k.val = true := by decide
        exact hf ⟨i, hi54⟩ hi2
      rw [BitVec.getLsbD_and, hm_t, Bool.and_true,
          BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi,
          BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1_64, htb, htb]
      have hp : 2 ^ i = 4 * 2 ^ (i - 2) := by
        rw [← Nat.pow_add 2 2 (i - 2), show 2 + (i - 2) = i by omega]
      have hdiv_eq : m / 2 ^ i = (m - 1) / 2 ^ i := by
        rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1; omega
      rw [hdiv_eq]
    · have hl_f : (BitVec.ofNat 64 m).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      have hr_f : (BitVec.ofNat 64 (m - 1)).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1_64]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by omega : m - 1 < 2 ^ 54)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      rw [BitVec.getLsbD_and, hl_f, Bool.false_and, hr_f]

private theorem cf_clear_bit52 {x : Nat} (hlo : 2 ^ 52 ≤ x) (hhi : x < 2 ^ 53) :
    (BitVec.ofNat 64 x &&& 0xffefffffffffffff#64) = BitVec.ofNat 64 (x - 2 ^ 52) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hx64 : x < 2 ^ 64 := Nat.lt_trans hhi (by decide)
  have hxsub64 : x - 2 ^ 52 < 2 ^ 64 := by omega
  have htb (n k : Nat) : n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    by_cases h1 : (n / 2 ^ k) % 2 = 1
    · simp [h1]
    · have h0 : (n / 2 ^ k) % 2 = 0 := by omega
      simp [h0]
  by_cases hi52 : i < 52
  · have hm_t : (0xffefffffffffffff#64 : BitVec 64).getLsbD i = true := by
      have hf : ∀ k : Fin 52, (0xffefffffffffffff#64 : BitVec 64).getLsbD k.val = true := by decide
      exact hf ⟨i, hi52⟩
    rw [BitVec.getLsbD_and, hm_t, Bool.and_true,
        BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi,
        BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxsub64, htb, htb]
    have hdiv_eq : x / 2 ^ i = (x - 2 ^ 52) / 2 ^ i + 2 * 2 ^ (51 - i) := by
      have hp : 2 ^ 52 = (2 * 2 ^ (51 - i)) * 2 ^ i := by
        rw [show 52 = (1 + (51 - i)) + i by omega, Nat.pow_add, Nat.pow_add]
      have hx_eq : x = (x - 2 ^ 52) + (2 * 2 ^ (51 - i)) * 2 ^ i := by rw [← hp]; omega
      conv => lhs; rw [hx_eq]
      exact Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)
    change decide ((x / 2 ^ i) % 2 = 1) = decide (((x - 2 ^ 52) / 2 ^ i) % 2 = 1)
    rw [hdiv_eq]
    apply congrArg (fun v => decide (v = 1)); omega
  · by_cases heq52 : i = 52
    · subst heq52
      have hm_f : (0xffefffffffffffff#64 : BitVec 64).getLsbD 52 = false := by decide
      have hr_f : (BitVec.ofNat 64 (x - 2 ^ 52)).getLsbD 52 = false := by
        rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxsub64]
        exact Nat.testBit_lt_two_pow (by omega)
      rw [BitVec.getLsbD_and, hm_f, Bool.and_false, hr_f]
    · have hl_f : (BitVec.ofNat 64 x).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      have hr_f : (BitVec.ofNat 64 (x - 2 ^ 52)).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxsub64]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by omega : x - 2 ^ 52 < 2 ^ 53)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      rw [BitVec.getLsbD_and, hl_f, Bool.false_and, hr_f]

private theorem cf_tst_subnormal_carry {m2 : Nat} (hle : m2 ≤ 2 ^ 53) :
    ((BitVec.ofNat 64 m2 &&& 0x01e0000000000000#64) == 0#64) = decide (¬(m2 ≥ 2 ^ 53)) := by
  by_cases hge : m2 ≥ 2 ^ 53
  · have hm2_eq : m2 = 2 ^ 53 := by omega
    subst hm2_eq; decide
  · have hlt : m2 < 2 ^ 53 := by omega
    have hz : (BitVec.ofNat 64 m2 &&& 0x01e0000000000000#64) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi53 : i < 53
      · have hm_f : (0x01e0000000000000#64 : BitVec 64).getLsbD i = false := by
          have hf : ∀ k : Fin 53, (0x01e0000000000000#64 : BitVec 64).getLsbD k.val = false := by decide
          exact hf ⟨i, hi53⟩
        rw [BitVec.getLsbD_and, hm_f, Bool.and_false, BitVec.getLsbD_zero]
      · have hl_f : (BitVec.ofNat 64 m2).getLsbD i = false := by
          rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        rw [BitVec.getLsbD_and, hl_f, Bool.false_and, BitVec.getLsbD_zero]
    rw [hz, decide_eq_true hge]; rfl

private theorem cf_add_and1_eq (x : Nat) (hx : x < 2 ^ 54) :
    (BitVec.ofNat 64 x &&& 1#64) + BitVec.ofNat 64 x = BitVec.ofNat 64 (x + x % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega : x % 2 + x < 2 ^ 64),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x + x % 2 < 2 ^ 64), Nat.add_comm]

private theorem cf_insertBits_3526a :
    bvInsertBits 16 16 (0x0000526a#32 : BitVec 32) 0x00000003#32 = 0x0003526a#32 := by
  decide

private theorem cf_tie_sel (a b c d : Bool) :
    (!(if (!(if (if a = true then b else false) = true then !c else true)) = true
       then !d else true)) = (a && b && c && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem cf_val_select_bool (c a b : Bool) :
    (if (if c = true then Val.bool a else Val.bool b).ty = Ty.bool then
      if c = true then Val.bool a else Val.bool b else Val.default Ty.bool) =
    Val.bool (if c = true then a else b) := by cases c <;> simp [Val.ty]

private theorem cf_val_select_int (w : W) (c : Bool) (a b : BitVec w.bits) :
    (if (if c = true then Val.int w a else Val.int w b).ty = Ty.int w then
      if c = true then Val.int w a else Val.int w b else Val.default (Ty.int w)) =
    Val.int w (if c = true then a else b) := by cases c <;> simp [Val.ty]

private theorem cf_val_asBool_bool (b : Bool) : Val.asBool (Val.bool b) = b := rfl

private theorem cf_evalPureOps_split (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) (k : Nat) (ps : List (CorePureOp × List VarId)) (env : List Val) :
    evalPureOps symAddr ab tlsBase ps env =
      evalPureOps symAddr ab tlsBase (ps.drop k)
        (evalPureOps symAddr ab tlsBase (ps.take k) env) := by
  conv => lhs; rw [← List.take_append_drop k ps]
  exact evalPureOps_append symAddr ab tlsBase (ps.take k) (ps.drop k) env

private def cfExpected (q : BitVec 64) (lz upper lower : Nat) : BitVec 64 × BitVec 32 :=
  let upperbit : Nat := upper / 2 ^ 63
  let e2 : Int := (upperbit : Int) - (lz : Int) + Int.ediv (217706 * q.toInt) 65536 + 63
  let shift : Nat := upperbit + 9
  let m0 : Nat := upper / 2 ^ shift
  if e2 < -1022 then
    if e2 < -1085 then (0#64, 0#32)
    else
      let sh : Nat := (-1022 - e2).toNat
      let m1 : Nat := m0 / 2 ^ sh
      let m2 : Nat := m1 + m1 % 2
      (BitVec.ofNat 64 (m2 / 2), if m2 ≥ 2 ^ 53 then 1#32 else 0#32)
  else
    let m1 : Nat :=
      if m0 * 2 ^ shift == upper ∧ m0 % 4 == 1 ∧ lower < 2 ∧ -4 ≤ q.toInt ∧ q.toInt ≤ 23 then
        m0 - 1
      else m0
    let m2 : Nat := m1 + m1 % 2
    let carry : Bool := decide (m2 ≥ 2 ^ 54)
    let bexpNat : Nat := (e2 + if carry then 1024 else 1023).toNat
    if bexpNat > 2046 then (0#64, 0x7ff#32)
    else
      (if carry then 0#64 else BitVec.ofNat 64 (m2 / 2 - 2 ^ 52), BitVec.ofNat 32 bexpNat)

private theorem pureComputeFloat_in_range (q : BitVec 64) (w : BitVec 64)
    (hq_ge : -342 ≤ q.toInt) (hq_le : q.toInt ≤ 308) (hw0 : w ≠ 0#64) :
    let lz : Nat := 63 - Nat.log2 w.toNat
    let wNorm : Nat := w.toNat * 2 ^ lz
    let entry := powerOfFive128 (q.toInt + 342).toNat
    let u0 : Nat := (entry.1.toNat * wNorm) / 2 ^ 64
    let l0 : Nat := (entry.1.toNat * wNorm) % 2 ^ 64
    let (u, l) :=
      if u0 % 512 == 511 then
        let m := (entry.2.toNat * wNorm) / 2 ^ 64
        (u0 + (l0 + m) / 2 ^ 64, (l0 + m) % 2 ^ 64)
      else (u0, l0)
    pureComputeFloat q.toInt w.toNat =
      if (q.toInt < -27 ∨ q.toInt > 55) ∧ l == 2 ^ 64 - 1 then
        (0#64, 0xffffffff#32)
      else
        cfExpected q lz u l := by
  have hq_lt : ¬(q.toInt < -342) := by omega
  have hq_gt : ¬(q.toInt > 308) := by omega
  have hw_ne0 : (w.toNat == 0) = false := by
    apply beq_false_of_ne; intro h0; exact hw0 (BitVec.eq_of_toNat_eq (by simpa using h0))
  unfold pureComputeFloat cfExpected
  simp only [hq_lt, hw_ne0, Bool.false_eq_true, or_self, hq_gt, ↓reduceIte]

private def cfBlk13_p1 : List (CorePureOp × List VarId) :=
  [(.bin .shl .w64, [1, 0]), (.const .w64 3#64, []), (.bin .and .w64, [3, 0]),
   (.cmp .eq .w64, [2, 6]), (.const .w64 1#64, []), (.cmp .eq .w64, [2, 0]),
   (.constBool false, []), (.select .bool, [3, 1, 0])]

private def cfBlk13_p2 : List (CorePureOp × List VarId) :=
  [(.const .w64 2#64, []), (.cmp .uge .w64, [13, 0]),
   (.constBool true, []), (.select .bool, [3, 1, 0])]

private def cfBlk13_p3 : List (CorePureOp × List VarId) :=
  [(.const .w64 4#64, []), (.bin .add .w64, [18, 0]), (.boolNot, [2]),
   (.const .w64 0x1c#64, []), (.cmp .uge .w64, [2, 0]),
   (.constBool true, []), (.select .bool, [3, 1, 0])]

private def cfBlk13_p4 : List (CorePureOp × List VarId) :=
  [(.const .w64 0x00fffffffffffffc#64, []), (.bin .and .w64, [21, 0]),
   (.boolNot, [2]), (.select (.int .w64), [0, 1, 23])]

private def cfBlk13_p5 : List (CorePureOp × List VarId) :=
  [(.const .w32 0x3ff#32, []), (.const .w64 1#64, []), (.bin .and .w64, [2, 0]),
   (.bin .add .w64, [0, 3]), (.const .w64 0x36#64, []), (.bin .lshr .w64, [1, 0]),
   (.const .w64 0#64, []), (.cmp .eq .w64, [1, 0]), (.const .w32 0x400#32, []),
   (.select (.int .w32), [1, 8, 0])]

private def cfBlk13_p6 : List (CorePureOp × List VarId) :=
  [(.trunc .w64 .w32, [35]), (.bin .add .w32, [1, 0]),
   (.zext .w32 .w64, [0]), (.const .w32 0x7fe#32, []), (.cmp .ugt .w32, [2, 0])]

private theorem cfBlk13_split :
    splitPureOps (computeFloat_l2.blocks[13]'(by decide)).ops =
      (cfBlk13_p1 ++ cfBlk13_p2 ++ cfBlk13_p3 ++ cfBlk13_p4 ++ cfBlk13_p5 ++ cfBlk13_p6, []) := rfl

private theorem cf_blk13_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) (q lower upper e2_64 m0 shift : BitVec 64) :
    let initEnv : List Val := [.int .w64 shift, .int .w64 m0, .int .w64 e2_64,
      .int .w64 upper, .int .w64 lower, .int .w64 q]
    let c1 : Bool := (m0 <<< (shift.toNat % 64)) == upper
    let c2 : Bool := if c1 then ((m0 &&& 3#64) == 1#64) else false
    let c3 : Bool := if c2 then BitVec.ule 2#64 lower else true
    let c4 : Bool := if !c3 then BitVec.ule 0x1c#64 (q + 4#64) else true
    let m1 : BitVec 64 := if !c4 then (m0 &&& 0x00fffffffffffffc#64) else m0
    let m2 : BitVec 64 := (m1 &&& 1#64) + m1
    let hi : BitVec 64 := m2 >>> ((0x36#64 : BitVec 64).toNat % 64)
    let bexp32 : BitVec 32 := (if hi == 0#64 then 0x3ff#32 else 0x400#32) + BitVec.truncate 32 e2_64
    let env' := evalPureOps symAddr ab tlsBase
      (cfBlk13_p1 ++ cfBlk13_p2 ++ cfBlk13_p3 ++ cfBlk13_p4 ++ cfBlk13_p5 ++ cfBlk13_p6) initEnv
    envGet env' 0 = .bool (BitVec.ult 0x7fe#32 bexp32) ∧
    envGetList env' [2, 9, 11] = [.int .w64 (BitVec.zeroExtend 64 bexp32), .int .w64 hi, .int .w64 m2] := by
  intro initEnv c1 c2 c3 c4 m1 m2 hi bexp32 env'
  have h1 : evalPureOps symAddr ab tlsBase cfBlk13_p1 initEnv =
      [.bool c2, .bool false, .bool ((m0 &&& 3#64) == 1#64), .int .w64 1#64,
       .bool c1, .int .w64 (m0 &&& 3#64), .int .w64 3#64, .int .w64 (m0 <<< (shift.toNat % 64))] ++ initEnv := by
    have hs : ∀ (b x : Bool),
        (if (if b = true then Val.bool x else Val.bool false).ty = Ty.bool then
          if b = true then Val.bool x else Val.bool false else Val.default Ty.bool) =
        Val.bool (if b = true then x else false) := by
      intro b x; cases b <;> simp [Val.ty]
    dsimp only [cfBlk13_p1, initEnv, c2, c1, evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ, argAt_cons_zero, argAt_cons_succ,
      Val.asBool, W.bits, List.cons_append, List.nil_append]
    simp only [val_asInt_int, hs]
  have h2 : ∀ (b2 : Bool) (v0 v1 v2 v3 v4 v5 v6 : Val) (t : List Val),
      evalPureOps symAddr ab tlsBase cfBlk13_p2
        (.bool b2 :: v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 ::
          .int .w64 shift :: .int .w64 m0 :: .int .w64 e2_64 :: .int .w64 upper ::
          .int .w64 lower :: .int .w64 q :: t) =
      (.bool (if b2 then BitVec.ule 2#64 lower else true) :: .bool true ::
       .bool (BitVec.ule 2#64 lower) :: .int .w64 2#64 ::
       .bool b2 :: v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 ::
       .int .w64 shift :: .int .w64 m0 :: .int .w64 e2_64 :: .int .w64 upper ::
       .int .w64 lower :: .int .w64 q :: t) := by
    intro b2 v0 v1 v2 v3 v4 v5 v6 t
    cases b2 <;> simp only [cfBlk13_p2, evalPureOps, evalCorePureOp, evalCmpPred,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ,
      Val.asBool, Val.ty, val_asInt_int, W.bits, ↓reduceIte, Bool.false_eq_true]
  have h3 : ∀ (b3 : Bool) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : Val) (t : List Val),
      evalPureOps symAddr ab tlsBase cfBlk13_p3
        (.bool b3 :: w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 :: w9 :: w10 ::
          .int .w64 shift :: .int .w64 m0 :: .int .w64 e2_64 :: .int .w64 upper ::
          .int .w64 lower :: .int .w64 q :: t) =
      (.bool (if !b3 then BitVec.ule 0x1c#64 (q + 4#64) else true) :: .bool true ::
       .bool (BitVec.ule 0x1c#64 (q + 4#64)) :: .int .w64 0x1c#64 ::
       .bool (!b3) :: .int .w64 (q + 4#64) :: .int .w64 4#64 ::
       .bool b3 :: w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 :: w9 :: w10 ::
       .int .w64 shift :: .int .w64 m0 :: .int .w64 e2_64 :: .int .w64 upper ::
       .int .w64 lower :: .int .w64 q :: t) := by
    intro b3 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 t
    cases b3 <;> simp only [cfBlk13_p3, evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ,
      Val.asBool, Val.ty, val_asInt_int, W.bits, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
  have h4 : ∀ (b4 : Bool) (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 : Val)
      (t : List Val),
      evalPureOps symAddr ab tlsBase cfBlk13_p4
        (.bool b4 :: z0 :: z1 :: z2 :: z3 :: z4 :: z5 :: z6 :: z7 :: z8 :: z9 :: z10 ::
          z11 :: z12 :: z13 :: z14 :: z15 :: z16 :: z17 ::
          .int .w64 shift :: .int .w64 m0 :: t) =
      (.int .w64 (if !b4 then m0 &&& 0x00fffffffffffffc#64 else m0) :: .bool (!b4) ::
       .int .w64 (m0 &&& 0x00fffffffffffffc#64) :: .int .w64 0x00fffffffffffffc#64 ::
       .bool b4 :: z0 :: z1 :: z2 :: z3 :: z4 :: z5 :: z6 :: z7 :: z8 :: z9 :: z10 ::
       z11 :: z12 :: z13 :: z14 :: z15 :: z16 :: z17 ::
       .int .w64 shift :: .int .w64 m0 :: t) := by
    intro b4 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 t
    cases b4 <;> simp only [cfBlk13_p4, evalPureOps, evalCorePureOp, evalBinOp,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ,
      Val.asBool, Val.ty, val_asInt_int, W.bits, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
  have h5 : ∀ (mv : BitVec 64) (t : List Val),
      let mv2 := (mv &&& 1#64) + mv
      let mhi := mv2 >>> ((0x36#64 : BitVec 64).toNat % 64)
      evalPureOps symAddr ab tlsBase cfBlk13_p5 (.int .w64 mv :: t) =
      (.int .w32 (if mhi == 0#64 then 0x3ff#32 else 0x400#32) :: .int .w32 0x400#32 ::
       .bool (mhi == 0#64) :: .int .w64 0#64 :: .int .w64 mhi :: .int .w64 0x36#64 ::
       .int .w64 mv2 :: .int .w64 (mv &&& 1#64) :: .int .w64 1#64 :: .int .w32 0x3ff#32 ::
       .int .w64 mv :: t) := by
    intro mv t mv2 mhi
    have hs : ∀ b : Bool,
        (if (if b = true then Val.int .w32 0x3ff#32 else Val.int .w32 0x400#32).ty = Ty.int .w32 then
          if b = true then Val.int .w32 0x3ff#32 else Val.int .w32 0x400#32 else Val.default (Ty.int .w32)) =
        Val.int .w32 (if b = true then 0x3ff#32 else 0x400#32) := by
      intro b; cases b <;> simp [Val.ty]
    dsimp only [cfBlk13_p5, mv2, mhi, evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ, argAt_cons_zero, argAt_cons_succ,
      Val.asBool, W.bits]
    simp only [val_asInt_int, hs]
  have h6 : ∀ (b32 : BitVec 32) (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16
      u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 : Val) (t : List Val),
      evalPureOps symAddr ab tlsBase cfBlk13_p6
        (.int .w32 b32 :: u0 :: u1 :: u2 :: u3 :: u4 :: u5 :: u6 :: u7 :: u8 :: u9 :: u10 ::
          u11 :: u12 :: u13 :: u14 :: u15 :: u16 :: u17 :: u18 :: u19 :: u20 :: u21 :: u22 ::
          u23 :: u24 :: u25 :: u26 :: u27 :: u28 :: u29 :: u30 :: u31 :: u32 :: u33 ::
          .int .w64 e2_64 :: t) =
      (.bool (BitVec.ult 0x7fe#32 (b32 + BitVec.truncate 32 e2_64)) :: .int .w32 0x7fe#32 ::
       .int .w64 (BitVec.zeroExtend 64 (b32 + BitVec.truncate 32 e2_64)) ::
       .int .w32 (b32 + BitVec.truncate 32 e2_64) :: .int .w32 (BitVec.truncate 32 e2_64) ::
       .int .w32 b32 :: u0 :: u1 :: u2 :: u3 :: u4 :: u5 :: u6 :: u7 :: u8 :: u9 :: u10 ::
       u11 :: u12 :: u13 :: u14 :: u15 :: u16 :: u17 :: u18 :: u19 :: u20 :: u21 :: u22 ::
       u23 :: u24 :: u25 :: u26 :: u27 :: u28 :: u29 :: u30 :: u31 :: u32 :: u33 ::
       .int .w64 e2_64 :: t) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp only [cfBlk13_p6, evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ,
      val_asInt_int, W.bits]
  dsimp only [env']
  rw [evalPureOps_append, evalPureOps_append, evalPureOps_append,
      evalPureOps_append, evalPureOps_append, h1]
  dsimp only [initEnv, List.cons_append, List.nil_append]
  rw [h2, h3, h4, h5, h6]
  exact ⟨rfl, rfl⟩

private def cfBlk9_p1 : List (CorePureOp × List VarId) :=
  [(.const .w32 0x0000526a#32, []), (.const .w64 0x000000000000003f#64, []),
   (.bin .lshr .w64, [3, 0]), (.const .w32 0x00000003#32, []),
   (.insertBits .w32 16 16, [3, 0]), (.trunc .w64 .w32, [8]),
   (.bin .mul .w32, [0, 1]), (.trunc .w64 .w32, [4]),
   (.trunc .w64 .w32, [8]), (.bin .sub .w32, [1, 0])]

private def cfBlk9_p2 : List (CorePureOp × List VarId) :=
  [(.const .w64 0x0000000000000009#64, []), (.bin .add .w64, [8, 0]),
   (.const .w32 0x00000010#32, []), (.bin .ashr .w32, [6, 0]),
   (.bin .add .w32, [4, 0]), (.bin .lshr .w64, [16, 3]),
   (.const .w32 0x0000003f#32, []), (.bin .add .w32, [2, 0]),
   (.zext .w32 .w64, [0])]

private def cfBlk9_p3 : List (CorePureOp × List VarId) :=
  [(.const .w32 0x000003fe#32, []), (.bin .add .w32, [2, 0]),
   (.const .w32 0x00000000#32, []), (.cmp .slt .w32, [1, 0]),
   (.ovf .addS .w32, [5, 3]), (.boolXor, [1, 0])]

private theorem cfBlk9_split :
    splitPureOps (computeFloat_l2.blocks[9]'(by decide)).ops =
      (cfBlk9_p1 ++ cfBlk9_p2 ++ cfBlk9_p3, []) := rfl

private theorem cf_blk9_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) (q lower upper lz : BitVec 64) :
    let initEnv : List Val := [.int .w64 lz, .int .w64 upper, .int .w64 lower, .int .w64 q]
    let ub : BitVec 64 := upper >>> ((0x3f#64 : BitVec 64).toNat % 64)
    let sh : BitVec 64 := ub + 9#64
    let m0 : BitVec 64 := upper >>> (sh.toNat % 64)
    let e2_32 : BitVec 32 :=
      (BitVec.truncate 32 ub - BitVec.truncate 32 lz) +
      (BitVec.truncate 32 q * 0x0003526a#32).sshiftRight ((0x10#32 : BitVec 32).toNat % 32) +
      0x3f#32
    let cond : Bool :=
      BitVec.slt (e2_32 + 0x000003fe#32) 0#32 !=
        decide (e2_32.toInt + (0x000003fe#32 : BitVec 32).toInt < -2147483648 ∨
          2147483648 ≤ e2_32.toInt + (0x000003fe#32 : BitVec 32).toInt)
    let env' := evalPureOps symAddr ab tlsBase (cfBlk9_p1 ++ cfBlk9_p2 ++ cfBlk9_p3) initEnv
    envGet env' 0 = .bool cond ∧
    envGetList env' [6, 9] = [.int .w64 (BitVec.zeroExtend 64 e2_32), .int .w64 m0] ∧
    envGetList env' [28, 27, 26, 6, 9, 13] =
      [.int .w64 q, .int .w64 lower, .int .w64 upper,
       .int .w64 (BitVec.zeroExtend 64 e2_32), .int .w64 m0, .int .w64 sh] := by
  intro initEnv ub sh m0 e2_32 cond env'
  have h1 : evalPureOps symAddr ab tlsBase cfBlk9_p1 initEnv =
      [.int .w32 (BitVec.truncate 32 ub - BitVec.truncate 32 lz),
       .int .w32 (BitVec.truncate 32 lz), .int .w32 (BitVec.truncate 32 ub),
       .int .w32 (BitVec.truncate 32 q * 0x0003526a#32), .int .w32 (BitVec.truncate 32 q),
       .int .w32 0x0003526a#32, .int .w32 3#32, .int .w64 ub,
       .int .w64 0x3f#64, .int .w32 0x526a#32] ++ initEnv := by
    dsimp only [cfBlk9_p1, initEnv, ub, evalPureOps, evalCorePureOp, evalBinOp,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ, W.bits,
      List.cons_append, List.nil_append]
    simp only [val_asInt_int, cf_insertBits_3526a]
  have h2 : ∀ (subV mulV : BitVec 32) (ubV : BitVec 64)
      (v1 v2 v4 v5 v6 v8 v9 : Val) (t : List Val),
      evalPureOps symAddr ab tlsBase cfBlk9_p2
        (.int .w32 subV :: v1 :: v2 :: .int .w32 mulV :: v4 :: v5 :: v6 ::
          .int .w64 ubV :: v8 :: v9 :: .int .w64 lz :: .int .w64 upper :: t) =
      (let shV := ubV + 9#64
       let ashrV := mulV.sshiftRight ((0x10#32 : BitVec 32).toNat % 32)
       let m0V := upper >>> (shV.toNat % 64)
       let e2V := (subV + ashrV) + 0x3f#32
       .int .w64 (BitVec.zeroExtend 64 e2V) :: .int .w32 e2V :: .int .w32 0x3f#32 ::
       .int .w64 m0V :: .int .w32 (subV + ashrV) :: .int .w32 ashrV :: .int .w32 0x10#32 ::
       .int .w64 shV :: .int .w64 9#64 ::
       .int .w32 subV :: v1 :: v2 :: .int .w32 mulV :: v4 :: v5 :: v6 ::
       .int .w64 ubV :: v8 :: v9 :: .int .w64 lz :: .int .w64 upper :: t) := by
    intro _ _ _ _ _ _ _ _ _ _ _
    simp only [cfBlk9_p2, evalPureOps, evalCorePureOp, evalBinOp,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ, val_asInt_int, W.bits]
  have h3 : ∀ (e2V : BitVec 32) (w0 : Val) (t : List Val),
      evalPureOps symAddr ab tlsBase cfBlk9_p3 (w0 :: .int .w32 e2V :: t) =
      (.bool (BitVec.slt (e2V + 0x000003fe#32) 0#32 !=
          decide (e2V.toInt + (0x000003fe#32 : BitVec 32).toInt < -2147483648 ∨
            2147483648 ≤ e2V.toInt + (0x000003fe#32 : BitVec 32).toInt)) ::
       .bool (decide (e2V.toInt + (0x000003fe#32 : BitVec 32).toInt < -2147483648 ∨
            2147483648 ≤ e2V.toInt + (0x000003fe#32 : BitVec 32).toInt)) ::
       .bool (BitVec.slt (e2V + 0x000003fe#32) 0#32) ::
       .int .w32 0#32 :: .int .w32 (e2V + 0x000003fe#32) :: .int .w32 0x000003fe#32 ::
       w0 :: .int .w32 e2V :: t) := by
    intro _ _ _
    simp only [cfBlk9_p3, evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, evalOvfPred,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ, val_asInt_int, Val.asBool, W.bits]
    rfl
  dsimp only [env']
  rw [evalPureOps_append, evalPureOps_append, h1]
  dsimp only [initEnv, List.cons_append, List.nil_append]
  rw [h2, h3]
  exact ⟨rfl, rfl, rfl⟩

private def cfBlk15_p1 : List (CorePureOp × List VarId) :=
  [(.const .w32 0xfffffc02#32, []), (.trunc .w64 .w32, [2]),
   (.bin .sub .w32, [1, 0]), (.zext .w32 .w64, [0]),
   (.bin .lshr .w64, [4, 0]), (.const .w64 1#64, []),
   (.bin .and .w64, [1, 0]), (.bin .add .w64, [0, 2])]

private def cfBlk15_p2 : List (CorePureOp × List VarId) :=
  [(.const .w64 1#64, []), (.bin .lshr .w64, [1, 0]),
   (.const .w64 0x01e0000000000000#64, []), (.bin .and .w64, [3, 0]),
   (.const .w64 0#64, []), (.cmp .eq .w64, [1, 0]),
   (.const .w32 0#32, []), (.const .w32 1#32, []),
   (.select (.int .w32), [2, 1, 0]), (.zext .w32 .w64, [0])]

private theorem cfBlk15_split :
    splitPureOps (computeFloat_l2.blocks[15]'(by decide)).ops =
      (cfBlk15_p1 ++ cfBlk15_p2, []) := rfl

private theorem cf_blk15_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) (e2_64 m0 : BitVec 64) :
    let initEnv : List Val := [.int .w64 m0, .int .w64 e2_64]
    let sh64 : BitVec 64 := BitVec.zeroExtend 64 (0xfffffc02#32 - BitVec.truncate 32 e2_64)
    let m1 : BitVec 64 := m0 >>> (sh64.toNat % 64)
    let m2 : BitVec 64 := (m1 &&& 1#64) + m1
    let env' := evalPureOps symAddr ab tlsBase (cfBlk15_p1 ++ cfBlk15_p2) initEnv
    envGetList env' [8, 0] =
      [.int .w64 (m2 >>> ((1#64 : BitVec 64).toNat % 64)),
       .int .w64 (BitVec.zeroExtend 64
         (if ((m2 &&& 0x01e0000000000000#64) == 0#64) = true then 0#32 else 1#32))] := by
  intro initEnv sh64 m1 m2 env'
  have h1 : evalPureOps symAddr ab tlsBase cfBlk15_p1 initEnv =
      [.int .w64 m2, .int .w64 (m1 &&& 1#64), .int .w64 1#64, .int .w64 m1,
       .int .w64 sh64, .int .w32 (0xfffffc02#32 - BitVec.truncate 32 e2_64),
       .int .w32 (BitVec.truncate 32 e2_64), .int .w32 0xfffffc02#32] ++ initEnv := by
    simp only [cfBlk15_p1, initEnv, sh64, m1, m2, evalPureOps, evalCorePureOp, evalBinOp,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ, val_asInt_int, W.bits,
      List.cons_append, List.nil_append]
  have h2 : ∀ (mv : BitVec 64) (t : List Val),
      evalPureOps symAddr ab tlsBase cfBlk15_p2 (.int .w64 mv :: t) =
      (.int .w64 (BitVec.zeroExtend 64 (if ((mv &&& 0x01e0000000000000#64) == 0#64) = true then 0#32 else 1#32)) ::
       .int .w32 (if ((mv &&& 0x01e0000000000000#64) == 0#64) = true then 0#32 else 1#32) ::
       .int .w32 1#32 :: .int .w32 0#32 :: .bool ((mv &&& 0x01e0000000000000#64) == 0#64) ::
       .int .w64 0#64 :: .int .w64 (mv &&& 0x01e0000000000000#64) :: .int .w64 0x01e0000000000000#64 ::
       .int .w64 (mv >>> ((1#64 : BitVec 64).toNat % 64)) :: .int .w64 1#64 ::
       .int .w64 mv :: t) := by
    intro mv t
    have hs : ∀ b : Bool,
        (if (if b = true then Val.int .w32 0#32 else Val.int .w32 1#32).ty = Ty.int .w32 then
          if b = true then Val.int .w32 0#32 else Val.int .w32 1#32 else Val.default (Ty.int .w32)) =
        Val.int .w32 (if b = true then 0#32 else 1#32) := by
      intro b; cases b <;> simp [Val.ty]
    dsimp only [cfBlk15_p2, evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred,
      envGetList, List.map, envGet_cons_zero, envGet_cons_succ, Val.asBool, W.bits]
    simp only [val_asInt_int, hs]
  dsimp only [env']
  rw [evalPureOps_append, h1]
  dsimp only [initEnv, List.cons_append, List.nil_append]
  rw [h2]
  rfl

/-! ## Block 9–15 WP (`computeFloat_blk9_wp`) -/

private theorem computeFloat_blk9_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (q : BitVec 64) (lz upper lower : Nat)
    (hq_ge : -342 ≤ q.toInt) (hq_le : q.toInt ≤ 308)
    (hlz_le : lz ≤ 63)
    (hup_lo : 2 ^ 62 ≤ upper) (hup_hi : upper < 2 ^ 64)
    (hlo_hi : lower < 2 ^ 64)
    (hPost :
      emp ⊢ post [.int .w64 (cfExpected q lz upper lower).1,
        .int .w64 (BitVec.zeroExtend 64 (cfExpected q lz upper lower).2)]) :
    emp ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg computeFloat_l2 ab post tailPost onExit 9
      [.int .w64 q, .int .w64 (BitVec.ofNat 64 lower),
       .int .w64 (BitVec.ofNat 64 upper), .int .w64 (BitVec.ofNat 64 lz)] := by
  let upperbit : Nat := upper / 2 ^ 63
  let e2 : Int := (upperbit : Int) - (lz : Int) + Int.ediv (217706 * q.toInt) 65536 + 63
  let shift : Nat := upperbit + 9
  let m0 : Nat := upper / 2 ^ shift
  have hupbit_le : upperbit ≤ 1 := by
    dsimp only [upperbit]
    have : upper < 2 * 2 ^ 63 := by simpa [show 2 * 2 ^ 63 = 2 ^ 64 by decide] using hup_hi
    omega
  have hm0_bounds : 2 ^ 53 ≤ m0 ∧ m0 < 2 ^ 54 := by
    dsimp only [m0, shift, upperbit]
    by_cases h63 : upper < 2 ^ 63
    · have hub0 : upper / 2 ^ 63 = 0 := Nat.div_eq_of_lt h63
      rw [hub0]
      change 2 ^ 53 ≤ upper / 512 ∧ upper / 512 < 2 ^ 54
      rw [show (2 ^ 62 : Nat) = 512 * 2 ^ 53 by decide] at hup_lo
      rw [show (2 ^ 63 : Nat) = 512 * 2 ^ 54 by decide] at h63
      omega
    · have hub1 : upper / 2 ^ 63 = 1 := by
        have : upper < 2 * 2 ^ 63 := by simpa [show 2 * 2 ^ 63 = 2 ^ 64 by decide] using hup_hi
        omega
      rw [hub1]
      change 2 ^ 53 ≤ upper / 1024 ∧ upper / 1024 < 2 ^ 54
      have hge63 : 1024 * 2 ^ 53 ≤ upper := by
        simpa [show 1024 * 2 ^ 53 = 2 ^ 63 by decide] using Nat.le_of_not_lt h63
      have hlt64 : upper < 1024 * 2 ^ 54 := by
        simpa [show 1024 * 2 ^ 54 = 2 ^ 64 by decide] using hup_hi
      omega
  have hediv_bnd : -1137 ≤ Int.ediv (217706 * q.toInt) 65536 ∧
      Int.ediv (217706 * q.toInt) 65536 ≤ 1024 := by
    change -1137 ≤ (217706 * q.toInt) / 65536 ∧ (217706 * q.toInt) / 65536 ≤ 1024
    omega
  have he2_bnd : -1200 ≤ e2 ∧ e2 ≤ 1100 := by dsimp only [e2]; omega
  have hub_bv : BitVec.ofNat 64 upper >>> ((0x3f#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 upperbit := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hup_hi,
        show (0x3f#64 : BitVec 64).toNat % 64 = 63 from rfl,
        Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : upperbit < 2 ^ 64)]
  have hsh_bv : BitVec.ofNat 64 upperbit + 9#64 = BitVec.ofNat 64 shift := by
    rw [show (9#64 : BitVec 64) = BitVec.ofNat 64 9 from rfl, ← BitVec.ofNat_add]
  have hm0_bv : BitVec.ofNat 64 upper >>> ((BitVec.ofNat 64 shift).toNat % 64) = BitVec.ofNat 64 m0 := by
    have hsh_mod : (BitVec.ofNat 64 shift).toNat % 64 = shift := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [shift]; omega),
          Nat.mod_eq_of_lt (by dsimp [shift]; omega)]
    rw [hsh_mod]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hup_hi,
        Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : m0 < 2 ^ 64)]
  have he2_bv :
      BitVec.truncate 32 (BitVec.ofNat 64 upperbit) - BitVec.truncate 32 (BitVec.ofNat 64 lz) +
        (BitVec.truncate 32 q * 0x0003526a#32).sshiftRight ((0x10#32 : BitVec 32).toNat % 32) +
        0x3f#32 = BitVec.ofInt 32 e2 := by
    apply BitVec.eq_of_toInt_eq
    have he2_toI : (BitVec.ofInt 32 e2).toInt = e2 := by
      rw [BitVec.toInt_ofInt, show (2 ^ 32 : Nat) = 4294967296 from rfl]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hub32 : (BitVec.truncate 32 (BitVec.ofNat 64 upperbit)).toInt = (upperbit : Int) := by
      rw [BitVec.truncate_eq_setWidth, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : upperbit < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : upperbit < 2 ^ 32)]
      simp [show 2 * upperbit < 2 ^ 32 by omega]
    have hlz32 : (BitVec.truncate 32 (BitVec.ofNat 64 lz)).toInt = (lz : Int) := by
      rw [BitVec.truncate_eq_setWidth, BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lz < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : lz < 2 ^ 32)]
      simp [show 2 * lz < 2 ^ 32 by omega]
    have hsub : (BitVec.truncate 32 (BitVec.ofNat 64 upperbit) -
        BitVec.truncate 32 (BitVec.ofNat 64 lz)).toInt = (upperbit : Int) - (lz : Int) := by
      rw [BitVec.toInt_sub, hub32, hlz32, show (2 ^ 32 : Nat) = 4294967296 from rfl]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hasr := cf_asr16_mul_217706 hq_ge hq_le
    rw [show (0x10#32 : BitVec 32).toNat % 32 = 16 from rfl, BitVec.toInt_add, BitVec.toInt_add,
        hsub, hasr, show (0x3f#32 : BitVec 32).toInt = 63 from rfl, he2_toI]
    have hbm1 : ((upperbit : Int) - (lz : Int) + Int.ediv (217706 * q.toInt) 65536).bmod (2 ^ 32) =
        (upperbit : Int) - (lz : Int) + Int.ediv (217706 * q.toInt) 65536 := by
      rw [show (2 ^ 32 : Nat) = 4294967296 from rfl]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [hbm1, show (2 ^ 32 : Nat) = 4294967296 from rfl]
    exact Int.bmod_eq_of_le (by dsimp [e2] at he2_bnd; omega) (by dsimp [e2] at he2_bnd; omega)
  have he2_toI : (BitVec.ofInt 32 e2).toInt = e2 := by
    rw [BitVec.toInt_ofInt, show (2 ^ 32 : Nat) = 4294967296 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  -- Enter Block 9 (using chunked `cf_blk9_eval` for O(N) evaluation)
  refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post tailPost onExit 9 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct cfBlk9_split ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased
  have ⟨hEv9_0, hEv9_t, hEv9_f⟩ := cf_blk9_eval envCtx.symAddr ab cfg.tlsBase
    q (BitVec.ofNat 64 lower) (BitVec.ofNat 64 upper) (BitVec.ofNat 64 lz)
  simp only [List.reverse, List.reverseAux, hEv9_0, hEv9_t, hEv9_f]
  dsimp only [Val.asBool]
  rw [hub_bv, hsh_bv, hm0_bv, he2_bv]
  have hcond9 :
      (BitVec.slt (BitVec.ofInt 32 e2 + 0x000003fe#32) 0#32 !=
        decide ((BitVec.ofInt 32 e2).toInt + (0x000003fe#32 : BitVec 32).toInt < -2147483648 ∨
          2147483648 ≤ (BitVec.ofInt 32 e2).toInt + (0x000003fe#32 : BitVec 32).toInt)) =
      decide (e2 < -1022) := by
    have h1 := cf_bv32_addS_xor_slt (BitVec.ofInt 32 e2) 0x000003fe#32
      (by rw [he2_toI]; change -2147483648 ≤ e2 + 1022; omega)
      (by rw [he2_toI]; change e2 + 1022 < 2147483648; omega)
    rw [h1, he2_toI]
    change decide (e2 + 1022 < 0) = decide (e2 < -1022)
    by_cases h : e2 < -1022 <;> simp [h, show (e2 + 1022 < 0) ↔ (e2 < -1022) by omega]
  change emp ⊢ if (BitVec.slt (BitVec.ofInt 32 e2 + 0x000003fe#32) 0#32 !=
      decide ((BitVec.ofInt 32 e2).toInt + (0x000003fe#32 : BitVec 32).toInt < -2147483648 ∨
        2147483648 ≤ (BitVec.ofInt 32 e2).toInt + (0x000003fe#32 : BitVec 32).toInt)) = true
    then _ else _
  rw [hcond9]
  by_cases he2_lt : e2 < -1022
  · simp only [he2_lt, decide_true, ↓reduceIte]
    -- Block 10
    refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post tailPost onExit 10 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    have htr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofInt 32 e2)) = BitVec.ofInt 32 e2 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_setWidth_of_le (by decide), Nat.mod_eq_of_lt (BitVec.ofInt 32 e2).isLt]
    rw [htr32]
    have he2_toNat : (BitVec.ofInt 32 e2).toNat = (4294967296 + e2).toNat := by
      have hi := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 32 e2)
      rw [he2_toI, show (2 ^ 32 : Nat) = 4294967296 from rfl] at hi
      split at hi <;> omega
    have hcond10 :
        decide (2 ^ 32 ≤ (BitVec.ofInt 32 e2).toNat + (0x0000043d#32 : BitVec 32).toNat) =
        decide (-1085 ≤ e2) := by
      rw [he2_toNat]
      change decide (4294967296 ≤ (4294967296 + e2).toNat + 1085) = decide (-1085 ≤ e2)
      by_cases h : -1085 ≤ e2 <;> simp [h] <;> omega
    change emp ⊢ if decide (2 ^ 32 ≤ (BitVec.ofInt 32 e2).toNat + (0x0000043d#32 : BitVec 32).toNat) = true
      then _ else _
    rw [hcond10]
    by_cases he2_sub : e2 < -1085
    · have hnot : ¬(-1085 ≤ e2) := by omega
      simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 11 -> Block 12 -> ret [0, 0]
      refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post tailPost onExit 11 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
      refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post tailPost onExit 12 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
      rw [BitVec.zero_or]
      have hExp : cfExpected q lz upper lower = (0#64, 0#32) := by
        unfold cfExpected
        change (if e2 < -1022 then if e2 < -1085 then (0#64, 0#32) else _ else _) = (0#64, 0#32)
        simp [he2_lt, he2_sub]
      rw [hExp] at hPost
      exact hPost
    · have hge1085 : -1085 ≤ e2 := by omega
      simp only [hge1085, decide_true, ↓reduceIte]
      -- Block 15: subnormal!
      refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post tailPost onExit 15 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct cfBlk15_split ?_
      apply wpOps_nil_erased; apply wpTerm_ret_erased
      have hEv15 := cf_blk15_eval envCtx.symAddr ab cfg.tlsBase
        (BitVec.zeroExtend 64 (BitVec.ofInt 32 e2)) (BitVec.ofNat 64 m0)
      simp only [List.reverse, List.reverseAux, hEv15]
      rw [htr32]
      let sh : Nat := (-1022 - e2).toNat
      have hsh_lt : sh < 64 := by dsimp [sh]; omega
      have hsh_eq : 0xfffffc02#32 - BitVec.ofInt 32 e2 = BitVec.ofNat 32 sh := by
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_sub, show (0xfffffc02#32 : BitVec 32).toInt = -1022 from rfl, he2_toI,
            show (2 ^ 32 : Nat) = 4294967296 from rfl,
            Int.bmod_eq_of_le (by omega) (by omega),
            BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : sh < 4294967296)]
        simp [show 2 * sh < 4294967296 by omega]; dsimp [sh]; omega
      have hsh64_mod : (BitVec.zeroExtend 64 (0xfffffc02#32 - BitVec.ofInt 32 e2)).toNat % 64 = sh := by
        rw [hsh_eq, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32), Nat.mod_eq_of_lt hsh_lt]
      let m1 : Nat := m0 / 2 ^ sh
      let m2 : Nat := m1 + m1 % 2
      have hm1_lt : m1 < 2 ^ 53 := by
        dsimp only [m1]
        have hpow_ge2 : 2 ≤ 2 ^ sh := by
          have : 1 ≤ sh := by dsimp [sh]; omega
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ sh := Nat.pow_le_pow_right (by decide) this
        have hlt : m0 < 2 ^ 53 * 2 := by simpa [show 2 ^ 53 * 2 = 2 ^ 54 by decide] using hm0_bounds.2
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh)).mpr
          (Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left (2 ^ 53) hpow_ge2))
      have hm2_le : m2 ≤ 2 ^ 53 := by dsimp only [m2]; omega
      have hm1_bv : BitVec.ofNat 64 m0 >>>
          ((BitVec.zeroExtend 64 (0xfffffc02#32 - BitVec.ofInt 32 e2)).toNat % 64) =
          BitVec.ofNat 64 m1 := by
        rw [hsh64_mod]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m0 < 2 ^ 64),
            Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m1 < 2 ^ 64)]
      rw [hm1_bv, cf_add_and1_eq m1 (by omega)]
      have hm2_shr1 : BitVec.ofNat 64 m2 >>> ((1#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (m2 / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m2 < 2 ^ 64),
            show (1#64 : BitVec 64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m2 / 2 < 2 ^ 64)]
      rw [hm2_shr1, cf_tst_subnormal_carry hm2_le]
      have hite_exp :
          BitVec.zeroExtend 64 (if decide (¬m2 ≥ 2 ^ 53) then 0#32 else 1#32) =
          BitVec.zeroExtend 64 (if m2 ≥ 2 ^ 53 then 1#32 else 0#32) := by
        by_cases hc : m2 ≥ 2 ^ 53 <;> simp [hc]
      rw [hite_exp]
      have hExp : cfExpected q lz upper lower =
          (BitVec.ofNat 64 (m2 / 2), if m2 ≥ 2 ^ 53 then 1#32 else 0#32) := by
        unfold cfExpected
        change (if e2 < -1022 then if e2 < -1085 then _ else _ else _) = _
        simp only [he2_lt, he2_sub, ↓reduceIte]; rfl
      rw [hExp] at hPost
      exact hPost
  · simp only [he2_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 13: normal! Use standalone `cf_blk13_eval` (zero nested-select blowup).
    refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post tailPost onExit 13 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct cfBlk13_split ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased
    have ⟨hEv0, hEvArgs⟩ := cf_blk13_eval envCtx.symAddr ab cfg.tlsBase
      q (BitVec.ofNat 64 lower) (BitVec.ofNat 64 upper)
      (BitVec.zeroExtend 64 (BitVec.ofInt 32 e2)) (BitVec.ofNat 64 m0) (BitVec.ofNat 64 shift)
    simp only [List.reverse, List.reverseAux, hEv0, hEvArgs]
    dsimp only [Val.asBool, envGetList, List.map]
    have hsh_mod : (BitVec.ofNat 64 shift).toNat % 64 = shift := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [shift]; omega),
          Nat.mod_eq_of_lt (by dsimp [shift]; omega)]
    have hm0_sh_lt : m0 * 2 ^ shift < 2 ^ 64 := by
      calc m0 * 2 ^ shift ≤ upper := Nat.div_mul_le_self upper (2 ^ shift)
        _ < 2 ^ 64 := hup_hi
    have hm0_sh_bv : BitVec.ofNat 64 m0 <<< ((BitVec.ofNat 64 shift).toNat % 64) =
        BitVec.ofNat 64 (m0 * 2 ^ shift) := by
      rw [hsh_mod]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m0 < 2 ^ 64),
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt hm0_sh_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm0_sh_lt]
    have hm0_and3 : BitVec.ofNat 64 m0 &&& 3#64 = BitVec.ofNat 64 (m0 % 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m0 < 2 ^ 64),
          show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m0 % 4 < 2 ^ 64)]
    have heq1 : (BitVec.ofNat 64 (m0 * 2 ^ shift) == BitVec.ofNat 64 upper) = (m0 * 2 ^ shift == upper) := by
      by_cases h : m0 * 2 ^ shift = upper
      · simp [h]
      · have hne : BitVec.ofNat 64 (m0 * 2 ^ shift) ≠ BitVec.ofNat 64 upper := by
          intro hc; have ht := congrArg BitVec.toNat hc
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm0_sh_lt, Nat.mod_eq_of_lt hup_hi] at ht
          exact h ht
        simp [beq_false_of_ne hne, beq_false_of_ne h]
    have heq2 : (BitVec.ofNat 64 (m0 % 4) == 1#64) = (m0 % 4 == 1) := by
      by_cases h : m0 % 4 = 1
      · simp [h]
      · have hne : BitVec.ofNat 64 (m0 % 4) ≠ 1#64 := by
          intro hc; have ht := congrArg BitVec.toNat hc
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m0 % 4 < 2 ^ 64)] at ht
          change m0 % 4 = 1 at ht; exact h ht
        simp [beq_false_of_ne hne, beq_false_of_ne h]
    have huge2 : BitVec.ule 2#64 (BitVec.ofNat 64 lower) = !decide (lower < 2) := by
      rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo_hi]
      change decide (2 ≤ lower) = !decide (lower < 2)
      by_cases h : lower < 2 <;> simp [h] <;> omega
    have huge28 : BitVec.ule 0x1c#64 (q + 4#64) = !decide (-4 ≤ q.toInt ∧ q.toInt ≤ 23) := by
      rw [cf_q_add_4_uge_28 hq_ge hq_le]
      by_cases h : -4 ≤ q.toInt ∧ q.toInt ≤ 23 <;> simp [h]
    rw [hm0_sh_bv, hm0_and3, heq1, heq2, huge2, huge28, cf_tie_sel]
    let tieCond : Prop :=
      (m0 * 2 ^ shift == upper) = true ∧ (m0 % 4 == 1) = true ∧ lower < 2 ∧ -4 ≤ q.toInt ∧ q.toInt ≤ 23
    have htie_eq :
        ((m0 * 2 ^ shift == upper) && (m0 % 4 == 1) && decide (lower < 2) &&
          decide (-4 ≤ q.toInt ∧ q.toInt ≤ 23)) = decide tieCond := by
      dsimp only [tieCond]
      cases (m0 * 2 ^ shift == upper) <;> cases (m0 % 4 == 1) <;>
        by_cases h1 : lower < 2 <;> by_cases h2 : -4 ≤ q.toInt ∧ q.toInt ≤ 23 <;> simp [h1, h2]
    let m1 : Nat := if tieCond then m0 - 1 else m0
    have hm1_bv :
        (if ((m0 * 2 ^ shift == upper) && (m0 % 4 == 1) && decide (lower < 2) &&
              decide (-4 ≤ q.toInt ∧ q.toInt ≤ 23)) = true
         then BitVec.ofNat 64 m0 &&& 0x00fffffffffffffc#64
         else BitVec.ofNat 64 m0) = BitVec.ofNat 64 m1 := by
      rw [htie_eq]
      dsimp only [m1]
      by_cases ht : tieCond
      · simp only [ht, decide_true, ↓reduceIte]
        have hmod1 : m0 % 4 = 1 := beq_iff_eq.mp ht.2.1
        exact cf_and_clear_low2 hm0_bounds.2 hmod1
      · simp [ht]
    rw [hm1_bv]
    have hm1_lo : 2 ^ 53 ≤ m1 := by
      dsimp only [m1]
      by_cases ht : tieCond
      · simp only [ht, ↓reduceIte]
        have hmod1 : m0 % 4 = 1 := beq_iff_eq.mp ht.2.1
        have h253_mod : (2 ^ 53) % 4 = 0 := by decide
        omega
      · simp [ht, hm0_bounds.1]
    have hm1_hi : m1 < 2 ^ 54 := by dsimp only [m1]; split <;> omega
    let m2 : Nat := m1 + m1 % 2
    have hm2_lo : 2 ^ 53 ≤ m2 := by dsimp [m2]; omega
    have hm2_le : m2 ≤ 2 ^ 54 := by dsimp [m2]; omega
    rw [cf_add_and1_eq m1 hm1_hi]
    let carry : Bool := decide (m2 ≥ 2 ^ 54)
    have hcarry_shr : BitVec.ofNat 64 m2 >>> ((0x36#64 : BitVec 64).toNat % 64) =
        BitVec.ofNat 64 (if carry then 1 else 0) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m2 < 2 ^ 64),
          show (0x36#64 : BitVec 64).toNat % 64 = 54 from rfl, Nat.shiftRight_eq_div_pow]
      dsimp only [carry]
      by_cases hc : m2 ≥ 2 ^ 54
      · have hm2_eq : m2 = 2 ^ 54 := by omega
        simp [hm2_eq]
      · have hdiv0 : m2 / 2 ^ 54 = 0 := Nat.div_eq_of_lt (by omega)
        simp [hc, hdiv0]
    rw [hcarry_shr]
    have hcarry_eq0 : (BitVec.ofNat 64 (if carry then 1 else 0) == 0#64) = !carry := by
      cases carry <;> decide
    rw [hcarry_eq0]
    have htr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofInt 32 e2)) = BitVec.ofInt 32 e2 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_setWidth_of_le (by decide), Nat.mod_eq_of_lt (BitVec.ofInt 32 e2).isLt]
    rw [htr32]
    let bexpNat : Nat := (e2 + if carry then 1024 else 1023).toNat
    have hbexp_bv :
        (if (!carry) = true then 0x000003ff#32 else 0x00000400#32) + BitVec.ofInt 32 e2 =
        BitVec.ofNat 32 bexpNat := by
      apply BitVec.eq_of_toInt_eq
      have hb_lt : bexpNat < 2 ^ 31 := by dsimp [bexpNat]; cases carry <;> omega
      rw [BitVec.toInt_add, he2_toI,
          BitVec.toInt_eq_toNat_cond (x := BitVec.ofNat 32 bexpNat),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bexpNat < 2 ^ 32)]
      simp only [show 2 * bexpNat < 2 ^ 32 by omega, ↓reduceIte]
      cases hc : carry
      · simp only [Bool.not_false, ↓reduceIte]
        rw [show (0x000003ff#32 : BitVec 32).toInt = 1023 from rfl,
            show (2 ^ 32 : Nat) = 4294967296 from rfl,
            Int.bmod_eq_of_le (by omega) (by omega)]
        dsimp [bexpNat]; rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [show (0x00000400#32 : BitVec 32).toInt = 1024 from rfl,
            show (2 ^ 32 : Nat) = 4294967296 from rfl,
            Int.bmod_eq_of_le (by omega) (by omega)]
        dsimp [bexpNat]; rw [hc]; simp only [↓reduceIte]; omega
    rw [hbexp_bv]
    have hgt2046 : BitVec.ult 0x000007fe#32 (BitVec.ofNat 32 bexpNat) = decide (bexpNat > 2046) := by
      rw [BitVec.ult, show (0x000007fe#32 : BitVec 32).toNat = 2046 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [bexpNat]; cases carry <;> omega)]
    rw [hgt2046]
    by_cases hovf : bexpNat > 2046
    · simp only [hovf, decide_true, ↓reduceIte]
      -- Block 3: ret [0, 0x7ff]
      refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post tailPost onExit 3 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
      have hExp : cfExpected q lz upper lower = (0#64, 0x7ff#32) := by
        unfold cfExpected
        change (if e2 < -1022 then _ else if bexpNat > 2046 then (0#64, 0x7ff#32) else _) = _
        simp [he2_lt, hovf]
      rw [hExp] at hPost
      exact hPost
    · simp only [hovf, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 14: ret normal
      refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post tailPost onExit 14 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
      rw [cf_val_select_int]
      have hm2_shr1 : BitVec.ofNat 64 m2 >>> ((1#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (m2 / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m2 < 2 ^ 64),
            show (1#64 : BitVec 64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m2 / 2 < 2 ^ 64)]
      rw [hm2_shr1]
      have hne0 : (BitVec.ofNat 64 (if carry then 1 else 0) != 0#64) = carry := by
        cases carry <;> decide
      rw [hne0]
      have hmant :
          (if carry = true then 0#64 else BitVec.ofNat 64 (m2 / 2) &&& 0xffefffffffffffff#64) =
          (if carry = true then 0#64 else BitVec.ofNat 64 (m2 / 2 - 2 ^ 52)) := by
        cases hc : carry
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hm2_lt : m2 < 2 ^ 54 := by
            dsimp only [carry] at hc
            have : ¬(m2 ≥ 2 ^ 54) := of_decide_eq_false hc
            omega
          exact cf_clear_bit52 (by omega) (by omega)
        · simp only [↓reduceIte]
      rw [hmant]
      have hExp : cfExpected q lz upper lower =
          (if carry = true then 0#64 else BitVec.ofNat 64 (m2 / 2 - 2 ^ 52), BitVec.ofNat 32 bexpNat) := by
        unfold cfExpected
        change (if e2 < -1022 then _ else if bexpNat > 2046 then _ else _) = _
        simp only [he2_lt, hovf, ↓reduceIte]; rfl
      rw [hExp] at hPost
      exact hPost

/-! ## Top-Level V4 WP Theorem (`computeFloat_wp_ok`) -/

theorem computeFloat_wp_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (gotAddr baseAddr : BitVec 64) (p5Bytes : List (BitVec 8))
    (q w : BitVec 64)
    (hGotSym : envCtx.symAddr 0 = gotAddr)
    (hLen : p5Bytes.length = 10416)
    (hSlice : ∀ i, i < 651 →
      (p5Bytes.drop (16 * i)).take 16 =
        Arm64.leBytes64 (powerOfFive128 i).1 ++ Arm64.leBytes64 (powerOfFive128 i).2) :
    (ptsTo gotAddr .discarded (Arm64.leBytes64 baseAddr) ∗
     ptsTo baseAddr .discarded p5Bytes) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg computeFloat_l2 ab
        (fun rets => |==> (allocaRes computeFloat_l2.allocas ab ∗
          let res := pureComputeFloat q.toInt w.toNat
          ⌜rets = [.int .w64 res.1, .int .w64 (BitVec.zeroExtend 64 res.2)]⌝))
        (fun _ => ⌜False⌝)
        onExit
        [.int .w64 q, .int .w64 w] := by
  let post : List Val → SepProp := fun rets =>
    |==> (allocaRes computeFloat_l2.allocas ab ∗
      let res := pureComputeFloat q.toInt w.toNat
      ⌜rets = [.int .w64 res.1, .int .w64 (BitVec.zeroExtend 64 res.2)]⌝)
  have hPostIntro : ∀ (a : BitVec 64) (b : BitVec 32),
      pureComputeFloat q.toInt w.toNat = (a, b) →
      emp ⊢ post [.int .w64 a, .int .w64 (BitVec.zeroExtend 64 b)] := by
    intro a b heq
    dsimp only [post]
    have ha : allocaRes computeFloat_l2.allocas ab = emp := rfl
    rw [ha, heq]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm)
      (sepConj_mono (Entails.refl _) (pure_intro rfl))
  -- Enter Block 0
  unfold wpFnTerm
  refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post (fun _ => ⌜False⌝) onExit 0 _ _ _ _ rfl _ ?_
  refine wpOps_skipPure_direct rfl ?_
  apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
  have hcond0 :
      (BitVec.slt (q + 0x0000000000000156#64) 0#64 !=
        decide (q.toInt + (0x0000000000000156#64 : BitVec 64).toInt < -9223372036854775808 ∨
          9223372036854775808 ≤ q.toInt + (0x0000000000000156#64 : BitVec 64).toInt)) =
      decide (q.toInt < -342) := by
    rw [cf_bv64_addS_xor_slt]
    change decide (q.toInt + 342 < 0) = decide (q.toInt < -342)
    by_cases h : q.toInt < -342 <;> simp [h, show (q.toInt + 342 < 0) ↔ (q.toInt < -342) by omega]
  change _ ⊢ if (BitVec.slt (q + 0x0000000000000156#64) 0#64 !=
      decide (q.toInt + (0x0000000000000156#64 : BitVec 64).toInt < -9223372036854775808 ∨
        9223372036854775808 ≤ q.toInt + (0x0000000000000156#64 : BitVec 64).toInt)) = true
    then _ else _
  rw [hcond0]
  by_cases hq_lt : q.toInt < -342
  · simp only [hq_lt, decide_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ emp) ?_
    refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post _ onExit 12 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
    exact hPostIntro 0#64 0#32 (by unfold pureComputeFloat; simp [hq_lt])
  · simp only [hq_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hq_ge : -342 ≤ q.toInt := by omega
    -- Block 1: check w == 0
    refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post _ onExit 1 _ _ _ _ rfl _ ?_
    refine wpOps_skipPure_direct rfl ?_
    apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
    rw [BitVec.zero_or]
    by_cases hw0 : w = 0#64
    · subst hw0
      simp only [beq_self_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ emp) ?_
      refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post _ onExit 12 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
      exact hPostIntro 0#64 0#32 (by unfold pureComputeFloat; simp [hq_lt])
    · simp only [beq_false_of_ne hw0, Bool.false_eq_true, ↓reduceIte]
      have hw_ne0 : (w.toNat == 0) = false := by
        apply beq_false_of_ne; intro h0; exact hw0 (BitVec.eq_of_toNat_eq (by simpa using h0))
      -- Block 2: check q ≤s 308
      refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post _ onExit 2 _ _ _ _ rfl _ ?_
      refine wpOps_skipPure_direct rfl ?_
      apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
      have hsle : BitVec.sle q 0x0000000000000134#64 = decide (q.toInt ≤ 308) := by
        rw [BitVec.sle_eq_decide]; rfl
      rw [hsle]
      by_cases hq_le : q.toInt ≤ 308
      · simp only [hq_le, decide_true, ↓reduceIte]
        have hq_ngt : ¬(q.toInt > 308) := by omega
        -- Block 4: GOT load + table hi load + UMULH + MUL
        refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post _ onExit 4 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_; v4_eval
        rw [hGotSym, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, cf_bv64_page_recombine]
        -- Load 1: GOT slot -> baseAddr
        refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := arm64V4Arch)
          rfl (by simp [Arm64.leBytes64]) ?_
        change (ptsTo gotAddr .discarded (Arm64.leBytes64 baseAddr) ∗ ptsTo baseAddr .discarded p5Bytes) ⊢ _
        rw [val_decodeLE_w64_leBytes64]
        refine wpOps_skipPure_direct rfl ?_; v4_eval
        -- Setup table index & slice
        let idx : Nat := (q.toInt + 342).toNat
        have hidx_lt : idx < 651 := by dsimp [idx]; omega
        have hsl16 := hSlice idx hidx_lt
        let p5Hi := (powerOfFive128 idx).1
        let p5Lo := (powerOfFive128 idx).2
        have hslHi : (p5Bytes.drop (16 * idx)).take 8 = Arm64.leBytes64 p5Hi := by
          have h1 := congrArg (List.take 8) hsl16
          rw [List.take_take, Nat.min_eq_left (by decide),
              List.take_left' (by simp [Arm64.leBytes64])] at h1
          exact h1
        have hslLo : (p5Bytes.drop (16 * idx + 8)).take 8 = Arm64.leBytes64 p5Lo := by
          have h1 := congrArg (List.drop 8) hsl16
          rw [List.drop_take, List.drop_drop,
              List.drop_left' (by simp [Arm64.leBytes64])] at h1
          exact h1
        have hAddrHi : baseAddr + (q <<< ((4#64 : BitVec 64).toNat % 64)) + 0x1560#64 =
            baseAddr + BitVec.ofNat 64 (16 * idx) := cf_table_off0 baseAddr q hq_ge hq_le
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
        refine wpOps_load_u64_at_erased envCtx cfg ab onExit 0 _ _ _
          (ptsTo gotAddr .discarded (Arm64.leBytes64 baseAddr))
          baseAddr .discarded p5Bytes (16 * idx) p5Hi
          hAddrHi (by omega) hslHi ?_
        -- UMULH(p5Hi, wNorm)
        let lz : Nat := 63 - Nat.log2 w.toNat
        have hlz_eq : bvClz w = lz := cf_bvClz_eq_sub_log2 hw0
        have hlz_le : lz ≤ 63 := by dsimp [lz]; omega
        have ⟨hwNorm_toNat, hwNorm_lo, hwNorm_hi⟩ := cf_wNorm_toNat hw0
        let wNorm : BitVec 64 := w <<< ((BitVec.ofNat 64 lz).toNat % 64)
        rw [hlz_eq]
        refine wpOps_umulh_erased envCtx cfg ab onExit 0 6 _ _ _ _ p5Hi wNorm (by v4_eval) ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
        let upper0 : Nat := (p5Hi.toNat * wNorm.toNat) / 2 ^ 64
        let lower0 : Nat := (p5Hi.toNat * wNorm.toNat) % 2 ^ 64
        have hup0_bv : BitVec.truncate 64 ((BitVec.zeroExtend 128 p5Hi * BitVec.zeroExtend 128 wNorm) >>> 64) =
            BitVec.ofNat 64 upper0 := cf_umulh64_eq_ofNat_div p5Hi wNorm
        have hlo0_bv : p5Hi * wNorm = BitVec.ofNat 64 lower0 := cf_mul64_eq_ofNat_mod p5Hi wNorm
        have hprod0_lt : p5Hi.toNat * wNorm.toNat < 2 ^ 128 := by
          calc p5Hi.toNat * wNorm.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' p5Hi.isLt wNorm.isLt
            _ = 2 ^ 128 := by decide
        have hup0_hi : upper0 < 2 ^ 64 :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr
            (by simpa [show 2 ^ 64 * 2 ^ 64 = 2 ^ 128 by decide] using hprod0_lt)
        have hp5_lo : 2 ^ 63 ≤ p5Hi.toNat := by
          have hrec := powerOfFive128_reconstruct (i := idx)
          have hbnd := powerOfFive128Val_bounds ((idx : Int) - 342)
          have hlo_lt := (powerOfFive128 idx).2.isLt
          dsimp only [p5Hi]
          omega
        have hup0_lo : 2 ^ 62 ≤ upper0 := by
          dsimp only [upper0]
          refine (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 64)).mpr ?_
          calc 2 ^ 62 * 2 ^ 64 = 2 ^ 63 * 2 ^ 63 := by decide
            _ ≤ p5Hi.toNat * wNorm.toNat := Nat.mul_le_mul hp5_lo (by rw [hwNorm_toNat]; exact hwNorm_lo)
        have hlo0_hi : lower0 < 2 ^ 64 := Nat.mod_lt _ (by decide)
        -- Shared continuation from Block 6!
        have hBlk6 : ∀ (upper lower : Nat),
            2 ^ 62 ≤ upper → upper < 2 ^ 64 → lower < 2 ^ 64 →
            (((q.toInt < -27 ∨ q.toInt > 55) ∧ lower = 2 ^ 64 - 1) →
              pureComputeFloat q.toInt w.toNat = (0#64, -1#32)) →
            (¬((q.toInt < -27 ∨ q.toInt > 55) ∧ lower = 2 ^ 64 - 1) →
              pureComputeFloat q.toInt w.toNat = cfExpected q lz upper lower) →
            emp ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg computeFloat_l2 ab post (fun _ => ⌜False⌝) onExit 6
              [.int .w64 q, .int .w64 (BitVec.ofNat 64 lower),
               .int .w64 (BitVec.ofNat 64 upper), .int .w64 (BitVec.ofNat 64 lz)] := by
          intro upper lower hup_lo hup_hi hlo_hi hAbort hCont
          refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post _ onExit 6 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
          rw [cf_q_add_27_ult_83 hq_ge hq_le]
          by_cases hq_out : q.toInt < -27 ∨ q.toInt > 55
          · simp only [hq_out, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- Block 7: check lower + 1 ≠ 0
            refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post _ onExit 7 _ _ _ _ rfl _ ?_
            refine wpOps_skipPure_direct rfl ?_
            apply wpOps_nil_erased; apply wpTerm_condBr_erased; v4_eval
            have hne_max : (BitVec.ofNat 64 lower + 1#64 != 0#64) = !(lower == 2 ^ 64 - 1) := by
              by_cases hmax : lower = 2 ^ 64 - 1
              · subst hmax; decide
              · have hne0 : BitVec.ofNat 64 lower + 1#64 ≠ 0#64 := by
                  intro hc; have ht := congrArg BitVec.toNat hc
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo_hi] at ht
                  change (lower + 1) % 18446744073709551616 = 0 at ht
                  omega
                simp [bne_iff_ne.mpr hne0, beq_false_of_ne hmax]
            rw [hne_max]
            by_cases hmax : lower = 2 ^ 64 - 1
            · simp only [hmax, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              -- Block 8: ret [0, 0xffffffff]
              refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post _ onExit 8 _ _ _ _ rfl _ ?_
              refine wpOps_skipPure_direct rfl ?_
              apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
              exact hPostIntro 0#64 (-1#32) (hAbort ⟨hq_out, hmax⟩)
            · simp only [beq_false_of_ne hmax, Bool.not_false, ↓reduceIte]
              exact computeFloat_blk9_wp envCtx cfg ab post _ onExit q lz upper lower
                hq_ge hq_le hlz_le hup_lo hup_hi hlo_hi
                (hPostIntro _ _ (hCont (fun h => hmax h.2)))
          · simp only [hq_out, not_false_eq_true, decide_true, ↓reduceIte]
            exact computeFloat_blk9_wp envCtx cfg ab post _ onExit q lz upper lower
              hq_ge hq_le hlz_le hup_lo hup_hi hlo_hi
              (hPostIntro _ _ (hCont (fun h => hq_out h.1)))
        rw [hup0_bv, hlo0_bv, cf_not32_and_1ff_ne0 upper0 hup0_hi]
        by_cases h511 : upper0 % 512 = 511
        · simp only [h511, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          -- Block 5: 128-bit refinement using p5Lo
          refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post _ onExit 5 _ _ _ _ rfl _ ?_
          refine wpOps_skipPure_direct rfl ?_; v4_eval
          have hAddrLo : baseAddr + (q <<< ((4#64 : BitVec 64).toNat % 64)) + 0x1568#64 =
              baseAddr + BitVec.ofNat 64 (16 * idx + 8) := cf_table_off8 baseAddr q hq_ge hq_le
          refine wpOps_load_u64_at_erased envCtx cfg ab onExit 0 _ _ _
            (ptsTo gotAddr .discarded (Arm64.leBytes64 baseAddr))
            baseAddr .discarded p5Bytes (16 * idx + 8) p5Lo
            hAddrLo (by omega) hslLo ?_
          refine wpOps_umulh_erased envCtx cfg ab onExit 0 3 _ _ _ _ p5Lo wNorm (by v4_eval) ?_
          refine wpOps_skipPure_direct rfl ?_
          apply wpOps_nil_erased; apply wpTerm_br_erased; v4_eval
          rw [cf_val_select_int]
          let mid : Nat := (p5Lo.toNat * wNorm.toNat) / 2 ^ 64
          have hmid_bv : BitVec.truncate 64 ((BitVec.zeroExtend 128 p5Lo * BitVec.zeroExtend 128 wNorm) >>> 64) =
              BitVec.ofNat 64 mid := cf_umulh64_eq_ofNat_div p5Lo wNorm
          have hprodLo_lt : p5Lo.toNat * wNorm.toNat < 2 ^ 128 := by
            calc p5Lo.toNat * wNorm.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' p5Lo.isLt wNorm.isLt
              _ = 2 ^ 128 := by decide
          have hmid_hi : mid < 2 ^ 64 :=
            (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr
              (by simpa [show 2 ^ 64 * 2 ^ 64 = 2 ^ 128 by decide] using hprodLo_lt)
          rw [hmid_bv]
          let lower1 : Nat := (lower0 + mid) % 2 ^ 64
          let carry1 : Nat := (lower0 + mid) / 2 ^ 64
          let upper1 : Nat := upper0 + carry1
          have hlo1_bv : BitVec.ofNat 64 mid + BitVec.ofNat 64 lower0 = BitVec.ofNat 64 lower1 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hmid_hi, Nat.mod_eq_of_lt hlo0_hi, Nat.add_comm,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 64))]
          have hcarry1_cond :
              decide (2 ^ 64 ≤ (BitVec.ofNat 64 mid).toNat + (BitVec.ofNat 64 lower0).toNat) =
              decide (carry1 = 1) := by
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmid_hi, Nat.mod_eq_of_lt hlo0_hi]
            dsimp only [carry1]
            by_cases hc : 2 ^ 64 ≤ mid + lower0
            · have : (lower0 + mid) / 2 ^ 64 = 1 := by omega
              simp [hc, this]
            · have : (lower0 + mid) / 2 ^ 64 = 0 := by omega
              simp [hc, this]
          have hup1_hi : upper1 < 2 ^ 64 := by
            have hup0_lt_max : upper0 < 2 ^ 64 - 1 := by
              have hprod_le : p5Hi.toNat * wNorm.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
                Nat.mul_le_mul (Nat.le_pred_of_lt p5Hi.isLt) (Nat.le_pred_of_lt wNorm.isLt)
              have hdiv_le : upper0 ≤ ((2 ^ 64 - 1) * (2 ^ 64 - 1)) / 2 ^ 64 :=
                Nat.div_le_div_right hprod_le
              have hbound : ((2 ^ 64 - 1) * (2 ^ 64 - 1)) / 2 ^ 64 = 2 ^ 64 - 2 := by decide
              omega
            dsimp only [upper1, carry1]; omega
          have hup1_bv :
              (if (!decide (2 ^ 64 ≤ (BitVec.ofNat 64 mid).toNat + (BitVec.ofNat 64 lower0).toNat)) = true
               then BitVec.ofNat 64 upper0 else BitVec.ofNat 64 upper0 + 1#64) =
              BitVec.ofNat 64 upper1 := by
            rw [hcarry1_cond]
            dsimp only [upper1]
            by_cases hc : carry1 = 1
            · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
            · have hc0 : carry1 = 0 := by dsimp only [carry1] at hc ⊢; omega
              simp [hc0]
          rw [hlo1_bv, hup1_bv]
          refine Entails.trans (by sep_perm : _ ⊢ emp) ?_
          have hpure := pureComputeFloat_in_range q w hq_ge hq_le hw0
          dsimp only at hpure
          have hstep :
              (if ((powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) / 2 ^ 64 % 512 == 511) = true then
                ((powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) / 2 ^ 64 +
                  ((powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) % 2 ^ 64 +
                    (powerOfFive128 idx).2.toNat * (w.toNat * 2 ^ lz) / 2 ^ 64) / 2 ^ 64,
                 ((powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) % 2 ^ 64 +
                    (powerOfFive128 idx).2.toNat * (w.toNat * 2 ^ lz) / 2 ^ 64) % 2 ^ 64)
               else ((powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) / 2 ^ 64,
                     (powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) % 2 ^ 64)) = (upper1, lower1) := by
            rw [← hwNorm_toNat]
            change (if (upper0 % 512 == 511) = true then (upper1, lower1) else _) = (upper1, lower1)
            simp [h511]
          rw [show (q.toInt + 342).toNat = idx from rfl,
              show 63 - Nat.log2 w.toNat = lz from rfl, hstep] at hpure
          refine hBlk6 upper1 lower1 (by dsimp [upper1]; omega) hup1_hi (Nat.mod_lt _ (by decide)) ?_ ?_
          · intro ⟨hq27, hmax⟩
            rw [hpure]; simp [hq27, hmax]
          · intro hnot
            rw [hpure]
            have hcond : ¬((q.toInt < -27 ∨ q.toInt > 55) ∧ (lower1 == 2 ^ 64 - 1) = true) := by
              intro ⟨h1, h2⟩; exact hnot ⟨h1, beq_iff_eq.mp h2⟩
            dsimp only
            simp only [hcond, ↓reduceIte]
        · simp only [beq_false_of_ne h511, Bool.not_false, ↓reduceIte]
          refine Entails.trans (by sep_perm : _ ⊢ emp) ?_
          have hpure := pureComputeFloat_in_range q w hq_ge hq_le hw0
          dsimp only at hpure
          have hstep :
              (if ((powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) / 2 ^ 64 % 512 == 511) = true then
                ((powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) / 2 ^ 64 +
                  ((powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) % 2 ^ 64 +
                    (powerOfFive128 idx).2.toNat * (w.toNat * 2 ^ lz) / 2 ^ 64) / 2 ^ 64,
                 ((powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) % 2 ^ 64 +
                    (powerOfFive128 idx).2.toNat * (w.toNat * 2 ^ lz) / 2 ^ 64) % 2 ^ 64)
               else ((powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) / 2 ^ 64,
                     (powerOfFive128 idx).1.toNat * (w.toNat * 2 ^ lz) % 2 ^ 64)) = (upper0, lower0) := by
            rw [← hwNorm_toNat]
            change (if (upper0 % 512 == 511) = true then _ else (upper0, lower0)) = (upper0, lower0)
            simp [h511]
          rw [show (q.toInt + 342).toNat = idx from rfl,
              show 63 - Nat.log2 w.toNat = lz from rfl, hstep] at hpure
          refine hBlk6 upper0 lower0 hup0_lo hup0_hi hlo0_hi ?_ ?_
          · intro ⟨hq27, hmax⟩
            rw [hpure]; simp [hq27, hmax]
          · intro hnot
            rw [hpure]
            have hcond : ¬((q.toInt < -27 ∨ q.toInt > 55) ∧ (lower0 == 2 ^ 64 - 1) = true) := by
              intro ⟨h1, h2⟩; exact hnot ⟨h1, beq_iff_eq.mp h2⟩
            dsimp only
            simp only [hcond, ↓reduceIte]
      · simp only [hq_le, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hq_gt : q.toInt > 308 := by omega
        refine Entails.trans (by sep_perm : _ ⊢ emp) ?_
        refine wpBlockTerm_enter envCtx cfg computeFloat_l2 ab post _ onExit 3 _ _ _ _ rfl _ ?_
        refine wpOps_skipPure_direct rfl ?_
        apply wpOps_nil_erased; apply wpTerm_ret_erased; v4_eval
        exact hPostIntro 0#64 0x7ff#32 (by unfold pureComputeFloat; simp [hq_lt, hw_ne0, hq_gt])

end VerifiedLibraries.RustStd
