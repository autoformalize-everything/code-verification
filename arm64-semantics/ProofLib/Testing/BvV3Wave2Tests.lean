/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Eval
public import ProofLib.BV.Flags
import ProofLib.BV.Solve

/-!
# `ProofLib.BV` Bitfield, Flag-Algebra, & Simproc Regression Tests (`ProofLib.Testing.BvV3Wave2Tests`)

- **Layer / Role**: Hermetic regression test suite (`ProofLib:Testing`, zero extra axioms).
- **Purpose**: Verifies that `bv_solve` and `bv_solve_fast` discharge:
  1. All `Arm64.evalBitfield` modes (`UBFM` `LSR`/`LSL`/`UBFX`/`UBFIZ`, `SBFM` `ASR`/`SBFX`/
     `SXTB`/`SXTH`/`SXTW`/`SBFIZ`, `BFM` `immr ≤ imms` / `imms < immr`) at `.W64` and `.W32`.
  2. Cast-tower collapse (`truncate`/`zeroExtend`/`signExtend`/`setWidth` over arithmetic & shifts).
  3. Negative `BitVec.ofInt` and two's-complement wraparound offset cancellation.
  4. `ConditionHolds` over `addPState` (`GE`, `LT`, `GT`, `LE`, `VS`, `VC`, `HI`, `LS`) and
     `logicalPState` (`GT`, `LE`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.BvV3Wave2

open Arm64 AtomSep

/-! ## 1. `Arm64.evalBitfield` `.W64` Reductions -/

theorem bf64_ubfm_lsr (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM dst src 5 63 = src >>> 5 := by
  bv_solve_fast

theorem bf64_ubfm_lsl (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM dst src 61 60 = src <<< 3 := by
  bv_solve_fast

theorem bf64_ubfm_ubfx_nonzero (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM dst src 8 15 = ((src >>> 8).truncate 8).zeroExtend 64 := by
  bv_solve_fast

theorem bf64_ubfm_ubfx_zero (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM dst src 0 7 = (src.truncate 8).zeroExtend 64 := by
  bv_solve_fast

theorem bf64_ubfm_ubfx_toNat_bound (dst src : BitVec 64) :
    (Arm64.evalBitfield .W64 .UBFM dst src 8 15).toNat < 256 := by
  bv_solve_fast

theorem bf64_ubfm_ubfiz (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM dst src 60 7 = ((src.truncate 8).zeroExtend 64) <<< 4 := by
  bv_solve_fast

theorem bf64_sbfm_asr (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 7 63 = src.sshiftRight 7 := by
  bv_solve_fast

theorem bf64_sbfm_sbfx (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 4 11 = ((src >>> 4).truncate 8).signExtend 64 := by
  bv_solve_fast

theorem bf64_sbfm_sxtb (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 0 7 = (src.truncate 8).signExtend 64 := by
  bv_solve_fast

theorem bf64_sbfm_sxth (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 0 15 = (src.truncate 16).signExtend 64 := by
  bv_solve_fast

theorem bf64_sbfm_sxtw (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 0 31 = (src.truncate 32).signExtend 64 := by
  bv_solve_fast

theorem bf64_sbfm_sbfiz (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM dst src 61 31 = ((src.truncate 32).signExtend 64) <<< 3 := by
  bv_solve_fast

theorem bf64_sbfm_sbfiz_arith (dst src : BitVec 64) (h : (src.truncate 32).toInt = -5) :
    (Arm64.evalBitfield .W64 .SBFM dst src 61 31).toInt = -40 := by
  bv_solve_fast

theorem bf64_bfm_ge (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .BFM dst src 8 15 =
      (dst &&& ~~~0xff#64) ||| ((src >>> 8) &&& 0xff#64) := by
  bv_solve_fast

theorem bf64_bfm_lt (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .BFM dst src 56 7 =
      (dst &&& ~~~(0xff#64 <<< 8)) ||| ((src &&& 0xff#64) <<< 8) := by
  bv_solve_fast

theorem bf64_ubfm_mod_wrap (dst src : BitVec 64) :
    Arm64.evalBitfield .W64 .UBFM dst src 69 127 = src >>> 5 := by
  bv_solve_fast

/-! ## 2. `Arm64.evalBitfield` `.W32` Reductions -/

theorem bf32_ubfm_lsr (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .UBFM dst src 3 31 = ((src.truncate 32) >>> 3).zeroExtend 64 := by
  bv_solve_fast

theorem bf32_ubfm_lsl (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .UBFM dst src 29 28 = ((src.truncate 32) <<< 3).zeroExtend 64 := by
  bv_solve_fast

theorem bf32_ubfm_ubfx (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .UBFM dst src 4 11 = (((src.truncate 32) >>> 4).truncate 8).zeroExtend 64 := by
  bv_solve_fast

theorem bf32_ubfm_ubfx_zero (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .UBFM dst src 0 7 = (src.truncate 8).zeroExtend 64 := by
  bv_solve_fast

theorem bf32_ubfm_ubfiz (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .UBFM dst src 28 7 = (((src.truncate 8).zeroExtend 32) <<< 4).zeroExtend 64 := by
  bv_solve_fast

theorem bf32_sbfm_asr (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .SBFM dst src 2 31 = ((src.truncate 32).sshiftRight 2).zeroExtend 64 := by
  bv_solve_fast

theorem bf32_sbfm_sbfx (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .SBFM dst src 4 11 =
      ((((src.truncate 32) >>> 4).truncate 8).signExtend 32).zeroExtend 64 := by
  bv_solve_fast

theorem bf32_sbfm_sxtb (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .SBFM dst src 0 7 = ((src.truncate 8).signExtend 32).zeroExtend 64 := by
  bv_solve_fast

theorem bf32_sbfm_sxth (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .SBFM dst src 0 15 = ((src.truncate 16).signExtend 32).zeroExtend 64 := by
  bv_solve_fast

theorem bf32_sbfm_sbfiz (dst src : BitVec 64) :
    Arm64.evalBitfield .W32 .SBFM dst src 28 7 = (((src.truncate 8).signExtend 32) <<< 4).zeroExtend 64 := by
  bv_solve_fast

theorem bf32_bfm_ge_trunc (dst src : BitVec 32) :
    (Arm64.evalBitfield .W32 .BFM (dst.zeroExtend 64) (src.zeroExtend 64) 8 15).truncate 32 =
      (dst &&& ~~~0xff#32) ||| ((src >>> 8) &&& 0xff#32) := by
  bv_solve_fast

theorem bf32_bfm_lt_trunc (dst src : BitVec 32) :
    (Arm64.evalBitfield .W32 .BFM (dst.zeroExtend 64) (src.zeroExtend 64) 24 7).truncate 32 =
      (dst &&& ~~~(0xff#32 <<< 8)) ||| ((src &&& 0xff#32) <<< 8) := by
  bv_solve_fast

/-! ## 3. Cast-Tower Collapse -/

theorem cast_trunc16_zext32 (x : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 x) = x := by
  bv_solve_fast

theorem cast_zext64_zext32_bv8 (b : BitVec 8) :
    (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by
  bv_solve_fast

theorem cast_trunc32_sext64 (x : BitVec 8) :
    (x.signExtend 64).truncate 32 = x.signExtend 32 := by
  bv_solve_fast

theorem cast_sext_chain (x : BitVec 8) :
    ((x.signExtend 16).signExtend 32).signExtend 64 = x.signExtend 64 := by
  bv_solve_fast

theorem cast_sext_zext_lt (b : BitVec 8) :
    (b.zeroExtend 32).signExtend 64 = b.zeroExtend 64 := by
  bv_solve_fast

theorem cast_ushiftRight_widening (x : BitVec 32) :
    (x.zeroExtend 64 >>> 4).truncate 32 = x >>> 4 := by
  bv_solve_fast

theorem cast_narrow_arith (x y : BitVec 32) :
    (x.zeroExtend 64 + y.zeroExtend 64).truncate 32 = x + y ∧
    (x.zeroExtend 64 - y.zeroExtend 64).truncate 32 = x - y ∧
    (x.zeroExtend 64 * y.zeroExtend 64).truncate 32 = x * y ∧
    (x.zeroExtend 64 <<< 5).truncate 32 = x <<< 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_solve_fast

theorem cast_zero_and_self (x : BitVec 32) :
    (0#8).zeroExtend 64 = 0#64 ∧
    (0#8).signExtend 64 = 0#64 ∧
    x.signExtend 32 = x := by
  refine ⟨?_, ?_, ?_⟩ <;> bv_solve_fast

/-! ## 4. Negative `ofInt` & Two's-Complement Offset Collapse -/

theorem ofInt_neg_sub (x : BitVec 64) :
    x + BitVec.ofInt 64 (-Int.ofNat 16) = x - 16#64 := by
  bv_solve_fast

theorem ofInt_zero_add (x : BitVec 64) :
    x + BitVec.ofInt 64 0 = x := by
  bv_solve_fast

theorem two_compl_bv64_cancel (a : BitVec 64) :
    a + 8#64 + 0xfffffffffffffff8#64 = a := by
  bv_solve_fast

theorem two_compl_ofNat_literal_cancel (a : Nat) :
    BitVec.ofNat 64 (a + 8 + 18446744073709551608) = BitVec.ofNat 64 a := by
  bv_solve_fast

theorem two_compl_ofNat_symbolic_cancel (a k : Nat) (hk : k ≤ 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 k) + BitVec.ofNat 64 (2 ^ 64 - k) =
      BitVec.ofNat 64 a := by
  bv_solve_fast

theorem ofNat_sub_add_fold (x : BitVec 64) :
    (x - BitVec.ofNat 64 8) + BitVec.ofNat 64 24 = x + BitVec.ofNat 64 16 := by
  bv_solve_fast

theorem ofNat_add_sub_fold (x : BitVec 64) :
    (x + BitVec.ofNat 64 24) - BitVec.ofNat 64 8 = x + BitVec.ofNat 64 16 := by
  bv_solve_fast

/-! ## 5. `ConditionHolds` over `addPState` and `logicalPState` -/

theorem flags_addPState_GE (a b : BitVec 64) :
    ConditionHolds .GE (addPState a b) = ((b != BitVec.intMin 64) && (-b).sle a) := by
  bv_solve_fast

theorem flags_addPState_LT (a b : BitVec 64) :
    ConditionHolds .LT (addPState a b) = ((b == BitVec.intMin 64) || a.slt (-b)) := by
  bv_solve_fast

theorem flags_addPState_GT (a b : BitVec 64) :
    ConditionHolds .GT (addPState a b) = ((b != BitVec.intMin 64) && (-b).slt a) := by
  bv_solve_fast

theorem flags_addPState_LE (a b : BitVec 64) :
    ConditionHolds .LE (addPState a b) = ((b == BitVec.intMin 64) || a.sle (-b)) := by
  bv_solve_fast

theorem flags_addPState_VS (a b : BitVec 64) :
    ConditionHolds .VS (addPState a b) = BitVec.saddOverflow a b := by
  bv_solve_fast

theorem flags_addPState_VC (a b : BitVec 64) :
    ConditionHolds .VC (addPState a b) = !BitVec.saddOverflow a b := by
  bv_solve_fast

theorem flags_addPState_cmn_ge_implication (x : BitVec 64)
    (h : ConditionHolds .GE (addPState x 1#64) = true) :
    (-1 : Int) ≤ x.toInt := by
  bv_solve_fast

theorem flags_addPState_cmn_lt_implication (x : BitVec 32)
    (h : ConditionHolds .LT (addPState x 4#32) = true) :
    x.toInt < -4 := by
  bv_solve_fast

theorem flags_addPState_VS_no_overflow (x : BitVec 64)
    (h : ConditionHolds .VS (addPState x 1#64) = false) :
    (x + 1#64).toInt = x.toInt + 1 := by
  bv_solve

theorem flags_addPState_VC_ne_intMax (x : BitVec 64)
    (h : ConditionHolds .VC (addPState x 1#64) = true) :
    x ≠ 0x7fffffffffffffff#64 := by
  bv_solve

theorem flags_addPState_HI_LS (x y : BitVec 64) :
    ConditionHolds .HI (addPState x y) = decide (2 ^ 64 < x.toNat + y.toNat) ∧
    ConditionHolds .LS (addPState x y) = decide (x.toNat + y.toNat ≤ 2 ^ 64) := by
  refine ⟨?_, ?_⟩ <;> bv_solve_fast

theorem flags_logicalPState_GT (r : BitVec 64) :
    ConditionHolds .GT (logicalPState r) = BitVec.slt 0#64 r := by
  bv_solve_fast

theorem flags_logicalPState_LE (r : BitVec 64) :
    ConditionHolds .LE (logicalPState r) = BitVec.sle r 0#64 := by
  bv_solve_fast

theorem flags_logicalPState_GT_pos (r : BitVec 64)
    (h : ConditionHolds .GT (logicalPState r) = true) :
    0 < r.toInt := by
  bv_solve_fast

theorem flags_logicalPState_LE_nonpos (r : BitVec 32)
    (h : ConditionHolds .LE (logicalPState r) = true) :
    r.toInt ≤ 0 := by
  bv_solve_fast

/-! ## 6. Strict Axiom-Cone Regression Guard -/

/-- info: 'AtomSep.Testing.BvV3Wave2.bf64_sbfm_sbfiz_arith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bf64_sbfm_sbfiz_arith

/-- info: 'AtomSep.Testing.BvV3Wave2.two_compl_ofNat_literal_cancel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms two_compl_ofNat_literal_cancel

/--
info: 'AtomSep.Testing.BvV3Wave2.flags_addPState_cmn_ge_implication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flags_addPState_cmn_ge_implication

end AtomSep.Testing.BvV3Wave2

end
