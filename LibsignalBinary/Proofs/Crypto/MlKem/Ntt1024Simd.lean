/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval

/-!
# Kyber-1024 AdvSIMD Shift, Immediate, Comparison, & Narrowing Bridges (`Ntt1024Simd`)

Closed-form `AtomSep.evalPureInstr?` bridges for vector shifts (`USHL`, `SSHL`, `SSHR`, `USHR`,
`SHL`, `USRA`), modified immediates (`MOVI`, `MVNI`, `BIC`), lane comparisons (`CMHS`, `CMEQ #0`,
`CMLT #0`), `FNEG.2D`, `REV64.4S`, `XTN.4H`, `SHRN.4H #16`, and `ADDV.8H` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Simd

open Arm64
open AtomSep (MachineRegs)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 lane64 dup8x16
  lane16_pack8x16 lane16_dup8x16 ext_lane16 ext_lane32 fin8_cases fin4_cases
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSshr8h simdUshr8h simdSshl8h simdUshl8h simdSshlElem16 simdUshlElem16
  simdCmhs8h simdCmeqZero8h simdCmltZero8h
  lane16_simdUshr8h lane16_simdCmhs8h lane16_simdCmeqZero8h lane16_simdCmltZero8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (simdAddv8h)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdShl2d simdUsra2d simdXtn4h simdShrn4h16 ext_lane64
  getLsbD_0xffffffff_64 getLsbD_0xffffffffffffffff_128
  mapSimdLanes_shl_2d evalSimdImmShiftPure?_usra_2d evalSimdImmShiftPure?_sshr_8h
  evalSimdTwoRegMiscPure?_xtn_4h evalSimdImmShiftPure?_shrn_4h_16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  simdShl4s simdUshr4s simdRev64_4s dup4x32 simdFneg2d
  lane32_simdShl4s lane32_simdUshr4s lane32_simdRev64_4s lane64_simdFneg2d
  mask16_getLsbD shr_and16_eq_zext
  lane16_zipSimdLanes lane16_mapSimdLanes lane32_mapSimdLanes
)

private theorem some_writeVReg128_congr {pc : BitVec 64} {rb : MachineRegs} {rd : VReg}
    {u v : BitVec 128} (h : u = v) :
    (some (pc + 4#64, rb.writeVReg128 rd u) : Option (BitVec 64 × MachineRegs)) =
      some (pc + 4#64, rb.writeVReg128 rd v) := h ▸ rfl

private theorem zext128_truncate8_16 (x : BitVec 16) :
    (x.zeroExtend 128).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk, show k < 16 by omega]

/-! ## 1. Variable & Immediate Vector Shifts (`8H`, `4S`, `2D`) -/

theorem evalPure_simdUshl8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true true 1#2 rm 8#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshl8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  have h16 : (8 <<< (1#2 : BitVec 2).toNat) = 16 := rfl
  rw [h16, lane16_zipSimdLanes]; simp only [simdUshl8h, lane16_pack8x16, simdUshlElem16]
  rw [zext128_truncate8_16]
  set x := lane16 (rb.readVReg128 rn) i
  set s := ((lane16 (rb.readVReg128 rm) i).truncate 8).toInt
  by_cases hs : s ≥ 0
  · simp only [hs, ↓reduceIte]
    by_cases ha : s.toNat ≥ 16
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]; omega
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask16_getLsbD,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      by_cases hks : k < s.toNat
      · simp [hk, hks]
      · simp [BitVec.zeroExtend, hk, hks, show k < 128 by omega,
          show k - s.toNat < 16 by omega, show k - s.toNat < 128 by omega]
  · simp only [hs, ↓reduceIte, Bool.true_or]
    by_cases ha : (-s).toNat ≥ 16
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk, BitVec.getLsbD_of_ge x ((-s).toNat + k) (by omega)]
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
      simp [BitVec.zeroExtend, hk, show (-s).toNat + k < 128 by omega]

theorem evalPure_simdSshl8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 8#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshl8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  have h16 : (8 <<< (1#2 : BitVec 2).toNat) = 16 := rfl
  rw [h16, lane16_zipSimdLanes]; simp only [simdSshl8h, lane16_pack8x16, simdSshlElem16]
  rw [zext128_truncate8_16]
  set x := lane16 (rb.readVReg128 rn) i
  set s := ((lane16 (rb.readVReg128 rm) i).truncate 8).toInt
  have hmsb : (x.zeroExtend 128).getLsbD 15 = x.msb := by
    simp [BitVec.msb_eq_getLsbD_last, BitVec.zeroExtend]
  by_cases hs : s ≥ 0
  · simp only [hs, ↓reduceIte]
    by_cases ha : s.toNat ≥ 16
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]; omega
    · simp only [ha, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask16_getLsbD,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      by_cases hks : k < s.toNat
      · simp [hk, hks]
      · simp [BitVec.zeroExtend, hk, hks, show k < 128 by omega,
          show k - s.toNat < 16 by omega, show k - s.toNat < 128 by omega]
  · simp only [hs, ↓reduceIte, Bool.false_or, hmsb]
    set a := (-s).toNat
    cases hsign : x.msb
    · simp only [Bool.not_false, ↓reduceIte]
      by_cases ha : a ≥ 16
      · simp only [ha, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight]
        simp [hk, hsign, show ¬ (a + k < 16) by omega]
      · simp only [ha, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_sshiftRight]
        by_cases hak : a + k < 16
        · simp [BitVec.zeroExtend, hk, hak,
            show ¬ (16 ≤ k) by omega, show a + k < 128 by omega]
        · simp [BitVec.zeroExtend, hk, hsign, hak, BitVec.getLsbD_of_ge x (a + k) (by omega),
            show ¬ (16 ≤ k) by omega, show a + k < 128 by omega]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases ha : a ≥ 16
      · simp only [ha, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl,
            BitVec.getLsbD_setWidth, mask16_getLsbD, BitVec.getLsbD_sshiftRight]
        simp [hk, hsign, show ¬ (16 ≤ k) by omega, show ¬ (a + k < 16) by omega]
      · simp only [ha, ↓reduceIte]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or,
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_sshiftRight,
            mask16_getLsbD]
        by_cases hak : a + k < 16
        · simp [BitVec.zeroExtend, hk, hak,
            show ¬ (16 ≤ k) by omega, show k < 128 by omega,
            show a + k < 128 by omega, show k < 16 - a by omega]
        · simp [BitVec.zeroExtend, hk, hsign, hak,
            show ¬ (16 ≤ k) by omega, show k < 128 by omega,
            show a + k < 128 by omega, show ¬ (k < 16 - a) by omega,
            show k - (16 - a) < 16 by omega]

theorem evalPure_simdSshr8h_1 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 3#4 7#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 1)) :=
  evalSimdImmShiftPure?_sshr_8h pc 3#4 7#3 rn rd rb (by decide) (by decide)

theorem evalPure_simdSshr8h_11 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 2#4 5#3 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSshr8h (rb.readVReg128 rn) 11)) :=
  evalSimdImmShiftPure?_sshr_8h pc 2#4 5#3 rn rd rb (by decide) (by decide)

theorem evalPure_simdUshr8h (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (h16 : 16 ≤ (immh ++ immb).toNat) (h32 : (immh ++ immb).toNat < 32)
    (hsh : 32 - (immh ++ immb).toNat = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshr8h (rb.readVReg128 rn) sh)) := by
  subst hsh
  have hn64 : ¬ (64 ≤ (immh ++ immb).toNat) := by omega
  have hn32 : ¬ (32 ≤ (immh ++ immb).toNat) := by omega
  have himmh_cases : immh = 2#4 ∨ immh = 3#4 := by revert immh immb h16 h32; decide
  have hlhs : AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (mapSimdLanes true 16 (rb.readVReg128 rn) (fun lane => lane >>> (32 - (immh ++ immb).toNat)))) := by
    rcases himmh_cases with rfl | rfl <;> {
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
      simp only [hn64, hn32, h16, ↓reduceIte]
      simp (config := { decide := true }) only [↓reduceIte] }
  rw [hlhs]; refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  rw [lane16_mapSimdLanes, lane16_simdUshr8h]
  apply BitVec.eq_of_getElem_eq; intro k hk
  simp [-BitVec.toNat_append, BitVec.zeroExtend, show (32 - (immh ++ immb).toNat) + k < 128 by omega]

theorem evalPure_simdShl4s (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (h32 : 32 ≤ (immh ++ immb).toNat) (h64 : (immh ++ immb).toNat < 64)
    (hsh : (immh ++ immb).toNat - 32 = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false immh immb 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdShl4s (rb.readVReg128 rn) sh)) := by
  subst hsh
  have hn64 : ¬ (64 ≤ (immh ++ immb).toNat) := by omega
  have himmh_cases : immh = 4#4 ∨ immh = 5#4 ∨ immh = 6#4 ∨ immh = 7#4 := by
    revert immh immb h32 h64; decide
  have hlhs : AtomSep.evalPureInstr? pc (.simdImmShift true false immh immb 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (mapSimdLanes true 32 (rb.readVReg128 rn) (fun lane => lane <<< ((immh ++ immb).toNat - 32)))) := by
    rcases himmh_cases with rfl | rfl | rfl | rfl <;> {
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
      simp only [hn64, h32, ↓reduceIte]
      simp (config := { decide := true }) only [↓reduceIte] }
  rw [hlhs]; refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [lane32_mapSimdLanes, lane32_simdShl4s]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases hks : k < (immh ++ immb).toNat - 32
  · simp [-BitVec.toNat_append, hk, hks]
  · simp [-BitVec.toNat_append, BitVec.zeroExtend, hk, hks, show k < 128 by omega,
      show k - ((immh ++ immb).toNat - 32) < 128 by omega]

theorem evalPure_simdUshr4s (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (h32 : 32 ≤ (immh ++ immb).toNat) (h64 : (immh ++ immb).toNat < 64)
    (hsh : 64 - (immh ++ immb).toNat = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdUshr4s (rb.readVReg128 rn) sh)) := by
  subst hsh
  have hn64 : ¬ (64 ≤ (immh ++ immb).toNat) := by omega
  have himmh_cases : immh = 4#4 ∨ immh = 5#4 ∨ immh = 6#4 ∨ immh = 7#4 := by
    revert immh immb h32 h64; decide
  have hlhs : AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (mapSimdLanes true 32 (rb.readVReg128 rn) (fun lane => lane >>> (64 - (immh ++ immb).toNat)))) := by
    rcases himmh_cases with rfl | rfl | rfl | rfl <;> {
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
      simp only [hn64, h32, ↓reduceIte]
      simp (config := { decide := true }) only [↓reduceIte] }
  rw [hlhs]; refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [lane32_mapSimdLanes, lane32_simdUshr4s]
  apply BitVec.eq_of_getElem_eq; intro k hk
  simp [-BitVec.toNat_append, BitVec.zeroExtend, show (64 - (immh ++ immb).toNat) + k < 128 by omega]

theorem evalPure_simdShl2d (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (hhi : immh.getLsbD 3 = true)
    (hsh : (immh ++ immb).toNat - 64 = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false immh immb 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdShl2d (rb.readVReg128 rn) sh)) := by
  subst hsh
  have himmh_cases : immh = 8#4 ∨ immh = 9#4 ∨ immh = 10#4 ∨ immh = 11#4 ∨
      immh = 12#4 ∨ immh = 13#4 ∨ immh = 14#4 ∨ immh = 15#4 := by revert immh hhi; decide
  have hge64 : 64 ≤ (immh ++ immb).toNat := by
    rcases himmh_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (revert immb; decide)
  have hne0 : immh ≠ 0#4 := by intro h0; subst h0; simp at hhi
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
  rw [beq_false_of_ne hne0]
  simp only [Bool.false_eq_true, ↓reduceIte, hge64, hhi]
  simp (config := { decide := true }) only [↓reduceIte]
  congr 2; congr 1
  exact mapSimdLanes_shl_2d (rb.readVReg128 rn) ((immh ++ immb).toNat - 64)

theorem evalPure_simdUsra2d (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (sh : Nat)
    (hhi : immh.getLsbD 3 = true)
    (hsh : 128 - (immh ++ immb).toNat = sh) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true immh immb 2#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdUsra2d (rb.readVReg128 rd) (rb.readVReg128 rn) sh)) := by
  subst hsh
  exact evalSimdImmShiftPure?_usra_2d pc immh immb rn rd rb hhi

/-! ## 2. Modified Immediates (`MOVI`, `MVNI`, `BIC`) -/

theorem evalPure_movi2d_zero (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 28#5 0#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd 0#128) := rfl

theorem evalPure_movi16b_0x55 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 0#4 2#3 28#5 21#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd 0x55555555555555555555555555555555#128) := rfl

theorem evalPure_movi4s_0x10 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 0#4 0#3 0#5 16#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup4x32 0x10#32)) := rfl

theorem evalPure_movi4s_0x400 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true false 0#4 0#3 4#5 4#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup4x32 0x400#32)) := rfl

theorem evalPure_mvni4s_msl16_3 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 26#5 3#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup4x32 0xfffc0000#32)) := rfl

private theorem pack8_eq_dup64 (h16 : BitVec 16) :
    (h16 ++ h16 ++ h16 ++ h16) ++ (h16 ++ h16 ++ h16 ++ h16) = dup8x16 h16 := by
  apply ext_lane16; intro i; rw [lane16_dup8x16]
  induction i using fin8_cases <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane16; rw [BitVec.getLsbD_extractLsb']
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one,
      show (2 : Fin 8).val = 2 from rfl, show (3 : Fin 8).val = 3 from rfl,
      show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
      show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl,
      Nat.reduceMul, Nat.reduceAdd, hk, decide_true, Bool.true_and]
    repeat rw [BitVec.getLsbD_append]
    repeat (split_ifs <;> try omega)
    exact congrArg h16.getLsbD (by omega)
  )

private theorem not_dup64_eq_dup8_not (h16 : BitVec 16) :
    (~~~(h16 ++ h16 ++ h16 ++ h16)) ++ (~~~(h16 ++ h16 ++ h16 ++ h16)) = dup8x16 (~~~h16) := by
  have hcat : ∀ w : BitVec 64, (~~~w) ++ (~~~w) = ~~~(w ++ w) := by
    intro w; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_append]
    split_ifs with hlt
    · rw [BitVec.getLsbD_not, BitVec.getLsbD_not, BitVec.getLsbD_append]
      simp [hlt, hk]
    · rw [BitVec.getLsbD_not, BitVec.getLsbD_not, BitVec.getLsbD_append]
      simp [hlt, hk, show k - 64 < 64 by omega]
  have hdup : ~~~(dup8x16 h16) = dup8x16 (~~~h16) := by
    apply ext_lane16; intro i; rw [lane16_dup8x16]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hi := i.isLt
    unfold lane16
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, BitVec.getLsbD_not]
    have hbit : (dup8x16 h16).getLsbD (16 * i.val + k) = h16.getLsbD k := by
      have h1 := congrArg (fun v => v.getLsbD k) (lane16_dup8x16 h16 i)
      unfold lane16 at h1
      rw [BitVec.getLsbD_extractLsb'] at h1
      simpa [hk] using h1
    rw [hbit]
    simp [hk, show 16 * i.val + k < 128 by omega]
  rw [hcat, pack8_eq_dup64, hdup]

theorem evalPure_movi8h_16 (pc : BitVec 64) (op : Bool) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (c16 : BitVec 16)
    (hc : (if op then ~~~((immb ++ rn : BitVec 8).zeroExtend 16)
           else (immb ++ rn : BitVec 8).zeroExtend 16) = c16) :
    AtomSep.evalPureInstr? pc (.simdImmShift true op 0#4 immb 16#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup8x16 c16)) := by
  subst hc; cases op
  · dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?]
    simp (config := { decide := true }) only [↓reduceIte]
    refine some_writeVReg128_congr ?_
    rw [show ((BitVec.extractLsb' 1 1 (BitVec.extractLsb' 1 4 16#5)).toNat * 8) = 0 from rfl,
        BitVec.shiftLeft_zero]
    exact pack8_eq_dup64 _
  · dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?,
      Arm64.evalSimdModImmExt, Arm64.advSimdExpandImm]
    simp (config := { decide := true }) only [↓reduceIte]
    exact some_writeVReg128_congr (not_dup64_eq_dup8_not _)

theorem evalPure_movi8h_20 (pc : BitVec 64) (op : Bool) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (c16 : BitVec 16)
    (hc : (if op then ~~~(((immb ++ rn : BitVec 8).zeroExtend 16) <<< 8)
           else ((immb ++ rn : BitVec 8).zeroExtend 16) <<< 8) = c16) :
    AtomSep.evalPureInstr? pc (.simdImmShift true op 0#4 immb 20#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (dup8x16 c16)) := by
  subst hc; cases op
  · dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?,
      Arm64.evalSimdModImmExt, Arm64.advSimdExpandImm]
    simp (config := { decide := true }) only [↓reduceIte]
    exact some_writeVReg128_congr (pack8_eq_dup64 _)
  · dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdImmShiftPure?,
      Arm64.evalSimdModImmExt, Arm64.advSimdExpandImm]
    simp (config := { decide := true }) only [↓reduceIte]
    exact some_writeVReg128_congr (not_dup64_eq_dup8_not _)

theorem evalPure_bic8h_0x0c (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 18#5 12#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup8x16 0xfff3#16)) := rfl

theorem evalPure_bic8h_0x3c (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 1#3 18#5 28#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup8x16 0xffc3#16)) := rfl

theorem evalPure_bic8h_0xfc (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 7#3 18#5 28#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup8x16 0xff03#16)) := rfl

theorem evalPure_bic8h_0x0d_lsl8 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 22#5 13#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup8x16 0xf2ff#16)) := rfl

theorem evalPure_bic8h_0xf0_lsl8 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 7#3 22#5 16#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup8x16 0x0fff#16)) := rfl

theorem evalPure_bic8h_0xf8_lsl8 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 7#3 22#5 24#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup8x16 0x07ff#16)) := rfl

theorem evalPure_bic4s_0x1f (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 0#3 2#5 31#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup4x32 0xffffffe0#32)) := rfl

theorem evalPure_bic4s_0xf8_lsl24 (pc : BitVec 64) (rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift true true 0#4 7#3 14#5 24#5 rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rd &&& dup4x32 0x07ffffff#32)) := rfl

/-! ## 3. Comparisons, `FNEG.2D`, `REV64.4S`, `XTN.4H`, `SHRN.4H`, and `ADDV.8H` -/

theorem evalPure_simdCmhs8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true true 1#2 rm 7#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdCmhs8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  have h16 : (8 <<< (1#2 : BitVec 2).toNat) = 16 := rfl
  rw [h16, lane16_zipSimdLanes, lane16_simdCmhs8h]
  have hule : BitVec.ule ((lane16 (rb.readVReg128 rm) i).zeroExtend 128)
      ((lane16 (rb.readVReg128 rn) i).zeroExtend 128) =
      decide ((lane16 (rb.readVReg128 rm) i).toNat ≤ (lane16 (rb.readVReg128 rn) i).toNat) := by
    have hm := (lane16 (rb.readVReg128 rm) i).isLt
    have hn := (lane16 (rb.readVReg128 rn) i).isLt
    simp only [BitVec.ule, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : (lane16 (rb.readVReg128 rm) i).toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : (lane16 (rb.readVReg128 rn) i).toNat < 2 ^ 128)]
  rw [hule]
  by_cases hle : (lane16 (rb.readVReg128 rm) i).toNat ≤ (lane16 (rb.readVReg128 rn) i).toNat <;> simp [hle]

theorem evalPure_simdCmeqZero8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc true false 1#2 9#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdCmeqZero8h (rb.readVReg128 rn))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTwoRegMiscPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  have h16 : (8 <<< (1#2 : BitVec 2).toNat) = 16 := rfl
  rw [h16, lane16_mapSimdLanes, lane16_simdCmeqZero8h]
  have hz : ((lane16 (rb.readVReg128 rn) i).zeroExtend 128 == 0#128) =
      (lane16 (rb.readVReg128 rn) i == 0#16) := by
    cases h : (lane16 (rb.readVReg128 rn) i == 0#16)
    · simp only [beq_eq_false_iff_ne] at h ⊢
      intro hc; apply h
      have := congrArg (BitVec.truncate 16) hc
      simpa using this
    · simp only [beq_iff_eq] at h ⊢; simp [h]
  rw [hz]; cases (lane16 (rb.readVReg128 rn) i == 0#16) <;> rfl

theorem evalPure_simdCmltZero8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc true false 1#2 10#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdCmltZero8h (rb.readVReg128 rn))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTwoRegMiscPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane16; intro i
  have h16 : (8 <<< (1#2 : BitVec 2).toNat) = 16 := rfl
  rw [h16, lane16_mapSimdLanes, lane16_simdCmltZero8h]
  set x := lane16 (rb.readVReg128 rn) i
  have hmsb : (x.zeroExtend 128).getLsbD 15 = decide (x.toInt < 0) := by
    have h1 : (x.zeroExtend 128).getLsbD 15 = x.msb := by
      simp [BitVec.msb_eq_getLsbD_last, BitVec.zeroExtend]
    rw [h1, BitVec.msb_eq_toInt]
  by_cases hlt : x.toInt < 0
  · have hm : (x.zeroExtend 128).getLsbD 15 = true := by simpa [hlt] using hmsb
    rw [hm]; simp [hlt]
  · have hm : (x.zeroExtend 128).getLsbD 15 = false := by simpa [hlt] using hmsb
    rw [hm]; simp [hlt]

set_option linter.unusedSimpArgs false in
theorem evalPure_simdFneg2d (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc true true 3#2 15#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdFneg2d (rb.readVReg128 rn))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTwoRegMiscPure?,
    evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]
  dsimp only [AtomSep.liftSimdSatResult?]
  refine some_writeVReg128_congr ?_
  have hr : mapSimdLanes true 64 (rb.readVReg128 rn) (fun a => a ^^^ (1#128 <<< 63)) =
      (List.range 2).foldl (fun acc i =>
        acc ||| (((((rb.readVReg128 rn >>> (i * 64)) &&& 0xffffffffffffffff#128) ^^^ (1#128 <<< 63)) &&&
          0xffffffffffffffff#128) <<< (i * 64))) 0#128 := by
    dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [show (8 <<< (3#2 : BitVec 2).toNat) = 64 from rfl, hr, show List.range 2 = [0, 1] from rfl]
  simp only [List.foldl, Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or]
  have hb128 : ∀ m, (1#128 : BitVec 128).getLsbD m = decide (m = 0) := by
    intro m; rcases m with _ | m
    · decide
    · rw [BitVec.getLsbD_ofNat]
      have hdiv : 1 / 2 ^ (m + 1) = 0 :=
        Nat.div_eq_of_lt (by have := Nat.le_self_pow (by omega : m + 1 ≠ 0) 2; omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  have hb64 : ∀ m, (1#64 : BitVec 64).getLsbD m = decide (m = 0) := by
    intro m; rcases m with _ | m
    · decide
    · rw [BitVec.getLsbD_ofNat]
      have hdiv : 1 / 2 ^ (m + 1) = 0 :=
        Nat.div_eq_of_lt (by have := Nat.le_self_pow (by omega : m + 1 ≠ 0) 2; omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  apply ext_lane64
  · rw [lane64_simdFneg2d]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [lane64, Nat.mul_zero, Nat.zero_add,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, getLsbD_0xffffffffffffffff_128,
      hb128, hb64, hk, show k < 128 by omega, decide_true, Bool.true_and, Bool.and_true,
      Bool.not_true, Bool.false_and, Bool.or_false]
  · rw [lane64_simdFneg2d]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [lane64, Nat.mul_one,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      getLsbD_0xffffffffffffffff_128, hb128, hb64, hk,
      show 64 + k < 128 by omega, show k + 64 < 128 by omega,
      show ¬ (64 + k < 64) by omega, show ¬ (k + 64 < 64) by omega,
      show 64 + k - 64 = k by omega, show k + 64 - 64 = k by omega, show k < 128 by omega,
      decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
      Bool.not_false, Bool.false_or, Bool.or_false]

set_option linter.unusedSimpArgs false in
theorem evalPure_simdRev64_4s (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc true false 2#2 0#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdRev64_4s (rb.readVReg128 rn))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTwoRegMiscPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_; apply ext_lane32; intro i
  rw [lane32_simdRev64_4s]
  have hrng : List.range' ([0:64 / 8 <<< (2#2 : BitVec 2).toNat] : Std.Legacy.Range).start
      ([0:64 / 8 <<< (2#2 : BitVec 2).toNat] : Std.Legacy.Range).size
      ([0:64 / 8 <<< (2#2 : BitVec 2).toNat] : Std.Legacy.Range).step = [0, 1] := rfl
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', hrng,
    List.forIn_cons, List.forIn_nil, bind, pure, Id.run]
  induction i using fin4_cases <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    unfold lane32
    repeat rw [BitVec.getLsbD_extractLsb']
    rw [BitVec.getLsbD_append]
    simp [getLsbD_0xffffffff_64, hk,
      show k < 64 by omega, show 32 + k < 64 by omega,
      show ¬ (32 + k < 32) by omega, show ¬ (64 + k < 64) by omega,
      show ¬ (96 + k < 64) by omega, show 96 + k - 64 = 32 + k by omega,
      show 64 + (32 + k) = 96 + k by omega]
  )

theorem evalPure_simdXtn4h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdTwoRegMisc false false 1#2 18#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdXtn4h (rb.readVReg128 rn))) :=
  evalSimdTwoRegMiscPure?_xtn_4h pc rn rd rb

theorem evalPure_simdShrn4h_16 (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdImmShift false false 2#4 0#3 16#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdShrn4h16 (rb.readVReg128 rn))) :=
  evalSimdImmShiftPure?_shrn_4h_16 pc rn rd rb

theorem evalPure_simdAddv8h (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdAcrossLanes true false 1#2 27#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((simdAddv8h (rb.readVReg128 rn)).zeroExtend 128)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdAcrossLanesPure?]
  simp (config := { decide := true }) only [↓reduceIte]
  refine some_writeVReg128_congr ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  set v := rb.readVReg128 rn
  have hmask : ∀ x : BitVec 128, (x &&& ((1#128 <<< 16) - 1#128)) = (x.setWidth 16).zeroExtend 128 := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
    simp only [BitVec.getLsbD_and, mask16_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      hk, decide_true, Bool.true_and]
    by_cases hk16 : k < 16 <;> simp [hk16]
  change (((((((((0#128 + ((v >>> 0) &&& 0xffff#128)) + ((v >>> 16) &&& 0xffff#128)) +
      ((v >>> 32) &&& 0xffff#128)) + ((v >>> 48) &&& 0xffff#128)) +
      ((v >>> 64) &&& 0xffff#128)) + ((v >>> 80) &&& 0xffff#128)) +
      ((v >>> 96) &&& 0xffff#128)) + ((v >>> 112) &&& 0xffff#128)) &&&
      ((1#128 <<< 16) - 1#128)) = _
  rw [hmask]; congr 1
  have hl0 := shr_and16_eq_zext v 0; have hl1 := shr_and16_eq_zext v 1
  have hl2 := shr_and16_eq_zext v 2; have hl3 := shr_and16_eq_zext v 3
  have hl4 := shr_and16_eq_zext v 4; have hl5 := shr_and16_eq_zext v 5
  have hl6 := shr_and16_eq_zext v 6; have hl7 := shr_and16_eq_zext v 7
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 8).val = 2 from rfl,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl, Nat.reduceMul] at hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
  rw [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, BitVec.zero_add]
  apply BitVec.eq_of_toNat_eq
  unfold simdAddv8h
  have h0 := (lane16 v 0).isLt; have h1 := (lane16 v 1).isLt
  have h2 := (lane16 v 2).isLt; have h3 := (lane16 v 3).isLt
  have h4 := (lane16 v 4).isLt; have h5 := (lane16 v 5).isLt
  have h6 := (lane16 v 6).isLt; have h7 := (lane16 v 7).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend]
  omega

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Simd
