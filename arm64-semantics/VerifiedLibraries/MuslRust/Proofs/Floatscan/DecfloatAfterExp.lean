/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.ScanFloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatShift
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Musl `decfloat` Post-Exponent Dispatch Machine Proof (`+0afc..+0c24`, `+026c..+03f0`)

Verifies `+0afc..+0c24` and `+026c..+03f0` of `decfloatAtom`:
- zero fast path (`+026c..+027c`)
- small exact integer fast path (`+02a4..+02c8`)
- overflow/underflow `ERANGE` fast paths (`+02cc..+0330`)
- trailing partial-limb padding (`+0b4c..+0c08`, `decfloatPadPartial`)
- small exact decimal fast paths (`+0334..+03f0`, `rp2 = 9`, `rp2 ≤ 8`, `10 ≤ rp2 ≤ 17`)
- general fallback into `decfloat_strip_align_c28_ok` (`+0c28`).
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-- Persistent code + rodata context for `+0afc..+0c24`, `+026c..+03f0` and downstream stages. -/
@[expose] public def decfloatAfterExpCode (pl : LinkPlacement) : SepProp :=
  decfloatStripCode pl ∗ decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
  RODataAtomLoaded floatscan_cst16_off0Atom pl ∗ RODataAtomLoaded floatscan_cst16_off10Atom pl ∗
  RODataAtomLoaded p10s_4036Atom pl

public instance instSepPersistentDecfloatAfterExpCode (pl : LinkPlacement) :
    SepPersistent (decfloatAfterExpCode pl) := by
  unfold decfloatAfterExpCode; infer_instance

/-- Pure post-exponent result (`retVal`, `errnoOpt`) matching `decfloatPure` lines 511–553 verbatim. -/
@[expose] public def decfloatAfterExpVal (ops : F128Ops) (st : DecParseState)
    (bits emin sign : BitVec 32) (rp2 : BitVec 64) : BitVec 128 × Option (BitVec 32) :=
  let x0 := st.arr.getD 0 0#32
  if x0 = 0#32 then
    (f128SignMulF64 sign 0#64, none)
  else if st.l = rp2 ∧ st.l.toInt ≤ 9 ∧ (30 < bits.toInt ∨ (x0 >>> bits.toNat) = 0#32) then
    (ops.mulFn (f128OfInt32 sign) (f128OfUInt32 x0), none)
  else
    let signF := f128OfInt32 sign
    let maxRp : Int := -(emin.toInt.tdiv 2)
    if maxRp < rp2.toInt then
      (ops.mulFn (ops.mulFn signF f128LdblMax) f128LdblMax, some 34#32)
    else if rp2.toInt < emin.toInt - 226 then
      (ops.mulFn (ops.mulFn signF f128LdblMin) f128LdblMin, some 34#32)
    else
      let (arrP, kP) := decfloatPadPartial st.arr st.k st.j
      let rp32 := BitVec.truncate 32 rp2
      let minRp8 := if rp32.toInt ≤ 8 then rp32.toInt else 8
      let canSmall :=
        st.lastrp.toInt ≤ minRp8 ∧ rp2.toInt ≤ 17 ∧
        (rp32.toInt ≤ 9 ∨
          let sh := bits.toInt - 3 * (rp32.toInt - 9)
          30 < sh ∨ (arrP.getD 0 0#32 >>> sh.toNat) = 0#32)
      if canSmall then
        let x0P := arrP.getD 0 0#32
        let rv :=
          if rp2 = 9#64 then ops.mulFn (f128OfUInt32 x0P) signF
          else if rp32.toInt ≤ 8 then
            ops.divFn (ops.mulFn (f128OfUInt32 x0P) signF)
              (f128OfInt32 (decfloatP10s (8 - rp32.toInt).toNat))
          else
            ops.mulFn (f128OfInt32 (decfloatP10s (rp32.toInt - 10).toNat))
              (ops.mulFn (f128OfUInt32 x0P) signF)
        (rv, none)
      else
        decfloatStripAlignVal ops arrP kP bits emin sign rp2

private theorem decfloatAtom_id_eq : (⟨"floatscan", 4⟩ : AtomId) = decfloatAtom.id := rfl

private theorem decfloatPl_b28 {pl : LinkPlacement} (hPl : DecfloatPlacement pl) :
    pl.veneerAt decfloatAtom.id 0xb28 = none := by
  exact hPl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem slot4_uninit12_to_16 (addr : BitVec 64) (v : BitVec 32) :
    ptsTo addr .full (leBytes32 v) ∗ ptsToUninit (addr + 4#64) 12 ⊢ |==> ptsToUninit addr 16 := by
  have h1 : ptsTo addr .full (leBytes32 v) ⊢ |==> ptsToUninit addr 4 :=
    stackFrame_ptsTo_to_uninit_len (addr := addr) (bs := leBytes32 v) (len := 4) (by simp [leBytes32])
  have h2 := ptsToUninit_split addr 4 12 (by decide)
  have h3 : addr + BitVec.ofNat 64 4 = addr + 4#64 := rfl
  rw [h3] at h2
  refine Entails.trans (sepConj_mono h1 (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (Entails.of_eq h2.symm)

private theorem ptsToWords32_to_uninit8192 (base : BitVec 64) (arr : List (BitVec 32)) (hlen : arr.length = 2048) :
    ptsToWords32 base arr ⊢ |==> ptsToUninit base 8192 := by
  have h := ptsToWords32_to_uninit (base := base) arr
  rw [hlen] at h
  exact h

private theorem ptsTo128_to_uninit16 (addr : BitVec 64) (v : BitVec 128) :
    ptsTo addr .full (leBytes128 v) ⊢ |==> ptsToUninit addr 16 :=
  stackFrame_ptsTo_to_uninit_len (addr := addr) (bs := leBytes128 v) (len := 16) (by simp [leBytes128])

private theorem condGT_sub_eq {w : Nat} [NeZero w] (a b : BitVec w) :
    ConditionHolds CondCode.GT (subPState a b) = decide (b.toInt < a.toInt) := by
  rw [conditionHolds_GT_subPState]
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, decide_eq_true_eq]

private theorem condLE_sub_eq {w : Nat} [NeZero w] (a b : BitVec w) :
    ConditionHolds CondCode.LE (subPState a b) = decide (a.toInt ≤ b.toInt) := by
  rw [conditionHolds_LE_subPState]
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.sle_iff_toInt_le, decide_eq_true_eq]

private theorem condLT_sub_eq {w : Nat} [NeZero w] (a b : BitVec w) :
    ConditionHolds CondCode.LT (subPState a b) = decide (a.toInt < b.toInt) := by
  rw [conditionHolds_LT_subPState]
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, decide_eq_true_eq]

private theorem cond_gt_ccmp_eq_9 (l rp2 : BitVec 64) :
    ConditionHolds CondCode.GT
      (if (l == rp2) = true then subPState l 9#64 else PState.ofBits4 0#4) =
    !(decide (l = rp2 ∧ l.toInt ≤ 9)) := by
  by_cases hEq : l = rp2
  · simp only [hEq, beq_self_eq_true, ↓reduceIte, true_and]
    rw [condGT_sub_eq]
    have h9 : (9#64 : BitVec 64).toInt = 9 := by decide
    rw [h9]
    by_cases hle : rp2.toInt ≤ 9
    · simp [hle, show ¬ (9 < rp2.toInt) by omega]
    · simp [hle, show 9 < rp2.toInt by omega]
  · have hne : (l == rp2) = false := beq_eq_false_iff_ne.mpr hEq
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hEq, false_and, decide_false, Bool.not_false]
    decide

private theorem cond_le_ccmp_le_17 (lastrp minRp8 : BitVec 32) (rp2 : BitVec 64) :
    ConditionHolds CondCode.LE
      (if lastrp.sle minRp8 = true then subPState rp2 17#64
       else PState.ofBits4 0#4) =
    decide (lastrp.toInt ≤ minRp8.toInt ∧ rp2.toInt ≤ 17) := by
  by_cases h1 : lastrp.toInt ≤ minRp8.toInt
  · have hs : lastrp.sle minRp8 = true := BitVec.sle_iff_toInt_le.mpr h1
    simp only [hs, h1, ↓reduceIte, true_and]
    rw [condLE_sub_eq]
    have h17 : (17#64 : BitVec 64).toInt = 17 := by decide
    rw [h17]
  · have hs : lastrp.sle minRp8 = false := by
      cases h : lastrp.sle minRp8
      · rfl
      · exact absurd (BitVec.sle_iff_toInt_le.mp h) h1
    simp only [hs, h1, Bool.false_eq_true, ↓reduceIte, false_and]
    decide

private theorem sh_shift_eq (x0 bits : BitVec 32) (hlo : 24 ≤ bits.toInt) (hhi : bits.toInt ≤ 30) :
    x0 >>> (bits.toNat % 32) = x0 >>> bits.toNat := by
  have h1 : bits.toNat < 32 := by
    rw [BitVec.toInt_eq_toNat_cond] at hlo hhi
    split at hlo <;> omega
  rw [Nat.mod_eq_of_lt h1]

private theorem pad_mul10_eq (w : BitVec 32) :
    BitVec.truncate 32
      (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (w + w <<< 2) <<< 1))
      else
        BitVec.zeroExtend 64
          (BitVec.truncate 32
            ((BitVec.zeroExtend 64 (w + w <<< 2) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 31 - 1)) <<< 1))) =
    w * 10#32 := by
  have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := by decide
  simp only [hcond, ↓reduceIte]
  bv_omega

private theorem pad_mul_const_eq (w : BitVec 32) (c : BitVec 64) :
    BitVec.truncate 32 0#64 + w * BitVec.truncate 32 c = w * BitVec.truncate 32 c := by
  bv_omega

private theorem pad_mul_j2_eq (w : BitVec 32) :
    BitVec.truncate 32
      (if (2#32 + BitVec.truncate 32 6#64 == BitVec.truncate 32 7#64) = true then
        BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64 +
            w * BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 57600#64) &&& 18446744069414649855#64 ||| 99942400#64))
      else
        BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64 +
            w * BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 38528#64) &&& 18446744069414649855#64 ||| 9961472#64))) =
    w * decfloatP10s (8 - 2) := by
  have hcond : (2#32 + BitVec.truncate 32 6#64 == BitVec.truncate 32 7#64) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  have hc : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 38528#64) &&& 18446744069414649855#64 ||| 9961472#64) = 10000000#32 := by
    decide
  rw [hc]
  simp only [decfloatP10s]
  bv_omega

private theorem pad_mul_j1_eq (w : BitVec 32) :
    BitVec.truncate 32
      (if (1#32 + BitVec.truncate 32 6#64 == BitVec.truncate 32 7#64) = true then
        BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64 +
            w * BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 57600#64) &&& 18446744069414649855#64 ||| 99942400#64))
      else
        BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64 +
            w * BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 38528#64) &&& 18446744069414649855#64 ||| 9961472#64))) =
    w * decfloatP10s (8 - 1) := by
  have hcond : (1#32 + BitVec.truncate 32 6#64 == BitVec.truncate 32 7#64) = true := by decide
  simp only [hcond, ↓reduceIte]
  have hc : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 57600#64) &&& 18446744069414649855#64 ||| 99942400#64) = 100000000#32 := by
    decide
  rw [hc]
  simp only [decfloatP10s]
  bv_omega

private theorem ext64_zext128 (x : BitVec 64) :
    BitVec.extractLsb' 0 64 (BitVec.zeroExtend 128 x) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.zeroExtend, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  have h128 : x.toNat < 2 ^ 128 := by omega
  rw [Nat.mod_eq_of_lt h128, Nat.mod_eq_of_lt hlt]

private theorem evalFp2Op64_mul_eq (a b : BitVec 64) :
    evalFp2Op64 0#4 a b = fpMul64 a b := rfl

private theorem sp_addr_add_b0 (sp0 : BitVec 64) : sp0 - 0x20b0#64 + 0xb0#64 = sp0 - 0x2000#64 := by bv_omega
private theorem sp_addr_add_60 (sp0 : BitVec 64) : sp0 - 0x20b0#64 + 0x60#64 = sp0 - 0x2050#64 := by bv_omega
private theorem sp_addr_add_70 (sp0 : BitVec 64) : sp0 - 0x20b0#64 + 0x70#64 = sp0 - 0x2040#64 := by bv_omega
private theorem sp_addr_add_80 (sp0 : BitVec 64) : sp0 - 0x20b0#64 + 0x80#64 = sp0 - 0x2030#64 := by bv_omega

private theorem sub_226_sxtw_toInt (emin : BitVec 32) (hlo : -17000 ≤ emin.toInt) (hhi : emin.toInt ≤ 0) :
    (BitVec.signExtend 64 (emin - BitVec.truncate 32 0xe2#64)).toInt = emin.toInt - 226 := by
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_sub]
  have h226 : (BitVec.truncate 32 0xe2#64 : BitVec 32).toInt = 226 := by decide
  rw [h226, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem neg_tdiv2_sxtw_toInt (emin : BitVec 32) (hlo : -17000 ≤ emin.toInt) (hhi : emin.toInt ≤ 0) :
    (BitVec.signExtend 64 (BitVec.truncate 32 0#64 - (emin + (emin >>> 31)).sshiftRight 1)).toInt = -(emin.toInt.tdiv 2) := by
  have h1 := decfloat_neg_tdiv2_eq emin hlo hhi
  change (BitVec.signExtend 64 (0#32 - (emin + (emin >>> 31)).sshiftRight 1)).toInt = -(emin.toInt.tdiv 2)
  rw [BitVec.toInt_signExtend_of_le (by omega), h1]

private theorem trunc32_toInt_range (rp2 : BitVec 64) (hlo : -17226 ≤ rp2.toInt) (hhi : rp2.toInt ≤ 8500) :
    (BitVec.truncate 32 rp2).toInt = rp2.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at hlo hhi ⊢
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.truncate, BitVec.toNat_setWidth]
  by_cases hneg : 2 * rp2.toNat < 2 ^ 64
  · simp only [hneg, ↓reduceIte] at hlo hhi ⊢
    rw [Nat.mod_eq_of_lt (by omega : rp2.toNat < 2 ^ 32)]
    have hlt32 : 2 * rp2.toNat < 2 ^ 32 := by omega
    simp only [hlt32, ↓reduceIte]
  · simp only [hneg, ↓reduceIte] at hlo hhi ⊢
    have hge : 2 ^ 64 - 17226 ≤ rp2.toNat := by omega
    have hlt : rp2.toNat < 2 ^ 64 := rp2.isLt
    have hmod : rp2.toNat % 2 ^ 32 = rp2.toNat - (2 ^ 64 - 2 ^ 32) := by
      have hdecomp : rp2.toNat = (rp2.toNat - (2 ^ 64 - 2 ^ 32)) + (2 ^ 32 - 1) * 2 ^ 32 := by omega
      conv => lhs; rw [hdecomp]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hnotlt : ¬ (2 * (rp2.toNat - (2 ^ 64 - 2 ^ 32)) < 2 ^ 32) := by omega
    simp only [hnotlt, ↓reduceIte]; omega

private theorem canSmall_sh_calc (bits rp32 : BitVec 32)
    (hbLo : 24 ≤ bits.toInt) (hbHi : bits.toInt ≤ 113)
    (hrLo : 10 ≤ rp32.toInt) (hrHi : rp32.toInt ≤ 17) :
    let d := rp32 - BitVec.truncate 32 9#64
    let w := (d - (d <<< 2)) + bits
    w.toInt = bits.toInt - 3 * (rp32.toInt - 9) ∧
    w.toNat = (bits.toInt - 3 * (rp32.toInt - 9)).toNat := by
  intro d w
  have hbNat : (bits.toNat : Int) = bits.toInt := by
    rw [BitVec.toInt_eq_toNat_cond] at hbLo hbHi ⊢
    split at hbLo <;> simp_all <;> omega
  have hrNat : (rp32.toNat : Int) = rp32.toInt := by
    rw [BitVec.toInt_eq_toNat_cond] at hrLo hrHi ⊢
    split at hrLo <;> simp_all <;> omega
  have hdNat : d.toNat = rp32.toNat - 9 := by
    change (rp32 - 9#32).toNat = rp32.toNat - 9
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hdShl : (d <<< 2).toNat = 4 * d.toNat := by
    rw [BitVec.toNat_shiftLeft]; omega
  have hwNat : w.toNat = bits.toNat - 3 * (rp32.toNat - 9) := by
    change ((d - (d <<< 2)) + bits).toNat = bits.toNat - 3 * (rp32.toNat - 9)
    rw [BitVec.toNat_add, BitVec.toNat_sub, hdShl, hdNat]
    omega
  have hwInt : w.toInt = bits.toInt - 3 * (rp32.toInt - 9) := by
    rw [BitVec.toInt_eq_toNat_cond, hwNat]
    have hlt : 2 * (bits.toNat - 3 * (rp32.toNat - 9)) < 2 ^ 32 := by omega
    simp only [hlt, ↓reduceIte]; omega
  exact ⟨hwInt, by omega⟩

private theorem canSmall_sub10_idx (rp32 : BitVec 32) (hrLo : 10 ≤ rp32.toInt) (hrHi : rp32.toInt ≤ 17) :
    rp32 - BitVec.truncate 32 10#64 = BitVec.ofNat 32 (rp32.toInt - 10).toNat := by
  have hrNat : (rp32.toNat : Int) = rp32.toInt := by
    rw [BitVec.toInt_eq_toNat_cond] at hrLo hrHi ⊢
    split at hrLo <;> simp_all <;> omega
  apply BitVec.eq_of_toNat_eq
  change (rp32 - 10#32).toNat = (BitVec.ofNat 32 (rp32.toInt - 10).toNat).toNat
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

private theorem canSmall_8sub_idx (rp32 : BitVec 32) (hrLo : 1 ≤ rp32.toInt) (hrHi : rp32.toInt ≤ 8) :
    8#32 - rp32 = BitVec.ofNat 32 (8 - rp32.toInt).toNat := by
  have hrNat : (rp32.toNat : Int) = rp32.toInt := by
    rw [BitVec.toInt_eq_toNat_cond] at hrLo hrHi ⊢
    split at hrLo <;> simp_all <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

private theorem mov_v1_v0 (v : BitVec 128) : v ||| v = v := BitVec.or_self

private theorem trunc32_orr_zero (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x) = x := by
  change BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 x) = x
  rw [BitVec.zero_or]
  exact trunc32_zext64 x

private theorem neg_tdiv2_le_8500 (e : Int) (hlo : -17000 ≤ e) (hhi : e ≤ 0) :
    -(e.tdiv 2) ≤ 8500 := by
  cases e with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast] at hhi
    have hn : n = 0 := by omega
    subst hn; decide
  | negSucc n =>
    change -(-(((n + 1) / 2 : Nat) : Int)) ≤ 8500
    omega

/-- Standalone 4-atom machine proof of `decfloatPadPartial` (`+0b4c..+0c08` -> `+0c0c`). -/
private theorem decfloat_pad_partial_b4c_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (arr : List (BitVec 32)) (k j : Nat) (emin lastrp : BitVec 32) (rp2 : BitVec 64)
    (rb0 rbE : MachineRegs) (RFrame : SepProp) (Q : BitVec 64 → SepProp)
    (hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64)
    (hlen : arr.length = 2048) (hk : k ≤ 2045) (hj : j ≤ 8) (hkFull : k = 2045 → j = 0)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw23E : BitVec.truncate 32 rbE.x23 = lastrp)
    (hw25E : BitVec.truncate 32 rbE.x25 = BitVec.ofNat 32 k)
    (hw27E : BitVec.truncate 32 rbE.x27 = BitVec.ofNat 32 j)
    (hx28E : rbE.x28 = rp2)
    (hSimdE : CalleeSavedSimd rb0 rbE)
    (arrP : List (BitVec 32)) (kP : Nat)
    (hPadEq : decfloatPadPartial arr k j = (arrP, kP))
    (hCont : ∀ rbC : MachineRegs,
      rbC.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rbC.x19 = emin →
      BitVec.truncate 32 rbC.x23 = lastrp →
      BitVec.truncate 32 rbC.x25 = BitVec.ofNat 32 kP →
      rbC.x28 = rp2 →
      CalleeSavedSimd rb0 rbC →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0xc0c#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbC ∗
          ptsToWords32 (rb0.sp - 0x2000#64) arrP ∗ RFrame) Q) :
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0xb4c#64)
      (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbE ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arr ∗ RFrame) Q := by
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspE
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  by_cases hj0 : j = 0
  · subst hj0
    unfold decfloatPadPartial at hPadEq; simp only [↓reduceIte, Prod.mk.injEq] at hPadEq
    rcases hPadEq with ⟨rfl, rfl⟩
    sym_branch hZ
    · sym_bind_regs rbC
      exact Reaches.mono_pre (by sep_perm)
        (hCont rbC rfl hw19E hw23E hw25E hx28E (calleeSavedSimd_of_eq hSimdE))
    · rw [hw27E] at hZ; simp at hZ
  · have hkLt : k ≤ 2044 := by
      by_cases hkEq : k = 2045
      · exact absurd (hkFull hkEq) hj0
      · omega
    unfold decfloatPadPartial at hPadEq
    simp only [hj0, hj, ↓reduceIte, Prod.mk.injEq] at hPadEq
    rcases hPadEq with ⟨rfl, rfl⟩
    -- `+0b4c`: `cbz w27, 0xc0c` not taken (`j ≠ 0`)
    sym_branch hZ
    · rw [hw27E] at hZ
      have h1 : BitVec.ofNat 32 j = 0#32 := by simpa using hZ
      have := congrArg BitVec.toNat h1; simp at this; omega
    · -- `+0b50..+0b54`: `cmp w27, #8; b.gt 0xc08` not taken (`j ≤ 8`)
      sym_steps 1
      rw [hw27E]
      sym_branch hGt8
      · exfalso
        have h1 := BitVec.slt_iff_toInt_lt.mp hGt8
        have hjI : (BitVec.ofNat 32 j).toInt = (j : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
        have h8 : (BitVec.truncate 32 8#64 : BitVec 32).toInt = 8 := by decide
        omega
      · -- `+0b58..+0b5c`: `sxtw x1, w25; add x22, sp, #0xb0`
        sym_steps 2
        rw [sp_addr_add_b0 rb0.sp, sxtw_raw_eq rbE.x25 k (by omega) hw25E]
        sep_apply (ptsTo_focus_u32_ring k hlen hArrBd)
        sym_open_inv as ⟨Rk, hRestK⟩
        have hkMod : k % 2048 = k := Nat.mod_eq_of_lt (by omega)
        rw [hkMod] at hRestK ⊢
        unfold ringGet
        rw [hkMod, ← ofNat64_lsl2 k]
        -- `+0b60..+0b6c`: load `w0 = arr[k]`, store `w0 * 10`
        sym_steps 4
        have hFinish : ∀ (rbF : MachineRegs),
            rbF.sp = rb0.sp - 0x20b0#64 →
            BitVec.truncate 32 rbF.x19 = emin →
            BitVec.truncate 32 rbF.x23 = lastrp →
            BitVec.truncate 32 rbF.x25 = BitVec.ofNat 32 k →
            rbF.x28 = rp2 →
            CalleeSavedSimd rb0 rbF →
            Reaches onExit (pl.atomAddr decfloatAtom.id + 0xc08#64)
              (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbF ∗
                ptsTo (rb0.sp - 0x2000#64 + BitVec.ofNat 64 k <<< 2) .full
                  (leBytes32 (arr.getD k 0#32 * decfloatP10s (8 - j))) ∗ Rk ∗ RFrame) Q := by
          intro rbF hspF hw19F hw23F hw25F hx28F hSimdF
          have hrbF : rbF = { rbF with sp := rb0.sp - 0x20b0#64 } := by
            cases rbF; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspF
          sep_apply (Entails.of_eq (congrArg regsOwn hrbF))
          rw [ofNat64_lsl2 k]
          sep_apply (hRestK (arr.getD k 0#32 * decfloatP10s (8 - j)))
          rw [ringSet, hkMod]
          sym_steps 1
          sym_bind_regs rbC
          exact Reaches.mono_pre (by sep_perm)
            (hCont rbC rfl hw19F hw23F
              (by dsimp only [rbC]; rw [trunc32_zext64, hw25F]; exact ofNat32_add_one_t k)
              hx28F (calleeSavedSimd_of_eq hSimdF))
        have hjCases : j = 8 ∨ j = 7 ∨ j = 6 ∨ j = 5 ∨ j = 4 ∨ j = 3 ∨ j = 2 ∨ j = 1 := by omega
        rcases hjCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- j = 8 (`* 10`)
          sym_steps 1
          rw [pad_mul10_eq]
          sym_bind_regs rbF
          exact Reaches.mono_pre (by sep_perm)
            (hFinish rbF rfl hw19E hw23E hw25E hx28E (calleeSavedSimd_of_eq hSimdE))
        · -- j = 7 (`* 100`)
          sym_steps 6
          rw [hw27E]
          sym_steps 1
          rw [pad_mul_const_eq]
          sym_bind_regs rbF
          exact Reaches.mono_pre (by sep_perm)
            (hFinish rbF rfl hw19E hw23E hw25E hx28E (calleeSavedSimd_of_eq hSimdE))
        · -- j = 6 (`* 1000`)
          sym_steps 5; rw [hw27E]; sym_steps 5; rw [hw27E]; sym_steps 1
          rw [pad_mul_const_eq]
          sym_bind_regs rbF
          exact Reaches.mono_pre (by sep_perm)
            (hFinish rbF rfl hw19E hw23E hw25E hx28E (calleeSavedSimd_of_eq hSimdE))
        · -- j = 5 (`* 10000`)
          sym_steps 5; rw [hw27E]; sym_steps 5; rw [hw27E]; sym_steps 5; rw [hw27E]; sym_steps 1
          rw [pad_mul_const_eq]
          sym_bind_regs rbF
          exact Reaches.mono_pre (by sep_perm)
            (hFinish rbF rfl hw19E hw23E hw25E hx28E (calleeSavedSimd_of_eq hSimdE))
        · -- j = 4 (`* 100000`)
          sym_steps 5; rw [hw27E]; sym_steps 5; rw [hw27E]; sym_steps 5; rw [hw27E]
          sym_steps 6; rw [hw27E]; sym_steps 1
          rw [pad_mul_const_eq]
          sym_bind_regs rbF
          exact Reaches.mono_pre (by sep_perm)
            (hFinish rbF rfl hw19E hw23E hw25E hx28E (calleeSavedSimd_of_eq hSimdE))
        · -- j = 3 (`* 1000000`)
          sym_steps 5; rw [hw27E]; sym_steps 5; rw [hw27E]; sym_steps 5; rw [hw27E]
          sym_steps 6; rw [hw27E]; sym_steps 7; rw [hw27E]; sym_steps 1
          rw [pad_mul_const_eq]
          sym_bind_regs rbF
          exact Reaches.mono_pre (by sep_perm)
            (hFinish rbF rfl hw19E hw23E hw25E hx28E (calleeSavedSimd_of_eq hSimdE))
        · -- j = 2 (`* 10000000`)
          sym_steps 5; rw [hw27E]; sym_steps 5; rw [hw27E]; sym_steps 5; rw [hw27E]
          sym_steps 6; rw [hw27E]; sym_steps 7; rw [hw27E]; sym_steps 10
          rw [pad_mul_j2_eq]
          sym_bind_regs rbF
          exact Reaches.mono_pre (by sep_perm)
            (hFinish rbF rfl hw19E hw23E hw25E hx28E (calleeSavedSimd_of_eq hSimdE))
        · -- j = 1 (`* 100000000`)
          sym_steps 5; rw [hw27E]; sym_steps 5; rw [hw27E]; sym_steps 5; rw [hw27E]
          sym_steps 6; rw [hw27E]; sym_steps 7; rw [hw27E]; sym_steps 10
          rw [pad_mul_j1_eq]
          sym_bind_regs rbF
          exact Reaches.mono_pre (by sep_perm)
            (hFinish rbF rfl hw19E hw23E hw25E hx28E (calleeSavedSimd_of_eq hSimdE))

/-- Opaque postcondition wrapper for `decfloat_strip_align_c28_ok`. -/
private def dfStripPost (ops : F128Ops) (arrP : List (BitVec 32)) (kP : Nat)
    (bits emin sign : BitVec 32) (rp2 : BitVec 64) (oldErrno : BitVec 32)
    (tp : BitVec 64) (rb0 : MachineRegs) (cap : Nat) (RPost : SepProp) (pc' : BitVec 64) : SepProp :=
  let (rv, eo) := decfloatStripAlignVal ops arrP kP bits emin sign rp2
  ⌜pc' = rb0.x30⌝ ∗
  sepExists fun rb' =>
    ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp cap ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost

private theorem decfloat_strip_align_c28_post (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arrP : List (BitVec 32)) (kP : Nat)
    (bits emin sign : BitVec 32) (rp2 : BitVec 64) (oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hLenP : arrP.length = 2048) (hkP1 : 1 ≤ kP) (hkPMax : kP ≤ 2045)
    (hNz0 : arrP.getD 0 0#32 ≠ 0#32)
    (hLimbsP : ∀ i < kP, (arrP.getD i 0#32).toNat < 10 ^ 9)
    (hRpLo : -17226 ≤ rp2.toInt) (hRpHi : rp2.toInt ≤ 8500)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw24E : BitVec.truncate 32 rbE.x24 = BitVec.truncate 32 rp2)
    (hw25E : BitVec.truncate 32 rbE.x25 = BitVec.ofNat 32 kP)
    (hx28E : rbE.x28 = rp2)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0xc28#64)
      (decfloatStripCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arrP ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      (dfStripPost ops arrP kP bits emin sign rp2 oldErrno tp rb0 cap RPost) := by
  have hS := decfloat_strip_align_c28_ok onExit pl hPl C tp arrP kP bits emin sign rp2 oldErrno rb0 rbE cap RPost
    hsp0 hsp_le hCap hLenP hkP1 hkPMax hNz0 hLimbsP hRpLo hRpHi hspE hw19E hw24E hw25E hx28E hSimd
  unfold decfloatAddr at hS; rw [decfloatAtom_id_eq] at hS
  exact hS

/-- Small exact decimal fast path (`+0334..+03f0`) with fallback to `+0c28`. -/
private theorem decfloat_after_exp_small_334_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (arrP : List (BitVec 32)) (kP : Nat)
    (bits emin sign : BitVec 32) (rp2 : BitVec 64) (oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hBits : 24 ≤ bits.toInt ∧ bits.toInt ≤ 113)
    (hLenP : arrP.length = 2048) (hkP1 : 1 ≤ kP) (hkPMax : kP ≤ 2045)
    (hNz0 : arrP.getD 0 0#32 ≠ 0#32)
    (hLimbsP : ∀ i < kP, (arrP.getD i 0#32).toNat < 10 ^ 9)
    (hRpLo : 1 ≤ rp2.toInt) (hRpHi : rp2.toInt ≤ 17)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw22E : BitVec.truncate 32 rbE.x22 = 8#32)
    (hw24E : BitVec.truncate 32 rbE.x24 = BitVec.truncate 32 rp2)
    (hw25E : BitVec.truncate 32 rbE.x25 = BitVec.ofNat 32 kP)
    (hx28E : rbE.x28 = rp2)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    let rp32 := BitVec.truncate 32 rp2
    let x0P := arrP.getD 0 0#32
    let signF := f128OfInt32 sign
    let sh := bits.toInt - 3 * (rp32.toInt - 9)
    let isSmall := rp32.toInt ≤ 9 ∨ 30 < sh ∨ (x0P >>> sh.toNat) = 0#32
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x334#64)
      (decfloatStripCode pl ∗ decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
        decfloatRoundRodata pl ∗ ptsTo (pl.atomAddr p10s_4036Atom.id) .discarded decfloatP10sBytes ∗
        C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 signF) ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) arrP ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      (if isSmall then
        let rv :=
          if rp2 = 9#64 then ops.mulFn (f128OfUInt32 x0P) signF
          else if rp32.toInt ≤ 8 then
            ops.divFn (ops.mulFn (f128OfUInt32 x0P) signF)
              (f128OfInt32 (decfloatP10s (8 - rp32.toInt).toNat))
          else
            ops.mulFn (f128OfInt32 (decfloatP10s (rp32.toInt - 10).toNat))
              (ops.mulFn (f128OfUInt32 x0P) signF)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp cap ∗
            tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost
      else dfStripPost ops arrP kP bits emin sign rp2 oldErrno tp rb0 cap RPost) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h378, h384, h38c, h39c, h3a8, h3b0, h3bc, h3c8, h3dc, h3ec, _⟩ := hPl
  rw [decfloatAtom_id_eq] at h378 h384 h38c h39c h3a8 h3b0 h3bc h3c8 h3dc h3ec
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  have hSpAlign : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hCapMul : (f128BinOpSpec ops.mulFn mulStk).stackNeed ≤ cap - 0x20b0 := by
    unfold decfloatStackNeed decfloatCalleeStk at hCap; simp [f128BinOpSpec]; omega
  have hCapDiv : (f128BinOpSpec ops.divFn divStk).stackNeed ≤ cap - 0x20b0 := by
    unfold decfloatStackNeed decfloatCalleeStk at hCap; simp [f128BinOpSpec]; omega
  have hCapSi : floatsitfSpec.stackNeed ≤ cap - 0x20b0 := by
    unfold decfloatStackNeed decfloatCalleeStk at hCap; simp [floatsitfSpec]; omega
  have hCapUn : floatunsitfSpec.stackNeed ≤ cap - 0x20b0 := by
    unfold decfloatStackNeed decfloatCalleeStk at hCap; simp [floatunsitfSpec]; omega
  have hRp32Int : (BitVec.truncate 32 rp2).toInt = rp2.toInt := trunc32_toInt_range rp2 (by omega) (by omega)
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspE
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  -- `+0334`: `ldr w23, [sp, #0xb0]`
  sep_apply (ptsTo_focus_u32_ring 0 hLenP hArrBd)
  sym_open_inv as ⟨R0, hRest0⟩
  have h0Mod : (0 : Nat) % 2048 = 0 := rfl
  rw [h0Mod] at hRest0 ⊢
  rw [show rb0.sp - 0x2000#64 + BitVec.ofNat 64 (4 * 0) = rb0.sp - 0x20b0#64 + 0xb0#64 by bv_omega]
  sym_steps 1
  rw [show rb0.sp - 0x20b0#64 + 0xb0#64 = rb0.sp - 0x2000#64 + BitVec.ofNat 64 (4 * 0) by bv_omega]
  sep_apply (hRest0 (ringGet arrP 0))
  rw [ringSet_self_eq arrP hLenP 0]
  unfold ringGet; rw [h0Mod]
  -- `+0338..+033c`: `cmp x28, #9; b.eq 0x3a4`
  sym_steps 1
  rw [hx28E]
  sym_branch hEq9
  · have hrp9 : rp2 = 9#64 := by simpa using hEq9
    have hIsSmall : (BitVec.truncate 32 rp2).toInt ≤ 9 ∨
        30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ∨
        arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32 :=
      Or.inl (by rw [hRp32Int, hrp9]; decide)
    dsimp only; simp only [hIsSmall, ↓reduceIte]; simp only [hrp9, ↓reduceIte]
    -- `+03a4..+03b4`: `mov w0, w23; bl __floatunsitf; ldr q1, [sp, #0x80]; bl __multf3; b 0x280`
    sym_steps 1
    sym_call C.hex.hFloatUn
    have hSimd1 := CalleeSavedSimd.trans_cs hSimd hcs; clear hcs
    sym_open_inv as ⟨hRet1⟩
    rw [← sp_addr_add_80 rb0.sp]
    sym_steps 1
    rw [sp_addr_add_80 rb0.sp]
    sym_call C.hex.hMul
    have hSimd2 := CalleeSavedSimd.trans_cs hSimd1 hcs; clear hcs
    sym_open_inv as ⟨hRet2⟩
    sym_steps 1
    sym_bind_regs rbRet
    sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2050#64) sign)
    sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2040#64) bits)
    sym_bupd (ptsTo128_to_uninit16 (rb0.sp - 0x2030#64) (f128OfInt32 sign))
    sym_bupd (ptsToWords32_to_uninit8192 (rb0.sp - 0x2000#64) arrP hLenP)
    exact Reaches.mono_pre
      (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
      (decfloat_ret_280_ok onExit pl rb0 rbRet _ cap
        (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
        hsp0 hsp_le (by unfold decfloatStackNeed at hCap; omega) rfl
        (by dsimp only [rbRet]; rw [hRet2, hRet1]; simp only [trunc32_orr_zero])
        (calleeSavedSimd_of_eq hSimd2))
  · have hrpNe9 : rp2 ≠ 9#64 := by simpa using hEq9
    -- `+0340..+0344`: `cmp w28, #8; b.le 0x3b8`
    sym_steps 1
    sym_branch hLe8
    · have hrpLe8 : (BitVec.truncate 32 rp2).toInt ≤ 8 := by
        have h1 := BitVec.sle_iff_toInt_le.mp hLe8
        have h8 : (BitVec.truncate 32 8#64 : BitVec 32).toInt = 8 := by decide
        omega
      have hIsSmall : (BitVec.truncate 32 rp2).toInt ≤ 9 ∨
          30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ∨
          arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32 :=
        Or.inl (by omega)
      dsimp only; simp only [hIsSmall, hrpNe9, hrpLe8, ↓reduceIte]
      -- `+03b8..+03f0`: `__floatunsitf(x0P)`, `w22 = 8 - rp32`, `__multf3(fX0, signF)`, store `[sp+0x60]`,
      -- `p10 = p10s[8 - rp32]`, `__floatsitf(p10)`, `__divtf3(prod, fp10)`, `b 0x280`
      sym_steps 1
      sym_call C.hex.hFloatUn
      have hSimd1 := CalleeSavedSimd.trans_cs hSimd hcs; clear hcs
      sym_open_inv as ⟨hRet1⟩
      rw [← sp_addr_add_80 rb0.sp]
      sym_steps 2
      rw [sp_addr_add_80 rb0.sp]
      sym_call C.hex.hMul
      have hSimd2 := CalleeSavedSimd.trans_cs hSimd1 hcs; clear hcs
      sym_open_inv as ⟨hRet2⟩
      -- Merge `[sp+0x60]` to 16B uninit for `str q0, [sp, #0x60]`
      sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2050#64) sign)
      rw [← sp_addr_add_60 rb0.sp]
      sym_steps 2
      rw [sp_addr_add_60 rb0.sp]
      let pIdx : Nat := (8 - (BitVec.truncate 32 rp2).toInt).toNat
      have hpIdxLt : pIdx < 8 := by omega
      have hSubIdx : BitVec.truncate 32 rbE.x22 - BitVec.truncate 32 rp2 = BitVec.ofNat 32 pIdx := by
        rw [hw22E]
        exact canSmall_8sub_idx (BitVec.truncate 32 rp2) (by omega) hrpLe8
      rw [hSubIdx]
      sep_apply (ptsTo_focus_p10s (pl.atomAddr p10s_4036Atom.id) pIdx hpIdxLt)
      rw [← sxtw_lsl2_of_lt2048 pIdx (by omega)]
      sym_steps 1
      sym_call C.hex.hFloatSi
      have hSimd3 := CalleeSavedSimd.trans_cs hSimd2 hcs; clear hcs
      sym_open_inv as ⟨hRet3⟩
      rw [← sp_addr_add_60 rb0.sp]
      sym_steps 3
      rw [sp_addr_add_60 rb0.sp]
      sym_call C.hDiv
      have hSimd4 := CalleeSavedSimd.trans_cs hSimd3 hcs; clear hcs
      sym_open_inv as ⟨hRet4⟩
      sym_steps 1
      sym_bind_regs rbRet
      sym_bupd (ptsTo128_to_uninit16 (rb0.sp - 0x2050#64) _)
      sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2040#64) bits)
      sym_bupd (ptsTo128_to_uninit16 (rb0.sp - 0x2030#64) (f128OfInt32 sign))
      sym_bupd (ptsToWords32_to_uninit8192 (rb0.sp - 0x2000#64) arrP hLenP)
      exact Reaches.mono_pre
        (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
        (decfloat_ret_280_ok onExit pl rb0 rbRet _ cap
          (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
          hsp0 hsp_le (by unfold decfloatStackNeed at hCap; omega) rfl
          (by dsimp only [rbRet]; rw [hRet4, mov_v1_v0, mov_v1_v0, hRet2, hRet1, hRet3]; simp only [trunc32_orr_zero]; rfl)
          (calleeSavedSimd_of_eq hSimd4))
    · -- `10 ≤ rp2 ≤ 17` (`+0348..+03a0`)
      have hrpGe10 : 10 ≤ (BitVec.truncate 32 rp2).toInt := by
        have hNotLe : ¬ ((BitVec.truncate 32 rp2).toInt ≤ 8) := by
          intro h; apply Bool.false_ne_true
          rw [← hLe8]
          have h8 : (BitVec.truncate 32 8#64 : BitVec 32).toInt = 8 := by decide
          exact BitVec.sle_iff_toInt_le.mpr (by omega)
        have hne9 : (BitVec.truncate 32 rp2).toInt ≠ 9 := by
          intro h9; apply hrpNe9
          apply BitVec.eq_of_toInt_eq
          have : (9#64 : BitVec 64).toInt = 9 := by decide
          omega
        omega
      -- Shared `+0368..+03a0` helper when `30 < sh ∨ (x0P >>> sh.toNat) = 0#32`
      have hAt368 :
          (30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ∨
            arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32) →
          ∀ rb6 : MachineRegs,
            rb6.sp = rb0.sp - 0x20b0#64 →
            BitVec.truncate 32 rb6.x23 = arrP.getD 0 0#32 →
            BitVec.truncate 32 rb6.x24 = BitVec.truncate 32 rp2 →
            CalleeSavedSimd rb0 rb6 →
            Reaches onExit (pl.atomAddr decfloatAtom.id + 0x368#64)
              (decfloatStripCode pl ∗ decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
                decfloatRoundRodata pl ∗ ptsTo (pl.atomAddr p10s_4036Atom.id) .discarded decfloatP10sBytes ∗
                C.hex.ctx ∗ C.ctxEx ∗
                regsOwn rb6 ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
                DecfloatSavedRegs rb0.sp rb0 ∗
                ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
                ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
                ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
                ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
                ptsToWords32 (rb0.sp - 0x2000#64) arrP ∗
                tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
              (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb0 rb' ∧
                  rb'.simd.v0 = ops.mulFn (f128OfInt32 (decfloatP10s ((BitVec.truncate 32 rp2).toInt - 10).toNat))
                    (ops.mulFn (f128OfUInt32 (arrP.getD 0 0#32)) (f128OfInt32 sign))⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp cap ∗
                tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost) := by
        intro _ rb6 hsp6 hw23_6 hw24_6 hSimd6
        have hrb6 : rb6 = { rb6 with sp := rb0.sp - 0x20b0#64 } := by
          cases rb6; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hsp6
        sep_apply (Entails.of_eq (congrArg regsOwn hrb6))
        sym_steps 2
        let pIdx : Nat := ((BitVec.truncate 32 rp2).toInt - 10).toNat
        have hpIdxLt : pIdx < 8 := by omega
        rw [hw24_6, canSmall_sub10_idx _ hrpGe10 (by omega)]
        sep_apply (ptsTo_focus_p10s (pl.atomAddr p10s_4036Atom.id) pIdx hpIdxLt)
        rw [← sxtw_lsl2_of_lt2048 pIdx (by omega)]
        sym_steps 1
        sym_call C.hex.hFloatSi
        have hSimd1 := CalleeSavedSimd.trans_cs hSimd6 hcs; clear hcs
        sym_open_inv as ⟨hRet1⟩
        sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2050#64) sign)
        rw [← sp_addr_add_60 rb0.sp]
        sym_steps 2
        rw [sp_addr_add_60 rb0.sp]
        sym_call C.hex.hFloatUn
        have hSimd2 := CalleeSavedSimd.trans_cs hSimd1 hcs; clear hcs
        sym_open_inv as ⟨hRet2⟩
        rw [← sp_addr_add_80 rb0.sp]
        sym_steps 1
        rw [sp_addr_add_80 rb0.sp]
        sym_call C.hex.hMul
        have hSimd3 := CalleeSavedSimd.trans_cs hSimd2 hcs; clear hcs
        sym_open_inv as ⟨hRet3⟩
        rw [← sp_addr_add_60 rb0.sp]
        sym_steps 3
        rw [sp_addr_add_60 rb0.sp]
        sym_call C.hex.hMul
        have hSimd4 := CalleeSavedSimd.trans_cs hSimd3 hcs; clear hcs
        sym_open_inv as ⟨hRet4⟩
        sym_steps 1
        sym_bind_regs rbRet
        sym_bupd (ptsTo128_to_uninit16 (rb0.sp - 0x2050#64) _)
        sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2040#64) bits)
        sym_bupd (ptsTo128_to_uninit16 (rb0.sp - 0x2030#64) (f128OfInt32 sign))
        sym_bupd (ptsToWords32_to_uninit8192 (rb0.sp - 0x2000#64) arrP hLenP)
        exact Reaches.mono_pre
          (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
          (decfloat_ret_280_ok onExit pl rb0 rbRet _ cap
            (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
            hsp0 hsp_le (by unfold decfloatStackNeed at hCap; omega) rfl
            (by dsimp only [rbRet]; rw [hRet4, mov_v1_v0, mov_v1_v0, hRet1, hRet3, hRet2, hw23_6, trunc32_orr_zero])
            (calleeSavedSimd_of_eq hSimd4))
      -- Now step `+0348..+035c`: compute `sh = bits - 3 * (rp32 - 9)` and check `sh > 30`
      rw [← sp_addr_add_70 rb0.sp]
      sym_steps 5
      rw [sp_addr_add_70 rb0.sp]
      have hSh := canSmall_sh_calc bits (BitVec.truncate 32 rp2) hBits.1 hBits.2 hrpGe10 (by omega)
      sym_branch hGt30
      · have hShGt30 : 30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) := by
          have h1 := BitVec.slt_iff_toInt_lt.mp hGt30
          have h30 : (BitVec.truncate 32 30#64 : BitVec 32).toInt = 30 := by decide
          rw [h30, hSh.1] at h1; exact h1
        have hIsSmall : (BitVec.truncate 32 rp2).toInt ≤ 9 ∨
            30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ∨
            arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32 :=
          Or.inr (Or.inl hShGt30)
        dsimp only; simp only [hIsSmall, hrpNe9, show ¬ ((BitVec.truncate 32 rp2).toInt ≤ 8) by omega, ↓reduceIte]
        sym_bind_regs rb6
        exact Reaches.mono_pre (by sep_perm)
          (hAt368 (Or.inl hShGt30) rb6 rfl (by dsimp only [rb6]; exact trunc32_zext64 _) hw24E (calleeSavedSimd_of_eq hSimd))
      · have hShLe30 : bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ≤ 30 := by
          apply Decidable.byContradiction
          intro h; apply Bool.false_ne_true
          rw [← hGt30]
          have h30 : (BitVec.truncate 32 30#64 : BitVec 32).toInt = 30 := by decide
          exact BitVec.slt_iff_toInt_lt.mpr (by rw [h30, hSh.1]; omega)
        -- `+0360..+0364`: `lsr w0, w23, w0; cbnz w0, 0xc28`
        sym_steps 1
        sym_branch hNzSh
        · -- `cbnz` taken -> jump to `+0c28` (`decfloat_strip_align_c28_post`)!
          have hShMod : ((BitVec.truncate 32 (BitVec.zeroExtend 64 (((BitVec.truncate 32 rp2 - BitVec.truncate 32 9#64) -
              ((BitVec.truncate 32 rp2 - BitVec.truncate 32 9#64) <<< 2)) + bits))).toNat % 32) =
              (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat := by
            rw [trunc32_zext64, hSh.2, Nat.mod_eq_of_lt (by omega)]
          have hShiftNe0 : arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat ≠ 0#32 := by
            rw [← hShMod]; simpa [trunc32_zext64, word32OfBytesLE_leBytes32] using hNzSh
          have hNotSmall : ¬ ((BitVec.truncate 32 rp2).toInt ≤ 9 ∨
              30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ∨
              arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32) := by
            rintro (h | h | h)
            · omega
            · omega
            · exact hShiftNe0 h
          dsimp only; simp only [hNotSmall, ↓reduceIte]
          sym_bind_regs rbC28
          exact Reaches.mono_pre
            (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
            (decfloat_strip_align_c28_post onExit pl hPl C tp arrP kP bits emin sign rp2 oldErrno rb0 rbC28 cap RPost
              hsp0 hsp_le hCap hLenP hkP1 hkPMax hNz0 hLimbsP (by omega) (by omega)
              rfl hw19E hw24E hw25E rfl (calleeSavedSimd_of_eq hSimd))
        · -- `cbnz` not taken -> fall through to `+0368`!
          have hShMod : ((BitVec.truncate 32 (BitVec.zeroExtend 64 (((BitVec.truncate 32 rp2 - BitVec.truncate 32 9#64) -
              ((BitVec.truncate 32 rp2 - BitVec.truncate 32 9#64) <<< 2)) + bits))).toNat % 32) =
              (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat := by
            rw [trunc32_zext64, hSh.2, Nat.mod_eq_of_lt (by omega)]
          have hShiftEq0 : arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32 := by
            rw [← hShMod]; simpa [trunc32_zext64, word32OfBytesLE_leBytes32] using hNzSh
          have hIsSmall : (BitVec.truncate 32 rp2).toInt ≤ 9 ∨
              30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ∨
              arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32 :=
            Or.inr (Or.inr hShiftEq0)
          dsimp only; simp only [hIsSmall, hrpNe9, show ¬ ((BitVec.truncate 32 rp2).toInt ≤ 8) by omega, ↓reduceIte]
          sym_bind_regs rb6
          exact Reaches.mono_pre (by sep_perm)
            (hAt368 (Or.inr hShiftEq0) rb6 rfl (by dsimp only [rb6]; exact trunc32_zext64 _) hw24E (calleeSavedSimd_of_eq hSimd))

/-- Verifies `+0afc..+0c24` and `+026c..+03f0` of `decfloatAtom`, matching `decfloatAfterExpVal`. -/
public theorem decfloat_after_exp_afc_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (tp : BitVec 64) (st : DecParseState) (maxLen : Nat)
    (bits emin sign : BitVec 32) (rp2 : BitVec 64) (oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (RPost : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hBits : 24 ≤ bits.toInt ∧ bits.toInt ≤ 113)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hInv : ParseInv st maxLen)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw23E : BitVec.truncate 32 rbE.x23 = st.lastrp)
    (hx24E : rbE.x24 = st.l)
    (hw25E : BitVec.truncate 32 rbE.x25 = BitVec.ofNat 32 st.k)
    (hw27E : BitVec.truncate 32 rbE.x27 = BitVec.ofNat 32 st.j)
    (hx28E : rbE.x28 = rp2)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    Reaches onExit (decfloatAddr pl + 0xafc#64)
      (decfloatAfterExpCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsToUninit (rb0.sp - 0x2030#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗
        ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) st.arr ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
      fun pc' =>
        let (rv, eo) := decfloatAfterExpVal ops st bits emin sign rp2
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost := by
  have ⟨_, _, _, _, h27c, h2a8, h2b4, h2c4, h2cc, h2e8, h2f8, h300, h31c, h32c, _, _, _, _, _, _, _, _, _, _, _⟩ := hPl
  rw [decfloatAtom_id_eq] at h27c h2a8 h2b4 h2c4 h2cc h2e8 h2f8 h300 h31c h32c
  have hb28 := decfloatPl_b28 hPl
  have hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64 := by bv_omega
  have hSpAlign : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hCapMul : (f128BinOpSpec ops.mulFn mulStk).stackNeed ≤ cap - 0x20b0 := by
    unfold decfloatStackNeed decfloatCalleeStk at hCap; simp [f128BinOpSpec]; omega
  have hCapSi : floatsitfSpec.stackNeed ≤ cap - 0x20b0 := by
    unfold decfloatStackNeed decfloatCalleeStk at hCap; simp [floatsitfSpec]; omega
  have hCapUn : floatunsitfSpec.stackNeed ≤ cap - 0x20b0 := by
    unfold decfloatStackNeed decfloatCalleeStk at hCap; simp [floatunsitfSpec]; omega
  have hCapExt : extenddftf2Spec.stackNeed ≤ cap - 0x20b0 := by
    unfold decfloatStackNeed decfloatCalleeStk at hCap; simp [extenddftf2Spec]; omega
  have hCapErrno : (errnoLocationSpec tp).stackNeed ≤ cap - 0x20b0 := by
    simp [errnoLocationSpec]
  unfold decfloatAfterExpCode decfloatAddr
  rw [decfloatAtom_id_eq]
  have h0Ro : floatscan_cst16_off0Atom.relocs = [] ∧ floatscan_cst16_off0Atom.bytes = leBytes128 f128LdblMax := by decide +kernel
  have h10Ro : floatscan_cst16_off10Atom.relocs = [] ∧ floatscan_cst16_off10Atom.bytes = leBytes128 f128LdblMin := by decide +kernel
  have hp10Ro : p10s_4036Atom.relocs = [] ∧ p10s_4036Atom.bytes = decfloatP10sBytes := by decide +kernel
  have h0Mat : RODataAtomLoaded floatscan_cst16_off0Atom pl ⊢ ptsTo (pl.atomAddr floatscan_cst16_off0Atom.id) .discarded (leBytes128 f128LdblMax) := by
    rw [← h0Ro.2]; exact roDataAtomLoaded_noRelocs h0Ro.1 rfl
  have h10Mat : RODataAtomLoaded floatscan_cst16_off10Atom pl ⊢ ptsTo (pl.atomAddr floatscan_cst16_off10Atom.id) .discarded (leBytes128 f128LdblMin) := by
    rw [← h10Ro.2]; exact roDataAtomLoaded_noRelocs h10Ro.1 rfl
  have hp10Mat : RODataAtomLoaded p10s_4036Atom pl ⊢ ptsTo (pl.atomAddr p10s_4036Atom.id) .discarded decfloatP10sBytes := by
    rw [← hp10Ro.2]; exact roDataAtomLoaded_noRelocs hp10Ro.1 rfl
  sep_apply h0Mat
  sep_apply h10Mat
  sep_apply hp10Mat
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspE
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  -- `+0afc`: `ldr w22, [sp, #0xb0]`
  sep_apply (ptsTo_focus_u32_ring 0 hInv.hlen hArrBd)
  sym_open_inv as ⟨R0, hRest0⟩
  have h0Mod : (0 : Nat) % 2048 = 0 := rfl
  rw [h0Mod] at hRest0 ⊢
  rw [show rb0.sp - 0x2000#64 + BitVec.ofNat 64 (4 * 0) = rb0.sp - 0x20b0#64 + 0xb0#64 by bv_omega]
  sym_steps 1
  rw [show rb0.sp - 0x20b0#64 + 0xb0#64 = rb0.sp - 0x2000#64 + BitVec.ofNat 64 (4 * 0) by bv_omega]
  sep_apply (hRest0 (ringGet st.arr 0))
  rw [ringSet_self_eq st.arr hInv.hlen 0]
  unfold ringGet; rw [h0Mod]
  -- `+0b00`: `cbz w22, 0x26c`
  sym_branch hZero0
  · -- Zero fast path (`+026c..+027c`)
    have hx0z : st.arr.getD 0 0#32 = 0#32 := by simpa [trunc32_zext64] using hZero0
    unfold decfloatAfterExpVal; simp only [hx0z, ↓reduceIte]
    rw [← sp_addr_add_60 rb0.sp]
    sym_steps 4
    rw [sp_addr_add_60 rb0.sp]
    sym_call C.hex.hExtend
    have hSimd1 := CalleeSavedSimd.trans_cs hSimd hcs; clear hcs
    sym_open_inv as ⟨hRet1⟩
    sym_bind_regs rbRet
    sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2050#64) sign)
    sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2040#64) bits)
    sym_bupd (ptsToWords32_to_uninit8192 (rb0.sp - 0x2000#64) st.arr hInv.hlen)
    exact Reaches.mono_pre
      (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
      (decfloat_ret_280_ok onExit pl rb0 rbRet _ cap
        (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
        hsp0 hsp_le (by unfold decfloatStackNeed at hCap; omega) rfl
        (by dsimp only [rbRet]; rw [hRet1]; unfold f128SignMulF64
            rw [ext64_zext128, evalFp2Op64_mul_eq]; rfl)
        (calleeSavedSimd_of_eq hSimd1))
  · -- `x0 ≠ 0#32`
    have hx0nz : st.arr.getD 0 0#32 ≠ 0#32 := by simpa [trunc32_zext64] using hZero0
    -- Shared helper for `+02a4..+02c8` (small exact integer fast path)
    have hAt2a4 :
        (st.l = rp2 ∧ st.l.toInt ≤ 9 ∧ (30 < bits.toInt ∨ (st.arr.getD 0 0#32 >>> bits.toNat) = 0#32)) →
        ∀ rbA : MachineRegs,
          rbA.sp = rb0.sp - 0x20b0#64 →
          BitVec.truncate 32 rbA.x22 = st.arr.getD 0 0#32 →
          CalleeSavedSimd rb0 rbA →
          Reaches onExit (pl.atomAddr decfloatAtom.id + 0x2a4#64)
            (decfloatStripCode pl ∗ decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
              decfloatRoundRodata pl ∗
              ptsTo (pl.atomAddr floatscan_cst16_off0Atom.id) .discarded (leBytes128 f128LdblMax) ∗
              ptsTo (pl.atomAddr floatscan_cst16_off10Atom.id) .discarded (leBytes128 f128LdblMin) ∗
              ptsTo (pl.atomAddr p10s_4036Atom.id) .discarded decfloatP10sBytes ∗
              C.hex.ctx ∗ C.ctxEx ∗
              regsOwn rbA ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
              DecfloatSavedRegs rb0.sp rb0 ∗
              ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
              ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
              ptsToUninit (rb0.sp - 0x2030#64) 16 ∗
              ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
              ptsToWords32 (rb0.sp - 0x2000#64) st.arr ∗
              tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
            (fun pc' =>
             let (rv, eo) := decfloatAfterExpVal ops st bits emin sign rp2
             ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
               ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
               regsOwn rb' ∗ StackBelow rb0.sp cap ∗
               tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost) := by
      intro hSmallInt rbA hspA hw22A hSimdA
      unfold decfloatAfterExpVal; dsimp only
      have hSmallTrue :
          (st.l = rp2 ∧ st.l.toInt ≤ 9 ∧ (30 < bits.toInt ∨ (st.arr.getD 0 0#32 >>> bits.toNat) = 0#32)) = True :=
        propext ⟨fun _ => trivial, fun _ => hSmallInt⟩
      simp only [hx0nz, hSmallTrue, ↓reduceIte]
      have hrbA : rbA = { rbA with sp := rb0.sp - 0x20b0#64 } := by
        cases rbA; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspA
      sep_apply (Entails.of_eq (congrArg regsOwn hrbA))
      rw [← sp_addr_add_60 rb0.sp]
      sym_steps 1
      rw [sp_addr_add_60 rb0.sp]
      sym_call C.hex.hFloatSi
      have hSimd1 := CalleeSavedSimd.trans_cs hSimdA hcs; clear hcs
      sym_open_inv as ⟨hRet1⟩
      sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2050#64) sign)
      rw [← sp_addr_add_60 rb0.sp]
      sym_steps 2
      rw [sp_addr_add_60 rb0.sp]
      sym_call C.hex.hFloatUn
      have hSimd2 := CalleeSavedSimd.trans_cs hSimd1 hcs; clear hcs
      sym_open_inv as ⟨hRet2⟩
      rw [← sp_addr_add_60 rb0.sp]
      sym_steps 3
      rw [sp_addr_add_60 rb0.sp]
      sym_call C.hex.hMul
      have hSimd3 := CalleeSavedSimd.trans_cs hSimd2 hcs; clear hcs
      sym_open_inv as ⟨hRet3⟩
      sym_steps 1
      sym_bind_regs rbRet
      sym_bupd (ptsTo128_to_uninit16 (rb0.sp - 0x2050#64) _)
      sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2040#64) bits)
      sym_bupd (ptsToWords32_to_uninit8192 (rb0.sp - 0x2000#64) st.arr hInv.hlen)
      exact Reaches.mono_pre
        (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
        (decfloat_ret_280_ok onExit pl rb0 rbRet _ cap
          (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
          hsp0 hsp_le (by unfold decfloatStackNeed at hCap; omega) rfl
          (by dsimp only [rbRet]; rw [hRet3, mov_v1_v0, mov_v1_v0, hRet1, hRet2, hw22A, trunc32_orr_zero])
          (calleeSavedSimd_of_eq hSimd3))
    -- Shared helper for `+0b24..+0c24` (general path when not small exact integer)
    have hAtB24 :
        ¬ (st.l = rp2 ∧ st.l.toInt ≤ 9 ∧ (30 < bits.toInt ∨ (st.arr.getD 0 0#32 >>> bits.toNat) = 0#32)) →
        ∀ rbB : MachineRegs,
          rbB.sp = rb0.sp - 0x20b0#64 →
          BitVec.truncate 32 rbB.x19 = emin →
          BitVec.truncate 32 rbB.x23 = st.lastrp →
          BitVec.truncate 32 rbB.x25 = BitVec.ofNat 32 st.k →
          BitVec.truncate 32 rbB.x27 = BitVec.ofNat 32 st.j →
          rbB.x28 = rp2 →
          CalleeSavedSimd rb0 rbB →
          Reaches onExit (pl.atomAddr decfloatAtom.id + 0xb24#64)
            (decfloatStripCode pl ∗ decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl ∗
              decfloatRoundRodata pl ∗
              ptsTo (pl.atomAddr floatscan_cst16_off0Atom.id) .discarded (leBytes128 f128LdblMax) ∗
              ptsTo (pl.atomAddr floatscan_cst16_off10Atom.id) .discarded (leBytes128 f128LdblMin) ∗
              ptsTo (pl.atomAddr p10s_4036Atom.id) .discarded decfloatP10sBytes ∗
              C.hex.ctx ∗ C.ctxEx ∗
              regsOwn rbB ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
              DecfloatSavedRegs rb0.sp rb0 ∗
              ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
              ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
              ptsToUninit (rb0.sp - 0x2030#64) 16 ∗
              ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
              ptsToWords32 (rb0.sp - 0x2000#64) st.arr ∗
              tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost)
            (fun pc' =>
             let (rv, eo) := decfloatAfterExpVal ops st bits emin sign rp2
             ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
               ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗
               regsOwn rb' ∗ StackBelow rb0.sp cap ∗
               tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost) := by
      intro hNotSmallInt rbB hspB hw19B hw23B hw25B hw27B hx28B hSimdB
      have hrbB : rbB = { rbB with sp := rb0.sp - 0x20b0#64 } := by
        cases rbB; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspB
      sep_apply (Entails.of_eq (congrArg regsOwn hrbB))
      -- `+0b24..+0b2c`: `ldr w0, [sp, #0x60]; bl __floatsitf; str q0, [sp, #0x80]`
      rw [← sp_addr_add_60 rb0.sp]
      sym_steps 1
      rw [sp_addr_add_60 rb0.sp]
      sym_call C.hex.hFloatSi
      have hSimd1 := CalleeSavedSimd.trans_cs hSimdB hcs; clear hcs
      sym_open_inv as ⟨hRet1⟩
      rw [← sp_addr_add_80 rb0.sp]
      sym_steps 4
      rw [sp_addr_add_80 rb0.sp, hRet1, hw19B, hx28B]
      -- `+0b3c`: `b.gt 0x2cc` (overflow: `-(emin.toInt.tdiv 2) < rp2.toInt`)
      sym_branch hOv
      · have hOvInt : -(emin.toInt.tdiv 2) < rp2.toInt := by
          have h1 := BitVec.slt_iff_toInt_lt.mp hOv
          rwa [neg_tdiv2_sxtw_toInt emin hEmin.1 hEmin.2] at h1
        unfold decfloatAfterExpVal; simp only [hx0nz, hNotSmallInt, hOvInt, ↓reduceIte]
        -- `+02cc..+02fc`: `___errno_location`, store `34`, `LDBL_MAX`, `__multf3`, `__multf3`, `b 0x280`
        sym_call (C.hex.hErrno tp)
        have hSimd2 := CalleeSavedSimd.trans_cs hSimd1 hcs; clear hcs
        sym_open_inv as ⟨hRet2⟩
        rw [hRet2]
        rw [← sp_addr_add_80 rb0.sp]
        sym_steps 5
        rw [sp_addr_add_80 rb0.sp]
        sym_call C.hex.hMul
        have hSimd3 := CalleeSavedSimd.trans_cs hSimd2 hcs; clear hcs
        sym_open_inv as ⟨hRet3⟩
        sym_steps 2
        sym_call C.hex.hMul
        have hSimd4 := CalleeSavedSimd.trans_cs hSimd3 hcs; clear hcs
        sym_open_inv as ⟨hRet4⟩
        sym_steps 1
        sym_bind_regs rbRet
        sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2050#64) sign)
        sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2040#64) bits)
        sym_bupd (ptsTo128_to_uninit16 (rb0.sp - 0x2030#64) (f128OfInt32 sign))
        sym_bupd (ptsToWords32_to_uninit8192 (rb0.sp - 0x2000#64) st.arr hInv.hlen)
        exact Reaches.mono_pre
          (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
          (decfloat_ret_280_ok onExit pl rb0 rbRet _ cap
            (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 34#32) ∗ RPost)
            hsp0 hsp_le (by unfold decfloatStackNeed at hCap; omega) rfl
            (by dsimp only [rbRet]; rw [hRet4, hRet3])
            (calleeSavedSimd_of_eq hSimd4))
      · have hNotOv : ¬ (-(emin.toInt.tdiv 2) < rp2.toInt) := by
          intro h; apply Bool.false_ne_true
          rw [← hOv]
          exact BitVec.slt_iff_toInt_lt.mpr (by rw [neg_tdiv2_sxtw_toInt emin hEmin.1 hEmin.2]; exact h)
        -- `+0b40..+0b48`: `sub w0, w19, #0xe2; cmp x28, w0, sxtw; b.lt 0x300`
        sym_steps 2
        rw [hw19B]
        sym_branch hUn
        · have hUnInt : rp2.toInt < emin.toInt - 226 := by
            have h1 := BitVec.slt_iff_toInt_lt.mp hUn
            rwa [sub_226_sxtw_toInt emin hEmin.1 hEmin.2] at h1
          unfold decfloatAfterExpVal; simp only [hx0nz, hNotSmallInt, hNotOv, hUnInt, ↓reduceIte]
          -- `+0300..+0330`: underflow with `LDBL_MIN`
          sym_call (C.hex.hErrno tp)
          have hSimd2 := CalleeSavedSimd.trans_cs hSimd1 hcs; clear hcs
          sym_open_inv as ⟨hRet2⟩
          rw [hRet2]
          rw [← sp_addr_add_80 rb0.sp]
          sym_steps 5
          rw [sp_addr_add_80 rb0.sp]
          sym_call C.hex.hMul
          have hSimd3 := CalleeSavedSimd.trans_cs hSimd2 hcs; clear hcs
          sym_open_inv as ⟨hRet3⟩
          sym_steps 2
          sym_call C.hex.hMul
          have hSimd4 := CalleeSavedSimd.trans_cs hSimd3 hcs; clear hcs
          sym_open_inv as ⟨hRet4⟩
          sym_steps 1
          sym_bind_regs rbRet
          sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2050#64) sign)
          sym_bupd (slot4_uninit12_to_16 (rb0.sp - 0x2040#64) bits)
          sym_bupd (ptsTo128_to_uninit16 (rb0.sp - 0x2030#64) (f128OfInt32 sign))
          sym_bupd (ptsToWords32_to_uninit8192 (rb0.sp - 0x2000#64) st.arr hInv.hlen)
          exact Reaches.mono_pre
            (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
            (decfloat_ret_280_ok onExit pl rb0 rbRet _ cap
              (tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 34#32) ∗ RPost)
              hsp0 hsp_le (by unfold decfloatStackNeed at hCap; omega) rfl
              (by dsimp only [rbRet]; rw [hRet4, hRet3])
              (calleeSavedSimd_of_eq hSimd4))
        · have hNotUn : ¬ (rp2.toInt < emin.toInt - 226) := by
            intro h; apply Bool.false_ne_true
            rw [← hUn]
            exact BitVec.slt_iff_toInt_lt.mpr (by rw [sub_226_sxtw_toInt emin hEmin.1 hEmin.2]; exact h)
          have ⟨hEminLo, hEminHi⟩ := hEmin
          have hRpLo : -17226 ≤ rp2.toInt := by omega
          have hRpHi : rp2.toInt ≤ 8500 := by
            have : -(emin.toInt.tdiv 2) ≤ 8500 := neg_tdiv2_le_8500 emin.toInt hEminLo hEminHi
            omega
          have hRp32Int : (BitVec.truncate 32 rp2).toInt = rp2.toInt := trunc32_toInt_range rp2 hRpLo hRpHi
          -- Destructure `decfloatPadPartial` and run standalone `decfloat_pad_partial_b4c_ok`
          have hPadInv := decfloatPadPartial_inv hInv hx0nz
          rcases hPadRes : decfloatPadPartial st.arr st.k st.j with ⟨arrP, kP⟩
          rw [hPadRes] at hPadInv
          rcases hPadInv with ⟨hLenP, hkP1, hkPMax, hNz0P, hLimbsP⟩
          sym_bind_regs rbPad
          let RPadFrame : SepProp :=
            decfloatStripCode pl ∗ decfloatCode pl ∗ decfloatRoundRodata pl ∗
            ptsTo (pl.atomAddr floatscan_cst16_off0Atom.id) .discarded (leBytes128 f128LdblMax) ∗
            ptsTo (pl.atomAddr floatscan_cst16_off10Atom.id) .discarded (leBytes128 f128LdblMin) ∗
            ptsTo (pl.atomAddr p10s_4036Atom.id) .discarded decfloatP10sBytes ∗
            C.hex.ctx ∗ C.ctxEx ∗
            StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗ DecfloatSavedRegs rb0.sp rb0 ∗
            ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
            ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
            ptsTo (rb0.sp - 0x2030#64) .full (leBytes128 (f128OfInt32 sign)) ∗
            ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
            tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost
          refine Reaches.mono_pre (by simp only [RPadFrame]; sep_perm)
            (decfloat_pad_partial_b4c_ok onExit pl st.arr st.k st.j emin st.lastrp rp2 rb0 rbPad RPadFrame _
              hArrBd hInv.hlen hInv.hk hInv.hj hInv.hkFull rfl hw19B hw23B hw25B hw27B rfl
              (calleeSavedSimd_of_eq hSimd1)
              arrP kP hPadRes ?_)
          intro rbC hspC hw19C hw23C hw25C hx28C hSimdC
          have hrbC : rbC = { rbC with sp := rb0.sp - 0x20b0#64 } := by
            cases rbC; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspC
          sep_apply (Entails.of_eq (congrArg regsOwn hrbC))
          -- `+0c0c..+0c24`: `canSmall` check
          sym_steps! 6
          rw [hw23C, hx28C]
          have hMinRp8 :
              BitVec.truncate 32
                (if (BitVec.truncate 32 rp2).sle (BitVec.truncate 32 8#64) = true
                 then BitVec.zeroExtend 64 (BitVec.truncate 32 rp2)
                 else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) =
              (if (BitVec.truncate 32 rp2).toInt ≤ 8 then BitVec.truncate 32 rp2 else 8#32) := by
            have h8 : (BitVec.truncate 32 8#64 : BitVec 32).toInt = 8 := by decide
            by_cases hle : (BitVec.truncate 32 rp2).toInt ≤ 8
            · have hs : (BitVec.truncate 32 rp2).sle (BitVec.truncate 32 8#64) = true :=
                BitVec.sle_iff_toInt_le.mpr (by omega)
              simp only [hs, hle, ↓reduceIte, trunc32_zext64]
            · have hs : (BitVec.truncate 32 rp2).sle (BitVec.truncate 32 8#64) = false := by
                cases h : (BitVec.truncate 32 rp2).sle (BitVec.truncate 32 8#64)
                · rfl
                · have := BitVec.sle_iff_toInt_le.mp h; omega
              simp only [hs, hle, Bool.false_eq_true, ↓reduceIte, trunc32_zext64]; rfl
          have hMinRp8Int :
              (if (BitVec.truncate 32 rp2).toInt ≤ 8 then BitVec.truncate 32 rp2 else 8#32).toInt =
              (if (BitVec.truncate 32 rp2).toInt ≤ 8 then (BitVec.truncate 32 rp2).toInt else 8) := by
            split
            · rfl
            · decide
          sym_branch hCanSmallPre
          · -- `lastrp ≤ min(rp32, 8) ∧ rp2 ≤ 17` -> jump to `+0334`!
            rw [hMinRp8, cond_le_ccmp_le_17, hMinRp8Int] at hCanSmallPre
            have hPre := of_decide_eq_true hCanSmallPre
            have hRpPos : 1 ≤ rp2.toInt := by
              have hLast1 := hInv.hNzLast hx0nz
              by_cases hle : (BitVec.truncate 32 rp2).toInt ≤ 8
              · simp only [hle, ↓reduceIte] at hPre; omega
              · omega
            sym_bind_regs rb334
            have hSmall := decfloat_after_exp_small_334_ok onExit pl hPl C tp arrP kP bits emin sign rp2 oldErrno
              rb0 rb334 cap RPost hsp0 hsp_le hCap hBits hLenP hkP1 hkPMax hNz0P hLimbsP hRpPos hPre.2
              rfl hw19C (by dsimp only [rb334]; decide) (by dsimp only [rb334]; simp only [trunc32_zext64, trunc32_orr_zero])
              hw25C rfl (calleeSavedSimd_of_eq hSimdC)
            -- Unify postcondition with `decfloatAfterExpVal`
            have hPostEq :
                (if (BitVec.truncate 32 rp2).toInt ≤ 9 ∨
                    30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ∨
                    arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32 then
                  let rv :=
                    if rp2 = 9#64 then ops.mulFn (f128OfUInt32 (arrP.getD 0 0#32)) (f128OfInt32 sign)
                    else if (BitVec.truncate 32 rp2).toInt ≤ 8 then
                      ops.divFn (ops.mulFn (f128OfUInt32 (arrP.getD 0 0#32)) (f128OfInt32 sign))
                        (f128OfInt32 (decfloatP10s (8 - (BitVec.truncate 32 rp2).toInt).toNat))
                    else
                      ops.mulFn (f128OfInt32 (decfloatP10s ((BitVec.truncate 32 rp2).toInt - 10).toNat))
                        (ops.mulFn (f128OfUInt32 (arrP.getD 0 0#32)) (f128OfInt32 sign))
                  fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
                    ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
                    tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ RPost
                else dfStripPost ops arrP kP bits emin sign rp2 oldErrno tp rb0 cap RPost) =
                (fun pc' =>
                 let (rv, eo) := decfloatAfterExpVal ops st bits emin sign rp2
                 ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
                   ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
                   tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost) := by
              funext pc'
              have hVal : decfloatAfterExpVal ops st bits emin sign rp2 =
                  if (BitVec.truncate 32 rp2).toInt ≤ 9 ∨
                      30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ∨
                      arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32 then
                    (if rp2 = 9#64 then ops.mulFn (f128OfUInt32 (arrP.getD 0 0#32)) (f128OfInt32 sign)
                     else if (BitVec.truncate 32 rp2).toInt ≤ 8 then
                       ops.divFn (ops.mulFn (f128OfUInt32 (arrP.getD 0 0#32)) (f128OfInt32 sign))
                         (f128OfInt32 (decfloatP10s (8 - (BitVec.truncate 32 rp2).toInt).toNat))
                     else
                       ops.mulFn (f128OfInt32 (decfloatP10s ((BitVec.truncate 32 rp2).toInt - 10).toNat))
                         (ops.mulFn (f128OfUInt32 (arrP.getD 0 0#32)) (f128OfInt32 sign)),
                     none)
                  else
                    decfloatStripAlignVal ops arrP kP bits emin sign rp2 := by
                unfold decfloatAfterExpVal
                simp only [hx0nz, hNotSmallInt, hNotOv, hNotUn, ↓reduceIte, hPadRes, hPre.1, hPre.2, true_and]
              rw [hVal]
              by_cases hCS : (BitVec.truncate 32 rp2).toInt ≤ 9 ∨
                  30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ∨
                  arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32
              · simp only [hCS, ↓reduceIte]; rfl
              · simp only [hCS, ↓reduceIte]; unfold dfStripPost
                cases decfloatStripAlignVal ops arrP kP bits emin sign rp2; rfl
            rw [← hPostEq]
            exact Reaches.mono_pre
              (Entails.trans (by simp only [RPadFrame]; sep_perm) (sepConj_elim_left _ _)) hSmall
          · -- Not `canSmall` -> fall through to `+0c28` (`decfloat_strip_align_c28_post`)!
            rw [hMinRp8, cond_le_ccmp_le_17, hMinRp8Int] at hCanSmallPre
            have hNotPre : ¬ (st.lastrp.toInt ≤ (if (BitVec.truncate 32 rp2).toInt ≤ 8 then (BitVec.truncate 32 rp2).toInt else 8) ∧ rp2.toInt ≤ 17) :=
              of_decide_eq_false hCanSmallPre
            have hPostEq :
                dfStripPost ops arrP kP bits emin sign rp2 oldErrno tp rb0 cap RPost =
                (fun pc' =>
                 let (rv, eo) := decfloatAfterExpVal ops st bits emin sign rp2
                 ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
                   ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = rv⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
                   tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 (eo.getD oldErrno)) ∗ RPost) := by
              funext pc'
              have hNotCS : ¬ (st.lastrp.toInt ≤ (if (BitVec.truncate 32 rp2).toInt ≤ 8 then (BitVec.truncate 32 rp2).toInt else 8) ∧
                  rp2.toInt ≤ 17 ∧
                  ((BitVec.truncate 32 rp2).toInt ≤ 9 ∨
                    30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ∨
                    arrP.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32)) :=
                fun h => hNotPre ⟨h.1, h.2.1⟩
              have hVal : decfloatAfterExpVal ops st bits emin sign rp2 =
                  decfloatStripAlignVal ops arrP kP bits emin sign rp2 := by
                unfold decfloatAfterExpVal
                simp only [hx0nz, hNotSmallInt, hNotOv, hNotUn, ↓reduceIte, hPadRes, hNotCS]
              rw [hVal]; unfold dfStripPost
              cases decfloatStripAlignVal ops arrP kP bits emin sign rp2; rfl
            rw [← hPostEq]
            sym_bind_regs rbC28
            exact Reaches.mono_pre
              (Entails.trans (by simp only [RPadFrame]; sep_perm) (sepConj_elim_left _ _))
              (decfloat_strip_align_c28_post onExit pl hPl C tp arrP kP bits emin sign rp2 oldErrno rb0 rbC28 cap RPost
                hsp0 hsp_le hCap hLenP hkP1 hkPMax hNz0P hLimbsP hRpLo hRpHi rfl hw19C
                (by dsimp only [rbC28]; simp only [trunc32_zext64, trunc32_orr_zero]) hw25C rfl (calleeSavedSimd_of_eq hSimdC))
    -- `+0b04..+0b0c`: `cmp x24, x28; ccmp x24, #9, #0, eq; b.gt 0xb24`
    sym_steps! 2
    rw [hx24E, hx28E]
    sym_branch hGtSmall
    · rw [cond_gt_ccmp_eq_9] at hGtSmall
      have hNotLRp : ¬ (st.l = rp2 ∧ st.l.toInt ≤ 9) := by
        simp only [Bool.not_eq_true'] at hGtSmall
        exact of_decide_eq_false hGtSmall
      have hNotSmallInt : ¬ (st.l = rp2 ∧ st.l.toInt ≤ 9 ∧ (30 < bits.toInt ∨ (st.arr.getD 0 0#32 >>> bits.toNat) = 0#32)) :=
        fun h => hNotLRp ⟨h.1, h.2.1⟩
      sym_bind_regs rbB
      exact Reaches.mono_pre (by sep_perm)
        (hAtB24 hNotSmallInt rbB rfl hw19E hw23E hw25E hw27E rfl (calleeSavedSimd_of_eq hSimd))
    · rw [cond_gt_ccmp_eq_9] at hGtSmall
      have hLRp : st.l = rp2 ∧ st.l.toInt ≤ 9 := by
        simp only [Bool.not_eq_false'] at hGtSmall
        exact of_decide_eq_true hGtSmall
      -- `+0b10..+0b18`: `ldr w0, [sp, #0x70]; cmp w0, #0x1e; b.gt 0x2a4`
      rw [← sp_addr_add_70 rb0.sp]
      sym_steps 2
      rw [sp_addr_add_70 rb0.sp]
      sym_branch hBitsGt30
      · have hB30 : 30 < bits.toInt := by
          have h1 := BitVec.slt_iff_toInt_lt.mp hBitsGt30
          have h30 : (BitVec.truncate 32 30#64 : BitVec 32).toInt = 30 := by decide
          rwa [h30] at h1
        sym_bind_regs rbA
        exact Reaches.mono_pre (by sep_perm)
          (hAt2a4 ⟨hLRp.1, hLRp.2, Or.inl hB30⟩ rbA rfl (by dsimp only [rbA]; exact trunc32_zext64 _) (calleeSavedSimd_of_eq hSimd))
      · have hBLe30 : bits.toInt ≤ 30 := by
          apply Decidable.byContradiction
          intro h; apply Bool.false_ne_true
          rw [← hBitsGt30]
          have h30 : (BitVec.truncate 32 30#64 : BitVec 32).toInt = 30 := by decide
          exact BitVec.slt_iff_toInt_lt.mpr (by rw [h30]; omega)
        -- `+0b1c..+0b20`: `lsr w0, w22, w0; cbz w0, 0x2a4`
        sym_steps 1
        sym_branch hShZ
        · have hSh0 : st.arr.getD 0 0#32 >>> bits.toNat = 0#32 := by
            rw [← sh_shift_eq (st.arr.getD 0 0#32) bits hBits.1 hBLe30]
            simpa [trunc32_zext64, word32OfBytesLE_leBytes32] using hShZ
          sym_bind_regs rbA
          exact Reaches.mono_pre (by sep_perm)
            (hAt2a4 ⟨hLRp.1, hLRp.2, Or.inr hSh0⟩ rbA rfl (by dsimp only [rbA]; exact trunc32_zext64 _) (calleeSavedSimd_of_eq hSimd))
        · have hShNz : st.arr.getD 0 0#32 >>> bits.toNat ≠ 0#32 := by
            rw [← sh_shift_eq (st.arr.getD 0 0#32) bits hBits.1 hBLe30]
            simpa [trunc32_zext64, word32OfBytesLE_leBytes32] using hShZ
          have hNotSmallInt : ¬ (st.l = rp2 ∧ st.l.toInt ≤ 9 ∧ (30 < bits.toInt ∨ (st.arr.getD 0 0#32 >>> bits.toNat) = 0#32)) := by
            rintro ⟨_, _, h | h⟩
            · omega
            · exact hShNz h
          sym_bind_regs rbB
          exact Reaches.mono_pre (by sep_perm)
            (hAtB24 hNotSmallInt rbB rfl hw19E hw23E hw25E hw27E rfl (calleeSavedSimd_of_eq hSimd))

end VerifiedLibraries.MuslRust
