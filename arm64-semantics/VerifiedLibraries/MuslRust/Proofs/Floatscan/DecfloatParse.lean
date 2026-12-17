/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.ScanFloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatAfterExp
import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatShiftLeftPure
import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatShiftRightPure
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 400000

/-!
# Musl `decfloat` Congruence & Digit-Parsing Loop (`+0114..+01cc`, `+0ae0..+0aec`)

Provides two building blocks consumed by `Decfloat.lean`:
1. `decfloatAfterExpVal_congr`: proves that `decfloatAfterExpVal` yields identical `(retVal, errnoOpt)`
   for any two `DecParseState`s satisfying `ParseStateAgree` (justifying starting `x[0..2047]` from
   uninitialized stack bytes with `x[0] := 0` instead of `List.replicate 2048 0#32`).
2. `decfloat_parse_digits_13c_ok`: machine-code proof of the base-`10^9` digit parsing loop
   (`+013c..+01cc`, `+0114..+0138`, `+0ae0..+0aec`), matching `decfloatParseDigits`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Pure Congruence: `decfloatAfterExpVal` -/

private theorem neg_tdiv2_le_8500_p (e : Int) (hlo : -17000 ≤ e) (hhi : e ≤ 0) :
    -(e.tdiv 2) ≤ 8500 := by
  cases e with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast] at hhi
    have hn : n = 0 := by omega
    subst hn; decide
  | negSucc n =>
    change -(-(((n + 1) / 2 : Nat) : Int)) ≤ 8500
    omega

private theorem trunc32_toInt_range_p (rp2 : BitVec 64) (hlo : -17226 ≤ rp2.toInt) (hhi : rp2.toInt ≤ 8500) :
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

private theorem decfloatAlign9Loop_a_le_z (p10 : BitVec 32) (z : Nat) (hz : z ≤ 2045) :
    ∀ (rem : Nat) (arr : List (BitVec 32)) (idx a : Nat) (rp carry : BitVec 32),
      z - idx = rem → a ≤ idx → idx ≤ z →
      let (_, a', z', _) := decfloatAlign9Loop arr p10 z idx a rp carry
      a' ≤ z' := by
  intro rem
  induction rem with
  | zero =>
    intro arr idx a rp carry hRem haLe hidxLe
    unfold decfloatAlign9Loop
    simp only [show ¬ (idx < z) by omega, ↓reduceIte]
    split <;> dsimp only <;> omega
  | succ rem ih =>
    intro arr idx a rp carry hRem haLe hidxLe
    have hidxLt : idx < z := by omega
    unfold decfloatAlign9Loop
    simp only [hidxLt, ↓reduceIte]
    split
    · rename_i hAdv
      have haEq : a = idx := hAdv.2.symm
      have hMod : (a + 1) % 2048 = a + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hMod]
      exact ih _ (idx + 1) (a + 1) _ _ (by omega) (by omega) (by omega)
    · exact ih _ (idx + 1) a _ _ (by omega) (by omega) (by omega)

private theorem decfloatAlign9_a_le_z (arr : List (BitVec 32)) (z : Nat) (rp : BitVec 32)
    (hz : z ≤ 2045) :
    let (_, a', z', _) := decfloatAlign9 arr z rp
    a' ≤ z' := by
  unfold decfloatAlign9
  by_cases hrem : rp.toInt.tmod 9 = 0
  · simp only [hrem, ↓reduceIte]; omega
  · simp only [hrem, ↓reduceIte]
    have h := decfloatAlign9Loop_a_le_z
      (decfloatP10s (8 - if rp.toInt < 0 then rp.toInt.tmod 9 + 9 else rp.toInt.tmod 9).toNat)
      z hz z arr 0 0 rp 0#32 (by omega) (by omega) (by omega)
    rcases hL : decfloatAlign9Loop arr _ z 0 0 rp 0#32 with ⟨_, aa, zz, _⟩
    rw [hL] at h; exact h

private theorem decfloatStripAlign_fuel_congr (ops : F128Ops) (fuelL fuelR : Nat)
    {arr1 arr2 : List (BitVec 32)} {kP : Nat}
    (bits emin sign : BitVec 32) (rp2 : BitVec 64)
    (hkP1 : 1 ≤ kP) (hkPMax : kP ≤ 2045)
    (hNz0 : arr1.getD 0 0#32 ≠ 0#32)
    (hLimbs : ∀ i < kP, (arr1.getD i 0#32).toNat < 10 ^ 9)
    (hRpLo : -17226 ≤ rp2.toInt) (hRpHi : rp2.toInt ≤ 8500)
    (hFuelL : 5999 ≤ fuelL) (hFuelR : 59999 ≤ fuelR)
    (hPref : PrefixAgree kP arr1 arr2) :
    (let rp32 := BitVec.truncate 32 rp2
     let zStrip := decfloatStripZeros arr1 kP
     let (arrA, aA, zA, rpA) := decfloatAlign9 arr1 zStrip rp32
     let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 fuelL
     let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L fuelR
     decfloatRound ops arrR aR zR bits emin sign e2R) =
    (let rp32 := BitVec.truncate 32 rp2
     let zStrip := decfloatStripZeros arr2 kP
     let (arrA, aA, zA, rpA) := decfloatAlign9 arr2 zStrip rp32
     let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 fuelL
     let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L fuelR
     decfloatRound ops arrR aR zR bits emin sign e2R) := by
  dsimp only
  have hRp32 : (BitVec.truncate 32 rp2).toInt = rp2.toInt := trunc32_toInt_range_p rp2 hRpLo hRpHi
  have hStripEq : decfloatStripZeros arr1 kP = decfloatStripZeros arr2 kP :=
    decfloatStripZeros_congr arr1 arr2 kP hPref.2.2
  rw [← hStripEq]
  let zStrip := decfloatStripZeros arr1 kP
  have ⟨hz1, hzLe, _⟩ := decfloatStripZeros_inv arr1 kP hkP1 hNz0
  have hPrefZ : PrefixAgree zStrip arr1 arr2 :=
    ⟨hPref.1, hPref.2.1, fun i hi => hPref.2.2 i (by omega)⟩
  have hAlInv := decfloatAlign9_inv arr1 zStrip (BitVec.truncate 32 rp2)
    hPref.1 hz1 (by omega) hNz0 (fun i hi => hLimbs i (by omega)) (by omega) (by omega)
  have hAlCongr := decfloatAlign9_congr arr1 arr2 zStrip (BitVec.truncate 32 rp2) (by omega) hPrefZ
  have hAlLe := decfloatAlign9_a_le_z arr1 zStrip (BitVec.truncate 32 rp2) (by omega)
  rcases hA1 : decfloatAlign9 arr1 zStrip (BitVec.truncate 32 rp2) with ⟨arrA1, aA1, zA1, rpA1⟩
  rcases hA2 : decfloatAlign9 arr2 zStrip (BitVec.truncate 32 rp2) with ⟨arrA2, aA2, zA2, rpA2⟩
  rw [hA1] at hAlInv hAlLe; rw [hA1, hA2] at hAlCongr
  rcases hAlInv with ⟨hRingA, hRpAHi⟩
  rcases hAlCongr with ⟨rfl, rfl, rfl, hAgAFn⟩
  have hAgA : RingAgree aA1 zA1 arrA1 arrA2 := hAgAFn hRingA.ha hRingA.hz hAlLe
  have hSLInv := decfloatShiftLeftFuel_inv_stable fuelL arrA1 aA1 zA1 rpA1 0#32
    hRingA hRpAHi (by have := shiftLeftMeasure_le_6000 hRingA; omega)
  have hSLCongr := decfloatShiftLeftFuel_congr fuelL arrA1 arrA2 aA1 zA1 rpA1 0#32 hRingA hAgA
  rcases hL1 : decfloatShiftLeftFuel arrA1 aA1 zA1 rpA1 0#32 fuelL with ⟨arrL1, aL1, zL1, rpL1, e2L1⟩
  rcases hL2 : decfloatShiftLeftFuel arrA2 aA1 zA1 rpA1 0#32 fuelL with ⟨arrL2, aL2, zL2, rpL2, e2L2⟩
  rw [hL1] at hSLInv; rw [hL1, hL2] at hSLCongr
  rcases hSLInv with ⟨_, hRingL, _, hRpL36, hRpLHi⟩
  rcases hSLCongr with ⟨rfl, rfl, rfl, rfl, hAgL⟩
  dsimp only at hRingL hRpL36 hRpLHi hAgL
  have hSRInv := decfloatShiftRightFuel_inv_stable fuelR arrL1 aL1 zL1 rpL1 e2L1
    hRingL hRpL36 hRpLHi (by have := shiftRightMeasure_le_60000 hRingL hRpLHi; omega)
  have hSRCongr := decfloatShiftRightFuel_congr fuelR arrL1 arrL2 aL1 zL1 rpL1 e2L1
    hRingL hRpL36 hRpLHi hAgL
  rcases hR1 : decfloatShiftRightFuel arrL1 aL1 zL1 rpL1 e2L1 fuelR with ⟨arrR1, aR1, zR1, rpR1, e2R1⟩
  rcases hR2 : decfloatShiftRightFuel arrL2 aL1 zL1 rpL1 e2L1 fuelR with ⟨arrR2, aR2, zR2, rpR2, e2R2⟩
  rw [hR1] at hSRInv; rw [hR1, hR2] at hSRCongr
  rcases hSRInv with ⟨_, hRingR, _, _⟩
  rcases hSRCongr with ⟨rfl, rfl, rfl, rfl, hAgR⟩
  dsimp only at hRingR hAgR ⊢
  exact decfloatRound_congr ops bits emin sign e2R1 hRingR.ha hRingR.hz hAgR

/-- `decfloatStripAlignVal` depends only on the `[0, kP)` prefix of `arrP`. -/
public theorem decfloatStripAlignVal_congr (ops : F128Ops)
    {arr1 arr2 : List (BitVec 32)} {kP : Nat}
    (bits emin sign : BitVec 32) (rp2 : BitVec 64)
    (hkP1 : 1 ≤ kP) (hkPMax : kP ≤ 2045)
    (hNz0 : arr1.getD 0 0#32 ≠ 0#32)
    (hLimbs : ∀ i < kP, (arr1.getD i 0#32).toNat < 10 ^ 9)
    (hRpLo : -17226 ≤ rp2.toInt) (hRpHi : rp2.toInt ≤ 8500)
    (hPref : PrefixAgree kP arr1 arr2) :
    decfloatStripAlignVal ops arr1 kP bits emin sign rp2 =
    decfloatStripAlignVal ops arr2 kP bits emin sign rp2 :=
  decfloatStripAlign_fuel_congr ops 6000 60000 bits emin sign rp2
    hkP1 hkPMax hNz0 hLimbs hRpLo hRpHi (by decide) (by decide) hPref

/-- `decfloatAfterExpVal` yields identical results for any two `ParseStateAgree` states. -/
public theorem decfloatAfterExpVal_congr (ops : F128Ops)
    {s1 s2 : DecParseState} {maxLen : Nat}
    (bits emin sign : BitVec 32) (rp2 : BitVec 64)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hInv : ParseInv s1 maxLen)
    (hAgree : ParseStateAgree s1 s2) :
    decfloatAfterExpVal ops s1 bits emin sign rp2 =
    decfloatAfterExpVal ops s2 bits emin sign rp2 := by
  rcases hAgree with ⟨hPref, hk, hj, hl, hrp, hlr, hgd, hgr, hc, hcons⟩
  have h0Eq : s1.arr.getD 0 0#32 = s2.arr.getD 0 0#32 := by
    apply hPref.2.2 0
    unfold parseUsed; split <;> omega
  unfold decfloatAfterExpVal
  rw [← h0Eq, ← hl, ← hlr, ← hk, ← hj]
  by_cases hx0 : s1.arr.getD 0 0#32 = 0#32
  · simp only [hx0, ↓reduceIte]
  · simp only [hx0, ↓reduceIte]
    by_cases hSm : s1.l = rp2 ∧ s1.l.toInt ≤ 9 ∧ (30 < bits.toInt ∨ s1.arr.getD 0 0#32 >>> bits.toNat = 0#32)
    · have hSmT : (s1.l = rp2 ∧ s1.l.toInt ≤ 9 ∧ (30 < bits.toInt ∨ s1.arr.getD 0 0#32 >>> bits.toNat = 0#32)) = True :=
        propext ⟨fun _ => trivial, fun _ => hSm⟩
      simp only [hSmT, ↓reduceIte]
    · simp only [hSm, ↓reduceIte]
      by_cases hOv : -(emin.toInt.tdiv 2) < rp2.toInt
      · simp only [hOv, ↓reduceIte]
      · simp only [hOv, ↓reduceIte]
        by_cases hUn : rp2.toInt < emin.toInt - 226
        · simp only [hUn, ↓reduceIte]
        · simp only [hUn, ↓reduceIte]
          have hRpLo : -17226 ≤ rp2.toInt := by omega
          have hRpHi : rp2.toInt ≤ 8500 := by
            have := neg_tdiv2_le_8500_p emin.toInt hEmin.1 hEmin.2; omega
          have hPadInv := decfloatPadPartial_inv hInv hx0
          have hPadCongr := decfloatPadPartial_congr hPref hInv.hk hInv.hkFull hInv.hj
          rcases hP1 : decfloatPadPartial s1.arr s1.k s1.j with ⟨arrP1, kP1⟩
          rcases hP2 : decfloatPadPartial s2.arr s1.k s1.j with ⟨arrP2, kP2⟩
          rw [hP1] at hPadInv; rw [hP1, hP2] at hPadCongr
          rcases hPadInv with ⟨_, hkP1, hkPMax, hNz0P, hLimbsP⟩
          rcases hPadCongr with ⟨rfl, hPrefP⟩
          have h0P : arrP1.getD 0 0#32 = arrP2.getD 0 0#32 := hPrefP.2.2 0 (by omega)
          dsimp only
          rw [← h0P]
          by_cases hCS :
              s1.lastrp.toInt ≤ (if (BitVec.truncate 32 rp2).toInt ≤ 8 then (BitVec.truncate 32 rp2).toInt else 8) ∧
              rp2.toInt ≤ 17 ∧
              ((BitVec.truncate 32 rp2).toInt ≤ 9 ∨
                30 < bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9) ∨
                arrP1.getD 0 0#32 >>> (bits.toInt - 3 * ((BitVec.truncate 32 rp2).toInt - 9)).toNat = 0#32)
          · simp only [hCS, and_self, ↓reduceIte]
          · simp only [hCS, ↓reduceIte]
            exact decfloatStripAlignVal_congr ops bits emin sign rp2 hkP1 hkPMax hNz0P hLimbsP hRpLo hRpHi hPrefP

/-! ## 2. Pure Helpers for Digit Loop & Buffer Indexing -/

private theorem byte_forall_dp (P : BitVec 8 → Prop) [DecidablePred P]
    (h : ∀ i : Fin 256, P (BitVec.ofNat 8 i.val)) (c : BitVec 8) : P c := by
  have h1 := h ⟨c.toNat, c.isLt⟩
  simpa [BitVec.ofNat_toNat] using h1

public theorem mem_zero_drop_lt_dp (bs : List (BitVec 8)) (idx : Nat) (h : 0#8 ∈ bs.drop idx) :
    idx < bs.length :=
  Decidable.byContradiction fun hge => by
    have : bs.drop idx = [] := List.drop_eq_nil_of_le (by omega)
    rw [this] at h
    simp at h

public theorem mem_zero_drop_succ_dp {bs : List (BitVec 8)} {idx : Nat}
    (hlt : idx < bs.length) (h : 0#8 ∈ bs.drop idx) (hne : bs[idx]'hlt ≠ 0#8) :
    0#8 ∈ bs.drop (idx + 1) := by
  rw [List.drop_eq_getElem_cons hlt] at h
  rcases List.mem_cons.mp h with heq | hmem
  · exact absurd heq.symm hne
  · exact hmem

public theorem ptsTo_focus_byte_dp (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (idx : Nat) (hlt : idx < bs.length) (hbd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗
      sepExists fun R => R ∗
        ⌜ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗ R ⊢ ptsTo base dq bs⌝ := by
  have hTake : (bs.take idx).length = idx := List.length_take_of_le (by omega)
  have hDrop : bs.drop idx = bs[idx]'hlt :: bs.drop (idx + 1) := List.drop_eq_getElem_cons hlt
  have hEq : bs = bs.take idx ++ ([bs[idx]'hlt] ++ bs.drop (idx + 1)) := by
    conv => lhs; rw [← List.take_append_drop idx bs, hDrop]
    rfl
  have hSplit1 := @ptsTo_append base dq (bs.take idx) ([bs[idx]'hlt] ++ bs.drop (idx + 1))
    (by simp [hTake]; omega)
  have hSplit2 := @ptsTo_append (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] (bs.drop (idx + 1))
    (by simp; omega)
  rw [hTake] at hSplit1
  simp only [List.length_singleton] at hSplit2
  have hPtsEq : ptsTo base dq bs =
      ptsTo base dq (bs.take idx) ∗
      (ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗
       ptsTo (base + BitVec.ofNat 64 idx + BitVec.ofNat 64 1) dq (bs.drop (idx + 1))) := by
    conv => lhs; rw [hEq]
    rw [hSplit1, hSplit2]
  rw [hPtsEq]
  let R : SepProp :=
    ptsTo base dq (bs.take idx) ∗ ptsTo (base + BitVec.ofNat 64 idx + BitVec.ofNat 64 1) dq (bs.drop (idx + 1))
  refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢ ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗ R) ?_
  refine sepConj_mono (Entails.refl _) (Entails.trans ?_ (sepExists_intro _ R))
  refine Entails.trans (by sep_perm : R ⊢ R ∗ emp) (sepConj_mono (Entails.refl _) (pure_intro ?_))
  dsimp only [R]; sep_perm

private theorem cond_hi_dot_digit_dp (c : BitVec 8) :
    ConditionHolds CondCode.HI
      (if (BitVec.zeroExtend 32 c != BitVec.truncate 32 0x2e#64) = true
       then subPState (BitVec.zeroExtend 32 c - BitVec.truncate 32 0x30#64) (BitVec.truncate 32 9#64)
       else PState.ofBits4 0#4) =
    !(decide (c = 0x2e#8) || isAsciiDigitByte c) := by
  refine byte_forall_dp (fun b =>
    ConditionHolds CondCode.HI
      (if (BitVec.zeroExtend 32 b != BitVec.truncate 32 0x2e#64) = true
       then subPState (BitVec.zeroExtend 32 b - BitVec.truncate 32 0x30#64) (BitVec.truncate 32 9#64)
       else PState.ofBits4 0#4) =
    !(decide (b = 0x2e#8) || isAsciiDigitByte b)) (by decide +kernel) c

private theorem digit_sub_zext_eq_dp (c : BitVec 8) (hd : isAsciiDigitByte c = true) :
    BitVec.zeroExtend 32 c - BitVec.truncate 32 0x30#64 = BitVec.zeroExtend 32 (c - 0x30#8) := by
  revert hd
  refine byte_forall_dp (fun b => isAsciiDigitByte b = true →
    BitVec.zeroExtend 32 b - BitVec.truncate 32 0x30#64 = BitVec.zeroExtend 32 (b - 0x30#8)) (by decide +kernel) c

private theorem mul10_add_eq_dp (old d : BitVec 32) :
    d + ((old + (old <<< 2)) <<< 1) = old * 10#32 + d := by
  bv_omega

private theorem trunc32_zext64_dp (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc32_zext64_byte_dp (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc32_orr0_dp (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x) = x := by
  change BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 x) = x
  rw [BitVec.zero_or]
  exact trunc32_zext64_dp x

private theorem zext32_eq_dot_iff (c : BitVec 8) :
    (BitVec.zeroExtend 32 c == BitVec.truncate 32 0x2e#64) = decide (c = 0x2e#8) := by
  refine byte_forall_dp (fun b => (BitVec.zeroExtend 32 b == BitVec.truncate 32 0x2e#64) = decide (b = 0x2e#8)) (by decide +kernel) c

private theorem zext32_eq_zero_iff (c : BitVec 8) :
    (BitVec.zeroExtend 32 c == BitVec.truncate 32 0x30#64) = decide (c = 0x30#8) := by
  refine byte_forall_dp (fun b => (BitVec.zeroExtend 32 b == BitVec.truncate 32 0x30#64) = decide (b = 0x30#8)) (by decide +kernel) c

private theorem digit_ne_nul_dp (c : BitVec 8) (hd : isAsciiDigitByte c = true) : c ≠ 0#8 := by
  intro h0; rw [h0] at hd; exact absurd hd (by decide)

private theorem k_gt_2044_iff (k : Nat) (hk : k ≤ 2045) :
    (BitVec.truncate 32 0x7fc#64).slt (BitVec.ofNat 32 k) = decide (¬ k ≤ 2044) := by
  by_cases hle : k ≤ 2044
  · simp only [hle, not_true_eq_false, decide_false]
    cases h : (BitVec.truncate 32 0x7fc#64).slt (BitVec.ofNat 32 k)
    · rfl
    · have h1 := BitVec.slt_iff_toInt_lt.mp h
      have h7fc : (BitVec.truncate 32 0x7fc#64 : BitVec 32).toInt = 2044 := by decide
      have hkInt : (BitVec.ofNat 32 k).toInt = (k : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)]; split <;> omega
      omega
  · have hk2045 : k = 2045 := by omega
    subst hk2045; decide

private theorem j_eq_zero_iff (j : Nat) (hj : j ≤ 8) :
    (BitVec.ofNat 32 j == 0#32) = decide (j = 0) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem j_succ_ne_9_iff (j : Nat) (hj : j ≤ 8) :
    (BitVec.ofNat 32 j + BitVec.truncate 32 1#64 != BitVec.truncate 32 9#64) = decide (j + 1 ≠ 9) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem ofNat32_add1_dp (n : Nat) :
    BitVec.ofNat 32 n + BitVec.truncate 32 1#64 = BitVec.ofNat 32 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem sp_20a0_eq_arr2044 (sp0 : BitVec 64) :
    sp0 - 0x20b0#64 + 0x20a0#64 = sp0 - 0x2000#64 + BitVec.ofNat 64 (4 * 2044) := by
  bv_omega

private theorem trunc32_orr_rep1 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x ||| 4294967297#64) = x ||| 1#32 := by
  bv_solve

private theorem sbfm_sxtw_of_lt2048 (x : BitVec 64) (k : Nat) (hk : k < 2048)
    (htr : BitVec.truncate 32 x = BitVec.ofNat 32 k) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
    BitVec.ofNat 64 k := by
  have hbit31 : x.getLsbD 31 = false := by
    have h1 : (BitVec.truncate 32 x).getLsbD 31 = x.getLsbD 31 := by simp [BitVec.truncate]
    rw [← h1, htr, BitVec.getLsbD_ofNat]
    simp only [show (31 : Nat) < 32 by decide, decide_true, Bool.true_and]
    have : k / 2 ^ 31 = 0 := Nat.div_eq_of_lt (by omega)
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, this]
  rw [hbit31]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  have htrNat : x.toNat % 2 ^ 32 = k := by
    have h := congrArg BitVec.toNat htr
    unfold BitVec.truncate at h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)] at h
    exact h
  have hmask : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
  rw [hmask, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.and_two_pow_sub_one_eq_mod, htrNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem getD_set_eq_dp (arr : List (BitVec 32)) (i : Nat) (v : BitVec 32) (hi : i < arr.length) :
    (arr.set i v).getD i 0#32 = v := by
  simp [List.getD, List.getElem?_set_self hi]

private theorem getD_set_ne_dp (arr : List (BitVec 32)) (i j : Nat) (v : BitVec 32) (hne : i ≠ j) :
    (arr.set i v).getD j 0#32 = arr.getD j 0#32 := by
  simp [List.getD, List.getElem?_set_ne hne]

private theorem ofNat64_lsl2_dp (k : Nat) (hk : k < 2048) :
    BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem rpos_add_succ_dp (rpos : BitVec 64) (idx : Nat) :
    rpos + BitVec.ofNat 64 idx + 1#64 = rpos + BitVec.ofNat 64 (idx + 1) := by
  bv_omega

private theorem calleeSavedSimd_of_eq_dp {rb0 rb1 rb2 : MachineRegs} (h : CalleeSavedSimd rb0 rb1)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl)
    (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl)
    (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl)
    (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl)
    (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    CalleeSavedSimd rb0 rb2 := by
  rcases h with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  exact ⟨by rw [h8]; exact s8, by rw [h9]; exact s9, by rw [h10]; exact s10, by rw [h11]; exact s11,
    by rw [h12]; exact s12, by rw [h13]; exact s13, by rw [h14]; exact s14, by rw [h15]; exact s15⟩

/-! ## 3. Machine Proof of Digit-Parsing Loop (`+013c..+01cc`, `+0114..+0138`, `+0ae0..+0aec`) -/

/-- Persistent code context for the digit-parsing loop of `decfloatAtom`. -/
@[expose] public def decfloatParseCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded decfloatAtom pl

public instance instSepPersistentDecfloatParseCode (pl : LinkPlacement) :
    SepPersistent (decfloatParseCode pl) := by
  unfold decfloatParseCode; infer_instance

private theorem decfloatAtom_id_eq_dp : (⟨"floatscan", 4⟩ : AtomId) = decfloatAtom.id := rfl

/-- Machine-code proof of `decfloat`'s base-`10^9` digit parsing loop (`+013c`).
    Terminates either at `+01d0` (non-digit, non-`.` byte) or at `+0af0` (second `.` byte),
    with final state `decfloatParseDigits st (bs.drop (cIdx + st.consumed))`. -/
public theorem decfloat_parse_digits_13c_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f rpos shend : BitVec 64) (dqBuf dqShend : Dfrac) (bs : List (BitVec 8))
    (cIdx : Nat) (emin : BitVec 32) (rb0 : MachineRegs) (RFrame : SepProp)
    (Q : DecParseState → BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hArrBd : (rb0.sp - 0x2000#64).toNat + 8192 ≤ 2 ^ 64)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hLen : bs.length < 2 ^ 62)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hExit1d0 : ∀ (stF : DecParseState) (rb1 : MachineRegs),
      ParseInv stF bs.length →
      1 ≤ stF.consumed →
      cIdx + stF.consumed ≤ bs.length →
      (stF.c ≠ 0#8 → 0#8 ∈ bs.drop (cIdx + stF.consumed)) →
      stF.c ≠ 0x2e#8 → isAsciiDigitByte stF.c = false →
      rb1.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rb1.x0 = BitVec.zeroExtend 32 stF.c →
      BitVec.truncate 32 rb1.x19 = emin →
      BitVec.truncate 32 rb1.x20 = (if stF.gotrad then 1#32 else 0#32) →
      rb1.x22 = f →
      BitVec.truncate 32 rb1.x23 = stF.lastrp →
      rb1.x24 = stF.l →
      BitVec.truncate 32 rb1.x25 = BitVec.ofNat 32 stF.k →
      BitVec.truncate 32 rb1.x26 = (if stF.gotdig then 1#32 else 0#32) →
      BitVec.truncate 32 rb1.x27 = BitVec.ofNat 32 stF.j →
      rb1.x28 = stF.rp →
      CalleeSavedSimd rb0 rb1 →
      Reaches onExit (decfloatAddr pl + 0x1d0#64)
        (decfloatParseCode pl ∗ regsOwn rb1 ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + stF.consumed))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo rpos dqBuf bs ∗
          ptsToWords32 (rb0.sp - 0x2000#64) stF.arr ∗ RFrame) (Q stF))
    (hExitAf0 : ∀ (stF : DecParseState) (rbA : MachineRegs),
      ParseInv stF bs.length →
      1 ≤ stF.consumed →
      cIdx + stF.consumed ≤ bs.length →
      0#8 ∈ bs.drop (cIdx + stF.consumed) →
      stF.c = 0x2e#8 → stF.gotrad = true →
      rbA.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rbA.x19 = emin →
      rbA.x22 = f →
      BitVec.truncate 32 rbA.x23 = stF.lastrp →
      rbA.x24 = stF.l →
      BitVec.truncate 32 rbA.x25 = BitVec.ofNat 32 stF.k →
      BitVec.truncate 32 rbA.x26 = (if stF.gotdig then 1#32 else 0#32) →
      BitVec.truncate 32 rbA.x27 = BitVec.ofNat 32 stF.j →
      rbA.x28 = stF.rp →
      CalleeSavedSimd rb0 rbA →
      Reaches onExit (decfloatAddr pl + 0xaf0#64)
        (decfloatParseCode pl ∗ regsOwn rbA ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + stF.consumed))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo rpos dqBuf bs ∗
          ptsToWords32 (rb0.sp - 0x2000#64) stF.arr ∗ RFrame) (Q stF)) :
    ∀ (rem : Nat) (st : DecParseState) (rbE : MachineRegs),
      bs.length - (cIdx + st.consumed) = rem →
      ParseInv st bs.length →
      1 ≤ st.consumed →
      cIdx + st.consumed ≤ bs.length →
      st.l.toNat + rem ≤ bs.length →
      (st.c ≠ 0#8 → 0#8 ∈ bs.drop (cIdx + st.consumed)) →
      rbE.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rbE.x0 = BitVec.zeroExtend 32 st.c →
      BitVec.truncate 32 rbE.x19 = emin →
      BitVec.truncate 32 rbE.x20 = (if st.gotrad then 1#32 else 0#32) →
      rbE.x21 = rb0.sp - 0x2000#64 →
      rbE.x22 = f →
      BitVec.truncate 32 rbE.x23 = st.lastrp →
      rbE.x24 = st.l →
      BitVec.truncate 32 rbE.x25 = BitVec.ofNat 32 st.k →
      BitVec.truncate 32 rbE.x26 = (if st.gotdig then 1#32 else 0#32) →
      BitVec.truncate 32 rbE.x27 = BitVec.ofNat 32 st.j →
      rbE.x28 = st.rp →
      CalleeSavedSimd rb0 rbE →
      Reaches onExit (decfloatAddr pl + 0x13c#64)
        (decfloatParseCode pl ∗ regsOwn rbE ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + st.consumed))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo rpos dqBuf bs ∗
          ptsToWords32 (rb0.sp - 0x2000#64) st.arr ∗ RFrame)
        (Q (decfloatParseDigits st (bs.drop (cIdx + st.consumed)))) := by
  unfold decfloatAddr decfloatParseCode at hExit1d0 hExitAf0 ⊢
  rw [decfloatAtom_id_eq_dp] at hExit1d0 hExitAf0 ⊢
  have hSpAlign : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  intro rem
  induction rem with
  | zero =>
    intro st rbE hRem hInv hCons1 hLe hLBd hZ hspE hw0E hw19E hw20E hx21E hx22E hw23E hx24E hw25E hw26E hw27E hx28E hSimdE
    have hNil : bs.drop (cIdx + st.consumed) = [] := List.drop_eq_nil_of_le (by omega)
    have hc0 : st.c = 0#8 :=
      Decidable.byContradiction fun hne => by
        have hlt := mem_zero_drop_lt_dp bs (cIdx + st.consumed) (hZ hne)
        omega
    rw [hNil]; unfold decfloatParseDigits
    have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x21 := rb0.sp - 0x2000#64, x22 := f } := by
      cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx21E, hx22E, hspE⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
    sym_steps! 3
    rw [hw0E, hc0]
    sym_branch hHi
    sym_bind_regs rb1
    exact Reaches.mono_pre (by sep_perm)
      (hExit1d0 st rb1 hInv hCons1 hLe hZ (by rw [hc0]; decide) (by rw [hc0]; decide)
        rfl (by dsimp only [rb1]; rw [hw0E, hc0]) hw19E hw20E rfl hw23E hx24E hw25E hw26E hw27E hx28E
        (calleeSavedSimd_of_eq_dp hSimdE))
  | succ rem ih =>
    intro st rbE hRem hInv hCons1 hLe hLBd hZ hspE hw0E hw19E hw20E hx21E hx22E hw23E hx24E hw25E hw26E hw27E hx28E hSimdE
    have hLt : cIdx + st.consumed < bs.length := by omega
    let b : BitVec 8 := bs[cIdx + st.consumed]'hLt
    have hDrop : bs.drop (cIdx + st.consumed) = b :: bs.drop (cIdx + st.consumed + 1) :=
      List.drop_eq_getElem_cons hLt
    have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x21 := rb0.sp - 0x2000#64, x22 := f } := by
      cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx21E, hx22E, hspE⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
    -- Shared helper for `+0120..+0138`: read next byte `b`, advance `f->rpos`, and invoke `ih`.
    have hReadNext :
        ∀ (stNext : DecParseState) (rbN : MachineRegs),
          stNext.c = b →
          stNext.consumed = st.consumed + 1 →
          st.c ≠ 0#8 →
          ParseInv stNext bs.length →
          stNext.l.toNat + rem ≤ bs.length →
          decfloatParseDigits st (bs.drop (cIdx + st.consumed)) =
            decfloatParseDigits stNext (bs.drop (cIdx + stNext.consumed)) →
          rbN.sp = rb0.sp - 0x20b0#64 →
          BitVec.truncate 32 rbN.x19 = emin →
          BitVec.truncate 32 rbN.x20 = (if stNext.gotrad then 1#32 else 0#32) →
          rbN.x21 = rb0.sp - 0x2000#64 →
          rbN.x22 = f →
          BitVec.truncate 32 rbN.x23 = stNext.lastrp →
          rbN.x24 = stNext.l →
          BitVec.truncate 32 rbN.x25 = BitVec.ofNat 32 stNext.k →
          BitVec.truncate 32 rbN.x26 = (if stNext.gotdig then 1#32 else 0#32) →
          BitVec.truncate 32 rbN.x27 = BitVec.ofNat 32 stNext.j →
          rbN.x28 = stNext.rp →
          CalleeSavedSimd rb0 rbN →
          Reaches onExit (pl.atomAddr decfloatAtom.id + 0x120#64)
            (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbN ∗
              ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + st.consumed))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo rpos dqBuf bs ∗
              ptsToWords32 (rb0.sp - 0x2000#64) stNext.arr ∗ RFrame)
            (Q (decfloatParseDigits st (bs.drop (cIdx + st.consumed)))) := by
      intro stNext rbN hcN hConsN hcNe0 hInvN hLBdN hStepEq hspN hw19N hw20N hx21N hx22N hw23N hx24N hw25N hw26N hw27N hx28N hSimdN
      have hrbN : rbN = { rbN with sp := rb0.sp - 0x20b0#64, x21 := rb0.sp - 0x2000#64, x22 := f } := by
        cases rbN; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx21N, hx22N, hspN⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbN))
      sym_steps 3
      sym_branch hEqShend
      · exfalso; exact hNoShend (cIdx + st.consumed) hLt (by simpa using hEqShend)
      · sep_apply (ptsTo_focus_byte_dp rpos dqBuf bs (cIdx + st.consumed) hLt hbd)
        sym_open_inv as ⟨Rbuf, hRestore⟩
        sym_steps 3
        sep_apply hRestore
        rw [show cIdx + st.consumed + 1 = cIdx + stNext.consumed by omega]
        have hZNext : stNext.c ≠ 0#8 → 0#8 ∈ bs.drop (cIdx + stNext.consumed) := by
          intro hbNe0
          rw [show cIdx + stNext.consumed = cIdx + st.consumed + 1 by omega]
          dsimp only [b] at hcN
          exact mem_zero_drop_succ_dp hLt (hZ hcNe0) (by rwa [← hcN])
        rw [hStepEq]
        sym_bind_regs rbLoop
        exact Reaches.mono_pre (by sep_perm)
          (ih stNext rbLoop (by omega) hInvN (by omega) (by omega) hLBdN hZNext
            rfl (by dsimp only [rbLoop]; rw [hcN]; exact trunc32_zext64_byte_dp b)
            hw19N hw20N rfl rfl hw23N hx24N hw25N hw26N hw27N hx28N
            (calleeSavedSimd_of_eq_dp hSimdN))
    -- `+013c..+0148`: `cmp w0, #0x2e; sub w1, w0, #0x30; ccmp w1, #9, #0, ne; b.hi 0x1d0`
    sym_steps! 3
    rw [hw0E]
    sym_branch hHi
    · rw [cond_hi_dot_digit_dp] at hHi
      have hNotDot : st.c ≠ 0x2e#8 := by
        intro h; rw [h] at hHi; exact absurd hHi (by decide)
      have hNotDig : isAsciiDigitByte st.c = false := by
        cases hd : isAsciiDigitByte st.c
        · rfl
        · rw [hd] at hHi; simp at hHi
      have hDone : decfloatParseDigits st (bs.drop (cIdx + st.consumed)) = st := by
        rw [hDrop]; unfold decfloatParseDigits; simp only [hNotDot, hNotDig, ↓reduceIte, Bool.false_eq_true]
      rw [hDone]
      sym_bind_regs rb1
      exact Reaches.mono_pre (by sep_perm)
        (hExit1d0 st rb1 hInv hCons1 hLe hZ hNotDot hNotDig
          rfl hw0E hw19E hw20E rfl hw23E hx24E hw25E hw26E hw27E hx28E
          (calleeSavedSimd_of_eq_dp hSimdE))
    · rw [cond_hi_dot_digit_dp] at hHi
      have hDotOrDig : st.c = 0x2e#8 ∨ isAsciiDigitByte st.c = true := by
        by_cases hd : st.c = 0x2e#8
        · exact Or.inl hd
        · right
          cases hg : isAsciiDigitByte st.c
          · simp [hd, hg] at hHi
          · rfl
      -- `+014c..+0150`: `cmp w0, #0x2e; b.eq 0x114`
      sym_steps 1
      rw [hw0E]
      sym_branch hDot
      · rw [zext32_eq_dot_iff] at hDot
        have hcDot : st.c = 0x2e#8 := of_decide_eq_true hDot
        have hcNe0 : st.c ≠ 0#8 := by rw [hcDot]; decide
        -- `+0114`: `cbnz w20, 0xaf0`
        sym_branch hGr
        · have hGrT : st.gotrad = true := by
            rw [hw20E] at hGr; cases h : st.gotrad <;> simp [h] at hGr; rfl
          have hDone : decfloatParseDigits st (bs.drop (cIdx + st.consumed)) = st := by
            rw [hDrop]; unfold decfloatParseDigits; simp only [hcDot, hGrT, ↓reduceIte]
          rw [hDone]
          sym_bind_regs rbA
          exact Reaches.mono_pre (by sep_perm)
            (hExitAf0 st rbA hInv hCons1 hLe (hZ hcNe0) hcDot hGrT
              rfl hw19E rfl hw23E hx24E hw25E hw26E hw27E hx28E
              (calleeSavedSimd_of_eq_dp hSimdE))
        · have hGrF : st.gotrad = false := by
            rw [hw20E] at hGr; cases h : st.gotrad <;> simp [h] at hGr; rfl
          -- `+0118..+011c`: `mov x28, x24; mov w20, #1` -> `+0120`
          sym_steps 2
          let stNext : DecParseState :=
            { st with rp := st.l, gotrad := true, c := b, consumed := st.consumed + 1 }
          have hStepEq : decfloatParseDigits st (bs.drop (cIdx + st.consumed)) =
              decfloatParseDigits stNext (bs.drop (cIdx + stNext.consumed)) := by
            conv => lhs; rw [hDrop]; unfold decfloatParseDigits
            simp only [hcDot, hGrF, Bool.false_eq_true, ↓reduceIte]
            dsimp only [stNext]; rw [show cIdx + (st.consumed + 1) = cIdx + st.consumed + 1 by omega]
          have hInvN : ParseInv stNext bs.length :=
            ⟨hInv.hlen, hInv.hk, hInv.hj, hInv.hkFull, hInv.hlEq, hInv.hlBd,
             hInv.hlastLo, hInv.hlastHi, hInv.hWords, hInv.hCurJ, hInv.hEmpty0,
             hInv.hNzLast, hInv.hNzUsed, hInv.hPosGot⟩
          sym_bind_regs rbN
          exact Reaches.mono_pre (by sep_perm)
            (hReadNext stNext rbN rfl rfl hcNe0 hInvN (by dsimp only [stNext]; omega) hStepEq
              rfl hw19E (by dsimp only [rbN, stNext]; rfl) rfl rfl hw23E hx24E hw25E hw26E hw27E
              (by dsimp only [rbN, stNext]; exact hx24E) (calleeSavedSimd_of_eq_dp hSimdE))
      · rw [zext32_eq_dot_iff] at hDot
        have hNotDot : st.c ≠ 0x2e#8 := of_decide_eq_false hDot
        have hDig : isAsciiDigitByte st.c = true := by
          rcases hDotOrDig with h | h
          · exact absurd h hNotDot
          · exact h
        have hcNe0 : st.c ≠ 0#8 := digit_ne_nul_dp st.c hDig
        have hSubEq := digit_sub_zext_eq_dp st.c hDig
        have hdLt : (BitVec.zeroExtend 32 (st.c - 0x30#8)).toNat < 10 := by
          have h1 : (st.c - 0x30#8).toNat ≤ 9 := by
            unfold isAsciiDigitByte at hDig; exact of_decide_eq_true hDig
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
        have hl' : (st.l + 1#64).toNat = st.l.toNat + 1 := by
          have := hInv.hlBd; bv_omega
        -- `+0154..+015c`: `add x24, x24, #1; cmp w25, #0x7fc; b.gt 0x19c`
        sym_steps 2
        rw [hx24E, hw25E]
        sym_branch hGt2044
        · rw [k_gt_2044_iff st.k hInv.hk] at hGt2044
          have hkNotLe : ¬ (st.k ≤ 2044) := of_decide_eq_true hGt2044
          have hk2045 : st.k = 2045 := by have := hInv.hk; omega
          have hj0 : st.j = 0 := hInv.hkFull hk2045
          -- `+019c..+01a0`: `cmp w0, #0x30; b.eq 0x120`
          sym_steps 1
          rw [hw0E]
          sym_branch hIs0
          · rw [zext32_eq_zero_iff] at hIs0
            have hc30 : st.c = 0x30#8 := of_decide_eq_true hIs0
            let stNext : DecParseState :=
              { st with l := st.l + 1#64, c := b, consumed := st.consumed + 1 }
            have hStepEq : decfloatParseDigits st (bs.drop (cIdx + st.consumed)) =
                decfloatParseDigits stNext (bs.drop (cIdx + stNext.consumed)) := by
              conv => lhs; rw [hDrop]; unfold decfloatParseDigits
              have h30ne : (0x30#8 = 0x2e#8) = False := by decide
              have h30dig : isAsciiDigitByte 0x30#8 = true := by decide
              simp only [hc30, h30ne, h30dig, hkNotLe, ↓reduceIte]
              dsimp only [stNext]; rw [show cIdx + (st.consumed + 1) = cIdx + st.consumed + 1 by omega]
            have hInvN : ParseInv stNext bs.length :=
              ⟨hInv.hlen, hInv.hk, hInv.hj, hInv.hkFull, fun h => absurd h hkNotLe,
               by dsimp only [stNext]; omega, hInv.hlastLo, hInv.hlastHi, hInv.hWords,
               hInv.hCurJ, hInv.hEmpty0, hInv.hNzLast, hInv.hNzUsed, hInv.hPosGot⟩
            sym_bind_regs rbN
            exact Reaches.mono_pre (by sep_perm)
              (hReadNext stNext rbN rfl rfl hcNe0 hInvN (by dsimp only [stNext]; omega) hStepEq
                rfl hw19E hw20E rfl rfl hw23E rfl hw25E hw26E hw27E hx28E
                (calleeSavedSimd_of_eq_dp hSimdE))
          · rw [zext32_eq_zero_iff] at hIs0
            have hcNe30 : st.c ≠ 0x30#8 := of_decide_eq_false hIs0
            -- `+01a4..+01b4`: `ldr w0, [sp, #0x20a0]; mov w23, #0x47dc; orr w0, w0, #1; str w0, [sp, #0x20a0]; b 0x120`
            sep_apply (ptsTo_focus_u32_ring 2044 hInv.hlen hArrBd)
            sym_open_inv as ⟨Rarr, hRestArr⟩
            have h2044Mod : (2044 : Nat) % 2048 = 2044 := rfl
            rw [h2044Mod] at hRestArr ⊢
            rw [← sp_20a0_eq_arr2044 rb0.sp]
            sym_steps 5
            rw [sp_20a0_eq_arr2044 rb0.sp]
            have hOrrEq : BitVec.truncate 32 (BitVec.zeroExtend 64 (ringGet st.arr 2044) ||| 4294967297#64) =
                st.arr.getD 2044 0#32 ||| 1#32 := by
              rw [trunc32_orr_rep1]; unfold ringGet; rw [h2044Mod]
            rw [hOrrEq]
            sep_apply (hRestArr (st.arr.getD 2044 0#32 ||| 1#32))
            have hRingSetEq : ringSet st.arr 2044 (st.arr.getD 2044 0#32 ||| 1#32) =
                st.arr.set 2044 (st.arr.getD 2044 0#32 ||| 1#32) := rfl
            rw [hRingSetEq]
            let stNext : DecParseState :=
              { st with arr := st.arr.set 2044 (st.arr.getD 2044 0#32 ||| 1#32),
                        l := st.l + 1#64, lastrp := 18396#32, c := b, consumed := st.consumed + 1 }
            have hStepEq : decfloatParseDigits st (bs.drop (cIdx + st.consumed)) =
                decfloatParseDigits stNext (bs.drop (cIdx + stNext.consumed)) := by
              conv => lhs; rw [hDrop]; unfold decfloatParseDigits
              simp only [hNotDot, hDig, hkNotLe, hcNe30, ↓reduceIte]
              dsimp only [stNext]; rw [show cIdx + (st.consumed + 1) = cIdx + st.consumed + 1 by omega]
            have h2044Lt : (st.arr.getD 2044 0#32 ||| 1#32).toNat < 10 ^ 9 := by
              have hcur := hInv.hWords 2044 (by simp only [parseUsed, hk2045, hj0, ↓reduceIte]; omega)
              rw [BitVec.toNat_or]
              simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
              rw [nat_or_one_eq]; split <;> omega
            have hInvN : ParseInv stNext bs.length := by
              refine ⟨by dsimp only [stNext]; simp [hInv.hlen], hInv.hk, hInv.hj, hInv.hkFull, fun h => absurd h hkNotLe,
                by dsimp only [stNext]; omega, by dsimp only [stNext]; decide, by dsimp only [stNext]; decide,
                ?_, fun h => absurd h (by dsimp only [stNext]; omega), by dsimp only [stNext]; omega,
                fun _ => by dsimp only [stNext]; decide, by dsimp only [stNext]; omega, hInv.hPosGot⟩
              intro i hi
              dsimp only [stNext, parseUsed] at hi ⊢
              by_cases hi44 : i = 2044
              · subst hi44; rw [getD_set_eq_dp _ _ _ (by have := hInv.hlen; omega)]; exact h2044Lt
              · rw [getD_set_ne_dp _ _ _ _ (Ne.symm hi44)]; exact hInv.hWords i hi
            sym_bind_regs rbN
            exact Reaches.mono_pre (by sep_perm)
              (hReadNext stNext rbN rfl rfl hcNe0 hInvN (by dsimp only [stNext]; omega) hStepEq
                rfl hw19E hw20E rfl rfl (by dsimp only [rbN, stNext]; rfl) rfl hw25E hw26E hw27E hx28E
                (calleeSavedSimd_of_eq_dp hSimdE))
        · rw [k_gt_2044_iff st.k hInv.hk] at hGt2044
          have hkLe : st.k ≤ 2044 := Decidable.not_not.mp (of_decide_eq_false hGt2044)
          have hkLt2048 : st.k < 2048 := by omega
          have hkMod : st.k % 2048 = st.k := Nat.mod_eq_of_lt hkLt2048
          have hlEq := hInv.hlEq hkLe
          have hlSmall : st.l.toNat + 1 ≤ 18405 := by have := hInv.hj; omega
          have htrInt : (BitVec.truncate 32 (st.l + 1#64)).toInt = (st.l.toNat + 1 : Int) := by
            have h1 : (BitVec.truncate 32 (st.l + 1#64)).toNat = st.l.toNat + 1 := by
              simp [BitVec.truncate, BitVec.toNat_setWidth, hl']; omega
            rw [BitVec.toInt_eq_toNat_cond, h1]; split <;> omega
          have hlastLo' : 0 ≤ (if st.c = 0x30#8 then st.lastrp else BitVec.truncate 32 (st.l + 1#64)).toInt := by
            split
            · exact hInv.hlastLo
            · omega
          have hlastHi' : (if st.c = 0x30#8 then st.lastrp else BitVec.truncate 32 (st.l + 1#64)).toInt ≤ 18405 := by
            split
            · exact hInv.hlastHi
            · omega
          -- `+0160..+016c`: `cmp w0, #0x30; add w5, w27, #1; csel w23, w23, w24, eq; cbz w27, 0xae0`
          sym_steps 3
          rw [hw0E, hw27E, zext32_eq_zero_iff]
          have hLastrpEq :
              BitVec.truncate 32
                (if decide (st.c = 0x30#8) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 rbE.x23)
                 else BitVec.zeroExtend 64 (BitVec.truncate 32 (st.l + 1#64))) =
              (if st.c = 0x30#8 then st.lastrp else BitVec.truncate 32 (st.l + 1#64)) := by
            by_cases hc30 : st.c = 0x30#8
            · simp only [hc30, decide_true, ↓reduceIte, trunc32_zext64_dp, hw23E]
            · simp only [hc30, decide_false, Bool.false_eq_true, ↓reduceIte, trunc32_zext64_dp]
          sym_branch hJ0
          · rw [hw27E, j_eq_zero_iff st.j hInv.hj] at hJ0
            have hj0 : st.j = 0 := of_decide_eq_true hJ0
            -- `+0ae0..+0aec`: `mov w27, #1; mov w26, w27; str w1, [x21, w25, sxtw #2]; b 0x120`
            sep_apply (ptsTo_focus_u32_ring st.k hInv.hlen hArrBd)
            sym_open_inv as ⟨Rarr, hRestArr⟩
            rw [hkMod] at hRestArr ⊢
            sym_steps 2
            rw [← sxtw_lsl2_of_lt2048 st.k hkLt2048, ← hw25E]
            sym_steps 2
            rw [hw25E, sxtw_lsl2_of_lt2048 st.k hkLt2048, hSubEq]
            sep_apply (hRestArr (BitVec.zeroExtend 32 (st.c - 0x30#8)))
            have hRingSetEq : ringSet st.arr st.k (BitVec.zeroExtend 32 (st.c - 0x30#8)) =
                st.arr.set st.k (BitVec.zeroExtend 32 (st.c - 0x30#8)) := by
              unfold ringSet; rw [hkMod]
            rw [hRingSetEq]
            let stNext : DecParseState :=
              { st with arr := st.arr.set st.k (BitVec.zeroExtend 32 (st.c - 0x30#8)),
                        j := 1, l := st.l + 1#64,
                        lastrp := if st.c = 0x30#8 then st.lastrp else BitVec.truncate 32 (st.l + 1#64),
                        gotdig := true, c := b, consumed := st.consumed + 1 }
            have hStepEq : decfloatParseDigits st (bs.drop (cIdx + st.consumed)) =
                decfloatParseDigits stNext (bs.drop (cIdx + stNext.consumed)) := by
              conv => lhs; rw [hDrop]; unfold decfloatParseDigits
              simp only [hNotDot, hDig, hkLe, hj0, ↓reduceIte]
              dsimp only [stNext]; rw [show cIdx + (st.consumed + 1) = cIdx + st.consumed + 1 by omega]
            have hInvN : ParseInv stNext bs.length := by
              refine ⟨by dsimp only [stNext]; simp [hInv.hlen], hInv.hk, by dsimp only [stNext]; omega, by dsimp only [stNext]; omega,
                fun _ => by dsimp only [stNext]; simp [hl', hlEq, hj0],
                by dsimp only [stNext]; omega, hlastLo', hlastHi', ?_, ?_,
                by dsimp only [stNext]; omega, ?_, by dsimp only [stNext]; omega, fun _ => rfl⟩
              · intro i hi
                dsimp only [stNext, parseUsed] at hi ⊢
                simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at hi
                by_cases hik : i = st.k
                · subst hik; rw [getD_set_eq_dp _ _ _ (by have := hInv.hlen; omega)]; omega
                · rw [getD_set_ne_dp _ _ _ _ (Ne.symm hik)]
                  exact hInv.hWords i (by simp only [parseUsed, hj0, ↓reduceIte]; omega)
              · intro _
                dsimp only [stNext]; rw [getD_set_eq_dp _ _ _ (by have := hInv.hlen; omega)]
                simpa using hdLt
              · intro hnz
                dsimp only [stNext] at hnz ⊢
                by_cases hk0 : st.k = 0
                · rw [hk0, getD_set_eq_dp _ _ _ (by have := hInv.hlen; omega)] at hnz
                  have hcne : st.c ≠ 0x30#8 := by
                    intro heq; rw [heq] at hnz; exact hnz (by decide)
                  simp only [hcne, ↓reduceIte]; omega
                · rw [getD_set_ne_dp _ _ _ _ hk0] at hnz
                  split
                  · exact hInv.hNzLast hnz
                  · omega
            sym_bind_regs rbN
            exact Reaches.mono_pre (by sep_perm)
              (hReadNext stNext rbN rfl rfl hcNe0 hInvN (by dsimp only [stNext]; omega) hStepEq
                rfl hw19E hw20E rfl rfl (by dsimp only [rbN, stNext]; rw [trunc32_zext64_dp]; exact hLastrpEq)
                rfl hw25E (by dsimp only [rbN, stNext]; simp only [trunc32_zext64_dp, trunc32_orr0_dp]; rfl) (by dsimp only [rbN, stNext]; rfl) hx28E
                (calleeSavedSimd_of_eq_dp hSimdE))
          · rw [hw27E, j_eq_zero_iff st.j hInv.hj] at hJ0
            have hjNz : st.j ≠ 0 := of_decide_eq_false hJ0
            -- `+0170..+0188`: `sxtw x6, w25; cmp w5, #9; ldr w0, [x21, x6, lsl #2]; add w0, w0, w0, lsl #2; add w1, w1, w0, lsl #1; str w1, [x21, x6, lsl #2]; b.ne 0x1b8`
            have hCurLt := hInv.hCurJ (by omega)
            have hPowLe : 10 ^ st.j ≤ 10 ^ 8 := Nat.pow_le_pow_right (by omega) hInv.hj
            have hnvNat : (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)).toNat =
                (st.arr.getD st.k 0#32).toNat * 10 + (BitVec.zeroExtend 32 (st.c - 0x30#8)).toNat := by
              have hmul : (st.arr.getD st.k 0#32 * 10#32).toNat = (st.arr.getD st.k 0#32).toNat * 10 := by
                rw [BitVec.toNat_mul]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
                exact Nat.mod_eq_of_lt (by omega)
              rw [BitVec.toNat_add, hmul]; exact Nat.mod_eq_of_lt (by omega)
            have hnvLtPow : (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)).toNat < 10 ^ (st.j + 1) := by
              rw [hnvNat, Nat.pow_succ]; omega
            have hnvLt1e9 : (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)).toNat < 10 ^ 9 := by
              have : 10 ^ (st.j + 1) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) (by have := hInv.hj; omega)
              omega
            have hNzLast' : (st.arr.set st.k (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8))).getD 0 0#32 ≠ 0#32 →
                1 ≤ (if st.c = 0x30#8 then st.lastrp else BitVec.truncate 32 (st.l + 1#64)).toInt := by
              intro hnz
              by_cases hc : st.c = 0x30#8
              · simp only [hc, ↓reduceIte]
                by_cases hk0 : st.k = 0
                · rw [hk0, getD_set_eq_dp _ _ _ (by have := hInv.hlen; omega)] at hnz
                  have holdNz : st.arr.getD 0 0#32 ≠ 0#32 := by
                    intro h0; apply hnz; rw [h0, hc]; decide
                  exact hInv.hNzLast holdNz
                · rw [getD_set_ne_dp _ _ _ _ hk0] at hnz
                  exact hInv.hNzLast hnz
              · simp only [hc, ↓reduceIte]; omega
            sep_apply (ptsTo_focus_u32_ring st.k hInv.hlen hArrBd)
            sym_open_inv as ⟨Rarr, hRestArr⟩
            rw [hkMod] at hRestArr ⊢
            sym_steps 2
            rw [sbfm_sxtw_of_lt2048 rbE.x25 st.k hkLt2048 hw25E]
            rw [← ofNat64_lsl2_dp st.k hkLt2048]
            sym_steps 4
            rw [ofNat64_lsl2_dp st.k hkLt2048]
            have hStoreVal :
                BitVec.zeroExtend 32 st.c - BitVec.truncate 32 0x30#64 +
                  (ringGet st.arr st.k + ringGet st.arr st.k <<< 2) <<< 1 =
                st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8) := by
              rw [hSubEq]; unfold ringGet; rw [hkMod]
              exact mul10_add_eq_dp (st.arr.getD st.k 0#32) (BitVec.zeroExtend 32 (st.c - 0x30#8))
            rw [hStoreVal]
            sep_apply (hRestArr (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)))
            have hRingSetEq : ringSet st.arr st.k (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)) =
                st.arr.set st.k (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)) := by
              unfold ringSet; rw [hkMod]
            rw [hRingSetEq]
            sym_branch hNe9
            · -- `st.j + 1 ≠ 9` (`+01b8..+01c0`: `mov w27, w5; mov w26, #1; b 0x120`)
              rw [j_succ_ne_9_iff st.j hInv.hj] at hNe9
              have hjNe9 : st.j + 1 ≠ 9 := of_decide_eq_true hNe9
              sym_steps 3
              let stNext : DecParseState :=
                { st with arr := st.arr.set st.k (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)),
                          j := st.j + 1, l := st.l + 1#64,
                          lastrp := if st.c = 0x30#8 then st.lastrp else BitVec.truncate 32 (st.l + 1#64),
                          gotdig := true, c := b, consumed := st.consumed + 1 }
              have hStepEq : decfloatParseDigits st (bs.drop (cIdx + st.consumed)) =
                  decfloatParseDigits stNext (bs.drop (cIdx + stNext.consumed)) := by
                conv => lhs; rw [hDrop]; unfold decfloatParseDigits
                simp only [hNotDot, hDig, hkLe, hjNz, hjNe9, ↓reduceIte]
                dsimp only [stNext]; rw [show cIdx + (st.consumed + 1) = cIdx + st.consumed + 1 by omega]
              have hInvN : ParseInv stNext bs.length := by
                refine ⟨by dsimp only [stNext]; simp [hInv.hlen], hInv.hk, by dsimp only [stNext]; have := hInv.hj; omega,
                  by dsimp only [stNext]; omega, fun _ => by dsimp only [stNext]; simp [hl', hlEq]; omega,
                  by dsimp only [stNext]; omega, hlastLo', hlastHi', ?_, ?_,
                  by dsimp only [stNext]; omega, hNzLast', by dsimp only [stNext]; omega, fun _ => rfl⟩
                · intro i hi
                  dsimp only [stNext, parseUsed] at hi ⊢
                  simp only [show st.j + 1 ≠ 0 by omega, ↓reduceIte] at hi
                  by_cases hik : i = st.k
                  · subst hik; rw [getD_set_eq_dp _ _ _ (by have := hInv.hlen; omega)]; exact hnvLt1e9
                  · rw [getD_set_ne_dp _ _ _ _ (Ne.symm hik)]
                    exact hInv.hWords i (by simp only [parseUsed, hjNz, ↓reduceIte]; omega)
                · intro _
                  dsimp only [stNext]; rw [getD_set_eq_dp _ _ _ (by have := hInv.hlen; omega)]
                  exact hnvLtPow
              sym_bind_regs rbN
              exact Reaches.mono_pre (by sep_perm)
                (hReadNext stNext rbN rfl rfl hcNe0 hInvN (by dsimp only [stNext]; omega) hStepEq
                  rfl hw19E hw20E rfl rfl (by dsimp only [rbN, stNext]; rw [trunc32_zext64_dp]; exact hLastrpEq)
                  rfl hw25E (by dsimp only [rbN, stNext]; rfl)
                  (by dsimp only [rbN, stNext]; rw [trunc32_orr0_dp, trunc32_zext64_dp, ofNat32_add1_dp])
                  hx28E (calleeSavedSimd_of_eq_dp hSimdE))
            · -- `st.j + 1 = 9` (`+018c..+0198`: `add w25, w25, #1; mov w26, #1; mov w27, #0; b 0x120`)
              rw [j_succ_ne_9_iff st.j hInv.hj] at hNe9
              have hj9 : st.j + 1 = 9 := Decidable.not_not.mp (of_decide_eq_false hNe9)
              sym_steps 4
              let stNext : DecParseState :=
                { st with arr := st.arr.set st.k (st.arr.getD st.k 0#32 * 10#32 + BitVec.zeroExtend 32 (st.c - 0x30#8)),
                          k := st.k + 1, j := 0, l := st.l + 1#64,
                          lastrp := if st.c = 0x30#8 then st.lastrp else BitVec.truncate 32 (st.l + 1#64),
                          gotdig := true, c := b, consumed := st.consumed + 1 }
              have hStepEq : decfloatParseDigits st (bs.drop (cIdx + st.consumed)) =
                  decfloatParseDigits stNext (bs.drop (cIdx + stNext.consumed)) := by
                conv => lhs; rw [hDrop]; unfold decfloatParseDigits
                simp only [hNotDot, hDig, hkLe, hjNz, hj9, ↓reduceIte]
                dsimp only [stNext]; rw [show cIdx + (st.consumed + 1) = cIdx + st.consumed + 1 by omega]
              have hInvN : ParseInv stNext bs.length := by
                refine ⟨by dsimp only [stNext]; simp [hInv.hlen], by dsimp only [stNext]; omega, by dsimp only [stNext]; omega,
                  fun _ => rfl, fun _ => by dsimp only [stNext]; simp [hl', hlEq]; omega,
                  by dsimp only [stNext]; omega, hlastLo', hlastHi', ?_,
                  by dsimp only [stNext]; omega, by dsimp only [stNext]; omega, hNzLast',
                  by dsimp only [stNext]; omega, fun _ => rfl⟩
                intro i hi
                dsimp only [stNext, parseUsed] at hi ⊢
                simp only [↓reduceIte] at hi
                by_cases hik : i = st.k
                · subst hik; rw [getD_set_eq_dp _ _ _ (by have := hInv.hlen; omega)]; exact hnvLt1e9
                · rw [getD_set_ne_dp _ _ _ _ (Ne.symm hik)]
                  exact hInv.hWords i (by simp only [parseUsed, hjNz, ↓reduceIte]; omega)
              sym_bind_regs rbN
              exact Reaches.mono_pre (by sep_perm)
                (hReadNext stNext rbN rfl rfl hcNe0 hInvN (by dsimp only [stNext]; omega) hStepEq
                  rfl hw19E hw20E rfl rfl (by dsimp only [rbN, stNext]; rw [trunc32_zext64_dp]; exact hLastrpEq)
                  rfl (by dsimp only [rbN, stNext]; rw [trunc32_zext64_dp, hw25E, ofNat32_add1_dp])
                  (by dsimp only [rbN, stNext]; rfl) (by dsimp only [rbN, stNext]; rfl)
                  hx28E (calleeSavedSimd_of_eq_dp hSimdE))

end VerifiedLibraries.MuslRust
