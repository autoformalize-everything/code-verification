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

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Musl `decfloat` Shift-Left Pure Invariants, Measure, & Congruence

Proves ring-buffer invariants, strict termination measure (`< 6000`), fuel stability,
and ring-buffer congruence for `decfloatShiftLeftFuel`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.Pure

namespace VerifiedLibraries.MuslRust

public section

/-! ## 5. Shift-Left Invariant, Measure, & Fuel Exactness (`< 6000`) -/

/-- Strictly decreasing termination measure for `decfloatShiftLeftFuel` (`≤ 3840 < 6000`). -/
@[expose] def shiftLeftMeasure (arr : List (BitVec 32)) (a : Nat) (rp : BitVec 32) : Nat :=
  if rp.toInt < 36 then
    2 * ((36 - rp.toInt).toNat / 9) + (if (ringGet arr a).toNat ≤ 1 then 2 else 1)
  else if rp = 36#32 ∧ (ringGet arr a).toNat ≤ 10384592 then 1
  else 0

private theorem decfloatMul29Step_bounds (x carry nv carry' : BitVec 32)
    (hEq : decfloatMul29Step x carry = (nv, carry'))
    (hx : x.toNat < 2 ^ 30) (hc : carry.toNat < 2 ^ 30) :
    nv.toNat < 2 ^ 30 ∧ carry'.toNat < 2 ^ 30 ∧
    (0 < x.toNat → carry' = 0#32 → 536870912 ≤ nv.toNat) ∧
    (2 ≤ x.toNat → 0 < carry'.toNat) := by
  unfold decfloatMul29Step at hEq
  let tmp : BitVec 64 := BitVec.zeroExtend 64 carry + (BitVec.zeroExtend 64 x <<< 29)
  have htmpNat : tmp.toNat = carry.toNat + x.toNat * 536870912 := by
    dsimp only [tmp]
    have hxsh : (BitVec.zeroExtend 64 x <<< 29).toNat = x.toNat * 536870912 := by
      simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add, hxsh]
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : carry.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have h1e9 : (1000000000#64 : BitVec 64).toNat = 1000000000 :=
    (BitVec.toNat_ofNat 1000000000 64).trans (Nat.mod_eq_of_lt (by omega))
  dsimp only at hEq
  split at hEq
  · rename_i hle0
    have hle : tmp ≤ 1000000000#64 := hle0
    have hnvEq : nv = BitVec.truncate 32 tmp := (Prod.mk.inj hEq).1.symm
    have hcEq : carry' = 0#32 := (Prod.mk.inj hEq).2.symm
    rw [hnvEq, hcEq]
    have hleNat : tmp.toNat ≤ 1000000000 := h1e9 ▸ BitVec.le_def.mp hle
    have hnv : (BitVec.truncate 32 tmp).toNat = tmp.toNat := by
      simp [BitVec.truncate, BitVec.toNat_setWidth]; omega
    refine ⟨by omega, by decide, fun hxPos _ => by omega, fun hx2 => by omega⟩
  · rename_i hle0
    have hle : ¬ (tmp ≤ 1000000000#64) := hle0
    have hnvEq : nv = BitVec.truncate 32 tmp -
        BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32 :=
      (Prod.mk.inj hEq).1.symm
    have hcEq : carry' = BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) :=
      (Prod.mk.inj hEq).2.symm
    rw [hnvEq, hcEq]
    have hgtNat : 1000000000 < tmp.toNat := by
      have : ¬ (tmp.toNat ≤ (1000000000#64 : BitVec 64).toNat) := fun h => hle (BitVec.le_def.mpr h)
      rw [h1e9] at this; omega
    have hqNat : (BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000))).toNat =
        tmp.toNat / 1000000000 := by
      simp [BitVec.truncate]; omega
    have hqPos : 0 < tmp.toNat / 1000000000 := by omega
    have hqLt : tmp.toNat / 1000000000 < 2 ^ 30 := by omega
    have hrNat : (BitVec.truncate 32 tmp - BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32).toNat =
        tmp.toNat % 1000000000 := by
      have h1 : (BitVec.truncate 32 tmp - BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32) =
          BitVec.ofNat 32 (tmp.toNat % 1000000000) := by
        apply BitVec.eq_of_toNat_eq
        have htr : (BitVec.truncate 32 tmp).toNat = tmp.toNat % 2 ^ 32 := by
          simp [BitVec.truncate, BitVec.toNat_setWidth]
        have hqm : (BitVec.truncate 32 (BitVec.ofNat 64 (tmp.toNat / 1000000000)) * 1000000000#32).toNat =
            ((tmp.toNat / 1000000000) * 1000000000) % 2 ^ 32 := by
          rw [BitVec.toNat_mul, hqNat]; rfl
        rw [BitVec.toNat_sub, htr, hqm]
        simp only [BitVec.toNat_ofNat]
        have hmod : tmp.toNat = (tmp.toNat / 1000000000) * 1000000000 + tmp.toNat % 1000000000 := by omega
        omega
      rw [h1]; simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨by omega, by omega, fun _ hc0 => by
      have := congrArg BitVec.toNat hc0; rw [hqNat] at this; simp at this; omega,
      fun _ => by omega⟩

private theorem decfloatShiftLeftInner_inv (a : Nat) (ha : a < 2048) :
    ∀ (steps : Nat) (arr : List (BitVec 32)) (z cur : Nat) (carry : BitVec 32),
      arr.length = 2048 →
      z < 2048 → cur < 2048 → a ≠ z →
      steps = (cur + 2048 - a) % 2048 + 1 →
      (cur + 2048 - a) % 2048 < (z + 2048 - a) % 2048 →
      carry.toNat < 2 ^ 30 →
      0 < (ringGet arr a).toNat →
      (∀ i, inRing2048 a z i → (ringGet arr i).toNat < 2 ^ 30) →
      (inRing2048 a z 2047 ∨ arr.getD 2047 0#32 = 0#32 ∨ a < 1500) →
      let (arr', z', carry') := decfloatShiftLeftInner arr a z steps cur carry
      arr'.length = 2048 ∧ z' < 2048 ∧ a ≠ z' ∧
      (z' + 2048 - a) % 2048 ≤ (z + 2048 - a) % 2048 ∧
      carry'.toNat < 2 ^ 30 ∧
      (∀ i, inRing2048 a z' i → (ringGet arr' i).toNat < 2 ^ 30) ∧
      (carry' = 0#32 → 536870912 ≤ (ringGet arr' a).toNat) ∧
      (2 ≤ (ringGet arr a).toNat → 0 < carry'.toNat) ∧
      (inRing2048 a z' 2047 ∨ arr'.getD 2047 0#32 = 0#32 ∨ a < 1500) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ _ hSteps; omega
  | succ s ih =>
    intro arr z cur carry hlen hz hcur hne hSteps hCurIn hCarry hTop hLimbs h2047
    unfold decfloatShiftLeftInner
    have hCurRing : inRing2048 a z cur := by
      unfold inRing2048; simp only [Nat.mod_eq_of_lt ha]; exact ⟨hcur, hCurIn⟩
    rcases hMulStep : decfloatMul29Step (ringGet arr cur) carry with ⟨nv, carry'⟩
    dsimp only
    have hMul := decfloatMul29Step_bounds (ringGet arr cur) carry nv carry' hMulStep
      (hLimbs cur hCurRing) hCarry
    rcases hMul with ⟨hnvLt, hcarry'Lt, hGe536, hPos2⟩
    let arr' := ringSet arr cur nv
    let z' := if cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a then cur else z
    have hlen' : arr'.length = 2048 := (ringSet_length arr cur nv).trans hlen
    have hz'Lt : z' < 2048 := by dsimp only [z']; split <;> omega
    have hne' : a ≠ z' := by dsimp only [z']; split <;> omega
    have hLenLe : (z' + 2048 - a) % 2048 ≤ (z + 2048 - a) % 2048 := by
      dsimp only [z']; split <;> omega
    have hLimbs' : ∀ i, inRing2048 a z' i → (ringGet arr' i).toNat < 2 ^ 30 := by
      intro i hi
      by_cases hic : i = cur
      · subst hic; rw [ringGet_ringSet_eq _ hlen]; exact hnvLt
      · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]
        have hiOld : inRing2048 a z i := by
          unfold inRing2048 at hi ⊢; simp only [Nat.mod_eq_of_lt ha] at hi ⊢; omega
        exact hLimbs i hiOld
    have h2047'' : inRing2048 a z' 2047 ∨ arr'.getD 2047 0#32 = 0#32 ∨ a < 1500 := by
      by_cases hIn : inRing2048 a z' 2047
      · exact Or.inl hIn
      · by_cases hc2047 : cur = 2047
        · have hshrink : cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a :=
            Classical.byContradiction fun hns => by
              have hz'Eq : z' = z := by dsimp only [z']; simp [hns]
              rw [hz'Eq] at hIn; exact hIn (hc2047 ▸ hCurRing)
          right; left
          have hget := ringGet_ringSet_eq arr hlen 2047 nv
          simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega] at hget
          rw [show arr' = ringSet arr 2047 nv by simp [arr', hc2047], hget, hshrink.2.1]
        · rcases h2047 with hin | h0 | ha15
          · exfalso
            have hshrink : cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a :=
              Classical.byContradiction fun hns => by
                have hz'Eq : z' = z := by dsimp only [z']; simp [hns]
                rw [hz'Eq] at hIn; exact hIn hin
            have hz'Eq : z' = cur := by
              dsimp only [z']
              split
              · rfl
              · rename_i hns; exact absurd hshrink hns
            apply hIn; unfold inRing2048 at hin ⊢
            simp only [Nat.mod_eq_of_lt ha] at hin ⊢; rw [hz'Eq]; omega
          · right; left
            have hget := ringGet_ringSet_ne arr cur 2047 nv (by omega)
            simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega] at hget
            exact hget.trans h0
          · right; right; exact ha15
    by_cases hca : cur = a
    · simp only [hca, ↓reduceIte]
      subst hca
      have hTopNew : ringGet arr' cur = nv := ringGet_ringSet_eq arr hlen cur nv
      refine ⟨hlen', hz'Lt, hne', hLenLe, hcarry'Lt, hLimbs',
        fun hc0 => by rw [hTopNew]; exact hGe536 hTop hc0,
        fun h2 => hPos2 h2, h2047''⟩
    · simp only [hca, ↓reduceIte]
      have hTopKeep : ringGet arr' a = ringGet arr a :=
        ringGet_ringSet_ne arr cur a nv (by omega)
      have hRec := ih arr' z' ((cur + 2047) % 2048) carry'
        hlen' hz'Lt (by omega) hne' (by omega) (by dsimp only [z']; split <;> omega)
        hcarry'Lt (by rw [hTopKeep]; exact hTop) hLimbs' h2047''
      rcases hRecEq : decfloatShiftLeftInner arr' a z' s ((cur + 2047) % 2048) carry' with ⟨arrF, zF, carryF⟩
      rw [hRecEq] at hRec
      dsimp only
      rcases hRec with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩
      exact ⟨r1, r2, r3, by omega, r5, r6, r7, by rw [hTopKeep] at r8; exact r8, r9⟩

theorem decfloatShiftLeftOnce_inv {arr : List (BitVec 32)} {a z : Nat} {rp e2 : BitVec 32}
    (hInv : RingInv arr a z rp) (hNeed : decfloatNeedShiftLeft arr a rp = true) :
    let (arr', a', z', rp', _) := decfloatShiftLeftOnce arr a z rp e2
    RingInv arr' a' z' rp' ∧
    shiftLeftMeasure arr' a' rp' < shiftLeftMeasure arr a rp ∧
    rp'.toInt ≤ 45 := by
  have hNeedP : rp.toInt < 36 ∨ (rp = 36#32 ∧ (ringGet arr a).toNat ≤ 10384592) := by
    unfold decfloatNeedShiftLeft at hNeed
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hNeed
    exact hNeed
  unfold decfloatShiftLeftOnce
  have haMod : a % 2048 = a := Nat.mod_eq_of_lt hInv.ha
  have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hInv.hz
  simp only [haMod, hzMod]
  have h2047' : inRing2048 a z 2047 ∨ arr.getD 2047 0#32 = 0#32 ∨ a < 1500 := by
    rcases hInv.h2047 with ⟨ha15, _⟩ | hin | h0
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inl hin
    · exact Or.inr (Or.inl h0)
  have hInner := decfloatShiftLeftInner_inv a hInv.ha ((z + 2048 - a) % 2048) arr z
    ((z + 2047) % 2048) 0#32 hInv.hlen hInv.hz (by omega) hInv.hne
    (by have := hInv.ha; have := hInv.hz; have := hInv.hne; omega)
    (by have := hInv.ha; have := hInv.hz; have := hInv.hne; omega)
    (by decide) hInv.htop hInv.hLimbs h2047'
  rcases hInEq : decfloatShiftLeftInner arr a z ((z + 2048 - a) % 2048) ((z + 2047) % 2048) 0#32 with ⟨arr1, z1, carry⟩
  rw [hInEq] at hInner
  dsimp only
  rcases hInner with ⟨hlen1, hz1Lt, hne1, _, hcarryLe, hLimbs1, hGe536, hPos2, h2047_1⟩
  by_cases hc0 : carry = 0#32
  · simp only [hc0, ↓reduceIte]
    have hTop1 : 536870912 ≤ (ringGet arr1 a).toNat := hGe536 hc0
    have hOld1 : (ringGet arr a).toNat ≤ 1 := Classical.byContradiction fun h2 => by
      have hpos := hPos2 (by omega)
      rw [hc0] at hpos; simp at hpos
    have hRpLe36 : rp.toInt ≤ 36 := by
      rcases hNeedP with h | ⟨rfl, _⟩
      · omega
      · decide
    have hGood : Good2047 arr1 a z1 rp := by
      rcases h2047_1 with hin | h0 | ha15
      · exact Or.inr (Or.inl hin)
      · exact Or.inr (Or.inr h0)
      · exact Or.inl ⟨by omega, by omega⟩
    refine ⟨⟨hlen1, hInv.ha, hz1Lt, hne1, by omega, hLimbs1, hInv.hMod9, hInv.hRpLo, by omega, hGood⟩,
      ?_, by omega⟩
    unfold shiftLeftMeasure
    rcases hNeedP with hlt | ⟨rfl, hle⟩
    · simp only [hlt, ↓reduceIte, hOld1, show ¬ ((ringGet arr1 a).toNat ≤ 1) by omega]; omega
    · have h36 : ¬ ((36#32 : BitVec 32).toInt < 36) := by decide
      simp only [h36, ↓reduceIte, hle, and_self, show ¬ ((ringGet arr1 a).toNat ≤ 10384592) by omega, and_false]
      omega
  · simp only [hc0, ↓reduceIte]
    have hCarryPos : 0 < carry.toNat := Nat.pos_of_ne_zero fun h0 => hc0 (BitVec.eq_of_toNat_eq h0)
    have hRp'Int : (rp + 9#32).toInt = rp.toInt + 9 := by
      have hRpLe36 : rp.toInt ≤ 36 := by
        rcases hNeedP with h | ⟨rfl, _⟩
        · omega
        · decide
      rw [BitVec.toInt_add]
      have : (9#32 : BitVec 32).toInt = 9 := by decide
      rw [this, Int.bmod_eq_of_le (by have := hInv.hRpLo; omega) (by omega)]
    have hRp'Mod9 : (rp + 9#32).toInt % 9 = 0 := by have := hInv.hMod9; omega
    let a' := (a + 2047) % 2048
    have ha'Lt : a' < 2048 := by omega
    have hMeas : ∀ arrF, (ringGet arrF a').toNat = carry.toNat →
        shiftLeftMeasure arrF a' (rp + 9#32) < shiftLeftMeasure arr a rp := by
      intro arrF hget
      unfold shiftLeftMeasure
      rcases hNeedP with hlt | ⟨rfl, hle⟩
      · have hRpLe27 : rp.toInt ≤ 27 := by have := hInv.hMod9; omega
        by_cases hlt' : (rp + 9#32).toInt < 36
        · simp only [hlt, hlt', ↓reduceIte]
          split <;> split <;> omega
        · have hEq36 : rp + 9#32 = 36#32 := by
            apply BitVec.eq_of_toInt_eq
            have h36 : (36#32 : BitVec 32).toInt = 36 := by decide
            rw [hRp'Int, h36]; omega
          have h36lt : ¬ ((36#32 : BitVec 32).toInt < 36) := by decide
          rw [hEq36]
          simp only [hlt, h36lt, ↓reduceIte, true_and]
          have hRp27 : rp.toInt = 27 := by omega
          rw [hRp27]
          split <;> split <;> omega
      · have h36 : ¬ ((36#32 : BitVec 32).toInt < 36) := by decide
        have h45lt : ¬ ((36#32 + 9#32 : BitVec 32).toInt < 36) := by decide
        have h45ne : (36#32 + 9#32 : BitVec 32) ≠ 36#32 := by decide
        simp only [h36, h45lt, h45ne, hle, ↓reduceIte, and_self, false_and]
        omega
    have hRpLe36 : rp.toInt ≤ 36 := by
      rcases hNeedP with h | ⟨rfl, _⟩
      · omega
      · decide
    by_cases hfull : z1 = (a + 2047) % 2048
    · simp only [hfull, ↓reduceIte]
      let prev := (a' + 2047) % 2048
      let prev2 := (prev + 2047) % 2048
      let arr2 := ringSet arr1 prev2 (ringGet arr1 prev2 ||| ringGet arr1 prev)
      let arr3 := ringSet arr2 a' carry
      have hlen2 : arr2.length = 2048 := (ringSet_length _ _ _).trans hlen1
      have hlen3 : arr3.length = 2048 := (ringSet_length _ _ _).trans hlen2
      have hTop3 : ringGet arr3 a' = carry := ringGet_ringSet_eq arr2 hlen2 a' carry
      have hPrev2Lt : (ringGet arr1 prev2 ||| ringGet arr1 prev).toNat < 2 ^ 30 := by
        have h1 := hLimbs1 prev2 (by unfold inRing2048; simp only [haMod]; omega)
        have h2 := hLimbs1 prev (by unfold inRing2048; simp only [haMod]; omega)
        rw [BitVec.toNat_or]
        exact Nat.or_lt_two_pow h1 h2
      have hGood3 : Good2047 arr3 a' prev (rp + 9#32) := by
        by_cases hprev2047 : prev = 2047
        · have ha'0 : a' = 0 := by omega
          exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl (by unfold inRing2048; simp only [Nat.mod_eq_of_lt ha'Lt]; omega))
      refine ⟨⟨hlen3, ha'Lt, by omega, by omega, by rw [hTop3]; exact hCarryPos, ?_,
        hRp'Mod9, by have := hInv.hRpLo; omega, by omega, hGood3⟩, hMeas arr3 (by rw [hTop3]), by omega⟩
      intro i hi
      by_cases hia' : i = a'
      · rw [hia', hTop3]; exact hcarryLe
      · rw [ringGet_ringSet_ne arr2 a' i carry (by have := hi.1; dsimp only [a'] at hia'; omega)]
        by_cases hip2 : i = prev2
        · rw [hip2, ringGet_ringSet_eq arr1 hlen1]; exact hPrev2Lt
        · rw [ringGet_ringSet_ne arr1 prev2 i _ (by have := hi.1; dsimp only [prev2, prev, a'] at hip2; omega)]
          apply hLimbs1 i
          unfold inRing2048 at hi ⊢
          simp only [haMod] at hi ⊢; omega
    · simp only [hfull, ↓reduceIte]
      let arr2 := ringSet arr1 a' carry
      have hlen2 : arr2.length = 2048 := (ringSet_length _ _ _).trans hlen1
      have hTop2 : ringGet arr2 a' = carry := ringGet_ringSet_eq arr1 hlen1 a' carry
      have hGood2 : Good2047 arr2 a' z1 (rp + 9#32) := by
        by_cases ha0 : a = 0
        · have ha'2047 : a' = 2047 := by dsimp only [a']; omega
          exact Or.inr (Or.inl (by unfold inRing2048; rw [ha'2047]; omega))
        · rcases h2047_1 with hin | h0 | ha15
          · refine Or.inr (Or.inl ?_)
            unfold inRing2048 at hin ⊢
            simp only [haMod, Nat.mod_eq_of_lt ha'Lt] at hin ⊢; omega
          · by_cases ha'2047 : a' = 2047
            · exact Or.inr (Or.inl (by unfold inRing2048; rw [ha'2047]; omega))
            · right; right
              have hget := ringGet_ringSet_ne arr1 a' 2047 carry (by omega)
              simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega] at hget
              exact hget.trans h0
          · refine Or.inl ⟨by dsimp only [a']; omega, by dsimp only [a']; omega⟩
      refine ⟨⟨hlen2, ha'Lt, hz1Lt, Ne.symm hfull, by rw [hTop2]; exact hCarryPos, ?_,
        hRp'Mod9, by have := hInv.hRpLo; omega, by omega, hGood2⟩,
        hMeas arr2 (by rw [hTop2]), by omega⟩
      intro i hi
      by_cases hia' : i = a'
      · rw [hia', hTop2]; omega
      · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]
        apply hLimbs1 i
        unfold inRing2048 at hi ⊢
        simp only [haMod] at hi ⊢; omega

theorem shiftLeftMeasure_le_6000 {arr : List (BitVec 32)} {a z : Nat} {rp : BitVec 32}
    (hInv : RingInv arr a z rp) :
    shiftLeftMeasure arr a rp ≤ 5999 := by
  unfold shiftLeftMeasure
  have := hInv.hRpLo
  split
  · split <;> omega
  · split <;> omega

theorem decfloatShiftLeftFuel_inv_stable :
    ∀ (fuel : Nat) (arr : List (BitVec 32)) (a z : Nat) (rp e2 : BitVec 32),
      RingInv arr a z rp →
      rp.toInt ≤ 8509 →
      shiftLeftMeasure arr a rp ≤ fuel →
      let res := decfloatShiftLeftFuel arr a z rp e2 fuel
      decfloatShiftLeftFuel arr a z rp e2 (fuel + 1) = res ∧
      RingInv res.1 res.2.1 res.2.2.1 res.2.2.2.1 ∧
      decfloatNeedShiftLeft res.1 res.2.1 res.2.2.2.1 = false ∧
      36 ≤ res.2.2.2.1.toInt ∧ res.2.2.2.1.toInt ≤ 8509 := by
  intro fuel
  induction fuel with
  | zero =>
    intro arr a z rp e2 hInv hRpHi hMeas
    have hNotNeed : decfloatNeedShiftLeft arr a rp = false := by
      unfold shiftLeftMeasure at hMeas
      unfold decfloatNeedShiftLeft
      by_cases hlt : rp.toInt < 36
      · simp only [hlt, ↓reduceIte] at hMeas; split at hMeas <;> omega
      · simp only [hlt, ↓reduceIte] at hMeas
        by_cases h36 : rp = 36#32 ∧ (ringGet arr a).toNat ≤ 10384592
        · simp only [h36, and_self, ↓reduceIte] at hMeas; omega
        · simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨hlt, not_and.mp h36 |> fun h => by
            by_cases hr : rp = 36#32
            · exact Or.inr (h hr)
            · exact Or.inl hr⟩
    have hGe36 : 36 ≤ rp.toInt := by
      unfold decfloatNeedShiftLeft at hNotNeed
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hNotNeed
      omega
    simp only [decfloatShiftLeftFuel, hNotNeed, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, hInv, trivial, hGe36, hRpHi⟩
  | succ fuel ih =>
    intro arr a z rp e2 hInv hRpHi hMeas
    by_cases hNeed : decfloatNeedShiftLeft arr a rp = true
    · have hStep := decfloatShiftLeftOnce_inv (e2 := e2) hInv hNeed
      rcases hOnce : decfloatShiftLeftOnce arr a z rp e2 with ⟨arr', a', z', rp', e2'⟩
      rw [hOnce] at hStep
      rcases hStep with ⟨hInv', hMeasLt, hRp45⟩
      have hRec := ih arr' a' z' rp' e2' hInv' (by omega) (by omega)
      simp only [decfloatShiftLeftFuel, hNeed, ↓reduceIte, hOnce]
      exact hRec
    · have hNeedF : decfloatNeedShiftLeft arr a rp = false := by
        cases h : decfloatNeedShiftLeft arr a rp <;> simp_all
      have hGe36 : 36 ≤ rp.toInt := by
        unfold decfloatNeedShiftLeft at hNeedF
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hNeedF
        omega
      simp only [decfloatShiftLeftFuel, hNeedF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, hInv, trivial, hGe36, hRpHi⟩

private theorem decfloatShiftLeftInner_congr (a : Nat) (ha : a < 2048) :
    ∀ (steps : Nat) (arr1 arr2 : List (BitVec 32)) (z cur : Nat) (carry : BitVec 32),
      RingAgree a z arr1 arr2 →
      z < 2048 → cur < 2048 → a ≠ z →
      steps = (cur + 2048 - a) % 2048 + 1 →
      (cur + 2048 - a) % 2048 < (z + 2048 - a) % 2048 →
      let (a1', z1', c1') := decfloatShiftLeftInner arr1 a z steps cur carry
      let (a2', z2', c2') := decfloatShiftLeftInner arr2 a z steps cur carry
      z1' = z2' ∧ c1' = c2' ∧ RingAgree a z1' a1' a2' := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ _ _ hSteps; omega
  | succ s ih =>
    intro arr1 arr2 z cur carry ⟨hl1, hl2, hAg⟩ hz hcur hne hSteps hCurIn
    unfold decfloatShiftLeftInner
    have hCurRing : inRing2048 a z cur := by
      unfold inRing2048; simp only [Nat.mod_eq_of_lt ha]; exact ⟨hcur, hCurIn⟩
    rw [← hAg cur hCurRing]
    rcases decfloatMul29Step (ringGet arr1 cur) carry with ⟨nv, carry'⟩
    let z' := if cur = (z + 2047) % 2048 ∧ nv = 0#32 ∧ cur ≠ a then cur else z
    have hAg' : RingAgree a z' (ringSet arr1 cur nv) (ringSet arr2 cur nv) := by
      refine ⟨(ringSet_length _ _ _).trans hl1, (ringSet_length _ _ _).trans hl2, fun i hi => ?_⟩
      by_cases hic : i = cur
      · subst hic; rw [ringGet_ringSet_eq _ hl1, ringGet_ringSet_eq _ hl2]
      · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega), ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]
        apply hAg i
        unfold inRing2048 at hi ⊢; simp only [Nat.mod_eq_of_lt ha] at hi ⊢
        dsimp only [z'] at hi; split at hi <;> omega
    by_cases hca : cur = a
    · subst hca
      simp only [↓reduceIte, ne_eq, not_true_eq_false, and_false]
      have hz'Eq : z' = z := by dsimp only [z']; simp
      rw [hz'Eq] at hAg'; exact ⟨trivial, trivial, hAg'⟩
    · simp only [hca, ↓reduceIte]
      exact ih _ _ z' ((cur + 2047) % 2048) carry' hAg'
        (by dsimp only [z']; split <;> omega) (by omega)
        (by dsimp only [z']; split <;> omega) (by omega)
        (by dsimp only [z']; split <;> omega)

theorem decfloatShiftLeftOnce_congr {arr1 arr2 : List (BitVec 32)} {a z : Nat} {rp e2 : BitVec 32}
    (ha : a < 2048) (hz : z < 2048) (hne : a ≠ z) (hAg : RingAgree a z arr1 arr2) :
    let (a1', aa1, z1', rp1', e1') := decfloatShiftLeftOnce arr1 a z rp e2
    let (a2', aa2, z2', rp2', e2') := decfloatShiftLeftOnce arr2 a z rp e2
    aa1 = aa2 ∧ z1' = z2' ∧ rp1' = rp2' ∧ e1' = e2' ∧ RingAgree aa1 z1' a1' a2' := by
  unfold decfloatShiftLeftOnce
  have haMod : a % 2048 = a := Nat.mod_eq_of_lt ha
  have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hz
  simp only [haMod, hzMod]
  have hIn := decfloatShiftLeftInner_congr a ha ((z + 2048 - a) % 2048) arr1 arr2 z
    ((z + 2047) % 2048) 0#32 hAg hz (by omega) hne (by omega) (by omega)
  rcases hIn1 : decfloatShiftLeftInner arr1 a z ((z + 2048 - a) % 2048) ((z + 2047) % 2048) 0#32 with ⟨a1, z1, c1⟩
  rcases hIn2 : decfloatShiftLeftInner arr2 a z ((z + 2048 - a) % 2048) ((z + 2047) % 2048) 0#32 with ⟨a2, z2, c2⟩
  rw [hIn1, hIn2] at hIn
  dsimp only
  rcases hIn with ⟨rfl, rfl, hl1, hl2, hAg1⟩
  by_cases hc : c1 = 0#32
  · simp only [hc, ↓reduceIte]; exact ⟨trivial, trivial, trivial, trivial, hl1, hl2, hAg1⟩
  · simp only [hc, ↓reduceIte]
    let a' := (a + 2047) % 2048
    by_cases hfull : z1 = (a + 2047) % 2048
    · simp only [hfull, ↓reduceIte]
      let prev := (a' + 2047) % 2048
      let prev2 := (prev + 2047) % 2048
      have hP1 : ringGet a1 prev = ringGet a2 prev :=
        hAg1 prev (by unfold inRing2048; simp only [haMod]; omega)
      have hP2 : ringGet a1 prev2 = ringGet a2 prev2 :=
        hAg1 prev2 (by unfold inRing2048; simp only [haMod]; omega)
      let v12 := ringGet a1 prev2 ||| ringGet a1 prev
      have hVeq : ringGet a2 prev2 ||| ringGet a2 prev = v12 := by
        dsimp only [v12]; rw [← hP1, ← hP2]
      rw [hVeq]
      refine ⟨trivial, trivial, trivial, trivial, by simp [ringSet_length, hl1], by simp [ringSet_length, hl2], fun i hi => ?_⟩
      by_cases hia' : i = a'
      · rw [hia', ringGet_ringSet_eq _ (by simp [ringSet_length, hl1]),
            ringGet_ringSet_eq _ (by simp [ringSet_length, hl2])]
      · rw [ringGet_ringSet_ne (ringSet a1 prev2 v12) a' i c1 (by have := hi.1; dsimp only [a'] at hia'; omega),
            ringGet_ringSet_ne (ringSet a2 prev2 v12) a' i c1 (by have := hi.1; dsimp only [a'] at hia'; omega)]
        by_cases hip2 : i = prev2
        · rw [hip2, ringGet_ringSet_eq a1 hl1 prev2 v12, ringGet_ringSet_eq a2 hl2 prev2 v12]
        · rw [ringGet_ringSet_ne a1 prev2 i v12 (by have := hi.1; dsimp only [prev2, prev, a'] at hip2; omega),
              ringGet_ringSet_ne a2 prev2 i v12 (by have := hi.1; dsimp only [prev2, prev, a'] at hip2; omega)]
          apply hAg1 i
          unfold inRing2048 at hi ⊢; simp only [haMod] at hi ⊢; omega
    · simp only [hfull, ↓reduceIte]
      refine ⟨trivial, trivial, trivial, trivial, by simp [ringSet_length, hl1], by simp [ringSet_length, hl2], fun i hi => ?_⟩
      by_cases hia' : i = a'
      · rw [hia', ringGet_ringSet_eq _ hl1, ringGet_ringSet_eq _ hl2]
      · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega), ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]
        apply hAg1 i
        unfold inRing2048 at hi ⊢; simp only [haMod] at hi ⊢; omega

theorem decfloatShiftLeftFuel_congr :
    ∀ (fuel : Nat) (arr1 arr2 : List (BitVec 32)) (a z : Nat) (rp e2 : BitVec 32),
      RingInv arr1 a z rp →
      RingAgree a z arr1 arr2 →
      let r1 := decfloatShiftLeftFuel arr1 a z rp e2 fuel
      let r2 := decfloatShiftLeftFuel arr2 a z rp e2 fuel
      r1.2.1 = r2.2.1 ∧ r1.2.2.1 = r2.2.2.1 ∧ r1.2.2.2.1 = r2.2.2.2.1 ∧
      r1.2.2.2.2 = r2.2.2.2.2 ∧ RingAgree r1.2.1 r1.2.2.1 r1.1 r2.1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hAg; exact ⟨rfl, rfl, rfl, rfl, hAg⟩
  | succ fuel ih =>
    intro arr1 arr2 a z rp e2 hInv hAg
    have hTopEq : ringGet arr1 a = ringGet arr2 a :=
      hAg.2.2 a (by unfold inRing2048; simp only [Nat.mod_eq_of_lt hInv.ha]; have := hInv.ha; have := hInv.hz; have := hInv.hne; omega)
    have hNeedEq : decfloatNeedShiftLeft arr1 a rp = decfloatNeedShiftLeft arr2 a rp := by
      unfold decfloatNeedShiftLeft; rw [hTopEq]
    unfold decfloatShiftLeftFuel
    rw [← hNeedEq]
    by_cases hNeed : decfloatNeedShiftLeft arr1 a rp = true
    · simp only [hNeed, ↓reduceIte]
      have hStep := decfloatShiftLeftOnce_inv (e2 := e2) hInv hNeed
      have hC := decfloatShiftLeftOnce_congr (rp := rp) (e2 := e2) hInv.ha hInv.hz hInv.hne hAg
      rcases hO1 : decfloatShiftLeftOnce arr1 a z rp e2 with ⟨a1', aa1, z1', rp1', e1'⟩
      rcases hO2 : decfloatShiftLeftOnce arr2 a z rp e2 with ⟨a2', aa2, z2', rp2', e2'⟩
      rw [hO1] at hStep hC; rw [hO2] at hC
      rcases hC with ⟨rfl, rfl, rfl, rfl, hAg'⟩
      exact ih a1' a2' aa1 z1' rp1' e1' hStep.1 hAg'
    · simp only [hNeed]; exact ⟨rfl, rfl, rfl, rfl, hAg⟩

end

end VerifiedLibraries.MuslRust
