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
# Musl `decfloat` Shift-Right & Round Pure Invariants, Measure, & Congruence

Proves ring-buffer invariants, strict termination measure (`< 60000`), fuel stability,
and ring-buffer congruence for `decfloatShiftRightFuel` and `decfloatRound`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.Pure

namespace VerifiedLibraries.MuslRust

public section

/-! ## 6. Shift-Right Invariant, Measure, & Fuel Exactness (`< 60000`) -/

/-- Strictly decreasing termination measure for `decfloatShiftRightFuel` (`≤ 29232 < 60000`). -/
@[expose] def shiftRightMeasure (arr : List (BitVec 32)) (a : Nat) (rp : BitVec 32) : Nat :=
  31 * ((rp.toInt - 36).toNat / 9) + (Nat.log2 (ringGet arr a).toNat + 1)

private theorem decfloatShiftRight_step_bounds (x carry : BitVec 32)
    (sh : Nat) (mask mul : BitVec 32)
    (hSh : (sh = 1 ∧ mask = 1#32 ∧ mul = 500000000#32) ∨ (sh = 9 ∧ mask = 511#32 ∧ mul = 1953125#32))
    (hx : x.toNat < 2 ^ 30) (hc : carry.toNat ≤ (2 ^ sh - 1) * mul.toNat) :
    let rem := x &&& mask
    let nv := (x >>> sh) + carry
    let carry' := rem * mul
    nv.toNat = x.toNat / 2 ^ sh + carry.toNat ∧
    nv.toNat < 2 ^ 30 ∧
    carry'.toNat = (x.toNat % 2 ^ sh) * mul.toNat ∧
    carry'.toNat ≤ (2 ^ sh - 1) * mul.toNat ∧
    (0 < x.toNat → x.toNat / 2 ^ sh = 0 → 0 < carry'.toNat) := by
  intro rem nv carry'
  rcases hSh with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hmulNat : (500000000#32 : BitVec 32).toNat = 500000000 := by decide
    rw [hmulNat] at hc
    have hrem : rem.toNat = x.toNat % 2 := by
      dsimp only [rem]; rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 by decide]
      exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1
    have hshr : (x >>> 1).toNat = x.toNat / 2 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hnv : nv.toNat = x.toNat / 2 + carry.toNat := by
      dsimp only [nv]; rw [BitVec.toNat_add, hshr]; exact Nat.mod_eq_of_lt (by omega)
    have hc' : carry'.toNat = (x.toNat % 2) * (500000000#32 : BitVec 32).toNat := by
      dsimp only [carry']; rw [BitVec.toNat_mul, hrem, hmulNat]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨hnv, by omega, hc', by rw [hc', hmulNat]; omega, fun hxPos hdiv0 => by rw [hc', hmulNat]; omega⟩
  · have hmulNat : (1953125#32 : BitVec 32).toNat = 1953125 := by decide
    rw [hmulNat] at hc
    have hrem : rem.toNat = x.toNat % 512 := by
      dsimp only [rem]; rw [BitVec.toNat_and, show (511#32 : BitVec 32).toNat = 511 by decide]
      exact Nat.and_two_pow_sub_one_eq_mod x.toNat 9
    have hshr : (x >>> 9).toNat = x.toNat / 512 := by
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hnv : nv.toNat = x.toNat / 512 + carry.toNat := by
      dsimp only [nv]; rw [BitVec.toNat_add, hshr]; exact Nat.mod_eq_of_lt (by omega)
    have hc' : carry'.toNat = (x.toNat % 512) * (1953125#32 : BitVec 32).toNat := by
      dsimp only [carry']; rw [BitVec.toNat_mul, hrem, hmulNat]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨hnv, by omega, hc', by rw [hc', hmulNat]; omega, fun hxPos hdiv0 => by rw [hc', hmulNat]; omega⟩

private theorem decfloatShiftRightInner_tail_inv (a z sh : Nat) (mask mul : BitVec 32)
    (hSh : (sh = 1 ∧ mask = 1#32 ∧ mul = 500000000#32) ∨ (sh = 9 ∧ mask = 511#32 ∧ mul = 1953125#32))
    (ha : a < 2048) (hz : z < 2048) (rp : BitVec 32) :
    ∀ (steps : Nat) (arr : List (BitVec 32)) (cur : Nat) (carry : BitVec 32),
      arr.length = 2048 → cur < 2048 →
      steps = (z + 2048 - cur) % 2048 →
      (steps = 0 → cur = z) →
      (0 < steps → (cur + 2048 - a) % 2048 < (z + 2048 - a) % 2048 ∧ a ≠ z) →
      carry.toNat ≤ (2 ^ sh - 1) * mul.toNat →
      (cur = a → 0 < carry.toNat) →
      (cur ≠ a → a ≠ z → 0 < (ringGet arr a).toNat) →
      (a = z → steps = 0 ∧ 0 < carry.toNat) →
      (∀ i, inRing2048 a z i → (ringGet arr i).toNat < 2 ^ 30) →
      Good2047 arr a z rp →
      let (arr', a', rp', carry') := decfloatShiftRightInner arr a z sh mask mul steps cur rp carry
      arr'.length = 2048 ∧ a' = a ∧ rp' = rp ∧
      carry'.toNat < 2 ^ 30 ∧
      (a = z → 0 < carry'.toNat) ∧
      (a ≠ z → 0 < (ringGet arr' a).toNat) ∧
      (cur ≠ a → ringGet arr' a = ringGet arr a) ∧
      (∀ i, inRing2048 a z i → (ringGet arr' i).toNat < 2 ^ 30) ∧
      Good2047 arr' a z rp := by
  have hBoundLt : (2 ^ sh - 1) * mul.toNat < 2 ^ 30 := by
    rcases hSh with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> decide
  intro steps
  induction steps with
  | zero =>
    intro arr cur carry hlen _ _ hcz _ hCarry hCurA hNeA hAZ hLimbs h2047
    unfold decfloatShiftRightInner
    have hcz' : cur = z := hcz rfl
    refine ⟨hlen, rfl, rfl, by omega, fun haz => (hAZ haz).2,
      fun hne => hNeA (by omega) hne, fun _ => rfl, hLimbs, h2047⟩
  | succ s ih =>
    intro arr cur carry hlen hcur hSteps _ hPos hCarry hCurA hNeA hAZ hLimbs h2047
    unfold decfloatShiftRightInner
    have ⟨hCurIn, hneAZ⟩ := hPos (by omega)
    have hCurRing : inRing2048 a z cur := by
      unfold inRing2048; simp only [Nat.mod_eq_of_lt ha]; exact ⟨hcur, hCurIn⟩
    have hStep := decfloatShiftRight_step_bounds (ringGet arr cur) carry sh mask mul hSh
      (hLimbs cur hCurRing) hCarry
    rcases hStep with ⟨hnvEq, hnvLt, _, hcarry'Le, _⟩
    let nv := (ringGet arr cur >>> sh) + carry
    let carry' := (ringGet arr cur &&& mask) * mul
    have hNotAdv : ¬ (nv = 0#32 ∧ cur = a) := by
      intro ⟨hnv0, hca⟩
      have hpos := hCurA hca
      have h0 := congrArg BitVec.toNat hnv0
      rw [hnvEq] at h0; simp at h0; omega
    dsimp only [nv] at hNotAdv
    simp only [hNotAdv, ↓reduceIte]
    let arr' := ringSet arr cur nv
    have hlen' : arr'.length = 2048 := (ringSet_length _ _ _).trans hlen
    have hTopPos : 0 < (ringGet arr' a).toNat := by
      by_cases hca : cur = a
      · subst hca; rw [ringGet_ringSet_eq _ hlen]; dsimp only [nv]; rw [hnvEq]; exact Nat.add_pos_right _ (hCurA rfl)
      · rw [ringGet_ringSet_ne _ _ _ _ (by omega)]; exact hNeA hca hneAZ
    have hNextNeA : (cur + 1) % 2048 ≠ a := by omega
    have h2047' : Good2047 arr' a z rp := by
      rcases h2047 with h1 | hin | h0
      · exact Or.inl h1
      · exact Or.inr (Or.inl hin)
      · by_cases hc2047 : cur = 2047
        · exact Or.inr (Or.inl (hc2047 ▸ hCurRing))
        · right; right
          have hget := ringGet_ringSet_ne arr cur 2047 nv (by omega)
          simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega] at hget
          exact hget.trans h0
    have hLimbs' : ∀ i, inRing2048 a z i → (ringGet arr' i).toNat < 2 ^ 30 := by
      intro i hi
      by_cases hic : i = cur
      · subst hic; rw [ringGet_ringSet_eq _ hlen]; exact hnvLt
      · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]; exact hLimbs i hi
    have hRec := ih arr' ((cur + 1) % 2048) carry' hlen' (by omega)
      (by omega) (by omega) (by intro hs; exact ⟨by omega, hneAZ⟩)
      hcarry'Le (fun h => absurd h hNextNeA) (fun _ _ => hTopPos)
      (fun h => absurd h hneAZ) hLimbs' h2047'
    rcases hRecEq : decfloatShiftRightInner arr' a z sh mask mul s ((cur + 1) % 2048) rp carry' with ⟨aF, aaF, rpF, cF⟩
    rw [hRecEq] at hRec
    dsimp only
    rcases hRec with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩
    refine ⟨r1, r2, r3, r4, r5, r6, fun hne => ?_, r8, r9⟩
    rw [r7 hNextNeA, ringGet_ringSet_ne _ _ _ _ (by omega)]

private theorem log2_div_lt {n d : Nat} (hn : 0 < n) (hd : 2 ≤ d) (hdiv : 0 < n / d) :
    Nat.log2 (n / d) < Nat.log2 n := by
  have h1 : n / d < n := Nat.div_lt_self hn (by omega)
  have h2 : 2 ^ Nat.log2 (n / d) ≤ n / d := Nat.log2_self_le (by omega)
  have h3 : 2 ^ (Nat.log2 (n / d) + 1) ≤ n := by
    rw [Nat.pow_succ]
    have : 2 * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ hd
    have : d * (n / d) ≤ n := Nat.mul_div_le n d
    omega
  have h4 := (Nat.le_log2 (by omega : n ≠ 0)).mpr h3
  omega

theorem decfloatShiftRightOnce_inv {arr : List (BitVec 32)} {a z : Nat} {rp e2 : BitVec 32}
    (hInv : RingInv arr a z rp) (hRp36 : 36 ≤ rp.toInt) (hRpHi : rp.toInt ≤ 8509)
    (hEx : decfloatExceeds2_113 arr a z rp = true) :
    let (arr', a', z', rp', _) := decfloatShiftRightOnce arr a z rp e2
    RingInv arr' a' z' rp' ∧
    36 ≤ rp'.toInt ∧ rp'.toInt ≤ 8509 ∧
    shiftRightMeasure arr' a' rp' < shiftRightMeasure arr a rp := by
  have haMod : a % 2048 = a := Nat.mod_eq_of_lt hInv.ha
  have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hInv.hz
  have hTop36 : rp.toInt = 36 → 10384593 ≤ (ringGet arr a).toNat := by
    intro hrp
    have hrpEq : rp = 36#32 := by
      apply BitVec.eq_of_toInt_eq; rw [hrp]; decide
    unfold decfloatExceeds2_113 at hEx
    rw [haMod, hzMod, hrpEq] at hEx
    simp only [hInv.hne, ↓reduceIte, ne_eq, not_true_eq_false, decide_false] at hEx
    exact Classical.byContradiction fun hle => by
      simp only [show (ringGet arr a).toNat ≤ 10384592 by omega, ↓reduceIte] at hEx
      cases hEx
  unfold decfloatShiftRightOnce
  simp only [haMod, hzMod]
  let sh := if rp.toInt ≤ 45 then 1 else 9
  let mask : BitVec 32 := if rp.toInt ≤ 45 then 1#32 else 511#32
  let mul : BitVec 32 := if rp.toInt ≤ 45 then 500000000#32 else 1953125#32
  have hShSpec : (sh = 1 ∧ mask = 1#32 ∧ mul = 500000000#32) ∨ (sh = 9 ∧ mask = 511#32 ∧ mul = 1953125#32) := by
    dsimp only [sh, mask, mul]; split
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩
  have hPair : (if rp.toInt ≤ 45 then (1, 1#32, 500000000#32) else (9, 511#32, 1953125#32)) = (sh, mask, mul) := by
    dsimp only [sh, mask, mul]; split <;> rfl
  rw [hPair]
  have hRingLenPos : 0 < (z + 2048 - a) % 2048 := by
    have := hInv.ha; have := hInv.hz; have := hInv.hne; omega
  -- Unfold first iteration (`cur = a`, `carry = 0`) of `decfloatShiftRightInner`
  have hLenEq : (z + 2048 - a) % 2048 = ((z + 2048 - a) % 2048 - 1) + 1 := by omega
  rw [hLenEq]
  unfold decfloatShiftRightInner
  have hARing : inRing2048 a z a := by unfold inRing2048; simp only [haMod]; omega
  have hStep0 := decfloatShiftRight_step_bounds (ringGet arr a) 0#32 sh mask mul hShSpec
    (hInv.hLimbs a hARing) (by simp)
  rcases hStep0 with ⟨hnv0Eq, hnv0Lt, _, hc1Le, hc1Pos⟩
  simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at hnv0Eq
  let nv0 := (ringGet arr a >>> sh) + 0#32
  let carry1 := (ringGet arr a &&& mask) * mul
  let arr0 := ringSet arr a nv0
  have hlen0 : arr0.length = 2048 := (ringSet_length _ _ _).trans hInv.hlen
  by_cases hnv0Zero : nv0 = 0#32
  · -- Top limb became 0: `a` advances by 1 and `rp` drops by 9 (so `rp.toInt ≥ 45`!)
    have hdiv0 : (ringGet arr a).toNat / 2 ^ sh = 0 := by
      have := congrArg BitVec.toNat hnv0Zero; rw [hnv0Eq] at this; exact this
    have hrpGe45 : 45 ≤ rp.toInt := Classical.byContradiction fun hlt => by
      have hrp36 : rp.toInt = 36 := by have := hInv.hMod9; omega
      have hsh1 : sh = 1 := by dsimp only [sh]; simp [show rp.toInt ≤ 45 by omega]
      have hge := hTop36 hrp36
      rw [hsh1] at hdiv0; omega
    have hc1Pos' : 0 < carry1.toNat := hc1Pos hInv.htop hdiv0
    dsimp only [nv0] at hnv0Zero
    simp only [hnv0Zero, and_self, ↓reduceIte]
    let a1 := (a + 1) % 2048
    let rp1 := rp - 9#32
    have hrp1Int : rp1.toInt = rp.toInt - 9 := by
      dsimp only [rp1]; rw [BitVec.toInt_sub]
      have : (9#32 : BitVec 32).toInt = 9 := by decide
      rw [this, Int.bmod_eq_of_le (by omega) (by omega)]
    have hGood0 : Good2047 arr0 a1 z rp1 := by
      rcases hInv.h2047 with ⟨ha15, hsum⟩ | hin | h0
      · exact Or.inl ⟨by dsimp only [a1]; omega, by dsimp only [a1]; rw [hrp1Int]; omega⟩
      · by_cases ha2047 : a = 2047
        · exact Or.inl ⟨by dsimp only [a1]; omega, by dsimp only [a1]; rw [hrp1Int]; omega⟩
        · refine Or.inr (Or.inl ?_)
          unfold inRing2048 at hin ⊢
          simp only [haMod, Nat.mod_eq_of_lt (by omega : a1 < 2048)] at hin ⊢
          dsimp only [a1]; omega
      · by_cases ha2047 : a = 2047
        · exact Or.inl ⟨by dsimp only [a1]; omega, by dsimp only [a1]; rw [hrp1Int]; omega⟩
        · right; right
          have hget := ringGet_ringSet_ne arr a 2047 nv0 (by omega)
          simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega] at hget
          exact hget.trans h0
    have hTail := decfloatShiftRightInner_tail_inv a1 z sh mask mul hShSpec (by omega) hInv.hz rp1
      ((z + 2048 - a) % 2048 - 1) arr0 a1 carry1 hlen0 (by omega)
      (by dsimp only [a1]; have := hInv.ha; have := hInv.hz; have := hInv.hne; omega)
      (by intro h0; dsimp only [a1]; have := hInv.ha; have := hInv.hz; have := hInv.hne; omega)
      (by intro hs; dsimp only [a1]; have := hInv.ha; have := hInv.hz; have := hInv.hne; omega)
      hc1Le (fun _ => hc1Pos') (fun h => absurd rfl h)
      (fun haz => ⟨by dsimp only [a1] at haz; have := hInv.ha; have := hInv.hz; have := hInv.hne; omega, hc1Pos'⟩)
      (fun i hi => by
        have hia : i ≠ a := by
          unfold inRing2048 at hi; dsimp only [a1] at hi
          have := hInv.ha; have := hInv.hz; have := hInv.hne; omega
        rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]
        apply hInv.hLimbs i
        unfold inRing2048 at hi ⊢; simp only [haMod, Nat.mod_eq_of_lt (by omega : a1 < 2048)] at hi ⊢
        dsimp only [a1] at hi; have := hInv.ha; have := hInv.hz; have := hInv.hne; omega)
      hGood0
    rcases hTailEq : decfloatShiftRightInner arr0 a1 z sh mask mul ((z + 2048 - a) % 2048 - 1) a1 rp1 carry1 with ⟨arr1, a1', rp1', carryF⟩
    rw [hTailEq] at hTail
    rcases hTail with ⟨hlen1, ha1Eq, hrp1Eq, hcFLe, hAZPos, hNeTopPos, _, hLimbs1, hGood1⟩
    rw [ha1Eq, hrp1Eq] at hTailEq
    have harr0Eq : ringSet arr a 0#32 = arr0 := by dsimp only [arr0, nv0]; rw [hnv0Zero]
    rw [harr0Eq, hTailEq]
    dsimp only
    have hMeasRp : ∀ arrF, (ringGet arrF a1).toNat < 2 ^ 30 →
        shiftRightMeasure arrF a1 rp1 < shiftRightMeasure arr a rp := by
      intro arrF hlt
      unfold shiftRightMeasure
      have hlog : Nat.log2 (ringGet arrF a1).toNat ≤ 29 := Classical.byContradiction fun hge => by
        have hge' : 30 ≤ Nat.log2 (ringGet arrF a1).toNat := by omega
        have hnz : (ringGet arrF a1).toNat ≠ 0 := fun h0 => by rw [h0] at hge'; simp at hge'
        have := Nat.log2_self_le hnz
        have hpow : 2 ^ 30 ≤ 2 ^ Nat.log2 (ringGet arrF a1).toNat := Nat.pow_le_pow_right (by omega) hge'
        omega
      rw [hrp1Int]; omega
    by_cases hcF0 : carryF = 0#32
    · simp only [hcF0, ↓reduceIte]
      have hne1 : a1 ≠ z := by
        intro heq; have hpos := hAZPos heq; rw [hcF0] at hpos; simp at hpos
      have htop1 := hNeTopPos hne1
      have htopLt := hLimbs1 a1 (by unfold inRing2048; simp only [Nat.mod_eq_of_lt (by omega : a1 < 2048)]; omega)
      refine ⟨⟨hlen1, by omega, hInv.hz, hne1, htop1, hLimbs1, by have := hInv.hMod9; omega,
        by omega, by omega, hGood1⟩, by omega, by omega, hMeasRp arr1 htopLt⟩
    · simp only [hcF0, ↓reduceIte]
      have hcFPos : 0 < carryF.toNat := Nat.pos_of_ne_zero fun h0 => hcF0 (BitVec.eq_of_toNat_eq h0)
      by_cases hWrap : (z + 1) % 2048 = a1
      · simp only [hWrap, ↓reduceIte]
        have hne1 : a1 ≠ z := by omega
        let prev := (z + 2047) % 2048
        let arr2 := ringSet arr1 prev (ringGet arr1 prev ||| 1#32)
        have hlen2 : arr2.length = 2048 := (ringSet_length _ _ _).trans hlen1
        have hLimbs2 : ∀ i, inRing2048 a1 z i → (ringGet arr2 i).toNat < 2 ^ 30 := by
          intro i hi
          by_cases hip : i = prev
          · rw [hip, ringGet_ringSet_eq _ hlen1]
            have h1 := hLimbs1 prev (by unfold inRing2048; simp only [Nat.mod_eq_of_lt (by omega : a1 < 2048)]; omega)
            rw [BitVec.toNat_or]
            exact Nat.or_lt_two_pow h1 (by decide)
          · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; dsimp only [prev] at hip; omega)]; exact hLimbs1 i hi
        have hTop2 : 0 < (ringGet arr2 a1).toNat := by
          by_cases hap : a1 = prev
          · rw [hap, ringGet_ringSet_eq _ hlen1, BitVec.toNat_or]
            simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
            rw [nat_or_one_eq]; split <;> omega
          · rw [ringGet_ringSet_ne _ _ _ _ (by omega)]; exact hNeTopPos hne1
        have hGood2 : Good2047 arr2 a1 z rp1 := by
          rcases hGood1 with h1 | hin | h0
          · exact Or.inl h1
          · exact Or.inr (Or.inl hin)
          · by_cases hp2047 : prev = 2047
            · exact Or.inr (Or.inl (by unfold inRing2048; simp only [Nat.mod_eq_of_lt (by omega : a1 < 2048)]; omega))
            · right; right
              have hget := ringGet_ringSet_ne arr1 prev 2047 (ringGet arr1 prev ||| 1#32) (by omega)
              simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega] at hget
              exact hget.trans h0
        have hTopLt2 := hLimbs2 a1 (by unfold inRing2048; simp only [Nat.mod_eq_of_lt (by omega : a1 < 2048)]; omega)
        refine ⟨⟨hlen2, by omega, hInv.hz, hne1, hTop2, hLimbs2, by have := hInv.hMod9; omega,
          by omega, by omega, hGood2⟩, by omega, by omega, hMeasRp arr2 hTopLt2⟩
      · simp only [hWrap, ↓reduceIte]
        let zNext := (z + 1) % 2048
        let arr2 := ringSet arr1 z carryF
        have hlen2 : arr2.length = 2048 := (ringSet_length _ _ _).trans hlen1
        have hTop2 : 0 < (ringGet arr2 a1).toNat := by
          by_cases haz : a1 = z
          · rw [haz, ringGet_ringSet_eq _ hlen1]; exact hcFPos
          · rw [ringGet_ringSet_ne _ _ _ _ (by omega)]; exact hNeTopPos haz
        have hLimbs2 : ∀ i, inRing2048 a1 zNext i → (ringGet arr2 i).toNat < 2 ^ 30 := by
          intro i hi
          by_cases hiz : i = z
          · subst hiz; rw [ringGet_ringSet_eq _ hlen1]; omega
          · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]
            apply hLimbs1 i
            unfold inRing2048 at hi ⊢; simp only [Nat.mod_eq_of_lt (by omega : a1 < 2048)] at hi ⊢
            dsimp only [zNext] at hi; omega
        have hGood2 : Good2047 arr2 a1 zNext rp1 := by
          by_cases hz2047 : z = 2047
          · exact Or.inr (Or.inl (by unfold inRing2048; simp only [Nat.mod_eq_of_lt (by omega : a1 < 2048)]; dsimp only [zNext]; omega))
          · rcases hGood1 with h1 | hin | h0
            · exact Or.inl h1
            · refine Or.inr (Or.inl ?_)
              unfold inRing2048 at hin ⊢; simp only [Nat.mod_eq_of_lt (by omega : a1 < 2048)] at hin ⊢
              dsimp only [zNext]; omega
            · right; right
              have hget := ringGet_ringSet_ne arr1 z 2047 carryF (by omega)
              simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega] at hget
              exact hget.trans h0
        have hTopLt2 := hLimbs2 a1 (by unfold inRing2048; simp only [Nat.mod_eq_of_lt (by omega : a1 < 2048)]; omega)
        refine ⟨⟨hlen2, by omega, by omega, Ne.symm hWrap, hTop2, hLimbs2, by have := hInv.hMod9; omega,
          by omega, by omega, hGood2⟩, by omega, by omega, hMeasRp arr2 hTopLt2⟩
  · -- Top limb stayed nonzero (`nv0 > 0`): `a` and `rp` unchanged, `log2 x[a]` strictly decreases!
    have hnv0Pos : 0 < nv0.toNat := Nat.pos_of_ne_zero fun h0 => hnv0Zero (BitVec.eq_of_toNat_eq h0)
    dsimp only [nv0] at hnv0Zero
    simp only [hnv0Zero, false_and, ↓reduceIte]
    have hGood0 : Good2047 arr0 a z rp := by
      rcases hInv.h2047 with h1 | hin | h0
      · exact Or.inl h1
      · exact Or.inr (Or.inl hin)
      · by_cases ha2047 : a = 2047
        · exact Or.inr (Or.inl (ha2047 ▸ hARing))
        · right; right
          have hget := ringGet_ringSet_ne arr a 2047 nv0 (by omega)
          simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega] at hget
          exact hget.trans h0
    have hTop0 : ringGet arr0 a = nv0 := ringGet_ringSet_eq arr hInv.hlen a nv0
    have hNextNeA : (a + 1) % 2048 ≠ a := by omega
    have hTail := decfloatShiftRightInner_tail_inv a z sh mask mul hShSpec hInv.ha hInv.hz rp
      ((z + 2048 - a) % 2048 - 1) arr0 ((a + 1) % 2048) carry1 hlen0 (by omega)
      (by have := hInv.ha; have := hInv.hz; have := hInv.hne; omega)
      (by intro h0; have := hInv.ha; have := hInv.hz; have := hInv.hne; omega)
      (by intro hs; have := hInv.ha; have := hInv.hz; have := hInv.hne; omega)
      hc1Le (fun h => absurd h hNextNeA) (fun _ _ => by rw [hTop0]; exact hnv0Pos)
      (fun h => absurd h hInv.hne)
      (fun i hi => by
        by_cases hia : i = a
        · subst hia; rw [hTop0]; exact hnv0Lt
        · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]; exact hInv.hLimbs i hi)
      hGood0
    rcases hTailEq : decfloatShiftRightInner arr0 a z sh mask mul ((z + 2048 - a) % 2048 - 1) ((a + 1) % 2048) rp carry1 with ⟨arr1, a1', rp1', carryF⟩
    rw [hTailEq] at hTail
    rcases hTail with ⟨hlen1, ha1Eq, hrp1Eq, hcFLe, _, hNeTopPos, hTopKeep, hLimbs1, hGood1⟩
    rw [ha1Eq, hrp1Eq]
    dsimp only
    have hTop1Eq : ringGet arr1 a = nv0 := (hTopKeep hNextNeA).trans hTop0
    have hLogLt : Nat.log2 nv0.toNat < Nat.log2 (ringGet arr a).toNat := by
      rw [hnv0Eq]
      have h2pow : 2 ≤ 2 ^ sh := by rcases hShSpec with ⟨hsh, _, _⟩ | ⟨hsh, _, _⟩ <;> (rw [hsh]; decide)
      exact log2_div_lt hInv.htop h2pow (by rw [← hnv0Eq]; exact hnv0Pos)
    by_cases hcF0 : carryF = 0#32
    · simp only [hcF0, ↓reduceIte]
      refine ⟨⟨hlen1, hInv.ha, hInv.hz, hInv.hne, hNeTopPos hInv.hne, hLimbs1, hInv.hMod9,
        hInv.hRpLo, hInv.hRpHi, hGood1⟩, hRp36, hRpHi, ?_⟩
      unfold shiftRightMeasure; rw [hTop1Eq]; omega
    · simp only [hcF0, ↓reduceIte]
      by_cases hWrap : (z + 1) % 2048 = a
      · simp only [hWrap, ↓reduceIte]
        let prev := (z + 2047) % 2048
        let arr2 := ringSet arr1 prev (ringGet arr1 prev ||| 1#32)
        have hlen2 : arr2.length = 2048 := (ringSet_length _ _ _).trans hlen1
        have hPrevNeA : prev ≠ a := by omega
        have hTop2Eq : ringGet arr2 a = nv0 :=
          (ringGet_ringSet_ne arr1 prev a _ (by omega)).trans hTop1Eq
        have hLimbs2 : ∀ i, inRing2048 a z i → (ringGet arr2 i).toNat < 2 ^ 30 := by
          intro i hi
          by_cases hip : i = prev
          · rw [hip, ringGet_ringSet_eq _ hlen1]
            have h1 := hLimbs1 prev (by unfold inRing2048; simp only [haMod]; omega)
            rw [BitVec.toNat_or]
            exact Nat.or_lt_two_pow h1 (by decide)
          · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; dsimp only [prev] at hip; omega)]; exact hLimbs1 i hi
        have hGood2 : Good2047 arr2 a z rp := by
          rcases hGood1 with h1 | hin | h0
          · exact Or.inl h1
          · exact Or.inr (Or.inl hin)
          · by_cases hp2047 : prev = 2047
            · exact Or.inr (Or.inl (by unfold inRing2048; simp only [haMod]; omega))
            · right; right
              have hget := ringGet_ringSet_ne arr1 prev 2047 (ringGet arr1 prev ||| 1#32) (by omega)
              simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega] at hget
              exact hget.trans h0
        refine ⟨⟨hlen2, hInv.ha, hInv.hz, hInv.hne, by rw [hTop2Eq]; exact hnv0Pos, hLimbs2,
          hInv.hMod9, hInv.hRpLo, hInv.hRpHi, hGood2⟩, hRp36, hRpHi, ?_⟩
        unfold shiftRightMeasure; rw [hTop2Eq]; omega
      · simp only [hWrap, ↓reduceIte]
        let zNext := (z + 1) % 2048
        let arr2 := ringSet arr1 z carryF
        have hlen2 : arr2.length = 2048 := (ringSet_length _ _ _).trans hlen1
        have hTop2Eq : ringGet arr2 a = nv0 :=
          (ringGet_ringSet_ne arr1 z a carryF (by omega)).trans hTop1Eq
        have hLimbs2 : ∀ i, inRing2048 a zNext i → (ringGet arr2 i).toNat < 2 ^ 30 := by
          intro i hi
          by_cases hiz : i = z
          · subst hiz; rw [ringGet_ringSet_eq _ hlen1]; omega
          · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]
            apply hLimbs1 i
            unfold inRing2048 at hi ⊢; simp only [haMod] at hi ⊢; dsimp only [zNext] at hi; omega
        have hGood2 : Good2047 arr2 a zNext rp := by
          by_cases hz2047 : z = 2047
          · exact Or.inr (Or.inl (by unfold inRing2048; simp only [haMod]; dsimp only [zNext]; omega))
          · rcases hGood1 with h1 | hin | h0
            · exact Or.inl h1
            · refine Or.inr (Or.inl ?_)
              unfold inRing2048 at hin ⊢; simp only [haMod] at hin ⊢; dsimp only [zNext]; omega
            · right; right
              have hget := ringGet_ringSet_ne arr1 z 2047 carryF (by omega)
              simp only [ringGet, show (2047 : Nat) % 2048 = 2047 by omega] at hget
              exact hget.trans h0
        refine ⟨⟨hlen2, hInv.ha, by omega, Ne.symm hWrap, by rw [hTop2Eq]; exact hnv0Pos, hLimbs2,
          hInv.hMod9, hInv.hRpLo, hInv.hRpHi, hGood2⟩, hRp36, hRpHi, ?_⟩
        unfold shiftRightMeasure; rw [hTop2Eq]; omega

theorem shiftRightMeasure_le_60000 {arr : List (BitVec 32)} {a z : Nat} {rp : BitVec 32}
    (hInv : RingInv arr a z rp) (hRpHi : rp.toInt ≤ 8509) :
    shiftRightMeasure arr a rp ≤ 59999 := by
  unfold shiftRightMeasure
  have htopLt := hInv.hLimbs a (by unfold inRing2048; simp only [Nat.mod_eq_of_lt hInv.ha]; have := hInv.ha; have := hInv.hz; have := hInv.hne; omega)
  have hlog : Nat.log2 (ringGet arr a).toNat ≤ 29 := Classical.byContradiction fun hge => by
    have hge' : 30 ≤ Nat.log2 (ringGet arr a).toNat := by omega
    have := Nat.log2_self_le (n := (ringGet arr a).toNat) (by have := hInv.htop; omega)
    have hpow : 2 ^ 30 ≤ 2 ^ Nat.log2 (ringGet arr a).toNat := Nat.pow_le_pow_right (by omega) hge'
    omega
  omega

theorem decfloatShiftRightFuel_inv_stable :
    ∀ (fuel : Nat) (arr : List (BitVec 32)) (a z : Nat) (rp e2 : BitVec 32),
      RingInv arr a z rp →
      36 ≤ rp.toInt → rp.toInt ≤ 8509 →
      shiftRightMeasure arr a rp ≤ fuel →
      let res := decfloatShiftRightFuel arr a z rp e2 fuel
      decfloatShiftRightFuel arr a z rp e2 (fuel + 1) = res ∧
      RingInv res.1 res.2.1 res.2.2.1 res.2.2.2.1 ∧
      decfloatExceeds2_113 res.1 res.2.1 res.2.2.1 res.2.2.2.1 = false ∧
      res.2.2.2.1 = 36#32 := by
  intro fuel
  induction fuel with
  | zero =>
    intro arr a z rp e2 _ _ _ hMeas
    unfold shiftRightMeasure at hMeas; omega
  | succ fuel ih =>
    intro arr a z rp e2 hInv hRp36 hRpHi hMeas
    by_cases hEx : decfloatExceeds2_113 arr a z rp = true
    · have hStep := decfloatShiftRightOnce_inv (e2 := e2) hInv hRp36 hRpHi hEx
      rcases hOnce : decfloatShiftRightOnce arr a z rp e2 with ⟨arr', a', z', rp', e2'⟩
      rw [hOnce] at hStep
      rcases hStep with ⟨hInv', hRp36', hRpHi', hMeasLt⟩
      have hRec := ih arr' a' z' rp' e2' hInv' hRp36' hRpHi' (by omega)
      simp only [decfloatShiftRightFuel, hEx, ↓reduceIte, hOnce]
      exact hRec
    · have hExF : decfloatExceeds2_113 arr a z rp = false := by
        cases h : decfloatExceeds2_113 arr a z rp <;> simp_all
      have hrp36 : rp = 36#32 := Classical.byContradiction fun hne => by
        unfold decfloatExceeds2_113 at hExF
        have hdec : decide (rp ≠ 36#32) = true := decide_eq_true hne
        repeat (split at hExF <;> first | exact absurd hExF (by simp [hdec]) | skip)
      simp only [decfloatShiftRightFuel, hExF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, hInv, trivial, hrp36⟩

private theorem decfloatShiftRightInner_congr (z sh : Nat) (mask mul : BitVec 32) (hz : z < 2048) :
    ∀ (steps : Nat) (arr1 arr2 : List (BitVec 32)) (a cur : Nat) (rp carry : BitVec 32),
      a < 2048 → cur < 2048 →
      steps = (z + 2048 - cur) % 2048 →
      (steps = 0 → cur = z) →
      (0 < steps → (cur + 2048 - a) % 2048 < (z + 2048 - a) % 2048 ∧ a ≠ z) →
      RingAgree a z arr1 arr2 →
      let (a1', aa1, rp1', c1') := decfloatShiftRightInner arr1 a z sh mask mul steps cur rp carry
      let (a2', aa2, rp2', c2') := decfloatShiftRightInner arr2 a z sh mask mul steps cur rp carry
      aa1 = aa2 ∧ rp1' = rp2' ∧ c1' = c2' ∧ RingAgree aa1 z a1' a2' := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hAg; exact ⟨rfl, rfl, rfl, hAg⟩
  | succ s ih =>
    intro arr1 arr2 a cur rp carry ha hcur hSteps _ hPos ⟨hl1, hl2, hAg⟩
    unfold decfloatShiftRightInner
    have ⟨hCurIn, hneAZ⟩ := hPos (by omega)
    have hCurRing : inRing2048 a z cur := by
      unfold inRing2048; simp only [Nat.mod_eq_of_lt ha]; exact ⟨hcur, hCurIn⟩
    rw [← hAg cur hCurRing]
    let nv := (ringGet arr1 cur >>> sh) + carry
    let carry' := (ringGet arr1 cur &&& mask) * mul
    dsimp only
    by_cases hAdv : (ringGet arr1 cur >>> sh) + carry = 0#32 ∧ cur = a
    · rcases hAdv with ⟨hnv0, hca⟩
      subst hca
      simp only [hnv0, and_self, ↓reduceIte]
      have hAg' : RingAgree ((cur + 1) % 2048) z (ringSet arr1 cur 0#32) (ringSet arr2 cur 0#32) := by
        refine ⟨(ringSet_length _ _ _).trans hl1, (ringSet_length _ _ _).trans hl2, fun i hi => ?_⟩
        by_cases hic : i = cur
        · subst hic; rw [ringGet_ringSet_eq _ hl1, ringGet_ringSet_eq _ hl2]
        · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega), ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]
          apply hAg i
          unfold inRing2048 at hi ⊢; simp only [Nat.mod_eq_of_lt ha] at hi ⊢; omega
      exact ih _ _ ((cur + 1) % 2048) ((cur + 1) % 2048) (rp - 9#32) carry' (by omega) (by omega)
        (by omega) (by omega) (by intro hs; omega) hAg'
    · simp only [hAdv, ↓reduceIte]
      have hAg' : RingAgree a z (ringSet arr1 cur nv) (ringSet arr2 cur nv) := by
        refine ⟨(ringSet_length _ _ _).trans hl1, (ringSet_length _ _ _).trans hl2, fun i hi => ?_⟩
        by_cases hic : i = cur
        · subst hic; rw [ringGet_ringSet_eq _ hl1, ringGet_ringSet_eq _ hl2]
        · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega), ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]
          exact hAg i hi
      exact ih _ _ a ((cur + 1) % 2048) rp carry' ha (by omega)
        (by omega) (by omega) (by intro hs; omega) hAg'

theorem decfloatExceeds2_113_congr {arr1 arr2 : List (BitVec 32)} {a z : Nat} {rp : BitVec 32}
    (ha : a < 2048) (hz : z < 2048) (hAg : RingAgree a z arr1 arr2) :
    decfloatExceeds2_113 arr1 a z rp = decfloatExceeds2_113 arr2 a z rp := by
  have haMod : a % 2048 = a := Nat.mod_eq_of_lt ha
  have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hz
  unfold decfloatExceeds2_113
  simp only [haMod, hzMod]
  by_cases h0 : a = z
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [hAg.2.2 a (by unfold inRing2048; simp only [haMod]; omega)]
    split; · rfl
    split; · rfl
    by_cases h1 : (a + 1) % 2048 = z
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      rw [hAg.2.2 ((a + 1) % 2048) (by unfold inRing2048; simp only [haMod]; omega)]
      split; · rfl
      split; · rfl
      by_cases h2 : (a + 2) % 2048 = z
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        rw [hAg.2.2 ((a + 2) % 2048) (by unfold inRing2048; simp only [haMod]; omega)]
        split; · rfl
        split; · rfl
        by_cases h3 : (a + 3) % 2048 = z
        · simp [h3]
        · simp only [h3, ↓reduceIte]
          rw [hAg.2.2 ((a + 3) % 2048) (by unfold inRing2048; simp only [haMod]; omega)]

theorem decfloatShiftRightOnce_congr {arr1 arr2 : List (BitVec 32)} {a z : Nat} {rp e2 : BitVec 32}
    (ha : a < 2048) (hz : z < 2048) (hne : a ≠ z) (hAg : RingAgree a z arr1 arr2) :
    let (a1', aa1, z1', rp1', e1') := decfloatShiftRightOnce arr1 a z rp e2
    let (a2', aa2, z2', rp2', e2') := decfloatShiftRightOnce arr2 a z rp e2
    aa1 = aa2 ∧ z1' = z2' ∧ rp1' = rp2' ∧ e1' = e2' ∧ RingAgree aa1 z1' a1' a2' := by
  unfold decfloatShiftRightOnce
  have haMod : a % 2048 = a := Nat.mod_eq_of_lt ha
  have hzMod : z % 2048 = z := Nat.mod_eq_of_lt hz
  simp only [haMod, hzMod]
  let sh := if rp.toInt ≤ 45 then 1 else 9
  let mask : BitVec 32 := if rp.toInt ≤ 45 then 1#32 else 511#32
  let mul : BitVec 32 := if rp.toInt ≤ 45 then 500000000#32 else 1953125#32
  have hPair : (if rp.toInt ≤ 45 then (1, 1#32, 500000000#32) else (9, 511#32, 1953125#32)) = (sh, mask, mul) := by
    dsimp only [sh, mask, mul]; split <;> rfl
  rw [hPair]
  have hIn := decfloatShiftRightInner_congr z sh mask mul hz ((z + 2048 - a) % 2048) arr1 arr2 a a rp 0#32
    ha ha rfl (by omega) (by intro _; exact ⟨by omega, hne⟩) hAg
  rcases hIn1 : decfloatShiftRightInner arr1 a z sh mask mul ((z + 2048 - a) % 2048) a rp 0#32 with ⟨a1, aa1, rp1, c1⟩
  rcases hIn2 : decfloatShiftRightInner arr2 a z sh mask mul ((z + 2048 - a) % 2048) a rp 0#32 with ⟨a2, aa2, rp2, c2⟩
  rw [hIn1, hIn2] at hIn
  rcases hIn with ⟨rfl, rfl, rfl, hl1, hl2, hAg1⟩
  by_cases hc : c1 = 0#32
  · simp only [hc, ↓reduceIte]; exact ⟨trivial, trivial, trivial, trivial, hl1, hl2, hAg1⟩
  · simp only [hc, ↓reduceIte]
    by_cases hWrap : (z + 1) % 2048 = aa1
    · simp only [hWrap, ↓reduceIte]
      let prev := (z + 2047) % 2048
      have hPrevEq : ringGet a1 prev = ringGet a2 prev :=
        hAg1 prev (by unfold inRing2048; omega)
      rw [← hPrevEq]
      refine ⟨trivial, trivial, trivial, trivial, by simp [ringSet_length, hl1], by simp [ringSet_length, hl2], fun i hi => ?_⟩
      by_cases hip : i = prev
      · rw [hip, ringGet_ringSet_eq _ hl1, ringGet_ringSet_eq _ hl2]
      · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; dsimp only [prev] at hip; omega),
            ringGet_ringSet_ne _ _ _ _ (by have := hi.1; dsimp only [prev] at hip; omega)]
        exact hAg1 i hi
    · simp only [hWrap, ↓reduceIte]
      refine ⟨trivial, trivial, trivial, trivial, by simp [ringSet_length, hl1], by simp [ringSet_length, hl2], fun i hi => ?_⟩
      by_cases hiz : i = z
      · subst hiz; rw [ringGet_ringSet_eq _ hl1, ringGet_ringSet_eq _ hl2]
      · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega), ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]
        apply hAg1 i
        unfold inRing2048 at hi ⊢; omega

theorem decfloatShiftRightFuel_congr :
    ∀ (fuel : Nat) (arr1 arr2 : List (BitVec 32)) (a z : Nat) (rp e2 : BitVec 32),
      RingInv arr1 a z rp →
      36 ≤ rp.toInt → rp.toInt ≤ 8509 →
      RingAgree a z arr1 arr2 →
      let r1 := decfloatShiftRightFuel arr1 a z rp e2 fuel
      let r2 := decfloatShiftRightFuel arr2 a z rp e2 fuel
      r1.2.1 = r2.2.1 ∧ r1.2.2.1 = r2.2.2.1 ∧ r1.2.2.2.1 = r2.2.2.2.1 ∧
      r1.2.2.2.2 = r2.2.2.2.2 ∧ RingAgree r1.2.1 r1.2.2.1 r1.1 r2.1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ hAg; exact ⟨rfl, rfl, rfl, rfl, hAg⟩
  | succ fuel ih =>
    intro arr1 arr2 a z rp e2 hInv hRp36 hRpHi hAg
    have hExEq := decfloatExceeds2_113_congr (rp := rp) hInv.ha hInv.hz hAg
    unfold decfloatShiftRightFuel
    rw [← hExEq]
    by_cases hEx : decfloatExceeds2_113 arr1 a z rp = true
    · simp only [hEx, ↓reduceIte]
      have hStep := decfloatShiftRightOnce_inv (e2 := e2) hInv hRp36 hRpHi hEx
      have hC := decfloatShiftRightOnce_congr (rp := rp) (e2 := e2) hInv.ha hInv.hz hInv.hne hAg
      rcases hO1 : decfloatShiftRightOnce arr1 a z rp e2 with ⟨a1', aa1, z1', rp1', e1'⟩
      rcases hO2 : decfloatShiftRightOnce arr2 a z rp e2 with ⟨a2', aa2, z2', rp2', e2'⟩
      rw [hO1] at hStep hC; rw [hO2] at hC
      rcases hC with ⟨rfl, rfl, rfl, rfl, hAg'⟩
      exact ih a1' a2' aa1 z1' rp1' e1' hStep.1 hStep.2.1 hStep.2.2.1 hAg'
    · simp only [hEx]; exact ⟨rfl, rfl, rfl, rfl, hAg⟩

/-! ## 7. Round Congruence -/

private theorem ringAgree_pad_step {arr1 arr2 : List (BitVec 32)} {a z k : Nat}
    (ha : a < 2048) (hz : z < 2048) (hk : k < 4)
    (hLen : k ≤ (z + 2048 - a) % 2048)
    (hAg : RingAgree a z arr1 arr2) :
    let idx := (a + k) % 2048
    let (a1', z1') := if idx = z then (ringSet arr1 z 0#32, (z + 1) % 2048) else (arr1, z)
    let (a2', z2') := if idx = z then (ringSet arr2 z 0#32, (z + 1) % 2048) else (arr2, z)
    z1' = z2' ∧ z1' < 2048 ∧ k + 1 ≤ (z1' + 2048 - a) % 2048 ∧
    ringGet a1' idx = ringGet a2' idx ∧ RingAgree a z1' a1' a2' := by
  rcases hAg with ⟨hl1, hl2, hAg⟩
  by_cases hEq : (a + k) % 2048 = z
  · simp only [hEq, ↓reduceIte]
    have hAg' : RingAgree a ((z + 1) % 2048) (ringSet arr1 z 0#32) (ringSet arr2 z 0#32) := by
      refine ⟨(ringSet_length _ _ _).trans hl1, (ringSet_length _ _ _).trans hl2, fun i hi => ?_⟩
      by_cases hiz : i = z
      · subst hiz; rw [ringGet_ringSet_eq _ hl1, ringGet_ringSet_eq _ hl2]
      · rw [ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega), ringGet_ringSet_ne _ _ _ _ (by have := hi.1; omega)]
        apply hAg i; unfold inRing2048 at hi ⊢; simp only [Nat.mod_eq_of_lt ha] at hi ⊢; omega
    refine ⟨trivial, by omega, by omega, ?_, hAg'⟩
    rw [ringGet_ringSet_eq _ hl1, ringGet_ringSet_eq _ hl2]
  · simp only [hEq, ↓reduceIte]
    refine ⟨trivial, hz, by omega, ?_, hl1, hl2, hAg⟩
    exact hAg ((a + k) % 2048) (by unfold inRing2048; simp only [Nat.mod_eq_of_lt ha]; omega)

private def decfloatFrac1 (ops : F128Ops) (a z3 : Nat) (sign : BitVec 32)
    (frac0 : BitVec 128) (w4v : BitVec 32) : BitVec 128 :=
  if (a + 4) % 2048 = z3 then frac0
  else
    let w4 := w4v.toNat
    if w4 ≤ 499999999 then
      if w4 = 0 ∧ (a + 5) % 2048 = z3 then frac0
      else ops.addFn frac0 (f128SignMulF64 sign 0x3fd0000000000000#64)
    else if w4 = 500000000 then
      let rhs := if (a + 5) % 2048 = z3 then 0x3fe0000000000000#64 else 0x3fe8000000000000#64
      ops.addFn frac0 (f128SignMulF64 sign rhs)
    else
      ops.addFn frac0 (f128SignMulF64 sign 0x3fe8000000000000#64)

private theorem decfloatFrac1_eq_of_h4 (ops : F128Ops) (a z3 : Nat) (sign : BitVec 32)
    (w4A w4B : BitVec 32) (h4 : (a + 4) % 2048 = z3) (frac0 : BitVec 128) :
    decfloatFrac1 ops a z3 sign frac0 w4A = decfloatFrac1 ops a z3 sign frac0 w4B := by
  unfold decfloatFrac1; simp only [h4, ↓reduceIte]

private def decfloatRoundTail (ops : F128Ops) (a z3 : Nat) (y3 : BitVec 128)
    (w4v : BitVec 32) (bits emin sign e2 : BitVec 32) :
    BitVec 128 × Option (BitVec 32) :=
  let signF := f128OfInt32 sign
  let yInit := ops.mulFn y3 signF
  let e2Plus113 : BitVec 32 := e2 + 113#32
  let bitsSub : BitVec 32 := e2Plus113 - emin
  let (bits', tiny0) :=
    if bits.toInt ≤ bitsSub.toInt then (bits, false)
    else if bitsSub.msb then (0#32, true)
    else (bitsSub, true)
  let (yPre, frac0, roundTerm) :=
    if 112 < bits'.toInt then
      (yInit, 0#128, 0#128)
    else
      let r1 := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (225#32 - bits'))
      let rt := f128Copysign r1 yInit
      let modArg := f64ToF128 (scalbnF64Model 0x3ff0000000000000#64 (113#32 - bits'))
      let rem := ops.fmodFn yInit modArg
      let ySub := ops.subFn yInit rem
      let yPlus := ops.addFn rt ySub
      (yPlus, rem, rt)
  let i4 := (a + 4) % 2048
  let frac1 := decfloatFrac1 ops a z3 sign frac0 w4v
  let frac2 :=
    if i4 ≠ z3 ∧ 1 < (113#32 - bits').toInt then
      if f128CmpLe (ops.fmodFn frac1 f128One) 0#128 = 0#32 then
        ops.addFn frac1 f128One
      else frac1
    else frac1
  let yRounded := ops.subFn (ops.addFn yPre frac2) roundTerm
  let emax : BitVec 32 := (0#32 - emin) - bits
  let e2Abs : BitVec 32 := e2Plus113 &&& 0x7fffffff#32
  if e2Abs.toInt < (emax - 1#32).toInt then
    (scalbnlModel ops.mulFn yRounded e2, none)
  else
    let (yFinal, e2Final, tiny1) :=
      if (f128CmpGe (f128Abs yRounded) f128Two113).msb then
        (yRounded, e2, tiny0)
      else
        (ops.mulFn yRounded f128Half, e2 + 1#32, if bitsSub = bits' then false else tiny0)
    let isErr : Bool :=
      if (emax + 3#32).toInt ≤ (e2Final + 112#32).toInt then true
      else tiny1 && decide (f128CmpLe frac2 0#128 ≠ 0#32)
    (scalbnlModel ops.mulFn yFinal e2Final, if isErr then some 34#32 else none)

private theorem decfloatRound_eq_tail (ops : F128Ops) (arr : List (BitVec 32)) (a z : Nat)
    (bits emin sign e2 : BitVec 32) (ha : a < 2048) (hz : z < 2048) :
    let (arr0, z0) := if a = z then (ringSet arr z 0#32, (z + 1) % 2048) else (arr, z)
    let (arr1, z1) := if (a + 1) % 2048 = z0 then (ringSet arr0 z0 0#32, (z0 + 1) % 2048) else (arr0, z0)
    let (arr2, z2) := if (a + 2) % 2048 = z1 then (ringSet arr1 z1 0#32, (z1 + 1) % 2048) else (arr1, z1)
    let (arr3, z3) := if (a + 3) % 2048 = z2 then (ringSet arr2 z2 0#32, (z2 + 1) % 2048) else (arr2, z2)
    let y0 := ops.addFn (f128OfUInt32 (ringGet arr0 a)) 0#128
    let y1 := ops.addFn (f128OfUInt32 (ringGet arr1 ((a + 1) % 2048))) (ops.mulFn y0 f128OneE9)
    let y2 := ops.addFn (f128OfUInt32 (ringGet arr2 ((a + 2) % 2048))) (ops.mulFn y1 f128OneE9)
    let y3 := ops.addFn (f128OfUInt32 (ringGet arr3 ((a + 3) % 2048))) (ops.mulFn y2 f128OneE9)
    decfloatRound ops arr a z bits emin sign e2 =
      decfloatRoundTail ops a z3 y3 (ringGet arr3 ((a + 4) % 2048)) bits emin sign e2 := by
  unfold decfloatRound decfloatRoundTail decfloatFrac1
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hz]

theorem decfloatRound_congr (ops : F128Ops) {arr1 arr2 : List (BitVec 32)} {a z : Nat}
    (bits emin sign e2 : BitVec 32)
    (ha : a < 2048) (hz : z < 2048) (hAg : RingAgree a z arr1 arr2) :
    decfloatRound ops arr1 a z bits emin sign e2 = decfloatRound ops arr2 a z bits emin sign e2 := by
  have haMod : a % 2048 = a := Nat.mod_eq_of_lt ha
  have h0 := ringAgree_pad_step ha hz (k := 0) (by omega) (by omega) hAg
  simp only [Nat.add_zero, haMod] at h0
  rcases hp0L : (if a = z then (ringSet arr1 z 0#32, (z + 1) % 2048) else (arr1, z)) with ⟨a0L, z0L⟩
  rcases hp0R : (if a = z then (ringSet arr2 z 0#32, (z + 1) % 2048) else (arr2, z)) with ⟨a0R, z0R⟩
  rw [hp0L, hp0R] at h0; dsimp only at h0
  rcases h0 with ⟨rfl, hz0Lt, hlen0, hg0, hAg0⟩
  have h1 := ringAgree_pad_step ha hz0Lt (k := 1) (by omega) hlen0 hAg0
  dsimp only at h1
  rcases hp1L : (if (a + 1) % 2048 = z0L then (ringSet a0L z0L 0#32, (z0L + 1) % 2048) else (a0L, z0L)) with ⟨a1L, z1L⟩
  rcases hp1R : (if (a + 1) % 2048 = z0L then (ringSet a0R z0L 0#32, (z0L + 1) % 2048) else (a0R, z0L)) with ⟨a1R, z1R⟩
  rw [hp1L, hp1R] at h1; dsimp only at h1
  rcases h1 with ⟨rfl, hz1Lt, hlen1, hg1, hAg1⟩
  have h2 := ringAgree_pad_step ha hz1Lt (k := 2) (by omega) hlen1 hAg1
  dsimp only at h2
  rcases hp2L : (if (a + 2) % 2048 = z1L then (ringSet a1L z1L 0#32, (z1L + 1) % 2048) else (a1L, z1L)) with ⟨a2L, z2L⟩
  rcases hp2R : (if (a + 2) % 2048 = z1L then (ringSet a1R z1L 0#32, (z1L + 1) % 2048) else (a1R, z1L)) with ⟨a2R, z2R⟩
  rw [hp2L, hp2R] at h2; dsimp only at h2
  rcases h2 with ⟨rfl, hz2Lt, hlen2, hg2, hAg2⟩
  have h3 := ringAgree_pad_step ha hz2Lt (k := 3) (by omega) hlen2 hAg2
  dsimp only at h3
  rcases hp3L : (if (a + 3) % 2048 = z2L then (ringSet a2L z2L 0#32, (z2L + 1) % 2048) else (a2L, z2L)) with ⟨a3L, z3L⟩
  rcases hp3R : (if (a + 3) % 2048 = z2L then (ringSet a2R z2L 0#32, (z2L + 1) % 2048) else (a2R, z2L)) with ⟨a3R, z3R⟩
  rw [hp3L, hp3R] at h3; dsimp only at h3
  rcases h3 with ⟨rfl, hz3Lt, hlen3, hg3, hAg3⟩
  have hL := decfloatRound_eq_tail ops arr1 a z bits emin sign e2 ha hz
  have hR := decfloatRound_eq_tail ops arr2 a z bits emin sign e2 ha hz
  dsimp only at hL hR
  rw [hp0L, hp1L, hp2L, hp3L] at hL
  rw [hp0R, hp1R, hp2R, hp3R] at hR
  dsimp only at hL hR
  rw [hL, hR, hg0, hg1, hg2, hg3]
  by_cases h4 : (a + 4) % 2048 = z3L
  · unfold decfloatRoundTail
    simp (config := { zeta := false, zetaHave := false }) only
      [decfloatFrac1_eq_of_h4 ops a z3L sign (ringGet a3L ((a + 4) % 2048)) (ringGet a3R ((a + 4) % 2048)) h4]
  · have hg4 := hAg3.2.2 ((a + 4) % 2048) (by unfold inRing2048; simp only [haMod]; omega)
    rw [hg4]

end

end VerifiedLibraries.MuslRust
