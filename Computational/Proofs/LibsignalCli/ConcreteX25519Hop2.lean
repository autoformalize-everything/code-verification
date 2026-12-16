/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ReadableCommon
public import Computational.Specifications.Session.SpkHop2Red
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import LibsignalBinary.UntrustedSpecs.Crypto.X25519
import Mathlib.Tactic.GCongr
import ToCslib.MeasureTheory.MeasurableSpace.Instances
import VCVio.EvalDist.Monad.Basic

/-!
# Unconditional Concrete X25519 Hop-2 Bounds (`ConcreteX25519Hop2`)

**Checked by Lean.** Discharges the three X25519 Diffie-Hellman terms and the definitional
factorization of `spkSwapSpuriousStepTerm` appearing in `sessionAbstractBound` for `x25519Dh`:
1. `spkSwapSpuriousStepTerm_eq`: `spkSwapSpuriousStepTerm F q = (q : ℝ≥0∞) * spkSwapSpuriousStepUnit F`;
2. `spkSwapHiddenScalarGuessTerm_x25519_le`: `≤ ((6 * q : ℕ) : ℝ≥0∞) * (1 / 2 ^ 250)`;
3. `spkSwapCreationPointHitTerm_x25519_le`: `≤ ((q + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 250)`;
4. `hop2CreateCollTerm_x25519_le`: `≤ ((48 * q : ℕ) : ℝ≥0∞) * (1 / 2 ^ 250)`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Computational.Proofs.LibsignalCli.ConcreteX25519Hop2

open scoped ENNReal
open OracleComp OracleSpec
open CryptoGames.HMAC (ShaState keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoGames.Ratchet.LibsignalInst (vec32)
open CryptoGames.RFC7748 (X25519Pt isX25519SubgroupKey x25519 x25519BaseKey x25519BasePt
  x25519Basepoint x25519Delta x25519Dh x25519Pubkey x25519Ref x25519ZeroKey)
open CryptoVerification.E2E (hop2CreateCollTerm spkSwapCreationPointHitTerm
  spkSwapHiddenScalarGuessTerm spkSwapHybridCount spkSwapSpuriousStepTerm)
open CryptoVerification.LibsignalCli.Readable (spkSwapSpuriousStepUnit)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  montLiftEd_eq_x25519MontToEdwards x25519BasePt_val x25519Dh_base_fiber_prob_le x25519Dh_dh_val
  x25519Dh_inj x25519Dh_zero
)
open VerifiedLibraries.Common (EdPoint clampScalar edAdd edBasepoint edNeg edOnCurve edOrderL
  edSmul edZero fpNeg leBytesToNat natToLeBytes p25519)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519 (isCanonicalX25519 x25519Ref_toList)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519 (clampScalar_eight_mul clampScalar_lt_two_pow_255 x25519Ladder_edToMontU x25519Ladder_mod x25519Pubkey_eq_edNatSmul)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519 (fpNeg_mod_two_of_ne_zero)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519 (edAdd_assoc edAdd_comm edAdd_edNeg_self edAdd_edZero edNatSmul edNatSmul_add edNatSmul_edOrderL_edBasepoint edNatSmul_edZero edNatSmul_mul edNatSmul_one edOnCurve_edBasepoint edOnCurve_edNatSmul edOnCurve_edNeg edOnCurve_x_lt edOrderL_lt_two_pow_256 edSmul_eq_edNatSmul edZero_edAdd)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519 (leBytesToNat_natToLeBytes_of_lt)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519 (edOrderL_odd edOrderL_prime gcd_sixteen_mul_odd_prime two_pow_252_lt_edOrderL)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519 (edToMontU edToMontU_edNeg edToMontU_lt montToEdwards_some_edToMontU montToEdwards_some_ne_edZero montToEdwards_some_onCurve)
open LibsignalBinary.UntrustedSpecs.Crypto.X25519 (edNatSmul_gcd_eq_zero edNatSmul_two_eq_zero_iff edOnCurve_eq_of_edToMontU_eq)

/-! ## 1. Spurious-step factorization and base-point hop-2 bounds -/

/-- Definitional factorization of `spkSwapSpuriousStepTerm` into query count times unit supremum. -/
theorem spkSwapSpuriousStepTerm_eq (F : ShaState → List (BitVec 8) → ShaState) (q : ℕ) :
    spkSwapSpuriousStepTerm F q = (q : ℝ≥0∞) * spkSwapSpuriousStepUnit F := rfl

/-- Unconditional X25519 bound on `spkSwapHiddenScalarGuessTerm`. -/
theorem spkSwapHiddenScalarGuessTerm_x25519_le (q : ℕ) :
    spkSwapHiddenScalarGuessTerm x25519Dh q ≤ ((6 * q : ℕ) : ℝ≥0∞) * (1 / 2 ^ 250) := by
  unfold spkSwapHiddenScalarGuessTerm
  gcongr
  exact iSup_le fun P => x25519Dh_base_fiber_prob_le P

/-- Unconditional X25519 bound on `spkSwapCreationPointHitTerm` via `x25519Dh_inj`. -/
theorem spkSwapCreationPointHitTerm_x25519_le (q : ℕ) :
    spkSwapCreationPointHitTerm x25519Dh q ≤ ((q + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 250) := by
  unfold spkSwapCreationPointHitTerm
  rw [Nat.cast_add, Nat.cast_one]
  gcongr
  refine iSup_le fun a => iSup_le fun T => ?_
  have hset :
      {r : BitVec 256 | x25519Dh.dh a (x25519Dh.dh r x25519Dh.base) = x25519Dh.dh a T} =
        {r : BitVec 256 | x25519Dh.dh r x25519Dh.base = T} :=
    Set.ext fun r => (x25519Dh_inj a).eq_iff
  rw [hset]
  exact x25519Dh_base_fiber_prob_le T

/-! ## 2. Unconditional X25519 bound on `hop2CreateCollTerm` -/

private theorem p25519_lt_256_pow_32 : p25519 < 256 ^ 32 := by
  unfold p25519; decide +kernel

attribute [local irreducible] VerifiedLibraries.Common.fpAdd VerifiedLibraries.Common.fpSub
  VerifiedLibraries.Common.fpMul fpNeg VerifiedLibraries.Common.fpInv
  VerifiedLibraries.Common.recoverXEven edSmul CryptoGames.RFC7748.x25519Ladder

private theorem gcd_two_edOrderL : Nat.gcd 2 edOrderL = 1 := by
  have hodd := edOrderL_odd
  have hle : Nat.gcd 2 edOrderL ≤ 2 := Nat.gcd_le_left edOrderL (by decide)
  have hdvdL : Nat.gcd 2 edOrderL ∣ edOrderL := Nat.gcd_dvd_right 2 edOrderL
  have hpos : 0 < Nat.gcd 2 edOrderL := Nat.gcd_pos_of_pos_left edOrderL (by decide)
  have hne2 : Nat.gcd 2 edOrderL ≠ 2 := fun h2 => by rw [h2] at hdvdL; omega
  omega

private theorem edOnCurve_x_ne_zero_of_prime_order {P : EdPoint}
    (hP : edOnCurve P = true) (hne : P ≠ edZero) (hord : edNatSmul edOrderL P = edZero) :
    P.x ≠ 0 := by
  intro hx0
  have hP2 : edNatSmul 2 P = edZero := (edNatSmul_two_eq_zero_iff hP).mpr hx0
  have h1 := edNatSmul_gcd_eq_zero hP hP2 hord
  rw [gcd_two_edOrderL, edNatSmul_one hP] at h1
  exact hne h1

private theorem edOnCurve_eq_or_edNeg_of_edToMontU_eq {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true)
    (hPx : P.x ≠ 0) (hQx : Q.x ≠ 0)
    (hu : edToMontU P = edToMontU Q) :
    P = Q ∨ P = edNeg Q := by
  by_cases hpar : P.x % 2 = Q.x % 2
  · exact Or.inl (edOnCurve_eq_of_edToMontU_eq hP hQ hPx hQx hu hpar)
  · right
    have hQ_lt : Q.x < p25519 := edOnCurve_x_lt hQ
    have hQ_mod_ne : Q.x % p25519 ≠ 0 := by rw [Nat.mod_eq_of_lt hQ_lt]; omega
    have hNegQx : (edNeg Q).x ≠ 0 := by
      dsimp only [edNeg]
      unfold fpNeg
      rw [Nat.mod_eq_of_lt hQ_lt, Nat.mod_eq_of_lt (by omega)]
      omega
    have hNegPar : P.x % 2 = (edNeg Q).x % 2 := by
      dsimp only [edNeg]
      rw [fpNeg_mod_two_of_ne_zero hQ_mod_ne, Nat.mod_eq_of_lt hQ_lt]
      rcases Nat.mod_two_eq_zero_or_one P.x with h0 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one Q.x with q0 | q1 <;> omega
    exact edOnCurve_eq_of_edToMontU_eq hP (edOnCurve_edNeg hQ) hPx hNegQx
      (hu.trans (edToMontU_edNeg Q).symm) hNegPar

private theorem isX25519SubgroupKey_eq_bool (pk : PublicKey) :
    isX25519SubgroupKey pk =
      (pk == x25519ZeroKey || isCanonicalX25519 pk.bytes.toList) := by
  unfold isX25519SubgroupKey isCanonicalX25519
  have hlen : pk.bytes.toList.length = 32 := pk.bytes.2
  rw [hlen, beq_self_eq_true, Bool.true_and, montLiftEd_eq_x25519MontToEdwards]
  cases LibsignalBinary.UntrustedSpecs.Crypto.X25519.montToEdwards
    pk.bytes.toList 0 <;> rfl

attribute [local irreducible] isX25519SubgroupKey x25519BasePt

private theorem isCanonicalX25519_of_ne_zero {T : X25519Pt} (hT : T ≠ 0) :
    isCanonicalX25519 T.val.bytes.toList = true := by
  have hprop := T.property
  have hz : (0 : X25519Pt).val = x25519ZeroKey := rfl
  have h0 : (T.val == x25519ZeroKey) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    exact hT (Subtype.ext (heq.trans hz.symm))
  rw [isX25519SubgroupKey_eq_bool T.val, h0, Bool.false_or] at hprop
  exact hprop

private theorem vec32_keyToBytes32_toList (k : BitVec 256) :
    (vec32 (keyToBytes32 k)).toList = keyToBytes32 k := by
  simp [vec32, keyToBytes32]

private theorem edNatSmul_edBasepoint_eq_zero_of_dvd {d : ℕ} (hd : edOrderL ∣ d) :
    edNatSmul d edBasepoint = edZero := by
  rcases hd with ⟨k, rfl⟩
  rw [Nat.mul_comm, edNatSmul_mul k edOrderL edOnCurve_edBasepoint,
      edNatSmul_edOrderL_edBasepoint, edNatSmul_edZero]

private theorem match_edPoint_eq_true (m : Option EdPoint) (f : EdPoint → Bool)
    (h : (match m with | none => false | some Q => f Q) = true) :
    ∃ P, m = some P ∧ f P = true := by
  cases m with
  | none => cases h
  | some P => exact ⟨P, rfl, h⟩

private theorem x25519Dh_base_eq_of_dh_eq {T : X25519Pt} (hT : T ≠ 0) {r1 r2 : BitVec 256}
    (h : x25519Dh.dh r1 T = x25519Dh.dh r2 T) :
    x25519Dh.dh r1 x25519Dh.base = x25519Dh.dh r2 x25519Dh.base := by
  have hcan := isCanonicalX25519_of_ne_zero hT
  have hcan_unfold :
      ((T.val.bytes.toList.length == 32 && decide (leBytesToNat T.val.bytes.toList < p25519)) &&
        match LibsignalBinary.UntrustedSpecs.Crypto.X25519.montToEdwards
            T.val.bytes.toList 0 with
        | none => false | some P => edSmul edOrderL P == edZero) = true := hcan
  obtain ⟨_, htail⟩ := (Bool.and_eq_true _ _).mp hcan_unfold
  obtain ⟨P, hlift, hord_beq⟩ :=
    match_edPoint_eq_true _ (fun P => edSmul edOrderL P == edZero) htail
  have hm : edSmul edOrderL P = edZero := beq_iff_eq.mp hord_beq
  have hP_on := montToEdwards_some_onCurve hlift
  have hP_ne := montToEdwards_some_ne_edZero hlift
  have hP_ord : edNatSmul edOrderL P = edZero :=
    (edSmul_eq_edNatSmul edOrderL_lt_two_pow_256 hP_on).symm.trans hm
  have hbytes :
      x25519 (keyToBytes32 r1) T.val.bytes.toList =
        x25519 (keyToBytes32 r2) T.val.bytes.toList := by
    have hv := congrArg (fun Q : X25519Pt => Q.val.bytes.toList) h
    rw [x25519Dh_dh_val, x25519Dh_dh_val, x25519Ref_toList, x25519Ref_toList,
        vec32_keyToBytes32_toList, vec32_keyToBytes32_toList] at hv
    exact hv
  set s1 := clampScalar (keyToBytes32 r1)
  set s2 := clampScalar (keyToBytes32 r2)
  have hx1 :
      x25519 (keyToBytes32 r1) T.val.bytes.toList =
        natToLeBytes 32 (edToMontU (edNatSmul s1 P)) := by
    unfold x25519
    rw [← x25519Ladder_mod, ← montToEdwards_some_edToMontU hlift,
        x25519Ladder_edToMontU (clampScalar_lt_two_pow_255 _) hP_on]
  have hx2 :
      x25519 (keyToBytes32 r2) T.val.bytes.toList =
        natToLeBytes 32 (edToMontU (edNatSmul s2 P)) := by
    unfold x25519
    rw [← x25519Ladder_mod, ← montToEdwards_some_edToMontU hlift,
        x25519Ladder_edToMontU (clampScalar_lt_two_pow_255 _) hP_on]
  rw [hx1, hx2] at hbytes
  have hu : edToMontU (edNatSmul s1 P) = edToMontU (edNatSmul s2 P) := by
    have hl := congrArg leBytesToNat hbytes
    rwa [leBytesToNat_natToLeBytes_of_lt (lt_trans (edToMontU_lt _) p25519_lt_256_pow_32),
         leBytesToNat_natToLeBytes_of_lt (lt_trans (edToMontU_lt _) p25519_lt_256_pow_32)] at hl
  have hs_ne : ∀ r : BitVec 256, edNatSmul (clampScalar (keyToBytes32 r)) P ≠ edZero := by
    intro r h0
    obtain ⟨m, hs_eq, hm0, hm_lt⟩ := clampScalar_eight_mul (keyToBytes32 r)
    have hgcd := gcd_sixteen_mul_odd_prime edOrderL_prime edOrderL_odd hm0
      (Nat.lt_trans hm_lt two_pow_252_lt_edOrderL)
    have h16 : edNatSmul (16 * m) P = edZero := by
      rw [show 16 * m = 2 * clampScalar (keyToBytes32 r) by omega,
          edNatSmul_mul 2 _ hP_on, h0, edNatSmul_edZero]
    have h1 := edNatSmul_gcd_eq_zero hP_on h16 hP_ord
    rw [hgcd, edNatSmul_one hP_on] at h1
    exact hP_ne h1
  have hs1_ord : edNatSmul edOrderL (edNatSmul s1 P) = edZero := by
    rw [← edNatSmul_mul edOrderL s1 hP_on, Nat.mul_comm edOrderL s1,
        edNatSmul_mul s1 edOrderL hP_on, hP_ord, edNatSmul_edZero]
  have hs2_ord : edNatSmul edOrderL (edNatSmul s2 P) = edZero := by
    rw [← edNatSmul_mul edOrderL s2 hP_on, Nat.mul_comm edOrderL s2,
        edNatSmul_mul s2 edOrderL hP_on, hP_ord, edNatSmul_edZero]
  have hpm := edOnCurve_eq_or_edNeg_of_edToMontU_eq
    (edOnCurve_edNatSmul s1 hP_on) (edOnCurve_edNatSmul s2 hP_on)
    (edOnCurve_x_ne_zero_of_prime_order (edOnCurve_edNatSmul s1 hP_on) (hs_ne r1) hs1_ord)
    (edOnCurve_x_ne_zero_of_prime_order (edOnCurve_edNatSmul s2 hP_on) (hs_ne r2) hs2_ord)
    hu
  have hdvd_of_zero : ∀ k : ℕ, edNatSmul k P = edZero → edOrderL ∣ k := by
    intro k hk
    have hg := edNatSmul_gcd_eq_zero hP_on hk hP_ord
    have hdvdL : Nat.gcd k edOrderL ∣ edOrderL := Nat.gcd_dvd_right k edOrderL
    rcases edOrderL_prime.2 _ hdvdL with h1 | hL
    · rw [h1, edNatSmul_one hP_on] at hg
      exact absurd hg hP_ne
    · rw [← hL]
      exact Nat.gcd_dvd_left k edOrderL
  have hu_base :
      edToMontU (edNatSmul s1 edBasepoint) = edToMontU (edNatSmul s2 edBasepoint) := by
    rcases hpm with hpos | hneg
    · by_cases hle : s2 ≤ s1
      · have hsub : edNatSmul (s1 - s2) P = edZero := by
          have hadd : edAdd (edNatSmul (s1 - s2) P) (edNatSmul s2 P) = edNatSmul s2 P := by
            rw [← edNatSmul_add (s1 - s2) s2 hP_on, Nat.sub_add_cancel hle, hpos]
          have hs := congrArg (fun X => edAdd X (edNeg (edNatSmul s2 P))) hadd
          rw [edAdd_assoc (edOnCurve_edNatSmul _ hP_on) (edOnCurve_edNatSmul s2 hP_on)
                (edOnCurve_edNeg (edOnCurve_edNatSmul s2 hP_on)),
              edAdd_edNeg_self (edOnCurve_edNatSmul s2 hP_on),
              edAdd_edZero (edOnCurve_edNatSmul _ hP_on)] at hs
          exact hs
        have hbase_eq : edNatSmul s1 edBasepoint = edNatSmul s2 edBasepoint := by
          rw [← Nat.sub_add_cancel hle, edNatSmul_add (s1 - s2) s2 edOnCurve_edBasepoint,
              edNatSmul_edBasepoint_eq_zero_of_dvd (hdvd_of_zero _ hsub),
              edZero_edAdd (edOnCurve_edNatSmul s2 edOnCurve_edBasepoint)]
        exact congrArg edToMontU hbase_eq
      · have hle' : s1 ≤ s2 := Nat.le_of_not_ge hle
        have hsub : edNatSmul (s2 - s1) P = edZero := by
          have hadd : edAdd (edNatSmul (s2 - s1) P) (edNatSmul s1 P) = edNatSmul s1 P := by
            rw [← edNatSmul_add (s2 - s1) s1 hP_on, Nat.sub_add_cancel hle', ← hpos]
          have hs := congrArg (fun X => edAdd X (edNeg (edNatSmul s1 P))) hadd
          rw [edAdd_assoc (edOnCurve_edNatSmul _ hP_on) (edOnCurve_edNatSmul s1 hP_on)
                (edOnCurve_edNeg (edOnCurve_edNatSmul s1 hP_on)),
              edAdd_edNeg_self (edOnCurve_edNatSmul s1 hP_on),
              edAdd_edZero (edOnCurve_edNatSmul _ hP_on)] at hs
          exact hs
        have hbase_eq : edNatSmul s2 edBasepoint = edNatSmul s1 edBasepoint := by
          rw [← Nat.sub_add_cancel hle', edNatSmul_add (s2 - s1) s1 edOnCurve_edBasepoint,
              edNatSmul_edBasepoint_eq_zero_of_dvd (hdvd_of_zero _ hsub),
              edZero_edAdd (edOnCurve_edNatSmul s1 edOnCurve_edBasepoint)]
        exact congrArg edToMontU hbase_eq.symm
    · have hsum : edNatSmul (s1 + s2) P = edZero := by
        rw [edNatSmul_add s1 s2 hP_on, hneg,
            edAdd_comm (edNeg (edNatSmul s2 P)) (edNatSmul s2 P),
            edAdd_edNeg_self (edOnCurve_edNatSmul s2 hP_on)]
      have hbase_sum :
          edAdd (edNatSmul s1 edBasepoint) (edNatSmul s2 edBasepoint) = edZero := by
        rw [← edNatSmul_add s1 s2 edOnCurve_edBasepoint]
        exact edNatSmul_edBasepoint_eq_zero_of_dvd (hdvd_of_zero _ hsum)
      have hbase_neg : edNatSmul s1 edBasepoint = edNeg (edNatSmul s2 edBasepoint) := by
        have hs := congrArg (fun X => edAdd X (edNeg (edNatSmul s2 edBasepoint))) hbase_sum
        rw [edAdd_assoc (edOnCurve_edNatSmul s1 edOnCurve_edBasepoint)
              (edOnCurve_edNatSmul s2 edOnCurve_edBasepoint)
              (edOnCurve_edNeg (edOnCurve_edNatSmul s2 edOnCurve_edBasepoint)),
            edAdd_edNeg_self (edOnCurve_edNatSmul s2 edOnCurve_edBasepoint),
            edAdd_edZero (edOnCurve_edNatSmul s1 edOnCurve_edBasepoint),
            edZero_edAdd (edOnCurve_edNeg (edOnCurve_edNatSmul s2 edOnCurve_edBasepoint))] at hs
        exact hs
      rw [hbase_neg, edToMontU_edNeg]
  have hpub : x25519Pubkey (keyToBytes32 r1) = x25519Pubkey (keyToBytes32 r2) := by
    rw [x25519Pubkey_eq_edNatSmul, x25519Pubkey_eq_edNatSmul, hu_base]
  have hbase : x25519BaseKey.bytes.toList = x25519Basepoint := rfl
  have hb : x25519Dh.base = x25519BasePt := rfl
  apply Subtype.ext
  rw [hb, x25519Dh_dh_val, x25519Dh_dh_val, x25519BasePt_val]
  apply congrArg PublicKey.mk
  apply List.Vector.eq
  rw [x25519Ref_toList, x25519Ref_toList,
      vec32_keyToBytes32_toList, vec32_keyToBytes32_toList, hbase]
  exact hpub

private theorem x25519Dh_fiber_prob_le_of_ne_zero (T Q : X25519Pt) (hQ : Q ≠ 0) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {r | x25519Dh.dh r T = Q} ≤ x25519Delta := by
  let μ : MeasureTheory.Measure (BitVec 256) := 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))]
  change μ {r | x25519Dh.dh r T = Q} ≤ x25519Delta
  by_cases hT : T = 0
  · subst hT
    have hemp : {r : BitVec 256 | x25519Dh.dh r 0 = Q} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, x25519Dh_zero]
      exact hQ.symm
    rw [hemp, MeasureTheory.measure_empty]
    exact bot_le
  · by_cases hne : ({r : BitVec 256 | x25519Dh.dh r T = Q}).Nonempty
    · obtain ⟨r0, hr0⟩ := hne
      have hsub :
          {r : BitVec 256 | x25519Dh.dh r T = Q} ⊆
            {r : BitVec 256 | x25519Dh.dh r x25519Dh.base = x25519Dh.dh r0 x25519Dh.base} := by
        intro r hr
        exact x25519Dh_base_eq_of_dh_eq hT (hr.trans hr0.symm)
      exact (μ.mono hsub).trans (x25519Dh_base_fiber_prob_le (x25519Dh.dh r0 x25519Dh.base))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, MeasureTheory.measure_empty]
      exact bot_le

/-- Unconditional X25519 bound on `hop2CreateCollTerm`. -/
theorem hop2CreateCollTerm_x25519_le (q : ℕ) :
    hop2CreateCollTerm x25519Dh q ≤ ((48 * q : ℕ) : ℝ≥0∞) * (1 / 2 ^ 250) := by
  unfold hop2CreateCollTerm spkSwapHybridCount
  have hcoef : ((9 - 1 : ℕ) : ℝ≥0∞) * ((6 * q : ℕ) : ℝ≥0∞) = ((48 * q : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_mul]
    congr 1
    omega
  rw [hcoef]
  gcongr
  refine iSup_le fun T => iSup_le fun Q => ?_
  split_ifs with hQ
  · exact bot_le
  · exact x25519Dh_fiber_prob_le_of_ne_zero T Q hQ

end Computational.Proofs.LibsignalCli.ConcreteX25519Hop2
