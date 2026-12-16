/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Delta.Auth1KeyHop
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyStatements
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrap_AuthG0G3
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5RootRo
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyHybrid
import Computational.Proofs.SignalPqxdh.Security.AuthSigHop1KeyA
import Computational.Proofs.GameHop.Advantage
public import Computational.Proofs.SignalPqxdh.Security.AuthSigHop1KeyB -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdComb -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Auth1KeyStatements -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5MkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5G4ToG5 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5GapDhRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SlotPrf -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5ForgeryInt -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyShallowSims -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionsAuth1KeySig -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Pqxdh.Security.HeadlineDelta

/-!
# Conditional one-key `Auth` headline closure (Audit M5 persisted-RO chain)

Defines `Auth1KeyDslFamily` (ten reduction arms) and derives `PqxdhAuth1KeySecureδ` and
`PqxdhCorrectAndSecureWithAuthδ` from costed one-key reductions, the signature hop, and the
Case-C (`DH3`) Gap-DH bad-event bound.
-/

public section

open scoped ENNReal
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security Proofs.SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3

namespace Proofs.SignalPqxdh.Security.PqxdhDelta

/-- Costed one-key `Auth` reduction family bundled with its syntactic/semantic bounds and advantage
transfers from the ten Audit M5 shallow simulators. -/
structure Auth1KeyDslFamily (S : Setup) where
  R : Auth1KeyCostedReductionFamily S
  bounds : Auth1KeyCostedReductionBounds S R
  queryBounds : Auth1KeyReductionQueryBounds S R.eval
  sig_le : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
    GapSigEufCma P P.isValidDhTriple (sigReductionAuth1Key S b A) ≤
      GapSigEufCma P P.isValidDhTriple (R.eval.sig b A)
  gdhSend_le : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
    GapDhWithSign P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhSendAdv S b A) ≤
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.eval.gdhSend b A)
  gdhRecv_le : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
    GapDhWithSign P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A) ≤
      GapDhWithSign P P.isValidDhTriple P.pow8 (R.eval.gdhRecv b A)
  shcr_le : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
    KemShCr P (shcrReductionAuth1Key S b A) ≤ KemShCr P (R.eval.shcr b A)
  ckSend_le : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
    PrfChainKey P (prfCkSendReductionAuth1Key S b A) ≤ PrfChainKey P (R.eval.ckSend b A)
  ckRecv_le : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
    PrfChainKey P (prfCkRecvReductionAuth1Key S b A) ≤ PrfChainKey P (R.eval.ckRecv b A)
  mkSend_le : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
    PrfMsgKeys P (prfMkSendReductionAuth1Key S b A) ≤ PrfMsgKeys P (R.eval.mkSend b A)
  mkRecv_le : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
    PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A) ≤ PrfMsgKeys P (R.eval.mkRecv b A)
  cpa_le : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
    AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A) ≤ AeadIndCpa P (R.eval.cpa b A)
  int_le : ∀ (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
    PrfHmac P (prfHmacReductionAuthM5 S b A) ≤ PrfHmac P (R.eval.int b A)

/-- One-key signature hop bound against `sigReductionAuth1Key`. -/
def Auth1KeySigHopStmt (S : Setup) : Prop :=
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    ∀ (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      |(𝒟[authExpG0_1WithProvFrozen1Key (checkBundleProvenance P) S P A.1].boolBias).toReal -
       (𝒟[authExpG1WithProvFrozen1Key (checkBundleProvenanceExact P) S P A.1].boolBias).toReal|
        ≤ (S.N_id : ℝ) * GapSigEufCmaReal P P.isValidDhTriple (sigReductionAuth1Key S b A)

/-- Per-principal one-key signature hop bound `authSig1KeyPerKBound`. -/
@[expose] def Auth1KeySigPerKStmt (S : Setup) : Prop :=
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    ∀ (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      ∀ k < S.N_id, authSig1KeyPerKBound S P b A k

theorem auth1KeySigHopStmt_of_perK (S : Setup) (h : Auth1KeySigPerKStmt S) :
    Auth1KeySigHopStmt S := fun P hP b A =>
  auth1Key_hop_sigEufCma_frozen_le_of_perK S P b A (h P hP b A)

/-- Case-C (`DH3`) Gap-DH bad-event bound for the one-key latched simulator
`runAuthFgLatchedSim1Key`. -/
def Auth1KeyGapDhAnyStmt (S : Setup) : Prop :=
  ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    ∀ (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b),
      (𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
        pure (badAuthFgDh3Any P b.q_ro x.2.2)] {true}).toReal ≤
      (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhSendAdv S b A)

/-- The advantage-bound component of `pqxdhAuth1KeySecureδ_of`, stated for the family `F.R`. It
keeps the witness family visible, which the form-2 linking corollaries need. -/
theorem pqxdhAuth1KeyReductionBoundδ_of (S : Setup) (F : Auth1KeyDslFamily S)
    (hSig : Auth1KeySigHopStmt S) (hAny : Auth1KeyGapDhAnyStmt S) :
    PqxdhAuth1KeyReductionBoundδ S F.R.eval := by
  intro P hP δ hδ b A
  let R := F.R.eval
  have hd : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
  have hSigR : |(𝒟[authExpG0_1WithProvFrozen1Key (checkBundleProvenance P) S P A.1].boolBias).toReal -
      (𝒟[authExpG1WithProvFrozen1Key (checkBundleProvenanceExact P) S P A.1].boolBias).toReal| ≤
      (S.N_id : ℝ) * GapSigEufCmaReal P P.isValidDhTriple (R.sig b A) :=
    (hSig P hP b A).trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (GapSigEufCma_ne_top _ _ _) (F.sig_le P b A)) (Nat.cast_nonneg _))
  have h03 := auth1Key_hop_G0_G3_le S P hP b A _ hSigR
  have h335 := auth_hop_G3_G3_5_leδ1Key_of_bound S P hP (min δ 1).toReal hδ.min_one_real b A _
    (hAny P hP b A)
  rw [← authM5Adv_g3_5_send_eq S P A.1] at h335
  have h3536 := authM5_hop_G3_5_G3_6_le S P hP b A
  have h3637 := authM5_hop_G3_6_G3_7_le S P b A
  have h3738 := authM5_hop_G3_7_G3_8_le S P hP.toWellFormedPrimitivesδ b A
  have h384 := authM5_hop_G3_8_G4_fn_le S b P hP A
  have h45 := authM5_hop_G4_G5_le S P hP b A
  have hG5 := authM5Adv_g5_eq_zero S P hP A.1
  have htri1 := abs_sub_le (Auth1KeyAdvantageReal S P A.1) (authFixedAdvG3_1Key S P A.1) (authM5Adv .g5 S P A.1)
  have htri2 := abs_sub_le (authFixedAdvG3_1Key S P A.1) (authM5Adv .g3_5_send S P A.1) (authM5Adv .g5 S P A.1)
  have htri3 := abs_sub_le (authM5Adv .g3_5_send S P A.1) (authM5Adv .g3_6_send S P A.1) (authM5Adv .g5 S P A.1)
  have htri4 := abs_sub_le (authM5Adv .g3_6_send S P A.1) (authM5Adv .g3_7_send S P A.1) (authM5Adv .g5 S P A.1)
  have htri5 := abs_sub_le (authM5Adv .g3_7_send S P A.1) (authM5Adv .g3_8_send S P A.1) (authM5Adv .g5 S P A.1)
  have htri6 := abs_sub_le (authM5Adv .g3_8_send S P A.1) (authM5Adv .g4_fn S P A.1) (authM5Adv .g5 S P A.1)
  have hAbs0 : |Auth1KeyAdvantageReal S P A.1 - authM5Adv .g5 S P A.1| =
      Auth1KeyAdvantageReal S P A.1 := by
    rw [hG5, sub_zero, abs_of_nonneg (show 0 ≤ Auth1KeyAdvantageReal S P A.1 from ENNReal.toReal_nonneg)]
  have hGdhMaxNT : max (GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhSend b A))
      (GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhRecv b A)) ≠ ⊤ := by
    simp [GapDhWithSign_ne_top]
  have hCkMaxNT : max (PrfChainKey P (R.ckSend b A)) (PrfChainKey P (R.ckRecv b A)) ≠ ⊤ := by
    simp [PrfChainKey_ne_top]
  have hMkMaxNT : max (PrfMsgKeys P (R.mkSend b A)) (PrfMsgKeys P (R.mkRecv b A)) ≠ ⊤ := by
    simp [PrfMsgKeys_ne_top]
  set epsGdhMax : ℝ := (max (GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhSend b A))
    (GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdhRecv b A))).toReal
  set epsCkMax : ℝ := (max (PrfChainKey P (R.ckSend b A)) (PrfChainKey P (R.ckRecv b A))).toReal
  set epsMkMax : ℝ := (max (PrfMsgKeys P (R.mkSend b A)) (PrfMsgKeys P (R.mkRecv b A))).toReal
  have hGdhMaxNN : 0 ≤ epsGdhMax := ENNReal.toReal_nonneg
  have tGdhSend : 2 * ((S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ)) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhSendAdv S b A) ≤
      2 * ((S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ)) * epsGdhMax :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hGdhMaxNT
      ((F.gdhSend_le P b A).trans (le_max_left _ _))) (by positivity)
  have tGdhRecv : 2 * ((S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A)) ≤
      2 * ((S.N_spk_tot : ℝ) * (S.N_id : ℝ) * epsGdhMax) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hGdhMaxNT
      ((F.gdhRecv_le P b A).trans (le_max_right _ _))) (by positivity)) (by norm_num)
  have tGdhSlack : 0 ≤ 2 * ((S.N_id : ℝ) * (S.N_send_tot : ℝ) +
      (S.N_opk_tot : ℝ) * (S.N_send_opk_tot : ℝ)) * epsGdhMax := by positivity
  have tShCr : (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * KemShCrReal P (shcrReductionAuth1Key S b A) ≤
      (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * KemShCrReal P (R.shcr b A) :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (KemShCr_ne_top _ _) (F.shcr_le P b A)) (by positivity)
  have tCkSend : 2 * (S.N_send_tot : ℝ) * (PrfChainKey P (prfCkSendReductionAuth1Key S b A)).toReal ≤
      2 * (S.N_send_tot : ℝ) * epsCkMax :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hCkMaxNT
      ((F.ckSend_le P b A).trans (le_max_left _ _))) (by positivity)
  have tCkRecv : 2 * ((S.N_recv_tot : ℝ) * (PrfChainKey P (prfCkRecvReductionAuth1Key S b A)).toReal) ≤
      2 * ((S.N_recv_tot : ℝ) * epsCkMax) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hCkMaxNT
      ((F.ckRecv_le P b A).trans (le_max_right _ _))) (by positivity)) (by norm_num)
  have tMkSend : 2 * (S.N_send_tot : ℝ) * (PrfMsgKeys P (prfMkSendReductionAuth1Key S b A)).toReal ≤
      2 * (S.N_send_tot : ℝ) * epsMkMax :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hMkMaxNT
      ((F.mkSend_le P b A).trans (le_max_left _ _))) (by positivity)
  have tMkRecv : 2 * ((S.N_recv_tot : ℝ) * (PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A)).toReal) ≤
      2 * ((S.N_recv_tot : ℝ) * epsMkMax) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hMkMaxNT
      ((F.mkRecv_le P b A).trans (le_max_right _ _))) (by positivity)) (by norm_num)
  have tCpa : 2 * (S.N_send_tot : ℝ) * (AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A)).toReal ≤
      2 * (S.N_send_tot : ℝ) * (AeadIndCpa P (R.cpa b A)).toReal :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (AeadIndCpa_ne_top _ _) (F.cpa_le P b A)) (by positivity)
  have tInt : 2 * (2 * (S.N_sess_tot : ℝ) * (PrfHmac P (prfHmacReductionAuthM5 S b A)).toReal) ≤
      2 * (2 * (S.N_sess_tot : ℝ) * (PrfHmac P (R.int b A)).toReal) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (PrfHmac_ne_top _ _) (F.int_le P b A)) (by positivity)) (by norm_num)
  have hSendColl : (0 : ℝ) ≤ ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 251 := by
    positivity
  have hCollSplit : ((S.N_dh * (S.N_dh - 1) + S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ) /
      (2 : ℝ) ^ 251 = ((S.N_dh * (S.N_dh - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 251 +
        ((S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 251 := by push_cast; ring
  have hSessReal : (S.N_sess_tot : ℝ) = (S.N_send_tot : ℝ) + (S.N_recv_tot : ℝ) := by
    change ((S.N_send_tot + S.N_recv_tot : ℕ) : ℝ) = _; push_cast; rfl
  have hRootRoMerge :
      2 * (S.N_send_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256 +
      2 * ((S.N_recv_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) =
      rootKdfRoTermReal S b.q_roRoot := by unfold rootKdfRoTermReal; rw [hSessReal]; ring
  have hReal : (Auth1KeyAdvantage S P A.1).toReal ≤
      pqxdhAuthAdvantageBoundδReal S b.q_roRoot (min δ 1).toReal
        (GapSigEufCma P P.isValidDhTriple (R.sig b A)).toReal (KemShCr P (R.shcr b A)).toReal
        epsGdhMax epsCkMax epsMkMax
        (AeadIndCpa P (R.cpa b A)).toReal (PrfHmac P (R.int b A)).toReal := by
    clear hSig hAny hSigR
    simp only [Auth1KeyAdvantageReal, GapSigEufCmaReal, KemShCrReal, GapDhWithSignReal] at *
    unfold pqxdhAuthAdvantageBoundδReal pqxdhAuthBoundReal pqxdhKeyIndBoundReal
    rw [hCollSplit, ← hRootRoMerge,
      show 2 * (S.N_sess_tot : ℝ) * epsCkMax =
        2 * (S.N_send_tot : ℝ) * epsCkMax + 2 * ((S.N_recv_tot : ℝ) * epsCkMax) by rw [hSessReal]; ring,
      show 2 * (S.N_sess_tot : ℝ) * epsMkMax =
        2 * (S.N_send_tot : ℝ) * epsMkMax + 2 * ((S.N_recv_tot : ℝ) * epsMkMax) by rw [hSessReal]; ring,
      show 2 * ((S.N_spk_tot : ℝ) * ((S.N_id : ℝ) + (S.N_send_tot : ℝ)) +
          (S.N_id : ℝ) * (S.N_send_tot : ℝ) +
          (S.N_opk_tot : ℝ) * (S.N_send_opk_tot : ℝ)) * epsGdhMax =
        2 * ((S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ)) * epsGdhMax +
        2 * ((S.N_spk_tot : ℝ) * (S.N_id : ℝ) * epsGdhMax) +
        2 * ((S.N_id : ℝ) * (S.N_send_tot : ℝ) +
          (S.N_opk_tot : ℝ) * (S.N_send_opk_tot : ℝ)) * epsGdhMax by ring]
    set_option exponentiation.threshold 512 in linarith
  have hOfReal := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_toReal (Auth1KeyAdvantage_ne_top S P A.1),
    ofReal_pqxdhAuthAdvantageBoundδReal S b.q_roRoot hd
      (GapSigEufCma_ne_top P P.isValidDhTriple (R.sig b A)) (KemShCr_ne_top P (R.shcr b A))
      hGdhMaxNT hCkMaxNT hMkMaxNT
      (AeadIndCpa_ne_top P (R.cpa b A)) (PrfHmac_ne_top P (R.int b A))] at hOfReal
  exact hOfReal.trans (pqxdhAuthAdvantageBoundδ_mono_δ (min_le_left δ 1))

/-- Derives `PqxdhAuth1KeySecureδ S` from an `Auth1KeyDslFamily`, `Auth1KeySigHopStmt`, and
`Auth1KeyGapDhAnyStmt`. -/
theorem pqxdhAuth1KeySecureδ_of (S : Setup) (F : Auth1KeyDslFamily S)
    (hSig : Auth1KeySigHopStmt S) (hAny : Auth1KeyGapDhAnyStmt S) :
    PqxdhAuth1KeySecureδ S :=
  ⟨F.R, F.bounds, F.queryBounds,
    pqxdhAuth1KeyReductionBoundδ_of S F hSig hAny⟩

/-- Derives `PqxdhCorrectAndSecureWithAuthδ` from costed one-key `Auth` families and the signature
and Gap-DH hop bounds. -/
theorem pqxdhCorrectAndSecureWithAuthδ_of (F : ∀ S : Setup, Auth1KeyDslFamily S)
    (hSig : ∀ S : Setup, Auth1KeySigHopStmt S)
    (hAny : ∀ S : Setup, Auth1KeyGapDhAnyStmt S) :
    PqxdhCorrectAndSecureWithAuthδ := by
  intro P S
  exact ⟨wellFormedδ_pqxdhCorrect P, pqxdh_key_indδ S,
    pqxdhAuth1KeySecureδ_of S (F S) (hSig S) (hAny S)⟩

theorem pqxdhCorrectAndSecureWithAuthδ_of_perK (F : ∀ S : Setup, Auth1KeyDslFamily S)
    (hPerK : ∀ S : Setup, Auth1KeySigPerKStmt S)
    (hAny : ∀ S : Setup, Auth1KeyGapDhAnyStmt S) :
    PqxdhCorrectAndSecureWithAuthδ :=
  pqxdhCorrectAndSecureWithAuthδ_of F (fun S => auth1KeySigHopStmt_of_perK S (hPerK S)) hAny

theorem auth1KeyGapDhAnyStmt_holds (S : Setup) : Auth1KeyGapDhAnyStmt S := fun P hP b A =>
  prob_badAuthFgDh3Any_runAuthFgLatchedSim1Key_le_gapDhWithSign S b P hP A

theorem pqxdhCorrectAndSecureWithAuthδ_of_perK' (F : ∀ S : Setup, Auth1KeyDslFamily S)
    (hPerK : ∀ S : Setup, Auth1KeySigPerKStmt S) :
    PqxdhCorrectAndSecureWithAuthδ :=
  pqxdhCorrectAndSecureWithAuthδ_of_perK F hPerK auth1KeyGapDhAnyStmt_holds

end Proofs.SignalPqxdh.Security.PqxdhDelta

#print axioms Proofs.SignalPqxdh.Security.PqxdhDelta.pqxdhAuth1KeySecureδ_of
#print axioms Proofs.SignalPqxdh.Security.PqxdhDelta.pqxdhCorrectAndSecureWithAuthδ_of
#print axioms Proofs.SignalPqxdh.Security.PqxdhDelta.pqxdhCorrectAndSecureWithAuthδ_of_perK
#print axioms Proofs.SignalPqxdh.Security.PqxdhDelta.pqxdhCorrectAndSecureWithAuthδ_of_perK'
