/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeBase
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCoupling -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCouplingBounds
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStep -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.StatementComposed -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.SendShortC -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEClamp -- proof-setup: allow-public-import
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEClamp2
import VCVio.EvalDist.Monad.Basic

/-!
# Top-Level `SimDeliverForge` Costed Reduction Program

Assembles the top-level `simDeliverForgeRedProg` costed reduction and proves its `GRedBounded`,
query-bound, shortness, guardedness, and `DeliverForge` advantage coupling theorems.-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeProg

open OracleSpec OracleComp
open _root_.ReductionDsl (isGameQuery)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.Ratchet (RootKey)
open _root_.CryptoGames.SM (initState noBobSendInEpoch0)
open _root_.CryptoGames.SM.Thm1 (Mirror)
open _root_.CryptoGames.SM.Construction.DeliverForge
  (MakesAtMostQueriesDF specDF forgeGuessedAdvantageCellPaper forgeBucketAdvantagePaper
   forgeGameBucketPaper sameHdrScheme challSimDF'Paper AdversaryCompDF
   simImplDF'Paper simOraclesDF'Paper simTransmitDF'Paper simChallDF'Paper
   transmitQueryDF challQueryDF fullImplBaseDFPaperBucket withWinEpDF
   fullImplBaseDFPaper oracleImplBaseDFPaper oracleImplPaper)
open _root_.CryptoGames.Ratchet.LibsignalInst (lFig8 lFS LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (SimFig8St SimFig8C SimBaseClampInv SemHook
  deliverForgeSemHook mkPub semDrawSendCoins semSendHook semRecvHook semCorrHook semHandleHook
  simDeliverForgeOracle simDeliverForgeClamp makesAtMostQueries_iff_isGameQuery stateT_lift_run
  runDFM semHandleHook_deliverForge_eq simDeliverForge_eq_bind_runDFM
  simDeliverForgeOracle_inl_eq)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState initSimC simImplC)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement (deliverForgeHook)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState Params)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF GuardedSMDFShort)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes idsOf paramsV1 CellGameClampInv SemHookClampInv
  simBaseClampInv_init cellGameClampInv_init semHandleHook_preserves_clampInv
  transmitImpl_run_none_eq)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (dfFullDec simDeliverForgeClampSan simDeliverForgeClampSanQ simDeliverForgeProgOfStep)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame
  (deliverForgeRunnerSemHook packRunnerDF runRunnerDF_semRecvHook runRunnerDF_semCorrHook)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCoupling
  (idsOf_eq_paramsV1_id simDeliverForgeProgOfStep_eval_sanQ_snap
   forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClampSanQ_eq
   BucketState bucketImplDF bucketImplDF_run runBucketDF runBucketDF_bind
   bucketImplDF_inl bucketImplDF_liftM_probComp bucketRunnerSpec
   forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF
   forgeGameBucketPaper_challSimDF'Paper_simDeliverForgeClampSan_eq)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCouplingBounds
  (simDeliverForgeClampSan_sendAtomicShortDF simDeliverForgeClampSan_guardedSMDFShort)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeBase
  (SimDeliverForgeRedProg simDeliverForgeProgOfStep_gRedBounded
   simDeliverForgeProgOfStep_makesAtMostQueriesDF)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStep
  (dfStepDec simDeliverForgeRawStepSpec)

section TopLevel

abbrev simDeliverForgeRedProg {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    SimDeliverForgeRedProg Pt ℓ C K Dh encPt encT decT lam :=
  simDeliverForgeProgOfStep C K Dh encPt encT decT lam
    (simDeliverForgeRawStepSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).step

theorem simDeliverForgeRedProg_gRedBounded {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (simDeliverForgeRedProg ℓ C K idA idB Dh encPt encT decT lam qep q)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (qep + 1)) := by
  let S := simDeliverForgeRawStepSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  exact simDeliverForgeProgOfStep_gRedBounded C K Dh encPt encT decT lam qep q S.step S.hstep_q
    S.hstep_c S.hstep_d hqep

theorem simDeliverForgeRedProg_eval_san {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    (simDeliverForgeRedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval (fun _ => A) () =
      simDeliverForgeClampSanQ (paramsV1 C K idA idB) ℓ Dh encPt encT decT lam qep q A := by
  let S := simDeliverForgeRawStepSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  dsimp only [simDeliverForgeRedProg]
  refine simDeliverForgeProgOfStep_eval_sanQ_snap C K idA idB Dh encPt encT decT lam
    qep q hℓ S.step (fun t s_raw hb hl hex => ?_) A hq
  have hdec : (dfFullDec (ℓ := ℓ) (Pt := Pt)) = dfStepDec := rfl
  rw [hdec] at hb hl hex ⊢
  exact S.hstep hℓ t s_raw hb hl hex

theorem forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeRedProg_eq
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let P := paramsV1 C K idA idB
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT (idsOf idA idB) 25000 lam
    forgeGuessedAdvantageCellPaper fig (qep + 1)
        sameHdrScheme tL t
        (challSimDF'Paper (2 + 1) (qep + 1)
          ((simDeliverForgeRedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval
            (fun _ => A) ())) =
      forgeGuessedAdvantageCellPaper fig (qep + 1)
        sameHdrScheme tL t
        (challSimDF'Paper (2 + 1) (qep + 1)
          (CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForge
            P ℓ Dh encPt encT decT (idsOf idA idB) lam qep A)) := by
  dsimp only []
  rw [simDeliverForgeRedProg_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  exact forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClampSanQ_eq
    (paramsV1 C K idA idB) Dh encPt encT decT lam qep q tL t (idsOf idA idB)
    (idsOf_eq_paramsV1_id C K idA idB) A hq hq32

end TopLevel

section BucketClamp2

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

@[expose] def deliverForgeBucketSemHook (qep : ℕ) (tL : Option ℕ) (par : Bool) :
    SemHook PQC Pt ℓ unifSpec (List (SimFig8C Pt) × BucketState Pt ℓ) where
  sampleBv256 := ($ᵗ (BitVec 256) : ProbComp (BitVec 256))
  samplePqc := ($ᵗ PQC : ProbComp PQC)
  onSendCoins _ _ exs := pure (exs, exs)
  onTr Q m rc exs := do
    let ((res, ex'), s') ← runBucketDF P Dh encPt encT lam qep tL par
      ((deliverForgeSemHook (PQC := PQC)).onTr Q m rc exs.1) exs.2; return (res, (ex', s'))
  onCh Q m₀ m₁ rc exs := do
    let ((res, ex'), s') ← runBucketDF P Dh encPt encT lam qep tL par
      ((deliverForgeSemHook (PQC := PQC)).onCh Q m₀ m₁ rc exs.1) exs.2; return (res, (ex', s'))
  onDl Q c exs := do
    let ((res, ex'), s') ← runBucketDF P Dh encPt encT lam qep tL par
      ((deliverForgeSemHook (PQC := PQC)).onDl Q c exs.1) exs.2; return (res, (ex', s'))
  onIj Q c exs := do
    let ((res, ex'), s') ← runBucketDF P Dh encPt encT lam qep tL par
      ((deliverForgeSemHook (PQC := PQC)).onIj Q c exs.1) exs.2; return (res, (ex', s'))
  onCr Q exs := do
    let ((res, ex'), s') ← runBucketDF P Dh encPt encT lam qep tL par
      ((deliverForgeSemHook (PQC := PQC)).onCr Q exs.1) exs.2; return (res, (ex', s'))
  onProbe Q c' exs := runBucketDF P Dh encPt encT lam qep tL par
    ((deliverForgeSemHook (PQC := PQC)).onProbe Q c' exs.1) exs.2
  onDeliverPost _ _ _ exs := pure exs

theorem deliverForgeBucketSemHookClampInv (qep B : ℕ) (tL : Option ℕ) (par : Bool) :
    SemHookClampInv B (fun m (exs : List (SimFig8C Pt) × BucketState Pt ℓ) =>
        CellGameClampInv B m exs.2.2.1)
      (deliverForgeBucketSemHook P Dh encPt encT lam qep tL par) :=
  (bucketRunnerSpec P Dh encPt encT lam qep tL par).semHookClampInv B

theorem runBucketDF_semRecvHook (qep B : ℕ) (tL : Option ℕ) (par : Bool)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : List (SimFig8C Pt))
    (s₀ : BucketState Pt ℓ) (Q : Party) (w : Bytes) (isDel : Bool) :
    packRunnerDF <$> runBucketDF P Dh encPt encT lam qep tL par
      (semRecvHook P Dh encPt encT decT lam (deliverForgeSemHook (PQC := PQC)) qep B sC₀ ex₀ Q w isDel) s₀ =
    semRecvHook P Dh encPt encT decT lam (deliverForgeBucketSemHook P Dh encPt encT lam qep tL par)
      qep B sC₀ (ex₀, s₀) Q w isDel :=
  runRunnerDF_semRecvHook (bucketImplDF P Dh encPt encT lam qep tL par)
    P Dh encPt encT lam decT qep B sC₀ ex₀ s₀ Q w isDel

theorem runBucketDF_semCorrHook (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : List (SimFig8C Pt))
    (s₀ : BucketState Pt ℓ) (Q : Party) :
    packRunnerDF <$> runBucketDF P Dh encPt encT lam qep tL par
      (semCorrHook P Dh encT (deliverForgeSemHook (PQC := PQC)) sC₀ ex₀ Q) s₀ =
    semCorrHook P Dh encT (deliverForgeBucketSemHook P Dh encPt encT lam qep tL par)
      sC₀ (ex₀, s₀) Q :=
  runRunnerDF_semCorrHook (bucketImplDF P Dh encPt encT lam qep tL par)
    P Dh encT sC₀ ex₀ s₀ Q

private theorem runBucketDF_send_none (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (Q : Party) (m₀ : LibsignalMsgPublicPart × Plain ℓ) (chal : Option (LibsignalMsgPublicPart × Plain ℓ))
    (rc : Option (BitVec 256)) (ex ex' : List (SimFig8C Pt)) (s s' : BucketState Pt ℓ)
    (hy : ((none, ex'), s') ∈ support (runBucketDF P Dh encPt encT lam qep tL par
        (match chal with
         | none => (deliverForgeSemHook (PQC := PQC)).onTr Q m₀ rc ex
         | some m₁ => (deliverForgeSemHook (PQC := PQC)).onCh Q m₀ m₁ rc ex) s)) :
    ex' = ex ∧ s' = s := by
  rcases s with ⟨mir, gs, w⟩; rcases s' with ⟨mir', gs', w'⟩
  let bImpl := fullImplBaseDFPaperBucket (lFig8 Dh encPt P.C P.codec ℓ encT
    (fun R => if R == Party.A then P.idA else P.idB) 25000 lam) 1 (qep + 1) sameHdrScheme tL par
  have hfl : ∀ x : Bool, (!x && x) = false := fun x => by cases x <;> rfl
  have htail : ∀ (msg : LibsignalMsgPublicPart × Plain ℓ)
      (k : Option (SimFig8C Pt) × Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt) →
        AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)
          (Option (SimFig8C Pt) × Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt))),
      ((none, mir'), gs', w') ∈ support ((simulateQ bImpl
        ((StateT.lift (transmitQueryDF Q msg none)).run mir >>= k)).run (gs, w)) →
      k (none, mir) = pure (none, mir) →
      (∀ c gs₂ w₂, ((none, mir'), gs', w') ∉ support ((simulateQ bImpl (k (some c, mir))).run (gs₂, w₂))) →
      (mir', gs', w') = (mir, gs, w) := by
    intro msg k hmem hk0 hkc
    unfold bImpl transmitQueryDF fullImplBaseDFPaperBucket withWinEpDF
      fullImplBaseDFPaper oracleImplBaseDFPaper oracleImplPaper at hmem
    simp only [stateT_lift_run, query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      simulateQ_bind, simulateQ_query, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_mk, pure_bind, bind_assoc, mem_support_bind_iff] at hmem
    obtain ⟨⟨res₁, gs₂⟩, hbase, h2⟩ := hmem
    rcases res₁ with _ | c
    · rw [hk0] at h2
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
      have hgs_eq := transmitImpl_run_none_eq _ _ _ Q msg none gs gs₂ hbase; subst hgs_eq
      simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h2
      exact Prod.ext h2.1.2 (Prod.ext h2.2.1 h2.2.2)
    · exact absurd h2 (hkc c gs₂ _)
  have hunpack : ∀ (q₀ : (specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)).Domain)
      (f : (specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)).Range q₀ →
        Option (SimFig8C Pt) × List (SimFig8C Pt)),
      (∀ r, (f r).1 = none → (f r).2 = ex) →
      ((none, ex'), (mir', gs', w')) ∈ support (runBucketDF P Dh encPt encT lam qep tL par
        (query (spec := unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
          (BitVec 256) (SimFig8C Pt)) (.inr q₀) >>= fun r => pure (f r)) (mir, gs, w)) →
      ex' = ex ∧ ∃ r, (f r).1 = none ∧ ((r, mir'), gs', w') ∈ support ((simulateQ bImpl
        ((simOraclesDF'Paper (2 + 1) (qep + 1) q₀).run mir)).run (gs, w)) := by
    intro q₀ f hf h
    simp only [runBucketDF, query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      simulateQ_bind, simulateQ_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨⟨r, mir₁, gs₁, w₁⟩, hmem, hf_eq, rfl, rfl, rfl⟩ := h
    rw [bucketImplDF_run] at hmem
    simp only [simImplDF'Paper, QueryImpl.add_apply_inr, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨⟨r', mir₂⟩, gs₂, w₂⟩, hmem, rfl, rfl, rfl, rfl⟩ := hmem
    exact ⟨(by rw [← hf_eq] : (f r).2 = ex').symm.trans (hf r (by rw [← hf_eq])), r, by rw [← hf_eq], hmem⟩
  rcases chal with _ | m₁
  · dsimp only [deliverForgeSemHook, transmitQueryDF] at hy
    obtain ⟨hex, res, hres, hmem⟩ := hunpack _ _ (fun r hr => by rcases r <;> [rfl; cases hr]) hy
    cases res with | some _ => cases hres | none =>
    refine ⟨hex, ?_⟩
    simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, simTransmitDF'Paper,
      StateT.run_bind, StateT.run_get, pure_bind] at hmem
    exact htail m₀ _ hmem (by rcases mir.epMgmt (2 + 1) (qep + 1) Q false <;> rfl)
      (fun c gs₂ w₂ h2 => by
        rcases hep : mir.epMgmt (2 + 1) (qep + 1) Q false with _ | s₁ <;>
          simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure,
            simulateQ_pure, pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2 <;>
          exact Option.some_ne_none _ h2.1.1.symm)
  · dsimp only [deliverForgeSemHook, challQueryDF] at hy
    obtain ⟨hex, res, hres, hmem⟩ := hunpack _ _ (fun r hr => by rcases r <;> [rfl; cases hr]) hy
    cases res with | some _ => cases hres | none =>
    refine ⟨hex, ?_⟩
    simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      simChallDF'Paper, StateT.run_bind, StateT.run_get, pure_bind] at hmem
    rcases hep : mir.epMgmt (2 + 1) (qep + 1) Q false with _ | s₁ <;> simp only [hep] at hmem
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact Prod.ext hmem.1.2 (Prod.ext hmem.2.1 hmem.2.2)
    · cases hsc : s₁.safeCh (2 + 1) Q <;> simp only [hsc] at hmem
      · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        exact Prod.ext hmem.1.2 (Prod.ext hmem.2.1 hmem.2.2)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at hmem
        exact htail (if mir.b then m₁ else m₀) _ hmem rfl (fun c gs₂ w₂ h2 => by
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure,
            pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
          exact Option.some_ne_none _ h2.1.1.symm)

private theorem runBucketDF_semSendHook (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : List (SimFig8C Pt))
    (s₀ : BucketState Pt ℓ) (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) :
    packRunnerDF <$> runBucketDF P Dh encPt encT lam qep tL par
      (semSendHook P Dh encPt encT lam (deliverForgeSemHook (PQC := PQC)) qep sC₀ ex₀ Q m₀ chal r) s₀ =
    semSendHook P Dh encPt encT lam (deliverForgeBucketSemHook P Dh encPt encT lam qep tL par)
      qep sC₀ (ex₀, s₀) Q m₀ chal r := by
  unfold semSendHook; dsimp only []
  cases h1 : (sC₀.base.stopped || sC₀.base.mir.win || !noBobSendInEpoch0 sC₀.base.mir Q)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases sC₀.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
    · rfl
    · dsimp only []; cases h2 : (chal.isSome && !s₁.safeCh 3 Q)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hcoins : runBucketDF P Dh encPt encT lam qep tL par
            (semDrawSendCoins (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) r) s₀ =
          (·, s₀) <$> semDrawSendCoins
            (deliverForgeBucketSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) P Dh encPt encT lam qep tL par) r := by
          rcases r with _ | rq <;>
            simp only [semDrawSendCoins, deliverForgeSemHook, deliverForgeBucketSemHook, runBucketDF,
              simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
              bucketImplDF_liftM_probComp, map_eq_bind_pure_comp, Function.comp_def,
              bind_assoc, pure_bind]
        rw [runBucketDF_bind, hcoins]; simp only [map_bind, bind_map_left]
        refine bind_congr fun ⟨rq, rc⟩ => ?_
        change packRunnerDF <$> runBucketDF P Dh encPt encT lam qep tL par (pure (ex₀, ex₀) >>= _) s₀ =
          (pure ((ex₀, s₀), (ex₀, s₀)) >>= _)
        rw [pure_bind, pure_bind]
        rcases mkPub P sC₀.base Q rq (if s₁.epoch Q ≠ sC₀.base.mir.epoch Q then
            BitVec.ofNat 32 (sC₀.base.mir.idx Q - 1) else sC₀.base.pn Q) with _ | ⟨pq', pub⟩
        · rfl
        · dsimp only []
          rcases chal with _ | m₁ <;>
            simp only [deliverForgeBucketSemHook, runBucketDF, packRunnerDF, simulateQ_bind,
              StateT.run_bind, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] <;>
            (refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨res, ex₂⟩, s₂⟩ hmem => ?_;
             rcases res with _ | c)
          · obtain ⟨_, rfl⟩ := runBucketDF_send_none P Dh encPt encT lam qep tL par Q (pub, m₀) none rc ex₀ ex₂ s₀ s₂ hmem; rfl
          · rfl
          · obtain ⟨_, rfl⟩ := runBucketDF_send_none P Dh encPt encT lam qep tL par Q (pub, m₀) (some (pub, m₁)) rc ex₀ ex₂ s₀ s₂ hmem; rfl
          · rfl
      · rfl
  · rfl

private theorem runBucketDF_semHandleHook (qep B : ℕ) (tL : Option ℕ) (par : Bool)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : List (SimFig8C Pt))
    (s₀ : BucketState Pt ℓ) :
    packRunnerDF <$> runBucketDF P Dh encPt encT lam qep tL par
      (semHandleHook P Dh encPt encT decT lam (deliverForgeSemHook (PQC := PQC)) qep B t sC₀ ex₀) s₀ =
    semHandleHook P Dh encPt encT decT lam
      (deliverForgeBucketSemHook P Dh encPt encT lam qep tL par) qep B t sC₀ (ex₀, s₀) := by
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact runBucketDF_semSendHook P Dh encPt encT lam qep tL par sC₀ ex₀ s₀ Q m₀ none r
  · exact runBucketDF_semSendHook P Dh encPt encT lam qep tL par sC₀ ex₀ s₀ Q m₀ (some m₁) r
  · unfold semHandleHook
    have hp₁ : (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onDeliverPost =
      fun _ _ _ ex => pure ex := rfl
    have hp₂ : (deliverForgeBucketSemHook P Dh encPt encT lam qep tL par (PQC := PQC) (ℓ := ℓ)).onDeliverPost =
      fun _ _ _ ex => pure ex := rfl
    rw [hp₁, hp₂]; simp only [pure_bind, Prod.mk.eta, bind_pure]
    exact runBucketDF_semRecvHook P Dh encPt encT decT lam qep B tL par sC₀ ex₀ s₀ Q w true
  · exact runBucketDF_semRecvHook P Dh encPt encT decT lam qep B tL par sC₀ ex₀ s₀ Q w false
  · exact runBucketDF_semCorrHook P Dh encPt encT lam qep tL par sC₀ ex₀ s₀ Q

private theorem simulateQ_runBucketDF_simDeliverForgeOracle_eq (qep B : ℕ) (tL : Option ℕ)
    (par : Bool) (h232 : 2 ^ 32 ≤ B) {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes) α)
    (m : ℕ) (hm : oa.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)) m)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (SimFig8C Pt))
    (s : BucketState Pt ℓ)
    (hInv : SimBaseClampInv B m sC.base ∧ CellGameClampInv B m s.2.1) :
    runBucketDF P Dh encPt encT lam qep tL par
        ((simulateQ (simDeliverForgeOracle P Dh encPt encT decT lam qep B) oa).run (sC, ex)) s =
      let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
      let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
      let fs := lFS P.C P.codec ℓ encT idOf 25000
      runBucketDF P Dh encPt encT lam qep tL par
        (runDFM (simulateQ (simImplC (P := P) (encT := encT) (decT := decT) (qep := qep)
          (fig := fig) (fs := fs) (H := deliverForgeHook Pt ℓ) Dh) oa) sC ex) s := by
  have hrunDFM_bind : ∀ {β γ : Type}
      (m : StateT (LibsignalToModularSchemeSimState PQ Pt ℓ)
        (CryptoGames.LibsignalSM.Proofs.Refinement.DeliverForgeM Pt ℓ) β)
      (f : β → StateT (LibsignalToModularSchemeSimState PQ Pt ℓ)
        (CryptoGames.LibsignalSM.Proofs.Refinement.DeliverForgeM Pt ℓ) γ)
      (s₁ : LibsignalToModularSchemeSimState PQ Pt ℓ) (s₂ : List (SimFig8C Pt)),
      runDFM (m >>= f) s₁ s₂ = (runDFM m s₁ s₂ >>= fun ⟨a, s₁', s₂'⟩ => runDFM (f a) s₁' s₂') :=
    fun _ _ _ _ => by simp only [runDFM, StateT.run_bind, bind_assoc, pure_bind]
  dsimp only []
  induction oa using OracleComp.inductionOn generalizing m sC ex s with
  | pure a => rfl
  | query_bind qy u ih =>
    rw [isQueryBoundP_query_bind_iff] at hm; rcases hm with ⟨hq0, hu⟩
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, hrunDFM_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
      liftM, monadLift, MonadLift.monadLift]
    rcases qy with n | t
    · simp only [isGameQuery, ↓reduceIte] at hu
      have hinl := simDeliverForgeOracle_inl_eq P Dh encPt encT decT lam qep B n sC ex
      dsimp only [] at hinl; simp only [runBucketDF, simulateQ_bind, StateT.run_bind]
      rw [← hinl]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨r, sC', ex'⟩, s'⟩ hmem => ?_
      change ((r, (sC', ex')), s') ∈ support ((bucketImplDF P Dh encPt encT lam qep tL par (.inl n) s >>=
        fun ⟨r, s₁⟩ => pure ((r, (sC, ex)), s₁))) at hmem
      rw [bucketImplDF_inl] at hmem
      simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨_, _, ⟨_, rfl, rfl⟩, rfl⟩ := hmem; exact ih r m (hu r) _ _ _ hInv
    · simp only [isGameQuery, ↓reduceIte] at hq0 hu
      have hm_pos : 0 < m := hq0.resolve_left (by decide)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hStep := semHandleHook_deliverForge_eq P Dh encPt encT decT lam qep B t sC ex
        (by omega) (fun Q => by have := hInv.1.hep Q; omega)
        (fun Q g hg => by have := hInv.1.hch Q g hg; omega) (fun _ => Or.inl h232)
      dsimp only [] at hStep; simp only [runBucketDF, simulateQ_bind, StateT.run_bind]
      change ((simulateQ (bucketImplDF P Dh encPt encT lam qep tL par)
          (semHandleHook P Dh encPt encT decT lam (deliverForgeSemHook (PQC := PQC))
            qep B t sC ex)).run s >>= _) = _
      rw [← hStep]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨r, sC', ex'⟩, s'⟩ hmem => ?_
      have hmem' : (r, (sC', (ex', s'))) ∈ support (semHandleHook P Dh encPt encT decT lam
          (deliverForgeBucketSemHook P Dh encPt encT lam qep tL par) qep B t sC (ex, s)) := by
        rw [← runBucketDF_semHandleHook, support_map]; exact ⟨((r, (sC', ex')), s'), hmem, rfl⟩
      exact ih r m' (by simpa using hu r) sC' ex' s'
        (semHandleHook_preserves_clampInv P Dh encPt encT decT lam
          (deliverForgeBucketSemHookClampInv P Dh encPt encT lam qep B tL par)
          m' qep h232 t sC (ex, s) hInv.1 hInv.2 (r, (sC', (ex', s'))) hmem')

theorem forgeGameBucketPaper_challSimDF'Paper_simDeliverForgeClamp_eq
    (qep : ℕ) (tL : Option ℕ) (par : Bool) (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (q : ℕ) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    forgeGameBucketPaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClamp P Dh encPt encT decT lam qep (2 ^ 32) A)) =
      forgeGameBucketPaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForge
            P ℓ Dh encPt encT decT idOf lam qep A)) := by
  subst hid; dsimp only []
  have hqB : q + 3 ≤ 2 ^ 32 := by omega
  have hq' := (makesAtMostQueries_iff_isGameQuery A q).mp hq
  rw [forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF,
    forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF]
  refine bind_congr fun k => bind_congr fun b => ?_
  rw [simDeliverForge_eq_bind_runDFM P Dh encPt encT decT lam qep _ rfl A]
  unfold simDeliverForgeClamp
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, runBucketDF_bind, bind_assoc]
  simp only [runBucketDF, bucketImplDF_liftM_probComp, bind_assoc, pure_bind]
  refine bind_congr fun pqrKey => ?_
  let idOf0 : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
  have hSim := simulateQ_runBucketDF_simDeliverForgeOracle_eq P Dh encPt encT decT lam
    qep (2 ^ 32) tL par (Nat.le_refl _) A q hq'
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) []
    ({ st := fun _ => (), b := b }, (initState _ k false, none))
    ⟨simBaseClampInv_init (2 ^ 32) q _ _ hqB,
     cellGameClampInv_init P Dh encPt encT lam idOf0 (2 ^ 32) q k false hqB⟩
  unfold runBucketDF at hSim; simp only [simulateQ_pure, StateT.run_pure, pure_bind]; rw [hSim]

end BucketClamp2

section RedProgProps

theorem forgeBucketAdvantagePaper_challSimDF'Paper_simDeliverForgeRedProg_eq
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let P := paramsV1 C K idA idB
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT (idsOf idA idB) 25000 lam
    forgeBucketAdvantagePaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          ((simDeliverForgeRedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval
            (fun _ => A) ())) =
      forgeBucketAdvantagePaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (CryptoGames.LibsignalSM.Proofs.Refinement.simDeliverForge
            P ℓ Dh encPt encT decT (idsOf idA idB) lam qep A)) := by
  dsimp only [forgeBucketAdvantagePaper]
  rw [simDeliverForgeRedProg_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  dsimp only [simDeliverForgeClampSanQ]
  rw [forgeGameBucketPaper_challSimDF'Paper_simDeliverForgeClampSan_eq
      (paramsV1 C K idA idB) Dh encPt encT decT lam qep (2 ^ 32) (50000 * q) (25001 * q + 25000)
      (25000 * q) tL par (idsOf idA idB) (idsOf_eq_paramsV1_id C K idA idB) A q hq
      (by omega) le_rfl le_rfl,
    forgeGameBucketPaper_challSimDF'Paper_simDeliverForgeClamp_eq
      (paramsV1 C K idA idB) Dh encPt encT decT lam qep tL par (idsOf idA idB)
      (idsOf_eq_paramsV1_id C K idA idB) A q hq hq32]

theorem simDeliverForgeRedProg_makesAtMostQueriesDF
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    MakesAtMostQueriesDF
      ((simDeliverForgeRedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval (fun _ => A) ()) q :=
  simDeliverForgeProgOfStep_makesAtMostQueriesDF C K Dh encPt encT decT lam q
    (simDeliverForgeRawStepSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).step
    (simDeliverForgeRawStepSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hstep_q A hq

theorem simDeliverForgeRedProg_sendAtomicShortDF
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((simDeliverForgeRedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval (fun _ => A) ()) := by
  rw [simDeliverForgeRedProg_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  exact simDeliverForgeClampSan_sendAtomicShortDF hℓ C K idA idB Dh encPt encT decT lam
    qep (2 ^ 32) (50000 * q) (25001 * q + 25000) (25000 * q) A

theorem simDeliverForgeRedProg_guardedSMDFShort
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    GuardedSMDFShort
      ((simDeliverForgeRedProg ℓ C K idA idB Dh encPt encT decT lam qep q).eval (fun _ => A) ()) := by
  rw [simDeliverForgeRedProg_eval_san hℓ C K idA idB Dh encPt encT decT lam qep q A hq]
  exact simDeliverForgeClampSan_guardedSMDFShort (paramsV1 C K idA idB) Dh encPt encT decT lam
    qep (2 ^ 32) (50000 * q) (25001 * q + 25000) (25000 * q) A

end RedProgProps

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeProg
