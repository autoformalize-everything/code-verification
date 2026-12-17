/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
import Computational.Proofs.HeadlineV1.SendShortC

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCouplingBounds

open OracleSpec OracleComp
open _root_.CryptoGames (Party SMScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.GuardedSafe (GuardedSafePost)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  ratchetKeyAdmissible)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C Fig8Comp runDFM SimState
  inReceiveOnlyEpoch simSend deliverForgeSemHook onAcceptPure onAnswerPure simParseRecvC)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState initSimC
  guardC runOnBaseState simSendC)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState Params
  signalWireCodec)
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM
  (SimShortInv simShortInv_initSim smRespShort smRecvLong SimSafeS guardedSafeS_simSend
   inTransit_mem_and_ct mem_accept_trans)
open _root_.CryptoGames.SM (partyEnc)
open _root_.CryptoGames.SM.Construction.DeliverForge
  (AdversaryCompDF transmitQueryDF challQueryDF deliverQueryDF injectQueryDF
   deliverForgeQuery corrQueryDF)
open _root_.CryptoGames.LibsignalSM.Proofs.QueryBounds (FSpec)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement
  (fig8ToDFImpl DeliverForgeM deliverForgeHook sameWireFig8)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes paramsV1)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1
  (DFSpec SendMsgsOkDF QAtomicShortDF hQ_QAtomicShortDF df_QBC df_qbc_guardC
   df_qbc_simSendC_atomicShort atomicLengthsOk_paramsIdsWithSpqr_v1
   smDFRespShort smDFRecvLong GuardedSMDFShort hQu_smDFRecvLong toDFDom)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (semFwdAnswerHookS semResyncHookS semFwdEvictHookS semFwdHookS semRecvHookS
   semCorrHookTGB semHandleHookDedupS evalCKS)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (simDeliverForgeOracleSan simDeliverForgeClampSan)

section QueryBoundHelpers

private theorem qb_bind0 {ι : Type} {S : OracleSpec ι} {α β : Type}
    {Q : S.Domain → Prop} [DecidablePred Q] {d : ℕ} {oa : OracleComp S α}
    {f : α → OracleComp S β} (h1 : IsQueryBoundP oa Q d) (h2 : ∀ a ∈ support oa, IsQueryBoundP (f a) Q 0) :
    IsQueryBoundP (oa >>= f) Q d := by
  rw [← Nat.add_zero d]; exact isQueryBoundP_bind h1 h2

theorem isQueryBoundP_liftProb_zero {Pt : Type} {ℓ : ℕ}
    {Q : (DFSpec Pt ℓ).Domain → Prop} [DecidablePred Q] (hQu : ∀ n, ¬ Q (.inl n))
    {α : Type} (mx : ProbComp α) :
    IsQueryBoundP
      (liftM mx : AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) (Fig8C Pt) α) Q 0 := by
  induction mx using OracleComp.inductionOn with
  | pure x => exact isQueryBoundP_pure Q x 0
  | query_bind t mx ih =>
    change IsQueryBoundP (query (spec := DFSpec Pt ℓ) (.inl t) >>= fun u => liftM (mx u)) Q 0
    exact qb_bind0 ((isQueryBoundP_query_iff Q (.inl t) 0).2 fun h => absurd h (hQu t))
      fun u _ => ih u

private theorem isQueryBoundP_runDFM {PQ Pt : Type} {ℓ : ℕ}
    {Q : (DFSpec Pt ℓ).Domain → Prop} [DecidablePred Q] {α : Type}
    {x : StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (DeliverForgeM Pt ℓ) α}
    {n : ℕ} (hx : df_QBC Q x n)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) :
    IsQueryBoundP (runDFM x sC ex) Q n :=
  qb_bind0 (hx sC ex) fun p _ => isQueryBoundP_pure Q (p.1.1, p.1.2, p.2) 0

abbrev DlBound (Pt : Type) (ℓ : ℕ) (Q : (DFSpec Pt ℓ).Domain → Prop)
    [DecidablePred Q] (d : ℕ) : Prop :=
  ∀ R c, IsQueryBoundP (deliverQueryDF (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
    (Coins := BitVec 256) (C := Fig8C Pt) R c) Q d

abbrev IjBound (Pt : Type) (ℓ : ℕ) (Q : (DFSpec Pt ℓ).Domain → Prop)
    [DecidablePred Q] (d : ℕ) : Prop :=
  ∀ R c, IsQueryBoundP (injectQueryDF (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
    (Coins := BitVec 256) (C := Fig8C Pt) R c) Q d

abbrev DfBound (Pt : Type) (ℓ : ℕ) (Q : (DFSpec Pt ℓ).Domain → Prop)
    [DecidablePred Q] (d : ℕ) : Prop :=
  ∀ R c c', IsQueryBoundP (deliverForgeQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
    (Coins := BitVec 256) (C := Fig8C Pt) R c c') Q d

section HookQB

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (lam : Pt) {Q : (DFSpec Pt ℓ).Domain → Prop} [DecidablePred Q] {d : ℕ}

private theorem isQueryBoundP_onProbe (hDf : DfBound Pt ℓ Q d)
    (R : Party) (c' : Fig8C Pt) (ex : List (Fig8C Pt)) :
    IsQueryBoundP
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onProbe R c' ex) Q d := by
  unfold deliverForgeSemHook; dsimp only
  rcases ex.find? (fun c => sameWireFig8 c c') with _ | c
  · exact isQueryBoundP_pure Q ex d
  · exact qb_bind0 (hDf R c c') fun _ _ => isQueryBoundP_pure Q ex 0

private theorem isQueryBoundP_semFwdAnswerHookS (T qep : ℕ)
    (hDl : DlBound Pt ℓ Q d) (hIj : IjBound Pt ℓ Q d)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (R : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (c' : Fig8C Pt) :
    IsQueryBoundP (semFwdAnswerHookS P Dh encPt encT lam T
        (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ))
        qep sC ex R w isDel ci? Tpk pq' c') Q d := by
  unfold semFwdAnswerHookS deliverForgeSemHook; dsimp only
  refine qb_bind0 ?_ fun _ _ => isQueryBoundP_pure Q _ 0
  split <;> exact qb_bind0 (by first | exact hDl R c' | exact hIj R c') fun _ _ => isQueryBoundP_pure Q _ 0

private theorem isQueryBoundP_semFwdHookS (T Kc qep B : ℕ)
    (hDl : DlBound Pt ℓ Q d) (hIj : IjBound Pt ℓ Q d) (hDf : DfBound Pt ℓ Q d)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (R : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt) :
    IsQueryBoundP (semFwdHookS P Dh encPt encT lam T Kc
        (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ))
        qep B sC ex R w isDel ci? Tpk pq' honestC c') Q d := by
  unfold semFwdHookS
  rcases honestC with _ | c
  · exact isQueryBoundP_semFwdAnswerHookS P Dh encPt encT lam T qep hDl hIj sC ex R w isDel ci? Tpk pq' c'
  · dsimp only; split
    · rcases evalCKS P Dh encPt encT lam T Kc B sC R w c c' with _ | r
      · exact qb_bind0 (isQueryBoundP_onProbe hDf R c' ex) fun _ _ => isQueryBoundP_pure Q _ 0
      · unfold semResyncHookS deliverForgeSemHook; rcases r with _ | ⟨_, _, _, _⟩
        · exact isQueryBoundP_pure Q _ d
        · exact qb_bind0 (qb_bind0 (hDl R c) fun _ _ => isQueryBoundP_pure Q _ 0)
            fun ⟨res, _⟩ _ => by rcases res with _ | (_ | _) <;> exact isQueryBoundP_pure Q _ 0
    · exact isQueryBoundP_semFwdAnswerHookS P Dh encPt encT lam T qep hDl hIj sC ex R w isDel ci? Tpk pq' c'

end HookQB

theorem isQueryBoundP_semRecvHookS {PQ PQC Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (T Kc qep B : ℕ)
    {Q : (DFSpec Pt ℓ).Domain → Prop} [DecidablePred Q] {d : ℕ}
    (hDl : DlBound Pt ℓ Q d) (hIj : IjBound Pt ℓ Q d) (hDf : DfBound Pt ℓ Q d)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (R : Party) (w : Bytes) (isDel : Bool) :
    IsQueryBoundP (semRecvHookS P Dh encPt encT decT lam T Kc
        (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ))
        qep B sC ex R w isDel) Q d := by
  unfold semRecvHookS; dsimp only []
  split; · exact isQueryBoundP_pure Q _ d
  rcases simParseRecvC P decT (2 ^ 32) (partyEnc R) (sC.base.pq R) w with _ | ⟨pq', i, pk, T?, lct⟩
  · exact isQueryBoundP_pure Q _ d
  rcases hidx : (sC.base.chains R).findIdx? (fun g => g.key == some pk) with _ | ci <;> simp only [hidx]
  · split; · exact isQueryBoundP_pure Q _ d
    split; · exact isQueryBoundP_pure Q _ d
    split; · exact isQueryBoundP_pure Q _ d
    rcases T? with _ | T₀; · exact isQueryBoundP_pure Q _ d
    dsimp only; split
    · generalize ({ sC with base := _ } : LibsignalToModularSchemeSimState PQ Pt ℓ) = sA
      unfold semFwdEvictHookS; split
      · exact qb_bind0 (isQueryBoundP_onProbe (PQC := PQC) hDf R _ ex) fun _ _ => isQueryBoundP_pure Q _ 0
      · exact isQueryBoundP_semFwdAnswerHookS P Dh encPt encT lam T qep hDl hIj sA ex R w isDel none pk pq' _
    · exact isQueryBoundP_semFwdHookS P Dh encPt encT lam T Kc qep B hDl hIj hDf _ ex R w isDel none pk pq' _ _
  · split; · exact isQueryBoundP_pure Q _ d
    exact isQueryBoundP_semFwdHookS P Dh encPt encT lam T Kc qep B hDl hIj hDf sC ex R w isDel (some ci) pk pq' _ _

theorem isQueryBoundP_semCorrHookTGB {PQ PQC Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (Bsk : ℕ)
    {Q : (DFSpec Pt ℓ).Domain → Prop} [DecidablePred Q] {d : ℕ}
    (hCr : ∀ R, IsQueryBoundP (corrQueryDF (St := Fig8St Pt)
      (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (C := Fig8C Pt) R) Q d)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (R : Party) :
    IsQueryBoundP (semCorrHookTGB P Dh encT
        (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) Bsk sC ex R) Q d := by
  unfold semCorrHookTGB deliverForgeSemHook; dsimp only; split
  · exact isQueryBoundP_pure Q _ d
  · exact qb_bind0 (qb_bind0 (hCr R) fun _ _ => isQueryBoundP_pure Q _ 0)
      fun ⟨res, _⟩ _ => by rcases res with _ | _ <;> exact isQueryBoundP_pure Q _ 0

end QueryBoundHelpers

theorem simDeliverForgeClampSan_sendAtomicShortDF {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      (simDeliverForgeClampSan (paramsV1 C K idA idB) ℓ Dh encPt encT decT lam qep B T Kc Bsk A) := by
  let P := paramsV1 C K idA idB
  have hL := atomicLengthsOk_paramsIdsWithSpqr_v1 C K idA idB ℓ hℓ
  have hDl : DlBound Pt ℓ (QAtomicShortDF Pt ℓ) 0 :=
    fun _ _ => (isQueryBoundP_query_iff (QAtomicShortDF Pt ℓ) _ 0).2 fun h => nomatch h
  have hIj : IjBound Pt ℓ (QAtomicShortDF Pt ℓ) 0 :=
    fun _ _ => (isQueryBoundP_query_iff (QAtomicShortDF Pt ℓ) _ 0).2 fun h => nomatch h
  have hDf : DfBound Pt ℓ (QAtomicShortDF Pt ℓ) 0 :=
    fun _ _ _ => (isQueryBoundP_query_iff (QAtomicShortDF Pt ℓ) _ 0).2 fun h => nomatch h
  have hCr : ∀ R, IsQueryBoundP (corrQueryDF (St := Fig8St Pt)
      (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (C := Fig8C Pt) R)
      (QAtomicShortDF Pt ℓ) 0 :=
    fun _ => (isQueryBoundP_query_iff (QAtomicShortDF Pt ℓ) _ 0).2 fun h => nomatch h
  unfold SendMsgsOkDF simDeliverForgeClampSan
  change IsQueryBoundP _ (QAtomicShortDF Pt ℓ) 0
  refine qb_bind0 (isQueryBoundP_liftProb_zero (fun _ h => nomatch h) ($ᵗ (BitVec 256))) fun pqrKey _ => ?_
  rw [StateT.run'_eq]; refine (isQueryBoundP_map_iff _ _ _).mpr ?_
  refine CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_simulateQ_run_zero A
    (fun t ⟨sC, ex⟩ => ?_) _
  rcases t with (n | ((((⟨R, m, r⟩ | ⟨R, m₀, m₁, r⟩) | ⟨R, w⟩) | ⟨R, w⟩) | R))
  · dsimp only [simDeliverForgeOracleSan, StateT.lift, StateT.run, StateT.mk]
    exact qb_bind0 ((isQueryBoundP_query_iff (QAtomicShortDF Pt ℓ) (.inl n) 0).2 fun h => nomatch h)
      fun u _ => isQueryBoundP_pure (QAtomicShortDF Pt ℓ) (u, (sC, ex)) 0
  · dsimp only [simDeliverForgeOracleSan, StateT.run, StateT.mk, semHandleHookDedupS]
    rw [CryptoGames.Ratchet.LibsignalSim.semSendHook_deliverForge_eq]
    exact isQueryBoundP_runDFM
      (df_qbc_guardC (df_qbc_simSendC_atomicShort P hL qep _ hQ_QAtomicShortDF R m none r)) sC ex
  · dsimp only [simDeliverForgeOracleSan, StateT.run, StateT.mk, semHandleHookDedupS]
    rw [CryptoGames.Ratchet.LibsignalSim.semSendHook_deliverForge_eq]
    exact isQueryBoundP_runDFM
      (df_qbc_guardC (df_qbc_simSendC_atomicShort P hL qep _ hQ_QAtomicShortDF R m₀ (some m₁) r)) sC ex
  · dsimp only [simDeliverForgeOracleSan, StateT.run, StateT.mk, semHandleHookDedupS]
    exact qb_bind0 (isQueryBoundP_semRecvHookS P Dh encPt encT decT lam T Kc qep B hDl hIj hDf sC ex R w true)
      fun _ _ => by dsimp only [deliverForgeSemHook]; rw [pure_bind]; exact isQueryBoundP_pure _ _ 0
  · exact isQueryBoundP_semRecvHookS P Dh encPt encT decT lam T Kc qep B hDl hIj hDf sC ex R w false
  · exact isQueryBoundP_semCorrHookTGB P Dh encT Bsk hCr sC ex R

section GuardedShortHelpers

abbrev dfResp (Pt : Type) (ℓ : ℕ) :=
  smDFRespShort (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
    (Coins := BitVec 256) (T := Pt)

abbrev dfLong (Pt : Type) (ℓ : ℕ) :=
  smDFRecvLong (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
    (Coins := BitVec 256) (T := Pt)

abbrev DFSafePost (PQ Pt : Type) (ℓ : ℕ) {α : Type}
    (oa : AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
      (α × (LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)))) : Prop :=
  GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ) (fun r => True ∧ SimShortInv r.2.1.base) oa

private theorem guardedSafePost_fig8ToDFImpl_step {Pt : Type} {ℓ : ℕ}
    (t : (FSpec Pt ℓ).Domain)
    (ht : ¬ smRecvLong (St := Fig8St Pt)
      (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt) t)
    (sent : List (Fig8C Pt)) :
    GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ)
      (fun r => smRespShort (St := Fig8St Pt)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt) t r.1)
      ((fig8ToDFImpl Pt ℓ t).run sent) := by
  have hQt : ¬ dfLong Pt ℓ (toDFDom t) := by rcases t with _ | _ <;> [exact not_false; exact ht]
  have hq := GuardedSafePost.query (RespOk := dfResp Pt ℓ) hQt
  rcases t with (n | ((((⟨R, m, r⟩ | ⟨R, m₀, m₁, r⟩) | ⟨R, c⟩) | ⟨R, c⟩) | R))
  · exact hq.bind fun _ _ => GuardedSafePost.pure trivial
  · unfold fig8ToDFImpl transmitQueryDF
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine hq.bind fun res hres => ?_
    rcases res with _ | _ <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
      exact GuardedSafePost.pure hres
  · unfold fig8ToDFImpl challQueryDF
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine hq.bind fun res hres => ?_
    rcases res with _ | _ <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
      exact GuardedSafePost.pure hres
  all_goals exact hq.bind fun _ _ => GuardedSafePost.pure trivial

private theorem guardedSafePost_deliverForgeHook_lift {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    {α : Type} {P : α → Prop} {x : Fig8Comp Pt ℓ α}
    (hx : GuardedSafePost
      (smRespShort (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
      (smRecvLong (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
      P x)
    (sent : List (Fig8C Pt)) :
    GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ) (fun r => P r.1)
      (((deliverForgeHook Pt ℓ).lift x).run sent) := by
  dsimp only [deliverForgeHook]
  induction hx generalizing sent with
  | pure h =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact GuardedSafePost.pure (P := fun r : α × List (Fig8C Pt) => P r.1) h
  | @query_bind t mx hQt _ ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    have hlift : GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ)
        (fun r : (FSpec Pt ℓ).Range t × List (Fig8C Pt) =>
          smRespShort (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
            (Coins := BitVec 256) (T := Pt) t r.1)
        ((liftM (fig8ToDFImpl Pt ℓ t) : DeliverForgeM Pt ℓ _).run sent) := by
      simpa [OracleComp.liftM_run_StateT, MonadLift.monadLift] using
        guardedSafePost_fig8ToDFImpl_step t hQt sent
    exact hlift.bind fun pu hpu => ih pu.1 hpu pu.2

private def dfSafeC (PQ Pt : Type) (ℓ : ℕ) {α : Type}
    (x : StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (DeliverForgeM Pt ℓ) α) : Prop :=
  ∀ (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (sent : List (Fig8C Pt)),
    SimShortInv sC.base →
    GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ) (fun p => SimShortInv p.1.2.base) ((x.run sC).run sent)

private theorem dfSafeC_simSendC {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] (P : Params PQ PQC) {ℓ : ℕ} (qep : ℕ)
    (fig : SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) :
    dfSafeC PQ Pt ℓ (guardC (simSendC P qep fig (deliverForgeHook Pt ℓ) Q m₀ chal r)) := by
  intro sC sent hs; unfold guardC
  let Pinv : (Option Bytes × LibsignalToModularSchemeSimState PQ Pt ℓ) × List (Fig8C Pt) → Prop :=
    fun p => SimShortInv p.1.2.base
  rw [StateT.run_bind, StateT.run_get, StateT.run_bind, StateT.run_pure, pure_bind]
  split
  · simp only [StateT.run_pure]; exact GuardedSafePost.pure (P := Pinv) hs
  · unfold simSendC runOnBaseState; rw [StateT.run_bind, StateT.run_bind]
    have hbase : GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ) Pinv
        (((deliverForgeHook Pt ℓ).lift ((simSend P qep Q m₀ chal r).run sC.base) >>=
          fun p => pure (p.1, { sC with base := p.2 })).run sent) := by
      rw [StateT.run_bind]
      exact (guardedSafePost_deliverForgeHook_lift
        (guardedSafeS_simSend P qep Q m₀ chal r sC.base hs) sent).bind fun _ hp => by
          simp only [StateT.run_pure]; exact GuardedSafePost.pure (P := Pinv) hp
    refine hbase.bind fun ⟨⟨res, _⟩, _⟩ hs₁ => by
      rcases res with _ | w
      · simp only [StateT.run_pure]; exact GuardedSafePost.pure (P := Pinv) hs₁
      · simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
        exact GuardedSafePost.pure (P := Pinv) hs₁

private theorem simShortInv_onAcceptPure {PQ Pt : Type} {ℓ : ℕ} (qep : ℕ) (Q : Party)
    (w : Bytes) (isDel : Bool) (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (s : SimState PQ Pt ℓ) (hs : SimShortInv s) :
    SimShortInv (onAcceptPure qep Q w isDel t i m ci? Tpk pq' s).2 := by
  unfold onAcceptPure; dsimp only; split_ifs
  · rcases s.mir.inTransit Q.other w with _ | r
    · exact hs
    · exact ⟨fun rec hrec => hs.1 rec (mem_accept_trans hrec), hs.2⟩
  · exact hs
  · exact ⟨fun rec hrec => hs.1 rec (mem_accept_trans hrec), hs.2⟩
  · exact ⟨hs.1, hs.2⟩

section HookSafePost

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (lam : Pt)

private theorem guardedSafePost_onProbe (Q : Party) (c' : Fig8C Pt)
    (hc' : c'.2.2.1.1.length < 2 ^ 32) (ex : List (Fig8C Pt)) :
    GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ) (fun _ => True)
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onProbe Q c' ex) := by
  unfold deliverForgeSemHook; dsimp only
  rcases ex.find? (fun c => sameWireFig8 c c') with _ | c
  · exact GuardedSafePost.pure trivial
  · exact (GuardedSafePost.query (spec := DFSpec Pt ℓ) (RespOk := dfResp Pt ℓ) (Q := dfLong Pt ℓ)
      (t := .inr (.inr (Q, c, c'))) (fun h => h hc')).bind fun _ _ => GuardedSafePost.pure trivial

private theorem dfSafePost_semFwdAnswerHookS (T qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (hs : SimShortInv sC.base)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (c' : Fig8C Pt) (hc' : c'.2.2.1.1.length < 2 ^ 32) :
    DFSafePost PQ Pt ℓ (semFwdAnswerHookS P Dh encPt encT lam T
        (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ))
        qep sC ex Q w isDel ci? Tpk pq' c') := by
  unfold semFwdAnswerHookS deliverForgeSemHook; dsimp only
  refine GuardedSafePost.bind (P := fun _ => True) ?_ fun ⟨res, _⟩ _ =>
    GuardedSafePost.pure ⟨trivial, by
      unfold onAnswerPure; rcases res with _ | (_ | ⟨t, i, _⟩)
      · exact hs
      · exact hs
      · exact simShortInv_onAcceptPure qep Q w isDel t i _ ci? Tpk pq' sC.base hs⟩
  split_ifs
  · exact (GuardedSafePost.query (spec := DFSpec Pt ℓ) (RespOk := dfResp Pt ℓ) (Q := dfLong Pt ℓ)
      (t := .inr (.inl (.inl (.inl (.inr (Q, c')))))) (fun h => h hc')).bind
      fun _ _ => GuardedSafePost.pure trivial
  · exact (GuardedSafePost.query (spec := DFSpec Pt ℓ) (RespOk := dfResp Pt ℓ) (Q := dfLong Pt ℓ)
      (t := .inr (.inl (.inl (.inr (Q, c'))))) (fun h => h hc')).bind
      fun _ _ => GuardedSafePost.pure trivial

private theorem dfSafePost_semFwdHookS (T Kc qep B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (hs : SimShortInv sC.base)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (honestC : Option (Fig8C Pt))
    (hhon : ∀ c, honestC = some c → c.2.2.1.1.length < 2 ^ 32)
    (c' : Fig8C Pt) (hc' : c'.2.2.1.1.length < 2 ^ 32) :
    DFSafePost PQ Pt ℓ (semFwdHookS P Dh encPt encT lam T Kc
        (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ))
        qep B sC ex Q w isDel ci? Tpk pq' honestC c') := by
  unfold semFwdHookS
  rcases honestC with _ | c
  · exact dfSafePost_semFwdAnswerHookS P Dh encPt encT lam T qep sC ex hs Q w isDel ci? Tpk pq' c' hc'
  · dsimp only; split_ifs
    · rcases evalCKS P Dh encPt encT lam T Kc B sC Q w c c' with _ | r
      · exact (guardedSafePost_onProbe (PQC := PQC) Q c' hc' ex).bind
          fun _ _ => GuardedSafePost.pure ⟨trivial, hs⟩
      · unfold semResyncHookS deliverForgeSemHook; rcases r with _ | ⟨t, i, _, m'⟩
        · exact GuardedSafePost.pure ⟨trivial, hs⟩
        · dsimp only
          refine GuardedSafePost.bind (P := fun _ => True)
            ((GuardedSafePost.query (spec := DFSpec Pt ℓ) (RespOk := dfResp Pt ℓ) (Q := dfLong Pt ℓ)
              (t := .inr (.inl (.inl (.inl (.inr (Q, c)))))) (fun h => h (hhon c rfl))).bind
              fun _ _ => GuardedSafePost.pure trivial) fun ⟨res, _⟩ _ => by
                rcases res with _ | (_ | _)
                · exact GuardedSafePost.pure ⟨trivial, hs⟩
                · exact GuardedSafePost.pure ⟨trivial, hs⟩
                · exact GuardedSafePost.pure
                    ⟨trivial, simShortInv_onAcceptPure qep Q w true t i m' ci? Tpk pq' sC.base hs⟩
    · exact dfSafePost_semFwdAnswerHookS P Dh encPt encT lam T qep sC ex hs Q w isDel ci? Tpk pq' c' hc'

end HookSafePost

private theorem simParseRecvC_ser_eq {PQ PQC Pt : Type} (P : Params PQ PQC)
    (decT : PublicKey → Option Pt) (B : ℕ) (qB : Bool) (pq : PQ) (w : Bytes)
    {pq' : PQ} {i : ℕ} {pk : PublicKey} {T? : Option Pt}
    {lct : ℕ × LibsignalCiphertextWithSalt32}
    (hp : simParseRecvC P decT B qB pq w = some (pq', (i, (pk, (T?, lct))))) :
    lct.2.1.1 = w.take (w.length - 8) := by
  unfold simParseRecvC at hp; split_ifs at hp; dsimp only [] at hp
  rcases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, _⟩
  · rw [hparse] at hp; cases hp
  · rw [hparse] at hp; dsimp only [] at hp; split_ifs at hp
    rcases hspqr : P.spqr.recv pq h.pqRatchet with _ | ⟨pq1, salt⟩
    · rw [hspqr] at hp; cases hp
    · rw [hspqr] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp
      exact congrArg (fun x : ℕ × LibsignalCiphertextWithSalt32 => x.2.1.1) hp.2.2.2.2.symm

theorem dfSafePost_semRecvHookS {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ} (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (T Kc qep B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (ex : List (Fig8C Pt)) (hs : SimShortInv sC.base)
    (Q : Party) (w : Bytes) (isDel : Bool) :
    DFSafePost PQ Pt ℓ (semRecvHookS P Dh encPt encT decT lam T Kc
        (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ))
        qep B sC ex Q w isDel) := by
  unfold semRecvHookS; dsimp only []
  cases href :
    (sC.base.stopped || sC.base.mir.win ||
      (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
      (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) ||
        !(ratchetKeyAdmissible P.codec decT encT w))))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hp : simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w with
      _ | ⟨pq', i, pk, T?, lct⟩
    · exact GuardedSafePost.pure ⟨trivial, hs⟩
    · have hwlen : w.length < 2 ^ 32 := by
        cases isDel with
        | true =>
          rcases htr : sC.base.mir.inTransit Q.other w with _ | rec'
          · simp [htr] at href
          · obtain ⟨hmem, rfl⟩ := inTransit_mem_and_ct htr; exact hs.1 rec' hmem
        | false =>
          by_cases hw9 : w.length < 9; · omega
          have hadm : ratchetKeyAdmissible P.codec decT encT w = true := by
            revert href; cases ratchetKeyAdmissible P.codec decT encT w <;> simp
          unfold ratchetKeyAdmissible at hadm; simp only [hw9, ↓reduceIte] at hadm
          have hp0 := hp; unfold simParseRecvC at hp0; split_ifs at hp0; dsimp only [] at hp0
          rcases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, _⟩
          · rw [hparse] at hp0; cases hp0
          · simp only [hparse, Bool.and_eq_true, decide_eq_true_eq] at hadm; exact hadm.1
      have hlct : lct.2.1.1.length < 2 ^ 32 := by
        rw [simParseRecvC_ser_eq P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w hp, List.length_take]
        omega
      have hhon : ∀ c : Fig8C Pt,
          (sC.base.honest.find? fun (wc : Bytes × Fig8C Pt) =>
            wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map Prod.snd = some c →
          c.2.2.1.1.length < 2 ^ 32 := fun c hc => by
        rcases Option.mem_map.mp hc with ⟨wc, hfind, rfl⟩
        exact hs.2 wc (List.mem_of_find?_eq_some hfind)
      have hmkC : ∀ (t : ℕ) (To : Option Pt),
          (match (sC.base.honest.find? fun (wc : Bytes × Fig8C Pt) =>
               wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map Prod.snd with
           | some (c : Fig8C Pt) => if c.2.2.2 = lct.2.2 then c else ((t, To), lct)
           | none => ((t, To), lct)).2.2.1.1.length < 2 ^ 32 := fun t To => by
        rcases hfind : sC.base.honest.find? (fun (wc : Bytes × Fig8C Pt) =>
            wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) with _ | wc
        · exact hlct
        · simp only [Option.map]; split
          · exact hs.2 wc (List.mem_of_find?_eq_some hfind)
          · exact hlct
      rcases hidx : (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;>
        simp only [hidx]
      · have hsAmb : SimShortInv ({ sC with base :=
            (if inReceiveOnlyEpoch sC.base.mir Q ||
                (Q == Party.A && (sC.base.chains Q).any (·.key.isNone)) then
              { sC.base with amb := sC.base.amb + 1 } else sC.base) }).base := by
          dsimp only; split_ifs <;> exact ⟨hs.1, hs.2⟩
        split; · exact GuardedSafePost.pure ⟨trivial, hs⟩
        split; · exact GuardedSafePost.pure ⟨trivial, hs⟩
        split; · exact GuardedSafePost.pure ⟨trivial, hsAmb⟩
        rcases T? with _ | T₀; · exact GuardedSafePost.pure ⟨trivial, hsAmb⟩
        dsimp only; split
        · generalize ({ sC with base := _ } : LibsignalToModularSchemeSimState PQ Pt ℓ) = sA at hsAmb ⊢
          unfold semFwdEvictHookS; split_ifs
          · exact (guardedSafePost_onProbe (PQC := PQC) Q _ hlct ex).bind
              fun _ _ => GuardedSafePost.pure ⟨trivial, hsAmb⟩
          · exact dfSafePost_semFwdAnswerHookS P Dh encPt encT lam T qep sA ex hsAmb Q w isDel none pk pq' _ hlct
        · exact dfSafePost_semFwdHookS P Dh encPt encT lam T Kc qep B _ ex hsAmb Q w isDel none pk pq' _ hhon _ (hmkC _ _)
      · split; · exact GuardedSafePost.pure ⟨trivial, hs⟩
        exact dfSafePost_semFwdHookS P Dh encPt encT lam T Kc qep B sC ex hs Q w isDel (some ci) pk pq' _ hhon _ (hmkC _ _)
  · simp only [↓reduceIte]; exact GuardedSafePost.pure ⟨trivial, hs⟩

theorem dfSafePost_semCorrHookTGB {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ} (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (Bsk : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ)
    (ex : List (Fig8C Pt)) (hs : SimShortInv sC.base) (Q : Party) :
    DFSafePost PQ Pt ℓ (semCorrHookTGB P Dh encT
        (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) Bsk sC ex Q) := by
  unfold semCorrHookTGB deliverForgeSemHook; dsimp only; split
  · exact GuardedSafePost.pure ⟨trivial, hs⟩
  · refine GuardedSafePost.bind (P := fun _ => True)
      ((GuardedSafePost.query (spec := DFSpec Pt ℓ) (RespOk := dfResp Pt ℓ) (Q := dfLong Pt ℓ)
        (t := .inr (.inl (.inr Q))) not_false).bind fun _ _ => GuardedSafePost.pure trivial)
      fun ⟨res, _⟩ _ => by rcases res with _ | _ <;> exact GuardedSafePost.pure ⟨trivial, hs.1, hs.2⟩

end GuardedShortHelpers

theorem simDeliverForgeClampSan_guardedSMDFShort {PQ PQC Pt : Type}
    [Inhabited PQ] [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes) :
    GuardedSMDFShort (simDeliverForgeClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) := by
  unfold GuardedSMDFShort simDeliverForgeClampSan
  refine (GuardedSafePost.liftComp_unif hQu_smDFRecvLong ($ᵗ BitVec 256)).bind fun pqrKey _ => ?_
  rw [StateT.run'_eq]
  have hsim : GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ) (fun r => SimShortInv r.2.1.base)
      ((simulateQ (simDeliverForgeOracleSan P Dh encPt encT decT lam qep B T Kc Bsk) A).run
        (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), [])) := by
    refine GuardedSafePost.simulateQ_run
      (I := fun p : LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt) => SimShortInv p.1.base)
      (GuardedSafePost.true_of_false A) ?_ (simShortInv_initSim _ _)
    rintro (n | ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)) _ ⟨sC, ex⟩ hs
    · exact (GuardedSafePost.query (hQu_smDFRecvLong n)).bind fun _ _ => GuardedSafePost.pure ⟨trivial, hs⟩
    · change DFSafePost PQ Pt ℓ (CryptoGames.Ratchet.LibsignalSim.semSendHook P Dh encPt encT lam
        deliverForgeSemHook qep sC ex Q m none r)
      rw [CryptoGames.Ratchet.LibsignalSim.semSendHook_deliverForge_eq]
      exact (dfSafeC_simSendC P qep _ Q m none r sC ex hs).bind fun _ hp => GuardedSafePost.pure ⟨trivial, hp⟩
    · change DFSafePost PQ Pt ℓ (CryptoGames.Ratchet.LibsignalSim.semSendHook P Dh encPt encT lam
        deliverForgeSemHook qep sC ex Q m₀ (some m₁) r)
      rw [CryptoGames.Ratchet.LibsignalSim.semSendHook_deliverForge_eq]
      exact (dfSafeC_simSendC P qep _ Q m₀ (some m₁) r sC ex hs).bind fun _ hp => GuardedSafePost.pure ⟨trivial, hp⟩
    · dsimp only [simDeliverForgeOracleSan, StateT.run, StateT.mk, semHandleHookDedupS]
      exact (dfSafePost_semRecvHookS P Dh encPt encT decT lam T Kc qep B sC ex hs Q w true).bind
        fun ⟨_, _, _⟩ ⟨_, hs₁⟩ => by
          dsimp only [deliverForgeSemHook]; rw [pure_bind]; exact GuardedSafePost.pure ⟨trivial, hs₁⟩
    · exact dfSafePost_semRecvHookS P Dh encPt encT decT lam T Kc qep B sC ex hs Q w false
    · exact dfSafePost_semCorrHookTGB P Dh encT Bsk sC ex hs Q
  exact hsim.map (R := fun _ => True) Prod.fst fun _ _ => trivial

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCouplingBounds
