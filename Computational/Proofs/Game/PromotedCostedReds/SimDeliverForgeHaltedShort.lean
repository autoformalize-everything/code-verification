/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCouplingBounds
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import

/-!
# Shortness and Guardedness for `SimDeliverForgeHalted`

Proves `SendMsgsOkDF` (`atomicShortPubB`) and `GuardedSMDFShort` for the tracker-halted sanitized
`DeliverForge` reduction `simDeliverForgeClampSanTrackHalted`.-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedShort

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.GuardedSafe (GuardedSafePost)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState Params)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C mkPub toWire scPostSendPure)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState initSimC)
open _root_.CryptoGames.SM.Construction.DeliverForge
  (AdversaryCompDF transmitQueryDF challQueryDF corrQueryDF)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement
  (KemFailTrackState initKemFailTrack stepKemFailSend)
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM
  (SimShortInv simShortInv_initSim simShortInv_record epMgmt_trans_eq)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes paramsV1)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1
  (DFSpec SendMsgsOkDF QAtomicShortDF AtomicLengthsOk atomicShortPubB_mkPub
   atomicLengthsOk_paramsIdsWithSpqr_v1 GuardedSMDFShort hQu_smDFRecvLong badSendMsgDF)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
  (semSendTrackHalted simDeliverForgeOracleSanTrackHalted simDeliverForgeClampSanTrackHalted)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCouplingBounds
  (isQueryBoundP_liftProb_zero DlBound IjBound DfBound isQueryBoundP_semRecvHookS
   isQueryBoundP_semCorrHookTGB dfResp dfLong dfSafePost_semRecvHookS dfSafePost_semCorrHookTGB)

private theorem isQueryBoundP_semSendTrackHalted_atomicShort
    {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (hL : AtomicLengthsOk P ℓ)
    (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState P.C.F) (R : Party) (m₀ : Plain ℓ)
    (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) :
    IsQueryBoundP (semSendTrackHalted P K Dh encPt encT lam qep sC ex tr R m₀ chal r)
      (QAtomicShortDF Pt ℓ) 0 := by
  let Q := QAtomicShortDF Pt ℓ
  have hQu : ∀ n, ¬ Q (.inl n) := fun _ h => nomatch h
  unfold semSendTrackHalted
  split; · exact isQueryBoundP_pure Q _ 0
  rcases sC.base.mir.epMgmt 3 qep R r.isSome with _ | s₁; · exact isQueryBoundP_pure Q _ 0
  dsimp only; split; · exact isQueryBoundP_pure Q _ 0
  generalize ($ᵗ (BitVec 512) : ProbComp (BitVec 512)) = p512
  generalize ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) = p256
  rw [← Nat.zero_add 0]
  refine isQueryBoundP_bind (by
    rcases r with _ | rq
    · exact isQueryBoundP_liftProb_zero hQu p512
    · exact isQueryBoundP_pure Q rq 0) fun rq _ => ?_
  split; · exact isQueryBoundP_pure Q _ 0
  rw [← Nat.zero_add 0]
  refine isQueryBoundP_bind (by
    rcases r with _ | _
    · exact isQueryBoundP_pure Q none 0
    · rw [isQueryBoundP_map_iff]; exact isQueryBoundP_liftProb_zero hQu p256) fun rc _ => ?_
  rcases hmk : mkPub (P := P) sC.base R rq
      (if s₁.epoch R ≠ sC.base.mir.epoch R then BitVec.ofNat 32 (sC.base.mir.idx R - 1) else sC.base.pn R) with
    _ | ⟨pq', pub⟩
  · exact isQueryBoundP_pure Q _ 0
  · dsimp only; have hshort := atomicShortPubB_mkPub hL sC.base R rq _ hmk
    rw [← Nat.add_zero 0]; refine isQueryBoundP_bind ?_ fun res _ => by rcases res with _ | c <;> exact isQueryBoundP_pure Q _ 0
    rcases chal with _ | m₁ <;>
      exact (isQueryBoundP_query_iff Q _ 0).2 (by simp [Q, QAtomicShortDF, badSendMsgDF, hshort])

theorem simDeliverForgeClampSanTrackHalted_sendAtomicShortDF
    {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      (simDeliverForgeClampSanTrackHalted (paramsV1 C K idA idB) K ℓ Dh encPt encT decT lam
        qep B T Kc Bsk A) := by
  let P := paramsV1 C K idA idB
  have hL := atomicLengthsOk_paramsIdsWithSpqr_v1 C K idA idB ℓ hℓ
  have hDl : DlBound Pt ℓ (QAtomicShortDF Pt ℓ) 0 := fun _ _ => (isQueryBoundP_query_iff _ _ 0).2 fun h => nomatch h
  have hIj : IjBound Pt ℓ (QAtomicShortDF Pt ℓ) 0 := fun _ _ => (isQueryBoundP_query_iff _ _ 0).2 fun h => nomatch h
  have hDf : DfBound Pt ℓ (QAtomicShortDF Pt ℓ) 0 := fun _ _ _ => (isQueryBoundP_query_iff _ _ 0).2 fun h => nomatch h
  have hCr : ∀ R, IsQueryBoundP (corrQueryDF (St := Fig8St Pt)
      (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (C := Fig8C Pt) R)
      (QAtomicShortDF Pt ℓ) 0 := fun _ => (isQueryBoundP_query_iff _ _ 0).2 fun h => nomatch h
  unfold SendMsgsOkDF simDeliverForgeClampSanTrackHalted; change IsQueryBoundP _ (QAtomicShortDF Pt ℓ) 0
  rw [← Nat.zero_add 0]
  refine isQueryBoundP_bind
    (isQueryBoundP_liftProb_zero (fun _ h => nomatch h) ($ᵗ (BitVec 256))) fun pqrKey _ => ?_
  rw [StateT.run'_eq]; refine (isQueryBoundP_map_iff _ _ _).mpr ?_
  refine CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_simulateQ_run_zero A
    (fun t ⟨⟨sC, ex⟩, tr⟩ => ?_) _
  rcases t with (n | ((((⟨R, m, r⟩ | ⟨R, m₀, m₁, r⟩) | ⟨R, w⟩) | ⟨R, w⟩) | R))
  · dsimp only [simDeliverForgeOracleSanTrackHalted, StateT.lift, StateT.run, StateT.mk]; rw [← Nat.add_zero 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff (spec := DFSpec Pt ℓ) _ (.inl n) 0).2 fun h => nomatch h)
      fun _ _ => isQueryBoundP_pure _ _ 0
  · exact isQueryBoundP_semSendTrackHalted_atomicShort P hL K Dh encPt encT lam qep sC ex tr R m none r
  · exact isQueryBoundP_semSendTrackHalted_atomicShort P hL K Dh encPt encT lam qep sC ex tr R m₀ (some m₁) r
  all_goals dsimp only [simDeliverForgeOracleSanTrackHalted, StateT.run, StateT.mk]; rw [← Nat.add_zero 0]
  · exact isQueryBoundP_bind (isQueryBoundP_semRecvHookS P Dh encPt encT decT lam T Kc qep B hDl hIj hDf
      sC ex R w true) fun ⟨_, _⟩ _ => isQueryBoundP_pure _ _ 0
  · exact isQueryBoundP_bind (isQueryBoundP_semRecvHookS P Dh encPt encT decT lam T Kc qep B hDl hIj hDf
      sC ex R w false) fun ⟨_, _⟩ _ => isQueryBoundP_pure _ _ 0
  · exact isQueryBoundP_bind (isQueryBoundP_semCorrHookTGB P Dh encT Bsk hCr sC ex R)
      fun ⟨_, _⟩ _ => isQueryBoundP_pure _ _ 0

private theorem guardedSafePost_semSendTrackHalted
    {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState P.C.F) (hs : SimShortInv sC.base)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option (BitVec 512)) :
    GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ) (fun p => True ∧ SimShortInv p.2.1.1.base)
      (semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ chal r) := by
  unfold semSendTrackHalted
  split; · exact GuardedSafePost.pure ⟨trivial, hs⟩
  rcases hEp : sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
  · exact GuardedSafePost.pure ⟨trivial, hs⟩
  dsimp only; split; · exact GuardedSafePost.pure ⟨trivial, hs⟩
  refine (show GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ) (fun _ => True) _ by
    rcases r with _ | rq
    · exact GuardedSafePost.liftComp_unif hQu_smDFRecvLong ($ᵗ BitVec 512)
    · exact GuardedSafePost.pure trivial).bind fun rq _ => ?_
  split; · exact GuardedSafePost.pure ⟨trivial, hs⟩
  refine (show GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ) (fun _ => True) _ by
    rcases r with _ | _
    · exact GuardedSafePost.pure trivial
    · exact (GuardedSafePost.liftComp_unif hQu_smDFRecvLong ($ᵗ BitVec 256)).map
        (R := fun _ => True) some fun _ _ => trivial).bind fun rc _ => ?_
  let pn := if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q
  rcases mkPub (P := P) sC.base Q rq pn with _ | ⟨pq', pub⟩
  · exact GuardedSafePost.pure ⟨trivial, hs⟩
  · dsimp only; have htr₁ : s₁.trans = sC.base.mir.trans := epMgmt_trans_eq hEp
    have hq : GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ)
        (fun res => ∀ c, res = some c → c.2.2.1.1.length + 8 < 2 ^ 32)
        (match chal with
          | none => transmitQueryDF Q (pub, m₀) rc
          | some m₁ => challQueryDF Q (pub, m₀) (pub, m₁) rc) := by
      rcases chal with _ | m₁
      · unfold transmitQueryDF
        exact GuardedSafePost.query (spec := DFSpec Pt ℓ) (RespOk := dfResp Pt ℓ) (Q := dfLong Pt ℓ)
          (t := .inr (.inl (.inl (.inl (.inl (.inl (Q, (pub, m₀), rc))))))) not_false
      · unfold challQueryDF
        exact GuardedSafePost.query (spec := DFSpec Pt ℓ) (RespOk := dfResp Pt ℓ) (Q := dfLong Pt ℓ)
          (t := .inr (.inl (.inl (.inl (.inl (.inr (Q, (pub, m₀), (pub, m₁), rc))))))) not_false
    exact hq.bind fun res hres => by
      rcases res with _ | c
      · exact GuardedSafePost.pure ⟨trivial, hs⟩
      · have hrec := simShortInv_record hs htr₁ Q m₀ chal.isSome pq' pn c (hres c rfl)
        exact GuardedSafePost.pure ⟨trivial, hrec.1, hrec.2⟩

theorem simDeliverForgeClampSanTrackHalted_guardedSMDFShort
    {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) :
    GuardedSMDFShort
      (simDeliverForgeClampSanTrackHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A) := by
  unfold GuardedSMDFShort simDeliverForgeClampSanTrackHalted
  refine (GuardedSafePost.liftComp_unif hQu_smDFRecvLong ($ᵗ BitVec 256)).bind fun pqrKey _ => ?_
  rw [StateT.run'_eq]
  have hsim : GuardedSafePost (dfResp Pt ℓ) (dfLong Pt ℓ) (fun r => SimShortInv r.2.1.1.base)
      ((simulateQ (simDeliverForgeOracleSanTrackHalted P K Dh encPt encT decT lam qep B T Kc Bsk)
        A).run ((initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), []),
          initKemFailTrack P.C.F pqrKey)) := by
    refine GuardedSafePost.simulateQ_run
      (I := fun p : (LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)) ×
        KemFailTrackState P.C.F => SimShortInv p.1.1.base)
      (GuardedSafePost.true_of_false A) ?_ (simShortInv_initSim _ _)
    rintro (n | ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)) _ ⟨⟨sC, ex⟩, tr⟩ hs
    · exact (GuardedSafePost.query (spec := DFSpec Pt ℓ) (hQu_smDFRecvLong n)).bind fun _ _ =>
        GuardedSafePost.pure ⟨trivial, hs⟩
    · exact guardedSafePost_semSendTrackHalted P K Dh encPt encT lam qep sC ex tr hs Q m none r
    · exact guardedSafePost_semSendTrackHalted P K Dh encPt encT lam qep sC ex tr hs Q m₀ (some m₁) r
    all_goals dsimp only [simDeliverForgeOracleSanTrackHalted, StateT.run, StateT.mk]
    · exact (dfSafePost_semRecvHookS P Dh encPt encT decT lam T Kc qep B sC ex hs Q w true).bind
        fun ⟨_, _⟩ ⟨_, hs'⟩ => GuardedSafePost.pure ⟨trivial, hs'⟩
    · exact (dfSafePost_semRecvHookS P Dh encPt encT decT lam T Kc qep B sC ex hs Q w false).bind
        fun ⟨_, _⟩ ⟨_, hs'⟩ => GuardedSafePost.pure ⟨trivial, hs'⟩
    · exact (dfSafePost_semCorrHookTGB P Dh encT Bsk sC ex hs Q).bind
        fun ⟨_, _⟩ ⟨_, hs'⟩ => GuardedSafePost.pure ⟨trivial, hs'⟩
  exact hsim.map (R := fun _ => True) Prod.fst fun _ _ => trivial

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedShort
