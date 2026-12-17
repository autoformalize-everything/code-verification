/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedSanGame -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCoupling
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEClamp
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.CompDedup
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost

/-!
# Sanitized-to-Unclamped Advantage Coupling for `SimDeliverForgeHalted`

Couples `simDeliverForgeClampSanQTrackHalted` to `simDeliverForgeTrackHalted` inside
`forgeGuessedAdvantageCellPaper` and `forgeBucketAdvantagePaper` via polymorphic `DFRunnerSpec`. -/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCoupling

open OracleSpec OracleComp
open _root_.ReductionDsl (isGameQuery)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.SM (GameState Config initState noBobSendInEpoch0)
open _root_.CryptoGames.SM.Thm1 (Mirror)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF AdversaryCompDF specDF
  challSimDF'Paper sameHdrScheme forgeGuessedAdvantageCellPaper forgeGameBucketPaper
  forgeBucketAdvantagePaper)
open _root_.CryptoGames.LibsignalSession (IdentityKey PublicKey GhostState Params ShaCompress)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFig8 lFS)
open _root_.CryptoGames.Ratchet.LibsignalSim
  (Fig8St Fig8C SimFig8St SimFig8C SimBaseClampInv deliverForgeSemHook scPostSendPure mkPub
   semRecvHook semCorrHook semHandleHook semHandleHookDedup makesAtMostQueries_iff_isGameQuery
   simStateCanon simStateCCanon simStateCCanon_idem stateT_lift_run runDFM
   semHandleHook_deliverForge_eq)
open _root_.CryptoGames.Ratchet.LibsignalSimC
  (LibsignalToModularSchemeSimState initSimC guardC simImplC)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement
  (KemFailTrackState initKemFailTrack stepKemFailSend stepKemFailDeliver DeliverForgeM
   fig8ToDFImpl deliverForgeHook simSendCTrackHalted simImplCTrackHalted
   simRunCTrackHaltedWith simDeliverForgeTrackHalted)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E
  (Bytes CellGameClampInv simBaseClampInv_init cellGameClampInv_init scPostSendPure_clampInv
   semRecvHook_preserves_clampInv semCorrHook_preserves_clampInv)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1
  (runBaseDFCellTPaper forgeGuessedAdvantageCellPaperT_eq_runBaseDFCellTPaper)
open Computational.Proofs.GameHop.CompDedup
  (canonComp canonComp_epMgmt canonComp_record run'_simulateQ_eq_of_idem_proj)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (semHandleHookDedup_simStateCCanon' semHandleHook_simStateCCanon')
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling (sanInv_init)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame
  (DFRunnerSpec implDF_liftM_probComp deliverForgeRunnerSemHook packRunnerDF
   runRunnerDF_semRecvHook runRunnerDF_semCorrHook runCellDF cellImplDF_liftM_probComp
   cellRunnerSpec runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCoupling
  (runBucketDF bucketImplDF_liftM_probComp bucketRunnerSpec
   forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
  (semSendTrackHalted simDeliverForgeClampSanTrackHalted simDeliverForgeClampSanQTrackHalted)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedSanGame
  (simDeliverForgeOracleDedupTrackHalted simDeliverForgeClampDedupTrackHalted
   simulateQ_runner_simDeliverForgeOracleSanTrackHalted_eq
   runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSanTrackHalted_eq_dedup)

private abbrev DFComp (Pt : Type) (ℓ : ℕ) :=
  AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)

/-- Non-dedup `B`-clamped tracker-halted `DeliverForge` semantic oracle (couples directly to
`simImplCTrackHalted` via `semHandleHook_deliverForge_eq`). -/
@[expose] def simDeliverForgeOracleTrackHalted {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ) :
    QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
      (StateT ((LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)) × KemFailTrackState P.C.F)
        (AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)))
  | .inl n => StateT.lift (query (spec := unifSpec + specDF (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n))
  | .inr (.inl (.inl (.inl (.inl (Q, m, r))))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ =>
    semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m none r
  | .inr (.inl (.inl (.inl (.inr (Q, m₀, m₁, r))))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ =>
    semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ (some m₁) r
  | .inr (.inl (.inl (.inr (Q, w)))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ => do
    let j? := sC.base.honest.reverse.findIdx? (fun wc =>
      wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
    let (res, s') ← semRecvHook P Dh encPt encT decT lam
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) qep B sC ex Q w true
    let tr' := match res, j? with
      | some (.accepted _ _ _), some j => stepKemFailDeliver P.C.F K tr Q j
      | _, _ => tr
    return (res, (s', tr'))
  | .inr (.inl (.inr (Q, w))) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ => do
    let (res, s') ← semRecvHook P Dh encPt encT decT lam
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) qep B sC ex Q w false
    return (res, (s', tr))
  | .inr (.inr Q) => StateT.mk fun ⟨⟨sC, ex⟩, tr⟩ => do
    let (res, s') ← semCorrHook P Dh encT
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)) sC ex Q
    return (res, (s', tr))

@[expose] def simDeliverForgeClampTrackHalted {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) :
    AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt) :=
  show AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt) Bool
  from do
    let pqrKey ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) :
      AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
        (BitVec 256))
    let sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ :=
      initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
    let tr₀ := initKemFailTrack P.C.F pqrKey
    (simulateQ (simDeliverForgeOracleTrackHalted P K Dh encPt encT decT lam qep B) A).run'
      ((sC₀, []), tr₀)

/-! ## Dedup-to-non-dedup canonicalization -/

private theorem semSendTrackHalted_simStateCCanon' {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState P.C.F) (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ))
    (r : Option (BitVec 512)) :
    Prod.map id (Prod.map (Prod.map simStateCCanon id) id) <$>
        semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ chal r =
      Prod.map id (Prod.map (Prod.map simStateCCanon id) id) <$>
        semSendTrackHalted P K Dh encPt encT lam qep (simStateCCanon sC) ex tr Q m₀ chal r := by
  unfold semSendTrackHalted
  have hep_eq : (simStateCCanon sC).base.mir.epMgmt 3 qep Q r.isSome =
      Option.map canonComp (sC.base.mir.epMgmt 3 qep Q r.isSome) :=
    (canonComp_epMgmt sC.base.mir 3 qep Q r.isSome).symm
  have h1 : ((simStateCCanon sC).base.stopped || (simStateCCanon sC).base.mir.win ||
      !(noBobSendInEpoch0 (simStateCCanon sC).base.mir Q)) =
      (sC.base.stopped || sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q)) := rfl
  rw [h1, hep_eq]
  cases href : (sC.base.stopped || sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
    · simp only [Option.map, map_pure, Prod.map, id_eq, simStateCCanon_idem]
    · dsimp only [Option.map]
      have hsc : (canonComp s₁).safeCh 3 Q = s₁.safeCh 3 Q := rfl; rw [hsc]
      cases hch : (chal.isSome && !(s₁.safeCh 3 Q))
      · simp only [Bool.false_eq_true, ↓reduceIte, map_bind]; refine bind_congr fun rq => ?_
        cases hcand : (stepKemFailSend P.C.F K tr Q rq).cand.isSome
        · simp only [Bool.false_eq_true, ↓reduceIte, map_bind]; refine bind_congr fun rc => ?_
          have hpn : (if (canonComp s₁).epoch Q ≠ (simStateCCanon sC).base.mir.epoch Q then
              BitVec.ofNat 32 ((simStateCCanon sC).base.mir.idx Q - 1) else (simStateCCanon sC).base.pn Q) =
              (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
                BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) := rfl
          have hmk : mkPub (P := P) (simStateCCanon sC).base Q rq
              (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
                BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) =
              mkPub (P := P) sC.base Q rq (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
                BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) := rfl
          rw [hpn, hmk]; rcases mkPub (P := P) sC.base Q rq _ with _ | ⟨pq', pub⟩
          · simp only [map_pure, Prod.map, id_eq, simStateCCanon_idem]
          · simp only [map_bind]; refine bind_congr fun res => ?_; rcases res with _ | c
            · simp only [map_pure, Prod.map, id_eq, simStateCCanon_idem]
            · simp only [map_pure, Prod.map, id_eq]
              unfold scPostSendPure simStateCCanon simStateCanon; dsimp only []
              rw [canonComp_record s₁ 3 Q () _ chal.isSome]; rfl
        · simp only [↓reduceIte, map_pure, Prod.map, id_eq, simStateCCanon_idem]
      · simp only [↓reduceIte, map_pure, Prod.map, id_eq, simStateCCanon_idem]
  · simp only [↓reduceIte, map_pure, Prod.map, id_eq, simStateCCanon_idem]

theorem run'_simulateQ_simDeliverForgeOracleDedupTrackHalted_eq {PQ Pt : Type} [DecidableEq Pt]
    [Zero Pt] {ℓ : ℕ} (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (st : (LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)) × KemFailTrackState P.C.F) :
    (simulateQ (simDeliverForgeOracleDedupTrackHalted P K Dh encPt encT decT lam qep B) A).run' st =
      (simulateQ (simDeliverForgeOracleTrackHalted P K Dh encPt encT decT lam qep B) A).run' st := by
  let hook := deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)
  have hdl_canon : ∀ sC ex Q w,
      Prod.map id (Prod.map simStateCCanon id) <$> semRecvHook P Dh encPt encT decT lam hook qep B sC ex Q w true =
      Prod.map id (Prod.map simStateCCanon id) <$>
        semRecvHook P Dh encPt encT decT lam hook qep B (simStateCCanon sC) ex Q w true := fun sC ex Q w => by
    have h := semHandleHookDedup_simStateCCanon' P Dh encPt encT decT lam hook qep B (.inl (.inl (.inr (Q, w)))) sC ex
    have hp : hook.onDeliverPost = fun _ _ _ ex' => pure ex' := rfl
    unfold semHandleHookDedup semHandleHook at h; dsimp only [] at h; rw [hp] at h
    simpa only [pure_bind, Prod.mk.eta, bind_pure] using h
  have hstep : ∀ {α : Type}
      (oa₁ oa₂ : DFComp Pt ℓ (α × (LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt))))
      (f : α → KemFailTrackState P.C.F),
      Prod.map id (Prod.map simStateCCanon id) <$> oa₁ = Prod.map id (Prod.map simStateCCanon id) <$> oa₂ →
      Prod.map id (Prod.map (Prod.map simStateCCanon id) id) <$> (oa₁ >>= fun x => pure (x.1, (x.2, f x.1))) =
      Prod.map id (Prod.map (Prod.map simStateCCanon id) id) <$> (oa₂ >>= fun x => pure (x.1, (x.2, f x.1))) :=
    fun oa₁ oa₂ f heq => by
      have hp : ∀ (oa : DFComp Pt ℓ (_ × (LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)))),
          Prod.map id (Prod.map (Prod.map simStateCCanon id) id) <$> (oa >>= fun x => pure (x.1, (x.2, f x.1))) =
          (Prod.map id (Prod.map simStateCCanon id) <$> oa) >>= fun x => pure (x.1, (x.2, f x.1)) :=
        fun oa => by rw [map_bind, bind_map_left]; exact bind_congr fun ⟨_, _, _⟩ => by simp [Prod.map]
      rw [hp oa₁, hp oa₂, heq]
  have harm : ∀ (isDedup : Bool)
      (t : (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes).Domain)
      (st : (LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)) × KemFailTrackState P.C.F),
      Prod.map id (Prod.map (Prod.map simStateCCanon id) id) <$>
        ((match isDedup with
          | true => simDeliverForgeOracleDedupTrackHalted P K Dh encPt encT decT lam qep B
          | false => simDeliverForgeOracleTrackHalted P K Dh encPt encT decT lam qep B) t).run st =
        Prod.map id (Prod.map (Prod.map simStateCCanon id) id) <$>
          ((simDeliverForgeOracleTrackHalted P K Dh encPt encT decT lam qep B) t).run
            (Prod.map (Prod.map simStateCCanon id) id st) := by
    intro isDedup t ⟨⟨sC, ex⟩, tr⟩
    rcases t with n | ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · cases isDedup <;> simp [simDeliverForgeOracleDedupTrackHalted, simDeliverForgeOracleTrackHalted,
        StateT.run_lift, Prod.map, simStateCCanon_idem]
    · cases isDedup <;> exact semSendTrackHalted_simStateCCanon' P K Dh encPt encT lam qep sC ex tr Q m₀ none r
    · cases isDedup <;> exact semSendTrackHalted_simStateCCanon' P K Dh encPt encT lam qep sC ex tr Q m₀ (some m₁) r
    · cases isDedup <;> (
        dsimp only [simDeliverForgeOracleDedupTrackHalted, simDeliverForgeOracleTrackHalted,
          StateT.run, StateT.mk, Prod.map, id_eq]
        exact hstep _ _ (fun res => match res, sC.base.honest.reverse.findIdx?
            (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) with
          | some (.accepted _ _ _), some j => stepKemFailDeliver P.C.F K tr Q j | _, _ => tr)
          (hdl_canon sC ex Q w))
    · cases isDedup
      · exact hstep _ _ (fun _ => tr) (semHandleHook_simStateCCanon' P Dh encPt encT decT lam hook qep B (.inl (.inr (Q, w))) sC ex)
      · exact hstep _ _ (fun _ => tr) (semHandleHookDedup_simStateCCanon' P Dh encPt encT decT lam hook qep B (.inl (.inr (Q, w))) sC ex)
    · cases isDedup
      · exact hstep _ _ (fun _ => tr) (semHandleHook_simStateCCanon' P Dh encPt encT decT lam hook qep B (.inr Q) sC ex)
      · exact hstep _ _ (fun _ => tr) (semHandleHookDedup_simStateCCanon' P Dh encPt encT decT lam hook qep B (.inr Q) sC ex)
  exact run'_simulateQ_eq_of_idem_proj
    (simDeliverForgeOracleDedupTrackHalted P K Dh encPt encT decT lam qep B)
    (simDeliverForgeOracleTrackHalted P K Dh encPt encT decT lam qep B)
    (Prod.map (Prod.map simStateCCanon id) id) (harm true) (harm false) A rfl

/-! ## Clamp-to-unclamped coupling (polymorphic over `DFRunnerSpec`) -/

private def runDFMTrack {PQ Pt α : Type} {F : ShaCompress} {ℓ : ℕ}
    (m : StateT (LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState F) (DeliverForgeM Pt ℓ) α)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState F) :
    DFComp Pt ℓ (α × ((LibsignalToModularSchemeSimState PQ Pt ℓ × List (Fig8C Pt)) × KemFailTrackState F)) :=
  (m.run (sC, tr)).run ex >>= fun ⟨⟨a, sC', tr'⟩, ex'⟩ => pure (a, ((sC', ex'), tr'))

private theorem runDFMTrack_bind {PQ Pt α β : Type} {F : ShaCompress} {ℓ : ℕ}
    (m : StateT (LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState F) (DeliverForgeM Pt ℓ) α)
    (f : α → StateT (LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState F) (DeliverForgeM Pt ℓ) β)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState F) :
    runDFMTrack (m >>= f) sC ex tr =
      (runDFMTrack m sC ex tr >>= fun ⟨a, ⟨⟨sC', ex'⟩, tr'⟩⟩ => runDFMTrack (f a) sC' ex' tr') := by
  simp only [runDFMTrack, StateT.run_bind, bind_assoc, pure_bind]

private theorem fig8ToDFImpl_liftM_probComp {Pt α : Type} {ℓ : ℕ} (p : ProbComp α)
    (ex : List (SimFig8C Pt)) :
    (simulateQ (fig8ToDFImpl Pt ℓ) (liftM p : OracleComp (unifSpec + CryptoGames.SM.spec
      (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)) α)).run ex =
      ((liftM p : DFComp Pt ℓ α) >>= fun a => pure (a, ex)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t mx ih =>
    change (simulateQ (fig8ToDFImpl Pt ℓ) (query (spec := unifSpec + CryptoGames.SM.spec
        (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)) (.inl t) >>=
        fun u => liftM (mx u))).run ex =
      ((query (spec := unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) (SimFig8C Pt)) (.inl t) >>= fun u => liftM (mx u)) >>= fun a => pure (a, ex))
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    change (StateT.lift (query (spec := unifSpec + specDF (SimFig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)) (.inl t)) >>=
        fun u => simulateQ (fig8ToDFImpl Pt ℓ) (liftM (mx u))).run ex = _
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]; exact bind_congr fun u => ih u

private theorem semSendTrackHalted_deliverForge_eq {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt]
    [Zero Pt] {ℓ : ℕ} (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (qep : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (SimFig8C Pt))
    (tr : KemFailTrackState P.C.F) (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ))
    (r : Option (BitVec 512)) :
    semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ chal r =
      let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
      runDFMTrack (simSendCTrackHalted P K qep (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
        (deliverForgeHook Pt ℓ) Q m₀ chal r) sC ex tr := by
  have htr : ∀ (Q : Party) m rc ex, (simulateQ (fig8ToDFImpl Pt ℓ)
      (CryptoGames.SM.transmitQuery Q m rc)).run ex =
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)).onTr Q m rc ex := fun Q m rc ex => by
    simp only [CryptoGames.SM.transmitQuery, query, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, fig8ToDFImpl, deliverForgeSemHook, StateT.run_bind,
      stateT_lift_run, pure_bind, bind_assoc]
    exact bind_congr fun res => by cases res <;> rfl
  have hch : ∀ (Q : Party) m₀ m₁ rc ex, (simulateQ (fig8ToDFImpl Pt ℓ)
      (CryptoGames.SM.challQuery Q m₀ m₁ rc)).run ex =
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)).onCh Q m₀ m₁ rc ex := fun Q m₀ m₁ rc ex => by
    simp only [CryptoGames.SM.challQuery, query, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, fig8ToDFImpl, deliverForgeSemHook, StateT.run_bind,
      stateT_lift_run, pure_bind, bind_assoc]
    exact bind_congr fun res => by cases res <;> rfl
  dsimp only []; unfold semSendTrackHalted runDFMTrack simSendCTrackHalted scPostSendPure
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases href : (sC.base.stopped || sC.base.mir.win || !(noBobSendInEpoch0 sC.base.mir Q))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
    · simp only [StateT.run_pure, pure_bind]
    · dsimp only []; cases hchG : (chal.isSome && !(s₁.safeCh 3 Q))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases r with _ | rq
        · simp only [deliverForgeHook, StateT.run_bind, stateT_lift_run,
            fig8ToDFImpl_liftM_probComp, pure_bind, bind_assoc]
          refine bind_congr fun x => ?_
          cases hcand : (stepKemFailSend P.C.F K tr Q x).cand.isSome
          · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_bind,
              stateT_lift_run, pure_bind]
            rcases mkPub (P := P) sC.base Q x (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
                BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩
            · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
            · dsimp only []; cases chal <;>
                simp only [StateT.run_bind, stateT_lift_run, htr, hch, deliverForgeSemHook,
                  pure_bind, bind_assoc] <;>
                (refine bind_congr fun res => ?_; rcases res with _ | c
                 · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                 · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, List.head?_cons]
                   rcases (sC.kept Q).full with _ | st <;> rfl)
          · simp only [↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        · simp only [deliverForgeHook, simulateQ_pure, StateT.run_bind, stateT_lift_run, pure_bind]
          cases hcand : (stepKemFailSend P.C.F K tr Q rq).cand.isSome
          · simp only [Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def,
              simulateQ_bind, simulateQ_pure, StateT.run_bind, stateT_lift_run,
              fig8ToDFImpl_liftM_probComp, pure_bind, bind_assoc]
            refine bind_congr fun x => ?_
            rcases mkPub (P := P) sC.base Q rq (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
                BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩
            · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
            · cases chal <;>
                simp only [StateT.run_bind, stateT_lift_run, htr, hch, deliverForgeSemHook,
                  pure_bind, bind_assoc] <;>
                (refine bind_congr fun res => ?_; rcases res with _ | c
                 · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
                 · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, List.head?_cons]
                   rcases (sC.kept Q).full with _ | st <;> rfl)
          · simp only [↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      · simp only [↓reduceIte, StateT.run_pure, pure_bind]
  · simp only [↓reduceIte, StateT.run_pure, pure_bind]

private theorem simDeliverForgeTrackHalted_eq_bind_runDFMTrack {PQ Pt : Type} [Inhabited PQ]
    [DecidableEq Pt] [Zero Pt] {ℓ : ℕ} (P : Params PQ (BitVec 512)) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep : ℕ) (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) :
    simDeliverForgeTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A =
      ((liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : DFComp Pt ℓ (BitVec 256)) >>=
        fun pqrKey => runDFMTrack (simulateQ (simImplCTrackHalted P K encT decT qep
          (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
          (lFS P.C P.codec ℓ encT idOf 25000) (deliverForgeHook Pt ℓ) Dh) A)
          (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) []
          (initKemFailTrack P.C.F pqrKey) >>= fun r => pure r.1) := by
  subst hid; unfold simDeliverForgeTrackHalted simRunCTrackHaltedWith; dsimp only [deliverForgeHook]
  rw [StateT.run'_eq, StateT.run_bind, fig8ToDFImpl_liftM_probComp]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr fun pqrKey => ?_; unfold runDFMTrack
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp,
    Function.comp_def, bind_assoc, pure_bind]

section RunnerTrackHalted

variable {PQ Pt St : Type} [DecidableEq Pt] [Zero Pt] {ℓ qep : ℕ}
  {tL : Option ℕ} {tStar : ℕ} {cfg : Config (LibsignalMsgPublicPart × Plain ℓ)}
  {P : Params PQ (BitVec 512)} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
  {impl : QueryImpl
    (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
    (StateT St ProbComp)}
  {projMir : St → Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)}
  {projGS : St → GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)}

private theorem semSendTrackHalted_runner_clampInv
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (K : MlKem) (B m : ℕ) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (SimFig8C Pt))
    (tr : KemFailTrackState P.C.F) (s : St) (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ))
    (r : Option (BitVec 512)) (hBase : SimBaseClampInv B (m + 1) sC.base)
    (hCell : CellGameClampInv B (m + 1) (projGS s)) :
    ∀ x ∈ support ((simulateQ impl
        (semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ chal r)).run s),
      SimBaseClampInv B m x.1.2.1.1.base ∧ CellGameClampInv B m (projGS x.2) := by
  rintro ⟨⟨w?, ⟨⟨sC', ex'⟩, tr'⟩⟩, s'⟩ hx
  rcases SimDeliverForgeHaltedSanGame.semSendTrackHalted_runner_mem h K sC sC' ex ex' tr tr'
      s s' Q m₀ chal r w? hx with
    ⟨rfl, rfl⟩ | ⟨s₁, rq, rc, pq', pub, res, hep, hres, hpost⟩
  · exact ⟨hBase.mono (Nat.le_succ m), hCell.mono (Nat.le_succ m)⟩
  · have hHook : CellGameClampInv B m (projGS s') ∧
        ∀ c, res = some c → c.1.1 + m + 1 ≤ B ∧ c.2.1 + m + 1 ≤ B := by
      rcases chal with _ | m₁
      on_goal 1 =>
        refine (h.semHookClampInv B).onTr_inv (Q := Q) (msg := (pub, m₀)) (rc := rc)
          (ex := (ex, s)) hCell (res, (match res with | some c => c :: ex | none => ex, s')) ?_
      on_goal 2 =>
        refine (h.semHookClampInv B).onCh_inv (Q := Q) (m₀ := (pub, m₀)) (m₁ := (pub, m₁))
          (rc := rc) (ex := (ex, s)) hCell (res, (match res with | some c => c :: ex | none => ex, s')) ?_
      all_goals
        simp only [deliverForgeRunnerSemHook, deliverForgeSemHook, simulateQ_bind,
          StateT.run_bind, bind_assoc, mem_support_bind_iff]
        refine ⟨(res, s'), hres, ?_⟩; rcases res with _ | c <;> simp [simulateQ_pure, StateT.run_pure]
    rcases res with _ | c
    · subst hpost; exact ⟨hBase.mono (Nat.le_succ m), hHook.1⟩
    · subst hpost
      exact ⟨scPostSendPure_clampInv P Dh encPt encT lam hep m₀ chal.isSome pq' _ c
        hBase (hHook.2 c rfl), hHook.1⟩

private theorem simulateQ_runner_simDeliverForgeOracleTrackHalted_eq [Inhabited PQ]
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (K : MlKem) (decT : PublicKey → Option Pt) (B : ℕ) (h232 : 2 ^ 32 ≤ B) {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes) α)
    (m : ℕ) (hm : oa.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)) m)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (SimFig8C Pt))
    (tr : KemFailTrackState P.C.F) (s : St)
    (hInv : SimBaseClampInv B m sC.base ∧ CellGameClampInv B m (projGS s)) :
    (simulateQ impl ((simulateQ (simDeliverForgeOracleTrackHalted P K Dh encPt encT decT lam qep B)
        oa).run ((sC, ex), tr))).run s =
      let idOf : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
      (simulateQ impl (runDFMTrack (simulateQ (simImplCTrackHalted P K encT decT qep
        (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
        (lFS P.C P.codec ℓ encT idOf 25000) (deliverForgeHook Pt ℓ) Dh) oa) sC ex tr)).run s := by
  have hliftS : ∀ {β : Type} (mx : StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (DeliverForgeM Pt ℓ) β)
      sC ex (tr : KemFailTrackState P.C.F),
      runDFMTrack (do let x ← get; let y ← StateT.lift (mx.run x.1); set (y.2, x.2); pure y.1) sC ex tr =
      (runDFM mx sC ex >>= fun x => pure (x.1, (x.2, tr))) := fun _ _ _ _ => by
    simp only [runDFMTrack, runDFM, StateT.run_bind, StateT.run_get, StateT.run_set,
      StateT.run_pure, stateT_lift_run, pure_bind, bind_assoc]
  have hunpack : ∀ {β : Type}
      (mx : DFComp Pt ℓ (β × (LibsignalToModularSchemeSimState PQ Pt ℓ × List (SimFig8C Pt))))
      (f : β → KemFailTrackState P.C.F) {res sC' ex' tr' s s'},
      ((res, ((sC', ex'), tr')), s') ∈ support
        ((simulateQ impl (mx >>= fun x => pure (x.1, (x.2, f x.1)))).run s) →
      ((res, (sC', ex')), s') ∈ support ((simulateQ impl mx).run s) := fun mx f _ _ _ _ _ _ hmem => by
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨⟨_, _, _⟩, _⟩, hrec, ⟨rfl, ⟨rfl, rfl⟩, _⟩, rfl⟩ := hmem; exact hrec
  dsimp only []; let idOf0 : Party → IdentityKey := fun R => if R == Party.A then P.idA else P.idB
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf0 25000 lam
  have hHookInv := h.semHookClampInv B
  induction oa using OracleComp.inductionOn generalizing m sC ex tr s with
  | pure a => simp only [runDFMTrack, simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind qy u ih =>
    rw [isQueryBoundP_query_bind_iff] at hm; rcases hm with ⟨hq0, hu⟩
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, runDFMTrack_bind,
      simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, MonadLift.monadLift]
    rcases qy with n | t
    · simp only [isGameQuery, ↓reduceIte] at hu
      have hinl : (simDeliverForgeOracleTrackHalted P K Dh encPt encT decT lam qep B (.inl n)).run
          ((sC, ex), tr) =
          runDFMTrack (simImplCTrackHalted P K encT decT qep fig (lFS P.C P.codec ℓ encT idOf0 25000)
            (deliverForgeHook Pt ℓ) Dh (.inl n)) sC ex tr := by
        dsimp only [simDeliverForgeOracleTrackHalted, simImplCTrackHalted, HAdd.hAdd, Add.add,
          QueryImpl.add, Sum.elim, deliverForgeHook, runDFMTrack]
        rw [StateT.run_lift, stateT_lift_run, StateT.run_bind, fig8ToDFImpl_liftM_probComp]
        simp only [StateT.run_pure, bind_assoc, pure_bind]; rfl
      rw [← hinl]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨r, ⟨⟨sC', ex'⟩, tr'⟩⟩, s'⟩ hmem => ?_
      change ((r, ((sC', ex'), tr')), s') ∈ support ((impl (.inl n) s >>=
        fun ⟨r, s₁⟩ => pure ((r, ((sC, ex), tr)), s₁))) at hmem
      rw [h.inl_eq] at hmem
      simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨_, _, ⟨_, ⟨⟨rfl, rfl⟩, rfl⟩⟩, rfl⟩ := hmem; exact ih r m (hu r) _ _ _ _ hInv
    · simp only [isGameQuery, ↓reduceIte] at hq0 hu
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hq0.resolve_left (by decide); omega⟩
      have hep : ∀ R, sC.base.mir.epoch R + 1 ≤ B := fun R => by have := hInv.1.hep R; omega
      have hch : ∀ R, ∀ g ∈ sC.base.chains R, g.epoch ≤ B := fun R g hg => by have := hInv.1.hch R g hg; omega
      rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
      · change ((simulateQ impl (semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ none r)).run s >>= _) =
          ((simulateQ impl (runDFMTrack (simSendCTrackHalted P K qep fig (deliverForgeHook Pt ℓ) Q m₀ none r) sC ex tr)).run s >>= _)
        rw [← semSendTrackHalted_deliverForge_eq]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨res, ⟨⟨sC', ex'⟩, tr'⟩⟩, s'⟩ hmem =>
          ih res m' (by simpa using hu res) sC' ex' tr' s'
            (semSendTrackHalted_runner_clampInv h K B m' sC ex tr s Q m₀ none r hInv.1 hInv.2 _ hmem)
      · change ((simulateQ impl (semSendTrackHalted P K Dh encPt encT lam qep sC ex tr Q m₀ (some m₁) r)).run s >>= _) =
          ((simulateQ impl (runDFMTrack (simSendCTrackHalted P K qep fig (deliverForgeHook Pt ℓ) Q m₀ (some m₁) r) sC ex tr)).run s >>= _)
        rw [← semSendTrackHalted_deliverForge_eq]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨res, ⟨⟨sC', ex'⟩, tr'⟩⟩, s'⟩ hmem =>
          ih res m' (by simpa using hu res) sC' ex' tr' s'
            (semSendTrackHalted_runner_clampInv h K B m' sC ex tr s Q m₀ (some m₁) r hInv.1 hInv.2 _ hmem)
      · have hdl : runDFMTrack (simImplCTrackHalted P K encT decT qep fig (lFS P.C P.codec ℓ encT idOf0 25000)
            (deliverForgeHook Pt ℓ) Dh (.inr (.inl (.inl (.inr (Q, w)))))) sC ex tr =
            (simDeliverForgeOracleTrackHalted P K Dh encPt encT decT lam qep B
              (.inr (.inl (.inl (.inr (Q, w)))))).run ((sC, ex), tr) := by
          have hStep := semHandleHook_deliverForge_eq (PQC := BitVec 512) P Dh encPt encT decT lam
            qep B (.inl (.inl (.inr (Q, w)))) sC ex (by omega) hep hch (fun _ => Or.inl h232)
          have hp : (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ)).onDeliverPost =
            fun _ _ _ ex₁ => pure ex₁ := rfl
          unfold semHandleHook at hStep
          dsimp only [simImplC, HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim] at hStep
          rw [hp] at hStep; simp only [pure_bind, Prod.mk.eta, bind_pure] at hStep
          dsimp only [simImplCTrackHalted, simDeliverForgeOracleTrackHalted, HAdd.hAdd, Add.add,
            QueryImpl.add, Sum.elim, StateT.run, StateT.mk]
          have hget : runDFMTrack (get : StateT _ (DeliverForgeM Pt ℓ) _) sC ex tr =
            pure ((sC, tr), ((sC, ex), tr)) := rfl
          rw [runDFMTrack_bind]; change (runDFMTrack get sC ex tr >>= _) = _; rw [hget, pure_bind]
          dsimp only []; rw [runDFMTrack_bind]; erw [hliftS (guardC _)]; rw [← hStep, bind_assoc]
          refine bind_congr fun ⟨res, sC₁, ex₁⟩ => ?_; simp only [pure_bind]
          suffices ∀ j? : Option ℕ, runDFMTrack (match res, j? with
              | some (.accepted _ _ _), some j => do
                  modify fun x : LibsignalToModularSchemeSimState PQ Pt ℓ × KemFailTrackState P.C.F =>
                    (x.1, stepKemFailDeliver P.C.F K x.2 Q j)
                  pure res
              | _, _ => pure res) sC₁ ex₁ tr =
            pure (res, (sC₁, ex₁), match res, j? with
              | some (.accepted _ _ _), some j => stepKemFailDeliver P.C.F K tr Q j | _, _ => tr)
            from this _
          intro j?; rcases res with _ | (_ | ⟨t', i', pm'⟩)
          · simp only [runDFMTrack, StateT.run_pure, pure_bind]
          · simp only [runDFMTrack, StateT.run_pure, pure_bind]
          · rcases j? with _ | j
            · simp only [runDFMTrack, StateT.run_pure, pure_bind]
            · have hmod : (modify (fun x : LibsignalToModularSchemeSimState PQ Pt ℓ ×
                  KemFailTrackState P.C.F => (x.1, stepKemFailDeliver P.C.F K x.2 Q j)) :
                  StateT _ (DeliverForgeM Pt ℓ) PUnit).run (sC₁, tr) =
                pure ((), (sC₁, stepKemFailDeliver P.C.F K tr Q j)) := rfl
              simp only [runDFMTrack, StateT.run_bind, hmod, pure_bind, StateT.run_pure]
        rw [hdl]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨res, ⟨⟨sC', ex'⟩, tr'⟩⟩, s'⟩ hmem =>
          ih res m' (by simpa using hu res) sC' ex' tr' s'
            (semRecvHook_preserves_clampInv P Dh encPt encT decT lam hHookInv m' qep h232
              sC (ex, s) Q w true hInv.1 hInv.2 _ (by
                rw [← runRunnerDF_semRecvHook, support_map]
                change ((res, ((sC', ex'), tr')), s') ∈ support ((simulateQ impl (_ >>= _)).run s) at hmem
                simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
                  StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
                obtain ⟨⟨⟨res₁, sC₁, ex₁⟩, s₁⟩, hrec, ⟨rfl, ⟨rfl, rfl⟩, _⟩, rfl⟩ := hmem
                exact ⟨((res, (sC', ex')), s'), hrec, rfl⟩))
      · have hij := semHandleHook_deliverForge_eq (PQC := BitVec 512) P Dh encPt encT decT lam
          qep B (.inl (.inr (Q, w))) sC ex (by omega) hep hch (fun _ => Or.inl h232)
        rw [show runDFMTrack (simImplCTrackHalted P K encT decT qep fig (lFS P.C P.codec ℓ encT idOf0 25000)
            (deliverForgeHook Pt ℓ) Dh (.inr (.inl (.inr (Q, w))))) sC ex tr =
            (simDeliverForgeOracleTrackHalted P K Dh encPt encT decT lam qep B (.inr (.inl (.inr (Q, w))))).run
              ((sC, ex), tr) by
          dsimp only [semHandleHook, simImplC, simImplCTrackHalted, simDeliverForgeOracleTrackHalted,
            HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim, StateT.run, StateT.mk] at hij ⊢
          erw [hliftS (guardC _)]; rw [← hij]]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨res, ⟨⟨sC', ex'⟩, tr'⟩⟩, s'⟩ hmem =>
          ih res m' (by simpa using hu res) sC' ex' tr' s'
            (semRecvHook_preserves_clampInv P Dh encPt encT decT lam hHookInv m' qep h232
              sC (ex, s) Q w false hInv.1 hInv.2 _ (by
                rw [← runRunnerDF_semRecvHook, support_map]
                exact ⟨((res, (sC', ex')), s'), hunpack _ (fun _ => tr) hmem, rfl⟩))
      · have hcr := semHandleHook_deliverForge_eq (PQC := BitVec 512) P Dh encPt encT decT lam
          qep B (.inr Q) sC ex (by omega) hep hch (fun _ => Or.inl h232)
        rw [show runDFMTrack (simImplCTrackHalted P K encT decT qep fig (lFS P.C P.codec ℓ encT idOf0 25000)
            (deliverForgeHook Pt ℓ) Dh (.inr (.inr Q))) sC ex tr =
            (simDeliverForgeOracleTrackHalted P K Dh encPt encT decT lam qep B (.inr (.inr Q))).run
              ((sC, ex), tr) by
          dsimp only [semHandleHook, simImplC, simImplCTrackHalted, simDeliverForgeOracleTrackHalted,
            HAdd.hAdd, Add.add, QueryImpl.add, Sum.elim, StateT.run, StateT.mk] at hcr ⊢
          erw [hliftS (guardC _)]; rw [← hcr]]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨res, ⟨⟨sC', ex'⟩, tr'⟩⟩, s'⟩ hmem =>
          ih res m' (by simpa using hu res) sC' ex' tr' s'
            (semCorrHook_preserves_clampInv P Dh encT hHookInv m' sC (ex, s) Q hInv.1 hInv.2 _
              (by rw [← runRunnerDF_semCorrHook, support_map]
                  exact ⟨((res, (sC', ex')), s'), hunpack _ (fun _ => tr) hmem, rfl⟩))

private theorem run_simDeliverForgeClampTrackHalted_eq [Inhabited PQ]
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (K : MlKem) (decT : PublicKey → Option Pt)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (q : ℕ) (hq : CryptoGames.SM.MakesAtMostQueries A q) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (s₀ : St) (hgs₀ : CellGameClampInv (2 ^ 32) q (projGS s₀)) :
    (simulateQ impl (simDeliverForgeClampTrackHalted P K Dh encPt encT decT lam qep (2 ^ 32) A)).run s₀ =
      (simulateQ impl (simDeliverForgeTrackHalted P K ℓ Dh encPt encT decT
        (fun R => if R == Party.A then P.idA else P.idB) lam qep A)).run s₀ := by
  rw [simDeliverForgeTrackHalted_eq_bind_runDFMTrack P K Dh encPt encT decT lam qep _ rfl A]
  unfold simDeliverForgeClampTrackHalted
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind,
    StateT.run_bind, implDF_liftM_probComp _ h.inl_eq, simulateQ_pure, StateT.run_pure,
    bind_assoc, pure_bind]
  refine bind_congr fun pqrKey => ?_
  rw [simulateQ_runner_simDeliverForgeOracleTrackHalted_eq h K decT (2 ^ 32) (Nat.le_refl _) A q
    ((makesAtMostQueries_iff_isGameQuery A q).mp hq)
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) []
    (initKemFailTrack P.C.F pqrKey) s₀
    ⟨simBaseClampInv_init (2 ^ 32) q _ _ (by omega), hgs₀⟩]

end RunnerTrackHalted

/-! ## Cell & Bucket end-to-end instantiations -/

theorem runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSanTrackHalted_eq
    {PQ Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ) (tL : Option ℕ) (t : ℕ) (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (q : ℕ) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    runBaseDFCellTPaper fig (qep + 1) tL t sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSanTrackHalted P K ℓ Dh encPt encT decT lam qep B T Kc Bsk A)) =
      runBaseDFCellTPaper fig (qep + 1) tL t sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampTrackHalted P K Dh encPt encT decT lam qep B A)) := by
  have hDedup : simDeliverForgeClampDedupTrackHalted P K Dh encPt encT decT lam qep B A =
      simDeliverForgeClampTrackHalted P K Dh encPt encT decT lam qep B A :=
    bind_congr fun _ =>
      run'_simulateQ_simDeliverForgeOracleDedupTrackHalted_eq P K Dh encPt encT decT lam qep B A _
  rw [← hDedup]
  exact runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSanTrackHalted_eq_dedup
    P K Dh encPt encT decT lam qep B T Kc Bsk tL t idOf hid A q hq hT hKc hBsk

theorem runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampTrackHalted_eq
    {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep : ℕ) (tL : Option ℕ) (t : ℕ) (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (q : ℕ) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    runBaseDFCellTPaper fig (qep + 1) tL t sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampTrackHalted P K Dh encPt encT decT lam qep (2 ^ 32) A)) =
      runBaseDFCellTPaper fig (qep + 1) tL t sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A)) := by
  subst hid; dsimp only []
  rw [runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF,
    runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF]
  refine bind_congr fun k => bind_congr fun b => ?_
  dsimp only [runCellDF]
  rw [run_simDeliverForgeClampTrackHalted_eq (cellRunnerSpec P Dh encPt encT lam qep tL t)
    K decT A q hq hq32 ({ st := fun _ => (), b := b }, initState _ k false)
    (cellGameClampInv_init P Dh encPt encT lam _ (2 ^ 32) q k false (by omega))]

/-- End-to-end `forgeGuessedAdvantageCellPaper` equality coupling
`simDeliverForgeClampSanQTrackHalted` directly to `Refinement.simDeliverForgeTrackHalted`. -/
theorem forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClampSanQTrackHalted_eq
    {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    forgeGuessedAdvantageCellPaper fig (qep + 1) sameHdrScheme tL t
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSanQTrackHalted P K ℓ Dh encPt encT decT lam qep q A)) =
      forgeGuessedAdvantageCellPaper fig (qep + 1) sameHdrScheme tL t
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A)) := by
  dsimp only [simDeliverForgeClampSanQTrackHalted]
  rw [forgeGuessedAdvantageCellPaperT_eq_runBaseDFCellTPaper,
    runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSanTrackHalted_eq
      P K Dh encPt encT decT lam qep (2 ^ 32) (50000 * q) (25001 * q + 25000) (25000 * q)
      tL t idOf hid A q hq (by omega) (by omega) (by omega),
    runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampTrackHalted_eq
      P K Dh encPt encT decT lam qep tL t idOf hid A q hq hq32,
    ← forgeGuessedAdvantageCellPaperT_eq_runBaseDFCellTPaper]

/-- End-to-end `forgeBucketAdvantagePaper` equality coupling
`simDeliverForgeClampSanQTrackHalted` directly to `Refinement.simDeliverForgeTrackHalted`. -/
theorem forgeBucketAdvantagePaper_challSimDF'Paper_simDeliverForgeClampSanQTrackHalted_eq
    {PQ Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (P : Params PQ (BitVec 512)) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool) (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    forgeBucketAdvantagePaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSanQTrackHalted P K ℓ Dh encPt encT decT lam qep q A)) =
      forgeBucketAdvantagePaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeTrackHalted P K ℓ Dh encPt encT decT idOf lam qep A)) := by
  subst hid; dsimp only [simDeliverForgeClampSanQTrackHalted]
  have hgame :
      forgeGameBucketPaper (lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam) 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSanTrackHalted P K ℓ Dh encPt encT decT lam qep
            (2 ^ 32) (50000 * q) (25001 * q + 25000) (25000 * q) A)) =
      forgeGameBucketPaper (lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam) 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeTrackHalted P K ℓ Dh encPt encT decT
            (fun R => if R == Party.A then P.idA else P.idB) lam qep A)) := by
    have hDedup : simDeliverForgeClampDedupTrackHalted P K Dh encPt encT decT lam qep (2 ^ 32) A =
        simDeliverForgeClampTrackHalted P K Dh encPt encT decT lam qep (2 ^ 32) A :=
      bind_congr fun _ =>
        run'_simulateQ_simDeliverForgeOracleDedupTrackHalted_eq P K Dh encPt encT decT lam qep (2 ^ 32) A _
    rw [forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF,
      forgeGameBucketPaper_challSimDF'Paper_eq_runBucketDF]
    refine bind_congr fun k => bind_congr fun b => ?_
    have hspec := bucketRunnerSpec (ℓ := ℓ) P Dh encPt encT lam qep tL par
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    have hstep1 :
        runBucketDF P Dh encPt encT lam qep tL par
          (simDeliverForgeClampSanTrackHalted P K ℓ Dh encPt encT decT lam qep (2 ^ 32)
            (50000 * q) (25001 * q + 25000) (25000 * q) A)
          ({ st := fun _ => (), b := b }, (initState fig k false, none)) =
        runBucketDF P Dh encPt encT lam qep tL par
          (simDeliverForgeClampDedupTrackHalted P K Dh encPt encT decT lam qep (2 ^ 32) A)
          ({ st := fun _ => (), b := b }, (initState fig k false, none)) := by
      unfold simDeliverForgeClampSanTrackHalted simDeliverForgeClampDedupTrackHalted
      simp only [runBucketDF, simulateQ_bind, StateT.run_bind, bucketImplDF_liftM_probComp, StateT.run'_eq,
        map_eq_bind_pure_comp, Function.comp_def, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
      refine bind_congr fun pqrKey => ?_
      rw [simulateQ_runner_simDeliverForgeOracleSanTrackHalted_eq hspec K decT (2 ^ 32)
        (50000 * q) (25001 * q + 25000) (25000 * q) A q ((makesAtMostQueries_iff_isGameQuery A q).mp hq)
        (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) []
        (initKemFailTrack P.C.F pqrKey) ({ st := fun _ => (), b := b }, (initState _ k false, none))
        (by omega) (by omega) (by omega) (sanInv_init P Dh encPt encT lam q k pqrKey false)]
    dsimp only [runBucketDF] at hstep1 ⊢
    rw [hstep1, hDedup, run_simDeliverForgeClampTrackHalted_eq hspec K decT A q hq hq32
      ({ st := fun _ => (), b := b }, (initState _ k false, none))
      (cellGameClampInv_init P Dh encPt encT lam _ (2 ^ 32) q k false (by omega))]
  simp only [forgeBucketAdvantagePaper, hgame]

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCoupling
