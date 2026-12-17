/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackTier2 -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2Defs
public import Computational.Proofs.ReductionDsl.SM.GameCosted -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.SmReachInvParty -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.HaltedSpkDefs
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInProg
import Computational.Proofs.ReductionDsl.SpkLeakRed
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.ReductionDsl.LibsignalBoundDDHChain
import Computational.Proofs.SpqrV1Sync.TopStateTight

/-!
# Shared Relational and Bound Combinators for Tier-2 SPK Reductions

Factors out Tier-2 guard evaluations, `PartyReachInv` preservation, KEM-failure tracker bridges,
`transmitR`/`challR`/`corrR`/`deliver`/`inject`/init relational proof drivers, and `GRedBounded`
discharge lemmas shared across Tier-2 SPK reductions.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SpkTier2ArmsCommon

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Var Env Ops Iface Expr Comp CostedReduction bits bits_mono
  reductionSizeBudget atomicSig atomicSessionOps atomicSamplers extractPtPrfIface
  e2eSessionCodec BV256 BV512 PlainT GhostStT B smRT recvResultT recvResultEnc)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.Ratchet (expandPRG)
open CryptoGames.SM (Pos samIfNec posTy posEnc orE isSomeE otherE pGet Record RecvResult
  ConfigR GameState transmitR transmitImpl challR challImpl corrR inWindow
  partyEnc orE_eval isSomeE_eval letE_eval)
open CryptoGames.LibsignalSession (Crypto ShaCompress IdentityKey PublicKey KeyPair
  SessionState GhostState currentVersion maxReceiverChains maxMessageKeys maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (ratchetKeyAdmissible)
open CryptoGames.Ratchet.LibsignalSim (SimKemCoins SimBraidSt SimKemFailTrack
  simInitKemFailTrack simNextKemCoins simEkSideIsA simAuthNext simBe64
  simStepKemFailSend simStepKemFailDeliver)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1Init spqrV1SessionUniformCoins)
open CryptoVerification.SpqrV1Sync.SendTotal (topStateTight_init)
open CryptoVerification.LibsignalSession (GRedBounded)
open CryptoVerification.E2E (Bytes spkTier2Budget paramsIdsWithSpqr sessionSchemeU
  configRefuseEarlyBobCorr deliverSpk injectSpk receiveSpk initAOracle)
open CryptoVerification.E2E.Costed (gRedBounded_of_bounds liftM_sample_prod_bind_bv256)
open CryptoVerification.LibsignalSession.Costed (liftM_unif_query_bind)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailTrackState
  KemFailSessionTrack initKemFailTrack stepKemFailSend stepKemFailDeliver
  transmitRTrackHalted challRTrackHalted kemBraidParty)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv partyReachInv_send
  partyReachInv_initB)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
  (atomicSessionOps_sizeHonest atomicSamplers_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (sessGroupOp eval_sessGroupOp wk1Expr wk1Expr_eval liftTy liftVal liftEnv liftExpr liftExpr_eval
   atomicDraw256 atomicDraw256_eval atomicDraw512_eval drRecvAtomicOutT)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (comp_eval_ret
  comp_eval_bind comp_eval_ite comp_eval_caseOpt dummyBoolSessionRed
  dummyBoolSessionRed_totalQueries dummyBoolSessionRed_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys (spkMaxWireLen)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift (OracleCompRel)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingPure (Tier2Gs Tier2GsRel)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs
  (tier2GsRel_init_pair tier2GsRel_record_preserves tier2GsRel_accept_preserves)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingBase
  (tier2SmRWireE tier2SmRRecvE tier2SmRCorrE tier2RecvRejE tier2RecvAccE
   eval_tier2SmRWireE eval_tier2SmRRecvE eval_tier2SmRCorrE eval_tier2RecvRejE
   eval_tier2RecvAccE tier2RecTy tier2RecEnc tier2RecPos tier2RecMk eval_tier2RecPos
   eval_tier2RecMk e2eSessionCodec_rdec_tier2SmRenc tier2GsTy tier2GsEnc
   gsStTier2E gsBTier2E gsWinTier2E gsEpochTier2E gsIdxTier2E initGsTier2E eval_initGsTier2E
   setWinTier2E eval_setWinTier2E safeChTier2E eval_safeChTier2E safeInjTier2E eval_safeInjTier2E
   epMgmtTier2E eval_epMgmtTier2E gsChallTier2E eval_gsChallTier2E trivialTier2E eval_trivialTier2E
   corrAllowedTier2E eval_corrAllowedTier2E afterCorrAllowedTier2E eval_afterCorrAllowedTier2E
   inWindowTier2E eval_inWindowTier2E sendOKTier2E eval_sendOKTier2E
   corrOKTier2E eval_corrOKTier2E)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping
  (acceptCiphertextTier2E eval_acceptCiphertextTier2E inTransitTier2E eval_inTransitTier2E
   recordCiphertextTier2E eval_recordCiphertextTier2E sessionSchemeU_send_wire_length_le
   spk_totalCost_le_spkTier2Budget)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackTier2
  (kemTrackTier2T honestWiresTier2T kemSessionTrackTier2T kemTrackTier2Enc
   honestWiresTier2Enc kemSessionTrackTier2Enc KemTrackTier2Inv KemTrackTier2Inv.withCand
   kemTrackTier2Inv_stepSendSim recordHonestWireTier2E recordHonestWireTier2E_eval)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
  (spkInitArgT spkInitGsE2EE eval_spkInitGsE2EE receiveSpkAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInProg
  (receiveSpkAtomicC_eval_and_inv)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2Defs
  (samIfNec512Tier2C spkIjArmHaltedTier2C spkCrArmHaltedTier2C)

/-! ## KEM tracker bridge -/

section TrackerBridge

@[expose] def kemCoinsBridgeEnc : CryptoVerification.SpqrV1Sync.Braid.Coins → SimKemCoins
  | .init => .init
  | .seed s => .seed s
  | .both s r => .both s r

@[expose] def kemBridgeToSim {F : ShaCompress} (tr : KemFailTrackState F) :
    SimKemFailTrack F :=
  { e := tr.e, auth := tr.auth, c := kemCoinsBridgeEnc tr.c, st := tr.st,
    sentB := tr.sentB, sendCtr := tr.sendCtr, cand := tr.cand }

theorem kemBridgeToSim_init (F : ShaCompress) (k : BitVec 256) :
    kemBridgeToSim (initKemFailTrack F k) = simInitKemFailTrack F k := rfl

private theorem kemCoinsBridgeEnc_nextCoins (F : ShaCompress)
    (c : CryptoVerification.SpqrV1Sync.Braid.Coins)
    (st : SimBraidSt F) (tape : List (BitVec 8)) :
    kemCoinsBridgeEnc (CryptoVerification.SpqrV1Sync.Braid.nextCoins F c st tape) =
      simNextKemCoins F (kemCoinsBridgeEnc c) st tape := by
  cases c <;> cases st <;>
    simp only [CryptoVerification.SpqrV1Sync.Braid.nextCoins, simNextKemCoins,
      kemCoinsBridgeEnc] <;> split_ifs <;> rfl

private theorem simEkSideIsA_bne_bridge (e : BitVec 64) (Q : Party) :
    (simEkSideIsA e != (Q == .A)) =
      (CryptoVerification.SpqrV1Sync.Braid.ekSide e != kemBraidParty Q) := by
  cases Q <;> by_cases h : e.toNat % 2 = 1 <;>
    simp only [simEkSideIsA, CryptoVerification.SpqrV1Sync.Braid.ekSide,
      kemBraidParty, h, ↓reduceIte] <;> decide

theorem kemBridgeToSim_stepSend (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (r : BitVec 512) :
    kemBridgeToSim (stepKemFailSend F K tr Q r) =
      simStepKemFailSend F K (kemBridgeToSim tr) Q r := by
  unfold stepKemFailSend simStepKemFailSend; dsimp only [kemBridgeToSim]
  rcases (tr.st Q).send K (CryptoVerification.LibsignalSpqrV1.coinBytes r) with
      err | ⟨out, _⟩ <;>
    simp only [kemCoinsBridgeEnc_nextCoins, simEkSideIsA_bne_bridge] <;>
    congr 1 <;> rcases tr.cand with _ | p <;>
    rcases tr.c with _ | s | ⟨s, r₀⟩ <;> rcases tr.st Q <;> rfl

theorem kemBridgeToSim_stepDeliver (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (j : ℕ) :
    kemBridgeToSim (stepKemFailDeliver F K tr Q j) =
      simStepKemFailDeliver F K (kemBridgeToSim tr) Q j := by
  unfold stepKemFailDeliver simStepKemFailDeliver; dsimp only [kemBridgeToSim]
  rcases tr.sentB[j]? with _ | ⟨m, ctr⟩
  · rfl
  · dsimp only []
    rcases (tr.st Q).recv K m with err | out
    · rfl
    · dsimp only [CryptoVerification.SpqrV1Sync.Braid.noneMsg]
      by_cases hm : m = { epoch := tr.e + 1#64, payload := .none }
      · rcases tr.c with _ | s | ⟨s, r₀⟩ <;>
          simp [hm, kemCoinsBridgeEnc, simAuthNext,
            CryptoVerification.SpqrV1Sync.Braid.authNext,
            CryptoVerification.SpqrV1Sync.Braid.secOf,
            CryptoVerification.SpqrV1Sync.Braid.ss0Of,
            CryptoVerification.SpqrV1Sync.Braid.encOf,
            CryptoVerification.SpqrV1Sync.InSync.hdrOf,
            simBe64, CryptoVerification.SpqrV1Sync.Braid.be64]
      · simp [hm]

@[expose] def deliverPostTrack {Msg : Type} (F : ShaCompress) (K : MlKem)
    (trk : KemFailSessionTrack F Bytes) (x : Party × Bytes)
    (res : Option (RecvResult Msg)) : KemFailSessionTrack F Bytes :=
  match res, trk.2.reverse.findIdx? (fun wp => wp.1 == x.2 && wp.2 == x.1.other) with
  | some (.accepted _ _ _), some j => (stepKemFailDeliver F K trk.1 x.1 j, trk.2)
  | _, _ => trk

end TrackerBridge

/-! ## Generic `StateT`, `OracleComp`, and `PartyReachInv` helpers -/

section CoreHelpers

theorem extractPtPrfIface_liftP {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {α : Type} (p : ProbComp α) :
    (extractPtPrfIface ℓ Pt).liftP p =
      (liftM p : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) α) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [ReductionDsl.Iface.liftP]
  | query_bind t mx ih =>
    rw [ReductionDsl.Iface.liftP, simulateQ_query_bind, liftM_unif_query_bind]
    exact bind_congr ih

theorem liftM_prob_pure {Pt α : Type} (x : α) :
    (liftM (pure x : ProbComp α) :
      OracleComp (unifSpec + prfSpec Pt (BitVec 256)) α) = pure x := by
  simp only [← liftComp_eq_liftM, liftComp_pure]

theorem liftM_prob_bind {Pt α β : Type} (p : ProbComp α) (f : α → ProbComp β) :
    (liftM (p >>= f) : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) β) =
      (liftM p : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) α) >>=
        fun a => (liftM (f a) : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) β) := by
  simp only [← liftComp_eq_liftM, liftComp_bind]

theorem stateT_lift_get_run2 {S₁ S₂ : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (s₁ : S₁) (s₂ : S₂) :
    (((StateT.lift get : StateT S₁ (StateT S₂ M) S₂).run s₁).run s₂) =
      pure ((s₂, s₁), s₂) := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]

theorem stateT_lift_set_run2 {S₁ S₂ : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (s₁ : S₁) (s₂ s₂' : S₂) :
    (((StateT.lift (set s₂') : StateT S₁ (StateT S₂ M) PUnit).run s₁).run s₂) =
      pure (((), s₁), s₂') := by
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]

theorem stateT_lift_prob_run2_bind {S₁ S₂ α β : Type} (p : ProbComp α)
    (k : α → StateT S₁ (StateT S₂ ProbComp) β) (s₁ : S₁) (s₂ : S₂) :
    ((((StateT.lift (liftM p : StateT S₂ ProbComp α) >>= k).run s₁).run s₂)) =
      p >>= fun a => ((k a).run s₁).run s₂ := by
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
    bind_assoc, pure_bind]

@[expose] def uncurryStateT {S₁ S₂ : Type} {M : Type → Type} [Monad M] {α : Type}
    (m : StateT S₁ (StateT S₂ M) α) : StateT (S₁ × S₂) M α :=
  StateT.mk fun st => (fun z => (z.1.1, (z.1.2, z.2))) <$> ((m.run st.1).run st.2)

theorem simulateQ_uncurryStateT_run {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂} {S₁ S₂ α : Type}
    (impl : QueryImpl spec₁ (StateT S₁ (StateT S₂ (OracleComp spec₂))))
    (oa : OracleComp spec₁ α) (s₁ : S₁) (s₂ : S₂) :
    (simulateQ (fun qy => uncurryStateT (impl qy)) oa).run (s₁, s₂) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (((simulateQ impl oa).run s₁).run s₂) := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure a => simp
  | query_bind qy k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      StateT.run_bind, uncurryStateT, StateT.run_mk, map_eq_bind_pure_comp,
      Function.comp_def, bind_assoc, pure_bind]
    congr 1; funext z
    simpa only [uncurryStateT, id_eq, map_eq_bind_pure_comp, Function.comp_def] using
      ih z.1.1 z.1.2 z.2

theorem partyToBool_eq_partyEnc (p : Party) :
    _root_.ReductionDsl.partyToBool p = partyEnc p := by
  cases p <;> rfl

theorem otherE_eval_partyEnc {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {O0 : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (pE : Expr O0 Γ .bool) (ρ : Env Γ) (p : Party) (hp : pE.eval ρ = partyEnc p) :
    (otherE pE).eval ρ = partyEnc p.other := by
  cases p <;> simp [otherE, Expr.eval, hp, partyEnc, Party.other]

theorem epMgmt_st_eq {ℓ : ℕ}
    {gs gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    {Δ qep : ℕ} {p : Party} {bad : Bool}
    (h : gs.epMgmt Δ qep p bad = some gs') :
    gs'.st = gs.st := by
  unfold GameState.epMgmt at h; split_ifs at h <;> cases h <;> rfl

theorem rdec_deliver_map_recvResultEnc {ℓ : ℕ} {Pt : Type} (Q : Party) (c : Bytes)
    (smOut : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote)
    (rr? : Option (RecvResult (Plain ℓ)))
    (h : (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inr (Q, c)))) smOut = rr?) :
    smOut.2.1 = rr?.map recvResultEnc := by
  rw [← h]; dsimp only [e2eSessionCodec, _root_.ReductionDsl.smRdec]; rw [Option.map_map]
  rcases smOut.2.1 with _ | (⟨⟨⟩⟩ | ⟨t, i, _ | m⟩) <;> rfl

theorem partyReachInv_initA (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (rk1 ck0 ck1 s alice pqr : BitVec 256) :
    PartyReachInv C K
      ⟨.A, (((SessionState.new currentVersion idA idB rk1
          (spqrV1Init C.F K .a2b pqr)).addReceiverChain
          (KeyPair.generate C s).publicKey ⟨ck0, 0⟩).setSenderChain
          (KeyPair.generate C alice) ⟨ck1, 0⟩).setUnacknowledgedPreKeyMessage,
        0, [0]⟩ := by
  have hnot5 : ¬ (5 < 1) := by decide
  dsimp only [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
    SessionState.addReceiverChain, SessionState.new]
  refine ⟨topStateTight_init C.F K .a2b pqr, by simp [maxReceiverChains], ?_, ?_,
    by simp [maxReceiverChains]⟩
  · intro rc hrc
    simp only [maxReceiverChains, List.nil_append, List.length_singleton, hnot5,
      ↓reduceIte, List.mem_singleton] at hrc
    subst hrc; simp [maxMessageKeys]
  · intro rc hrc mk hmk
    simp only [maxReceiverChains, List.nil_append, List.length_singleton, hnot5,
      ↓reduceIte, List.mem_singleton] at hrc
    subst hrc; simp at hmk

theorem partyReachInv_record {ℓ : ℕ} (C : Crypto) (K : MlKem)
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hinv : ∀ Q, PartyReachInv C K (gs.st Q))
    (Δ : ℕ) (Q : Party) {st' : GhostState Bytes} (hst' : PartyReachInv C K st')
    (r : Record (Plain ℓ) Bytes) (isChall : Bool) :
    ∀ Q', PartyReachInv C K ((gs.record Δ Q st' r isChall).st Q') := fun Q' => by
  dsimp only [GameState.record]
  by_cases hQ : Q' = Q
  · subst hQ; rw [Function.update_self]; exact hst'
  · rw [Function.update_of_ne hQ]; exact hinv Q'

theorem partyReachInv_accept {ℓ : ℕ} (C : Crypto) (K : MlKem)
    {gs : GameState (GhostState Bytes) (Plain ℓ) Bytes}
    (hinv : ∀ Q, PartyReachInv C K (gs.st Q))
    (Q : Party) {st' : GhostState Bytes} (hst' : PartyReachInv C K st') (p0 : Pos) :
    ∀ Q', PartyReachInv C K ((gs.accept Q st' p0).st Q') := fun Q' => by
  dsimp only [GameState.accept, GameState.delete]
  by_cases hQ : Q' = Q
  · subst hQ; rw [Function.update_self]; exact hst'
  · rw [Function.update_of_ne hQ]; exact hinv Q'

theorem qep_le_spkTier2Budget (ℓ q qep qep' : ℕ) (hqep : qep ≤ q + 10) :
    qep ≤ spkTier2Budget q qep' ℓ := by
  have hb := spk_totalCost_le_spkTier2Budget q qep' ℓ 10 0 0
    (by unfold maxForwardJumps; omega) (by unfold maxForwardJumps; omega)
  omega

end CoreHelpers

/-! ## Tier-2 accessors, guards, and `GRedBounded` discharge -/

section Tier2AccessAndGuards

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "ASig" => atomicSig ℓ Pt

theorem eval_pGet_gsStTier2E {O0 : Ops ASig} {Γ : List (Ty ASig)}
    (sE : Expr O0 Γ (tier2GsTy ℓ Pt)) (pE : Expr O0 Γ .bool) (ρ : Env Γ)
    (d : Tier2Gs ℓ) (p : Party)
    (hs : sE.eval ρ = tier2GsEnc Pt d) (hp : pE.eval ρ = partyEnc p) :
    (pGet (gsStTier2E sE) pE).eval ρ = d.st p := by
  cases p <;> simp [pGet, gsStTier2E, Expr.eval, Expr.v0, hs, hp, tier2GsEnc, partyEnc]

theorem eval_gsBTier2E {O0 : Ops ASig} {Γ : List (Ty ASig)}
    (sE : Expr O0 Γ (tier2GsTy ℓ Pt)) (ρ : Env Γ)
    (d : Tier2Gs ℓ) (hs : sE.eval ρ = tier2GsEnc Pt d) :
    (gsBTier2E sE).eval ρ = d.b := by
  simp [gsBTier2E, Expr.eval, hs, tier2GsEnc]

theorem eval_gsWinTier2E {O0 : Ops ASig} {Γ : List (Ty ASig)}
    (sE : Expr O0 Γ (tier2GsTy ℓ Pt)) (ρ : Env Γ)
    (d : Tier2Gs ℓ) (hs : sE.eval ρ = tier2GsEnc Pt d) :
    (gsWinTier2E sE).eval ρ = d.win := by
  simp [gsWinTier2E, Expr.eval, hs, tier2GsEnc]

theorem eval_pGet_gsEpochTier2E {O0 : Ops ASig} {Γ : List (Ty ASig)}
    (sE : Expr O0 Γ (tier2GsTy ℓ Pt)) (pE : Expr O0 Γ .bool) (ρ : Env Γ)
    (d : Tier2Gs ℓ) (p : Party)
    (hs : sE.eval ρ = tier2GsEnc Pt d) (hp : pE.eval ρ = partyEnc p) :
    (pGet (gsEpochTier2E sE) pE).eval ρ = d.epoch p := by
  cases p <;> simp [pGet, gsEpochTier2E, Expr.eval, Expr.v0, hs, hp, tier2GsEnc, partyEnc]

theorem eval_pGet_gsIdxTier2E {O0 : Ops ASig} {Γ : List (Ty ASig)}
    (sE : Expr O0 Γ (tier2GsTy ℓ Pt)) (pE : Expr O0 Γ .bool) (ρ : Env Γ)
    (d : Tier2Gs ℓ) (p : Party)
    (hs : sE.eval ρ = tier2GsEnc Pt d) (hp : pE.eval ρ = partyEnc p) :
    (pGet (gsIdxTier2E sE) pE).eval ρ = d.idx p := by
  cases p <;> simp [pGet, gsIdxTier2E, Expr.eval, Expr.v0, hs, hp, tier2GsEnc, partyEnc]

end Tier2AccessAndGuards

section Tier2GuardHelpers

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

theorem tier2SendGuard_eval {Γ : List (Ty ASig)}
    (gsE : Expr AOps Γ (tier2GsTy ℓ Pt)) (pE : Expr AOps Γ .bool) (ρ : Env Γ)
    (d : Tier2Gs ℓ) (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) (Q : Party)
    (hrel : Tier2GsRel ℓ gs d)
    (hgs : gsE.eval ρ = tier2GsEnc Pt d) (hp : pE.eval ρ = partyEnc Q) :
    (orE (.not (sendOKTier2E gsE pE)) (gsWinTier2E gsE) : Expr AOps Γ .bool).eval ρ =
      (!((configRefuseEarlyBobCorr (Pt := Pt) decT encT :
          ConfigR (GhostState Bytes) (Plain ℓ) Bytes).sendOK gs Q) || gs.win) := by
  rw [orE_eval, eval_gsWinTier2E _ ρ d hgs, hrel.h_win]
  dsimp only [Expr.eval]; rw [eval_sendOKTier2E decT encT _ _ ρ gs d Q hrel hgs hp]

private theorem tier2CorrGuard_eval {Γ : List (Ty ASig)}
    (gsE : Expr AOps Γ (tier2GsTy ℓ Pt)) (pE : Expr AOps Γ .bool) (ρ : Env Γ)
    (d : Tier2Gs ℓ) (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) (Q : Party)
    (hrel : Tier2GsRel ℓ gs d)
    (hgs : gsE.eval ρ = tier2GsEnc Pt d) (hp : pE.eval ρ = partyEnc Q) :
    let cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes :=
      configRefuseEarlyBobCorr (Pt := Pt) decT encT
    (orE (gsWinTier2E gsE) (orE (.not (corrAllowedTier2E gsE pE))
      (orE (inWindowTier2E gsE pE) (.not (corrOKTier2E gsE pE)))) : Expr AOps Γ .bool).eval ρ =
      (gs.win || !(gs.corrAllowed Q) || (cfg.r1 && inWindow gs Q) || !(cfg.corrOK gs Q)) := by
  intro cfg; have hr1 : cfg.r1 = true := rfl
  rw [orE_eval, orE_eval, orE_eval, eval_gsWinTier2E _ ρ d hgs, hrel.h_win,
    eval_inWindowTier2E (O := AOps) gsE pE ρ gs d Q hrel hgs hp, hr1]
  have hca : (Expr.not (corrAllowedTier2E gsE pE)).eval ρ = !(gs.corrAllowed Q) := by
    dsimp only [Expr.eval]; rw [eval_corrAllowedTier2E _ _ ρ d Q hgs hp, hrel.corrAllowed_eq Q]
  have hcok : (Expr.not (corrOKTier2E gsE pE)).eval ρ = !(cfg.corrOK gs Q) := by
    dsimp only [Expr.eval]; rw [eval_corrOKTier2E decT encT _ _ ρ gs d Q hrel hgs hp]
  rw [hca, hcok]; simp only [Bool.true_and, Bool.or_assoc]

theorem tier2InjGuard_eval (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (gsE : Expr AOps Γ (tier2GsTy ℓ Pt)) (notPE : Expr AOps Γ .bool)
    (cE : Expr AOps Γ (B 32)) (rkaE : Expr AOps Γ .bool)
    (ρ : Env Γ) (d : Tier2Gs ℓ) (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (Q : Party) (c : Bytes) (hrel : Tier2GsRel ℓ gs d)
    (hgs : gsE.eval ρ = tier2GsEnc Pt d) (hnotP : notPE.eval ρ = partyEnc Q.other)
    (hc : cE.eval ρ = c)
    (hrka : rkaE.eval ρ = ratchetKeyAdmissible protoSignalCodec decT encT c) :
    (orE (gsWinTier2E gsE) (orE (isSomeE (inTransitTier2E gsE notPE cE))
      (orE (.not (safeInjTier2E 3 gsE)) (.not rkaE))) : Expr AOps Γ .bool).eval ρ =
      (gs.win || (gs.inTransit Q.other c).isSome || !(gs.safeInj 3) ||
        !(ratchetKeyAdmissible protoSignalCodec decT encT c)) := by
  rw [orE_eval, orE_eval, orE_eval, eval_gsWinTier2E _ ρ d hgs, hrel.h_win, isSomeE_eval,
    eval_inTransitTier2E _ _ _ ρ d Q.other hgs hnotP, hc, Option.isSome_map,
    hrel.inTransit_eq hℓ Q.other c]
  have hsi : (Expr.not (safeInjTier2E 3 gsE)).eval ρ = !(gs.safeInj 3) := by
    dsimp only [Expr.eval]; rw [eval_safeInjTier2E 3 _ ρ d hgs, hrel.safeInj_eq 3]
  have hrka' : (Expr.not rkaE).eval ρ = !(ratchetKeyAdmissible protoSignalCodec decT encT c) := by
    dsimp only [Expr.eval]; rw [hrka]
  rw [hsi, hrka']; simp only [Bool.or_assoc]

/-- Evaluates the post-send `recordCiphertextTier2E` and `recordHonestWireTier2E` pair. -/
theorem tier2RecordAndHw_eval {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (tier2GsTy ℓ Pt)) (pE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ GhostStT) (ctE : Expr AOps Γ (B 32))
    (msgE : Expr AOps Γ PlainT) (hwE : Expr AOps Γ (honestWiresTier2T ℓ Pt))
    (isCh : Bool) (ρ : Env Γ)
    (d₁ : Tier2Gs ℓ) (gs₁ : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (Q : Party) (st' : GhostState Bytes) (ct : Bytes) (mVal : Plain ℓ) (hw : List (Bytes × Party))
    (hrel₁ : Tier2GsRel ℓ gs₁ d₁)
    (hsE : sE.eval ρ = tier2GsEnc Pt d₁) (hpE : pE.eval ρ = partyEnc Q)
    (hstE : stE.eval ρ = st') (hctE : ctE.eval ρ = ct)
    (hmsgE : msgE.eval ρ = mVal) (hhwE : hwE.eval ρ = honestWiresTier2Enc ℓ hw) :
    let p0 : Pos := ⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩
    (recordCiphertextTier2E 3 sE pE stE
      (tier2RecMk (.pair pE (.pair (pGet (gsEpochTier2E sE) pE)
        (.add (pGet (gsIdxTier2E sE) pE) (.nat 1)))) msgE ctE) (.bool isCh)).eval ρ =
      tier2GsEnc Pt (d₁.record 3 Q st' ⟨p0, mVal, ct⟩ isCh) ∧
    (recordHonestWireTier2E hwE ctE pE).eval ρ = honestWiresTier2Enc ℓ ((ct, Q) :: hw) := by
  intro p0
  have hposE : (Expr.pair pE (.pair (pGet (gsEpochTier2E sE) pE)
      (.add (pGet (gsIdxTier2E sE) pE) (.nat 1))) : Expr AOps Γ posTy).eval ρ = posEnc p0 := by
    change (pE.eval ρ, ((pGet (gsEpochTier2E sE) pE).eval ρ,
      (pGet (gsIdxTier2E sE) pE).eval ρ + 1)) = posEnc p0
    rw [hpE, eval_pGet_gsEpochTier2E _ _ ρ d₁ Q hsE hpE, hrel₁.h_epoch,
      eval_pGet_gsIdxTier2E _ _ ρ d₁ Q hsE hpE, hrel₁.h_idx]; rfl
  have hrecE : (tier2RecMk
      (.pair pE (.pair (pGet (gsEpochTier2E sE) pE) (.add (pGet (gsIdxTier2E sE) pE) (.nat 1))))
      msgE ctE : Expr AOps Γ (tier2RecTy ℓ Pt)).eval ρ = tier2RecEnc ⟨p0, mVal, ct⟩ := by
    rw [eval_tier2RecMk _ _ _ ρ p0 hposE, hmsgE, hctE]
  refine ⟨?_, recordHonestWireTier2E_eval hwE ctE pE ρ hw ct Q hhwE hctE
    (hpE.trans (partyToBool_eq_partyEnc Q).symm)⟩
  rw [eval_recordCiphertextTier2E 3 sE pE stE _ (.bool isCh) ρ d₁ Q ⟨p0, mVal, ct⟩
    hsE hpE hrecE, hstE]; rfl

theorem samIfNec512Tier2C_eval {Γ : List (Ty ASig)} (optR : Expr AOps Γ (.opt BV512)) (ρ : Env Γ) :
    (samIfNec512Tier2C C K Dh encPt encT decT lam optR).eval ρ =
      (liftM (samIfNec (optR.eval ρ)) :
        OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 512 × Bool)) := by
  rw [samIfNec512Tier2C, comp_eval_caseOpt]
  cases optR.eval ρ with
  | none =>
    rw [comp_eval_bind, atomicDraw512_eval, extractPtPrfIface_liftP]
    simp only [samIfNec, comp_eval_ret, Expr.eval, Expr.v0, Env.get,
      ← liftComp_eq_liftM, liftComp_bind, liftComp_pure]
  | some r =>
    simp only [samIfNec, comp_eval_ret, Expr.eval, Expr.v0, Env.get,
      ← liftComp_eq_liftM, liftComp_pure]

end Tier2GuardHelpers

section Tier2RecvAndBound

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "ASig" => atomicSig ℓ Pt

theorem tier2RecvSpk_eval
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (lam : Pt) {Γ : List (Ty ASig)}
    (sE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV256)
    (gE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ GhostStT)
    (cE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    (rcE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV256)
    (ρ : Env Γ) (s : BitVec 256) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (hsE : sE.eval ρ = s) (hgE : gE.eval ρ = g) (hcE : cE.eval ρ = c) (hrcE : rcE.eval ρ = rc)
    (hinv : PartyReachInv C K g) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) sE gE cE rcE).eval ρ =
      receiveSpk P ℓ Dh encT decT s g c rc ∧
    ∀ r ∈ support (receiveSpk P ℓ Dh encT decT s g c rc),
      ∀ st' t' i' m', r = some (st', t', i', m') → PartyReachInv C K st' := by
  have ⟨hev, hinvR⟩ := receiveSpkAtomicC_eval_and_inv (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    sE gE cE rcE ρ idA idB (by rw [hgE]; exact hinv)
  have hmap : (Option.map fun x : GhostState Bytes × ℕ × ℕ × Plain ℓ =>
      (x.1, (x.2.1, (x.2.2.1, x.2.2.2)))) = id := by funext o; cases o <;> rfl
  rw [hsE, hgE, hcE, hrcE] at hev hinvR
  rw [hmap, id_map] at hev
  exact ⟨hev, hinvR⟩

/-- Shared `GRedBounded` discharge for Tier-2 reductions guarded by a predicate `P` falling
back to `dummyBoolSessionRed`. -/
theorem tier2_gRedBounded_ite {ι : Type} {ospec : OracleSpec.{0, 0} ι}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface ASig ospec) {inpT : Ty ASig}
    (hSamp : ReductionDsl.SampSizeHonest I.smp)
    (hIo : ReductionDsl.IoHonest (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I
      (e2eSessionCodec ℓ Pt))
    (hU : I.uCost = 1) (P : Prop) [Decidable P]
    (realR : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) inpT .unit .bool .bool)
    (qCost : I.Tag → ℕ) (sCost : I.smp.Samp → ℕ)
    (q qep qep' Qbound : ℕ) (hqep : qep ≤ q + 10)
    (cInit cFin cStepBase cStepL sTot : ℕ)
    (hcInit : cInit ≤ 75000) (hcFin : cFin ≤ 30) (hcStepBase : cStepBase ≤ 5160000)
    (hcStepL : cStepL ≤ 61) (hsTot : sTot ≤ 7470000)
    (hCostReal : P → realR.totalCost q ≤
      cInit + q * (16 + (cStepBase + cStepL * ℓ + 2 * bits qep')) + cFin)
    (hSizeReal : P → realR.size ≤ sTot + 2 ^ 12 * bits qep)
    (hQueriesReal : P → realR.totalQueries qCost sCost q ≤ Qbound) :
    GRedBounded (if P then realR else dummyBoolSessionRed I inpT)
      qCost sCost q Qbound (spkTier2Budget q qep' ℓ) := by
  refine gRedBounded_of_bounds _ qCost sCost q Qbound (spkTier2Budget q qep' ℓ) ?_ ?_ ?_
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam) hSamp
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam) hIo
  · split_ifs with hP
    · have hmulL : cStepL * ℓ ≤ 61 * ℓ := Nat.mul_le_mul_right ℓ hcStepL
      have hbud := spk_totalCost_le_spkTier2Budget q qep' ℓ cInit cFin
        (cStepBase + cStepL * ℓ + 2 * bits qep')
        (by unfold maxForwardJumps; omega) (by unfold maxForwardJumps; omega)
      have hc := hCostReal hP; omega
    · have hbud := spk_totalCost_le_spkTier2Budget q qep' ℓ 10 10 10
        (by unfold maxForwardJumps; omega) (by unfold maxForwardJumps; omega)
      dsimp only [dummyBoolSessionRed, CostedReduction.totalCost, Comp.cost, Expr.cost]
      rw [hU]
      have hmul : q * max 1 (1 + (1 + 1 + 1) + 1 + 1 + 1 + 1 + 16) ≤ q * 24 :=
        Nat.mul_le_mul_left q (by omega)
      omega
  · split_ifs with hP
    · have hbm := bits_mono (qep_le_spkTier2Budget ℓ q qep qep' hqep)
      have hrb : (7470000 : ℕ) ≤ reductionSizeBudget := by decide
      have hs := hSizeReal hP; omega
    · exact (dummyBoolSessionRed_size_le _ _).trans (Nat.le_add_right _ _)
  · split_ifs with hP
    · exact hQueriesReal hP
    · simp only [dummyBoolSessionRed_totalQueries]; omega

end Tier2RecvAndBound

/-! ## Shared relational arm combinators -/

section Tier2ArmCombinators

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PrfSpec" => unifSpec + prfSpec Pt (BitVec 256)
local notation "Pspqr" => paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
local notation "GS" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "cfgRef" =>
  (configRefuseEarlyBobCorr (Pt := Pt) decT encT : ConfigR (GhostState Bytes) (Plain ℓ) Bytes)
local notation "smSpec" => CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes

private theorem tier2SmRRecv_rdec_none {Γ' : List (Ty ASig)}
    (rdecF : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Option (RecvResult (Plain ℓ)))
    (ρ' : Env Γ') (h : rdecF (none, (none, none)) = none) :
    rdecF ((tier2SmRRecvE (O := AOps) .none).eval ρ') = none := by
  rw [eval_tier2SmRRecvE]; exact h

private theorem tier2SmRRecv_rdec_rej {Γ' : List (Ty ASig)}
    (rdecF : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Option (RecvResult (Plain ℓ)))
    (ρ' : Env Γ') (h : rdecF (none, (some (recvResultEnc .rejected), none)) = some .rejected) :
    rdecF ((tier2SmRRecvE (O := AOps) (.some tier2RecvRejE)).eval ρ') = some .rejected := by
  rw [eval_tier2SmRRecvE]
  change rdecF (none, (some ((tier2RecvRejE (O := AOps)).eval ρ'), none)) = _
  rw [eval_tier2RecvRejE]; exact h

/-- Shared relational proof for the Tier-2 `corrR` arm. -/
theorem tier2CrArm_pure_rel {Γ : List (Ty ASig)}
    (gsE : Expr AOps Γ (tier2GsTy ℓ Pt)) (pE : Expr AOps Γ .bool) (ρ : Env Γ)
    (Q : Party) (d : Tier2Gs ℓ)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hgsE : gsE.eval ρ = tier2GsEnc Pt d) (hpE : pE.eval ρ = partyEnc Q)
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q')) :
    let cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes :=
      configRefuseEarlyBobCorr (Pt := Pt) decT encT
    let condE : Expr AOps Γ .bool :=
      orE (gsWinTier2E gsE)
        (orE (.not (corrAllowedTier2E gsE pE))
          (orE (inWindowTier2E gsE pE) (.not (corrOKTier2E gsE pE))))
    let outE : Expr AOps Γ (.prod (smRT GhostStT) (tier2GsTy ℓ Pt)) :=
      .ite condE
        (.pair (tier2SmRCorrE .none) gsE)
        (.pair (tier2SmRCorrE (.some (pGet (gsStTier2E gsE) pE)))
          (afterCorrAllowedTier2E gsE pE))
    OracleCompRel
      (fun r₁ r₂ =>
        (e2eSessionCodec ℓ Pt).rdec (.inr Q) r₁.1 = r₂.1 ∧
        (∃ d' : Tier2Gs ℓ, r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2 d') ∧
        (∀ Q' : Party, PartyReachInv C K (r₂.2.st Q')))
      (pure (outE.eval ρ) : OracleComp PrfSpec _)
      (liftM ((corrR cfg Q).run gs)) := by
  intro cfg condE outE
  let sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain := .inr Q
  have hcond := tier2CorrGuard_eval C K Dh encPt encT decT lam gsE pE ρ d gs Q hrel hgsE hpE
  change OracleCompRel _ (pure (if condE.eval ρ then _ else _)) _
  rw [hcond]; unfold corrR; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hc :
      (gs.win || !(gs.corrAllowed Q) || (cfg.r1 && inWindow gs Q) || !(cfg.corrOK gs Q)) = true
  · simp only [cfg, hc, ↓reduceIte, StateT.run_pure, liftM_prob_pure]
    refine .pureP ⟨?_, ⟨d, hgsE, hrel⟩, hinv⟩
    change (e2eSessionCodec ℓ Pt).rdec sq ((tier2SmRCorrE (O := AOps) .none).eval ρ) = none
    rw [eval_tier2SmRCorrE]; exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq none
  · simp only [Bool.not_eq_true] at hc
    have hallow : gs.corrAllowed Q = true := by revert hc; cases gs.corrAllowed Q <;> simp
    simp only [cfg, hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
      StateT.run_pure, pure_bind, liftM_prob_pure]
    have hst : (pGet (gsStTier2E gsE) pE).eval ρ = gs.st Q := by
      rw [eval_pGet_gsStTier2E _ _ ρ d Q hgsE hpE, hrel.h_st]
    have haca := eval_afterCorrAllowedTier2E (Pt := Pt) (O := AOps) gsE pE ρ d Q hgsE
    refine .pureP ⟨?_, ⟨d.afterCorrAllowed Q, haca, hrel.afterCorrAllowed_preserves Q hallow⟩, hinv⟩
    change (e2eSessionCodec ℓ Pt).rdec sq
      ((tier2SmRCorrE (.some (pGet (gsStTier2E gsE) pE))).eval ρ) = some (gs.st Q)
    rw [eval_tier2SmRCorrE]
    change (e2eSessionCodec ℓ Pt).rdec sq
      (none, (none, some ((pGet (gsStTier2E gsE) pE).eval ρ))) = _
    rw [hst]; exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some (gs.st Q))

theorem tier2CrArmHalted_rel (Q : Party) (d : Tier2Gs ℓ)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q')) :
    OracleCompRel
      (fun r₁ r₂ =>
        (e2eSessionCodec ℓ Pt).rdec (.inr Q) r₁.1 = r₂.1 ∧
        (∃ d' : Tier2Gs ℓ, r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2 d') ∧
        (∀ Q' : Party, PartyReachInv C K (r₂.2.st Q')))
      ((spkCrArmHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).eval
        (.cons (tier2GsEnc Pt d, partyEnc Q) .nil))
      (liftM ((corrR (configRefuseEarlyBobCorr (Pt := Pt) decT encT) Q).run gs)) := by
  have hcr := tier2CrArm_pure_rel C K Dh encPt encT decT lam (.fst .v0) (.snd .v0)
    (.cons (tier2GsEnc Pt d, partyEnc Q) .nil) Q d gs rfl rfl hrel hinv
  dsimp only at hcr; convert hcr using 2
  unfold spkCrArmHaltedTier2C; rw [comp_eval_ite]
  simp only [comp_eval_ret, Expr.eval]; split_ifs <;> rfl

/-- Shared relational proof for the post-`epMgmt` send+record block in non-halted Tier-2 arms. -/
theorem tier2SendRecord_rel {I : Iface ASig PrfSpec} {tArg : Ty ASig} {Γ : List (Ty ASig)}
    (sendC : Comp AOps I
      (tier2GsTy ℓ Pt :: .prod BV512 .bool :: .prod (tier2GsTy ℓ Pt) (.prod .bool tArg) :: Γ)
      (.prod GhostStT (B 32)))
    (msg3E : Expr AOps
      (.prod GhostStT (B 32) :: tier2GsTy ℓ Pt :: .prod BV512 .bool ::
        .prod (tier2GsTy ℓ Pt) (.prod .bool tArg) :: Γ) PlainT)
    (ρ₂ : Env (S := ASig)
      (tier2GsTy ℓ Pt :: .prod BV512 .bool :: .prod (tier2GsTy ℓ Pt) (.prod .bool tArg) :: Γ))
    (P_out : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Option Bytes → Prop)
    (hOut : ∀ ct, P_out (some ct, (none, none)) (some ct))
    (Q : Party) (mSend : Plain ℓ) (coins : BitVec 512) (isChall : Bool)
    (d₁ : Tier2Gs ℓ) (gs₁ : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hρ₂_v0 : (Expr.v0 (O := AOps) : Expr AOps _ (tier2GsTy ℓ Pt)).eval ρ₂ = tier2GsEnc Pt d₁)
    (hρ₂_p : (Expr.fst (.snd (.v2 (O := AOps))) : Expr AOps _ .bool).eval ρ₂ = partyEnc Q)
    (hsend : sendC.eval ρ₂ = pure ((sessionSchemeU Pspqr ℓ).send (gs₁.st Q) mSend coins))
    (hm3 : ∀ out : GhostState Bytes × Bytes,
      msg3E.eval (.cons (t := .prod GhostStT (B 32)) out ρ₂) = mSend)
    (hrel₁ : Tier2GsRel ℓ gs₁ d₁) (hinv₁ : ∀ Q', PartyReachInv C K (gs₁.st Q')) :
    let out := (sessionSchemeU Pspqr ℓ).send (gs₁.st Q) mSend coins
    let p0 : Pos := ⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩
    OracleCompRel
      (fun r₁ r₂ =>
        P_out r₁.1 r₂.1 ∧
        (∃ d' : Tier2Gs ℓ, r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2 d') ∧
        (∀ Q' : Party, PartyReachInv C K (r₂.2.st Q')))
      ((Comp.bind sendC
        (.ret (.pair (tier2SmRWireE (.some (.snd .v0)))
          (recordCiphertextTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) 3 .v1 (.fst (.snd .v3)) (.fst .v0)
            (tier2RecMk (.pair (.fst (.snd .v3))
                (.pair (pGet (gsEpochTier2E .v1) (.fst (.snd .v3)))
                  (.add (pGet (gsIdxTier2E .v1) (.fst (.snd .v3))) (.nat 1))))
              msg3E (.snd .v0)) (.bool isChall))))).eval ρ₂)
      (pure (some out.2, gs₁.record 3 Q out.1 ⟨p0, mSend, out.2⟩ isChall)) := by
  intro out p0
  rw [comp_eval_bind, hsend, pure_bind, comp_eval_ret]
  let ρ₃ : Env (S := ASig)
      (.prod GhostStT (B 32) :: tier2GsTy ℓ Pt :: .prod BV512 .bool ::
        .prod (tier2GsTy ℓ Pt) (.prod .bool tArg) :: Γ) := .cons out ρ₂
  have hrecGs := (tier2RecordAndHw_eval C K Dh encPt encT decT lam
    .v1 (.fst (.snd .v3)) (.fst .v0) (.snd .v0) msg3E
    (KemFailTrackTier2.initHonestWiresTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam))
    isChall ρ₃ d₁ gs₁ Q out.1 out.2 mSend [] hrel₁ hρ₂_v0 hρ₂_p rfl rfl (hm3 out) rfl).1
  refine .pureP ⟨?_,
    ⟨d₁.record 3 Q out.1 ⟨p0, mSend, out.2⟩ isChall, hrecGs,
      tier2GsRel_record_preserves hrel₁ 3 Q out.1 ⟨p0, mSend, out.2⟩ isChall rfl
        (sessionSchemeU_send_wire_length_le C K idA idB (gs₁.st Q) mSend coins)⟩,
    partyReachInv_record C K hinv₁ 3 Q
      (partyReachInv_send C K (P := Pspqr) rfl (hinv₁ Q) mSend.toList coins)
      ⟨p0, mSend, out.2⟩ isChall⟩
  change P_out ((tier2SmRWireE (.some (.snd .v0))).eval ρ₃) (some out.2)
  rw [eval_tier2SmRWireE]; exact hOut out.2

theorem transmitR_run_liftM {Key St Msg RCoins C : Type}
    (sm : CryptoGames.SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (Q : Party) (msg : Msg) (optR : Option (BitVec 512))
    (gs : GameState St Msg C) :
    (liftM ((transmitR sm Δ qep cfg (Q, msg, optR)).run gs) :
      OracleComp PrfSpec (Option C × GameState St Msg C)) =
    if !(cfg.sendOK gs Q) then pure (none, gs)
    else if gs.win then pure (none, gs)
    else (liftM (samIfNec optR) : OracleComp PrfSpec (BitVec 512 × Bool)) >>= fun p =>
      Option.casesOn (gs.epMgmt Δ qep Q p.2) (pure (none, gs)) fun gs₁ =>
        let out := sm.send (gs₁.st Q) msg p.1
        pure (some out.2, gs₁.record Δ Q out.1 ⟨⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩, msg, out.2⟩ false) := by
  unfold transmitR transmitImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cfg.sendOK gs Q with
  | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, liftM_prob_pure]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win with
    | true => simp only [↓reduceIte, StateT.run_pure, liftM_prob_pure]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        liftM_prob_bind, bind_assoc, pure_bind]
      refine bind_congr fun ⟨coins, bad⟩ => ?_
      cases gs.epMgmt Δ qep Q bad with
      | none => simp only [StateT.run_pure, liftM_prob_pure]
      | some _ =>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, liftM_prob_pure]; rfl

theorem challR_run_liftM {Key St Msg RCoins C : Type}
    (sm : CryptoGames.SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (Q : Party) (m₀ m₁ : Msg) (optR : Option (BitVec 512))
    (gs : GameState St Msg C) :
    (liftM ((challR sm Δ qep cfg (Q, m₀, m₁, optR)).run gs) :
      OracleComp PrfSpec (Option C × GameState St Msg C)) =
    if !(cfg.sendOK gs Q) then pure (none, gs)
    else if gs.win then pure (none, gs)
    else (liftM (samIfNec optR) : OracleComp PrfSpec (BitVec 512 × Bool)) >>= fun p =>
      Option.casesOn (gs.epMgmt Δ qep Q p.2) (pure (none, gs)) fun gs₁ =>
        if !(gs₁.safeCh Δ Q) || !(cfg.base.challAllowedIn (gs₁.epoch Q)) then pure (none, gs)
        else
          let m := (cfg.base.challMsg (gs₁.epoch Q)).getD (if gs.b then m₁ else m₀)
          let out := sm.send (gs₁.st Q) m p.1
          pure (some out.2, gs₁.record Δ Q out.1 ⟨⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩, m, out.2⟩ true) := by
  unfold challR challImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cfg.sendOK gs Q with
  | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, liftM_prob_pure]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win with
    | true => simp only [↓reduceIte, StateT.run_pure, liftM_prob_pure]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        liftM_prob_bind, bind_assoc, pure_bind]
      refine bind_congr fun ⟨coins, bad⟩ => ?_
      cases gs.epMgmt Δ qep Q bad with
      | none => simp only [StateT.run_pure, liftM_prob_pure]
      | some gs₁ =>
        cases hsc : (!gs₁.safeCh Δ Q || !cfg.base.challAllowedIn (gs₁.epoch Q)) with
        | true => simp only [hsc, ↓reduceIte, StateT.run_pure, liftM_prob_pure]
        | false =>
          simp only [hsc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
            pure_bind, liftM_prob_pure]; rfl

theorem transmitRTrackHalted_run_liftM {Key St Msg RCoins C : Type}
    (F : ShaCompress) (K : MlKem)
    (sm : CryptoGames.SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (Q : Party) (msg : Msg) (optR : Option (BitVec 512))
    (gs : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party)) :
    (liftM (((transmitRTrackHalted F K sm Δ qep cfg (Q, msg, optR)).run gs).run (tr, hw)) :
      OracleComp PrfSpec ((Option C × GameState St Msg C) × KemFailSessionTrack F C)) =
    if !(cfg.sendOK gs Q) then pure ((none, gs), (tr, hw))
    else if gs.win then pure ((none, gs), (tr, hw))
    else (liftM (samIfNec optR) : OracleComp PrfSpec (BitVec 512 × Bool)) >>= fun p =>
      Option.casesOn (gs.epMgmt Δ qep Q p.2) (pure ((none, gs), (tr, hw))) fun gs₁ =>
        let tr' := stepKemFailSend F K tr Q p.1
        if tr'.cand.isSome then pure ((none, gs), ({ tr with cand := tr'.cand }, hw))
        else
          let out := sm.send (gs₁.st Q) msg p.1
          pure ((some out.2, gs₁.record Δ Q out.1 ⟨⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩, msg, out.2⟩ false),
            (tr', (out.2, Q) :: hw)) := by
  unfold transmitRTrackHalted
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs with hok hwin
  · simp only [StateT.run_pure, liftM_prob_pure]
  · simp only [StateT.run_pure, liftM_prob_pure]
  · simp only [stateT_lift_prob_run2_bind, liftM_prob_bind]
    refine bind_congr fun ⟨coins, bad⟩ => ?_
    cases gs.epMgmt Δ qep Q bad with
    | none => simp only [StateT.run_pure, liftM_prob_pure]
    | some gs₁ =>
      simp only [StateT.run_bind, stateT_lift_get_run2, pure_bind]
      split_ifs <;>
        simp only [StateT.run_bind, StateT.run_set, stateT_lift_set_run2, StateT.run_pure,
          pure_bind, liftM_prob_pure]

theorem challRTrackHalted_run_liftM {Key St Msg RCoins C : Type}
    (F : ShaCompress) (K : MlKem)
    (sm : CryptoGames.SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (Q : Party) (m₀ m₁ : Msg) (optR : Option (BitVec 512))
    (gs : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party)) :
    (liftM (((challRTrackHalted F K sm Δ qep cfg (Q, m₀, m₁, optR)).run gs).run (tr, hw)) :
      OracleComp PrfSpec ((Option C × GameState St Msg C) × KemFailSessionTrack F C)) =
    if !(cfg.sendOK gs Q) then pure ((none, gs), (tr, hw))
    else if gs.win then pure ((none, gs), (tr, hw))
    else (liftM (samIfNec optR) : OracleComp PrfSpec (BitVec 512 × Bool)) >>= fun p =>
      Option.casesOn (gs.epMgmt Δ qep Q p.2) (pure ((none, gs), (tr, hw))) fun gs₁ =>
        if !(gs₁.safeCh Δ Q) || !(cfg.base.challAllowedIn (gs₁.epoch Q)) then pure ((none, gs), (tr, hw))
        else
          let tr' := stepKemFailSend F K tr Q p.1
          if tr'.cand.isSome then pure ((none, gs), ({ tr with cand := tr'.cand }, hw))
          else
            let m := (cfg.base.challMsg (gs₁.epoch Q)).getD (if gs.b then m₁ else m₀)
            let out := sm.send (gs₁.st Q) m p.1
            pure ((some out.2, gs₁.record Δ Q out.1 ⟨⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩, m, out.2⟩ true),
              (tr', (out.2, Q) :: hw)) := by
  unfold challRTrackHalted
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases cfg.sendOK gs Q with
  | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, liftM_prob_pure]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases gs.win with
    | true => simp only [↓reduceIte, StateT.run_pure, liftM_prob_pure]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, stateT_lift_prob_run2_bind, liftM_prob_bind]
      refine bind_congr fun ⟨coins, bad⟩ => ?_
      cases gs.epMgmt Δ qep Q bad with
      | none => simp only [StateT.run_pure, liftM_prob_pure]
      | some gs₁ =>
        cases hsc : (!gs₁.safeCh Δ Q || !cfg.base.challAllowedIn (gs₁.epoch Q)) with
        | true => simp only [hsc, ↓reduceIte, StateT.run_pure, liftM_prob_pure]
        | false =>
          simp only [hsc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_get_run2, pure_bind]
          cases (stepKemFailSend F K tr Q coins).cand.isSome with
          | true =>
            simp only [↓reduceIte, StateT.run_bind, stateT_lift_set_run2, StateT.run_pure,
              pure_bind, liftM_prob_pure]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
              stateT_lift_set_run2, StateT.run_pure, pure_bind, liftM_prob_pure]

private theorem tier2SendOuterCore_rel {I : Iface ASig PrfSpec} {stT : Ty ASig} {Γ : List (Ty ASig)}
    {Rhs : Type} (R : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote × stT.denote → Rhs → Prop)
    (qep : ℕ) (guardE : Expr AOps Γ .bool) (noopStE : Expr AOps Γ stT)
    (samC : Comp AOps I Γ (.prod BV512 .bool))
    (epE : Expr AOps (.prod BV512 .bool :: Γ) (.opt (tier2GsTy ℓ Pt)))
    (epNoopStE : Expr AOps (.prod BV512 .bool :: Γ) stT)
    (postC : Comp AOps I (tier2GsTy ℓ Pt :: .prod BV512 .bool :: Γ) (.prod (smRT GhostStT) stT))
    (rhsNoop : Rhs) (rhsPost : (BitVec 512 × Bool) → GS → OracleComp PrfSpec Rhs)
    (ρ₀ : Env Γ) (Q : Party) (optR : Option (BitVec 512)) (d : Tier2Gs ℓ) (gs : GS)
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q'))
    (hguard : guardE.eval ρ₀ = (!((cfgRef).sendOK gs Q) || gs.win))
    (hnoop : R ((tier2SmRWireE (O := AOps) .none).eval ρ₀, noopStE.eval ρ₀) rhsNoop)
    (hsam : samC.eval ρ₀ = liftM (samIfNec optR))
    (hep : ∀ (coins : BitVec 512) (bad : Bool),
      epE.eval (.cons (t := .prod BV512 .bool) (coins, bad) ρ₀) =
        (d.epMgmt 3 qep Q bad).map (tier2GsEnc Pt))
    (hepNoop : ∀ (coins : BitVec 512) (bad : Bool),
      let ρ₁ : Env (.prod BV512 .bool :: Γ) := .cons (t := .prod BV512 .bool) (coins, bad) ρ₀
      R ((tier2SmRWireE (O := AOps) .none).eval ρ₁, epNoopStE.eval ρ₁) rhsNoop)
    (hpost : ∀ (coins : BitVec 512) (bad : Bool) (gs₁ : GS) (d₁ : Tier2Gs ℓ),
      Tier2GsRel ℓ gs₁ d₁ → (∀ Q', PartyReachInv C K (gs₁.st Q')) →
      OracleCompRel R
        (postC.eval (.cons (tier2GsEnc Pt d₁) (.cons (t := .prod BV512 .bool) (coins, bad) ρ₀)))
        (rhsPost (coins, bad) gs₁)) :
    OracleCompRel R
      ((Comp.ite guardE (.ret (.pair (tier2SmRWireE .none) noopStE))
        (.bind samC (.caseOpt epE (.ret (.pair (tier2SmRWireE .none) epNoopStE)) postC))).eval ρ₀)
      (if !((cfgRef).sendOK gs Q) then pure rhsNoop
       else if gs.win then pure rhsNoop
       else (liftM (samIfNec optR) : OracleComp PrfSpec (BitVec 512 × Bool)) >>= fun p =>
         Option.casesOn (gs.epMgmt 3 qep Q p.2) (pure rhsNoop) fun gs₁ => rhsPost p gs₁) := by
  rw [comp_eval_ite, hguard]
  cases hok : (cfgRef).sendOK gs Q with
  | false => simp only [Bool.not_false, Bool.true_or, ↓reduceIte, comp_eval_ret]; exact .pureP hnoop
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    by_cases hwin : gs.win = true
    · simp only [hwin, ↓reduceIte, comp_eval_ret]; exact .pureP hnoop
    · simp only [Bool.not_eq_true] at hwin; simp only [hwin, Bool.false_eq_true, ↓reduceIte]
      rw [comp_eval_bind, hsam]
      refine OracleCompRel.bind_same _ _ _ fun ⟨coins, bad⟩ _ => ?_
      rw [comp_eval_caseOpt, hep coins bad]
      have ⟨hep_none, hep_rel⟩ := hrel.epMgmt_preserves 3 qep Q bad
      cases hep_gs : gs.epMgmt 3 qep Q bad <;> cases hep_d : d.epMgmt 3 qep Q bad
      · simp only [Option.map_none, comp_eval_ret]; exact .pureP (hepNoop coins bad)
      · simp [hep_gs, hep_d] at hep_none
      · simp [hep_gs, hep_d] at hep_none
      · rename_i gs₁ d₁; simp only [Option.map_some]
        exact hpost coins bad gs₁ d₁ (hep_rel gs₁ d₁ hep_gs hep_d)
          (fun Q' => by rw [epMgmt_st_eq hep_gs]; exact hinv Q')

private theorem tier2SafeChGateCore_rel {I : Iface ASig PrfSpec} {stT : Ty ASig} {Γ : List (Ty ASig)}
    {Rhs : Type} (R : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote × stT.denote → Rhs → Prop)
    (safeChNegE : Expr AOps Γ .bool) (chNoopStE : Expr AOps Γ stT)
    (bodyC : Comp AOps I Γ (.prod (smRT GhostStT) stT))
    (rhsNoop : Rhs) (rhsBody : OracleComp PrfSpec Rhs) (ρ₂ : Env Γ) (Q : Party) (gs₁ : GS)
    (hsafe : safeChNegE.eval ρ₂ = !(gs₁.safeCh 3 Q))
    (hchNoop : R ((tier2SmRWireE (O := AOps) .none).eval ρ₂, chNoopStE.eval ρ₂) rhsNoop)
    (hbody : OracleCompRel R (bodyC.eval ρ₂) rhsBody) :
    OracleCompRel R
      ((Comp.ite safeChNegE (.ret (.pair (tier2SmRWireE .none) chNoopStE)) bodyC).eval ρ₂)
      (if !(gs₁.safeCh 3 Q) || !((cfgRef).base.challAllowedIn (gs₁.epoch Q)) then pure rhsNoop
       else rhsBody) := by
  have hcallow : (cfgRef).base.challAllowedIn (gs₁.epoch Q) = true := rfl
  rw [comp_eval_ite, hsafe, hcallow]; simp only [Bool.not_true, Bool.or_false]
  cases gs₁.safeCh 3 Q with
  | false => simp only [Bool.not_false, ↓reduceIte, comp_eval_ret]; exact .pureP hchNoop
  | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hbody

/-- Shared outer guard + `samIfNec` + `epMgmt` driver for non-halted Tier-2 `transmitR`/`challR`. -/
theorem tier2SendOuter_rel {I : Iface ASig PrfSpec} {tArg : Ty ASig} {Γ : List (Ty ASig)}
    (qep : ℕ) (rdecF : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Option Bytes)
    (hrdec : ∀ w, rdecF (w, (none, none)) = w)
    (samC : Comp AOps I (.prod (tier2GsTy ℓ Pt) (.prod .bool tArg) :: Γ) (.prod BV512 .bool))
    (postC : Comp AOps I
      (tier2GsTy ℓ Pt :: .prod BV512 .bool :: .prod (tier2GsTy ℓ Pt) (.prod .bool tArg) :: Γ)
      (.prod (smRT GhostStT) (tier2GsTy ℓ Pt)))
    (rhsPost : (BitVec 512 × Bool) → GS → OracleComp PrfSpec (Option Bytes × GS))
    (ρ : Env Γ) (Q : Party) (argV : tArg.denote) (optR : Option (BitVec 512))
    (d : Tier2Gs ℓ) (gs : GS)
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q'))
    (hsam : samC.eval (.cons (tier2GsEnc Pt d, (partyEnc Q, argV)) ρ) = liftM (samIfNec optR))
    (hpost : ∀ (coins : BitVec 512) (bad : Bool) (gs₁ : GS) (d₁ : Tier2Gs ℓ),
      Tier2GsRel ℓ gs₁ d₁ → (∀ Q', PartyReachInv C K (gs₁.st Q')) →
      OracleCompRel
        (fun r₁ r₂ => rdecF r₁.1 = r₂.1 ∧
          (∃ d' : Tier2Gs ℓ, r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2 d') ∧
          (∀ Q' : Party, PartyReachInv C K (r₂.2.st Q')))
        (postC.eval (.cons (tier2GsEnc Pt d₁) (.cons (coins, bad)
          (.cons (tier2GsEnc Pt d, (partyEnc Q, argV)) ρ))))
        (rhsPost (coins, bad) gs₁)) :
    let t0 : Ty ASig := .prod (tier2GsTy ℓ Pt) (.prod .bool tArg)
    let ρ₀ : Env (S := ASig) (t0 :: Γ) := .cons (tier2GsEnc Pt d, (partyEnc Q, argV)) ρ
    OracleCompRel
      (fun r₁ r₂ => rdecF r₁.1 = r₂.1 ∧
        (∃ d' : Tier2Gs ℓ, r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2 d') ∧
        (∀ Q' : Party, PartyReachInv C K (r₂.2.st Q')))
      ((Comp.ite (orE (.not (sendOKTier2E (.fst .v0) (.fst (.snd .v0)))) (gsWinTier2E (.fst .v0)))
        (.ret (.pair (tier2SmRWireE .none) (.fst .v0)))
        (.bind samC (.caseOpt (epMgmtTier2E 3 qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0))
          (.ret (.pair (tier2SmRWireE .none) (.fst .v1))) postC))).eval ρ₀)
      (if !((cfgRef).sendOK gs Q) then pure (none, gs)
       else if gs.win then pure (none, gs)
       else (liftM (samIfNec optR) : OracleComp PrfSpec (BitVec 512 × Bool)) >>= fun p =>
         Option.casesOn (gs.epMgmt 3 qep Q p.2) (pure (none, gs)) fun gs₁ => rhsPost p gs₁) := by
  intro t0 ρ₀
  refine tier2SendOuterCore_rel C K Dh encPt encT decT lam _ qep _ _ samC _ _ postC (none, gs)
    rhsPost ρ₀ Q optR d gs hrel hinv
    (tier2SendGuard_eval C K Dh encPt encT decT lam (.fst .v0) (.fst (.snd .v0)) ρ₀ d gs Q hrel rfl rfl)
    ⟨by rw [eval_tier2SmRWireE]; exact hrdec none, ⟨d, rfl, hrel⟩, hinv⟩ hsam
    (fun coins bad => eval_epMgmtTier2E 3 qep _ _ _ (.cons (t := .prod BV512 .bool) (coins, bad) ρ₀) d Q rfl rfl)
    (fun _ _ => ⟨by rw [eval_tier2SmRWireE]; exact hrdec none, ⟨d, rfl, hrel⟩, hinv⟩) hpost

/-- `safeCh` gate helper for non-halted `challR` arms built on `tier2SendOuter_rel`. -/
theorem tier2SafeChGate_rel {I : Iface ASig PrfSpec} {tArg : Ty ASig} {Γ : List (Ty ASig)}
    (rdecF : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Option Bytes)
    (hrdec : ∀ w, rdecF (w, (none, none)) = w)
    (bodyC : Comp AOps I
      (tier2GsTy ℓ Pt :: .prod BV512 .bool :: .prod (tier2GsTy ℓ Pt) (.prod .bool tArg) :: Γ)
      (.prod (smRT GhostStT) (tier2GsTy ℓ Pt)))
    (ρ : Env Γ) (Q : Party) (argV : tArg.denote) (m₀ m₁ : Plain ℓ) (coins : BitVec 512) (bad : Bool)
    (d d₁ : Tier2Gs ℓ) (gs gs₁ : GS)
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q'))
    (hrel₁ : Tier2GsRel ℓ gs₁ d₁)
    (hbody :
      let mCh := if gs.b then m₁ else m₀
      let out := (sessionSchemeU Pspqr ℓ).send (gs₁.st Q) mCh coins
      let p0 : Pos := ⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩
      OracleCompRel
        (fun r₁ r₂ => rdecF r₁.1 = r₂.1 ∧
          (∃ d' : Tier2Gs ℓ, r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2 d') ∧
          (∀ Q' : Party, PartyReachInv C K (r₂.2.st Q')))
        (bodyC.eval (.cons (tier2GsEnc Pt d₁) (.cons (coins, bad)
          (.cons (tier2GsEnc Pt d, (partyEnc Q, argV)) ρ))))
        (pure (some out.2, gs₁.record 3 Q out.1 ⟨p0, mCh, out.2⟩ true))) :
    OracleCompRel
      (fun r₁ r₂ => rdecF r₁.1 = r₂.1 ∧
        (∃ d' : Tier2Gs ℓ, r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2 d') ∧
        (∀ Q' : Party, PartyReachInv C K (r₂.2.st Q')))
      ((Comp.ite (.not (safeChTier2E 3 .v0 (.fst (.snd .v2))))
        (.ret (.pair (tier2SmRWireE .none) (.fst .v2))) bodyC).eval
        (.cons (tier2GsEnc Pt d₁) (.cons (coins, bad)
          (.cons (tier2GsEnc Pt d, (partyEnc Q, argV)) ρ))))
      (if !(gs₁.safeCh 3 Q) || !((cfgRef).base.challAllowedIn (gs₁.epoch Q)) then pure (none, gs)
       else
         let m := ((cfgRef).base.challMsg (gs₁.epoch Q)).getD (if gs.b then m₁ else m₀)
         let out := (sessionSchemeU Pspqr ℓ).send (gs₁.st Q) m coins
         pure (some out.2, gs₁.record 3 Q out.1 ⟨⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩, m, out.2⟩ true)) := by
  refine tier2SafeChGateCore_rel C K Dh encPt encT decT lam _ _ _ bodyC (none, gs) _ _ Q gs₁
    (by dsimp only [Expr.eval]; rw [eval_safeChTier2E 3 _ _ _ d₁ Q rfl rfl, hrel₁.safeCh_eq 3 Q])
    ⟨by rw [eval_tier2SmRWireE]; exact hrdec none, ⟨d, rfl, hrel⟩, hinv⟩ ?_
  have hcmsg : (cfgRef).base.challMsg (gs₁.epoch Q) = none := rfl
  simpa only [hcmsg, Option.getD_none] using hbody

/-- Shared postcondition for halted Tier-2 send arms (`Tier2Gs` + `KemFailSessionTrack`). -/
abbrev Tier2TrackPost
    (gsV : (tier2GsTy ℓ Pt).denote) (trkV : (kemSessionTrackTier2T ℓ Pt).denote)
    (gs' : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (trw' : KemFailSessionTrack C.F Bytes) : Prop :=
  (∃ d' : Tier2Gs ℓ, gsV = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ gs' d') ∧
  (∀ Q' : Party, PartyReachInv C K (gs'.st Q')) ∧
  trkV.1 = kemTrackTier2Enc (kemBridgeToSim trw'.1) ∧
  KemTrackTier2Inv C.F K (kemBridgeToSim trw'.1) ∧
  trkV.2 = honestWiresTier2Enc ℓ trw'.2 ∧
  (∀ wp ∈ trw'.2, wp.1.length ≤ spkMaxWireLen ℓ)

/-- Shared relational proof for the post-`epMgmt` body of halted Tier-2 send arms. -/
theorem tier2SendPostEpTrack_rel {I : Iface ASig PrfSpec} {stT : Ty ASig} {Γ : List (Ty ASig)}
    (projGs : stT.denote → (tier2GsTy ℓ Pt).denote)
    (projTrk : stT.denote → (kemSessionTrackTier2T ℓ Pt).denote)
    (P_extra : stT.denote → Prop)
    (stepKfC : Comp AOps I Γ (.prod .bool (kemTrackTier2T ℓ Pt)))
    (sendC : Comp AOps I (.prod .bool (kemTrackTier2T ℓ Pt) :: Γ) (.prod GhostStT (B 32)))
    (haltStE : Expr AOps (.prod .bool (kemTrackTier2T ℓ Pt) :: Γ) stT)
    (okStE : Expr AOps (.prod GhostStT (B 32) :: .prod .bool (kemTrackTier2T ℓ Pt) :: Γ) stT)
    (ρ₂ : Env Γ)
    (rdecF : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Option Bytes)
    (hrdec : ∀ w, rdecF (w, (none, none)) = w)
    (isCh : Bool) (mVal : Plain ℓ) (Q : Party) (coins : BitVec 512)
    (d d₁ : Tier2Gs ℓ) (gs gs₁ : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q'))
    (hrel₁ : Tier2GsRel ℓ gs₁ d₁) (hinv₁ : ∀ Q', PartyReachInv C K (gs₁.st Q'))
    (htrInv : KemTrackTier2Inv C.F K (kemBridgeToSim tr))
    (hhwLen : ∀ wp ∈ hw, wp.1.length ≤ spkMaxWireLen ℓ)
    (hkf : stepKfC.eval ρ₂ =
      pure (let tr' := simStepKemFailSend C.F K (kemBridgeToSim tr) Q coins
        (tr'.cand.isSome,
         if tr'.cand.isSome then
           kemTrackTier2Enc { kemBridgeToSim tr with cand := tr'.cand }
         else kemTrackTier2Enc tr')))
    (hsend : ∀ kf, sendC.eval (.cons kf ρ₂) =
      pure ((sessionSchemeU Pspqr ℓ).send (gs₁.st Q) mVal coins))
    (hhalt : ∀ kf, kf.1 = true →
      let tr' := stepKemFailSend C.F K tr Q coins
      kf.2 = kemTrackTier2Enc { kemBridgeToSim tr with cand := tr'.cand } →
      projGs (haltStE.eval (.cons kf ρ₂)) = tier2GsEnc Pt d ∧
      projTrk (haltStE.eval (.cons kf ρ₂)) =
        (kemTrackTier2Enc { kemBridgeToSim tr with cand := tr'.cand },
          honestWiresTier2Enc ℓ hw) ∧
      P_extra (haltStE.eval (.cons kf ρ₂)))
    (hok : ∀ kf, kf.1 = false →
      let tr' := stepKemFailSend C.F K tr Q coins
      let out := (sessionSchemeU Pspqr ℓ).send (gs₁.st Q) mVal coins
      let p0 : Pos := ⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩
      kf.2 = kemTrackTier2Enc (kemBridgeToSim tr') →
      projGs (okStE.eval (.cons out (.cons kf ρ₂))) =
        tier2GsEnc Pt (d₁.record 3 Q out.1 ⟨p0, mVal, out.2⟩ isCh) ∧
      projTrk (okStE.eval (.cons out (.cons kf ρ₂))) =
        (kemTrackTier2Enc (kemBridgeToSim tr'), honestWiresTier2Enc ℓ ((out.2, Q) :: hw)) ∧
      P_extra (okStE.eval (.cons out (.cons kf ρ₂)))) :
    OracleCompRel
      (fun r₁ r₂ =>
        rdecF r₁.1 = r₂.1.1 ∧
        Tier2TrackPost C K (projGs r₁.2) (projTrk r₁.2) r₂.1.2 r₂.2 ∧
        P_extra r₁.2)
      ((Comp.bind stepKfC
        (.ite (.fst .v0)
          (.ret (.pair (tier2SmRWireE .none) haltStE))
          (.bind sendC (.ret (.pair (tier2SmRWireE (.some (.snd .v0))) okStE))))).eval ρ₂)
      (let tr' := stepKemFailSend C.F K tr Q coins
       if tr'.cand.isSome then pure ((none, gs), ({ tr with cand := tr'.cand }, hw))
       else
         let out := (sessionSchemeU Pspqr ℓ).send (gs₁.st Q) mVal coins
         pure ((some out.2, gs₁.record 3 Q out.1 ⟨⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩, mVal, out.2⟩ isCh),
           (tr', (out.2, Q) :: hw))) := by
  rw [comp_eval_bind, hkf, pure_bind]
  set tr' := stepKemFailSend C.F K tr Q coins
  have hStepSim : simStepKemFailSend C.F K (kemBridgeToSim tr) Q coins = kemBridgeToSim tr' :=
    (kemBridgeToSim_stepSend C.F K tr Q coins).symm
  let kfOut : (Ty.prod (S := ASig) .bool (kemTrackTier2T ℓ Pt)).denote :=
    (tr'.cand.isSome,
     if tr'.cand.isSome then kemTrackTier2Enc { kemBridgeToSim tr with cand := tr'.cand }
     else kemTrackTier2Enc (kemBridgeToSim tr'))
  have hkfEq :
      (let trS := simStepKemFailSend C.F K (kemBridgeToSim tr) Q coins
       (trS.cand.isSome,
        if trS.cand.isSome then
          kemTrackTier2Enc (ℓ := ℓ) (Pt := Pt) { kemBridgeToSim tr with cand := trS.cand }
        else kemTrackTier2Enc (ℓ := ℓ) (Pt := Pt) trS)) = kfOut := by
    simp only [kfOut, hStepSim]; rfl
  rw [hkfEq, comp_eval_ite]
  dsimp only
  change OracleCompRel _ (if tr'.cand.isSome then _ else _) _
  cases hcand : tr'.cand.isSome with
  | true =>
    simp only [↓reduceIte, comp_eval_ret]
    obtain ⟨hpg, hpt, hpe⟩ := hhalt kfOut hcand (by simp [kfOut, hcand])
    refine .pureP ⟨?_,
      ⟨⟨d, hpg, hrel⟩, hinv, congrArg Prod.fst hpt, htrInv.withCand tr'.cand,
        congrArg Prod.snd hpt, hhwLen⟩, hpe⟩
    change rdecF ((tier2SmRWireE (O := AOps) .none).eval (.cons kfOut ρ₂)) = none
    rw [eval_tier2SmRWireE]; exact hrdec none
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [comp_eval_bind, hsend kfOut, pure_bind, comp_eval_ret]
    let out := (sessionSchemeU Pspqr ℓ).send (gs₁.st Q) mVal coins
    let p0 : Pos := ⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩
    obtain ⟨hpg, hpt, hpe⟩ := hok kfOut hcand (by simp [kfOut, hcand])
    have houtLen : out.2.length ≤ spkMaxWireLen ℓ :=
      sessionSchemeU_send_wire_length_le C K idA idB (gs₁.st Q) mVal coins
    refine .pureP ⟨?_,
      ⟨⟨d₁.record 3 Q out.1 ⟨p0, mVal, out.2⟩ isCh, hpg,
          tier2GsRel_record_preserves hrel₁ 3 Q out.1 ⟨p0, mVal, out.2⟩ isCh rfl houtLen⟩,
        partyReachInv_record C K hinv₁ 3 Q
          (partyReachInv_send C K (P := Pspqr) rfl (hinv₁ Q) mVal.toList coins)
          ⟨p0, mVal, out.2⟩ isCh,
        congrArg Prod.fst hpt,
        by rw [← hStepSim]; exact kemTrackTier2Inv_stepSendSim C.F K _ Q coins htrInv,
        congrArg Prod.snd hpt,
        fun wp hwp => (List.mem_cons.mp hwp).elim (fun h => h ▸ houtLen) (hhwLen wp)⟩, hpe⟩
    change rdecF ((tier2SmRWireE (O := AOps) (.some (.snd .v0))).eval
      (.cons (t := .prod GhostStT (B 32)) out (.cons kfOut ρ₂))) = some out.2
    rw [eval_tier2SmRWireE]; exact hrdec (some out.2)

/-- Shared outer guard + `samIfNec` + `epMgmt` driver for halted Tier-2 send arms. -/
theorem tier2SendOuterTrack_rel {I : Iface ASig PrfSpec} {stT : Ty ASig} {Γ : List (Ty ASig)}
    (qep : ℕ) (rdecF : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Option Bytes)
    (hrdec : ∀ w, rdecF (w, (none, none)) = w)
    (projGs : stT.denote → (tier2GsTy ℓ Pt).denote)
    (projTrk : stT.denote → (kemSessionTrackTier2T ℓ Pt).denote)
    (P_extra : stT.denote → Prop)
    (guardE : Expr AOps Γ .bool) (noopStE : Expr AOps Γ stT)
    (samC : Comp AOps I Γ (.prod BV512 .bool))
    (epE : Expr AOps (.prod BV512 .bool :: Γ) (.opt (tier2GsTy ℓ Pt)))
    (epNoopStE : Expr AOps (.prod BV512 .bool :: Γ) stT)
    (postC : Comp AOps I (tier2GsTy ℓ Pt :: .prod BV512 .bool :: Γ) (.prod (smRT GhostStT) stT))
    (rhsPost : (BitVec 512 × Bool) → GS →
      OracleComp PrfSpec ((Option Bytes × GS) × KemFailSessionTrack C.F Bytes))
    (ρ₀ : Env Γ) (Q : Party) (optR : Option (BitVec 512)) (d : Tier2Gs ℓ) (gs : GS)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q'))
    (htrInv : KemTrackTier2Inv C.F K (kemBridgeToSim tr))
    (hhwLen : ∀ wp ∈ hw, wp.1.length ≤ spkMaxWireLen ℓ)
    (hguard : guardE.eval ρ₀ = (!((cfgRef).sendOK gs Q) || gs.win))
    (hnoop : projGs (noopStE.eval ρ₀) = tier2GsEnc Pt d ∧
      projTrk (noopStE.eval ρ₀) = (kemTrackTier2Enc (kemBridgeToSim tr), honestWiresTier2Enc ℓ hw) ∧
      P_extra (noopStE.eval ρ₀))
    (hsam : samC.eval ρ₀ = liftM (samIfNec optR))
    (hep : ∀ (coins : BitVec 512) (bad : Bool),
      epE.eval (.cons (coins, bad) ρ₀) = (d.epMgmt 3 qep Q bad).map (tier2GsEnc Pt))
    (hepNoop : ∀ (coins : BitVec 512) (bad : Bool),
      projGs (epNoopStE.eval (.cons (coins, bad) ρ₀)) = tier2GsEnc Pt d ∧
      projTrk (epNoopStE.eval (.cons (coins, bad) ρ₀)) =
        (kemTrackTier2Enc (kemBridgeToSim tr), honestWiresTier2Enc ℓ hw) ∧
      P_extra (epNoopStE.eval (.cons (coins, bad) ρ₀)))
    (hpost : ∀ (coins : BitVec 512) (bad : Bool) (gs₁ : GS) (d₁ : Tier2Gs ℓ),
      Tier2GsRel ℓ gs₁ d₁ → (∀ Q', PartyReachInv C K (gs₁.st Q')) →
      OracleCompRel
        (fun r₁ r₂ => rdecF r₁.1 = r₂.1.1 ∧
          Tier2TrackPost C K (projGs r₁.2) (projTrk r₁.2) r₂.1.2 r₂.2 ∧ P_extra r₁.2)
        (postC.eval (.cons (tier2GsEnc Pt d₁) (.cons (coins, bad) ρ₀)))
        (rhsPost (coins, bad) gs₁)) :
    OracleCompRel
      (fun r₁ r₂ => rdecF r₁.1 = r₂.1.1 ∧
        Tier2TrackPost C K (projGs r₁.2) (projTrk r₁.2) r₂.1.2 r₂.2 ∧ P_extra r₁.2)
      ((Comp.ite guardE (.ret (.pair (tier2SmRWireE .none) noopStE))
        (.bind samC (.caseOpt epE (.ret (.pair (tier2SmRWireE .none) epNoopStE)) postC))).eval ρ₀)
      (if !((cfgRef).sendOK gs Q) then pure ((none, gs), (tr, hw))
       else if gs.win then pure ((none, gs), (tr, hw))
       else (liftM (samIfNec optR) : OracleComp PrfSpec (BitVec 512 × Bool)) >>= fun p =>
         Option.casesOn (gs.epMgmt 3 qep Q p.2) (pure ((none, gs), (tr, hw))) fun gs₁ =>
           rhsPost p gs₁) := by
  refine tier2SendOuterCore_rel C K Dh encPt encT decT lam _ qep guardE noopStE samC epE epNoopStE
    postC ((none, gs), (tr, hw)) rhsPost ρ₀ Q optR d gs hrel hinv hguard
    ⟨by rw [eval_tier2SmRWireE]; exact hrdec none,
      ⟨⟨d, hnoop.1, hrel⟩, hinv, congrArg Prod.fst hnoop.2.1, htrInv, congrArg Prod.snd hnoop.2.1,
        hhwLen⟩, hnoop.2.2⟩
    hsam hep
    (fun coins bad =>
      have hn := hepNoop coins bad
      ⟨by rw [eval_tier2SmRWireE]; exact hrdec none,
        ⟨⟨d, hn.1, hrel⟩, hinv, congrArg Prod.fst hn.2.1, htrInv, congrArg Prod.snd hn.2.1,
          hhwLen⟩, hn.2.2⟩)
    hpost

/-- `safeCh` gate helper for halted `challRTrackHalted` arms built on `tier2SendOuterTrack_rel`. -/
theorem tier2SafeChTrackGate_rel {I : Iface ASig PrfSpec} {stT : Ty ASig} {Γ : List (Ty ASig)}
    (rdecF : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Option Bytes)
    (hrdec : ∀ w, rdecF (w, (none, none)) = w)
    (projGs : stT.denote → (tier2GsTy ℓ Pt).denote)
    (projTrk : stT.denote → (kemSessionTrackTier2T ℓ Pt).denote)
    (P_extra : stT.denote → Prop)
    (safeChNegE : Expr AOps Γ .bool) (chNoopStE : Expr AOps Γ stT)
    (bodyC : Comp AOps I Γ (.prod (smRT GhostStT) stT))
    (ρ₂ : Env Γ) (Q : Party) (m₀ m₁ : Plain ℓ) (coins : BitVec 512)
    (d : Tier2Gs ℓ) (gs gs₁ : GS) (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q'))
    (htrInv : KemTrackTier2Inv C.F K (kemBridgeToSim tr))
    (hhwLen : ∀ wp ∈ hw, wp.1.length ≤ spkMaxWireLen ℓ)
    (hsafe : safeChNegE.eval ρ₂ = !(gs₁.safeCh 3 Q))
    (hchNoop : projGs (chNoopStE.eval ρ₂) = tier2GsEnc Pt d ∧
      projTrk (chNoopStE.eval ρ₂) = (kemTrackTier2Enc (kemBridgeToSim tr), honestWiresTier2Enc ℓ hw) ∧
      P_extra (chNoopStE.eval ρ₂))
    (hbody :
      let mCh := if gs.b then m₁ else m₀
      let tr' := stepKemFailSend C.F K tr Q coins
      OracleCompRel
        (fun r₁ r₂ => rdecF r₁.1 = r₂.1.1 ∧
          Tier2TrackPost C K (projGs r₁.2) (projTrk r₁.2) r₂.1.2 r₂.2 ∧ P_extra r₁.2)
        (bodyC.eval ρ₂)
        (if tr'.cand.isSome then pure ((none, gs), ({ tr with cand := tr'.cand }, hw))
         else
           let out := (sessionSchemeU Pspqr ℓ).send (gs₁.st Q) mCh coins
           pure ((some out.2, gs₁.record 3 Q out.1 ⟨⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩, mCh, out.2⟩ true),
             (tr', (out.2, Q) :: hw)))) :
    OracleCompRel
      (fun r₁ r₂ => rdecF r₁.1 = r₂.1.1 ∧
        Tier2TrackPost C K (projGs r₁.2) (projTrk r₁.2) r₂.1.2 r₂.2 ∧ P_extra r₁.2)
      ((Comp.ite safeChNegE (.ret (.pair (tier2SmRWireE .none) chNoopStE)) bodyC).eval ρ₂)
      (if !(gs₁.safeCh 3 Q) || !((cfgRef).base.challAllowedIn (gs₁.epoch Q)) then pure ((none, gs), (tr, hw))
       else
         let tr' := stepKemFailSend C.F K tr Q coins
         if tr'.cand.isSome then pure ((none, gs), ({ tr with cand := tr'.cand }, hw))
         else
           let m := ((cfgRef).base.challMsg (gs₁.epoch Q)).getD (if gs.b then m₁ else m₀)
           let out := (sessionSchemeU Pspqr ℓ).send (gs₁.st Q) m coins
           pure ((some out.2, gs₁.record 3 Q out.1 ⟨⟨Q, gs₁.epoch Q, gs₁.idx Q + 1⟩, m, out.2⟩ true),
             (tr', (out.2, Q) :: hw))) := by
  refine tier2SafeChGateCore_rel C K Dh encPt encT decT lam _ safeChNegE chNoopStE bodyC
    ((none, gs), (tr, hw)) _ ρ₂ Q gs₁ hsafe
    ⟨by rw [eval_tier2SmRWireE]; exact hrdec none,
      ⟨⟨d, hchNoop.1, hrel⟩, hinv, congrArg Prod.fst hchNoop.2.1, htrInv,
        congrArg Prod.snd hchNoop.2.1, hhwLen⟩, hchNoop.2.2⟩ ?_
  have hcmsg : (cfgRef).base.challMsg (gs₁.epoch Q) = none := rfl
  simpa only [hcmsg, Option.getD_none] using hbody

/-- Shared relational proof for `spkIjArmHaltedTier2C` against `injectSpk`. -/
theorem tier2InjectSpkArm_rel (hℓ : ℓ < 10 ^ 6) (qep : ℕ) (s : BitVec 256)
    (Q : Party) (c : Bytes) (d : Tier2Gs ℓ)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q')) :
    OracleCompRel
      (fun r₁ r₂ =>
        (e2eSessionCodec ℓ Pt).rdec (.inl (.inr (Q, c))) r₁.1 = r₂.1 ∧
        (∃ d' : Tier2Gs ℓ, r₁.2 = (s, tier2GsEnc Pt d') ∧ Tier2GsRel ℓ r₂.2 d' ∧
          (∀ Q' : Party, PartyReachInv C K (r₂.2.st Q'))))
      ((spkIjArmHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep).eval
        (.cons (s, (tier2GsEnc Pt d, (partyEnc Q, c))) .nil))
      ((injectSpk (PQC := BitVec 512) Pspqr ℓ Dh encT decT qep s (Q, c)).run gs) := by
  let t0 : Ty ASig := .prod BV256 (.prod (tier2GsTy ℓ Pt) (.prod .bool (B 32)))
  let ρ₀ : Env (S := ASig) [t0] := .cons (s, (tier2GsEnc Pt d, (partyEnc Q, c))) .nil
  let sq : (smSpec).Domain := .inl (.inr (Q, c))
  have hrej : ∀ {Γ'} (ρ' : Env Γ'),
      (e2eSessionCodec ℓ Pt).rdec sq ((tier2SmRRecvE (O := AOps) (.some tier2RecvRejE)).eval ρ') =
        some .rejected := fun ρ' =>
    tier2SmRRecv_rdec_rej C K Dh encPt encT decT lam ((e2eSessionCodec ℓ Pt).rdec sq) ρ'
      (e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some .rejected))
  have hrefuse := tier2InjGuard_eval C K Dh encPt encT decT lam hℓ
    (.fst (.snd .v0)) (otherE (.fst (.snd (.snd .v0)))) (.snd (.snd (.snd .v0)))
    (HaltedSpkLeakTier2Defs.ratchetKeyAdmissibleTier2E C K Dh encPt encT decT lam (.snd (.snd (.snd .v0))))
    ρ₀ d gs Q c hrel rfl (otherE_eval_partyEnc _ ρ₀ Q rfl) rfl rfl
  rw [spkIjArmHaltedTier2C, comp_eval_ite, hrefuse]; unfold injectSpk
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases href :
      (gs.win || (gs.inTransit Q.other c).isSome || !(gs.safeInj 3) ||
        !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
  · simp only [href, ↓reduceIte, comp_eval_ret, StateT.run_pure]
    exact .pureP ⟨tier2SmRRecv_rdec_none C K Dh encPt encT decT lam ((e2eSessionCodec ℓ Pt).rdec sq) ρ₀
      (e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq none), d, rfl, hrel, hinv⟩
  · simp only [Bool.not_eq_true] at href
    simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
      bind_assoc, pure_bind]
    rw [comp_eval_bind, atomicDraw256_eval, extractPtPrfIface_liftP]
    refine OracleCompRel.bind_same _ _ _ fun rc _ => ?_
    let ρ₁ : Env (S := ASig) [BV256, t0] := .cons rc ρ₀
    have ⟨hrcv_ev, hrcv_inv⟩ := tier2RecvSpk_eval C K Dh encPt encT decT idA idB lam
      (.fst .v1) (pGet (gsStTier2E (.fst (.snd .v1))) (.fst (.snd (.snd .v1))))
      (.snd (.snd (.snd .v1))) .v0 ρ₁ s (gs.st Q) c rc rfl
      (by rw [eval_pGet_gsStTier2E _ _ ρ₁ d Q rfl rfl, hrel.h_st]) rfl rfl (hinv Q)
    rw [comp_eval_bind, hrcv_ev]
    refine OracleCompRel.bind_same _ _ _ fun out hout => ?_
    cases out with
    | none =>
      let ρ₂ : Env (S := ASig) [drRecvAtomicOutT ℓ Pt, BV256, t0] := .cons none ρ₁
      change OracleCompRel _ ((Comp.caseOpt .v0 _ _).eval ρ₂) _
      rw [comp_eval_caseOpt, comp_eval_ret, StateT.run_pure]
      exact .pureP ⟨hrej ρ₂, d, rfl, hrel, hinv⟩
    | some val =>
      rcases val with ⟨st', t', i', m'⟩
      have hst' : PartyReachInv C K st' := hrcv_inv _ hout st' t' i' m' rfl
      let ρ₂ : Env (S := ASig) [drRecvAtomicOutT ℓ Pt, BV256, t0] :=
        .cons (some (st', (t', (i', m')))) ρ₁
      let ρ₃ : Env (S := ASig)
          [.prod GhostStT (.prod .nat (.prod .nat PlainT)), drRecvAtomicOutT ℓ Pt, BV256, t0] :=
        .cons (st', (t', (i', m'))) ρ₂
      change OracleCompRel _ ((Comp.caseOpt .v0 _ _).eval ρ₂) _
      rw [comp_eval_caseOpt]; change OracleCompRel _ ((Comp.ite _ _ _).eval ρ₃) _
      rw [comp_eval_ite, show (Expr.lt (.nat (qep + 1)) (.fst (.snd .v0)) :
          Expr AOps _ .bool).eval ρ₃ = decide (qep + 1 < t') from rfl]
      by_cases hqep : qep + 1 < t'
      · simp only [hqep, decide_true, ↓reduceIte, comp_eval_ret, StateT.run_pure]
        exact .pureP ⟨hrej ρ₃, d, rfl, hrel, hinv⟩
      · simp only [hqep, decide_false, Bool.false_eq_true, ↓reduceIte]
        let pos0 : Pos := ⟨Q.other, t', i'⟩
        have hposE : (Expr.pair (otherE (.fst (.snd (.snd .v3))))
            (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))) : Expr AOps _ posTy).eval ρ₃ =
            posEnc pos0 := by
          change ((otherE (.fst (.snd (.snd .v3)))).eval ρ₃, (t', i')) = posEnc pos0
          rw [otherE_eval_partyEnc _ ρ₃ Q rfl]; rfl
        rw [comp_eval_ite, eval_trivialTier2E 3 _ _ ρ₃ d pos0 rfl hposE, hrel.trivial_eq 3 pos0]
        dsimp only [pos0]
        cases htriv : gs.trivial 3 ⟨Q.other, t', i'⟩ with
        | true =>
          simp only [↓reduceIte, comp_eval_ret, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind]
          have hacc := eval_acceptCiphertextTier2E (O := AOps)
            (.fst (.snd .v3)) (.fst (.snd (.snd .v3))) (.fst .v0) _ ρ₃ d Q pos0 rfl rfl hposE
          refine .pureP ⟨?_, d.accept Q st' pos0, by change (s, _) = _; rw [hacc]; rfl,
            tier2GsRel_accept_preserves hrel Q st' pos0,
            partyReachInv_accept C K hinv Q hst' pos0⟩
          change (e2eSessionCodec ℓ Pt).rdec sq
            ((tier2SmRRecvE (O := AOps) (.some (tier2RecvAccE (.fst (.snd .v0))
              (.fst (.snd (.snd .v0))) (.some (.snd (.snd (.snd .v0))))))).eval ρ₃) =
            some (.accepted t' i' (some m'))
          rw [eval_tier2SmRRecvE]
          change (e2eSessionCodec ℓ Pt).rdec sq
            (none, (some ((tier2RecvAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
              (.some (.snd (.snd (.snd .v0))))).eval ρ₃), none)) = _
          rw [eval_tier2RecvAccE]
          exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some (.accepted t' i' (some m')))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, comp_eval_ret, StateT.run_bind,
            StateT.run_set, StateT.run_pure, pure_bind]
          have hsw := eval_setWinTier2E (Pt := Pt) (O := AOps)
            (.fst (.snd .v3)) (.bool true) ρ₃ d rfl
          exact .pureP ⟨hrej ρ₃, d.setWin true, by change (s, _) = _; rw [hsw]; rfl,
            hrel.setWin true, hinv⟩

/-- Shared relational proof for Tier-2 `deliverSpk` arms (polymorphic over state & post-accept). -/
theorem tier2DeliverSpkArm_rel (hℓ : ℓ < 10 ^ 6) {stT t0 : Ty ASig} {I : Iface ASig PrfSpec}
    {Post : Type}
    (P_st : stT.denote → GameState (GhostState Bytes) (Plain ℓ) Bytes → Post → Prop)
    (postFn : Option (RecvResult (Plain ℓ)) → Post)
    (gs0E : Expr AOps [t0] (tier2GsTy ℓ Pt))
    (p0E : Expr AOps [t0] .bool) (c0E : Expr AOps [t0] (B 32))
    (noop0E : Expr AOps [t0] stT)
    (rej2E : Expr AOps [drRecvAtomicOutT ℓ Pt, BV256, tier2RecTy ℓ Pt, t0] stT)
    (drawC : Comp AOps I [tier2RecTy ℓ Pt, t0] BV256)
    (recvC : Comp AOps I [BV256, tier2RecTy ℓ Pt, t0] (drRecvAtomicOutT ℓ Pt))
    (accOutE : Expr AOps
      [.prod GhostStT (.prod .nat (.prod .nat PlainT)), drRecvAtomicOutT ℓ Pt, BV256, tier2RecTy ℓ Pt, t0]
      (.prod (smRT GhostStT) stT))
    (v0 : t0.denote) (s : BitVec 256) (Q : Party) (c : Bytes)
    (d : Tier2Gs ℓ) (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (hrel : Tier2GsRel ℓ gs d)
    (hgs0 : gs0E.eval (.cons v0 .nil) = tier2GsEnc Pt d)
    (hp0 : p0E.eval (.cons v0 .nil) = partyEnc Q)
    (hc0 : c0E.eval (.cons v0 .nil) = c)
    (hnoop0 : P_st (noop0E.eval (.cons v0 .nil)) gs (postFn none))
    (hrej2 : ∀ (r : Record (Plain ℓ) Bytes) (rc : BitVec 256),
      P_st (rej2E.eval (.cons none (.cons rc (.cons (tier2RecEnc r) (.cons v0 .nil)))))
        gs (postFn (some .rejected)))
    (hdraw : ∀ r : Record (Plain ℓ) Bytes,
      drawC.eval (.cons (tier2RecEnc r) (.cons v0 .nil)) =
        liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)))
    (hrecv : ∀ (r : Record (Plain ℓ) Bytes) (rc : BitVec 256),
      recvC.eval (.cons rc (.cons (tier2RecEnc r) (.cons v0 .nil))) =
        receiveSpk Pspqr ℓ Dh encT decT s (gs.st Q) c rc ∧
      ∀ res ∈ support (receiveSpk Pspqr ℓ Dh encT decT s (gs.st Q) c rc),
        ∀ st' t' i' m', res = some (st', t', i', m') → PartyReachInv C K st')
    (hacc : ∀ (r : Record (Plain ℓ) Bytes) (rc : BitVec 256)
      (st' : GhostState Bytes) (t' i' : ℕ) (m' : Plain ℓ),
      PartyReachInv C K st' →
      let mOpt : Option (Plain ℓ) := if gs.chall.contains r.pos then none else some m'
      let ρ₄ : Env (S := ASig) [.prod GhostStT (.prod .nat (.prod .nat PlainT)),
          drRecvAtomicOutT ℓ Pt, BV256, tier2RecTy ℓ Pt, t0] :=
        .cons (st', (t', (i', m'))) (.cons (some (st', (t', (i', m'))))
          (.cons rc (.cons (tier2RecEnc r) (.cons v0 .nil))))
      (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inr (Q, c)))) (accOutE.eval ρ₄).1 =
        some (.accepted t' i' mOpt) ∧
      P_st (accOutE.eval ρ₄).2 (gs.accept Q st' r.pos) (postFn (some (.accepted t' i' mOpt)))) :
    OracleCompRel
      (fun r₁ r₂ =>
        (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inr (Q, c)))) r₁.1 = r₂.1.1 ∧
        P_st r₁.2 r₂.1.2 r₂.2)
      ((Comp.ite (gsWinTier2E gs0E)
        (.ret (.pair (tier2SmRRecvE .none) noop0E))
        (.caseOpt (inTransitTier2E gs0E (otherE p0E) c0E)
          (.ret (.pair (tier2SmRRecvE .none) noop0E))
          (.bind drawC
            (.bind recvC
              (.caseOpt .v0
                (.ret (.pair (tier2SmRRecvE (.some tier2RecvRejE)) rej2E))
                (.ret accOutE)))))).eval (.cons v0 .nil))
      ((fun rs => (rs, postFn rs.1)) <$>
        (deliverSpk (PQC := BitVec 512) Pspqr ℓ Dh encT decT s (Q, c)).run gs) := by
  let sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
    .inl (.inl (.inr (Q, c)))
  let ρ₀ : Env (S := ASig) [t0] := .cons v0 .nil
  have hnone : (e2eSessionCodec ℓ Pt).rdec sq
      ((tier2SmRRecvE (O := AOps) .none).eval ρ₀) = none := by
    rw [eval_tier2SmRRecvE]; exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq none
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [comp_eval_ite, eval_gsWinTier2E _ ρ₀ d hgs0, hrel.h_win]
  unfold deliverSpk; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hwin : gs.win = true
  · simp only [hwin, ↓reduceIte, comp_eval_ret, StateT.run_pure, pure_bind]
    exact .pureP ⟨hnone, hnoop0⟩
  · simp only [Bool.not_eq_true] at hwin; simp only [hwin, Bool.false_eq_true, ↓reduceIte]
    rw [comp_eval_caseOpt,
      eval_inTransitTier2E _ _ _ ρ₀ d Q.other hgs0 (otherE_eval_partyEnc p0E ρ₀ Q hp0),
      hc0, hrel.inTransit_eq hℓ Q.other c]
    cases hit : gs.inTransit Q.other c with
    | none =>
      simp only [Option.map_none, comp_eval_ret, StateT.run_pure, pure_bind]
      exact .pureP ⟨hnone, hnoop0⟩
    | some r =>
      simp only [Option.map_some, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      rw [comp_eval_bind, hdraw r]
      refine OracleCompRel.bind_same _ _ _ fun rc _ => ?_
      have ⟨hrcv_ev, hrcv_inv⟩ := hrecv r rc
      rw [comp_eval_bind, hrcv_ev]
      refine OracleCompRel.bind_same _ _ _ fun out hout => ?_
      cases out with
      | none =>
        let ρ₃ : Env (S := ASig) [drRecvAtomicOutT ℓ Pt, BV256, tier2RecTy ℓ Pt, t0] :=
          .cons none (.cons rc (.cons (tier2RecEnc r) ρ₀))
        change OracleCompRel _ ((Comp.caseOpt .v0 _ _).eval ρ₃) _
        rw [comp_eval_caseOpt, comp_eval_ret]; simp only [StateT.run_pure, pure_bind]
        refine .pureP ⟨tier2SmRRecv_rdec_rej C K Dh encPt encT decT lam ((e2eSessionCodec ℓ Pt).rdec sq) ρ₃
          (e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some .rejected)), hrej2 r rc⟩
      | some val =>
        rcases val with ⟨st', t', i', m'⟩
        have hst' : PartyReachInv C K st' := hrcv_inv _ hout st' t' i' m' rfl
        let ρ₃ : Env (S := ASig) [drRecvAtomicOutT ℓ Pt, BV256, tier2RecTy ℓ Pt, t0] :=
          .cons (some (st', (t', (i', m')))) (.cons rc (.cons (tier2RecEnc r) ρ₀))
        change OracleCompRel _ ((Comp.caseOpt .v0 _ _).eval ρ₃) _
        rw [comp_eval_caseOpt, comp_eval_ret]
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        exact .pureP (hacc r rc st' t' i' m' hst')

/-- Initial Alice `GhostState` constructed by `initAOracle` from `(ck0, s, alice, pqr, prk)`. -/
@[expose] def spkInitStA (ck0 s alice pqr prk : BitVec 256) : GhostState Bytes :=
  let rk1 := ((expandPRG C.F).gen prk).1
  let ck1 := ((expandPRG C.F).gen prk).2
  ⟨.A, (((SessionState.new currentVersion idA idB rk1
    (spqrV1Init C.F K .a2b pqr)).addReceiverChain
    (KeyPair.generate C s).publicKey ⟨ck0, 0⟩).setSenderChain
    (KeyPair.generate C alice) ⟨ck1, 0⟩).setUnacknowledgedPreKeyMessage, 0, [0]⟩

/-- Shared `tier2GsTy` initializer expression in the 6-variable SPK init context. -/
@[expose] def spkInitGsTier2Expr :
    Expr AOps [BV256, BV256, BV256, BV256, .bool, BV256] (tier2GsTy ℓ Pt) :=
  let gsE2EE : Expr AOps [BV256, BV256, BV256, BV256, .bool, BV256]
      (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy ℓ)) :=
    Expr.letE
      (.pair .v4 (.pair (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
        (.pair (sessGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) .rootExpandPrg .v0) (.pair .v3 (.pair .v2 .v1)))))
      (wk1Expr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))
  .letE (.pair .v4 (.fst gsE2EE)) (initGsTier2E (.fst (.snd .v0)) (.snd (.snd .v0)) (.fst .v0))

/-- Shared SPK initialization relational driver for both plain and halted Tier-2 reductions. -/
theorem tier2SpkInitCore_rel {stT : Ty ASig} {Rhs : Type}
    (P : stT.denote → Rhs → Prop)
    (retE : Expr AOps [BV256, BV256, BV256, BV256, .bool, BV256] stT)
    (rhsMk : Bool → BitVec 256 → BitVec 256 → BitVec 256 → GhostState Bytes → GhostState Bytes → Rhs)
    (s : BitVec 256)
    (hret : ∀ (b : Bool) (ck0 alice pqr prk : BitVec 256),
      let stA := spkInitStA C K idA idB ck0 s alice pqr prk
      let stB := (Pspqr).initB ⟨0, ck0, s, alice, pqr⟩
      let ρ₅ : Env (S := ASig) [BV256, BV256, BV256, BV256, .bool, BV256] :=
        .cons prk (.cons pqr (.cons alice (.cons ck0 (.cons b (.cons s .nil)))))
      (spkInitGsTier2Expr (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).eval ρ₅ =
        tier2GsEnc Pt (Tier2Gs.init stA stB b) →
      Tier2GsRel ℓ ({ st := fun (Q : Party) => match Q with | .A => stA | .B => stB, b := b })
        (Tier2Gs.init stA stB b) →
      (∀ Q : Party, PartyReachInv C K (match Q with | .A => stA | .B => stB)) →
      P (retE.eval ρ₅) (rhsMk b ck0 alice pqr stA stB)) :
    OracleCompRel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ P r₁.2 r₂.2)
      ((Comp.bind (Comp.sample (O := AOps) (I := extractPtPrfIface ℓ Pt)
          _root_.ReductionDsl.UniformSamplerTag.bool .unit)
        (.bind (atomicDraw256 (I := extractPtPrfIface ℓ Pt) rfl)
          (.bind (atomicDraw256 (I := extractPtPrfIface ℓ Pt) rfl)
            (.bind (atomicDraw256 (I := extractPtPrfIface ℓ Pt) rfl)
              (.bind (.query () (sessGroupOp .ptDh
                (.pair .v4 (sessGroupOp .ptDh (.pair .v1 (sessGroupOp .ptBase .unit))))))
                (.ret (.pair .unit retE))))))).eval (.cons s .nil))
      (do
        let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp PrfSpec Bool)
        let ck0 ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : OracleComp PrfSpec (BitVec 256))
        let rest ← (liftM ($ᵗ (BitVec 256 × BitVec 256) : ProbComp (BitVec 256 × BitVec 256)) :
          OracleComp PrfSpec (BitVec 256 × BitVec 256))
        let stA ← initAOracle (Pt := Pt) Pspqr Dh ck0 s rest.1 rest.2
        let stB := (Pspqr).initB ⟨0, ck0, s, rest.1, rest.2⟩
        return ((), rhsMk b ck0 rest.1 rest.2 stA stB)) := by
  have h256 : ∀ {Γ : List (Ty ASig)} (ρ : Env (S := ASig) Γ),
      (atomicDraw256 (O := AOps) (I := extractPtPrfIface ℓ Pt) (Γ := Γ) rfl).eval ρ =
        (liftM ($ᵗ BitVec 256 : ProbComp (BitVec 256)) : OracleComp PrfSpec (BitVec 256)) :=
    fun ρ => by rw [atomicDraw256_eval, extractPtPrfIface_liftP]
  let ρ₀ : Env (S := ASig) [BV256] := .cons s .nil
  have hsampBool : (Comp.sample (O := AOps) (I := extractPtPrfIface ℓ Pt)
      _root_.ReductionDsl.UniformSamplerTag.bool .unit).eval ρ₀ =
      (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp PrfSpec Bool) :=
    extractPtPrfIface_liftP (ℓ := ℓ) (Pt := Pt) ($ᵗ Bool)
  rw [comp_eval_bind, hsampBool]
  refine OracleCompRel.bind_same _ _ _ fun b _ => ?_
  rw [comp_eval_bind, h256]
  refine OracleCompRel.bind_same _ _ _ fun ck0 _ => ?_
  simp only [comp_eval_bind, h256]; rw [liftM_sample_prod_bind_bv256]
  refine OracleCompRel.bind_same _ _ _ fun alice _ =>
    OracleCompRel.bind_same _ _ _ fun pqr _ => ?_
  let ρ₄ : Env (S := ASig) [BV256, BV256, BV256, .bool, BV256] :=
    .cons pqr (.cons alice (.cons ck0 (.cons b (.cons s .nil))))
  have hq : (Comp.query (O := AOps) (I := extractPtPrfIface ℓ Pt) ()
      (sessGroupOp .ptDh (.pair .v4 (sessGroupOp .ptDh (.pair .v1 (sessGroupOp .ptBase .unit)))))).eval ρ₄ =
      CryptoGames.MACScheme.evalQuery (Input := Pt) (Tag := BitVec 256)
        (Dh.dh s (Dh.dh alice Dh.base)) := by
    dsimp only [Comp.eval]; simp only [Expr.eval, eval_sessGroupOp, Expr.v1, Expr.v4]; rfl
  rw [hq]; dsimp only [initAOracle]; rw [bind_assoc]
  refine OracleCompRel.bind_same _ _ _ fun prk _ => ?_
  rw [pure_bind, comp_eval_ret]
  let ρ₅ : Env (S := ASig) [BV256, BV256, BV256, BV256, .bool, BV256] := .cons prk ρ₄
  let stA := spkInitStA C K idA idB ck0 s alice pqr prk
  let stB := (Pspqr).initB ⟨0, ck0, s, alice, pqr⟩
  have hgsT2 : (spkInitGsTier2Expr (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).eval ρ₅ =
      tier2GsEnc Pt (Tier2Gs.init stA stB b) := by
    unfold spkInitGsTier2Expr
    let eGs : Expr AOps [BV256, BV256, BV256, BV256, .bool, BV256]
        (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy ℓ)) :=
      .letE (.pair .v4 (.pair (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
        (.pair (sessGroupOp .rootExpandPrg .v0) (.pair .v3 (.pair .v2 .v1)))))
        (wk1Expr (liftExpr (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))
    have hgs : eGs.eval ρ₅ =
        liftVal (Pt := Pt) (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsEnc
          ({ st := fun (Q : Party) => match Q with | .A => stA | .B => stB, b := b } :
            GameState (GhostState Bytes) (Plain ℓ) Bytes)) := by
      rw [letE_eval, wk1Expr_eval]
      let argV : (spkInitArgT ℓ).denote :=
        (b, (s, ((((expandPRG C.F).gen prk).1, ((expandPRG C.F).gen prk).2), (ck0, (alice, pqr)))))
      change (liftExpr _).eval (liftEnv (Pt := Pt) (.cons argV .nil : Env [spkInitArgT ℓ])) = _
      rw [liftExpr_eval, eval_spkInitGsE2EE]; rfl
    have hpair : (Expr.pair .v4 (.fst eGs) : Expr AOps _ (.prod .bool (.prod GhostStT GhostStT))).eval ρ₅ =
        (b, (stA, stB)) := Prod.ext rfl (congrArg Prod.fst hgs)
    change (Expr.letE (.pair .v4 (.fst eGs)) (initGsTier2E (.fst (.snd .v0)) (.snd (.snd .v0)) (.fst .v0))).eval ρ₅ = _
    rw [letE_eval, hpair, eval_initGsTier2E]; rfl
  exact .pureP ⟨trivial, hret b ck0 alice pqr prk hgsT2 (tier2GsRel_init_pair stA stB b) (fun Q => by
    cases Q with
    | A => exact partyReachInv_initA C K idA idB _ ck0 _ s alice pqr
    | B => exact partyReachInv_initB C K (P := Pspqr) rfl ⟨0, ck0, s, alice, pqr⟩)⟩

end Tier2ArmCombinators

end Computational.Proofs.Game.PromotedCostedReds.SpkTier2ArmsCommon
