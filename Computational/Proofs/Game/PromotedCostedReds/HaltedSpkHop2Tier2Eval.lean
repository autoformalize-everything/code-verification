/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier2Step -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.HaltedSpkDefs
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingPure
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingBase
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2ArmsCommon
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.ReductionDsl.SM.GameCosted

/-!
# Relational Evaluation Equivalence for Tier-2 Tracker-Halted Hop 2

Proves `OracleCompRel` simulation across initialization and all five query arms for the Tier-2
tracker-halted Hop-2 reductions, establishing `spkHop2PrgProgHaltedTier2_eval` and
`spkHop2PrfProgHaltedTier2_eval`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier2Eval

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Iface Expr Comp CostedReduction
  atomicSig atomicSessionOps coinOnlyIface extractPtPrfIface e2eSessionCodec handlerImpl
  BV256 BV512 GhostStT PlainT B smQT smRT)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.MACScheme (prfSpec)
open _root_.CryptoGames.Ratchet (extractPRF)
open _root_.CryptoGames.SM (Adversary GameState MakesAtMostQueries Pos
  partyEnc pGet pair_eval corrR)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey KeyPair
  SessionState GhostState currentVersion)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes Hop2Aux Hop2Comp Hop2Hyb hop2Unif hop2Lift
  hop2Deliver hop2Inject configRefuseEarlyBobCorr paramsIdsWithSpqr sessionSchemeU
  spkSwapHybridCount evalSpkSwapPrgHybrid evalSpkSwapPrfHybrid)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv partyReachInv_initB)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (letE_eval comp_eval_ret
  comp_eval_bind comp_eval_caseSum isQueryBoundP_of_makesAtMostQueries)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftVal liftEnv
  wk1Expr wk1Expr_eval wk1Comp_eval liftExpr liftExpr_eval
  drSendAtomicC drSendAtomicC_eval_params)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift (OracleCompRel
  eval_eq_simulateQ_of_rel)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys (spkMaxWireLen)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingPure (Tier2Gs Tier2GsRel)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs (
  hop2TblRel_nil hop2TblRel_cons tier2GsRel_init_pair)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingBase (
  e2eSessionCodec_rdec_tier2SmRenc tier2GsTy tier2GsEnc gsStTier2E gsBTier2E
  initGsTier2E eval_initGsTier2E safeChTier2E eval_safeChTier2E eval_epMgmtTier2E)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping (
  eval_hop2TblInitE eval_hop2TblSetE)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2ArmsCommon (
  kemBridgeToSim kemBridgeToSim_stepDeliver uncurryStateT simulateQ_uncurryStateT_run
  partyToBool_eq_partyEnc rdec_deliver_map_recvResultEnc partyReachInv_initA
  eval_pGet_gsStTier2E eval_gsBTier2E tier2SendGuard_eval tier2RecordAndHw_eval
  Tier2TrackPost transmitRTrackHalted_run_liftM challRTrackHalted_run_liftM
  tier2SendPostEpTrack_rel tier2SendOuterTrack_rel tier2SafeChTrackGate_rel)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (
  compCoinToPrf compCoinToPrf_wk1Comp compCoinToPrf_eval_eq_liftM eval_redCoinToPrf
  Hop2Mode Hop2EvalSpec prgLiftedMode prgLiftedMode_evalSpec
  prfOracleMode prfOracleMode_evalSpec drawBoolCoin_eval draw256Coin_eval
  sPureOp sGroupOp eval_sGroupOp hop2ChallTy hop2InitGsE2EE eval_hop2InitGsE2EE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackTier2 (
  kemSessionTrackTier2T kemTrackTier2Enc honestWiresTier2Enc
  KemTrackTier2Inv kemTrackTier2Inv_initSim kemTrackTier2Inv_stepDeliverSim
  initKemFailSessionTrackTier2E_eval stepKemFailSendTier2C_eval
  findRevHonestWireIdxTier2E_eval kemOnDeliverPostTier2E_eval)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2Tier2Prog (
  tier2SamIfNec512C_eval hop2Tier2FullStTy Hop2FullTier2Rel
  eval_auxBadTier2 auxMkTier2 stMkTier2
  hop2CrArmTier2E hop2CrArmTier2E_rel hop2DlArmTier2C_rel hop2IjArmTier2C_rel)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier2Step (
  hop2HaltedTier2StTy hst2Base hst2SessionTr hst2Tr hst2Wires
  hop2InitBodyTier2TrackC hop2InitPrfTier2TrackC
  hop2TrArmTier2TrackC hop2ChArmTier2TrackC hop2StepTier2TrackC
  hop2GameTier2TrackRed redCoinToPrf_hop2GameTier2TrackRed_prgCoinMode
  spkHop2PrgProgHaltedTier2Real spkHop2PrgProgHaltedTier2
  spkHop2PrfProgHaltedTier2Real spkHop2PrfProgHaltedTier2)
open Computational.Proofs.E2E.HaltedSpkDefs (
  updateKemFailOnDeliver hop2LiftTrackHalted liftHop2NoTrackM
  hop2DeliverTrackHalted_run hop2ImplTrackHalted hop2GameTrackHalted
  hop2PrgRedKTrackHalted hop2PrfRedKTrackHalted)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (
  KemFailTrackState KemFailSessionTrack initKemFailTrack
  transmitRTrackHalted challRTrackHalted)

section Tier2TrackEval

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "H2Mode" => Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (extractPtPrfIface ℓ Pt)
local notation "Pspqr" => paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB

private def Hop2Tier2TrackSimRel (s : BitVec 256) (chall : BitVec 256 × BitVec 256) (_m : ℕ)
    (stV : (hop2HaltedTier2StTy ℓ Pt).denote)
    (gat : (GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt) ×
      KemFailSessionTrack C.F Bytes) : Prop :=
  Hop2FullTier2Rel (ℓ := ℓ) encT s chall gat.1 stV.1 ∧
  (∀ Q : Party, PartyReachInv C K (gat.1.1.st Q)) ∧
  stV.2.1 = kemTrackTier2Enc (kemBridgeToSim gat.2.1) ∧
  KemTrackTier2Inv C.F K (kemBridgeToSim gat.2.1) ∧
  stV.2.2 = honestWiresTier2Enc ℓ gat.2.2 ∧
  (∀ wp ∈ gat.2.2, wp.1.length ≤ spkMaxWireLen ℓ)

private theorem oracleCompRel_hop2LiftTrackHalted {α β : Type} (P_out : α → β → Prop)
    (oa : Hop2Comp Pt (α × ((tier2GsTy ℓ Pt).denote × (kemSessionTrackTier2T ℓ Pt).denote)))
    (m : StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
      (StateT (KemFailSessionTrack C.F Bytes) ProbComp) β)
    (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) (aux : Hop2Aux Pt)
    (thw : KemFailSessionTrack C.F Bytes)
    (h : OracleCompRel
      (fun r₁ r₂ => P_out r₁.1 r₂.1.1 ∧ Tier2TrackPost C K r₁.2.1 r₁.2.2 r₂.1.2 r₂.2 ∧ True)
      oa (liftM (((m.run gs).run thw) : ProbComp _) : Hop2Comp Pt _)) :
    OracleCompRel
      (fun r₁ r₂ => P_out r₁.1 r₂.1.1 ∧ r₂.1.2.2 = aux ∧
        Tier2TrackPost C K r₁.2.1 r₁.2.2 r₂.1.2.1 r₂.2)
      oa (((hop2LiftTrackHalted (Pt := Pt) (ℓ := ℓ) m).run (gs, aux)).run thw) := by
  change OracleCompRel _ oa
    ((liftM (((m.run gs).run thw) : ProbComp _) : Hop2Comp Pt _) >>=
      fun z => pure ((z.1.1, (z.1.2, aux)), z.2))
  rw [← bind_pure oa]
  exact OracleCompRel.bind h fun _ _ ⟨h1, h2, _⟩ => .pureP ⟨h1, rfl, h2⟩

private theorem hop2EmbedStepKf_eval (M : H2Mode)
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    {Γ : List (Ty ASig)} (trE : Expr AOps Γ (KemFailTrackTier2.kemTrackTier2T ℓ Pt))
    (qE : Expr AOps Γ .bool) (cE : Expr AOps Γ BV512) (ρ : Env Γ)
    (tr : KemFailTrackState C.F) (Q : Party) (coins : BitVec 512)
    (htr : trE.eval ρ = kemTrackTier2Enc (kemBridgeToSim tr))
    (hq : qE.eval ρ = partyEnc Q) (hc : cE.eval ρ = coins)
    (htrInv : KemTrackTier2Inv C.F K (kemBridgeToSim tr)) :
    (M.embedCoin (KemFailTrackTier2.stepKemFailSendTier2C trE qE cE)).eval ρ =
      pure (let tr' := CryptoGames.Ratchet.LibsignalSim.simStepKemFailSend C.F K
                (kemBridgeToSim tr) Q coins
        (tr'.cand.isSome,
         if tr'.cand.isSome then
           kemTrackTier2Enc { kemBridgeToSim tr with cand := tr'.cand }
         else kemTrackTier2Enc tr')) := by
  rw [hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM,
    stepKemFailSendTier2C_eval (I := coinOnlyIface ℓ Pt) _ _ _ ρ (kemBridgeToSim tr) Q coins
      htr (hq.trans (partyToBool_eq_partyEnc Q).symm) hc (htrInv.bOk Q),
    ← liftComp_eq_liftM, liftComp_pure]

private theorem hop2EmbedSend_eval (M : H2Mode)
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (.prod GhostStT (.prod PlainT BV512))) (ρ : Env Γ)
    (stQ : GhostState Bytes) (mVal : Plain ℓ) (coins : BitVec 512)
    (hinp : inpE.eval ρ = (stQ, (mVal, coins))) (hinv : PartyReachInv C K stQ) :
    (M.embedCoin (drSendAtomicC (coinOnlyIface ℓ Pt) inpE)).eval ρ =
      pure ((sessionSchemeU Pspqr ℓ).send stQ mVal coins) := by
  rw [hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM,
    drSendAtomicC_eval_params (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt) _ ρ idA idB (by rw [hinp]; exact hinv),
    hinp, ← liftComp_eq_liftM, liftComp_pure]; rfl

private theorem hop2TrArmTier2TrackC_rel (M : H2Mode)
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (qep : ℕ) {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt))
    (sessTrE : Expr AOps Γ (kemSessionTrackTier2T ℓ Pt))
    (trArg : Expr AOps Γ (.prod .bool (.prod PlainT (.opt BV512)))) (ρ : Env Γ)
    (Q : Party) (msg : Plain ℓ) (optR : Option (BitVec 512))
    (d : Tier2Gs ℓ) (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) (aux : Hop2Aux Pt)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (hgsE : gsE.eval ρ = tier2GsEnc Pt d)
    (hsessE : sessTrE.eval ρ = (kemTrackTier2Enc (kemBridgeToSim tr), honestWiresTier2Enc ℓ hw))
    (htrE : trArg.eval ρ = (partyEnc Q, (msg, optR)))
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q'))
    (htrInv : KemTrackTier2Inv C.F K (kemBridgeToSim tr))
    (hhwLen : ∀ wp ∈ hw, wp.1.length ≤ spkMaxWireLen ℓ) :
    OracleCompRel
      (fun r₁ r₂ => (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inl (.inl (Q, msg, optR))))) r₁.1 = r₂.1.1 ∧
        r₂.1.2.2 = aux ∧ Tier2TrackPost C K r₁.2.1 r₁.2.2 r₂.1.2.1 r₂.2)
      ((hop2TrArmTier2TrackC C K Dh encPt encT decT lam M qep gsE sessTrE trArg).eval ρ)
      (((hop2LiftTrackHalted (Pt := Pt) (ℓ := ℓ)
        (transmitRTrackHalted C.F K (sessionSchemeU Pspqr ℓ) 3 qep
          (configRefuseEarlyBobCorr (Pt := Pt) decT encT) (Q, msg, optR))).run (gs, aux)).run (tr, hw)) := by
  let sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
    .inl (.inl (.inl (.inl (Q, msg, optR))))
  apply oracleCompRel_hop2LiftTrackHalted C K (fun x y => (e2eSessionCodec ℓ Pt).rdec sq x = y)
  rw [hop2TrArmTier2TrackC, comp_eval_bind, comp_eval_ret, pure_bind, pair_eval, pair_eval,
    hgsE, hsessE, htrE]
  let t0 : Ty ASig :=
    .prod (tier2GsTy ℓ Pt) (.prod (kemSessionTrackTier2T ℓ Pt) (.prod .bool (.prod PlainT (.opt BV512))))
  let ρ₀ : Env (S := ASig) (t0 :: Γ) := .cons (tier2GsEnc Pt d,
    ((kemTrackTier2Enc (kemBridgeToSim tr), honestWiresTier2Enc ℓ hw), (partyEnc Q, (msg, optR)))) ρ
  rw [transmitRTrackHalted_run_liftM]
  refine tier2SendOuterTrack_rel C K Dh encPt encT decT lam qep ((e2eSessionCodec ℓ Pt).rdec sq)
    (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
    (stT := .prod (tier2GsTy ℓ Pt) (kemSessionTrackTier2T ℓ Pt))
    Prod.fst Prod.snd (fun _ => True) _ _ _ _ _ _ _ ρ₀ Q optR d gs tr hw
    hrel hinv htrInv hhwLen ?_ ?_ ?_ ?_ ?_ ?_
  · exact tier2SendGuard_eval C K Dh encPt encT decT lam (.fst .v0) (.fst (.snd (.snd .v0)))
      ρ₀ d gs Q hrel rfl rfl
  · exact ⟨rfl, rfl, trivial⟩
  · exact tier2SamIfNec512C_eval M hM _ ρ₀ optR rfl
  · intro coins bad
    exact eval_epMgmtTier2E 3 qep _ _ _ (.cons (t := .prod BV512 .bool) (coins, bad) ρ₀) d Q rfl rfl
  · exact fun _ _ => ⟨rfl, rfl, trivial⟩
  · intro coins bad gs₁ d₁ hrel₁ hinv₁
    refine tier2SendPostEpTrack_rel C K Dh encPt encT decT idA idB lam
      (stT := .prod (tier2GsTy ℓ Pt) (kemSessionTrackTier2T ℓ Pt))
      Prod.fst Prod.snd (fun _ => True) _ _ _ _ _ ((e2eSessionCodec ℓ Pt).rdec sq)
      (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
      false msg Q coins d d₁ gs gs₁ tr hw hrel hinv hrel₁ hinv₁ htrInv hhwLen ?_ ?_ ?_ ?_
    · exact hop2EmbedStepKf_eval C K Dh encPt encT decT lam M hM _ _ _ _ tr Q coins rfl rfl rfl htrInv
    · intro kf
      exact hop2EmbedSend_eval C K Dh encPt encT decT idA idB lam M hM _ _ (gs₁.st Q) msg
        coins (by
          rw [pair_eval, eval_pGet_gsStTier2E _ _ _ d₁ Q rfl rfl, hrel₁.h_st]; rfl) (hinv₁ Q)
    · dsimp only; intro kf _ hkf2
      exact ⟨rfl, by change (kf.2, _) = _; rw [hkf2]; rfl, trivial⟩
    · dsimp only; intro kf _ hkf2
      let out := (sessionSchemeU Pspqr ℓ).send (gs₁.st Q) msg coins
      have ⟨hgs', hhw'⟩ := tier2RecordAndHw_eval C K Dh encPt encT decT lam
        .v2 (.fst (.snd (.snd .v4))) (.fst .v0) (.snd .v0) (.fst (.snd (.snd (.snd .v4))))
        (.snd (.fst (.snd .v4))) false
        (.cons (t := .prod GhostStT (B 32)) out (.cons kf (.cons (tier2GsEnc Pt d₁) (.cons (t := .prod BV512 .bool) (coins, bad) ρ₀))))
        d₁ gs₁ Q out.1 out.2 msg hw hrel₁ rfl rfl rfl rfl rfl rfl
      exact ⟨hgs', by change (kf.2, _) = _; rw [hkf2, hhw'], trivial⟩

private theorem hop2ChArmTier2TrackC_rel (M : H2Mode)
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (qep : ℕ) {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt))
    (sessTrE : Expr AOps Γ (kemSessionTrackTier2T ℓ Pt))
    (chArg : Expr AOps Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) (ρ : Env Γ)
    (Q : Party) (m₀ m₁ : Plain ℓ) (optR : Option (BitVec 512))
    (d : Tier2Gs ℓ) (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes) (aux : Hop2Aux Pt)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (hgsE : gsE.eval ρ = tier2GsEnc Pt d)
    (hsessE : sessTrE.eval ρ = (kemTrackTier2Enc (kemBridgeToSim tr), honestWiresTier2Enc ℓ hw))
    (hchE : chArg.eval ρ = (partyEnc Q, (m₀, (m₁, optR))))
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q'))
    (htrInv : KemTrackTier2Inv C.F K (kemBridgeToSim tr))
    (hhwLen : ∀ wp ∈ hw, wp.1.length ≤ spkMaxWireLen ℓ) :
    OracleCompRel
      (fun r₁ r₂ => (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inl (.inr (Q, m₀, m₁, optR))))) r₁.1 = r₂.1.1 ∧
        r₂.1.2.2 = aux ∧ Tier2TrackPost C K r₁.2.1 r₁.2.2 r₂.1.2.1 r₂.2)
      ((hop2ChArmTier2TrackC C K Dh encPt encT decT lam M qep gsE sessTrE chArg).eval ρ)
      (((hop2LiftTrackHalted (Pt := Pt) (ℓ := ℓ)
        (challRTrackHalted C.F K (sessionSchemeU Pspqr ℓ) 3 qep
          (configRefuseEarlyBobCorr (Pt := Pt) decT encT) (Q, m₀, m₁, optR))).run (gs, aux)).run (tr, hw)) := by
  let sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain :=
    .inl (.inl (.inl (.inr (Q, m₀, m₁, optR))))
  apply oracleCompRel_hop2LiftTrackHalted C K (fun x y => (e2eSessionCodec ℓ Pt).rdec sq x = y)
  rw [hop2ChArmTier2TrackC, comp_eval_bind, comp_eval_ret, pure_bind, pair_eval, pair_eval,
    hgsE, hsessE, hchE]
  let t0 : Ty ASig :=
    .prod (tier2GsTy ℓ Pt) (.prod (kemSessionTrackTier2T ℓ Pt)
      (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))))
  let ρ₀ : Env (S := ASig) (t0 :: Γ) := .cons (tier2GsEnc Pt d,
    ((kemTrackTier2Enc (kemBridgeToSim tr), honestWiresTier2Enc ℓ hw),
      (partyEnc Q, (m₀, (m₁, optR))))) ρ
  rw [challRTrackHalted_run_liftM]
  refine tier2SendOuterTrack_rel C K Dh encPt encT decT lam qep ((e2eSessionCodec ℓ Pt).rdec sq)
    (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
    (stT := .prod (tier2GsTy ℓ Pt) (kemSessionTrackTier2T ℓ Pt))
    Prod.fst Prod.snd (fun _ => True) _ _ _ _ _ _ _ ρ₀ Q optR d gs tr hw
    hrel hinv htrInv hhwLen ?_ ?_ ?_ ?_ ?_ ?_
  · exact tier2SendGuard_eval C K Dh encPt encT decT lam (.fst .v0) (.fst (.snd (.snd .v0)))
      ρ₀ d gs Q hrel rfl rfl
  · exact ⟨rfl, rfl, trivial⟩
  · exact tier2SamIfNec512C_eval M hM _ ρ₀ optR rfl
  · intro coins bad
    exact eval_epMgmtTier2E 3 qep _ _ _ (.cons (t := .prod BV512 .bool) (coins, bad) ρ₀) d Q rfl rfl
  · exact fun _ _ => ⟨rfl, rfl, trivial⟩
  · intro coins bad gs₁ d₁ hrel₁ hinv₁
    refine tier2SafeChTrackGate_rel C K Dh encPt encT decT idA idB lam ((e2eSessionCodec ℓ Pt).rdec sq)
      (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
      (stT := .prod (tier2GsTy ℓ Pt) (kemSessionTrackTier2T ℓ Pt))
      Prod.fst Prod.snd (fun _ => True) _ _ _ _ Q m₀ m₁ coins d gs gs₁ tr hw
      hrel hinv htrInv hhwLen ?_ ?_ ?_
    · change (!((safeChTier2E 3 (O := AOps) .v0 (.fst (.snd (.snd .v2)))).eval _)) = _
      rw [eval_safeChTier2E 3 _ _ _ d₁ Q rfl rfl, hrel₁.safeCh_eq 3 Q]
    · exact ⟨rfl, rfl, trivial⟩
    · refine tier2SendPostEpTrack_rel C K Dh encPt encT decT idA idB lam
        (stT := .prod (tier2GsTy ℓ Pt) (kemSessionTrackTier2T ℓ Pt))
        Prod.fst Prod.snd (fun _ => True) _ _ _ _ _ ((e2eSessionCodec ℓ Pt).rdec sq)
        (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
        true (if gs.b then m₁ else m₀) Q coins d d₁ gs gs₁ tr hw hrel hinv hrel₁ hinv₁ htrInv hhwLen
        ?_ ?_ ?_ ?_
      · exact hop2EmbedStepKf_eval C K Dh encPt encT decT lam M hM _ _ _ _ tr Q coins rfl rfl rfl htrInv
      · intro kf
        exact hop2EmbedSend_eval C K Dh encPt encT decT idA idB lam M hM _ _ (gs₁.st Q)
          (if gs.b then m₁ else m₀) coins (by
            rw [pair_eval, eval_pGet_gsStTier2E _ _ _ d₁ Q rfl rfl, hrel₁.h_st, pair_eval]
            change (gs₁.st Q, ((if d.b then m₁ else m₀), coins)) = _; rw [hrel.h_b]) (hinv₁ Q)
      · dsimp only; intro kf _ hkf2
        exact ⟨rfl, by change (kf.2, _) = _; rw [hkf2]; rfl, trivial⟩
      · dsimp only; intro kf _ hkf2
        let out := (sessionSchemeU Pspqr ℓ).send (gs₁.st Q) (if gs.b then m₁ else m₀) coins
        have ⟨hgs', hhw'⟩ := tier2RecordAndHw_eval C K Dh encPt encT decT lam
          .v2 (.fst (.snd (.snd .v4))) (.fst .v0) (.snd .v0)
          (.ite (gsBTier2E (.fst .v4)) (.fst (.snd (.snd (.snd (.snd .v4)))))
            (.fst (.snd (.snd (.snd .v4)))))
          (.snd (.fst (.snd .v4))) true
          (.cons (t := .prod GhostStT (B 32)) out (.cons kf (.cons (tier2GsEnc Pt d₁) (.cons (t := .prod BV512 .bool) (coins, bad) ρ₀))))
          d₁ gs₁ Q out.1 out.2 (if gs.b then m₁ else m₀) hw
          hrel₁ rfl rfl rfl rfl
          (by change (if d.b then m₁ else m₀) = _; rw [hrel.h_b]) rfl
        exact ⟨hgs', by change (kf.2, _) = _; rw [hkf2, hhw'], trivial⟩

private theorem hop2StepTier2TrackC_rel (hinj : Function.Injective encT) (hℓ : ℓ < 10 ^ 6)
    (M : H2Mode) {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)}
    (hM : Hop2EvalSpec M stepOf) (qep k m : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (stV : (hop2HaltedTier2StTy ℓ Pt).denote)
    (gat : (GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt) ×
      KemFailSessionTrack C.F Bytes)
    (hs : Hop2Tier2TrackSimRel C K encT s chall (m + 1) stV gat) :
    OracleCompRel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ Hop2Tier2TrackSimRel C K encT s chall m r₁.2 r₂.2)
      (((hop2GameTier2TrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M qep k).impl
        (.inr sq)).run stV)
      ((uncurryStateT
        (hop2ImplTrackHalted Pspqr K Dh encT decT qep s ⟨k, chall, stepOf chall.1⟩ (.inr sq))).run
        gat) := by
  rcases gat with ⟨⟨gs, aux⟩, ⟨tr, hw⟩⟩
  rcases stV with ⟨⟨sV, gsV, auxV, challV⟩, ⟨trV, hwV⟩⟩
  rcases hs with ⟨⟨hsEq, ⟨d, rfl, hrel⟩, haux, hchallEq⟩, hinv, htrV, htrInv, hhwV, hhwLen⟩
  dsimp only at hsEq hchallEq htrV hhwV; subst sV challV trV hwV
  let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
  let fullV : (hop2Tier2FullStTy ℓ Pt).denote := (s, (tier2GsEnc Pt d, (auxV, chall)))
  let sessV : (kemSessionTrackTier2T ℓ Pt).denote :=
    (kemTrackTier2Enc (kemBridgeToSim tr), honestWiresTier2Enc ℓ hw)
  let hstV : (hop2HaltedTier2StTy ℓ Pt).denote := (fullV, sessV)
  dsimp only [CostedReduction.impl, handlerImpl, hop2GameTier2TrackRed]
  let ρs : Env (S := ASig) [hop2HaltedTier2StTy ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] :=
    .cons hstV (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)
  change OracleCompRel _
    ((hop2StepTier2TrackC C K Dh encPt encT decT lam M qep k).eval ρs >>=
      fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) _
  rcases sq with ((((⟨Q, msg, optR⟩ | ⟨Q, m₀, m₁, optR⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q)
  · dsimp only [hop2StepTier2TrackC, hop2ImplTrackHalted, uncurryStateT, StateT.run_mk, ρs,
      e2eSessionCodec, _root_.ReductionDsl.smQenc]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
    rw [comp_eval_bind]
    simp only [partyToBool_eq_partyEnc, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
    exact OracleCompRel.bind
      (hop2TrArmTier2TrackC_rel C K Dh encPt encT decT idA idB lam M hM qep
        (.fst (.snd (hst2Base C K Dh encPt encT decT lam .v1)))
        (hst2SessionTr C K Dh encPt encT decT lam .v1) .v0 _ Q msg optR d gs aux tr hw
        rfl rfl rfl hrel hinv htrInv hhwLen)
      fun _ _ ⟨hr1, hauxEq, hd', hinv', htr', htrInv', hhw', hhwLen'⟩ => by
        rw [comp_eval_ret, pure_bind]
        exact .pureP ⟨hr1, ⟨rfl, hd', hauxEq ▸ haux, rfl⟩, hinv', htr', htrInv', hhw', hhwLen'⟩
  · dsimp only [hop2StepTier2TrackC, hop2ImplTrackHalted, uncurryStateT, StateT.run_mk, ρs,
      e2eSessionCodec, _root_.ReductionDsl.smQenc]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
    rw [comp_eval_bind]
    simp only [partyToBool_eq_partyEnc, map_eq_bind_pure_comp, Function.comp_def, bind_assoc]
    exact OracleCompRel.bind
      (hop2ChArmTier2TrackC_rel C K Dh encPt encT decT idA idB lam M hM qep
        (.fst (.snd (hst2Base C K Dh encPt encT decT lam .v2)))
        (hst2SessionTr C K Dh encPt encT decT lam .v2) .v0 _ Q m₀ m₁ optR d gs aux tr hw
        rfl rfl rfl hrel hinv htrInv hhwLen)
      fun _ _ ⟨hr1, hauxEq, hd', hinv', htr', htrInv', hhw', hhwLen'⟩ => by
        rw [comp_eval_ret, pure_bind]
        exact .pureP ⟨hr1, ⟨rfl, hd', hauxEq ▸ haux, rfl⟩, hinv', htr', htrInv', hhw', hhwLen'⟩
  · have hdlRhs :
        (uncurryStateT (hop2ImplTrackHalted Pspqr K Dh encT decT qep s hyb
          (.inr (.inl (.inl (.inr (Q, c))))))).run ((gs, aux), (tr, hw)) =
        (((fun r => (r, updateKemFailOnDeliver C.F K (tr, hw) (Q, c) r.1)) <$>
          (hop2Deliver Pspqr Dh encT decT s hyb (Q, c)).run (gs, aux)) >>=
          fun z => pure (z.1.1, (z.1.2, z.2))) := by
      dsimp only [uncurryStateT, hop2ImplTrackHalted, StateT.run_mk]
      rw [map_eq_bind_pure_comp]
      exact congrArg (fun m => m >>= fun z => pure (z.1.1, (z.1.2, z.2)))
        (hop2DeliverTrackHalted_run Pspqr K Dh encT decT s hyb (Q, c) (gs, aux) (tr, hw))
    change OracleCompRel _ _ ((uncurryStateT (hop2ImplTrackHalted Pspqr K Dh encT decT qep s hyb
      (.inr (.inl (.inl (.inr (Q, c))))))).run ((gs, aux), (tr, hw)))
    rw [hdlRhs]; dsimp only [hop2StepTier2TrackC, ρs, e2eSessionCodec, _root_.ReductionDsl.smQenc]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
    rw [comp_eval_bind, comp_eval_ret, pure_bind,
      findRevHonestWireIdxTier2E_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hℓ (hst2Wires C K Dh encPt encT decT lam .v3)
        (.fst (.var .zero)) (.snd (.var .zero)) _ hw Q c rfl rfl rfl hhwLen,
      comp_eval_bind, comp_eval_ret, pure_bind, comp_eval_bind, wk1Comp_eval]
    simp only [hst2Base, Expr.eval, Expr.v4, Env.get, partyToBool_eq_partyEnc, hstV, fullV, sessV,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    have hFindEq : List.findIdx?
        (fun wp : Bytes × Party => @BEq.beq Bytes instBEqOfDecidableEq wp.1 c && wp.2 == Q.other)
        hw.reverse = hw.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == Q.other) := by
      congr 1; ext ⟨w, p⟩
      rw [show @BEq.beq Bytes instBEqOfDecidableEq w c = (w == c) from
        Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq])]
    exact OracleCompRel.bind
      (hop2DlArmTier2C_rel C K Dh encPt encT decT idA idB lam hinj hℓ M hM k s chall Q c
        fullV gs aux ⟨rfl, ⟨d, rfl, hrel⟩, haux, rfl⟩ hinv)
      fun r₁ r₂ ⟨hr1, hfull', hinv'⟩ => by
        rw [comp_eval_ret, pure_bind]
        refine .pureP ⟨hr1, hfull', hinv', ?_, ?_,
          by unfold updateKemFailOnDeliver; split <;> rfl,
          by unfold updateKemFailOnDeliver; split <;> exact hhwLen⟩
        · refine (kemOnDeliverPostTier2E_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam)
            (.fst .v3) .v2 (.fst (.snd (.fst (.var .zero))))
            (hst2Tr C K Dh encPt encT decT lam .v6) (.cons r₁ _) Q
            (hw.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == Q.other))
            r₂.1 (kemBridgeToSim tr)
            (by simp only [Expr.eval, Expr.v3, Env.get, partyToBool_eq_partyEnc]) rfl
            (by simpa only [Expr.eval, Env.get] using rdec_deliver_map_recvResultEnc Q c r₁.1 r₂.1 hr1)
            rfl htrInv).trans ?_
          unfold updateKemFailOnDeliver; dsimp only; rw [hFindEq]
          rcases r₂.1 with _ | (_ | ⟨_, _, _⟩)
          · rfl
          · rfl
          · cases hw.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == Q.other) with
            | none => rfl
            | some j => simp only [kemBridgeToSim_stepDeliver]
        · unfold updateKemFailOnDeliver; dsimp only; rw [hFindEq]
          rcases r₂.1 with _ | (_ | ⟨_, _, _⟩)
          · exact htrInv
          · exact htrInv
          · cases hw.reverse.findIdx? (fun wp => wp.1 == c && wp.2 == Q.other) with
            | none => exact htrInv
            | some j =>
              simpa only [kemBridgeToSim_stepDeliver] using
                kemTrackTier2Inv_stepDeliverSim C.F K (kemBridgeToSim tr) Q j htrInv
  · dsimp only [hop2StepTier2TrackC, hop2ImplTrackHalted, uncurryStateT, ρs, e2eSessionCodec,
      _root_.ReductionDsl.smQenc]
    simp only [liftHop2NoTrackM, StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp,
      Function.comp_def]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
    rw [comp_eval_bind, comp_eval_ret, pure_bind, comp_eval_bind, wk1Comp_eval]
    simp only [hst2Base, hst2SessionTr, Expr.eval, Expr.v4, Env.get, partyToBool_eq_partyEnc,
      hstV, fullV, sessV, bind_assoc, pure_bind]
    exact OracleCompRel.bind
      (hop2IjArmTier2C_rel C K Dh encPt encT decT idA idB lam hinj hℓ M hM qep k s chall Q c
        fullV gs aux ⟨rfl, ⟨d, rfl, hrel⟩, haux, rfl⟩ hinv)
      fun _ _ ⟨hr1, hfull', hinv'⟩ => by
        rw [comp_eval_ret, pure_bind]
        exact .pureP ⟨hr1, hfull', hinv', rfl, htrInv, rfl, hhwLen⟩
  · dsimp only [hop2StepTier2TrackC, hop2ImplTrackHalted, uncurryStateT, ρs, e2eSessionCodec,
      _root_.ReductionDsl.smQenc]
    simp only [liftHop2NoTrackM, StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp,
      Function.comp_def]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Expr.v0, Expr.v1, Env.get])
    rw [comp_eval_ret]; simp only [pure_bind, bind_assoc]
    let tDl : Ty ASig := .prod .bool (B 32)
    let tCh : Ty ASig := .prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))
    let ρ_cr : Env (S := ASig)
        [.bool, .sum tDl .bool, .sum tDl (.sum tDl .bool),
          .sum tCh (.sum tDl (.sum tDl .bool)), hop2HaltedTier2StTy ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] :=
      .cons (partyEnc Q) (.cons (.inr (partyEnc Q)) (.cons (.inr (.inr (partyEnc Q)))
        (.cons (.inr (.inr (.inr (partyEnc Q))))
          (.cons hstV (.cons ((e2eSessionCodec ℓ Pt).qenc (.inr Q)) .nil)))))
    have hcr := hop2CrArmTier2E_rel C K Dh encPt encT decT lam
      (.fst (.snd (hst2Base C K Dh encPt encT decT lam .v4))) .v0 ρ_cr Q d gs aux rfl rfl hrel hinv
    let outCr := (hop2CrArmTier2E C K Dh encPt encT decT lam
      (.fst (.snd (hst2Base C K Dh encPt encT decT lam .v4))) .v0).eval ρ_cr
    rw [letE_eval]
    change OracleCompRel _
      (pure ((e2eSessionCodec ℓ Pt).rdec (.inr Q) outCr.1,
        ((s, (outCr.2, (auxV, chall))), sessV)))
      ((StateT.run (hop2Lift (corrR (configRefuseEarlyBobCorr decT encT) Q)) (gs, aux)) >>=
        fun r₂ => pure (r₂.1, (r₂.2, (tr, hw))))
    rw [← pure_bind outCr (fun r₁ => pure ((e2eSessionCodec ℓ Pt).rdec (.inr Q) r₁.1,
      ((s, (r₁.2, (auxV, chall))), sessV)))]
    exact OracleCompRel.bind hcr fun _ _ ⟨hr1, hauxEq, hd', hinv'⟩ =>
      .pureP ⟨hr1, ⟨rfl, hd', hauxEq ▸ haux, rfl⟩, hinv', rfl, htrInv, rfl, hhwLen⟩

private def hop2InitBridgeTrackImplLocal (k : ℕ) (sc : BitVec 256 × (BitVec 256 × BitVec 256)) :
    Hop2Comp Pt (Unit × ((GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt) ×
      KemFailSessionTrack C.F Bytes)) := do
  let b ← (liftM ($ᵗ Bool : ProbComp Bool) : Hop2Comp Pt Bool)
  let ck0 ← hop2Unif (Pt := Pt); let x ← hop2Unif (Pt := Pt)
  let alice ← hop2Unif (Pt := Pt); let pqr ← hop2Unif (Pt := Pt); let u1 ← hop2Unif (Pt := Pt)
  let ck1 := if k = 0 then sc.2.2 else u1
  let sessA := ((SessionState.new currentVersion (Pspqr).idA (Pspqr).idB 0
    ((Pspqr).spqr.init .a2b pqr)).addReceiverChain
      (KeyPair.generate (Pspqr).C x).publicKey ⟨ck0, 0⟩).setSenderChain
    (KeyPair.generate (Pspqr).C alice) ⟨ck1, 0⟩
  return ((), (({ st := fun Q => match Q with
      | .A => ⟨.A, sessA.setUnacknowledgedPreKeyMessage, 0, [0]⟩
      | .B => (Pspqr).initB ⟨0, ck0, x, alice, pqr⟩, b := b },
    { made := [((0, Dh.dh x (Dh.dh alice Dh.base)), ck1)],
      idx := fun Q => match Q with | .A => some 1 | .B => some 0,
      coins := fun Q => match Q with | .A => alice | .B => x }),
    (initKemFailTrack C.F pqr, [])))

private theorem hop2InitBodyTier2TrackC_rel (hinj : Function.Injective encT) (qAdv k : ℕ)
    (s : BitVec 256) (chall : BitVec 256 × BitVec 256) :
    OracleCompRel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ Hop2Tier2TrackSimRel C K encT s chall qAdv r₁.2 r₂.2)
      ((compCoinToPrf
        (hop2InitBodyTier2TrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k)).eval
        (.cons (s, chall) .nil))
      (hop2InitBridgeTrackImplLocal (ℓ := ℓ) (Pt := Pt) C K Dh idA idB k (s, chall)) := by
  dsimp only [hop2InitBodyTier2TrackC, hop2InitBridgeTrackImplLocal, compCoinToPrf]
  simp only [comp_eval_bind, comp_eval_ret, compCoinToPrf_eval_eq_liftM,
    drawBoolCoin_eval, draw256Coin_eval]
  change OracleCompRel _ _ ((liftM ($ᵗ Bool) : Hop2Comp Pt Bool) >>= _)
  refine OracleCompRel.bind_same _ _ _ fun b _ =>
    OracleCompRel.bind_same _ _ _ fun ck0 _ => OracleCompRel.bind_same _ _ _ fun x _ =>
    OracleCompRel.bind_same _ _ _ fun alice _ => OracleCompRel.bind_same _ _ _ fun pqr _ =>
    OracleCompRel.bind_same _ _ _ fun u1 _ => ?_
  let ck1 : BitVec 256 := if k = 0 then chall.2 else u1
  let I0 : Pt := Dh.dh x (Dh.dh alice Dh.base)
  let sessA := ((SessionState.new currentVersion (Pspqr).idA (Pspqr).idB 0
    ((Pspqr).spqr.init .a2b pqr)).addReceiverChain
      (KeyPair.generate (Pspqr).C x).publicKey ⟨ck0, 0⟩).setSenderChain
    (KeyPair.generate (Pspqr).C alice) ⟨ck1, 0⟩
  let stA : GhostState Bytes := ⟨.A, sessA.setUnacknowledgedPreKeyMessage, 0, [0]⟩
  let stB := (Pspqr).initB ⟨0, ck0, x, alice, pqr⟩
  let Γ6 := [BV256, BV256, BV256, BV256, BV256, .bool, .prod BV256 (hop2ChallTy ℓ Pt)]
  let ρ6 : Env Γ6 :=
    .cons u1 (.cons pqr (.cons alice (.cons x (.cons ck0 (.cons b (.cons (s, chall) .nil))))))
  have hck1Eval : (if k = 0 then (Expr.snd (.snd (.v6 (O := AOps)))) else .v0).eval ρ6 = ck1 := by
    dsimp only [ck1]; split_ifs <;> rfl
  let argE : Expr AOps Γ6 _ := .pair .v5 (.pair .v3 (.pair (.pair (sPureOp (.bv256Lit 0) .unit)
    (if k = 0 then (.snd (.snd .v6)) else .v0)) (.pair .v4 (.pair .v2 .v1))))
  let abE : Expr AOps Γ6 _ := .fst (.letE argE (wk1Expr (liftExpr (Pt := Pt) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB))))
  have habEval : abE.eval ρ6 = (stA, stB) := by
    dsimp only [abE]
    rw [show ∀ {Γ'} {a b : Ty ASig} (e : Expr AOps Γ' (.prod a b)) (ρ' : Env Γ'),
        (Expr.fst e).eval ρ' = (e.eval ρ').1 from fun _ _ => rfl, letE_eval,
      show argE.eval ρ6 = liftVal (Pt := Pt)
        (t := Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2InitArgT ℓ)
        (b, (x, ((0, ck1), (ck0, (alice, pqr))))) by simp only [argE, pair_eval, hck1Eval]; rfl,
      wk1Expr_eval]
    change ((liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam)
      (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)).eval
      (liftEnv (Pt := Pt) (.cons
        (t := Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2InitArgT ℓ)
        (b, (x, ((0, ck1), (ck0, (alice, pqr))))) .nil))).1 = (stA, stB)
    rw [liftExpr_eval, eval_hop2InitGsE2EE]; rfl
  have hgs0Eval : (Expr.letE abE (initGsTier2E (.fst .v0) (.snd .v0) .v6)).eval ρ6 =
      tier2GsEnc Pt (Tier2Gs.init stA stB b) := by
    rw [letE_eval, habEval, eval_initGsTier2E]; rfl
  have hi0Eval : (sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) .ptDh
      (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))).eval ρ6 = I0 := by
    rw [eval_sGroupOp, pair_eval, eval_sGroupOp, pair_eval, eval_sGroupOp]; rfl
  have hsessTr0 := initKemFailSessionTrackTier2E_eval (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) .v1 ρ6 pqr rfl
  change OracleCompRel _ (pure ((Expr.pair .unit _).eval ρ6)) _
  refine .pureP ⟨trivial,
    ⟨rfl, ⟨Tier2Gs.init stA stB b, hgs0Eval, tier2GsRel_init_pair stA stB b⟩,
      ⟨hop2TblRel_nil encT,
        by simpa only [stMkTier2, auxMkTier2, pair_eval, eval_hop2TblSetE, eval_hop2TblInitE,
          hi0Eval, hck1Eval, Expr.eval] using hop2TblRel_cons hinj (hop2TblRel_nil encT) 0 I0 ck1,
        rfl, rfl, rfl⟩, rfl⟩,
    fun Q => by
      cases Q with
      | A => exact partyReachInv_initA C K idA idB 0 ck0 ck1 x alice pqr
      | B => exact partyReachInv_initB C K (P := Pspqr) rfl ⟨0, ck0, x, alice, pqr⟩,
    congrArg Prod.fst hsessTr0, kemTrackTier2Inv_initSim C.F K pqr,
    congrArg Prod.snd hsessTr0, fun _ hwp => nomatch hwp⟩

private theorem hop2GameTier2TrackRed_eval (hinj : Function.Injective encT) (hℓ : ℓ < 10 ^ 6)
    (M : H2Mode) {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)}
    (hM : Hop2EvalSpec M stepOf) (q qep k : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : MakesAtMostQueries A q) :
    (hop2GameTier2TrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M qep k).eval
        (fun _ => A) (s, chall) =
      hop2GameTrackHalted Pspqr K ℓ Dh encT decT qep s ⟨k, chall, stepOf chall.1⟩ A := by
  let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
  let so : QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (StateT ((GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt) ×
        KemFailSessionTrack C.F Bytes) (Hop2Comp Pt)) :=
    fun q' => uncurryStateT (hop2ImplTrackHalted (ℓ := ℓ) Pspqr K Dh encT decT qep s hyb q')
  rw [eval_eq_simulateQ_of_rel
    (R := hop2GameTier2TrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M qep k)
    (Rel := Hop2Tier2TrackSimRel C K encT s chall)
    (initImpl := hop2InitBridgeTrackImplLocal (ℓ := ℓ) (Pt := Pt) C K Dh idA idB k)
    (so := so) (finishImpl := fun gat _ => (pure gat.1.2.bad : Hop2Comp Pt Bool))
    (qAdv := q) (x := (s, chall))
    (hinit := by
      dsimp only [hop2GameTier2TrackRed]; rw [hM.embedCoin_eq]
      exact hop2InitBodyTier2TrackC_rel C K Dh encPt encT decT idA idB lam hinj q k s chall)
    (hU := fun _ _ => by
      dsimp only [so, uncurryStateT, hop2ImplTrackHalted, extractPtPrfIface,
        _root_.ReductionDsl.atomicPrfIface]
      simp only [StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def]; rfl)
    (hstep := fun m sq stV gat hs =>
      hop2StepTier2TrackC_rel C K Dh encPt encT decT idA idB lam hinj hℓ M hM qep k m s chall
        sq stV gat hs)
    (hfin := fun _ _ _ ⟨⟨_, _, haux, _⟩, _⟩ => by
      dsimp only [hop2GameTier2TrackRed]
      rw [comp_eval_ret, eval_auxBadTier2 (haux := haux) (ha := rfl)])
    (hmono := fun _ h => h) (A := fun _ => A)
    (hb := fun _ => isQueryBoundP_of_makesAtMostQueries hA)]
  unfold hop2GameTrackHalted hop2InitBridgeTrackImplLocal; simp only [bind_assoc, pure_bind]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  dsimp only [so]
  rw [simulateQ_uncurryStateT_run (S₂ := KemFailSessionTrack C.F Bytes)
    (hop2ImplTrackHalted (ℓ := ℓ) Pspqr K Dh encT decT qep s hyb) A]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr fun ⟨⟨_, _, _⟩, _⟩ => rfl

/-- Exact `evalSpkSwapPrgHybrid` agreement of `spkHop2PrgProgHaltedTier2` under `Injective encT`. -/
theorem spkHop2PrgProgHaltedTier2_eval (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hinj : Function.Injective encT)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrgHybrid
        (spkHop2PrgProgHaltedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
      hop2PrgRedKTrackHalted
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
        K ℓ Dh encPt encT decT qep s k A := by
  funext chall
  have hk16 : k < 16 := Nat.lt_trans hk (by decide)
  dsimp only [evalSpkSwapPrgHybrid, hop2PrgRedKTrackHalted]
  simp only [spkHop2PrgProgHaltedTier2, hℓ, hk16, and_self, ↓reduceIte,
    spkHop2PrgProgHaltedTier2Real]
  let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let prfReal : QueryImpl (prfSpec Pt (BitVec 256)) ProbComp := fun I =>
    (pure ((extractPRF P.C.F encPt).tag chall.1 I) : ProbComp (BitVec 256))
  rw [eval_redCoinToPrf _ prfReal, redCoinToPrf_hop2GameTier2TrackRed_prgCoinMode,
    hop2GameTier2TrackRed_eval C K Dh encPt encT decT idA idB lam hinj hℓ
      (prgLiftedMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (prgLiftedMode_evalSpec (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      q qep k s chall A hA]
  rfl

theorem spkHop2PrgProgHaltedTier2_eval_of_dec (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hdec : ∀ T, decT (encT T) = some T)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrgHybrid
        (spkHop2PrgProgHaltedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
      hop2PrgRedKTrackHalted
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
        K ℓ Dh encPt encT decT qep s k A :=
  spkHop2PrgProgHaltedTier2_eval C K Dh encPt encT decT idA idB lam ℓ q qep k s A
    (fun a b h => Option.some.inj ((hdec a).symm.trans (h ▸ hdec b))) hk hA hℓ

/-- Exact `evalSpkSwapPrfHybrid` agreement of `spkHop2PrfProgHaltedTier2` under `Injective encT`. -/
theorem spkHop2PrfProgHaltedTier2_eval (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hinj : Function.Injective encT)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrfHybrid
        (spkHop2PrfProgHaltedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
      hop2PrfRedKTrackHalted
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
        K ℓ Dh encT decT qep s k A := by
  have hk16 : k < 16 := Nat.lt_trans hk (by decide)
  dsimp only [evalSpkSwapPrfHybrid]
  simp only [spkHop2PrfProgHaltedTier2, hℓ, hk16, and_self, ↓reduceIte]
  let RG := hop2GameTier2TrackRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
    (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qep k
  have hinit :
      (hop2InitPrfTier2TrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).eval
        (.cons s .nil) =
      (do let r ← hop2Unif (Pt := Pt); let c ← hop2Unif (Pt := Pt)
          RG.init.eval (.cons (s, (r, c)) .nil)) := by
    dsimp only [hop2InitPrfTier2TrackC, RG, hop2GameTier2TrackRed, prfOracleMode, compCoinToPrf]
    rw [compCoinToPrf_wk1Comp]
    simp only [comp_eval_bind, compCoinToPrf_eval_eq_liftM, draw256Coin_eval, wk1Comp_eval]; rfl
  dsimp only [CostedReduction.eval, spkHop2PrfProgHaltedTier2Real, RG,
    hop2GameTier2TrackRed] at hinit ⊢
  rw [hinit]; simp only [bind_assoc]; unfold hop2PrfRedKTrackHalted
  refine bind_congr fun r => bind_congr fun c => ?_
  exact hop2GameTier2TrackRed_eval C K Dh encPt encT decT idA idB lam hinj hℓ
    (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
    prfOracleMode_evalSpec q qep k s (r, c) A hA

theorem spkHop2PrfProgHaltedTier2_eval_of_dec (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hdec : ∀ T, decT (encT T) = some T)
    (hk : k < spkSwapHybridCount) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    evalSpkSwapPrfHybrid
        (spkHop2PrfProgHaltedTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
      hop2PrfRedKTrackHalted
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB)
        K ℓ Dh encT decT qep s k A :=
  spkHop2PrfProgHaltedTier2_eval C K Dh encPt encT decT idA idB lam ℓ q qep k s A
    (fun a b h => Option.some.inj ((hdec a).symm.trans (h ▸ hdec b))) hk hA hℓ

end Tier2TrackEval

end Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier2Eval
