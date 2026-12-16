/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2ArmsCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs
import Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize
import Computational.Proofs.E2E.Dsl.SmReachInvParty
public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.Tactics.RdslBoundTactic
import VCVio.EvalDist.EvalDistEq
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Tier-2 `CostedReduction` Witnesses for `hop2PrgRedK` and `hop2PrfRedK`

Constructs sub-quadratic `CostedReduction` witnesses `hop2PrgRedKTier2` and `hop2PrfRedKTier2`
replacing association-list scans in `SpkHop2RInDefs` with `Ty.tbl`-indexed tables, proving
`GRedBounded` at `spkTier2Budget q qep ℓ` and exact `.eval` agreement with the game-level hybrids.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SpkHop2Tier2Prog

open OracleSpec OracleComp
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (extractPRF expandPRG rootExpand padOrTruncatePlain)
open CryptoGames.Ratchet.LibsignalInst (ratchetKeyAdmissible)
open CryptoGames.SM (Pos GameState Record RecvResult MakesAtMostQueries samIfNec transmitR challR corrR
  transmitImpl challImpl inWindow partyEnc posEnc posTy isSomeE orE pGet pSet maxN posSender posEpoch posIdx sendsInE
  pair_eval orE_eval isSomeE_eval pGet_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey KeyPair SessionState SenderChain
  GhostState SignalMessage Params currentVersion maxForwardJumps maxReceiverChains maxMessageKeys
  rootCreateChain)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.SpqrV1Sync.SendTotal (topStateTight_init)
open CryptoVerification.LibsignalSession (GRedBounded)
open CryptoVerification.E2E (Bytes Hop2Aux Hop2Comp Hop2M Hop2Hyb Hop2Upd Hop2Out
  SpkSwapPrgHybridProg SpkSwapPrfHybridProg spkTier2Budget spkSwapHybridCount
  evalSpkSwapPrgHybrid evalSpkSwapPrfHybrid paramsIdsWithSpqr sessionSchemeU
  configRefuseEarlyBobCorr
  hop2Unif hop2Lazy hop2RecvHalf hop2SendHalf hop2DH hop2Recv hop2BadAt hop2Commit
  hop2Deliver hop2Inject hop2Lift hop2Impl hop2Game hop2PrgRedK hop2PrfRedK)
open CryptoVerification.E2E.Costed (e2eSig e2eOps gRedBounded_of_bounds)
open ReductionDsl (Ty Var Env Ops Expr Comp Iface CostedReduction bits bits_mono reductionSizeBudget atomicSig
  atomicSessionOps atomicSamplers coinOnlyIface extractPtPrfIface e2eSessionCodec smQT smRT BV256 BV512 PK PtT
  PlainT GhostStT B partyToBool recvResultEnc isGameQuery bind_congr_of_mem_support' handlerImpl)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drReceiveC)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv partyReachInv_initB
  partyReachInv_send partyReachInv_receive)
open Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize (drSendC_spqr_size_le drReceiveC_spqr_size_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest (atomicSessionOps_sizeHonest atomicSamplers_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (letE_eval comp_eval_ret
  comp_eval_bind comp_eval_bind_ret comp_eval_ite comp_eval_caseOpt comp_eval_caseSum
  isQueryBoundP_of_makesAtMostQueries bits_succ_le liftExpr_size_le
  liftCompEmpty_size_le renExpr_size wk1Expr_size wk1Comp_size dummyBoolSessionRed
  dummyBoolSessionRed_totalQueries dummyBoolSessionRed_size_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims emptyE2EIface liftCompEmpty
  liftVal liftEnv renExpr renExpr_cost renExpr_eval wk1Expr wk1Comp wk1Expr_cost wk1Comp_cost
  wk1Comp_queries wk1Expr_eval wk1Comp_eval liftExpr liftExpr_eval
  atomicDraw512 atomicDraw512_eval atomicDraw512_cost
  drSendAtomicC drSendAtomicC_eval_params drReceiveAtomicC drReceiveAtomicC_eval_params)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2ArmsCommon (partyToBool_eq_partyEnc
  partyReachInv_initA partyReachInv_accept eval_pGet_gsStTier2E eval_gsBTier2E eval_gsWinTier2E
  tier2InjGuard_eval tier2_gRedBounded_ite tier2CrArm_pure_rel tier2SendRecord_rel
  transmitR_run_liftM challR_run_liftM tier2SendOuter_rel tier2SafeChGate_rel)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Lift (OracleCompRel eval_eq_simulateQ_of_rel
  tier2PureOp tier2PtEncOp tier2CurveOp eval_tier2CurveOp cost_tier2CurveOp)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys (chunk64NatE packChunksVar0E ptKeyE spkWireKeyE
  size_spkWireKeyE_of_lt)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingPure (Tier2Gs Tier2GsRel)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingProofs (Hop2TblRel
  hop2TblGet hop2TblSet hop2TblRel_nil hop2TblRel_cons
  tier2GsRel_init_pair tier2GsRel_record_preserves tier2GsRel_accept_preserves)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingBase (tier2SmRenc
  e2eSessionCodec_rdec_tier2SmRenc tier2SmRWireE tier2SmRRecvE tier2SmRCorrE
  tier2RecvRejE tier2RecvAccE eval_tier2RecvRejE eval_tier2RecvAccE eval_tier2SmRWireE
  eval_tier2SmRRecvE eval_tier2SmRCorrE tbl1GetE tbl1SetE posTblGetE posTblSetE
  tier2RecTy tier2RecEnc tier2RecPos tier2RecCt tier2RecMk eval_tier2RecPos eval_tier2RecMk
  tier2GsTy tier2GsEnc gsStTier2E gsBTier2E gsWinTier2E gsEpochTier2E gsIdxTier2E gsTLTier2E gsMaxAccTier2E
  gsNextIdTier2E gsHeadTblTier2E gsNodeRecTier2E gsNodeKeyTier2E gsNodePrevTier2E gsNodeNextTier2E gsPosNodeTier2E
  gsChallTblTier2E gsChallCountTier2E gsCompTblTier2E gsUncompCountTier2E initGsTier2E setWinTier2E safeChTier2E
  safeInjTier2E leakTier2E epMgmtTier2E gsChallTier2E gsCompTier2E trivialTier2E corrAllowedTier2E
  afterCorrAllowedTier2E inWindowTier2E sendOKTier2E corrOKTier2E
  eval_initGsTier2E eval_setWinTier2E eval_safeChTier2E eval_safeInjTier2E eval_epMgmtTier2E
  eval_gsChallTier2E eval_trivialTier2E eval_corrAllowedTier2E eval_afterCorrAllowedTier2E
  eval_inWindowTier2E eval_sendOKTier2E eval_corrOKTier2E
  cost_tier2RecvRejE cost_tier2RecvAccE
  cost_tier2SmRWireE cost_tier2SmRRecvE cost_tier2SmRCorrE cost_tier2RecMk cost_initGsTier2E cost_setWinTier2E
  cost_safeChTier2E cost_safeInjTier2E cost_epMgmtTier2E cost_gsChallTier2E cost_trivialTier2E
  cost_corrAllowedTier2E cost_afterCorrAllowedTier2E cost_inWindowTier2E cost_sendOKTier2E cost_corrOKTier2E)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping (deleteCiphertextTier2E acceptCiphertextTier2E
  inTransitTier2E recordCiphertextTier2E hop2TblTy hop2TblInitE hop2TblGetE hop2TblSetE
  eval_acceptCiphertextTier2E eval_inTransitTier2E eval_recordCiphertextTier2E
  eval_hop2TblInitE eval_hop2TblGetE eval_hop2TblSetE
  cost_acceptCiphertextTier2E cost_inTransitTier2E cost_recordCiphertextTier2E
  cost_hop2TblInitE cost_hop2TblGetE cost_hop2TblSetE
  sessionSchemeU_send_wire_length_le spk_totalCost_le_spkTier2Budget)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (env_get_zero env_get_succ fst_eval snd_eval
  compCoinToPrf cost_compCoinToPrf size_compCoinToPrf compCoinToPrf_wk1Comp compCoinToPrf_eval_eq_liftM
  coinOnlyIface_liftP redCoinToPrf eval_redCoinToPrf
  queries_compCoinToPrf_zero queries_coinOnly_zero Hop2Mode Hop2EvalSpec
  prgCoinMode prgLiftedMode prfOracleMode prgLiftedMode_evalSpec prfOracleMode_evalSpec
  drawBoolCoin drawBoolCoin_cost drawBoolCoin_size drawBoolCoin_eval
  draw256Coin draw256Coin_cost draw256Coin_size draw256Coin_eval
  sPureOp sGroupOp eval_sPureOp eval_sGroupOp cost_sPureOp cost_sGroupOp
  size_sPureOp size_sGroupOp hop2ChallTy hop2EntryTy hop2UpdTy hop2SendHalfResTy hop2OutTy
  hop2UpdEnc hop2OutEnc hop2DecryptOut hop2FinishNoneOut pSetLocal
  liftExpr_cost_exact drSendAtomicC_cost_exact drReceiveAtomicC_cost_exact
  dhTargetPtAtomicE eval_dhTargetPtAtomicE cost_dhTargetPtAtomicE size_dhTargetPtAtomicE
  finishHop2DHAtomicC finishHop2DHAtomicC_eval_and_inv queries_finishHop2DHAtomicC
  cost_finishHop2DHAtomicC cost_finishHop2DHAtomicC_tight size_finishHop2DHAtomicC
  hop2SendHalfSomeC hop2SendHalfSomeC_eval queries_hop2SendHalfSomeC
  cost_hop2SendHalfSomeC size_hop2SendHalfSomeC
  hop2InitGsE2EE eval_hop2InitGsE2EE cost_hop2InitGsE2EE size_hop2InitGsE2EE
  noKemKeyGenExpr_hop2InitGsE2EE
  hasSenderChainE2EE eval_hasSenderChainE2EE cost_hasSenderChainE2EE size_hasSenderChainE2EE
  noKemKeyGenExpr_hasSenderChainE2EE
  needsDHE2EE eval_needsDHE2EE cost_needsDHE2EE size_needsDHE2EE noKemKeyGenExpr_needsDHE2EE
  sendHalfRealE2EE eval_sendHalfRealE2EE cost_sendHalfRealE2EE size_sendHalfRealE2EE
  noKemKeyGenExpr_sendHalfRealE2EE
  hop2BadAtE2EE eval_hop2BadAtE2EE cost_hop2BadAtE2EE size_hop2BadAtE2EE noKemKeyGenExpr_hop2BadAtE2EE
  hop2InitImpl)

/-! ## Table-backed `Hop2Aux` state and hooked receive -/

section Hop2Tier2Ops

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "HMode" =>
  Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "liftE" =>
  liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

@[expose] def draw512Coin {Γ : List (Ty ASig)} : Comp AOps (coinOnlyIface ℓ Pt) Γ BV512 :=
  atomicDraw512 (O := AOps) (I := coinOnlyIface ℓ Pt) rfl

@[expose] def tier2SamIfNec512C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (optR : Expr AOps Γ (.opt BV512)) :
    Comp AOps I Γ (.prod BV512 .bool) :=
  .caseOpt optR (.bind (M.embedCoin draw512Coin) (.ret (.pair .v0 (.bool false)))) (.ret (.pair .v0 (.bool true)))

/-- Encoded `Hop2Aux Pt` state using `hop2TblTy ℓ Pt` tables for `lazy` and `made`. -/
@[expose, reducible] def hop2Tier2AuxTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (hop2TblTy ℓ Pt) (.prod (hop2TblTy ℓ Pt) (.prod (.prod (.opt .nat) (.opt .nat)) (.prod (.prod BV256 BV256) .bool)))

@[expose, reducible] def hop2RecvResTier2Ty (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (hop2OutTy ℓ Pt) (hop2Tier2AuxTy ℓ Pt)

/-- Encoded Tier-2 reduction state `(s, (gsTier2, (auxTier2, chall)))`. -/
@[expose, reducible] def hop2Tier2FullStTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod BV256 (.prod (tier2GsTy ℓ Pt) (.prod (hop2Tier2AuxTy ℓ Pt) (hop2ChallTy ℓ Pt)))

/-- Relational coupling between `Hop2Aux Pt` and its `hop2Tier2AuxTy ℓ Pt` table state. -/
structure Hop2AuxTier2Rel (encT : Pt → PublicKey) (aux : Hop2Aux Pt)
    (dAux : (hop2Tier2AuxTy ℓ Pt).denote) : Prop where
  h_lazy : Hop2TblRel encT aux.lazy dAux.1
  h_made : Hop2TblRel encT aux.made dAux.2.1
  h_idx : (aux.idx .A, aux.idx .B) = dAux.2.2.1
  h_coins : (aux.coins .A, aux.coins .B) = dAux.2.2.2.1
  h_bad : aux.bad = dAux.2.2.2.2

/-- Relational coupling on the full Tier-2 reduction state. -/
@[expose] def Hop2FullTier2Rel (encT : Pt → PublicKey) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (ga : GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt)
    (stV : (hop2Tier2FullStTy ℓ Pt).denote) : Prop :=
  stV.1 = s ∧ (∃ d : Tier2Gs ℓ, stV.2.1 = tier2GsEnc Pt d ∧ Tier2GsRel ℓ ga.1 d) ∧
  Hop2AuxTier2Rel (ℓ := ℓ) encT ga.2 stV.2.2.1 ∧ stV.2.2.2 = chall

@[expose] def auxLazyTier2 {Γ : List (Ty ASig)} (a : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) : Expr AOps Γ (hop2TblTy ℓ Pt) := .fst a
@[expose] def auxMadeTier2 {Γ : List (Ty ASig)} (a : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) : Expr AOps Γ (hop2TblTy ℓ Pt) := .fst (.snd a)
@[expose] def auxIdxTier2 {Γ : List (Ty ASig)} (a : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) : Expr AOps Γ (.prod (.opt .nat) (.opt .nat)) := .fst (.snd (.snd a))
@[expose] def auxCoinsTier2 {Γ : List (Ty ASig)} (a : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) : Expr AOps Γ (.prod BV256 BV256) := .fst (.snd (.snd (.snd a)))
@[expose] def auxBadTier2 {Γ : List (Ty ASig)} (a : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) : Expr AOps Γ .bool := .snd (.snd (.snd (.snd a)))

@[expose] def auxMkTier2 {Γ : List (Ty ASig)} (lazy made : Expr AOps Γ (hop2TblTy ℓ Pt))
    (idx : Expr AOps Γ (.prod (.opt .nat) (.opt .nat))) (coins : Expr AOps Γ (.prod BV256 BV256))
    (bad : Expr AOps Γ .bool) : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt) :=
  .pair lazy (.pair made (.pair idx (.pair coins bad)))

@[expose] def auxSetBadTier2 {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (badE : Expr AOps Γ .bool) : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt) :=
  .letE (.pair auxE badE)
    (auxMkTier2 (auxLazyTier2 (.fst .v0)) (auxMadeTier2 (.fst .v0))
      (auxIdxTier2 (.fst .v0)) (auxCoinsTier2 (.fst .v0)) (.snd .v0))

@[expose] def hop2CommitTier2E {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (qE : Expr AOps Γ .bool) (updOptE : Expr AOps Γ (.opt (hop2UpdTy ℓ Pt))) :
    Expr AOps Γ (hop2Tier2AuxTy ℓ Pt) :=
  .letE (.pair auxE (.pair qE updOptE))
    (.caseOpt (.snd (.snd .v0)) (.fst .v0)
      (let u : Expr AOps _ (hop2UpdTy ℓ Pt) := .v0
       let aux1 : Expr AOps _ (hop2Tier2AuxTy ℓ Pt) := .fst .v1
       let q1 : Expr AOps _ .bool := .fst (.snd .v1)
       let made' : Expr AOps _ (hop2TblTy ℓ Pt) :=
         .caseOpt (.snd (.snd u)) (auxMadeTier2 aux1)
           (hop2TblSetE (auxMadeTier2 (.fst .v2)) (.fst (.fst .v0)) (.snd (.fst .v0)) (.snd .v0))
       auxMkTier2 (auxLazyTier2 aux1) made' (pSetLocal (auxIdxTier2 aux1) q1 (.fst u))
         (pSetLocal (auxCoinsTier2 aux1) q1 (.fst (.snd u))) (auxBadTier2 aux1)))

@[expose] def hop2FinishNoneTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rkME ckRE : Expr AOps Γ BV256)
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) : Comp AOps I Γ (hop2RecvResTier2Ty ℓ Pt) :=
  let sendRealOptE : Expr AOps Γ (.opt (.prod BV256 BV256)) :=
    .letE (.pair rkME (.pair srkE rcE))
      (wk1Expr (liftE (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
  .bind (.ret (.pair sendRealOptE (.pair gE (.pair srkE (.pair cE (.pair rcE (.pair ckRE auxE)))))))
    (.caseOpt (.fst .v0) (.ret (.pair .none (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))
      (let p1 : Expr AOps _ _ := .snd .v1
       let rc1 : Expr AOps _ BV256 := .fst (.snd (.snd (.snd p1)))
       .bind (finishHop2DHAtomicC M (.fst p1) (.fst (.snd p1)) (.fst (.snd (.snd p1))) rc1
           (.fst .v0) (.fst (.snd (.snd (.snd (.snd p1))))) (.snd .v0) (.pair .none (.pair rc1 .none)))
         (.ret (.pair .v0 (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))))

@[expose] def hop2LazyTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    Comp AOps I Γ (.prod BV256 (hop2Tier2AuxTy ℓ Pt)) :=
  .bind (.ret (.pair auxE (.pair tE qE)))
    (.caseOpt (hop2TblGetE (auxLazyTier2 (.fst .v0)) (.fst (.snd .v0)) (.snd (.snd .v0)))
      (.bind (M.embedCoin draw256Coin)
        (let aux1 : Expr AOps _ (hop2Tier2AuxTy ℓ Pt) := .fst .v1
         let lazy' := hop2TblSetE (auxLazyTier2 aux1) (.fst (.snd .v1)) (.snd (.snd .v1)) .v0
         .ret (.pair .v0 (auxMkTier2 lazy' (auxMadeTier2 aux1) (auxIdxTier2 aux1)
           (auxCoinsTier2 aux1) (auxBadTier2 aux1)))))
      (.ret (.pair .v0 (.fst .v1))))

@[expose] def hop2DHTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256)
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32))
    (rcE : Expr AOps Γ BV256) : Comp AOps I Γ (hop2RecvResTier2Ty ℓ Pt) :=
  let hasScE : Expr AOps Γ .bool :=
    .letE gE (wk1Expr (liftE (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
  .bind (.ret (.pair (dhTargetPtAtomicE srkE) (.pair hasScE
      (.pair challE (.pair auxE (.pair tE (.pair coinsE (.pair gE (.pair srkE (.pair cE rcE))))))))))
    (.caseOpt (.fst .v0) (.ret (.pair .none (.fst (.snd (.snd (.snd .v0))))))
      (.ite (.fst (.snd .v1))
        (let p1 : Expr AOps _ _ := .snd (.snd .v1)
         let aux1 : Expr AOps _ (hop2Tier2AuxTy ℓ Pt) := .fst (.snd p1)
         let t1 : Expr AOps _ .nat := .fst (.snd (.snd p1))
         let qPt : Expr AOps _ PtT := sGroupOp .ptDh (.pair (.fst (.snd (.snd (.snd p1)))) .v0)
         .ite (sGroupOp .ptIsZero qPt) (.ret (.pair .none aux1))
           (.ite (.lt t1 (.nat (k + 1)))
             (.caseOpt (hop2TblGetE (auxMadeTier2 aux1) t1 qPt)
               (.bind (hop2LazyTier2C M aux1 t1 qPt)
                 (.bind (.ret (sGroupOp .rootExpandPrg (.fst .v0)))
                   (let r3 := .snd (.snd (.snd (.snd (.snd (.snd .v3)))))
                    hop2FinishNoneTier2C M (.fst r3) (.fst (.snd r3)) (.fst (.snd (.snd r3)))
                      (.snd (.snd (.snd r3))) (.fst .v0) (.snd .v0) (.snd .v1))))
               (.bind
                 (let p2 := .snd (.snd .v2)
                  hop2SendHalfSomeC M k (.fst p2) (.add (.fst (.snd (.snd p2))) (.nat 1))
                    (sGroupOp .ptDh (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd p2))))))) .v1)))
                 (.caseOpt .v0 (.ret (.pair .none (.fst (.snd (.snd (.snd .v3))))))
                   (let r4 := .snd (.snd (.snd (.snd (.snd (.snd .v4)))))
                    let rc4 : Expr AOps _ BV256 := .snd (.snd (.snd r4))
                    let upd4 : Expr AOps _ (hop2UpdTy ℓ Pt) :=
                      .pair (.fst .v0) (.pair rc4 (.snd (.snd (.snd .v0))))
                    .bind (finishHop2DHAtomicC M (.fst r4) (.fst (.snd r4)) (.fst (.snd (.snd r4)))
                        rc4 (.fst (.snd .v0)) .v2 (.fst (.snd (.snd .v0))) upd4)
                      (.ret (.pair .v0 (.fst (.snd (.snd (.snd .v5))))))))))
             (.bind (M.stepC (.fst (.fst p1)) qPt)
               (.bind (.ret (sGroupOp .rootExpandPrg .v0))
                 (let p3 := .snd (.snd .v3)
                  let r3 := .snd (.snd (.snd (.snd p3)))
                  hop2FinishNoneTier2C M (.fst r3) (.fst (.snd r3)) (.fst (.snd (.snd r3)))
                    (.snd (.snd (.snd r3))) (.fst .v0) (.snd .v0) (.fst (.snd p3)))))))
        (.ret (.pair .none (.fst (.snd (.snd (.snd .v1))))))))

/-- Tier-2 hooked receive `hop2Recv` computation over `atomicSessionOps`. -/
@[expose] def hop2RecvTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) : Comp AOps I Γ (hop2RecvResTier2Ty ℓ Pt) :=
  let realRecvC : ∀ {Δ : List (Ty ASig)}, Expr AOps Δ GhostStT → Expr AOps Δ (B 32) →
      Expr AOps Δ BV256 → Expr AOps Δ (hop2Tier2AuxTy ℓ Pt) → Comp AOps I Δ (hop2RecvResTier2Ty ℓ Pt) :=
    fun g1 c1 rc1 aux1 =>
      .bind (.ret (.pair aux1 .unit))
        (.bind (M.embedCoin (drReceiveAtomicC (coinOnlyIface ℓ Pt)
            (.pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1)))))
          (.caseOpt .v0 (.ret (.pair .none (.fst .v1))) (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2)))))
  .bind (.ret (.pair challE (.pair auxE (.pair gE (.pair cE rcE)))))
    (.caseOpt (sPureOp .signalMsgParse (.fst (.snd (.snd (.snd .v0)))))
      (.ret (.pair .none (.fst (.snd .v0))))
      (let aux1 := .fst (.snd .v1)
       let g1 := .fst (.snd (.snd .v1))
       .caseOpt (pGet (auxIdxTier2 aux1) (.fst (sPureOp .ghostStateSplit g1)))
         (realRecvC g1 (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd .v1)))) aux1)
         (let aux2 := .fst (.snd .v2)
          let g2 := .fst (.snd (.snd .v2))
          let c2 := .fst (.snd (.snd (.snd .v2)))
          let rc2 := .snd (.snd (.snd (.snd .v2)))
          let srk2 := .fst (.snd (.fst .v1))
          let needsDh2 : Expr AOps _ .bool :=
            .letE (.pair g2 srk2) (wk1Expr (liftE (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
          .ite needsDh2
            (hop2DHTier2C M k (.fst .v2) aux2 .v0
              (pGet (auxCoinsTier2 aux2) (.fst (sPureOp .ghostStateSplit g2))) g2 srk2 c2 rc2)
            (realRecvC g2 c2 rc2 aux2))))

theorem cost_auxSetBadTier2 {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (badE : Expr AOps Γ .bool) :
    (auxSetBadTier2 auxE badE).cost ≤ auxE.cost + badE.cost + 26 := by rdsl_ub!

theorem cost_hop2CommitTier2E {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (qE : Expr AOps Γ .bool) (updOptE : Expr AOps Γ (.opt (hop2UpdTy ℓ Pt))) :
    (hop2CommitTier2E auxE qE updOptE).cost ≤ auxE.cost + qE.cost + updOptE.cost + 1650 := by
  rdsl_ub! keeping [hop2TblSetE]
    using [cost_hop2TblSetE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)]

private theorem queries_hop2FinishNoneTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rkME ckRE : Expr AOps Γ BV256) (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) :
    (hop2FinishNoneTier2C M gE srkE cE rcE rkME ckRE auxE).queries M.wq (fun _ => 0) = 0 := by
  simp [hop2FinishNoneTier2C, Comp.queries, queries_finishHop2DHAtomicC]

private theorem cost_hop2FinishNoneTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rkME ckRE : Expr AOps Γ BV256) (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) :
    (hop2FinishNoneTier2C M gE srkE cE rcE rkME ckRE auxE).cost ≤
      gE.cost + 2 * srkE.cost + cE.cost + 2 * rcE.cost + rkME.cost + ckRE.cost + auxE.cost +
        5104015 + 8 * (ℓ / 32 + 1) + 1000 := by
  have hsr1 := liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) _ (noKemKeyGenExpr_sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hsr2 := cost_sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
  rdsl_ub! keeping [wk1Expr, liftExpr, finishHop2DHAtomicC]
    using [wk1Expr_cost, hsr1, hsr2, cost_finishHop2DHAtomicC_tight M]

private theorem queries_hop2LazyTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    (hop2LazyTier2C M auxE tE qE).queries M.wq (fun _ => 0) = 0 := by
  simp [hop2LazyTier2C, Comp.queries, M.embedCoin_queries]

private theorem cost_hop2LazyTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    (hop2LazyTier2C M auxE tE qE).cost ≤ auxE.cost + tE.cost + qE.cost + 2950 := by
  rdsl_ub! keeping [hop2TblGetE, hop2TblSetE, Hop2Mode.embedCoin, draw256Coin]
    using [Hop2Mode.embedCoin_cost M, draw256Coin_cost,
      cost_hop2TblGetE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      cost_hop2TblSetE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)]

private theorem queries_hop2DHTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2DHTier2C M k challE auxE tE coinsE gE srkE cE rcE).queries M.wq (fun _ => 0) ≤ M.qStep := by
  let t0 : Ty ASig := .prod (.opt PtT) (.prod .bool (.prod (hop2ChallTy ℓ Pt) (.prod (hop2Tier2AuxTy ℓ Pt)
    (.prod .nat (.prod BV256 (.prod GhostStT (.prod PK (.prod (B 32) BV256))))))))
  have hsh := queries_hop2SendHalfSomeC M k (Γ := [BV256, PtT, t0] ++ Γ) (.fst (.snd (.snd .v2)))
    (.add (.fst (.snd (.snd (.snd (.snd .v2))))) (.nat 1))
    (sGroupOp .ptDh (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))) .v1))
  have hst := M.stepC_queries (Γ := [PtT, t0] ++ Γ) (.fst (.fst (.snd (.snd .v1))))
    (sGroupOp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0))
  simp only [hop2DHTier2C, Comp.queries, queries_hop2LazyTier2C, queries_hop2FinishNoneTier2C,
    queries_finishHop2DHAtomicC]; omega

private theorem cost_hop2DHTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2DHTier2C M k challE auxE tE coinsE gE srkE cE rcE).cost ≤
      challE.cost + auxE.cost + tE.cost + coinsE.cost + 2 * gE.cost + 2 * srkE.cost +
        cE.cost + rcE.cost + 5104015 + 8 * (ℓ / 32 + 1) + 3 * bits k + 7200 := by
  have hsc1 := liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) _ (noKemKeyGenExpr_hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hsc2 := cost_hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
  have hbkp1 : bits (k + 1) ≤ bits k + 1 := bits_succ_le k
  rdsl_ub! keeping [wk1Expr, liftExpr, dhTargetPtAtomicE, hop2TblGetE, hop2LazyTier2C, hop2FinishNoneTier2C,
      hop2SendHalfSomeC, finishHop2DHAtomicC, Hop2Mode.stepC, sGroupOp]
    using [wk1Expr_cost, hsc1, hsc2, hbkp1, cost_sGroupOp,
      cost_dhTargetPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      cost_hop2TblGetE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      cost_hop2LazyTier2C M, cost_hop2FinishNoneTier2C M, cost_hop2SendHalfSomeC M k,
      cost_finishHop2DHAtomicC_tight M, Hop2Mode.stepC_cost M]

theorem queries_hop2RecvTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2RecvTier2C M k challE auxE gE cE rcE).queries M.wq (fun _ => 0) ≤ M.qStep := by
  let t0 : Ty ASig := .prod (hop2ChallTy ℓ Pt) (.prod (hop2Tier2AuxTy ℓ Pt) (.prod GhostStT (.prod (B 32) BV256)))
  have hdh := queries_hop2DHTier2C M k (Γ := [.nat, ReductionDsl.signalParsedT, t0] ++ Γ) (.fst .v2) (.fst (.snd .v2)) .v0
    (pGet (auxCoinsTier2 (.fst (.snd .v2))) (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v2))))))
    (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1))) (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2))))
  simp only [hop2RecvTier2C, Comp.queries, M.embedCoin_queries]; omega

theorem cost_hop2RecvTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2RecvTier2C M k challE auxE gE cE rcE).cost ≤
      challE.cost + auxE.cost + gE.cost + cE.cost + rcE.cost + 5104015 + 10 * (ℓ / 32 + 1) + 3 * bits k + 7700 := by
  have hnd1 := liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) _ (noKemKeyGenExpr_needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hnd2 := cost_needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
  rdsl_ub! keeping [wk1Expr, renExpr, liftExpr, Hop2Mode.embedCoin, drReceiveAtomicC, hop2DHTier2C, sPureOp]
    using [wk1Expr_cost, renExpr_cost, hnd1, hnd2, Hop2Mode.embedCoin_cost M, cost_sPureOp, cost_hop2DHTier2C M k,
      drReceiveAtomicC_cost_exact (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt)]

end Hop2Tier2Ops

/-! ## Tier-2 step handlers and reductions -/

section Hop2Tier2Reductions

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "HMode" =>
  Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "liftE" =>
  liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "smSpec" => CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes

@[expose] def stSTier2 {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2Tier2FullStTy ℓ Pt)) : Expr AOps Γ BV256 := .fst e
@[expose] def stGsTier2 {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2Tier2FullStTy ℓ Pt)) : Expr AOps Γ (tier2GsTy ℓ Pt) := .fst (.snd e)
@[expose] def stAuxTier2 {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2Tier2FullStTy ℓ Pt)) : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt) := .fst (.snd (.snd e))
@[expose] def stChallTier2 {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2Tier2FullStTy ℓ Pt)) : Expr AOps Γ (hop2ChallTy ℓ Pt) := .snd (.snd (.snd e))

@[expose] def stMkTier2 {Γ : List (Ty ASig)} (sE : Expr AOps Γ BV256) (gsE : Expr AOps Γ (tier2GsTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) :
    Expr AOps Γ (hop2Tier2FullStTy ℓ Pt) := .pair sE (.pair gsE (.pair auxE challE))

local notation "stS" => stSTier2 C K Dh encPt encT decT lam
local notation "stGs" => stGsTier2 C K Dh encPt encT decT lam
local notation "stAux" => stAuxTier2 C K Dh encPt encT decT lam
local notation "stChall" => stChallTier2 C K Dh encPt encT decT lam
local notation "stMk" => stMkTier2 C K Dh encPt encT decT lam

@[expose] def hop2TrArmTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep : ℕ) {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt))
    (trArg : Expr AOps Γ (.prod .bool (.prod PlainT (.opt BV512)))) :
    Comp AOps I Γ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (tier2GsTy ℓ Pt)) :=
  .bind (.ret (.pair gsE trArg))
    (.ite (orE (.not (sendOKTier2E (.fst .v0) (.fst (.snd .v0)))) (gsWinTier2E (.fst .v0)))
      (.ret (.pair (tier2SmRWireE .none) (.fst .v0)))
      (.bind (tier2SamIfNec512C M (.snd (.snd (.snd .v0))))
        (.caseOpt (epMgmtTier2E 3 qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0))
          (.ret (.pair (tier2SmRWireE .none) (.fst .v1)))
          (.bind (M.embedCoin (drSendAtomicC (coinOnlyIface ℓ Pt)
              (.pair (pGet (gsStTier2E .v0) (.fst (.snd .v2))) (.pair (.fst (.snd (.snd .v2))) (.fst .v1)))))
            (let p3 := .fst (.snd .v3)
             let posE := .pair p3 (.pair (pGet (gsEpochTier2E .v1) p3) (.add (pGet (gsIdxTier2E .v1) p3) (.nat 1)))
             let recE := tier2RecMk posE (.fst (.snd (.snd .v3))) (.snd .v0)
             .ret (.pair (tier2SmRWireE (.some (.snd .v0)))
               (recordCiphertextTier2E 3 .v1 p3 (.fst .v0) recE (.bool false))))))))

@[expose] def hop2ChArmTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep : ℕ) {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt))
    (chArg : Expr AOps Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) :
    Comp AOps I Γ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (tier2GsTy ℓ Pt)) :=
  .bind (.ret (.pair gsE chArg))
    (.ite (orE (.not (sendOKTier2E (.fst .v0) (.fst (.snd .v0)))) (gsWinTier2E (.fst .v0)))
      (.ret (.pair (tier2SmRWireE .none) (.fst .v0)))
      (.bind (tier2SamIfNec512C M (.snd (.snd (.snd (.snd .v0)))))
        (.caseOpt (epMgmtTier2E 3 qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0))
          (.ret (.pair (tier2SmRWireE .none) (.fst .v1)))
          (.ite (.not (safeChTier2E 3 .v0 (.fst (.snd .v2))))
            (.ret (.pair (tier2SmRWireE .none) (.fst .v2)))
            (let mCh2 := .ite (gsBTier2E (.fst .v2)) (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))
             .bind (M.embedCoin (drSendAtomicC (coinOnlyIface ℓ Pt)
                 (.pair (pGet (gsStTier2E .v0) (.fst (.snd .v2))) (.pair mCh2 (.fst .v1)))))
               (let p3 := .fst (.snd .v3)
                let mCh3 := .ite (gsBTier2E (.fst .v3)) (.fst (.snd (.snd (.snd .v3)))) (.fst (.snd (.snd .v3)))
                let posE := .pair p3 (.pair (pGet (gsEpochTier2E .v1) p3) (.add (pGet (gsIdxTier2E .v1) p3) (.nat 1)))
                .ret (.pair (tier2SmRWireE (.some (.snd .v0)))
                  (recordCiphertextTier2E 3 .v1 p3 (.fst .v0) (tier2RecMk posE mCh3 (.snd .v0)) (.bool true)))))))))

@[expose] def hop2CrArmTier2E {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt)) (crArg : Expr AOps Γ .bool) :
    Expr AOps Γ (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (tier2GsTy ℓ Pt)) :=
  .letE (.pair gsE crArg)
    (let gs0 := .fst .v0; let p0 := .snd .v0
     .ite (orE (gsWinTier2E gs0) (orE (.not (corrAllowedTier2E gs0 p0)) (orE (inWindowTier2E gs0 p0) (.not (corrOKTier2E gs0 p0)))))
       (.pair (tier2SmRCorrE .none) gs0)
       (.pair (tier2SmRCorrE (.some (pGet (gsStTier2E gs0) p0))) (afterCorrAllowedTier2E gs0 p0)))

@[expose] def hop2DlArmTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (k : ℕ) : Comp AOps I [.prod (hop2Tier2FullStTy ℓ Pt) (.prod .bool (B 32))]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (hop2Tier2FullStTy ℓ Pt)) :=
  let gs0 := stGs (.fst .v0)
  .ite (gsWinTier2E gs0) (.ret (.pair (tier2SmRRecvE .none) (.fst .v0)))
    (.caseOpt (inTransitTier2E gs0 (.not (.fst (.snd .v0))) (.snd (.snd .v0)))
      (.ret (.pair (tier2SmRRecvE .none) (.fst .v0)))
      (.bind (M.embedCoin draw256Coin)
        (.bind (hop2RecvTier2C M k (stChall (.fst .v2)) (stAux (.fst .v2))
            (pGet (gsStTier2E (stGs (.fst .v2))) (.fst (.snd .v2))) (.snd (.snd .v2)) .v0)
          (.caseOpt (.fst .v0)
            (.ret (.pair (tier2SmRRecvE (.some tier2RecvRejE))
              (stMk (stS (.fst .v3)) (stGs (.fst .v3)) (.snd .v0) (stChall (.fst .v3)))))
            (let quad := .fst .v0
             let rPos := tier2RecPos .v3
             let full4 := .fst .v4; let p4 := .fst (.snd .v4); let gs4 := stGs full4
             let mOut := .ite (gsChallTier2E gs4 rPos) .none (.some (.snd (.snd (.snd quad))))
             let badAtB := .letE (.pair (stS full4) (.pair (pGet (gsStTier2E gs4) p4) (.snd (.snd .v4))))
               (wk1Expr (liftE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
             let aux' := auxSetBadTier2 (hop2CommitTier2E (.snd .v1) p4 (.snd .v0)) (orE (auxBadTier2 (.snd .v1)) badAtB)
             .ret (.pair (tier2SmRRecvE (.some (tier2RecvAccE (.fst (.snd quad)) (.fst (.snd (.snd quad))) mOut)))
               (stMk (stS full4) (acceptCiphertextTier2E gs4 p4 (.fst quad) rPos) aux' (stChall full4))))))))

@[expose] def hop2IjArmTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep k : ℕ) : Comp AOps I [.prod (hop2Tier2FullStTy ℓ Pt) (.prod .bool (B 32))]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (hop2Tier2FullStTy ℓ Pt)) :=
  let full0 := .fst .v0; let gs0 := stGs full0; let p0 := .fst (.snd .v0); let c0 := .snd (.snd .v0)
  let refuseCond := orE (gsWinTier2E gs0) (orE (isSomeE (inTransitTier2E gs0 (.not p0) c0))
    (orE (.not (safeInjTier2E 3 gs0)) (.not (tier2CurveOp .checkRatchetKeyOnCurve c0))))
  .ite refuseCond (.ret (.pair (tier2SmRRecvE .none) full0))
    (.bind (M.embedCoin draw256Coin)
      (.bind (hop2RecvTier2C M k (stChall (.fst .v1)) (stAux (.fst .v1))
          (pGet (gsStTier2E (stGs (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd .v1)) .v0)
        (.caseOpt (.fst .v0)
          (.ret (.pair (tier2SmRRecvE (.some tier2RecvRejE))
            (stMk (stS (.fst .v2)) (stGs (.fst .v2)) (.snd .v0) (stChall (.fst .v2)))))
          (let quad := .fst .v0; let t' := .fst (.snd quad); let i' := .fst (.snd (.snd quad))
           let full3 := .fst .v3; let p3 := .fst (.snd .v3); let gs3 := stGs full3
           let badAtB := .letE (.pair (stS full3) (.pair (pGet (gsStTier2E gs3) p3) (.snd (.snd .v3))))
             (wk1Expr (liftE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
           let aux1 := auxSetBadTier2 (.snd .v1) (orE (auxBadTier2 (.snd .v1)) badAtB)
           let posE := .pair (.not p3) (.pair t' i')
           .ite (.lt (.nat (qep + 1)) t')
             (.ret (.pair (tier2SmRRecvE (.some tier2RecvRejE)) (stMk (stS full3) gs3 aux1 (stChall full3))))
             (.ite (trivialTier2E 3 gs3 posE)
               (.ret (.pair (tier2SmRRecvE (.some (tier2RecvAccE t' i' (.some (.snd (.snd (.snd quad)))))))
                 (stMk (stS full3) (acceptCiphertextTier2E gs3 p3 (.fst quad) posE)
                   (hop2CommitTier2E aux1 p3 (.snd .v0)) (stChall full3))))
               (.ret (.pair (tier2SmRRecvE (.some tier2RecvRejE))
                 (stMk (stS full3) (setWinTier2E gs3 (.bool true)) aux1 (stChall full3)))))))))

/-- Combined 5-arm Tier-2 `hop2Impl` handler over `atomicSessionOps`. -/
@[expose] def hop2StepTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep k : ℕ) : Comp AOps I [hop2Tier2FullStTy ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (hop2Tier2FullStTy ℓ Pt)) :=
  .caseSum .v1
    (.bind (hop2TrArmTier2C C K Dh encPt encT decT lam M qep (stGs .v1) .v0)
      (.ret (.pair (.fst .v0) (stMk (stS .v2) (.snd .v0) (stAux .v2) (stChall .v2)))))
    (.caseSum .v0
      (.bind (hop2ChArmTier2C C K Dh encPt encT decT lam M qep (stGs .v2) .v0)
        (.ret (.pair (.fst .v0) (stMk (stS .v3) (.snd .v0) (stAux .v3) (stChall .v3)))))
      (.caseSum .v0
        (.bind (.ret (.pair .v3 .v0)) (wk1Comp (hop2DlArmTier2C C K Dh encPt encT decT lam M k)))
        (.caseSum .v0
          (.bind (.ret (.pair .v4 .v0)) (wk1Comp (hop2IjArmTier2C C K Dh encPt encT decT lam M qep k)))
          (.ret (.letE (hop2CrArmTier2E C K Dh encPt encT decT lam (stGs .v4) .v0)
            (.pair (.fst .v0) (stMk (stS .v5) (.snd .v0) (stAux .v5) (stChall .v5))))))))

theorem cost_hop2TrArmTier2C (hℓ : ℓ < 10 ^ 6) {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep : ℕ) {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt))
    (trArg : Expr AOps Γ (.prod .bool (.prod PlainT (.opt BV512)))) :
    (hop2TrArmTier2C C K Dh encPt encT decT lam M qep gsE trArg).cost ≤
      gsE.cost + trArg.cost + 31 * ℓ + 2 * bits qep + 86000 := by
  rdsl_ub! keeping [sendOKTier2E, epMgmtTier2E, Hop2Mode.embedCoin, drSendAtomicC, recordCiphertextTier2E,
      tier2SmRWireE, tier2RecMk]
    using [Hop2Mode.embedCoin_cost M, cost_sendOKTier2E (O := AOps), cost_epMgmtTier2E (O := AOps) 3 qep,
      drSendAtomicC_cost_exact (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt),
      cost_recordCiphertextTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ 3,
      cost_tier2SmRWireE (O := AOps), cost_tier2RecMk (O := AOps), atomicDraw512_cost]

theorem cost_hop2ChArmTier2C (hℓ : ℓ < 10 ^ 6) {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep : ℕ) {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt))
    (chArg : Expr AOps Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) :
    (hop2ChArmTier2C C K Dh encPt encT decT lam M qep gsE chArg).cost ≤
      gsE.cost + chArg.cost + 31 * ℓ + 2 * bits qep + 86500 := by
  rdsl_ub! keeping [sendOKTier2E, epMgmtTier2E, safeChTier2E, Hop2Mode.embedCoin, drSendAtomicC,
      recordCiphertextTier2E, tier2SmRWireE, tier2RecMk]
    using [Hop2Mode.embedCoin_cost M, cost_sendOKTier2E (O := AOps), cost_epMgmtTier2E (O := AOps) 3 qep,
      cost_safeChTier2E (O := AOps) 3,
      drSendAtomicC_cost_exact (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt),
      cost_recordCiphertextTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ 3,
      cost_tier2SmRWireE (O := AOps), cost_tier2RecMk (O := AOps), atomicDraw512_cost]

theorem cost_hop2CrArmTier2E {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt)) (crArg : Expr AOps Γ .bool) :
    (hop2CrArmTier2E C K Dh encPt encT decT lam gsE crArg).cost ≤ gsE.cost + crArg.cost + 350 := by
  rdsl_ub! keeping [corrAllowedTier2E, inWindowTier2E, corrOKTier2E, afterCorrAllowedTier2E, tier2SmRCorrE]
    using [cost_corrAllowedTier2E (O := AOps), cost_inWindowTier2E (O := AOps),
      cost_corrOKTier2E (O := AOps), cost_afterCorrAllowedTier2E (O := AOps), cost_tier2SmRCorrE (O := AOps)]

theorem cost_hop2DlArmTier2C (hℓ : ℓ < 10 ^ 6) {k : ℕ} (hk : k < 16) {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) : (hop2DlArmTier2C C K Dh encPt encT decT lam M k).cost ≤ 5135000 + 31 * ℓ := by
  have hbad1 := liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) _ (noKemKeyGenExpr_hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hbad2 := cost_hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
  have hbk : bits k ≤ 5 := (bits_mono (by omega : k ≤ 16)).trans (by decide : bits 16 ≤ 5)
  rdsl_ub! keeping [wk1Expr, inTransitTier2E, Hop2Mode.embedCoin, draw256Coin, hop2RecvTier2C, gsChallTier2E,
      liftExpr, hop2CommitTier2E, auxSetBadTier2, acceptCiphertextTier2E, tier2SmRRecvE, tier2RecvRejE, tier2RecvAccE]
    using [wk1Expr_cost, hbad1, hbad2, hbk, Hop2Mode.embedCoin_cost M, draw256Coin_cost,
      cost_inTransitTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ,
      cost_hop2RecvTier2C M k, cost_gsChallTier2E (O := AOps),
      cost_hop2CommitTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      cost_auxSetBadTier2 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      cost_acceptCiphertextTier2E (O := AOps), cost_tier2SmRRecvE (O := AOps),
      cost_tier2RecvRejE (O := AOps), cost_tier2RecvAccE (O := AOps)]

theorem cost_hop2IjArmTier2C (hℓ : ℓ < 10 ^ 6) {k : ℕ} (hk : k < 16) {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep : ℕ) :
    (hop2IjArmTier2C C K Dh encPt encT decT lam M qep k).cost ≤ 5140000 + 31 * ℓ + 2 * bits qep := by
  have hbad1 := liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) _ (noKemKeyGenExpr_hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hbad2 := cost_hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
  have hbk : bits k ≤ 5 := (bits_mono (by omega : k ≤ 16)).trans (by decide : bits 16 ≤ 5)
  have hbq := bits_succ_le qep
  have hcc : ∀ {Δ : List (Ty ASig)} (x : Expr AOps Δ (B 32)),
      (tier2CurveOp .checkRatchetKeyOnCurve x).cost ≤ x.cost + ℓ / 32 + 200 := by
    intro Δ x; simp only [cost_tier2CurveOp, ReductionDsl.atomicCurveCheckOps]; omega
  rdsl_ub! keeping [wk1Expr, inTransitTier2E, safeInjTier2E, tier2CurveOp, Hop2Mode.embedCoin, draw256Coin,
      hop2RecvTier2C, liftExpr, auxSetBadTier2, trivialTier2E, acceptCiphertextTier2E,
      hop2CommitTier2E, setWinTier2E, tier2SmRRecvE, tier2RecvRejE, tier2RecvAccE]
    using [wk1Expr_cost, hbad1, hbad2, hbk, hbq, hcc, Hop2Mode.embedCoin_cost M, draw256Coin_cost,
      cost_inTransitTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ,
      cost_safeInjTier2E (O := AOps) 3, cost_hop2RecvTier2C M k,
      cost_auxSetBadTier2 (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      cost_trivialTier2E (O := AOps) 3, cost_acceptCiphertextTier2E (O := AOps),
      cost_hop2CommitTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      cost_setWinTier2E (O := AOps), cost_tier2SmRRecvE (O := AOps),
      cost_tier2RecvRejE (O := AOps), cost_tier2RecvAccE (O := AOps)]

theorem cost_hop2StepTier2C (hℓ : ℓ < 10 ^ 6) {k : ℕ} (hk : k < 16) {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep : ℕ) :
    (hop2StepTier2C C K Dh encPt encT decT lam M qep k).cost ≤ 5141000 + 31 * ℓ + 2 * bits qep := by
  rdsl_ub! keeping [wk1Comp, hop2TrArmTier2C, hop2ChArmTier2C, hop2DlArmTier2C, hop2IjArmTier2C, hop2CrArmTier2E]
    using [wk1Comp_cost, cost_hop2TrArmTier2C C K Dh encPt encT decT lam hℓ M qep,
      cost_hop2ChArmTier2C C K Dh encPt encT decT lam hℓ M qep,
      cost_hop2DlArmTier2C C K Dh encPt encT decT lam hℓ hk M,
      cost_hop2IjArmTier2C C K Dh encPt encT decT lam hℓ hk M qep,
      cost_hop2CrArmTier2E C K Dh encPt encT decT lam]

theorem queries_hop2StepTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep k : ℕ) :
    (hop2StepTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M qep k).queries M.wq (fun _ => 0) ≤ M.qStep := by
  let t0 : Ty ASig := .prod (hop2Tier2FullStTy ℓ Pt) (.prod .bool (B 32))
  have hdl := queries_hop2RecvTier2C M k (Γ := [BV256, tier2RecTy ℓ Pt, t0]) (stChall (.fst .v2)) (stAux (.fst .v2))
    (pGet (gsStTier2E (stGs (.fst .v2))) (.fst (.snd .v2))) (.snd (.snd .v2)) .v0
  have hij := queries_hop2RecvTier2C M k (Γ := [BV256, t0]) (stChall (.fst .v1)) (stAux (.fst .v1))
    (pGet (gsStTier2E (stGs (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd .v1)) .v0
  simp only [hop2StepTier2C, hop2TrArmTier2C, hop2ChArmTier2C, hop2DlArmTier2C, hop2IjArmTier2C,
    tier2SamIfNec512C, Comp.queries, wk1Comp_queries, M.embedCoin_queries]; omega

@[expose] def hop2InitBodyTier2C (k : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod BV256 (hop2ChallTy ℓ Pt)] (.prod .unit (hop2Tier2FullStTy ℓ Pt)) :=
  .bind drawBoolCoin (.bind draw256Coin (.bind draw256Coin (.bind draw256Coin (.bind draw256Coin (.bind draw256Coin
    (let ck1E : Expr AOps _ BV256 := if k = 0 then (.snd (.snd .v6)) else .v0
     let i0E := sGroupOp .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))
     let initArgE := .pair .v5 (.pair .v3 (.pair (.pair (sPureOp (.bv256Lit 0) .unit) ck1E) (.pair .v4 (.pair .v2 .v1))))
     let abPairE := .fst (.letE initArgE
       (wk1Expr (liftE (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB))))
     let gs0E := .letE abPairE (initGsTier2E (.fst .v0) (.snd .v0) .v6)
     let emptyTbl : Expr AOps _ (hop2TblTy ℓ Pt) := hop2TblInitE
     let aux0E := auxMkTier2 emptyTbl (hop2TblSetE emptyTbl (.nat 0) i0E ck1E)
       (.pair (.some (.nat 1)) (.some (.nat 0))) (.pair .v2 .v3) (.bool false)
     .ret (.pair .unit (stMk (.fst .v6) gs0E aux0E (.snd .v6)))))))))

theorem cost_hop2InitBodyTier2C (k : ℕ) :
    (hop2InitBodyTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).cost ≤ 66500 := by
  have hgs1 := liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) _ (noKemKeyGenExpr_hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)
  have hgs2 := cost_hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
  let Γ6 : List (Ty ASig) := [BV256, BV256, BV256, BV256, BV256, .bool, .prod BV256 (hop2ChallTy ℓ Pt)]
  let ck1E : Expr AOps Γ6 BV256 := if k = 0 then (.snd (.snd .v6)) else .v0
  have hck1 : ck1E.cost ≤ 3 := by dsimp only [ck1E]; split_ifs <;> simp [Expr.cost, Expr.v0, Expr.v6]
  have hig := cost_initGsTier2E (O := AOps) (Γ := [.prod GhostStT GhostStT] ++ Γ6) (.fst .v0) (.snd .v0) .v6
  have hts := cost_hop2TblSetE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ6)
    hop2TblInitE (.nat 0) (sGroupOp .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))) ck1E
  have hb0 : bits 0 = 1 := by decide
  have hb1 : bits 1 = 1 := by decide
  dsimp only [hop2InitBodyTier2C]; dsimp only [ck1E] at hck1 hts
  simp only [stMkTier2, auxMkTier2, cost_hop2TblInitE, Comp.cost, drawBoolCoin_cost, draw256Coin_cost,
    wk1Expr_cost, cost_sGroupOp, ReductionDsl.AtomicGroupOp.cost, cost_sPureOp,
    ReductionDsl.AtomicPureOp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    Expr.v6, hb0, hb1] at hck1 hig hts ⊢; omega

@[expose] def hop2InitPrfTier2C (k : ℕ) :
    Comp AOps (extractPtPrfIface ℓ Pt) [BV256] (.prod .unit (hop2Tier2FullStTy ℓ Pt)) :=
  compCoinToPrf (.bind draw256Coin (.bind draw256Coin (.bind (.ret (.pair .v2 (.pair .v1 .v0)))
    (wk1Comp (hop2InitBodyTier2C C K Dh encPt encT decT idA idB lam k)))))

/-- Parameterized Tier-2 `CostedReduction` for `hop2Game` with input `(s, chall)`. -/
@[expose] def hop2GameRedTier2 {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep k : ℕ) : CostedReduction AOps I smSpec
      (e2eSessionCodec ℓ Pt) (.prod BV256 (hop2ChallTy ℓ Pt)) .unit .bool .bool where
  σ := hop2Tier2FullStTy ℓ Pt
  init := M.embedCoin (hop2InitBodyTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k)
  handle := hop2StepTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M qep k
  finish := .ret (auxBadTier2 (stAux .v0))

@[expose] def hop2PrgRedKTier2Real (ℓ _q qep k : ℕ) : SpkSwapPrgHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  hop2GameRedTier2 (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
    (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qep k

/-- Tier-2 `CostedReduction` witness for `CryptoVerification.E2E.hop2PrgRedK`. -/
@[expose] def hop2PrgRedKTier2 (ℓ q qep k : ℕ) : SpkSwapPrgHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  if ℓ < 10 ^ 6 ∧ k < 16 then hop2PrgRedKTier2Real (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k
  else dummyBoolSessionRed (coinOnlyIface ℓ Pt) (.prod BV256 (hop2ChallTy ℓ Pt))

@[expose] def hop2PrfRedKTier2Real (ℓ _q qep k : ℕ) : SpkSwapPrfHybridProg Pt ℓ C K Dh encPt encT decT lam where
  σ := hop2Tier2FullStTy ℓ Pt
  init := hop2InitPrfTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k
  handle := hop2StepTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
    (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qep k
  finish := .ret (auxBadTier2 (stAux .v0))

/-- Tier-2 `CostedReduction` witness for `CryptoVerification.E2E.hop2PrfRedK`. -/
@[expose] def hop2PrfRedKTier2 (ℓ q qep k : ℕ) : SpkSwapPrfHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  if ℓ < 10 ^ 6 ∧ k < 16 then hop2PrfRedKTier2Real (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k
  else dummyBoolSessionRed (extractPtPrfIface ℓ Pt) BV256

theorem drSendAtomicC_size_le {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (.prod GhostStT (.prod PlainT BV512))) :
    (drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I' inpE).size ≤
      inpE.size + 180000 := by
  let tInp : Ty (e2eSig ℓ) := .prod CryptoVerification.E2E.Costed.GhostStT (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)
  have h1 := liftCompEmpty_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (I' := I') (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I') (Γ := [tInp]) .v0)
  have h2 := drSendC_spqr_size_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
    (emptyE2EIface I') (.v0 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [tInp] tInp)
  simp only [drSendAtomicC, Comp.size, wk1Comp_size, Expr.size, Expr.v0] at h1 h2 ⊢; omega

theorem drReceiveAtomicC_size_le {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (.prod GhostStT (.prod (B 32) BV256))) :
    (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) I' inpE).size ≤
      inpE.size + 700000 := by
  let tInp : Ty (e2eSig ℓ) := .prod CryptoVerification.E2E.Costed.GhostStT (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)
  have h1 := liftCompEmpty_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (I' := I') (drReceiveC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (emptyE2EIface I') (Γ := [tInp]) .v0)
  have h2 := drReceiveC_spqr_size_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
    (emptyE2EIface I') (.v0 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [tInp] tInp)
  simp only [drReceiveAtomicC, Comp.size, wk1Comp_size, Expr.size, Expr.v0] at h1 h2 ⊢; omega

private theorem size_ptKeyE {Γ : List (Ty ASig)} (qE : Expr AOps Γ PtT) :
    (ptKeyE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) qE).size ≤ qE.size + 450 := by
  have hb : bits 0 = 1 ∧ bits 8 = 4 ∧ bits 16 = 5 ∧ bits 24 = 5 ∧ bits 32 = 6 ∧ bits (2 ^ 64) = 65 := by decide
  dsimp only [ptKeyE, packChunksVar0E, chunk64NatE, tier2PureOp, tier2PtEncOp, Expr.size, Expr.v0,
    atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps, Ops.sum, Sum.elim,
    ReductionDsl.atomicPureOps, ReductionDsl.atomicPtEncOps, ReductionDsl.AtomicPureOp.opSize]
  simp only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]; omega

private theorem size_hop2TblGetE {Γ : List (Ty ASig)} (tblE : Expr AOps Γ (hop2TblTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    (hop2TblGetE tblE tE qE).size ≤ tblE.size + tE.size + qE.size + 460 := by
  have hp := size_ptKeyE C K Dh encPt encT decT lam qE
  simp only [hop2TblGetE, Expr.size] at hp ⊢; omega

private theorem size_hop2TblSetE {Γ : List (Ty ASig)} (tblE : Expr AOps Γ (hop2TblTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) (vE : Expr AOps Γ BV256) :
    (hop2TblSetE tblE tE qE vE).size ≤ tblE.size + tE.size + qE.size + vE.size + 490 := by
  have hp := size_ptKeyE C K Dh encPt encT decT lam qE
  simp only [hop2TblSetE, Expr.size, Expr.v0] at hp ⊢; omega

theorem size_hop2CommitTier2E {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (qE : Expr AOps Γ .bool) (updOptE : Expr AOps Γ (.opt (hop2UpdTy ℓ Pt))) :
    (hop2CommitTier2E auxE qE updOptE).size ≤ auxE.size + qE.size + updOptE.size + 600 := by
  rdsl_ub! keeping [hop2TblSetE] using [size_hop2TblSetE C K Dh encPt encT decT lam]

theorem size_acceptCiphertextTier2E {Γ : List (Ty ASig)} (s : Expr AOps Γ (tier2GsTy ℓ Pt))
    (p : Expr AOps Γ .bool) (st' : Expr AOps Γ GhostStT) (pos : Expr AOps Γ posTy) :
    (acceptCiphertextTier2E (O := AOps) s p st' pos).size ≤ 2 * s.size + p.size + st'.size + 3 * pos.size + 1500 := by
  rdsl_ub!

theorem size_inTransitTier2E (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (s : Expr AOps Γ (tier2GsTy ℓ Pt)) (qParty : Expr AOps Γ .bool) (c : Expr AOps Γ (B 32)) :
    (inTransitTier2E s qParty c).size ≤ s.size + qParty.size + c.size + 900 := by
  rdsl_ub! keeping [spkWireKeyE]
    using [size_spkWireKeyE_of_lt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ]

theorem size_recordCiphertextTier2E_three (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty ASig)}
    (s : Expr AOps Γ (tier2GsTy ℓ Pt)) (p : Expr AOps Γ .bool) (st' : Expr AOps Γ GhostStT)
    (recE : Expr AOps Γ (tier2RecTy ℓ Pt)) (isChall : Expr AOps Γ .bool) :
    (recordCiphertextTier2E 3 s p st' recE isChall).size ≤
      s.size + p.size + st'.size + recE.size + isChall.size + 1800 := by
  rdsl_ub! keeping [spkWireKeyE]
    using [size_spkWireKeyE_of_lt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ]

theorem size_epMgmtTier2E_three (qep : ℕ) {Γ : List (Ty ASig)} (s : Expr AOps Γ (tier2GsTy ℓ Pt))
    (p : Expr AOps Γ .bool) (bad : Expr AOps Γ .bool) :
    (epMgmtTier2E (O := AOps) 3 qep s p bad).size ≤ s.size + p.size + bad.size + 2 * bits qep + 350 := by
  rdsl_ub!

private theorem size_hop2FinishNoneTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rkME ckRE : Expr AOps Γ BV256) (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) :
    (hop2FinishNoneTier2C M gE srkE cE rcE rkME ckRE auxE).size ≤
      gE.size + 2 * srkE.size + cE.size + 2 * rcE.size + rkME.size + ckRE.size + auxE.size + 705000 := by
  have hsr1 := liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hsr2 := size_sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
  rdsl_ub! keeping [wk1Expr, liftExpr, finishHop2DHAtomicC]
    using [wk1Expr_size, hsr1, hsr2, size_finishHop2DHAtomicC M]

private theorem size_hop2LazyTier2C {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    (hop2LazyTier2C M auxE tE qE).size ≤ auxE.size + tE.size + qE.size + 1050 := by
  rdsl_ub! keeping [hop2TblGetE, hop2TblSetE, Hop2Mode.embedCoin, draw256Coin]
    using [Hop2Mode.embedCoin_size M, draw256Coin_size,
      size_hop2TblGetE C K Dh encPt encT decT lam, size_hop2TblSetE C K Dh encPt encT decT lam]

private theorem size_hop2DHTier2C {k : ℕ} (hk : k < 16) {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256)
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2DHTier2C M k challE auxE tE coinsE gE srkE cE rcE).size ≤
      challE.size + auxE.size + tE.size + coinsE.size + 2 * gE.size + 2 * srkE.size + cE.size + rcE.size + 2120000 := by
  have hsc1 := liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hsc2 := size_hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
  have hbk : bits k ≤ 5 := (bits_mono (by omega : k ≤ 16)).trans (by decide : bits 16 ≤ 5)
  have hbkp1 : bits (k + 1) ≤ 5 := (bits_mono (by omega : k + 1 ≤ 16)).trans (by decide : bits 16 ≤ 5)
  rdsl_ub! keeping [wk1Expr, liftExpr, dhTargetPtAtomicE, hop2TblGetE, hop2LazyTier2C, hop2FinishNoneTier2C,
      hop2SendHalfSomeC, finishHop2DHAtomicC, Hop2Mode.stepC, sGroupOp]
    using [wk1Expr_size, hsc1, hsc2, hbk, hbkp1, size_sGroupOp,
      size_dhTargetPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      size_hop2TblGetE C K Dh encPt encT decT lam, size_hop2LazyTier2C C K Dh encPt encT decT lam M,
      size_hop2FinishNoneTier2C C K Dh encPt encT decT lam M, size_hop2SendHalfSomeC M k,
      size_finishHop2DHAtomicC M, Hop2Mode.stepC_size M]

theorem size_hop2RecvTier2C {k : ℕ} (hk : k < 16) {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2RecvTier2C M k challE auxE gE cE rcE).size ≤
      challE.size + auxE.size + gE.size + cE.size + rcE.size + 3525000 := by
  have hnd1 := liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hnd2 := size_needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
  rdsl_ub! keeping [wk1Expr, renExpr, liftExpr, Hop2Mode.embedCoin, drReceiveAtomicC, hop2DHTier2C, sPureOp]
    using [wk1Expr_size, renExpr_size, hnd1, hnd2, Hop2Mode.embedCoin_size M, size_sPureOp,
      size_hop2DHTier2C C K Dh encPt encT decT lam hk M,
      drReceiveAtomicC_size_le C K Dh encPt encT decT lam (coinOnlyIface ℓ Pt)]

theorem size_hop2StepTier2C (hℓ : ℓ < 10 ^ 6) {k : ℕ} (hk : k < 16) {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (qep : ℕ) : (hop2StepTier2C C K Dh encPt encT decT lam M qep k).size ≤ 7460000 + 5 * bits qep := by
  have hbq := bits_succ_le qep
  have hd512 : ∀ {Δ : List (Ty ASig)}, (draw512Coin (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Δ)).size = 2 := rfl
  have hcc : ∀ {Δ : List (Ty ASig)} (x : Expr AOps Δ (B 32)),
      (tier2CurveOp .checkRatchetKeyOnCurve x).size = x.size + 1 := fun _ => rfl
  have hbad1 := liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hbad2 := size_hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
  rdsl_ub! keeping [wk1Comp, wk1Expr, Hop2Mode.embedCoin, draw512Coin, draw256Coin, tier2CurveOp, liftExpr,
      epMgmtTier2E, drSendAtomicC, recordCiphertextTier2E, inTransitTier2E,
      hop2RecvTier2C, hop2CommitTier2E, acceptCiphertextTier2E]
    using [wk1Comp_size, wk1Expr_size, hbq, hd512, hcc, hbad1, hbad2, Hop2Mode.embedCoin_size M, draw256Coin_size,
      size_epMgmtTier2E_three C K Dh encPt encT decT lam qep,
      drSendAtomicC_size_le C K Dh encPt encT decT lam (coinOnlyIface ℓ Pt),
      size_recordCiphertextTier2E_three C K Dh encPt encT decT lam hℓ,
      size_inTransitTier2E C K Dh encPt encT decT lam hℓ,
      size_hop2RecvTier2C C K Dh encPt encT decT lam hk M,
      size_hop2CommitTier2E C K Dh encPt encT decT lam,
      size_acceptCiphertextTier2E C K Dh encPt encT decT lam]

theorem size_hop2InitBodyTier2C (k : ℕ) :
    (hop2InitBodyTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).size ≤ 6000 := by
  have hgs1 := liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)
  have hgs2 := size_hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
  by_cases hk0 : k = 0 <;> (
    dsimp only [hop2InitBodyTier2C]; simp only [hk0, ↓reduceIte]
    rdsl_ub! keeping [wk1Expr, liftExpr, hop2TblSetE, drawBoolCoin, draw256Coin, sGroupOp, sPureOp]
      using [wk1Expr_size, hgs1, hgs2, size_hop2TblSetE C K Dh encPt encT decT lam,
        drawBoolCoin_size, draw256Coin_size, size_sGroupOp, size_sPureOp])

private theorem hop2_cost_bound_arith {q qep ℓ ci ch cInit : ℕ}
    (hi : ci ≤ cInit) (hs : ch ≤ 5141000 + 31 * ℓ + 2 * bits qep) :
    ci + q * max 1 (ch + 16) + 9 ≤
      cInit + q * (16 + (5141000 + 31 * ℓ + 2 * bits qep)) + 9 := by
  have hmul : q * max 1 (ch + 16) ≤ q * (16 + (5141000 + 31 * ℓ + 2 * bits qep)) :=
    Nat.mul_le_mul_left q (by omega)
  omega

theorem hop2PrgRedKTier2_gRedBounded (ℓ q qep k : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (hop2PrgRedKTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k)
      Empty.elim (fun _ => 0) q 0 (spkTier2Budget q qep ℓ) := by
  unfold hop2PrgRedKTier2
  let M := prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  refine tier2_gRedBounded_ite C K Dh encPt encT decT lam (coinOnlyIface ℓ Pt)
    (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.coinOnlyIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)
    rfl (ℓ < 10 ^ 6 ∧ k < 16)
    (hop2PrgRedKTier2Real C K Dh encPt encT decT idA idB lam ℓ q qep k)
    Empty.elim (fun _ => 0) q qep qep 0 hqep 66500 9 5141000 31 7470000
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun h => hop2_cost_bound_arith (cost_hop2InitBodyTier2C C K Dh encPt encT decT idA idB lam k)
      (cost_hop2StepTier2C C K Dh encPt encT decT lam h.1 h.2 M qep))
    (fun h => by
      have hi := size_hop2InitBodyTier2C (ℓ := ℓ) C K Dh encPt encT decT idA idB lam k
      have hs := size_hop2StepTier2C C K Dh encPt encT decT lam h.1 h.2 M qep
      dsimp only [hop2PrgRedKTier2Real, hop2GameRedTier2, CostedReduction.size]
      change (hop2InitBodyTier2C C K Dh encPt encT decT idA idB lam k).size +
        (hop2StepTier2C C K Dh encPt encT decT lam M qep k).size + 9 ≤ _
      omega)
    (fun _ => by
      dsimp only [hop2PrgRedKTier2Real, hop2GameRedTier2, CostedReduction.totalQueries]
      simp only [queries_coinOnly_zero]; omega)

theorem hop2PrfRedKTier2_gRedBounded (ℓ q qep k : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (hop2PrfRedKTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k)
      (fun _ => 1) (fun _ => 0) q q (spkTier2Budget q qep ℓ) := by
  unfold hop2PrfRedKTier2
  let M := prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  refine tier2_gRedBounded_ite C K Dh encPt encT decT lam (extractPtPrfIface ℓ Pt)
    (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.extractPtPrfIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)
    rfl (ℓ < 10 ^ 6 ∧ k < 16)
    (hop2PrfRedKTier2Real C K Dh encPt encT decT idA idB lam ℓ q qep k)
    (fun _ => 1) (fun _ => 0) q qep qep q hqep 66520 9 5141000 31 7470000
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun h => by
      have hi0 := cost_hop2InitBodyTier2C (ℓ := ℓ) C K Dh encPt encT decT idA idB lam k
      have hi : (hop2InitPrfTier2C (ℓ := ℓ) C K Dh encPt encT decT idA idB lam k).cost ≤ 66520 := by
        simp only [hop2InitPrfTier2C, cost_compCoinToPrf, Comp.cost, draw256Coin_cost,
          wk1Comp_cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
        omega
      exact hop2_cost_bound_arith hi (cost_hop2StepTier2C C K Dh encPt encT decT lam h.1 h.2 M qep))
    (fun h => by
      have hi0 := size_hop2InitBodyTier2C (ℓ := ℓ) C K Dh encPt encT decT idA idB lam k
      have hi : (hop2InitPrfTier2C (ℓ := ℓ) C K Dh encPt encT decT idA idB lam k).size ≤ 6020 := by
        simp only [hop2InitPrfTier2C, size_compCoinToPrf, Comp.size, draw256Coin_size,
          wk1Comp_size, Expr.size, Expr.v0, Expr.v1, Expr.v2]
        omega
      have hs := size_hop2StepTier2C C K Dh encPt encT decT lam h.1 h.2 M qep
      dsimp only [hop2PrfRedKTier2Real, CostedReduction.size]
      change (hop2InitPrfTier2C C K Dh encPt encT decT idA idB lam k).size +
        (hop2StepTier2C C K Dh encPt encT decT lam M qep k).size + 9 ≤ _
      omega)
    (fun _ => by
      have hq : (hop2StepTier2C C K Dh encPt encT decT lam M qep k).queries
          (fun _ => 1) (fun _ => 0) ≤ 1 := queries_hop2StepTier2C C K Dh encPt encT decT lam M qep k
      have hqi : (hop2InitPrfTier2C (ℓ := ℓ) C K Dh encPt encT decT idA idB lam k).queries
          (fun _ => 1) (fun _ => 0) = 0 := queries_compCoinToPrf_zero _ _
      dsimp only [hop2PrfRedKTier2Real, CostedReduction.totalQueries]
      change (hop2InitPrfTier2C C K Dh encPt encT decT idA idB lam k).queries (fun _ => 1) (fun _ => 0) +
        q * (hop2StepTier2C C K Dh encPt encT decT lam M qep k).queries (fun _ => 1) (fun _ => 0) + 0 ≤ q
      rw [hqi]
      have hmul : q * (hop2StepTier2C C K Dh encPt encT decT lam M qep k).queries
          (fun _ => 1) (fun _ => 0) ≤ q * 1 := Nat.mul_le_mul_left q hq
      omega)

end Hop2Tier2Reductions

/-! ## Relational simulation of Tier-2 reductions -/

section Hop2Tier2OpsEval

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "HMode" =>
  Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "GS" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "liftE" =>
  liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private abbrev Hop2RecvPost (gs : GS) (r₁ : (hop2RecvResTier2Ty ℓ Pt).denote)
    (r₂ : Hop2Out Pt ℓ × (GS × Hop2Aux Pt)) : Prop :=
  r₁.1 = hop2OutEnc (ℓ := ℓ) r₂.1 ∧ r₂.2.1 = gs ∧ Hop2AuxTier2Rel (ℓ := ℓ) encT r₂.2.2 r₁.2 ∧
    (∀ st' t' i' m' uOpt, r₂.1 = some ((st', t', i', m'), uOpt) → PartyReachInv C K st')

local notation "RecvPost" => Hop2RecvPost (C := C) (K := K) (encT := encT)

theorem eval_auxBadTier2 {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (ρ : Env Γ)
    {aux : Hop2Aux Pt} {dAux : (hop2Tier2AuxTy ℓ Pt).denote}
    (haux : Hop2AuxTier2Rel (ℓ := ℓ) encT aux dAux) (ha : auxE.eval ρ = dAux) :
    (auxBadTier2 auxE).eval ρ = aux.bad := by
  simp only [auxBadTier2, Expr.eval, ha, ← haux.h_bad]

theorem hop2AuxTier2Rel_setBad {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (badE : Expr AOps Γ .bool) (ρ : Env Γ)
    {aux : Hop2Aux Pt} {dAux : (hop2Tier2AuxTy ℓ Pt).denote} {b' : Bool}
    (haux : Hop2AuxTier2Rel (ℓ := ℓ) encT aux dAux)
    (ha : auxE.eval ρ = dAux) (hb : badE.eval ρ = b') :
    Hop2AuxTier2Rel (ℓ := ℓ) encT { aux with bad := b' } ((auxSetBadTier2 auxE badE).eval ρ) := by
  have hp : (Expr.pair auxE badE).eval ρ = (dAux, b') := by simp [Expr.eval, ha, hb]
  unfold auxSetBadTier2
  rw [letE_eval, hp]
  refine ⟨haux.h_lazy, haux.h_made, haux.h_idx, haux.h_coins, rfl⟩

theorem hop2AuxTier2Rel_commit {Γ : List (Ty ASig)}
    (hinj : Function.Injective encT)
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (qE : Expr AOps Γ .bool)
    (updOptE : Expr AOps Γ (.opt (hop2UpdTy ℓ Pt))) (ρ : Env Γ)
    {aux : Hop2Aux Pt} {dAux : (hop2Tier2AuxTy ℓ Pt).denote} {Q : Party} {uOpt : Option (Hop2Upd Pt)}
    (haux : Hop2AuxTier2Rel (ℓ := ℓ) encT aux dAux)
    (ha : auxE.eval ρ = dAux) (hq : qE.eval ρ = partyEnc Q)
    (hu : updOptE.eval ρ = uOpt.map (hop2UpdEnc (ℓ := ℓ))) :
    Hop2AuxTier2Rel (ℓ := ℓ) encT (hop2Commit aux Q uOpt)
      ((hop2CommitTier2E auxE qE updOptE).eval ρ) := by
  have hp : (Expr.pair auxE (.pair qE updOptE)).eval ρ =
      (dAux, (partyEnc Q, uOpt.map (hop2UpdEnc (ℓ := ℓ)))) := by
    simp [Expr.eval, ha, hq, hu]
  unfold hop2CommitTier2E hop2Commit
  rw [letE_eval, hp]
  rcases uOpt with _ | ⟨idx', coins', made'⟩
  · simpa [Expr.eval, Expr.v0, Env.get] using haux
  · let uEnc : (hop2UpdTy ℓ Pt).denote := (idx', (coins', made'))
    let t0 : Ty ASig := .prod (hop2Tier2AuxTy ℓ Pt) (.prod .bool (.opt (hop2UpdTy ℓ Pt)))
    let ρ1 : Env ([hop2UpdTy ℓ Pt, t0] ++ Γ) :=
      .cons uEnc (.cons (dAux, (partyEnc Q, some uEnc)) ρ)
    change Hop2AuxTier2Rel (ℓ := ℓ) encT _ ((auxMkTier2 _ _ _ _ _).eval ρ1)
    have hidx :
        (Function.update aux.idx Q idx' .A, Function.update aux.idx Q idx' .B) =
          (pSetLocal (O0 := AOps) (auxIdxTier2 (.fst .v1)) (.fst (.snd .v1)) (.fst .v0)).eval ρ1 := by
      have ⟨hA, hB⟩ := Prod.mk.inj haux.h_idx
      cases Q <;> simp [pSetLocal, auxIdxTier2, partyEnc, Function.update,
        Expr.eval, Expr.v0, Expr.v1, ρ1, uEnc, hA, hB]
    have hcoins :
        (Function.update aux.coins Q coins' .A, Function.update aux.coins Q coins' .B) =
          (pSetLocal (O0 := AOps) (auxCoinsTier2 (.fst .v1)) (.fst (.snd .v1)) (.fst (.snd .v0))).eval ρ1 := by
      have ⟨hA, hB⟩ := Prod.mk.inj haux.h_coins
      cases Q <;> simp [pSetLocal, auxCoinsTier2, partyEnc, Function.update,
        Expr.eval, Expr.v0, Expr.v1, ρ1, uEnc, hA, hB]
    rcases made' with _ | ⟨⟨t0', Q0'⟩, ck'⟩
    · refine ⟨haux.h_lazy, haux.h_made, hidx, hcoins, haux.h_bad⟩
    · have hmade :
          Hop2TblRel encT (((t0', Q0'), ck') :: aux.made)
            ((Expr.caseOpt (O := AOps) (.snd (.snd .v0)) (auxMadeTier2 (.fst .v1))
              (hop2TblSetE (auxMadeTier2 (.fst .v2)) (.fst (.fst .v0)) (.snd (.fst .v0)) (.snd .v0))).eval ρ1) := by
        simpa [auxMadeTier2, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, ρ1, uEnc] using
          hop2TblRel_cons hinj haux.h_made t0' Q0' ck'
      exact ⟨haux.h_lazy, hmade, hidx, hcoins, haux.h_bad⟩

theorem tier2SamIfNec512C_eval
    (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    {Γ : List (Ty ASig)} (optR : Expr AOps Γ (.opt BV512)) (ρ : Env Γ) (opt : Option (BitVec 512))
    (hopt : optR.eval ρ = opt) :
    (tier2SamIfNec512C M optR).eval ρ = (liftM (samIfNec opt) : Hop2Comp Pt (BitVec 512 × Bool)) := by
  unfold tier2SamIfNec512C samIfNec
  rw [comp_eval_caseOpt, hopt]
  cases opt with
  | none =>
    simp only [comp_eval_bind, comp_eval_ret, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM,
      draw512Coin, atomicDraw512_eval, coinOnlyIface_liftP, ← liftComp_eq_liftM, liftComp_bind, liftComp_pure]; rfl
  | some _ => simp only [comp_eval_ret, ← liftComp_eq_liftM, liftComp_pure]; rfl

theorem hop2FinishNoneTier2C_eval_and_inv
    (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rkME ckRE : Expr AOps Γ BV256)
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (ρ : Env Γ) (idA idB : IdentityKey)
    (g : GhostState Bytes) (sc : SenderChain) (c : Bytes) (msg : SignalMessage)
    (rc rkM ckR : BitVec 256) (dAux : (hop2Tier2AuxTy ℓ Pt).denote)
    (hgE : gE.eval ρ = g) (hsrkE : srkE.eval ρ = msg.senderRatchetKey)
    (hcE : cE.eval ρ = c) (hrcE : rcE.eval ρ = rc) (hrkME : rkME.eval ρ = rkM)
    (hckRE : ckRE.eval ρ = ckR) (hauxE : auxE.eval ρ = dAux)
    (hg : PartyReachInv C K g) (hsc : g.session.senderChain = some sc)
    (htry : SignalMessage.tryFrom protoSignalCodec c = .ok msg)
    (hnone : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    (hop2FinishNoneTier2C M gE srkE cE rcE rkME ckRE auxE).eval ρ =
      pure (hop2OutEnc (ℓ := ℓ) (hop2FinishNoneOut (Pt := Pt) (ℓ := ℓ) P g sc msg rc rkM ckR), dAux) ∧
    (∀ st' t' i' m' uOpt,
      hop2FinishNoneOut (Pt := Pt) (ℓ := ℓ) P g sc msg rc rkM ckR =
        some ((st', t', i', m'), uOpt) → PartyReachInv C K st') := by
  dsimp only; set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  set eSend := sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
  set sendOpt : Option (BitVec 256 × BitVec 256) :=
    match rootCreateChain C rkM msg.senderRatchetKey (KeyPair.generate C rc).privateKey with
    | .error _ => none | .ok (rk', ck) => some (rk', ck.key)
  have hsend : (Expr.letE (.pair rkME (.pair srkE rcE)) (wk1Expr (liftE eSend))).eval ρ = sendOpt := by
    rw [letE_eval, wk1Expr_eval, pair_eval, pair_eval, hrkME, hsrkE, hrcE]
    change (liftE eSend).eval (liftEnv (Pt := Pt) (.cons (rkM, (msg.senderRatchetKey, rc)) .nil)) = _
    rw [liftExpr_eval, eval_sendHalfRealE2EE]; dsimp only [sendOpt]
    cases rootCreateChain C rkM msg.senderRatchetKey (KeyPair.generate C rc).privateKey with
    | error _ => rfl | ok pair => rcases pair with ⟨_, _⟩; rfl
  let tOuter : Ty ASig := .prod (.opt (.prod BV256 BV256))
    (.prod GhostStT (.prod PK (.prod (B 32) (.prod BV256 (.prod BV256 (hop2Tier2AuxTy ℓ Pt))))))
  let ρOuter : Env ([tOuter] ++ Γ) := .cons (sendOpt, (g, (msg.senderRatchetKey, (c, (rc, (ckR, dAux)))))) ρ
  have houter : (Expr.pair (Expr.letE (.pair rkME (.pair srkE rcE)) (wk1Expr (liftE eSend)))
      (.pair gE (.pair srkE (.pair cE (.pair rcE (.pair ckRE auxE)))))).eval ρ =
      (sendOpt, (g, (msg.senderRatchetKey, (c, (rc, (ckR, dAux)))))) :=
    Prod.ext hsend (Prod.ext hgE (Prod.ext hsrkE (Prod.ext hcE (Prod.ext hrcE (Prod.ext hckRE hauxE)))))
  dsimp only [hop2FinishNoneOut]; rw [show P.C = C from rfl]
  cases hrc_call : rootCreateChain C rkM msg.senderRatchetKey (KeyPair.generate C rc).privateKey with
  | error _ =>
    refine ⟨?_, fun _ _ _ _ _ h => by cases h⟩
    unfold hop2FinishNoneTier2C; rw [comp_eval_bind_ret, houter, comp_eval_caseOpt,
      show (Expr.fst (Expr.v0 (O := AOps))).eval ρOuter = sendOpt from rfl]
    simp only [sendOpt, hrc_call, comp_eval_ret]; rfl
  | ok pair =>
    rcases pair with ⟨rk', ck⟩
    have hsend_ok : sendOpt = some (rk', ck.key) := by simp [sendOpt, hrc_call]
    let ρ2 : Env ([.prod BV256 BV256, tOuter] ++ Γ) :=
      .cons (rk', ck.key) (.cons (some (rk', ck.key), (g, (msg.senderRatchetKey, (c, (rc, (ckR, dAux)))))) ρ)
    have hfin := finishHop2DHAtomicC_eval_and_inv M hM
      (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
      (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst .v0) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) (.snd .v0)
      (.pair .none (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) .none))
      ρ2 idA idB g sc c msg rc rk' ckR ck.key ⟨none, rc, none⟩
      rfl rfl rfl rfl rfl rfl rfl rfl hg hsc htry hnone
    refine ⟨?_, hfin.2⟩
    unfold hop2FinishNoneTier2C; rw [comp_eval_bind_ret, houter, comp_eval_caseOpt,
      show (Expr.fst (Expr.v0 (O := AOps))).eval ρOuter = sendOpt from rfl]
    simp only [hsend_ok]; rw [comp_eval_bind, hfin.1, pure_bind]; rfl

theorem hop2LazyTier2C_rel (hinj : Function.Injective encT) (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT)
    (ρ : Env Γ) (gs : GS) (aux : Hop2Aux Pt) (dAux : (hop2Tier2AuxTy ℓ Pt).denote) (t : ℕ) (Q : Pt)
    (haux : Hop2AuxTier2Rel (ℓ := ℓ) encT aux dAux)
    (hauxE : auxE.eval ρ = dAux) (htE : tE.eval ρ = t) (hqE : qE.eval ρ = Q) :
    OracleCompRel (fun (r₁ : BitVec 256 × (hop2Tier2AuxTy ℓ Pt).denote) (r₂ : BitVec 256 × (GS × Hop2Aux Pt)) =>
        r₁.1 = r₂.1 ∧ r₂.2.1 = gs ∧ Hop2AuxTier2Rel (ℓ := ℓ) encT r₂.2.2 r₁.2)
      ((hop2LazyTier2C M auxE tE qE).eval ρ) ((hop2Lazy (Pt := Pt) (ℓ := ℓ) t Q).run (gs, aux)) := by
  let tOuter : Ty ASig := .prod (hop2Tier2AuxTy ℓ Pt) (.prod .nat PtT)
  let ρ1 : Env ([tOuter] ++ Γ) := .cons (dAux, (t, Q)) ρ
  have hp : (Expr.pair auxE (.pair tE qE)).eval ρ = (dAux, (t, Q)) := by simp [Expr.eval, hauxE, htE, hqE]
  unfold hop2LazyTier2C hop2Lazy; rw [comp_eval_bind_ret, hp, comp_eval_caseOpt]
  have hlk : (hop2TblGetE (auxLazyTier2 (.fst (Expr.v0 (O := AOps))))
      (.fst (.snd .v0)) (.snd (.snd .v0))).eval ρ1 = aux.lazy.lookup (t, Q) := by
    rw [eval_hop2TblGetE]; exact haux.h_lazy t Q
  rw [hlk, StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
  cases aux.lazy.lookup (t, Q) with
  | none =>
    simp only [comp_eval_bind, comp_eval_ret, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM,
      draw256Coin_eval, StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, hop2Unif]
    refine OracleCompRel.bind_same _ _ _ fun u _ => .pureP ⟨rfl, rfl, ?_⟩
    simpa [auxMkTier2, auxLazyTier2, auxMadeTier2, auxIdxTier2, auxCoinsTier2, auxBadTier2,
      Expr.eval, Expr.v0, Expr.v1, Env.get, ρ1] using
      (⟨hop2TblRel_cons hinj haux.h_lazy t Q u, haux.h_made, haux.h_idx, haux.h_coins, haux.h_bad⟩ :
        Hop2AuxTier2Rel (ℓ := ℓ) encT { aux with lazy := ((t, Q), u) :: aux.lazy }
          (hop2TblSet encT dAux.1 t Q u, (dAux.2.1, (dAux.2.2.1, (dAux.2.2.2.1, dAux.2.2.2.2)))))
  | some _ =>
    simp only [comp_eval_ret, StateT.run_pure, Expr.eval, Expr.v0, Expr.v1, Env.get]
    exact .pureP ⟨rfl, rfl, haux⟩

private theorem hop2Lazy_support_gs (gs : GS) (aux : Hop2Aux Pt) (t : ℕ) (Q : Pt) :
    ∀ r ∈ support ((hop2Lazy (Pt := Pt) (ℓ := ℓ) t Q).run (gs, aux)), r.2.1 = gs := by
  intro r hr; unfold hop2Lazy at hr
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hr; dsimp only at hr
  cases hfound : aux.lazy.lookup (t, Q) with
  | none =>
    rw [hfound] at hr
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨_, -, rfl⟩ := hr; rfl
  | some _ =>
    rw [hfound, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl

private theorem hop2DHTier2C_rel (hinj : Function.Injective encT) (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256)
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32))
    (rcE : Expr AOps Γ BV256) (ρ : Env Γ) (idA idB : IdentityKey) (gs : GS)
    (chall : BitVec 256 × BitVec 256) (aux : Hop2Aux Pt) (dAux : (hop2Tier2AuxTy ℓ Pt).denote)
    (t : ℕ) (coins : BitVec 256) (g : GhostState Bytes) (c : Bytes) (msg : SignalMessage) (rc : BitVec 256)
    (hchallE : challE.eval ρ = chall) (hauxE : auxE.eval ρ = dAux) (htE : tE.eval ρ = t)
    (hcoinsE : coinsE.eval ρ = coins) (hgE : gE.eval ρ = g) (hsrkE : srkE.eval ρ = msg.senderRatchetKey)
    (hcE : cE.eval ρ = c) (hrcE : rcE.eval ρ = rc) (haux : Hop2AuxTier2Rel (ℓ := ℓ) encT aux dAux)
    (hg : PartyReachInv C K g) (htry : SignalMessage.tryFrom protoSignalCodec c = .ok msg)
    (hnone : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
    OracleCompRel (RecvPost gs)
      ((hop2DHTier2C M k challE auxE tE coinsE gE srkE cE rcE).eval ρ)
      ((hop2DH P Dh encT decT hyb (some t) coins g msg rc).run (gs, aux)) := by
  dsimp only; set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  set hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩; have hPC : P.C = C := rfl
  have hdt : (dhTargetPtAtomicE srkE : Expr AOps _ _).eval ρ =
      match decT msg.senderRatchetKey with
      | none => none | some T => if T = 0 ∨ encT T ≠ msg.senderRatchetKey then none else some T := by
    rw [eval_dhTargetPtAtomicE, hsrkE]; cases decT msg.senderRatchetKey <;> rfl
  set eSc := hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
  have hscB : (Expr.letE gE (wk1Expr (liftE eSc))).eval ρ = g.session.senderChain.isSome := by
    rw [letE_eval, wk1Expr_eval, hgE]
    change (liftE eSc).eval (liftEnv (Pt := Pt) (.cons g .nil)) = _
    rw [liftExpr_eval]; exact eval_hasSenderChainE2EE g hg.receiverChains_le
  let decM (sc : SenderChain) (rk2 ckR ckS : BitVec 256) (upd : Hop2Upd Pt) : Hop2M Pt ℓ (Hop2Out Pt ℓ) :=
    let sess' : SessionState Bytes :=
      { g.session with
        previousCounter := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
        rootKey := rk2
        receiverChains := CryptoGames.LibsignalSession.RatchetState.evictReceiverChains
          (g.session.receiverChains ++ [⟨msg.senderRatchetKey, some ⟨ckR, 0⟩, []⟩])
        senderChain := some ⟨KeyPair.generate P.C rc, ⟨ckS, 0⟩⟩ }
    match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc sess' with
    | (.error _, _) => return none
    | (.ok m, s_out) =>
      let epochs := (g.chainEpochs ++ [g.epoch + 1]).drop ((g.chainEpochs.length + 1) - s_out.receiverChains.length)
      return some (({ g with session := s_out, epoch := g.epoch + 1, chainEpochs := epochs },
        g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m), some upd)
  have hdecM_run : ∀ sc rk2 ckR ckS upd aux',
      (decM sc rk2 ckR ckS upd).run (gs, aux') = pure (hop2DecryptOut P g sc msg rc rk2 ckR ckS upd, (gs, aux')) :=
    fun sc rk2 ckR ckS upd aux' => by
      dsimp only [decM, hop2DecryptOut, SpkHop2RInDefs.prepHop2DHState]
      cases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc _ with
      | mk res _ => cases res <;> simp [StateT.run_pure]
  let tailM (sc : SenderChain) (T : Pt) (rOpt : Option (Option ℕ × BitVec 256 × BitVec 256)) : Hop2M Pt ℓ (Hop2Out Pt ℓ) :=
    match rOpt with
    | none => return none
    | some (idx1, rkM, ckR) => do
      match ← StateT.lift (hop2SendHalf P hyb idx1 rkM msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey (Dh.dh rc T)) with
      | none => return none | some (idx2, rk2, ckS, pend) => decM sc rk2 ckR ckS ⟨idx2, rc, pend⟩
  have htail_none : ∀ sc rkM ckR aux' T,
      (tailM sc T (some (none, rkM, ckR))).run (gs, aux') = pure (hop2FinishNoneOut P g sc msg rc rkM ckR, (gs, aux')) :=
    fun sc rkM ckR aux' T => by
      dsimp only [tailM, hop2SendHalf, hop2FinishNoneOut]
      cases rootCreateChain P.C rkM msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey with
      | error _ => simp [StateT.run_bind, StateT.run_lift, StateT.run_pure]
      | ok pair => rw [StateT.run_bind, StateT.run_lift, pure_bind]; exact hdecM_run sc pair.1 ckR pair.2.key ⟨none, rc, none⟩ aux'
  set dtVal : Option Pt := match decT msg.senderRatchetKey with
    | none => none | some T => if T = 0 ∨ encT T ≠ msg.senderRatchetKey then none else some T
  let t0 : Ty ASig := .prod (.opt PtT) (.prod .bool (.prod (hop2ChallTy ℓ Pt) (.prod (hop2Tier2AuxTy ℓ Pt)
    (.prod .nat (.prod BV256 (.prod GhostStT (.prod PK (.prod (B 32) BV256))))))))
  let v0Val : t0.denote := (dtVal, (g.session.senderChain.isSome, (chall, (dAux, (t, (coins, (g, (msg.senderRatchetKey, (c, rc)))))))))
  have hnoneP : OracleCompRel (RecvPost gs) (pure (none, dAux) : Hop2Comp Pt _) (pure (none, (gs, aux))) :=
    .pureP ⟨rfl, rfl, haux, fun _ _ _ _ _ h => by cases h⟩
  unfold hop2DHTier2C hop2DH; rw [comp_eval_bind_ret]
  have houter : (Expr.pair (dhTargetPtAtomicE srkE) (.pair (Expr.letE gE (wk1Expr (liftE eSc)))
      (.pair challE (.pair auxE (.pair tE (.pair coinsE (.pair gE (.pair srkE (.pair cE rcE))))))))).eval ρ = v0Val :=
    Prod.ext hdt (Prod.ext hscB (Prod.ext hchallE (Prod.ext hauxE
      (Prod.ext htE (Prod.ext hcoinsE (Prod.ext hgE (Prod.ext hsrkE (Prod.ext hcE hrcE))))))))
  rw [houter, comp_eval_caseOpt, show (Expr.fst (Expr.v0 (O := AOps))).eval (.cons v0Val ρ) = dtVal from rfl]
  dsimp only [dtVal]
  cases hdec : decT msg.senderRatchetKey with
  | none => simp only [comp_eval_ret, StateT.run_pure]; exact hnoneP
  | some T =>
    dsimp only
    by_cases hbad : T = 0 ∨ encT T ≠ msg.senderRatchetKey
    · simp only [hbad, ↓reduceIte, comp_eval_ret, StateT.run_pure]; exact hnoneP
    · simp only [hbad, ↓reduceIte]
      have hv0 : v0Val = (some T, (g.session.senderChain.isSome,
          (chall, (dAux, (t, (coins, (g, (msg.senderRatchetKey, (c, rc))))))))) := by simp [v0Val, dtVal, hdec, hbad]
      rw [hv0]
      let ρT : Env ([PtT, t0] ++ Γ) := .cons T (.cons (some T, (g.session.senderChain.isSome,
        (chall, (dAux, (t, (coins, (g, (msg.senderRatchetKey, (c, rc))))))))) ρ)
      change OracleCompRel _ ((Comp.ite _ _ _).eval ρT) _
      rw [comp_eval_ite, show (Expr.fst (.snd (Expr.v1 (O := AOps)))).eval ρT = g.session.senderChain.isSome from rfl]
      cases hsc : g.session.senderChain with
      | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, comp_eval_ret, StateT.run_pure]; exact hnoneP
      | some sc =>
        simp only [Option.isSome_some, ↓reduceIte]; set Q := Dh.dh coins T
        rw [comp_eval_ite, show (sGroupOp .ptIsZero (sGroupOp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0)) :
            Expr AOps _ .bool).eval ρT = decide (Q = 0) from rfl]
        dsimp only [hop2RecvHalf]
        by_cases hQ0 : Q = 0
        · simp only [hQ0, decide_true, ↓reduceIte, comp_eval_ret, StateT.run_pure, pure_bind]; exact hnoneP
        · simp only [hQ0, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hfinNoneCont : ∀ {tMid : Ty ASig} (u : BitVec 256) (vMid : tMid.denote)
              (auxE' : Expr AOps ([.prod BV256 BV256, tMid, PtT, t0] ++ Γ) (hop2Tier2AuxTy ℓ Pt))
              (aux1 : Hop2Aux Pt) (dAux1 : (hop2Tier2AuxTy ℓ Pt).denote),
              auxE'.eval (.cons ((expandPRG C.F).gen u) (.cons vMid ρT)) = dAux1 →
              Hop2AuxTier2Rel (ℓ := ℓ) encT aux1 dAux1 →
              OracleCompRel (RecvPost gs)
                ((let r3 := .snd (.snd (.snd (.snd (.snd (.snd .v3)))))
                  hop2FinishNoneTier2C M (.fst r3) (.fst (.snd r3)) (.fst (.snd (.snd r3)))
                    (.snd (.snd (.snd r3))) (.fst .v0) (.snd .v0) auxE').eval
                  (.cons (t := .prod BV256 BV256) ((expandPRG C.F).gen u) (.cons vMid ρT)))
                (let (rk', ck) := rootExpand P.C.F (keyToBytes32 u)
                 pure (hop2FinishNoneOut P g sc msg rc rk' ck, (gs, aux1))) := by
            intro tMid u vMid auxE' aux1 dAux1 hauxEv haux1
            let r3 : Expr AOps ([.prod BV256 BV256, tMid, PtT, t0] ++ Γ) _ :=
              .snd (.snd (.snd (.snd (.snd (.snd .v3)))))
            have hfn := hop2FinishNoneTier2C_eval_and_inv M hM (.fst r3) (.fst (.snd r3))
              (.fst (.snd (.snd r3))) (.snd (.snd (.snd r3))) (.fst .v0) (.snd .v0) auxE'
              (.cons (t := .prod BV256 BV256) ((expandPRG C.F).gen u) (.cons vMid ρT))
              idA idB g sc c msg rc ((expandPRG C.F).gen u).1 ((expandPRG C.F).gen u).2 dAux1
              rfl rfl rfl rfl rfl rfl hauxEv hg hsc htry hnone
            rw [hfn.1]; exact .pureP ⟨rfl, rfl, haux1, hfn.2⟩
          rw [comp_eval_ite, show (Expr.lt (.fst (.snd (.snd (.snd (.snd (Expr.v1 (O := AOps))))))) (.nat (k + 1))).eval ρT =
              decide (t ≤ k) from decide_eq_decide.mpr Nat.lt_succ_iff, show hyb.k = k from rfl]
          by_cases htk : t ≤ k
          · simp only [htk, decide_true, ↓reduceIte]
            have hlkMade : (hop2TblGetE (auxMadeTier2 (.fst (.snd (.snd (.snd (Expr.v1 (O := AOps)))))))
                (.fst (.snd (.snd (.snd (.snd .v1)))))
                (sGroupOp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0))).eval ρT =
                aux.made.lookup (t, Q) := by rw [eval_hop2TblGetE]; exact haux.h_made t Q
            rw [comp_eval_caseOpt, hlkMade]
            let rhsLe : Hop2M Pt ℓ (Hop2Out Pt ℓ) := (do
              match (← get).2.made.lookup (t, Dh.dh coins T) with
              | some ck => return some (some (t + 1), (0 : BitVec 256), ck)
              | none =>
                let u ← hop2Lazy t (Dh.dh coins T)
                let (rk', ck) := rootExpand P.C.F (keyToBytes32 u)
                return some (none, rk', ck)) >>= tailM sc T
            cases hmadeLk : aux.made.lookup (t, Q) with
            | none =>
              have hlz := hop2LazyTier2C_rel hinj M hM (.fst (.snd (.snd (.snd .v1))))
                (.fst (.snd (.snd (.snd (.snd .v1)))))
                (sGroupOp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0))
                ρT gs aux dAux t Q haux rfl rfl rfl
              rw [comp_eval_bind]
              have hrhs_none : rhsLe.run (gs, aux) = ((hop2Lazy (Pt := Pt) (ℓ := ℓ) t Q).run (gs, aux) >>= fun r =>
                  let (rk', ck) := rootExpand P.C.F (keyToBytes32 r.1)
                  pure (hop2FinishNoneOut P g sc msg rc rk' ck, (r.2.1, r.2.2))) := by
                dsimp only [rhsLe]; rw [StateT.run_bind, StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
                rw [show Dh.dh coins T = Q from rfl, hmadeLk, StateT.run_bind, bind_assoc]
                refine bind_congr_of_mem_support' _ fun ⟨u, gs1, aux1⟩ hr => ?_
                have hgs1 := hop2Lazy_support_gs gs aux t Q _ hr; subst hgs1
                rw [StateT.run_pure, pure_bind]; exact htail_none sc _ _ aux1 T
              change OracleCompRel _ _ (rhsLe.run (gs, aux)); rw [hrhs_none]
              refine OracleCompRel.bind hlz fun ⟨u, dAux1⟩ ⟨u₂, gs1, aux1⟩ ⟨hu, hgs1, haux1⟩ => ?_
              dsimp only at hu hgs1 haux1; subst hu; subst hgs1; rw [comp_eval_bind_ret]
              exact hfinNoneCont (tMid := .prod BV256 (hop2Tier2AuxTy ℓ Pt)) u (u, dAux1) (.snd .v1) aux1 dAux1 rfl haux1
            | some ckR =>
              let ρCk : Env ([BV256, PtT, t0] ++ Γ) := .cons ckR ρT
              have hsh := hop2SendHalfSomeC_eval M hM k (.fst (.snd (.snd .v2)))
                (.add (.fst (.snd (.snd (.snd (.snd .v2))))) (.nat 1))
                (sGroupOp .ptDh (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))) .v1))
                ρCk P hPC chall (t + 1) (Dh.dh rc T) msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey rfl rfl rfl
              dsimp only; rw [comp_eval_bind, hsh]
              have hrhs_some : rhsLe.run (gs, aux) =
                  (hop2SendHalf P hyb (some (t + 1)) 0 msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey (Dh.dh rc T) >>= fun shOpt =>
                    match shOpt with
                    | none => pure (none, (gs, aux))
                    | some (idx2, rk2, ckS, pend) => pure (hop2DecryptOut P g sc msg rc rk2 ckR ckS ⟨idx2, rc, pend⟩, (gs, aux))) := by
                dsimp only [rhsLe, tailM]; rw [StateT.run_bind, StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
                rw [show Dh.dh coins T = Q from rfl, hmadeLk, StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_lift, bind_assoc]
                refine bind_congr fun shOpt => ?_
                rcases shOpt with _ | ⟨idx2, rk2, ckS, pend⟩
                · simp [StateT.run_pure]
                · exact hdecM_run sc rk2 ckR ckS ⟨idx2, rc, pend⟩ aux
              change OracleCompRel _ _ (rhsLe.run (gs, aux)); rw [hrhs_some]
              refine OracleCompRel.bind_same _ _ _ fun shOpt _ => ?_; rw [comp_eval_caseOpt]
              rcases shOpt with _ | ⟨idx2, rk2, ckS, pend⟩
              · simp only [comp_eval_ret, Expr.eval, Expr.v0, Expr.v3, Env.get, ρT]; exact hnoneP
              · dsimp only [Expr.eval, Expr.v0]; rw [env_get_zero]; dsimp only
                let tShInner : Ty ASig := .prod (.opt .nat) (.prod BV256 (.prod BV256 (.opt (hop2EntryTy ℓ Pt))))
                let ρSh : Env ([tShInner, hop2SendHalfResTy ℓ Pt, BV256, PtT, t0] ++ Γ) :=
                  .cons (idx2, (rk2, (ckS, pend))) (.cons (some (idx2, (rk2, (ckS, pend)))) ρCk)
                have hfd := finishHop2DHAtomicC_eval_and_inv M hM
                  (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v4)))))))
                  (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4))))))))
                  (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4)))))))))
                  (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4)))))))))
                  (.fst (.snd .v0)) .v2 (.fst (.snd (.snd .v0)))
                  (.pair (.fst .v0) (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4))))))))) (.snd (.snd (.snd .v0)))))
                  ρSh idA idB g sc c msg rc rk2 ckR ckS ⟨idx2, rc, pend⟩ rfl rfl rfl rfl rfl rfl rfl rfl hg hsc htry hnone
                rw [comp_eval_bind]; erw [hfd.1]; rw [pure_bind, comp_eval_ret]
                exact .pureP ⟨rfl, rfl, haux, hfd.2⟩
          · simp only [htk, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hstep := hM.stepC_eval (.fst (.fst (.snd (.snd .v1))))
              (sGroupOp .ptDh (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0)) ρT
            change ((M.stepC _ _).eval ρT) = stepOf chall.1 Q at hstep; rw [comp_eval_bind, hstep]
            let rhsGt : Hop2M Pt ℓ (Hop2Out Pt ℓ) := (do
              let u ← StateT.lift (hyb.step (Dh.dh coins T))
              let (rk', ck) := rootExpand P.C.F (keyToBytes32 u)
              return some (none, rk', ck)) >>= tailM sc T
            have hrhs_gt : rhsGt.run (gs, aux) = (stepOf chall.1 Q >>= fun u =>
                let (rk', ck) := rootExpand P.C.F (keyToBytes32 u)
                pure (hop2FinishNoneOut P g sc msg rc rk' ck, (gs, aux))) := by
              dsimp only [rhsGt]; rw [StateT.run_bind, StateT.run_bind, StateT.run_lift]
              simp only [bind_assoc, pure_bind]
              exact bind_congr fun u => by rw [StateT.run_pure, pure_bind]; exact htail_none sc _ _ aux T
            change OracleCompRel _ _ (rhsGt.run (gs, aux)); rw [hrhs_gt]
            refine OracleCompRel.bind_same _ _ _ fun u _ => ?_; rw [comp_eval_bind_ret]
            exact hfinNoneCont (tMid := BV256) u u (.fst (.snd (.snd (.snd .v3)))) aux dAux rfl haux

private theorem hop2RecvTier2C_rel (hinj : Function.Injective encT) (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2Tier2AuxTy ℓ Pt)) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) (ρ : Env Γ) (idA idB : IdentityKey)
    (gs : GS) (chall : BitVec 256 × BitVec 256) (aux : Hop2Aux Pt) (dAux : (hop2Tier2AuxTy ℓ Pt).denote)
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (hchallE : challE.eval ρ = chall) (hauxE : auxE.eval ρ = dAux)
    (hgE : gE.eval ρ = g) (hcE : cE.eval ρ = c) (hrcE : rcE.eval ρ = rc)
    (haux : Hop2AuxTier2Rel (ℓ := ℓ) encT aux dAux) (hg : PartyReachInv C K g) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    let hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
    OracleCompRel (RecvPost gs)
      ((hop2RecvTier2C M k challE auxE gE cE rcE).eval ρ)
      ((hop2Recv P Dh encT decT hyb g c rc).run (gs, aux)) := by
  dsimp only; set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  set hyb : Hop2Hyb Pt := ⟨k, chall, stepOf chall.1⟩
  have hpComp : ∀ {Δ₁ Δ₂ : List (Ty ASig)} {u0 : Ty ASig} (f : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (x : u0.denote) (ρ0 : Env Δ₂),
      AtomicSessionBridge.pullEnv (fun {_} v => Var.succ (f v)) (.cons x ρ0) = AtomicSessionBridge.pullEnv f ρ0 := by
    intro Δ₁ _ _ f x ρ0; induction Δ₁ with
    | nil => rfl | cons _ _ ih => exact congrArg (Env.cons _) (ih (fun v => f (.succ v)))
  have hpId : ∀ {Δ0 : List (Ty ASig)} (ρ0 : Env Δ0), AtomicSessionBridge.pullEnv (fun {_} v => v) ρ0 = ρ0 := by
    intro Δ0 ρ0; induction ρ0 with
    | nil => rfl | cons y ρ0 ih => exact congrArg (Env.cons y) ((hpComp (fun v => v) y ρ0).trans ih)
  have hrealRecv : ∀ {Δ : List (Ty ASig)} (g1 : Expr AOps Δ GhostStT) (c1 : Expr AOps Δ (B 32))
      (rc1 : Expr AOps Δ BV256) (aux1 : Expr AOps Δ (hop2Tier2AuxTy ℓ Pt)) (ρ' : Env Δ),
      g1.eval ρ' = g → c1.eval ρ' = c → rc1.eval ρ' = rc → aux1.eval ρ' = dAux →
      OracleCompRel (RecvPost gs)
        ((Comp.bind (.ret (.pair aux1 .unit))
          (.bind (M.embedCoin (drReceiveAtomicC (coinOnlyIface ℓ Pt)
              (.pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1)))))
            (.caseOpt .v0 (.ret (.pair .none (.fst .v1))) (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2)))))).eval ρ')
        (pure (((sessionSchemeU P ℓ).receive g c rc).map fun r => (r, none), (gs, aux))) := by
    intro Δ g1 c1 rc1 aux1 ρ' hg1 hc1 hrc1 haux1
    rw [comp_eval_bind_ret]
    let ρ'1 : Env ([.prod (hop2Tier2AuxTy ℓ Pt) .unit] ++ Δ) := .cons (dAux, ()) ρ'
    rw [show (Expr.pair aux1 .unit).eval ρ' = (dAux, ()) by simp [Expr.eval, haux1],
      comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM]
    have hdrArg : (Expr.pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1))).eval ρ'1 = (g, (c, rc)) := by
      have hpEnv : AtomicSessionBridge.pullEnv (fun {_} => Var.succ) ρ'1 = ρ' := (hpComp (fun v => v) _ ρ').trans (hpId ρ')
      simp [Expr.eval, renExpr_eval, hpEnv, hg1, hc1, hrc1]
    have hdr := drReceiveAtomicC_eval_params (coinOnlyIface ℓ Pt) _ ρ'1 idA idB (by rw [hdrArg]; exact hg)
    rw [hdrArg] at hdr; rw [hdr, ← liftComp_eq_liftM, liftComp_pure, pure_bind]
    have hev : (Comp.caseOpt (O := AOps) (I := extractPtPrfIface ℓ Pt) .v0 (.ret (.pair .none (.fst .v1)))
        (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2)))).eval (.cons ((sessionSchemeU P ℓ).receive g c rc) ρ'1) =
        pure (hop2OutEnc (ℓ := ℓ) (((sessionSchemeU P ℓ).receive g c rc).map fun r => (r, none)), dAux) := by
      dsimp only [sessionSchemeU]; cases P.receive g c rc with | none => rfl | some quad => rcases quad with ⟨_, _, _, _⟩; rfl
    change OracleCompRel _ ((Comp.caseOpt (O := AOps) (I := extractPtPrfIface ℓ Pt) .v0
      (.ret (.pair .none (.fst .v1))) (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2)))).eval
      (.cons (t := .opt (.prod GhostStT (.prod .nat (.prod .nat PlainT))))
        ((sessionSchemeU P ℓ).receive g c rc) ρ'1)) _
    rw [hev]; refine .pureP ⟨rfl, rfl, haux, fun st' t' i' m' uOpt hout => ?_⟩
    dsimp only [sessionSchemeU] at hout
    cases hpr : P.receive g c rc with
    | none => simp [hpr] at hout
    | some quad =>
      rcases quad with ⟨st0, _, _, _⟩; rw [hpr] at hout; injection hout with hpair
      have hst_eq : st0 = st' := (Prod.mk.inj (Prod.mk.inj hpair).1).1
      subst hst_eq; exact partyReachInv_receive C K rfl rfl hg hpr
  unfold hop2RecvTier2C hop2Recv; rw [comp_eval_bind_ret]
  let t0 : Ty ASig := .prod (hop2ChallTy ℓ Pt) (.prod (hop2Tier2AuxTy ℓ Pt) (.prod GhostStT (.prod (B 32) BV256)))
  let ρ0 : Env ([t0] ++ Γ) := .cons (chall, (dAux, (g, (c, rc)))) ρ
  rw [show (Expr.pair challE (.pair auxE (.pair gE (.pair cE rcE)))).eval ρ =
      (chall, (dAux, (g, (c, rc)))) by simp [Expr.eval, hchallE, hauxE, hgE, hcE, hrcE],
    comp_eval_caseOpt, show P.codec = protoSignalCodec from rfl,
    show (sPureOp .signalMsgParse (.fst (.snd (.snd (.snd .v0)))) : Expr AOps _ _).eval ρ0 =
      match SignalMessage.tryFrom protoSignalCodec c with
      | .ok m => some ((m.messageVersion, (m.senderRatchetKey, (m.counter, m.previousCounter))),
          (m.ciphertext.take c.length, (m.pqRatchet.take c.length, m.addresses.map (·.take c.length))))
      | .error _ => none from rfl]
  cases htry : SignalMessage.tryFrom protoSignalCodec c with
  | error _ => simp only [comp_eval_ret, StateT.run_pure]; exact .pureP ⟨rfl, rfl, haux, fun _ _ _ _ _ h => by cases h⟩
  | ok msg =>
    dsimp only
    let ρ1 : Env ([ReductionDsl.signalParsedT, t0] ++ Γ) := .cons
      (((msg.messageVersion, (msg.senderRatchetKey, (msg.counter, msg.previousCounter))),
        (msg.ciphertext.take c.length, (msg.pqRatchet.take c.length, msg.addresses.map (·.take c.length))))) ρ0
    have hpB : partyToBool g.party = partyEnc g.party := by cases g.party <;> rfl
    have hpGetIdx : (pGet (auxIdxTier2 (.fst (.snd (Expr.v1 (O := AOps)))))
        (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v1)))))).eval ρ1 = aux.idx g.party :=
      pGet_eval (S' := ASig) (O' := AOps) (t := .opt .nat) _ _ ρ1 aux.idx g.party
        (by simpa [auxIdxTier2, Expr.eval, Expr.v1, Env.get, ρ1, ρ0] using haux.h_idx.symm) hpB
    rw [comp_eval_caseOpt, hpGetIdx, StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
    cases aux.idx g.party with
    | none => rw [StateT.run_pure]; exact hrealRecv _ _ _ _ ρ1 rfl rfl rfl rfl
    | some t =>
      dsimp only; let ρ2 : Env ([.nat, ReductionDsl.signalParsedT, t0] ++ Γ) := .cons t ρ1
      set eNeeds := needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
      have hneeds : (Expr.letE (.pair (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1)))) (wk1Expr (liftE eNeeds))).eval ρ2 =
          (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone := by
        rw [letE_eval, wk1Expr_eval]
        change (liftE eNeeds).eval (liftEnv (Pt := Pt) (.cons (g, msg.senderRatchetKey) .nil)) = _
        rw [liftExpr_eval]; exact eval_needsDHE2EE g msg.senderRatchetKey hg.receiverChains_le
      rw [comp_eval_ite, hneeds]
      by_cases hnone : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true
      · simp only [hnone, ↓reduceIte]
        have hpCoins : (pGet (auxCoinsTier2 (.fst (.snd (Expr.v2 (O := AOps)))))
            (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v2)))))).eval ρ2 = aux.coins g.party :=
          pGet_eval (S' := ASig) (O' := AOps) (t := BV256) _ _ ρ2 aux.coins g.party
            (by simpa [auxCoinsTier2, Expr.eval, Expr.v2, Env.get, ρ2, ρ1, ρ0] using haux.h_coins.symm) hpB
        exact hop2DHTier2C_rel hinj M hM k (.fst .v2) (.fst (.snd .v2)) .v0
          (pGet (auxCoinsTier2 (.fst (.snd .v2))) (.fst (sPureOp .ghostStateSplit (.fst (.snd (.snd .v2))))))
          (.fst (.snd (.snd .v2))) (.fst (.snd (.fst .v1))) (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2))))
          ρ2 idA idB gs chall aux dAux t (aux.coins g.party) g c msg rc
          rfl rfl rfl hpCoins rfl rfl rfl rfl haux hg htry hnone
      · simp only [hnone, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
        exact hrealRecv _ _ _ _ ρ2 rfl rfl rfl rfl

end Hop2Tier2OpsEval

section Hop2Tier2Reductions

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "HMode" =>
  Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "GS" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "Pspqr" => paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
local notation "smSpec" => CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
local notation "liftE" =>
  liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "stS" => stSTier2 C K Dh encPt encT decT lam
local notation "stGs" => stGsTier2 C K Dh encPt encT decT lam
local notation "stAux" => stAuxTier2 C K Dh encPt encT decT lam
local notation "stChall" => stChallTier2 C K Dh encPt encT decT lam
local notation "stMk" => stMkTier2 C K Dh encPt encT decT lam

abbrev Hop2FullArmPost (sq : (smSpec).Domain) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (r₁ : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote × (hop2Tier2FullStTy ℓ Pt).denote)
    (r₂ : (smSpec).Range sq × (GS × Hop2Aux Pt)) : Prop :=
  (e2eSessionCodec ℓ Pt).rdec sq r₁.1 = r₂.1 ∧
  Hop2FullTier2Rel (ℓ := ℓ) encT s chall r₂.2 r₁.2 ∧
  (∀ Q' : Party, PartyReachInv C K (r₂.2.1.st Q'))

abbrev Hop2GsArmPost (sq : (smSpec).Domain) (aux : Hop2Aux Pt)
    (r₁ : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote × (tier2GsTy ℓ Pt).denote)
    (r₂ : (smSpec).Range sq × (GS × Hop2Aux Pt)) : Prop :=
  (e2eSessionCodec ℓ Pt).rdec sq r₁.1 = r₂.1 ∧ r₂.2.2 = aux ∧
  (∃ d' : Tier2Gs ℓ, r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2.1 d') ∧
  (∀ Q' : Party, PartyReachInv C K (r₂.2.1.st Q'))

theorem compCoinToPrf_hop2DlArmTier2C (k : ℕ) :
    compCoinToPrf
      (hop2DlArmTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
        (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) k) =
      hop2DlArmTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
        (prgLiftedMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) k := rfl

theorem compCoinToPrf_hop2IjArmTier2C (qep k : ℕ) :
    compCoinToPrf
      (hop2IjArmTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
        (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qep k) =
      hop2IjArmTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
        (prgLiftedMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qep k := rfl

theorem redCoinToPrf_hop2GameRedTier2_prgCoinMode (qep k : ℕ) :
    redCoinToPrf
      (hop2GameRedTier2 (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
        (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qep k) =
      hop2GameRedTier2 (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
        (prgLiftedMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) qep k := by
  simp only [redCoinToPrf, hop2GameRedTier2, hop2StepTier2C, compCoinToPrf, compCoinToPrf_wk1Comp,
    compCoinToPrf_hop2DlArmTier2C, compCoinToPrf_hop2IjArmTier2C]; rfl

/-- Simulation invariant for `hop2GameRedTier2` combining `Hop2FullTier2Rel` and `PartyReachInv`. -/
@[expose] def Hop2Tier2SimRel (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (_m : ℕ) (stV : (hop2Tier2FullStTy ℓ Pt).denote) (ga : GS × Hop2Aux Pt) : Prop :=
  Hop2FullTier2Rel (ℓ := ℓ) encT s chall ga stV ∧ (∀ Q : Party, PartyReachInv C K (ga.1.st Q))

private theorem oracleCompRel_hop2Lift {α β : Type} (P_out : α → β → Prop)
    (oa : Hop2Comp Pt (α × (tier2GsTy ℓ Pt).denote))
    (m : StateT GS ProbComp β) (gs : GS) (aux : Hop2Aux Pt)
    (h : OracleCompRel
      (fun (r₁ : α × (tier2GsTy ℓ Pt).denote) (r₂ : β × GS) =>
        P_out r₁.1 r₂.1 ∧
        (∃ d' : Tier2Gs ℓ, r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2 d') ∧
        (∀ Q' : Party, PartyReachInv C K (r₂.2.st Q')))
      oa (liftM (m.run gs) : Hop2Comp Pt _)) :
    OracleCompRel
      (fun r₁ r₂ => P_out r₁.1 r₂.1 ∧ r₂.2.2 = aux ∧
        (∃ d' : Tier2Gs ℓ, r₁.2 = tier2GsEnc Pt d' ∧ Tier2GsRel ℓ r₂.2.1 d') ∧
        (∀ Q' : Party, PartyReachInv C K (r₂.2.1.st Q')))
      oa ((hop2Lift (Pt := Pt) m).run (gs, aux)) := by
  change OracleCompRel _ oa ((liftM (m.run gs) : Hop2Comp Pt _) >>= fun r => pure (r.1, (r.2, aux)))
  rw [← bind_pure oa]
  exact OracleCompRel.bind h fun r₁ r₂ ⟨h1, h2, h3⟩ => .pureP ⟨h1, rfl, h2, h3⟩

theorem hop2TrArmTier2C_rel (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (qep : ℕ) {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt))
    (trArg : Expr AOps Γ (.prod .bool (.prod PlainT (.opt BV512)))) (ρ : Env Γ)
    (Q : Party) (msg : Plain ℓ) (optR : Option (BitVec 512))
    (d : Tier2Gs ℓ) (gs : GS) (aux : Hop2Aux Pt)
    (hgsE : gsE.eval ρ = tier2GsEnc Pt d) (htrE : trArg.eval ρ = (partyEnc Q, (msg, optR)))
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q')) :
    OracleCompRel (Hop2GsArmPost C K (.inl (.inl (.inl (.inl (Q, msg, optR))))) aux)
      ((hop2TrArmTier2C C K Dh encPt encT decT lam M qep gsE trArg).eval ρ)
      ((hop2Lift (Pt := Pt) (transmitR (sessionSchemeU Pspqr ℓ)
        3 qep (configRefuseEarlyBobCorr (Pt := Pt) decT encT) (Q, msg, optR))).run (gs, aux)) := by
  let sq : (smSpec).Domain := .inl (.inl (.inl (.inl (Q, msg, optR))))
  apply oracleCompRel_hop2Lift C K
    (fun (x : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) (y : Option Bytes) =>
      (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inl (.inl (Q, msg, optR))))) x = y)
  rw [hop2TrArmTier2C, comp_eval_bind, comp_eval_ret, pure_bind, pair_eval, hgsE, htrE, transmitR_run_liftM]
  refine tier2SendOuter_rel (tArg := .prod PlainT (.opt BV512)) C K Dh encPt encT decT lam qep
    ((e2eSessionCodec ℓ Pt).rdec sq) (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
    _ _ _ ρ Q (msg, optR) optR d gs hrel hinv (tier2SamIfNec512C_eval M hM _ _ optR rfl) ?_
  intro coins bad gs₁ d₁ hrel₁ hinv₁
  refine tier2SendRecord_rel C K Dh encPt encT decT idA idB lam _ (.fst (.snd (.snd .v3))) _
    (fun x y => (e2eSessionCodec ℓ Pt).rdec sq x = y)
    (fun ct => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some ct))
    Q msg coins false d₁ gs₁ rfl rfl ?_ (fun _ => rfl) hrel₁ hinv₁
  have hinp : (Expr.pair (pGet (gsStTier2E .v0) (.fst (.snd .v2)))
      (.pair (.fst (.snd (.snd .v2))) (.fst .v1)) : Expr AOps _ (.prod GhostStT (.prod PlainT BV512))).eval
      (.cons (t := tier2GsTy ℓ Pt) (tier2GsEnc Pt d₁)
        (.cons (t := .prod BV512 .bool) (coins, bad)
          (.cons (t := .prod (tier2GsTy ℓ Pt) (.prod .bool (.prod PlainT (.opt BV512))))
            (tier2GsEnc Pt d, (partyEnc Q, (msg, optR))) ρ))) = (gs₁.st Q, (msg, coins)) := by
    rw [pair_eval, eval_pGet_gsStTier2E _ _ _ d₁ Q rfl rfl, hrel₁.h_st]; rfl
  rw [hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM,
    drSendAtomicC_eval_params (coinOnlyIface ℓ Pt) _ _ idA idB (by rw [hinp]; exact hinv₁ Q),
    hinp, ← liftComp_eq_liftM, liftComp_pure]; rfl

theorem hop2ChArmTier2C_rel (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (qep : ℕ) {Γ : List (Ty ASig)} (gsE : Expr AOps Γ (tier2GsTy ℓ Pt))
    (chArg : Expr AOps Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) (ρ : Env Γ)
    (Q : Party) (m₀ m₁ : Plain ℓ) (optR : Option (BitVec 512))
    (d : Tier2Gs ℓ) (gs : GS) (aux : Hop2Aux Pt)
    (hgsE : gsE.eval ρ = tier2GsEnc Pt d) (hchE : chArg.eval ρ = (partyEnc Q, (m₀, (m₁, optR))))
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q')) :
    OracleCompRel (Hop2GsArmPost C K (.inl (.inl (.inl (.inr (Q, m₀, m₁, optR))))) aux)
      ((hop2ChArmTier2C C K Dh encPt encT decT lam M qep gsE chArg).eval ρ)
      ((hop2Lift (Pt := Pt) (challR (sessionSchemeU Pspqr ℓ)
        3 qep (configRefuseEarlyBobCorr (Pt := Pt) decT encT) (Q, m₀, m₁, optR))).run (gs, aux)) := by
  let sq : (smSpec).Domain := .inl (.inl (.inl (.inr (Q, m₀, m₁, optR))))
  apply oracleCompRel_hop2Lift C K
    (fun (x : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote) (y : Option Bytes) =>
      (e2eSessionCodec ℓ Pt).rdec (.inl (.inl (.inl (.inr (Q, m₀, m₁, optR))))) x = y)
  rw [hop2ChArmTier2C, comp_eval_bind, comp_eval_ret, pure_bind, pair_eval, hgsE, hchE, challR_run_liftM]
  refine tier2SendOuter_rel (tArg := .prod PlainT (.prod PlainT (.opt BV512))) C K Dh encPt encT decT lam qep
    ((e2eSessionCodec ℓ Pt).rdec sq) (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
    _ _ _ ρ Q (m₀, (m₁, optR)) optR d gs hrel hinv (tier2SamIfNec512C_eval M hM _ _ optR rfl) ?_
  intro coins bad gs₁ d₁ hrel₁ hinv₁
  refine tier2SafeChGate_rel (tArg := .prod PlainT (.prod PlainT (.opt BV512)))
    C K Dh encPt encT decT idA idB lam
    ((e2eSessionCodec ℓ Pt).rdec sq) (fun w => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq w)
    _ ρ Q (m₀, (m₁, optR)) m₀ m₁ coins bad d d₁ gs gs₁ hrel hinv hrel₁ ?_
  refine tier2SendRecord_rel C K Dh encPt encT decT idA idB lam _
    (.ite (gsBTier2E (.fst .v3)) (.fst (.snd (.snd (.snd .v3)))) (.fst (.snd (.snd .v3)))) _
    (fun x y => (e2eSessionCodec ℓ Pt).rdec sq x = y)
    (fun ct => e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some ct))
    Q (if gs.b then m₁ else m₀) coins true d₁ gs₁ rfl rfl ?_
    (fun _ => by simp only [Expr.eval, gsBTier2E, tier2GsEnc, Env.get, Expr.v3]; rw [hrel.h_b]) hrel₁ hinv₁
  have hinp : (Expr.pair (pGet (gsStTier2E .v0) (.fst (.snd .v2)))
      (.pair (.ite (gsBTier2E (.fst .v2)) (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))) (.fst .v1)) :
      Expr AOps _ (.prod GhostStT (.prod PlainT BV512))).eval
      (.cons (t := tier2GsTy ℓ Pt) (tier2GsEnc Pt d₁)
        (.cons (t := .prod BV512 .bool) (coins, bad)
          (.cons (t := .prod (tier2GsTy ℓ Pt) (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))))
            (tier2GsEnc Pt d, (partyEnc Q, (m₀, (m₁, optR)))) ρ))) =
      (gs₁.st Q, (if gs.b then m₁ else m₀, coins)) := by
    rw [pair_eval, eval_pGet_gsStTier2E _ _ _ d₁ Q rfl rfl, hrel₁.h_st]
    change (gs₁.st Q, ((if (gsBTier2E (.fst .v2)).eval _ then m₁ else m₀), coins)) = _
    rw [eval_gsBTier2E _ _ d rfl, hrel.h_b]
  rw [hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM,
    drSendAtomicC_eval_params (coinOnlyIface ℓ Pt) _ _ idA idB (by rw [hinp]; exact hinv₁ Q),
    hinp, ← liftComp_eq_liftM, liftComp_pure]; rfl

theorem hop2CrArmTier2E_rel {Γ : List (Ty ASig)}
    (gsE : Expr AOps Γ (tier2GsTy ℓ Pt)) (crArg : Expr AOps Γ .bool) (ρ : Env Γ)
    (Q : Party) (d : Tier2Gs ℓ) (gs : GS) (aux : Hop2Aux Pt)
    (hgsE : gsE.eval ρ = tier2GsEnc Pt d) (hcrE : crArg.eval ρ = partyEnc Q)
    (hrel : Tier2GsRel ℓ gs d) (hinv : ∀ Q', PartyReachInv C K (gs.st Q')) :
    OracleCompRel (Hop2GsArmPost C K (.inr Q) aux)
      (pure ((hop2CrArmTier2E C K Dh encPt encT decT lam gsE crArg).eval ρ) : Hop2Comp Pt _)
      ((hop2Lift (Pt := Pt) (ℓ := ℓ) (corrR (configRefuseEarlyBobCorr (Pt := Pt) decT encT) Q)).run (gs, aux)) := by
  apply oracleCompRel_hop2Lift C K (fun x y => (e2eSessionCodec ℓ Pt).rdec (.inr Q) x = y)
  rw [hop2CrArmTier2E, letE_eval, pair_eval, hgsE, hcrE]
  exact tier2CrArm_pure_rel C K Dh encPt encT decT lam (.fst .v0) (.snd .v0)
    (.cons (tier2GsEnc Pt d, partyEnc Q) ρ) Q d gs rfl rfl hrel hinv

private theorem eval_hop2BadAt_tier2 {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32)) (ρ : Env Γ)
    (s : BitVec 256) (g : GhostState Bytes) (c : Bytes)
    (hs : sE.eval ρ = s) (hg : gE.eval ρ = g) (hc : cE.eval ρ = c) (hinv : PartyReachInv C K g) :
    (Expr.letE (.pair sE (.pair gE cE))
      (wk1Expr (liftE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)))) :
      Expr AOps Γ .bool).eval ρ = hop2BadAt Pspqr s g c := by
  rw [letE_eval, wk1Expr_eval, pair_eval, pair_eval, hs, hg, hc]
  change (liftE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))).eval
    (liftEnv (Pt := Pt) (.cons (s, (g, c)) .nil)) = _
  rw [liftExpr_eval]
  exact eval_hop2BadAtE2EE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)
    Pspqr rfl rfl s g c hinv.receiverChains_le (hinv.aligned.trans_le hinv.receiverChains_le)

private theorem hop2DlIjRecv_rel (hinj : Function.Injective encT) (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (k : ℕ) {Γ : List (Ty ASig)}
    (rdecF : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote → Option (RecvResult (Plain ℓ)))
    (hsq_rej : rdecF (none, (some (recvResultEnc .rejected), none)) = some .rejected)
    (challE : Expr AOps (BV256 :: Γ) (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps (BV256 :: Γ) (hop2Tier2AuxTy ℓ Pt))
    (gE : Expr AOps (BV256 :: Γ) GhostStT) (cE : Expr AOps (BV256 :: Γ) (B 32))
    (rejStE : Expr AOps (hop2RecvResTier2Ty ℓ Pt :: BV256 :: Γ) (hop2Tier2FullStTy ℓ Pt))
    (someC : Comp AOps (extractPtPrfIface ℓ Pt)
      (.prod (.prod GhostStT (.prod .nat (.prod .nat PlainT))) (.opt (hop2UpdTy ℓ Pt)) ::
        hop2RecvResTier2Ty ℓ Pt :: BV256 :: Γ) (.prod (smRT GhostStT) (hop2Tier2FullStTy ℓ Pt)))
    (rhsPost : Hop2Out Pt ℓ × (GS × Hop2Aux Pt) →
      Hop2Comp Pt (Option (RecvResult (Plain ℓ)) × (GS × Hop2Aux Pt)))
    (ρ : Env Γ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256) (Q : Party) (c : Bytes)
    (gs : GS) (aux : Hop2Aux Pt) (dAux : (hop2Tier2AuxTy ℓ Pt).denote)
    (haux : Hop2AuxTier2Rel (ℓ := ℓ) encT aux dAux)
    (hinv : ∀ Q', PartyReachInv C K (gs.st Q'))
    (hchallE : ∀ rc, challE.eval (.cons rc ρ) = chall) (hauxE : ∀ rc, auxE.eval (.cons rc ρ) = dAux)
    (hgE : ∀ rc, gE.eval (.cons rc ρ) = gs.st Q) (hcE : ∀ rc, cE.eval (.cons rc ρ) = c)
    (hrhsNone : ∀ gs2 aux2, rhsPost (none, (gs2, aux2)) = pure (some .rejected, (gs2, aux2)))
    (hrej : ∀ rc aux2 dAux2, Hop2AuxTier2Rel (ℓ := ℓ) encT aux2 dAux2 →
      Hop2FullTier2Rel (ℓ := ℓ) encT s chall (gs, aux2) (rejStE.eval (.cons (none, dAux2) (.cons rc ρ))))
    (hsome : ∀ rc st' t' i' m' uOpt aux2 dAux2,
      PartyReachInv C K st' → Hop2AuxTier2Rel (ℓ := ℓ) encT aux2 dAux2 →
      OracleCompRel
        (fun r₁ r₂ => rdecF r₁.1 = r₂.1 ∧ Hop2FullTier2Rel (ℓ := ℓ) encT s chall r₂.2 r₁.2 ∧
          (∀ Q' : Party, PartyReachInv C K (r₂.2.1.st Q')))
        (someC.eval (.cons ((st', (t', (i', m'))), uOpt.map (hop2UpdEnc (ℓ := ℓ)))
          (.cons (some ((st', (t', (i', m'))), uOpt.map (hop2UpdEnc (ℓ := ℓ))), dAux2) (.cons rc ρ))))
        (rhsPost (some ((st', t', i', m'), uOpt), (gs, aux2)))) :
    OracleCompRel
      (fun r₁ r₂ => rdecF r₁.1 = r₂.1 ∧ Hop2FullTier2Rel (ℓ := ℓ) encT s chall r₂.2 r₁.2 ∧
        (∀ Q' : Party, PartyReachInv C K (r₂.2.1.st Q')))
      ((Comp.bind (M.embedCoin draw256Coin)
        (.bind (hop2RecvTier2C M k challE auxE gE cE .v0)
          (.caseOpt (.fst .v0) (.ret (.pair (tier2SmRRecvE (.some tier2RecvRejE)) rejStE)) someC))).eval ρ)
      ((hop2Unif (Pt := Pt) : Hop2Comp Pt (BitVec 256)) >>= fun rc =>
        (hop2Recv Pspqr Dh encT decT ⟨k, chall, stepOf chall.1⟩ (gs.st Q) c rc).run (gs, aux) >>= fun r =>
          rhsPost r) := by
  have hunif : (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : Hop2Comp Pt (BitVec 256)) = hop2Unif (Pt := Pt) := rfl
  rw [comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, draw256Coin_eval, hunif]
  refine OracleCompRel.bind_same _ _ _ fun rc _ => ?_
  have hrcv := hop2RecvTier2C_rel hinj M hM k challE auxE gE cE .v0 (.cons rc ρ) idA idB
    gs chall aux dAux (gs.st Q) c rc (hchallE rc) (hauxE rc) (hgE rc) (hcE rc) rfl haux (hinv Q)
  rw [comp_eval_bind]
  refine OracleCompRel.bind hrcv fun ⟨outEnc, dAux2⟩ ⟨res, gs2, aux2⟩ ⟨hout, hgs2, haux2, hstInv⟩ => ?_
  dsimp only at hout hgs2 haux2 hstInv; subst outEnc; subst gs2
  rcases res with _ | ⟨⟨st', t', i', m'⟩, uOpt⟩
  · change OracleCompRel _ ((Comp.caseOpt (.fst .v0) _ _).eval (.cons (none, dAux2) (.cons rc ρ))) _
    rw [comp_eval_caseOpt, comp_eval_ret, hrhsNone]
    refine .pureP ⟨?_, hrej rc aux2 dAux2 haux2, hinv⟩
    rw [pair_eval, eval_tier2SmRRecvE]; dsimp only [Expr.eval]; rw [eval_tier2RecvRejE]; exact hsq_rej
  · change OracleCompRel _ ((Comp.caseOpt (.fst .v0) _ _).eval
      (.cons (t := hop2RecvResTier2Ty ℓ Pt) (some ((st', (t', (i', m'))), uOpt.map (hop2UpdEnc (ℓ := ℓ))), dAux2) (.cons rc ρ))) _
    rw [comp_eval_caseOpt]
    exact hsome rc st' t' i' m' uOpt aux2 dAux2 (hstInv st' t' i' m' uOpt rfl) haux2

theorem hop2DlArmTier2C_rel (hinj : Function.Injective encT) (hℓ : ℓ < 10 ^ 6)
    (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (k : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256) (Q : Party) (c : Bytes)
    (stV : (hop2Tier2FullStTy ℓ Pt).denote) (gs : GS) (aux : Hop2Aux Pt)
    (hfull : Hop2FullTier2Rel (ℓ := ℓ) encT s chall (gs, aux) stV)
    (hinv : ∀ Q', PartyReachInv C K (gs.st Q')) :
    OracleCompRel (Hop2FullArmPost C K encT (.inl (.inl (.inr (Q, c)))) s chall)
      ((hop2DlArmTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M k).eval
        (Env.cons (S := ASig) (stV, (partyEnc Q, c)) .nil))
      ((hop2Deliver Pspqr Dh encT decT s ⟨k, chall, stepOf chall.1⟩ (Q, c)).run (gs, aux)) := by
  rcases stV with ⟨sV, gsV, dAux, challV⟩
  rcases hfull with ⟨hsV, ⟨d, hgsV, hrel⟩, haux, hchallV⟩
  dsimp only at hsV hgsV hrel haux hchallV; subst sV; subst gsV; subst challV
  let sq : (smSpec).Domain := .inl (.inl (.inr (Q, c)))
  let t0 : Ty ASig := .prod (hop2Tier2FullStTy ℓ Pt) (.prod .bool (B 32))
  let ρ₀ : Env (S := ASig) [t0] := .cons ((s, (tier2GsEnc Pt d, (dAux, chall))), (partyEnc Q, c)) .nil
  have hnoneOut : OracleCompRel (Hop2FullArmPost C K encT sq s chall)
      (pure ((Expr.pair (tier2SmRRecvE (O := AOps) .none) (.fst .v0)).eval ρ₀) : Hop2Comp Pt _)
      (pure (none, (gs, aux))) := by
    refine .pureP ⟨?_, ⟨rfl, ⟨d, rfl, hrel⟩, haux, rfl⟩, hinv⟩
    rw [pair_eval, eval_tier2SmRRecvE]; exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq none
  rw [hop2DlArmTier2C, comp_eval_ite, eval_gsWinTier2E _ ρ₀ d rfl, hrel.h_win]
  unfold hop2Deliver; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hwin : gs.win = true
  · simp only [hwin, ↓reduceIte, comp_eval_ret, StateT.run_pure]; exact hnoneOut
  · simp only [Bool.not_eq_true] at hwin; simp only [hwin, Bool.false_eq_true, ↓reduceIte]
    have hnotQ : (Expr.not (.fst (.snd (Expr.v0 (O := AOps)))) : Expr AOps [t0] .bool).eval ρ₀ = partyEnc Q.other := by cases Q <;> rfl
    rw [comp_eval_caseOpt, eval_inTransitTier2E _ _ _ ρ₀ d Q.other rfl hnotQ,
      show (Expr.snd (.snd (Expr.v0 (O := AOps))) : Expr AOps [t0] (B 32)).eval ρ₀ = c from rfl,
      hrel.inTransit_eq hℓ Q.other c]
    cases hit : gs.inTransit Q.other c with
    | none => simp only [Option.map_none, comp_eval_ret, StateT.run_pure]; exact hnoneOut
    | some r =>
      simp only [Option.map_some, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      let ρ₁ : Env (S := ASig) [tier2RecTy ℓ Pt, t0] := .cons (tier2RecEnc r) ρ₀
      refine hop2DlIjRecv_rel C K Dh encPt encT decT idA idB lam hinj M hM k ((e2eSessionCodec ℓ Pt).rdec sq)
        (e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some .rejected))
        (stChall (.fst .v2)) (stAux (.fst .v2)) (pGet (gsStTier2E (stGs (.fst .v2))) (.fst (.snd .v2)))
        (.snd (.snd .v2)) (stMk (stS (.fst .v3)) (stGs (.fst .v3)) (.snd .v0) (stChall (.fst .v3)))
        _ _ ρ₁ s chall Q c gs aux dAux haux hinv (fun _ => rfl) (fun _ => rfl)
        (fun rc => by rw [eval_pGet_gsStTier2E _ _ _ d Q rfl rfl, hrel.h_st]) (fun _ => rfl) ?_
        (fun _ _ _ haux2 => ⟨rfl, ⟨d, rfl, hrel⟩, haux2, rfl⟩) ?_
      · intro _ _; rfl
      intro rc st' t' i' m' uOpt aux2 dAux2 hst' haux2
      rw [comp_eval_ret]; simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
      let tQuad : Ty ASig := .prod (.prod GhostStT (.prod .nat (.prod .nat PlainT))) (.opt (hop2UpdTy ℓ Pt))
      let ρ₄ : Env (S := ASig) [tQuad, hop2RecvResTier2Ty ℓ Pt, BV256, tier2RecTy ℓ Pt, t0] :=
        .cons ((st', (t', (i', m'))), uOpt.map (hop2UpdEnc (ℓ := ℓ)))
          (.cons (some ((st', (t', (i', m'))), uOpt.map (hop2UpdEnc (ℓ := ℓ))), dAux2) (.cons rc ρ₁))
      have hrpos : (tier2RecPos .v3 : Expr AOps _ posTy).eval ρ₄ = posEnc r.pos := eval_tier2RecPos _ ρ₄ r rfl
      have hch : (gsChallTier2E (stGs (.fst .v4)) (tier2RecPos .v3) : Expr AOps _ .bool).eval ρ₄ = gs.chall.contains r.pos := by
        rw [eval_gsChallTier2E _ _ ρ₄ d r.pos rfl hrpos, hrel.challContains_eq r.pos]
      have hmOut : (Expr.ite (gsChallTier2E (stGs (.fst .v4)) (tier2RecPos .v3))
          .none (.some (.snd (.snd (.snd (.fst .v0))))) : Expr AOps _ (.opt PlainT)).eval ρ₄ =
          (if gs.chall.contains r.pos then none else some m') := by dsimp only [Expr.eval]; rw [hch]; split_ifs <;> rfl
      have hbadAt := eval_hop2BadAt_tier2 C K Dh encPt encT decT idA idB lam (stS (.fst .v4))
        (pGet (gsStTier2E (stGs (.fst .v4))) (.fst (.snd .v4))) (.snd (.snd .v4)) ρ₄ s (gs.st Q) c rfl
        (by rw [eval_pGet_gsStTier2E _ _ _ d Q rfl rfl, hrel.h_st]) rfl (hinv Q)
      have hcommRel := hop2AuxTier2Rel_commit (C := C) (K := K) (Dh := Dh) (encPt := encPt) (decT := decT) (lam := lam)
        (Q := Q) (uOpt := uOpt) hinj (.snd .v1) (.fst (.snd .v4)) (.snd .v0) ρ₄ haux2 rfl rfl rfl
      have hacc := eval_acceptCiphertextTier2E (O := AOps) (stGs (.fst .v4)) (.fst (.snd .v4)) (.fst (.fst .v0))
        (tier2RecPos .v3) ρ₄ d Q r.pos rfl rfl hrpos
      refine .pureP ⟨?_, ⟨rfl, ⟨d.accept Q st' r.pos, hacc, tier2GsRel_accept_preserves hrel Q st' r.pos⟩,
        hop2AuxTier2Rel_setBad (hop2CommitTier2E (.snd .v1) (.fst (.snd .v4)) (.snd .v0)) _ ρ₄ hcommRel rfl
          (by rw [orE_eval, eval_auxBadTier2 (.snd .v1) ρ₄ haux2 rfl, hbadAt]), rfl⟩,
        partyReachInv_accept C K hinv Q hst' r.pos⟩
      rw [pair_eval, eval_tier2SmRRecvE]; dsimp only [Expr.eval]; rw [eval_tier2RecvAccE, hmOut]
      exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some (.accepted t' i' (if gs.chall.contains r.pos then none else some m')))

theorem hop2IjArmTier2C_rel (hinj : Function.Injective encT) (hℓ : ℓ < 10 ^ 6)
    (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (qep k : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256) (Q : Party) (c : Bytes)
    (stV : (hop2Tier2FullStTy ℓ Pt).denote) (gs : GS) (aux : Hop2Aux Pt)
    (hfull : Hop2FullTier2Rel (ℓ := ℓ) encT s chall (gs, aux) stV)
    (hinv : ∀ Q', PartyReachInv C K (gs.st Q')) :
    OracleCompRel (Hop2FullArmPost C K encT (.inl (.inr (Q, c))) s chall)
      ((hop2IjArmTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M qep k).eval
        (Env.cons (S := ASig) (stV, (partyEnc Q, c)) .nil))
      ((hop2Inject Pspqr Dh encT decT qep s ⟨k, chall, stepOf chall.1⟩ (Q, c)).run (gs, aux)) := by
  rcases stV with ⟨sV, gsV, dAux, challV⟩
  rcases hfull with ⟨hsV, ⟨d, hgsV, hrel⟩, haux, hchallV⟩
  dsimp only at hsV hgsV hrel haux hchallV; subst sV; subst gsV; subst challV
  let sq : (smSpec).Domain := .inl (.inr (Q, c))
  let t0 : Ty ASig := .prod (hop2Tier2FullStTy ℓ Pt) (.prod .bool (B 32))
  let ρ₀ : Env (S := ASig) [t0] := .cons ((s, (tier2GsEnc Pt d, (dAux, chall))), (partyEnc Q, c)) .nil
  have hrefuse := tier2InjGuard_eval C K Dh encPt encT decT lam hℓ
    (stGs (.fst .v0)) (.not (.fst (.snd .v0))) (.snd (.snd .v0))
    (tier2CurveOp .checkRatchetKeyOnCurve (.snd (.snd .v0))) ρ₀ d gs Q c hrel rfl (by cases Q <;> rfl) rfl rfl
  rw [hop2IjArmTier2C, comp_eval_ite, hrefuse]; unfold hop2Inject
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases href : (gs.win || (gs.inTransit Q.other c).isSome || !(gs.safeInj 3) || !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
  · simp only [href, ↓reduceIte, comp_eval_ret, StateT.run_pure]
    refine .pureP ⟨?_, ⟨rfl, ⟨d, rfl, hrel⟩, haux, rfl⟩, hinv⟩
    rw [pair_eval, eval_tier2SmRRecvE]; exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq none
  · simp only [Bool.not_eq_true] at href
    simp only [href, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    refine hop2DlIjRecv_rel C K Dh encPt encT decT idA idB lam hinj M hM k ((e2eSessionCodec ℓ Pt).rdec sq)
      (e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some .rejected))
      (stChall (.fst .v1)) (stAux (.fst .v1)) (pGet (gsStTier2E (stGs (.fst .v1))) (.fst (.snd .v1)))
      (.snd (.snd .v1)) (stMk (stS (.fst .v2)) (stGs (.fst .v2)) (.snd .v0) (stChall (.fst .v2)))
      _ _ ρ₀ s chall Q c gs aux dAux haux hinv (fun _ => rfl) (fun _ => rfl)
      (fun rc => by rw [eval_pGet_gsStTier2E _ _ _ d Q rfl rfl, hrel.h_st]) (fun _ => rfl) ?_
      (fun _ _ _ haux2 => ⟨rfl, ⟨d, rfl, hrel⟩, haux2, rfl⟩) ?_
    · intro _ _; rfl
    intro rc st' t' i' m' uOpt aux2 dAux2 hst' haux2
    let tQuad : Ty ASig := .prod (.prod GhostStT (.prod .nat (.prod .nat PlainT))) (.opt (hop2UpdTy ℓ Pt))
    let ρ₃ : Env (S := ASig) [tQuad, hop2RecvResTier2Ty ℓ Pt, BV256, t0] :=
      .cons ((st', (t', (i', m'))), uOpt.map (hop2UpdEnc (ℓ := ℓ)))
        (.cons (some ((st', (t', (i', m'))), uOpt.map (hop2UpdEnc (ℓ := ℓ))), dAux2) (.cons rc ρ₀))
    have hbadAt := eval_hop2BadAt_tier2 C K Dh encPt encT decT idA idB lam (stS (.fst .v3))
      (pGet (gsStTier2E (stGs (.fst .v3))) (.fst (.snd .v3))) (.snd (.snd .v3)) ρ₃ s (gs.st Q) c rfl
      (by rw [eval_pGet_gsStTier2E _ _ _ d Q rfl rfl, hrel.h_st]) rfl (hinv Q)
    let badAtB : Expr AOps [tQuad, hop2RecvResTier2Ty ℓ Pt, BV256, t0] .bool :=
      .letE (.pair (stS (.fst .v3)) (.pair (pGet (gsStTier2E (stGs (.fst .v3))) (.fst (.snd .v3))) (.snd (.snd .v3))))
        (wk1Expr (liftE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
    let aux1E : Expr AOps [tQuad, hop2RecvResTier2Ty ℓ Pt, BV256, t0] (hop2Tier2AuxTy ℓ Pt) :=
      auxSetBadTier2 (.snd .v1) (orE (auxBadTier2 (.snd .v1)) badAtB)
    have haux1Rel : Hop2AuxTier2Rel (ℓ := ℓ) encT
        { aux2 with bad := aux2.bad || hop2BadAt Pspqr s (gs.st Q) c } (aux1E.eval ρ₃) :=
      hop2AuxTier2Rel_setBad (.snd .v1) _ ρ₃ haux2 rfl (by rw [orE_eval, eval_auxBadTier2 (.snd .v1) ρ₃ haux2 rfl, hbadAt])
    rw [comp_eval_ite, show (Expr.lt (.nat (qep + 1)) (.fst (.snd (.fst .v0))) : Expr AOps _ .bool).eval ρ₃ =
        decide (qep + 1 < t') from rfl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hqep : qep + 1 < t'
    · simp only [hqep, decide_true, ↓reduceIte, comp_eval_ret, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      refine .pureP ⟨?_, ⟨rfl, ⟨d, rfl, hrel⟩, haux1Rel, rfl⟩, hinv⟩
      rw [pair_eval, eval_tier2SmRRecvE]
      dsimp only [Expr.eval]
      rw [eval_tier2RecvRejE]
      exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some .rejected)
    · simp only [hqep, decide_false, Bool.false_eq_true, ↓reduceIte]
      let p0 : Pos := ⟨Q.other, t', i'⟩
      have hposE : (Expr.pair (.not (.fst (.snd .v3)))
          (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0))))) : Expr AOps _ posTy).eval ρ₃ = posEnc p0 := by
        cases Q <;> rfl
      rw [comp_eval_ite, eval_trivialTier2E 3 _ _ ρ₃ d p0 rfl hposE, hrel.trivial_eq 3 p0]; dsimp only [p0]
      cases gs.trivial 3 ⟨Q.other, t', i'⟩ with
      | true =>
        simp only [↓reduceIte, comp_eval_ret, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        have hacc := eval_acceptCiphertextTier2E (O := AOps) (stGs (.fst .v3)) (.fst (.snd .v3)) (.fst (.fst .v0)) _ ρ₃ d Q p0 rfl rfl hposE
        refine .pureP ⟨?_, ⟨rfl, ⟨d.accept Q st' p0, hacc, tier2GsRel_accept_preserves hrel Q st' p0⟩,
          hop2AuxTier2Rel_commit hinj aux1E (.fst (.snd .v3)) (.snd .v0) ρ₃ haux1Rel rfl rfl rfl, rfl⟩,
          partyReachInv_accept C K hinv Q hst' p0⟩
        rw [pair_eval, eval_tier2SmRRecvE]
        dsimp only [Expr.eval]
        rw [eval_tier2RecvAccE]
        exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some (.accepted t' i' (some m')))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, comp_eval_ret, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        have hsw := eval_setWinTier2E (Pt := Pt) (O := AOps) (stGs (.fst .v3)) (.bool true) ρ₃ d rfl
        refine .pureP ⟨?_, ⟨rfl, ⟨d.setWin true, hsw, hrel.setWin true⟩, haux1Rel, rfl⟩, hinv⟩
        rw [pair_eval, eval_tier2SmRRecvE]
        dsimp only [Expr.eval]
        rw [eval_tier2RecvRejE]
        exact e2eSessionCodec_rdec_tier2SmRenc (Pt := Pt) sq (some .rejected)

private theorem hop2WrapGsArmRel {sq : (smSpec).Domain}
    (s : BitVec 256) (chall : BitVec 256 × BitVec 256) (m : ℕ)
    {aux : Hop2Aux Pt} {auxV : (hop2Tier2AuxTy ℓ Pt).denote} (haux : Hop2AuxTier2Rel (ℓ := ℓ) encT aux auxV)
    (oa : Hop2Comp Pt ((smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote × (tier2GsTy ℓ Pt).denote))
    (ob : Hop2Comp Pt ((smSpec).Range sq × (GS × Hop2Aux Pt)))
    (h : OracleCompRel (Hop2GsArmPost C K sq aux) oa ob) :
    OracleCompRel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ Hop2Tier2SimRel C K encT s chall m r₁.2 r₂.2)
      (oa >>= fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, (s, (p.2, (auxV, chall))))) ob := by
  rw [← bind_pure ob]
  exact OracleCompRel.bind h fun _ _ ⟨hr1, hauxEq, hd', hinv'⟩ => .pureP ⟨hr1, ⟨rfl, hd', hauxEq ▸ haux, rfl⟩, hinv'⟩

private theorem hop2WrapFullArmRel {sq : (smSpec).Domain}
    (s : BitVec 256) (chall : BitVec 256 × BitVec 256) (m : ℕ)
    (oa : Hop2Comp Pt ((smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote × (hop2Tier2FullStTy ℓ Pt).denote))
    (ob : Hop2Comp Pt ((smSpec).Range sq × (GS × Hop2Aux Pt)))
    (h : OracleCompRel (Hop2FullArmPost C K encT sq s chall) oa ob) :
    OracleCompRel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ Hop2Tier2SimRel C K encT s chall m r₁.2 r₂.2)
      (oa >>= fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) ob := by
  rw [← bind_pure ob]
  exact OracleCompRel.bind h fun _ _ ⟨hr1, hfull', hinv'⟩ => .pureP ⟨hr1, hfull', hinv'⟩

theorem hop2StepTier2C_rel (hinj : Function.Injective encT) (hℓ : ℓ < 10 ^ 6)
    (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (qep k m : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256) (sq : (smSpec).Domain)
    (stV : (hop2Tier2FullStTy ℓ Pt).denote) (ga : GS × Hop2Aux Pt)
    (hs : Hop2Tier2SimRel C K encT s chall (m + 1) stV ga) :
    OracleCompRel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ Hop2Tier2SimRel C K encT s chall m r₁.2 r₂.2)
      (((hop2GameRedTier2 (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M qep k).impl (.inr sq)).run stV)
      ((hop2Impl Pspqr Dh encT decT qep s ⟨k, chall, stepOf chall.1⟩ (.inr sq)).run ga) := by
  rcases ga with ⟨gs, aux⟩; rcases stV with ⟨sV, gsV, auxV, challV⟩
  rcases hs with ⟨⟨rfl, ⟨d, rfl, hrel⟩, haux, rfl⟩, hinv⟩
  dsimp only [CostedReduction.impl, handlerImpl, hop2GameRedTier2]
  let fullV : (hop2Tier2FullStTy ℓ Pt).denote := (sV, (tier2GsEnc Pt d, (auxV, challV)))
  let ρs : Env (S := ASig) [hop2Tier2FullStTy ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] :=
    .cons fullV (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)
  change OracleCompRel _
    ((hop2StepTier2C C K Dh encPt encT decT lam M qep k).eval ρs >>=
      fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) _
  rcases sq with ((((⟨Q, msg, optR⟩ | ⟨Q, m₀, m₁, optR⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q)
  · dsimp only [hop2StepTier2C, hop2Impl, ρs, e2eSessionCodec, ReductionDsl.smQenc,
      stSTier2, stGsTier2, stAuxTier2, stChallTier2, stMkTier2, Expr.v0, Expr.v1, Expr.v2]
    rw [comp_eval_caseSum]
    simp only [Expr.eval, Env.get, partyToBool_eq_partyEnc, comp_eval_bind, comp_eval_ret, bind_assoc, pure_bind, fullV]
    exact hop2WrapGsArmRel (sq := .inl (.inl (.inl (.inl (Q, msg, optR))))) C K encT sV challV m haux _ _
      (hop2TrArmTier2C_rel C K Dh encPt encT decT idA idB lam M hM qep (stGs .v1) .v0 _ Q msg optR d gs aux rfl rfl hrel hinv)
  · dsimp only [hop2StepTier2C, hop2Impl, ρs, e2eSessionCodec, ReductionDsl.smQenc,
      stSTier2, stGsTier2, stAuxTier2, stChallTier2, stMkTier2, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, comp_eval_ret, bind_assoc, pure_bind, fullV]
    exact hop2WrapGsArmRel (sq := .inl (.inl (.inl (.inr (Q, m₀, m₁, optR))))) C K encT sV challV m haux _ _
      (hop2ChArmTier2C_rel C K Dh encPt encT decT idA idB lam M hM qep (stGs .v2) .v0 _ Q m₀ m₁ optR d gs aux rfl rfl hrel hinv)
  · dsimp only [hop2StepTier2C, hop2Impl, ρs, e2eSessionCodec, ReductionDsl.smQenc, Expr.v0, Expr.v1, Expr.v3]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, pure_bind, fullV]
    exact hop2WrapFullArmRel (sq := .inl (.inl (.inr (Q, c)))) C K encT sV challV m _ _
      (hop2DlArmTier2C_rel C K Dh encPt encT decT idA idB lam hinj hℓ M hM k sV challV Q c fullV gs aux
        ⟨rfl, ⟨d, rfl, hrel⟩, haux, rfl⟩ hinv)
  · dsimp only [hop2StepTier2C, hop2Impl, ρs, e2eSessionCodec, ReductionDsl.smQenc, Expr.v0, Expr.v1, Expr.v4]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_bind, wk1Comp_eval, comp_eval_ret, pure_bind, fullV]
    exact hop2WrapFullArmRel (sq := .inl (.inr (Q, c))) C K encT sV challV m _ _
      (hop2IjArmTier2C_rel C K Dh encPt encT decT idA idB lam hinj hℓ M hM qep k sV challV Q c fullV gs aux
        ⟨rfl, ⟨d, rfl, hrel⟩, haux, rfl⟩ hinv)
  · dsimp only [hop2StepTier2C, hop2Impl, ρs, e2eSessionCodec, ReductionDsl.smQenc,
      stSTier2, stGsTier2, stAuxTier2, stChallTier2, stMkTier2, Expr.v0, Expr.v1, Expr.v4, Expr.v5]
    repeat (rw [comp_eval_caseSum]; simp only [Expr.eval, Env.get])
    simp only [partyToBool_eq_partyEnc, comp_eval_ret, Expr.eval, Env.get, pure_bind, fullV]
    let tDl : Ty ASig := .prod .bool (B 32)
    let tCh : Ty ASig := .prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))
    let ρ_cr : Env (S := ASig)
        [.bool, .sum tDl .bool, .sum tDl (.sum tDl .bool),
          .sum tCh (.sum tDl (.sum tDl .bool)), hop2Tier2FullStTy ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] :=
      .cons (partyEnc Q) (.cons (Sum.inr (partyEnc Q)) (.cons (Sum.inr (Sum.inr (partyEnc Q)))
        (.cons (Sum.inr (Sum.inr (Sum.inr (partyEnc Q))))
          (.cons fullV (.cons ((e2eSessionCodec ℓ Pt).qenc (.inr Q)) .nil)))))
    have hcr := hop2WrapGsArmRel (sq := .inr Q) C K encT sV challV m haux
      (pure ((hop2CrArmTier2E C K Dh encPt encT decT lam (stGs .v4) .v0).eval ρ_cr) : Hop2Comp Pt _) _
      (hop2CrArmTier2E_rel C K Dh encPt encT decT lam (stGs .v4) .v0 ρ_cr Q d gs aux rfl rfl hrel hinv)
    dsimp only [stGsTier2, Expr.v0, Expr.v4, e2eSessionCodec, ReductionDsl.smQenc, ρ_cr] at hcr
    simp only [pure_bind, partyToBool_eq_partyEnc, fullV] at hcr
    exact hcr

theorem hop2InitBodyTier2C_rel (hinj : Function.Injective encT) (qAdv k : ℕ)
    (s : BitVec 256) (chall : BitVec 256 × BitVec 256) :
    OracleCompRel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ Hop2Tier2SimRel C K encT s chall qAdv r₁.2 r₂.2)
      ((compCoinToPrf (hop2InitBodyTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k)).eval (.cons (s, chall) .nil))
      (hop2InitImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB k (s, chall)) := by
  dsimp only [hop2InitBodyTier2C, hop2InitImpl, compCoinToPrf]
  simp only [comp_eval_bind, comp_eval_ret, compCoinToPrf_eval_eq_liftM, drawBoolCoin_eval, draw256Coin_eval]
  have hunif : (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : Hop2Comp Pt (BitVec 256)) = hop2Unif (Pt := Pt) := rfl
  simp only [hunif]
  refine OracleCompRel.bind_same _ _ _ fun b _ => OracleCompRel.bind_same _ _ _ fun ck0 _ =>
    OracleCompRel.bind_same _ _ _ fun x _ => OracleCompRel.bind_same _ _ _ fun alice _ =>
      OracleCompRel.bind_same _ _ _ fun pqr _ => OracleCompRel.bind_same _ _ _ fun u1 _ => ?_
  let ck1 : BitVec 256 := if k = 0 then chall.2 else u1
  let I0 : Pt := Dh.dh x (Dh.dh alice Dh.base)
  let sessA := ((SessionState.new currentVersion (Pspqr).idA (Pspqr).idB 0
    ((Pspqr).spqr.init .a2b pqr)).addReceiverChain (KeyPair.generate (Pspqr).C x).publicKey ⟨ck0, 0⟩).setSenderChain
    (KeyPair.generate (Pspqr).C alice) ⟨ck1, 0⟩
  let stA : GhostState Bytes := ⟨.A, sessA.setUnacknowledgedPreKeyMessage, 0, [0]⟩
  let stB := (Pspqr).initB ⟨0, ck0, x, alice, pqr⟩
  let ρ6 : Env [BV256, BV256, BV256, BV256, BV256, .bool, .prod BV256 (hop2ChallTy ℓ Pt)] :=
    .cons u1 (.cons pqr (.cons alice (.cons x (.cons ck0 (.cons b (.cons (s, chall) .nil))))))
  have hck1Eval : (if k = 0 then (Expr.snd (.snd (.v6 (O := AOps)))) else .v0).eval ρ6 = ck1 := by
    dsimp only [ck1]; split_ifs <;> rfl
  set eInit := hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
  have hgs0Eval :
      (Expr.letE (.fst (.letE (.pair .v5 (.pair .v3 (.pair (.pair (sPureOp (.bv256Lit 0) .unit)
            (if k = 0 then (.snd (.snd .v6)) else .v0)) (.pair .v4 (.pair .v2 .v1))))) (wk1Expr (liftE eInit))))
        (initGsTier2E (.fst .v0) (.snd .v0) .v6)).eval ρ6 = tier2GsEnc Pt (Tier2Gs.init stA stB b) := by
    have harg : (Expr.pair (O := AOps) .v5 (.pair .v3 (.pair (.pair (sPureOp (.bv256Lit 0) .unit)
          (if k = 0 then (.snd (.snd .v6)) else .v0)) (.pair .v4 (.pair .v2 .v1))))).eval ρ6 =
        liftVal (Pt := Pt) (t := Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2InitArgT ℓ)
          (b, (x, ((0, ck1), (ck0, (alice, pqr))))) := by simp only [pair_eval, hck1Eval]; rfl
    rw [letE_eval, fst_eval, letE_eval, harg, wk1Expr_eval]
    have hle := (liftExpr_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) eInit
      (.cons (t := Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2InitArgT ℓ)
        (b, (x, ((0, ck1), (ck0, (alice, pqr))))) .nil)).trans
      (eval_hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
        idA idB b x 0 ck1 ck0 alice pqr)
    change (initGsTier2E _ _ _).eval (.cons ((liftE eInit).eval
      (liftEnv (Pt := Pt) (.cons (t := Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs.hop2InitArgT ℓ)
        (b, (x, ((0, ck1), (ck0, (alice, pqr))))) .nil))).1 ρ6) = _
    rw [hle, eval_initGsTier2E]; rfl
  have hi0Eval : (sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))).eval ρ6 = I0 := rfl
  change OracleCompRel _ (pure ((Expr.pair .unit _).eval ρ6)) _
  refine OracleCompRel.pureP ⟨trivial, ⟨rfl, ⟨Tier2Gs.init stA stB b, hgs0Eval, tier2GsRel_init_pair stA stB b⟩,
    ⟨hop2TblRel_nil encT, ?_, rfl, rfl, rfl⟩, rfl⟩, fun Q => by
      cases Q with
      | A => exact partyReachInv_initA C K idA idB 0 ck0 ck1 x alice pqr
      | B => exact partyReachInv_initB C K (P := Pspqr) rfl ⟨0, ck0, x, alice, pqr⟩⟩
  simpa only [stMkTier2, auxMkTier2, pair_eval, eval_hop2TblSetE, eval_hop2TblInitE, hi0Eval, hck1Eval, Expr.eval] using
    hop2TblRel_cons hinj (hop2TblRel_nil encT) 0 I0 ck1

theorem hop2GameRedTier2_eval (hinj : Function.Injective encT) (hℓ : ℓ < 10 ^ 6)
    (M : HMode (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)} (hM : Hop2EvalSpec M stepOf)
    (q qep k : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : MakesAtMostQueries A q) :
    (hop2GameRedTier2 (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M qep k).eval (fun _ => A) (s, chall) =
      hop2Game Pspqr ℓ Dh encT decT qep s ⟨k, chall, stepOf chall.1⟩ A := by
  have hinit : OracleCompRel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ Hop2Tier2SimRel C K encT s chall q r₁.2 r₂.2)
      ((hop2GameRedTier2 (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M qep k).init.eval (.cons (s, chall) .nil))
      (hop2InitImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB k (s, chall)) := by
    dsimp only [hop2GameRedTier2]; rw [hM.embedCoin_eq]
    exact hop2InitBodyTier2C_rel C K Dh encPt encT decT idA idB lam hinj q k s chall
  have hfin : ∀ stV ga b', Hop2Tier2SimRel C K encT s chall 0 stV ga →
      (hop2GameRedTier2 (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M qep k).finish.eval
        (Env.cons (S := ASig) stV (.cons b' .nil)) = (pure ga.2.bad : Hop2Comp Pt Bool) :=
    fun _ _ _ ⟨⟨_, _, haux, _⟩, _⟩ => by
      dsimp only [hop2GameRedTier2]; rw [comp_eval_ret, eval_auxBadTier2 (haux := haux) (ha := rfl)]
  rw [eval_eq_simulateQ_of_rel
    (R := hop2GameRedTier2 (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M qep k)
    (Rel := Hop2Tier2SimRel C K encT s chall) (initImpl := hop2InitImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB k)
    (so := hop2Impl (ℓ := ℓ) Pspqr Dh encT decT qep s ⟨k, chall, stepOf chall.1⟩)
    (finishImpl := fun ga _ => (pure ga.2.bad : Hop2Comp Pt Bool))
    (qAdv := q) (x := (s, chall)) (hinit := hinit) (hU := fun _ _ => rfl)
    (hstep := fun m sq stV ga hs =>
      hop2StepTier2C_rel C K Dh encPt encT decT idA idB lam hinj hℓ M hM qep k m s chall sq stV ga hs)
    (hfin := hfin) (hmono := fun _ h => h) (A := fun _ => A)
    (hb := fun _ => isQueryBoundP_of_makesAtMostQueries hA)]
  unfold hop2Game hop2InitImpl; simp only [bind_assoc, pure_bind]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun x => by cases x; rfl

private theorem hop2_inj_of_dec {Pt : Type} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    (hdec : ∀ T, decT (encT T) = some T) : Function.Injective encT := fun a b h => by
  have ha := hdec a; rw [h, hdec b] at ha; exact (Option.some.inj ha).symm

/-- Exact `evalSpkSwapPrgHybrid` agreement of `hop2PrgRedKTier2` for all `k < spkSwapHybridCount`. -/
theorem hop2PrgRedKTier2_eval_of_dec (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hdec : ∀ T, decT (encT T) = some T) (hk : k < CryptoVerification.E2E.spkSwapHybridCount)
    (hA : CryptoGames.SM.MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    CryptoVerification.E2E.evalSpkSwapPrgHybrid
        (hop2PrgRedKTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
      CryptoVerification.E2E.hop2PrgRedK Pspqr ℓ Dh encPt encT decT qep s k A := by
  funext chall; have hk16 : k < 16 := Nat.lt_trans hk (by decide)
  dsimp only [evalSpkSwapPrgHybrid, hop2PrgRedK]
  simp only [hop2PrgRedKTier2, hℓ, hk16, and_self, ↓reduceIte, hop2PrgRedKTier2Real]
  let prfReal : QueryImpl (prfSpec Pt (BitVec 256)) ProbComp :=
    fun I => (pure ((extractPRF (Pspqr).C.F encPt).tag chall.1 I) : ProbComp (BitVec 256))
  rw [eval_redCoinToPrf _ prfReal, redCoinToPrf_hop2GameRedTier2_prgCoinMode,
    hop2GameRedTier2_eval C K Dh encPt encT decT idA idB lam (hop2_inj_of_dec hdec) hℓ
      (prgLiftedMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      prgLiftedMode_evalSpec q qep k s chall A hA]; rfl

/-- Exact `evalSpkSwapPrfHybrid` agreement of `hop2PrfRedKTier2` for all `k < spkSwapHybridCount`. -/
theorem hop2PrfRedKTier2_eval_of_dec (ℓ q qep k : ℕ) (s : BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hdec : ∀ T, decT (encT T) = some T) (hk : k < CryptoVerification.E2E.spkSwapHybridCount)
    (hA : CryptoGames.SM.MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    CryptoVerification.E2E.evalSpkSwapPrfHybrid
        (hop2PrfRedKTier2 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k) s A =
      CryptoVerification.E2E.hop2PrfRedK Pspqr ℓ Dh encT decT qep s k A := by
  have hk16 : k < 16 := Nat.lt_trans hk (by decide)
  dsimp only [evalSpkSwapPrfHybrid]; simp only [hop2PrfRedKTier2, hℓ, hk16, and_self, ↓reduceIte]
  let M := prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  let RG := hop2GameRedTier2 (ℓ := ℓ) C K Dh encPt encT decT idA idB lam M qep k
  have hinit : (hop2InitPrfTier2C (ℓ := ℓ) C K Dh encPt encT decT idA idB lam k).eval (.cons s .nil) =
      (do let r ← hop2Unif (Pt := Pt); let c ← hop2Unif (Pt := Pt); RG.init.eval (.cons (s, (r, c)) .nil)) := by
    dsimp only [hop2InitPrfTier2C, RG, hop2GameRedTier2, M, prfOracleMode, compCoinToPrf]
    rw [compCoinToPrf_wk1Comp]
    simp only [comp_eval_bind, compCoinToPrf_eval_eq_liftM, draw256Coin_eval, wk1Comp_eval]; rfl
  dsimp only [CostedReduction.eval, hop2PrfRedKTier2Real, RG, hop2GameRedTier2] at hinit ⊢
  rw [hinit]; simp only [bind_assoc]; unfold CryptoVerification.E2E.hop2PrfRedK
  refine bind_congr fun r => bind_congr fun c =>
    hop2GameRedTier2_eval C K Dh encPt encT decT idA idB lam (hop2_inj_of_dec hdec) hℓ M
      prfOracleMode_evalSpec q qep k s (r, c) A hA

end Hop2Tier2Reductions

end Computational.Proofs.Game.PromotedCostedReds.SpkHop2Tier2Prog
