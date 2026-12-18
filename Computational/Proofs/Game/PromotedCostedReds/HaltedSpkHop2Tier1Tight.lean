/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost
import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.Tactics.RdslBoundTactic
import ProofLib.Solvers

/-!
# Tight Tier-1 Cost Bounds for Tracker-Halted Hop 2

Proves tight static `.cost` bounds for `hop2InitBodyTrackC`, `hop2InitPrfTrackC`,
`hop2SendAfterPreTrackC`, and `hop2StepTrackC` within `spkTier1Budget`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Expr Comp bits bits_mono atomicSig atomicSessionOps coinOnlyIface
  BV256 BV512 PK PtT GhostStT PlainT B)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (posSender orE isSomeE otherE pGet boolEq)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes spkTier1Budget)
open CryptoVerification.E2E.Costed (e2eSig e2eOps)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eGsSt e2eGsWin
  e2eGsTrans e2eRecPos e2eRecCt e2eInTransitE
  cost_e2eSafeInjE_le cost_e2eTrivialE_le cost_e2eAcceptE_le cost_e2eGsSetWin_le
  cost_ratchetKeyAdmissibleE cost_bytesEqE cost_smRRecvE cost_recvResultRejE cost_recvResultAccE)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drCrArmC_cost)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  renExpr renExpr_cost wk1Expr wk1Comp wk1Expr_cost wk1Comp_cost
  coinE2EIface liftExpr liftCompCoins liftCompCoins_cost)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (bits_succ_le)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (initKemTrackAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost (initKemTrackAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (
  kemOnDeliverPostAtomicE kemOnDeliverPostAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (cost_dlPreE2EE cost_dlPostE2EE)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (
  compCoinToPrf cost_compCoinToPrf Hop2Mode drawBoolCoin drawBoolCoin_cost draw256Coin draw256Coin_cost
  sPureOp sGroupOp cost_sPureOp cost_sGroupOp hop2ChallTy hop2AuxTy
  auxLazy auxMade auxBad auxMk auxSetBad cost_auxConsLazy cost_auxSetBad
  stS stGs stAux stChall stMk hop2LookupE hop2CommitE cost_hop2CommitE
  dhTargetPtAtomicE cost_dhTargetPtAtomicE cost_finishHop2DHAtomicC_tight hop2FinishNoneC hop2LazyC
  hop2SendHalfSomeC cost_hop2SendHalfSomeC finishHop2DHAtomicC hop2DHC hop2RecvC hop2DlArmC hop2IjArmC
  hop2InitGsE2EE cost_hop2InitGsE2EE noKemKeyGenExpr_hop2InitGsE2EE
  dlPreE2EE noKemKeyGenExpr_dlPreE2EE dlPostE2EE noKemKeyGenExpr_dlPostE2EE
  ijPreE2EE noKemKeyGenExpr_ijPreE2EE ijPostHop2E2EE noKemKeyGenExpr_ijPostHop2E2EE
  hop2BadAtE2EE cost_hop2BadAtE2EE noKemKeyGenExpr_hop2BadAtE2EE
  needsDHE2EE cost_needsDHE2EE noKemKeyGenExpr_needsDHE2EE
  hasSenderChainE2EE cost_hasSenderChainE2EE noKemKeyGenExpr_hasSenderChainE2EE
  sendHalfRealE2EE cost_sendHalfRealE2EE noKemKeyGenExpr_sendHalfRealE2EE
  liftExpr_cost_exact liftCompCoins_cost_exact drReceiveAtomicC_cost_exact)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (
  hstBase hstSessionTr hstTr hstWires hstMk hop2InitBodyTrackC hop2InitPrfTrackC
  findHonestWireIdxE cost_findHonestWireIdxE trPreE2EC chPreE2EC sendPostE2EC
  cost_trPreE2EC cost_chPreE2EC cost_sendPostE2EC hop2SendAfterPreTrackC hop2StepTrackC)

theorem session_cost_le_spkTier1Budget (q qep cInit cFin cStepBase cStepQ cStepQep : ℕ)
    (hInit : cInit ≤ 1000000) (hFin : cFin ≤ 1000000) (hBase : cStepBase ≤ 12800000)
    (hQ : cStepQ ≤ 1024) (hQep : cStepQep ≤ 256) :
    cInit + q * (cStepBase + cStepQ * q + cStepQep * bits qep) + cFin ≤ spkTier1Budget q qep :=
  SpkLeakRedRInDefs.session_cost_le_spkTier1Budget q qep cInit cFin cStepBase cStepQ cStepQep
    hInit hFin hBase hQ hQep

theorem q_add_eleven_le_spkTier1Budget (q' qep' : ℕ) : q' + 11 ≤ spkTier1Budget q' qep' :=
  SpkLeakRedRInDefs.q_add_eleven_le_spkTier1Budget q' qep'

theorem spkTier1Budget_le_ratchetCostBudget (q qep : ℕ) :
    spkTier1Budget q qep ≤ CryptoVerification.LibsignalSession.ratchetCostBudget q qep :=
  SpkLeakRedRInDefs.spkTier1Budget_le_ratchetCostBudget q qep

section Tier1Tight

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "HMode" => Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "liftE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private theorem liftEC_exact {Γ : List (Ty ESig)} {t : Ty ESig} {b : ℕ}
    (e : Expr EOps Γ t) (hno : SessionCostExactDefs.NoKemKeyGenExpr e = true) (hc : e.cost ≤ b) :
    (liftE e).cost ≤ b :=
  (liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) e hno).trans hc

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem cost_ijPreE2EE_tight (q Δ : ℕ) :
    (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ).cost ≤
      400 + (ℓ / 32 + 1) + 85 * q + bits Δ := by
  rdsl_ub [ijPreE2EE, e2eInTransitE, e2eGsTrans, e2eRecPos, e2eRecCt, posSender, boolEq,
      orE, isSomeE, otherE, pGet, e2eGsSt, e2eGsWin]
    using [cost_e2eSafeInjE_le, cost_bytesEqE, cost_ratchetKeyAdmissibleE, cost_smRRecvE]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem cost_ijPostHop2E2EE_tight (q Δ qep : ℕ) :
    (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ qep).cost ≤
      1020 + 290 * q + bits Δ + bits (qep + 1) := by
  rdsl_ub [ijPostHop2E2EE, otherE]
    using [cost_e2eTrivialE_le, cost_e2eAcceptE_le, cost_e2eGsSetWin_le,
      cost_smRRecvE, cost_recvResultRejE, cost_recvResultAccE]

private theorem cost_hop2LookupE_tight {Γ : List (Ty ASig)} (L : ℕ)
    (lE : Expr AOps Γ (.list (SpkHop2RInDefs.hop2EntryTy ℓ Pt)))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    (hop2LookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) L lE tE qE).cost ≤ lE.cost + tE.cost + qE.cost + 26 * L + 20 := by
  rdsl_ub [hop2LookupE, _root_.ReductionDsl.AtomicGroupOp.cost] using [cost_sGroupOp]

private theorem cost_hop2FinishNoneC_tight {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rkME ckRE : Expr AOps Γ BV256) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) :
    (hop2FinishNoneC M gE srkE cE rcE rkME ckRE auxE).cost ≤
      gE.cost + 2 * srkE.cost + cE.cost + 2 * rcE.cost + rkME.cost + ckRE.cost + auxE.cost +
        5104015 + 8 * (ℓ / 32 + 1) + 950 := by
  have hs := liftEC_exact C K Dh encPt encT decT lam _
    (noKemKeyGenExpr_sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
    (cost_sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  rdsl_ub [hop2FinishNoneC] using [hs, cost_finishHop2DHAtomicC_tight, wk1Expr_cost]

private theorem cost_hop2LazyC_tight {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface ASig T}
    (M : HMode I) (L : ℕ) {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    (hop2LazyC M L auxE tE qE).cost ≤ auxE.cost + tE.cost + qE.cost + 26 * L + 100 := by
  rdsl_ub! keeping [hop2LookupE, SpkHop2RInDefs.auxConsLazy, Hop2Mode.embedCoin, draw256Coin]
    using [cost_hop2LookupE_tight C K Dh encPt encT decT lam, cost_auxConsLazy,
      Hop2Mode.embedCoin_cost M, draw256Coin_cost]

private theorem cost_hop2DHC_tight {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface ASig T}
    (M : HMode I) (q k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256)
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32))
    (rcE : Expr AOps Γ BV256) :
    (hop2DHC M q k challE auxE tE coinsE gE srkE cE rcE).cost ≤
      challE.cost + auxE.cost + tE.cost + coinsE.cost + 2 * gE.cost + 2 * srkE.cost +
        cE.cost + rcE.cost + 5104015 + 8 * (ℓ / 32 + 1) + 52 * q + 3 * bits k + 3000 := by
  have hsc := liftEC_exact C K Dh encPt encT decT lam _
    (noKemKeyGenExpr_hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
    (cost_hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hbkp1 : bits (k + 1) ≤ bits k + 1 := bits_succ_le k
  rdsl_ub! keeping [wk1Expr, liftExpr, dhTargetPtAtomicE, hop2LookupE, hop2LazyC, hop2FinishNoneC,
      hop2SendHalfSomeC, finishHop2DHAtomicC, Hop2Mode.stepC, sGroupOp]
    using [wk1Expr_cost, hsc, hbkp1, cost_sGroupOp,
      cost_dhTargetPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam),
      cost_hop2LookupE_tight C K Dh encPt encT decT lam,
      cost_hop2LazyC_tight C K Dh encPt encT decT lam M,
      cost_hop2FinishNoneC_tight C K Dh encPt encT decT lam M,
      cost_hop2SendHalfSomeC M k, cost_finishHop2DHAtomicC_tight M, Hop2Mode.stepC_cost M]

private theorem cost_hop2RecvC_tight {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface ASig T}
    (M : HMode I) (q k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2RecvC M q k challE auxE gE cE rcE).cost ≤
      challE.cost + auxE.cost + gE.cost + cE.cost + rcE.cost +
        5104015 + 10 * (ℓ / 32 + 1) + 52 * q + 3 * bits k + 3500 := by
  have hnd := liftEC_exact C K Dh encPt encT decT lam _
    (noKemKeyGenExpr_needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
    (cost_needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  rdsl_ub! keeping [wk1Expr, renExpr, liftExpr, Hop2Mode.embedCoin,
      AtomicSessionBridge.drReceiveAtomicC, hop2DHC, sPureOp]
    using [wk1Expr_cost, renExpr_cost, hnd, Hop2Mode.embedCoin_cost M, cost_sPureOp,
      cost_hop2DHC_tight C K Dh encPt encT decT lam M q k,
      drReceiveAtomicC_cost_exact (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt)]

private theorem cost_hop2DlArmC_tight {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface ASig T}
    (M : HMode I) (q k : ℕ) :
    (hop2DlArmC C K Dh encPt encT decT lam M q k).cost ≤
      5112000 + 12 * (ℓ / 32 + 1) + 790 * q + 3 * bits k := by
  have hpre := liftEC_exact C K Dh encPt encT decT lam _
    (noKemKeyGenExpr_dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)
    (cost_dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)
  have hpost := liftEC_exact C K Dh encPt encT decT lam _
    (noKemKeyGenExpr_dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)
    (cost_dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)
  have hbad := liftEC_exact C K Dh encPt encT decT lam _
    (noKemKeyGenExpr_hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
    (cost_hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  rdsl_ub! keeping [wk1Expr, liftExpr, hop2RecvC, hop2CommitE, auxSetBad, Hop2Mode.embedCoin, draw256Coin]
    using [hpre, hpost, hbad, cost_hop2RecvC_tight C K Dh encPt encT decT lam M q k,
      cost_hop2CommitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      cost_auxSetBad (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      Hop2Mode.embedCoin_cost M, draw256Coin_cost, wk1Expr_cost]

private theorem cost_hop2IjArmC_tight {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface ASig T}
    (M : HMode I) (q qep k : ℕ) :
    (hop2IjArmC C K Dh encPt encT decT lam M q qep k).cost ≤
      5113000 + 14 * (ℓ / 32 + 1) + 1010 * q + 3 * bits (qep + 1) + 3 * bits k := by
  have hpre := liftEC_exact C K Dh encPt encT decT lam _
    (noKemKeyGenExpr_ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))
    (cost_ijPreE2EE_tight (Pt := Pt) (ℓ := ℓ) C K encT decT q (2 + 1))
  have hpost := liftEC_exact C K Dh encPt encT decT lam _
    (noKemKeyGenExpr_ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep)
    (cost_ijPostHop2E2EE_tight (Pt := Pt) (ℓ := ℓ) C K encT decT q (2 + 1) qep)
  have hbad := liftEC_exact C K Dh encPt encT decT lam _
    (noKemKeyGenExpr_hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
    (cost_hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hb3 : bits (2 + 1) = 2 := by decide
  rdsl_ub! keeping [wk1Expr, liftExpr, hop2RecvC, hop2CommitE, auxSetBad, Hop2Mode.embedCoin, draw256Coin]
    using [hpre, hpost, hbad, hb3, cost_hop2RecvC_tight C K Dh encPt encT decT lam M q k,
      cost_hop2CommitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      cost_auxSetBad (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      Hop2Mode.embedCoin_cost M, draw256Coin_cost, wk1Expr_cost]

private theorem cost_hop2SendAfterPreTrackC_tight {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface ASig T}
    (M : HMode I) (q : ℕ) (isChall : Bool) :
    (hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q isChall).cost ≤
      1225000 + 10 * (ℓ / 32 + 1) + 251 * q := by
  have hpost := (liftCompCoins_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (sendPostE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT q isChall)
    (by
      dsimp only [sendPostE2EC, E2E.Dsl.DrSessionSim.drSendC, E2E.Dsl.SpqrSim.spqrDslHooks,
        E2E.Dsl.DrSessionSimSend.drSendPostE, E2E.Dsl.DrSessionSimHooks.sendAddrsE]
      cases isChall <;>
        cases CryptoVerification.E2E.serializedPartyAddresses
          CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .B .A <;>
        cases CryptoVerification.E2E.serializedPartyAddresses
          CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B <;> rfl)).trans
    (cost_sendPostE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT q isChall)
  rdsl_ub! keeping [wk1Comp, liftCompCoins, Hop2Mode.embedCoin,
      KemFailTrackDslBase.stepKemFailSendPairC]
    using [hpost, KemFailTrackDslBase.stepKemFailSendPairC_cost_le,
      Hop2Mode.embedCoin_cost M, wk1Comp_cost]

/-- Tight Tier-1 static cost bound for `hop2StepTrackC`. -/
theorem cost_hop2StepTrackC_tight {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface ASig T}
    (M : HMode I) (q qep k : ℕ) :
    (hop2StepTrackC C K Dh encPt encT decT lam M q qep k).cost ≤
      5121000 + 14 * (ℓ / 32 + 1) + 1010 * q +
        32 * bits qep + 32 * bits (qep + 1) + 3 * bits k := by
  let CoinI := coinOnlyIface ℓ Pt; let tCr : Ty ESig := .prod (e2eGsTy ℓ) .bool
  have htr := (liftCompCoins_cost (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := CoinI) rfl
    (trPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qep)).trans
    (Nat.mul_le_mul_left 32 (cost_trPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qep))
  have hch := (liftCompCoins_cost (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := CoinI) rfl
    (chPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qep)).trans
    (Nat.mul_le_mul_left 32 (cost_chPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qep))
  have hcr := (liftCompCoins_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := CoinI) rfl
    (drCrArmC (I := coinE2EIface CoinI) (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) q (.fst .v0 : Expr EOps [tCr] (e2eGsTy ℓ)) (.snd .v0)) rfl).trans
    (by
      simpa only [Expr.cost, Expr.v0] using
        drCrArmC_cost (I := coinE2EIface CoinI) (P := zeroPqxdhPrims) (C := C) (K := K)
          (decT := decT) (encT := encT) q (.fst .v0 : Expr EOps [tCr] (e2eGsTy ℓ)) (.snd .v0))
  dsimp only [hop2StepTrackC, CoinI, tCr] at htr hch hcr ⊢
  simp only [Comp.cost, M.embedCoin_cost, wk1Comp_cost]
  rdsl_ub [hstBase, hstSessionTr, hstTr, hstWires, hstMk, stS, stGs, stAux, stChall, stMk]
    using [htr, hch, hcr,
      cost_hop2SendAfterPreTrackC_tight C K Dh encPt encT decT lam M q false,
      cost_hop2SendAfterPreTrackC_tight C K Dh encPt encT decT lam M q true,
      cost_findHonestWireIdxE C K Dh encPt encT decT lam q,
      cost_hop2DlArmC_tight C K Dh encPt encT decT lam M q k,
      kemOnDeliverPostAtomicE_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q,
      cost_hop2IjArmC_tight C K Dh encPt encT decT lam M q qep k]

theorem max_hop2StepTrackC_cost_le_tier1 {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface ASig T}
    (M : HMode I) (q qep k : ℕ) {qep' : ℕ} (hqep : qep ≤ qep') (hℓ : ℓ < 10 ^ 6) (hk : k < 16) :
    max 1 ((hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k).cost + 16) ≤
      5560000 + 1010 * q + 64 * bits qep' := by
  have hstep := cost_hop2StepTrackC_tight (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k
  have hbQep1 : bits qep ≤ bits qep' := bits_mono hqep
  have hbQep2 : bits (qep + 1) ≤ bits qep' + 1 :=
    (bits_succ_le qep).trans (Nat.add_le_add_right (bits_mono hqep) 1)
  have hbk : bits k ≤ 4 := (bits_mono (by omega : k ≤ 15)).trans (by decide : bits 15 ≤ 4)
  generalize (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k).cost = cStep at hstep ⊢
  generalize bits qep = b1 at hstep hbQep1
  generalize bits (qep + 1) = b2 at hstep hbQep2
  generalize bits qep' = b3 at hbQep1 hbQep2 ⊢
  generalize bits k = bk at hstep hbk
  omega

theorem cost_hop2InitBodyTrackC_tight (k : ℕ) :
    (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).cost ≤ 70000 := by
  have hgs := liftEC_exact C K Dh encPt encT decT lam _
    (noKemKeyGenExpr_hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)
    (cost_hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)
  by_cases hk0 : k = 0 <;> (
    dsimp only [hop2InitBodyTrackC]; simp only [hk0, ↓reduceIte]
    rdsl_ub! keeping [wk1Expr, liftExpr, initKemTrackAtomicE, drawBoolCoin, draw256Coin, sGroupOp, sPureOp]
      using [wk1Expr_cost, hgs, drawBoolCoin_cost, draw256Coin_cost, cost_sGroupOp, cost_sPureOp,
        initKemTrackAtomicE_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)])

theorem cost_hop2InitPrfTrackC_tight (k : ℕ) :
    (hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).cost ≤ 70100 := by
  rdsl_ub [hop2InitPrfTrackC]
    using [cost_compCoinToPrf, cost_hop2InitBodyTrackC_tight, draw256Coin_cost, wk1Comp_cost]

end Tier1Tight

end Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight
