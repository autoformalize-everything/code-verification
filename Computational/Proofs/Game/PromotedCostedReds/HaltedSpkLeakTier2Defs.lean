/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.E2E.HaltedSpkDefs
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
public import Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackTier2 -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize
import Computational.Proofs.E2E.Dsl.SmReachInvParty
public import Computational.Proofs.E2E.Dsl.SpqrSim -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.CostedTables
import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core
import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc
import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionSM
import LibsignalBinary.Specifications.LibsignalE2E.PqxdhInputs
import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Finset.Defs
import Mathlib.Data.List.Dedup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.Disjoint
import Mathlib.Order.SetNotation
import Mathlib.Tactic.Ring
import PolyFun.Control.Monad.Support
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import ToMathlib.Control.StateT
import VCVio.CryptoFoundations.SecExp
import VCVio.CryptoFoundations.SecExp.Measure
import VCVio.EvalDist.Defs.Measure.Core
import VCVio.EvalDist.EvalDistEq
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.Monad.Bool
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.AnswerMeasure
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.OracleSpec
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.QueryTracking.SubSpec
import VCVio.OracleComp.SimSemantics.Append
import VCVio.OracleComp.SimSemantics.StateT.Basic
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.Prelude.Core
import VCVio.ProgramLogic.Unary.HoareTriple
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Tier-2 Tracker-Halted `spkLeakRed` Step Definitions and Bounds

Defines the table-backed state `spkHaltedTier2StTy`, initializer `spkInitHaltedTier2C`, and
5-arm handler `spkStepHaltedTier2C` for `spkLeakRedHaltedTier2`, together with query, cost, and
size bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2Defs

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Var Env Ops Iface Expr Comp CostedReduction UniformSamplerTag bits
  bits_mono reductionSizeBudget atomicSig atomicSessionOps atomicSamplers atomicPrfIface
  extractPtPrfIface e2eSessionCodec BV256 BV512 PtT PK GhostStT PlainT B smQT smRT recvResultT
  bind_congr_of_mem_support')
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.Ratchet (expandPRG)
open CryptoGames.Ratchet.LibsignalInst (ratchetKeyAdmissible)
open CryptoGames.SM (Pos samIfNec posTy posSender posEpoch posIdx maxN maxOptE sendsInE orE boolEq
  isSomeE otherE pGet pSet Record RecvResult GameState MakesAtMostQueries partyEnc posEnc
  orE_eval boolEq_eval isSomeE_eval)
open CryptoGames.LibsignalSession (Crypto ShaCompress IdentityKey PublicKey GhostState maxForwardJumps)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open CryptoVerification.E2E (Bytes SpkLeakRedProg spkTier2Budget paramsIdsWithSpqr
  sessionSchemeFixedSpk sessionSchemeU configRefuseEarlyBobCorr liftSpkGameM initAOracle
  deliverSpk injectSpk)
open CryptoVerification.E2E.Costed (e2eSig e2eOps gRedBounded_of_bounds recvResultEnc)
open Computational.Proofs.E2E.HaltedSpkDefs (spkLeakRedTrackHalted)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendC_cost drSendC_eval)
open Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize (drSendC_spqr_size_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
  (atomicSessionOps_sizeHonest atomicSamplers_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (zeroPqxdhPrims sessGroupOp eval_sessGroupOp cost_sessGroupOp sessCurveOp
   atomicDraw256 atomicDraw256_eval atomicDraw256_cost
   atomicDraw512 atomicDraw512_eval atomicDraw512_cost
   liftTy liftExpr liftEnv liftExpr_eval coinE2EIface liftCompCoins liftCompCoins_queries_zero
   liftCompCoins_eval wk1Expr wk1Expr_cost wk1Expr_eval wk1Comp wk1Comp_queries wk1Comp_cost
   wk1Comp_eval drRecvAtomicOutT)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
  (letE_eval comp_eval_ret comp_eval_bind comp_eval_bind_ret comp_eval_ite comp_eval_caseOpt
   comp_eval_caseSum isQueryBoundP_of_makesAtMostQueries bits_succ_le
   liftExpr_size_le liftCompCoins_size_le wk1Expr_size wk1Comp_size
   session_cost_le_ratchetCostBudget dummyBoolSessionRed dummyBoolSessionRed_totalQueries
   dummyBoolSessionRed_totalCost_le dummyBoolSessionRed_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Keys
  (cost_spkWireKeyE_of_lt size_spkWireKeyE_of_lt)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingPure (Tier2Gs Tier2GsRel)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2BookkeepingBase
  (tier2RecvRejE tier2RecvAccE tier2SmRWireE tier2SmRRecvE tier2SmRCorrE
   cost_tier2RecvRejE cost_tier2RecvAccE cost_tier2SmRWireE cost_tier2SmRRecvE cost_tier2SmRCorrE
   tier2RecTy tier2RecPos tier2RecCt tier2RecMk cost_tier2RecMk
   tier2GsTy gsStTier2E gsBTier2E gsWinTier2E gsEpochTier2E gsIdxTier2E gsTLTier2E gsMaxAccTier2E
   gsNextIdTier2E gsHeadTblTier2E gsNodeRecTier2E gsNodeKeyTier2E gsNodePrevTier2E gsNodeNextTier2E
   gsPosNodeTier2E gsChallTblTier2E gsChallCountTier2E gsCompTblTier2E gsUncompCountTier2E
   tbl1GetE cost_tbl1GetE tbl1SetE cost_tbl1SetE posTblGetE posTblSetE cost_posTblSetE leakTier2E
   initGsTier2E cost_initGsTier2E setWinTier2E cost_setWinTier2E
   safeChTier2E cost_safeChTier2E safeInjTier2E cost_safeInjTier2E
   epMgmtTier2E cost_epMgmtTier2E gsChallTier2E cost_gsChallTier2E
   trivialTier2E cost_trivialTier2E corrAllowedTier2E cost_corrAllowedTier2E
   afterCorrAllowedTier2E cost_afterCorrAllowedTier2E
   inWindowTier2E cost_inWindowTier2E sendOKTier2E cost_sendOKTier2E corrOKTier2E cost_corrOKTier2E)
open Computational.Proofs.Game.PromotedCostedReds.SpkTier2Bookkeeping
  (deleteCiphertextTier2E acceptCiphertextTier2E cost_acceptCiphertextTier2E
   inTransitTier2E cost_inTransitTier2E recordCiphertextTier2E spk_totalCost_le_spkTier2Budget)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackTier2
  (kemTrackTier2T honestWiresTier2T kemSessionTrackTier2T
   initKemFailSessionTrackTier2E initKemFailSessionTrackTier2E_cost_le initKemFailSessionTrackTier2E_size_le
   stepKemFailSendTier2C stepKemFailSendTier2C_queries_zero stepKemFailSendTier2C_cost_le stepKemFailSendTier2C_size_le
   recordHonestWireTier2E recordHonestWireTier2E_cost_le recordHonestWireTier2E_size_le
   findRevHonestWireIdxTier2E findRevHonestWireIdxTier2E_cost_le findRevHonestWireIdxTier2E_size_le
   kemOnDeliverPostTier2E kemOnDeliverPostTier2E_cost_le kemOnDeliverPostTier2E_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
  (spkInitArgT spkInitGsE2EE cost_spkInitGsE2EE size_spkInitGsE2EE
   receiveSpkAtomicC receiveSpkAtomicC_queries receiveSpkAtomicC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
  (liftExpr_cost_exact liftCompCoins_cost_exact drReceiveAtomicC_cost_exact)

section HaltedTier2

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (idA idB : IdentityKey)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "PrfI" => extractPtPrfIface ℓ Pt

abbrev spkHaltedTier2StTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.prod BV256 (tier2GsTy ℓ Pt)) (kemSessionTrackTier2T ℓ Pt)

@[expose] def samIfNec512Tier2C {Γ : List (Ty ASig)} (optR : Expr AOps Γ (.opt BV512)) :
    Comp AOps PrfI Γ (.prod BV512 .bool) :=
  .caseOpt optR
    (.bind (atomicDraw512 (I := PrfI) rfl) (.ret (.pair .v0 (.bool false))))
    (.ret (.pair .v0 (.bool true)))

private theorem samIfNec512Tier2C_queries {Γ : List (Ty ASig)} (optR : Expr AOps Γ (.opt BV512)) :
    (samIfNec512Tier2C (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) optR).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [samIfNec512Tier2C, Comp.queries]

private theorem samIfNec512Tier2C_cost {Γ : List (Ty ASig)} (optR : Expr AOps Γ (.opt BV512)) :
    (samIfNec512Tier2C (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) optR).cost ≤ optR.cost + 12 := by
  simp only [samIfNec512Tier2C, Comp.cost, Expr.cost, Expr.v0, atomicDraw512_cost]; omega

private theorem atomicDraw256_size {O0 : Ops (atomicSig ℓ Pt)} {ι : Type}
    {T : OracleSpec ι} {I0 : Iface (atomicSig ℓ Pt) T} (h : I0.smp = atomicSamplers ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    (atomicDraw256 (O := O0) (I := I0) h (Γ := Γ)).size = 2 := by
  rcases I0 with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
  dsimp only at h; subst h; rfl

private theorem atomicDraw512_size {O0 : Ops (atomicSig ℓ Pt)} {ι : Type}
    {T : OracleSpec ι} {I0 : Iface (atomicSig ℓ Pt) T} (h : I0.smp = atomicSamplers ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    (atomicDraw512 (O := O0) (I := I0) h (Γ := Γ)).size = 2 := by
  rcases I0 with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
  dsimp only at h; subst h; rfl

private theorem samIfNec512Tier2C_size {Γ : List (Ty ASig)} (optR : Expr AOps Γ (.opt BV512)) :
    (samIfNec512Tier2C (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) optR).size ≤ optR.size + 12 := by
  simp only [samIfNec512Tier2C, Comp.size, Expr.size, Expr.v0, atomicDraw512_size]; omega

@[expose] def ratchetKeyAdmissibleTier2E {Γ : List (Ty ASig)} (cE : Expr AOps Γ (B 32)) :
    Expr AOps Γ .bool :=
  sessCurveOp .checkRatchetKeyOnCurve cE

private theorem cost_ratchetKeyAdmissibleTier2E {Γ : List (Ty ASig)} (cE : Expr AOps Γ (B 32)) :
    (ratchetKeyAdmissibleTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) cE).cost = cE.cost + (ℓ / 32 + 24) := rfl

private theorem size_ratchetKeyAdmissibleTier2E {Γ : List (Ty ASig)} (cE : Expr AOps Γ (B 32)) :
    (ratchetKeyAdmissibleTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) cE).size = cE.size + 1 := rfl

@[expose] def drSendCoinsTier2C {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod GhostStT (.prod PlainT BV512))) :
    Comp AOps PrfI Γ (.prod GhostStT (B 32)) :=
  .bind (.ret inpE)
    (wk1Comp (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
      (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (ℓ := ℓ) PrfI)
        (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT
          (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)]) .v0)))

private theorem drSendCoinsTier2C_queries {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod GhostStT (.prod PlainT BV512))) :
    (drSendCoinsTier2C (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) inpE).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [drSendCoinsTier2C, wk1Comp_queries, liftCompCoins_queries_zero, Comp.queries]

private theorem noKemKeyGenComp_drSendC_v0 :
    SpkHop2RInDefs.NoKemKeyGenComp
      (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (ℓ := ℓ) PrfI)
        (Γ := [.prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.GhostStT
          (.prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PlainT
            Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV512)]) .v0) =
      true := by
  dsimp only [drSendC, spqrDslHooks,
    Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPostE,
    Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sendAddrsE]
  cases CryptoVerification.E2E.serializedPartyAddresses
    CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .B .A <;>
  cases CryptoVerification.E2E.serializedPartyAddresses
    CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B <;>
  rfl

private theorem drSendCoinsTier2C_cost {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod GhostStT (.prod PlainT BV512))) :
    (drSendCoinsTier2C (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) inpE).cost ≤ inpE.cost + 67815 + 10 * (ℓ / 32 + 1) := by
  have h1 := liftCompCoins_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
    (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (ℓ := ℓ) PrfI)
      (Γ := [.prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.GhostStT
        (.prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PlainT
          Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV512)]) .v0)
    (noKemKeyGenComp_drSendC_v0 (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (encT := encT) (decT := decT))
  have h2 := drSendC_cost (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (ℓ := ℓ) PrfI)
    (Γ := [.prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.GhostStT
      (.prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PlainT
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.BV512)]) .v0
  have h12 : (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl
      (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (ℓ := ℓ) PrfI)
        (Γ := [.prod CryptoVerification.E2E.Costed.GhostStT
          (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)])
        .v0)).cost ≤ 67810 + 10 * (ℓ / 32 + 1) :=
    (h1.trans h2).trans (by simp [Expr.v0, Expr.cost])
  simp only [drSendCoinsTier2C, wk1Comp_cost, Comp.cost]; omega

private theorem drSendCoinsTier2C_size {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod GhostStT (.prod PlainT BV512))) :
    (drSendCoinsTier2C (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) inpE).size ≤ inpE.size + 620010 := by
  let tInp : Ty (e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.GhostStT
      (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)
  let cE2E := drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (ℓ := ℓ) PrfI)
    (Γ := [tInp]) .v0
  have h1 := liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl cE2E
  have h2 := drSendC_spqr_size_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) (coinE2EIface (ℓ := ℓ) PrfI) (.v0 : Expr EOps [tInp] tInp)
  dsimp only [cE2E] at h1
  simp only [Expr.size, Expr.v0] at h2
  simp only [drSendCoinsTier2C, wk1Comp_size, Comp.size, Expr.v0] at h1 h2 ⊢; omega

private theorem receiveSpkAtomicC_cost_tier2 {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) sE gE cE rcE).cost ≤
      sE.cost + gE.cost + cE.cost + rcE.cost + 5105000 + 9 * (ℓ / 32 + 1) := by
  rdsl_ub_step! keeping [SpkLeakRedRInDefs.senderKeyPtAtomicE, SpkLeakRedRInDefs.prepRecvB0StateAtomicE,
      AtomicSessionBridge.drReceiveAtomicC]
    using [SpkLeakRedRInDefs.cost_senderKeyPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam),
      SpkLeakRedRInDefs.cost_prepRecvB0StateAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam),
      drReceiveAtomicC_cost_exact (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) PrfI]
  simp only [_root_.ReductionDsl.atomicFig8Ops, _root_.ReductionDsl.atomicFsOps,
    _root_.ReductionDsl.atomicGroupOps, _root_.ReductionDsl.Ops.sum, Sum.elim,
    _root_.ReductionDsl.AtomicPureOp.cost, _root_.ReductionDsl.AtomicGroupOp.cost]
  omega

@[expose] def spkInitHaltedTier2C :
    Comp AOps PrfI [BV256] (.prod .unit (spkHaltedTier2StTy ℓ Pt)) :=
  .bind (Comp.sample (I := PrfI) UniformSamplerTag.bool .unit)
    (.bind (atomicDraw256 (I := PrfI) rfl)
      (.bind (atomicDraw256 (I := PrfI) rfl)
        (.bind (atomicDraw256 (I := PrfI) rfl)
          (.bind
            (Comp.query (I := PrfI) ()
              (sessGroupOp .ptDh
                (.pair .v4 (sessGroupOp .ptDh (.pair .v1 (sessGroupOp .ptBase .unit))))))
            (let sVar : Expr AOps _ BV256 := .var (.succ (.succ (.succ (.succ (.succ .zero)))))
             let initArgE : Expr AOps _ (liftTy (Pt := Pt) (spkInitArgT ℓ)) :=
               .pair .v4 (.pair sVar (.pair (sessGroupOp .rootExpandPrg .v0)
                 (.pair .v3 (.pair .v2 .v1))))
             let gsE2EE :=
               Expr.letE initArgE
                 (wk1Expr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                   (encT := encT) (decT := decT) (lam := lam)
                   (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K)
                     (decT := decT) (encT := encT) idA idB)))
             let gs2E : Expr AOps _ (tier2GsTy ℓ Pt) :=
               .letE (.pair .v4 (.fst gsE2EE))
                 (initGsTier2E (.fst (.snd .v0)) (.snd (.snd .v0)) (.fst .v0))
             .ret (.pair .unit
               (.pair (.pair sVar gs2E)
                 (initKemFailSessionTrackTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                   (encT := encT) (decT := decT) (lam := lam) .v1))))))))

theorem spkInitHaltedTier2C_queries :
    (spkInitHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [spkInitHaltedTier2C, atomicDraw256, Comp.queries]

theorem spkInitHaltedTier2C_cost :
    (spkInitHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB).cost ≤ 75000 := by
  have hl := liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB) rfl
  have hgsE := cost_spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
  rdsl_ub! keeping [wk1Expr, liftExpr, initGsTier2E, initKemFailSessionTrackTier2E, atomicDraw256,
      sessGroupOp]
    using [wk1Expr_cost, hl, hgsE, cost_initGsTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      initKemFailSessionTrackTier2E_cost_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam), atomicDraw256_cost,
      cost_sessGroupOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)]

theorem spkInitHaltedTier2C_size :
    (spkInitHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam idA idB).size ≤ 6500 := by
  have hl := liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)
  have hgsE := size_spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
  have hgrp : ∀ {Γ} (op : _root_.ReductionDsl.AtomicGroupOp)
      (e : Expr AOps Γ (_root_.ReductionDsl.AtomicGroupOp.dom ℓ Pt op)),
      (sessGroupOp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) op e).size = e.size + 1 := fun _ _ => rfl
  rdsl_ub! keeping [wk1Expr, liftExpr, initKemFailSessionTrackTier2E, atomicDraw256, sessGroupOp]
    using [wk1Expr_size, hl, hgsE, initKemFailSessionTrackTier2E_size_le (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam), atomicDraw256_size, hgrp]

@[expose] def spkTrArmHaltedTier2C (qep : ℕ) :
    Comp AOps PrfI
      [.prod (spkHaltedTier2StTy ℓ Pt) (.prod .bool (.prod PlainT (.opt BV512)))]
      (.prod (smRT GhostStT) (spkHaltedTier2StTy ℓ Pt)) :=
  let stH0 := Expr.fst .v0
  let gs0 := Expr.snd (.fst stH0)
  let p0 := Expr.fst (.snd .v0)
  let optR0 := Expr.snd (.snd (.snd .v0))
  .ite (orE (.not (sendOKTier2E gs0 p0)) (gsWinTier2E gs0))
    (.ret (.pair (tier2SmRWireE .none) stH0))
    (.bind (samIfNec512Tier2C C K Dh encPt encT decT lam optR0)
      (.caseOpt (epMgmtTier2E 3 qep (.snd (.fst (.fst .v1))) (.fst (.snd .v1)) (.snd .v0))
        (.ret (.pair (tier2SmRWireE .none) (.fst .v1)))
        (.bind
          (stepKemFailSendTier2C (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (I := PrfI)
            (.fst (.snd (.fst .v2))) (.fst (.snd .v2)) (.fst .v1))
          (.ite (.fst .v0)
            (.ret (.pair (tier2SmRWireE .none)
              (.pair (.fst (.fst .v3)) (.pair (.snd .v0) (.snd (.snd (.fst .v3)))))))
            (.bind
              (drSendCoinsTier2C C K Dh encPt encT decT lam
                (.pair (pGet (gsStTier2E .v1) (.fst (.snd .v3)))
                  (.pair (.fst (.snd (.snd .v3))) (.fst .v2))))
              (let st' : Expr AOps _ GhostStT := .fst .v0
               let ct' : Expr AOps _ (B 32) := .snd .v0
               let trOut : Expr AOps _ (kemTrackTier2T ℓ Pt) := .snd .v1
               let gs1 : Expr AOps _ (tier2GsTy ℓ Pt) := .v2
               let stH4 : Expr AOps _ (spkHaltedTier2StTy ℓ Pt) := .fst .v4
               let s4 : Expr AOps _ BV256 := .fst (.fst stH4)
               let hw4 : Expr AOps _ (honestWiresTier2T ℓ Pt) := .snd (.snd stH4)
               let p4 : Expr AOps _ .bool := .fst (.snd .v4)
               let m4 : Expr AOps _ PlainT := .fst (.snd (.snd .v4))
               let posE : Expr AOps _ posTy :=
                 .pair p4 (.pair (pGet (gsEpochTier2E gs1) p4)
                   (.add (pGet (gsIdxTier2E gs1) p4) (.nat 1)))
               let gs2 : Expr AOps _ (tier2GsTy ℓ Pt) :=
                 recordCiphertextTier2E 3 gs1 p4 st' (tier2RecMk posE m4 ct') (.bool false)
               let hw2 : Expr AOps _ (honestWiresTier2T ℓ Pt) :=
                 recordHonestWireTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                   (encT := encT) (decT := decT) (lam := lam) hw4 ct' p4
               .ret (.pair (tier2SmRWireE (.some ct'))
                 (.pair (.pair s4 gs2) (.pair trOut hw2)))))))))

@[expose] def spkChArmHaltedTier2C (qep : ℕ) :
    Comp AOps PrfI
      [.prod (spkHaltedTier2StTy ℓ Pt)
        (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))]
      (.prod (smRT GhostStT) (spkHaltedTier2StTy ℓ Pt)) :=
  let stH0 := Expr.fst .v0
  let gs0 := Expr.snd (.fst stH0)
  let p0 := Expr.fst (.snd .v0)
  let optR0 := Expr.snd (.snd (.snd (.snd .v0)))
  .ite (orE (.not (sendOKTier2E gs0 p0)) (gsWinTier2E gs0))
    (.ret (.pair (tier2SmRWireE .none) stH0))
    (.bind (samIfNec512Tier2C C K Dh encPt encT decT lam optR0)
      (.caseOpt (epMgmtTier2E 3 qep (.snd (.fst (.fst .v1))) (.fst (.snd .v1)) (.snd .v0))
        (.ret (.pair (tier2SmRWireE .none) (.fst .v1)))
        (.ite (.not (safeChTier2E 3 .v0 (.fst (.snd .v2))))
          (.ret (.pair (tier2SmRWireE .none) (.fst .v2)))
          (.bind
            (stepKemFailSendTier2C (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (I := PrfI)
              (.fst (.snd (.fst .v2))) (.fst (.snd .v2)) (.fst .v1))
            (.ite (.fst .v0)
              (.ret (.pair (tier2SmRWireE .none)
                (.pair (.fst (.fst .v3)) (.pair (.snd .v0) (.snd (.snd (.fst .v3)))))))
              (let mCh3 : Expr AOps _ PlainT :=
                 .ite (gsBTier2E (.snd (.fst (.fst .v3))))
                   (.fst (.snd (.snd (.snd .v3))))
                   (.fst (.snd (.snd .v3)))
               .bind
                 (drSendCoinsTier2C C K Dh encPt encT decT lam
                   (.pair (pGet (gsStTier2E .v1) (.fst (.snd .v3))) (.pair mCh3 (.fst .v2))))
                 (let st' : Expr AOps _ GhostStT := .fst .v0
                  let ct' : Expr AOps _ (B 32) := .snd .v0
                  let trOut : Expr AOps _ (kemTrackTier2T ℓ Pt) := .snd .v1
                  let gs1 : Expr AOps _ (tier2GsTy ℓ Pt) := .v2
                  let stH4 : Expr AOps _ (spkHaltedTier2StTy ℓ Pt) := .fst .v4
                  let s4 : Expr AOps _ BV256 := .fst (.fst stH4)
                  let gsOrig4 : Expr AOps _ (tier2GsTy ℓ Pt) := .snd (.fst stH4)
                  let hw4 : Expr AOps _ (honestWiresTier2T ℓ Pt) := .snd (.snd stH4)
                  let p4 : Expr AOps _ .bool := .fst (.snd .v4)
                  let mCh4 : Expr AOps _ PlainT :=
                    .ite (gsBTier2E gsOrig4)
                      (.fst (.snd (.snd (.snd .v4))))
                      (.fst (.snd (.snd .v4)))
                  let posE : Expr AOps _ posTy :=
                    .pair p4 (.pair (pGet (gsEpochTier2E gs1) p4)
                      (.add (pGet (gsIdxTier2E gs1) p4) (.nat 1)))
                  let gs2 : Expr AOps _ (tier2GsTy ℓ Pt) :=
                    recordCiphertextTier2E 3 gs1 p4 st' (tier2RecMk posE mCh4 ct') (.bool true)
                  let hw2 : Expr AOps _ (honestWiresTier2T ℓ Pt) :=
                    recordHonestWireTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                      (encT := encT) (decT := decT) (lam := lam) hw4 ct' p4
                  .ret (.pair (tier2SmRWireE (.some ct'))
                    (.pair (.pair s4 gs2) (.pair trOut hw2))))))))))

@[expose] def spkDlArmHaltedTier2C :
    Comp AOps PrfI
      [.prod (spkHaltedTier2StTy ℓ Pt) (.prod .bool (B 32))]
      (.prod (smRT GhostStT) (spkHaltedTier2StTy ℓ Pt)) :=
  let stH0 := Expr.fst .v0
  let gs0 := Expr.snd (.fst stH0)
  let p0 := Expr.fst (.snd .v0)
  let c0 := Expr.snd (.snd .v0)
  .ite (gsWinTier2E gs0)
    (.ret (.pair (tier2SmRRecvE .none) stH0))
    (.caseOpt (inTransitTier2E gs0 (otherE p0) c0)
      (.ret (.pair (tier2SmRRecvE .none) (.fst .v0)))
      (.bind (atomicDraw256 (I := PrfI) rfl)
        (.bind
          (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam)
            (.fst (.fst (.fst .v2)))
            (pGet (gsStTier2E (.snd (.fst (.fst .v2)))) (.fst (.snd .v2)))
            (.snd (.snd .v2)) .v0)
          (.caseOpt .v0
            (.ret (.pair (tier2SmRRecvE (.some tier2RecvRejE)) (.fst .v3)))
            (let st' : Expr AOps _ GhostStT := .fst .v0
             let t' : Expr AOps _ .nat := .fst (.snd .v0)
             let i' : Expr AOps _ .nat := .fst (.snd (.snd .v0))
             let m' : Expr AOps _ PlainT := .snd (.snd (.snd .v0))
             let rPos : Expr AOps _ posTy := tier2RecPos .v3
             let stH4 : Expr AOps _ (spkHaltedTier2StTy ℓ Pt) := .fst .v4
             let s4 : Expr AOps _ BV256 := .fst (.fst stH4)
             let gs4 : Expr AOps _ (tier2GsTy ℓ Pt) := .snd (.fst stH4)
             let tr4 : Expr AOps _ (kemTrackTier2T ℓ Pt) := .fst (.snd stH4)
             let hw4 : Expr AOps _ (honestWiresTier2T ℓ Pt) := .snd (.snd stH4)
             let p4 : Expr AOps _ .bool := .fst (.snd .v4)
             let c4 : Expr AOps _ (B 32) := .snd (.snd .v4)
             let mOut : Expr AOps _ (.opt PlainT) :=
               .ite (gsChallTier2E gs4 rPos) .none (.some m')
             let rrAcc : Expr AOps _ (recvResultT (ℓ := ℓ) (Pt := Pt)) :=
               tier2RecvAccE t' i' mOut
             let jOpt : Expr AOps _ (.opt .nat) :=
               findRevHonestWireIdxTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                 (encT := encT) (decT := decT) (lam := lam) hw4 p4 c4
             let trOut : Expr AOps _ (kemTrackTier2T ℓ Pt) :=
               kemOnDeliverPostTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                 (encT := encT) (decT := decT) (lam := lam) p4 jOpt (.some rrAcc) tr4
             .ret (.pair (tier2SmRRecvE (.some rrAcc))
               (.pair (.pair s4 (acceptCiphertextTier2E gs4 p4 st' rPos))
                 (.pair trOut hw4))))))))

@[expose] def spkIjArmHaltedTier2C (qep : ℕ) :
    Comp AOps PrfI
      [.prod BV256 (.prod (tier2GsTy ℓ Pt) (.prod .bool (B 32)))]
      (.prod (smRT GhostStT) (.prod BV256 (tier2GsTy ℓ Pt))) :=
  let s0 : Expr AOps _ BV256 := .fst .v0
  let gs0 : Expr AOps _ (tier2GsTy ℓ Pt) := .fst (.snd .v0)
  let p0 : Expr AOps _ .bool := .fst (.snd (.snd .v0))
  let c0 : Expr AOps _ (B 32) := .snd (.snd (.snd .v0))
  let refuseCond : Expr AOps _ .bool :=
    orE (gsWinTier2E gs0)
      (orE (isSomeE (inTransitTier2E gs0 (otherE p0) c0))
        (orE (.not (safeInjTier2E 3 gs0))
          (.not (ratchetKeyAdmissibleTier2E C K Dh encPt encT decT lam c0))))
  .ite refuseCond
    (.ret (.pair (tier2SmRRecvE .none) (.pair s0 gs0)))
    (.bind (atomicDraw256 (I := PrfI) rfl)
      (.bind
        (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam)
          (.fst .v1) (pGet (gsStTier2E (.fst (.snd .v1))) (.fst (.snd (.snd .v1))))
          (.snd (.snd (.snd .v1))) .v0)
        (.caseOpt .v0
          (.ret (.pair (tier2SmRRecvE (.some tier2RecvRejE))
            (.pair (.fst .v2) (.fst (.snd .v2)))))
          (let st' : Expr AOps _ GhostStT := .fst .v0
           let t' : Expr AOps _ .nat := .fst (.snd .v0)
           let i' : Expr AOps _ .nat := .fst (.snd (.snd .v0))
           let m' : Expr AOps _ PlainT := .snd (.snd (.snd .v0))
           let s3 : Expr AOps _ BV256 := .fst .v3
           let gs3 : Expr AOps _ (tier2GsTy ℓ Pt) := .fst (.snd .v3)
           let p3 : Expr AOps _ .bool := .fst (.snd (.snd .v3))
           .ite (.lt (.nat (qep + 1)) t')
             (.ret (.pair (tier2SmRRecvE (.some tier2RecvRejE)) (.pair s3 gs3)))
             (let posE : Expr AOps _ posTy := .pair (otherE p3) (.pair t' i')
              .ite (trivialTier2E 3 gs3 posE)
                (.ret (.pair (tier2SmRRecvE (.some (tier2RecvAccE t' i' (.some m'))))
                  (.pair s3 (acceptCiphertextTier2E gs3 p3 st' posE))))
                (.ret (.pair (tier2SmRRecvE (.some tier2RecvRejE))
                  (.pair s3 (setWinTier2E gs3 (.bool true))))))))))

@[expose] def spkCrArmHaltedTier2C :
    Comp AOps PrfI
      [.prod (tier2GsTy ℓ Pt) .bool]
      (.prod (smRT GhostStT) (tier2GsTy ℓ Pt)) :=
  let gs0 : Expr AOps _ (tier2GsTy ℓ Pt) := .fst .v0
  let p0 : Expr AOps _ .bool := .snd .v0
  let refuseCond : Expr AOps _ .bool :=
    orE (gsWinTier2E gs0)
      (orE (.not (corrAllowedTier2E gs0 p0))
        (orE (inWindowTier2E gs0 p0) (.not (corrOKTier2E gs0 p0))))
  .ite refuseCond
    (.ret (.pair (tier2SmRCorrE .none) gs0))
    (.ret (.pair (tier2SmRCorrE (.some (pGet (gsStTier2E gs0) p0)))
      (afterCorrAllowedTier2E gs0 p0)))

/-- Combined 5-arm Tier-2 handler for `spkOracleImplTrackHalted`. -/
@[expose] def spkStepHaltedTier2C (qep : ℕ) :
    Comp AOps PrfI
      [spkHaltedTier2StTy ℓ Pt, smQT]
      (.prod (smRT GhostStT) (spkHaltedTier2StTy ℓ Pt)) :=
  .caseSum .v1
    (.bind (.ret (.pair .v1 .v0))
      (wk1Comp (spkTrArmHaltedTier2C C K Dh encPt encT decT lam qep)))
    (.caseSum .v0
      (.bind (.ret (.pair .v2 .v0))
        (wk1Comp (spkChArmHaltedTier2C C K Dh encPt encT decT lam qep)))
      (.caseSum .v0
        (.bind (.ret (.pair .v3 .v0))
          (wk1Comp (spkDlArmHaltedTier2C C K Dh encPt encT decT lam)))
        (.caseSum .v0
          (.bind (.ret (.pair (.fst (.fst .v4)) (.pair (.snd (.fst .v4)) .v0)))
            (.bind (wk1Comp (spkIjArmHaltedTier2C C K Dh encPt encT decT lam qep))
              (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v6))))))
          (.bind (.ret (.pair (.snd (.fst .v4)) .v0))
            (.bind (wk1Comp (spkCrArmHaltedTier2C C K Dh encPt encT decT lam))
              (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.fst .v6)) (.snd .v0)) (.snd .v6)))))))))

theorem spkStepHaltedTier2C_queries (qep : ℕ) :
    (spkStepHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  unfold spkStepHaltedTier2C spkTrArmHaltedTier2C spkChArmHaltedTier2C
    spkDlArmHaltedTier2C spkIjArmHaltedTier2C spkCrArmHaltedTier2C
  simp [Comp.queries, wk1Comp_queries, samIfNec512Tier2C_queries,
    stepKemFailSendTier2C_queries_zero, drSendCoinsTier2C_queries, receiveSpkAtomicC_queries]

private theorem cost_recordCiphertextTier2E_three {Γ : List (Ty ASig)} (hℓ : ℓ < 10 ^ 6)
    (sE : Expr AOps Γ (tier2GsTy ℓ Pt)) (pE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ GhostStT) (rE : Expr AOps Γ (tier2RecTy ℓ Pt)) (isChallE : Expr AOps Γ .bool) :
    (recordCiphertextTier2E 3 sE pE stE rE isChallE).cost ≤
      sE.cost + pE.cost + stE.cost + rE.cost + isChallE.cost + 30 * ℓ + 18500 := by
  rdsl_ub! keeping [SpkTier2Keys.spkWireKeyE, safeChTier2E, tbl1GetE, tbl1SetE, posTblSetE]
    using [cost_spkWireKeyE_of_lt (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hℓ,
      cost_safeChTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_tbl1GetE (O := AOps), cost_tbl1SetE (O := AOps), cost_posTblSetE (O := AOps)]

private theorem spkTrArmHaltedTier2C_cost (hℓ : ℓ < 10 ^ 6) (qep : ℕ) :
    (spkTrArmHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep).cost ≤
      1260000 + 61 * ℓ + 2 * bits qep := by
  rdsl_ub! keeping [sendOKTier2E, tier2SmRWireE, samIfNec512Tier2C, epMgmtTier2E,
      stepKemFailSendTier2C, drSendCoinsTier2C, tier2RecMk, recordCiphertextTier2E, recordHonestWireTier2E]
    using [cost_sendOKTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_tier2SmRWireE (ℓ := ℓ) (Pt := Pt) (O := AOps),
      samIfNec512Tier2C_cost C K Dh encPt encT decT lam,
      cost_epMgmtTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      stepKemFailSendTier2C_cost_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := PrfI),
      drSendCoinsTier2C_cost C K Dh encPt encT decT lam,
      cost_tier2RecMk (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_recordCiphertextTier2E_three C K Dh encPt encT decT lam hℓ,
      recordHonestWireTier2E_cost_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hℓ]

private theorem spkChArmHaltedTier2C_cost (hℓ : ℓ < 10 ^ 6) (qep : ℕ) :
    (spkChArmHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep).cost ≤
      1260000 + 61 * ℓ + 2 * bits qep := by
  rdsl_ub! keeping [sendOKTier2E, tier2SmRWireE, samIfNec512Tier2C, epMgmtTier2E, safeChTier2E,
      stepKemFailSendTier2C, drSendCoinsTier2C, tier2RecMk, recordCiphertextTier2E, recordHonestWireTier2E]
    using [cost_sendOKTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_tier2SmRWireE (ℓ := ℓ) (Pt := Pt) (O := AOps),
      samIfNec512Tier2C_cost C K Dh encPt encT decT lam,
      cost_epMgmtTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_safeChTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      stepKemFailSendTier2C_cost_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := PrfI),
      drSendCoinsTier2C_cost C K Dh encPt encT decT lam,
      cost_tier2RecMk (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_recordCiphertextTier2E_three C K Dh encPt encT decT lam hℓ,
      recordHonestWireTier2E_cost_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hℓ]

private theorem spkDlArmHaltedTier2C_cost (hℓ : ℓ < 10 ^ 6) :
    (spkDlArmHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤
      5150000 + 61 * ℓ := by
  rdsl_ub! keeping [inTransitTier2E, tier2SmRRecvE, atomicDraw256, receiveSpkAtomicC, tier2RecvRejE,
      gsChallTier2E, acceptCiphertextTier2E, tier2RecvAccE, findRevHonestWireIdxTier2E, kemOnDeliverPostTier2E]
    using [cost_inTransitTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hℓ,
      cost_tier2SmRRecvE (ℓ := ℓ) (Pt := Pt) (O := AOps), atomicDraw256_cost,
      receiveSpkAtomicC_cost_tier2 C K Dh encPt encT decT lam, cost_tier2RecvRejE,
      cost_gsChallTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_acceptCiphertextTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_tier2RecvAccE (ℓ := ℓ) (Pt := Pt) (O := AOps),
      findRevHonestWireIdxTier2E_cost_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hℓ,
      kemOnDeliverPostTier2E_cost_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)]

private theorem spkIjArmHaltedTier2C_cost (hℓ : ℓ < 10 ^ 6) (qep : ℕ) :
    (spkIjArmHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep).cost ≤
      5125000 + 31 * ℓ + 2 * bits qep := by
  have hbs := bits_succ_le qep
  rdsl_ub! keeping [inTransitTier2E, safeInjTier2E, ratchetKeyAdmissibleTier2E, tier2SmRRecvE,
      atomicDraw256, receiveSpkAtomicC, tier2RecvRejE, trivialTier2E, acceptCiphertextTier2E,
      setWinTier2E, tier2RecvAccE]
    using [cost_inTransitTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hℓ,
      cost_safeInjTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_ratchetKeyAdmissibleTier2E C K Dh encPt encT decT lam,
      cost_tier2SmRRecvE (ℓ := ℓ) (Pt := Pt) (O := AOps), atomicDraw256_cost,
      receiveSpkAtomicC_cost_tier2 C K Dh encPt encT decT lam, cost_tier2RecvRejE,
      cost_trivialTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_acceptCiphertextTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_setWinTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_tier2RecvAccE (ℓ := ℓ) (Pt := Pt) (O := AOps)]

private theorem spkCrArmHaltedTier2C_cost :
    (spkCrArmHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 500 := by
  rdsl_ub! keeping [corrAllowedTier2E, inWindowTier2E, corrOKTier2E, afterCorrAllowedTier2E, tier2SmRCorrE]
    using [cost_corrAllowedTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_inWindowTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_corrOKTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_afterCorrAllowedTier2E (ℓ := ℓ) (Pt := Pt) (O := AOps),
      cost_tier2SmRCorrE (ℓ := ℓ) (Pt := Pt) (O := AOps)]

theorem spkStepHaltedTier2C_cost (hℓ : ℓ < 10 ^ 6) (qep : ℕ) :
    (spkStepHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep).cost ≤
      5160000 + 61 * ℓ + 2 * bits qep := by
  rdsl_ub! keeping [wk1Comp, spkTrArmHaltedTier2C, spkChArmHaltedTier2C,
      spkDlArmHaltedTier2C, spkIjArmHaltedTier2C, spkCrArmHaltedTier2C]
    using [wk1Comp_cost,
      spkTrArmHaltedTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hℓ qep,
      spkChArmHaltedTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hℓ qep,
      spkDlArmHaltedTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hℓ,
      spkIjArmHaltedTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hℓ qep,
      spkCrArmHaltedTier2C_cost (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam]

private theorem size_inTransitTier2E {Γ : List (Ty ASig)} (hℓ : ℓ < 10 ^ 6)
    (sE : Expr AOps Γ (tier2GsTy ℓ Pt)) (pE : Expr AOps Γ .bool) (cE : Expr AOps Γ (B 32)) :
    (inTransitTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) sE pE cE).size ≤ sE.size + pE.size + cE.size + 900 := by
  rdsl_ub! keeping [SpkTier2Keys.spkWireKeyE]
    using [size_spkWireKeyE_of_lt (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hℓ]

private theorem size_acceptCiphertextTier2E {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (tier2GsTy ℓ Pt)) (pE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ GhostStT) (posE : Expr AOps Γ posTy) :
    (acceptCiphertextTier2E (O := AOps) sE pE stE posE).size ≤
      2 * sE.size + pE.size + stE.size + 3 * posE.size + 1500 := by
  rdsl_ub!

private theorem size_recordCiphertextTier2E_three {Γ : List (Ty ASig)} (hℓ : ℓ < 10 ^ 6)
    (sE : Expr AOps Γ (tier2GsTy ℓ Pt)) (pE : Expr AOps Γ .bool)
    (stE : Expr AOps Γ GhostStT) (rE : Expr AOps Γ (tier2RecTy ℓ Pt)) (isChallE : Expr AOps Γ .bool) :
    (recordCiphertextTier2E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) 3 sE pE stE rE isChallE).size ≤
      sE.size + pE.size + stE.size + rE.size + isChallE.size + 1800 := by
  rdsl_ub! keeping [SpkTier2Keys.spkWireKeyE]
    using [size_spkWireKeyE_of_lt (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hℓ]

private theorem size_epMgmtTier2E_three {Γ : List (Ty ASig)} (qep : ℕ)
    (sE : Expr AOps Γ (tier2GsTy ℓ Pt)) (pE : Expr AOps Γ .bool) (badE : Expr AOps Γ .bool) :
    (epMgmtTier2E (O := AOps) 3 qep sE pE badE).size ≤
      sE.size + pE.size + badE.size + 2 * bits qep + 350 := by
  rdsl_ub!

theorem spkStepHaltedTier2C_size (hℓ : ℓ < 10 ^ 6) (qep : ℕ) :
    (spkStepHaltedTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam qep).size ≤
      3900000 + 6 * bits qep := by
  have hbs := bits_succ_le qep
  rdsl_ub! keeping [wk1Comp, atomicDraw256, samIfNec512Tier2C, epMgmtTier2E,
      stepKemFailSendTier2C, drSendCoinsTier2C, recordCiphertextTier2E, recordHonestWireTier2E,
      inTransitTier2E, receiveSpkAtomicC, acceptCiphertextTier2E, findRevHonestWireIdxTier2E,
      kemOnDeliverPostTier2E, ratchetKeyAdmissibleTier2E]
    using [wk1Comp_size, atomicDraw256_size, samIfNec512Tier2C_size C K Dh encPt encT decT lam,
      size_epMgmtTier2E_three C K Dh encPt encT decT lam qep,
      stepKemFailSendTier2C_size_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I := PrfI),
      drSendCoinsTier2C_size C K Dh encPt encT decT lam,
      size_recordCiphertextTier2E_three C K Dh encPt encT decT lam hℓ,
      recordHonestWireTier2E_size_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hℓ,
      size_inTransitTier2E C K Dh encPt encT decT lam hℓ,
      receiveSpkAtomicC_size_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam),
      size_acceptCiphertextTier2E C K Dh encPt encT decT lam,
      findRevHonestWireIdxTier2E_size_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hℓ,
      kemOnDeliverPostTier2E_size_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam),
      size_ratchetKeyAdmissibleTier2E C K Dh encPt encT decT lam]

@[expose] def spkFinishTier2C : Comp AOps PrfI [spkHaltedTier2StTy ℓ Pt, .bool] .bool :=
  .ret (orE (boolEq (gsBTier2E (.snd (.fst .v0))) .v1) (gsWinTier2E (.snd (.fst .v0))))

theorem spkFinishTier2C_cost :
    (spkFinishTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).cost ≤ 30 := by
  simp only [spkFinishTier2C, orE, boolEq, gsBTier2E, gsWinTier2E, Comp.cost, Expr.cost, Expr.v0, Expr.v1]; omega

theorem spkFinishTier2C_size :
    (spkFinishTier2C (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).size ≤ 30 := by
  simp only [spkFinishTier2C, orE, boolEq, gsBTier2E, gsWinTier2E, Comp.size, Expr.size, Expr.v0, Expr.v1]; omega


end HaltedTier2

end Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2Defs
