/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSim -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost
public import Computational.Proofs.E2E.Dsl.SpqrSim -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Tracker-Halted Step Handler for `uniformStart`

Constructs the 5-oracle step handler `r1OracleStepTrackC` over `atomicSessionOps` and
`coinOnlyIface` for `configR1OnCurve`, and proves its query, cost, size, and evaluation lemmas.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Iface Expr Comp
  bits atomicSig atomicSessionOps coinOnlyIface e2eSessionCodec BV512 B PlainT)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.Ratchet.LibsignalInst (ratchetKeyAdmissible configR1OnCurve)
open CryptoGames.Ratchet.LibsignalSim (kemTrackEnc)
open CryptoGames.SM (GameState samIfNec injectR corrR partyEnc posEnc orE pGet pair_eval orE_eval
  pGet_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState)
open CryptoGames.LibsignalSM.Proofs.Refinement (KemFailTrackState stepKemFailSend)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes liftStateT paramsIdsWithSpqr sessionSchemeFixedSpk)
open CryptoVerification.E2E.Costed (e2eSig e2eOps smQT smQenc smRT recvResultT recvResultEnc)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv)
open Computational.Proofs.E2E.Dsl.SmReachInv (dedupComp SmReachBounded)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendC_queries drSendC_cost
  drSendC_eval)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (smRenc
  e2eGsTy e2eGsEnc e2eGsSt e2eGsB e2eGsWin e2eGsEpoch e2eGsIdx
  e2eSendOKE eval_e2eSendOKE cost_e2eSendOKE_le
  e2eEpMgmtE eval_e2eEpMgmtE cost_e2eEpMgmtE_le
  e2eSafeChE eval_e2eSafeChE cost_e2eSafeChE_le
  e2eRecordE eval_e2eRecordE cost_e2eRecordE_le)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSim (mkE2ECoinSamplers
  e2eSamIfNec512C e2eSamIfNec512C_queries_zero e2eSamIfNec512C_cost e2eSamIfNec512C_eval
  drDlArmC drIjArmC drDlArmC_cost drIjArmC_cost drDlArmC_eval drIjArmC_eval)
open Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize (drSendC_spqr_size_le
  drDlArmC_spqr_size_le drIjArmC_spqr_size_le
  size_e2eSendOKE_le size_e2eEpMgmtE_le size_e2eSafeChE_le size_e2eRecordE_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  liftTy liftVal coinE2EIface coinE2ESamplers
  liftCompCoins liftCompCoins_queries_zero liftCompCoins_cost liftCompCoins_eval)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (comp_eval_ret comp_eval_bind
  comp_eval_bind_ret comp_eval_ite comp_eval_caseOpt comp_eval_caseSum
  liftP_unif_eq_self liftVal_smQenc liftCompCoins_size_le)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT kemTrackAtomicEnc)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost (trE_cand
  stepKemFailSendAtomicC stepKemFailSendAtomicC_queries_zero stepKemFailSendAtomicC_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (stepKemFailSendAtomicC_eval)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitness (KemTrackDeliverInv
  kemOnDeliverPostAtomicE_eval)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
  (kemOnDeliverPostAtomicE kemOnDeliverPostAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedLoopAndCost (kemCandVecToBv)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (stepKemFailSendAtomicC_size_le
  kemOnDeliverPostAtomicE_size_le)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init (callSub1C
  callSub1C_queries callSub1C_cost callSub1C_size callSub1C_eval KemFailSessionTrack
  transmitRSessionTrackHalted challRSessionTrackHalted deliverRSessionTrackHalted
  oracleImplRSessionTrackHalted sessionHaltedStTy kemSessionTrackEnc sessionHaltedEnc
  findRevHonestWiresIdxE findRevHonestWiresIdxE_eval findRevHonestWiresIdxE_cost
  findRevHonestWiresIdxE_size noAliceBelow10E r1CrArmC r1CrArmC_cost r1CrArmC_eval)

section StepHalted

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "EPlainT" => CryptoVerification.E2E.Costed.PlainT
local notation "EBV512" => CryptoVerification.E2E.Costed.BV512
local notation "EGhostStT" => CryptoVerification.E2E.Costed.GhostStT
local notation "EB" => CryptoVerification.E2E.Costed.B
local notation "liftCoins" => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
local notation "mkStepKem" => stepKemFailSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "mkFindRev" => findRevHonestWiresIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "mkDeliverPost" => kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

@[expose, reducible] def preSendInTy (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.prod (.opt EPlainT) (.opt EBV512))))

@[expose, reducible] def preSendOutTy (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.prod EBV512 .bool)))

@[expose] def preSendE2EC (Δ qep : ℕ) :
    Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt)) [preSendInTy ℓ] (.opt (preSendOutTy ℓ)) :=
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt)
  .ite (orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0)))
    (.ret .none)
    (.bind (e2eSamIfNec512C coins (.snd (.snd (.snd (.snd .v0)))))
      (.caseOpt (e2eEpMgmtE Δ qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0))
        (.ret .none)
        (.caseOpt (.fst (.snd (.snd (.snd .v2))))
          (.ret (.some (.pair .v0
            (.pair (.fst (.snd .v2))
              (.pair (.fst (.snd (.snd .v2))) (.pair (.fst .v1) (.bool false)))))))
          (.ite (.not (e2eSafeChE Δ .v1 (.fst (.snd .v3))))
            (.ret .none)
            (.ret (.some (.pair .v1
              (.pair (.fst (.snd .v3))
                (.pair (.ite (e2eGsB (.fst .v3)) .v0 (.fst (.snd (.snd .v3))))
                  (.pair (.fst .v2) (.bool true)))))))))))

local notation "mkPreSend" => preSendE2EC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)

private theorem preSendE2EC_cost (Δ qep : ℕ) :
    (mkPreSend Δ qep).cost ≤ 1500 + 2 * bits Δ + bits qep := by
  rdsl_ub [preSendE2EC, orE, e2eGsWin, e2eGsB]
    using [cost_e2eSendOKE_le, e2eSamIfNec512C_cost, cost_e2eEpMgmtE_le, cost_e2eSafeChE_le]

@[expose] def postSendE2EC (q Δ : ℕ) :
    Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt)) [preSendOutTy ℓ] (.prod (EB 32) (e2eGsTy ℓ)) :=
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  .bind
    (drSendC hooks (coinE2EIface (coinOnlyIface ℓ Pt))
      (.pair (pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0)))
        (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))))))
    (let st' := Expr.fst .v0
     let ct' := Expr.snd .v0
     let s1 := Expr.fst .v1
     let p1 := Expr.fst (.snd .v1)
     let m1 := Expr.fst (.snd (.snd .v1))
     let isCh1 := Expr.snd (.snd (.snd (.snd .v1)))
     let posE := Expr.pair p1
       (.pair (pGet (e2eGsEpoch s1) p1) (.add (pGet (e2eGsIdx s1) p1) (.nat 1)))
     .ret (.pair ct' (e2eRecordE q Δ s1 p1 st' posE m1 ct' isCh1)))

local notation "mkPostSend" => postSendE2EC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)

private theorem postSendE2EC_cost (q Δ : ℕ) :
    (mkPostSend q Δ).cost ≤ 2470000 + 10 * (ℓ / 32 + 1) + 135 * q + bits Δ := by
  rdsl_ub [postSendE2EC, pGet, e2eGsSt, e2eGsEpoch, e2eGsIdx]
    using [drSendC_cost, cost_e2eRecordE_le]

@[expose] def classifyQryE {Γ : List (Ty ASig)} (qryE : Expr AOps Γ (liftTy (Pt := Pt) smQT)) :
    Expr AOps Γ
      (.sum (.prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512))))
        (.sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool))) :=
  .caseSum qryE
    (.inl (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair .none (.snd (.snd .v0))))))
    (.caseSum .v0
      (.inl (.pair (.fst .v0)
        (.pair (.fst (.snd .v0))
          (.pair (.some (.fst (.snd (.snd .v0)))) (.snd (.snd (.snd .v0)))))))
      (.inr .v0))

@[expose, reducible] def sendSomeContC (q Δ : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt)
      [liftTy (Pt := Pt) (preSendOutTy ℓ), .opt (liftTy (Pt := Pt) (preSendOutTy ℓ)),
       .prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512))),
       sessionHaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT]
      (.prod (liftTy (Pt := Pt) (smRT EGhostStT)) (sessionHaltedStTy ℓ Pt)) :=
  let noneWire : Expr AOps _ (liftTy (Pt := Pt) (smRT EGhostStT)) := .pair .none (.pair .none .none)
  .bind (mkStepKem q (.fst (.snd .v3)) (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))))
    (.caseOpt (trE_cand (.fst .v0))
      (.bind (callSub1C (liftCoins (mkPostSend q Δ)) .v1)
        (.ret (.pair (.pair (.some (.fst .v0)) (.pair .none .none))
          (.pair (.snd .v0)
            (.pair (.fst .v1) (.cons (.pair (.fst .v0) (.fst (.snd .v2))) (.snd (.snd .v5))))))))
      (.ret (.pair noneWire (.pair (.fst .v5) (.pair (.snd .v1) (.snd (.snd .v5)))))))

local notation "mkSendCont" => sendSomeContC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

@[expose, reducible] def sendArmC (q Δ qep : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt)
      [.prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512))),
       sessionHaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT]
      (.prod (liftTy (Pt := Pt) (smRT EGhostStT)) (sessionHaltedStTy ℓ Pt)) :=
  let noneWire : Expr AOps _ (liftTy (Pt := Pt) (smRT EGhostStT)) := .pair .none (.pair .none .none)
  .bind (callSub1C (liftCoins (mkPreSend Δ qep)) (.pair (.fst .v1) .v0))
    (.caseOpt .v0 (.ret (.pair noneWire .v2)) (mkSendCont q Δ))

local notation "mkSendArm" => sendArmC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

/-- Tracker-halted 5-oracle step handler over `atomicSessionOps` for `configR1OnCurve`. -/
@[expose] def r1OracleStepTrackC (q Δ qep : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt)
      [sessionHaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT]
      (.prod (liftTy (Pt := Pt) (smRT EGhostStT)) (sessionHaltedStTy ℓ Pt)) :=
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt)
  .caseSum (classifyQryE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) .v1)
    (mkSendArm q Δ qep)
    (.caseSum .v0
      (.bind (.ret (mkFindRev q (.snd (.snd .v2)) (.fst .v0) (.snd .v0)))
        (.bind
          (callSub1C (liftCoins (drDlArmC hooks coins q
              (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (EB 32))]) (.fst .v0) (.snd .v0)))
            (.pair (.fst .v3) .v1))
          (let tr' := mkDeliverPost q (.fst .v2) .v1 (.fst (.snd (.fst .v0))) (.fst (.snd .v4))
           .ret (.pair (.fst .v0) (.pair (.snd .v0) (.pair tr' (.snd (.snd .v4))))))))
      (.caseSum .v0
        (.bind
          (callSub1C (liftCoins (drIjArmC hooks coins q Δ qep
              (Γ := [.prod (e2eGsTy ℓ) (.prod .bool (EB 32))]) (.fst .v0) (.snd .v0)))
            (.pair (.fst .v3) .v0))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v4)))))
        (.bind
          (callSub1C (liftCoins (r1CrArmC (C := C) (K := K) (decT := decT) (encT := encT)
              (I := coinE2EIface (coinOnlyIface ℓ Pt)) q
              (Γ := [.prod (e2eGsTy ℓ) .bool]) (.fst .v0) (.snd .v0)))
            (.pair (.fst .v3) .v0))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v4)))))))

local notation "mkR1Step" => r1OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

theorem r1OracleStepTrackC_queries_zero (q Δ qep : ℕ) (w : Empty → ℕ) :
    (mkR1Step q Δ qep).queries w (fun _ => 0) = 0 := by
  simp [r1OracleStepTrackC, sendArmC, sendSomeContC, preSendE2EC, postSendE2EC, Comp.queries,
    callSub1C_queries, liftCompCoins_queries_zero, stepKemFailSendAtomicC_queries_zero]

theorem r1OracleStepTrackC_cost (q Δ qep : ℕ) :
    (mkR1Step q Δ qep).cost ≤
      165000000 + 320 * (ℓ / 32 + 1) + 15000 * q + 96 * bits Δ + 32 * bits qep +
        32 * bits (qep + 1) := by
  rdsl_ub [r1OracleStepTrackC, sendArmC, sendSomeContC, classifyQryE, trE_cand]
    using [callSub1C_cost, liftCompCoins_cost, preSendE2EC_cost, postSendE2EC_cost,
      drDlArmC_cost, drIjArmC_cost, r1CrArmC_cost, stepKemFailSendAtomicC_cost,
      findRevHonestWiresIdxE_cost, kemOnDeliverPostAtomicE_cost]

private theorem preSendE2EC_size_le (Δ qep : ℕ) :
    (mkPreSend Δ qep).size ≤ 2 * bits Δ + 2 * bits qep + 850 := by
  rdsl_ub_step [preSendE2EC, e2eSamIfNec512C, orE, e2eGsWin, e2eGsB]
    using [size_e2eSendOKE_le, size_e2eEpMgmtE_le, size_e2eSafeChE_le]
  simp only [coinE2ESamplers, mkE2ECoinSamplers, Comp.size, Expr.size]; omega

private theorem postSendE2EC_size_le (q Δ : ℕ) :
    (mkPostSend q Δ).size ≤ 2 * bits q + bits Δ + 20500 := by
  rdsl_ub [postSendE2EC, pGet, e2eGsSt, e2eGsEpoch, e2eGsIdx]
    using [drSendC_spqr_size_le, size_e2eRecordE_le]

theorem r1OracleStepTrackC_size_le (q Δ qep : ℕ) :
    (mkR1Step q Δ qep).size ≤
      1650000 + 160 * bits q + bits (q + 1) + 50 * bits Δ + 20 * bits qep +
        10 * bits (qep + 1) := by
  have h256 : ∀ {Γ}, ((coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT)
      (coinOnlyIface ℓ Pt)).draw256 (Γ := Γ)).size ≤ 4 := fun {_} => by change 2 ≤ 4; decide
  have hdlS := drDlArmC_spqr_size_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) _ h256
  have hijS := drIjArmC_spqr_size_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) _ h256
  have hcrS : ∀ {Γ} (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool),
      (r1CrArmC (C := C) (K := K) (decT := decT) (encT := encT)
        (I := coinE2EIface (coinOnlyIface ℓ Pt)) q gsE crArg).size ≤
        gsE.size + crArg.size + 650 + 2 * bits q := fun gsE crArg =>
    UniformStartDistinguisherProg.r1CrArmC_size_le q gsE crArg
  rdsl_ub [r1OracleStepTrackC, sendArmC, sendSomeContC, classifyQryE, trE_cand]
    using [callSub1C_size, liftCompCoins_size_le, preSendE2EC_size_le, postSendE2EC_size_le,
      hdlS, hijS, hcrS, stepKemFailSendAtomicC_size_le,
      findRevHonestWiresIdxE_size, kemOnDeliverPostAtomicE_size_le]

private theorem postSendE2EC_eval (q Δ : ℕ) (idA idB : IdentityKey) (spkCoins : BitVec 256)
    (s1 : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (P : Party) (mEff : Plain ℓ) (rCoins : BitVec 512) (isCh : Bool)
    (hgParty : PartyReachInv C K (s1.st P))
    (htr1_le : s1.trans.length ≤ q) (hcp1_le : (dedupComp s1.comp).length ≤ q) :
    (mkPostSend q Δ).eval (.cons (e2eGsEnc s1, (partyEnc P, (mEff, (rCoins, isCh)))) .nil) =
      let out := (sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins).send
        (s1.st P) mEff rCoins
      pure (out.2, e2eGsEnc (s1.record Δ P out.1 ⟨⟨P, s1.epoch P, s1.idx P + 1⟩, mEff, out.2⟩ isCh)) := by
  unfold postSendE2EC; rw [comp_eval_bind]
  set ρ₀ : Env [preSendOutTy ℓ] := .cons (e2eGsEnc s1, (partyEnc P, (mEff, (rCoins, isCh)))) .nil
  have hIn : (Expr.pair (pGet (e2eGsSt (.fst (Expr.v0 (O := EOps)))) (.fst (.snd .v0)))
      (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))))).eval ρ₀ =
      (s1.st P, (mEff, rCoins)) := by rw [pair_eval, pGet_eval _ _ ρ₀ s1.st P rfl rfl]; rfl
  rw [drSendC_eval (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) _ _ ρ₀ idA idB spkCoins
    (hIn.symm ▸ hgParty), hIn]; simp only [pure_bind, comp_eval_ret]
  set ρ₁ : Env (.prod EGhostStT (EB 32) :: _) := .cons _ ρ₀
  have hpos : (Expr.pair (.fst (.snd (Expr.v1 (O := EOps))))
      (.pair (pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1)))
        (.add (pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1)))).eval ρ₁ =
      posEnc ⟨P, s1.epoch P, s1.idx P + 1⟩ := by
    simp only [Expr.eval,
      pGet_eval (t := .nat) (e2eGsEpoch (.fst (Expr.v1 (O := EOps)))) (.fst (.snd .v1)) ρ₁ s1.epoch P rfl rfl,
      pGet_eval (t := .nat) (e2eGsIdx (.fst (Expr.v1 (O := EOps)))) (.fst (.snd .v1)) ρ₁ s1.idx P rfl rfl]; rfl
  simp only [Expr.eval, eval_e2eRecordE q Δ (.fst (Expr.v1 (O := EOps))) (.fst (.snd .v1))
    (.fst .v0) _ (.fst (.snd (.snd .v1))) (.snd .v0) (.snd (.snd (.snd (.snd .v1))))
    ρ₁ s1 P ⟨P, s1.epoch P, s1.idx P + 1⟩ htr1_le hcp1_le rfl rfl hpos]; rfl

private theorem callSub1Lift_eval {t₀ outT : Ty ESig} {Γ : List (Ty ASig)}
    (c : Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt)) [t₀] outT)
    (arg : Expr AOps Γ (liftTy (Pt := Pt) t₀)) (ρ : Env Γ) (v : t₀.denote)
    (harg : arg.eval ρ = liftVal (Pt := Pt) v) :
    (callSub1C (liftCoins c) arg).eval ρ = liftVal (Pt := Pt) <$> c.eval (.cons v .nil) := by
  rw [callSub1C_eval, harg]
  exact liftCompCoins_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl c (.cons v .nil)

private theorem sendSomeContC_eval (q Δ : ℕ) (idA idB : IdentityKey) (spkCoins : BitVec 256)
    (st s1 : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (P : Party) (mEff : Plain ℓ) (rCoins : BitVec 512) (isCh : Bool)
    (vOpt : (Ty.opt (S := ASig) (liftTy (Pt := Pt) (preSendOutTy ℓ))).denote)
    (vReq : (Ty.prod (S := ASig) .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512)))).denote)
    (vSq : (liftTy (Pt := Pt) smQT).denote)
    (hInv : KemTrackDeliverInv C.F K q (kemTrackEnc tr))
    (hgParty : PartyReachInv C K (s1.st P))
    (htr1_le : s1.trans.length ≤ q) (hcp1_le : (dedupComp s1.comp).length ≤ q) :
    (mkSendCont q Δ).eval
      (.cons (liftVal (Pt := Pt) (t := preSendOutTy ℓ) (e2eGsEnc s1, (partyEnc P, (mEff, (rCoins, isCh)))))
        (.cons vOpt (.cons vReq (.cons (sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (st, (tr, hw))) (.cons vSq .nil))))) =
      let tr' := stepKemFailSend C.F K tr P rCoins
      if tr'.cand.isSome then
        pure (liftVal (Pt := Pt) (t := smRT EGhostStT) ((none : Option Bytes), (none, none)),
          sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (st, ({ tr with cand := tr'.cand }, hw)))
      else
        let out := (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins).send
          (s1.st P) mEff rCoins
        pure (liftVal (Pt := Pt) (t := smRT EGhostStT) (some out.2, (none, none)),
          sessionHaltedEnc (ℓ := ℓ) (Pt := Pt)
            (s1.record Δ P out.1 ⟨⟨P, s1.epoch P, s1.idx P + 1⟩, mEff, out.2⟩ isCh,
              (tr', (out.2, P) :: hw))) := by
  unfold sendSomeContC; rw [comp_eval_bind]
  set ρ₀ : Env [liftTy (Pt := Pt) (preSendOutTy ℓ), .opt (liftTy (Pt := Pt) (preSendOutTy ℓ)),
      .prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512))),
      sessionHaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT] :=
    .cons (liftVal (Pt := Pt) (t := preSendOutTy ℓ) (e2eGsEnc s1, (partyEnc P, (mEff, (rCoins, isCh)))))
      (.cons vOpt (.cons vReq (.cons (sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (st, (tr, hw))) (.cons vSq .nil))))
  have hStepTr : (mkStepKem q (.fst (.snd .v3)) (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0))))).eval ρ₀ = _ :=
    stepKemFailSendAtomicC_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) q
      (.fst (.snd .v3)) (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))) ρ₀ tr P rCoins rfl
      (by simp [ρ₀, liftVal, Expr.eval, Expr.v0]) rfl
      (by simpa [kemTrackEnc] using hInv.bOk P) (by simpa [kemTrackEnc] using hInv.sentB_len)
  rw [hStepTr]
  simp only [pure_bind]; rw [comp_eval_caseOpt]
  set tr' := stepKemFailSend C.F K tr P rCoins
  cases hcand : tr'.cand with
  | some candVal =>
    rw [show (trE_cand (.fst .v0 : Expr AOps _ _)).eval _ = some (kemCandVecToBv candVal) by
      simp [trE_cand, kemTrackAtomicEnc, kemTrackEnc, hcand, Expr.eval, Expr.v0]]
    simp [ρ₀, sessionHaltedEnc, kemSessionTrackEnc, liftVal, Expr.eval, Expr.v1, Expr.v5]
  | none =>
    rw [show (trE_cand (.fst .v0 : Expr AOps _ _)).eval _ = none by
        simp [trE_cand, kemTrackAtomicEnc, kemTrackEnc, hcand, Expr.eval, Expr.v0],
      comp_eval_bind, callSub1Lift_eval _ _ _ (e2eGsEnc s1, (partyEnc P, (mEff, (rCoins, isCh)))) rfl,
      postSendE2EC_eval q Δ idA idB spkCoins s1 P mEff rCoins isCh hgParty htr1_le hcp1_le]
    simp [ρ₀, map_pure, sessionHaltedEnc, kemSessionTrackEnc, liftVal,
      AtomicSessionBridge.liftBaseVal, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v5]

private theorem epMgmt_preserve_fields {Δ qep : ℕ}
    {st s1 : GameState (GhostState Bytes) (Plain ℓ) Bytes} {party : Party} {bad : Bool}
    (hep : st.epMgmt Δ qep party bad = some s1) :
    s1.st = st.st ∧ s1.trans = st.trans ∧ s1.comp = st.comp := by
  unfold GameState.epMgmt at hep
  split_ifs at hep <;> simp only [Option.some.injEq] at hep <;> subst hep <;> exact ⟨rfl, rfl, rfl⟩

private theorem sendArmC_eval (q Δ qep : ℕ) (idA idB : IdentityKey) (spkCoins : BitVec 256)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (P : Party) (m0 : Plain ℓ) (m1? : Option (Plain ℓ)) (optR : Option (BitVec 512))
    (vSq : (liftTy (Pt := Pt) smQT).denote)
    (hReach : SmReachBounded C K q st)
    (hInv : KemTrackDeliverInv C.F K q (kemTrackEnc tr)) :
    (sendArmC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q Δ qep).eval
      (.cons (partyEnc P, (m0, (m1?, optR)))
        (.cons (sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (st, (tr, hw))) (.cons vSq .nil))) =
      let cfg := configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)
      let sm := sessionSchemeFixedSpk
        (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins
      ((match m1? with
        | none => ((transmitRSessionTrackHalted C.F K sm Δ qep cfg (P, m0, optR)).run st).run (tr, hw)
        | some m1 => ((challRSessionTrackHalted C.F K sm Δ qep cfg (P, m0, m1, optR)).run st).run (tr, hw)) >>=
        fun ⟨⟨w?, st'⟩, ts'⟩ =>
          pure (liftVal (Pt := Pt) (t := smRT CryptoVerification.E2E.Costed.GhostStT) (w?, (none, none)),
            sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (st', ts'))) := by
  set cfg := configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)
  unfold sendArmC
  rw [comp_eval_bind,
    callSub1Lift_eval _ _ _ (e2eGsEnc st, (partyEnc P, (m0, (m1?, optR))))
      (by cases P <;> cases m1? <;> cases optR <;> rfl)]
  unfold preSendE2EC
  set ρ₁ : Env [preSendInTy ℓ] := .cons (e2eGsEnc st, (partyEnc P, (m0, (m1?, optR)))) .nil
  rw [comp_eval_ite]
  simp only [orE_eval, Expr.eval,
    eval_e2eSendOKE decT encT (.fst (Expr.v0 (O := EOps))) (.fst (.snd .v0)) ρ₁ st P rfl rfl,
    show (CryptoVerification.E2E.configRefuseEarlyBobCorr decT encT).sendOK st P = cfg.sendOK st P from rfl,
    show (e2eGsWin (.fst (Expr.v0 (O := EOps)))).eval ρ₁ = st.win from rfl]
  by_cases hok : cfg.sendOK st P; swap
  · cases m1? <;> simp [hok, transmitRSessionTrackHalted, challRSessionTrackHalted, liftVal,
      Expr.eval, Expr.v0, Expr.v2]
  by_cases hwin : st.win
  · cases m1? <;> simp [hok, hwin, transmitRSessionTrackHalted, challRSessionTrackHalted, liftVal,
      Expr.eval, Expr.v0, Expr.v2]
  simp only [hok, hwin, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    comp_eval_bind, e2eSamIfNec512C_eval,
    liftP_unif_eq_self (coinE2EIface (coinOnlyIface ℓ Pt)) (fun _ => rfl),
    transmitRSessionTrackHalted, challRSessionTrackHalted,
    StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_monadLift, monadLift_self,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [show ∀ {α β : Type} (o : Option (Plain ℓ)) (m : ProbComp α) (f : α → ProbComp β)
      (g : Plain ℓ → α → ProbComp β),
      (match o with | none => m >>= f | some x => m >>= g x) =
        (m >>= fun a => match o with | none => f a | some x => g x a) from
    fun o _ _ _ => by cases o <;> rfl]
  simp only [bind_assoc]
  refine bind_congr fun ⟨rCoins, bad⟩ => ?_
  set ρ₂ : Env (.prod EBV512 .bool :: _) := .cons (rCoins, bad) ρ₁
  rw [comp_eval_caseOpt, eval_e2eEpMgmtE Δ qep _ _ _ ρ₂ st P rfl rfl,
    show (Expr.snd (Expr.v0 (O := EOps))).eval ρ₂ = bad from rfl]
  cases hep : st.epMgmt Δ qep P bad with
  | none => cases m1? <;> simp [liftVal, Expr.eval, Expr.v0, Expr.v2]
  | some s1 =>
    simp only [Option.map_some]
    obtain ⟨hst1, htr1, hcp1⟩ := epMgmt_preserve_fields hep
    cases m1? with
    | none =>
      rw [comp_eval_caseOpt]
      change (Comp.ret (O := EOps) _).eval _ >>= _ = _
      simp only [comp_eval_ret, pure_bind]
      rw [comp_eval_caseOpt]
      change (sendSomeContC q Δ).eval
        (.cons (liftVal (Pt := Pt) (t := preSendOutTy ℓ) (e2eGsEnc s1, (partyEnc P, (m0, (rCoins, false))))) _) = _
      rw [sendSomeContC_eval q Δ idA idB spkCoins st s1 tr hw P m0 rCoins false _ _ _ hInv
            (hst1 ▸ hReach.reach.party P) (htr1 ▸ hReach.lists.trans_le) (hcp1 ▸ hReach.lists.dedupComp_le)]
      by_cases hc : (stepKemFailSend C.F K tr P rCoins).cand.isSome <;>
        simp [hc, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set]
    | some m1 =>
      rw [comp_eval_caseOpt]
      set ρ₃ : Env (CryptoVerification.E2E.Costed.PlainT :: e2eGsTy ℓ :: _) :=
        .cons m1 (.cons (e2eGsEnc s1) ρ₂)
      change (Comp.ite (O := EOps) (.not (e2eSafeChE Δ .v1 (.fst (.snd .v3)))) _ _).eval ρ₃ >>= _ = _
      rw [comp_eval_ite]
      simp only [Expr.eval, eval_e2eSafeChE Δ (.v1 : Expr EOps _ _) (.fst (.snd .v3)) ρ₃ s1 P rfl rfl]
      have hAll : cfg.base.challAllowedIn (s1.epoch P) = true := rfl
      have hMsg : cfg.base.challMsg (s1.epoch P) = none := rfl
      by_cases hsafe : s1.safeCh Δ P
      · simp only [hsafe, hAll, hMsg, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Option.getD_none, comp_eval_ret, pure_bind]
        set mCh := if st.b then m1 else m0
        rw [show ((Expr.pair (.v1 : Expr EOps _ _) (.pair (.fst (.snd .v3))
            (.pair (.ite (e2eGsB (.fst .v3)) .v0 (.fst (.snd (.snd .v3))))
              (.pair (.fst .v2) (.bool true))))).some).eval ρ₃ =
            some (e2eGsEnc s1, (partyEnc P, (mCh, (rCoins, true)))) by
          simp [ρ₃, ρ₂, ρ₁, mCh, e2eGsB, e2eGsEnc, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3],
          comp_eval_caseOpt]
        change (sendSomeContC q Δ).eval _ = _
        rw [sendSomeContC_eval q Δ idA idB spkCoins st s1 tr hw P mCh rCoins true _ _ _ hInv
              (hst1 ▸ hReach.reach.party P) (htr1 ▸ hReach.lists.trans_le) (hcp1 ▸ hReach.lists.dedupComp_le)]
        by_cases hc : (stepKemFailSend C.F K tr P rCoins).cand.isSome <;>
          simp [hc, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set]
      · simp [hsafe, hAll, liftVal, Expr.eval, Expr.v0, Expr.v2]

private theorem eval_v0_cons {Γ : List (Ty ASig)} {t : Ty ASig} (x : t.denote) (ρ : Env Γ) :
    (Expr.v0 : Expr AOps (t :: Γ) t).eval (.cons x ρ) = x := rfl

private theorem liftStateT_run_state {σ τ α : Type}
    (x : StateT σ ProbComp α) (s : σ) (t : τ) :
    ((liftStateT x : StateT σ (StateT τ ProbComp) α).run s).run t =
      (x.run s >>= fun a => pure (a, t)) := rfl

private theorem callSub1Lift_gsArm_eval {argT : Ty ESig} {Γ : List (Ty ASig)}
    (cArm : Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt)) [.prod (e2eGsTy ℓ) argT]
      (.prod (smRT CryptoVerification.E2E.Costed.GhostStT) (e2eGsTy ℓ)))
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party)) (argV : argT.denote) {Ans : Type}
    (encAns : Ans → (smRT CryptoVerification.E2E.Costed.GhostStT).denote)
    (m : StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes) ProbComp Ans)
    {t1 t2 : Ty ASig} (v1 : t1.denote) (v2 : t2.denote) (ρ : Env Γ)
    (hcArm : cArm.eval (.cons (e2eGsEnc st, argV) .nil) =
      Prod.map encAns e2eGsEnc <$> (coinE2EIface (coinOnlyIface ℓ Pt)).liftP (m.run st)) :
    (Comp.bind (callSub1C (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl cArm)
        (.pair (.fst .v3) .v0))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v4))))).eval
      (.cons (liftVal (Pt := Pt) argV)
        (.cons v1 (.cons v2 (.cons (sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (st, (tr, hw))) ρ)))) =
      (((liftStateT m :
          StateT _ (StateT (KemFailSessionTrack C.F Bytes) ProbComp) Ans).run st).run (tr, hw) >>=
        fun ⟨⟨ans, st'⟩, ts'⟩ =>
          pure (liftVal (Pt := Pt) (t := smRT CryptoVerification.E2E.Costed.GhostStT) (encAns ans),
            sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (st', ts'))) := by
  rw [comp_eval_bind, callSub1Lift_eval cArm _ _ (e2eGsEnc st, argV) rfl, hcArm,
    liftP_unif_eq_self (coinE2EIface (coinOnlyIface ℓ Pt)) (fun _ => rfl)]
  simp only [liftStateT_run_state, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind, comp_eval_ret]
  exact bind_congr fun ⟨_, _⟩ => rfl

theorem r1OracleStepTrackC_eval (q Δ qep : ℕ)
    (idA idB : IdentityKey) (spkCoins : BitVec 256)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (hReach : SmReachBounded C K q st)
    (hInv : KemTrackDeliverInv C.F K q (kemTrackEnc tr)) (hHw : hw.length ≤ q) :
    (r1OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q Δ qep).eval
      (.cons (sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (st, (tr, hw)))
        (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)) =
      (do
        let ((ans, st'), ts') ←
          ((oracleImplRSessionTrackHalted C.F K
            (sessionSchemeFixedSpk
              (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins)
            Δ qep (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)) sq).run
            st).run (tr, hw)
        pure (liftVal (Pt := Pt)
          (smRenc (ℓ := ℓ) (stT := CryptoVerification.E2E.Costed.GhostStT) id sq ans),
          sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (st', ts'))) := by
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt)
  let sm := sessionSchemeFixedSpk
    (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins
  set cfg := configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)
  rw [← liftVal_smQenc Pt sq]; unfold r1OracleStepTrackC
  rcases sq with (((⟨P, m, optR⟩ | ⟨P, m0, m1, optR⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · rw [comp_eval_caseSum, show (classifyQryE .v1 : Expr AOps _ _).eval _ =
        .inl (partyEnc P, (m, (none, optR))) by cases P <;> cases optR <;> rfl]
    exact sendArmC_eval q Δ qep idA idB spkCoins st tr hw P m none optR _ hReach hInv
  · rw [comp_eval_caseSum, show (classifyQryE .v1 : Expr AOps _ _).eval _ =
        .inl (partyEnc P, (m0, (some m1, optR))) by cases P <;> cases optR <;> rfl]
    exact sendArmC_eval q Δ qep idA idB spkCoins st tr hw P m0 (some m1) optR _ hReach hInv
  · rw [comp_eval_caseSum, show (classifyQryE .v1 : Expr AOps _ _).eval _ =
        .inr (.inl (partyEnc Q, w)) by cases Q <;> rfl]
    dsimp only; rw [comp_eval_caseSum, eval_v0_cons]; dsimp only; rw [comp_eval_bind_ret]
    rw [findRevHonestWiresIdxE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) q (.snd (.snd .v2)) (.fst .v0) (.snd .v0) _ hw Q w hHw
      rfl rfl rfl, comp_eval_bind, callSub1Lift_eval _ _ _ (e2eGsEnc st, (partyEnc Q, w)) rfl,
      drDlArmC_eval hooks coins q (.fst .v0) (.snd .v0) _ idA idB spkCoins st Q w hReach rfl rfl,
      liftP_unif_eq_self (coinE2EIface (coinOnlyIface ℓ Pt)) (fun _ => rfl)]
    change _ = (((deliverRSessionTrackHalted C.F K sm cfg (Q, w)).run st).run (tr, hw) >>= _)
    unfold deliverRSessionTrackHalted
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, liftStateT_run_state,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun ⟨rr?, st'⟩ => ?_
    rw [comp_eval_ret]
    set ρDl : Env [.prod (liftTy (Pt := Pt) (smRT EGhostStT)) (liftTy (Pt := Pt) (e2eGsTy ℓ)),
        .opt .nat, .prod .bool (B 32),
        .sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool),
        sessionHaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT] :=
      .cons (liftVal (Pt := Pt) (t := .prod (smRT EGhostStT) (e2eGsTy ℓ))
          ((none, (rr?.map recvResultEnc, none)), e2eGsEnc st'))
        (.cons (hw.reverse.findIdx? fun wp => wp.1 == w && wp.2 == Q.other)
          (.cons (partyEnc Q, w)
            (.cons (.inl (partyEnc Q, w))
              (.cons (sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (st, (tr, hw)))
                (.cons (liftVal (Pt := Pt) (smQenc (St := GhostState Bytes) (.inl (.inl (.inr (Q, w)))))) .nil)))))
    have hdel := kemOnDeliverPostAtomicE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) q (.fst .v2) .v1 (.fst (.snd (.fst .v0))) (.fst (.snd .v4))
      ρDl Q (hw.reverse.findIdx? fun wp => wp.1 == w && wp.2 == Q.other) rr? tr
      (by simp [ρDl, Expr.eval, Expr.v2]) rfl
      (by rcases rr? with _ | (_ | ⟨_, _, _ | _⟩) <;> rfl) rfl hInv
    dsimp only [Prod.map]
    simp only [ρDl, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Env.get] at hdel ⊢
    rw [hdel]; simp only [Bool.beq_eq_decide_eq]
    generalize List.findIdx? _ hw.reverse = k?
    rcases rr? with _ | (_ | ⟨_, _, _ | _⟩) <;>
      try (simp [StateT.run_pure, sessionHaltedEnc, kemSessionTrackEnc, liftVal, smRenc]; rfl)
    all_goals cases k? <;>
      (simp [StateT.run_pure, StateT.run_map, StateT.run_lift, StateT.run_modify,
        sessionHaltedEnc, kemSessionTrackEnc, liftVal, smRenc]; rfl)
  · rw [comp_eval_caseSum, show (classifyQryE .v1 : Expr AOps _ _).eval _ =
        .inr (.inr (.inl (partyEnc Q, w))) by cases Q <;> rfl]
    dsimp only; rw [comp_eval_caseSum, eval_v0_cons]; dsimp only
    rw [comp_eval_caseSum, eval_v0_cons]; dsimp only
    exact callSub1Lift_gsArm_eval
      (drIjArmC hooks coins q Δ qep (.fst .v0) (.snd .v0))
      st tr hw (partyEnc Q, w) (smRenc id (.inl (.inr (Q, w)))) (injectR sm Δ qep cfg (Q, w)) _ _ _
      (drIjArmC_eval hooks coins q Δ qep (.fst .v0) (.snd .v0) _ idA idB spkCoins st Q w hReach rfl rfl)
  · rw [comp_eval_caseSum, show (classifyQryE .v1 : Expr AOps _ _).eval _ =
        .inr (.inr (.inr (partyEnc P))) by cases P <;> rfl]
    dsimp only; rw [comp_eval_caseSum, eval_v0_cons]; dsimp only
    rw [comp_eval_caseSum, eval_v0_cons]; dsimp only
    exact (callSub1Lift_gsArm_eval
      (r1CrArmC (C := C) (K := K) (decT := decT) (encT := encT) (I := coinE2EIface (coinOnlyIface ℓ Pt))
        q (.fst .v0) (.snd .v0))
      st tr hw (partyEnc P) (fun st? => (none, (none, st?))) (corrR cfg P) _ _ _
      (r1CrArmC_eval q (.fst .v0) (.snd .v0) _ st P hReach.lists rfl rfl)).trans
      (bind_congr fun ⟨⟨st?, _⟩, _⟩ => by cases st? <;> rfl)

end StepHalted

end Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step
