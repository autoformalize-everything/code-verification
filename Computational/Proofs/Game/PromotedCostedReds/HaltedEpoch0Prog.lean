/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitness -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.E2E.Dsl.DrSessionSim
public import Computational.Specifications.Game.StatementPqOomFlag
public import Computational.Proofs.E2E.Dsl.StartAndExtSmAux -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes

/-!
# Tracker-Halted Promoted `CostedReduction` Witness for `epoch0Distinguisher`

Constructs `epoch0DistinguisherProgHalted`, the `KemFailTrackState`-halted `CostedReduction`
witness over `atomicSessionOps` and `coinOnlyIface` for `epoch0DistinguisherTrackHalted`, and
proves `GRedBounded` and exact `.eval` agreement.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog

open OracleSpec OracleComp
open _root_.ReductionDsl (Ty Env Expr Comp CostedReduction bits reductionSizeBudget
  atomicSig atomicSessionOps coinOnlyIface e2eSessionCodec BV256 BV512 PlainT B UniformSamplerTag)
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open PRGScheme (PRGAdversary)
open CryptoGames.Ratchet.LibsignalInst (libsignalSessionSchemeFromEpoch0Keys ratchetKeyAdmissible)
open CryptoGames.Ratchet.LibsignalSim (configEpoch0Distinguisher kemTrackEnc)
open CryptoGames.SM (RecvResult GameState ConfigR Adversary
  initState samIfNec transmitR transmitImpl challR challImpl deliverR injectR corrR
  oracleImplR spec MakesAtMostQueries partyEnc isSomeE isSomeE_eval)
open CryptoGames.LibsignalSession (Params Crypto ShaCompress IdentityKey PublicKey RootKey
  GhostState)
open CryptoGames.LibsignalSM.Proofs.Refinement (KemFailTrackState initKemFailTrack
  stepKemFailSend stepKemFailDeliver)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open CryptoVerification.E2E (Bytes configRefuseEarlyBobCorr liftStateT paramsIdsWithSpqr paramsV1
  sessionSchemeFixedSpk)
open CryptoVerification.E2E.HeadlineU (sample_prod_bindU)
open CryptoVerification.E2E.Costed (e2eSig e2eOps smQT smQenc smRT recvResultEnc
  E2EPureOp E2EUnifBase e2eSamplers gRedBounded_of_bounds)
open Computational.Proofs.E2E.Dsl.TablesHonest (size_e2ePureOp size_e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (v eLet eCaseOpt)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE initFixedSpkAliceE
  initFixedSpkGsE eval_initFixedSpkGsE cost_initFixedSpkGsE)
open Computational.Proofs.E2E.Dsl.SmReachInv (SmReachBounded smReachBounded_initState
  smReachBounded_oracleImplR)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (partyToBool_eq_partyEnc smRenc
  e2eGsTy e2eGsEnc)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC drDlArmC_eval)
open Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg (epoch0IjArmC
  epoch0IjArmC_eval epoch0CrArmC epoch0CrArmC_eval)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest (atomicSessionOps_sizeHonest
  atomicSamplers_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessPureOp sessSpqrKemOp
  zeroPqxdhPrims liftTy liftBaseVal liftVal coinE2EIface coinE2ESamplers
  liftCompCoins liftCompCoins_queries_zero liftCompCoins_cost liftCompCoins_eval)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (comp_eval_ret comp_eval_bind
  comp_eval_bind_ret comp_eval_ite comp_eval_caseOpt comp_eval_caseSum
  eval_eq_simulateQ_of_enc isQueryBoundP_of_makesAtMostQueries liftP_unif_eq_self
  liftVal_smQenc e2eSessionCodec_rdec_liftVal_smRenc liftCompCoins_size_le
  idKeyPairLitE eval_idKeyPairLitE cost_idKeyPairLitE size_idKeyPairLitE
  bits_succ_le session_cost_le_ratchetCostBudget
  dummyBoolSessionRed dummyBoolSessionRed_totalQueries dummyBoolSessionRed_totalCost_le
  dummyBoolSessionRed_size)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT kemTrackAtomicEnc
  initV1BraidStAtomicE initKemTrackAtomicE initKemTrackAtomicE_eval kemTrackEnc_initKemFailTrack)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInitCost (initKemTrackAtomicE_cost)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost (trE_cand
  stepKemFailSendAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (stepKemFailSendAtomicC_eval)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitness (KemTrackDeliverInv
  KemTrackDeliverInv.mono kemTrackDeliverInv_init kemTrackDeliverInv_step
  kemTrackDeliverInv_stepSend kemOnDeliverPostAtomicE_eval)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono size_le_budget_of_log_cost)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (transmitRTrackHalted
  challRTrackHalted deliverRTrackHalted oracleImplRTrackHalted runRTrackHalted)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (call1C call1C_eval
  findRevHonestWiresIdxE_eval preSendInTy preSendOutTy preSendE2EC preSendModel preSendE2EC_eval
  postSendInTy postSendE2EC postSendE2EC_eval smRATy smRWireAE sendReqATy
  sendOrChallTrackC dlArmTrackC liftGsArmTrackC
  epoch0OracleStepTrackC epoch0OracleStepTrackC_queries_zero
  epoch0OracleStepTrackC_cost epoch0OracleStepTrackC_size_le
  epoch0HaltedFinishE cost_epoch0HaltedFinishE_le size_epoch0HaltedFinishE_le
  eval_epoch0HaltedFinishE flatSt2 simulateQ_run_flatSt2)

export Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
  (kemSessionTrackT epoch0HaltedStTy kemSessionTrackEnc epoch0HaltedEnc)

/-! ## Shallow `KemFailSessionTrack` R-game oracles -/

section ShallowTrackHalted

/-- Per-session `O(1)` braid tracker paired with prepend-only honest `(wire, sender)` pairs. -/
abbrev KemFailSessionTrack (F : ShaCompress) (C : Type) : Type :=
  KemFailTrackState F × List (C × Party)

@[expose] def initKemFailSessionTrack (F : ShaCompress) (C : Type) (pqrKey : BitVec 256) :
    KemFailSessionTrack F C :=
  (initKemFailTrack F pqrKey, [])

abbrev libsignalSessionPqrOf (k : RootKey × BitVec 256 × BitVec 256 × BitVec 256) : BitVec 256 :=
  k.2.2.2

@[expose] def transmitRSessionTrackHalted {Key St Msg RCoins C : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Option (BitVec 512)) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) :=
  fun ⟨P, m, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      let (tr, hw) ← StateT.lift get
      let tr' := stepKemFailSend F K tr P coins
      if tr'.cand.isSome then
        StateT.lift (set ({ tr with cand := tr'.cand }, hw))
        return none
      else
        let out := sm.send (s₁.st P) m coins
        set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)
        StateT.lift (set (tr', (out.2, P) :: hw))
        return some out.2

@[expose] def challRSessionTrackHalted {Key St Msg RCoins C : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Msg × Option (BitVec 512)) →ₒ Option C)
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) :=
  fun ⟨P, m₀, m₁, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool)))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      if !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)) then return none
      let (tr, hw) ← StateT.lift get
      let tr' := stepKemFailSend F K tr P coins
      if tr'.cand.isSome then
        StateT.lift (set ({ tr with cand := tr'.cand }, hw))
        return none
      else
        let m := (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)
        let out := sm.send (s₁.st P) m coins
        set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true)
        StateT.lift (set (tr', (out.2, P) :: hw))
        return some out.2

@[expose] def deliverRSessionTrackHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) :=
  fun ⟨Q, w⟩ => do
    let (_, hw) ← StateT.lift get
    let j? := hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other)
    let res ← liftStateT (deliverR sm cfg (Q, w))
    match res, j? with
    | some (.accepted _ _ _), some j =>
      StateT.lift (modify fun (tr, hw') => (stepKemFailDeliver F K tr Q j, hw'))
    | _, _ => pure ()
    return res

/-- Full 5-oracle `KemFailSessionTrack`-halted R-game implementation. -/
@[expose] def oracleImplRSessionTrackHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl (spec St Msg (BitVec 512) C)
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) :=
  transmitRSessionTrackHalted F K sm Δ qep cfg +
    challRSessionTrackHalted F K sm Δ qep cfg +
    deliverRSessionTrackHalted F K sm cfg +
    ((fun q => liftStateT (injectR sm Δ qep cfg q)) :
      QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
        (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp))) +
    ((fun P => liftStateT (corrR cfg P)) :
      QueryImpl (Party →ₒ Option St)
        (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)))

@[expose] def runRSessionTrackHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (b : Bool) (A : Adversary St Msg (BitVec 512) C) :
    ProbComp ((Bool × GameState St Msg C) × KemFailSessionTrack F C) := do
  let k ← ($ᵗ Key : ProbComp Key)
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp)) +
    oracleImplRSessionTrackHalted F K sm Δ qep cfg
  ((simulateQ impl A).run (initState sm.sendPart k b)).run
    (initKemFailSessionTrack F C (pqrOf k))

/-- Online `KemFailSessionTrack`-halted `epoch0Distinguisher` on `(rk0, ck0)`. -/
@[expose] def epoch0DistinguisherTrackHalted
    (P : Params Bytes (BitVec 512)) (K : MlKem) (ℓ : ℕ) (onImage : Bytes → Bool) (qep : ℕ)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    PRGAdversary (RootKey × BitVec 256) := fun rc => do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ((_, s), _) ← runRSessionTrackHalted libsignalSessionPqrOf P.C.F K
    (libsignalSessionSchemeFromEpoch0Keys P ℓ rc.1 rc.2) 3 qep
    (configEpoch0Distinguisher onImage) b A
  return (decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))

end ShallowTrackHalted

/-! ## Combined DSL state and halted initializer -/

section InitHalted

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[expose] def initEpoch0GsWithPqrE2EC (idA idB : IdentityKey) :
    Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt))
      [.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256]
      (.prod (e2eGsTy ℓ) CryptoVerification.E2E.Costed.BV256) :=
  .bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) UniformSamplerTag.bool .unit)
    (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
      (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
        (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
          (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
            (.ret (.pair (initFixedSpkGsE (idKeyPairLitE idA idB)
                (.pair (.var (.succ (.succ .zero))) (.pair
                  (.pair (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
                    (.pair (.var (.succ .zero)) (.var .zero)))
                  (.var (.succ (.succ (.succ (.succ .zero))))))))
              (.var .zero)))))))

@[expose] def initEpoch0GsTrackC (idA idB : IdentityKey) :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod BV256 BV256] (.prod .unit (epoch0HaltedStTy ℓ Pt)) :=
  .bind (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) rfl
      (initEpoch0GsWithPqrE2EC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
        (decT := decT) (encT := encT) idA idB))
    (.ret (.pair .unit (.pair (.fst .v0) (.pair
      (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.snd .v0)) .nil))))

local notation "EBV" => CryptoVerification.E2E.Costed.BV256
local notation "cIface" => coinE2EIface (coinOnlyIface ℓ Pt)
local notation "initGsPqr" => initEpoch0GsWithPqrE2EC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT)
local notation "initGsTr" => initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "liftCoins" => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl

theorem initEpoch0GsTrackC_queries_zero (idA idB : IdentityKey) (w : Empty → ℕ) :
    (initGsTr idA idB).queries w (fun _ => 0) = 0 := by
  simp only [initEpoch0GsTrackC, Comp.queries, liftCompCoins_queries_zero, Nat.add_zero]

@[expose] def epoch0TrackInitImpl (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (ℓ : ℕ)
    (rc : RootKey × BitVec 256) :
    ProbComp (Unit × (GameState (GhostState Bytes) (Plain ℓ) Bytes ×
      KemFailSessionTrack C.F Bytes)) := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let k ← ($ᵗ (RootKey × BitVec 256 × BitVec 256 × BitVec 256) : ProbComp _)
  return ((), (initState
    (libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2).sendPart k b,
    initKemFailSessionTrack C.F Bytes k.2.2.2))

theorem initEpoch0GsTrackC_cost (idA idB : IdentityKey) :
    (initGsTr idA idB).cost ≤ 3020000 := by
  let B256 : Ty ESig := Ty.base E2EUnifBase.bv256.sort
  let Γ₀ : List (Ty ESig) := [B256, B256, B256, B256, .bool, .prod EBV EBV]
  have h1 := liftCompCoins_cost (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl (initGsPqr idA idB)
  have hids := cost_idKeyPairLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
    (Γ := Γ₀) idA idB
  have hgs := cost_initFixedSpkGsE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) (Γ := Γ₀) (idKeyPairLitE idA idB)
    (.pair (.var (.succ (.succ .zero))) (.pair (.pair (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
      (.pair (.var (.succ .zero)) (.var .zero))) (.var (.succ (.succ (.succ (.succ .zero)))))))
  have htr := initKemTrackAtomicE_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (Γ := [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) BV256, .prod BV256 BV256]) (.snd .v0)
  dsimp only [initEpoch0GsTrackC, initEpoch0GsWithPqrE2EC, Γ₀, B256] at hids hgs h1 ⊢
  simp only [Comp.cost, Expr.cost, Expr.v0, coinE2EIface, e2eSamplers,
    _root_.ReductionDsl.unifSamplers, E2EUnifBase.cost] at hgs h1 htr ⊢
  omega

theorem initEpoch0GsTrackC_size_le (idA idB : IdentityKey) :
    (initGsTr idA idB).size ≤ 5200 := by
  have := liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl (initGsPqr idA idB)
  have : (initGsPqr idA idB).size ≤ 550 := by
    simp only [initEpoch0GsWithPqrE2EC, initFixedSpkGsE, initFixedSpkAliceE, initFixedSpkBobE,
      size_idKeyPairLitE, eLet, eCaseOpt, v, size_e2ePureOp, size_e2eCryptoOp,
      E2EPureOp.opSize, Comp.size, Expr.size, show bits 0 = 1 from rfl]; omega
  have haP : ∀ o : _root_.ReductionDsl.AtomicPureOp,
      (AOps).opSize (.inl (.inl (.inl (.inl o)))) = o.opSize := fun _ => rfl
  have haS : ∀ o : _root_.ReductionDsl.AtomicSpqrKemOp, (AOps).opSize (.inr o) = 0 := fun _ => rfl
  have : (initKemTrackAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (Γ := [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) BV256, .prod BV256 BV256]) (.snd .v0)).size ≤ 130 := by
    simp only [initKemTrackAtomicE, initV1BraidStAtomicE, SimFig8State.eLet, sessPureOp, sessSpqrKemOp,
      Expr.size, haP, haS, _root_.ReductionDsl.AtomicPureOp.opSize, List.length_nil, Expr.v0,
      show bits 0 = 1 from rfl]; omega
  dsimp only [initEpoch0GsTrackC]; simp only [Comp.size, Expr.size, Expr.v0] at *; omega

theorem initEpoch0GsTrackC_eval (idA idB : IdentityKey) (rc : RootKey × BitVec 256) :
    (initGsTr idA idB).eval (.cons rc .nil) =
      Prod.map id (epoch0HaltedEnc (ℓ := ℓ) (Pt := Pt)) <$> epoch0TrackInitImpl C K idA idB ℓ rc := by
  dsimp only [initEpoch0GsTrackC]; rw [comp_eval_bind]
  have hev := liftCompCoins_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
    (initGsPqr idA idB) (.cons rc .nil)
  change (liftCoins (initGsPqr idA idB)).eval (.cons rc .nil) =
    liftVal (Pt := Pt) <$> (initGsPqr idA idB).eval (.cons rc .nil) at hev
  rw [hev]; unfold initEpoch0GsWithPqrE2EC epoch0TrackInitImpl
  simp only [Comp.eval, liftP_unif_eq_self cIface (fun _ => rfl), e2eSamplers,
    _root_.ReductionDsl.unifSamplers, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  rw [sample_prod_bindU]; refine bind_congr fun k0 => ?_
  rw [sample_prod_bindU]; refine bind_congr fun spk => ?_
  rw [sample_prod_bindU]; refine bind_congr fun ac => bind_congr fun pqr => ?_
  have hgs := eval_initFixedSpkGsE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) (idKeyPairLitE idA idB)
    (.pair (.var (.succ (.succ .zero))) (.pair (.pair (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
      (.pair (.var (.succ .zero)) (.var .zero))) (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.cons pqr (.cons ac (.cons spk (.cons k0 (.cons b (.cons rc .nil))))))
  rw [eval_idKeyPairLitE] at hgs
  exact congrArg pure (Prod.ext rfl (Prod.ext (congrArg (liftVal (Pt := Pt)) hgs) (Prod.ext
    ((initKemTrackAtomicE_eval (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.snd .v0) _).trans
      (congrArg kemTrackAtomicEnc (kemTrackEnc_initKemFailTrack C.F pqr).symm)) rfl)))

theorem epoch0TrackInitImpl_inv (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (ℓ : ℕ)
    (rc : RootKey × BitVec 256)
    {r : Unit × (GameState (GhostState Bytes) (Plain ℓ) Bytes × KemFailSessionTrack C.F Bytes)}
    (hr : r ∈ support (epoch0TrackInitImpl C K idA idB ℓ rc)) :
    SmReachBounded C K 0 r.2.1 ∧ KemTrackDeliverInv C.F K 0 (kemTrackEnc r.2.2.1) ∧
      r.2.2.2.length ≤ 0 := by
  unfold epoch0TrackInitImpl at hr
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨b, -, ⟨k0, ⟨spk, ac, pqr⟩⟩, -, rfl⟩ := hr
  exact ⟨smReachBounded_initState C K idA idB ℓ spk ((rc.1, rc.2), (ac, pqr)) b,
    kemTrackDeliverInv_init C.F K 0 pqr, Nat.le_refl 0⟩

end InitHalted

@[local simp] private theorem liftStateT_run_state {σ τ α : Type}
    (x : StateT σ ProbComp α) (s : σ) (t : τ) :
    ((liftStateT x : StateT σ (StateT τ ProbComp) α).run s).run t =
      (x.run s >>= fun a => pure (a, t)) := rfl

/-! ## Step evaluation and invariant theorems -/

section StepHalted

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "cIface" => coinE2EIface (coinOnlyIface ℓ Pt)
local notation "GS" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "TrS" => KemFailSessionTrack C.F Bytes
local notation "stH" => epoch0HaltedStTy ℓ Pt
local notation "encH" => epoch0HaltedEnc (ℓ := ℓ) (Pt := Pt)
local notation "lv" => liftVal (Pt := Pt)
local notation "smG" => smRT CryptoVerification.E2E.Costed.GhostStT
local notation "liftCoins" => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
local notation "cfgEp0" => configEpoch0Distinguisher (PQ := Bytes) (ℓ := ℓ) (ratchetKeyAdmissible protoSignalCodec decT encT)
local notation "smSpk" => fun idA idB spkCoins => sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins
local notation "hooksZ" => spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
local notation "coinsZ" => coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt)
local notation "sendChTr" => sendOrChallTrackC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "dlArmTr" => dlArmTrackC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "ep0StepTr" => epoch0OracleStepTrackC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private theorem epMgmt_preserve_fields {Δ qep : ℕ} {st s1 : GS} {party : Party} {bad : Bool}
    (hep : st.epMgmt Δ qep party bad = some s1) :
    s1.st = st.st ∧ s1.trans = st.trans ∧ s1.comp = st.comp := by
  unfold GameState.epMgmt at hep
  split_ifs at hep <;> simp only [Option.some.injEq] at hep <;> subst hep <;> exact ⟨rfl, rfl, rfl⟩

private theorem trE_cand_isSome (tr : KemFailTrackState C.F) :
    ((kemTrackAtomicEnc (ℓ := ℓ) (Pt := Pt) (kemTrackEnc tr)).2.2.2.2.2).isSome =
      tr.cand.isSome := by
  rcases h : tr.cand with _ | ⟨_, _⟩ <;> simp [kemTrackEnc, kemTrackAtomicEnc, h]

private theorem call1LiftCoins_eval {t₀ outT : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp EOps cIface [t₀] outT) (arg : Expr AOps Γ (liftTy (Pt := Pt) t₀))
    (ρ : Env Γ) (v : t₀.denote) (harg : arg.eval ρ = lv v) :
    (call1C (liftCoins c) arg).eval ρ = lv <$> c.eval (.cons v .nil) := by
  rw [call1C_eval, harg]
  exact liftCompCoins_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl c (.cons v .nil)

private theorem sendOrChallTrackC_eval (q Δ qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (stE : Expr AOps Γ stH) (reqE : Expr AOps Γ (sendReqATy ℓ Pt)) (ρ : Env Γ)
    (idA idB : IdentityKey) (spkCoins : BitVec 256) (st : GS) (ts : TrS)
    (party : Party) (m0 m1 : Plain ℓ) (optR : Option (BitVec 512)) (isChall : Bool)
    (hReach : SmReachBounded C K q st) (hTrInv : KemTrackDeliverInv C.F K q (kemTrackEnc ts.1))
    (hst : stE.eval ρ = encH (st, ts))
    (hreq : reqE.eval ρ = (partyEnc party, (m0, (m1, (optR, isChall))))) :
    (sendChTr q Δ qep stE reqE).eval ρ =
      (fun ⟨⟨w?, st'⟩, ts'⟩ => ((w?, (none, none)), encH (st', ts'))) <$>
        (if isChall then
          (((challRSessionTrackHalted C.F K (smSpk idA idB spkCoins) Δ qep cfgEp0
            (party, m0, m1, optR)).run st).run ts)
        else
          (((transmitRSessionTrackHalted C.F K (smSpk idA idB spkCoins) Δ qep cfgEp0
            (party, m0, optR)).run st).run ts)) := by
  let inPre := (e2eGsEnc st, (partyEnc party, (m0, (m1, (optR, isChall)))))
  unfold sendOrChallTrackC
  rw [comp_eval_bind_ret,
    show (Expr.pair stE reqE).eval ρ = (encH (st, ts), inPre.2) by
      simp only [inPre, Expr.eval, hst, hreq], comp_eval_bind]
  set ρ₁ : Env (.prod stH (sendReqATy ℓ Pt) :: Γ) := .cons (encH (st, ts), inPre.2) ρ
  rw [call1LiftCoins_eval (preSendE2EC coinsZ Δ qep .v0) _ ρ₁ inPre
      (by cases optR <;> simp [ρ₁, inPre, epoch0HaltedEnc, Expr.eval, Expr.v0, liftVal, liftBaseVal]),
    preSendE2EC_eval coinsZ Δ qep .v0 (.cons inPre .nil) st party m0 m1 optR isChall rfl,
    liftP_unif_eq_self cIface (fun _ => rfl)]
  simp only [preSendModel, transmitRSessionTrackHalted, challRSessionTrackHalted]
  by_cases hok : (cfgEp0).sendOK st party; swap
  · cases isChall <;> simp [hok, liftVal, Comp.eval, Expr.eval, Expr.v0, Expr.v1, smRWireAE, ρ₁]
  by_cases hwin : st.win
  · cases isChall <;> simp [hok, hwin, liftVal, Comp.eval, Expr.eval, Expr.v0, Expr.v1, smRWireAE, ρ₁]
  simp only [hok, hwin, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_monadLift, monadLift_self,
    map_bind, bind_assoc, pure_bind]
  rw [show ∀ {α β : Type} (p : Prop) [Decidable p] (m : ProbComp α) (f g : α → ProbComp β),
      (if p then m >>= f else m >>= g) = (m >>= fun a => if p then f a else g a) from
    fun _ _ _ _ _ => by split_ifs <;> rfl, map_bind]
  refine bind_congr fun ⟨rCoins, bad⟩ => ?_
  cases hep : st.epMgmt Δ qep party bad with
  | none =>
    cases isChall <;> simp [liftVal, smRWireAE, Comp.eval, Expr.eval, Expr.v0, Expr.v1, ρ₁]
  | some s1 =>
    obtain ⟨hst1, htr1, hcp1⟩ := epMgmt_preserve_fields hep
    have hAllowed : (cfgEp0).base.challAllowedIn (s1.epoch party) = true := rfl
    have hChallMsg : (cfgEp0).base.challMsg (s1.epoch party) = none := rfl
    by_cases hChRef : isChall && !(s1.safeCh Δ party)
    · have hisCh : isChall = true := by cases isChall <;> simp_all
      have hsafeF : s1.safeCh Δ party = false := by cases h : s1.safeCh Δ party <;> simp_all
      subst hisCh
      simp [hsafeF, hAllowed, liftVal, smRWireAE, Comp.eval, Expr.eval, Expr.v0, Expr.v1, ρ₁]
    · set mEff : Plain ℓ := if isChall then (if st.b then m1 else m0) else m0
      simp only [hChRef, Bool.false_eq_true, ↓reduceIte, Option.map_some, map_pure, pure_bind]
      rw [show liftVal (Pt := Pt) (t := preSendOutTy ℓ) (some (e2eGsEnc s1, (mEff, rCoins))) =
          some (lv (e2eGsEnc s1), (mEff, rCoins)) from rfl, comp_eval_caseOpt]
      simp only [Expr.eval, Expr.v0, Env.get]
      set ρ₂ : Env (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512) :: _) :=
        .cons (lv (e2eGsEnc s1), (mEff, rCoins))
        (.cons (t := liftTy (Pt := Pt) (preSendOutTy ℓ))
          (some (lv (e2eGsEnc s1), (mEff, rCoins))) ρ₁)
      rw [comp_eval_bind]
      have hStepTr : (stepKemFailSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) q
          (.fst (.snd (.fst .v2))) (.fst (.snd .v2)) (.snd (.snd (.var .zero)))).eval ρ₂ = _ :=
        stepKemFailSendAtomicC_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) q
          (.fst (.snd (.fst .v2))) (.fst (.snd .v2)) (.snd (.snd .v0)) ρ₂ ts.1 party rCoins rfl
          (by simp [ρ₂, ρ₁, inPre, Expr.eval, Expr.v2]) rfl
          (by simpa [kemTrackEnc] using hTrInv.bOk party)
          (by simpa [kemTrackEnc] using hTrInv.sentB_len)
      rw [hStepTr, pure_bind, comp_eval_ite]
      set tr' := stepKemFailSend C.F K ts.1 party rCoins
      set ρ₃ : Env (.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt) :: _) :=
        .cons (kemTrackAtomicEnc (kemTrackEnc tr'),
          kemTrackAtomicEnc (kemTrackEnc { ts.1 with cand := tr'.cand })) ρ₂
      rw [show (isSomeE (trE_cand (.fst (Expr.var (O := AOps) .zero)))).eval ρ₃ = tr'.cand.isSome by
        rw [isSomeE_eval]; exact trE_cand_isSome tr']
      by_cases hcand : tr'.cand.isSome
      · cases isChall <;> [skip; have hsafeT : s1.safeCh Δ party = true := by
            cases h : s1.safeCh Δ party <;> simp_all] <;>
          simp [tr', smRWireAE, epoch0HaltedEnc, kemSessionTrackEnc, ρ₃, ρ₂, ρ₁,
            Comp.eval, Expr.eval, Expr.v3, StateT.run_bind, StateT.run_lift, StateT.run_get,
            StateT.run_set, *]
      · simp only [hcand, Bool.false_eq_true, ↓reduceIte, comp_eval_bind]
        let inPost := (e2eGsEnc s1, (partyEnc party, (mEff, (rCoins, isChall))))
        rw [call1LiftCoins_eval (postSendE2EC hooksZ cIface q Δ (Γ := [postSendInTy ℓ]) (.var .zero))
            (.pair (.fst .v1) (.pair (.fst (.snd .v3)) (.pair (.fst (.snd .v1))
              (.pair (.snd (.snd .v1)) (.snd (.snd (.snd (.snd (.snd .v3))))))))) ρ₃ inPost
            (by simp [ρ₃, ρ₂, ρ₁, inPost, inPre, epoch0HaltedEnc, Expr.eval, Expr.v1, Expr.v3,
              liftVal, liftBaseVal]),
          postSendE2EC_eval hooksZ cIface q Δ (Γ := [postSendInTy ℓ]) (.var .zero) (.cons inPost .nil)
            idA idB spkCoins s1 party mEff rCoins isChall
            (hst1 ▸ hReach.reach.party party) (htr1 ▸ hReach.lists.trans_le)
            (hcp1 ▸ hReach.lists.dedupComp_le) rfl]
        simp only [map_pure, pure_bind]
        cases isChall <;> [skip; have hsafeT : s1.safeCh Δ party = true := by
            cases h : s1.safeCh Δ party <;> simp_all] <;>
          simp [tr', mEff, inPre, smRWireAE, epoch0HaltedEnc, kemSessionTrackEnc, liftVal,
            liftBaseVal, ρ₃, ρ₂, ρ₁, Comp.eval, Expr.eval, Expr.v1, Expr.v4, StateT.run_bind,
            StateT.run_lift, StateT.run_get, StateT.run_set, *]

private theorem liftVal_smRRecv (rr? : Option (RecvResult (Plain ℓ))) :
    (liftVal (Pt := Pt) (t := smG) (none, (rr?.map recvResultEnc, none))).2.1 =
      rr?.map _root_.ReductionDsl.recvResultEnc := by
  rcases rr? with _ | (_ | ⟨_, _, _ | _⟩) <;> rfl

private theorem dlArmTrackC_eval (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (stE : Expr AOps Γ stH) (dlArg : Expr AOps Γ (.prod .bool (B 32)))
    (ρ : Env Γ) (idA idB : IdentityKey) (spkCoins : BitVec 256) (st : GS) (ts : TrS)
    (party : Party) (w : Bytes)
    (hReach : SmReachBounded C K q st) (hTrInv : KemTrackDeliverInv C.F K q (kemTrackEnc ts.1))
    (hHw : ts.2.length ≤ q) (hst : stE.eval ρ = encH (st, ts))
    (harg : dlArg.eval ρ = (partyEnc party, w)) :
    (dlArmTr q stE dlArg).eval ρ =
      (fun ⟨⟨rr?, st'⟩, ts'⟩ =>
        (liftVal (Pt := Pt) (t := smG) (none, (rr?.map recvResultEnc, none)), encH (st', ts'))) <$>
        (((deliverRSessionTrackHalted C.F K (smSpk idA idB spkCoins) cfgEp0
          (party, w)).run st).run ts) := by
  unfold dlArmTrackC deliverRSessionTrackHalted
  rw [comp_eval_bind_ret,
    show (Expr.pair stE dlArg).eval ρ = (encH (st, ts), (partyEnc party, w)) by
      simp only [Expr.eval, hst, harg], comp_eval_bind_ret]
  set ρ₁ : Env (.prod stH (.prod .bool (B 32)) :: Γ) := .cons (encH (st, ts), (partyEnc party, w)) ρ
  rw [findRevHonestWiresIdxE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q _ _ _ ρ₁ ts.2 party w hHw rfl rfl rfl, comp_eval_bind]
  set j? := ts.2.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == party.other)
  set ρ₂ : Env (.opt .nat :: _) := .cons j? ρ₁
  rw [call1LiftCoins_eval (drDlArmC hooksZ coinsZ q (.fst .v0) (.snd .v0)) _ ρ₂
      (e2eGsEnc st, (partyEnc party, w))
      (by simp [ρ₂, ρ₁, epoch0HaltedEnc, Expr.eval, Expr.v1, liftVal, liftBaseVal]),
    drDlArmC_eval hooksZ coinsZ q (.fst .v0) (.snd .v0) _ idA idB spkCoins st party w hReach rfl rfl,
    liftP_unif_eq_self cIface (fun _ => rfl)]
  dsimp only
  rw [show deliverR (smSpk idA idB spkCoins) cfgEp0 (party, w) =
      deliverR (smSpk idA idB spkCoins) (configRefuseEarlyBobCorr decT encT) (party, w) from rfl]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, liftStateT_run_state,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr fun ⟨rr?, st'⟩ => ?_
  set ansA := liftVal (Pt := Pt) (t := smG) (none, (rr?.map recvResultEnc, none))
  set ρ₃ : Env (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ)) :: _) :=
    .cons (ansA, lv (e2eGsEnc st')) ρ₂
  have hPost := kemOnDeliverPostAtomicE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) q
    (.fst (.snd .v2)) .v1 (.fst (.snd (.fst .v0))) (.fst (.snd (.fst .v2))) ρ₃ party j? rr? ts.1
    (by simp [ρ₃, ρ₂, ρ₁, Expr.eval, Expr.v2]) rfl
    (by simpa [ρ₃, ansA, Expr.eval, Expr.v0, Env.get] using liftVal_smRRecv (Pt := Pt) rr?) rfl hTrInv
  rw [comp_eval_ret, show ts.2.reverse.findIdx?
      (fun wp => @BEq.beq Bytes (@instBEqOfDecidableEq Bytes inferInstance) wp.1 w && wp.2 == party.other) =
      j? by congr 1; funext ⟨_, _⟩; simp [Bool.beq_eq_decide_eq]]
  change pure ((Expr.pair (.fst .v0) (.pair (.snd .v0) (.pair _ (.snd (.snd (.fst .v2)))))).eval ρ₃) = _
  dsimp only [Expr.eval]; rw [hPost]
  simp only [ansA, epoch0HaltedEnc, kemSessionTrackEnc, ρ₃, ρ₂, ρ₁, Expr.eval, Expr.v0, Expr.v2]
  rcases rr? with _ | (_ | ⟨_, _, _⟩) <;> rcases j? with _ | j <;> (simp [StateT.run_modify, StateT.run_pure]; rfl)

private theorem liftGsArmTrackC_eval {argT : Ty (e2eSig ℓ)}
    (cArmE : Comp EOps cIface [.prod (e2eGsTy ℓ) argT] (.prod smG (e2eGsTy ℓ)))
    {Γ : List (Ty (atomicSig ℓ Pt))} (stE : Expr AOps Γ stH)
    (argE : Expr AOps Γ (liftTy (Pt := Pt) argT)) (ρ : Env Γ)
    {Ans : Type} (encAns : Ans → (smG).denote) (m : StateT GS ProbComp Ans) (st : GS) (ts : TrS)
    (argV : argT.denote) (hst : stE.eval ρ = encH (st, ts)) (harg : argE.eval ρ = lv argV)
    (hcArm : cArmE.eval (.cons (e2eGsEnc st, argV) .nil) =
      Prod.map encAns e2eGsEnc <$> (cIface).liftP (m.run st)) :
    (liftGsArmTrackC (liftCoins cArmE) stE argE).eval ρ =
      (fun ⟨⟨ans, st'⟩, ts'⟩ => (liftVal (Pt := Pt) (t := smG) (encAns ans), encH (st', ts'))) <$>
        (((liftStateT m : StateT _ (StateT TrS ProbComp) Ans).run st).run ts) := by
  unfold liftGsArmTrackC
  rw [comp_eval_bind_ret,
    show (Expr.pair stE argE).eval ρ = (encH (st, ts), lv argV) by simp only [Expr.eval, hst, harg],
    comp_eval_bind, call1LiftCoins_eval cArmE _ _ (e2eGsEnc st, argV) rfl, hcArm,
    liftP_unif_eq_self cIface (fun _ => rfl)]
  simp only [liftStateT_run_state, map_eq_bind_pure_comp, Function.comp_def, bind_assoc,
    pure_bind, comp_eval_ret]
  exact bind_congr fun ⟨_, _⟩ => rfl

private theorem epoch0OracleStepTrackC_eval (q Δ qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (stE : Expr AOps Γ stH) (qryE : Expr AOps Γ (liftTy (Pt := Pt) smQT))
    (ρ : Env Γ) (idA idB : IdentityKey) (spkCoins : BitVec 256) (st : GS) (ts : TrS)
    (sq : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (hReach : SmReachBounded C K q st) (hTrInv : KemTrackDeliverInv C.F K q (kemTrackEnc ts.1))
    (hHw : ts.2.length ≤ q) (hst : stE.eval ρ = encH (st, ts))
    (hqry : qryE.eval ρ = lv (smQenc (St := GhostState Bytes) sq)) :
    (ep0StepTr q Δ qep stE qryE).eval ρ =
      (fun ⟨⟨ans, st'⟩, ts'⟩ => (liftVal (Pt := Pt) (t := smG) (smRenc id sq ans), encH (st', ts'))) <$>
        (((oracleImplRSessionTrackHalted C.F K (smSpk idA idB spkCoins) Δ qep cfgEp0
          sq).run st).run ts) := by
  unfold epoch0OracleStepTrackC
  rw [comp_eval_bind_ret, show (Expr.pair stE qryE).eval ρ =
      (encH (st, ts), lv (smQenc (St := GhostState Bytes) sq)) by simp only [Expr.eval, hst, hqry]]
  rcases sq with (((⟨party, m, optR⟩ | ⟨party, m0, m1, optR⟩) | ⟨party, w⟩) | ⟨party, w⟩) | party <;>
    simp only [comp_eval_caseSum, smQenc, liftVal, liftBaseVal, partyToBool_eq_partyEnc,
      Expr.eval, Expr.v0, Env.get]
  · rw [sendOrChallTrackC_eval q Δ qep _ _ _ idA idB spkCoins st ts party m m optR false
      hReach hTrInv rfl (by cases optR <;> rfl)]
    change _ = _ <$> (((transmitRSessionTrackHalted C.F K _ Δ qep _ (party, m, optR)).run st).run ts)
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    congr 1; funext ⟨⟨w?, _⟩, _⟩; cases w? <;> rfl
  · rw [sendOrChallTrackC_eval q Δ qep _ _ _ idA idB spkCoins st ts party m0 m1 optR true
      hReach hTrInv rfl (by cases optR <;> rfl)]
    change _ = _ <$> (((challRSessionTrackHalted C.F K _ Δ qep _ (party, m0, m1, optR)).run st).run ts)
    dsimp only [↓reduceIte]
    congr 1; funext ⟨⟨w?, _⟩, _⟩; cases w? <;> rfl
  · exact dlArmTrackC_eval q _ _ _ idA idB spkCoins st ts party w hReach hTrInv hHw rfl rfl
  · exact liftGsArmTrackC_eval (epoch0IjArmC hooksZ coinsZ q Δ qep (.fst .v0) (.snd .v0))
      _ _ _ (smRenc id (.inl (.inr (party, w)))) (injectR _ Δ qep _ (party, w)) st ts (partyEnc party, w)
      rfl rfl (epoch0IjArmC_eval hooksZ coinsZ q Δ qep _ _ _ idA idB spkCoins st party w hReach rfl rfl)
  · refine (liftGsArmTrackC_eval (epoch0CrArmC (C := C) (K := K) (decT := decT) (encT := encT)
        (I := cIface) q (.fst .v0) (.snd .v0))
      _ _ _ (fun st? => (none, (none, st?))) (corrR _ party) st ts (partyEnc party) rfl rfl
      (epoch0CrArmC_eval (C := C) (K := K) (decT := decT) (encT := encT)
        (I := cIface) q _ _ _ st party hReach rfl rfl)).trans ?_
    dsimp only [oracleImplRSessionTrackHalted, Sum.elim_inr]
    congr 1; funext ⟨⟨st?, _⟩, _⟩; cases st? <;> rfl

private def sendTrackBody {Key St Msg RCoins C0 : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C0)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C0) (P : Party) (optR : Option (BitVec 512))
    (guard? : Option (GameState St Msg C0 → Bool)) (msgOf : GameState St Msg C0 → Msg) (isCh : Bool) :
    StateT (GameState St Msg C0) (StateT (KemFailSessionTrack F C0) ProbComp) (Option C0) := do
  let s ← get
  if !(cfg.sendOK s P) then return none
  if s.win then return none
  let (coins, bad) ← StateT.lift (liftM (samIfNec optR : ProbComp (BitVec 512 × Bool)))
  match s.epMgmt Δ qep P bad with
  | none => return none
  | some s₁ =>
    let rest : StateT (GameState St Msg C0) (StateT (KemFailSessionTrack F C0) ProbComp) (Option C0) := do
      let (tr, hw) ← StateT.lift get
      let tr₁ := stepKemFailSend F K tr P coins
      if tr₁.cand.isSome then
        StateT.lift (set ({ tr with cand := tr₁.cand }, hw))
        return none
      else
        let m := msgOf s₁
        let out := sm.send (s₁.st P) m coins
        set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isCh)
        StateT.lift (set (tr₁, (out.2, P) :: hw))
        return some out.2
    match guard? with
    | none => rest
    | some g => if g s₁ then return none else rest

private theorem sendOrChall_step_mem {Key St Msg RCoins C0 : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C0)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C0) (P : Party) (optR : Option (BitVec 512))
    (guard? : Option (GameState St Msg C0 → Bool)) (msgOf : GameState St Msg C0 → Msg) (isCh : Bool)
    (st : GameState St Msg C0) (tr tr' : KemFailTrackState F) (hw hw' : List (C0 × Party))
    (ans : Option C0) (st' : GameState St Msg C0)
    (hout : ((ans, st'), (tr', hw')) ∈ support
      (((sendTrackBody F K sm Δ qep cfg P optR guard? msgOf isCh).run st).run (tr, hw))) :
    (st' = st ∧ (tr' = tr ∨ ∃ c, tr' = { tr with cand := c }) ∧ hw' = hw) ∨
      (cfg.sendOK st P = true ∧ st.win = false ∧
        ∃ coins bad s₁, (coins, bad) ∈ support (samIfNec optR) ∧ st.epMgmt Δ qep P bad = some s₁ ∧
          (∀ g, guard? = some g → g s₁ = false) ∧
          (let m := msgOf s₁; let out := sm.send (s₁.st P) m coins
           ans = some out.2 ∧ st' = s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isCh) ∧
          tr' = stepKemFailSend F K tr P coins ∧ hw'.length = hw.length + 1) := by
  unfold sendTrackBody at hout
  by_cases hok : cfg.sendOK st P; swap
  · simp [hok] at hout; rcases hout with ⟨⟨_, rfl⟩, rfl, rfl⟩; exact Or.inl ⟨rfl, Or.inl rfl, rfl⟩
  by_cases hwin : st.win
  · simp [hok, hwin] at hout; rcases hout with ⟨⟨_, rfl⟩, rfl, rfl⟩; exact Or.inl ⟨rfl, Or.inl rfl, rfl⟩
  simp only [hok, hwin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
    StateT.run_lift, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc, mem_support_bind_iff] at hout
  obtain ⟨⟨coins, bad⟩, hsam, hout⟩ := hout
  cases hep : st.epMgmt Δ qep P bad with
  | none => simp [hep] at hout; rcases hout with ⟨⟨_, rfl⟩, rfl, rfl⟩; exact Or.inl ⟨rfl, Or.inl rfl, rfl⟩
  | some s1 =>
    simp only [hep] at hout
    have hcase : (st' = st ∧ (tr' = tr ∨ ∃ c, tr' = { tr with cand := c }) ∧ hw' = hw) ∨
        ((∀ g, guard? = some g → g s1 = false) ∧
          ((ans, st'), (tr', hw')) ∈ support (((do
            let (tr₀, hw₀) ← StateT.lift get
            let tr₁ := stepKemFailSend F K tr₀ P coins
            if tr₁.cand.isSome then
              StateT.lift (set ({ tr₀ with cand := tr₁.cand }, hw₀)); return none
            else
              let m := msgOf s1
              let out := sm.send (s1.st P) m coins
              set (s1.record Δ P out.1 ⟨⟨P, s1.epoch P, s1.idx P + 1⟩, m, out.2⟩ isCh)
              StateT.lift (set (tr₁, (out.2, P) :: hw₀)); return some out.2 :
            StateT (GameState St Msg C0) (StateT (KemFailSessionTrack F C0) ProbComp) (Option C0)).run st).run (tr, hw))) := by
      cases guard? with
      | none => exact Or.inr ⟨(fun _ h => by cases h), hout⟩
      | some g =>
        by_cases hg : g s1
        · simp [hg] at hout; rcases hout with ⟨⟨_, rfl⟩, rfl, rfl⟩; exact Or.inl ⟨rfl, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨fun _ h => Option.some.inj h ▸ Bool.eq_false_iff.mpr hg, by simpa [hg] using hout⟩
    rcases hcase with h | ⟨hg, h⟩
    · exact Or.inl h
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, pure_bind, bind_assoc] at h
      by_cases hc : (stepKemFailSend F K tr P coins).cand.isSome <;>
        simp [hc, StateT.run_set, -bind_pure_comp] at h
      · rcases h with ⟨⟨_, rfl⟩, rfl, rfl⟩; exact Or.inl ⟨rfl, Or.inr ⟨_, rfl⟩, rfl⟩
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        exact Or.inr ⟨hok, Bool.eq_false_iff.mpr hwin, coins, bad, s1, hsam, hep, hg, ⟨rfl, rfl⟩, rfl, rfl⟩

private theorem transmitRSessionTrackHalted_run_eq_sendTrackBody
    {Key St Msg RCoins C0 : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C0)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C0) (P : Party) (m : Msg) (optR : Option (BitVec 512))
    (st : GameState St Msg C0) (tr : KemFailTrackState F) (hw : List (C0 × Party)) :
    ((transmitRSessionTrackHalted F K sm Δ qep cfg (P, m, optR)).run st).run (tr, hw) =
      ((sendTrackBody F K sm Δ qep cfg P optR none (fun _ => m) false).run st).run (tr, hw) := by
  simp only [transmitRSessionTrackHalted, sendTrackBody, StateT.run_bind, StateT.run_get, pure_bind]

private theorem challRSessionTrackHalted_run_eq_sendTrackBody
    {Key St Msg RCoins C0 : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C0)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C0) (P : Party) (m0 m1 : Msg) (optR : Option (BitVec 512))
    (st : GameState St Msg C0) (tr : KemFailTrackState F) (hw : List (C0 × Party)) :
    ((challRSessionTrackHalted F K sm Δ qep cfg (P, m0, m1, optR)).run st).run (tr, hw) =
      ((sendTrackBody F K sm Δ qep cfg P optR
        (some fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
        (fun s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if st.b then m1 else m0)) true).run st).run (tr, hw) := by
  simp only [challRSessionTrackHalted, sendTrackBody, StateT.run_bind, StateT.run_get, pure_bind]

theorem oracleImplRSessionTrackHalted_step_mem
    {Key St Msg RCoins C0 : Type} [DecidableEq Msg] [DecidableEq C0] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C0)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C0)
    (sq : (spec St Msg (BitVec 512) C0).Domain)
    (st : GameState St Msg C0) (tr : KemFailTrackState F) (hw : List (C0 × Party))
    {out : ((spec St Msg (BitVec 512) C0).Range sq × GameState St Msg C0) ×
      KemFailSessionTrack F C0}
    (hout : out ∈ support (((oracleImplRSessionTrackHalted F K sm Δ qep cfg sq).run st).run (tr, hw))) :
    (out.1.2 = st ∧ (out.2.1 = tr ∨ ∃ c, out.2.1 = { tr with cand := c }) ∧ out.2.2 = hw) ∨
      (out.1 ∈ support ((oracleImplR sm Δ qep cfg sq).run st) ∧
        ((out.2.1 = tr ∧ out.2.2 = hw) ∨
         (∃ P coins, out.2.1 = stepKemFailSend F K tr P coins ∧ out.2.2.length = hw.length + 1) ∨
         (∃ Q j, out.2.1 = stepKemFailDeliver F K tr Q j ∧ out.2.2 = hw))) := by
  rcases out with ⟨⟨ans, st'⟩, ⟨tr', hw'⟩⟩
  rcases sq with (((⟨P, m, optR⟩ | ⟨P, m0, m1, optR⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · dsimp only [oracleImplRSessionTrackHalted, HAdd.hAdd, QueryImpl.add, Sum.elim] at hout
    rw [transmitRSessionTrackHalted_run_eq_sendTrackBody] at hout
    rcases sendOrChall_step_mem F K sm Δ qep cfg P optR none (fun _ => m) false
        st tr tr' hw hw' ans st' hout with
        h | ⟨hok, hwin, coins, bad, s1, hsam, hep, -, ⟨rfl, rfl⟩, htr, hhw⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, Or.inr (Or.inl ⟨P, coins, htr, hhw⟩)⟩
      dsimp only [oracleImplR, HAdd.hAdd, QueryImpl.add, Sum.elim]
      simp only [transmitR, transmitImpl, StateT.run_bind, StateT.run_get, hok, hwin, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc,
        mem_support_bind_iff]
      exact ⟨(coins, bad), hsam, by simp [hep, StateT.run_set, SMSchemeR.sendPart]⟩
  · dsimp only [oracleImplRSessionTrackHalted, HAdd.hAdd, QueryImpl.add, Sum.elim] at hout
    rw [challRSessionTrackHalted_run_eq_sendTrackBody] at hout
    rcases sendOrChall_step_mem F K sm Δ qep cfg P optR
        (some fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
        (fun s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if st.b then m1 else m0)) true
        st tr tr' hw hw' ans st' hout with
        h | ⟨hok, hwin, coins, bad, s1, hsam, hep, hsc, ⟨rfl, rfl⟩, htr, hhw⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, Or.inr (Or.inl ⟨P, coins, htr, hhw⟩)⟩
      dsimp only [oracleImplR, HAdd.hAdd, QueryImpl.add, Sum.elim]
      simp only [challR, challImpl, StateT.run_bind, StateT.run_get, hok, hwin, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc,
        mem_support_bind_iff]
      exact ⟨(coins, bad), hsam, by simp [hep, hsc _ rfl, StateT.run_set, SMSchemeR.sendPart]⟩
  · dsimp only [oracleImplRSessionTrackHalted, HAdd.hAdd, QueryImpl.add, Sum.elim] at hout
    simp only [deliverRSessionTrackHalted, StateT.run_bind, StateT.run_lift, StateT.run_get,
      liftStateT_run_state, pure_bind, bind_assoc, mem_support_bind_iff] at hout
    obtain ⟨⟨res, s1⟩, hdl, hout⟩ := hout
    generalize hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) = j? at hout
    rcases res with _ | (_ | ⟨_, _, _⟩)
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact Or.inr ⟨hdl, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      rcases hout with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact Or.inr ⟨hdl, Or.inl ⟨rfl, rfl⟩⟩
    · rcases j? with _ | j
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
        rcases hout with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact Or.inr ⟨hdl, Or.inl ⟨rfl, rfl⟩⟩
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
          pure_bind, bind_assoc, support_pure, Set.mem_singleton_iff] at hout
        rcases hout with ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact Or.inr ⟨hdl, Or.inr (Or.inr ⟨Q, j, rfl, rfl⟩)⟩
  · simp only [oracleImplRSessionTrackHalted, HAdd.hAdd, QueryImpl.add, liftStateT_run_state,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨_, hij, h0⟩ := hout; cases h0; exact Or.inr ⟨hij, Or.inl ⟨rfl, rfl⟩⟩
  · simp only [oracleImplRSessionTrackHalted, HAdd.hAdd, QueryImpl.add, liftStateT_run_state,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨_, hcr, h0⟩ := hout; cases h0; exact Or.inr ⟨hcr, Or.inl ⟨rfl, rfl⟩⟩

theorem oracleImplRSessionTrackHalted_inv_gen
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (ℓ Δ qep n : ℕ) (spkCoins : BitVec 256)
    (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes)
    (sq : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes) (ts : KemFailSessionTrack C.F Bytes)
    (hReach : SmReachBounded C K n st)
    (hTrInv : KemTrackDeliverInv C.F K n (kemTrackEnc ts.1)) (hHw : ts.2.length ≤ n)
    {out : ((spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq ×
        GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack C.F Bytes}
    (hout : out ∈ support (((oracleImplRSessionTrackHalted C.F K
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spkCoins)
      Δ qep cfg sq).run st).run ts)) :
    SmReachBounded C K (n + 1) out.1.2 ∧
      KemTrackDeliverInv C.F K (n + 1) (kemTrackEnc out.2.1) ∧ out.2.2.length ≤ n + 1 := by
  rcases ts with ⟨tr, hw⟩
  rcases oracleImplRSessionTrackHalted_step_mem C.F K _ Δ qep cfg sq st tr hw hout with
    ⟨hst, htr, hhw⟩ | ⟨hmem, hst⟩
  · refine ⟨hst ▸ hReach.mono (Nat.le_succ n), ?_, hhw ▸ Nat.le_trans hHw (Nat.le_succ n)⟩
    rcases htr with htr | ⟨c, htr⟩
    · exact htr ▸ hTrInv.mono (Nat.le_succ n)
    · exact htr ▸ KemTrackDeliverInv.mono ⟨hTrInv.sentB_len, hTrInv.bOk, hTrInv.sentB_deser⟩ (Nat.le_succ n)
  · refine ⟨smReachBounded_oracleImplR C K idA idB ℓ Δ qep n spkCoins cfg sq hReach hmem, ?_⟩
    rcases hst with ⟨htr, hhw⟩ | ⟨P, coins, htr, hhw⟩ | ⟨Q, j, htr, hhw⟩
    · exact ⟨htr ▸ hTrInv.mono (Nat.le_succ n), hhw ▸ Nat.le_trans hHw (Nat.le_succ n)⟩
    · exact ⟨htr ▸ kemTrackDeliverInv_stepSend C.F K n tr P coins hTrInv, by dsimp only at hHw; omega⟩
    · exact ⟨htr ▸ (kemTrackDeliverInv_step C.F K n tr Q j hTrInv).mono (Nat.le_succ n),
        hhw ▸ Nat.le_trans hHw (Nat.le_succ n)⟩

theorem oracleImplRSessionTrackHalted_inv (idA idB : IdentityKey) (spkCoins : BitVec 256)
    (qep n : ℕ) (st : GS) (ts : TrS)
    (sq : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (hReach : SmReachBounded C K n st)
    (hTrInv : KemTrackDeliverInv C.F K n (kemTrackEnc ts.1)) (hHw : ts.2.length ≤ n) :
    ∀ w ∈ support (((oracleImplRSessionTrackHalted C.F K
      (smSpk idA idB spkCoins) 3 qep cfgEp0 sq).run st).run ts),
      SmReachBounded C K (n + 1) w.1.2 ∧
        KemTrackDeliverInv C.F K (n + 1) (kemTrackEnc w.2.1) ∧ w.2.2.length ≤ n + 1 :=
  fun _ hw => oracleImplRSessionTrackHalted_inv_gen C K idA idB ℓ 3 qep n spkCoins _ sq st ts
    hReach hTrInv hHw hw

end StepHalted

/-! ## Promoted tracker-halted `CostedReduction` and `GRedBounded` -/

section Reduction

variable (C : Crypto) (K : MlKem) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (decT : PublicKey → Option Pt) (idA idB : IdentityKey) (lam : Pt) (ℓ q qep : ℕ)

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SmSpec" => spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
local notation "GS" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "TrS" => KemFailSessionTrack C.F Bytes
local notation "stH" => epoch0HaltedStTy ℓ Pt
local notation "encH" => epoch0HaltedEnc (ℓ := ℓ) (Pt := Pt)
local notation "CRed" => CostedReduction AOps (coinOnlyIface ℓ Pt) SmSpec (e2eSessionCodec ℓ Pt) (Ty.prod BV256 BV256) Ty.unit Ty.bool Ty.bool
local notation "initTr" => initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "stepTr" => epoch0OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "finTr" => epoch0HaltedFinishE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "dummyR" => dummyBoolSessionRed (coinOnlyIface ℓ Pt) (Ty.prod BV256 BV256)
local notation "smR" => libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ
local notation "smFx0" => sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ 0
local notation "cfgEp0" => configEpoch0Distinguisher (ratchetKeyAdmissible protoSignalCodec decT encT)

@[expose] def epoch0DistinguisherProgHaltedReal : CRed where
  σ := stH
  init := initTr idA idB
  handle := stepTr q (2 + 1) qep (Γ := [stH, liftTy (Pt := Pt) smQT]) .v0 .v1
  finish := .ret (finTr q)

/-- Tracker-halted promoted `CostedReduction` witness for `epoch0DistinguisherTrackHalted`. -/
@[expose] def epoch0DistinguisherProgHalted : CRed :=
  if ℓ < 10 ^ 6 then epoch0DistinguisherProgHaltedReal C K Dh encPt encT decT idA idB lam ℓ q qep
  else dummyR

theorem epoch0DistinguisherProgHalted_size_raw_le :
    (epoch0DistinguisherProgHalted C K Dh encPt encT decT idA idB lam ℓ q qep).size ≤
      1840000 + 171 * bits q + 2 * bits (q + 1) + 36 * bits qep + 9 * bits (qep + 1) := by
  unfold epoch0DistinguisherProgHalted; split_ifs with hℓ
  · have := initEpoch0GsTrackC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB
    have hstep := epoch0OracleStepTrackC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) qep
      (Γ := [stH, liftTy (Pt := Pt) smQT]) .v0 .v1
    have := size_epoch0HaltedFinishE_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q
    have hb3 : bits (2 + 1) = 2 := by decide
    conv at hstep => rhs; simp only [Expr.v0, Expr.v1, Expr.size]
    dsimp only [epoch0DistinguisherProgHaltedReal, CostedReduction.size, Comp.size]; omega
  · rw [dummyBoolSessionRed_size]; omega

theorem haltedSessionRed_gRedBounded_succ_core
    (Rreal : CRed) (hqep : qep ≤ q + 10) (hq0 : Rreal.totalQueries Empty.elim (fun _ => 0) q = 0)
    (hcostR : ℓ < 10 ^ 6 → Rreal.totalCost q ≤ ratchetCostBudget q (qep + 1))
    (hsizeR : (if ℓ < 10 ^ 6 then Rreal else dummyR).size ≤
      1840000 + 171 * bits q + 2 * bits (q + 1) + 36 * bits qep + 9 * bits (qep + 1)) :
    GRedBounded (if ℓ < 10 ^ 6 then Rreal else dummyR)
      Empty.elim (fun _ => 0) q 0 (ratchetCostBudget q (qep + 1)) := by
  refine gRedBounded_of_bounds (if ℓ < 10 ^ 6 then Rreal else dummyR)
    Empty.elim (fun _ => 0) q 0 (ratchetCostBudget q (qep + 1))
    (by split_ifs with hℓ; exact hcostR hℓ; exact dummyBoolSessionRed_totalCost_le _ rfl _ q (qep + 1))
    (by
      have hqB : q + 11 ≤ ratchetCostBudget q (qep + 1) := by
        have := session_cost_le_ratchetCostBudget q (qep + 1) 100 (400 * q) 0 0 0
          (by omega) (by omega) (by omega) (by omega) (by omega); omega
      have := bits_mono (show q ≤ ratchetCostBudget q (qep + 1) by omega)
      have := bits_mono (show q + 1 ≤ ratchetCostBudget q (qep + 1) by omega)
      have := bits_mono (show qep ≤ ratchetCostBudget q (qep + 1) by omega)
      have := bits_mono (show qep + 1 ≤ ratchetCostBudget q (qep + 1) by omega)
      exact size_le_budget_of_log_cost (C₀ := 1840000) (C₁ := 218) (by decide) (by decide) (by omega))
    (Nat.le_of_eq (by split_ifs with hℓ; exact hq0; exact dummyBoolSessionRed_totalQueries _ _ _ _ _))
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam) (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam)
    (ReductionDsl.coinOnlyIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)

theorem epoch0DistinguisherProgHalted_gRedBounded_succ (hqep : qep ≤ q + 10) :
    GRedBounded (epoch0DistinguisherProgHalted C K Dh encPt encT decT idA idB lam ℓ q qep)
      Empty.elim (fun _ => 0) q 0 (ratchetCostBudget q (qep + 1)) := by
  refine haltedSessionRed_gRedBounded_succ_core C K Dh encPt encT decT lam ℓ q qep _ hqep
    (by simp [epoch0DistinguisherProgHaltedReal, CostedReduction.totalQueries,
      initEpoch0GsTrackC_queries_zero, epoch0OracleStepTrackC_queries_zero, Comp.queries])
    (fun hℓ => ?_)
    (epoch0DistinguisherProgHalted_size_raw_le C K Dh encPt encT decT idA idB lam ℓ q qep)
  have hinit := initEpoch0GsTrackC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB
  have hstep := epoch0OracleStepTrackC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) qep
    (Γ := [stH, liftTy (Pt := Pt) smQT]) .v0 .v1
  have hfin := cost_epoch0HaltedFinishE_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q
  have hb3 : bits (2 + 1) = 2 := by decide
  have hbq := bits_mono (show qep ≤ qep + 1 by omega)
  conv at hstep => rhs; simp only [Expr.v0, Expr.v1, Expr.cost]
  dsimp only [epoch0DistinguisherProgHaltedReal, CostedReduction.totalCost, coinOnlyIface,
    e2eSessionCodec, Comp.cost]
  generalize (initTr idA idB).cost = cInit at hinit ⊢
  generalize (stepTr q (2 + 1) qep (Γ := [stH, liftTy (Pt := Pt) smQT]) .v0 .v1).cost = cStep at hstep ⊢
  generalize (finTr q).cost = cFin at hfin ⊢
  have hmul := Nat.mul_le_mul_left q
    (show max 1 (cStep + 16) ≤ 173600000 + 13440 * q + 64 * bits (qep + 1) by omega)
  exact (show _ ≤ 3020000 + q * (173600000 + 13440 * q + 64 * bits (qep + 1)) + (5000 + 400 * q) by
    omega).trans
    (session_cost_le_ratchetCostBudget q (qep + 1) 3020000 (5000 + 400 * q) 173600000 13440 64
      (by omega) (by omega) (by omega) (by omega) (by omega))

/-! ## Evaluation agreement and bridge simulation -/

private theorem flatSt2_run {S₁ S₂ : Type} {m : Type → Type} [Functor m] {α : Type}
    (c : StateT S₁ (StateT S₂ m) α) (s : S₁ × S₂) :
    (flatSt2 c).run s = (fun ⟨⟨a, s₁'⟩, s₂'⟩ => (a, (s₁', s₂'))) <$> ((c.run s.1).run s.2) := by
  rcases s with ⟨_, _⟩; rfl

theorem haltedSessionRed_eval_core
    (Rreal : CRed) (hσ : Rreal.σ = stH) (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes)
    (finFn : GS → Bool → Bool) (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (rc : RootKey × BitVec 256) (hA : MakesAtMostQueries A q)
    (hInit : Rreal.init.eval (.cons rc .nil) =
      Prod.map id (fun s => hσ ▸ encH s) <$> epoch0TrackInitImpl C K idA idB ℓ rc)
    (hStep : ∀ (st : GS) (ts : TrS) (sq : (SmSpec).Domain),
      SmReachBounded C K q st → KemTrackDeliverInv C.F K q (kemTrackEnc ts.1) → ts.2.length ≤ q →
      Rreal.handle.eval (.cons (hσ ▸ encH (st, ts)) (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)) =
        (fun ⟨⟨ans, st'⟩, ts'⟩ =>
          (liftVal (Pt := Pt) (t := smRT CryptoVerification.E2E.Costed.GhostStT) (smRenc id sq ans),
           hσ ▸ encH (st', ts'))) <$>
          (((oracleImplRSessionTrackHalted C.F K smFx0 3 qep cfg sq).run st).run ts))
    (hFin : ∀ (s : GS × TrS) (b' : Bool), SmReachBounded C K q s.1 →
      Rreal.finish.eval (.cons (hσ ▸ encH s) (.cons b' .nil)) = pure (finFn s.1 b')) :
    Rreal.eval (fun _ => A) rc =
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let ((b', s), _) ← runRSessionTrackHalted libsignalSessionPqrOf C.F K (smR rc.1 rc.2) 3 qep cfg b A
        return finFn s b') := by
  rcases Rreal with ⟨σ, initC, handleC, finishC⟩
  dsimp only at hσ hInit hStep hFin ⊢; subst hσ
  let R : CRed := ⟨stH, initC, handleC, finishC⟩
  set sm := smR rc.1 rc.2
  let MRef := StateT GS (StateT TrS ProbComp)
  let impl2 : QueryImpl (unifSpec + SmSpec) MRef :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget MRef + oracleImplRSessionTrackHalted C.F K sm 3 qep cfg
  let so : QueryImpl (unifSpec + SmSpec) (StateT (GS × TrS) ProbComp) := fun qy => flatSt2 (impl2 qy)
  have hsim := eval_eq_simulateQ_of_enc R encH
    (fun m s => m ≤ q ∧ SmReachBounded C K (q - m) s.1 ∧
      KemTrackDeliverInv C.F K (q - m) (kemTrackEnc s.2.1) ∧ s.2.2.length ≤ q - m)
    (epoch0TrackInitImpl C K idA idB ℓ) so (fun s b' => pure (finFn s.1 b')) q rc hInit
    (fun r hr => by simpa [Nat.sub_self] using epoch0TrackInitImpl_inv C K idA idB ℓ rc hr)
    (fun n ⟨s₁, s₂⟩ => by
      dsimp only [so]; rw [show impl2 (.inl n) = (QueryImpl.ofLift unifSpec ProbComp).liftTarget MRef n from rfl, flatSt2_run]
      simp only [QueryImpl.liftTarget, map_eq_bind_pure_comp, Function.comp_def]; rfl)
    (fun m sq s hs => by
      have hInr : impl2 (.inr sq) = oracleImplRSessionTrackHalted C.F K smFx0 3 qep cfg sq := rfl
      refine ⟨?_, fun r hr => ?_⟩
      · change (R.handle.eval (.cons (encH s) (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)) >>=
            fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) = _
        dsimp only [so]
        rw [hInr, flatSt2_run, hStep s.1 s.2 sq (hs.2.1.mono (by omega))
          (hs.2.2.1.mono (by omega)) (hs.2.2.2.trans (by omega))]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        exact bind_congr fun ⟨⟨ans, _⟩, _⟩ => congrArg pure
          (Prod.ext (e2eSessionCodec_rdec_liftVal_smRenc (Pt := Pt) sq ans) rfl)
      · dsimp only [so] at hr; rw [hInr, flatSt2_run] at hr
        simp only [map_eq_bind_pure_comp, Function.comp_def, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hr
        obtain ⟨w, hw, rfl⟩ := hr
        have hinv := oracleImplRSessionTrackHalted_inv_gen C K idA idB ℓ 3 qep (q - (m + 1)) 0 cfg
          sq s.1 s.2 hs.2.1 hs.2.2.1 hs.2.2.2 hw
        have heq : q - (m + 1) + 1 = q - m := by omega
        exact ⟨by omega, heq ▸ hinv.1, heq ▸ hinv.2.1, heq ▸ hinv.2.2⟩)
    (fun s b' hs => hFin s b' (Nat.sub_zero q ▸ hs.2.1))
    (fun {m n} s hmn hn => ⟨by omega, hn.2.1.mono (by omega), hn.2.2.1.mono (by omega), by omega⟩)
    (fun _ => A) (fun _ => isQueryBoundP_of_makesAtMostQueries hA)
  rw [hsim]; unfold runRSessionTrackHalted epoch0TrackInitImpl
  simp only [bind_assoc, pure_bind]; refine bind_congr fun b => bind_congr fun k => ?_
  rw [simulateQ_run_flatSt2]
  change ((simulateQ so A).run _ >>= fun x => pure (finFn x.2.1 x.1)) =
    (((fun ⟨a, ⟨s₁', s₂'⟩⟩ => ((a, s₁'), s₂')) <$> (simulateQ so A).run _) >>= fun y => pure (finFn y.1.2 y.1.1))
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  exact bind_congr fun ⟨_, _, _⟩ => rfl

private theorem epoch0DistinguisherProgHalted_eval
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (rc : RootKey × BitVec 256) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (epoch0DistinguisherProgHalted C K Dh encPt encT decT idA idB lam ℓ q qep).eval (fun _ => A) rc =
      epoch0DistinguisherTrackHalted (paramsV1 C K idA idB) K ℓ
        (ratchetKeyAdmissible protoSignalCodec decT encT) qep A rc := by
  unfold epoch0DistinguisherProgHalted; simp only [hℓ, ↓reduceIte]
  exact haltedSessionRed_eval_core C K Dh encPt encT decT idA idB lam ℓ q qep
    (epoch0DistinguisherProgHaltedReal C K Dh encPt encT decT idA idB lam ℓ q qep) rfl cfgEp0
    (fun s _ => (decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))) A rc hA
    (initEpoch0GsTrackC_eval idA idB rc)
    (fun st ts sq hR hT hH =>
      epoch0OracleStepTrackC_eval q (2 + 1) qep .v0 .v1 _ idA idB 0 st ts sq hR hT hH rfl
        (liftVal_smQenc (Pt := Pt) sq).symm)
    (fun s b' hR => by
      dsimp only [epoch0DistinguisherProgHaltedReal, Comp.eval]
      rw [eval_epoch0HaltedFinishE q s.1 s.2 b' hR.lists.corrs_le])

local notation "BrTrack" => Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailTrackState
local notation "BrSessTrack" => Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack
local notation "brSend" => Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.stepKemFailSend
local notation "brDeliv" => Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.stepKemFailDeliver
local notation "brPqrOf" => Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.libsignalSessionPqrOf
local notation "brInit" => Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.initKemFailTrack
local notation "progH" => epoch0DistinguisherProgHalted C K Dh encPt encT decT idA idB lam ℓ q qep

private def refToBridgeTrack {F : ShaCompress} (t : KemFailTrackState F) : BrTrack F :=
  ⟨t.e, t.auth, t.c, t.st, t.sentB, t.sendCtr, t.cand⟩

private theorem refToBridgeTrack_stepSend {F : ShaCompress} (tr : KemFailTrackState F)
    (P : Party) (r : BitVec 512) :
    refToBridgeTrack (stepKemFailSend F K tr P r) = brSend F K (refToBridgeTrack tr) P r := by
  have hp : CryptoGames.LibsignalSM.Proofs.Refinement.kemBraidParty P =
      Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.kemBraidParty P := by cases P <;> rfl
  rcases tr with ⟨_, _, _, st, _, _, _⟩
  unfold stepKemFailSend Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.stepKemFailSend
  rw [hp]; dsimp only [refToBridgeTrack]
  rcases CryptoVerification.LibsignalSpqrV1.States.send K (st P)
    (CryptoVerification.LibsignalSpqrV1.coinBytes r) with _ | ⟨_, _⟩ <;> rfl

private theorem refToBridgeTrack_stepDeliver {F : ShaCompress} (tr : KemFailTrackState F)
    (Q : Party) (j : ℕ) :
    refToBridgeTrack (stepKemFailDeliver F K tr Q j) = brDeliv F K (refToBridgeTrack tr) Q j := by
  rcases tr with ⟨e, _, c, st, sentB, _, _⟩
  unfold stepKemFailDeliver Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.stepKemFailDeliver
  dsimp only [refToBridgeTrack]
  rcases sentB[j]? with _ | ⟨m, _⟩
  · rfl
  · dsimp only
    rcases CryptoVerification.LibsignalSpqrV1.States.recv K (st Q) m with _ | _
    · rfl
    · dsimp only; by_cases hm : m = CryptoVerification.SpqrV1Sync.Braid.noneMsg (e + 1#64) <;>
        cases c <;> simp [hm]

private theorem refToBridgeTrack_sendTail {Key St Msg RCoins C0 : Type}
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C0)
    (Δ : ℕ) (P : Party) (coins : BitVec 512) (s s1 : GameState St Msg C0) (m : Msg) (isCh : Bool)
    (tr : KemFailTrackState F) (hw : List (C0 × Party)) :
    ((do
      let (tr₀, hw₀) ← StateT.lift get
      let tr' := brSend F K tr₀ P coins
      if tr'.cand.isSome then
        StateT.lift (set ({ tr₀ with cand := tr'.cand }, hw₀)); return none
      else
        let out := sm.send (s1.st P) m coins
        set (s1.record Δ P out.1 ⟨⟨P, s1.epoch P, s1.idx P + 1⟩, m, out.2⟩ isCh)
        StateT.lift (set (tr', (out.2, P) :: hw₀)); return some out.2 :
      StateT (GameState St Msg C0) (StateT (BrSessTrack F C0) ProbComp) (Option C0)).run s).run
        (refToBridgeTrack tr, hw) =
      Prod.map id (Prod.map refToBridgeTrack id) <$>
        (((do
          let (tr₀, hw₀) ← StateT.lift get
          let tr' := stepKemFailSend F K tr₀ P coins
          if tr'.cand.isSome then
            StateT.lift (set ({ tr₀ with cand := tr'.cand }, hw₀)); return none
          else
            let out := sm.send (s1.st P) m coins
            set (s1.record Δ P out.1 ⟨⟨P, s1.epoch P, s1.idx P + 1⟩, m, out.2⟩ isCh)
            StateT.lift (set (tr', (out.2, P) :: hw₀)); return some out.2 :
          StateT (GameState St Msg C0) (StateT (KemFailSessionTrack F C0) ProbComp) (Option C0)).run s).run
            (tr, hw)) := by
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, bind_assoc, pure_bind,
    ← refToBridgeTrack_stepSend (K := K) tr P coins]
  rw [show (refToBridgeTrack (stepKemFailSend F K tr P coins)).cand.isSome =
      (stepKemFailSend F K tr P coins).cand.isSome from rfl]
  split_ifs <;> simp [refToBridgeTrack]

private theorem simulateQ_refToBridgeTrack {Key St Msg RCoins C0 α : Type}
    [DecidableEq Msg] [DecidableEq C0] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C0)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C0)
    (oa : OracleComp (unifSpec + spec St Msg (BitVec 512) C0) α)
    (s : GameState St Msg C0) (ts : KemFailSessionTrack F C0) :
    (((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (GameState St Msg C0) (StateT (BrSessTrack F C0) ProbComp)) +
        oracleImplRTrackHalted F K sm Δ qep cfg) oa).run s).run (refToBridgeTrack ts.1, ts.2)) =
      Prod.map id (Prod.map refToBridgeTrack id) <$>
        (((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (GameState St Msg C0) (StateT (KemFailSessionTrack F C0) ProbComp)) +
            oracleImplRSessionTrackHalted F K sm Δ qep cfg) oa).run s).run ts) := by
  let M1 := StateT (GameState St Msg C0) (StateT (BrSessTrack F C0) ProbComp)
  let M2 := StateT (GameState St Msg C0) (StateT (KemFailSessionTrack F C0) ProbComp)
  let fM := Prod.map (@id (Option C0 × GameState St Msg C0)) (Prod.map (refToBridgeTrack (F := F)) (@id (List (C0 × Party))))
  induction oa using OracleComp.inductionOn generalizing s ts with
  | pure a => rcases ts with ⟨_, _⟩; simp
  | query_bind qy cont ih =>
    have h1 : (((((QueryImpl.ofLift unifSpec ProbComp).liftTarget M1 +
          oracleImplRTrackHalted F K sm Δ qep cfg) qy).run s).run (refToBridgeTrack ts.1, ts.2)) =
        Prod.map id (Prod.map refToBridgeTrack id) <$>
          (((((QueryImpl.ofLift unifSpec ProbComp).liftTarget M2 +
              oracleImplRSessionTrackHalted F K sm Δ qep cfg) qy).run s).run ts) := by
      rcases ts with ⟨tr, hw⟩
      rcases qy with n | (((⟨P, m, r⟩ | ⟨P, m0, m1, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
      · change (((QueryImpl.ofLift unifSpec ProbComp).liftTarget M1 n).run s).run (refToBridgeTrack tr, hw) =
          Prod.map id (Prod.map refToBridgeTrack id) <$>
            (((QueryImpl.ofLift unifSpec ProbComp).liftTarget M2 n).run s).run (tr, hw)
        simp only [QueryImpl.liftTarget, map_eq_bind_pure_comp, Function.comp_def]; rfl
      · change (((transmitRTrackHalted F K sm Δ qep cfg (P, m, r)).run s).run (refToBridgeTrack tr, hw)) =
          fM <$> (((transmitRSessionTrackHalted F K sm Δ qep cfg (P, m, r)).run s).run (tr, hw))
        unfold transmitRTrackHalted transmitRSessionTrackHalted
        by_cases h1 : cfg.sendOK s P; swap; · simp [h1, fM]
        by_cases h2 : s.win; · simp [h1, h2, fM]
        simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          StateT.run_lift, StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind]
        refine bind_congr fun ⟨coins, bad⟩ => ?_
        cases s.epMgmt Δ qep P bad with
        | none => simp [fM]
        | some s1 => exact refToBridgeTrack_sendTail F K sm Δ P coins s s1 m false tr hw
      · change (((challRTrackHalted F K sm Δ qep cfg (P, m0, m1, r)).run s).run (refToBridgeTrack tr, hw)) =
          fM <$> (((challRSessionTrackHalted F K sm Δ qep cfg (P, m0, m1, r)).run s).run (tr, hw))
        unfold challRTrackHalted challRSessionTrackHalted
        by_cases h1 : cfg.sendOK s P; swap; · simp [h1, fM]
        by_cases h2 : s.win; · simp [h1, h2, fM]
        simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          StateT.run_lift, StateT.run_monadLift, monadLift_self, map_bind, bind_assoc, pure_bind]
        refine bind_congr fun ⟨coins, bad⟩ => ?_
        cases s.epMgmt Δ qep P bad with
        | none => simp [fM]
        | some s1 =>
          by_cases h3 : !(s1.safeCh Δ P) || !(cfg.base.challAllowedIn (s1.epoch P)); · simp [h3, fM]
          simpa only [h3, Bool.false_eq_true, ↓reduceIte] using
            refToBridgeTrack_sendTail F K sm Δ P coins s s1
              ((cfg.base.challMsg (s1.epoch P)).getD (if s.b then m1 else m0)) true tr hw
      · change (((deliverRTrackHalted F K sm cfg (Q, w)).run s).run (refToBridgeTrack tr, hw)) =
          Prod.map id (Prod.map refToBridgeTrack id) <$>
            (((deliverRSessionTrackHalted F K sm cfg (Q, w)).run s).run (tr, hw))
        unfold deliverRTrackHalted deliverRSessionTrackHalted
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, liftStateT_run_state,
          map_bind, bind_assoc, pure_bind]
        refine bind_congr fun ⟨res, s'⟩ => ?_
        generalize (List.findIdx? _ hw.reverse) = j?
        rcases res with _ | (_ | ⟨_, _, _⟩) <;> try simp
        rcases j? with _ | j <;>
          simp [StateT.run_map, StateT.run_lift, StateT.run_modify, ← refToBridgeTrack_stepDeliver (K := K) tr Q]
      · change (((liftStateT (injectR sm Δ qep cfg (Q, w)) : M1 _).run s).run (refToBridgeTrack tr, hw)) =
          Prod.map id (Prod.map refToBridgeTrack id) <$>
            (((liftStateT (injectR sm Δ qep cfg (Q, w)) : M2 _).run s).run (tr, hw))
        simp only [liftStateT_run_state, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; rfl
      · change (((liftStateT (corrR cfg P) : M1 _).run s).run (refToBridgeTrack tr, hw)) =
          Prod.map id (Prod.map refToBridgeTrack id) <$>
            (((liftStateT (corrR cfg P) : M2 _).run s).run (tr, hw))
        simp only [liftStateT_run_state, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; rfl
    dsimp only [M1, M2] at h1
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      StateT.run_bind, h1, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun ⟨⟨u, s'⟩, ts'⟩ => ?_
    simpa only [Prod.map, id_eq, map_eq_bind_pure_comp, Function.comp_def] using ih u s' ts'

theorem runRSessionTrackHalted_eq_bridge {C0 : Type}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (ℓ qep : ℕ)
    (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes)
    (rc : RootKey × BitVec 256) (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (f : Bool → Bool → GameState (GhostState Bytes) (Plain ℓ) Bytes → C0) :
    (do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let ((b', s), _) ← runRSessionTrackHalted libsignalSessionPqrOf C.F K
        (libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2) 3 qep cfg b A
      return f b b' s) =
    (do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let ((b', s), _) ← runRTrackHalted brPqrOf
        C.F K (libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2) 3 qep
        cfg b A
      return f b b' s) := by
  set sm := libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2
  unfold runRSessionTrackHalted runRTrackHalted
  simp only [bind_assoc]; refine bind_congr fun b => bind_congr fun k => ?_
  have hsim := simulateQ_refToBridgeTrack C.F K sm 3 qep cfg A (initState sm.sendPart k b)
    (initKemFailSessionTrack C.F Bytes (libsignalSessionPqrOf k))
  change _ = ((_ >>= fun x => _) : ProbComp C0)
  rw [show (brInit C.F (brPqrOf k), ([] : List (Bytes × Party))) =
    (refToBridgeTrack (initKemFailSessionTrack C.F Bytes (libsignalSessionPqrOf k)).1,
      (initKemFailSessionTrack C.F Bytes (libsignalSessionPqrOf k)).2) from rfl, hsim]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  exact bind_congr fun ⟨⟨_, _⟩, _, _⟩ => rfl

theorem epoch0DistinguisherProgHalted_eval_bridge
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (rc : RootKey × BitVec 256) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (progH).eval (fun _ => A) rc =
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let ((_, s), _) ← runRTrackHalted brPqrOf C.F K (smR rc.1 rc.2) 3 qep cfgEp0 b A
        return (decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))) :=
  (epoch0DistinguisherProgHalted_eval C K Dh encPt encT decT idA idB lam ℓ q qep A rc hA hℓ).trans
    (runRSessionTrackHalted_eq_bridge C K idA idB ℓ qep _ rc A
      (fun _ _ s => (decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))))

end Reduction

end Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
