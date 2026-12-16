/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.DrSessionSim
public import Computational.Proofs.E2E.SpkLeakRedModel -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.E2E.ComposedPrefixHelpers
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSimRecv -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.SpqrSimChain
public import Computational.Proofs.E2E.Dsl.StartAndExtSmAux -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.ReductionDsl.SM.GameCosted
import Computational.Proofs.Tactics.RdslBoundTactic
import ProofLib.Solvers

/-!
# Promoted `CostedReduction` Witness Definitions and Bounds for `spkLeakRed`

Constructs the leaked-signed-pre-key PRF reduction `spkLeakRed` over `atomicSessionOps` and
`e2eSessionCodec`, together with `receiveSpkAtomicC`, `spkDlArmC`, `spkIjArmC`, `spkStepC`,
and `GRedBounded` cost/size bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Samplers Iface Expr Comp CostedReduction
  UniformSamplerTag bits bits_mono reductionSizeBudget
  atomicSig atomicSessionOps atomicSamplers atomicPrfIface
  extractPtPrfIface e2eSessionCodec
  BV256 BV512 PtT PK GhostStT PlainT B ghostPartsT smQT smRT)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.Ratchet (expandPRG keyToBytesVec32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet.LibsignalInst (ratchetKeyAdmissible)
open CryptoGames.SM (Pos Record RecvResult GameState
  partyEnc posTy posEnc orE boolEq isSomeE otherE pGet
  some_eval ite_eval orE_eval boolEq_eval isSomeE_eval otherE_eval pGet_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey KeyPair SessionState GhostState
  currentVersion maxReceiverChains rootCreateChain)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1Init spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open CryptoVerification.E2E (Bytes paramsIdsWithSpqr
  configRefuseEarlyBobCorr initAOracle spkTier1Budget)
open CryptoVerification.E2E.Costed (e2eSig e2eOps E2EPureOp E2ECryptoOp recvResultEnc
  gRedBounded_of_bounds)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp e2eCryptoOp eval_e2ePureOp
  cost_e2ePureOp eval_e2eCryptoOp cost_e2eCryptoOp
  size_e2ePureOp size_e2eCurveOp size_e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.ClampsLossless (spqrV1InitOp_eval_lossless)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv)
open Computational.Proofs.E2E.Dsl.SmReachInv (dedupComp_filter GameReachInv SmListBounded
  SmReachBounded)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE eval_initFixedSpkBobE
  cost_initFixedSpkBobE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (keyVec_bytesToKey32_vec)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT drReceiveC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (ratchetKeyAdmissibleE
  eval_ratchetKeyAdmissibleE cost_ratchetKeyAdmissibleE
  recvResultRejE recvResultAccE smRRecvE eval_recvResultRejE
  eval_recvResultAccE eval_smRRecvE
  e2eRecTy e2eRecEncWith e2eRecPos e2eGsTy e2eGsEnc e2eGsSt e2eGsWin
  e2eGsSetWin eval_e2eGsSetWin cost_e2eGsSetWin_le
  e2eSafeInjE eval_e2eSafeInjE cost_e2eSafeInjE_le
  e2eChallContainsE eval_e2eChallContainsE cost_e2eChallContainsE_le
  e2eAcceptE eval_e2eAcceptE cost_e2eAcceptE_le
  e2eTrivialE eval_e2eTrivialE cost_e2eTrivialE_le
  e2eInTransitE eval_e2eInTransitE cost_e2eInTransitE_le)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drTrArmC drChArmC drCrArmC
  drTrArmC_cost drChArmC_cost drCrArmC_cost)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest (atomicSessionOps_sizeHonest
  atomicSamplers_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  sessPureOp sessSymOp sessGroupOp sessPtDecOp sessCurveOp
  atomicDraw256 atomicDraw256_cost
  liftTy liftVal liftExpr wk1Expr wk1Expr_cost wk1Comp wk1Comp_queries wk1Comp_cost
  emptyE2EIface coinE2EIface coinE2ESamplers liftCompCoins liftCompCoins_queries_zero
  drRecvAtomicOutT drReceiveAtomicC drReceiveAtomicC_queries)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (liftExpr_size_le
  liftCompEmpty_size_le liftCompCoins_size_le
  idKeyPairLitE eval_idKeyPairLitE cost_idKeyPairLitE size_idKeyPairLitE
  wk1Expr_size wk1Comp_size bits_succ_le
  dummyBoolSessionRed dummyBoolSessionRed_totalQueries dummyBoolSessionRed_size_le)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (size_le_budget_of_log_cost)
open Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize (drReceiveC_spqr_size_le
  size_e2eGsSetWin_le size_e2eSafeInjE_le size_e2eChallContainsE_le
  size_e2eAcceptE_le size_e2eTrivialE_le size_e2eInTransitE_le
  drTrArmC_spqr_size_le drChArmC_spqr_size_le drCrArmC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs
  (liftExpr_cost_exact liftCompCoins_cost_exact noKemKeyGenComp_drTrArmC noKemKeyGenComp_drChArmC
   noKemKeyGenComp_drCrArmC drReceiveAtomicC_cost_exact)

/-! ## Coin-lifting and pair-sampling helpers -/

private theorem liftM_unif_query_bind {κ : Type} {G : OracleSpec κ} {α : Type}
    (t : unifSpec.Domain) (mx : unifSpec.Range t → ProbComp α) :
    (liftM (liftM (unifSpec.query t) >>= mx) : OracleComp (unifSpec + G) α) =
      (liftM ((unifSpec + G).query (.inl t)) >>=
        fun u => (liftM (mx u) : OracleComp (unifSpec + G) α)) := by
  rw [← liftComp_eq_liftM, liftComp_bind, liftComp_liftM_query,
    liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query]; rfl

@[simp] theorem atomicPrfIface_liftP {ℓ : ℕ} {Pt : Type}
    (inpT tagT : Ty (atomicSig ℓ Pt)) (qCost : ℕ) (smp : Samplers (atomicSig ℓ Pt))
    {α : Type} (p : ProbComp α) :
    (atomicPrfIface inpT tagT qCost smp).liftP p =
      (liftM p : OracleComp (unifSpec + prfSpec inpT.denote tagT.denote) α) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [Iface.liftP]
  | query_bind t mx ih =>
    rw [Iface.liftP, simulateQ_query_bind, liftM_unif_query_bind]
    exact bind_congr ih

theorem liftM_sample_prod_bind_bv256 {Pt γ : Type}
    (f : BitVec 256 × BitVec 256 → OracleComp (unifSpec + prfSpec Pt (BitVec 256)) γ) :
    ((liftM ($ᵗ (BitVec 256 × BitVec 256) : ProbComp (BitVec 256 × BitVec 256)) :
        OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 256 × BitVec 256)) >>= f) =
      ((liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) :
          OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 256)) >>= fun a =>
        (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) :
          OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (BitVec 256)) >>= fun b => f (a, b)) := by
  rw [SampleableType.uniformSample_prod_eq_bind (BitVec 256) (BitVec 256)]
  simp [← liftComp_eq_liftM, liftComp_bind, bind_assoc]

/-! ## Initialization and pre/post-check expressions -/

section E2EHelpers

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "EBV256" => CryptoVerification.E2E.Costed.BV256
local notation "EIdKey" => CryptoVerification.E2E.Costed.IdKey
local notation "EGhostStT" => CryptoVerification.E2E.Costed.GhostStT
local notation "EPlainT" => CryptoVerification.E2E.Costed.PlainT
local notation "EB32" => CryptoVerification.E2E.Costed.B 32
local notation "EsmRT" => CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT
local notation "Gs" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "KeysT" => Ty.prod EBV256 (Ty.prod (Ty.prod EBV256 EBV256)
  (Ty.prod EBV256 (Ty.prod EBV256 EBV256)))

/-- Input tuple `(b, (s, ((rk1, ck1), (ck0, (alice, pqr)))))` for `spkInitGsE2EE`. -/
@[expose, reducible] def spkInitArgT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod .bool KeysT

@[expose] def spkInitAliceE2EE {Γ : List (Ty ESig)}
    (idsE : Expr EOps Γ (.prod EIdKey EIdKey))
    (keysE : Expr EOps Γ KeysT) : Expr EOps Γ EGhostStT :=
  .letE (.pair idsE keysE)
    (let p0 : Expr EOps _ _ := .v0
     let idALit := Expr.fst (.fst p0)
     let idBLit := Expr.snd (.fst p0)
     let sE := Expr.fst (.snd p0)
     let rk1E := Expr.fst (.fst (.snd (.snd p0)))
     let ck1E := Expr.snd (.fst (.snd (.snd p0)))
     let ck0E := Expr.fst (.snd (.snd (.snd p0)))
     let aliceE := Expr.fst (.snd (.snd (.snd (.snd p0))))
     let pqrE := Expr.snd (.snd (.snd (.snd (.snd p0))))
     let spkPk := Expr.fst (e2eCryptoOp .sessionKeyPairGen sE)
     let kpA := e2eCryptoOp .sessionKeyPairGen aliceE
     let pqA := e2eCryptoOp .spqrV1InitOp (.pair (.bool true) pqrE)
     e2ePureOp .ghostStateJoin
       (.pair (.bool false)
         (.pair (e2ePureOp (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) .unit)
           (.pair idALit
             (.pair (.some idBLit)
               (.pair rk1E
                 (.pair (e2ePureOp (.u32Lit 0#32) .unit)
                   (.pair (.bool true)
                     (.pair (.nat 0)
                       (.pair (.cons (.nat 0) .nil)
                         (.pair (.some (.pair kpA (.pair ck1E (e2ePureOp (.u32Lit 0#32) .unit))))
                           (.pair
                             (.cons
                               (.pair spkPk
                                 (.pair (.some (.pair ck0E (e2ePureOp (.u32Lit 0#32) .unit))) .nil))
                               .nil)
                             pqA))))))))))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_spkInitAliceE2EE {Γ : List (Ty ESig)}
    (idsE : Expr EOps Γ (.prod EIdKey EIdKey))
    (keysE : Expr EOps Γ KeysT) (ρ : Env Γ) :
    let (idA, idB) := idsE.eval ρ
    let (s, ((rk1, ck1), (ck0, (alice, pqr)))) := keysE.eval ρ
    (spkInitAliceE2EE (C := C) (K := K) (decT := decT) (encT := encT) idsE keysE).eval ρ =
      let spk := (KeyPair.generate C s).publicKey
      let sendingRatchetKey := KeyPair.generate C alice
      let sess := ((SessionState.new currentVersion idA idB rk1
        (spqrV1Init C.F K .a2b pqr)).addReceiverChain spk ⟨ck0, 0⟩).setSenderChain
        sendingRatchetKey ⟨ck1, 0⟩
      (⟨.A, sess.setUnacknowledgedPreKeyMessage, 0, [0]⟩ : GhostState Bytes) := by
  rcases hids : idsE.eval ρ with ⟨idA, idB⟩
  rcases hkeys : keysE.eval ρ with ⟨s, ⟨⟨rk1, ck1⟩, ⟨ck0, ⟨alice, pqr⟩⟩⟩⟩
  simp only [spkInitAliceE2EE, Expr.eval, Expr.v0, Env.get, hids, hkeys,
    eval_e2eCryptoOp, eval_e2ePureOp, E2EPureOp.eval]
  have hspqr : E2ECryptoOp.eval ℓ zeroPqxdhPrims C K .spqrV1InitOp (true, pqr) =
      spqrV1Init C.F K .a2b pqr := spqrV1InitOp_eval_lossless ℓ zeroPqxdhPrims C K true pqr
  rw [hspqr]
  dsimp only [E2ECryptoOp.eval, CryptoVerification.E2E.Costed.ghostJoinEval,
    CryptoVerification.E2E.Costed.boolToParty, Option.map, List.take, List.map,
    SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
    SessionState.setUnacknowledgedPreKeyMessage]
  have h5 : ¬ (maxReceiverChains < 1) := by decide
  simp [h5]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_spkInitAliceE2EE {Γ : List (Ty ESig)}
    (idsE : Expr EOps Γ (.prod EIdKey EIdKey)) (keysE : Expr EOps Γ KeysT) :
    (spkInitAliceE2EE (C := C) (K := K) (decT := decT) (encT := encT) idsE keysE).cost ≤
      idsE.cost + keysE.cost + 31500 := by
  simp only [spkInitAliceE2EE, Expr.cost, Expr.v0, cost_e2eCryptoOp, E2ECryptoOp.cost,
    cost_e2ePureOp, E2EPureOp.cost, bits, show Nat.log 2 0 = 0 from rfl]; bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_spkInitAliceE2EE {Γ : List (Ty ESig)}
    (idsE : Expr EOps Γ (.prod EIdKey EIdKey)) (keysE : Expr EOps Γ KeysT) :
    (spkInitAliceE2EE (C := C) (K := K) (decT := decT) (encT := encT) idsE keysE).size ≤
      idsE.size + keysE.size + 150 := by
  simp only [spkInitAliceE2EE, Expr.size, Expr.v0, size_e2eCryptoOp, size_e2ePureOp,
    E2EPureOp.opSize, show bits 0 = 1 from rfl]; bound_solve

@[expose] def spkInitGsE2EE (idA idB : IdentityKey) :
    Expr EOps [spkInitArgT ℓ] (e2eGsTy ℓ) :=
  let bE : Expr EOps [spkInitArgT ℓ] .bool := .fst .v0
  let keysE : Expr EOps [spkInitArgT ℓ] KeysT := .snd .v0
  let sE : Expr EOps [spkInitArgT ℓ] EBV256 := .fst keysE
  let ck0E : Expr EOps [spkInitArgT ℓ] EBV256 := .fst (.snd (.snd keysE))
  let pqrE : Expr EOps [spkInitArgT ℓ] EBV256 := .snd (.snd (.snd (.snd keysE)))
  let idsE := idKeyPairLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
  let bobKeysE : Expr EOps [spkInitArgT ℓ] (.prod EBV256 (.prod (.prod EBV256 EBV256) EBV256)) :=
    .pair sE (.pair (.pair (e2ePureOp (.bv256Lit 0) .unit) ck0E) pqrE)
  .pair
    (.pair (spkInitAliceE2EE idsE keysE) (initFixedSpkBobE idsE bobKeysE))
    (.pair bE
      (.pair (.bool false)
        (.pair (.pair (.nat 0) (.nat 0))
          (.pair (.pair (.nat 0) (.nat 0))
            (.pair .none
              (.pair .nil
                (.pair .nil
                  (.pair .nil
                    (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0)))
                      (.pair .nil .nil))))))))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_spkInitGsE2EE (idA idB : IdentityKey)
    (b : Bool) (s rk1 ck1 ck0 alice pqr : BitVec 256) :
    (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB).eval
      (.cons (b, (s, ((rk1, ck1), (ck0, (alice, pqr))))) .nil) =
      let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
      let spk := (KeyPair.generate C s).publicKey
      let sendingRatchetKey := KeyPair.generate C alice
      let sess := ((SessionState.new currentVersion idA idB rk1
        (P.spqr.init .a2b pqr)).addReceiverChain spk ⟨ck0, 0⟩).setSenderChain
        sendingRatchetKey ⟨ck1, 0⟩
      let stA : GhostState Bytes := ⟨.A, sess.setUnacknowledgedPreKeyMessage, 0, [0]⟩
      let stB : GhostState Bytes := P.initB ⟨0, ck0, s, alice, pqr⟩
      e2eGsEnc ({ st := fun Q => match Q with | .A => stA | .B => stB, b := b } : Gs) := by
  let ρ : Env [spkInitArgT ℓ] := .cons (b, (s, ((rk1, ck1), (ck0, (alice, pqr))))) .nil
  have ha := eval_spkInitAliceE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)
    (idKeyPairLitE idA idB) (.snd .v0) ρ
  have hb := eval_initFixedSpkBobE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) (idKeyPairLitE idA idB)
    (.pair (.fst (.snd .v0))
      (.pair (.pair (e2ePureOp (.bv256Lit 0) .unit) (.fst (.snd (.snd (.snd .v0)))))
        (.snd (.snd (.snd (.snd (.snd .v0))))))) ρ alice
  simp only [ρ, Expr.eval, Expr.v0, Env.get, eval_idKeyPairLitE, eval_e2ePureOp,
    E2EPureOp.eval] at ha hb
  dsimp only [spkInitGsE2EE]; simp only [Expr.eval, Expr.v0, Env.get, ha, hb]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_spkInitGsE2EE (idA idB : IdentityKey) :
    (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB).cost ≤
      63800 := by
  rdsl_ub! using [cost_idKeyPairLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB,
    cost_spkInitAliceE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT),
    cost_initFixedSpkBobE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT),
    cost_e2ePureOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)]

open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext v eLet) in
omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_initFixedSpkBobE_le {Γ : List (Ty ESig)}
    (idsE : Expr EOps Γ (.prod EIdKey EIdKey))
    (keysE : Expr EOps Γ (.prod EBV256 (.prod (.prod EBV256 EBV256) EBV256))) :
    (initFixedSpkBobE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) idsE keysE).size ≤
      idsE.size + keysE.size + 130 := by
  unfold initFixedSpkBobE; dsimp only [v, Ext.wk]
  simp only [eLet, size_e2eCryptoOp, size_e2ePureOp, E2EPureOp.opSize, Expr.size,
    show bits 0 = 1 from rfl]; bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_spkInitGsE2EE (idA idB : IdentityKey) :
    (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB).size ≤
      550 := by
  rdsl_ub! using [size_idKeyPairLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB,
    size_spkInitAliceE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT),
    size_initFixedSpkBobE_le (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT),
    size_e2ePureOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)]

@[expose] def dlPreE2EE (q : ℕ) :
    Expr EOps [.prod (e2eGsTy ℓ) (.prod .bool EB32)]
      (.sum (.prod EsmRT (e2eGsTy ℓ)) (.prod EGhostStT posTy)) :=
  .ite (e2eGsWin (.fst .v0))
    (.inl (.pair (smRRecvE .none) (.fst .v0)))
    (.caseOpt (e2eInTransitE q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)))
      (.inl (.pair (smRRecvE .none) (.fst .v0)))
      (.inr (.pair (pGet (e2eGsSt (.fst .v1)) (.fst (.snd .v1))) (e2eRecPos .v0))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_dlPreE2EE (q : ℕ) :
    (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q).cost ≤
      300 + 215 * q := by
  rdsl_ub! using [cost_e2eInTransitE_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) q]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_dlPreE2EE (q : ℕ) :
    (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q).size ≤
      150 + bits q := by
  rdsl_ub! using [size_e2eInTransitE_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) q]

@[expose] def dlPostE2EE (q : ℕ) :
    Expr EOps [.prod (.prod (e2eGsTy ℓ) (.prod .bool EB32)) (.prod posTy (drRecvOutT ℓ))]
      (.prod EsmRT (e2eGsTy ℓ)) :=
  .caseOpt (.snd (.snd .v0))
    (.pair (smRRecvE (.some recvResultRejE)) (.fst (.fst .v0)))
    (let st' : Expr EOps _ EGhostStT := .fst .v0
     let t' : Expr EOps _ .nat := .fst (.snd .v0)
     let i' : Expr EOps _ .nat := .fst (.snd (.snd .v0))
     let m' : Expr EOps _ EPlainT := .snd (.snd (.snd .v0))
     let rPos : Expr EOps _ posTy := .fst (.snd .v1)
     let gs1 : Expr EOps _ (e2eGsTy ℓ) := .fst (.fst .v1)
     let p1 : Expr EOps _ .bool := .fst (.snd (.fst .v1))
     let mOut : Expr EOps _ (.opt EPlainT) := .ite (e2eChallContainsE q gs1 rPos) .none (.some m')
     .pair (smRRecvE (.some (recvResultAccE t' i' mOut))) (e2eAcceptE q gs1 p1 st' rPos))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_dlPostE2EE (q : ℕ) :
    (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q).cost ≤
      900 + 250 * q := by
  rdsl_ub! using [cost_e2eChallContainsE_le (ℓ := ℓ) (O' := EOps) q,
    cost_e2eAcceptE_le (ℓ := ℓ) (O' := EOps) q]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_dlPostE2EE (q : ℕ) :
    (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q).size ≤
      1050 + 4 * bits q := by
  rdsl_ub! using [size_e2eChallContainsE_le (ℓ := ℓ) (O' := EOps) q,
    size_e2eAcceptE_le (ℓ := ℓ) (O' := EOps) q]

@[expose] def ijPreE2EE (q Δ : ℕ) :
    Expr EOps [.prod (e2eGsTy ℓ) (.prod .bool EB32)]
      (.sum (.prod EsmRT (e2eGsTy ℓ)) EGhostStT) :=
  let gs0 : Expr EOps _ (e2eGsTy ℓ) := .fst .v0
  let p0 : Expr EOps _ .bool := .fst (.snd .v0)
  let c0 : Expr EOps _ EB32 := .snd (.snd .v0)
  let refuseCond : Expr EOps _ .bool :=
    orE (e2eGsWin gs0)
      (orE (isSomeE (e2eInTransitE q gs0 (otherE p0) c0))
        (orE (.not (e2eSafeInjE Δ gs0)) (.not (ratchetKeyAdmissibleE c0))))
  .ite refuseCond (.inl (.pair (smRRecvE .none) gs0)) (.inr (pGet (e2eGsSt gs0) p0))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_ijPreE2EE (q Δ : ℕ) :
    (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ).cost ≤
      400 + (ℓ / 32 + 1) + 215 * q + bits Δ := by
  rdsl_ub! using [cost_e2eInTransitE_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) q,
    cost_e2eSafeInjE_le (ℓ := ℓ) (O' := EOps) Δ, cost_ratchetKeyAdmissibleE]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_ijPreE2EE (q Δ : ℕ) :
    (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ).size ≤
      200 + bits q + bits Δ := by
  rdsl_ub! using [size_e2eInTransitE_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) q,
    size_e2eSafeInjE_le (ℓ := ℓ) (O' := EOps) Δ,
    size_e2eCurveOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)]

@[expose] def ijPostE2EE (q Δ qep : ℕ) :
    Expr EOps [.prod (.prod (e2eGsTy ℓ) (.prod .bool EB32)) (drRecvOutT ℓ)]
      (.prod EsmRT (e2eGsTy ℓ)) :=
  .caseOpt (.snd .v0)
    (.pair (smRRecvE (.some recvResultRejE)) (.fst (.fst .v0)))
    (let st' : Expr EOps _ EGhostStT := .fst .v0
     let t' : Expr EOps _ .nat := .fst (.snd .v0)
     let i' : Expr EOps _ .nat := .fst (.snd (.snd .v0))
     let m' : Expr EOps _ EPlainT := .snd (.snd (.snd .v0))
     let gs1 : Expr EOps _ (e2eGsTy ℓ) := .fst (.fst .v1)
     let p1 : Expr EOps _ .bool := .fst (.snd (.fst .v1))
     .ite (.lt (.nat (qep + 1)) t')
       (.pair (smRRecvE (.some recvResultRejE)) gs1)
       (let posE : Expr EOps _ posTy := .pair (otherE p1) (.pair t' i')
        .ite (e2eTrivialE q Δ gs1 posE)
          (.pair (smRRecvE (.some (recvResultAccE t' i' (.some m'))))
            (e2eAcceptE q gs1 p1 st' posE))
          (.pair (smRRecvE (.some recvResultRejE))
            (e2eGsSetWin gs1 (.bool true)))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_ijPostE2EE (q Δ qep : ℕ) :
    (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ qep).cost ≤
      1000 + 300 * q + bits Δ + bits (qep + 1) := by
  rdsl_ub! using [cost_e2eTrivialE_le (ℓ := ℓ) (O' := EOps) q Δ,
    cost_e2eAcceptE_le (ℓ := ℓ) (O' := EOps) q, cost_e2eGsSetWin_le (ℓ := ℓ) (O' := EOps)]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_ijPostE2EE (q Δ qep : ℕ) :
    (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ qep).size ≤
      1400 + 5 * bits q + bits Δ + bits (qep + 1) := by
  rdsl_ub! using [size_e2eTrivialE_le (ℓ := ℓ) (O' := EOps) q Δ,
    size_e2eAcceptE_le (ℓ := ℓ) (O' := EOps) q, size_e2eGsSetWin_le (ℓ := ℓ) (O' := EOps)]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem not_partyEnc (p : Party) : (!partyEnc p) = partyEnc p.other := by
  cases p <;> rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_dlPreE2EE (q : ℕ) (st : Gs) (party : Party) (c : Bytes)
    (htr : st.trans.length ≤ q) :
    (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q).eval
      (.cons (e2eGsEnc st, (partyEnc party, c)) .nil) =
      if st.win then .inl ((none, (none, none)), e2eGsEnc st)
      else match st.inTransit party.other c with
        | none => .inl ((none, (none, none)), e2eGsEnc st)
        | some rec_ => .inr (st.st party, posEnc rec_.pos) := by
  let t0 : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool EB32)
  let ρ₁ : Env [t0] := .cons (e2eGsEnc st, (partyEnc party, c)) .nil
  dsimp only [dlPreE2EE]
  rw [ite_eval, show (e2eGsWin (.fst (Expr.v0 (O := EOps)))).eval ρ₁ = st.win from rfl]
  cases hwin : st.win
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hInTr := eval_e2eInTransitE (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) q
      (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) ρ₁ st party.other htr rfl
      (by rw [otherE_eval]; exact not_partyEnc party)
    change _ = Option.map (e2eRecEncWith st.comp) (st.inTransit party.other c) at hInTr
    dsimp only [Expr.eval]; rw [hInTr]
    cases st.inTransit party.other c with
    | none => rfl
    | some rec_ =>
      let ρ₂ : Env [e2eRecTy ℓ, t0] := .cons (e2eRecEncWith st.comp rec_) ρ₁
      exact congrArg (fun x => Sum.inr (x, posEnc rec_.pos))
        (pGet_eval (e2eGsSt (.fst (Expr.v1 (O := EOps)))) (.fst (.snd .v1)) ρ₂ st.st party rfl rfl)
  · simp [Expr.eval, Expr.v0, eval_smRRecvE]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_dlPostE2EE (q : ℕ) (st : Gs) (party : Party) (c : Bytes)
    (rpos : Pos) (out : Option (GhostState Bytes × (ℕ × (ℕ × Plain ℓ))))
    (h : SmListBounded q st) :
    (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q).eval
      (.cons ((e2eGsEnc st, (partyEnc party, c)), (posEnc rpos, out)) .nil) =
      match out with
      | none => ((none, (some (recvResultEnc .rejected), none)), e2eGsEnc st)
      | some (st', (t', (i', m'))) =>
        let mOut := if st.chall.contains rpos then none else some m'
        ((none, (some (recvResultEnc (.accepted t' i' mOut)), none)),
          e2eGsEnc (st.accept party st' rpos)) := by
  let tIn : Ty ESig := .prod (.prod (e2eGsTy ℓ) (.prod .bool EB32)) (.prod posTy (drRecvOutT ℓ))
  dsimp only [dlPostE2EE]
  rcases out with _ | ⟨st', t', i', m'⟩
  · rfl
  · let tOut : Ty ESig := .prod EGhostStT (.prod .nat (.prod .nat EPlainT))
    let ρ₂ : Env [tOut, tIn] := .cons (st', (t', (i', m')))
      (.cons ((e2eGsEnc st, (partyEnc party, c)), (posEnc rpos, some (st', (t', (i', m'))))) .nil)
    have hChall := eval_e2eChallContainsE (O' := EOps) q (.fst (.fst .v1)) (.fst (.snd .v1))
      ρ₂ st rpos h.chall_le rfl rfl
    have hAcc := eval_e2eAcceptE (O' := EOps) q (.fst (.fst .v1)) (.fst (.snd (.fst .v1)))
      (.fst .v0) (.fst (.snd .v1)) ρ₂ st party rpos h rfl rfl rfl
    change ((none, (some (recvResultEnc (.accepted t' i'
        (if (e2eChallContainsE q (.fst (.fst .v1)) (.fst (.snd .v1))).eval ρ₂ then none else some m'))),
      none)), (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0) (.fst (.snd .v1))).eval ρ₂) = _
    rw [hChall, hAcc]; cases st.chall.contains rpos <;> rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_ijPreE2EE (q Δ : ℕ) (st : Gs) (party : Party) (c : Bytes)
    (htr : st.trans.length ≤ q) :
    (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ).eval
      (.cons (e2eGsEnc st, (partyEnc party, c)) .nil) =
      if st.win || (st.inTransit party.other c).isSome || !(st.safeInj Δ) ||
          !(ratchetKeyAdmissible protoSignalCodec decT encT c) then
        .inl ((none, (none, none)), e2eGsEnc st)
      else .inr (st.st party) := by
  let t0 : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool EB32)
  let ρ₁ : Env [t0] := .cons (e2eGsEnc st, (partyEnc party, c)) .nil
  dsimp only [ijPreE2EE]
  have hInTr := eval_e2eInTransitE (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
    ρ₁ st party.other htr rfl (by rw [otherE_eval]; exact not_partyEnc party)
  have hSafeInj := eval_e2eSafeInjE (O' := EOps) Δ (.fst .v0) ρ₁ st rfl
  have hAdm := eval_ratchetKeyAdmissibleE (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) (.snd (.snd .v0)) ρ₁
  have hRefuse :
      (orE (e2eGsWin (.fst (Expr.v0 (O := EOps))))
        (orE (isSomeE (e2eInTransitE q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
          (orE (.not (e2eSafeInjE Δ (.fst .v0)))
            (.not (ratchetKeyAdmissibleE (.snd (.snd .v0))))))).eval ρ₁ =
      (st.win || (st.inTransit party.other c).isSome || !(st.safeInj Δ) ||
        !(ratchetKeyAdmissible protoSignalCodec decT encT c)) := by
    simp only [orE_eval, isSomeE_eval, Expr.eval, hInTr, hSafeInj, hAdm, Option.isSome_map]
    simp [ρ₁, e2eGsWin, e2eGsEnc, Expr.eval, Expr.v0, Bool.or_assoc]
  rw [ite_eval, hRefuse]
  split_ifs
  · simp [Expr.eval, Expr.v0, eval_smRRecvE]
  · exact congrArg Sum.inr
      (pGet_eval (e2eGsSt (.fst (Expr.v0 (O := EOps)))) (.fst (.snd .v0)) ρ₁ st.st party rfl rfl)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_ijPostE2EE (q Δ qep : ℕ) (st : Gs) (party : Party) (c : Bytes)
    (out : Option (GhostState Bytes × (ℕ × (ℕ × Plain ℓ)))) (h : SmListBounded q st) :
    (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ qep).eval
      (.cons ((e2eGsEnc st, (partyEnc party, c)), out) .nil) =
      match out with
      | none => ((none, (some (recvResultEnc .rejected), none)), e2eGsEnc st)
      | some (st', (t', (i', m'))) =>
        if qep + 1 < t' then ((none, (some (recvResultEnc .rejected), none)), e2eGsEnc st)
        else
          let pos : Pos := ⟨party.other, t', i'⟩
          if st.trivial Δ pos then
            ((none, (some (recvResultEnc (.accepted t' i' (some m'))), none)),
              e2eGsEnc (st.accept party st' pos))
          else
            ((none, (some (recvResultEnc .rejected), none)), e2eGsEnc { st with win := true }) := by
  let tIn : Ty ESig := .prod (.prod (e2eGsTy ℓ) (.prod .bool EB32)) (drRecvOutT ℓ)
  dsimp only [ijPostE2EE]
  rcases out with _ | ⟨st', t', i', m'⟩
  · rfl
  · let tOut : Ty ESig := .prod EGhostStT (.prod .nat (.prod .nat EPlainT))
    let ρ₂ : Env [tOut, tIn] := .cons (st', (t', (i', m')))
      (.cons ((e2eGsEnc st, (partyEnc party, c)), some (st', (t', (i', m')))) .nil)
    change (if decide (qep + 1 < t') then _ else _) = _
    by_cases hqep : qep + 1 < t'
    · simp only [hqep, decide_true, ↓reduceIte]; rfl
    · simp only [hqep, decide_false, Bool.false_eq_true, ↓reduceIte]
      let posE : Expr EOps [tOut, tIn] posTy :=
        .pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))
      have hpos2 : posE.eval ρ₂ = posEnc ⟨party.other, t', i'⟩ := by
        simp only [posE, Expr.eval, otherE_eval, Expr.v0, Expr.v1, Env.get, ρ₂, not_partyEnc]; rfl
      have hTriv := eval_e2eTrivialE (O' := EOps) q Δ (.fst (.fst .v1)) posE
        ρ₂ st ⟨party.other, t', i'⟩ h rfl hpos2
      change (if (e2eTrivialE q Δ (.fst (.fst .v1)) posE).eval ρ₂ then _ else _) = _
      rw [hTriv]
      by_cases htriv : st.trivial Δ ⟨party.other, t', i'⟩
      · simp only [htriv, ↓reduceIte]
        have hAcc := eval_e2eAcceptE (O' := EOps) q (.fst (.fst .v1)) (.fst (.snd (.fst .v1)))
          (.fst .v0) posE ρ₂ st party ⟨party.other, t', i'⟩ h rfl rfl hpos2
        change ((none, (some (recvResultEnc (.accepted t' i' (some m'))), none)),
          (e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0) posE).eval ρ₂) = _
        rw [hAcc]; rfl
      · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
        have hSetWin := eval_e2eGsSetWin (O' := EOps) (.fst (.fst .v1)) (.bool true) ρ₂ st rfl
        change ((none, (some (recvResultEnc .rejected), none)),
          (e2eGsSetWin (.fst (.fst .v1)) (.bool true)).eval ρ₂) = _
        rw [hSetWin]; rfl

end E2EHelpers

/-! ## Atomic `receiveSpk` computation -/

section SessionOpWrappers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[expose] def sPureOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicPureOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) : Expr AOps Γ (o.cod ℓ Pt) := sessPureOp o a

@[expose] def sSymOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicSymOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) : Expr AOps Γ (o.cod ℓ Pt) := sessSymOp o a

@[expose] def sGroupOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicGroupOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) : Expr AOps Γ (o.cod ℓ Pt) := sessGroupOp o a

@[expose] def sPtDecOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicPtDecOp)
    (a : Expr AOps Γ ((ReductionDsl.atomicPtDecOps ℓ decT).dom o)) :
    Expr AOps Γ ((ReductionDsl.atomicPtDecOps ℓ decT).cod o) := sessPtDecOp o a

@[expose] def sCurveOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicCurveCheckOp)
    (a : Expr AOps Γ ((ReductionDsl.atomicCurveCheckOps ℓ decT encT).dom o)) :
    Expr AOps Γ ((ReductionDsl.atomicCurveCheckOps ℓ decT encT).cod o) := sessCurveOp o a

@[simp] theorem eval_sPureOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicPureOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) (ρ : Env Γ) :
    (sPureOp o a : Expr AOps Γ _).eval ρ = o.eval ℓ Pt (a.eval ρ) := rfl

@[simp] theorem cost_sPureOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicPureOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    (sPureOp o a : Expr AOps Γ _).cost = a.cost + o.cost ℓ := rfl

@[simp] theorem eval_sSymOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicSymOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) (ρ : Env Γ) :
    (sSymOp o a : Expr AOps Γ _).eval ρ = o.eval ℓ Pt C (a.eval ρ) := rfl

@[simp] theorem cost_sSymOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicSymOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    (sSymOp o a : Expr AOps Γ _).cost = a.cost + o.cost ℓ := rfl

@[simp] theorem eval_sGroupOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicGroupOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) (ρ : Env Γ) :
    (sGroupOp o a : Expr AOps Γ _).eval ρ = o.eval ℓ Pt C Dh encPt lam (a.eval ρ) := rfl

@[simp] theorem cost_sGroupOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicGroupOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    (sGroupOp o a : Expr AOps Γ _).cost = a.cost + o.cost := rfl

@[simp] theorem eval_sPtDecOp {Γ : List (Ty ASig)}
    (a : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ) :
    (sPtDecOp .ptDecPk a : Expr AOps Γ _).eval ρ = decT (a.eval ρ) := rfl

@[simp] theorem cost_sPtDecOp {Γ : List (Ty ASig)}
    (a : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt))) :
    (sPtDecOp .ptDecPk a : Expr AOps Γ _).cost = a.cost + 8 := rfl

@[simp] theorem eval_sCurveOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicCurveCheckOp)
    (a : Expr AOps Γ ((ReductionDsl.atomicCurveCheckOps ℓ decT encT).dom o)) (ρ : Env Γ) :
    (sCurveOp o a : Expr AOps Γ _).eval ρ =
      (ReductionDsl.atomicCurveCheckOps ℓ decT encT).eval o (a.eval ρ) := rfl

@[simp] theorem cost_sCurveOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicCurveCheckOp)
    (a : Expr AOps Γ ((ReductionDsl.atomicCurveCheckOps ℓ decT encT).dom o)) :
    (sCurveOp o a : Expr AOps Γ _).cost =
      a.cost + (ReductionDsl.atomicCurveCheckOps ℓ decT encT).cost o := rfl

@[simp] theorem size_sPureOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicPureOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    (sPureOp o a : Expr AOps Γ _).size = a.size + o.opSize + 1 := rfl

@[simp] theorem size_sSymOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicSymOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    (sSymOp o a : Expr AOps Γ _).size = a.size + 1 := rfl

@[simp] theorem size_sGroupOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicGroupOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    (sGroupOp o a : Expr AOps Γ _).size = a.size + 1 := rfl

@[simp] theorem size_sPtDecOp {Γ : List (Ty ASig)}
    (a : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt))) :
    (sPtDecOp .ptDecPk a : Expr AOps Γ _).size = a.size + 1 := rfl

@[simp] theorem size_sCurveOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicCurveCheckOp)
    (a : Expr AOps Γ ((ReductionDsl.atomicCurveCheckOps ℓ decT encT).dom o)) :
    (sCurveOp o a : Expr AOps Γ _).size = a.size + 1 := rfl

end SessionOpWrappers

section ReceiveSpkAtomic

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PrfI" => extractPtPrfIface ℓ Pt

@[expose] def senderKeyPtAtomicE {Γ : List (Ty ASig)} (cE : Expr AOps Γ (B 32)) :
    Expr AOps Γ (.opt (.prod PK PtT)) :=
  .caseOpt (sPureOp .signalMsgParse cE)
    .none
    (.letE (.fst (.snd (.fst .v0)))
      (.ite (sCurveOp .decEncCheck .v0)
        (.caseOpt (sPtDecOp .ptDecPk .v0)
          .none
          (.ite (sGroupOp .ptIsZero .v0) .none (.some (.pair .v1 .v0))))
        .none))

theorem cost_senderKeyPtAtomicE {Γ : List (Ty ASig)} (cE : Expr AOps Γ (B 32)) :
    (senderKeyPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) cE).cost ≤ cE.cost + (ℓ / 32 + 1) + 80 := by
  simp only [senderKeyPtAtomicE, Expr.cost, Expr.v0, Expr.v1,
    cost_sPureOp, cost_sCurveOp, cost_sPtDecOp, cost_sGroupOp,
    ReductionDsl.AtomicPureOp.cost, ReductionDsl.AtomicGroupOp.cost]; bound_solve

theorem size_senderKeyPtAtomicE {Γ : List (Ty ASig)} (cE : Expr AOps Γ (B 32)) :
    (senderKeyPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) cE).size ≤ cE.size + 35 := by
  simp only [senderKeyPtAtomicE, Expr.size, Expr.v0, Expr.v1,
    size_sPureOp, ReductionDsl.AtomicPureOp.opSize, size_sCurveOp, size_sPtDecOp, size_sGroupOp]
  bound_solve

theorem eval_senderKeyPtAtomicE {Γ : List (Ty ASig)} (cE : Expr AOps Γ (B 32)) (ρ : Env Γ) :
    (senderKeyPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) cE).eval ρ =
      match CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec (cE.eval ρ) with
      | .error _ => none
      | .ok msg =>
        match decT msg.senderRatchetKey with
        | none => none
        | some T =>
          if T = 0 ∨ encT T ≠ msg.senderRatchetKey then none
          else some (msg.senderRatchetKey, T) := by
  simp only [senderKeyPtAtomicE, Expr.eval, Expr.v0, Expr.v1, Env.get,
    eval_sPureOp, eval_sCurveOp, eval_sPtDecOp, eval_sGroupOp]
  dsimp only [ReductionDsl.atomicCurveCheckOps, ReductionDsl.AtomicPureOp.eval,
    ReductionDsl.AtomicGroupOp.eval]
  cases CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec (cE.eval ρ) with
  | error _ => rfl
  | ok msg =>
    dsimp only [Env.get]
    cases hdec : decT msg.senderRatchetKey with
    | none => simp
    | some T =>
      dsimp only [Env.get]
      by_cases henc : encT T = msg.senderRatchetKey
      · by_cases h0 : T = 0 <;> simp [henc, h0]
      · simp [henc]

@[expose] def prepRecvB0StateAtomicE {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod GhostStT (.prod PK (.prod BV256 BV256)))) :
    Expr AOps Γ (.opt GhostStT) :=
  .letE inpE
    (.letE (sPureOp .ghostStateSplit (.fst .v0))
      (.letE (sGroupOp .rootExpandPrg (.snd (.snd (.snd .v1))))
        (.letE (sSymOp .sessionKeyPairGen (.fst (.snd (.snd .v2))))
          (.caseOpt
            (sSymOp .sessionRootCreateChain
              (.pair (.fst .v1) (.pair (.fst (.snd .v3)) (.snd .v0))))
            .none
            (let parts : Expr AOps _ ghostPartsT := .v3
             let srk : Expr AOps _ PK := .fst (.snd .v4)
             let ck1 : Expr AOps _ BV256 := .snd .v2
             let kpRc : Expr AOps _ (.prod PK BV256) := .v1
             let rk2 : Expr AOps _ BV256 := .fst .v0
             let ck2 : Expr AOps _ BV256 := .snd .v0
             let z32 : Expr AOps _ _ := sPureOp (.u32Lit 0#32) .unit
             let isB := Expr.fst parts
             let ver := Expr.fst (.snd parts)
             let locId := Expr.fst (.snd (.snd parts))
             let remId? := Expr.fst (.snd (.snd (.snd parts)))
             let pend := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd parts))))))
             let pqTail := Expr.snd (.snd (.snd (.snd (.snd (.snd parts)))))
             let pqSt := Expr.snd (.snd (.snd (.snd (.snd pqTail))))
             .some
               (sPureOp .ghostStateJoin
                 (.pair isB
                   (.pair ver
                     (.pair locId
                       (.pair remId?
                         (.pair rk2
                           (.pair z32
                             (.pair pend
                               (.pair (.nat 1)
                                 (.pair (.cons (.nat 1) .nil)
                                   (.pair (.some (.pair kpRc (.pair ck2 z32)))
                                     (.pair
                                       (.cons (.pair srk (.pair (.some (.pair ck1 z32)) .nil)) .nil)
                                       pqSt)))))))))))))))))

theorem cost_prepRecvB0StateAtomicE {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod GhostStT (.prod PK (.prod BV256 BV256)))) :
    (prepRecvB0StateAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) inpE).cost ≤ inpE.cost + 200 := by
  have hb1 : bits 1 = 1 := by decide
  simp only [prepRecvB0StateAtomicE, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    cost_sPureOp, cost_sGroupOp, cost_sSymOp,
    ReductionDsl.AtomicPureOp.cost, ReductionDsl.AtomicSymOp.cost, ReductionDsl.AtomicGroupOp.cost]
  bound_solve

theorem size_prepRecvB0StateAtomicE {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod GhostStT (.prod PK (.prod BV256 BV256)))) :
    (prepRecvB0StateAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) inpE).size ≤ inpE.size + 160 := by
  have hb1 : bits 1 = 1 := by decide
  simp only [prepRecvB0StateAtomicE, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    size_sPureOp, ReductionDsl.AtomicPureOp.opSize, size_sGroupOp, size_sSymOp]; bound_solve

theorem eval_prepRecvB0StateAtomicE {Γ : List (Ty ASig)}
    (inpE : Expr AOps Γ (.prod GhostStT (.prod PK (.prod BV256 BV256)))) (ρ : Env Γ) :
    let (g, (srk, (rc, prk))) := inpE.eval ρ
    (prepRecvB0StateAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) inpE).eval ρ =
      let (rk1, ck1) := (expandPRG C.F).gen prk
      match rootCreateChain C rk1 srk (KeyPair.generate C rc).privateKey with
      | .error _ => none
      | .ok (rk2, ck2) =>
        let sess' : SessionState Bytes :=
          { g.session with
            previousCounter := 0, rootKey := rk2
            receiverChains := [⟨srk, some ⟨ck1, 0⟩, []⟩]
            senderChain := some ⟨KeyPair.generate C rc, ck2⟩ }
        some { g with session := sess', epoch := 1, chainEpochs := [1] } := by
  rcases hinp : inpE.eval ρ with ⟨g, ⟨srk, ⟨rc, prk⟩⟩⟩
  simp only [prepRecvB0StateAtomicE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Env.get, hinp, eval_sPureOp, eval_sGroupOp, eval_sSymOp,
    ReductionDsl.AtomicSymOp.eval, ReductionDsl.AtomicGroupOp.eval]
  dsimp only [ReductionDsl.AtomicPureOp.eval]
  have hpriv : CryptoGames.LibsignalSession.PrivateKey.mk
      (keyToBytesVec32 (bytesToKey32 (KeyPair.generate C rc).privateKey.bytes.toList)) =
      (KeyPair.generate C rc).privateKey := by
    cases (KeyPair.generate C rc).privateKey with | mk bs => simp [keyVec_bytesToKey32_vec]
  have hkp : KeyPair.mk (KeyPair.generate C rc).publicKey
      ⟨keyToBytesVec32 (bytesToKey32 (KeyPair.generate C rc).privateKey.bytes.toList)⟩ =
      KeyPair.generate C rc := by
    cases KeyPair.generate C rc with | mk pub priv => cases priv with | mk bs => simp [keyVec_bytesToKey32_vec]
  rw [hpriv]
  cases hrc : rootCreateChain C ((expandPRG C.F).gen prk).1 srk
      (KeyPair.generate C rc).privateKey with
  | error _ => rfl
  | ok pair =>
    rcases pair with ⟨rk2, ck2⟩
    cases ck2 with
    | mk ck2Key ck2Idx =>
      have hidx : ck2Idx = 0#32 := by unfold rootCreateChain at hrc; split at hrc <;> simp_all
      subst hidx
      dsimp only [Env.get, ReductionDsl.ghostSplitEval, ReductionDsl.ghostJoinEval, Option.map,
        List.take, List.map]
      have hpty : ReductionDsl.boolToParty (ReductionDsl.partyToBool g.party) = g.party := by
        cases g.party <;> rfl
      rw [hpty, hkp]; cases g with | mk _ session _ _ => cases session; rfl

/-- Oracle-ised `receiveSpk` computation over `atomicSessionOps` and `extractPtPrfIface ℓ Pt`. -/
@[expose] def receiveSpkAtomicC {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    Comp AOps PrfI Γ (drRecvAtomicOutT ℓ Pt) :=
  let t0 : Ty ASig := .prod BV256 (.prod GhostStT (.prod (B 32) BV256))
  let Γ₀ : List (Ty ASig) := t0 :: Γ
  let g0 : Expr AOps Γ₀ GhostStT := .fst (.snd .v0)
  let c0 : Expr AOps Γ₀ (B 32) := .fst (.snd (.snd .v0))
  let rc0 : Expr AOps Γ₀ BV256 := .snd (.snd (.snd .v0))
  let parts0 : Expr AOps Γ₀ ghostPartsT := sPureOp .ghostStateSplit g0
  let isBob0 : Expr AOps Γ₀ .bool :=
    .and (.fst parts0)
      (.eqN (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd parts0)))))))) (.nat 0))
  .bind (.ret (.pair sE (.pair gE (.pair cE rcE))))
    (.ite isBob0
      (.caseOpt (senderKeyPtAtomicE c0)
        (.ret .none)
        (.bind
          (Comp.query (I := PrfI) () (sGroupOp .ptDh (.pair (.fst .v1) (.snd .v0))))
          (.caseOpt
            (prepRecvB0StateAtomicE
              (.pair (.fst (.snd .v2)) (.pair (.fst .v1) (.pair (.snd (.snd (.snd .v2))) .v0))))
            (.ret .none)
            (drReceiveAtomicC PrfI
              (.pair .v0 (.pair (.fst (.snd (.snd .v3))) (.snd (.snd (.snd .v3)))))))))
      (drReceiveAtomicC PrfI (.pair g0 (.pair c0 rc0))))

theorem receiveSpkAtomicC_queries {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) sE gE cE rcE).queries (fun _ => 1) (fun _ => 0) = 1 := by
  simp [receiveSpkAtomicC, Comp.queries, drReceiveAtomicC_queries]

private theorem drReceiveAtomicC_size_le {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (.prod GhostStT (.prod (B 32) BV256))) :
    (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' inpE).size ≤ inpE.size + 370000 := by
  let tInp : Ty (e2eSig ℓ) :=
    .prod CryptoVerification.E2E.Costed.GhostStT
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV256)
  let cE2E := drReceiveC (spqrDslHooks ℓ (Pt := Pt) zeroPqxdhPrims C K decT encT)
    (emptyE2EIface I') (Γ := [tInp]) .v0
  have h1 := liftCompEmpty_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := I') cE2E
  have h2 := drReceiveC_spqr_size_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
    (decT := decT) (encT := encT) (emptyE2EIface I')
    (.v0 : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) [tInp] tInp)
  dsimp only [cE2E] at h1; simp only [Expr.size, Expr.v0] at h2
  simp only [drReceiveAtomicC, Comp.size, wk1Comp_size, Expr.v0] at h1 h2 ⊢; bound_solve

theorem receiveSpkAtomicC_size_le {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) sE gE cE rcE).size ≤
      sE.size + gE.size + cE.size + rcE.size + 741000 := by
  rdsl_ub! keeping [senderKeyPtAtomicE, prepRecvB0StateAtomicE, drReceiveAtomicC]
    using [size_senderKeyPtAtomicE, size_prepRecvB0StateAtomicE,
      drReceiveAtomicC_size_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) PrfI, size_sPureOp, size_sGroupOp]

theorem receiveSpkAtomicC_cost_tier1 {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) sE gE cE rcE).cost ≤
      sE.cost + gE.cost + cE.cost + rcE.cost + 5105000 + 9 * (ℓ / 32 + 1) := by
  rdsl_ub! keeping [senderKeyPtAtomicE, prepRecvB0StateAtomicE, drReceiveAtomicC]
    using [cost_senderKeyPtAtomicE, cost_prepRecvB0StateAtomicE,
      drReceiveAtomicC_cost_exact (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) PrfI, cost_sPureOp, cost_sGroupOp]

end ReceiveSpkAtomic

section SpkLeakRed

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt := 0)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "PrfI" => extractPtPrfIface ℓ Pt
local notation "Gs" => GameState (GhostState Bytes) (Plain ℓ) Bytes
local notation "EPlainT" => CryptoVerification.E2E.Costed.PlainT
local notation "EBV512" => CryptoVerification.E2E.Costed.BV512
local notation "EsmRT" => CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT
local notation "PrfComp" => OracleComp (unifSpec + prfSpec Pt (BitVec 256))
local notation "liftE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "liftCC" => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl

@[simp] theorem r_partyToBool_eq_partyEnc (p : Party) :
    ReductionDsl.partyToBool p = partyEnc p := by cases p <;> rfl

@[expose] def spkInitC :
    Comp AOps PrfI [BV256] (.prod .unit (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))) :=
  .bind (Comp.sample (I := PrfI) UniformSamplerTag.bool .unit)
    (.bind (atomicDraw256 (I := PrfI) rfl)
      (.bind (atomicDraw256 (I := PrfI) rfl)
        (.bind (atomicDraw256 (I := PrfI) rfl)
          (.bind
            (Comp.query (I := PrfI) ()
              (sGroupOp .ptDh (.pair .v4 (sGroupOp .ptDh (.pair .v1 (sGroupOp .ptBase .unit))))))
            (.ret
              (.pair .unit
                (.pair (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
                  (.letE
                    (.pair .v4
                      (.pair (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
                        (.pair (sGroupOp .rootExpandPrg .v0) (.pair .v3 (.pair .v2 .v1)))))
                    (wk1Expr (liftE
                      (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))))))))))

local notation:max "SInitC(" l ")" => spkInitC (ℓ := l) (Pt := Pt) C K Dh encPt encT decT idA idB lam

theorem spkInitC_queries :
    (spkInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [spkInitC, atomicDraw256, Comp.queries]

theorem atomicDraw256_size {O0 : Ops (atomicSig ℓ Pt)} {ι : Type}
    {T : OracleSpec ι} {I0 : Iface (atomicSig ℓ Pt) T} (h : I0.smp = atomicSamplers ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} :
    (atomicDraw256 (O := O0) (I := I0) h (Γ := Γ)).size = 2 := by
  rcases I0 with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
  dsimp only at h; subst h; rfl

theorem spkInitC_size_le :
    (spkInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).size ≤ 5500 := by
  have hl := liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)
  have hgs := size_spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
  simp only [spkInitC, size_sGroupOp, atomicDraw256_size, wk1Expr_size,
    Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4] at hl ⊢; bound_solve

theorem smReachBounded_accept {q : ℕ} {gs : Gs} (h : SmReachBounded C K q gs)
    (party : Party) {st' : GhostState Bytes} (hst' : PartyReachInv C K st') (pos : Pos) :
    SmReachBounded C K (q + 1) (gs.accept party st' pos) := by
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := h.lists
  have hreach' : GameReachInv C K (gs.accept party st' pos) := by
    cases party <;> exact ⟨by simp [GameState.accept, GameState.delete, Function.update,
      h.reach.alice, hst'], by simp [GameState.accept, GameState.delete, Function.update,
      h.reach.bob, hst']⟩
  refine ⟨hreach', ⟨?_, ?_, ?_, ?_, by simp only [GameState.accept, GameState.delete]; bound_solve,
    by simp only [GameState.accept, GameState.delete]; bound_solve⟩⟩
  · simp only [GameState.accept, GameState.delete]; exact (List.length_filter_le _ _).trans (by bound_solve)
  · simp only [GameState.accept, GameState.delete]; exact (List.length_filter_le _ _).trans (by bound_solve)
  · simp only [GameState.accept, GameState.delete, dedupComp_filter]
    exact (List.length_filter_le _ _).trans (by bound_solve)
  · simp only [GameState.accept, GameState.delete]; exact (List.length_filter_le _ _).trans (by bound_solve)

@[expose] def spkDlArmC (q : ℕ) :
    Comp AOps PrfI
      [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))]
      (.prod (smRT GhostStT) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))) :=
  .caseSum
    (.letE (.snd .v0)
      (wk1Expr (liftE (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q))))
    (.ret (.pair (.fst .v0) (.pair (.fst .v1) (.snd .v0))))
    (.bind (atomicDraw256 (I := PrfI) rfl)
      (.bind
        (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (.fst .v2) (.fst .v1) (.snd (.snd (.snd .v2))) .v0)
        (.ret
          (.letE (.pair (.snd .v3) (.pair (.snd .v2) .v0))
            (.letE (wk1Expr (liftE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
              (.pair (.fst .v0) (.pair (.fst .v5) (.snd .v0))))))))

theorem spkDlArmC_queries (q : ℕ) :
    (spkDlArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [spkDlArmC, atomicDraw256, receiveSpkAtomicC_queries, Comp.queries]

theorem spkDlArmC_size_le (q : ℕ) :
    (spkDlArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q).size ≤
      753000 + 45 * bits q := by
  rdsl_ub! using [liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam),
    size_dlPreE2EE (Pt := Pt) q, size_dlPostE2EE (Pt := Pt) q,
    receiveSpkAtomicC_size_le, atomicDraw256_size, wk1Expr_size]

@[expose] def spkIjArmC (q qep : ℕ) :
    Comp AOps PrfI
      [.prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32)))]
      (.prod (smRT GhostStT) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))) :=
  .caseSum
    (.letE (.snd .v0)
      (wk1Expr (liftE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1)))))
    (.ret (.pair (.fst .v0) (.pair (.fst .v1) (.snd .v0))))
    (.bind (atomicDraw256 (I := PrfI) rfl)
      (.bind
        (receiveSpkAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (.fst .v2) .v1 (.snd (.snd (.snd .v2))) .v0)
        (.ret
          (.letE (.pair (.snd .v3) .v0)
            (.letE (wk1Expr (liftE (ijPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep)))
              (.pair (.fst .v0) (.pair (.fst .v5) (.snd .v0))))))))

theorem spkIjArmC_queries (q qep : ℕ) :
    (spkIjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [spkIjArmC, atomicDraw256, receiveSpkAtomicC_queries, Comp.queries]

theorem spkIjArmC_size_le (q qep : ℕ) :
    (spkIjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).size ≤
      757000 + 54 * bits q + 9 * bits (qep + 1) := by
  rdsl_ub! using [liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam),
    size_ijPreE2EE (Pt := Pt) q (2 + 1), size_ijPostE2EE (Pt := Pt) q (2 + 1) qep,
    receiveSpkAtomicC_size_le, atomicDraw256_size, wk1Expr_size]

/-- Combined 5-arm `spkOracleImpl` handler over `atomicSessionOps` and `extractPtPrfIface ℓ Pt`. -/
@[expose] def spkStepC (q qep : ℕ) :
    Comp AOps PrfI
      [.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)), smQT]
      (.prod (smRT GhostStT) (.prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ)))) :=
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) PrfI
  let trBody : Comp EOps (coinE2EIface PrfI)
      [.prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.opt EBV512)))] (.prod EsmRT (e2eGsTy ℓ)) :=
    drTrArmC hooks coins q (2 + 1) qep (.fst .v0) (.snd .v0)
  let chBody : Comp EOps (coinE2EIface PrfI)
      [.prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.prod EPlainT (.opt EBV512))))]
      (.prod EsmRT (e2eGsTy ℓ)) :=
    drChArmC hooks coins q (2 + 1) qep (.fst .v0) (.snd .v0)
  let crBody : Comp EOps (coinE2EIface PrfI) [.prod (e2eGsTy ℓ) .bool] (.prod EsmRT (e2eGsTy ℓ)) :=
    drCrArmC q (.fst .v0) (.snd .v0)
  .caseSum .v1
    (.bind (.ret (.pair (.snd .v1) .v0))
      (.bind (wk1Comp (liftCC trBody)) (.ret (.pair (.fst .v0) (.pair (.fst .v3) (.snd .v0))))))
    (.caseSum .v0
      (.bind (.ret (.pair (.snd .v2) .v0))
        (.bind (wk1Comp (liftCC chBody)) (.ret (.pair (.fst .v0) (.pair (.fst .v4) (.snd .v0))))))
      (.caseSum .v0
        (.bind (.ret (.pair (.fst .v3) (.pair (.snd .v3) .v0)))
          (wk1Comp (spkDlArmC C K Dh encPt encT decT lam q)))
        (.caseSum .v0
          (.bind (.ret (.pair (.fst .v4) (.pair (.snd .v4) .v0)))
            (wk1Comp (spkIjArmC C K Dh encPt encT decT lam q qep)))
          (.bind (.ret (.pair (.snd .v4) .v0))
            (.bind (wk1Comp (liftCC crBody))
              (.ret (.pair (.fst .v0) (.pair (.fst .v6) (.snd .v0)))))))))

local notation:max "SStepC(" l ")" => spkStepC (ℓ := l) (Pt := Pt) C K Dh encPt encT decT lam

theorem spkStepC_queries (q qep : ℕ) :
    (spkStepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [spkStepC, wk1Comp_queries, liftCompCoins_queries_zero,
    spkDlArmC_queries, spkIjArmC_queries, Comp.queries]

theorem spkStepC_size_le (q qep : ℕ) :
    (SStepC(ℓ) q qep).size ≤ 1730000 + 153 * bits q + 36 * bits qep + 9 * bits (qep + 1) := by
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) PrfI
  have h512 : ∀ {Γ'}, (coins.draw512 (Γ := Γ')).size ≤ 4 := fun {_} => by change 2 ≤ 4; decide
  rdsl_ub! keeping [liftCompCoins, drTrArmC, drChArmC, drCrArmC, spkDlArmC, spkIjArmC]
    using [liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := PrfI) rfl,
      drTrArmC_spqr_size_le coins h512 q (2 + 1) qep,
      drChArmC_spqr_size_le coins h512 q (2 + 1) qep,
      drCrArmC_size_le (I := coinE2EIface PrfI) (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
        (decT := decT) (encT := encT) q,
      spkDlArmC_size_le, spkIjArmC_size_le, wk1Comp_size]

@[expose] def spkInitImpl (s : BitVec 256) : PrfComp (Unit × Gs) := do
  let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let b ← (liftM ($ᵗ Bool : ProbComp Bool) : PrfComp Bool)
  let ck0 ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : PrfComp (BitVec 256))
  let rest ← (liftM ($ᵗ (BitVec 256 × BitVec 256) : ProbComp (BitVec 256 × BitVec 256)) :
    PrfComp (BitVec 256 × BitVec 256))
  let stA ← initAOracle (Pt := Pt) P Dh ck0 s rest.1 rest.2
  let stB := P.initB ⟨0, ck0, s, rest.1, rest.2⟩
  return ((), { st := fun Q => match Q with | .A => stA | .B => stB, b := b })

private theorem spkInitC_cost_tier1 :
    (spkInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam).cost ≤ 65000 := by
  have hl := liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB) rfl
  have hgs := cost_spkInitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
  simp only [spkInitC, cost_sGroupOp, extractPtPrfIface, atomicPrfIface, atomicSamplers,
    ReductionDsl.unifSamplers, Comp.cost, Expr.cost,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    ReductionDsl.AtomicGroupOp.cost, atomicDraw256_cost, wk1Expr_cost] at hl ⊢; bound_solve

private theorem liftEC_exact {Γ : List (Ty ESig)} {t : Ty ESig} {b : ℕ}
    (e : Expr EOps Γ t) (hb : e.cost ≤ b)
    (hno : SessionCostExactDefs.NoKemKeyGenExpr e = true := by rfl) :
    (liftE e).cost ≤ b :=
  (liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) e hno).trans hb

private theorem liftCC_exact {Γ : List (Ty ESig)} {t : Ty ESig} {b : ℕ}
    (c : Comp EOps (coinE2EIface PrfI) Γ t)
    (hno : SessionCostExactDefs.NoKemKeyGenComp c = true) (hb : c.cost ≤ b) :
    (liftCC c).cost ≤ b :=
  (liftCompCoins_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (I' := PrfI) rfl c hno).trans hb

theorem spkDlArmC_cost_tier1 (q : ℕ) :
    (spkDlArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q).cost ≤
      5107000 + 9 * (ℓ / 32 + 1) + 500 * q := by
  have hpre := liftEC_exact (ℓ := ℓ) C K Dh encPt encT decT lam _ (cost_dlPreE2EE (Pt := Pt) q)
  have hpost := liftEC_exact (ℓ := ℓ) C K Dh encPt encT decT lam _ (cost_dlPostE2EE (Pt := Pt) q)
  rdsl_ub! keeping [liftExpr, receiveSpkAtomicC]
    using [hpre, hpost, receiveSpkAtomicC_cost_tier1, atomicDraw256_cost, wk1Expr_cost]

theorem spkIjArmC_cost_tier1 (q qep : ℕ) :
    (spkIjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).cost ≤
      5107000 + 10 * (ℓ / 32 + 1) + 530 * q + bits (qep + 1) := by
  have hpre := liftEC_exact (ℓ := ℓ) C K Dh encPt encT decT lam _ (cost_ijPreE2EE (Pt := Pt) q (2 + 1))
  have hpost := liftEC_exact (ℓ := ℓ) C K Dh encPt encT decT lam _ (cost_ijPostE2EE (Pt := Pt) q (2 + 1) qep)
  rdsl_ub! keeping [liftExpr, receiveSpkAtomicC]
    using [hpre, hpost, receiveSpkAtomicC_cost_tier1, atomicDraw256_cost, wk1Expr_cost]

private theorem spkStepC_cost_tier1 (q qep : ℕ) :
    (spkStepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).cost ≤
      5110000 + 10 * (ℓ / 32 + 1) + 550 * q + bits qep + bits (qep + 1) := by
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) PrfI
  let tTr : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.opt EBV512)))
  let tCh : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.prod EPlainT (.opt EBV512))))
  let tCr : Ty ESig := .prod (e2eGsTy ℓ) .bool
  have htr := liftCC_exact C K Dh encPt encT decT lam _
    (by dsimp only [hooks, coins]; rw [noKemKeyGenComp_drTrArmC]; rfl)
    (drTrArmC_cost hooks coins q (2 + 1) qep (.fst .v0 : Expr EOps [tTr] (e2eGsTy ℓ)) (.snd .v0))
  have hch := liftCC_exact C K Dh encPt encT decT lam _
    (by dsimp only [hooks, coins]; rw [noKemKeyGenComp_drChArmC]; rfl)
    (drChArmC_cost hooks coins q (2 + 1) qep (.fst .v0 : Expr EOps [tCh] (e2eGsTy ℓ)) (.snd .v0))
  have hcr := liftCC_exact C K Dh encPt encT decT lam _
    (by rw [noKemKeyGenComp_drCrArmC]; rfl)
    (drCrArmC_cost (I := coinE2EIface PrfI) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT)
      (encT := encT) q (.fst .v0 : Expr EOps [tCr] (e2eGsTy ℓ)) (.snd .v0))
  rdsl_ub! keeping [liftCompCoins, spkDlArmC, spkIjArmC]
    using [htr, hch, hcr, spkDlArmC_cost_tier1, spkIjArmC_cost_tier1, wk1Comp_cost]

@[expose] def spkLeakRedReal (ℓ q qep : ℕ) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (extractPtPrfIface ℓ Pt)
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) BV256 .unit .bool .bool where
  σ := .prod BV256 (liftTy (Pt := Pt) (e2eGsTy ℓ))
  init := spkInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
  handle := spkStepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep
  finish := .ret (orE (boolEq (.fst (.snd (.snd .v0))) .v1) (.fst (.snd (.snd (.snd .v0)))))

local notation "SReal" => spkLeakRedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam

/-- Promoted `CostedReduction` witness for `CryptoVerification.E2E.spkLeakRed`. -/
@[expose] def spkLeakRed (ℓ q qep : ℕ) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (extractPtPrfIface ℓ Pt)
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) BV256 .unit .bool .bool :=
  if ℓ < 10 ^ 6 then spkLeakRedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep
  else dummyBoolSessionRed (extractPtPrfIface ℓ Pt) BV256

local notation "SRed" => spkLeakRed (Pt := Pt) C K Dh encPt encT decT idA idB lam

theorem spkLeakRed_totalQueries_le (ℓ q qep : ℕ) :
    (spkLeakRed (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q + 1 := by
  unfold spkLeakRed; split_ifs with hℓ
  · simp only [spkLeakRedReal, CostedReduction.totalQueries, spkInitC_queries,
      spkStepC_queries, Comp.queries]; bound_solve
  · rw [dummyBoolSessionRed_totalQueries]; bound_solve

theorem session_cost_le_spkTier1Budget
    (q qep cInit cFin cStepBase cStepQ cStepQep : ℕ)
    (hInit : cInit ≤ 1000000) (hFin : cFin ≤ 1000000)
    (hBase : cStepBase ≤ 12800000) (hQ : cStepQ ≤ 1024) (hQep : cStepQep ≤ 256) :
    cInit + q * (cStepBase + cStepQ * q + cStepQep * bits qep) + cFin ≤
      spkTier1Budget q qep := by
  have hmfj : CryptoGames.LibsignalSession.maxForwardJumps = 25000 := rfl
  simp only [spkTier1Budget, hmfj]
  have h1 : q * (cStepBase + cStepQ * q + cStepQep * bits qep) ≤
      q * (12800000 + 1024 * q + 256 * bits qep) := by bound_solve
  have h2 : 1000000 + q * (12800000 + 1024 * q + 256 * bits qep) + 1000000 ≤
      2 ^ 10 * (q + 1) ^ 2 + 2 ^ 9 * 25000 * (q + 1) + 2 ^ 8 * (q + 1) * bits qep := by
    have : 2 ^ 10 * (q + 1) ^ 2 + 2 ^ 9 * 25000 * (q + 1) + 2 ^ 8 * (q + 1) * bits qep =
        12801024 + 12802048 * q + 1024 * (q * q) + 256 * bits qep + 256 * (q * bits qep) := by
      nat_ring
    have : q * (12800000 + 1024 * q + 256 * bits qep) =
        12800000 * q + 1024 * (q * q) + 256 * (q * bits qep) := by nat_ring
    bound_solve
  bound_solve

theorem spkTier1Budget_le_ratchetCostBudget (q qep : ℕ) :
    spkTier1Budget q qep ≤ ratchetCostBudget q qep := by
  have hmfj : CryptoGames.LibsignalSession.maxForwardJumps = 25000 := rfl
  unfold spkTier1Budget ratchetCostBudget; rw [hmfj]
  have hq1 : q + 1 ≤ (q + 1) ^ 2 := by nlinarith
  have hqb : (q + 1) * bits qep ≤ (q + 1) ^ 2 * bits qep := by bound_solve
  nlinarith

private theorem spkLeakRed_totalCost_le_tier1 (ℓ q qep : ℕ) {qep' : ℕ} (hqep : qep ≤ qep') :
    (SRed ℓ q qep).totalCost q ≤ spkTier1Budget q qep' := by
  unfold spkLeakRed; split_ifs with hℓ
  · have hinit := spkInitC_cost_tier1 (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
    have hstep := spkStepC_cost_tier1 (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep
    have hb1 : bits qep ≤ bits qep' := bits_mono hqep
    have hb2 : bits (qep + 1) ≤ bits qep' + 1 := (bits_succ_le qep).trans (by bound_solve)
    have hfin : (SReal ℓ q qep).finish.cost ≤ 100 := by
      dsimp only [spkLeakRedReal, orE, boolEq, Comp.cost, Expr.cost, Expr.v0, Expr.v1]; decide
    have htot : (SReal ℓ q qep).totalCost q ≤ 65000 + q * (5430000 + 550 * q + 2 * bits qep') + 100 := by
      dsimp only [CostedReduction.totalCost, extractPtPrfIface, atomicPrfIface, e2eSessionCodec]
      have hhandle : max 1 ((SStepC(ℓ) q qep).cost + 16) ≤ 5430000 + 550 * q + 2 * bits qep' := by
        bound_solve
      change (SInitC(ℓ)).cost + q * max 1 ((SStepC(ℓ) q qep).cost + 16) +
        (SReal ℓ q qep).finish.cost ≤ _
      have hmul : q * max 1 ((SStepC(ℓ) q qep).cost + 16) ≤
          q * (5430000 + 550 * q + 2 * bits qep') := by bound_solve
      bound_solve
    exact htot.trans (session_cost_le_spkTier1Budget q qep' 65000 100 5430000 550 2
      (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hcost : (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (extractPtPrfIface ℓ Pt) BV256).totalCost q = 6 + q * 24 := by
      simp [dummyBoolSessionRed, CostedReduction.totalCost, extractPtPrfIface, atomicPrfIface,
        e2eSessionCodec, Comp.cost, Expr.cost]; bound_solve
    rw [hcost]
    simpa using session_cost_le_spkTier1Budget q qep' 6 0 24 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide)

theorem q_add_eleven_le_spkTier1Budget (q' qep' : ℕ) : q' + 11 ≤ spkTier1Budget q' qep' := by
  have h := session_cost_le_spkTier1Budget q' qep' 100 0 400 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide)
  bound_solve

private theorem spkLeakRed_size_le_budget (ℓ q qep B : ℕ) (hqB : q + 11 ≤ B) (hqep_B : qep + 1 ≤ B) :
    (SRed ℓ q qep).size ≤ reductionSizeBudget + 2 ^ 12 * bits B := by
  unfold spkLeakRed; split_ifs with hℓ
  · have hinit := spkInitC_size_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
    have hstep := spkStepC_size_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep
    have hbq : bits q ≤ bits B := bits_mono (by bound_solve)
    have hbqep : bits qep ≤ bits B := bits_mono (by bound_solve)
    have hbqep1 : bits (qep + 1) ≤ bits B := bits_mono hqep_B
    have hfin : (SReal ℓ q qep).finish.size ≤ 100 := by
      dsimp only [spkLeakRedReal, orE, boolEq, Comp.size, Expr.size, Expr.v0, Expr.v1]; decide
    have hsz : (SReal ℓ q qep).size ≤ 1737000 + 198 * bits B := by
      dsimp only [CostedReduction.size]
      change (SInitC(ℓ)).size + (SStepC(ℓ) q qep).size + (SReal ℓ q qep).finish.size ≤ _
      bound_solve
    exact size_le_budget_of_log_cost (by decide) (by decide) hsz
  · exact (dummyBoolSessionRed_size_le (extractPtPrfIface ℓ Pt) BV256).trans (Nat.le_add_right _ _)

/-- `GRedBounded` for `spkLeakRed` at `spkTier1Budget q qep` under `qep ≤ q + 10`. -/
theorem spkLeakRed_gRedBounded_tier1 (ℓ q qep : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (SRed ℓ q qep) (fun _ => 1) (fun _ => 0) q (q + 1) (spkTier1Budget q qep) :=
  gRedBounded_of_bounds _ (fun _ => 1) (fun _ => 0) q (q + 1) (spkTier1Budget q qep)
    (spkLeakRed_totalCost_le_tier1 C K Dh encPt encT decT idA idB lam ℓ q qep (Nat.le_refl qep))
    (spkLeakRed_size_le_budget C K Dh encPt encT decT idA idB lam ℓ q qep _
      (q_add_eleven_le_spkTier1Budget q qep) (le_trans (by bound_solve) (q_add_eleven_le_spkTier1Budget q qep)))
    (spkLeakRed_totalQueries_le C K Dh encPt encT decT idA idB lam ℓ q qep)
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam) (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam)
    (ReductionDsl.extractPtPrfIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)

end SpkLeakRed
end Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
