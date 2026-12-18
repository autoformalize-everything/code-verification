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
public import Computational.Proofs.E2E.SpkHop2Red -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.StatementSpkModel  -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSimHooks -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSimRecv -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.StartAndExtSmAux -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.ReductionDsl.SM.GameCosted
public import Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs -- proof-setup: allow-public-import
import Computational.Proofs.Tactics.RdslBoundTactic
import ProofLib.Solvers

/-!
# Promoted `CostedReduction` Witnesses for `hop2PrgRedK` and `hop2PrfRedK`

Constructs `CostedReduction` witnesses `hop2PrgRedK` and `hop2PrfRedK` over `atomicSessionOps` and
`e2eSessionCodec` via a shared `Hop2Mode`-parameterized reduction `hop2GameRed`, proving
`GRedBounded` and exact `.eval` agreement with the game-level hybrids across all
`k < spkSwapHybridCount`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs

export Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
  (dlPreE2EE dlPostE2EE ijPreE2EE atomicDraw256_size sCurveOp)

open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs (atomicPrfIface_liftP
  cost_dlPreE2EE cost_dlPostE2EE cost_ijPreE2EE eval_sCurveOp cost_sCurveOp size_sCurveOp)

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface GameCodec Expr Comp CostedReduction
  bits bits_mono reductionSizeBudget handlerImpl
  atomicSig atomicSessionOps atomicSamplers atomicPrfIface
  coinOnlyIface extractPtPrfIface e2eSessionCodec
  BV256 BV512 PtT PK GhostStT PlainT B smQT smRT)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.MACScheme (prfSpec evalQuery)
open CryptoGames.Ratchet (extractPRF expandPRG padOrTruncatePlain)
open CryptoGames.SM (Pos GameState partyEnc posTy posEnc orE isSomeE otherE pGet
  pair_eval some_eval isSomeE_eval otherE_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey KeyPair SessionState
  RatchetState SenderChain GhostState Params SignalMessage
  currentVersion maxReceiverChains maxMessageKeys rootCreateChain)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.SpqrV1Sync.SendTotal (topStateTight_init)
open CryptoVerification.LibsignalSession (GRedBounded)
open CryptoVerification.E2E (Bytes paramsIdsWithSpqr sessionSchemeU
  SpkSwapPrgHybridProg SpkSwapPrfHybridProg
  Hop2Comp Hop2Aux Hop2Upd Hop2Out hop2Unif hop2Lazy
  hop2SendHalf hop2BadAt hop2Commit spkTier1Budget)
open CryptoVerification.E2E.Costed (e2eSig e2eOps E2EPureOp E2ECryptoOp recvResultEnc
  gRedBounded_of_bounds)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp e2eCryptoOp eval_e2ePureOp
  cost_e2ePureOp eval_e2eCryptoOp cost_e2eCryptoOp size_e2ePureOp size_e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (PartyReachInv partyReachInv_receive
  partyReachInv_fixedSpk_initB)
open Computational.Proofs.E2E.Dsl.SmReachInv (SmListBounded SmReachBounded)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkBobE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (privateKey_roundtrip
  encodeSenderChain decodeSenderChain encodeRecvChain decodeRecvChain
  decodeRecvChains_encodeRecvChains boolToParty_partyToBool_eq
  ghostSplitEval_eq_of_le ghostJoinEval_eq_of_le
  gpIsB gpVer gpLocId gpRemId gpPend gpEp gpCEps gpSc gpRcs gpPqSt
  pushEvict5E eval_pushEvict5E cost_pushEvict5E_le)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT drReceiveC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (recvResultRejE recvResultAccE
  smRRecvE eval_recvResultRejE eval_recvResultAccE eval_smRRecvE
  e2eGsTy e2eGsEnc e2eGsSetWin eval_e2eGsSetWin cost_e2eGsSetWin_le
  e2eAcceptE eval_e2eAcceptE cost_e2eAcceptE_le
  e2eTrivialE eval_e2eTrivialE cost_e2eTrivialE_le)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drTrArmC drChArmC drCrArmC
  drTrArmC_cost drChArmC_cost drCrArmC_cost)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest (atomicSessionOps_sizeHonest
  atomicSamplers_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  sessPureOp sessGroupOp sessPtDecOp atomicDraw256 atomicDraw256_eval atomicDraw256_cost
  liftTy liftVal liftEnv liftExpr liftExpr_cost liftExpr_eval
  renExpr renExpr_cost renComp wk1Expr wk1Expr_cost wk1Expr_eval
  wk1Comp wk1Comp_queries wk1Comp_cost emptyE2EIface coinE2EIface coinE2ESamplers
  liftCompEmpty liftCompCoins drRecvAtomicOutT drReceiveAtomicC drReceiveAtomicC_cost
  drReceiveAtomicC_eval_params)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (letE_eval comp_eval_ret
  comp_eval_bind comp_eval_bind_ret comp_eval_ite comp_eval_caseOpt
  liftExpr_size_le liftCompEmpty_size_le liftCompCoins_size_le idKeyPairLitE
  renExpr_size wk1Expr_size wk1Comp_size bits_succ_le
  dummyBoolSessionRed dummyBoolSessionRed_totalQueries)
open Computational.Proofs.Game.PromotedCostedReds.DrSessionSimSize (size_pushEvict5E_le
  drReceiveC_spqr_size_le size_recvResultRejE size_e2eGsSetWin_le size_e2eAcceptE_le
  size_e2eTrivialE_le drTrArmC_spqr_size_le drChArmC_spqr_size_le drCrArmC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs (NoKemKeyGenExpr
  liftExpr_cost_exact liftCompCoins_cost_exact noKemKeyGenComp_drTrArmC
  noKemKeyGenComp_drChArmC noKemKeyGenComp_drCrArmC drReceiveAtomicC_cost_exact)

@[simp] theorem env_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get Var.zero = x := rfl

@[simp] theorem fst_eval {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ (.prod a b)) (ρ : Env Γ) : (Expr.fst e).eval ρ = (e.eval ρ).1 := rfl

@[simp] theorem snd_eval {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ (.prod a b)) (ρ : Env Γ) : (Expr.snd e).eval ρ = (e.eval ρ).2 := rfl

@[simp] theorem env_get_succ {S : Sig} {Γ : List (Ty S)} {t u : Ty S}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (Var.succ v) = ρ.get v := rfl

/-! ## Lifting `coinOnlyIface` into `extractPtPrfIface` -/

section CoinToPrf

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)}

@[expose] def compCoinToPrf : {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp O (coinOnlyIface ℓ Pt) Γ t → Comp O (extractPtPrfIface ℓ Pt) Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (compCoinToPrf c) (compCoinToPrf k)
  | _, _, .sample u e => Comp.sample (I := extractPtPrfIface ℓ Pt) u e
  | _, _, .query q _ => Empty.elim q
  | _, _, .ite b ct cf => .ite b (compCoinToPrf ct) (compCoinToPrf cf)
  | _, _, .caseOpt e cn cs => .caseOpt e (compCoinToPrf cn) (compCoinToPrf cs)
  | _, _, .caseSum e cl cr => .caseSum e (compCoinToPrf cl) (compCoinToPrf cr)
  | _, _, .iter n e body => .iter n e (compCoinToPrf body)
  | _, _, .findM K l p => .findM K l (compCoinToPrf p)
  | _, _, .anyM K l p => .anyM K l (compCoinToPrf p)
  | _, _, .mapM K l f => .mapM K l (compCoinToPrf f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (compCoinToPrf p) mk
  | _, _, .foldM K l z f => .foldM K l z (compCoinToPrf f)

@[simp] theorem cost_compCoinToPrf {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (coinOnlyIface ℓ Pt) Γ t) : (compCoinToPrf c).cost = c.cost := by
  induction c with | query q _ => exact Empty.elim q | _ => simp [compCoinToPrf, Comp.cost, *]

@[simp] theorem size_compCoinToPrf {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (coinOnlyIface ℓ Pt) Γ t) : (compCoinToPrf c).size = c.size := by
  induction c with | query q _ => exact Empty.elim q | _ => simp [compCoinToPrf, Comp.size, *]

@[simp] theorem queries_compCoinToPrf_zero {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O (coinOnlyIface ℓ Pt) Γ t) (wq : Unit → ℕ) :
    (compCoinToPrf c).queries wq (fun _ => 0) = 0 := by
  induction c with | query q _ => exact Empty.elim q | _ => simp [compCoinToPrf, Comp.queries, *]

@[simp] theorem queries_coinOnly_zero {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O (coinOnlyIface ℓ Pt) Γ t) :
    c.queries Empty.elim (fun _ => 0) = 0 := by
  induction c with | query q _ => exact Empty.elim q | _ => simp [Comp.queries, *]

/-- Lift a `CostedReduction` over `coinOnlyIface ℓ Pt` into `extractPtPrfIface ℓ Pt`. -/
@[expose, reducible] def redCoinToPrf {κ : Type} {G : OracleSpec κ}
    {gc : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction O (coinOnlyIface ℓ Pt) G gc rIn aIn aOut out) :
    CostedReduction O (extractPtPrfIface ℓ Pt) G gc rIn aIn aOut out where
  σ := R.σ
  init := compCoinToPrf R.init
  handle := compCoinToPrf R.handle
  finish := compCoinToPrf R.finish

theorem coinOnlyIface_liftP {α : Type} (p : ProbComp α) : (coinOnlyIface ℓ Pt).liftP p = p :=
  SessionProgCommon.liftP_unif_eq_self (coinOnlyIface ℓ Pt) (fun _ => rfl) p

private theorem simulateQ_iterM_l {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂)) {α : Type} (f : α → OracleComp S₁ α) :
    ∀ n a, simulateQ qi (ReductionDsl.iterM f n a) =
      ReductionDsl.iterM (fun x => simulateQ qi (f x)) n a
  | 0, _ => by simp [ReductionDsl.iterM]
  | n + 1, _ => by
    simp only [ReductionDsl.iterM, simulateQ_bind]; exact bind_congr (simulateQ_iterM_l qi f n)

private theorem simulateQ_findML_l {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂)) {α : Type} (p : α → OracleComp S₁ Bool) :
    ∀ l, simulateQ qi (ReductionDsl.findML p l) = ReductionDsl.findML (fun x => simulateQ qi (p x)) l
  | [] => by simp [ReductionDsl.findML]
  | _ :: xs => by
    simp only [ReductionDsl.findML, simulateQ_bind]
    exact bind_congr fun b => by cases b <;> simp [simulateQ_findML_l qi p xs]

private theorem simulateQ_anyML_l {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂)) {α : Type} (p : α → OracleComp S₁ Bool) :
    ∀ l, simulateQ qi (ReductionDsl.anyML p l) = ReductionDsl.anyML (fun x => simulateQ qi (p x)) l
  | [] => by simp [ReductionDsl.anyML]
  | _ :: xs => by
    simp only [ReductionDsl.anyML, simulateQ_bind]
    exact bind_congr fun b => by cases b <;> simp [simulateQ_anyML_l qi p xs]

private theorem simulateQ_mapML_l {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂)) {α β : Type} (f : α → OracleComp S₁ β) :
    ∀ l, simulateQ qi (ReductionDsl.mapML f l) = ReductionDsl.mapML (fun x => simulateQ qi (f x)) l
  | [] => by simp [ReductionDsl.mapML]
  | _ :: xs => by
    simp only [ReductionDsl.mapML, simulateQ_bind, simulateQ_mapML_l qi f xs]
    exact bind_congr fun _ => bind_congr fun _ => simulateQ_pure _ _

private theorem simulateQ_consumeFirstML_l {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂)) {α : Type} (p : α → OracleComp S₁ Bool) (mk : α → α) :
    ∀ l, simulateQ qi (ReductionDsl.consumeFirstML p mk l) =
      ReductionDsl.consumeFirstML (fun x => simulateQ qi (p x)) mk l
  | [] => by simp [ReductionDsl.consumeFirstML]
  | _ :: xs => by
    simp only [ReductionDsl.consumeFirstML, simulateQ_bind]
    refine bind_congr fun b => ?_; cases b with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_consumeFirstML_l qi p mk xs]
      exact bind_congr fun _ => simulateQ_pure _ _

private theorem simulateQ_foldML_l {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂)) {α β : Type} (f : α → β → OracleComp S₁ β) :
    ∀ l b, simulateQ qi (ReductionDsl.foldML f b l) =
      ReductionDsl.foldML (fun x acc => simulateQ qi (f x acc)) b l
  | [], _ => by simp [ReductionDsl.foldML]
  | _ :: xs, _ => by
    simp only [ReductionDsl.foldML, simulateQ_bind]; exact bind_congr (simulateQ_foldML_l qi f xs)

theorem compCoinToPrf_eval_eq_liftM {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (coinOnlyIface ℓ Pt) Γ t) (ρ : Env Γ) :
    (compCoinToPrf c).eval ρ =
      (liftM (c.eval ρ) : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) t.denote) := by
  suffices h : (compCoinToPrf c).eval ρ = (extractPtPrfIface ℓ Pt).liftP (c.eval ρ) from
    h.trans (atomicPrfIface_liftP PtT BV256 2 (atomicSamplers ℓ Pt) (c.eval ρ))
  unfold Iface.liftP
  induction c with
  | ret e => simp [compCoinToPrf, Comp.eval]
  | bind _ _ ihm ihk =>
    simp only [compCoinToPrf, Comp.eval, simulateQ_bind, ← ihm]; exact bind_congr fun x => ihk (.cons x ρ)
  | ite _ _ _ ihth ihel => simp only [compCoinToPrf, Comp.eval]; split <;> [exact ihth ρ; exact ihel ρ]
  | caseOpt e _ _ ihn ihs => simp only [compCoinToPrf, Comp.eval]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr => simp only [compCoinToPrf, Comp.eval]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | sample _ _ => dsimp only [compCoinToPrf, Comp.eval]; rw [coinOnlyIface_liftP]; rfl
  | query q _ => exact Empty.elim q
  | iter _ _ _ ih => simp only [compCoinToPrf, Comp.eval, simulateQ_iterM_l]; congr 1; funext a; exact ih (.cons a ρ)
  | findM _ _ _ ih => simp only [compCoinToPrf, Comp.eval, simulateQ_findML_l]; congr 1; funext x; exact ih (.cons x ρ)
  | anyM _ _ _ ih => simp only [compCoinToPrf, Comp.eval, simulateQ_anyML_l]; congr 1; funext x; exact ih (.cons x ρ)
  | mapM _ _ _ ih => simp only [compCoinToPrf, Comp.eval, simulateQ_mapML_l]; congr 1; funext x; exact ih (.cons x ρ)
  | consumeFirstM _ _ _ _ ih =>
    simp only [compCoinToPrf, Comp.eval, simulateQ_consumeFirstML_l]; congr 1; funext x; exact ih (.cons x ρ)
  | foldM _ _ _ _ ih =>
    simp only [compCoinToPrf, Comp.eval, simulateQ_foldML_l]; congr 1; funext x acc; exact ih (.cons x (.cons acc ρ))

theorem eval_compCoinToPrf (prfImpl : QueryImpl (prfSpec Pt (BitVec 256)) ProbComp)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (coinOnlyIface ℓ Pt) Γ t) (ρ : Env Γ) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + prfImpl) ((compCoinToPrf c).eval ρ) = c.eval ρ := by
  rw [compCoinToPrf_eval_eq_liftM]
  induction (c.eval ρ) using OracleComp.inductionOn with
  | pure _ => simp [← liftComp_eq_liftM]
  | query_bind t mx ih =>
    rw [← liftComp_eq_liftM, liftComp_bind, liftComp_liftM_query, liftM_eq_liftM_liftM,
      OracleQuery.liftM_add_left_query]
    change simulateQ (QueryImpl.ofLift unifSpec ProbComp + prfImpl)
      (liftM ((unifSpec + prfSpec Pt (BitVec 256)).query (.inl t)) >>= fun u => liftM (mx u)) = _
    rw [simulateQ_query_bind]; exact bind_congr ih

private theorem simulateQ_run_redCoinToPrf_impl {κ : Type} {G : OracleSpec κ}
    {gc : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction O (coinOnlyIface ℓ Pt) G gc rIn aIn aOut out)
    (prfImpl : QueryImpl (prfSpec Pt (BitVec 256)) ProbComp)
    {α : Type} (oa : OracleComp (unifSpec + G) α) (st : R.σ.denote) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + prfImpl) ((simulateQ (redCoinToPrf R).impl oa).run st) =
      (simulateQ R.impl oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure _ => simp [simulateQ_pure, StateT.run_pure]
  | query_bind q _ ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, simulateQ_bind]
    cases q with
    | inl n =>
      have hinl : simulateQ (QueryImpl.ofLift unifSpec ProbComp + prfImpl)
          (((redCoinToPrf R).impl (.inl n)).run st) = (R.impl (.inl n)).run st := by
        dsimp only [redCoinToPrf, CostedReduction.impl, handlerImpl,
          StateT.run_lift, extractPtPrfIface, atomicPrfIface, coinOnlyIface]
        simp [map_eq_bind_pure_comp, simulateQ_bind]
      rw [hinl]; exact bind_congr fun p => ih p.1 p.2
    | inr t =>
      dsimp only [redCoinToPrf, CostedReduction.impl, handlerImpl, StateT.run_mk]
      rw [simulateQ_bind, eval_compCoinToPrf prfImpl]; simp only [bind_assoc, pure_bind, simulateQ_pure]
      exact bind_congr fun p => ih (gc.rdec t p.1) p.2

theorem eval_redCoinToPrf {κ : Type} {G : OracleSpec κ}
    {gc : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction O (coinOnlyIface ℓ Pt) G gc rIn aIn aOut out)
    (prfImpl : QueryImpl (prfSpec Pt (BitVec 256)) ProbComp)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    R.eval A x = simulateQ (QueryImpl.ofLift unifSpec ProbComp + prfImpl) ((redCoinToPrf R).eval A x) := by
  dsimp only [CostedReduction.eval, redCoinToPrf]
  rw [simulateQ_bind, eval_compCoinToPrf prfImpl]
  refine bind_congr fun ⟨_, _⟩ => ?_
  rw [simulateQ_bind, simulateQ_run_redCoinToPrf_impl R prfImpl]
  exact bind_congr fun ⟨y, sF⟩ => (eval_compCoinToPrf prfImpl R.finish (.cons sF (.cons y .nil))).symm

theorem compCoinToPrf_renComp {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O (coinOnlyIface ℓ Pt) Γ₁ t) :
    compCoinToPrf (renComp f c) = renComp f (compCoinToPrf c) := by
  induction c generalizing Γ₂ with | query q _ => exact Empty.elim q | _ => simp [compCoinToPrf, renComp, *]

@[simp] theorem compCoinToPrf_wk1Comp {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp O (coinOnlyIface ℓ Pt) [a] b) :
    compCoinToPrf (wk1Comp (Γ := Γ) c) = wk1Comp (compCoinToPrf c) :=
  compCoinToPrf_renComp _ c

end CoinToPrf

/-! ## Game-state initialization and pre/post-check helpers -/

section E2EHelpers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "EBV256" => CryptoVerification.E2E.Costed.BV256
local notation "EGhostStT" => CryptoVerification.E2E.Costed.GhostStT
local notation "EPlainT" => CryptoVerification.E2E.Costed.PlainT
local notation "EB32" => CryptoVerification.E2E.Costed.B 32
local notation "EIdKey" => CryptoVerification.E2E.Costed.IdKey
local notation "EsmRT" => CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT
local notation "Gs" => GameState (GhostState Bytes) (Plain ℓ) Bytes

/-- Input tuple `(b, (x, ((rk1, ck1), (ck0, (alice, pqr)))))` for `hop2InitGsE2EE`. -/
@[expose, reducible] def hop2InitArgT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod .bool (.prod EBV256 (.prod (.prod EBV256 EBV256) (.prod EBV256 (.prod EBV256 EBV256))))

@[expose] def hop2InitAliceE2EE {Γ : List (Ty ESig)}
    (idsE : Expr EOps Γ (.prod EIdKey EIdKey))
    (keysE : Expr EOps Γ (.prod EBV256 (.prod (.prod EBV256 EBV256) (.prod EBV256 (.prod EBV256 EBV256))))) :
    Expr EOps Γ EGhostStT :=
  .letE (.pair idsE keysE)
    (let p0 : Expr EOps _ _ := .v0
     let spkPk := Expr.fst (e2eCryptoOp .sessionKeyPairGen (.fst (.snd p0)))
     let kpA := e2eCryptoOp .sessionKeyPairGen (.fst (.snd (.snd (.snd (.snd p0)))))
     let pqA := e2eCryptoOp .spqrV1InitOp (.pair (.bool true) (.snd (.snd (.snd (.snd (.snd p0))))))
     e2ePureOp .ghostStateJoin
       (.pair (.bool false)
         (.pair (e2ePureOp (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) .unit)
           (.pair (.fst (.fst p0)) (.pair (.some (.snd (.fst p0)))
             (.pair (.fst (.fst (.snd (.snd p0))))
               (.pair (e2ePureOp (.u32Lit 0#32) .unit)
                 (.pair (.bool true) (.pair (.nat 0) (.pair (.cons (.nat 0) .nil)
                   (.pair (.some (.pair kpA (.pair (.snd (.fst (.snd (.snd p0)))) (e2ePureOp (.u32Lit 0#32) .unit))))
                     (.pair (.cons (.pair spkPk (.pair (.some (.pair (.fst (.snd (.snd (.snd p0))))
                       (e2ePureOp (.u32Lit 0#32) .unit))) .nil)) .nil) pqA))))))))))))

@[expose] def hop2InitGsE2EE (idA idB : IdentityKey) : Expr EOps [hop2InitArgT ℓ] (e2eGsTy ℓ) :=
  let keysE : Expr EOps [hop2InitArgT ℓ] (.prod EBV256 (.prod (.prod EBV256 EBV256) (.prod EBV256 (.prod EBV256 EBV256)))) := .snd .v0
  let idsE := idKeyPairLitE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB
  let bobKeysE : Expr EOps [hop2InitArgT ℓ] (.prod EBV256 (.prod (.prod EBV256 EBV256) EBV256)) :=
    .pair (.fst keysE) (.pair (.pair (e2ePureOp (.bv256Lit 0) .unit) (.fst (.snd (.snd keysE))))
      (.snd (.snd (.snd (.snd keysE)))))
  .pair (.pair (hop2InitAliceE2EE idsE keysE) (initFixedSpkBobE idsE bobKeysE))
    (.pair (.fst .v0) (.pair (.bool false) (.pair (.pair (.nat 0) (.nat 0))
      (.pair (.pair (.nat 0) (.nat 0)) (.pair .none (.pair .nil (.pair .nil (.pair .nil
        (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0))) (.pair .nil .nil))))))))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_hop2InitGsE2EE (idA idB : IdentityKey) (b : Bool) (x rk1 ck1 ck0 alice pqr : BitVec 256) :
    (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB).eval
      (.cons (b, (x, ((rk1, ck1), (ck0, (alice, pqr))))) .nil) =
      let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
      let spk := (KeyPair.generate C x).publicKey
      let sendingRatchetKey := KeyPair.generate C alice
      let sess := ((SessionState.new currentVersion idA idB rk1
        (P.spqr.init .a2b pqr)).addReceiverChain spk ⟨ck0, 0⟩).setSenderChain sendingRatchetKey ⟨ck1, 0⟩
      let stA : GhostState Bytes := ⟨.A, sess.setUnacknowledgedPreKeyMessage, 0, [0]⟩
      let stB : GhostState Bytes := P.initB ⟨0, ck0, x, alice, pqr⟩
      e2eGsEnc ({ st := fun Q => match Q with | .A => stA | .B => stB, b := b } : Gs) :=
  SpkLeakRedRInDefs.eval_spkInitGsE2EE (Pt := Pt) idA idB b x rk1 ck1 ck0 alice pqr

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_hop2InitGsE2EE (idA idB : IdentityKey) :
    (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB).cost ≤ 63800 :=
  SpkLeakRedRInDefs.cost_spkInitGsE2EE (Pt := Pt) idA idB

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_hop2InitGsE2EE (idA idB : IdentityKey) :
    (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB).size ≤ 550 :=
  SpkLeakRedRInDefs.size_spkInitGsE2EE (Pt := Pt) idA idB

@[expose] def ijPostHop2E2EE (q Δ qep : ℕ) :
    Expr EOps [.prod (.prod (e2eGsTy ℓ) (.prod .bool EB32)) (drRecvOutT ℓ)] (.prod EsmRT (.prod (e2eGsTy ℓ) .bool)) :=
  .caseOpt (.snd .v0)
    (.pair (smRRecvE (.some recvResultRejE)) (.pair (.fst (.fst .v0)) (.bool false)))
    (let st' : Expr EOps _ EGhostStT := .fst .v0
     let t' : Expr EOps _ .nat := .fst (.snd .v0)
     let i' : Expr EOps _ .nat := .fst (.snd (.snd .v0))
     let m' : Expr EOps _ EPlainT := .snd (.snd (.snd .v0))
     let gs1 : Expr EOps _ (e2eGsTy ℓ) := .fst (.fst .v1)
     let p1 : Expr EOps _ .bool := .fst (.snd (.fst .v1))
     .ite (.lt (.nat (qep + 1)) t')
       (.pair (smRRecvE (.some recvResultRejE)) (.pair gs1 (.bool false)))
       (let posE : Expr EOps _ posTy := .pair (otherE p1) (.pair t' i')
        .ite (e2eTrivialE q Δ gs1 posE)
          (.pair (smRRecvE (.some (recvResultAccE t' i' (.some m'))))
            (.pair (e2eAcceptE q gs1 p1 st' posE) (.bool true)))
          (.pair (smRRecvE (.some recvResultRejE)) (.pair (e2eGsSetWin gs1 (.bool true)) (.bool false)))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_ijPostHop2E2EE (q Δ qep : ℕ) :
    (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ qep).size ≤
      5 * bits q + bits Δ + bits (qep + 1) + 1300 := by
  rdsl_ub! using [size_e2eTrivialE_le (ℓ := ℓ) (O' := EOps) q Δ,
    size_e2eAcceptE_le (ℓ := ℓ) (O' := EOps) q, size_e2eGsSetWin_le (ℓ := ℓ) (O' := EOps),
    size_recvResultRejE (ℓ := ℓ) (O' := EOps)]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_ijPostHop2E2EE (q Δ qep : ℕ)
    (st : Gs) (party : Party) (c : Bytes)
    (out : Option (GhostState Bytes × (ℕ × (ℕ × Plain ℓ)))) (h : SmListBounded q st) :
    (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ qep).eval
      (.cons ((e2eGsEnc st, (partyEnc party, c)), out) .nil) =
      match out with
      | none => ((none, (some (recvResultEnc .rejected), none)), (e2eGsEnc st, false))
      | some (st', (t', (i', m'))) =>
        if qep + 1 < t' then ((none, (some (recvResultEnc .rejected), none)), (e2eGsEnc st, false))
        else
          let pos : Pos := ⟨party.other, t', i'⟩
          if st.trivial Δ pos then
            ((none, (some (recvResultEnc (.accepted t' i' (some m'))), none)),
              (e2eGsEnc (st.accept party st' pos), true))
          else ((none, (some (recvResultEnc .rejected), none)), (e2eGsEnc { st with win := true }, false)) := by
  let tIn : Ty ESig := .prod (.prod (e2eGsTy ℓ) (.prod .bool EB32)) (drRecvOutT ℓ)
  let ρ₁ : Env [tIn] := .cons ((e2eGsEnc st, (partyEnc party, c)), out) .nil
  dsimp only [ijPostHop2E2EE]; rcases out with _ | ⟨st', t', i', m'⟩
  · rfl
  · let tQuad : Ty ESig := .prod EGhostStT (.prod .nat (.prod .nat EPlainT))
    let ρ₂ : Env [tQuad, tIn] := .cons (st', (t', (i', m'))) ρ₁
    let posE : Expr EOps [tQuad, tIn] posTy :=
      .pair (otherE (.fst (.snd (.fst .v1)))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))
    change (if (Expr.lt (.nat (qep + 1)) (.fst (.snd .v0))).eval ρ₂ then _ else _) = _
    rw [show (Expr.lt (.nat (qep + 1)) (.fst (.snd (Expr.v0 (O := EOps))))).eval ρ₂ = decide (qep + 1 < t') from rfl]
    by_cases hqep : qep + 1 < t'
    · simp [hqep, Expr.eval, Expr.v1, eval_smRRecvE, eval_recvResultRejE]
    · simp only [hqep, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpos2 : posE.eval ρ₂ = posEnc ⟨party.other, t', i'⟩ := by
        have ho2 : (otherE (.fst (.snd (.fst (Expr.v1 (O := EOps)))))).eval ρ₂ = partyEnc party.other := by
          rw [otherE_eval]; cases party <;> rfl
        simp only [posE, Expr.eval, ho2]; rfl
      change (if (e2eTrivialE q Δ (.fst (.fst .v1)) posE).eval ρ₂ then _ else _) = _
      rw [eval_e2eTrivialE (O' := EOps) q Δ (.fst (.fst .v1)) posE ρ₂ st ⟨party.other, t', i'⟩ h rfl hpos2]
      by_cases htriv : st.trivial Δ ⟨party.other, t', i'⟩
      · simp only [htriv, ↓reduceIte]
        have hAcc := eval_e2eAcceptE (O' := EOps) q (.fst (.fst .v1)) (.fst (.snd (.fst .v1)))
          (.fst .v0) posE ρ₂ st party ⟨party.other, t', i'⟩ h rfl rfl hpos2
        change ((smRRecvE (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
          (.some (.snd (.snd (.snd .v0))))))).eval ρ₂,
          ((e2eAcceptE q (.fst (.fst .v1)) (.fst (.snd (.fst .v1))) (.fst .v0) posE).eval ρ₂, true)) = _
        simp only [eval_smRRecvE, some_eval, eval_recvResultAccE, hAcc]; rfl
      · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
        have hSetWin := eval_e2eGsSetWin (O' := EOps) (.fst (.fst .v1)) (.bool true) ρ₂ st rfl
        change ((smRRecvE (.some recvResultRejE)).eval ρ₂,
          ((e2eGsSetWin (.fst (.fst .v1)) (.bool true)).eval ρ₂, false)) = _
        simp only [eval_smRRecvE, some_eval, eval_recvResultRejE, hSetWin]; rfl

end E2EHelpers

/-! ## Hop-2 session helpers -/

section E2EHop2SessionHelpers

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "EBV256" => CryptoVerification.E2E.Costed.BV256
local notation "EGhostStT" => CryptoVerification.E2E.Costed.GhostStT
local notation "EPK" => CryptoVerification.E2E.Costed.PK
local notation "EU32" => CryptoVerification.E2E.Costed.U32
local notation "EB32" => CryptoVerification.E2E.Costed.B 32

private theorem findIdx_isNone_eq_not_any {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.findIdx? p).isNone = Bool.not (l.any p)
  | [] => rfl
  | x :: xs => by simp only [List.findIdx?_cons, List.any_cons]; cases p x <;> simp [findIdx_isNone_eq_not_any p xs]

@[expose] def hop2BadAtE2EE :
    Expr EOps [.prod CryptoVerification.E2E.Costed.BV256
      (.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32))] .bool :=
  .letE (.fst (e2eCryptoOp .sessionKeyPairGen (.fst .v0)))
    (.and (Expr.not (gpIsB (e2ePureOp .ghostStateSplit (.fst (.snd .v1)))))
      (.and (.anyB 5 (gpCEps (e2ePureOp .ghostStateSplit (.fst (.snd .v1)))) (.eqN .v0 (.nat 0)))
        (.caseOpt (e2ePureOp .signalMsgParse (.snd (.snd .v1))) (.bool false)
          (e2ePureOp .pkEq (.pair (.fst (.snd (.fst .v0))) .v1)))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_hop2BadAtE2EE :
    (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).cost ≤ (ℓ / 32 + 1) + 220 := by
  have hb0 : bits 0 = 1 := by decide
  simp only [hop2BadAtE2EE, gpIsB, gpCEps, Expr.cost, Expr.v0, Expr.v1,
    cost_e2ePureOp, E2EPureOp.cost, cost_e2eCryptoOp, E2ECryptoOp.cost, hb0]; bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_hop2BadAtE2EE :
    (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).size ≤ 80 := by
  have hb0 : bits 0 = 1 := by decide
  have hb5 : bits 5 = 3 := by decide
  simp only [hop2BadAtE2EE, gpIsB, gpCEps, Expr.size, Expr.v0, Expr.v1,
    size_e2ePureOp, E2EPureOp.opSize, size_e2eCryptoOp, hb0, hb5]; bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_hop2BadAtE2EE {PQC : Type} (P : CryptoGames.LibsignalSession.Params Bytes PQC)
    (hPC : P.C = C) (hcodec : P.codec = protoSignalCodec) (s : BitVec 256) (g : GhostState Bytes) (c : Bytes)
    (hrc : g.session.receiverChains.length ≤ 5) (hce : g.chainEpochs.length ≤ 5) :
    (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).eval (.cons (s, (g, c)) .nil) =
      hop2BadAt P s g c := by
  simp only [hop2BadAtE2EE, hop2BadAt, hPC, hcodec, gpIsB, gpCEps, Expr.eval, Expr.v0, Expr.v1, Env.get,
    eval_e2ePureOp, E2EPureOp.eval, eval_e2eCryptoOp, E2ECryptoOp.eval,
    ghostSplitEval_eq_of_le hrc, List.take_of_length_le hce]
  have hp : Bool.not (CryptoVerification.E2E.Costed.partyToBool g.party) = (g.party == .A) := by cases g.party <;> rfl
  have h0 : g.chainEpochs.any (fun e => decide (e = 0)) = g.chainEpochs.contains 0 := by
    induction g.chainEpochs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.any_cons, List.contains_cons, ih]
      by_cases h : hd = 0
      · subst h; rfl
      · simp [h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
  rw [hp, h0]
  cases SignalMessage.tryFrom protoSignalCodec c <;> simp only [Bool.and_assoc, Bool.and_false]

@[expose] def needsDHE2EE :
    Expr EOps [.prod CryptoVerification.E2E.Costed.GhostStT CryptoVerification.E2E.Costed.PK] .bool :=
  .not (.anyB 5 (gpRcs (e2ePureOp .ghostStateSplit (.fst .v0))) (e2ePureOp .pkEq (.pair (.fst .v0) (.snd .v1))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_needsDHE2EE :
    (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).cost ≤ 120 := by
  simp only [needsDHE2EE, gpRcs, Expr.cost, Expr.v0, Expr.v1, cost_e2ePureOp, E2EPureOp.cost]; bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_needsDHE2EE :
    (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).size ≤ 40 := by
  have hb5 : bits 5 = 3 := by decide
  simp only [needsDHE2EE, gpRcs, Expr.size, Expr.v0, Expr.v1, size_e2ePureOp, E2EPureOp.opSize, hb5]; bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_needsDHE2EE (g : GhostState Bytes) (srk : PublicKey)
    (hrc : g.session.receiverChains.length ≤ 5) :
    (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).eval (.cons (g, srk) .nil) =
      (g.session.receiverChains.findIdx? (·.senderRatchetKey == srk)).isNone := by
  have hlen_map : (g.session.receiverChains.map (encodeRecvChain (ℓ := ℓ))).length ≤ 5 := by simpa using hrc
  simp only [needsDHE2EE, gpRcs, Expr.eval, Expr.v0, Expr.v1, Env.get, eval_e2ePureOp, E2EPureOp.eval,
    ghostSplitEval_eq_of_le hrc, List.take_of_length_le hlen_map, findIdx_isNone_eq_not_any]
  congr 1; induction g.session.receiverChains with | nil => rfl | cons _ _ ih => simp [encodeRecvChain, ih]

@[expose] def hasSenderChainE2EE : Expr EOps [CryptoVerification.E2E.Costed.GhostStT] .bool :=
  isSomeE (gpSc (e2ePureOp .ghostStateSplit .v0))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_hasSenderChainE2EE :
    (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).cost ≤ 80 := by
  simp only [hasSenderChainE2EE, isSomeE, gpSc, Expr.cost, Expr.v0, cost_e2ePureOp, E2EPureOp.cost]; bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_hasSenderChainE2EE :
    (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).size ≤ 30 := by
  simp only [hasSenderChainE2EE, isSomeE, gpSc, Expr.size, Expr.v0, size_e2ePureOp, E2EPureOp.opSize]; bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_hasSenderChainE2EE (g : GhostState Bytes) (hrc : g.session.receiverChains.length ≤ 5) :
    (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).eval (.cons g .nil) =
      g.session.senderChain.isSome := by
  simp only [hasSenderChainE2EE, isSomeE_eval, gpSc, Expr.eval, Expr.v0, Env.get,
    eval_e2ePureOp, E2EPureOp.eval, ghostSplitEval_eq_of_le hrc, Option.isSome_map]

@[expose] def sendHalfRealE2EE :
    Expr EOps [.prod CryptoVerification.E2E.Costed.BV256
      (.prod CryptoVerification.E2E.Costed.PK CryptoVerification.E2E.Costed.BV256)]
      (.opt (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)) :=
  e2eCryptoOp .sessionRootCreateChain
    (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.snd (e2eCryptoOp .sessionKeyPairGen (.snd (.snd .v0))))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_sendHalfRealE2EE :
    (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).cost ≤ 60 := by
  simp only [sendHalfRealE2EE, Expr.cost, Expr.v0, cost_e2eCryptoOp, E2ECryptoOp.cost]; bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_sendHalfRealE2EE :
    (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).size ≤ 25 := by
  simp only [sendHalfRealE2EE, Expr.size, Expr.v0, size_e2eCryptoOp]; bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_sendHalfRealE2EE (rkM : BitVec 256) (srk : PublicKey) (rc : BitVec 256) :
    (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).eval (.cons (rkM, (srk, rc)) .nil) =
      match rootCreateChain C rkM srk (KeyPair.generate C rc).privateKey with
      | .error _ => none | .ok (rk', ck) => some (rk', ck.key) := by
  simp only [sendHalfRealE2EE, Expr.eval, Expr.v0, Env.get, eval_e2eCryptoOp, E2ECryptoOp.eval, privateKey_roundtrip]
  cases rootCreateChain C rkM srk (KeyPair.generate C rc).privateKey <;> rfl

@[expose] def prepHop2DHState (C : Crypto) (g : GhostState Bytes) (sc : SenderChain)
    (srk : PublicKey) (rc rk2 ckR ckS : BitVec 256) : GhostState Bytes :=
  let cur := sc.chainKey.index
  let sess' : SessionState Bytes :=
    { g.session with
      previousCounter := if cur = 0 then 0 else cur - 1
      rootKey := rk2
      receiverChains := RatchetState.evictReceiverChains
        (g.session.receiverChains ++ [⟨srk, some ⟨ckR, 0⟩, []⟩])
      senderChain := some ⟨KeyPair.generate C rc, ⟨ckS, 0⟩⟩ }
  { g with
    session := sess'
    epoch := g.epoch + 1
    chainEpochs := (g.chainEpochs ++ [g.epoch + 1]).drop ((g.chainEpochs.length + 1) - 5) }

@[expose] def prepHop2DHStateE2EE :
    Expr EOps [.prod EGhostStT (.prod EPK (.prod EBV256 (.prod EBV256 (.prod EBV256 EBV256))))] (.opt EGhostStT) :=
  let tIn : Ty ESig := .prod EGhostStT (.prod EPK (.prod EBV256 (.prod EBV256 (.prod EBV256 EBV256))))
  let Γ2 : List (Ty ESig) := [CryptoVerification.E2E.Costed.drSenderChainT, CryptoVerification.E2E.Costed.ghostPartsT, tIn]
  .letE (e2ePureOp .ghostStateSplit (.fst .v0))
    (.caseOpt (gpSc .v0) .none
      (let sc : Expr EOps Γ2 CryptoVerification.E2E.Costed.drSenderChainT := .v0
       let parts : Expr EOps Γ2 CryptoVerification.E2E.Costed.ghostPartsT := .v1
       let inp : Expr EOps Γ2 tIn := .v2
       let cur : Expr EOps Γ2 EU32 := .snd (.snd sc)
       let z32 : Expr EOps Γ2 EU32 := e2ePureOp (.u32Lit 0#32) .unit
       let o32 : Expr EOps Γ2 EU32 := e2ePureOp (.u32Lit 1#32) .unit
       let prevCtr' : Expr EOps Γ2 EU32 :=
         .ite (e2ePureOp .u32Eq (.pair cur z32)) z32 (e2ePureOp .u32Sub (.pair cur o32))
       let newKp := e2eCryptoOp .sessionKeyPairGen (.fst (.snd (.snd inp)))
       let newRc : Expr EOps Γ2 CryptoVerification.E2E.Costed.drRecvChainT :=
         .pair (.fst (.snd inp)) (.pair (.some (.pair (.fst (.snd (.snd (.snd (.snd inp))))) z32)) .nil)
       let ep1 : Expr EOps Γ2 .nat := .add (gpEp parts) (.nat 1)
       .some (e2ePureOp .ghostStateJoin
         (Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk (gpIsB parts) (gpVer parts)
           (gpLocId parts) (gpRemId parts) (.fst (.snd (.snd (.snd inp)))) prevCtr' (gpPend parts) ep1
           (pushEvict5E (gpCEps parts) ep1)
           (.some (.pair newKp (.pair (.snd (.snd (.snd (.snd (.snd inp))))) z32)))
           (pushEvict5E (gpRcs parts) newRc) (gpPqSt parts)))))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem cost_prepHop2DHStateE2EE :
    (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).cost ≤ 600 := by
  rdsl_ub [prepHop2DHStateE2EE, Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk,
    gpIsB, gpVer, gpLocId, gpRemId, gpPend, gpEp, gpCEps, gpSc, gpRcs, gpPqSt,
    E2EPureOp.cost, E2ECryptoOp.cost]
    using [cost_pushEvict5E_le (O' := EOps),
      cost_e2ePureOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT),
      cost_e2eCryptoOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem size_prepHop2DHStateE2EE :
    (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).size ≤ 400 := by
  rdsl_ub [prepHop2DHStateE2EE, Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk,
    gpIsB, gpVer, gpLocId, gpRemId, gpPend, gpEp, gpCEps, gpSc, gpRcs, gpPqSt, E2EPureOp.opSize]
    using [size_pushEvict5E_le (ℓ := ℓ) (O' := EOps),
      size_e2ePureOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT),
      size_e2eCryptoOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem eval_prepHop2DHStateE2EE (g : GhostState Bytes)
    (srk : PublicKey) (rc rk2 ckR ckS : BitVec 256) (hg : PartyReachInv C K g) :
    (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)).eval
      (.cons (g, (srk, (rc, (rk2, (ckR, ckS))))) .nil) =
      g.session.senderChain.map (fun sc => prepHop2DHState C g sc srk rc rk2 ckR ckS) := by
  have hrc5 := hg.receiverChains_le; have hce5 : g.chainEpochs.length ≤ 5 := hg.aligned ▸ hrc5
  have hmap5 : (g.session.receiverChains.map (encodeRecvChain (ℓ := ℓ))).length ≤ 5 := by
    rw [List.length_map]; exact hrc5
  let tIn : Ty ESig := .prod EGhostStT (.prod EPK (.prod EBV256 (.prod EBV256 (.prod EBV256 EBV256))))
  let ρ0 : Env [tIn] := .cons (g, (srk, (rc, (rk2, (ckR, ckS))))) .nil
  let partsVal := CryptoVerification.E2E.Costed.ghostSplitEval (ℓ := ℓ) g
  unfold prepHop2DHStateE2EE; rw [letE_eval]
  rw [show (e2ePureOp (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
      .ghostStateSplit (.fst .v0)).eval ρ0 = partsVal from rfl]
  dsimp only [Expr.eval]
  rw [show (gpSc (Expr.v0 (O := EOps))).eval (.cons partsVal ρ0) =
      g.session.senderChain.map (encodeSenderChain (ℓ := ℓ)) by
    simp [gpSc, partsVal, ghostSplitEval_eq_of_le hrc5, Expr.eval, Expr.v0]]
  cases hscOpt : g.session.senderChain with
  | none => rfl
  | some sc =>
    simp only [Option.map_some]
    let ρ2 : Env [CryptoVerification.E2E.Costed.drSenderChainT, CryptoVerification.E2E.Costed.ghostPartsT, tIn] :=
      .cons (encodeSenderChain (ℓ := ℓ) sc) (.cons partsVal ρ0)
    have hgpRcs : (gpRcs (Expr.v1 (O := EOps))).eval ρ2 = g.session.receiverChains.map (encodeRecvChain (ℓ := ℓ)) := by
      simp only [gpRcs, ρ2, partsVal, ghostSplitEval_eq_of_le hrc5, Expr.eval, Expr.v1, Env.get]
    have hgpCEps : (gpCEps (Expr.v1 (O := EOps))).eval ρ2 = g.chainEpochs := by
      simp only [gpCEps, ρ2, partsVal, ghostSplitEval_eq_of_le hrc5, Expr.eval, Expr.v1, Env.get]
    let newRcE : Expr EOps [CryptoVerification.E2E.Costed.drSenderChainT,
        CryptoVerification.E2E.Costed.ghostPartsT, tIn] CryptoVerification.E2E.Costed.drRecvChainT :=
      .pair (.fst (.snd .v2)) (.pair (.some (.pair (.fst (.snd (.snd (.snd (.snd .v2)))))
        (e2ePureOp (.u32Lit 0#32) .unit))) .nil)
    set rcsList := (g.session.receiverChains.map (encodeRecvChain (ℓ := ℓ)) ++
      [(srk, (some (ckR, 0#32), ([] : List (BitVec 256 × BitVec 32))))]).drop
      ((g.session.receiverChains.length + 1) - 5)
    have hrcs_eq : (pushEvict5E (gpRcs (Expr.v1 (O := EOps))) newRcE).eval ρ2 = rcsList := by
      rw [eval_pushEvict5E _ _ ρ2 (by rw [hgpRcs]; exact hmap5), hgpRcs, List.length_map]; rfl
    have hceps_eq : (pushEvict5E (gpCEps (Expr.v1 (O := EOps))) (.add (gpEp .v1) (.nat 1))).eval ρ2 =
        (g.chainEpochs ++ [g.epoch + 1]).drop ((g.chainEpochs.length + 1) - 5) := by
      rw [eval_pushEvict5E _ _ ρ2 (by rw [hgpCEps]; exact hce5), hgpCEps]
      simp only [gpEp, ρ2, partsVal, ghostSplitEval_eq_of_le hrc5, Expr.eval, Expr.v1, Env.get]
    have hrcs_len : rcsList.length ≤ 5 := by
      simp only [rcsList, List.length_drop, List.length_append, List.length_map, List.length_singleton]; bound_solve
    have hrcs_dec : rcsList.map decodeRecvChain =
        RatchetState.evictReceiverChains (g.session.receiverChains ++ [⟨srk, some ⟨ckR, 0⟩, []⟩]) := by
      have hseed : ∀ ch ∈ RatchetState.evictReceiverChains (g.session.receiverChains ++ [⟨srk, some ⟨ckR, 0⟩, []⟩]),
          ∀ mk ∈ ch.messageKeys, mk.seed.length = 32 := fun ch hch mk hmk => by
        rcases List.mem_append.mp (List.mem_of_mem_drop hch) with h0 | h1
        · exact hg.messageKeySeed_eq ch h0 mk hmk
        · simp only [List.mem_singleton] at h1; subst h1; simp at hmk
      simp only [RatchetState.evictReceiverChains, maxReceiverChains, List.length_append, List.length_singleton] at hseed
      dsimp only [rcsList, RatchetState.evictReceiverChains, maxReceiverChains]
      rw [show (srk, (some (ckR, 0#32), ([] : List (BitVec 256 × BitVec 32)))) =
          encodeRecvChain (ℓ := ℓ) ⟨srk, some ⟨ckR, 0⟩, []⟩ from rfl,
        ← List.map_singleton (f := encodeRecvChain (ℓ := ℓ)), ← List.map_append, ← List.map_drop,
        List.length_append, List.length_singleton]
      exact decodeRecvChains_encodeRecvChains _ hseed
    congr 1; change (e2ePureOp .ghostStateJoin _).eval ρ2 = _
    rw [eval_e2ePureOp]; dsimp only [E2EPureOp.eval, Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk]
    simp only [pair_eval]
    rw [show (Expr.pair (.fst (.snd .v2)) (.pair (.some (.pair (.fst (.snd (.snd (.snd (.snd .v2)))))
        (e2ePureOp (.u32Lit 0#32) .unit))) .nil)) = newRcE from rfl, hrcs_eq, hceps_eq]
    simp only [gpIsB, gpVer, gpLocId, gpRemId, gpEp, gpPend, gpPqSt, ρ2, ρ0, partsVal,
      Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ, encodeSenderChain,
      ghostSplitEval_eq_of_le hrc5, eval_e2ePureOp, E2EPureOp.eval, eval_e2eCryptoOp, E2ECryptoOp.eval]
    rw [ghostJoinEval_eq_of_le _ _ _ _ _ _ _ _ _ _ _ _ hrcs_len]
    simp only [boolToParty_partyToBool_eq, Option.map_some, decodeSenderChain,
      privateKey_roundtrip, hrcs_dec, beq_iff_eq, prepHop2DHState]
    rcases g with ⟨_, ⟨⟩, _, _⟩; cases KeyPair.generate C rc; rfl

theorem partyReachInv_prepHop2DHState (g : GhostState Bytes) (sc : SenderChain)
    (srk : PublicKey) (rc rk2 ckR ckS : BitVec 256) (hg : PartyReachInv C K g) :
    PartyReachInv C K (prepHop2DHState C g sc srk rc rk2 ckR ckS) where
  topTight := hg.topTight
  receiverChains_le := by
    simp only [prepHop2DHState, RatchetState.evictReceiverChains, maxReceiverChains,
      List.length_drop, List.length_append, List.length_singleton]; bound_solve
  messageKeys_le ch hch := by
    rcases List.mem_append.mp (List.mem_of_mem_drop hch) with h0 | h1
    · exact hg.messageKeys_le ch h0
    · simp only [List.mem_singleton] at h1; subst h1; simp
  messageKeySeed_eq ch hch mk hmk := by
    rcases List.mem_append.mp (List.mem_of_mem_drop hch) with h0 | h1
    · exact hg.messageKeySeed_eq ch h0 mk hmk
    · simp only [List.mem_singleton] at h1; subst h1; simp at hmk
  aligned := by
    simp only [prepHop2DHState, RatchetState.evictReceiverChains, maxReceiverChains,
      List.length_drop, List.length_append, List.length_singleton, hg.aligned]

private theorem findIdx_eq_false_of_isNone {α : Type} {p : α → Bool} {l : List α}
    (h : (l.findIdx? p).isNone = true) : ∀ a ∈ l, p a = false := by
  induction l with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    simp only [List.findIdx?_cons] at h
    cases hp : p hd
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.isNone_map] at h
      intro a ha; rcases List.mem_cons.mp ha with rfl | htl; exact hp; exact ih h a htl
    · simp [hp] at h

private theorem findIdx_append_singleton_of_forall_false {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), (∀ a ∈ l, p a = false) → p x = true → (l ++ [x]).findIdx? p = some l.length
  | [], _, _, hx => by simp [hx]
  | hd :: tl, x, hall, hx => by
    simp [List.findIdx?_cons, hall hd List.mem_cons_self,
      findIdx_append_singleton_of_forall_false p tl x (fun a ha => hall a (List.mem_cons_of_mem _ ha)) hx]

private theorem getD_append_singleton_length : ∀ (l : List ℕ) (x d : ℕ), (l ++ [x]).getD l.length d = x
  | [], _, _ => rfl
  | _ :: tl, x, d => getD_append_singleton_length tl x d

theorem params_receive_prepHop2DHState (idA idB : IdentityKey)
    (g : GhostState Bytes) (sc : SenderChain) (c : Bytes) (msg : SignalMessage)
    (rc rk2 ckR ckS : BitVec 256) (hg : PartyReachInv C K g)
    (htry : SignalMessage.tryFrom protoSignalCodec c = .ok msg)
    (hnone : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    let g' := prepHop2DHState C g sc msg.senderRatchetKey rc rk2 ckR ckS
    ((P.receive g' c rc).map fun (g1, t1, idx1, pt) => (g1, t1, idx1, padOrTruncatePlain ℓ pt)) =
      (match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g'.session with
       | (.error _, _) => none
       | (.ok m, s_out) =>
         let epochs := (g.chainEpochs ++ [g.epoch + 1]).drop ((g.chainEpochs.length + 1) - s_out.receiverChains.length)
         some ({ g with session := s_out, epoch := g.epoch + 1, chainEpochs := epochs },
           g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m)) ∧
    (∀ g1 t1 idx1 pt, P.receive g' c rc = some (g1, t1, idx1, pt) → PartyReachInv C K g1) := by
  dsimp only
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  set g' := prepHop2DHState C g sc msg.senderRatchetKey rc rk2 ckR ckS
  have hg' : PartyReachInv C K g' := partyReachInv_prepHop2DHState g sc msg.senderRatchetKey rc rk2 ckR ckS hg
  refine ⟨?_, fun g1 t1 idx1 pt hrec => partyReachInv_receive C K rfl rfl hg' hrec⟩
  have hraw_eq : P.receive g' c rc =
      match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g'.session with
      | (.error _, _) => none
      | (.ok m, s_out) =>
        some ({ g' with
            session := s_out
            chainEpochs := g'.chainEpochs.drop (g'.chainEpochs.length - s_out.receiverChains.length) },
          g.epoch + 1, msg.counter.toNat + 1, m) := by
    unfold Params.receive
    rw [show P.codec = protoSignalCodec from rfl, htry, show g'.party = g.party from rfl]; dsimp only
    rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g'.session with
      ⟨_ | m, s_out⟩
    · rfl
    · dsimp only; let d := (g.session.receiverChains.length + 1) - 5; have hal0 := hg.aligned
      have hrc_eq : g'.session.receiverChains =
          (g.session.receiverChains.drop d) ++ [⟨msg.senderRatchetKey, some ⟨ckR, 0⟩, []⟩] := by
        simp only [g', prepHop2DHState, RatchetState.evictReceiverChains, maxReceiverChains,
          List.length_append, List.length_singleton]
        exact List.drop_append_of_le_length (by bound_solve)
      have hce_eq : g'.chainEpochs = (g.chainEpochs.drop d) ++ [g.epoch + 1] := by
        simp only [g', prepHop2DHState]
        rw [List.drop_append_of_le_length (by bound_solve)]; dsimp only [d]; rw [hg.aligned]
      have hfind : g'.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) =
          some (g.session.receiverChains.drop d).length := by
        rw [hrc_eq]
        exact findIdx_append_singleton_of_forall_false _ _ _
          (fun ch hch => findIdx_eq_false_of_isNone hnone ch (List.mem_of_mem_drop hch)) (by simp)
      rw [hfind]; dsimp only
      rw [show (g.session.receiverChains.drop d).length = (g.chainEpochs.drop d).length by simp [hg.aligned],
        hce_eq, getD_append_singleton_length]
  cases hdec : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g'.session with
  | mk res s_out =>
    rw [hdec] at hraw_eq; cases res with
    | error _ => simp [hraw_eq]
    | ok m =>
      dsimp only at hraw_eq ⊢
      have hal := (partyReachInv_receive C K rfl rfl hg' hraw_eq).aligned
      have hle_len : s_out.receiverChains.length ≤ g'.chainEpochs.length := by rw [List.length_drop] at hal; bound_solve
      have hdrop : g'.chainEpochs.drop (g'.chainEpochs.length - s_out.receiverChains.length) =
          (g.chainEpochs ++ [g.epoch + 1]).drop ((g.chainEpochs.length + 1) - s_out.receiverChains.length) := by
        dsimp only [g', prepHop2DHState]; rw [List.drop_drop]; congr 1
        simp only [g', prepHop2DHState, List.length_drop, List.length_append, List.length_singleton] at hle_len ⊢
        bound_solve
      rw [hraw_eq, Option.map_some, hdrop]; rfl

end E2EHop2SessionHelpers

/-! ## Atomic Hop-2 hooked receive -/

section Hop2AtomicOps

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "liftE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "Gs" => GameState (GhostState Bytes) (Plain ℓ) Bytes

@[expose] def sPureOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicPureOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) : Expr AOps Γ (o.cod ℓ Pt) :=
  sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a

@[expose] def sGroupOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicGroupOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) : Expr AOps Γ (o.cod ℓ Pt) :=
  sessGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a

omit [SampleableType Pt] in
@[simp] theorem eval_sPureOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicPureOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) (ρ : Env Γ) :
    (sPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a).eval ρ =
      o.eval ℓ Pt (a.eval ρ) := rfl

omit [SampleableType Pt] in
@[simp] theorem cost_sPureOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicPureOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    (sPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a).cost =
      a.cost + o.cost ℓ := rfl

omit [SampleableType Pt] in
@[simp] theorem size_sPureOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicPureOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    (sPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a).size =
      a.size + o.opSize + 1 := rfl

omit [SampleableType Pt] in
@[simp] theorem eval_sGroupOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicGroupOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) (ρ : Env Γ) :
    (sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a).eval ρ =
      o.eval ℓ Pt C Dh encPt lam (a.eval ρ) := rfl

omit [SampleableType Pt] in
@[simp] theorem cost_sGroupOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicGroupOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    (sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a).cost =
      a.cost + o.cost := rfl

omit [SampleableType Pt] in
@[simp] theorem size_sGroupOp {Γ : List (Ty ASig)} (o : ReductionDsl.AtomicGroupOp)
    (a : Expr AOps Γ (o.dom ℓ Pt)) :
    (sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o a).size =
      a.size + 1 := rfl

@[expose] def sPtDecOp {Γ : List (Ty ASig)}
    (a : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt))) : Expr AOps Γ (.opt (PtT (ℓ := ℓ) (Pt := Pt))) :=
  sessPtDecOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) .ptDecPk a

omit [SampleableType Pt] in
@[simp] theorem eval_sPtDecOp {Γ : List (Ty ASig)}
    (a : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ) :
    (sPtDecOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) a).eval ρ = decT (a.eval ρ) := rfl

omit [SampleableType Pt] in
@[simp] theorem cost_sPtDecOp {Γ : List (Ty ASig)}
    (a : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt))) :
    (sPtDecOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) a).cost = a.cost + 8 := rfl

omit [SampleableType Pt] in
@[simp] theorem size_sPtDecOp {Γ : List (Ty ASig)}
    (a : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt))) :
    (sPtDecOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) a).size = a.size + 1 := rfl

@[expose] def drawBoolCoin {Γ : List (Ty ASig)} : Comp AOps (coinOnlyIface ℓ Pt) Γ .bool :=
  Comp.sample (I := coinOnlyIface ℓ Pt) .bool .unit

@[expose] def draw256Coin {Γ : List (Ty ASig)} : Comp AOps (coinOnlyIface ℓ Pt) Γ BV256 :=
  atomicDraw256 (O := AOps) (I := coinOnlyIface ℓ Pt) rfl

@[simp] theorem drawBoolCoin_cost {Γ : List (Ty ASig)} :
    (drawBoolCoin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).cost = 2 := rfl

@[simp] theorem draw256Coin_cost {Γ : List (Ty ASig)} :
    (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).cost = 2 :=
  atomicDraw256_cost rfl

@[simp] theorem drawBoolCoin_size {Γ : List (Ty ASig)} :
    (drawBoolCoin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).size = 2 := rfl

@[simp] theorem draw256Coin_size {Γ : List (Ty ASig)} :
    (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)).size = 2 := rfl

@[simp] theorem drawBoolCoin_eval {Γ : List (Ty ASig)} (ρ : Env Γ) :
    (drawBoolCoin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)).eval ρ = ($ᵗ Bool : ProbComp Bool) :=
  coinOnlyIface_liftP ($ᵗ Bool)

@[simp] theorem draw256Coin_eval {Γ : List (Ty ASig)} (ρ : Env Γ) :
    (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)).eval ρ =
      ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) := by
  rw [draw256Coin, atomicDraw256_eval rfl]; exact coinOnlyIface_liftP ($ᵗ (BitVec 256))

/-- Parameterization of the Hop-2 AST over coin-only PRG, lifted PRG, and PRF oracle modes. -/
structure Hop2Mode {ι : Type} {T : OracleSpec ι} (I : Iface ASig T) where
  embedCoin : ∀ {Γ : List (Ty ASig)} {t : Ty ASig},
    Comp AOps (coinOnlyIface ℓ Pt) Γ t → Comp AOps I Γ t
  stepC : ∀ {Γ : List (Ty ASig)}, Expr AOps Γ BV256 → Expr AOps Γ PtT → Comp AOps I Γ BV256
  wq : I.Tag → ℕ
  qStep : ℕ
  embedCoin_cost : ∀ {Γ t} (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t), (embedCoin c).cost = c.cost
  embedCoin_size : ∀ {Γ t} (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t), (embedCoin c).size = c.size
  embedCoin_queries : ∀ {Γ t} (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t),
    (embedCoin c).queries wq (fun _ => 0) = 0
  stepC_cost : ∀ {Γ} (c1E : Expr AOps Γ BV256) (qE : Expr AOps Γ PtT),
    (stepC c1E qE).cost ≤ c1E.cost + qE.cost + 12
  stepC_size : ∀ {Γ} (c1E : Expr AOps Γ BV256) (qE : Expr AOps Γ PtT),
    (stepC c1E qE).size ≤ c1E.size + qE.size + 4
  stepC_queries : ∀ {Γ} (c1E : Expr AOps Γ BV256) (qE : Expr AOps Γ PtT),
    (stepC c1E qE).queries wq (fun _ => 0) ≤ qStep

local notation "HMode" => Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

@[expose] def prgCoinMode : HMode (coinOnlyIface ℓ Pt) where
  embedCoin c := c
  stepC c1E qE := .ret (sGroupOp .extractPrfTag (.pair c1E qE))
  wq := Empty.elim
  qStep := 0
  embedCoin_cost _ := rfl
  embedCoin_size _ := rfl
  embedCoin_queries c := queries_coinOnly_zero c
  stepC_cost c1E qE := by simp only [Comp.cost, cost_sGroupOp, ReductionDsl.AtomicGroupOp.cost, Expr.cost]; bound_solve
  stepC_size c1E qE := by simp only [Comp.size, size_sGroupOp, Expr.size]; bound_solve
  stepC_queries _ _ := le_rfl

@[expose] def prgLiftedMode : HMode (extractPtPrfIface ℓ Pt) where
  embedCoin c := compCoinToPrf c
  stepC c1E qE := .ret (sGroupOp .extractPrfTag (.pair c1E qE))
  wq _ := 1
  qStep := 0
  embedCoin_cost c := cost_compCoinToPrf c
  embedCoin_size c := size_compCoinToPrf c
  embedCoin_queries c := queries_compCoinToPrf_zero c (fun _ => 1)
  stepC_cost c1E qE := by simp only [Comp.cost, cost_sGroupOp, ReductionDsl.AtomicGroupOp.cost, Expr.cost]; bound_solve
  stepC_size c1E qE := by simp only [Comp.size, size_sGroupOp, Expr.size]; bound_solve
  stepC_queries _ _ := le_rfl

@[expose] def prfOracleMode : HMode (extractPtPrfIface ℓ Pt) where
  embedCoin c := compCoinToPrf c
  stepC _ qE := Comp.query (I := extractPtPrfIface ℓ Pt) () qE
  wq _ := 1
  qStep := 1
  embedCoin_cost c := cost_compCoinToPrf c
  embedCoin_size c := size_compCoinToPrf c
  embedCoin_queries c := queries_compCoinToPrf_zero c (fun _ => 1)
  stepC_cost c1E qE := by simp only [Comp.cost, extractPtPrfIface, atomicPrfIface]; bound_solve
  stepC_size c1E qE := by simp only [Comp.size]; bound_solve
  stepC_queries _ _ := le_rfl

@[expose, reducible] def hop2EntryTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.prod .nat PtT) BV256

/-- Encoded `Hop2Aux Pt` tuple `(lazy, (made, ((idxA, idxB), ((coinsA, coinsB), bad))))`. -/
@[expose, reducible] def hop2AuxTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.list (hop2EntryTy ℓ Pt))
    (.prod (.list (hop2EntryTy ℓ Pt))
      (.prod (.prod (.opt .nat) (.opt .nat))
        (.prod (.prod BV256 BV256) .bool)))

@[expose, reducible] def hop2ChallTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod BV256 BV256

@[expose, reducible] def hop2UpdTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt .nat) (.prod BV256 (.opt (hop2EntryTy ℓ Pt)))

@[expose, reducible] def hop2OutTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .opt (.prod (.prod GhostStT (.prod .nat (.prod .nat PlainT))) (.opt (hop2UpdTy ℓ Pt)))

@[expose, reducible] def hop2RecvResTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (hop2OutTy ℓ Pt) (hop2AuxTy ℓ Pt)

@[expose, reducible] def hop2SendHalfResTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .opt (.prod (.opt .nat) (.prod BV256 (.prod BV256 (.opt (hop2EntryTy ℓ Pt)))))

/-- Encoded reduction state `(s, (gs, (aux, chall)))`. -/
@[expose, reducible] def hop2FullStTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod BV256 (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod (hop2AuxTy ℓ Pt) (hop2ChallTy ℓ Pt)))

@[expose] def hop2AuxEnc (aux : Hop2Aux Pt) : (hop2AuxTy ℓ Pt).denote :=
  (aux.lazy, (aux.made, ((aux.idx .A, aux.idx .B), ((aux.coins .A, aux.coins .B), aux.bad))))

@[expose] def hop2AuxDec (v : (hop2AuxTy ℓ Pt).denote) : Hop2Aux Pt :=
  { lazy := v.1, made := v.2.1, idx := fun | .A => v.2.2.1.1 | .B => v.2.2.1.2
    coins := fun | .A => v.2.2.2.1.1 | .B => v.2.2.2.1.2, bad := v.2.2.2.2 }

@[expose] def hop2UpdEnc (u : Hop2Upd Pt) : (hop2UpdTy ℓ Pt).denote := (u.idx, (u.coins, u.made))
@[expose] def hop2UpdDec (v : (hop2UpdTy ℓ Pt).denote) : Hop2Upd Pt := ⟨v.1, v.2.1, v.2.2⟩

@[expose] def hop2OutEnc (out : Hop2Out Pt ℓ) : (hop2OutTy ℓ Pt).denote :=
  out.map fun ⟨⟨g, t, i, m⟩, uOpt⟩ => ((g, (t, (i, m))), uOpt.map (hop2UpdEnc (ℓ := ℓ)))

@[expose] def pSetLocal {S0 : Sig} {O0 : Ops S0} {Γ : List (Ty S0)} {t : Ty S0}
    (pE : Expr O0 Γ (.prod t t)) (bE : Expr O0 Γ .bool) (xE : Expr O0 Γ t) :
    Expr O0 Γ (.prod t t) :=
  .ite bE (.pair (.fst pE) xE) (.pair xE (.snd pE))

@[expose] def auxLazy {Γ : List (Ty ASig)} (a : Expr AOps Γ (hop2AuxTy ℓ Pt)) :
    Expr AOps Γ (.list (hop2EntryTy ℓ Pt)) := .fst a
@[expose] def auxMade {Γ : List (Ty ASig)} (a : Expr AOps Γ (hop2AuxTy ℓ Pt)) :
    Expr AOps Γ (.list (hop2EntryTy ℓ Pt)) := .fst (.snd a)
@[expose] def auxIdx {Γ : List (Ty ASig)} (a : Expr AOps Γ (hop2AuxTy ℓ Pt)) :
    Expr AOps Γ (.prod (.opt .nat) (.opt .nat)) := .fst (.snd (.snd a))
@[expose] def auxCoins {Γ : List (Ty ASig)} (a : Expr AOps Γ (hop2AuxTy ℓ Pt)) :
    Expr AOps Γ (.prod BV256 BV256) := .fst (.snd (.snd (.snd a)))
@[expose] def auxBad {Γ : List (Ty ASig)} (a : Expr AOps Γ (hop2AuxTy ℓ Pt)) :
    Expr AOps Γ .bool := .snd (.snd (.snd (.snd a)))

@[expose] def auxMk {Γ : List (Ty ASig)}
    (lazy made : Expr AOps Γ (.list (hop2EntryTy ℓ Pt)))
    (idx : Expr AOps Γ (.prod (.opt .nat) (.opt .nat)))
    (coins : Expr AOps Γ (.prod BV256 BV256))
    (bad : Expr AOps Γ .bool) : Expr AOps Γ (hop2AuxTy ℓ Pt) :=
  .pair lazy (.pair made (.pair idx (.pair coins bad)))

@[expose] def auxSetBad {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (badE : Expr AOps Γ .bool) : Expr AOps Γ (hop2AuxTy ℓ Pt) :=
  .letE (.pair auxE badE)
    (auxMk (auxLazy (.fst .v0)) (auxMade (.fst .v0)) (auxIdx (.fst .v0)) (auxCoins (.fst .v0))
      (.snd .v0))

@[expose] def auxConsLazy {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (eE : Expr AOps Γ (hop2EntryTy ℓ Pt)) : Expr AOps Γ (hop2AuxTy ℓ Pt) :=
  .letE (.pair auxE eE)
    (auxMk (.cons (.snd .v0) (auxLazy (.fst .v0))) (auxMade (.fst .v0))
      (auxIdx (.fst .v0)) (auxCoins (.fst .v0)) (auxBad (.fst .v0)))

@[expose] def hop2LookupE {Γ : List (Ty ASig)} (L : ℕ)
    (lE : Expr AOps Γ (.list (hop2EntryTy ℓ Pt)))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) : Expr AOps Γ (.opt BV256) :=
  .letE (.pair lE (.pair tE qE))
    (.foldrB L (.fst .v0) .none
      (.ite
        (.and (.eqN (.fst (.snd .v2)) (.fst (.fst .v0)))
          (sGroupOp .ptEq (.pair (.snd (.snd .v2)) (.snd (.fst .v0)))))
        (.some (.snd .v0))
        .v1))

@[expose] def hop2CommitE {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (qE : Expr AOps Γ .bool)
    (updOptE : Expr AOps Γ (.opt (hop2UpdTy ℓ Pt))) : Expr AOps Γ (hop2AuxTy ℓ Pt) :=
  .letE (.pair auxE (.pair qE updOptE))
    (.caseOpt (.snd (.snd .v0))
      (.fst .v0)
      (let u : Expr AOps _ (hop2UpdTy ℓ Pt) := .v0
       let aux1 : Expr AOps _ (hop2AuxTy ℓ Pt) := .fst .v1
       let q1 : Expr AOps _ .bool := .fst (.snd .v1)
       let made' : Expr AOps _ (.list (hop2EntryTy ℓ Pt)) :=
         .caseOpt (.snd (.snd u)) (auxMade aux1) (.cons .v0 (auxMade (.fst .v2)))
       auxMk (auxLazy aux1) made'
         (pSetLocal (auxIdx aux1) q1 (.fst u))
         (pSetLocal (auxCoins aux1) q1 (.fst (.snd u)))
         (auxBad aux1)))

theorem cost_auxSetBad {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (badE : Expr AOps Γ .bool) :
    (auxSetBad auxE badE).cost ≤ auxE.cost + badE.cost + 30 := by
  simp only [auxSetBad, auxMk, auxLazy, auxMade, auxIdx, auxCoins, Expr.cost, Expr.v0]; bound_solve

theorem cost_auxConsLazy {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (eE : Expr AOps Γ (hop2EntryTy ℓ Pt)) :
    (auxConsLazy auxE eE).cost ≤ auxE.cost + eE.cost + 40 := by
  simp only [auxConsLazy, auxMk, auxLazy, auxMade, auxIdx, auxCoins, auxBad, Expr.cost, Expr.v0]; bound_solve

theorem cost_hop2CommitE {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (qE : Expr AOps Γ .bool) (updOptE : Expr AOps Γ (.opt (hop2UpdTy ℓ Pt))) :
    (hop2CommitE auxE qE updOptE).cost ≤ auxE.cost + qE.cost + updOptE.cost + 80 := by
  simp only [hop2CommitE, auxMk, auxLazy, auxMade, auxIdx, auxCoins, auxBad, pSetLocal,
    Expr.cost, Expr.v0, Expr.v1, Expr.v2]; bound_solve

theorem size_auxSetBad {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (badE : Expr AOps Γ .bool) :
    (auxSetBad auxE badE).size ≤ auxE.size + badE.size + 30 := by
  simp only [auxSetBad, auxMk, auxLazy, auxMade, auxIdx, auxCoins, Expr.size, Expr.v0]; bound_solve

theorem size_auxConsLazy {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (eE : Expr AOps Γ (hop2EntryTy ℓ Pt)) :
    (auxConsLazy auxE eE).size ≤ auxE.size + eE.size + 40 := by
  simp only [auxConsLazy, auxMk, auxLazy, auxMade, auxIdx, auxCoins, auxBad, Expr.size, Expr.v0]; bound_solve

theorem size_hop2LookupE {Γ : List (Ty ASig)} (L : ℕ)
    (lE : Expr AOps Γ (.list (hop2EntryTy ℓ Pt))) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    (hop2LookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) L lE tE qE).size ≤ lE.size + tE.size + qE.size + bits L + 35 := by
  simp only [hop2LookupE, Expr.size, Expr.v0, Expr.v1, Expr.v2, size_sGroupOp]; bound_solve

theorem size_hop2CommitE {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (qE : Expr AOps Γ .bool) (updOptE : Expr AOps Γ (.opt (hop2UpdTy ℓ Pt))) :
    (hop2CommitE auxE qE updOptE).size ≤ auxE.size + qE.size + updOptE.size + 100 := by
  simp only [hop2CommitE, auxMk, auxLazy, auxMade, auxIdx, auxCoins, auxBad, pSetLocal,
    Expr.size, Expr.v0, Expr.v1, Expr.v2]; bound_solve

omit [Zero Pt] [SampleableType Pt] in
private theorem foldr_lookup_eq_local (t : ℕ) (Q : Pt) (es : List ((ℕ × Pt) × BitVec 256)) :
    es.foldr (fun x acc => if (decide (t = x.1.1) && decide (Q = x.1.2)) then some x.2 else acc) none =
      es.lookup (t, Q) := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨t', Q'⟩, u⟩
    have hcond : (decide (t = t') && decide (Q = Q')) = ((t, Q) == (t', Q')) := by
      change (decide (t = t') && decide (Q = Q')) = ((t == t') && (Q == Q'))
      by_cases ht : t = t' <;> by_cases hq : Q = Q' <;> simp [ht, hq]
    simp only [List.foldr_cons, List.lookup, hcond]; cases ((t, Q) == (t', Q')) <;> [exact ih; rfl]

omit [SampleableType Pt] in
theorem eval_hop2LookupE {Γ : List (Ty ASig)} (L : ℕ)
    (lE : Expr AOps Γ (.list (hop2EntryTy ℓ Pt)))
    (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) (ρ : Env Γ)
    (es : List ((ℕ × Pt) × BitVec 256)) (t : ℕ) (Q : Pt)
    (hlen : es.length ≤ L) (hl : lE.eval ρ = es) (ht : tE.eval ρ = t) (hq : qE.eval ρ = Q) :
    (hop2LookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) L lE tE qE).eval ρ = es.lookup (t, Q) := by
  rw [hop2LookupE, letE_eval]
  simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get,
    eval_sGroupOp, ReductionDsl.AtomicGroupOp.eval, hl, ht, hq, List.take_of_length_le hlen]
  exact foldr_lookup_eq_local t Q es

omit [SampleableType Pt] in
@[simp] theorem eval_hop2CommitE {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (qE : Expr AOps Γ .bool)
    (updOptE : Expr AOps Γ (.opt (hop2UpdTy ℓ Pt))) (ρ : Env Γ)
    (aux : Hop2Aux Pt) (Q : Party)
    (uOpt : Option (hop2UpdTy ℓ Pt).denote)
    (haux : auxE.eval ρ = hop2AuxEnc (ℓ := ℓ) aux)
    (hq : qE.eval ρ = partyEnc Q) (hu : updOptE.eval ρ = uOpt) :
    (hop2CommitE auxE qE updOptE).eval ρ =
      hop2AuxEnc (ℓ := ℓ) (hop2Commit aux Q (uOpt.map (hop2UpdDec (ℓ := ℓ)))) := by
  simp only [hop2CommitE, auxMk, auxLazy, auxMade, auxIdx, auxCoins, auxBad, pSetLocal,
    Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, haux, hq, hu]
  rcases uOpt with _ | ⟨idx', coins', _ | e⟩ <;> cases Q <;> rfl

@[expose] def dhTargetPtAtomicE {Γ : List (Ty ASig)} (srkE : Expr AOps Γ PK) : Expr AOps Γ (.opt PtT) :=
  .letE srkE
    (.caseOpt (sPtDecOp .v0)
      .none
      (.ite
        (orE (sGroupOp .ptIsZero .v0) (.not (sCurveOp .decEncCheck .v1)))
        .none
        (.some .v0)))

theorem cost_dhTargetPtAtomicE {Γ : List (Ty ASig)} (srkE : Expr AOps Γ PK) :
    (dhTargetPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) srkE).cost ≤ srkE.cost + 30 := by
  simp only [dhTargetPtAtomicE, orE, Expr.cost, Expr.v0, Expr.v1,
    cost_sPtDecOp, cost_sGroupOp, ReductionDsl.AtomicGroupOp.cost, cost_sCurveOp]; omega

theorem size_dhTargetPtAtomicE {Γ : List (Ty ASig)} (srkE : Expr AOps Γ PK) :
    (dhTargetPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) srkE).size ≤ srkE.size + 25 := by
  simp only [dhTargetPtAtomicE, orE, Expr.size, Expr.v0, Expr.v1,
    size_sPtDecOp, size_sGroupOp, size_sCurveOp]; omega

omit [SampleableType Pt] in
theorem eval_dhTargetPtAtomicE {Γ : List (Ty ASig)} (srkE : Expr AOps Γ PK) (ρ : Env Γ) :
    (dhTargetPtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) srkE).eval ρ =
      match decT (srkE.eval ρ) with
      | none => none
      | some T => if T = 0 ∨ encT T ≠ srkE.eval ρ then none else some T := by
  simp only [dhTargetPtAtomicE, orE, Expr.eval, Expr.v0, Expr.v1, Env.get,
    eval_sPtDecOp, eval_sGroupOp, ReductionDsl.AtomicGroupOp.eval,
    eval_sCurveOp, ReductionDsl.atomicCurveCheckOps]
  cases hdec : decT (srkE.eval ρ) with
  | none => rfl
  | some T =>
    dsimp only [Env.get]
    by_cases h0 : T = 0 <;> by_cases henc : encT T = srkE.eval ρ <;> simp [h0, henc]

@[expose] def finishHop2DHAtomicC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)}
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rk2E ckRE ckSE : Expr AOps Γ BV256)
    (updE : Expr AOps Γ (hop2UpdTy ℓ Pt)) : Comp AOps I Γ (hop2OutTy ℓ Pt) :=
  let prepArgE : Expr AOps Γ _ := .pair gE (.pair srkE (.pair rcE (.pair rk2E (.pair ckRE ckSE))))
  let prepOptE : Expr AOps Γ (.opt GhostStT) :=
    .letE prepArgE (wk1Expr (liftE (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
  .bind (.ret (.pair prepOptE (.pair cE (.pair rcE updE))))
    (.caseOpt (.fst .v0) (.ret .none)
      (.bind (M.embedCoin (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt)
          (.pair .v0 (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
        (.caseOpt .v0 (.ret .none) (.ret (.some (.pair .v0 (.some (.snd (.snd (.snd .v3))))))))))

theorem queries_finishHop2DHAtomicC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rk2E ckRE ckSE : Expr AOps Γ BV256)
    (updE : Expr AOps Γ (hop2UpdTy ℓ Pt)) :
    (finishHop2DHAtomicC M gE srkE cE rcE rk2E ckRE ckSE updE).queries M.wq (fun _ => 0) = 0 := by
  simp [finishHop2DHAtomicC, Comp.queries, M.embedCoin_queries]

theorem cost_finishHop2DHAtomicC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rk2E ckRE ckSE : Expr AOps Γ BV256)
    (updE : Expr AOps Γ (hop2UpdTy ℓ Pt)) :
    (finishHop2DHAtomicC M gE srkE cE rcE rk2E ckRE ckSE updE).cost ≤
      gE.cost + srkE.cost + cE.cost + 2 * rcE.cost + rk2E.cost + ckRE.cost + ckSE.cost +
        updE.cost + 32 * 5104010 + 256 * (ℓ / 32 + 1) + 19600 := by
  have hprep := (liftExpr_cost (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam)
      (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))).trans
    (Nat.mul_le_mul_left 32 (cost_prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)))
  have hmc := @M.embedCoin_cost
  rdsl_ub! keeping [liftExpr, drReceiveAtomicC] using [hprep, hmc, wk1Expr_cost, drReceiveAtomicC_cost]

private theorem drReceiveAtomicC_size_le {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (.prod GhostStT (.prod (B 32) BV256))) :
    (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' inpE).size ≤ inpE.size + 700000 := by
  rdsl_ub! keeping [liftCompEmpty, drReceiveC]
    using [liftCompEmpty_size_le (I' := I'),
      drReceiveC_spqr_size_le (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT) (emptyE2EIface I'),
      wk1Comp_size]

theorem size_finishHop2DHAtomicC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rk2E ckRE ckSE : Expr AOps Γ BV256)
    (updE : Expr AOps Γ (hop2UpdTy ℓ Pt)) :
    (finishHop2DHAtomicC M gE srkE cE rcE rk2E ckRE ckSE updE).size ≤
      gE.size + srkE.size + cE.size + 2 * rcE.size + rk2E.size + ckRE.size + ckSE.size +
        updE.size + 704000 := by
  have hprep := (liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))).trans
    (Nat.mul_le_mul_left 9 (size_prepHop2DHStateE2EE (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)))
  have hms := @M.embedCoin_size
  rdsl_ub! keeping [liftExpr, drReceiveAtomicC] using [hprep, hms, wk1Expr_size, drReceiveAtomicC_size_le]

@[expose] def hop2FinishNoneC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rkME ckRE : Expr AOps Γ BV256)
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) : Comp AOps I Γ (hop2RecvResTy ℓ Pt) :=
  let sendRealOptE : Expr AOps Γ (.opt (.prod BV256 BV256)) :=
    .letE (.pair rkME (.pair srkE rcE))
      (wk1Expr (liftE (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
  .bind (.ret (.pair sendRealOptE (.pair gE (.pair srkE (.pair cE (.pair rcE (.pair ckRE auxE)))))))
    (.caseOpt (.fst .v0) (.ret (.pair .none (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))
      (let p1 : Expr AOps _ _ := .snd .v1
       let g1 : Expr AOps _ GhostStT := .fst p1
       let srk1 : Expr AOps _ PK := .fst (.snd p1)
       let c1 : Expr AOps _ (B 32) := .fst (.snd (.snd p1))
       let rc1 : Expr AOps _ BV256 := .fst (.snd (.snd (.snd p1)))
       let ckR1 : Expr AOps _ BV256 := .fst (.snd (.snd (.snd (.snd p1))))
       let updNone : Expr AOps _ (hop2UpdTy ℓ Pt) := .pair .none (.pair rc1 .none)
       .bind (finishHop2DHAtomicC M g1 srk1 c1 rc1 (.fst .v0) ckR1 (.snd .v0) updNone)
         (.ret (.pair .v0 (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))))

theorem queries_hop2FinishNoneC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rkME ckRE : Expr AOps Γ BV256) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) :
    (hop2FinishNoneC M gE srkE cE rcE rkME ckRE auxE).queries M.wq (fun _ => 0) = 0 := by
  simp [hop2FinishNoneC, Comp.queries, queries_finishHop2DHAtomicC]

theorem size_hop2FinishNoneC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rkME ckRE : Expr AOps Γ BV256) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) :
    (hop2FinishNoneC M gE srkE cE rcE rkME ckRE auxE).size ≤
      gE.size + 2 * srkE.size + cE.size + 2 * rcE.size + rkME.size + ckRE.size + auxE.size + 704500 := by
  have hs := (liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))).trans
    (Nat.mul_le_mul_left 9 (size_sendHalfRealE2EE (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)))
  rdsl_ub! keeping [liftExpr, finishHop2DHAtomicC] using [hs, wk1Expr_size, size_finishHop2DHAtomicC M]

@[expose] def hop2LazyC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (L : ℕ) {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    Comp AOps I Γ (.prod BV256 (hop2AuxTy ℓ Pt)) :=
  .bind (.ret (.pair auxE (.pair tE qE)))
    (.caseOpt (hop2LookupE L (auxLazy (.fst .v0)) (.fst (.snd .v0)) (.snd (.snd .v0)))
      (.bind (M.embedCoin draw256Coin)
        (.ret (.pair .v0 (auxConsLazy (.fst .v1) (.pair (.pair (.fst (.snd .v1)) (.snd (.snd .v1))) .v0)))))
      (.ret (.pair .v0 (.fst .v1))))

theorem queries_hop2LazyC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (L : ℕ) {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    (hop2LazyC M L auxE tE qE).queries M.wq (fun _ => 0) = 0 := by
  simp [hop2LazyC, Comp.queries, M.embedCoin_queries]

theorem size_hop2LazyC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (L : ℕ) {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    (hop2LazyC M L auxE tE qE).size ≤ auxE.size + tE.size + qE.size + bits L + 120 := by
  have hms := @M.embedCoin_size
  rdsl_ub! keeping [hop2LookupE, auxConsLazy] using [hms, draw256Coin_size, size_hop2LookupE, size_auxConsLazy]

@[expose] def hop2SendHalfSomeC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (jE : Expr AOps Γ .nat) (q'E : Expr AOps Γ PtT) : Comp AOps I Γ (hop2SendHalfResTy ℓ Pt) :=
  .bind (.ret (.pair challE (.pair jE q'E)))
    (let chall0 : Expr AOps _ (hop2ChallTy ℓ Pt) := .fst .v0
     let j0 : Expr AOps _ .nat := .fst (.snd .v0)
     let q'0 : Expr AOps _ PtT := .snd (.snd .v0)
     let zBv0 : Expr AOps _ BV256 := sPureOp (.bv256Lit 0) .unit
     let zBv1 : Expr AOps _ BV256 := sPureOp (.bv256Lit 0) .unit
     .ite (sGroupOp .ptIsZero q'0) (.ret .none)
       (.ite (.lt j0 (.nat k))
         (.bind (M.embedCoin draw256Coin)
           (.ret (.some (.pair (.some (.add (.fst (.snd .v1)) (.nat 1)))
             (.pair zBv1 (.pair .v0 (.some (.pair (.pair (.fst (.snd .v1)) (.snd (.snd .v1))) .v0))))))))
         (.ite (.eqN j0 (.nat k))
           (.ret (.some (.pair (.some (.add j0 (.nat 1)))
             (.pair zBv0 (.pair (.snd chall0) (.some (.pair (.pair j0 q'0) (.snd chall0))))))))
           (.bind (M.stepC (.fst chall0) q'0)
             (.ret (.letE (sGroupOp .rootExpandPrg .v0)
               (.some (.pair .none (.pair (.fst .v0) (.pair (.snd .v0) .none))))))))))

theorem queries_hop2SendHalfSomeC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (jE : Expr AOps Γ .nat) (q'E : Expr AOps Γ PtT) :
    (hop2SendHalfSomeC M k challE jE q'E).queries M.wq (fun _ => 0) ≤ M.qStep := by
  simp only [hop2SendHalfSomeC, Comp.queries, M.embedCoin_queries, Nat.zero_add, Nat.add_zero, Nat.zero_max]
  exact M.stepC_queries _ _

theorem cost_hop2SendHalfSomeC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (jE : Expr AOps Γ .nat) (q'E : Expr AOps Γ PtT) :
    (hop2SendHalfSomeC M k challE jE q'E).cost ≤ challE.cost + jE.cost + q'E.cost + 2 * bits k + 80 := by
  have hmc := @M.embedCoin_cost; have hst := @M.stepC_cost
  rdsl_ub [hop2SendHalfSomeC, ReductionDsl.AtomicPureOp.cost, ReductionDsl.AtomicGroupOp.cost]
    using [hmc, hst, draw256Coin_cost,
      cost_sPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      cost_sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)]

theorem size_hop2SendHalfSomeC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (jE : Expr AOps Γ .nat) (q'E : Expr AOps Γ PtT) :
    (hop2SendHalfSomeC M k challE jE q'E).size ≤ challE.size + jE.size + q'E.size + 2 * bits k + 200 := by
  have hms := @M.embedCoin_size; have hst := @M.stepC_size
  rdsl_ub [hop2SendHalfSomeC, ReductionDsl.AtomicPureOp.opSize]
    using [hms, hst, draw256Coin_size,
      size_sPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      size_sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)]

/-- Single-query fused `hop2DH` computation over `atomicSessionOps`. -/
@[expose] def hop2DHC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    Comp AOps I Γ (hop2RecvResTy ℓ Pt) :=
  let hasScE : Expr AOps Γ .bool :=
    .letE gE (wk1Expr (liftE (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
  .bind (.ret (.pair (dhTargetPtAtomicE srkE)
      (.pair hasScE (.pair challE (.pair auxE (.pair tE (.pair coinsE (.pair gE (.pair srkE (.pair cE rcE))))))))))
    (.caseOpt (.fst .v0) (.ret (.pair .none (.fst (.snd (.snd (.snd .v0))))))
      (.ite (.fst (.snd .v1))
        (let p1 : Expr AOps _ _ := .snd (.snd .v1)
         let chall1 : Expr AOps _ (hop2ChallTy ℓ Pt) := .fst p1
         let aux1 : Expr AOps _ (hop2AuxTy ℓ Pt) := .fst (.snd p1)
         let t1 : Expr AOps _ .nat := .fst (.snd (.snd p1))
         let coins1 : Expr AOps _ BV256 := .fst (.snd (.snd (.snd p1)))
         let qPt : Expr AOps _ PtT := sGroupOp .ptDh (.pair coins1 .v0)
         .ite (sGroupOp .ptIsZero qPt) (.ret (.pair .none aux1))
           (.ite (.lt t1 (.nat (k + 1)))
             (.caseOpt (hop2LookupE (q + 1) (auxMade aux1) t1 qPt)
               (.bind (hop2LazyC M q aux1 t1 qPt)
                 (.bind (.ret (sGroupOp .rootExpandPrg (.fst .v0)))
                   (let p3 : Expr AOps _ _ := .snd (.snd .v3)
                    let g3 : Expr AOps _ GhostStT := .fst (.snd (.snd (.snd (.snd p3))))
                    let srk3 : Expr AOps _ PK := .fst (.snd (.snd (.snd (.snd (.snd p3)))))
                    let c3 : Expr AOps _ (B 32) := .fst (.snd (.snd (.snd (.snd (.snd (.snd p3))))))
                    let rc3 : Expr AOps _ BV256 := .snd (.snd (.snd (.snd (.snd (.snd (.snd p3))))))
                    hop2FinishNoneC M g3 srk3 c3 rc3 (.fst .v0) (.snd .v0) (.snd .v1))))
               (.bind
                 (let p2 : Expr AOps _ _ := .snd (.snd .v2)
                  let chall2 : Expr AOps _ (hop2ChallTy ℓ Pt) := .fst p2
                  let t2 : Expr AOps _ .nat := .fst (.snd (.snd p2))
                  let rc2 : Expr AOps _ BV256 := .snd (.snd (.snd (.snd (.snd (.snd (.snd p2))))))
                  hop2SendHalfSomeC M k chall2 (.add t2 (.nat 1)) (sGroupOp .ptDh (.pair rc2 .v1)))
                 (.caseOpt .v0 (.ret (.pair .none (.fst (.snd (.snd (.snd .v3))))))
                   (let p4 : Expr AOps _ _ := .snd (.snd .v4)
                    let g4 : Expr AOps _ GhostStT := .fst (.snd (.snd (.snd (.snd p4))))
                    let srk4 : Expr AOps _ PK := .fst (.snd (.snd (.snd (.snd (.snd p4)))))
                    let c4 : Expr AOps _ (B 32) := .fst (.snd (.snd (.snd (.snd (.snd (.snd p4))))))
                    let rc4 : Expr AOps _ BV256 := .snd (.snd (.snd (.snd (.snd (.snd (.snd p4))))))
                    let ckR4 : Expr AOps _ BV256 := .v2
                    let upd4 : Expr AOps _ (hop2UpdTy ℓ Pt) :=
                      .pair (.fst .v0) (.pair rc4 (.snd (.snd (.snd .v0))))
                    .bind (finishHop2DHAtomicC M g4 srk4 c4 rc4 (.fst (.snd .v0)) ckR4 (.fst (.snd (.snd .v0))) upd4)
                      (.ret (.pair .v0 (.fst (.snd (.snd (.snd .v5))))))))))
             (.bind (M.stepC (.fst chall1) qPt)
               (.bind (.ret (sGroupOp .rootExpandPrg .v0))
                 (let p3 : Expr AOps _ _ := .snd (.snd .v3)
                  let aux3 : Expr AOps _ (hop2AuxTy ℓ Pt) := .fst (.snd p3)
                  let g3 : Expr AOps _ GhostStT := .fst (.snd (.snd (.snd (.snd p3))))
                  let srk3 : Expr AOps _ PK := .fst (.snd (.snd (.snd (.snd (.snd p3)))))
                  let c3 : Expr AOps _ (B 32) := .fst (.snd (.snd (.snd (.snd (.snd (.snd p3))))))
                  let rc3 : Expr AOps _ BV256 := .snd (.snd (.snd (.snd (.snd (.snd (.snd p3))))))
                  hop2FinishNoneC M g3 srk3 c3 rc3 (.fst .v0) (.snd .v0) aux3)))))
        (.ret (.pair .none (.fst (.snd (.snd (.snd .v1))))))))

theorem queries_hop2DHC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2DHC M q k challE auxE tE coinsE gE srkE cE rcE).queries M.wq (fun _ => 0) ≤ M.qStep := by
  simp only [hop2DHC, Comp.queries, queries_hop2LazyC, queries_hop2FinishNoneC,
    queries_finishHop2DHAtomicC, Nat.zero_add, Nat.add_zero, Nat.zero_max, Nat.max_zero]
  exact max_le (queries_hop2SendHalfSomeC M k _ _ _) (M.stepC_queries _ _)

theorem size_hop2DHC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256) (gE : Expr AOps Γ GhostStT)
    (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2DHC M q k challE auxE tE coinsE gE srkE cE rcE).size ≤
      challE.size + auxE.size + tE.size + coinsE.size + 2 * gE.size + 2 * srkE.size +
        cE.size + rcE.size + 2 * bits q + 3 * bits k + 2115000 := by
  have hsc := (liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))).trans
    (Nat.mul_le_mul_left 9 (size_hasSenderChainE2EE (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)))
  have hbqp1 := bits_succ_le q; have hbkp1 := bits_succ_le k; have hst := @M.stepC_size
  rdsl_ub! keeping [liftExpr, dhTargetPtAtomicE, hop2LookupE, hop2LazyC, hop2FinishNoneC, hop2SendHalfSomeC, finishHop2DHAtomicC]
    using [hsc, hbqp1, hbkp1, hst, wk1Expr_size, size_dhTargetPtAtomicE, size_hop2LookupE,
      size_hop2LazyC M q, size_hop2FinishNoneC M, size_hop2SendHalfSomeC M k, size_finishHop2DHAtomicC M, size_sGroupOp]

/-- Hooked receive `hop2Recv` computation over `atomicSessionOps`. -/
@[expose] def hop2RecvC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    Comp AOps I Γ (hop2RecvResTy ℓ Pt) :=
  let realRecvC : ∀ {Δ : List (Ty ASig)},
      Expr AOps Δ GhostStT → Expr AOps Δ (B 32) → Expr AOps Δ BV256 →
      Expr AOps Δ (hop2AuxTy ℓ Pt) → Comp AOps I Δ (hop2RecvResTy ℓ Pt) :=
    fun g1 c1 rc1 aux1 =>
      .bind (.ret (.pair aux1 .unit))
        (.bind (M.embedCoin (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt)
            (.pair (renExpr Var.succ g1) (.pair (renExpr Var.succ c1) (renExpr Var.succ rc1)))))
          (.caseOpt .v0 (.ret (.pair .none (.fst .v1))) (.ret (.pair (.some (.pair .v0 .none)) (.fst .v2)))))
  .bind (.ret (.pair challE (.pair auxE (.pair gE (.pair cE rcE)))))
    (.caseOpt (sPureOp .signalMsgParse (.fst (.snd (.snd (.snd .v0)))))
      (.ret (.pair .none (.fst (.snd .v0))))
      (let p1 : Expr AOps _ _ := .v1
       let aux1 : Expr AOps _ (hop2AuxTy ℓ Pt) := .fst (.snd p1)
       let g1 : Expr AOps _ GhostStT := .fst (.snd (.snd p1))
       let c1 : Expr AOps _ (B 32) := .fst (.snd (.snd (.snd p1)))
       let rc1 : Expr AOps _ BV256 := .snd (.snd (.snd (.snd p1)))
       let partyB : Expr AOps _ .bool := .fst (sPureOp .ghostStateSplit g1)
       .caseOpt (pGet (auxIdx aux1) partyB) (realRecvC g1 c1 rc1 aux1)
         (let p2 : Expr AOps _ _ := .v2
          let chall2 : Expr AOps _ (hop2ChallTy ℓ Pt) := .fst p2
          let aux2 : Expr AOps _ (hop2AuxTy ℓ Pt) := .fst (.snd p2)
          let g2 : Expr AOps _ GhostStT := .fst (.snd (.snd p2))
          let c2 : Expr AOps _ (B 32) := .fst (.snd (.snd (.snd p2)))
          let rc2 : Expr AOps _ BV256 := .snd (.snd (.snd (.snd p2)))
          let srk2 : Expr AOps _ PK := .fst (.snd (.fst .v1))
          let partyB2 : Expr AOps _ .bool := .fst (sPureOp .ghostStateSplit g2)
          let needsDh2 : Expr AOps _ .bool :=
            .letE (.pair g2 srk2) (wk1Expr (liftE (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
          .ite needsDh2 (hop2DHC M q k chall2 aux2 .v0 (pGet (auxCoins aux2) partyB2) g2 srk2 c2 rc2)
            (realRecvC g2 c2 rc2 aux2))))

theorem queries_hop2RecvC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2RecvC M q k challE auxE gE cE rcE).queries M.wq (fun _ => 0) ≤ M.qStep := by
  simp only [hop2RecvC, Comp.queries, M.embedCoin_queries, Nat.zero_add, Nat.zero_max, Nat.max_zero]
  exact queries_hop2DHC M q k _ _ _ _ _ _ _ _

theorem size_hop2RecvC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2RecvC M q k challE auxE gE cE rcE).size ≤
      challE.size + auxE.size + gE.size + cE.size + rcE.size + 2 * bits q + 3 * bits k + 3518000 := by
  have hnd := (liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))).trans
    (Nat.mul_le_mul_left 9 (size_needsDHE2EE (Pt := Pt) (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)))
  have hms := @M.embedCoin_size
  rdsl_ub! keeping [liftExpr, drReceiveAtomicC, hop2DHC, AtomicSessionBridge.renExpr]
    using [hnd, hms, wk1Expr_size, renExpr_size, size_hop2DHC M q k, drReceiveAtomicC_size_le, size_sPureOp]

/-! ### Evaluation and invariant preservation -/

/-- Semantic specification of a `Hop2Mode` over `extractPtPrfIface ℓ Pt`. -/
structure Hop2EvalSpec (M : HMode (extractPtPrfIface ℓ Pt))
    (stepOf : BitVec 256 → Pt → Hop2Comp Pt (BitVec 256)) : Prop where
  embedCoin_eq : ∀ {Γ : List (Ty ASig)} {t : Ty ASig}
    (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t), M.embedCoin c = compCoinToPrf c
  stepC_eval : ∀ {Γ : List (Ty ASig)} (c1E : Expr AOps Γ BV256) (qE : Expr AOps Γ PtT)
    (ρ : Env Γ), (M.stepC c1E qE).eval ρ = stepOf (c1E.eval ρ) (qE.eval ρ)

theorem prgLiftedMode_evalSpec :
    Hop2EvalSpec
      (prgLiftedMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (fun c1 Q => pure ((extractPRF C.F encPt).tag c1 Q)) where
  embedCoin_eq _ := rfl
  stepC_eval _ _ _ := rfl

theorem prfOracleMode_evalSpec :
    Hop2EvalSpec (prfOracleMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (fun _ Q => evalQuery (Input := Pt) (Tag := BitVec 256) Q) where
  embedCoin_eq _ := rfl
  stepC_eval _ _ _ := by
    dsimp only [prfOracleMode, Comp.eval, extractPtPrfIface, atomicPrfIface]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_pure]; rfl

/-- Auxiliary table length invariant after `m` adversary queries. -/
@[expose] def Hop2AuxBounded (m : ℕ) (aux : Hop2Aux Pt) : Prop :=
  aux.lazy.length ≤ m ∧ aux.made.length ≤ m + 1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem Hop2AuxBounded.mono {m n : ℕ} {aux : Hop2Aux Pt} (hmn : m ≤ n) (h : Hop2AuxBounded m aux) :
    Hop2AuxBounded n aux := ⟨Nat.le_trans h.1 hmn, Nat.le_trans h.2 (Nat.add_le_add_right hmn 1)⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2AuxBounded_commit {m : ℕ} {aux : Hop2Aux Pt} (Q : Party) (uOpt : Option (Hop2Upd Pt))
    (hlazy : aux.lazy.length ≤ m + 1) (hmade : aux.made.length ≤ m + 1) :
    Hop2AuxBounded (m + 1) (hop2Commit aux Q uOpt) := by
  rcases uOpt with _ | ⟨idx, coins, _ | e⟩ <;> simp [Hop2AuxBounded, hop2Commit, hlazy] <;> bound_solve

@[expose] def hop2DecryptOut {PQC : Type} (P : Params Bytes PQC) (g : GhostState Bytes) (sc : SenderChain)
    (msg : SignalMessage) (rc rk2 ckR ckS : BitVec 256) (upd : Hop2Upd Pt) : Hop2Out Pt ℓ :=
  let g' := prepHop2DHState P.C g sc msg.senderRatchetKey rc rk2 ckR ckS
  match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g'.session with
  | (.error _, _) => none
  | (.ok m, s_out) =>
    let epochs := (g.chainEpochs ++ [g.epoch + 1]).drop ((g.chainEpochs.length + 1) - s_out.receiverChains.length)
    some (({ g with session := s_out, epoch := g.epoch + 1, chainEpochs := epochs },
      g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m), some upd)

theorem finishHop2DHAtomicC_eval_and_inv
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → CryptoVerification.E2E.Hop2Comp Pt (BitVec 256)}
    (hM : Hop2EvalSpec M stepOf) {Γ : List (Ty ASig)}
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32))
    (rcE rk2E ckRE ckSE : Expr AOps Γ BV256) (updE : Expr AOps Γ (hop2UpdTy ℓ Pt)) (ρ : Env Γ)
    (idA idB : IdentityKey) (g : GhostState Bytes) (sc : SenderChain) (c : Bytes) (msg : SignalMessage)
    (rc rk2 ckR ckS : BitVec 256) (upd : Hop2Upd Pt)
    (hgE : gE.eval ρ = g) (hsrkE : srkE.eval ρ = msg.senderRatchetKey) (hcE : cE.eval ρ = c)
    (hrcE : rcE.eval ρ = rc) (hrk2E : rk2E.eval ρ = rk2) (hckRE : ckRE.eval ρ = ckR)
    (hckSE : ckSE.eval ρ = ckS) (hupdE : updE.eval ρ = hop2UpdEnc (ℓ := ℓ) upd)
    (hg : PartyReachInv C K g) (hsc : g.session.senderChain = some sc)
    (htry : SignalMessage.tryFrom protoSignalCodec c = .ok msg)
    (hnone : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    (finishHop2DHAtomicC M gE srkE cE rcE rk2E ckRE ckSE updE).eval ρ =
      pure (hop2OutEnc (ℓ := ℓ) (hop2DecryptOut (ℓ := ℓ) P g sc msg rc rk2 ckR ckS upd)) ∧
    (∀ st' t' i' m' uOpt,
      hop2DecryptOut (ℓ := ℓ) P g sc msg rc rk2 ckR ckS upd = some ((st', t', i', m'), uOpt) →
      PartyReachInv C K st') := by
  dsimp only
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  set g' := prepHop2DHState C g sc msg.senderRatchetKey rc rk2 ckR ckS
  have ⟨hrec_eq, hrec_inv⟩ := params_receive_prepHop2DHState (ℓ := ℓ) (C := C) (K := K)
    idA idB g sc c msg rc rk2 ckR ckS hg htry hnone
  refine ⟨?_, fun st' t' i' m' uOpt hout => ?_⟩
  · unfold finishHop2DHAtomicC; rw [comp_eval_bind_ret]
    have hprep : (Expr.letE (.pair gE (.pair srkE (.pair rcE (.pair rk2E (.pair ckRE ckSE)))))
        (wk1Expr (liftE (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))).eval ρ =
        some g' := by
      rw [letE_eval, wk1Expr_eval,
        show (Expr.pair gE (.pair srkE (.pair rcE (.pair rk2E (.pair ckRE ckSE))))).eval ρ =
          (g, (msg.senderRatchetKey, (rc, (rk2, (ckR, ckS))))) by simp [Expr.eval, hgE, hsrkE, hrcE, hrk2E, hckRE, hckSE]]
      change (liftE (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))).eval
        (liftEnv (Pt := Pt) (.cons (g, (msg.senderRatchetKey, (rc, (rk2, (ckR, ckS))))) .nil)) = _
      rw [liftExpr_eval, eval_prepHop2DHStateE2EE g msg.senderRatchetKey rc rk2 ckR ckS hg, hsc]; rfl
    simp only [pair_eval, hprep, hcE, hrcE, hupdE, comp_eval_caseOpt]
    let tOuter : Ty ASig := .prod (.opt GhostStT) (.prod (B 32) (.prod BV256 (hop2UpdTy ℓ Pt)))
    let ρ2 : Env ([GhostStT, tOuter] ++ Γ) := .cons g' (.cons (some g', (c, (rc, hop2UpdEnc (ℓ := ℓ) upd))) ρ)
    change (Comp.bind _ _).eval ρ2 = _
    rw [comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM]
    have hdr := drReceiveAtomicC_eval_params (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (coinOnlyIface ℓ Pt)
      (.pair .v0 (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1))))) ρ2 idA idB
      (partyReachInv_prepHop2DHState g sc msg.senderRatchetKey rc rk2 ckR ckS hg)
    rw [show (Expr.pair (Expr.v0 (O := AOps)) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1))))).eval ρ2 =
      (g', (c, rc)) from rfl] at hdr
    rw [hdr, ← liftComp_eq_liftM, liftComp_pure, pure_bind]
    change (Comp.caseOpt .v0 (.ret .none) (.ret (.some (.pair .v0 (.some (.snd (.snd (.snd .v3)))))))).eval
      (.cons (t := drRecvAtomicOutT ℓ Pt) (((P.receive g' c rc).map fun (g1, t1, idx1, pt) =>
        (g1, (t1, (idx1, padOrTruncatePlain ℓ pt))))) ρ2) = _
    rw [hrec_eq]; dsimp only [hop2DecryptOut]
    rw [show prepHop2DHState P.C g sc msg.senderRatchetKey rc rk2 ckR ckS = g' from rfl]
    rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g'.session with
      ⟨_ | m, s_out⟩ <;>
      simp only [hop2OutEnc, Option.map, comp_eval_caseOpt, Expr.eval, Expr.v0, Expr.v3, ρ2, Env.get, comp_eval_ret]
  · dsimp only [hop2DecryptOut] at hout
    rw [show prepHop2DHState P.C g sc msg.senderRatchetKey rc rk2 ckR ckS = g' from rfl] at hout
    cases hdec : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g'.session with
    | mk res s_out =>
      rw [hdec] at hout hrec_eq; cases res with
      | error _ => simp at hout
      | ok m =>
        dsimp only at hout hrec_eq
        rcases Option.map_eq_some_iff.mp hrec_eq with ⟨⟨g1, t1, idx1, pt⟩, hp_rec, hmap_eq⟩
        injection hout with hout'
        have hst_eq : g1 = st' := (Prod.mk.inj hmap_eq).1.trans (Prod.mk.inj (Prod.mk.inj hout').1).1
        subst hst_eq; exact hrec_inv g1 t1 idx1 pt hp_rec

@[expose] def hop2FinishNoneOut {PQC : Type} (P : Params Bytes PQC) (g : GhostState Bytes) (sc : SenderChain)
    (msg : SignalMessage) (rc rkM ckR : BitVec 256) : Hop2Out Pt ℓ :=
  match rootCreateChain P.C rkM msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey with
  | .error _ => none
  | .ok (rk', ck) => hop2DecryptOut P g sc msg rc rk' ckR ck.key ⟨none, rc, none⟩

theorem hop2FinishNoneC_eval_and_inv
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → CryptoVerification.E2E.Hop2Comp Pt (BitVec 256)}
    (hM : Hop2EvalSpec M stepOf) {Γ : List (Ty ASig)}
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32))
    (rcE rkME ckRE : Expr AOps Γ BV256) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (ρ : Env Γ)
    (idA idB : IdentityKey) (g : GhostState Bytes) (sc : SenderChain) (c : Bytes) (msg : SignalMessage)
    (rc rkM ckR : BitVec 256) (aux' : Hop2Aux Pt)
    (hgE : gE.eval ρ = g) (hsrkE : srkE.eval ρ = msg.senderRatchetKey) (hcE : cE.eval ρ = c)
    (hrcE : rcE.eval ρ = rc) (hrkME : rkME.eval ρ = rkM) (hckRE : ckRE.eval ρ = ckR)
    (hauxE : auxE.eval ρ = hop2AuxEnc (ℓ := ℓ) aux')
    (hg : PartyReachInv C K g) (hsc : g.session.senderChain = some sc)
    (htry : SignalMessage.tryFrom protoSignalCodec c = .ok msg)
    (hnone : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true) :
    let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
    (hop2FinishNoneC M gE srkE cE rcE rkME ckRE auxE).eval ρ =
      pure (hop2OutEnc (ℓ := ℓ) (hop2FinishNoneOut (Pt := Pt) (ℓ := ℓ) P g sc msg rc rkM ckR),
        hop2AuxEnc (ℓ := ℓ) aux') ∧
    (∀ st' t' i' m' uOpt,
      hop2FinishNoneOut (Pt := Pt) (ℓ := ℓ) P g sc msg rc rkM ckR = some ((st', t', i', m'), uOpt) →
      PartyReachInv C K st') := by
  dsimp only
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  set sendOpt : Option (BitVec 256 × BitVec 256) :=
    match rootCreateChain C rkM msg.senderRatchetKey (KeyPair.generate C rc).privateKey with
    | .error _ => none | .ok (rk', ck) => some (rk', ck.key)
  have hsend : (Expr.letE (.pair rkME (.pair srkE rcE))
      (wk1Expr (liftE (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))).eval ρ = sendOpt := by
    rw [letE_eval, wk1Expr_eval,
      show (Expr.pair rkME (.pair srkE rcE)).eval ρ = (rkM, (msg.senderRatchetKey, rc)) by
        simp [Expr.eval, hrkME, hsrkE, hrcE]]
    change (liftE (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))).eval
      (liftEnv (Pt := Pt) (.cons (rkM, (msg.senderRatchetKey, rc)) .nil)) = _
    rw [liftExpr_eval, eval_sendHalfRealE2EE rkM msg.senderRatchetKey rc]; simp only [sendOpt]
    cases rootCreateChain C rkM msg.senderRatchetKey (KeyPair.generate C rc).privateKey with
    | error _ => rfl | ok pair => rcases pair with ⟨_, _⟩; rfl
  refine ⟨?_, fun st' t' i' m' uOpt hout => ?_⟩
  · unfold hop2FinishNoneC; rw [comp_eval_bind_ret]
    simp only [pair_eval, hsend, hgE, hsrkE, hcE, hrcE, hckRE, hauxE, comp_eval_caseOpt]
    let tOuter : Ty ASig := .prod (.opt (.prod BV256 BV256))
      (.prod GhostStT (.prod PK (.prod (B 32) (.prod BV256 (.prod BV256 (hop2AuxTy ℓ Pt))))))
    let ρOuter : Env ([tOuter] ++ Γ) :=
      .cons (sendOpt, (g, (msg.senderRatchetKey, (c, (rc, (ckR, hop2AuxEnc (ℓ := ℓ) aux')))))) ρ
    rw [show (Expr.fst (Expr.v0 (O := AOps))).eval ρOuter = sendOpt from rfl]
    dsimp only [hop2FinishNoneOut]; rw [show P.C = C from rfl]
    cases hrc_call : rootCreateChain C rkM msg.senderRatchetKey (KeyPair.generate C rc).privateKey with
    | error _ => simp only [sendOpt, hrc_call, comp_eval_ret]; rfl
    | ok pair =>
      rcases pair with ⟨rk', ck⟩
      simp only [show sendOpt = some (rk', ck.key) by simp [sendOpt, hrc_call]]
      let ρ2 : Env ([.prod BV256 BV256, tOuter] ++ Γ) := .cons (rk', ck.key)
        (.cons (some (rk', ck.key), (g, (msg.senderRatchetKey, (c, (rc, (ckR, hop2AuxEnc (ℓ := ℓ) aux')))))) ρ)
      have hfin := finishHop2DHAtomicC_eval_and_inv M hM
        (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
        (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst .v0)
        (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) (.snd .v0)
        (.pair .none (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) .none))
        ρ2 idA idB g sc c msg rc rk' ckR ck.key ⟨none, rc, none⟩
        rfl rfl rfl rfl rfl rfl rfl rfl hg hsc htry hnone
      rw [comp_eval_bind, hfin.1, pure_bind]; rfl
  · dsimp only [hop2FinishNoneOut] at hout; rw [show P.C = C from rfl] at hout
    cases hrc_call : rootCreateChain C rkM msg.senderRatchetKey (KeyPair.generate C rc).privateKey with
    | error _ => rw [hrc_call] at hout; simp at hout
    | ok pair =>
      rcases pair with ⟨rk', ck⟩; rw [hrc_call] at hout
      exact (finishHop2DHAtomicC_eval_and_inv M hM gE srkE cE rcE (sPureOp (.bv256Lit rk') .unit) ckRE
        (sPureOp (.bv256Lit ck.key) .unit) (.pair .none (.pair rcE .none)) ρ idA idB g sc c msg rc rk' ckR ck.key
        ⟨none, rc, none⟩ hgE hsrkE hcE hrcE rfl hckRE rfl (by simp [Expr.eval, hrcE, hop2UpdEnc])
        hg hsc htry hnone).2 st' t' i' m' uOpt hout

theorem hop2LazyC_eval
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → CryptoVerification.E2E.Hop2Comp Pt (BitVec 256)}
    (hM : Hop2EvalSpec M stepOf) (L : ℕ) {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT)
    (ρ : Env Γ) (gs : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (aux : Hop2Aux Pt) (t : ℕ) (Q : Pt) (hlazy : aux.lazy.length ≤ L)
    (hauxE : auxE.eval ρ = hop2AuxEnc (ℓ := ℓ) aux) (htE : tE.eval ρ = t) (hqE : qE.eval ρ = Q) :
    (hop2LazyC M L auxE tE qE).eval ρ =
      ((fun r : BitVec 256 × (GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt) =>
          (r.1, hop2AuxEnc (ℓ := ℓ) r.2.2)) <$> (hop2Lazy (Pt := Pt) (ℓ := ℓ) t Q).run (gs, aux)) ∧
    (∀ r ∈ support ((hop2Lazy (Pt := Pt) (ℓ := ℓ) t Q).run (gs, aux)),
      r.2.1 = gs ∧ r.2.2.lazy.length ≤ aux.lazy.length + 1 ∧ r.2.2.made = aux.made) := by
  let tOuter : Ty ASig := .prod (hop2AuxTy ℓ Pt) (.prod .nat PtT)
  let ρ1 : Env ([tOuter] ++ Γ) := .cons (hop2AuxEnc (ℓ := ℓ) aux, (t, Q)) ρ
  have hlk := eval_hop2LookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) L (auxLazy (.fst .v0)) (.fst (.snd .v0)) (.snd (.snd .v0)) ρ1
    aux.lazy t Q hlazy rfl rfl rfl
  refine ⟨?_, fun r hr => ?_⟩
  · unfold hop2LazyC hop2Lazy
    rw [comp_eval_bind_ret, show (Expr.pair auxE (.pair tE qE)).eval ρ = (hop2AuxEnc (ℓ := ℓ) aux, (t, Q)) by
      simp [Expr.eval, hauxE, htE, hqE], comp_eval_caseOpt, hlk, StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only; cases aux.lazy.lookup (t, Q) with
    | none =>
      simp only [comp_eval_bind, hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, draw256Coin_eval,
        StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
        map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, hop2Unif]
      exact bind_congr fun _ => by cases aux; rfl
    | some _ => simp [comp_eval_ret, StateT.run_pure, Expr.eval, Expr.v0, Expr.v1]
  · unfold hop2Lazy at hr; rw [StateT.run_bind, StateT.run_get, pure_bind] at hr; dsimp only at hr
    cases hfound : aux.lazy.lookup (t, Q) with
    | none =>
      rw [hfound] at hr
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, mem_support_bind_iff] at hr
      obtain ⟨_, -, hr⟩ := hr; supp_norm; subst hr; exact ⟨rfl, by simp, rfl⟩
    | some _ => rw [hfound, StateT.run_pure] at hr; supp_norm; subst hr; exact ⟨rfl, Nat.le_succ _, rfl⟩

theorem hop2SendHalfSomeC_eval
    (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (extractPtPrfIface ℓ Pt))
    {stepOf : BitVec 256 → Pt → CryptoVerification.E2E.Hop2Comp Pt (BitVec 256)}
    (hM : Hop2EvalSpec M stepOf) (k : ℕ) {Γ : List (Ty ASig)}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (jE : Expr AOps Γ .nat) (q'E : Expr AOps Γ PtT) (ρ : Env Γ)
    {PQC : Type} [SampleableType PQC] (P : Params Bytes PQC) (hPC : P.C = C)
    (chall : BitVec 256 × BitVec 256) (j : ℕ) (Q' : Pt)
    (srk : PublicKey) (our' : CryptoGames.LibsignalSession.PrivateKey)
    (hchallE : challE.eval ρ = chall) (hjE : jE.eval ρ = j) (hq'E : q'E.eval ρ = Q') :
    (hop2SendHalfSomeC M k challE jE q'E).eval ρ =
      hop2SendHalf P ⟨k, chall, stepOf chall.1⟩ (some j) 0 srk our' Q' := by
  unfold hop2SendHalfSomeC hop2SendHalf
  rw [comp_eval_bind_ret, show (Expr.pair challE (.pair jE q'E)).eval ρ = (chall, (j, Q')) by
    simp [Expr.eval, hchallE, hjE, hq'E]]
  let tOuter : Ty ASig := .prod (hop2ChallTy ℓ Pt) (.prod .nat PtT)
  let ρ1 : Env ([tOuter] ++ Γ) := .cons (chall, (j, Q')) ρ
  rw [comp_eval_ite, show (sGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) .ptIsZero (.snd (.snd .v0))).eval ρ1 = decide (Q' = 0) by
    simp only [eval_sGroupOp, ReductionDsl.AtomicGroupOp.eval, Expr.eval, Expr.v0]; rfl]
  by_cases hQ0 : Q' = 0
  · simp only [hQ0, decide_true, ↓reduceIte, comp_eval_ret, Expr.eval]
  · simp only [hQ0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [comp_eval_ite, show (Expr.lt (.fst (.snd (Expr.v0 (O := AOps)))) (.nat k)).eval ρ1 = decide (j < k) from rfl]
    by_cases hlt : j < k
    · simp only [hlt, decide_true, ↓reduceIte, comp_eval_bind,
        hM.embedCoin_eq, compCoinToPrf_eval_eq_liftM, draw256Coin_eval, hop2Unif]
      exact bind_congr fun _ => by
        simp only [comp_eval_ret, Expr.eval, Expr.v0, Expr.v1, Env.get, eval_sPureOp,
          ReductionDsl.AtomicPureOp.eval]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [comp_eval_ite, show (Expr.eqN (.fst (.snd (Expr.v0 (O := AOps)))) (.nat k)).eval ρ1 = decide (j = k) from rfl]
      by_cases heqk : j = k
      · subst heqk
        simp only [decide_true, ↓reduceIte, comp_eval_ret, Expr.eval, Expr.v0, Env.get, eval_sPureOp,
          ReductionDsl.AtomicPureOp.eval]
      · simp only [heqk, decide_false, Bool.false_eq_true, ↓reduceIte, comp_eval_bind]
        have hstep := hM.stepC_eval (.fst (.fst .v0)) (.snd (.snd .v0)) ρ1
        rw [show (Expr.fst (.fst (Expr.v0 (O := AOps)))).eval ρ1 = chall.1 from rfl,
          show (Expr.snd (.snd (Expr.v0 (O := AOps)))).eval ρ1 = Q' from rfl] at hstep
        rw [hstep]; exact bind_congr fun _ => by
          simp only [comp_eval_ret, Expr.eval, Expr.v0, Env.get,
            eval_sGroupOp, ReductionDsl.AtomicGroupOp.eval, hPC, expandPRG]


end Hop2AtomicOps
section TightE2EHelpers

open CryptoGames.SM (posSender boolEq)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (cost_bytesEqE e2eRecCt e2eRecPos
  e2eGsTrans e2eGsSt e2eGsWin e2eInTransitE cost_e2eSafeInjE_le cost_ratchetKeyAdmissibleE cost_smRRecvE)

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noKemKeyGenExpr_hop2InitGsE2EE (idA idB : IdentityKey) :
    NoKemKeyGenExpr (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB) = true := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noKemKeyGenExpr_dlPreE2EE (q : ℕ) :
    NoKemKeyGenExpr (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) = true := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noKemKeyGenExpr_dlPostE2EE (q : ℕ) :
    NoKemKeyGenExpr (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q) = true := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noKemKeyGenExpr_ijPreE2EE (q Δ : ℕ) :
    NoKemKeyGenExpr (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ) = true := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noKemKeyGenExpr_ijPostHop2E2EE (q Δ qep : ℕ) :
    NoKemKeyGenExpr (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ qep) = true := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noKemKeyGenExpr_hop2BadAtE2EE :
    NoKemKeyGenExpr (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)) = true := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noKemKeyGenExpr_needsDHE2EE :
    NoKemKeyGenExpr (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)) = true := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noKemKeyGenExpr_hasSenderChainE2EE :
    NoKemKeyGenExpr (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)) = true := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noKemKeyGenExpr_sendHalfRealE2EE :
    NoKemKeyGenExpr (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)) = true := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noKemKeyGenExpr_prepHop2DHStateE2EE :
    NoKemKeyGenExpr (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT)) = true := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem cost_ijPreE2EE_tight (q Δ : ℕ) :
    (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ).cost ≤
      400 + (ℓ / 32 + 1) + 85 * q + bits Δ := by
  let t0 : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))
  have hm34 : max (1 + 1 + 1) (1 + 1 + 1 + 1) = 4 := rfl
  have hsinj := cost_e2eSafeInjE_le (ℓ := ℓ) (O' := EOps) Δ (.fst .v0 : Expr EOps [t0] (e2eGsTy ℓ))
  simp only [ijPreE2EE, e2eInTransitE, e2eGsTrans, e2eRecPos, e2eRecCt, posSender, boolEq,
    cost_bytesEqE, orE, isSomeE, otherE, pGet, e2eGsSt, e2eGsWin,
    cost_ratchetKeyAdmissibleE, cost_smRRecvE, Expr.cost, Expr.v0, Expr.v1, hm34] at hsinj ⊢
  bound_solve

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem cost_ijPostHop2E2EE_tight (q Δ qep : ℕ) :
    (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q Δ qep).cost ≤
      1020 + 290 * q + bits Δ + bits (qep + 1) := by
  rdsl_ub! using [cost_e2eTrivialE_le (ℓ := ℓ) (O' := EOps) q Δ,
    cost_e2eAcceptE_le (ℓ := ℓ) (O' := EOps) q, cost_e2eGsSetWin_le (ℓ := ℓ) (O' := EOps)]

end TightE2EHelpers

section TightHop2AtomicOps

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "HMode" => Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private theorem cost_hop2LookupE_tight {Γ : List (Ty ASig)} (L : ℕ)
    (lE : Expr AOps Γ (.list (hop2EntryTy ℓ Pt))) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    (hop2LookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) L lE tE qE).cost ≤ lE.cost + tE.cost + qE.cost + 26 * L + 20 := by
  have hmax3 : max 3 1 = 3 := rfl
  simp only [hop2LookupE, Expr.cost, Expr.v0, Expr.v1, Expr.v2,
    cost_sGroupOp, ReductionDsl.AtomicGroupOp.cost, Nat.reduceAdd, hmax3]; bound_solve

theorem cost_finishHop2DHAtomicC_tight {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rk2E ckRE ckSE : Expr AOps Γ BV256)
    (updE : Expr AOps Γ (hop2UpdTy ℓ Pt)) :
    (finishHop2DHAtomicC M gE srkE cE rcE rk2E ckRE ckSE updE).cost ≤
      gE.cost + srkE.cost + cE.cost + 2 * rcE.cost + rk2E.cost + ckRE.cost + ckSE.cost +
        updE.cost + 5104015 + 8 * (ℓ / 32 + 1) + 750 := by
  have hprep := (liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ (noKemKeyGenExpr_prepHop2DHStateE2EE (ℓ := ℓ))).trans
    (cost_prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hmc := @M.embedCoin_cost
  rdsl_ub! keeping [liftExpr, drReceiveAtomicC] using [hprep, hmc, wk1Expr_cost, drReceiveAtomicC_cost_exact]

private theorem cost_hop2FinishNoneC_tight {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) {Γ : List (Ty ASig)} (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK)
    (cE : Expr AOps Γ (B 32)) (rcE rkME ckRE : Expr AOps Γ BV256) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) :
    (hop2FinishNoneC M gE srkE cE rcE rkME ckRE auxE).cost ≤
      gE.cost + 2 * srkE.cost + cE.cost + 2 * rcE.cost + rkME.cost + ckRE.cost + auxE.cost +
        5104015 + 8 * (ℓ / 32 + 1) + 950 := by
  have hs := (liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ (noKemKeyGenExpr_sendHalfRealE2EE (ℓ := ℓ))).trans
    (cost_sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  rdsl_ub! keeping [liftExpr, finishHop2DHAtomicC] using [hs, wk1Expr_cost, cost_finishHop2DHAtomicC_tight M]

private theorem cost_hop2LazyC_tight {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (L : ℕ) {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (qE : Expr AOps Γ PtT) :
    (hop2LazyC M L auxE tE qE).cost ≤ auxE.cost + tE.cost + qE.cost + 26 * L + 100 := by
  have hmc := @M.embedCoin_cost
  rdsl_ub! keeping [hop2LookupE, auxConsLazy] using [hmc, draw256Coin_cost, cost_hop2LookupE_tight, cost_auxConsLazy]

private theorem cost_hop2DHC_tight {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (tE : Expr AOps Γ .nat) (coinsE : Expr AOps Γ BV256)
    (gE : Expr AOps Γ GhostStT) (srkE : Expr AOps Γ PK) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2DHC M q k challE auxE tE coinsE gE srkE cE rcE).cost ≤
      challE.cost + auxE.cost + tE.cost + coinsE.cost + 2 * gE.cost + 2 * srkE.cost +
        cE.cost + rcE.cost + 5104015 + 8 * (ℓ / 32 + 1) + 52 * q + 3 * bits k + 3000 := by
  have hsc := (liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ (noKemKeyGenExpr_hasSenderChainE2EE (ℓ := ℓ))).trans
    (cost_hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hbkp1 := bits_succ_le k; have hst := @M.stepC_cost
  rdsl_ub! keeping [liftExpr, dhTargetPtAtomicE, hop2LookupE, hop2LazyC, hop2FinishNoneC,
      hop2SendHalfSomeC, finishHop2DHAtomicC]
    using [hsc, hbkp1, hst, wk1Expr_cost, cost_dhTargetPtAtomicE, cost_hop2LookupE_tight,
      cost_hop2LazyC_tight M q, cost_hop2FinishNoneC_tight M, cost_hop2SendHalfSomeC M k,
      cost_finishHop2DHAtomicC_tight M, cost_sGroupOp]

private theorem cost_hop2RecvC_tight {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q k : ℕ) {Γ : List (Ty ASig)} (challE : Expr AOps Γ (hop2ChallTy ℓ Pt))
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (gE : Expr AOps Γ GhostStT)
    (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    (hop2RecvC M q k challE auxE gE cE rcE).cost ≤
      challE.cost + auxE.cost + gE.cost + cE.cost + rcE.cost +
        5104015 + 10 * (ℓ / 32 + 1) + 52 * q + 3 * bits k + 3500 := by
  have hnd := (liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) _ (noKemKeyGenExpr_needsDHE2EE (ℓ := ℓ))).trans
    (cost_needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))
  have hmc := @M.embedCoin_cost
  rdsl_ub! keeping [liftExpr, drReceiveAtomicC, hop2DHC, AtomicSessionBridge.renExpr]
    using [hnd, hmc, wk1Expr_cost, renExpr_cost, cost_hop2DHC_tight M q k,
      drReceiveAtomicC_cost_exact, cost_sPureOp]

end TightHop2AtomicOps

section Hop2Reductions

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "liftE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "liftCC" => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
local notation "HMode" => Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "EPlainT" => CryptoVerification.E2E.Costed.PlainT
local notation "EBV512" => CryptoVerification.E2E.Costed.BV512
local notation "EsmRT" => CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT
local notation "Gs" => GameState (GhostState Bytes) (Plain ℓ) Bytes

@[expose] def stS {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2FullStTy ℓ Pt)) : Expr AOps Γ BV256 := .fst e
@[expose] def stGs {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2FullStTy ℓ Pt)) :
    Expr AOps Γ (liftTy (Pt := Pt) (e2eGsTy ℓ)) := .fst (.snd e)
@[expose] def stAux {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2FullStTy ℓ Pt)) :
    Expr AOps Γ (hop2AuxTy ℓ Pt) := .fst (.snd (.snd e))
@[expose] def stChall {Γ : List (Ty ASig)} (e : Expr AOps Γ (hop2FullStTy ℓ Pt)) :
    Expr AOps Γ (hop2ChallTy ℓ Pt) := .snd (.snd (.snd e))

@[expose] def stMk {Γ : List (Ty ASig)} (sE : Expr AOps Γ BV256)
    (gsE : Expr AOps Γ (liftTy (Pt := Pt) (e2eGsTy ℓ))) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) : Expr AOps Γ (hop2FullStTy ℓ Pt) :=
  .pair sE (.pair gsE (.pair auxE challE))

local notation "S_S" => stS C K Dh encPt encT decT lam
local notation "S_Gs" => stGs C K Dh encPt encT decT lam
local notation "S_Aux" => stAux C K Dh encPt encT decT lam
local notation "S_Ch" => stChall C K Dh encPt encT decT lam
local notation "S_Mk" => stMk C K Dh encPt encT decT lam

@[expose] def hop2FullEnc (s : BitVec 256) (chall : BitVec 256 × BitVec 256)
    (ga : Gs × Hop2Aux Pt) : (hop2FullStTy ℓ Pt).denote :=
  (s, (liftVal (Pt := Pt) (e2eGsEnc ga.1), (hop2AuxEnc (ℓ := ℓ) ga.2, chall)))

omit [SampleableType Pt] in
theorem eval_auxSetBad {Γ : List (Ty ASig)}
    (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (badE : Expr AOps Γ .bool) (ρ : Env Γ)
    (aux : Hop2Aux Pt) (b : Bool)
    (haux : auxE.eval ρ = hop2AuxEnc (ℓ := ℓ) aux) (hb : badE.eval ρ = b) :
    (auxSetBad (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) auxE badE).eval ρ =
      hop2AuxEnc (ℓ := ℓ) { aux with bad := b } := by
  simp only [auxSetBad, auxMk, auxLazy, auxMade, auxIdx, auxCoins, Expr.eval, Expr.v0, Env.get, haux, hb]; rfl

omit [SampleableType Pt] in
theorem eval_auxBad {Γ : List (Ty ASig)} (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt)) (ρ : Env Γ)
    (aux : Hop2Aux Pt) (haux : auxE.eval ρ = hop2AuxEnc (ℓ := ℓ) aux) :
    (auxBad (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) auxE).eval ρ = aux.bad := by
  simp only [auxBad, Expr.eval, haux]; rfl

@[expose] def hop2DlArmC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} (M : HMode I) (q k : ℕ) :
    Comp AOps I [.prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))] (.prod (smRT GhostStT) (hop2FullStTy ℓ Pt)) :=
  .caseSum
    (.letE (.pair (S_Gs (.fst .v0)) (.snd .v0))
      (wk1Expr (liftE (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q))))
    (.ret (.pair (.fst .v0) (S_Mk (S_S (.fst .v1)) (.snd .v0) (S_Aux (.fst .v1)) (S_Ch (.fst .v1)))))
    (.bind (M.embedCoin (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (.bind (hop2RecvC M q k (S_Ch (.fst .v2)) (S_Aux (.fst .v2)) (.fst .v1) (.snd (.snd .v2)) .v0)
        (.caseOpt (.fst .v0)
          (let postNone := Expr.letE (.pair (.pair (S_Gs (.fst .v3)) (.snd .v3)) (.pair (.snd .v2) .none))
             (wk1Expr (liftE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
           .ret (.pair (.fst postNone) (S_Mk (S_S (.fst .v3)) (.snd postNone) (.snd .v0) (S_Ch (.fst .v3)))))
          (let postSome := Expr.letE (.pair (.pair (S_Gs (.fst .v4)) (.snd .v4)) (.pair (.snd .v3) (.some (.fst .v0))))
             (wk1Expr (liftE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)))
           let badAtB := Expr.letE (.pair (S_S (.fst .v4)) (.pair (.fst .v3) (.snd (.snd .v4))))
             (wk1Expr (liftE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
           let aux' := auxSetBad (hop2CommitE (.snd .v1) (.fst (.snd .v4)) (.snd .v0)) (orE (auxBad (.snd .v1)) badAtB)
           .ret (.pair (.fst postSome) (S_Mk (S_S (.fst .v4)) (.snd postSome) aux' (S_Ch (.fst .v4))))))))

theorem queries_hop2DlArmC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} (M : HMode I) (q k : ℕ) :
    (hop2DlArmC C K Dh encPt encT decT lam M q k).queries M.wq (fun _ => 0) ≤ M.qStep := by
  simp only [hop2DlArmC, Comp.queries, M.embedCoin_queries, Nat.zero_add, Nat.zero_max, Nat.max_zero]
  exact queries_hop2RecvC M q k _ _ _ _ _

private theorem liftES9 {Γ : List (Ty ESig)} {t : Ty ESig} {b : ℕ}
    (e : Expr EOps Γ t) (hb : e.size ≤ b) : (liftE e).size ≤ 9 * b :=
  (liftExpr_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) e).trans (Nat.mul_le_mul_left 9 hb)

private theorem liftEC_exact {Γ : List (Ty ESig)} {t : Ty ESig} {b : ℕ}
    (e : Expr EOps Γ t) (hno : SessionCostExactDefs.NoKemKeyGenExpr e = true) (hb : e.cost ≤ b) :
    (liftE e).cost ≤ b :=
  (liftExpr_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) e hno).trans hb

private theorem liftCS9 {Γ : List (Ty ESig)} {t : Ty ESig} {b : ℕ}
    (c : Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt)) Γ t) (hb : c.size ≤ b) :
    (liftCC c).size ≤ 9 * b :=
  (liftCompCoins_size_le (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl c).trans (Nat.mul_le_mul_left 9 hb)

private theorem liftCC_exact {Γ : List (Ty ESig)} {t : Ty ESig} {b : ℕ}
    (c : Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt)) Γ t)
    (hno : SessionCostExactDefs.NoKemKeyGenComp c = true) (hb : c.cost ≤ b) :
    (liftCC c).cost ≤ b :=
  (liftCompCoins_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl c hno).trans hb

theorem size_hop2DlArmC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} (M : HMode I) (q k : ℕ) :
    (hop2DlArmC C K Dh encPt encT decT lam M q k).size ≤ 155 * bits q + 3 * bits k + 3560000 := by
  have hpre := liftES9 (ℓ := ℓ) C K Dh encPt encT decT lam _ (SpkLeakRedRInDefs.size_dlPreE2EE (Pt := Pt) q)
  have hpost := liftES9 (ℓ := ℓ) C K Dh encPt encT decT lam _ (SpkLeakRedRInDefs.size_dlPostE2EE (Pt := Pt) q)
  have hbad := liftES9 (ℓ := ℓ) C K Dh encPt encT decT lam _ (size_hop2BadAtE2EE (Pt := Pt))
  have hms := @M.embedCoin_size
  rdsl_ub! keeping [liftExpr, hop2RecvC, hop2CommitE, auxSetBad]
    using [hpre, hpost, hbad, hms, draw256Coin_size, wk1Expr_size, size_hop2RecvC M q k,
      size_hop2CommitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      size_auxSetBad (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)]

theorem compCoinToPrf_hop2DlArmC (q k : ℕ) :
    compCoinToPrf (hop2DlArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam (prgCoinMode (ℓ := ℓ) (Pt := Pt)) q k) =
      hop2DlArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam (prgLiftedMode (ℓ := ℓ) (Pt := Pt)) q k := rfl

@[expose] def hop2IjArmC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} (M : HMode I) (q qep k : ℕ) :
    Comp AOps I [.prod (hop2FullStTy ℓ Pt) (.prod .bool (B 32))] (.prod (smRT GhostStT) (hop2FullStTy ℓ Pt)) :=
  .caseSum
    (.letE (.pair (S_Gs (.fst .v0)) (.snd .v0))
      (wk1Expr (liftE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1)))))
    (.ret (.pair (.fst .v0) (S_Mk (S_S (.fst .v1)) (.snd .v0) (S_Aux (.fst .v1)) (S_Ch (.fst .v1)))))
    (.bind (M.embedCoin (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))
      (.bind (hop2RecvC M q k (S_Ch (.fst .v2)) (S_Aux (.fst .v2)) .v1 (.snd (.snd .v2)) .v0)
        (.caseOpt (.fst .v0)
          (let postNone := Expr.letE (.pair (.pair (S_Gs (.fst .v3)) (.snd .v3)) .none)
             (wk1Expr (liftE (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep)))
           .ret (.pair (.fst postNone) (S_Mk (S_S (.fst .v3)) (.fst (.snd postNone)) (.snd .v0) (S_Ch (.fst .v3)))))
          (let postSome := Expr.letE (.pair (.pair (S_Gs (.fst .v4)) (.snd .v4)) (.some (.fst .v0)))
             (wk1Expr (liftE (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep)))
           let badAtB := Expr.letE (.pair (S_S (.fst .v4)) (.pair .v3 (.snd (.snd .v4))))
             (wk1Expr (liftE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))))
           let aux1 := auxSetBad (.snd .v1) (orE (auxBad (.snd .v1)) badAtB)
           let aux' := .ite (.snd (.snd postSome)) (hop2CommitE aux1 (.fst (.snd .v4)) (.snd .v0)) aux1
           .ret (.pair (.fst postSome) (S_Mk (S_S (.fst .v4)) (.fst (.snd postSome)) aux' (S_Ch (.fst .v4))))))))

theorem queries_hop2IjArmC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} (M : HMode I) (q qep k : ℕ) :
    (hop2IjArmC C K Dh encPt encT decT lam M q qep k).queries M.wq (fun _ => 0) ≤ M.qStep := by
  simp only [hop2IjArmC, Comp.queries, M.embedCoin_queries, Nat.zero_add, Nat.zero_max, Nat.max_zero]
  exact queries_hop2RecvC M q k _ _ _ _ _

theorem size_hop2IjArmC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} (M : HMode I) (q qep k : ℕ) :
    (hop2IjArmC C K Dh encPt encT decT lam M q qep k).size ≤
      236 * bits q + 45 * bits (qep + 1) + 3 * bits k + 3590000 := by
  have hpre := liftES9 (ℓ := ℓ) C K Dh encPt encT decT lam _ (SpkLeakRedRInDefs.size_ijPreE2EE (Pt := Pt) q (2 + 1))
  have hpost := liftES9 (ℓ := ℓ) C K Dh encPt encT decT lam _ (size_ijPostHop2E2EE (Pt := Pt) q (2 + 1) qep)
  have hbad := liftES9 (ℓ := ℓ) C K Dh encPt encT decT lam _ (size_hop2BadAtE2EE (Pt := Pt))
  have hms := @M.embedCoin_size
  rdsl_ub! keeping [liftExpr, hop2RecvC, hop2CommitE, auxSetBad]
    using [hpre, hpost, hbad, hms, draw256Coin_size, wk1Expr_size, size_hop2RecvC M q k,
      size_hop2CommitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam),
      size_auxSetBad (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)]

theorem compCoinToPrf_hop2IjArmC (q qep k : ℕ) :
    compCoinToPrf (hop2IjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam (prgCoinMode (ℓ := ℓ) (Pt := Pt)) q qep k) =
      hop2IjArmC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam (prgLiftedMode (ℓ := ℓ) (Pt := Pt)) q qep k := rfl

@[expose] def hop2StepC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} (M : HMode I) (q qep k : ℕ) :
    Comp AOps I [hop2FullStTy ℓ Pt, smQT] (.prod (smRT GhostStT) (hop2FullStTy ℓ Pt)) :=
  let CoinI := coinOnlyIface ℓ Pt
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) CoinI
  let trBody : Comp EOps (coinE2EIface CoinI) [.prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.opt EBV512)))]
      (.prod EsmRT (e2eGsTy ℓ)) := drTrArmC hooks coins q (2 + 1) qep (.fst .v0) (.snd .v0)
  let chBody : Comp EOps (coinE2EIface CoinI) [.prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.prod EPlainT (.opt EBV512))))]
      (.prod EsmRT (e2eGsTy ℓ)) := drChArmC hooks coins q (2 + 1) qep (.fst .v0) (.snd .v0)
  let crBody : Comp EOps (coinE2EIface CoinI) [.prod (e2eGsTy ℓ) .bool] (.prod EsmRT (e2eGsTy ℓ)) :=
    drCrArmC q (.fst .v0) (.snd .v0)
  .caseSum .v1
    (.bind (.ret (.pair (S_Gs .v1) .v0))
      (.bind (M.embedCoin (wk1Comp (liftCC trBody)))
        (.ret (.pair (.fst .v0) (S_Mk (S_S .v3) (.snd .v0) (S_Aux .v3) (S_Ch .v3))))))
    (.caseSum .v0
      (.bind (.ret (.pair (S_Gs .v2) .v0))
        (.bind (M.embedCoin (wk1Comp (liftCC chBody)))
          (.ret (.pair (.fst .v0) (S_Mk (S_S .v4) (.snd .v0) (S_Aux .v4) (S_Ch .v4))))))
      (.caseSum .v0
        (.bind (.ret (.pair .v3 .v0)) (wk1Comp (hop2DlArmC C K Dh encPt encT decT lam M q k)))
        (.caseSum .v0
          (.bind (.ret (.pair .v4 .v0)) (wk1Comp (hop2IjArmC C K Dh encPt encT decT lam M q qep k)))
          (.bind (.ret (.pair (S_Gs .v4) .v0))
            (.bind (M.embedCoin (wk1Comp (liftCC crBody)))
              (.ret (.pair (.fst .v0) (S_Mk (S_S .v6) (.snd .v0) (S_Aux .v6) (S_Ch .v6)))))))))

theorem queries_hop2StepC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} (M : HMode I) (q qep k : ℕ) :
    (hop2StepC C K Dh encPt encT decT lam M q qep k).queries M.wq (fun _ => 0) ≤ M.qStep := by
  have hdl := queries_hop2DlArmC C K Dh encPt encT decT lam M q k
  have hij := queries_hop2IjArmC C K Dh encPt encT decT lam M q qep k
  simp only [hop2StepC, Comp.queries, M.embedCoin_queries, wk1Comp_queries]; bound_solve

theorem size_hop2StepC {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} (M : HMode I) (q qep k : ℕ) :
    (hop2StepC C K Dh encPt encT decT lam M q qep k).size ≤
      445 * bits q + 36 * bits qep + 45 * bits (qep + 1) + 6 * bits k + 7535000 := by
  let CoinI := coinOnlyIface ℓ Pt
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) CoinI
  let tTr : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.opt EBV512)))
  let tCh : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod EPlainT (.prod EPlainT (.opt EBV512))))
  let tCr : Ty ESig := .prod (e2eGsTy ℓ) .bool
  have h512 : ∀ {Γ'}, (coins.draw512 (Γ := Γ')).size ≤ 4 := fun {_} => by change 2 ≤ 4; decide
  have htr := liftCS9 C K Dh encPt encT decT lam _
    (drTrArmC_spqr_size_le coins h512 q (2 + 1) qep (.fst .v0 : Expr EOps [tTr] _) (.snd .v0))
  have hch := liftCS9 C K Dh encPt encT decT lam _
    (drChArmC_spqr_size_le coins h512 q (2 + 1) qep (.fst .v0 : Expr EOps [tCh] _) (.snd .v0))
  have hcr := liftCS9 C K Dh encPt encT decT lam _
    (drCrArmC_size_le (I := coinE2EIface CoinI) (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
      (decT := decT) (encT := encT) q (.fst .v0 : Expr EOps [tCr] _) (.snd .v0))
  have hdl := size_hop2DlArmC C K Dh encPt encT decT lam M q k
  have hij := size_hop2IjArmC C K Dh encPt encT decT lam M q qep k
  have hb3 : bits (2 + 1) = 2 := by decide
  dsimp only [hooks, coins, CoinI] at htr hch hcr
  simp only [hop2StepC, Comp.size, M.embedCoin_size, wk1Comp_size, stMk, stS, stGs, stAux, stChall,
    Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v6, hb3] at htr hch hcr ⊢
  bound_solve

theorem compCoinToPrf_hop2StepC (q qep k : ℕ) :
    compCoinToPrf (hop2StepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam (prgCoinMode (ℓ := ℓ) (Pt := Pt)) q qep k) =
      hop2StepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam (prgLiftedMode (ℓ := ℓ) (Pt := Pt)) q qep k := by
  simp only [hop2StepC, compCoinToPrf, compCoinToPrf_wk1Comp, compCoinToPrf_hop2DlArmC, compCoinToPrf_hop2IjArmC]; rfl

@[expose] def hop2InitBodyC (k : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod BV256 (hop2ChallTy ℓ Pt)] (.prod .unit (hop2FullStTy ℓ Pt)) :=
  let dB {Γ} := drawBoolCoin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)
  let d256 {Γ} := draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)
  .bind dB (.bind d256 (.bind d256 (.bind d256 (.bind d256 (.bind d256
    (let ck1E : Expr AOps _ BV256 := if k = 0 then (.snd (.snd .v6)) else .v0
     let i0E : Expr AOps _ PtT := sGroupOp .ptDh (.pair .v3 (sGroupOp .ptDh (.pair .v2 (sGroupOp .ptBase .unit))))
     let initArgE : Expr AOps _ _ :=
       .pair .v5 (.pair .v3 (.pair (.pair (sPureOp (.bv256Lit 0) .unit) ck1E) (.pair .v4 (.pair .v2 .v1))))
     let gs0E : Expr AOps _ (liftTy (Pt := Pt) (e2eGsTy ℓ)) :=
       .letE initArgE (wk1Expr (liftE (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) idA idB)))
     let aux0E : Expr AOps _ (hop2AuxTy ℓ Pt) :=
       auxMk .nil (.cons (.pair (.pair (.nat 0) i0E) ck1E) .nil) (.pair (.some (.nat 1)) (.some (.nat 0))) (.pair .v2 .v3) (.bool false)
     .ret (.pair .unit (S_Mk (.fst .v6) gs0E aux0E (.snd .v6)))))))))

@[expose] def hop2InitPrfC (k : ℕ) :
    Comp AOps (extractPtPrfIface ℓ Pt) [BV256] (.prod .unit (hop2FullStTy ℓ Pt)) :=
  let d256 {Γ} := draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)
  compCoinToPrf (.bind d256 (.bind d256 (.bind (.ret (.pair .v2 (.pair .v1 .v0)))
    (wk1Comp (hop2InitBodyC C K Dh encPt encT decT idA idB lam k)))))

theorem queries_hop2InitPrfC (k : ℕ) :
    (hop2InitPrfC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).queries (fun _ => 1) (fun _ => 0) = 0 :=
  queries_compCoinToPrf_zero _ (fun _ => 1)

theorem size_hop2InitBodyC (k : ℕ) :
    (hop2InitBodyC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).size ≤ 6000 := by
  have hgs := liftES9 (ℓ := ℓ) C K Dh encPt encT decT lam _ (size_hop2InitGsE2EE (Pt := Pt) idA idB)
  have hck1 : ∀ {Γ6 : List (Ty ASig)} (a b : Expr AOps Γ6 BV256),
      (if k = 0 then a else b).size ≤ max a.size b.size := fun a b => by split_ifs <;> bound_solve
  rdsl_ub [hop2InitBodyC, stMk, auxMk, ReductionDsl.AtomicPureOp.opSize]
    using [hgs, hck1, drawBoolCoin_size, draw256Coin_size, wk1Expr_size, size_sGroupOp, size_sPureOp]

theorem size_hop2InitPrfC (k : ℕ) :
    (hop2InitPrfC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).size ≤ 6100 := by
  rdsl_ub [hop2InitPrfC] using [size_compCoinToPrf, draw256Coin_size, wk1Comp_size, size_hop2InitBodyC]

@[expose] def hop2InitImpl (k : ℕ) (sc : BitVec 256 × (BitVec 256 × BitVec 256)) :
    Hop2Comp Pt (Unit × (GameState (GhostState Bytes) (Plain ℓ) Bytes × Hop2Aux Pt)) := do
  let P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  let b ← (liftM ($ᵗ Bool : ProbComp Bool) : Hop2Comp Pt Bool)
  let ck0 ← hop2Unif (Pt := Pt)
  let x ← hop2Unif (Pt := Pt)
  let alice ← hop2Unif (Pt := Pt)
  let pqr ← hop2Unif (Pt := Pt)
  let u1 ← hop2Unif (Pt := Pt)
  let ck1 := if k = 0 then sc.2.2 else u1
  let I0 := Dh.dh x (Dh.dh alice Dh.base)
  let spk := (KeyPair.generate P.C x).publicKey
  let sessA := ((SessionState.new currentVersion P.idA P.idB 0
    (P.spqr.init .a2b pqr)).addReceiverChain spk ⟨ck0, 0⟩).setSenderChain
    (KeyPair.generate P.C alice) ⟨ck1, 0⟩
  let stA : GhostState Bytes := ⟨.A, sessA.setUnacknowledgedPreKeyMessage, 0, [0]⟩
  let stB := P.initB ⟨0, ck0, x, alice, pqr⟩
  let initSt : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
    { st := fun Q => match Q with | .A => stA | .B => stB, b := b }
  let aux0 : Hop2Aux Pt :=
    { made := [((0, I0), ck1)]
      idx := fun Q => match Q with | .A => some 1 | .B => some 0
      coins := fun Q => match Q with | .A => alice | .B => x }
  return ((), (initSt, aux0))

theorem hop2InitBodyC_eval_and_inv (k : ℕ) (s : BitVec 256) (chall : BitVec 256 × BitVec 256) :
    (compCoinToPrf (hop2InitBodyC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k)).eval
      (.cons (s, chall) .nil) =
      Prod.map id (hop2FullEnc (ℓ := ℓ) s chall) <$>
        hop2InitImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB k (s, chall) ∧
    (∀ r ∈ support (hop2InitImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB k (s, chall)),
      SmReachBounded C K 0 r.2.1 ∧ Hop2AuxBounded 0 r.2.2) := by
  set P := paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB
  refine ⟨?_, fun r hr => ?_⟩
  · dsimp only [hop2InitBodyC, hop2InitImpl, compCoinToPrf]
    simp only [comp_eval_bind, comp_eval_ret, compCoinToPrf_eval_eq_liftM, drawBoolCoin_eval,
      draw256Coin_eval, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    have hunif : (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : Hop2Comp Pt (BitVec 256)) =
      hop2Unif (Pt := Pt) := rfl
    simp only [hunif]
    refine bind_congr fun b => bind_congr fun ck0 => bind_congr fun x =>
      bind_congr fun alice => bind_congr fun pqr => bind_congr fun u1 => ?_
    let ck1 : BitVec 256 := if k = 0 then chall.2 else u1
    let ρ6 : Env [BV256, BV256, BV256, BV256, BV256, .bool, .prod BV256 (hop2ChallTy ℓ Pt)] :=
      .cons u1 (.cons pqr (.cons alice (.cons x (.cons ck0 (.cons b (.cons (s, chall) .nil))))))
    have hck1Eval : (if k = 0 then (Expr.snd (.snd (.v6 (O := AOps)))) else .v0).eval ρ6 = ck1 := by
      dsimp only [ck1]; split_ifs <;> rfl
    have harg : (Expr.pair (O := AOps) .v5 (.pair .v3 (.pair (.pair (sPureOp (.bv256Lit 0) .unit)
        (if k = 0 then (.snd (.snd .v6)) else .v0)) (.pair .v4 (.pair .v2 .v1))))).eval ρ6 =
        liftVal (Pt := Pt) (t := hop2InitArgT ℓ) (b, (x, ((0, ck1), (ck0, (alice, pqr))))) := by
      simp only [pair_eval, hck1Eval]; rfl
    have hgsEval : (Expr.letE (.pair .v5 (.pair .v3 (.pair (.pair (sPureOp (.bv256Lit 0) .unit)
        (if k = 0 then (.snd (.snd .v6)) else .v0)) (.pair .v4 (.pair .v2 .v1)))))
        (wk1Expr (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT)
            (encT := encT) idA idB)))).eval ρ6 =
        liftVal (Pt := Pt) ((hop2InitGsE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT)
          (encT := encT) idA idB).eval (.cons (b, (x, ((0, ck1), (ck0, (alice, pqr))))) .nil)) := by
      rw [letE_eval, wk1Expr_eval, harg]
      exact liftExpr_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (hop2InitGsE2EE idA idB)
        (.cons (t := hop2InitArgT ℓ) (b, (x, ((0, ck1), (ck0, (alice, pqr))))) .nil)
    change pure ((Expr.pair _ _).eval ρ6) = _
    simp only [pair_eval, stMk, auxMk, hgsEval, eval_hop2InitGsE2EE idA idB b x 0 ck1 ck0 alice pqr]
    dsimp only [ck1]; split_ifs <;> rfl
  · dsimp only [hop2InitImpl] at hr
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨b, -, ck0, -, x, -, alice, -, pqr, -, u1, -, rfl⟩ := hr
    refine ⟨⟨⟨?_, partyReachInv_fixedSpk_initB C K idA idB ℓ x ((0, ck0), (alice, pqr))⟩,
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩⟩
    refine ⟨?_, ?_, fun rch hrch => ?_, fun rch hrch mk hmk => ?_, ?_⟩
    · simpa [P, paramsIdsWithSpqr, spqrV1SessionUniformCoins, SessionState.new,
        SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage] using topStateTight_init C.F K .a2b pqr
    · simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains]
    · simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains] at hrch
      subst hrch; simp [maxMessageKeys]
    · simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains] at hrch
      subst hrch; simp at hmk
    · simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains]

/-- Parameterized `CostedReduction` for `hop2Game` over any `Hop2Mode`. -/
@[expose] def hop2GameRed {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q qep k : ℕ) :
    CostedReduction AOps I (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (.prod BV256 (hop2ChallTy ℓ Pt)) .unit .bool .bool where
  σ := hop2FullStTy ℓ Pt
  init := M.embedCoin (hop2InitBodyC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k)
  handle := hop2StepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k
  finish := .ret (auxBad (stAux C K Dh encPt encT decT lam .v0))

theorem redCoinToPrf_hop2GameRed_prgCoinMode (q qep k : ℕ) :
    redCoinToPrf (hop2GameRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
      (prgCoinMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k) =
    hop2GameRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam
      (prgLiftedMode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) q qep k := by
  dsimp only [redCoinToPrf, hop2GameRed]; rw [compCoinToPrf_hop2StepC]; rfl

private theorem cost_hop2DlArmC_tight {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q k : ℕ) :
    (hop2DlArmC C K Dh encPt encT decT lam M q k).cost ≤
      5112000 + 12 * (ℓ / 32 + 1) + 790 * q + 3 * bits k := by
  have hpre := liftEC_exact C K Dh encPt encT decT lam _ (noKemKeyGenExpr_dlPreE2EE (ℓ := ℓ) q) (cost_dlPreE2EE (Pt := Pt) q)
  have hpost := liftEC_exact C K Dh encPt encT decT lam _ (noKemKeyGenExpr_dlPostE2EE (ℓ := ℓ) q) (cost_dlPostE2EE (Pt := Pt) q)
  have hbad := liftEC_exact C K Dh encPt encT decT lam _ (noKemKeyGenExpr_hop2BadAtE2EE (ℓ := ℓ)) (cost_hop2BadAtE2EE (Pt := Pt))
  have hmc := @M.embedCoin_cost
  rdsl_ub! keeping [liftExpr, hop2RecvC, hop2CommitE, auxSetBad]
    using [hpre, hpost, hbad, hmc, draw256Coin_cost, wk1Expr_cost, cost_hop2RecvC_tight M q k,
      cost_hop2CommitE, cost_auxSetBad]

private theorem cost_hop2IjArmC_tight {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q qep k : ℕ) :
    (hop2IjArmC C K Dh encPt encT decT lam M q qep k).cost ≤
      5113000 + 14 * (ℓ / 32 + 1) + 1010 * q + 3 * bits (qep + 1) + 3 * bits k := by
  have hpre := liftEC_exact C K Dh encPt encT decT lam _ (noKemKeyGenExpr_ijPreE2EE (ℓ := ℓ) q (2 + 1)) (cost_ijPreE2EE_tight (Pt := Pt) q (2 + 1))
  have hpost := liftEC_exact C K Dh encPt encT decT lam _ (noKemKeyGenExpr_ijPostHop2E2EE (ℓ := ℓ) q (2 + 1) qep) (cost_ijPostHop2E2EE_tight (Pt := Pt) q (2 + 1) qep)
  have hbad := liftEC_exact C K Dh encPt encT decT lam _ (noKemKeyGenExpr_hop2BadAtE2EE (ℓ := ℓ)) (cost_hop2BadAtE2EE (Pt := Pt))
  have hmc := @M.embedCoin_cost
  rdsl_ub! keeping [liftExpr, hop2RecvC, hop2CommitE, auxSetBad]
    using [hpre, hpost, hbad, hmc, draw256Coin_cost, wk1Expr_cost, cost_hop2RecvC_tight M q k,
      cost_hop2CommitE, cost_auxSetBad]

private theorem cost_hop2StepC_tight {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (M : HMode I) (q qep k : ℕ) :
    (hop2StepC C K Dh encPt encT decT lam M q qep k).cost ≤
      5115000 + 14 * (ℓ / 32 + 1) + 1015 * q + bits qep + 3 * bits (qep + 1) + 3 * bits k := by
  let CoinI := coinOnlyIface ℓ Pt
  let hooks := spqrDslHooks ℓ zeroPqxdhPrims C K decT encT
  let coins := coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) CoinI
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
    (drCrArmC_cost (I := coinE2EIface CoinI) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT)
      q (.fst .v0 : Expr EOps [tCr] (e2eGsTy ℓ)) (.snd .v0))
  have hdl := cost_hop2DlArmC_tight C K Dh encPt encT decT lam M q k
  have hij := cost_hop2IjArmC_tight C K Dh encPt encT decT lam M q qep k
  have hb3 : bits (2 + 1) = 2 := by decide
  dsimp only [hooks, coins, CoinI] at htr hch hcr
  simp only [hop2StepC, Comp.cost, M.embedCoin_cost, wk1Comp_cost, stMk, stS, stGs, stAux, stChall,
    Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v6, hb3] at htr hch hcr ⊢
  have hArith : ∀ {ctr cch cdl cij ccr qℓ bqep bqep1 bk : ℕ},
      ctr ≤ 1 + 1 + (1 + 1) + 69000 + 10 * (qℓ + 1) + 135 * q + 2 * 2 + bqep →
      cch ≤ 1 + 1 + (1 + 1) + 69200 + 10 * (qℓ + 1) + 135 * q + 3 * 2 + bqep →
      cdl ≤ 5112000 + 12 * (qℓ + 1) + 790 * q + 3 * bk →
      cij ≤ 5113000 + 14 * (qℓ + 1) + 1010 * q + 3 * bqep1 + 3 * bk →
      ccr ≤ 1 + 1 + (1 + 1) + 75 * q + 550 →
      1 + max (1 + 1 + 1 + 1 + 1 + 1 + (ctr + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + 1 + 1 + (1 + 1 + 1 + 1) + 1) + 1) + 1) + 1 + 1) + 1) + 1)
        (1 + max (1 + 1 + 1 + 1 + 1 + 1 + (cch + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + 1 + 1 + (1 + 1 + 1 + 1) + 1) + 1) + 1) + 1 + 1) + 1) + 1)
          (1 + max (1 + 1 + 1 + 1 + cdl + 1)
            (1 + max (1 + 1 + 1 + 1 + cij + 1)
              (1 + 1 + 1 + 1 + 1 + 1 + (ccr + (1 + 1 + (1 + 1 + (1 + 1 + (1 + 1 + 1 + 1 + (1 + 1 + 1 + 1) + 1) + 1) + 1) + 1 + 1) + 1) + 1) + 1) + 1) + 1) + 1 ≤
      5115000 + 14 * (qℓ + 1) + 1015 * q + bqep + 3 * bqep1 + 3 * bk := by
    intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    clear * - h1 h2 h3 h4 h5
    simp only [Nat.reduceAdd, add_max, max_add, max_le_iff]
    and_intros <;> omega
  exact hArith htr hch hdl hij hcr

private theorem cost_hop2InitBodyC_tight (k : ℕ) :
    (hop2InitBodyC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).cost ≤ 65000 := by
  have hgs := liftEC_exact C K Dh encPt encT decT lam _
    (noKemKeyGenExpr_hop2InitGsE2EE (ℓ := ℓ) idA idB) (cost_hop2InitGsE2EE (Pt := Pt) idA idB)
  rdsl_ub! keeping [liftExpr] using [hgs, drawBoolCoin_cost, draw256Coin_cost, wk1Expr_cost,
    cost_sGroupOp, cost_sPureOp]

private theorem cost_hop2InitPrfC_tight (k : ℕ) :
    (hop2InitPrfC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k).cost ≤ 65100 := by
  rdsl_ub [hop2InitPrfC] using [cost_compCoinToPrf, draw256Coin_cost, wk1Comp_cost, cost_hop2InitBodyC_tight]

private theorem hop2_size_le_budget {Rsz q qep B : ℕ}
    (hraw : Rsz ≤ 7542000 + 445 * bits q + 36 * bits qep + 45 * bits (qep + 1))
    (hqB : q + 11 ≤ B) (hqep_B : qep + 1 ≤ B) :
    Rsz ≤ reductionSizeBudget + 2 ^ 12 * bits B := by
  have hbq := bits_mono (by bound_solve : q ≤ B)
  have hbqep := bits_mono (by bound_solve : qep ≤ B)
  have hbqep1 := bits_mono hqep_B
  have h0 : 7542000 ≤ reductionSizeBudget := by decide
  have h1 : 526 * bits B ≤ 2 ^ 12 * bits B := Nat.mul_le_mul_right _ (by decide)
  bound_solve

private theorem hop2_totalCost_le_tier1 {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {inT : Ty ASig} (M : HMode I)
    (q qep k : ℕ) {qep' : ℕ} (hqep : qep ≤ qep')
    (Rreal : CostedReduction AOps I (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) inT .unit .bool .bool)
    (hinit : Rreal.init.cost ≤ 65100)
    (hhandle_eq : Rreal.handle.cost = (hop2StepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k).cost)
    (hfin : Rreal.finish.cost ≤ 100) (hu : I.uCost = 1) :
    (if ℓ < 10 ^ 6 ∧ k < 16 then Rreal else dummyBoolSessionRed (O := AOps) I inT).totalCost q ≤
      spkTier1Budget q qep' := by
  split_ifs with hguard
  · rcases hguard with ⟨hℓ, hk⟩
    have hstep := cost_hop2StepC_tight (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k
    have hb1 : bits qep ≤ bits qep' := bits_mono hqep
    have hb2 : bits (qep + 1) ≤ bits qep' + 1 := (bits_succ_le qep).trans (Nat.add_le_add_right hb1 1)
    have hbk : bits k ≤ 4 := (bits_mono (by bound_solve : k ≤ 15)).trans (by decide : bits 15 ≤ 4)
    have hstep_r : Rreal.handle.cost ≤
        5115000 + 14 * (ℓ / 32 + 1) + 1015 * q + bits qep + 3 * bits (qep + 1) + 3 * bits k :=
      hhandle_eq.symm ▸ hstep
    dsimp only [CostedReduction.totalCost]; rw [hu]
    generalize Rreal.handle.cost = cHandle at hstep_r ⊢
    have hmul : q * max 1 (cHandle + 16) ≤ q * (5560000 + 1015 * q + 4 * bits qep') :=
      Nat.mul_le_mul_left q (by bound_solve)
    have hbud := SpkLeakRedRInDefs.session_cost_le_spkTier1Budget q qep' 65100 100 5560000 1015 4
      (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (Nat.add_le_add (Nat.add_le_add hinit hmul) hfin).trans hbud
  · have hbud := SpkLeakRedRInDefs.session_cost_le_spkTier1Budget q qep' 6 0 24 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide)
    dsimp only [dummyBoolSessionRed, CostedReduction.totalCost, Comp.cost, Expr.cost]
    rw [hu, show max 1 (1 + (1 + 1 + 1) + 1 + 1 + 1 + 1 + 16) = 24 by decide]; bound_solve

private theorem hop2_size_raw_le {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {inT : Ty ASig} (M : HMode I) (q qep k : ℕ)
    (Rreal : CostedReduction AOps I (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) inT .unit .bool .bool)
    (hinit : Rreal.init.size ≤ 6100)
    (hhandle_eq : Rreal.handle.size = (hop2StepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k).size)
    (hfin : Rreal.finish.size ≤ 100) :
    (if ℓ < 10 ^ 6 ∧ k < 16 then Rreal else dummyBoolSessionRed (O := AOps) I inT).size ≤
      7542000 + 445 * bits q + 36 * bits qep + 45 * bits (qep + 1) := by
  split_ifs with hguard
  · rcases hguard with ⟨_, hk⟩
    have hstep := size_hop2StepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k
    have hbk : bits k ≤ 4 := (bits_mono (by bound_solve : k ≤ 15)).trans (by decide : bits 15 ≤ 4)
    dsimp only [CostedReduction.size]; rw [hhandle_eq]; bound_solve
  · dsimp only [dummyBoolSessionRed, CostedReduction.size, Comp.size, Expr.size]; bound_solve

@[expose] def hop2PrgRedKReal (ℓ q qep k : ℕ) :
    SpkSwapPrgHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  hop2GameRed (ℓ := ℓ) C K Dh encPt encT decT idA idB lam (prgCoinMode (ℓ := ℓ) (Pt := Pt)) q qep k

/-- Promoted `CostedReduction` witness for `CryptoVerification.E2E.hop2PrgRedK`. -/
@[expose] def hop2PrgRedK (ℓ q qep k : ℕ) :
    SpkSwapPrgHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  if ℓ < 10 ^ 6 ∧ k < 16 then hop2PrgRedKReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k
  else dummyBoolSessionRed (coinOnlyIface ℓ Pt) (.prod BV256 (hop2ChallTy ℓ Pt))

local notation "PrgRed" => hop2PrgRedK (Pt := Pt) C K Dh encPt encT decT idA idB lam

theorem hop2PrgRedK_totalQueries_zero (ℓ q qep k : ℕ) :
    (PrgRed ℓ q qep k).totalQueries Empty.elim (fun _ => 0) q = 0 := by
  unfold hop2PrgRedK; split_ifs
  · simp [hop2PrgRedKReal, hop2GameRed, CostedReduction.totalQueries, queries_coinOnly_zero]
  · exact dummyBoolSessionRed_totalQueries _ _ _ _ _

theorem hop2PrgRedK_size_raw_le (ℓ q qep k : ℕ) :
    (PrgRed ℓ q qep k).size ≤ 7542000 + 445 * bits q + 36 * bits qep + 45 * bits (qep + 1) :=
  hop2_size_raw_le (ℓ := ℓ) C K Dh encPt encT decT lam prgCoinMode q qep k _
    ((size_hop2InitBodyC (ℓ := ℓ) C K Dh encPt encT decT idA idB lam k).trans (by decide))
    rfl (by dsimp only [hop2PrgRedKReal, hop2GameRed, auxBad, stAux, Comp.size, Expr.size, Expr.v0]; decide)

/-- `GRedBounded` for `hop2PrgRedK` at `spkTier1Budget q qep` under `qep ≤ q + 10`. -/
theorem hop2PrgRedK_gRedBounded_tier1 (ℓ q qep k : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (PrgRed ℓ q qep k) Empty.elim (fun _ => 0) q 0 (spkTier1Budget q qep) :=
  gRedBounded_of_bounds (PrgRed ℓ q qep k) Empty.elim (fun _ => 0) q 0 (spkTier1Budget q qep)
    (hop2_totalCost_le_tier1 (ℓ := ℓ) C K Dh encPt encT decT lam prgCoinMode q qep k (le_refl qep) _
      ((cost_hop2InitBodyC_tight (ℓ := ℓ) C K Dh encPt encT decT idA idB lam k).trans (by decide))
      rfl (by dsimp only [hop2PrgRedKReal, hop2GameRed, auxBad, stAux, Comp.cost, Expr.cost, Expr.v0]; decide) rfl)
    (hop2_size_le_budget (hop2PrgRedK_size_raw_le C K Dh encPt encT decT idA idB lam ℓ q qep k)
      (SpkLeakRedRInDefs.q_add_eleven_le_spkTier1Budget q qep)
      (le_trans (by bound_solve) (SpkLeakRedRInDefs.q_add_eleven_le_spkTier1Budget q qep)))
    (Nat.le_of_eq (hop2PrgRedK_totalQueries_zero C K Dh encPt encT decT idA idB lam ℓ q qep k))
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam) (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam)
    (ReductionDsl.coinOnlyIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)

@[expose] def hop2PrfRedKReal (ℓ q qep k : ℕ) :
    SpkSwapPrfHybridProg Pt ℓ C K Dh encPt encT decT lam where
  σ := hop2FullStTy ℓ Pt
  init := hop2InitPrfC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam k
  handle := hop2StepC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam (prfOracleMode (ℓ := ℓ) (Pt := Pt)) q qep k
  finish := .ret (auxBad (S_Aux .v0))

/-- Promoted `CostedReduction` witness for `CryptoVerification.E2E.hop2PrfRedK`. -/
@[expose] def hop2PrfRedK (ℓ q qep k : ℕ) :
    SpkSwapPrfHybridProg Pt ℓ C K Dh encPt encT decT lam :=
  if ℓ < 10 ^ 6 ∧ k < 16 then hop2PrfRedKReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep k
  else dummyBoolSessionRed (extractPtPrfIface ℓ Pt) BV256

local notation "PrfRed" => hop2PrfRedK (Pt := Pt) C K Dh encPt encT decT idA idB lam

theorem hop2PrfRedK_totalQueries_le (ℓ q qep k : ℕ) :
    (PrfRed ℓ q qep k).totalQueries (fun _ => 1) (fun _ => 0) q ≤ q := by
  unfold hop2PrfRedK; split_ifs
  · have hstep := queries_hop2StepC (ℓ := ℓ) C K Dh encPt encT decT lam (prfOracleMode (ℓ := ℓ) (Pt := Pt)) q qep k
    dsimp only [prfOracleMode] at hstep
    have hmul := Nat.mul_le_mul_left q hstep
    simp only [hop2PrfRedKReal, CostedReduction.totalQueries, queries_hop2InitPrfC, Comp.queries] at hmul ⊢
    rw [Nat.zero_add, Nat.add_zero]; exact hmul.trans (by rw [Nat.mul_one])
  · rw [dummyBoolSessionRed_totalQueries]; exact Nat.zero_le _

theorem hop2PrfRedK_size_raw_le (ℓ q qep k : ℕ) :
    (PrfRed ℓ q qep k).size ≤ 7542000 + 445 * bits q + 36 * bits qep + 45 * bits (qep + 1) :=
  hop2_size_raw_le (ℓ := ℓ) C K Dh encPt encT decT lam prfOracleMode q qep k _
    (size_hop2InitPrfC (ℓ := ℓ) C K Dh encPt encT decT idA idB lam k) rfl
    (by dsimp only [hop2PrfRedKReal, auxBad, stAux, Comp.size, Expr.size, Expr.v0]; decide)

/-- `GRedBounded` for `hop2PrfRedK` at `spkTier1Budget q qep` under `qep ≤ q + 10`. -/
theorem hop2PrfRedK_gRedBounded_tier1 (ℓ q qep k : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (PrfRed ℓ q qep k) (fun _ => 1) (fun _ => 0) q q (spkTier1Budget q qep) :=
  gRedBounded_of_bounds (PrfRed ℓ q qep k) (fun _ => 1) (fun _ => 0) q q (spkTier1Budget q qep)
    (hop2_totalCost_le_tier1 (ℓ := ℓ) C K Dh encPt encT decT lam prfOracleMode q qep k (le_refl qep) _
      (cost_hop2InitPrfC_tight (ℓ := ℓ) C K Dh encPt encT decT idA idB lam k) rfl
      (by dsimp only [hop2PrfRedKReal, auxBad, stAux, Comp.cost, Expr.cost, Expr.v0]; decide) rfl)
    (hop2_size_le_budget (hop2PrfRedK_size_raw_le C K Dh encPt encT decT idA idB lam ℓ q qep k)
      (SpkLeakRedRInDefs.q_add_eleven_le_spkTier1Budget q qep)
      (le_trans (by bound_solve) (SpkLeakRedRInDefs.q_add_eleven_le_spkTier1Budget q qep)))
    (hop2PrfRedK_totalQueries_le C K Dh encPt encT decT idA idB lam ℓ q qep k)
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam) (atomicSamplers_sizeHonest ℓ Pt)
    (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam)
    (ReductionDsl.extractPtPrfIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)

end Hop2Reductions
end Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs

-- AUTO-BRIDGE BEGIN
namespace Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
export Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs (
  exprAllOps NoKemKeyGenComp liftExpr_cost_exact liftCompCoins_cost_exact
  drSendAtomicC_cost_exact drReceiveAtomicC_cost_exact
)
end Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
-- AUTO-BRIDGE END
