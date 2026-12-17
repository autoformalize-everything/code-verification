/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import Hop2InlinePtEqTier1, v1SpkHaltedTier1, spkHopBudgetN, and compileSessCoinBase appear in exported #28 theorem statements
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import Hop2LiftCtx, Hop2CoinRuntimeBounds, mkHop2CoinParamsTight, and wOpSampNonPtEq appear in exported Hop-2 theorems
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Session.AutoSessRestOps
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Mathlib.Tactic.Linarith

/-!
# Linear Non-`.ptEq` Primitive Query Bounds for Hop-2 PRG & PRF (`Session/SpkHop2WOpBound`)

**Not trusted.** Proves unconditional `spkHopBudgetN q qep ℓ` bounds on lifted `wOpSampNonPtEq`
queries for both `(v1SpkHaltedTier1 …).hop2PrgRedK k` (`#28`) and `.hop2PrfRedK k` (`#29`),
reusing `SpkOuterCoinRedOps` + `AutoSessRestOps.auto_op_count`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (orE otherE pGet)
open CryptoVerification.E2E (Bytes spkHopBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.RAM (PtPrfG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicUnifBase B BV256 BV512 Comp CostedReduction Expr GameCodec GhostStT Iface
  PlainT PtT Ty atomicSamplers atomicSessionOps atomicSig coinOnlyIface extractPtPrfBaseIface
  extractPtPrfIface recvResultT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.SpkHop2WOpBound

open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drSendC drSendC_cost)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (cost_ratchetKeyAdmissibleE e2eEpMgmtE
  e2eGsEpoch e2eGsIdx e2eGsSt e2eGsTy e2eGsWin e2eInTransitE e2eRecordE e2eSafeChE e2eSafeInjE
  e2eSendOKE ratchetKeyAdmissibleE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (sendAddrsE)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendPostE)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  drReceiveAtomicC liftCompCoins liftExpr liftExpr_cost sessGroupOp zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal
  spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (chPreE2EC findHonestWireIdxE
  hop2SendAfterPreTrackC hop2StepTrackC hstBase hstMk hstSessionTr hstTr hstWires sendPostE2EC
  trPreE2EC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Tier1Tight (
  cost_hop2InitBodyTrackC_tight cost_hop2InitPrfTrackC_tight)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemTrackT nextKemCandC
  nextKemCandC_cost_le sessionEmbed)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (Hop2Mode auxBad compCoinToPrf
  cost_hop2BadAtE2EE cost_needsDHE2EE cost_prepHop2DHStateE2EE cost_sendHalfRealE2EE dlPostE2EE
  dlPreE2EE draw256Coin draw256Coin_cost hasSenderChainE2EE hop2AuxTy hop2BadAtE2EE hop2ChallTy
  hop2DlArmC hop2IjArmC hop2RecvC ijPostHop2E2EE ijPreE2EE liftCompCoins_cost_exact
  liftExpr_cost_exact needsDHE2EE noKemKeyGenExpr_hop2BadAtE2EE prepHop2DHStateE2EE prfOracleMode
  prgCoinMode sGroupOp sendHalfRealE2EE stAux stChall stGs stMk stS)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed liftC liftRed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrfRedK_of_lt
  mkSpkCostedRedsHalted_hop2PrgRedK_of_lt qepClamp)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb liftSessBaseRed
  liftSessBaseRed_totalQueries liftSessCoinBaseRed liftSessCoinBaseRed_totalQueries ptStbl ptStblC
  sessTblC withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (wOpSampNonPtEq)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (compOpSampCount
  compOpSampCount_le_cost_of compOpSampCount_renComp compOpSampCount_wk1Comp
  drCrArmC_opSampCount_eq_zero_of drReceiveAtomicC_opSampCount_le_of exprOpCount
  exprOpCount_eq_of_isSome_eq exprOpCount_le_cost_of exprOpCount_liftExpr_pure_eq_zero_of
  exprOpCount_renExpr exprOpCount_wk1Expr liftC_queries_le_compOpSampCount_of spkHopBudgetN_ge)

section WOpSampNonPtEqBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" e:max => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) e
local notation "LCC" c:max => liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl c

private def isPtEqOp : (AOps).Op → Bool
  | .inl (.inl (.inr .ptEq)) => true
  | _ => false

private def tblNonPtEq {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl AOps T') : OpQTbl AOps T' :=
  fun o => if isPtEqOp o then none else tbl o

local notation "tblC" => tblNonPtEq (sessTblC ℓ Pt C K Dh encPt encT decT lam)

private theorem liftC_queries_wOpSampNonPtEq_le {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl AOps T') (stbl : SampQTbl I T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp AOps I Γ t) :
    (liftC I Emb tbl stbl c).queries (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) ≤
      compOpSampCount (tblNonPtEq tbl) stbl c := by
  refine liftC_queries_le_compOpSampCount_of I Emb tbl (tblNonPtEq tbl) stbl _ ?_ ?_
    (fun _ _ => le_rfl) (fun _ => rfl) c
  · intro o ho
    by_cases hpt : isPtEqOp o = true
    · rcases o with ((((_ | (_ | _)) | o) | (_ | _)) | _) <;> try exact Bool.noConfusion hpt
      cases o <;> first | exact Bool.noConfusion hpt | exact Nat.zero_le _
    · have hptF : isPtEqOp o = false := Bool.eq_false_iff.mpr hpt
      have hw1 : wOpSampNonPtEq I Emb tbl stbl (.inl ⟨o, ho⟩) ≤ 1 := by
        rcases o with ((((_ | (_ | _)) | o) | (_ | _)) | _) <;> try exact le_rfl
        cases o <;> dsimp only [wOpSampNonPtEq] <;> omega
      simpa only [tblNonPtEq, hptF, Bool.false_eq_true, ↓reduceIte, ho] using hw1
  · intro o ho; dsimp only [tblNonPtEq]; split_ifs <;> [rfl; exact ho]

private theorem tblNonPtEq_isSome_eq :
    ∀ o, (tblNonPtEq (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) o).isSome =
      (tblC o).isSome := by
  rintro ((((p | (_ | _)) | o) | (_ | o)) | _) <;> try rfl
  · cases o <;> rfl
  · cases o <;> rfl

private theorem hop2_wOpSampNonPtEq_core {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl AOps T')
    (stbl : SampQTbl I T') {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction AOps I G Cd rIn aIn aOut out) (q qep : ℕ)
    (hInit : compOpSampCount (tblNonPtEq tbl) stbl R.init ≤ 70100)
    (hStep : compOpSampCount (tblNonPtEq tbl) stbl R.handle ≤ 6700000)
    (hFin : compOpSampCount (tblNonPtEq tbl) stbl R.finish ≤ 10) :
    (liftRed I Emb tbl stbl R).totalQueries (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) q ≤
      spkHopBudgetN q qep ℓ := by
  have hBudGe := spkHopBudgetN_ge q qep ℓ
  dsimp only [liftRed, CostedReduction.totalQueries]
  have hI := (liftC_queries_wOpSampNonPtEq_le I Emb tbl stbl R.init).trans hInit
  have hS := (liftC_queries_wOpSampNonPtEq_le I Emb tbl stbl R.handle).trans hStep
  have hF := (liftC_queries_wOpSampNonPtEq_le I Emb tbl stbl R.finish).trans hFin
  generalize (liftC I Emb tbl stbl R.init).queries (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) = qi at hI ⊢
  generalize (liftC I Emb tbl stbl R.handle).queries (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) = qs at hS ⊢
  generalize (liftC I Emb tbl stbl R.finish).queries (wOpSampNonPtEq I Emb tbl stbl) (fun _ => 0) = qf at hF ⊢
  nlinarith

section WithSample

variable [SampleableType Pt]

omit [DecidableEq Pt] [Zero Pt] in
private theorem ptStblC_sCost_le :
    ∀ s, (if (ptStblC ℓ Pt s).isSome then 1 else 0) ≤ (coinOnlyIface ℓ Pt).smp.sCost s := by
  rintro (_ | _ | (_ | _ | _ | _)) <;>
    dsimp only [ptStblC, coinOnlyIface, atomicSamplers, ReductionDsl.unifSamplers,
      AtomicUnifBase.cost, Option.isSome] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

omit [DecidableEq Pt] [Zero Pt] in
private theorem ptStbl_sCost_le' {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :
    ∀ s, (if (ptStbl ℓ Pt W I s).isSome then 1 else 0) ≤ (withAtomicSmp I).smp.sCost s := by
  rintro (_ | _ | (_ | _ | _ | _)) <;>
    dsimp only [ptStbl, withAtomicSmp, atomicSamplers, ReductionDsl.unifSamplers,
      AtomicUnifBase.cost, Option.isSome] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem compOpSampCount_compCoinToPrf_eq :
    ∀ {Γ t} (c : Comp AOps (coinOnlyIface ℓ Pt) Γ t),
      compOpSampCount (tblNonPtEq (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam))
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) (compCoinToPrf c) =
      compOpSampCount tblC (ptStblC ℓ Pt) c := by
  have hsmp : ∀ s, (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt) s).isSome =
      (ptStblC ℓ Pt s).isSome := by rintro (_ | _ | (_ | _ | _ | _)) <;> rfl
  have hex := fun {Γ t} (e : Expr AOps Γ t) =>
    exprOpCount_eq_of_isSome_eq (tblNonPtEq_isSome_eq (ℓ := ℓ) (Pt := Pt)
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)) e
  intro _ _ c
  induction c with
  | query q _ => exact Empty.elim q
  | sample _ _ => simp only [compCoinToPrf, compOpSampCount, hex, hsmp]
  | bind _ _ ih1 ih2 => simp only [compCoinToPrf, compOpSampCount, ih1, ih2]
  | ret _ => simp only [compCoinToPrf, compOpSampCount, hex]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compCoinToPrf, compOpSampCount, hex, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compCoinToPrf, compOpSampCount, hex, ih]

private theorem draw256Coin_opSampCount_le {Γ : List (Ty (atomicSig ℓ Pt))} :
    compOpSampCount tblC (ptStblC ℓ Pt)
      (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := Γ)) ≤ 2 :=
  (compOpSampCount_le_cost_of tblC (ptStblC ℓ Pt) atomicSessionOps_cost_pos ptStblC_sCost_le _).trans
    draw256Coin_cost.le

private theorem trChPreE2EC_opCount (qep : ℕ) :
    compOpSampCount tblC (ptStblC ℓ Pt) (LCC (trPreE2EC C K encT decT qep)) ≤ 10 ∧
    compOpSampCount tblC (ptStblC ℓ Pt) (LCC (chPreE2EC C K encT decT qep)) ≤ 10 := by
  let tC := tblC; let stC := ptStblC ℓ Pt
  have hPureC : ∀ p, (tC (.inl (.inl (.inl (.inl p))))).isSome = false := fun _ => rfl
  have hSmp512 : (stC (.base .bv512)).isSome = false := rfl
  refine ⟨?_, ?_⟩
  · let inpT : Ty (e2eSig ℓ) := .prod (e2eGsTy ℓ) (.prod .bool
      (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512)))
    have h1 := exprOpCount_liftExpr_pure_eq_zero_of tC hPureC
      (orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0)) : Expr EOps [inpT] .bool) rfl
    have h2 := exprOpCount_liftExpr_pure_eq_zero_of tC hPureC
      (e2eEpMgmtE 3 qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0) :
        Expr EOps [.prod CryptoVerification.E2E.Costed.BV512 .bool, inpT] _) rfl
    auto_op_count [hPureC, hSmp512, h1, h2]
  · let inpT : Ty (e2eSig ℓ) := .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
      (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))))
    have h1 := exprOpCount_liftExpr_pure_eq_zero_of tC hPureC
      (orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0)) : Expr EOps [inpT] .bool) rfl
    have h2 := exprOpCount_liftExpr_pure_eq_zero_of tC hPureC
      (e2eEpMgmtE 3 qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0) :
        Expr EOps [.prod CryptoVerification.E2E.Costed.BV512 .bool, inpT] _) rfl
    have h3 := exprOpCount_liftExpr_pure_eq_zero_of tC hPureC
      (Expr.not (e2eSafeChE 3 .v0 (.fst (.snd .v2))) :
        Expr EOps [e2eGsTy ℓ, .prod CryptoVerification.E2E.Costed.BV512 .bool, inpT] .bool) rfl
    auto_op_count [hPureC, hSmp512, h1, h2, h3]

section Hop2ModeOpCount

variable {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T}
  (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T') (stbl : SampQTbl I T')
  (M : Hop2Mode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) I)
  (hopEq : ∀ o, (tblNonPtEq tbl o).isSome =
    (tblNonPtEq (sessTblC ℓ Pt C K Dh encPt encT decT lam) o).isSome)
  (hEmbedEq : ∀ {Γ t} (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) Γ t),
    compOpSampCount (tblNonPtEq tbl) stbl (M.embedCoin c) =
    compOpSampCount (tblNonPtEq (sessTblC ℓ Pt C K Dh encPt encT decT lam)) (ptStblC ℓ Pt) c)
  (hStepC : ∀ {Γ} (c1E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV256)
      (qE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ PtT),
    compOpSampCount (tblNonPtEq tbl) stbl (M.stepC c1E qE) ≤
      exprOpCount (tblNonPtEq tbl) c1E + exprOpCount (tblNonPtEq tbl) qE + 2)

include hopEq hEmbedEq

private theorem hop2SendAfterPreTrackC_opCount (q : ℕ) (hℓ : ℓ < 10 ^ 6) (isChall : Bool) :
    compOpSampCount (tblNonPtEq tbl) stbl
      (hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q isChall) ≤ 1570000 := by
  let tC := tblC; let stC := ptStblC ℓ Pt
  have hPureT : ∀ p, (tblNonPtEq tbl (.inl (.inl (.inl (.inl p))))).isSome = false := fun _ => hopEq _
  have hPureC : ∀ p, (tC (.inl (.inl (.inl (.inl p))))).isSome = false := fun _ => rfl
  have hNextCand : ∀ {Γ}, compOpSampCount tC stC
      (nextKemCandC (sessionEmbed ℓ Pt C K Dh encPt encT decT lam) (I := coinOnlyIface ℓ Pt)
        (Γ := Ty.prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ)
        (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) ≤ 1150010 := fun {Γ} => by
    refine (compOpSampCount_le_cost_of tC stC atomicSessionOps_cost_pos ptStblC_sCost_le _).trans ?_
    have hc0 := nextKemCandC_cost_le (sessionEmbed ℓ Pt C K Dh encPt encT decT lam)
      (I := coinOnlyIface ℓ Pt) (Γ := Ty.prod (kemTrackT ℓ Pt) (.prod .bool BV512) :: Γ)
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
    dsimp only [Expr.cost, Expr.v0] at hc0 ⊢; omega
  have hSendPost : compOpSampCount tC stC (LCC (sendPostE2EC C K encT decT q isChall)) ≤ 400000 := by
    dsimp only [sendPostE2EC, liftCompCoins, compOpSampCount]
    let sendArg : Expr EOps [.prod (e2eGsTy ℓ) (.prod .bool
        (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512))] _ :=
      .pair (pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))
    have hDrSnd : compOpSampCount tC stC
        (LCC (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
          (coinE2EIface (coinOnlyIface ℓ Pt)) sendArg)) ≤ 399000 := by
      refine (compOpSampCount_le_cost_of tC stC atomicSessionOps_cost_pos ptStblC_sCost_le _).trans ?_
      have h1' := liftCompCoins_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
        (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
          (coinE2EIface (coinOnlyIface ℓ Pt)) sendArg) (by
          dsimp only [drSendC, spqrDslHooks, drSendPostE, sendAddrsE]
          cases CryptoVerification.E2E.serializedPartyAddresses
            CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .B .A <;>
          cases CryptoVerification.E2E.serializedPartyAddresses
            CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B <;> rfl)
      have h2 := drSendC_cost (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
        (coinE2EIface (coinOnlyIface ℓ Pt)) sendArg
      dsimp only [sendArg, pGet, e2eGsSt, Expr.v0, Expr.cost] at h1' h2 ⊢; omega
    have hRecZ := exprOpCount_liftExpr_pure_eq_zero_of tC hPureC
      (Expr.pair (.snd .v0) (e2eRecordE q 3 (.fst .v1) (.fst (.snd .v1)) (.fst .v0)
          (.pair (.fst (.snd .v1)) (.pair (pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1)))
            (.add (pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1))))
          (.fst (.snd (.snd .v1))) (.snd .v0) (.bool isChall)) :
        Expr EOps [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32),
          .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
            CryptoVerification.E2E.Costed.BV512))] _) rfl
    dsimp only [tC, stC, sendArg] at hDrSnd hRecZ ⊢; rw [hRecZ]; omega
  auto_op_count [exprOpCount_wk1Expr, exprOpCount_renExpr, compOpSampCount_wk1Comp,
    compOpSampCount_renComp, hEmbedEq, hPureT, hPureC, hNextCand, hSendPost]

include hStepC

private theorem hop2RecvC_opCount (q k : ℕ) (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (atomicSig ℓ Pt))}
    (challE : Expr AOps Γ (hop2ChallTy ℓ Pt)) (auxE : Expr AOps Γ (hop2AuxTy ℓ Pt))
    (gE : Expr AOps Γ GhostStT) (cE : Expr AOps Γ (B 32)) (rcE : Expr AOps Γ BV256) :
    compOpSampCount (tblNonPtEq tbl) stbl (hop2RecvC M q k challE auxE gE cE rcE) ≤
      exprOpCount (tblNonPtEq tbl) challE + exprOpCount (tblNonPtEq tbl) auxE +
        exprOpCount (tblNonPtEq tbl) gE + exprOpCount (tblNonPtEq tbl) cE +
        exprOpCount (tblNonPtEq tbl) rcE + 5420000 := by
  let tN := tblNonPtEq tbl; let tC := tblC; let stC := ptStblC ℓ Pt
  have hPureT : ∀ p, (tN (.inl (.inl (.inl (.inl p))))).isSome = false := fun _ => hopEq _
  have hPtEqT : (tN (.inl (.inl (.inr .ptEq)))).isSome = false := rfl
  have hLiftCost : ∀ {Δ t} (e : Expr EOps Δ t) {B : ℕ}, (LE e).cost ≤ B → exprOpCount tN (LE e) ≤ B :=
    fun e _ h => (exprOpCount_le_cost_of tN atomicSessionOps_cost_pos _).trans h
  have hPrepDH : exprOpCount tN (LE (prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))) ≤ 20000 :=
    hLiftCost _ ((liftExpr_cost _).trans (by have := cost_prepHop2DHStateE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT); omega))
  have hHasSc : exprOpCount tN (LE (hasSenderChainE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))) = 0 :=
    exprOpCount_liftExpr_pure_eq_zero_of tN hPureT _ rfl
  have hSendReal : exprOpCount tN (LE (sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))) ≤ 3000 :=
    hLiftCost _ ((liftExpr_cost _).trans (by have := cost_sendHalfRealE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT); omega))
  have hNeedsDH : exprOpCount tN (LE (needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))) ≤ 20000 :=
    hLiftCost _ ((liftExpr_cost _).trans (by have := cost_needsDHE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT); omega))
  have hDraw : ∀ {Δ}, compOpSampCount tC stC
      (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := Δ)) ≤ 2 := fun {_} => draw256Coin_opSampCount_le
  have hDrRecv : ∀ {Δ} (inp : Expr AOps Δ (.prod GhostStT (.prod (B 32) BV256))),
      compOpSampCount tC stC (drReceiveAtomicC (coinOnlyIface ℓ Pt) inp) ≤ exprOpCount tC inp + 5360000 :=
    fun inp => drReceiveAtomicC_opSampCount_le_of tC stC ptStblC_sCost_le hℓ inp
  dsimp only [hop2RecvC]
  refine (Nat.add_le_add_left (?_ : compOpSampCount tN stbl _ ≤ 5420000)
    (exprOpCount tN (.pair challE (.pair auxE (.pair gE (.pair cE rcE)))))).trans
    (by dsimp only [tN, exprOpCount]; omega)
  auto_op_count [exprOpCount_wk1Expr, exprOpCount_renExpr, compOpSampCount_wk1Comp,
    compOpSampCount_renComp, hEmbedEq, hStepC, hPureT, hPtEqT,
    hPrepDH, hHasSc, hSendReal, hNeedsDH, hDraw, hDrRecv]

private theorem hop2DlIjArmC_opCount (q qep k : ℕ) (hℓ : ℓ < 10 ^ 6) :
    compOpSampCount (tblNonPtEq tbl) stbl (hop2DlArmC C K Dh encPt encT decT lam M q k) ≤ 5500000 ∧
    compOpSampCount (tblNonPtEq tbl) stbl (hop2IjArmC C K Dh encPt encT decT lam M q qep k) ≤ 6600000 := by
  let tN := tblNonPtEq tbl; let tC := tblC; let stC := ptStblC ℓ Pt
  have hPureT : ∀ p, (tN (.inl (.inl (.inl (.inl p))))).isSome = false := fun _ => hopEq _
  have hBadAt : exprOpCount tN (LE (hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))) ≤ 40000 :=
    (exprOpCount_le_cost_of tN atomicSessionOps_cost_pos _).trans
      ((liftExpr_cost_exact _ (noKemKeyGenExpr_hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT))).trans
        (by have := cost_hop2BadAtE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT); omega))
  have hDlPre : exprOpCount tN (LE (dlPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)) = 0 :=
    exprOpCount_liftExpr_pure_eq_zero_of tN hPureT _ rfl
  have hDlPost : exprOpCount tN (LE (dlPostE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q)) = 0 :=
    exprOpCount_liftExpr_pure_eq_zero_of tN hPureT _ rfl
  have hIjPost : exprOpCount tN (LE (ijPostHop2E2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1) qep)) = 0 :=
    exprOpCount_liftExpr_pure_eq_zero_of tN hPureT _ rfl
  have hIjPre : exprOpCount tN (LE (ijPreE2EE (ℓ := ℓ) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1))) ≤ 1050000 := by
    let Γ0 : List (Ty (e2eSig ℓ)) := [.prod (e2eGsTy ℓ) (.prod .bool (CryptoVerification.E2E.Costed.B 32))]
    have hTrZ := exprOpCount_liftExpr_pure_eq_zero_of tN hPureT
      (e2eInTransitE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K) (decT := decT) (encT := encT) q
        (Γ := Γ0) (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))) rfl
    have hSafeZ := exprOpCount_liftExpr_pure_eq_zero_of tN hPureT
      (e2eSafeInjE (ℓ := ℓ) (O' := EOps) (2 + 1) (Γ := Γ0) (.fst .v0)) rfl
    have hRka : exprOpCount tN (LE (ratchetKeyAdmissibleE (ℓ := ℓ) (P := zeroPqxdhPrims) (C := C) (K := K)
        (decT := decT) (encT := encT) (Γ := Γ0) (.snd (.snd .v0)))) ≤ 1050000 :=
      (exprOpCount_le_cost_of tN atomicSessionOps_cost_pos _).trans
        ((liftExpr_cost _).trans (by rw [cost_ratchetKeyAdmissibleE]; dsimp only [Expr.cost, Expr.v0]; omega))
    auto_op_count [hPureT, hTrZ, hSafeZ, hRka]
  have hDraw : ∀ {Δ}, compOpSampCount tC stC
      (draw256Coin (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (Γ := Δ)) ≤ 2 := fun {_} => draw256Coin_opSampCount_le
  have hRecv := fun {Γ} ch aux g c rc =>
    hop2RecvC_opCount tbl stbl M hopEq hEmbedEq hStepC q k hℓ (Γ := Γ) ch aux g c rc
  refine ⟨?_, ?_⟩
  · auto_op_count [exprOpCount_wk1Expr, hEmbedEq, hPureT, hBadAt, hDlPre, hDlPost, hDraw, hRecv]
  · auto_op_count [exprOpCount_wk1Expr, hEmbedEq, hPureT, hBadAt, hIjPre, hIjPost, hDraw, hRecv]

omit [SampleableType Pt] hEmbedEq hStepC in
private theorem findHonestWireIdxE_opCount (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (wE : Expr AOps Γ (.list (.prod (B 32) .bool)))
    (pE : Expr AOps Γ .bool) (cE : Expr AOps Γ (B 32)) :
    exprOpCount (tblNonPtEq tbl) (findHonestWireIdxE C K Dh encPt encT decT lam q wE pE cE) ≤
    exprOpCount (tblNonPtEq tbl) wE + exprOpCount (tblNonPtEq tbl) pE + exprOpCount (tblNonPtEq tbl) cE := by
  have hPureT : ∀ p, (tblNonPtEq tbl (.inl (.inl (.inl (.inl p))))).isSome = false := fun _ => hopEq _
  dsimp only [findHonestWireIdxE, eLet]
  refine (Nat.add_le_add_left (?_ : exprOpCount (tblNonPtEq tbl) _ ≤ 0) _).trans
    (by dsimp only [exprOpCount]; omega)
  auto_op_count [hPureT]

omit [SampleableType Pt] hEmbedEq hStepC in
private theorem kemOnDeliverPostAtomicE_opCount (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (pE : Expr AOps Γ .bool) (jE : Expr AOps Γ (.opt .nat))
    (rrE : Expr AOps Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr AOps Γ (kemTrackT ℓ Pt)) :
    exprOpCount (tblNonPtEq tbl) (kemOnDeliverPostAtomicE q pE jE rrE trE) ≤
    exprOpCount (tblNonPtEq tbl) pE + exprOpCount (tblNonPtEq tbl) jE +
      exprOpCount (tblNonPtEq tbl) rrE + exprOpCount (tblNonPtEq tbl) trE + 1 := by
  have hPureT : ∀ p, (tblNonPtEq tbl (.inl (.inl (.inl (.inl p))))).isSome = false := fun _ => hopEq _
  dsimp only [kemOnDeliverPostAtomicE, eLet]
  refine (Nat.add_le_add_left (?_ : exprOpCount (tblNonPtEq tbl) _ ≤ 1) _).trans
    (by dsimp only [exprOpCount]; omega)
  auto_op_count [hPureT]

private theorem hop2StepTrackC_opCount (q qep k : ℕ) (hℓ : ℓ < 10 ^ 6) :
    compOpSampCount (tblNonPtEq tbl) stbl
      (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam M q qep k) ≤ 6700000 := by
  obtain ⟨hTrPre, hChPre⟩ := trChPreE2EC_opCount (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) qep
  have hDrCr := drCrArmC_opSampCount_eq_zero_of (I' := coinOnlyIface ℓ Pt) rfl
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    tblC (ptStblC ℓ Pt) (fun _ => rfl) q
  have hSendF := hop2SendAfterPreTrackC_opCount tbl stbl M hopEq hEmbedEq q hℓ false
  have hSendT := hop2SendAfterPreTrackC_opCount tbl stbl M hopEq hEmbedEq q hℓ true
  obtain ⟨hDl, hIj⟩ := hop2DlIjArmC_opCount tbl stbl M hopEq hEmbedEq hStepC q qep k hℓ
  dsimp only [hop2StepTrackC]
  generalize LCC (trPreE2EC C K encT decT qep) = trC at hTrPre ⊢
  generalize LCC (chPreE2EC C K encT decT qep) = chC at hChPre ⊢
  generalize LCC (drCrArmC q (.fst .v0) (.snd .v0)) = crC at hDrCr ⊢
  generalize hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q false = sndFC at hSendF ⊢
  generalize hop2SendAfterPreTrackC C K Dh encPt encT decT lam M q true = sndTC at hSendT ⊢
  generalize hop2DlArmC C K Dh encPt encT decT lam M q k = dlC at hDl ⊢
  generalize hop2IjArmC C K Dh encPt encT decT lam M q qep k = ijC at hIj ⊢
  simp only [hstBase, hstSessionTr, hstTr, hstWires, hstMk, stS, stGs, stAux, stChall, stMk,
    hEmbedEq, compOpSampCount_wk1Comp, compOpSampCount, exprOpCount,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v6]
  grw [findHonestWireIdxE_opCount tbl hopEq q, kemOnDeliverPostAtomicE_opCount tbl hopEq q]
  simp only [exprOpCount]
  omega

end Hop2ModeOpCount

end WithSample

end WOpSampNonPtEqBounds

public section

/-- **Unconditional `spkHopBudgetN q qep ℓ` bound on lifted non-`.ptEq` primitive queries
(`wOpSampNonPtEq`) of `(v1SpkHaltedTier1 …).hop2PrgRedK k` (`#28`, `k < spkSwapHybridCount`).** -/
theorem v1SpkHaltedTier1_hop2PrgRedK_wOpSampNonPtEq_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrgRedK
        k)).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ := by
  let I := coinOnlyIface ℓ Pt; let Emb := coinEmb (sessPrimSpec ℓ Pt)
  let tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam; let stbl := ptStblC ℓ Pt
  rw [liftSessCoinBaseRed_totalQueries]; dsimp only [v1SpkHaltedTier1]
  rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk]; unfold spkHop2PrgProgHaltedTier1
  split_ifs with hguard
  · rcases hguard with ⟨hℓ, _⟩
    exact hop2_wOpSampNonPtEq_core I Emb tbl stbl _ q qep
      ((compOpSampCount_le_cost_of (tblNonPtEq tbl) stbl atomicSessionOps_cost_pos ptStblC_sCost_le _).trans
        ((cost_hop2InitBodyTrackC_tight C K Dh encPt encT decT idA idB lam k).trans (by decide)))
      (hop2StepTrackC_opCount tbl stbl prgCoinMode (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => by dsimp only [prgCoinMode, sGroupOp, sessGroupOp, compOpSampCount, exprOpCount]; split_ifs <;> omega)
        q (qepClamp qep q) k hℓ)
      (by dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed, compOpSampCount, auxBad, stAux,
            hstBase, exprOpCount, Expr.v0]; omega)
  · exact hop2_wOpSampNonPtEq_core I Emb tbl stbl _ q qep
      (by dsimp only [dummyBoolSessionRed, compOpSampCount, exprOpCount]; omega)
      (by dsimp only [dummyBoolSessionRed, compOpSampCount, exprOpCount]; omega)
      (by dsimp only [dummyBoolSessionRed, compOpSampCount, exprOpCount]; omega)

/-- **Unconditional `spkHopBudgetN q qep ℓ` bound on lifted non-`.ptEq` primitive queries
(`wOpSampNonPtEq`) of `(v1SpkHaltedTier1 …).hop2PrfRedK k` (`#29`, `k < spkSwapHybridCount`).** -/
theorem v1SpkHaltedTier1_hop2PrfRedK_wOpSampNonPtEq_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrfRedK
        k)).totalQueries
      (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ := by
  let I := extractPtPrfBaseIface ℓ Pt; let PrfI := extractPtPrfIface ℓ Pt
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)
  let tbl := sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt (PtPrfG Pt) I
  rw [liftSessBaseRed_totalQueries]; dsimp only [v1SpkHaltedTier1]
  rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk]; unfold spkHop2PrfProgHaltedTier1
  split_ifs with hguard
  · rcases hguard with ⟨hℓ, _⟩
    exact hop2_wOpSampNonPtEq_core PrfI Emb tbl stbl _ q qep
      ((compOpSampCount_le_cost_of (tblNonPtEq tbl) stbl atomicSessionOps_cost_pos
        (ptStbl_sCost_le' I) _).trans
        (cost_hop2InitPrfTrackC_tight C K Dh encPt encT decT idA idB lam k))
      (hop2StepTrackC_opCount tbl stbl prfOracleMode tblNonPtEq_isSome_eq
        compOpSampCount_compCoinToPrf_eq
        (fun _ _ => by simp only [prfOracleMode, AutoSessRestOps.compOpSampCount]; omega)
        q (qepClamp qep q) k hℓ)
      (by dsimp only [spkHop2PrfProgHaltedReal, hop2GameTrackRed, compOpSampCount, auxBad, stAux,
            hstBase, exprOpCount, Expr.v0]; omega)
  · exact hop2_wOpSampNonPtEq_core PrfI Emb tbl stbl _ q qep
      (by dsimp only [dummyBoolSessionRed, compOpSampCount, exprOpCount]; omega)
      (by dsimp only [dummyBoolSessionRed, compOpSampCount, exprOpCount]; omega)
      (by dsimp only [dummyBoolSessionRed, compOpSampCount, exprOpCount]; omega)

end

end Computational.Proofs.WordRAM.Session.SpkHop2WOpBound
