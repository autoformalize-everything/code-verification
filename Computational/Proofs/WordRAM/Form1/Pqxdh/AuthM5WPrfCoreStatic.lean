/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Static Obligations, Tight `costAtS`, Offline Guards, & `mk` Query Caps (`AuthM5WPrfCoreStatic`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Discharges all static (`M5PrfStaticPack`) and `mk` query-cap obligations for the 4 Audit-M5 PRF
arms (`ckSend`, `ckRecv`, `mkSend`, `mkRecv`):
- `m5CkSendStatic`, `m5CkRecvStatic`, `m5MkSendStatic`, `m5MkRecvStatic`
- `m5MkSend_wireRedR_queryCaps`, `m5MkRecv_wireRedR_queryCaps`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ShortAnsAt)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface Ops Sig Ty Var
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup authSpec isAuthRecvQuery primQueryBudget)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag PTag authCodec msgKeyPrfOracle pqAuthPrimIface
  pqPrfMkIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT bindV caseOptV caseSumV letV
  liftPrimComp queryDeriveMk)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift aiAuthPrim aiPrfMk aop
  compRename compRename_queries embedCtx embedTy embedVar exprRename liftRen mapAuthPrimQuery
  mapComp mapComp_queries_le mapExpr mapOpExpr mapSamp tlAuthPrim tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ
  roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (syncRoBothC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5StateTy liftM5Comp1 liftM5PrimChal1 m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB
  m5RegisterB preparedM5RecvTy preparedM5SendTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
  (roM5ShadowArmC_queries_zero roRootM5ShadowArmC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend
  (ckSendArm_roQuery ckSendArm_roRootQuery evalRecvScheduleMkChalKC evalTypeAMkChalKC
   evalTypeARecvMkChalKC mkAtomSetMstE mkSendArm_roQuery mkSendArm_roRootQuery mkSendBaseArmC
   mkSendShadowStTy mkSendStTy sampleMkSendChalKC slotOfSidTy syncMkSendShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
  (ckSendKindHandleCH finishPreparedSendMkChalHC mkSendArm_recvH mkSendArm_sendH
   mkSendKindFinishCH mkSendKindHandleCH mkSendKindInitCH mkSendLegRecvHC mkSendLegSendHC
   mkSendShadowStHTy prfCkSend1KeyKindProgH prfMkSend1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
  (prfMkSend1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot
  (evalSlotTargetForgedChalKC slotHaltedAtomE slotRoArmC slotRoRootArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (m5SlotRecvChalClosedHC m5SlotRecvChalHC m5SlotSendClosedHC m5SlotShadowStHTy
   prfCkRecv1KeyKindProgH prfCkRecvKindHandleCH prfMkRecv1KeyKindProgH prfMkRecvKindFinishCH
   prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
  (prfMkRecv1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shPostRen
  shPreRen shadowArmC shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base (qin_liftM5Comp1 qin_roM5ShadowArmC
  qin_roRootM5ShadowArmC)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs
  (canonM5CkRecvR canonM5CkSendR canonM5MkRecvR canonM5MkSendR m5CkRecvSplitNums m5CkRecvSplitOK
   m5CkSendSplitNums m5CkSendSplitOK m5MkRecvSplitNums m5MkRecvSplitOK m5MkSendSplitNums
   m5MkSendSplitOK prfCkRecv1KeyKindProgH_splitCert prfCkSend1KeyKindProgH_splitCert
   prfMkRecv1KeyKindProgH_splitCert prfMkSend1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
  (ckSendH_finish_nb ckSendH_finish_pb ckSendH_handle_nb ckSendH_handle_pb ckSendH_inRange
   ckSendH_init_nb ckSendH_init_pb compQueriesB mkSendH_finish_nb mkSendH_finish_pb
   mkSendH_handle_nb mkSendH_handle_pb mkSendH_init_nb mkSendH_init_pb queriesIn_of_compQueriesB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot
  (ckRecvH_finish_nb ckRecvH_finish_pb ckRecvH_handle_nb ckRecvH_handle_pb ckRecvH_inRange
   ckRecvH_init_nb ckRecvH_init_pb mkRecvH_finish_nb mkRecvH_finish_pb mkRecvH_handle_nb
   mkRecvH_handle_pb mkRecvH_init_nb mkRecvH_init_pb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (authPhaseB authPhaseB_clampPhase1
  canonAuthPrimC_stats canonPrfMkC_stats compNB_clampPhase1 compNodes_reSampC of_authPhaseB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (compReq_asmExtCodeC_le_7_nodes)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf (qin_dispatchAuthQ)
open Computational.Proofs.WordRAM.Compile.PqQueriesInLift (qin_compRename)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS costAtS_eq_of_dispatchesToS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (QueriesLeave mk_prim_queryBound_of_prog
  wireEval_weighted_queryBound wirePred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (AuCkShortDom M5PrfStaticPack auCkAns
  auMkAns ckFlavor ge6_of_ge64 mkFlavor pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuMkShortDom
  guardedQueriesWithin_of_queries_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (cost_canonAuthPTagQuery_overhead
  cost_widenPBE_overhead pureEval?_canonAuthPTagQuery reSampC_compRename_gen widenAeadDom_exprRename
  widenDmkDom_exprRename widenPBE_exprRename widenSigDom_exprRename widenSpqrRecvDom_exprRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPTagQuery canonAuthPrimC
  canonAuthPrimR canonPrfMkC canonPrfMkC_queries canonPrfMkQuery canonPrfMkR canonSaltE fit32VarE
  mapQueryComp mapQueryRed pqPrfMkWireSecW querySerReSamp tightWidths zero32E)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (canonPrimReSamp_queries_unit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampTypeCost
  cost_clampPhase1_le redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (auPTagHmExactB canonAuPrimC_cost_le
  costAtS_reSampC mapQueryComp_costAtS_le_mul mapQueryComp_cost_le_mul)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPrfMkCapG
  pqECNatAuthPrimG pqECNatPrfMkG pqECNatReSampG queryRG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  UnboundedAuthSide mkChalPreds pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer pqPrfMkQuerySer)

/-! ## §1. Static `compReq ≤ 2000000` & Fixed-Phase Cost (`hp_fix_le`) -/

private theorem phase_compReq_authPrim_le {w L0 S0 Q0 N0 : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c0 : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hPB : authPhaseB L0 S0 Q0 c0 = true) (hNB : compNB N0 c0 = true)
    (hBound : 7 * (N0 + 25 * Q0) ≤ 2000000) :
    compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c0)) ≤ 2000000 := by
  have pQ := (of_authPhaseB hPB).2.2
  have mN := compNodes_le_of_nb hNB
  have hst := (canonAuthPrimC_stats tightWidths c0).2.2.2.1
  have cR := compReq_asmExtCodeC_le_7_nodes (I := pqAuthPrimIface) hw hw0 (pqBaseSampFn w hw0) rfl _
    (queryRG (querySerReSamp (pqAuthPrimQuerySer hw0) (pqBaseSampFn w hw0)) hw0
      (auAuthPrimCapG authAnsCap))
    (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c0))
  rw [compNodes_reSampC] at cR
  have hmul := Nat.mul_le_mul_left 25 pQ
  dsimp only [pqECNatAuthPrimG, pqECNatReSampG]; omega

private theorem phase_compReq_prfMk_le {w L0 S0 Q0 N0 : ℕ} (hw : 64 ≤ w) (hw6 : 6 ≤ w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c0 : Comp pqAtomicOps pqPrfMkIface Γ t)
    (hPB : authPhaseB L0 S0 Q0 c0 = true) (hNB : compNB N0 c0 = true)
    (hBound : 7 * (N0 + 25 * Q0) ≤ 2000000) :
    compReq (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (reSampC (pqBaseSampFn w (by omega)) (canonPrfMkC tightWidths c0)) ≤ 2000000 := by
  have hw0 : 0 < w := by omega
  have pQ := (of_authPhaseB hPB).2.2
  have mN := compNodes_le_of_nb hNB
  have hst := (canonPrfMkC_stats tightWidths c0).2.2.2.1
  have cR := compReq_asmExtCodeC_le_7_nodes (I := pqPrfMkIface) hw hw0 (pqBaseSampFn w hw0) rfl _
    (queryRG (querySerReSamp (pqPrfMkQuerySer hw6) (pqBaseSampFn w hw0)) hw0
      (auPrfMkCapG authAnsCap))
    (reSampC (pqBaseSampFn w hw0) (canonPrfMkC tightWidths c0))
  rw [compNodes_reSampC] at cR
  have hmul := Nat.mul_le_mul_left 25 pQ
  dsimp only [pqECNatPrfMkG, pqECNatReSampG]; omega

private theorem ck_hp_fix_le_of {S : Setup} {w cFix : ℕ} (hw : 0 < w)
    (R : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32)) .unit .bool .bool)
    (hT : Computational.Proofs.WordRAM.Compile.CompileSimOn.RedQueriesIn
      (CanonComp.AuthPTagInRange tightWidths) R)
    (hFix : R.init.cost + R.finish.cost ≤ cFix) :
    let Rc := reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 R))
    35 * (Rc.init.cost + Rc.finish.cost) ≤ 10850 * cFix + 200000000 := by
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hi0 := cost_clampPhase1_le R.init
  have hct : clampTypeCost (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32)) ≤ 10000 := by decide
  dsimp only [reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonAuPrimC_cost_le _ hTc.init
  have hf := canonAuPrimC_cost_le _ hT.finish
  dsimp only [canonAuthPrimR, mapQueryRed, canonAuthPrimC, clampIn1] at hi hf ⊢; omega

private def mkExactTagB : pqPrfMkIface.Tag → Bool
  | .inl t => auPTagHmExactB t
  | .inr s => decide (s.val = 32)

private abbrev CkExactTag (t : AuthPTag) : Prop := auPTagHmExactB t = true
private abbrev MkExactTag (g : pqPrfMkIface.Tag) : Prop := mkExactTagB g = true

private theorem cost_canonAuthPTagQuery_hm55 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t0 : AuthPTag) (hg : CkExactTag t0) (e : Expr pqAtomicOps Γ t0.dom) :
    (canonAuthPTagQuery tightWidths inj t0 e).cost ≤ 55 * (e.cost + t0.qCost) := by
  refine (cost_canonAuthPTagQuery_overhead tightWidths inj hinj t0 e).trans ?_
  have hTW :
      tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  rcases t0 with t | t <;> cases t <;>
    simp only [CkExactTag, auPTagHmExactB, decide_eq_true_eq,
      CanonComp.canonAuthPTag, AutoPqCanonMiscRen.canonAuthPTagOverhead,
      AutoPqCanonMiscRen.widenPBEOverhead, AuthPTag.qCost, PTag.qCost, FirstMsgPTag.qCost]
      at hg ⊢ <;>
    (try split_ifs) <;> omega

private theorem cost_canonPrfMkQuery_hm55 {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfMkIface.Tag) (hg : MkExactTag g) (e : Expr pqAtomicOps Γ (pqPrfMkIface.dom g)) :
    (canonPrfMkQuery tightWidths g e).cost ≤ 55 * (Comp.query g e).cost := by
  rcases g with t0 | s
  · exact cost_canonAuthPTagQuery_hm55
      (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') (fun _ _ => rfl) t0 hg e
  · let s' : ℕ+ := s
    have hs : s'.val = 32 := of_decide_eq_true hg
    have hs32 : (s' + (32 : ℕ+)).val = s'.val + 32 := rfl
    dsimp only [canonPrfMkQuery, Comp.cost, msgKeyPrfOracle] at e ⊢
    have h32 : (32 : ℕ+).val = 32 := rfl
    have hMk : tightWidths.prfMk.val = 32 := rfl
    have h1 := cost_widenPBE_overhead (32 : ℕ+) tightWidths.prfMk (zero32E (Γ := Γ))
    have h2 := cost_widenPBE_overhead (32 : ℕ+) tightWidths.prfMk (fit32VarE s' (Γ := Γ))
    have hW0 : AutoPqCanonMiscRen.widenPBEOverhead (32 : ℕ+) tightWidths.prfMk = 0 := rfl
    rw [hW0, Nat.add_zero] at h1 h2
    have hz0 : (zero32E (Γ := Γ)).cost ≤ 70 := by
      simp only [zero32E, Expr.cost, AtomicPureOp.cost, List.length_replicate, h32]; omega
    have hf0 : (fit32VarE s' (Γ := Γ)).cost ≤ 2 * s'.val + 170 := by
      simp only [fit32VarE, zero32E, Expr.cost, AtomicPureOp.cost,
        List.length_replicate, h32, hs32]; omega
    dsimp only [s'] at hs h2 hf0; clear hs32 s'
    unfold canonSaltE; simp only [Expr.cost]; omega

private theorem canonAuMkC_exact_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hc : QueriesIn MkExactTag c) :
    (canonPrfMkC tightWidths c).cost ≤ 55 * c.cost := by
  simpa [canonPrfMkC] using mapQueryComp_cost_le_mul (K := 55) (by decide)
    (fun g e => canonPrfMkQuery tightWidths g e)
    (fun g hg e => cost_canonPrfMkQuery_hm55 g hg e) c hc

private theorem qin_exact_ck {Γ t} {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    (h : compQueriesB auPTagHmExactB c = true) : QueriesIn CkExactTag c :=
  queriesIn_of_compQueriesB auPTagHmExactB (fun _ h => h) c h

private theorem qin_exact_mk {Γ t} {c : Comp pqAtomicOps pqPrfMkIface Γ t}
    (h : compQueriesB mkExactTagB c = true) : QueriesIn MkExactTag c :=
  queriesIn_of_compQueriesB mkExactTagB (fun _ h => h) c h

private theorem qin_shadowArmC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {sh A St Q R : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps I [A, St, Q] (.prod R St)}
    (h : QueriesIn U arm) : QueriesIn U (shadowArmC (sh := sh) arm) := by
  dsimp only [shadowArmC]; exact ⟨trivial, ⟨qin_compRename h, trivial⟩⟩

private theorem qin_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {sh A St Q R t : Ty pqAtomicSig}
    {body : Comp pqAtomicOps I [A, St, sh, Q] (.prod t sh)}
    {post : Comp pqAtomicOps I [t, A, St, Q] (.prod R St)}
    (hb : QueriesIn U body) (hp : QueriesIn U post) : QueriesIn U (shadowBindC body post) := by
  dsimp only [shadowBindC]
  exact ⟨trivial, ⟨trivial, ⟨qin_compRename hb, ⟨⟨trivial, qin_compRename hp⟩, trivial⟩⟩⟩⟩

private theorem mk_hp_fix_le_of {S : Setup} {w cFix : ℕ} (hw : 0 < w)
    (R : CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S) .unit .unit .bool .bool)
    (hiQ : QueriesIn MkExactTag R.init) (hfQ : QueriesIn MkExactTag R.finish)
    (hFix : R.init.cost + R.finish.cost ≤ cFix) :
    let Rc := reSampR (pqBaseSampFn w hw) (canonPrfMkR tightWidths R)
    35 * (Rc.init.cost + Rc.finish.cost) ≤ 10850 * cFix + 200000000 := by
  dsimp only [reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonAuMkC_exact_cost_le _ hiQ
  have hf := canonAuMkC_exact_cost_le _ hfQ
  dsimp only [canonPrfMkR, mapQueryRed, canonPrfMkC] at hi hf ⊢; omega

/-! ## §2. Tight Per-Kind `costAtS` (`1925 * cOn` Online & `35 * cOff` Offline) & Offline Guards -/

section FastQueryRec

private abbrev primI0 := _root_.SignalPqxdh.LegacyCosted.pqPrimIface
private abbrev mkI0 := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface

private noncomputable def compQPredRec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (P : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) : Bool :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ rc rk => rc && rk) (fun _ _ _ rc rd => rc && rd)
    (fun _ _ _ rn rs => rn && rs) (fun _ _ _ rl rr => rl && rr)
    (fun _ _ => true) (fun g _ => P g)
    (fun _ _ _ rb => rb) (fun _ _ _ rp => rp) (fun _ _ _ rp => rp)
    (fun _ _ _ rf => rf) (fun _ _ _ _ rp => rp) (fun _ _ _ _ rf => rf)
    Γ t c

private noncomputable def legCompQPredRec {ι : Type} {T : OracleSpec ι}
    (I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T) (P : I.Tag → Bool)
    {Γ : List PT} {t : PT} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I Γ t) : Bool :=
  @Comp.rec _root_.SignalPqxdh.LegacyCosted.pqSig ι T _root_.SignalPqxdh.LegacyCosted.pqxdhOps I
    (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ rc rk => rc && rk) (fun _ _ _ rc rd => rc && rd)
    (fun _ _ _ rn rs => rn && rs) (fun _ _ _ rl rr => rl && rr)
    (fun _ _ => true) (fun g _ => P g)
    (fun _ _ _ rb => rb) (fun _ _ _ rp => rp) (fun _ _ _ rp => rp)
    (fun _ _ _ rf => rf) (fun _ _ _ _ rp => rp) (fun _ _ _ _ rf => rf)
    Γ t c

private theorem queriesIn_of_compQPredRec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (P : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (h : compQPredRec I P c = true) :
    QueriesIn (fun g => P g = true) c := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => exact h
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
      change (_ && _) = true at h
      rw [Bool.and_eq_true] at h
      exact ⟨ihc h.1, ihk h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih h

private theorem compQPredRec_compRename {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (P : I.Tag → Bool) {Γ Δ : List (Ty pqAtomicSig)} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    compQPredRec I P (compRename ξ c) = compQPredRec I P c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c k ihc ihk =>
      change (compQPredRec I P (compRename ξ c) && compQPredRec I P (compRename (liftRen ξ) k)) =
        (compQPredRec I P c && compQPredRec I P k)
      rw [ihc, ihk]
  | ite _ c d ihc ihd =>
      change (compQPredRec I P (compRename ξ c) && compQPredRec I P (compRename ξ d)) =
        (compQPredRec I P c && compQPredRec I P d)
      rw [ihc, ihd]
  | caseOpt _ n s ihn ihs =>
      change (compQPredRec I P (compRename ξ n) && compQPredRec I P (compRename (liftRen ξ) s)) =
        (compQPredRec I P n && compQPredRec I P s)
      rw [ihn, ihs]
  | caseSum _ l r ihl ihr =>
      change (compQPredRec I P (compRename (liftRen ξ) l) && compQPredRec I P (compRename (liftRen ξ) r)) =
        (compQPredRec I P l && compQPredRec I P r)
      rw [ihl, ihr]
  | iter _ _ bd ih | findM _ _ bd ih | anyM _ _ bd ih | mapM _ _ bd ih | consumeFirstM _ _ bd _ ih =>
      exact ih (liftRen ξ)
  | foldM _ _ _ f ih => exact ih (liftRen (liftRen ξ))

private theorem compQPredRec_mapSamp {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (P : A.toIface.Tag → Bool) {Γ : List (Ty pqAtomicSig)}
    (s : _root_.SignalPqxdh.LegacyCosted.PSamp) :
    compQPredRec A.toIface P (mapSamp A s (Γ := Γ)) = true := by
  cases s <;> rfl

private def castLegacySamp {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = _root_.SignalPqxdh.LegacyCosted.pqSamplers)
    (s : I.smp.Samp) : _root_.SignalPqxdh.LegacyCosted.PSamp :=
  cast (congrArg ReductionDsl.Samplers.Samp hsmp) s

private theorem castLegacySamp_ty {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = _root_.SignalPqxdh.LegacyCosted.pqSamplers)
    (s : I.smp.Samp) : (castLegacySamp hsmp s).ty = I.smp.sTy s := by
  rcases I with ⟨Tag, dom, cod, smp, tagSpec, toQ, toR, qCost, hI⟩
  dsimp only at hsmp s ⊢; subst hsmp; rfl

private theorem compQPredRec_mapComp_tl {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) (P : A.toIface.Tag → Bool) (PL : I.Tag → Bool)
    (hS : ∀ {Γ : List PT} (s : I.smp.Samp) (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (I.smp.sDom s)),
      compQPredRec A.toIface P (mapComp tl (.sample s e)) = true)
    (hQ : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
      compQPredRec A.toIface P (tl.mapQuery g e) = PL g)
    {Γ : List PT} {t : PT} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I Γ t) :
    compQPredRec A.toIface P (mapComp tl c) = legCompQPredRec I PL c := by
  induction c with
  | ret _ => rfl
  | sample s e => exact hS s e
  | query g e => exact hQ g (mapExpr e)
  | bind c k ihc ihk | ite _ c k ihc ihk | caseOpt _ c k ihc ihk | caseSum _ c k ihc ihk =>
      change (compQPredRec A.toIface P (mapComp tl c) && compQPredRec A.toIface P (mapComp tl k)) =
        (legCompQPredRec I PL c && legCompQPredRec I PL k)
      rw [ihc, ihk]
  | iter _ _ bd ih | findM _ _ bd ih | anyM _ _ bd ih | mapM _ _ bd ih | consumeFirstM _ _ bd _ ih
  | foldM _ _ _ bd ih => exact ih

private noncomputable def legPrimTagPred (P : pqAuthPrimIface.Tag → Bool) : primI0.Tag → Bool
  | .x25519 => P (.inl .x25519)
  | .x25519Base => P (.inl .x25519Base)
  | .isCanonical => P (.inl .isCanonical)
  | .pow8 => P (.inl .pow8)
  | .sigPkGen => P (.inl .sigPkGen)
  | .sigSign m => P (.inl (.sigSign m))
  | .sigVerify m => P (.inl (.sigVerify m))
  | .kemKeyGen => P (.inl .kemKeyGen)
  | .kemEncaps => P (.inl .kemEncaps)
  | .kemDecaps => P (.inl .kemDecaps)
  | .hkdfDerive96 w => P (.inl (.hkdfDerive96 w))
  | .rootCreateChain => P (.inr .rootCreateChain)
  | .chainKdfSeed => P (.inr .chainKdfSeed)
  | .chainKdfNext => P (.inr .chainKdfNext)
  | .spqrInitSend p c => P (.inr (.spqrInitSend p c))
  | .spqrInitRecv p c => P (.inr (.spqrInitRecv p c))
  | .deriveMsgKeys s => P (.inr (.deriveMsgKeys s))
  | .aeadEnc a m c => P (.inr (.aeadEnc a m c))
  | .aeadDec a c m => P (.inr (.aeadDec a c m))

private noncomputable def legMkTagPred (P : pqPrfMkIface.Tag → Bool) : mkI0.Tag → Bool
  | .inl t => legPrimTagPred (fun g => P (.inl g)) t
  | .inr s => P (.inr s)

private theorem compQPredRec_mapComp_tlAuthPrim (P : pqAuthPrimIface.Tag → Bool)
    {Γ : List PT} {t : PT} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps primI0 Γ t) :
    compQPredRec pqAuthPrimIface P (mapComp tlAuthPrim c) = legCompQPredRec primI0 (legPrimTagPred P) c :=
  compQPredRec_mapComp_tl tlAuthPrim P (legPrimTagPred P) (fun s _ => compQPredRec_mapSamp aiAuthPrim P s)
    (fun g _ => by cases g <;> rfl) c

private theorem compQPredRec_mapComp_tlPrfMk (P : pqPrfMkIface.Tag → Bool)
    {Γ : List PT} {t : PT} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 Γ t) :
    compQPredRec pqPrfMkIface P (mapComp tlPrfMk c) = legCompQPredRec mkI0 (legMkTagPred P) c :=
  compQPredRec_mapComp_tl tlPrfMk P (legMkTagPred P) (fun s _ => compQPredRec_mapSamp aiPrfMk P s)
    (fun g _ => by rcases g with t | s; cases t <;> rfl; rfl) c

private theorem legCompQPredRec_liftPrimComp (P : pqPrfMkIface.Tag → Bool)
    {Γ : List PT} {t : PT} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps primI0 Γ t) :
    legCompQPredRec mkI0 (legMkTagPred P)
        (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
      legCompQPredRec primI0 (legPrimTagPred (fun g => P (.inl g))) c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c k ihc ihk | ite _ c k ihc ihk | caseOpt _ c k ihc ihk | caseSum _ c k ihc ihk =>
      change (legCompQPredRec mkI0 (legMkTagPred P) (liftPrimComp c) &&
          legCompQPredRec mkI0 (legMkTagPred P) (liftPrimComp k)) =
        (legCompQPredRec primI0 (legPrimTagPred (fun g => P (.inl g))) c &&
          legCompQPredRec primI0 (legPrimTagPred (fun g => P (.inl g))) k)
      rw [ihc, ihk]
  | iter _ _ bd ih | findM _ _ bd ih | anyM _ _ bd ih | mapM _ _ bd ih | consumeFirstM _ _ bd _ ih
  | foldM _ _ _ bd ih => exact ih

private theorem legCompQPredRec_bind (P : mkI0.Tag → Bool) {Γ : List PT} {a b : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 (a :: Γ) b) :
    legCompQPredRec mkI0 P (.bind c k) = (legCompQPredRec mkI0 P c && legCompQPredRec mkI0 P k) := rfl

private theorem legCompQPredRec_ite (P : mkI0.Tag → Bool) {Γ : List PT} {t : PT}
    (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (c d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 Γ t) :
    legCompQPredRec mkI0 P (.ite b c d) = (legCompQPredRec mkI0 P c && legCompQPredRec mkI0 P d) := rfl

private theorem legCompQPredRec_caseOpt (P : mkI0.Tag → Bool) {Γ : List PT} {a t : PT}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt a))
    (n : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 Γ t)
    (s : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 (a :: Γ) t) :
    legCompQPredRec mkI0 P (.caseOpt e n s) = (legCompQPredRec mkI0 P n && legCompQPredRec mkI0 P s) := rfl

private theorem legCompQPredRec_caseSum (P : mkI0.Tag → Bool) {Γ : List PT} {a b t : PT}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.sum a b))
    (l : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 (a :: Γ) t)
    (r : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 (b :: Γ) t) :
    legCompQPredRec mkI0 P (.caseSum e l r) = (legCompQPredRec mkI0 P l && legCompQPredRec mkI0 P r) := rfl

private theorem qin_exact_ck_rec {Γ t} {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    (h : compQPredRec pqAuthPrimIface auPTagHmExactB c = true) : QueriesIn CkExactTag c :=
  queriesIn_of_compQPredRec pqAuthPrimIface auPTagHmExactB c h

private theorem qin_exact_mk_rec {Γ t} {c : Comp pqAtomicOps pqPrfMkIface Γ t}
    (h : compQPredRec pqPrfMkIface mkExactTagB c = true) : QueriesIn MkExactTag c :=
  queriesIn_of_compQPredRec pqPrfMkIface mkExactTagB c h

private theorem qin_exact_ck_map {Γ t} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps primI0 Γ t)
    (h : legCompQPredRec primI0 (legPrimTagPred auPTagHmExactB) c = true) :
    QueriesIn CkExactTag (mapComp tlAuthPrim c) :=
  qin_exact_ck_rec (by rw [compQPredRec_mapComp_tlAuthPrim]; exact h)

private theorem qin_exact_mk_map {Γ t} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 Γ t)
    (h : legCompQPredRec mkI0 (legMkTagPred mkExactTagB) c = true) :
    QueriesIn MkExactTag (mapComp tlPrfMk c) :=
  qin_exact_mk_rec (by rw [compQPredRec_mapComp_tlPrfMk]; exact h)

private theorem qin_exact_mk_mapPrim {Γ t} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps primI0 Γ t)
    (h : legCompQPredRec primI0 (legPrimTagPred (fun g => mkExactTagB (.inl g))) c = true) :
    QueriesIn MkExactTag (mapComp tlPrfMk (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c)) :=
  qin_exact_mk_map _ (by rw [legCompQPredRec_liftPrimComp]; exact h)

end FastQueryRec

private theorem ckSendH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn CkExactTag (ckSendKindHandleCH S F) := by
  unfold ckSendKindHandleCH
  refine qin_dispatchAuthQ
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck_map _ (by as_aux_lemma => krfl)))
      (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck_map _ (by as_aux_lemma => krfl)))
      (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck_map _ (by as_aux_lemma => krfl)))
      (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck_map _ (by as_aux_lemma => krfl)))
      (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC trivial)
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))

private theorem ckRecvH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn CkExactTag (prfCkRecvKindHandleCH S F) := by
  unfold prfCkRecvKindHandleCH
  refine ⟨trivial, qin_dispatchAuthQ
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck_map _ (by as_aux_lemma => krfl)))
      (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck_map _ (by as_aux_lemma => krfl)))
      (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck_map _ (by as_aux_lemma => krfl)))
      (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck_map _ (by as_aux_lemma => krfl)))
      (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC trivial)
    (qin_shadowArmC (qin_exact_ck_rec (by as_aux_lemma => krfl)))⟩

private theorem mkSendLegSend_exact (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    legCompQPredRec mkI0 (legMkTagPred mkExactTagB) (mkSendLegSendHC S K_on K_ro opk) = true := by
  unfold mkSendLegSendHC finishPreparedSendMkChalHC sampleMkSendChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    legCompQPredRec_bind, legCompQPredRec_ite, legCompQPredRec_caseOpt, legCompQPredRec_liftPrimComp]
  cases opk <;> krfl

private theorem mkSendLegRecv_exact (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    legCompQPredRec mkI0 (legMkTagPred mkExactTagB) (mkSendLegRecvHC S K_on K_ro opk) = true := by
  unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    legCompQPredRec_bind, legCompQPredRec_ite, legCompQPredRec_caseOpt, legCompQPredRec_liftPrimComp]
  cases opk <;> krfl

private theorem m5SlotRecvChal_exact (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    legCompQPredRec mkI0 (legMkTagPred mkExactTagB) (m5SlotRecvChalClosedHC S K_on K_ro opk) = true := by
  unfold m5SlotRecvChalClosedHC m5SlotRecvChalHC evalSlotTargetForgedChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    legCompQPredRec_bind, legCompQPredRec_caseOpt, legCompQPredRec_liftPrimComp]
  cases opk <;> krfl

private theorem mkSendH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn MkExactTag (mkSendKindHandleCH S F) := by
  unfold mkSendKindHandleCH
  refine qin_dispatchAuthQ
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlPrfMk (qin_exact_mk_map _ (mkSendLegSend_exact S F.K_on F.K_ro true)))
      (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlPrfMk (qin_exact_mk_map _ (mkSendLegSend_exact S F.K_on F.K_ro false)))
      (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlPrfMk (qin_exact_mk_map _ (mkSendLegRecv_exact S F.K_on F.K_ro true)))
      (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlPrfMk (qin_exact_mk_map _ (mkSendLegRecv_exact S F.K_on F.K_ro false)))
      (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC trivial)
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))

private theorem mkRecvH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn MkExactTag (prfMkRecvKindHandleCH S F) := by
  unfold prfMkRecvKindHandleCH
  refine ⟨trivial, qin_dispatchAuthQ
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC
      (show QueriesIn MkExactTag (liftM5Comp1 tlPrfMk (liftPrimComp _) _) from
        qin_liftM5Comp1 tlPrfMk (qin_exact_mk_mapPrim _ (by as_aux_lemma => krfl)))
      (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC
      (show QueriesIn MkExactTag (liftM5Comp1 tlPrfMk (liftPrimComp _) _) from
        qin_liftM5Comp1 tlPrfMk (qin_exact_mk_mapPrim _ (by as_aux_lemma => krfl)))
      (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlPrfMk (qin_exact_mk_map _ (m5SlotRecvChal_exact S F.K_on F.K_ro true)))
      (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowBindC (qin_liftM5Comp1 tlPrfMk (qin_exact_mk_map _ (m5SlotRecvChal_exact S F.K_on F.K_ro false)))
      (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))
    (qin_shadowArmC trivial)
    (qin_shadowArmC (qin_exact_mk_rec (by as_aux_lemma => krfl)))⟩

private theorem ck_costAtS_on_le_of {S : Setup} {w cOn : ℕ} (hw : 0 < w) {σ : Ty pqAtomicSig}
    (cH : Comp pqAtomicOps pqAuthPrimIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hEx : QueriesIn CkExactTag cH) (st : σ.denote) (t : AuthQuery S)
    (hCert : costAtS cH (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ cOn) :
    35 * costAtS (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths cH))
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ 1925 * cOn := by
  let ρ : Env [σ, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  have hRe := costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw) (canonAuthPrimC tightWidths cH) ρ
  have h55 : costAtS (canonAuthPrimC tightWidths cH) ρ ≤ 55 * costAtS cH ρ := by
    simpa [canonAuthPrimC] using mapQueryComp_costAtS_le_mul (K := 55) (by decide)
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths _ (fun _ _ _ => rfl) g e ρ')
      (fun g hg e => cost_canonAuthPTagQuery_hm55
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e)
      cH hEx ρ
  exact le_trans (Nat.mul_le_mul_left 35 (hRe.le.trans (h55.trans (Nat.mul_le_mul_left 55 hCert)))) (by omega)

private theorem mk_costAtS_on_le_of {S : Setup} {w cOn : ℕ} (hw : 0 < w) {σ : Ty pqAtomicSig}
    (cH : Comp pqAtomicOps pqPrfMkIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hEx : QueriesIn MkExactTag cH) (st : σ.denote) (t : AuthQuery S)
    (hCert : costAtS cH (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ cOn) :
    35 * costAtS (reSampC (pqBaseSampFn w hw) (canonPrfMkC tightWidths cH))
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ 1925 * cOn := by
  let ρ : Env [σ, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  have hRe := costAtS_reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw) (canonPrfMkC tightWidths cH) ρ
  have h55 : costAtS (canonPrfMkC tightWidths cH) ρ ≤ 55 * costAtS cH ρ := by
    simpa [canonPrfMkC] using mapQueryComp_costAtS_le_mul (K := 55) (by decide)
      (fun g e => canonPrfMkQuery tightWidths g e)
      (fun g e ρ' => by
        rcases g with t0 | _
        · exact pureEval?_canonAuthPTagQuery tightWidths
            (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') (fun _ _ _ => rfl) t0 e ρ'
        · rfl)
      (fun g hg e => cost_canonPrfMkQuery_hm55 g hg e) cH hEx ρ
  exact le_trans (Nat.mul_le_mul_left 35 (hRe.le.trans (h55.trans (Nat.mul_le_mul_left 55 hCert)))) (by omega)

private theorem mapQueryComp_eq_self_of_noQuery {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) →
      Comp pqAtomicOps I Γ (I.cod g))
    {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ u)
    (hz : QueriesIn (fun _ => False) c) : mapQueryComp fQ c = c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => exact False.elim hz
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [mapQueryComp]; rw [ih1 hz.1, ih2 hz.2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [mapQueryComp]; rw [ih hz]

private theorem dispatchAuthQ_costAtS_off_eq {S : Setup} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) →
      Comp pqAtomicOps I Γ (I.cod g))
    {St : Ty pqAtomicSig} {a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12}
    (hzRo : QueriesIn (fun _ => False) armRo) (hzRt : QueriesIn (fun _ => False) armRoRoot)
    (st : St.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    let h := dispatchAuthQ (I := I) (Γ := [St, (authCodec S).Q]) (out := .prod (authCodec S).R St)
      (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12
    costAtS (mapQueryComp fQ h) (.cons st (.cons ((authCodec S).qenc t) .nil)) =
      costAtS h (.cons st (.cons ((authCodec S).qenc t) .nil)) := by
  intro h
  let ρ : Env [St, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  cases t with
  | roQuery _ =>
      have hDc : DispatchesToS (mapQueryComp fQ h) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS h ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
      congr 1; rw [mapQueryComp_eq_self_of_noQuery fQ (compRename _ armRo) (qin_compRename hzRo)]
  | roRootQuery _ _ =>
      have hDc : DispatchesToS (mapQueryComp fQ h) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS h ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
      congr 1; rw [mapQueryComp_eq_self_of_noQuery fQ (compRename _ armRoRoot) (qin_compRename hzRt)]
  | _ => cases h1

private theorem shadowArmC_queries_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)) :
    (shadowArmC (sh := sh) arm).queries w ws = arm.queries w ws := by
  simp only [shadowArmC, Comp.queries, compRename_queries]; omega

private theorem shadowBindC_queries_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh t0 r0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t0 sh))
    (post : Comp pqAtomicOps I (t0 :: a :: σR :: Γ) (.prod r0 σR)) :
    (shadowBindC pre post).queries w ws = pre.queries w ws + post.queries w ws := by
  dsimp only [shadowBindC, Comp.queries]; rw [compRename_queries, compRename_queries]; omega

private theorem slot_ro_noQuery {ι : Type} {T : OracleSpec ι} (A : AtomicIface T) (F : AuthKindFuels)
    {Q : Ty pqAtomicSig} :
    QueriesIn (fun _ => False) (shadowArmC (sh := shA) (slotRoArmC (Γ := [Q]) A F.K_cap)) ∧
    QueriesIn (fun _ => False) (shadowArmC (sh := shA) (slotRoRootArmC (Γ := [Q]) A F.K_cap)) :=
  ⟨qin_shadowArmC ⟨qin_roM5ShadowArmC A false F.K_cap _ _, trivial⟩,
   qin_shadowArmC ⟨trivial, ⟨qin_roRootM5ShadowArmC A false F.K_cap _ _, trivial⟩⟩⟩

private theorem slot_ro_queries_zero {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    (F : AuthKindFuels) {Q : Ty pqAtomicSig} :
    (shadowArmC (sh := shA) (slotRoArmC (Γ := [Q]) A F.K_cap)).queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (shadowArmC (sh := shA) (slotRoRootArmC (Γ := [Q]) A F.K_cap)).queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [shadowArmC_queries_loc]; dsimp only [slotRoArmC, Comp.queries]
    rw [Nat.add_zero]; exact roM5ShadowArmC_queries_zero A false (fun _ => 1) F.K_cap _ _
  · rw [shadowArmC_queries_loc]; dsimp only [slotRoRootArmC, Comp.queries]
    rw [roRootM5ShadowArmC_queries_zero A false (fun _ => 1) F.K_cap _ _]; rfl

private theorem slot_costAtS_off_le_of {S : Setup} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (f : SampFn I)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) →
      Comp pqAtomicOps I Γ (I.cod g))
    {cOff : ℕ} {a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12}
    (hzRo : QueriesIn (fun _ => False) armRo) (hzRt : QueriesIn (fun _ => False) armRoRoot)
    (st : m5SlotShadowStHTy.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1)
    (hCert : costAtS (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0))
      (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12))
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ cOff) :
    35 * costAtS (reSampC f (mapQueryComp fQ
      (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0))
        (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12))))
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ 35 * cOff := by
  let ρ : Env [m5SlotShadowStHTy, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  let c0 : Comp pqAtomicOps I [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
    .ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0))
      (dispatchAuthQ (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)
  have hRe := costAtS_reSampC (I := I) f (mapQueryComp fQ c0) ρ
  have hEq : costAtS (mapQueryComp fQ c0) ρ = costAtS c0 ρ := by
    dsimp only [c0, mapQueryComp, costAtS]; split_ifs
    · rfl
    · exact congrArg (fun x => (slotHaltedAtomE (.fst .v0)).cost + x + 1)
        (dispatchAuthQ_costAtS_off_eq fQ hzRo hzRt st t h1)
  exact Nat.mul_le_mul_left 35 ((hRe.trans hEq).le.trans hCert)

private theorem canonMkReSamp_queries_unit (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    (reSampC (pqBaseSampFn w hw) (canonPrfMkC tightWidths c)).queries (fun _ => 1) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) :=
  (queries_reSampC (I := pqPrfMkIface) (f := pqBaseSampFn w hw) (fun _ => 1) (fun _ => 0) _).trans
    (canonPrfMkC_queries tightWidths (fun _ => rfl) (fun _ => rfl) c)

private theorem dispatchAuthQ_guarded_kind1 {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface pqAtomicSig T₁} (S : Setup) (f : SampFn I₁)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I₁.Tag), Expr pqAtomicOps Γ (I₁.dom g) →
      Comp pqAtomicOps I₁ Γ (I₁.cod g))
    (hQ : ∀ {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ u),
      (reSampC f (mapQueryComp fQ c)).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0))
    {St : Ty pqAtomicSig}
    (A : AnsPred (reSampI I₁ f)) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (Q_cap : ℕ)
    (s : St.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1)
    {a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12}
    (hzRo : armRo.queries (fun _ => 1) (fun _ => 0) = 0)
    (hzRt : armRoRoot.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin (reSampI I₁ f) A Q (fun _ => 1) Q_cap
      (wireEval (reSampC f (mapQueryComp fQ
        (dispatchAuthQ (I := I₁) (Γ := [St, (authCodec S).Q]) (out := .prod (authCodec S).R St)
          (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)))
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  cases t with
  | roQuery sec =>
      dsimp only [dispatchAuthQ, mapQueryComp, reSampC, wireEval, authCodec,
        _root_.SignalPqxdh.Costed.authQenc, Expr.eval, Env.get, Expr.v0]
      refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
      change (reSampC f (mapQueryComp fQ (compRename _ armRo))).queries (fun _ => 1) (fun _ => 0) = 0
      rw [hQ]; exact (compRename_queries _ _ _ armRo).trans hzRo
  | roRootQuery rk dh =>
      dsimp only [dispatchAuthQ, mapQueryComp, reSampC, wireEval, authCodec,
        _root_.SignalPqxdh.Costed.authQenc, Expr.eval, Env.get, Expr.v0]
      refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
      change (reSampC f (mapQueryComp fQ (compRename _ armRoRoot))).queries (fun _ => 1) (fun _ => 0) = 0
      rw [hQ]; exact (compRename_queries _ _ _ armRoRoot).trans hzRt
  | _ => cases hk

private theorem slot_guarded_kind1 {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface pqAtomicSig T₁}
    (S : Setup) (f : SampFn I₁)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I₁.Tag), Expr pqAtomicOps Γ (I₁.dom g) →
      Comp pqAtomicOps I₁ Γ (I₁.cod g))
    (hQ : ∀ {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ u),
      (reSampC f (mapQueryComp fQ c)).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0))
    (A : AnsPred (reSampI I₁ f)) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (Q_cap : ℕ)
    (s : m5SlotShadowStHTy.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1)
    {a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12}
    (hzRo : armRo.queries (fun _ => 1) (fun _ => 0) = 0)
    (hzRt : armRoRoot.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin (reSampI I₁ f) A Q (fun _ => 1) Q_cap
      (wireEval (reSampC f (mapQueryComp fQ
        (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0))
          (dispatchAuthQ (I := I₁) (Γ := [m5SlotShadowStHTy, (authCodec S).Q])
            (out := .prod (authCodec S).R m5SlotShadowStHTy)
            (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12))))
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  dsimp only [mapQueryComp, reSampC, wireEval]; split_ifs
  · exact guardedQueriesWithin_of_queries_zero A Q Q_cap
      (Comp.ret (I := reSampI I₁ f) (Γ := [m5SlotShadowStHTy, (authCodec S).Q]) (.pair aNoneAtomicE .v0))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) rfl
  · exact dispatchAuthQ_guarded_kind1 S f fQ hQ A Q Q_cap s t hk hzRo hzRt

/-! ## §3. Exported `M5PrfStaticPack` Bundles for All 4 Arms -/

/-- Static obligations bundle for Audit-M5 Arm 5 (`ckSend`). -/
theorem m5CkSendStatic (S : Setup) :
    M5PrfStaticPack ckFlavor S (canonM5CkSendR S) (m5CkSendSplitNums S) where
  compReq_le b {_} hw := by
    dsimp only [ckFlavor, canonM5CkSendR, reSampR, canonAuthPrimR, clampIn1, prfCkSend1KeyKindProgH]
    exact ⟨phase_compReq_authPrim_le hw (pos64 hw) _
        (authPhaseB_clampPhase1 (ckSendH_init_pb S b)) (compNB_clampPhase1 (ckSendH_init_nb S b)) (by decide),
      phase_compReq_authPrim_le hw (pos64 hw) _ (ckSendH_handle_pb S b) (ckSendH_handle_nb S b) (by decide),
      phase_compReq_authPrim_le hw (pos64 hw) _ (ckSendH_finish_pb S b) (ckSendH_finish_nb S b) (by decide)⟩
  hp_fix_le b {_} hw := ck_hp_fix_le_of hw _ (ckSendH_inRange S b) (m5CkSendSplitOK S b).fix_le
  costAtS_on_le b w hw st t h0 :=
    ck_costAtS_on_le_of hw _ (ckSendH_handle_exact S _) st t ((prfCkSend1KeyKindProgH_splitCert S b).on_le st t h0)
  costAtS_off_le b w hw st t h1 := by
    dsimp only [ckFlavor, canonM5CkSendR, reSampR, canonAuthPrimR, clampIn1, prfCkSend1KeyKindProgH]
    let F := AuthKindFuels.ofBudget S b
    have hRe := costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw)
      (canonAuthPrimC tightWidths (ckSendKindHandleCH S F)) (.cons st (.cons ((authCodec S).qenc t) .nil))
    have hzRo : QueriesIn (fun _ => False) (shadowArmC (sh := shA) (ckSendArm_roQuery S F)) :=
      qin_shadowArmC ⟨qin_roM5ShadowArmC aiAuthPrim true F.K_cap _ _, trivial⟩
    have hzRt : QueriesIn (fun _ => False) (shadowArmC (sh := shA) (ckSendArm_roRootQuery S F)) :=
      qin_shadowArmC ⟨qin_roRootM5ShadowArmC aiAuthPrim true F.K_cap _ _, trivial⟩
    refine Nat.mul_le_mul_left 35 ((hRe.trans ?_).le.trans ((prfCkSend1KeyKindProgH_splitCert S b).off_le st t h1))
    exact dispatchAuthQ_costAtS_off_eq (S := S) (I := pqAuthPrimIface)
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      hzRo hzRt st t h1
  handle_kind1_guarded b w hw s t hk := by
    dsimp only [ckFlavor, canonM5CkSendR, reSampR, canonAuthPrimR, clampIn1, prfCkSend1KeyKindProgH]
    let F := AuthKindFuels.ofBudget S b
    have hzRo : (shadowArmC (sh := shA) (ckSendArm_roQuery S F)).queries (fun _ => 1) (fun _ => 0) = 0 := by
      rw [shadowArmC_queries_loc]; dsimp only [ckSendArm_roQuery, Comp.queries]
      rw [Nat.add_zero]; exact roM5ShadowArmC_queries_zero aiAuthPrim true (fun _ => 1) F.K_cap _ _
    have hzRt : (shadowArmC (sh := shA) (ckSendArm_roRootQuery S F)).queries (fun _ => 1) (fun _ => 0) = 0 := by
      rw [shadowArmC_queries_loc]; dsimp only [ckSendArm_roRootQuery, Comp.queries]
      rw [Nat.add_zero]; exact roRootM5ShadowArmC_queries_zero aiAuthPrim true (fun _ => 1) F.K_cap _ _
    exact dispatchAuthQ_guarded_kind1 S (pqBaseSampFn w (pos64 hw))
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun c => canonPrimReSamp_queries_unit w (pos64 hw) c) _ AuCkShortDom _ s t hk hzRo hzRt

/-- Static obligations bundle for Audit-M5 Arm 6 (`ckRecv`). -/
theorem m5CkRecvStatic (S : Setup) :
    M5PrfStaticPack ckFlavor S (canonM5CkRecvR S) (m5CkRecvSplitNums S) where
  compReq_le b {_} hw := by
    dsimp only [ckFlavor, canonM5CkRecvR, reSampR, canonAuthPrimR, clampIn1, prfCkRecv1KeyKindProgH]
    exact ⟨phase_compReq_authPrim_le hw (pos64 hw) _
        (authPhaseB_clampPhase1 (ckRecvH_init_pb S b)) (compNB_clampPhase1 (ckRecvH_init_nb S b)) (by decide),
      phase_compReq_authPrim_le hw (pos64 hw) _ (ckRecvH_handle_pb S b) (ckRecvH_handle_nb S b) (by decide),
      phase_compReq_authPrim_le hw (pos64 hw) _ (ckRecvH_finish_pb S b) (ckRecvH_finish_nb S b) (by decide)⟩
  hp_fix_le b {_} hw := ck_hp_fix_le_of hw _ (ckRecvH_inRange S b) (m5CkRecvSplitOK S b).fix_le
  costAtS_on_le b w hw st t h0 :=
    ck_costAtS_on_le_of hw _ (ckRecvH_handle_exact S _) st t ((prfCkRecv1KeyKindProgH_splitCert S b).on_le st t h0)
  costAtS_off_le b w hw st t h1 := by
    dsimp only [ckFlavor, canonM5CkRecvR, reSampR, canonAuthPrimR, clampIn1, prfCkRecv1KeyKindProgH]
    let F := AuthKindFuels.ofBudget S b
    exact slot_costAtS_off_le_of (pqBaseSampFn w hw)
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (slot_ro_noQuery aiAuthPrim F).1 (slot_ro_noQuery aiAuthPrim F).2 st t h1
      ((prfCkRecv1KeyKindProgH_splitCert S b).off_le st t h1)
  handle_kind1_guarded b w hw s t hk := by
    dsimp only [ckFlavor, canonM5CkRecvR, reSampR, canonAuthPrimR, clampIn1, prfCkRecv1KeyKindProgH]
    let F := AuthKindFuels.ofBudget S b
    exact slot_guarded_kind1 S (pqBaseSampFn w (pos64 hw))
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun c => canonPrimReSamp_queries_unit w (pos64 hw) c) _ AuCkShortDom _ s t hk
      (slot_ro_queries_zero aiAuthPrim F).1 (slot_ro_queries_zero aiAuthPrim F).2

/-- Static obligations bundle for Audit-M5 Arm 7 (`mkSend`). -/
theorem m5MkSendStatic (S : Setup) :
    M5PrfStaticPack mkFlavor S (canonM5MkSendR S) (m5MkSendSplitNums S) where
  compReq_le b {_} hw := by
    dsimp only [mkFlavor, canonM5MkSendR, reSampR, canonPrfMkR, prfMkSend1KeyKindProgH]
    exact ⟨phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkSendH_init_pb S b) (mkSendH_init_nb S b) (by decide),
      phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkSendH_handle_pb S b) (mkSendH_handle_nb S b) (by decide),
      phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkSendH_finish_pb S b) (mkSendH_finish_nb S b) (by decide)⟩
  hp_fix_le b {_} hw :=
    mk_hp_fix_le_of hw _ ⟨qin_exact_mk (by as_aux_lemma => kernel_rfl), trivial⟩
      ⟨trivial, qin_compRename (qin_exact_mk (by as_aux_lemma => kernel_rfl))⟩ (m5MkSendSplitOK S b).fix_le
  costAtS_on_le b w hw st t h0 :=
    mk_costAtS_on_le_of hw _ (mkSendH_handle_exact S _) st t ((prfMkSend1KeyKindProgH_splitCert S b).on_le st t h0)
  costAtS_off_le b w hw st t h1 := by
    dsimp only [mkFlavor, canonM5MkSendR, reSampR, canonPrfMkR, prfMkSend1KeyKindProgH]
    let F := AuthKindFuels.ofBudget S b
    have hRe := costAtS_reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw)
      (canonPrfMkC tightWidths (mkSendKindHandleCH S F)) (.cons st (.cons ((authCodec S).qenc t) .nil))
    have hzRo : QueriesIn (fun _ => False) (shadowArmC (sh := shA) (mkSendArm_roQuery S F)) :=
      qin_shadowArmC ⟨qin_roM5ShadowArmC aiPrfMk true F.K_cap _ _, trivial⟩
    have hzRt : QueriesIn (fun _ => False) (shadowArmC (sh := shA) (mkSendArm_roRootQuery S F)) :=
      qin_shadowArmC ⟨qin_roRootM5ShadowArmC aiPrfMk true F.K_cap _ _, trivial⟩
    refine Nat.mul_le_mul_left 35 ((hRe.trans ?_).le.trans ((prfMkSend1KeyKindProgH_splitCert S b).off_le st t h1))
    exact dispatchAuthQ_costAtS_off_eq (S := S) (I := pqPrfMkIface)
      (fun g e => canonPrfMkQuery tightWidths g e) hzRo hzRt st t h1
  handle_kind1_guarded b w hw s t hk := by
    dsimp only [mkFlavor, canonM5MkSendR, reSampR, canonPrfMkR, prfMkSend1KeyKindProgH]
    let F := AuthKindFuels.ofBudget S b
    have hzRo : (shadowArmC (sh := shA) (mkSendArm_roQuery S F)).queries (fun _ => 1) (fun _ => 0) = 0 := by
      rw [shadowArmC_queries_loc]; dsimp only [mkSendArm_roQuery, Comp.queries]
      rw [Nat.add_zero]; exact roM5ShadowArmC_queries_zero aiPrfMk true (fun _ => 1) F.K_cap _ _
    have hzRt : (shadowArmC (sh := shA) (mkSendArm_roRootQuery S F)).queries (fun _ => 1) (fun _ => 0) = 0 := by
      rw [shadowArmC_queries_loc]; dsimp only [mkSendArm_roRootQuery, Comp.queries]
      rw [Nat.add_zero]; exact roRootM5ShadowArmC_queries_zero aiPrfMk true (fun _ => 1) F.K_cap _ _
    exact dispatchAuthQ_guarded_kind1 S (pqBaseSampFn w (pos64 hw))
      (fun g e => canonPrfMkQuery tightWidths g e)
      (fun c => canonMkReSamp_queries_unit w (pos64 hw) c) _ AuMkShortDom _ s t hk hzRo hzRt

/-- Static obligations bundle for Audit-M5 Arm 8 (`mkRecv`). -/
theorem m5MkRecvStatic (S : Setup) :
    M5PrfStaticPack mkFlavor S (canonM5MkRecvR S) (m5MkRecvSplitNums S) where
  compReq_le b {_} hw := by
    dsimp only [mkFlavor, canonM5MkRecvR, reSampR, canonPrfMkR, prfMkRecv1KeyKindProgH]
    exact ⟨phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkRecvH_init_pb S b) (mkRecvH_init_nb S b) (by decide),
      phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkRecvH_handle_pb S b) (mkRecvH_handle_nb S b) (by decide),
      phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkRecvH_finish_pb S b) (mkRecvH_finish_nb S b) (by decide)⟩
  hp_fix_le b {_} hw :=
    mk_hp_fix_le_of hw _ ⟨qin_exact_mk (by as_aux_lemma => kernel_rfl), trivial⟩
      ⟨trivial, qin_compRename trivial⟩ (m5MkRecvSplitOK S b).fix_le
  costAtS_on_le b w hw st t h0 :=
    mk_costAtS_on_le_of hw _ (mkRecvH_handle_exact S _) st t ((prfMkRecv1KeyKindProgH_splitCert S b).on_le st t h0)
  costAtS_off_le b w hw st t h1 := by
    dsimp only [mkFlavor, canonM5MkRecvR, reSampR, canonPrfMkR, prfMkRecv1KeyKindProgH]
    let F := AuthKindFuels.ofBudget S b
    exact slot_costAtS_off_le_of (pqBaseSampFn w hw) (fun g e => canonPrfMkQuery tightWidths g e)
      (slot_ro_noQuery aiPrfMk F).1 (slot_ro_noQuery aiPrfMk F).2 st t h1
      ((prfMkRecv1KeyKindProgH_splitCert S b).off_le st t h1)
  handle_kind1_guarded b w hw s t hk := by
    dsimp only [mkFlavor, canonM5MkRecvR, reSampR, canonPrfMkR, prfMkRecv1KeyKindProgH]
    let F := AuthKindFuels.ofBudget S b
    exact slot_guarded_kind1 S (pqBaseSampFn w (pos64 hw)) (fun g e => canonPrfMkQuery tightWidths g e)
      (fun c => canonMkReSamp_queries_unit w (pos64 hw) c) _ AuMkShortDom _ s t hk
      (slot_ro_queries_zero aiPrfMk F).1 (slot_ro_queries_zero aiPrfMk F).2

/-! ## §4. `wireRedR_queryCaps` for `mkSend` & `mkRecv` (`![S.N_recv_tot + 1, primQueryBudget S b]`) -/

section MkQueryCaps

private def wtMkPrf : pqPrfMkIface.Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

private def legacyMkWt : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

private noncomputable def mkP0 (f : SampFn pqPrfMkIface) :
    (unifSpec + wireSpec (reSampI pqPrfMkIface f)).Domain → Bool :=
  wirePred ((pqPrfMkWireSecW tightWidths).reSamp f) (mkChalPreds 0)

private theorem mkP0_inl (f : SampFn pqPrfMkIface) (u0 : ℕ) : ¬(mkP0 f (.inl u0) = true) := by
  simp [mkP0, wirePred]

private theorem mkP0_wt (f : SampFn pqPrfMkIface) (g : (reSampI pqPrfMkIface f).Tag)
    (x : ((reSampI pqPrfMkIface f).dom g).denote) (h : mkP0 f (.inr ⟨g, x⟩) = true) :
    1 ≤ wtMkPrf g := by
  rcases g with _ | _
  · simp [mkP0, wirePred, WireIso.WireSec.reSamp, pqPrfMkWireSecW, mkChalPreds] at h
  · exact le_rfl

private theorem ql_to_qb {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {n : ℕ}
    (h : QueriesLeave P Post oa n) : IsQueryBoundP oa (fun q => P q = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact isQueryBoundP_pure _ _ n
  | query_bind q k ih =>
      simp only [QueriesLeave, OracleComp.construct_query_bind] at h
      rw [OracleComp.isQueryBoundP_query_bind_iff]
      by_cases hP : P q = true
      · simp only [hP, not_true_eq_false, false_or, ↓reduceIte] at h ⊢
        exact ⟨h.1, fun u => ih u (h.2 u)⟩
      · have hPf := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h ⊢
        exact fun u => ih u (h u)

private theorem ql_mono {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {Post₁ Post₂ : α → ℕ → Prop}
    (hImp : ∀ a r, Post₁ a r → Post₂ a r) {oa : OracleComp spec α} {n : ℕ}
    (h : QueriesLeave P Post₁ oa n) : QueriesLeave P Post₂ oa n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact hImp a n h
  | query_bind q k ih =>
      simp only [QueriesLeave, OracleComp.construct_query_bind] at h ⊢
      by_cases hP : P q = true
      · simp only [hP, ↓reduceIte] at h ⊢; exact ⟨h.1, fun u => ih u (h.2 u)⟩
      · have hPf := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact fun u => ih u (h u)

private theorem ql_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : spec.Domain → Bool} {Mid : α → ℕ → Prop} {Post : β → ℕ → Prop}
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n : ℕ}
    (h1 : QueriesLeave P Mid oa n)
    (h2 : ∀ a r, Mid a r → QueriesLeave P Post (ob a) r) :
    QueriesLeave P Post (oa >>= ob) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simpa only [pure_bind] using h2 a n h1
  | query_bind q k ih =>
      simp only [QueriesLeave, OracleComp.construct_query_bind] at h1
      rw [bind_assoc]; simp only [QueriesLeave, OracleComp.construct_query_bind]
      by_cases hP : P q = true
      · simp only [hP, ↓reduceIte] at h1 ⊢; exact ⟨h1.1, fun u => ih u (h1.2 u)⟩
      · have hPf := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact fun u => ih u (h1 u)

private theorem ql_map {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : spec.Domain → Bool} {Post : β → ℕ → Prop} (f : α → β)
    {oa : OracleComp spec α} {n : ℕ}
    (h : QueriesLeave P (fun a r => Post (f a) r) oa n) : QueriesLeave P Post (f <$> oa) n := by
  rw [map_eq_bind_pure_comp]; exact ql_bind h (fun _ _ hr => hr)

private theorem ql_of_bound {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {oa : OracleComp spec α} {k n : ℕ}
    (hB : IsQueryBoundP oa (fun q => P q = true) k) (hkn : k ≤ n) :
    QueriesLeave P (fun a r => a ∈ support oa ∧ n - k ≤ r) oa n := by
  induction oa using OracleComp.inductionOn generalizing k n with
  | pure a => exact ⟨by simp, Nat.sub_le n k⟩
  | query_bind q f ih =>
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hB
      simp only [QueriesLeave, OracleComp.construct_query_bind]
      by_cases hP : P q = true
      · simp only [hP, not_true_eq_false, false_or, ↓reduceIte] at hB ⊢
        refine ⟨by omega, fun u => ql_mono (fun a r ⟨ha, hr⟩ => ⟨?_, by omega⟩) (ih u (hB.2 u) (by omega))⟩
        rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩
      · have hPf := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hB ⊢
        intro u
        refine ql_mono (fun a r ⟨ha, hr⟩ => ⟨?_, hr⟩) (ih u (hB u) hkn)
        rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩

private theorem ql_of_zero {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {oa : OracleComp spec α} {n : ℕ}
    (hB : IsQueryBoundP oa (fun q => P q = true) 0) :
    QueriesLeave P (fun a r => a ∈ support oa ∧ n ≤ r) oa n := by
  simpa only [Nat.sub_zero] using ql_of_bound hB (Nat.zero_le n)

private theorem wireEval_mk_qb (f : SampFn pqPrfMkIface) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t) (ρ : Env Γ) :
    IsQueryBoundP (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ)
      (fun q => mkP0 f q = true) (c.queries wtMkPrf (fun _ => 0)) := by
  have h1 := wireEval_weighted_queryBound (J := reSampI pqPrfMkIface f)
    (P := fun q => mkP0 f q = true) wtMkPrf (mkP0_inl f) (mkP0_wt f)
    (reSampC f (canonPrfMkC tightWidths c)) ρ
  have hq : (reSampC f (canonPrfMkC tightWidths c)).queries (I := reSampI pqPrfMkIface f)
      wtMkPrf (fun _ => 0) = c.queries wtMkPrf (fun _ => 0) :=
    (queries_reSampC (I := pqPrfMkIface) (f := f) wtMkPrf (fun _ => 0) _).trans
      (canonPrfMkC_queries tightWidths (fun _ => rfl) (fun _ => rfl) c)
  rwa [hq] at h1

private theorem ql_wireEval_mk (f : SampFn pqPrfMkIface) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t) (ρ : Env Γ) {k n : ℕ}
    (hk : c.queries wtMkPrf (fun _ => 0) ≤ k) (hkn : k ≤ n) :
    QueriesLeave (mkP0 f)
      (fun a r => a ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ) ∧ n - k ≤ r)
      (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ) n :=
  ql_of_bound ((wireEval_mk_qb f c ρ).mono hk) hkn

private theorem canonPrfMkQ_compRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (g : pqPrfMkIface.Tag)
    (e : Expr pqAtomicOps Δ₁ (pqPrfMkIface.dom g)) :
    canonPrfMkQuery tightWidths g (exprRename ξ e) =
      compRename ξ (canonPrfMkQuery tightWidths g e) := by
  rcases g with t0 | s0
  · rcases t0 with t1 | t1
    · cases t1 with
      | sigSign _ | sigVerify _ => simp only [canonPrfMkQuery, canonAuthPTagQuery, compRename, widenSigDom_exprRename]
      | hkdfDerive96 _ => simp only [canonPrfMkQuery, canonAuthPTagQuery, compRename, widenPBE_exprRename]
      | _ => rfl
    · cases t1 with
      | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
      | deriveMsgKeys _ => simp only [canonPrfMkQuery, canonAuthPTagQuery, compRename, widenDmkDom_exprRename]
      | spqrInitSend _ _ =>
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h; rfl
          · simp only [compRename, exprRename, liftRen, widenPBE_exprRename]
      | spqrInitRecv _ _ =>
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with hp
          · subst hp; simp only [compRename, widenSpqrRecvDom_exprRename]
          · simp only [compRename, exprRename, liftRen, widenSpqrRecvDom_exprRename, widenPBE_exprRename]
      | aeadEnc _ _ _ =>
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with hc
          · subst hc; simp only [compRename, widenAeadDom_exprRename]
          · simp only [compRename, exprRename, liftRen, widenAeadDom_exprRename, widenPBE_exprRename]
      | aeadDec _ _ _ =>
          dsimp only [canonPrfMkQuery, canonAuthPTagQuery]; split_ifs with hm
          · subst hm; simp only [compRename, widenAeadDom_exprRename]
          · simp only [compRename, exprRename, liftRen, widenAeadDom_exprRename, widenPBE_exprRename]
  · dsimp only [canonPrfMkQuery, canonSaltE, compRename, exprRename]
    rw [widenPBE_exprRename, widenPBE_exprRename]; rfl

private theorem reSamp_canonPrfMk_compRename (f : SampFn pqPrfMkIface)
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfMkIface Δ₁ τ) :
    reSampC f (canonPrfMkC tightWidths (compRename ξ c0)) =
      compRename ξ (reSampC f (canonPrfMkC tightWidths c0)) := by
  have hM : ∀ {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfMkIface Δ₁ τ),
      canonPrfMkC tightWidths (compRename ξ c0) = compRename ξ (canonPrfMkC tightWidths c0) := by
    intro Δ₁ Δ₂ τ ξ c0
    induction c0 generalizing Δ₂ with
    | ret _ | sample _ _ => rfl
    | query g e => exact canonPrfMkQ_compRename ξ g e
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        simp only [canonPrfMkC, mapQueryComp, compRename] at ih1 ih2 ⊢; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
        simp only [canonPrfMkC, mapQueryComp, compRename] at ih ⊢; rw [ih]
  exact (congrArg (reSampC f) (hM ξ c0)).trans (reSampC_compRename_gen f ξ _)

private theorem wireEval_reSamp_canonPrfMk_rename (f : SampFn pqPrfMkIface)
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfMkIface Δ₁ τ)
    (ρ : Env Δ₁) (ρ' : Env Δ₂) (hρ : ∀ {a} (v : Var Δ₁ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (reSampC f (canonPrfMkC tightWidths (compRename ξ c0))) ρ' =
      wireEval (reSampC f (canonPrfMkC tightWidths c0)) ρ :=
  (congrArg (fun k => wireEval k ρ') (reSamp_canonPrfMk_compRename f ξ c0)).trans
    (Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename _ ξ ρ ρ' hρ)

private theorem wireEval_reSamp_canonPrfMk_shadowArmC (f : SampFn pqPrfMkIface)
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqPrfMkIface (a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (shadowArmC arm))) (.cons xv (.cons st ρ)) =
      (wireEval (reSampC f (canonPrfMkC tightWidths arm)) (.cons xv (.cons st.1 ρ)) >>=
        fun (r0 : r.denote × σR.denote) => pure (r0.1, (r0.2, st.2))) := by
  dsimp only [shadowArmC, canonPrfMkC, mapQueryComp, reSampC, wireEval, Expr.eval, Env.get]
  simp only [pure_bind]
  exact congrArg (fun m => m >>= fun (r0 : r.denote × σR.denote) => pure (r0.1, (r0.2, st.2)))
    (wireEval_reSamp_canonPrfMk_rename f _ arm _ _ fun {_} v => by cases v with | zero => rfl | succ v => cases v <;> rfl)

private theorem wireEval_reSamp_canonPrfMk_shadowBindC (f : SampFn pqPrfMkIface)
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfMkIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfMkIface (t :: a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (shadowBindC pre post))) (.cons xv (.cons st ρ)) =
      (wireEval (reSampC f (canonPrfMkC tightWidths pre)) (.cons xv (.cons st.1 (.cons st.2 ρ))) >>=
        fun (p : t.denote × sh.denote) =>
          wireEval (reSampC f (canonPrfMkC tightWidths post)) (.cons p.1 (.cons xv (.cons st.1 ρ))) >>=
            fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, p.2))) := by
  dsimp only [shadowBindC, canonPrfMkC, mapQueryComp, reSampC, wireEval, Expr.eval, Env.get]
  simp only [pure_bind]
  refine (congrArg (fun m => m >>= _) (wireEval_reSamp_canonPrfMk_rename f (shPreRen (σH := .prod σR sh))
    pre (.cons xv (.cons st.1 (.cons st.2 ρ))) (.cons st.2 (.cons st.1 (.cons xv (.cons st ρ))))
    fun {_} v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl)).trans ?_
  congr 1; ext p
  exact congrArg (fun m => m >>= fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, p.2)))
    (wireEval_reSamp_canonPrfMk_rename f (shPostRen (p := .prod t sh) (sh := sh) (σH := .prod σR sh))
      post (.cons p.1 (.cons xv (.cons st.1 ρ)))
      (.cons p.1 (.cons p (.cons st.2 (.cons st.1 (.cons xv (.cons st ρ))))))
      fun {_} v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl)

private theorem wireEval_reSamp_canonPrfMk_liftM5Comp1 (f : SampFn pqPrfMkIface)
    {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (liftM5Comp1 tlPrfMk c e))) ρ =
      wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk c))) (.cons (e.eval ρ) .nil) := by
  dsimp only [liftM5Comp1, canonPrfMkC, mapQueryComp, reSampC, wireEval]; simp only [pure_bind]
  exact wireEval_reSamp_canonPrfMk_rename f _ (mapComp tlPrfMk c) (.cons (e.eval ρ) .nil)
    (.cons (e.eval ρ) ρ) fun {_} v => by cases v with | zero => rfl | succ v => nomatch v

private noncomputable def dispMkEval (S : Setup) {σ out : Ty pqAtomicSig}
    (f : SampFn pqPrfMkIface) (ρ : Env [σ, (authCodec S).Q])
    (a0 a1 : Comp pqAtomicOps pqPrfMkIface [.nat, σ, (authCodec S).Q] out)
    (a2 : Comp pqAtomicOps pqPrfMkIface [.prod .nat .nat, σ, (authCodec S).Q] out)
    (a3 : Comp pqAtomicOps pqPrfMkIface [.prod .nat (.prod .nat .nat), σ, (authCodec S).Q] out)
    (a4 a5 : Comp pqAtomicOps pqPrfMkIface [authSendQAtomicTy, σ, (authCodec S).Q] out)
    (a6 a7 : Comp pqAtomicOps pqPrfMkIface [authRecvQAtomicTy, σ, (authCodec S).Q] out)
    (a8 : Comp pqAtomicOps pqPrfMkIface [ReductionDsl.PB 192, σ, (authCodec S).Q] out)
    (a9 : Comp pqAtomicOps pqPrfMkIface [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32), σ, (authCodec S).Q] out)
    (a10 : Comp pqAtomicOps pqPrfMkIface [.unit, σ, (authCodec S).Q] out)
    (a11 : Comp pqAtomicOps pqPrfMkIface [ReductionDsl.PB 32, σ, (authCodec S).Q] out)
    (qv : (authCodec S).Q.denote) :
    OracleComp (unifSpec + wireSpec (reSampI pqPrfMkIface f)) out.denote :=
  match qv with
  | .inl x => wireEval (reSampC f (canonPrfMkC tightWidths a0)) (.cons x ρ)
  | .inr (.inl x) => wireEval (reSampC f (canonPrfMkC tightWidths a1)) (.cons x ρ)
  | .inr (.inr (.inl x)) => wireEval (reSampC f (canonPrfMkC tightWidths a2)) (.cons x ρ)
  | .inr (.inr (.inr (.inl x))) => wireEval (reSampC f (canonPrfMkC tightWidths a3)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inl x)))) => wireEval (reSampC f (canonPrfMkC tightWidths a4)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => wireEval (reSampC f (canonPrfMkC tightWidths a5)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => wireEval (reSampC f (canonPrfMkC tightWidths a6)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a7)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a8)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a9)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a10)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a11)) (.cons x ρ)

private theorem dispMk_elim (S : Setup) {σ out : Ty pqAtomicSig}
    (f : SampFn pqPrfMkIface) (st : σ.denote) (q : (authCodec S).Q.denote)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
    {P : OracleComp (unifSpec + wireSpec (reSampI pqPrfMkIface f)) out.denote → Prop}
    (h : P (dispMkEval S f (.cons st (.cons q .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 q)) :
    P (wireEval (reSampC f (canonPrfMkC tightWidths
        (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) (.cons st (.cons q .nil))) := by
  have hEq : wireEval (reSampC f (canonPrfMkC tightWidths
        (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) (.cons st (.cons q .nil)) =
      dispMkEval S f (.cons st (.cons q .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 q := by
    dsimp only [dispatchAuthQ, dispMkEval, canonPrfMkC, mapQueryComp, reSampC, wireEval, Expr.eval, Env.get]
    rcases q with x | x | x | x | x | x | x | x | x | x | x | x
    · rfl
    all_goals
      dsimp only [wireEval, Expr.eval, Env.get, ReductionDsl.Expr.v0]
      exact wireEval_reSamp_canonPrfMk_rename f _ _ (.cons x (.cons st (.cons _ .nil))) _
        fun {_} v => by cases v <;> rfl
  exact hEq.symm ▸ h

private theorem liftPrimComp_queries_zero_loc {Γ t}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c).queries legacyMkWt (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp only [liftPrimComp, Comp.queries, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [liftPrimComp, Comp.queries, ih1, ih2, max_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [liftPrimComp, Comp.queries, ih, Nat.mul_zero]

private theorem compQueries_wtMkPrf_zero_of_B {Γ t} (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (hB : compQueriesB (fun g => decide (wtMkPrf g = 0)) c = true) :
    c.queries wtMkPrf (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => exact of_decide_eq_true hB
  | bind _ _ ihc ihk => simp only [compQueriesB, Bool.and_eq_true] at hB; simp only [Comp.queries, ihc hB.1, ihk hB.2]
  | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
      simp only [compQueriesB, Bool.and_eq_true] at hB; simp only [Comp.queries, ihc hB.1, ihk hB.2, max_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp only [Comp.queries, ih hB, Nat.mul_zero]

private theorem liftM5PrimChal1_queries_zero {a r : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5PrimChal1 tlPrfMk c e).queries wtMkPrf (fun _ => 0) = 0 := by
  dsimp only [liftM5PrimChal1, liftM5Comp1, Comp.queries]
  exact (Nat.zero_add _).trans ((compRename_queries _ _ _ _).trans
    (Nat.eq_zero_of_le_zero ((mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
      (fun g _ => by rcases g with t | _ <;> (try cases t) <;> rfl) _).trans
      (liftPrimComp_queries_zero_loc c).le)))

/-- Unified potential-based `QueriesLeave` loop invariant for both `mkRecv` (`pot = 0`) and `mkSend`. -/
private theorem mk_loop_ql {S : Setup} {σ : Ty pqAtomicSig} (f : SampFn pqPrfMkIface)
    (pot : σ.denote → ℕ)
    (cHdl : Comp pqAtomicOps (reSampI pqPrfMkIface f) [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (hStep : ∀ st t recvRem r, pot st + recvRem ≤ r → (isAuthRecvQuery (.inr t) → 1 ≤ recvRem) →
      QueriesLeave (mkP0 f)
        (fun (p : ((authCodec S).R.prod σ).denote) r' =>
          pot p.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
        (wireEval cHdl (.cons st (.cons ((authCodec S).qenc t) .nil))) r)
    (m : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (recvRem r : ℕ) (st : σ.denote),
      IsQueryBoundP m isAuthRecvQuery recvRem → pot st + recvRem ≤ r →
      QueriesLeave (mkP0 f) (fun _ _ => True)
        ((simulateQ (wireHandlerImpl (C := authCodec S) cHdl) m).run st) r := by
  induction m using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; trivial
  | query_bind q k ih =>
      intro recvRem r st hRecv hle
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hRecv
      rcases q with u | t
      · have hrun : (simulateQ (wireHandlerImpl (C := authCodec S) cHdl)
            (liftM ((unifSpec + authSpec S).query (.inl u)) >>= k)).run st =
            ((liftM ((unifSpec + wireSpec (reSampI pqPrfMkIface f)).query (.inl u)) : OracleComp _ _) >>=
              fun a => (simulateQ (wireHandlerImpl (C := authCodec S) cHdl) (k a)).run st) := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
        rw [hrun]
        have hnot : ¬isAuthRecvQuery (S := S) (.inl u) := fun h => by simp [isAuthRecvQuery] at h
        simp only [hnot, not_false_eq_true, true_or, true_and] at hRecv
        refine ql_bind (ql_of_zero ?_) (fun a r' ⟨_, hr'⟩ => ih a recvRem r' st (hRecv a) (le_trans hle hr'))
        rw [OracleComp.isQueryBoundP_query_iff]; intro hP; exact absurd hP (mkP0_inl f u)
      · have hrun : (simulateQ (wireHandlerImpl (C := authCodec S) cHdl)
            (liftM ((unifSpec + authSpec S).query (.inr t)) >>= k)).run st =
            (((fun p => ((authCodec S).rdec t p.1, p.2)) <$>
              wireEval cHdl (.cons st (.cons ((authCodec S).qenc t) .nil))) >>=
              fun v => (simulateQ (wireHandlerImpl (C := authCodec S) cHdl) (k v.1)).run v.2) := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk]
        rw [hrun]
        by_cases hr : isAuthRecvQuery (.inr t)
        · simp only [hr, not_true_eq_false, false_or] at hRecv
          refine ql_bind (ql_map
            (Post := fun v r' => pot v.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
            (fun p : ((authCodec S).R.prod σ).denote => ((authCodec S).rdec t p.1, p.2))
            (hStep st t recvRem r hle (fun _ => hRecv.1))) fun v r' hr' => ?_
          simp only [hr, ↓reduceIte] at hr'; exact ih v.1 (recvRem - 1) r' v.2 (hRecv.2 v.1) hr'
        · simp only [hr, not_false_eq_true, true_or, true_and] at hRecv
          refine ql_bind (ql_map
            (Post := fun v r' => pot v.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
            (fun p : ((authCodec S).R.prod σ).denote => ((authCodec S).rdec t p.1, p.2))
            (hStep st t recvRem r hle (fun h => absurd h hr))) fun v r' hr' => ?_
          simp only [hr, ↓reduceIte] at hr'; exact ih v.1 recvRem r' v.2 (hRecv v.1) hr'

private theorem mk_wireRedR_queryCaps_of {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (R : CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S) .unit .unit .bool .bool)
    (pot : R.σ.denote → ℕ) (hPot : ∀ s, pot s ≤ 1)
    (hInit0 : R.init.queries wtMkPrf (fun _ => 0) = 0)
    (hFin0 : R.finish.queries wtMkPrf (fun _ => 0) = 0)
    (hStep : ∀ (f : SampFn pqPrfMkIface) st t recvRem r,
      pot st + recvRem ≤ r → (isAuthRecvQuery (.inr t) → 1 ≤ recvRem) →
      QueriesLeave (mkP0 f)
        (fun (p : ((authCodec S).R.prod R.σ).denote) r' =>
          pot p.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
        (wireEval (reSampC f (canonPrfMkC tightWidths R.handle))
          (.cons st (.cons ((authCodec S).qenc t) .nil))) r)
    (hPrim : R.totalQueries _root_.SignalPqxdh.Security.authChalIfacePrimQueryWeight
      _root_.SignalPqxdh.Security.samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hOK : AuthAdvOK S b oa) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w (pos64 hs.1.1)) (canonPrfMkR tightWidths R)) (fun _ => oa) ())
        (fun q => wirePred ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (pos64 hs.1.1)))
          (mkChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) := by
  intro j; fin_cases j
  · set f := pqBaseSampFn w (pos64 hs.1.1)
    dsimp only [Matrix.cons_val_zero]
    refine ql_to_qb (P := mkP0 f) (Post := fun _ _ => True) ?_
    have hWR : wireRedR (reSampR f (canonPrfMkR tightWidths R)) (fun _ => oa) () =
        wireRed (aOut := Bool) (wireEval (reSampC f (canonPrfMkC tightWidths R.init)) (.cons () .nil))
          (wireHandlerImpl (C := authCodec S) (reSampC f (canonPrfMkC tightWidths R.handle)))
          (fun s bv => wireEval (reSampC f (canonPrfMkC tightWidths R.finish)) (.cons s (.cons bv .nil)))
          (fun _ => oa) := rfl
    rw [hWR]
    unfold wireRed
    have hI := wireEval_mk_qb f R.init (.cons () .nil); rw [hInit0] at hI
    refine ql_bind (ql_of_zero hI) fun initRes r1 ⟨_, hr1⟩ => ?_
    have hP0 := hPot initRes.2
    change S.N_recv_tot + 1 ≤ r1 at hr1
    refine ql_bind (mk_loop_ql f pot _ (hStep f) oa S.N_recv_tot r1 initRes.2 hOK.2.2.1 (by omega))
      fun res r2 _ => ?_
    have hF := wireEval_mk_qb f R.finish (.cons res.2 (.cons res.1 .nil)); rw [hFin0] at hF
    exact ql_mono (fun _ _ _ => trivial) (ql_of_zero hF)
  · exact (mk_prim_queryBound_of_prog (pqBaseSampFn w (pos64 hs.1.1)) R hPrim oa hAdv.1 ()).mono le_rfl

/-! ### Part A: `m5MkRecv_wireRedR_queryCaps` -/

private noncomputable def legCompQueriesRec {ι : Type} {T : OracleSpec ι}
    (I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T) (w : I.Tag → ℕ)
    {Γ : List PT} {t : PT} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I Γ t) : ℕ :=
  @Comp.rec _root_.SignalPqxdh.LegacyCosted.pqSig ι T _root_.SignalPqxdh.LegacyCosted.pqxdhOps I
    (fun _ _ _ => ℕ)
    (fun _ => 0)
    (fun _ _ rc rk => rc + rk) (fun _ _ _ rc rd => max rc rd)
    (fun _ _ _ rn rs => max rn rs) (fun _ _ _ rl rr => max rl rr)
    (fun _ _ => 0) (fun g _ => w g)
    (fun K _ _ rb => K * rb) (fun K _ _ rp => K * rp) (fun K _ _ rp => K * rp)
    (fun K _ _ rf => K * rf) (fun K _ _ _ rp => K * rp) (fun K _ _ _ rf => K * rf)
    Γ t c

private theorem compQueries_eq_legRec {ι : Type} {T : OracleSpec ι}
    (I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T) (w : I.Tag → ℕ)
    {Γ : List PT} {t : PT} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps I Γ t) :
    c.queries w (fun _ => 0) = legCompQueriesRec I w c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ihc ihk => exact congrArg₂ (· + ·) ihc ihk
  | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk => exact congrArg₂ max ihc ihk
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact congrArg (_ * ·) ih

private theorem legCompQueriesRec_liftPrimComp_zero {Γ : List PT} {t : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps primI0 Γ t) :
    legCompQueriesRec mkI0 legacyMkWt
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) = 0 := by
  rw [← compQueries_eq_legRec]
  exact liftPrimComp_queries_zero_loc c

private theorem legCompQueriesRec_bind {Γ : List PT} {a b : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 (a :: Γ) b) :
    legCompQueriesRec mkI0 legacyMkWt (.bind c k) =
      legCompQueriesRec mkI0 legacyMkWt c + legCompQueriesRec mkI0 legacyMkWt k := rfl

private theorem legCompQueriesRec_ite {Γ : List PT} {t : PT}
    (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (c d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 Γ t) :
    legCompQueriesRec mkI0 legacyMkWt (.ite b c d) =
      max (legCompQueriesRec mkI0 legacyMkWt c) (legCompQueriesRec mkI0 legacyMkWt d) := rfl

private theorem legCompQueriesRec_caseOpt {Γ : List PT} {a t : PT}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt a))
    (n : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 Γ t)
    (s : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 (a :: Γ) t) :
    legCompQueriesRec mkI0 legacyMkWt (.caseOpt e n s) =
      max (legCompQueriesRec mkI0 legacyMkWt n) (legCompQueriesRec mkI0 legacyMkWt s) := rfl

private theorem legCompQueriesRec_caseSum {Γ : List PT} {a b t : PT}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.sum a b))
    (l : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 (a :: Γ) t)
    (r : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps mkI0 (b :: Γ) t) :
    legCompQueriesRec mkI0 legacyMkWt (.caseSum e l r) =
      max (legCompQueriesRec mkI0 legacyMkWt l) (legCompQueriesRec mkI0 legacyMkWt r) := rfl

private theorem compQueries_wtMkPrf_zero_of_rec {Γ t} (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (h : compQPredRec pqPrfMkIface (fun g => decide (wtMkPrf g = 0)) c = true) :
    c.queries wtMkPrf (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => exact of_decide_eq_true h
  | bind _ _ ihc ihk =>
      change (_ && _) = true at h; rw [Bool.and_eq_true] at h
      simp only [Comp.queries, ihc h.1, ihk h.2]
  | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
      change (_ && _) = true at h; rw [Bool.and_eq_true] at h
      simp only [Comp.queries, ihc h.1, ihk h.2, max_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [Comp.queries, ih h, Nat.mul_zero]

private theorem m5SlotRecvChalClosedHC_queries_le (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ _) :
    (liftM5Comp1 tlPrfMk (m5SlotRecvChalClosedHC S F.K_on F.K_ro opk) e).queries
      wtMkPrf (fun _ => 0) ≤ 1 := by
  dsimp only [liftM5Comp1, Comp.queries]
  refine (Nat.zero_add _).trans_le ((compRename_queries _ _ _ _).trans_le
    ((mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
      (fun g _ => by rcases g with t | _ <;> (try cases t) <;> rfl) _).trans ?_))
  rw [compQueries_eq_legRec]
  unfold m5SlotRecvChalClosedHC m5SlotRecvChalHC evalSlotTargetForgedChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    legCompQueriesRec_bind, legCompQueriesRec_caseOpt, legCompQueriesRec_liftPrimComp_zero,
    queryDeriveMk, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim, liftPrimComp]
  simp only [legCompQueriesRec, legacyMkWt]
  omega

private theorem wireEval_reSamp_canonPrfMk_ite (f : SampFn pqPrfMkIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (b : Expr pqAtomicOps Γ .bool) (c d : Comp pqAtomicOps pqPrfMkIface Γ t) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (.ite b c d))) ρ =
      if b.eval ρ = true then wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ
      else wireEval (reSampC f (canonPrfMkC tightWidths d)) ρ := rfl

private theorem mkRecv_handle_chal_le (S : Setup) (F : AuthKindFuels) (f : SampFn pqPrfMkIface)
    (st : m5SlotShadowStHTy.denote) (t : AuthQuery S) :
    IsQueryBoundP
      (wireEval (reSampC f (canonPrfMkC tightWidths (prfMkRecvKindHandleCH S F)))
        (.cons st (.cons ((authCodec S).qenc t) .nil)))
      (fun q => mkP0 f q = true) (if isAuthRecvQuery (.inr t) then 1 else 0) := by
  unfold prfMkRecvKindHandleCH
  rw [wireEval_reSamp_canonPrfMk_ite]
  by_cases hHalt : (slotHaltedAtomE (.fst .v0)).eval (.cons st (.cons ((authCodec S).qenc t) .nil)) = true
  · simp only [hHalt, ↓reduceIte]; exact isQueryBoundP_pure _ _ _
  · simp only [hHalt]
    refine dispMk_elim S f st ((authCodec S).qenc t) _ _ _ _ _ _ _ _ _ _ _ _
      (P := fun oa => IsQueryBoundP oa (fun q => mkP0 f q = true) (if isAuthRecvQuery (.inr t) then 1 else 0)) ?_
    have hqLe : ∀ {A : Ty pqAtomicSig} (arm : Comp pqAtomicOps pqPrfMkIface [A, m5SlotShadowStHTy, (authCodec S).Q]
          (.prod (authCodec S).R m5SlotShadowStHTy)) (a : A.denote) (k : ℕ),
        arm.queries wtMkPrf (fun _ => 0) ≤ k →
        IsQueryBoundP (wireEval (reSampC f (canonPrfMkC tightWidths arm))
          (.cons a (.cons st (.cons ((authCodec S).qenc t) .nil)))) (fun q => mkP0 f q = true) k :=
      fun arm a _ hle => (wireEval_mk_qb f arm _).mono hle
    cases t with
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _
    | revealDhSecrets | registerKey _ =>
        dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
        simp only [↓reduceIte]
        refine hqLe _ _ 0 ?_
        exact ((shadowArmC_queries_loc wtMkPrf (fun _ => 0) _).trans
          (compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl))).le
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
        simp only [↓reduceIte]
        refine hqLe _ _ 0 ?_
        exact ((shadowBindC_queries_loc wtMkPrf (fun _ => 0) _ _).trans
          (congrArg₂ (· + ·) (liftM5PrimChal1_queries_zero (m5SlotSendClosedHC S F.K_on F.K_ro _) _)
            (compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl)))).le
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
        dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
        simp only [↓reduceIte]
        refine hqLe _ _ 1 ?_
        exact (shadowBindC_queries_loc wtMkPrf (fun _ => 0) _ _).trans_le
          (Nat.add_le_add (m5SlotRecvChalClosedHC_queries_le S F _ _)
            (compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl)).le)

theorem m5MkRecv_wireRedR_queryCaps {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hOK : AuthAdvOK S b oa) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w (pos64 hs.1.1))
          (canonPrfMkR tightWidths (prfMkRecv1KeyKindProgH S b))) (fun _ => oa) ())
        (fun q => wirePred ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (pos64 hs.1.1)))
          (mkChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) :=
  mk_wireRedR_queryCaps_of hs (prfMkRecv1KeyKindProgH S b) (fun _ => 0) (fun _ => Nat.zero_le 1)
    (by dsimp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH, shadowInitC, Comp.queries]
        exact compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl))
    (by dsimp only [prfMkRecv1KeyKindProgH, prfMkRecvKindFinishCH, shadowFstC, Comp.queries]
        exact (Nat.zero_add _).trans ((compRename_queries _ _ _ _).trans
          (compQueries_wtMkPrf_zero_of_rec _ (by as_aux_lemma => krfl))))
    (fun f st t recvRem r hle hRecv => by
      have hB := mkRecv_handle_chal_le S (AuthKindFuels.ofBudget S b) f st t
      by_cases hr : isAuthRecvQuery (.inr t)
      · simp only [hr, ↓reduceIte] at hB ⊢
        have := hRecv hr
        exact ql_mono (fun _ _ ⟨_, h⟩ => by omega) (ql_of_bound hB (by omega))
      · simp only [hr, ↓reduceIte] at hB ⊢
        exact ql_mono (fun _ _ ⟨_, h⟩ => by omega) (ql_of_zero hB))
    (prfMkRecv1KeyKindProgH_q_prim S b) hAdv hOK

/-! ### Part B: `m5MkSend_wireRedR_queryCaps` (Potential `(if sc ≤ idx then 1 else 0) + recvRem`) -/

private def mkSendPot (st : mkSendShadowStHTy.denote) : ℕ :=
  if st.1.1.2.2.1 ≤ st.1.1.2.1 then 1 else 0

private theorem support_wireEval_mapQ_bind_loc (f : SampFn pqPrfMkIface)
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrfMkIface Γ a} {k : Comp pqAtomicOps pqPrfMkIface (a :: Γ) b}
    {ρ : Env Γ} {y : b.denote}
    (hy : y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths (.bind c k))) ρ)) :
    ∃ x ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ),
      y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths k)) (.cons x ρ)) := by
  change y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ >>= fun x =>
    wireEval (reSampC f (canonPrfMkC tightWidths k)) (.cons x ρ)) at hy
  rwa [mem_support_bind_iff] at hy

private theorem support_wireEval_mapQ_ret_loc (f : SampFn pqPrfMkIface)
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {y : a.denote}
    (hy : y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths (.ret e))) ρ)) :
    y = e.eval ρ := by
  change y ∈ support (pure (e.eval ρ)) at hy
  rwa [support_pure, Set.mem_singleton_iff] at hy

set_option linter.constructorNameAsVariable false in
private theorem mkSend_sync_ql (f : SampFn pqPrfMkIface) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy mkSendStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) (r : ℕ) :
    QueriesLeave (mkP0 f)
      (fun p r' => p.2.1.2.1 = (rsE.eval ρ).2.2.1 ∧ p.2.1.2.2.1 = (rsE.eval ρ).2.2.2.1 ∧ r ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (syncMkSendShadowRespC cap rsE roBothE))) ρ) r := by
  have hq0 : (syncMkSendShadowRespC cap rsE roBothE).queries wtMkPrf (fun _ => 0) = 0 := by
    dsimp only [syncMkSendShadowRespC, Comp.queries]; rw [syncRoBothC_queries_zero]
  have hPres : ∀ p ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths
      (syncMkSendShadowRespC cap rsE roBothE))) ρ),
      p.2.1.2.1 = (rsE.eval ρ).2.2.1 ∧ p.2.1.2.2.1 = (rsE.eval ρ).2.2.2.1 := by
    intro p hp; unfold syncMkSendShadowRespC at hp
    generalize Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.syncRoBothC
      (I := pqPrfMkIface) cap
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RoCacheE
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkAtomMstE (.snd (.fst .v0))))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RootRoCacheE
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkAtomMstE (.snd (.fst .v0))))
      (.snd .v0) = cSync at hp
    obtain ⟨u, hu, hp1⟩ := support_wireEval_mapQ_bind_loc f hp
    have huEq := support_wireEval_mapQ_ret_loc f hu; subst huEq
    obtain ⟨_, _, hp2⟩ := support_wireEval_mapQ_bind_loc f hp1
    have hpEq := support_wireEval_mapQ_ret_loc f hp2; subst hpEq; exact ⟨rfl, rfl⟩
  generalize syncMkSendShadowRespC cap rsE roBothE = cS at hq0 hPres ⊢
  have hqb := wireEval_mk_qb f cS ρ; rw [hq0] at hqb
  exact ql_mono (fun p r' ⟨hp, hr'⟩ => ⟨(hPres p hp).1, (hPres p hp).2, hr'⟩) (ql_of_zero hqb)

private def LegMkQL {Γ : List PT} {t : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t)
    (ρ : Env (embedCtx Γ)) (Post : (embedTy t).denote → ℕ → Prop) (r : ℕ) : Prop :=
  match c with
  | .ret e => Post ((mapExpr e).eval ρ) r
  | .sample _ _ => ∀ x r', r ≤ r' → Post x r'
  | .query g _ =>
      match g with
      | .inl _ => ∀ x r', r ≤ r' → Post x r'
      | .inr _ => 1 ≤ r ∧ ∀ x r', r - 1 ≤ r' → Post x r'
  | .bind c k => LegMkQL c ρ (fun x r' => LegMkQL k (.cons x ρ) Post r') r
  | .ite b ct cf => if (mapExpr b).eval ρ = true then LegMkQL ct ρ Post r else LegMkQL cf ρ Post r
  | .caseOpt e cn cs => match (mapExpr e).eval ρ with | none => LegMkQL cn ρ Post r | some x => LegMkQL cs (.cons x ρ) Post r
  | .caseSum e cl cr => match (mapExpr e).eval ρ with | .inl x => LegMkQL cl (.cons x ρ) Post r | .inr y => LegMkQL cr (.cons y ρ) Post r
  | .iter _ _ b | .findM _ _ b | .anyM _ _ b | .mapM _ _ b | .consumeFirstM _ _ b _ | .foldM _ _ _ b =>
      b.queries legacyMkWt (fun _ => 0) = 0 ∧ ∀ x r', r ≤ r' → Post x r'

private theorem legMkQL_mono {Γ : List PT} {t : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t)
    (ρ : Env (embedCtx Γ)) {P Q : (embedTy t).denote → ℕ → Prop} {r : ℕ}
    (hPQ : ∀ x r', P x r' → Q x r') (h : LegMkQL c ρ P r) : LegMkQL c ρ Q r := by
  induction c generalizing r with
  | ret _ => exact hPQ _ _ h
  | sample _ _ => exact fun x r' hr' => hPQ _ _ (h x r' hr')
  | query g _ =>
      cases g with
      | inl _ => exact fun x r' hr' => hPQ _ _ (h x r' hr')
      | inr _ => exact ⟨h.1, fun x r' hr' => hPQ _ _ (h.2 x r' hr')⟩
  | bind _ _ ihc ihk => exact ihc ρ (fun x _ h' => ihk (.cons x ρ) hPQ h') h
  | ite _ _ _ iht ihf => dsimp only [LegMkQL] at h ⊢; split_ifs at h ⊢ <;> [exact iht ρ hPQ h; exact ihf ρ hPQ h]
  | caseOpt e _ _ ihn ihs =>
      dsimp only [LegMkQL] at h ⊢; cases hEq : (mapExpr e).eval ρ <;> simp only [hEq] at h
      · exact ihn ρ hPQ h
      · exact ihs _ hPQ h
  | caseSum e _ _ ihl ihr =>
      dsimp only [LegMkQL] at h ⊢; cases hEq : (mapExpr e).eval ρ <;> simp only [hEq] at h
      · exact ihl _ hPQ h
      · exact ihr _ hPQ h
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      exact ⟨h.1, fun x r' hr' => hPQ _ _ (h.2 x r' hr')⟩

private theorem legMkQL_liftPrim {Γ : List PT} {t : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy t).denote → ℕ → Prop} {r : ℕ}
    (h : ∀ x r', r ≤ r' → Post x r') :
    LegMkQL (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) ρ Post r := by
  induction c generalizing r with
  | ret _ => exact h _ _ le_rfl
  | sample _ _ | query _ _ => exact h
  | bind _ _ ihc ihk => exact ihc ρ (fun x _ hr' => ihk (.cons x ρ) (fun y r'' hr'' => h y r'' (le_trans hr' hr'')))
  | ite _ _ _ iht ihf => dsimp only [liftPrimComp, LegMkQL]; split_ifs <;> [exact iht ρ h; exact ihf ρ h]
  | caseOpt e _ _ ihn ihs => dsimp only [liftPrimComp, LegMkQL]; cases (mapExpr e).eval ρ <;> [exact ihn ρ h; exact ihs _ h]
  | caseSum e _ _ ihl ihr => dsimp only [liftPrimComp, LegMkQL]; cases (mapExpr e).eval ρ <;> [exact ihl _ h; exact ihr _ h]
  | iter _ _ b _ | findM _ _ b _ | anyM _ _ b _ | mapM _ _ b _ | consumeFirstM _ _ b _ _ | foldM _ _ _ b _ =>
      exact ⟨liftPrimComp_queries_zero_loc b, h⟩

private theorem legMkQL_ite {Γ a} (bE : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (ct cf : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy a).denote → ℕ → Prop} {r : ℕ}
    (ht : (mapExpr bE).eval ρ = true → LegMkQL ct ρ Post r)
    (hf : (mapExpr bE).eval ρ = false → LegMkQL cf ρ Post r) : LegMkQL (.ite bE ct cf) ρ Post r := by
  dsimp only [LegMkQL]; rcases h : (mapExpr bE).eval ρ with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hf h
  · simp only [↓reduceIte]; exact ht h

private theorem legMkQL_caseOpt {Γ a b} (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt a))
    (cn : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ b)
    (cs : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy b).denote → ℕ → Prop} {r : ℕ}
    (hn : (mapExpr e).eval ρ = none → LegMkQL cn ρ Post r)
    (hs : ∀ x, (mapExpr e).eval ρ = some x → LegMkQL cs (.cons x ρ) Post r) :
    LegMkQL (.caseOpt e cn cs) ρ Post r := by
  dsimp only [LegMkQL]; rcases h : (mapExpr e).eval ρ with _ | x <;> [exact hn h; exact hs x h]

private theorem legMkQL_sound (f : SampFn pqPrfMkIface) {Γ : List PT} {t : PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy t).denote → ℕ → Prop} {r : ℕ}
    (h : LegMkQL c ρ Post r) :
    QueriesLeave (mkP0 f) Post (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk c))) ρ) r := by
  have hZ : ∀ {Γ' t'} (d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ' t') (ρ' : Env (embedCtx Γ'))
        {P' : (embedTy t').denote → ℕ → Prop} {r' : ℕ},
      d.queries legacyMkWt (fun _ => 0) = 0 → (∀ x r'', r' ≤ r'' → P' x r'') →
      QueriesLeave (mkP0 f) P' (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk d))) ρ') r' := by
    intro Γ' t' d ρ' P' r' hd hP
    have h0 : (mapComp tlPrfMk d).queries wtMkPrf (fun _ => 0) = 0 :=
      Nat.eq_zero_of_le_zero ((mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
        (fun g _ => by rcases g with p | _ <;> (try cases p) <;> rfl) d).trans hd.le)
    have hqb := wireEval_mk_qb f (mapComp tlPrfMk d) ρ'; rw [h0] at hqb
    exact ql_mono (fun x r'' ⟨_, hr''⟩ => hP x r'' hr'') (ql_of_zero hqb)
  induction c generalizing r with
  | ret _ => exact h
  | sample _ _ => exact hZ _ ρ rfl h
  | query g e =>
      cases g with
      | inl _ => exact hZ _ ρ rfl h
      | inr s =>
          have h1 : (mapComp tlPrfMk (Comp.query (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) (.inr s) e)).queries
              wtMkPrf (fun _ => 0) ≤ 1 :=
            (mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
              (fun g _ => by rcases g with p | _ <;> (try cases p) <;> rfl) _).trans
              (by dsimp only [Comp.queries, legacyMkWt]; omega)
          exact ql_mono (fun x r' ⟨_, hr'⟩ => h.2 x r' hr') (ql_wireEval_mk f _ ρ h1 h.1)
  | bind _ _ ihc ihk => exact ql_bind (ihc ρ h) fun x _ h' => ihk (.cons x ρ) h'
  | ite _ _ _ iht ihf =>
      change QueriesLeave (mkP0 f) Post (if _ = true then _ else _) r
      dsimp only [LegMkQL] at h; split_ifs at h ⊢ <;> [exact iht ρ h; exact ihf ρ h]
  | caseOpt e _ _ ihn ihs =>
      dsimp only [mapComp, canonPrfMkC, mapQueryComp, reSampC, wireEval, LegMkQL] at h ⊢
      cases hEq : (mapExpr e).eval ρ <;> simp only [hEq] at h ⊢ <;> [exact ihn ρ h; exact ihs _ h]
  | caseSum e _ _ ihl ihr =>
      dsimp only [mapComp, canonPrfMkC, mapQueryComp, reSampC, wireEval, LegMkQL] at h ⊢
      cases hEq : (mapExpr e).eval ρ <;> simp only [hEq] at h ⊢ <;> [exact ihl _ h; exact ihr _ h]
  | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
      exact hZ _ ρ (by dsimp only [Comp.queries]; rw [h.1, Nat.mul_zero]) h.2

private theorem pot_inc_le (sc idx : ℕ) :
    (if sc + 1 ≤ idx then 1 else 0) ≤ (if sc ≤ idx then 1 else 0) := by
  split_ifs <;> omega

private theorem legMkQL_letC {Γ a b} (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy b).denote → ℕ → Prop} {r : ℕ}
    (h : LegMkQL k (.cons ((mapExpr e).eval ρ) ρ) Post r) :
    LegMkQL (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k) ρ Post r := h

private theorem legMkQL_bind {Γ a b}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {Mid : (embedTy a).denote → ℕ → Prop} {Post : (embedTy b).denote → ℕ → Prop} {r : ℕ}
    (hc : LegMkQL c ρ Mid r) (hk : ∀ x r', Mid x r' → LegMkQL k (.cons x ρ) Post r') :
    LegMkQL (.bind c k) ρ Post r :=
  legMkQL_mono c ρ hk hc

private theorem legMkQL_letas {Γ a b} (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy b).denote → ℕ → Prop} {r : ℕ}
    (x : (embedTy a).denote) (hx : (mapExpr e).eval ρ = x) (h : LegMkQL k (.cons x ρ) Post r) :
    LegMkQL (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k) ρ Post r := by
  dsimp only [LegMkQL, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]; rw [hx]; exact h

private theorem mkSend_finishPrepared_leg {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    (s : Var Γ₁ mkSendStTy) (p : Var Γ₂ preparedM5SendTy)
    (mkSeed : Var Γ₃ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ck1_1 : Var Γ₄ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (sh : Var Γ₅ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (ρ : Env (embedCtx Δ)) (recvRem r : ℕ)
    (hr : (if ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)).eval ρ).2.2.1 ≤
              ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)).eval ρ).2.1 then 1 else 0) +
          recvRem ≤ r) :
    LegMkQL (finishPreparedSendMkChalHC s p mkSeed ck1_1 sh) ρ
      (fun q r' => (if q.1.2.2.2.1 ≤ q.1.2.2.1 then 1 else 0) + recvRem ≤ r') r := by
  set sV := (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)).eval ρ
  have hInc : (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r :=
    le_trans (Nat.add_le_add_right (pot_inc_le sV.2.2.1 sV.2.1) recvRem) hr
  unfold finishPreparedSendMkChalHC
  refine legMkQL_letas _ _ _ sV.1 rfl <| legMkQL_letas _ _ _ sV.2.1 rfl <|
    legMkQL_letas _ _ _ sV.2.2.1 rfl <| legMkQL_letas _ _ _ sV.2.2.2.1 rfl <|
    legMkQL_letas _ _ _ sV.2.2.2.2 rfl <| legMkQL_letas _ _ _ (sV.2.2.1 + 1) rfl <|
    legMkQL_liftPrim _ _ fun _ r1 hr1 =>
    legMkQL_caseOpt _ _ _ _ (fun _ => by change (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r1; omega)
      fun _ _ => legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <|
        legMkQL_bind _ _ _ (Mid := fun _ r2 => (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r2) ?_
          fun _ r2 hr2 => legMkQL_letC _ _ _ <| legMkQL_liftPrim _ _ fun _ r3 hr3 =>
            legMkQL_liftPrim _ _ fun _ r4 hr4 => legMkQL_letC _ _ _ (by
              change (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r4; omega)
  unfold sampleMkSendChalKC
  refine legMkQL_ite _ _ _ _
    (fun _ => legMkQL_ite _ _ _ _ (fun _ _ _ hr2 => le_trans hInc (le_trans hr1 hr2))
      (fun _ => legMkQL_ite _ _ _ _
        (fun hEq => by
          have hEqNat : sV.2.2.1 = sV.2.1 := beq_iff_eq.mp hEq
          have hP1 : (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) = 1 := by simp [le_of_eq hEqNat]
          have hP0 : (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) = 0 := by
            have : ¬(sV.2.2.1 + 1 ≤ sV.2.1) := by dsimp only [Ty.denote] at hEqNat ⊢; omega
            simp [this]
          exact ⟨by rw [hP1] at hr; omega, fun _ _ _ => by rw [hP0]; rw [hP1] at hr; omega⟩)
        (fun _ => legMkQL_liftPrim _ _ fun _ _ hr2 => le_trans hInc (le_trans hr1 hr2))))
    (fun _ => legMkQL_liftPrim _ _ fun _ _ hr2 => le_trans hInc (le_trans hr1 hr2))

private theorem legMkQL_letE {Γ a b} (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy b).denote → ℕ → Prop} {r : ℕ}
    (h : ∀ x, x = (mapExpr e).eval ρ → LegMkQL k (.cons x ρ) Post r) :
    LegMkQL (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k) ρ Post r :=
  h _ rfl

private theorem mkSend_legSend_ql (S : Setup) (K_on K_ro : ℕ) (opk : Bool) (f : SampFn pqPrfMkIface)
    (sV : (embedTy mkSendStTy).denote) (xV : authSendQAtomicTy.denote) (shV : shA.denote)
    (recvRem r : ℕ) (hr : (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r) :
    QueriesLeave (mkP0 f) (fun p r' => (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk (mkSendLegSendHC S K_on K_ro opk))))
        (.cons ((sV, xV), shV) .nil)) r := by
  refine legMkQL_sound f (mkSendLegSendHC S K_on K_ro opk) (.cons ((sV, xV), shV) .nil) ?_
  have hInc : (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r :=
    le_trans (Nat.add_le_add_right (pot_inc_le sV.2.2.1 sV.2.1) recvRem) hr
  unfold mkSendLegSendHC
  exact legMkQL_letas _ _ _ sV rfl <| legMkQL_letas _ _ _ xV rfl <| legMkQL_letas _ _ _ shV rfl <|
    legMkQL_letas _ _ _ sV.1 rfl <| legMkQL_letas _ _ _ sV.2.1 rfl <| legMkQL_letas _ _ _ sV.2.2.1 rfl <|
    legMkQL_letas _ _ _ sV.2.2.2.1 rfl <| legMkQL_letas _ _ _ sV.2.2.2.2 rfl <|
    legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <|
    legMkQL_ite _ _ _ _ (fun _ => hInc) fun _ => legMkQL_liftPrim _ _ fun _ r1 hr1 =>
    legMkQL_caseOpt _ _ _ _ (fun _ => le_trans hInc hr1) fun _ _ =>
      legMkQL_letE _ _ _ fun _ _ => legMkQL_letE _ _ _ fun _ _ => legMkQL_liftPrim _ _ fun _ r2 hr2 =>
      legMkQL_letE _ _ _ fun _ _ => legMkQL_letE _ _ _ fun _ _ =>
      mkSend_finishPrepared_leg _ _ _ _ _ _ recvRem r2 (le_trans hr (le_trans hr1 hr2))

private theorem legMkQL_ret {Γ a} (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (ρ : Env (embedCtx Γ)) {Post : (embedTy a).denote → ℕ → Prop} {r : ℕ}
    (h : Post ((mapExpr e).eval ρ) r) : LegMkQL (.ret e) ρ Post r := h

private theorem evalRecvScheduleMkChalKC_leg (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (slots : Var Γ₂ slotOfSidTy)
    (mst : Var Γ₃ authM5StateTy) (p : Var Γ₄ preparedM5RecvTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (ρ : Env (embedCtx Δ)) (r1 : ℕ) (hr1 : 1 ≤ r1) :
    LegMkQL (evalRecvScheduleMkChalKC K_on K_ro idx slots mst p) ρ (fun _ r2 => r1 - 1 ≤ r2) r1 := by
  unfold evalRecvScheduleMkChalKC
  refine legMkQL_letC _ _ _ <| legMkQL_caseOpt _ _ _ _
    (fun _ => legMkQL_liftPrim _ _ fun _ _ _ => by omega)
    fun _ _ => legMkQL_ite _ _ _ _ (fun _ => by
      unfold evalTypeARecvMkChalKC
      refine legMkQL_letC _ _ _ <| legMkQL_liftPrim _ _ fun _ r2 hr2 =>
        legMkQL_caseOpt _ _ _ _ (fun _ => legMkQL_ret _ _ (by omega)) fun _ _ =>
          legMkQL_letC _ _ _ <| legMkQL_bind _ _ _ (Mid := fun _ r3 => r2 - 1 ≤ r3) ?_
            fun _ r3 hr3 => legMkQL_liftPrim _ _ fun _ r4 hr4 =>
              legMkQL_caseOpt _ _ _ _ (fun _ => legMkQL_ret _ _ (by omega))
                (fun _ _ => legMkQL_ret _ _ (by omega))
      unfold evalTypeAMkChalKC
      exact legMkQL_caseOpt _ _ _ _
        (fun _ => legMkQL_liftPrim _ _ fun _ _ _ => legMkQL_ret _ _ (by omega))
        fun _ _ => legMkQL_letC _ _ _ <| legMkQL_ite _ _ _ _
          (fun _ => legMkQL_ite _ _ _ _ (fun _ => legMkQL_ret _ _ (by omega))
            (fun _ => legMkQL_liftPrim _ _ fun _ _ _ => by omega))
          (fun _ => legMkQL_ite _ _ _ _
            (fun _ => legMkQL_bind _ _ _ ⟨by omega, fun _ _ hr3 => hr3⟩ fun _ _ hr3 => legMkQL_ret _ _ hr3)
            (fun _ => legMkQL_liftPrim _ _ fun _ _ _ => legMkQL_ret _ _ (by omega))))
      (fun _ => legMkQL_liftPrim _ _ fun _ _ _ => by omega)

private theorem mkSend_legRecv_ql (S : Setup) (K_on K_ro : ℕ) (opk : Bool) (f : SampFn pqPrfMkIface)
    (sV : (embedTy mkSendStTy).denote) (xV : authRecvQAtomicTy.denote) (shV : shA.denote)
    (recvRem r : ℕ) (hr : (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + (recvRem + 1) ≤ r) :
    QueriesLeave (mkP0 f) (fun p r' => (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk (mkSendLegRecvHC S K_on K_ro opk))))
        (.cons ((sV, xV), shV) .nil)) r := by
  refine legMkQL_sound f (mkSendLegRecvHC S K_on K_ro opk) (.cons ((sV, xV), shV) .nil) ?_
  unfold mkSendLegRecvHC
  exact legMkQL_letas _ _ _ sV rfl <| legMkQL_letas _ _ _ xV rfl <| legMkQL_letas _ _ _ shV rfl <|
    legMkQL_letas _ _ _ sV.1 rfl <| legMkQL_letas _ _ _ sV.2.1 rfl <| legMkQL_letas _ _ _ sV.2.2.1 rfl <|
    legMkQL_letas _ _ _ sV.2.2.2.1 rfl <| legMkQL_letas _ _ _ sV.2.2.2.2 rfl <|
    legMkQL_liftPrim _ _ fun _ r1 hr1 =>
    legMkQL_caseOpt _ _ _ _ (fun _ => legMkQL_ret _ _ (by change (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r1; omega))
      fun _ _ => legMkQL_bind _ _ _ (evalRecvScheduleMkChalKC_leg K_on K_ro _ _ _ _ _ r1 (by omega))
        fun _ r2 hr2 => legMkQL_letC _ _ _ <| legMkQL_liftPrim _ _ fun _ r3 hr3 =>
          legMkQL_ret _ _ (by change (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r3; omega)

section MkSendHandleQL

private theorem ql_pure {ι : Type} {T : OracleSpec ι} {α : Type}
    {P : T.Domain → Bool} {Post : α → ℕ → Prop} {a : α} {n : ℕ} (h : Post a n) :
    QueriesLeave P Post (pure a : OracleComp T α) n := h

attribute [local irreducible] QueriesLeave

private theorem mkSend_presArm_ql {S : Setup} {A : Ty pqAtomicSig} (f : SampFn pqPrfMkIface)
    (arm : Comp pqAtomicOps pqPrfMkIface [A, mkSendShadowStTy, authQueryAtomicTy]
      (.prod (authCodec S).R mkSendShadowStTy))
    (hq0 : arm.queries wtMkPrf (fun _ => 0) = 0)
    (st : mkSendShadowStHTy.denote) (a : A.denote) (qV : authQueryAtomicTy.denote)
    (hPres : ∀ r0 ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths arm)) (.cons a (.cons st.1 (.cons qV .nil)))),
      mkSendPot (r0.2, st.2) = mkSendPot st)
    (recvRem r : ℕ) (hr : mkSendPot st + recvRem ≤ r) :
    QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' => mkSendPot p.2 + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (shadowArmC (sh := shA) arm)))
        (.cons a (.cons st (.cons qV .nil)))) r := by
  rw [wireEval_reSamp_canonPrfMk_shadowArmC]
  have hqb := wireEval_mk_qb f arm (.cons a (.cons st.1 (.cons qV .nil))); rw [hq0] at hqb
  refine ql_bind (ql_of_zero hqb) fun r0 r' ⟨hr0, hr'⟩ => ql_pure ?_
  change mkSendPot (r0.2, st.2) + recvRem ≤ r'; rw [hPres r0 hr0]; omega

private theorem mkSendBaseArm_ql_step (S : Setup) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ RSM5)
    (f : SampFn pqPrfMkIface) (st : mkSendShadowStHTy.denote) (recvRem r : ℕ)
    (hr : mkSendPot st + recvRem ≤ r) (a : (embedTy arg).denote) (qV : authQueryAtomicTy.denote) :
    QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' => mkSendPot p.2 + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (shadowArmC (sh := shA) (mkSendBaseArmC S step))))
        (.cons a (.cons st (.cons qV .nil)))) r :=
  mkSend_presArm_ql f (mkSendBaseArmC S step)
    (by unfold mkSendBaseArmC; simp only [Comp.queries, Nat.add_zero]; exact liftM5PrimChal1_queries_zero _ _)
    st a qV (fun r0 hr0 => by
      unfold mkSendBaseArmC at hr0
      obtain ⟨w0, _, hp⟩ := support_wireEval_mapQ_bind_loc f hr0
      have hpEq := support_wireEval_mapQ_ret_loc f hp; subst hpEq; rfl) recvRem r hr

private theorem mkSend_handle_ql (S : Setup) (F : AuthKindFuels) (f : SampFn pqPrfMkIface)
    (st : mkSendShadowStHTy.denote) (t : AuthQuery S) (recvRem r : ℕ)
    (hr : mkSendPot st + recvRem ≤ r) (hRecv : isAuthRecvQuery (.inr t) → 1 ≤ recvRem) :
    QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' =>
        mkSendPot p.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (mkSendKindHandleCH S F)))
        (.cons st (.cons ((authCodec S).qenc t) .nil))) r := by
  unfold mkSendKindHandleCH
  refine dispMk_elim S f st ((authCodec S).qenc t) _ _ _ _ _ _ _ _ _ _ _ _
    (P := fun oa => QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' =>
        mkSendPot p.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r') oa r) ?_
  cases t with
  | initPrin u => exact mkSendBaseArm_ql_step S (arg := .nat) (fun mst u => m5InitPrin1KeyB true F.K_on mst u) f st recvRem r hr u.val _
  | corruptIK u => exact mkSendBaseArm_ql_step S (arg := .nat) (fun mst u => m5CorruptB true F.K_on mst u) f st recvRem r hr u.val _
  | genSPK u j => exact mkSendBaseArm_ql_step S (arg := .prod .nat .nat) (fun mst x => m5GenSpkB true F.K_on mst x) f st recvRem r hr (u.val, j.val) _
  | genOPK u j o => exact mkSendBaseArm_ql_step S (arg := .prod .nat (.prod .nat .nat)) (fun mst x => m5GenOpkB true F.K_on mst x) f st recvRem r hr (u.val, (j.val, o.val)) _
  | registerKey u => exact mkSendBaseArm_ql_step S (arg := _root_.SignalPqxdh.LegacyCosted.B 32) (fun mst sk => m5RegisterB true mst sk) f st recvRem r hr u _
  | roQuery sec =>
      exact mkSend_presArm_ql f (mkSendArm_roQuery S F)
        (compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl)) st sec _
        (fun r0 hr0 => by
          unfold mkSendArm_roQuery at hr0
          obtain ⟨_, _, hp⟩ := support_wireEval_mapQ_bind_loc f hr0
          have hpEq := support_wireEval_mapQ_ret_loc f hp; subst hpEq; rfl) recvRem r hr
  | roRootQuery rk dh =>
      exact mkSend_presArm_ql f (mkSendArm_roRootQuery S F)
        (compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl)) st (rk, dh) _
        (fun r0 hr0 => by
          unfold mkSendArm_roRootQuery at hr0
          obtain ⟨_, _, hp⟩ := support_wireEval_mapQ_bind_loc f hr0
          have hpEq := support_wireEval_mapQ_ret_loc f hp; subst hpEq; rfl) recvRem r hr
  | revealDhSecrets =>
      exact mkSend_presArm_ql (A := .unit) f (.ret (.pair (.inl .unit) .v1)) rfl st () _
        (fun r0 hr0 => by
          have hpEq := support_wireEval_mapQ_ret_loc f hr0; subst hpEq
          simp only [mkSendPot, Expr.eval, Expr.v1, Env.get]) recvRem r hr
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
      simp only [↓reduceIte]; unfold mkSendArm_sendH
      refine (wireEval_reSamp_canonPrfMk_shadowBindC f _ _ _ _ _).symm ▸
        ql_bind (Mid := fun p r1 => (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + recvRem ≤ r1)
          ((wireEval_reSamp_canonPrfMk_liftM5Comp1 f _ _ _).symm ▸
            mkSend_legSend_ql S F.K_on F.K_ro _ f st.1.1 _ st.2 recvRem r hr)
          fun p r1 hr1 => ql_bind (mkSend_sync_ql f F.K_cap .v0 (.snd .v2) _ r1)
            fun q0 r2 ⟨hidx, hsc, hr2⟩ => ql_pure (by
              change mkSendPot (q0.2, p.2) + recvRem ≤ r2
              simp only [mkSendPot, hidx, hsc]; exact le_trans hr1 hr2)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
      simp only [↓reduceIte]; have hge1 : 1 ≤ recvRem := hRecv trivial; unfold mkSendArm_recvH
      refine (wireEval_reSamp_canonPrfMk_shadowBindC f _ _ _ _ _).symm ▸
        ql_bind (Mid := fun p r1 => (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + (recvRem - 1) ≤ r1)
          ((wireEval_reSamp_canonPrfMk_liftM5Comp1 f _ _ _).symm ▸
            mkSend_legRecv_ql S F.K_on F.K_ro _ f st.1.1 _ st.2 (recvRem - 1) r
              (by rw [Nat.sub_add_cancel hge1]; exact hr))
          fun p r1 hr1 => ql_bind (mkSend_sync_ql f F.K_cap .v0 (.snd .v2) _ r1)
            fun q0 r2 ⟨hidx, hsc, hr2⟩ => ql_pure (by
              change mkSendPot (q0.2, p.2) + (recvRem - 1) ≤ r2
              simp only [mkSendPot, hidx, hsc]; exact le_trans hr1 hr2)

end MkSendHandleQL

theorem m5MkSend_wireRedR_queryCaps {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hOK : AuthAdvOK S b oa) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w (pos64 hs.1.1))
          (canonPrfMkR tightWidths (prfMkSend1KeyKindProgH S b))) (fun _ => oa) ())
        (fun q => wirePred ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (pos64 hs.1.1)))
          (mkChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) :=
  mk_wireRedR_queryCaps_of hs (prfMkSend1KeyKindProgH S b) mkSendPot
    (fun st => by unfold mkSendPot; split_ifs <;> omega)
    (by dsimp only [prfMkSend1KeyKindProgH, mkSendKindInitCH, shadowInitC, Comp.queries]
        exact compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl))
    (by dsimp only [prfMkSend1KeyKindProgH, mkSendKindFinishCH, shadowFstC, Comp.queries]
        exact (Nat.zero_add _).trans ((compRename_queries _ _ _ _).trans (liftM5PrimChal1_queries_zero _ _)))
    (fun f => mkSend_handle_ql S (AuthKindFuels.ofBudget S b) f)
    (prfMkSend1KeyKindProgH_q_prim S b) hAdv hOK

end MkQueryCaps

/-! ## §4. Shared PRF Relational Shapes & Send/Fin/SlotSend `krfl` Certificates -/

section PrfShapeKrflCerts

open _root_.ReductionDsl (PB)
open _root_.SignalPqxdh.Costed (preKeyMsgT)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (authStateTy idealAuthSessionTy
  recvdNoOPKEventTy recvdOPKEventTy sentNoOPKEventTy sentOPKEventTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (authM5AtomicTy
  authM5ShadowStTy bKeyTy finalizeAuthM5ClosedKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (ckSendInitDslK
  ckSendShadowStTy ckSendStTy mkSendInitDslK)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (ckSendLegRecvHC
  ckSendLegSendHC ckSendShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (m5SlotMetaAtomTy
  m5SlotShadowStTy)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (authPTagInRangeB b1568 b29 b32 b93
  bC bW checkFin checkHon1 checkShort checkWp1 compLitsLeBI compNatLitsOk_of_leBI compQPred
  drKeyShpW embedPrim initKemRecShpW msgKeysShpH msgKeysShpW n0N nNext o1 opkShpH opkShpW
  p8PeerShpH p8PeerShpW prfMkTagInRangeB prinShpH prinShpW r1 rawPrimLift1 recvKemRecShpW recvShH
  recvShShortH recvShW roBothAvlShpW sendShH sendShW sessShpW sidShp spkShpH spkShpW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk RIfHooks compLoopCaps
  evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag LinB NatB REnv RShp WorkP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk authAtomicSmpEval
  bMaxM linOfM pqMkHooksDom pqMkHooksHonest pqMkHooksShort pqPrimHooksDom pqPrimHooksHonest
  respRecvOutH respRecvShortKemOutH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampPhase1)

@[expose] def o4 : FuelTag := FuelTag.kOn 4 0
@[expose] def tsFin : List FuelTag := List.replicate 4 o1 ++ List.replicate 5 o4 ++ List.replicate 7 o1
@[expose] def tsSend : List FuelTag := List.replicate 16 o1 ++ [r1, r1]
@[expose] def tsCkRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 9 else 8) o1 ++ [r1, r1] ++ List.replicate 6 o1
@[expose] def tsMkRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 9 else 8) o1 ++ [r1, r1, o1, o1, o1, r1, r1] ++ List.replicate 6 o1
@[expose] def tsSlotRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 9 else 8) o1 ++ [r1, r1, r1, o1, r1, r1, r1] ++ List.replicate 8 o1

@[expose] def b93p : LinB := bC 932075
@[expose] def b108 : LinB := bC 1080000
@[expose] def b32M : LinB := ⟨32, 1⟩
@[expose] def bRecH : LinB := ⟨120000, 1⟩

@[expose] def prfSentOPKShpW : RShp (embedTy sentOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, BoolAbs.top))))))))
@[expose] def prfSentNoOPKShpW : RShp (embedTy sentNoOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, BoolAbs.top)))))))
@[expose] def prfRecvdOPKShpW : RShp (embedTy recvdOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, b93))))))))
@[expose] def prfRecvdNoOPKShpW : RShp (embedTy recvdNoOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, b93)))))))

@[expose] def prfSentOPKShpH : RShp (embedTy sentOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bRecH, BoolAbs.top))))))))
@[expose] def prfSentNoOPKShpH : RShp (embedTy sentNoOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bRecH, BoolAbs.top)))))))
@[expose] def prfRecvdOPKShpH : RShp (embedTy recvdOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, bRecH))))))))
@[expose] def prfRecvdNoOPKShpH : RShp (embedTy recvdNoOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, bRecH)))))))

@[expose] def prfAuthStShpW (nL : NatB) : RShp (embedTy authStateTy) :=
  (BoolAbs.top, (BoolAbs.top,
    ((nL, (n0N, prinShpW)), ((nL, ((n0N, n0N), spkShpW)), ((nL, ((n0N, (n0N, n0N)), opkShpW)),
    ((nL, sessShpW), ((nL, sidShp), ((nL, (n0N, (n0N, n0N))), ((nL, (n0N, (n0N, n0N))),
    ((nL, (n0N, ((), ((), bMaxM)))), ((nL, prfSentOPKShpW), ((nL, prfSentNoOPKShpW),
    ((nL, prfRecvdOPKShpW), ((nL, prfRecvdNoOPKShpW), ((nL, (bMaxM, drKeyShpW)),
    ((nL, ((bMaxM, bMaxM), (b32, b32))), (nL, (bW, bW))))))))))))))))))

@[expose] def prfAuthStShpH (nL : NatB) : RShp (embedTy authStateTy) :=
  (BoolAbs.top, (BoolAbs.top,
    ((nL, (n0N, prinShpH)), ((nL, ((n0N, n0N), spkShpH)), ((nL, ((n0N, (n0N, n0N)), opkShpH)),
    ((nL, sessShpW), ((nL, sidShp), ((nL, (n0N, (n0N, n0N))), ((nL, (n0N, (n0N, n0N))),
    ((nL, (n0N, ((), ((), bMaxM)))), ((nL, prfSentOPKShpH), ((nL, prfSentNoOPKShpH),
    ((nL, prfRecvdOPKShpH), ((nL, prfRecvdNoOPKShpH), ((nL, (bMaxM, drKeyShpW)),
    ((nL, ((bMaxM, bMaxM), (b32, b32))), (nL, (b32, b32))))))))))))))))))

@[expose] def prfIasShpW : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (bW, (bMaxM, (bMaxM, ((.any, bMaxM), (bW, (bMaxM, (bMaxM, (bW, ((.any, b93),
    (b93, (b108, (b93p, (bMaxM, (drKeyShpW, (b32, (b32, (bW, (bW, msgKeysShpW)))))))))))))))))))

@[expose] def prfIasShpH : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (b32, (bMaxM, (bMaxM, ((.any, bMaxM), (b32, (bMaxM, (b1568, (b32, ((.any, b32),
    (bC 8192, (bC 126000, (b108, (linOfM, (drKeyShpW, (b32, (b32, (b32, (b32, msgKeysShpH)))))))))))))))))))

@[expose] def prfM5StShpW (nL : NatB) : RShp authM5AtomicTy :=
  ((prfAuthStShpW nL, ((nL, initKemRecShpW), ((nL, recvKemRecShpW), (nL, prfIasShpW)))),
    ((nL, ((sidShp, bW), (b32, b32))), (nL, ((sidShp, b32), msgKeysShpW))))

@[expose] def prfM5StShpH (nL : NatB) : RShp authM5AtomicTy :=
  ((prfAuthStShpH nL, ((nL, initKemRecShpW), ((nL, recvKemRecShpW), (nL, prfIasShpH)))),
    ((nL, ((sidShp, b32), (b32, b32))), (nL, ((sidShp, b32), msgKeysShpH))))

@[expose] def prfM5ShadowStShpW (nL : NatB) : RShp authM5ShadowStTy :=
  (prfM5StShpW nL, roBothAvlShpW nL)
@[expose] def prfM5ShadowStShpH (nL : NatB) : RShp authM5ShadowStTy :=
  (prfM5StShpH nL, roBothAvlShpW nL)
@[expose] def prfIdealShpW (nL : NatB) : RShp shA := (nL, (prfIasShpW, p8PeerShpW))
@[expose] def prfIdealShpH (nL : NatB) : RShp shA := (nL, (prfIasShpH, p8PeerShpH))

abbrev sendStTy (X : Ty pqAtomicSig) : Ty pqAtomicSig :=
  .prod .bool (.prod .nat (.prod .nat (.prod X authM5AtomicTy)))
abbrev sendShadowStTy (X : Ty pqAtomicSig) : Ty pqAtomicSig :=
  .prod (sendStTy X) roBothAvlTy
abbrev sendShadowStHTy (X : Ty pqAtomicSig) : Ty pqAtomicSig :=
  .prod (sendShadowStTy X) shA
abbrev mkSlotX : Ty pqAtomicSig := embedTy slotOfSidTy

@[expose] def sendStShp (X : Ty pqAtomicSig) (xS : NatB → RShp X)
    (mS : NatB → RShp authM5AtomicTy) (nL : NatB) : RShp (sendStTy X) :=
  (BoolAbs.top, (nL, (nL, (xS nL, mS nL))))
@[expose] def sendShadowShp (X : Ty pqAtomicSig) (xS : NatB → RShp X)
    (mS : NatB → RShp authM5AtomicTy) (nL : NatB) : RShp (sendShadowStTy X) :=
  (sendStShp X xS mS nL, roBothAvlShpW nL)

abbrev ckStShpW (nL : NatB) : RShp (embedTy ckSendStTy) :=
  sendStShp (.prod (PB 32) (PB 32)) (fun _ => (b32, b32)) prfM5StShpW nL
abbrev ckStShpH (nL : NatB) : RShp (embedTy ckSendStTy) :=
  sendStShp (.prod (PB 32) (PB 32)) (fun _ => (b32, b32)) prfM5StShpH nL
abbrev ckShadowStW (nL : NatB) : RShp ckSendShadowStTy :=
  sendShadowShp (.prod (PB 32) (PB 32)) (fun _ => (b32, b32)) prfM5StShpW nL
abbrev ckShadowStH (nL : NatB) : RShp ckSendShadowStTy :=
  sendShadowShp (.prod (PB 32) (PB 32)) (fun _ => (b32, b32)) prfM5StShpH nL
abbrev ckStHW (nL : NatB) : RShp ckSendShadowStHTy := (ckShadowStW nL, prfIdealShpW nL)
abbrev ckStHH (nL : NatB) : RShp ckSendShadowStHTy := (ckShadowStH nL, prfIdealShpH nL)

abbrev mkStShpW (nL : NatB) : RShp (embedTy mkSendStTy) :=
  sendStShp mkSlotX (fun nL => (nL, (sidShp, nL))) prfM5StShpW nL
abbrev mkStShpH (nL : NatB) : RShp (embedTy mkSendStTy) :=
  sendStShp mkSlotX (fun nL => (nL, (sidShp, nL))) prfM5StShpH nL
abbrev mkShadowStW (nL : NatB) : RShp mkSendShadowStTy :=
  sendShadowShp mkSlotX (fun nL => (nL, (sidShp, nL))) prfM5StShpW nL
abbrev mkShadowStH (nL : NatB) : RShp mkSendShadowStTy :=
  sendShadowShp mkSlotX (fun nL => (nL, (sidShp, nL))) prfM5StShpH nL
abbrev mkStHW (nL : NatB) : RShp mkSendShadowStHTy := (mkShadowStW nL, prfIdealShpW nL)
abbrev mkStHH (nL : NatB) : RShp mkSendShadowStHTy := (mkShadowStH nL, prfIdealShpH nL)

@[expose] def bKeyShpW : RShp (embedTy bKeyTy) := (SumTag.any, (sidShp, bW), (b32, bW))
@[expose] def bKeyShpH : RShp (embedTy bKeyTy) := (SumTag.any, (sidShp, b32), (b32, b32))
@[expose] def slotMetaShpW (nL : NatB) : RShp m5SlotMetaAtomTy :=
  (BoolAbs.top, (BoolAbs.top, ((OptTag.any, bKeyShpW), ((nL, bMaxM), (nL, (b32, ((nL, bKeyShpW), nL)))))))
@[expose] def slotMetaShpH (nL : NatB) : RShp m5SlotMetaAtomTy :=
  (BoolAbs.top, (BoolAbs.top, ((OptTag.any, bKeyShpH), ((nL, bMaxM), (nL, (b32, ((nL, bKeyShpH), nL)))))))
@[expose] def slotShadowStW (nL : NatB) : RShp m5SlotShadowStTy := (prfM5ShadowStShpW nL, slotMetaShpW nL)
@[expose] def slotShadowStH (nL : NatB) : RShp m5SlotShadowStTy := (prfM5ShadowStShpH nL, slotMetaShpH nL)
abbrev slotStHW (nL : NatB) : RShp m5SlotShadowStHTy := (slotShadowStW nL, prfIdealShpW nL)
abbrev slotStHH (nL : NatB) : RShp m5SlotShadowStHTy := (slotShadowStH nL, prfIdealShpH nL)

@[expose] def prfRespOnOutW : RShp authRespAtomicTy :=
  let msgW : RShp preKeyMsgT :=
    ((bW, (bW, ((), ((.any, ()), ((), bMaxM))))), (bW, (b93, b93p)))
  let buW := (bW, ((), (bW, (bW, ((.any, ((), bW)), ((), (b29, bW)))))))
  (.any, (), (.any, (bW, bW), (.any, bW, (.any, (bW, bW), (.any, buW,
    (.any, msgW, (.any, (drKeyShpW, (b32, (bW, msgW))),
      (.any, (), (.any, (drKeyShpW, (b32, (bW, b93))),
        (.any, drKeyShpW, (.inl, (b32, b32), RShp.bot _)))))))))))

@[expose] def prfRespSendOutH (S : Setup) : RShp (authCodec S).R :=
  let dk := (b32, (b32, b32))
  let msg : RShp preKeyMsgT :=
    ((b32, (b32, ((), ((.any, ()), ((), b1568))))), (b32, (bC 8192, b32M)))
  (.any, (), (.inr, (bC 0, bC 0), (.inr, bC 0, (.inr, (bC 0, bC 0), (.inr, RShp.bot _,
    (.any, msg, (.any, (dk, (b32, (b32, msg))),
      (.bot, (), (.bot, (dk, (bC 0, (bC 0, bC 0))), (.bot, dk, (.bot, (bC 0, bC 0), RShp.bot _)))))))))))

@[expose] def recvShLen32 : RShp authRecvQAtomicTy :=
  (n0N, (n0N, (n0N, ((b32, (b32, ((), ((.any, ()), ((), bMaxM))))), (b32, (bMaxM, bMaxM))))))

abbrev env1 {a : PT} (s : RShp (embedTy a)) : REnv [embedTy a] := .cons s .nil

abbrev rawMkLift1 {a b : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] b) :
    Comp pqAtomicOps pqPrfMkIface [embedTy a] (embedTy b) :=
  mapComp tlPrfMk c

abbrev rawMkPrimLift1 {a b : PT}
    (c : Comp pqxdhOps pqPrimIface [a] b) :
    Comp pqAtomicOps pqPrfMkIface [embedTy a] (embedTy b) :=
  embedPrim msgKeyPrfOracle (rawPrimLift1 c)

section FastRecEval

private theorem opt_bind_congr {α β : Type} {x y : Option α} {f g : α → Option β}
    (hxy : x = y) (hfg : ∀ a, f a = g a) : (x >>= f) = (y >>= g) := by
  rw [hxy]; cases y with | none => rfl | some a => exact hfg a

private theorem opt_bind_congr_map {α α' β γ : Type}
    {x : Option (α' × WorkP × List FuelTag)} {y : Option (α × WorkP × List FuelTag)}
    {f : α → α'} {g : α' × WorkP × List FuelTag → Option (β × WorkP × List FuelTag)}
    {h : α × WorkP × List FuelTag → Option (γ × WorkP × List FuelTag)} {k : γ → β}
    (hxy : x = y.map (fun (r : _ × WorkP × List FuelTag) => (f r.1, r.2)))
    (hgh : ∀ a w ts, g (f a, w, ts) = (h (a, w, ts)).map (fun (r : _ × WorkP × List FuelTag) => (k r.1, r.2))) :
    (x >>= g) = (y >>= h).map (fun (r : _ × WorkP × List FuelTag) => (k r.1, r.2)) := by
  rw [hxy]; rcases y with _ | ⟨a, w, ts⟩
  · rfl
  · exact hgh a w ts

private theorem opt_bind_congr_pop {α β γ : Type}
    {x : Option α} {g : α → Option (β × WorkP × List FuelTag)}
    {h : α → Option (γ × WorkP × List FuelTag)} {k : γ → β}
    (hgh : ∀ a, g a = (h a).map (fun (r : _ × WorkP × List FuelTag) => (k r.1, r.2))) :
    (x >>= g) = (x >>= h).map (fun (r : _ × WorkP × List FuelTag) => (k r.1, r.2)) := by
  cases x with | none => rfl | some a => exact hgh a

private theorem ite_congr_eq {α : Type} (c : Bool) {a1 a2 b1 b2 : α} (ht : a1 = a2) (hf : b1 = b2) :
    (if c = true then a1 else b1) = (if c = true then a2 else b2) := by
  cases c <;> assumption

private theorem op_step_eq {α β : Type} (f : α → Option (β × WorkP))
    (g : α → α) (h : β → β) (hg : ∀ a, g a = a) (hh : ∀ b, h b = b)
    (sa : α) (wa : WorkP) (ts1 : List FuelTag) :
    ((f (g sa)).bind fun r => some (r.1, wa.add r.2, ts1)) =
    ((f sa).bind fun r => some (r.1, wa.add r.2, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (h r.1, r.2)) := by
  rw [hg sa]; cases f sa with
  | none => rfl
  | some r => simp only [Option.bind, Option.map, hh]

-- Atomic `@Ty.rec` / `@Expr.rec` / `@Comp.rec` evaluators
private noncomputable def rBot (t : Ty pqAtomicSig) : RShp t :=
  @Ty.rec pqAtomicSig RShp (fun b => PqAuthRegimeDomain.BaseShp.bot b) () BoolAbs.bot (NatB.const 0)
    (fun _ r => (OptTag.bot, r)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2)) (fun _ r => (NatB.const 0, r)) (fun _ r => r) t

private noncomputable def rJoin (t : Ty pqAtomicSig) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t) (fun b => PqAuthRegimeDomain.BaseShp.join b)
    (fun _ _ => ()) BoolAbs.join NatB.join
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (NatB.join a.1 b.1, r a.2 b.2)) (fun _ r => r) t

private noncomputable def rLe (t : Ty pqAtomicSig) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool) (fun b => PqAuthRegimeDomain.BaseShp.le b)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.le
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.le a.1 b.1 && r a.2 b.2) (fun _ r => r) t

private noncomputable def rLeStep (t : Ty pqAtomicSig) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool) (fun b => PqAuthRegimeDomain.BaseShp.le b)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.leStep
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.leStep a.1 b.1 && r a.2 b.2) (fun _ r => r) t

private noncomputable def rBumpI (d : ℕ) (t : Ty pqAtomicSig) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t) (fun _ => id) id id (NatB.bumpI d)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (NatB.bumpI d a.1, r a.2))
    (fun _ r => r) t

private noncomputable def rBumpDiff (t : Ty pqAtomicSig) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t) (fun _ _ a => a)
    (fun _ _ => ()) (fun _ b => b) NatB.bumpDiff
    (fun _ r s a => (a.1, r s.2 a.2)) (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (NatB.bumpDiff s.1 a.1, r s.2 a.2)) (fun _ r => r) t

private noncomputable def rCollapseI (tag : FuelTag) (t : Ty pqAtomicSig) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t) (fun _ => id) id id (FuelTag.collapseI tag)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (FuelTag.collapseI tag a.1, r a.2))
    (fun _ r => r) t

private noncomputable def rEnvGet {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ε : REnv Γ) (v : Var Γ t) : RShp t :=
  @Var.rec pqAtomicSig (fun Γ t _ => REnv Γ → RShp t)
    (fun {_ _} ε => match ε with | .cons a _ => a)
    (fun {_ _ _} _ ih ε => match ε with | .cons _ ε' => ih ε') Γ t v ε

private noncomputable def rEnvNoI {Γ : List (Ty pqAtomicSig)} (ε : REnv Γ) : Bool :=
  @REnv.rec (fun _ _ => Bool) true
    (fun {t _} a _ ih => rLe t a (rCollapseI (.const 0) t a) && ih) Γ ε

private theorem rBot_eq (t : Ty pqAtomicSig) : RShp.bot t = rBot t := by
  induction t <;> simp [RShp.bot, rBot, *]
private theorem rJoin_eq (t : Ty pqAtomicSig) (a b : RShp t) : RShp.join t a b = rJoin t a b := by
  induction t <;> simp [RShp.join, rJoin, *]
private theorem rLe_eq (t : Ty pqAtomicSig) (a b : RShp t) : RShp.le t a b = rLe t a b := by
  induction t <;> simp [RShp.le, rLe, *]
private theorem rLeStep_eq (t : Ty pqAtomicSig) (a b : RShp t) :
    RShp.leStep t a b = rLeStep t a b := by
  induction t <;> simp [RShp.leStep, rLeStep, *]
private theorem rBumpI_eq (d : ℕ) (t : Ty pqAtomicSig) (a : RShp t) :
    RShp.bumpI d t a = rBumpI d t a := by
  induction t <;> simp [RShp.bumpI, rBumpI, *]
private theorem rBumpDiff_eq (t : Ty pqAtomicSig) (s a : RShp t) :
    RShp.bumpDiff t s a = rBumpDiff t s a := by
  induction t <;> simp [RShp.bumpDiff, rBumpDiff, *]
private theorem rCollapseI_eq (tag : FuelTag) (t : Ty pqAtomicSig) (a : RShp t) :
    RShp.collapseI tag t a = rCollapseI tag t a := by
  induction t <;> simp [RShp.collapseI, rCollapseI, *]
private theorem rEnvGet_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ε : REnv Γ) (v : Var Γ t) : ε.get v = rEnvGet ε v := by
  induction v with
  | zero => cases ε; rfl
  | succ _ ih => cases ε; exact ih _
private theorem rEnvNoI_eq {Γ : List (Ty pqAtomicSig)} (ε : REnv Γ) : ε.noI = rEnvNoI ε := by
  induction ε <;> simp [REnv.noI, rEnvNoI, rLe_eq, rCollapseI_eq, *]

private noncomputable def evalExprRec (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Expr.rec pqAtomicSig pqAtomicOps
    (fun Γ t _ => List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun v ts ε => some (rEnvGet ε v, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ => some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN, WorkP.zero, ts))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε
      let s := sa.add sb; if s.fitsOk then some (s, wa.add wb, ts2) else none)
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (sa, wa.add wb, ts2))
    (fun _ _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let s := sa.smul 1024; if s.fitsOk then some (s, wa, ts1) else none)
    (fun _ _ fa ts ε => fa ts ε) (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (BoolAbs.not sa, wa, ts1))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε; some (BoolAbs.and sa sb, wa.add wb, ts2))
    (fun {_ t} _ _ _ fc fa fb ts ε => do
      let (sc, wc, ts1) ← fc ts ε; let (sa, wa, ts2) ← fa ts1 ε; let (sb, wb, ts3) ← fb ts2 ε
      match sc with
      | BoolAbs.bot => some (rBot t, wc, ts3)
      | _ => some (rJoin t sa sb, wc.add (wa.join wb), ts3))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε; some ((sa, sb), wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.1, wa, ts1))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.2, wa, ts1))
    (fun {_ _ b} _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inl, sa, rBot b), wa, ts1))
    (fun {_ a _} _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inr, rBot a, sa), wa, ts1))
    (fun {_ a} ts _ => some ((OptTag.none, rBot a), WorkP.zero, ts))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((OptTag.some, sa), wa, ts1))
    (fun {_ _ t} _ _ _ fe fn fs ts ε => do
      let ((tg, ae), we, ts1) ← fe ts ε; let (sn, wn, ts2) ← fn ts1 ε; let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (rBot t, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (rJoin t sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ t} _ _ _ fe fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← fe ts ε; let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (rBot t, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (rJoin t sl sr, we.add (wl.join wr), ts3))
    (fun _ _ fa fb ts ε => do let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 (.cons sa ε); some (sb, wa.add wb, ts2))
    (fun o _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; let (s', wo) ← PqAuthRegimeDomain.pqOpEval o sa; some (s', wa.add wo, ts1))
    (fun {_ a} ts _ => some ((NatB.const 0, rBot a), WorkP.zero, ts))
    (fun {_ a} _ _ fx fl ts ε => do
      let (sx, wx, ts1) ← fx ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', rJoin a sx sl), wx.add wl, ts2) else none)
    (fun _ fl ts ε => do let ((ll, _), wl, ts1) ← fl ts ε; some (ll, wl, ts1))
    (fun _ _ fn fl ts ε => do
      let (_, wn, ts1) ← fn ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε
      some ((ll, sl), wn.add wl, ts2))
    (fun {_ a} _ _ _ fa fb ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sa), wa, ts1) ← fa ts0 ε; let ((_, sb), wb, ts2) ← fb ts1 ε
      some ((tg.toNatB, rJoin a sa sb), wa.add wb, ts2))
    (fun _ _ _ fl fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
    (fun _ _ _ fl fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
    (fun _ _ _ fl ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← fl ts0 ε; let (sf, wf, ts2) ← ff ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
    (fun {_ _ b} _ _ _ _ fl fz ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (sz, wz, ts2) ← fz ts1 ε
      let (sf1, wf1, ts3) ← ff ts2 (.cons sl (.cons sz ε))
      if rLe b sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := rJoin b sz sf1
        let (sf2, wf2, _) ← ff ts2 (.cons sl (.cons inv0 ε))
        if rLe b sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if rEnvNoI (.cons sl ε) then
          let invI := rBumpDiff b sf2 inv0
          let (sf3, wf3, _) ← ff ts2 (.cons sl (.cons invI ε))
          if rLeStep b sf3 invI then
            let wt ← WorkP.mulTag tg wf3; some (rCollapseI tg b invI, (wl.add wz).add wt, ts3)
          else none
        else none)
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => do let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; some (sm, wm.add wi, ts2))
    (fun {_ t} _ _ _ fm fi fv ts ε => do
      let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; let (sv, wv, ts3) ← fv ts2 ε
      some (rJoin t sm sv, (wm.add wi).add wv, ts3))
    Γ t e

private noncomputable abbrev evalExprRecF (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ts : List FuelTag) (ε : REnv Γ) (e : Expr pqAtomicOps Γ t) :=
  evalExprRec litNat e ts ε

private theorem evalExprRec_op (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    (o : pqAtomicOps.Op) (a : Expr pqAtomicOps Γ (pqAtomicOps.dom o)) (ts : List FuelTag) (ε : REnv Γ) :
    evalExprRecF litNat ts ε (.op o a) =
      (do let (sa, wa, ts1) ← evalExprRecF litNat ts ε a
          let (s', wo) ← PqAuthRegimeDomain.pqOpEval o sa
          some (s', wa.add wo, ts1)) := rfl

private theorem evalExprR_eq_rec (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    PqAuthRegimeExpr.evalExprR litNat ts ε e = evalExprRec litNat e ts ε := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (rEnvGet_eq ε v)
  | unit | bool _ | nat _ => rfl
  | none => exact congrArg (fun x => some ((OptTag.none, x), WorkP.zero, ts)) (rBot_eq _)
  | nil => exact congrArg (fun x => some ((NatB.const 0, x), WorkP.zero, ts)) (rBot_eq _)
  | divK _ _ iha | modK _ _ iha | tconst _ iha => exact iha ts ε
  | add _ _ iha ihb => exact opt_bind_congr (iha ts ε) fun ⟨_, _, ts1⟩ => opt_bind_congr (ihb ts1 ε) fun _ => rfl
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact opt_bind_congr (iha ts ε) fun ⟨_, _, ts1⟩ => opt_bind_congr (ihb ts1 ε) fun _ => rfl
  | mulK _ _ iha | not _ iha | fst _ iha | snd _ iha | some _ iha | op _ _ iha | len _ iha =>
      exact opt_bind_congr (iha ts ε) fun _ => rfl
  | inl _ iha => exact opt_bind_congr (iha ts ε) fun ⟨sa, wa, ts1⟩ => congrArg (fun x => some ((SumTag.inl, sa, x), wa, ts1)) (rBot_eq _)
  | inr _ iha => exact opt_bind_congr (iha ts ε) fun ⟨sa, wa, ts1⟩ => congrArg (fun x => some ((SumTag.inr, x, sa), wa, ts1)) (rBot_eq _)
  | letE _ _ iha ihb => exact opt_bind_congr (iha ts ε) fun ⟨sa, _, ts1⟩ => opt_bind_congr (ihb ts1 (.cons sa ε)) fun _ => rfl
  | ite _ _ _ ihc iha ihb =>
      exact opt_bind_congr (ihc ts ε) fun ⟨sc, _, ts1⟩ =>
        opt_bind_congr (iha ts1 ε) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihb ts2 ε) fun ⟨_, _, _⟩ => by dsimp only; cases sc <;> simp only [rBot_eq, rJoin_eq]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact opt_bind_congr (ihe ts ε) fun ⟨⟨tg, ae⟩, _, ts1⟩ =>
        opt_bind_congr (ihn ts1 ε) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihs ts2 (.cons ae ε)) fun ⟨_, _, _⟩ => by dsimp only; cases tg <;> simp only [rBot_eq, rJoin_eq]
  | caseSum _ _ _ ihe ihl ihr =>
      exact opt_bind_congr (ihe ts ε) fun ⟨⟨tg, al, ar⟩, _, ts1⟩ =>
        opt_bind_congr (ihl ts1 (.cons al ε)) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihr ts2 (.cons ar ε)) fun ⟨_, _, _⟩ => by dsimp only; cases tg <;> simp only [rBot_eq, rJoin_eq]
  | cons _ _ ihx ihl =>
      exact opt_bind_congr (ihx ts ε) fun ⟨sx, _, ts1⟩ =>
        opt_bind_congr (ihl ts1 ε) fun ⟨⟨ll, sl⟩, _, _⟩ => by dsimp only; simp only [rJoin_eq]
  | appendL _ _ _ iha ihb =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (iha ts0 ε) fun ⟨_, _, ts1⟩ =>
          opt_bind_congr (ihb ts1 ε) fun ⟨_, _, _⟩ => by dsimp only; simp only [rJoin_eq]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (ihl ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (ihp ts1 (.cons sl ε)) fun _ => rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      exact opt_bind_congr rfl fun ⟨tg, ts0⟩ =>
        opt_bind_congr (ihl ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (ihz ts1 ε) fun ⟨sz, _, ts2⟩ =>
            opt_bind_congr (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, _, _⟩ => by
              dsimp only; simp only [rLe_eq, rJoin_eq, rEnvNoI_eq, rBumpDiff_eq, rLeStep_eq, rCollapseI_eq]
              split
              · rfl
              · exact opt_bind_congr (ihf ts2 (.cons sl (.cons (rJoin _ sz sf1) ε))) fun ⟨sf2, _, _⟩ => by
                  dsimp only; split
                  · rfl
                  · split
                    · exact opt_bind_congr (ihf ts2 (.cons sl (.cons (rBumpDiff _ sf2 (rJoin _ sz sf1)) ε))) fun _ => rfl
                    · rfl
  | tset _ _ _ ihm ihi ihv =>
      exact opt_bind_congr (ihm ts ε) fun ⟨sm, wm, ts1⟩ =>
        opt_bind_congr (ihi ts1 ε) fun ⟨_, wi, ts2⟩ =>
          opt_bind_congr (ihv ts2 ε) fun ⟨sv, wv, ts3⟩ =>
            congrArg (fun y => some (y, (wm.add wi).add wv, ts3)) (rJoin_eq _ sm sv)

private noncomputable def evalCompRec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I
    (fun Γ t _ => List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun e ts ε => evalExprRec litNat e ts ε)
    (fun _ _ fc fk ts ε => do
      let (sc, wc, ts1) ← fc ts ε; let (sk, wk, ts2) ← fk ts1 (.cons sc ε); some (sk, wc.add wk, ts2))
    (fun {_ t} b _ _ fc fd ts ε => do
      let (sb, wb, ts1) ← evalExprRec litNat b ts ε; let (sc, wc, ts2) ← fc ts1 ε; let (sd, wd, ts3) ← fd ts2 ε
      match sb with
      | BoolAbs.bot => some (rBot t, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3) | BoolAbs.top => some (rJoin t sc sd, wb.add (wc.join wd), ts3))
    (fun {_ _ t} e _ _ fn fs ts ε => do
      let ((tg, ae), we, ts1) ← evalExprRec litNat e ts ε; let (sn, wn, ts2) ← fn ts1 ε
      let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (rBot t, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (rJoin t sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ t} e _ _ fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← evalExprRec litNat e ts ε
      let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (rBot t, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (rJoin t sl sr, we.add (wl.join wr), ts3))
    (fun s e ts ε => do
      let (se, we, ts1) ← evalExprRec litNat e ts ε; let (so, ws) ← H.smpEval s se; some (so, we.add ws, ts1))
    (fun g e ts ε => do
      let (se, we, ts1) ← evalExprRec litNat e ts ε; let (so, wq) ← H.qryEval g se; some (so, we.add wq, ts1))
    (fun {_ t} _ e _ fb ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let (se, we, ts1) ← evalExprRec litNat e ts0 ε
      let (sb1, wb1, ts2) ← fb ts1 (.cons se ε)
      if rLe t sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := rJoin t se sb1
        let (sb2, wb2, _) ← fb ts1 (.cons inv0 ε)
        if rLe t sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if rEnvNoI ε then
          let invI := rBumpI 2 t inv0
          let (sb3, wb3, _) ← fb ts1 (.cons invI ε)
          if rLeStep t sb3 invI then let wt ← WorkP.mulTag tg wb3; some (rCollapseI tg t invI, we.add wt, ts2)
          else none
        else none)
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
    (fun _ l _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (sf, wf, ts2) ← ff ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
    (fun {_ a} _ l _ mk fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let (sm, wm, ts3) ← evalExprRec litNat mk ts2 (.cons sl ε)
      if rLe a sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := rJoin a sl sm
        let (_, wp2, _) ← fp ts1 (.cons sj ε)
        let (sm2, wm2, _) ← evalExprRec litNat mk ts2 (.cons sj ε)
        if rLe a sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
        else none)
    (fun {_ _ u} _ l z _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (sz, wz, ts2) ← evalExprRec litNat z ts1 ε
      let (sf1, wf1, ts3) ← ff ts2 (.cons sl (.cons sz ε))
      if rLe u sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := rJoin u sz sf1
        let (sf2, wf2, _) ← ff ts2 (.cons sl (.cons inv0 ε))
        if rLe u sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if rEnvNoI (.cons sl ε) then
          let invI := rBumpI 2 u inv0
          let (sf3, wf3, _) ← ff ts2 (.cons sl (.cons invI ε))
          if rLeStep u sf3 invI then
            let wt ← WorkP.mulTag tg wf3; some (rCollapseI tg u invI, (wl.add wz).add wt, ts3)
          else none
        else none)
    Γ t c

private noncomputable abbrev evalCompRecF {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ts : List FuelTag) (ε : REnv Γ) (c : Comp pqAtomicOps I Γ t) :=
  evalCompRec I H litNat c ts ε

private theorem evalCompRec_query {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)) (ts : List FuelTag) (ε : REnv Γ) :
    evalCompRecF I H litNat ts ε (.query g e) =
      (do let (se, we, ts1) ← evalExprRecF litNat ts ε e
          let (so, wq) ← H.qryEval g se
          some (so, we.add wq, ts1)) := rfl

private theorem evalCompR_eq_rec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    evalCompR I H litNat ts ε c = evalCompRec I H litNat c ts ε := by
  induction c generalizing ts with
  | ret e => exact evalExprR_eq_rec litNat e ts ε
  | sample _ e => exact opt_bind_congr (evalExprR_eq_rec litNat e ts ε) fun _ => rfl
  | query _ e => exact opt_bind_congr (evalExprR_eq_rec litNat e ts ε) fun _ => rfl
  | bind _ _ ihc ihk => exact opt_bind_congr (ihc ts ε) fun ⟨sc, _, ts1⟩ => opt_bind_congr (ihk ts1 (.cons sc ε)) fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact opt_bind_congr (evalExprR_eq_rec litNat b ts ε) fun ⟨sb, _, ts1⟩ =>
        opt_bind_congr (ihc ts1 ε) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihd ts2 ε) fun _ => by cases sb <;> simp only [rBot_eq, rJoin_eq]
  | caseOpt e _ _ ihn ihs =>
      exact opt_bind_congr (evalExprR_eq_rec litNat e ts ε) fun ⟨⟨tg, ae⟩, _, ts1⟩ =>
        opt_bind_congr (ihn ts1 ε) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihs ts2 (.cons ae ε)) fun _ => by cases tg <;> simp only [rBot_eq, rJoin_eq]
  | caseSum e _ _ ihl ihr =>
      exact opt_bind_congr (evalExprR_eq_rec litNat e ts ε) fun ⟨⟨tg, al, ar⟩, _, ts1⟩ =>
        opt_bind_congr (ihl ts1 (.cons al ε)) fun ⟨_, _, ts2⟩ =>
          opt_bind_congr (ihr ts2 (.cons ar ε)) fun _ => by cases tg <;> simp only [rBot_eq, rJoin_eq]
  | iter _ e _ ihb =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (evalExprR_eq_rec litNat e ts0 ε) fun ⟨se, _, ts1⟩ =>
          opt_bind_congr (ihb ts1 (.cons se ε)) fun ⟨sb1, _, _⟩ => by
            simp only [rLe_eq, rJoin_eq, rEnvNoI_eq, rBumpI_eq, rLeStep_eq, rCollapseI_eq]
            split
            · rfl
            · exact opt_bind_congr (ihb ts1 (.cons (rJoin _ se sb1) ε)) fun _ => by
                split
                · rfl
                · split
                  · exact opt_bind_congr (ihb ts1 (.cons (rBumpI 2 _ (rJoin _ se sb1)) ε)) fun _ => rfl
                  · rfl
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (evalExprR_eq_rec litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (ihp ts1 (.cons sl ε)) fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (evalExprR_eq_rec litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (ihp ts1 (.cons sl ε)) fun ⟨_, _, ts2⟩ =>
            opt_bind_congr (evalExprR_eq_rec litNat mk ts2 (.cons sl ε)) fun ⟨sm, _, _⟩ => by
              simp only [rLe_eq, rJoin_eq]
              split
              · rfl
              · exact opt_bind_congr (ihp ts1 (.cons (rJoin _ sl sm) ε)) fun _ =>
                  opt_bind_congr (evalExprR_eq_rec litNat mk ts2 (.cons (rJoin _ sl sm) ε)) fun _ => rfl
  | foldM _ l z _ ihf =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr (evalExprR_eq_rec litNat l ts0 ε) fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (evalExprR_eq_rec litNat z ts1 ε) fun ⟨sz, _, ts2⟩ =>
            opt_bind_congr (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, _, _⟩ => by
              simp only [rLe_eq, rJoin_eq, rEnvNoI_eq, rBumpI_eq, rLeStep_eq, rCollapseI_eq]
              split
              · rfl
              · exact opt_bind_congr (ihf ts2 (.cons sl (.cons (rJoin _ sz sf1) ε))) fun _ => by
                  split
                  · rfl
                  · split
                    · exact opt_bind_congr (ihf ts2 (.cons sl (.cons (rBumpI 2 _ (rJoin _ sz sf1)) ε))) fun _ => rfl
                    · rfl

private def primHooksOfMk (H : RIfHooks pqPrfMkIface) : RIfHooks pqAuthPrimIface :=
  ⟨H.smpEval, fun t a => H.qryEval (.inl t) a⟩

private theorem evalCompRec_embedPrim (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    evalCompRec pqPrfMkIface H litNat (embedPrim msgKeyPrfOracle c) ts ε =
      evalCompRec pqAuthPrimIface (primHooksOfMk H) litNat c ts ε := by
  induction c generalizing ts with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ihc ihk => exact opt_bind_congr (ihc ts ε) fun ⟨sc, _, ts1⟩ => opt_bind_congr (ihk ts1 (.cons sc ε)) fun _ => rfl
  | ite _ _ _ ihc ihd => exact opt_bind_congr rfl fun ⟨_, _, ts1⟩ => opt_bind_congr (ihc ts1 ε) fun ⟨_, _, ts2⟩ => opt_bind_congr (ihd ts2 ε) fun _ => rfl
  | caseOpt _ _ _ ihn ihs => exact opt_bind_congr rfl fun ⟨⟨_, ae⟩, _, ts1⟩ => opt_bind_congr (ihn ts1 ε) fun ⟨_, _, ts2⟩ => opt_bind_congr (ihs ts2 (.cons ae ε)) fun _ => rfl
  | caseSum _ _ _ ihl ihr => exact opt_bind_congr rfl fun ⟨⟨_, al, ar⟩, _, ts1⟩ => opt_bind_congr (ihl ts1 (.cons al ε)) fun ⟨_, _, ts2⟩ => opt_bind_congr (ihr ts2 (.cons ar ε)) fun _ => rfl
  | iter _ _ _ ihb =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr rfl fun ⟨se, _, ts1⟩ =>
          opt_bind_congr (ihb ts1 (.cons se ε)) fun ⟨sb1, _, _⟩ =>
            ite_congr_eq _ rfl <|
              opt_bind_congr (ihb ts1 (.cons (rJoin _ se sb1) ε)) fun ⟨_, _, _⟩ =>
                ite_congr_eq _ rfl <|
                  ite_congr_eq _
                    (opt_bind_congr (ihb ts1 (.cons (rBumpI 2 _ (rJoin _ se sb1)) ε)) fun _ => rfl) rfl
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr rfl fun ⟨⟨_, sl⟩, _, ts1⟩ => opt_bind_congr (ihp ts1 (.cons sl ε)) fun _ => rfl
  | consumeFirstM _ _ _ _ ihp =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr rfl fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (ihp ts1 (.cons sl ε)) fun ⟨_, _, ts2⟩ =>
            opt_bind_congr rfl fun ⟨sm, _, _⟩ =>
              ite_congr_eq _ rfl <|
                opt_bind_congr (ihp ts1 (.cons (rJoin _ sl sm) ε)) fun _ => rfl
  | foldM _ _ _ _ ihf =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr rfl fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr rfl fun ⟨sz, _, ts2⟩ =>
            opt_bind_congr (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, _, _⟩ =>
              ite_congr_eq _ rfl <|
                opt_bind_congr (ihf ts2 (.cons sl (.cons (rJoin _ sz sf1) ε))) fun ⟨_, _, _⟩ =>
                  ite_congr_eq _ rfl <|
                    ite_congr_eq _
                      (opt_bind_congr (ihf ts2 (.cons sl (.cons (rBumpI 2 _ (rJoin _ sz sf1)) ε))) fun _ => rfl) rfl

private theorem compLitsLeBI_embedPrim (B : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compLitsLeBI pqPrfMkIface rfl B (embedPrim msgKeyPrfOracle c) =
      compLitsLeBI pqAuthPrimIface rfl B c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | _ => simp only [compLitsLeBI, embedPrim, *]

private theorem compQPred_eq_rec {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (P : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    compQPred P c = compQPredRec I P c := by
  induction c <;> simp [compQPred, compQPredRec, *]

-- Legacy `@Expr.rec` / `@Comp.rec` loop caps, lits, shapes, & `evalLegCompRec`
private noncomputable def legExprLoopCaps {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) : List ℕ :=
  @Expr.rec SignalPqxdh.LegacyCosted.pqSig pqxdhOps (fun _ _ _ => List ℕ)
    (fun _ => []) [] (fun _ => []) (fun _ => [])
    (fun _ _ ra rb => ra ++ rb) (fun _ _ ra rb => ra ++ rb)
    (fun _ _ ra => ra) (fun _ _ ra => ra) (fun _ _ ra => ra)
    (fun _ _ ra rb => ra ++ rb) (fun _ _ ra rb => ra ++ rb)
    (fun _ ra => ra) (fun _ _ ra rb => ra ++ rb)
    (fun _ _ _ rc ra rb => rc ++ ra ++ rb)
    (fun _ _ ra rb => ra ++ rb) (fun _ ra => ra) (fun _ ra => ra)
    (fun _ ra => ra) (fun _ ra => ra) [] (fun _ ra => ra)
    (fun _ _ _ re rn rs => re ++ rn ++ rs) (fun _ _ _ re rl rr => re ++ rl ++ rr)
    (fun _ _ ra rb => ra ++ rb) (fun _ _ ra => ra)
    [] (fun _ _ rx rl => rx ++ rl) (fun _ rl => rl) (fun _ _ rn rl => rn ++ rl)
    (fun K _ _ ra rb => K :: (ra ++ rb))
    (fun K _ _ rl rp => K :: (rl ++ rp)) (fun K _ _ rl rp => K :: (rl ++ rp))
    (fun K _ _ rl rf => K :: (rl ++ rf)) (fun K _ _ _ rl rz rf => K :: (rl ++ rz ++ rf))
    (fun _ ra => ra) (fun _ _ rm ri => rm ++ ri) (fun _ _ _ rm ri rv => rm ++ ri ++ rv)
    Γ t e

private theorem exprLoopCaps_mapExpr {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    PqAuthRegimeExpr.exprLoopCaps (mapExpr e) = legExprLoopCaps e := by
  induction e with
  | op o _ iha => rcases o with o | o <;> cases o <;> exact iha
  | _ => simp [mapExpr, PqAuthRegimeExpr.exprLoopCaps, legExprLoopCaps, *]

private noncomputable def legCompLoopCaps {ι : Type} {T : OracleSpec ι}
    (I : Iface SignalPqxdh.LegacyCosted.pqSig T) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps I Γ t) : List ℕ :=
  @Comp.rec SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I (fun _ _ _ => List ℕ)
    (fun e => legExprLoopCaps e)
    (fun _ _ rc rk => rc ++ rk) (fun b _ _ rc rd => legExprLoopCaps b ++ rc ++ rd)
    (fun e _ _ rn rs => legExprLoopCaps e ++ rn ++ rs) (fun e _ _ rl rr => legExprLoopCaps e ++ rl ++ rr)
    (fun _ _ => []) (fun _ e => legExprLoopCaps e)
    (fun K e _ rb => K :: (legExprLoopCaps e ++ rb)) (fun K l _ rp => K :: (legExprLoopCaps l ++ rp))
    (fun K l _ rp => K :: (legExprLoopCaps l ++ rp)) (fun K l _ rf => K :: (legExprLoopCaps l ++ rf))
    (fun K l _ mk rp => K :: (legExprLoopCaps l ++ rp ++ legExprLoopCaps mk))
    (fun K l z _ rf => K :: (legExprLoopCaps l ++ legExprLoopCaps z ++ rf))
    Γ t c

private theorem compLoopCaps_mapComp_tl {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (hS : ∀ {Γ : List PT} (s : I.smp.Samp) (e : Expr pqxdhOps Γ (I.smp.sDom s)),
      compLoopCaps A.toIface (mapComp tl (.sample s e)) = [])
    (hQ : ∀ {Γ} (g : I.Tag) (e : Expr pqxdhOps Γ (I.dom g)),
      compLoopCaps A.toIface (tl.mapQuery g (mapExpr e)) = legExprLoopCaps e)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    compLoopCaps A.toIface (mapComp tl c) = legCompLoopCaps I c := by
  induction c with
  | ret e => exact exprLoopCaps_mapExpr e
  | sample s e => exact hS s e
  | query g e => exact hQ g e
  | bind _ _ ihc ihk => simp only [mapComp, compLoopCaps, legCompLoopCaps, ihc, ihk]
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      simp only [mapComp, compLoopCaps, legCompLoopCaps, exprLoopCaps_mapExpr, ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
      simp only [mapComp, compLoopCaps, legCompLoopCaps, exprLoopCaps_mapExpr, ih]

private theorem compLoopCaps_mapComp_tlAuthPrim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI0 Γ t) :
    compLoopCaps pqAuthPrimIface (mapComp tlAuthPrim c) = legCompLoopCaps primI0 c :=
  compLoopCaps_mapComp_tl tlAuthPrim (fun s _ => by cases s <;> krfl)
    (fun g e => by cases g <;> exact exprLoopCaps_mapExpr e) c

private theorem compLoopCaps_mapComp_tlPrfMk {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps mkI0 Γ t) :
    compLoopCaps pqPrfMkIface (mapComp tlPrfMk c) = legCompLoopCaps mkI0 c :=
  compLoopCaps_mapComp_tl tlPrfMk (fun s _ => by cases s <;> krfl)
    (fun g e => by
      rcases g with t | s
      · cases t <;> exact exprLoopCaps_mapExpr e
      · exact exprLoopCaps_mapExpr e) c

private theorem legCompLoopCaps_liftPrimComp {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI0 Γ t) :
    legCompLoopCaps mkI0 (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
      legCompLoopCaps primI0 c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c k ihc ihk =>
      change legCompLoopCaps mkI0 (liftPrimComp c) ++ legCompLoopCaps mkI0 (liftPrimComp k) =
        legCompLoopCaps primI0 c ++ legCompLoopCaps primI0 k
      rw [ihc, ihk]
  | ite b c d ihc ihd =>
      change legExprLoopCaps b ++ legCompLoopCaps mkI0 (liftPrimComp c) ++ legCompLoopCaps mkI0 (liftPrimComp d) =
        legExprLoopCaps b ++ legCompLoopCaps primI0 c ++ legCompLoopCaps primI0 d
      rw [ihc, ihd]
  | caseOpt e n s ihn ihs =>
      change legExprLoopCaps e ++ legCompLoopCaps mkI0 (liftPrimComp n) ++ legCompLoopCaps mkI0 (liftPrimComp s) =
        legExprLoopCaps e ++ legCompLoopCaps primI0 n ++ legCompLoopCaps primI0 s
      rw [ihn, ihs]
  | caseSum e l r ihl ihr =>
      change legExprLoopCaps e ++ legCompLoopCaps mkI0 (liftPrimComp l) ++ legCompLoopCaps mkI0 (liftPrimComp r) =
        legExprLoopCaps e ++ legCompLoopCaps primI0 l ++ legCompLoopCaps primI0 r
      rw [ihl, ihr]
  | iter K e bd ih | findM K e bd ih | anyM K e bd ih | mapM K e bd ih =>
      change K :: (legExprLoopCaps e ++ legCompLoopCaps mkI0 (liftPrimComp bd)) =
        K :: (legExprLoopCaps e ++ legCompLoopCaps primI0 bd)
      rw [ih]
  | consumeFirstM K l p mk ih =>
      change K :: (legExprLoopCaps l ++ legCompLoopCaps mkI0 (liftPrimComp p) ++ legExprLoopCaps mk) =
        K :: (legExprLoopCaps l ++ legCompLoopCaps primI0 p ++ legExprLoopCaps mk)
      rw [ih]
  | foldM K l z f ih =>
      change K :: (legExprLoopCaps l ++ legExprLoopCaps z ++ legCompLoopCaps mkI0 (liftPrimComp f)) =
        K :: (legExprLoopCaps l ++ legExprLoopCaps z ++ legCompLoopCaps primI0 f)
      rw [ih]

private theorem legCompLoopCaps_bind {Γ : List PT} {a b : PT}
    (c : Comp pqxdhOps mkI0 Γ a) (k : Comp pqxdhOps mkI0 (a :: Γ) b) :
    legCompLoopCaps mkI0 (.bind c k) = legCompLoopCaps mkI0 c ++ legCompLoopCaps mkI0 k := rfl
private theorem legCompLoopCaps_ite {Γ : List PT} {t : PT} (b : Expr pqxdhOps Γ .bool)
    (c d : Comp pqxdhOps mkI0 Γ t) :
    legCompLoopCaps mkI0 (.ite b c d) = legExprLoopCaps b ++ legCompLoopCaps mkI0 c ++ legCompLoopCaps mkI0 d := rfl
private theorem legCompLoopCaps_caseOpt {Γ : List PT} {a t : PT} (e : Expr pqxdhOps Γ (.opt a))
    (n : Comp pqxdhOps mkI0 Γ t) (s : Comp pqxdhOps mkI0 (a :: Γ) t) :
    legCompLoopCaps mkI0 (.caseOpt e n s) = legExprLoopCaps e ++ legCompLoopCaps mkI0 n ++ legCompLoopCaps mkI0 s := rfl
private theorem legCompLoopCaps_caseSum {Γ : List PT} {a b t : PT} (e : Expr pqxdhOps Γ (.sum a b))
    (l : Comp pqxdhOps mkI0 (a :: Γ) t) (r : Comp pqxdhOps mkI0 (b :: Γ) t) :
    legCompLoopCaps mkI0 (.caseSum e l r) = legExprLoopCaps e ++ legCompLoopCaps mkI0 l ++ legCompLoopCaps mkI0 r := rfl

private noncomputable def legExprLitsLeB (B : ℕ) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) : Bool :=
  @Expr.rec SignalPqxdh.LegacyCosted.pqSig pqxdhOps (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun n => decide (n ≤ B))
    (fun _ _ ra rb => ra && rb) (fun _ _ ra rb => ra && rb)
    (fun k _ ra => decide (k ≤ 1024) && ra) (fun k _ ra => decide (k ≤ B) && ra)
    (fun k _ ra => decide (k ≤ B) && ra) (fun _ _ ra rb => ra && rb)
    (fun _ _ ra rb => ra && rb) (fun _ ra => ra) (fun _ _ ra rb => ra && rb)
    (fun _ _ _ rc ra rb => rc && ra && rb) (fun _ _ ra rb => ra && rb)
    (fun _ ra => ra) (fun _ ra => ra) (fun _ ra => ra) (fun _ ra => ra)
    true (fun _ ra => ra) (fun _ _ _ re rn rs => re && rn && rs)
    (fun _ _ _ re rl rr => re && rl && rr) (fun _ _ ra rb => ra && rb)
    (fun _ _ ra => ra) true (fun _ _ rx rl => rx && rl) (fun _ rl => rl)
    (fun _ _ rn rl => rn && rl) (fun _ _ _ ra rb => ra && rb)
    (fun _ _ _ rl rp => rl && rp) (fun _ _ _ rl rp => rl && rp)
    (fun _ _ _ rl rf => rl && rf) (fun _ _ _ _ rl rz rf => rl && rz && rf)
    (fun _ ra => ra) (fun _ _ rm ri => rm && ri) (fun _ _ _ rm ri rv => rm && ri && rv)
    Γ t e

private theorem exprLitsLeB_mapExpr (B : ℕ) {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    PqAuthRegimeArms.exprLitsLeB B (mapExpr e) = legExprLitsLeB B e := by
  induction e with
  | op o _ iha => rcases o with o | o <;> cases o <;> exact iha
  | _ => simp [mapExpr, PqAuthRegimeArms.exprLitsLeB, legExprLitsLeB, *]

private def legSampLitsLeB (B : ℕ) : SignalPqxdh.LegacyCosted.PSamp → Bool
  | .index k => decide (k ≤ B)
  | _ => true

private noncomputable def legCompLitsLeB {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers) (B : ℕ)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) : Bool :=
  @Comp.rec SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I (fun _ _ _ => Bool)
    (fun e => legExprLitsLeB B e)
    (fun _ _ rc rk => rc && rk)
    (fun b _ _ rc rd => legExprLitsLeB B b && rc && rd)
    (fun e _ _ rn rs => legExprLitsLeB B e && rn && rs)
    (fun e _ _ rl rr => legExprLitsLeB B e && rl && rr)
    (fun s _ => legSampLitsLeB B (castLegacySamp hsmp s))
    (fun _ e => legExprLitsLeB B e)
    (fun _ e _ rb => legExprLitsLeB B e && rb) (fun _ l _ rp => legExprLitsLeB B l && rp)
    (fun _ l _ rp => legExprLitsLeB B l && rp) (fun _ l _ rf => legExprLitsLeB B l && rf)
    (fun _ l _ mk rp => legExprLitsLeB B l && rp && legExprLitsLeB B mk)
    (fun _ l z _ rf => legExprLitsLeB B l && legExprLitsLeB B z && rf)
    Γ t c

private theorem compLitsLeBI_mapComp_tl {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (hsmpA : A.toIface.smp = pqAuthPrimIface.smp)
    (hsmpL : I.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    (hS : ∀ {Γ : List PT} (s : I.smp.Samp) (e : Expr pqxdhOps Γ (I.smp.sDom s)) (B : ℕ),
      compLitsLeBI A.toIface hsmpA B (mapComp tl (.sample s e)) =
        legSampLitsLeB B (castLegacySamp hsmpL s))
    (hQ : ∀ {Γ} (g : I.Tag) (e : Expr pqxdhOps Γ (I.dom g)) (B : ℕ),
      compLitsLeBI A.toIface hsmpA B (tl.mapQuery g (mapExpr e)) = legExprLitsLeB B e)
    (B : ℕ) {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    compLitsLeBI A.toIface hsmpA B (mapComp tl c) = legCompLitsLeB hsmpL B c := by
  induction c with
  | ret e => exact exprLitsLeB_mapExpr B e
  | sample s e => exact hS s e B
  | query g e => exact hQ g e B
  | bind _ _ ihc ihk => simp only [mapComp, compLitsLeBI, legCompLitsLeB, ihc, ihk]
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      simp only [mapComp, compLitsLeBI, legCompLitsLeB, exprLitsLeB_mapExpr, ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
      simp only [mapComp, compLitsLeBI, legCompLitsLeB, exprLitsLeB_mapExpr, ih]

private theorem compLitsLeBI_mapComp_tlAuthPrim (B : ℕ) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI0 Γ t) :
    compLitsLeBI pqAuthPrimIface rfl B (mapComp tlAuthPrim c) = legCompLitsLeB rfl B c :=
  compLitsLeBI_mapComp_tl tlAuthPrim rfl rfl
    (fun s _ B => by
      change compLitsLeBI pqAuthPrimIface rfl B (mapSamp aiAuthPrim s) = legSampLitsLeB B s
      cases s <;> simp [mapSamp, aop, compLitsLeBI, PqAuthRegimeArms.exprLitsLeB, legSampLitsLeB, Expr.v0, Expr.v1, Expr.v2])
    (fun g e B => by cases g <;> exact exprLitsLeB_mapExpr B e) B c

private theorem compLitsLeBI_mapComp_tlPrfMk (B : ℕ) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps mkI0 Γ t) :
    compLitsLeBI pqPrfMkIface rfl B (mapComp tlPrfMk c) = legCompLitsLeB rfl B c :=
  compLitsLeBI_mapComp_tl tlPrfMk rfl rfl
    (fun s _ B => by
      change compLitsLeBI pqPrfMkIface rfl B (mapSamp aiPrfMk s) = legSampLitsLeB B s
      cases s <;> simp [mapSamp, aop, compLitsLeBI, PqAuthRegimeArms.exprLitsLeB, legSampLitsLeB, Expr.v0, Expr.v1, Expr.v2])
    (fun g e B => by rcases g with t | s; (cases t <;> exact exprLitsLeB_mapExpr B e); exact exprLitsLeB_mapExpr B e) B c

private theorem legCompLitsLeB_liftPrimComp (B : ℕ) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI0 Γ t) :
    legCompLitsLeB rfl B (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) =
      legCompLitsLeB rfl B c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c k ihc ihk =>
      change (legCompLitsLeB rfl B (liftPrimComp c) && legCompLitsLeB rfl B (liftPrimComp k)) =
        (legCompLitsLeB rfl B c && legCompLitsLeB rfl B k)
      rw [ihc, ihk]
  | ite b c d ihc ihd =>
      change (legExprLitsLeB B b && legCompLitsLeB rfl B (liftPrimComp c) && legCompLitsLeB rfl B (liftPrimComp d)) =
        (legExprLitsLeB B b && legCompLitsLeB rfl B c && legCompLitsLeB rfl B d)
      rw [ihc, ihd]
  | caseOpt e n s ihn ihs =>
      change (legExprLitsLeB B e && legCompLitsLeB rfl B (liftPrimComp n) && legCompLitsLeB rfl B (liftPrimComp s)) =
        (legExprLitsLeB B e && legCompLitsLeB rfl B n && legCompLitsLeB rfl B s)
      rw [ihn, ihs]
  | caseSum e l r ihl ihr =>
      change (legExprLitsLeB B e && legCompLitsLeB rfl B (liftPrimComp l) && legCompLitsLeB rfl B (liftPrimComp r)) =
        (legExprLitsLeB B e && legCompLitsLeB rfl B l && legCompLitsLeB rfl B r)
      rw [ihl, ihr]
  | iter _ e bd ih | findM _ e bd ih | anyM _ e bd ih | mapM _ e bd ih =>
      change (legExprLitsLeB B e && legCompLitsLeB rfl B (liftPrimComp bd)) =
        (legExprLitsLeB B e && legCompLitsLeB rfl B bd)
      rw [ih]
  | consumeFirstM _ l p mk ih =>
      change (legExprLitsLeB B l && legCompLitsLeB rfl B (liftPrimComp p) && legExprLitsLeB B mk) =
        (legExprLitsLeB B l && legCompLitsLeB rfl B p && legExprLitsLeB B mk)
      rw [ih]
  | foldM _ l z f ih =>
      change (legExprLitsLeB B l && legExprLitsLeB B z && legCompLitsLeB rfl B (liftPrimComp f)) =
        (legExprLitsLeB B l && legExprLitsLeB B z && legCompLitsLeB rfl B f)
      rw [ih]

private theorem legCompLitsLeB_bind (B : ℕ) {Γ : List PT} {a b : PT}
    (c : Comp pqxdhOps mkI0 Γ a) (k : Comp pqxdhOps mkI0 (a :: Γ) b) :
    legCompLitsLeB rfl B (.bind c k) = (legCompLitsLeB rfl B c && legCompLitsLeB rfl B k) := rfl
private theorem legCompLitsLeB_ite (B : ℕ) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps mkI0 Γ t) :
    legCompLitsLeB rfl B (.ite e c d) = (legExprLitsLeB B e && legCompLitsLeB rfl B c && legCompLitsLeB rfl B d) := rfl
private theorem legCompLitsLeB_caseOpt (B : ℕ) {Γ : List PT} {a t : PT}
    (e : Expr pqxdhOps Γ (.opt a)) (n : Comp pqxdhOps mkI0 Γ t) (s : Comp pqxdhOps mkI0 (a :: Γ) t) :
    legCompLitsLeB rfl B (.caseOpt e n s) = (legExprLitsLeB B e && legCompLitsLeB rfl B n && legCompLitsLeB rfl B s) := rfl
private theorem legCompLitsLeB_caseSum (B : ℕ) {Γ : List PT} {a b t : PT}
    (e : Expr pqxdhOps Γ (.sum a b)) (l : Comp pqxdhOps mkI0 (a :: Γ) t) (r : Comp pqxdhOps mkI0 (b :: Γ) t) :
    legCompLitsLeB rfl B (.caseSum e l r) = (legExprLitsLeB B e && legCompLitsLeB rfl B l && legCompLitsLeB rfl B r) := rfl

@[reducible] private noncomputable def LShp (t : PT) : Type :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun _ => Type)
    (fun s => match s with | .bytes _ => LinB | .u32 => Unit)
    Unit BoolAbs NatB (fun _ r => OptTag × r) (fun _ _ r1 r2 => r1 × r2)
    (fun _ _ r1 r2 => SumTag × r1 × r2) (fun _ r => NatB × r) (fun _ r => r) t

private noncomputable def lToR (t : PT) : LShp t → RShp (embedTy t) :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → RShp (embedTy t))
    (fun s => match s with | .bytes _ => id | .u32 => id) id id id
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (a.1, r a.2)) (fun _ r => r) t

private noncomputable def lOfR (t : PT) : RShp (embedTy t) → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => RShp (embedTy t) → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id id
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (a.1, r a.2)) (fun _ r => r) t

private noncomputable def lBot (t : PT) : LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig LShp
    (fun s => match s with | .bytes _ => LinB.const 0 | .u32 => ()) () BoolAbs.bot (NatB.const 0)
    (fun _ r => (OptTag.bot, r)) (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2)) (fun _ r => (NatB.const 0, r)) (fun _ r => r) t

private noncomputable def lJoin (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => LinB.join | .u32 => fun _ _ => ())
    (fun _ _ => ()) BoolAbs.join NatB.join
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (NatB.join a.1 b.1, r a.2 b.2)) (fun _ r => r) t

private noncomputable def lLe (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => LinB.le | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.le
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.le a.1 b.1 && r a.2 b.2) (fun _ r => r) t

private noncomputable def lLeStep (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => LinB.le | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.leStep
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.leStep a.1 b.1 && r a.2 b.2) (fun _ r => r) t

private noncomputable def lBumpI (d : ℕ) (t : PT) : LShp t → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id (NatB.bumpI d)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (NatB.bumpI d a.1, r a.2))
    (fun _ r => r) t

private noncomputable def lBumpDiff (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => fun _ a => a | .u32 => fun _ _ => ())
    (fun _ _ => ()) (fun _ b => b) NatB.bumpDiff
    (fun _ r s a => (a.1, r s.2 a.2)) (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (NatB.bumpDiff s.1 a.1, r s.2 a.2)) (fun _ r => r) t

private noncomputable def lCollapseI (tag : FuelTag) (t : PT) : LShp t → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id) id id (FuelTag.collapseI tag)
    (fun _ r a => (a.1, r a.2)) (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2)) (fun _ r a => (FuelTag.collapseI tag a.1, r a.2))
    (fun _ r => r) t

private theorem lToR_ofR (t : PT) (x : RShp (embedTy t)) : lToR t (lOfR t x) = x := by
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih x.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 x.1) (ih2 x.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 x.2.1) (ih2 x.2.2))
  | list _ ih => exact Prod.ext rfl (ih x.2)
  | tbl _ ih => exact ih x

private theorem lToR_bot (t : PT) : lToR t (lBot t) = rBot (embedTy t) := by
  rw [← rBot_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl ih
  | prod _ _ ih1 ih2 => exact Prod.ext ih1 ih2
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext ih1 ih2)
  | list _ ih => exact Prod.ext rfl ih
  | tbl _ ih => exact ih

private theorem lToR_join (t : PT) (a b : LShp t) :
    lToR t (lJoin t a b) = rJoin (embedTy t) (lToR t a) (lToR t b) := by
  rw [← rJoin_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private theorem lLe_toR (t : PT) (a b : LShp t) :
    rLe (embedTy t) (lToR t a) (lToR t b) = lLe t a b := by
  rw [← rLe_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact congrArg (PqAuthRegimeDomain.optLeB a.1 b.1 && ·) (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 =>
      exact congrArg₂ (· && ·)
        (congrArg (PqAuthRegimeDomain.sumLeB a.1 b.1 && ·) (ih1 a.2.1 b.2.1)) (ih2 a.2.2 b.2.2)
  | list _ ih => exact congrArg (NatB.le a.1 b.1 && ·) (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private theorem lLe_toR_ofR (t : PT) (a : LShp t) (b : RShp (embedTy t)) :
    RShp.le (embedTy t) (lToR t a) b = lLe t a (lOfR t b) := by
  rw [rLe_eq]; conv_lhs => rw [← lToR_ofR t b]
  exact lLe_toR t a (lOfR t b)

private theorem lLeStep_toR (t : PT) (a b : LShp t) :
    rLeStep (embedTy t) (lToR t a) (lToR t b) = lLeStep t a b := by
  rw [← rLeStep_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact congrArg (PqAuthRegimeDomain.optLeB a.1 b.1 && ·) (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 =>
      exact congrArg₂ (· && ·)
        (congrArg (PqAuthRegimeDomain.sumLeB a.1 b.1 && ·) (ih1 a.2.1 b.2.1)) (ih2 a.2.2 b.2.2)
  | list _ ih => exact congrArg (NatB.leStep a.1 b.1 && ·) (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private theorem lToR_bumpI (d : ℕ) (t : PT) (a : LShp t) :
    lToR t (lBumpI d t a) = rBumpI d (embedTy t) (lToR t a) := by
  rw [← rBumpI_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private theorem lToR_bumpDiff (t : PT) (s a : LShp t) :
    lToR t (lBumpDiff t s a) = rBumpDiff (embedTy t) (lToR t s) (lToR t a) := by
  rw [← rBumpDiff_eq]; induction t with
  | base s' => cases s' <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1 a.1) (ih2 s.2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1 a.2.1) (ih2 s.2.2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | tbl _ ih => exact ih s a

private theorem lToR_collapseI (tag : FuelTag) (t : PT) (a : LShp t) :
    lToR t (lCollapseI tag t a) = rCollapseI tag (embedTy t) (lToR t a) := by
  rw [← rCollapseI_eq]; induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private inductive LEnv : List PT → Type
  | nil : LEnv []
  | cons {t Γ} : LShp t → LEnv Γ → LEnv (t :: Γ)

private noncomputable def lEnvGet {Γ : List PT} {t : PT} (ε : LEnv Γ) (v : Var Γ t) : LShp t :=
  @Var.rec SignalPqxdh.LegacyCosted.pqSig (fun Γ t _ => LEnv Γ → LShp t)
    (fun {_ _} ε => match ε with | .cons a _ => a)
    (fun {_ _ _} _ ih ε => match ε with | .cons _ ε' => ih ε') Γ t v ε

private noncomputable def lEnvNoI {Γ : List PT} (ε : LEnv Γ) : Bool :=
  @LEnv.rec (fun _ _ => Bool) true
    (fun {t _} a _ ih => lLe t a (lCollapseI (.const 0) t a) && ih) Γ ε

private noncomputable def lEnvToR : ∀ {Γ : List PT}, LEnv Γ → REnv (embedCtx Γ)
  | _, .nil => .nil
  | _, .cons a ε => .cons (lToR _ a) (lEnvToR ε)

private theorem lEnvGet_toR {Γ : List PT} {t : PT} (ε : LEnv Γ) (v : Var Γ t) :
    rEnvGet (lEnvToR ε) (embedVar v) = lToR t (lEnvGet ε v) := by
  rw [← rEnvGet_eq]; induction v with
  | zero => cases ε; rfl
  | succ _ ih => cases ε; exact ih _

private theorem lEnvNoI_toR {Γ : List PT} (ε : LEnv Γ) :
    rEnvNoI (lEnvToR ε) = lEnvNoI ε := by
  rw [← rEnvNoI_eq]; induction ε with
  | nil => rfl
  | cons a ε ih => simp only [lEnvToR, REnv.noI, lEnvNoI, ih, rLe_eq, rCollapseI_eq, ← lToR_collapseI, lLe_toR]

private noncomputable def legOpEval :
    (o : pqxdhOps.Op) → LShp (pqxdhOps.dom o) → Option (LShp (pqxdhOps.cod o) × WorkP)
  | .inl (.lit w v), a => PqAuthRegimeDomain.pqOpEval (.pbytesLit w v) a
  | .inl (.cat m n), a => PqAuthRegimeDomain.pqOpEval (.pbytesCat m n) a
  | .inl (.cons b w), a => PqAuthRegimeDomain.pqOpEval (.pbytesCons b w) a
  | .inl (.widen w d), a => PqAuthRegimeDomain.pqOpEval (.pbytesWiden w d) a
  | .inl (.takeK w k), a => PqAuthRegimeDomain.pqOpEval (.pbytesTakeK w k) a
  | .inl (.take w), a => PqAuthRegimeDomain.pqOpEval (.pbytesTake w) a
  | .inl (.drop w), a => PqAuthRegimeDomain.pqOpEval (.pbytesDrop w) a
  | .inl (.len w), a => PqAuthRegimeDomain.pqOpEval (.pbytesLen w) a
  | .inl (.eq m n), a => PqAuthRegimeDomain.pqOpEval (.pbytesEq m n) a
  | .inl .varint, a => PqAuthRegimeDomain.pqOpEval .pbVarint a
  | .inr (.lit k), a => PqAuthRegimeDomain.pqOpEval (.pu32Lit k) a
  | .inr .ofNat, a => PqAuthRegimeDomain.pqOpEval .pu32OfNat a
  | .inr .toNat, a => PqAuthRegimeDomain.pqOpEval .pu32ToNat a
  | .inr .eq, a => PqAuthRegimeDomain.pqOpEval .pu32Eq a

private noncomputable def evalLegExprRec (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) : List FuelTag → LEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Expr.rec SignalPqxdh.LegacyCosted.pqSig pqxdhOps
    (fun Γ t _ => List FuelTag → LEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun v ts ε => some (lEnvGet ε v, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ => some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN, WorkP.zero, ts))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε
      let s := sa.add sb; if s.fitsOk then some (s, wa.add wb, ts2) else none)
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (sa, wa.add wb, ts2))
    (fun _ _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let s := sa.smul 1024; if s.fitsOk then some (s, wa, ts1) else none)
    (fun _ _ fa ts ε => fa ts ε) (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (BoolAbs.not sa, wa, ts1))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε; some (BoolAbs.and sa sb, wa.add wb, ts2))
    (fun {_ t} _ _ _ fc fa fb ts ε => do
      let (sc, wc, ts1) ← fc ts ε; let (sa, wa, ts2) ← fa ts1 ε; let (sb, wb, ts3) ← fb ts2 ε
      match sc with
      | BoolAbs.bot => some (lBot t, wc, ts3) | _ => some (lJoin t sa sb, wc.add (wa.join wb), ts3))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε; some ((sa, sb), wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.1, wa, ts1))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.2, wa, ts1))
    (fun {_ _ b} _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inl, sa, lBot b), wa, ts1))
    (fun {_ a _} _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inr, lBot a, sa), wa, ts1))
    (fun {_ a} ts _ => some ((OptTag.none, lBot a), WorkP.zero, ts))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((OptTag.some, sa), wa, ts1))
    (fun {_ _ t} _ _ _ fe fn fs ts ε => do
      let ((tg, ae), we, ts1) ← fe ts ε; let (sn, wn, ts2) ← fn ts1 ε; let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (lBot t, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (lJoin t sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ t} _ _ _ fe fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← fe ts ε; let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (lBot t, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (lJoin t sl sr, we.add (wl.join wr), ts3))
    (fun _ _ fa fb ts ε => do let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 (.cons sa ε); some (sb, wa.add wb, ts2))
    (fun o _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; let (s', wo) ← legOpEval o sa; some (s', wa.add wo, ts1))
    (fun {_ a} ts _ => some ((NatB.const 0, lBot a), WorkP.zero, ts))
    (fun {_ a} _ _ fx fl ts ε => do
      let (sx, wx, ts1) ← fx ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', lJoin a sx sl), wx.add wl, ts2) else none)
    (fun _ fl ts ε => do let ((ll, _), wl, ts1) ← fl ts ε; some (ll, wl, ts1))
    (fun _ _ fn fl ts ε => do
      let (_, wn, ts1) ← fn ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε; some ((ll, sl), wn.add wl, ts2))
    (fun {_ a} _ _ _ fa fb ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sa), wa, ts1) ← fa ts0 ε; let ((_, sb), wb, ts2) ← fb ts1 ε
      some ((tg.toNatB, lJoin a sa sb), wa.add wb, ts2))
    (fun _ _ _ fl fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
    (fun _ _ _ fl fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
    (fun _ _ _ fl ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← fl ts0 ε; let (sf, wf, ts2) ← ff ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
    (fun {_ _ b} _ _ _ _ fl fz ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (sz, wz, ts2) ← fz ts1 ε
      let (sf1, wf1, ts3) ← ff ts2 (.cons sl (.cons sz ε))
      if lLe b sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := lJoin b sz sf1
        let (sf2, wf2, _) ← ff ts2 (.cons sl (.cons inv0 ε))
        if lLe b sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if lEnvNoI (.cons sl ε) then
          let invI := lBumpDiff b sf2 inv0
          let (sf3, wf3, _) ← ff ts2 (.cons sl (.cons invI ε))
          if lLeStep b sf3 invI then
            let wt ← WorkP.mulTag tg wf3; some (lCollapseI tg b invI, (wl.add wz).add wt, ts3)
          else none
        else none)
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => do let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; some (sm, wm.add wi, ts2))
    (fun {_ t} _ _ _ fm fi fv ts ε => do
      let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; let (sv, wv, ts3) ← fv ts2 ε
      some (lJoin t sm sv, (wm.add wi).add wv, ts3))
    Γ t e

private theorem evalExprRec_op_step (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    (o : pqAtomicOps.Op) (a : Expr pqAtomicOps Γ (pqAtomicOps.dom o))
    (ts : List FuelTag) (ε : REnv Γ)
    (ra : Option (RShp (pqAtomicOps.dom o) × WorkP × List FuelTag))
    {g : RShp (pqAtomicOps.dom o) → RShp (pqAtomicOps.dom o)}
    {h : RShp (pqAtomicOps.cod o) → RShp (pqAtomicOps.cod o)}
    (hA : evalExprRecF litNat ts ε a = ra.map (fun (r : _ × WorkP × List FuelTag) => (g r.1, r.2)))
    (hg : ∀ x, g x = x) (hh : ∀ y, h y = y) :
    evalExprRecF litNat ts ε (.op o a) =
      (do let (sa, wa, ts1) ← ra
          let (s', wo) ← PqAuthRegimeDomain.pqOpEval o sa
          some (s', wa.add wo, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (h r.1, r.2)) := by
  rw [evalExprRec_op, hA]
  rcases ra with _ | ⟨sa, wa, ts1⟩
  · rfl
  · exact op_step_eq (PqAuthRegimeDomain.pqOpEval o) g h hg hh sa wa ts1

private theorem evalExprRec_mapOpExpr (litNat : Bool) {Γ : List PT}
    (o : pqxdhOps.Op) (a : Expr pqxdhOps Γ (pqxdhOps.dom o)) (ts : List FuelTag) (ε : LEnv Γ)
    (hA : evalExprRecF litNat ts (lEnvToR ε) (mapExpr a) =
      (evalLegExprRec litNat a ts ε).map (fun (r : _ × WorkP × List FuelTag) => (lToR (pqxdhOps.dom o) r.1, r.2))) :
    evalExprRecF litNat ts (lEnvToR ε) (mapOpExpr o (mapExpr a)) =
      (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
          let (s', wo) ← legOpEval o sa
          some (s', wa.add wo, ts1)).map
        (fun (r : _ × WorkP × List FuelTag) => (lToR (pqxdhOps.cod o) r.1, r.2)) := by
  rcases o with o | o
  · cases o with
    | lit w v => refine evalExprRec_op_step litNat (.pbytesLit w v) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | cat m n => refine evalExprRec_op_step litNat (.pbytesCat m n) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | cons b w => refine evalExprRec_op_step litNat (.pbytesCons b w) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | widen w d => refine evalExprRec_op_step litNat (.pbytesWiden w d) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | takeK w k => refine evalExprRec_op_step litNat (.pbytesTakeK w k) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | take w => refine evalExprRec_op_step litNat (.pbytesTake w) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | drop w => refine evalExprRec_op_step litNat (.pbytesDrop w) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | len w => refine evalExprRec_op_step litNat (.pbytesLen w) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | eq m n => refine evalExprRec_op_step litNat (.pbytesEq m n) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | varint => refine evalExprRec_op_step litNat .pbVarint (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
  · cases o with
    | lit k => refine evalExprRec_op_step litNat (.pu32Lit k) (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | ofNat => refine evalExprRec_op_step litNat .pu32OfNat (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | toNat => refine evalExprRec_op_step litNat .pu32ToNat (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)
    | eq => refine evalExprRec_op_step litNat .pu32Eq (mapExpr a) ts (lEnvToR ε) (evalLegExprRec litNat a ts ε) hA ?_ ?_ <;> (intro _; rfl)

private theorem evalExprRec_mapExpr (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) (ts : List FuelTag) (ε : LEnv Γ) :
    evalExprRecF litNat ts (lEnvToR ε) (mapExpr e) =
      (evalLegExprRec litNat e ts ε).map (fun (r : _ × WorkP × List FuelTag) => (lToR t r.1, r.2)) := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (lEnvGet_toR ε v)
  | unit | bool _ | nat _ => rfl
  | none => exact congrArg (fun x => some ((OptTag.none, x), WorkP.zero, ts)) (lToR_bot _).symm
  | nil => exact congrArg (fun x => some ((NatB.const 0, x), WorkP.zero, ts)) (lToR_bot _).symm
  | divK _ _ iha | modK _ _ iha | tconst _ iha => exact iha ts ε
  | op o a iha => exact evalExprRec_mapOpExpr litNat o a ts ε (iha ts ε)
  | add _ _ iha ihb =>
      exact opt_bind_congr_map (iha ts ε) fun sa wa ts1 =>
        opt_bind_congr_map (ihb ts1 ε) fun sb wb ts2 => by
          have hIf : ∀ b : Bool, (if b = true then some (sa.add sb, wa.add wb, ts2) else none) =
              (if b = true then some (sa.add sb, wa.add wb, ts2) else none).map (fun (r : _ × WorkP × List FuelTag) => (lToR .nat r.1, r.2)) :=
            fun b => by cases b <;> rfl
          exact hIf (sa.add sb).fitsOk
  | mulK _ _ iha =>
      exact opt_bind_congr_map (iha ts ε) fun sa wa ts1 => by
        have hIf : ∀ b : Bool, (if b = true then some (sa.smul 1024, wa, ts1) else none) =
            (if b = true then some (sa.smul 1024, wa, ts1) else none).map (fun (r : _ × WorkP × List FuelTag) => (lToR .nat r.1, r.2)) :=
          fun b => by cases b <;> rfl
        exact hIf (sa.smul 1024).fitsOk
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact opt_bind_congr_map (iha ts ε) fun _ _ ts1 => opt_bind_congr_map (ihb ts1 ε) fun _ _ _ => rfl
  | not _ iha | fst _ iha | snd _ iha | some _ iha | len _ iha =>
      exact opt_bind_congr_map (iha ts ε) fun _ _ _ => rfl
  | inl _ iha =>
      exact opt_bind_congr_map (iha ts ε) fun sa wa ts1 =>
        congrArg (fun x => some ((SumTag.inl, lToR _ sa, x), wa, ts1)) (lToR_bot _).symm
  | inr _ iha =>
      exact opt_bind_congr_map (iha ts ε) fun sa wa ts1 =>
        congrArg (fun x => some ((SumTag.inr, x, lToR _ sa), wa, ts1)) (lToR_bot _).symm
  | letE _ _ iha ihb =>
      exact opt_bind_congr_map (iha ts ε) fun sa _ ts1 => opt_bind_congr_map (ihb ts1 (.cons sa ε)) fun _ _ _ => rfl
  | ite _ _ _ ihc iha ihb =>
      exact opt_bind_congr_map (ihc ts ε) fun sc _ ts1 =>
        opt_bind_congr_map (iha ts1 ε) fun _ _ ts2 =>
          opt_bind_congr_map (ihb ts2 ε) fun _ _ _ => by
            dsimp only; rw [show lToR .bool sc = sc from rfl]
            cases sc <;> simp only [Option.map, lToR_bot, lToR_join]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact opt_bind_congr_map (ihe ts ε) fun p _ ts1 => by
        rcases p with ⟨tg, ae⟩; dsimp only
        rw [show lToR (.opt _) (tg, ae) = (tg, lToR _ ae) from rfl]
        exact opt_bind_congr_map (ihn ts1 ε) fun _ _ ts2 =>
          opt_bind_congr_map (ihs ts2 (.cons ae ε)) fun _ _ _ => by
            dsimp only; cases tg <;> simp only [Option.map, lToR_bot, lToR_join]
  | caseSum _ _ _ ihe ihl ihr =>
      exact opt_bind_congr_map (ihe ts ε) fun p _ ts1 => by
        rcases p with ⟨tg, al, ar⟩; dsimp only
        rw [show lToR (.sum _ _) (tg, al, ar) = (tg, lToR _ al, lToR _ ar) from rfl]
        exact opt_bind_congr_map (ihl ts1 (.cons al ε)) fun _ _ ts2 =>
          opt_bind_congr_map (ihr ts2 (.cons ar ε)) fun _ _ _ => by
            dsimp only; cases tg <;> simp only [Option.map, lToR_bot, lToR_join]
  | cons x l ihx ihl =>
      change (do let (sx, wx, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr x)
                 let ((ll, sl), wl, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr l)
                 let ll' := ll.add (NatB.const 1)
                 if ll'.fitsOk then some ((ll', rJoin _ sx sl), wx.add wl, ts2) else none) =
             (do let (sx, wx, ts1) ← evalLegExprRec litNat x ts ε
                 let ((ll, sl), wl, ts2) ← evalLegExprRec litNat l ts1 ε
                 let ll' := ll.add (NatB.const 1)
                 if ll'.fitsOk then some ((ll', lJoin _ sx sl), wx.add wl, ts2) else none).map
               (fun (r : _ × WorkP × List FuelTag) => (lToR (.list _) r.1, r.2))
      exact opt_bind_congr_map (ihx ts ε) fun sx wx ts1 =>
        opt_bind_congr_map (ihl ts1 ε) fun p wl ts2 => by
          rcases p with ⟨ll, sl⟩
          dsimp only
          rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl]
          split
          · exact congrArg (fun y => some ((ll.add (NatB.const 1), y), wx.add wl, ts2)) (lToR_join _ sx sl).symm
          · rfl
  | appendL _ _ _ iha ihb =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (iha ts0 ε) fun ⟨_, sa⟩ wa ts1 =>
        opt_bind_congr_map (ihb ts1 ε) fun ⟨_, sb⟩ wb ts2 =>
          congrArg (fun y => some ((tg.toNatB, y), wa.add wb, ts2)) (lToR_join _ sa sb).symm
  | findB _ _ _ ihl ihp =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (ihl ts0 ε) fun ⟨_, sl⟩ wl ts1 =>
        opt_bind_congr_map (ihp ts1 (.cons sl ε)) fun _ wp ts2 => by dsimp only; cases WorkP.mulTag tg wp <;> rfl
  | anyB _ _ _ ihl ihp =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (ihl ts0 ε) fun ⟨_, sl⟩ wl ts1 =>
        opt_bind_congr_map (ihp ts1 (.cons sl ε)) fun _ wp ts2 => by dsimp only; cases WorkP.mulTag tg wp <;> rfl
  | mapB _ _ _ ihl ihf =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (ihl ts0 ε) fun ⟨_, sl⟩ wl ts1 =>
        opt_bind_congr_map (ihf ts1 (.cons sl ε)) fun _ wf ts2 => by dsimp only; cases WorkP.mulTag tg wf <;> rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (ihl ts0 ε) fun p wl ts1 => by
        rcases p with ⟨ll, sl⟩; dsimp only
        rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl]
        exact opt_bind_congr_map (ihz ts1 ε) fun sz wz ts2 =>
          opt_bind_congr_map (ihf ts2 (.cons sl (.cons sz ε))) fun sf1 wf1 ts3 => by
            dsimp only; rw [lLe_toR]; split
            · cases WorkP.mulTag tg wf1 <;> rfl
            · rw [← lToR_join]
              exact opt_bind_congr_map (ihf ts2 (.cons sl (.cons (lJoin _ sz sf1) ε))) fun sf2 wf2 _ => by
                dsimp only; rw [lLe_toR]; split
                · cases WorkP.mulTag tg wf2 <;> rfl
                · have hnoI : rEnvNoI (.cons (lToR _ sl) (lEnvToR ε)) = lEnvNoI (.cons sl ε) := lEnvNoI_toR (.cons sl ε)
                  rw [hnoI]; split
                  · rw [← lToR_bumpDiff]
                    exact opt_bind_congr_map (ihf ts2 (.cons sl (.cons (lBumpDiff _ sf2 (lJoin _ sz sf1)) ε))) fun sf3 wf3 _ => by
                      dsimp only; rw [lLeStep_toR]; split
                      · cases WorkP.mulTag tg wf3 with
                        | none => rfl
                        | some wt => exact congrArg (fun y => some (y, (wl.add wz).add wt, ts3)) (lToR_collapseI tg _ _).symm
                      · rfl
                  · rfl
  | tset _ _ _ ihm ihi ihv =>
      exact opt_bind_congr_map (ihm ts ε) fun sm wm ts1 =>
        opt_bind_congr_map (ihi ts1 ε) fun _ wi ts2 =>
          opt_bind_congr_map (ihv ts2 ε) fun sv wv ts3 =>
            congrArg (fun y => some (y, (wm.add wi).add wv, ts3)) (lToR_join _ sm sv).symm

private noncomputable def legSmpEval :
    (s : SignalPqxdh.LegacyCosted.PSamp) → Option (LShp s.ty × WorkP)
  | .bool => some (BoolAbs.top, WorkP.const 6)
  | .index _ => some (NatB.ofN, WorkP.const 6)
  | .bytes32 => some (LinB.const 32, WorkP.const 1442)
  | .random64 => some (LinB.const 64, WorkP.const 5382)
  | .drKey96 => some ((LinB.const 32, (LinB.const 32, LinB.const 32)), WorkP.const 4326)
  | .msgKeys80 => some ((LinB.const 32, (LinB.const 32, LinB.const 16)), WorkP.const 60724)

private theorem evalCompR_mapSamp_prim (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (litNat : Bool)
    {Γ : List (Ty pqAtomicSig)} (ts : List FuelTag) (ε : REnv Γ)
    (s : SignalPqxdh.LegacyCosted.PSamp) :
    evalCompRec pqAuthPrimIface H litNat (mapSamp aiAuthPrim s) ts ε =
      (legSmpEval s).map (fun (r : _ × WorkP) => (lToR s.ty r.1, r.2, ts)) := by
  rcases H with ⟨smp, qry⟩; dsimp only at hSmp; subst hSmp
  cases s <;> krfl

private theorem evalCompR_mapSamp_mk (H : RIfHooks pqPrfMkIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (litNat : Bool)
    {Γ : List (Ty pqAtomicSig)} (ts : List FuelTag) (ε : REnv Γ)
    (s : SignalPqxdh.LegacyCosted.PSamp) :
    evalCompRec pqPrfMkIface H litNat (mapSamp aiPrfMk s) ts ε =
      (legSmpEval s).map (fun (r : _ × WorkP) => (lToR s.ty r.1, r.2, ts)) := by
  rcases H with ⟨smp, qry⟩; dsimp only at hSmp; subst hSmp
  cases s <;> krfl

private noncomputable def legPrimQryEval (H : RIfHooks pqAuthPrimIface) :
    (g : primI0.Tag) → LShp (primI0.dom g) → Option (LShp (primI0.cod g) × WorkP)
  | .x25519, a => H.qryEval (.inl .x25519) a
  | .x25519Base, a => H.qryEval (.inl .x25519Base) a
  | .isCanonical, a => H.qryEval (.inl .isCanonical) a
  | .pow8, a => H.qryEval (.inl .pow8) a
  | .sigPkGen, a => H.qryEval (.inl .sigPkGen) a
  | .sigSign m, a => H.qryEval (.inl (.sigSign m)) a
  | .sigVerify m, a => H.qryEval (.inl (.sigVerify m)) a
  | .kemKeyGen, a => H.qryEval (.inl .kemKeyGen) a
  | .kemEncaps, a => H.qryEval (.inl .kemEncaps) a
  | .kemDecaps, a => H.qryEval (.inl .kemDecaps) a
  | .hkdfDerive96 w, a => H.qryEval (.inl (.hkdfDerive96 w)) a
  | .rootCreateChain, a => H.qryEval (.inr .rootCreateChain) a
  | .chainKdfSeed, a => H.qryEval (.inr .chainKdfSeed) a
  | .chainKdfNext, a => H.qryEval (.inr .chainKdfNext) a
  | .spqrInitSend p c, a => H.qryEval (.inr (.spqrInitSend p c)) a
  | .spqrInitRecv p c, a => H.qryEval (.inr (.spqrInitRecv p c)) a
  | .deriveMsgKeys s, a => H.qryEval (.inr (.deriveMsgKeys s)) a
  | .aeadEnc a' m c, a => H.qryEval (.inr (.aeadEnc a' m c)) a
  | .aeadDec a' c m, a => H.qryEval (.inr (.aeadDec a' c m)) a

private noncomputable def legMkQryEval (H : RIfHooks pqPrfMkIface) :
    (g : mkI0.Tag) → LShp (mkI0.dom g) → Option (LShp (mkI0.cod g) × WorkP)
  | .inl t, a => legPrimQryEval (primHooksOfMk H) t a
  | .inr s, a => H.qryEval (.inr s) a

private noncomputable def evalLegCompRec {ι : Type} {T : OracleSpec ι}
    (I : Iface SignalPqxdh.LegacyCosted.pqSig T)
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    (qryEval : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP))
    (litNat : Bool) {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    List FuelTag → LEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Comp.rec SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I
    (fun Γ t _ => List FuelTag → LEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun e ts ε => evalLegExprRec litNat e ts ε)
    (fun _ _ fc fk ts ε => do
      let (sc, wc, ts1) ← fc ts ε; let (sk, wk, ts2) ← fk ts1 (.cons sc ε); some (sk, wc.add wk, ts2))
    (fun {_ t} b _ _ fc fd ts ε => do
      let (sb, wb, ts1) ← evalLegExprRec litNat b ts ε; let (sc, wc, ts2) ← fc ts1 ε; let (sd, wd, ts3) ← fd ts2 ε
      match sb with
      | BoolAbs.bot => some (lBot t, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3) | BoolAbs.top => some (lJoin t sc sd, wb.add (wc.join wd), ts3))
    (fun {_ _ t} e _ _ fn fs ts ε => do
      let ((tg, ae), we, ts1) ← evalLegExprRec litNat e ts ε; let (sn, wn, ts2) ← fn ts1 ε
      let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (lBot t, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (lJoin t sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ t} e _ _ fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← evalLegExprRec litNat e ts ε
      let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (lBot t, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (lJoin t sl sr, we.add (wl.join wr), ts3))
    (fun s _ ts _ => do
      let s' := castLegacySamp hsmp s; let (so, ws) ← legSmpEval s'
      some (castLegacySamp_ty hsmp s ▸ so, ws, ts))
    (fun g e ts ε => do
      let (se, we, ts1) ← evalLegExprRec litNat e ts ε; let (so, wq) ← qryEval g se; some (so, we.add wq, ts1))
    (fun {_ t} _ e _ fb ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let (se, we, ts1) ← evalLegExprRec litNat e ts0 ε
      let (sb1, wb1, ts2) ← fb ts1 (.cons se ε)
      if lLe t sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := lJoin t se sb1
        let (sb2, wb2, _) ← fb ts1 (.cons inv0 ε)
        if lLe t sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if lEnvNoI ε then
          let invI := lBumpI 2 t inv0
          let (sb3, wb3, _) ← fb ts1 (.cons invI ε)
          if lLeStep t sb3 invI then let wt ← WorkP.mulTag tg wb3; some (lCollapseI tg t invI, we.add wt, ts2)
          else none
        else none)
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
    (fun _ l _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (sf, wf, ts2) ← ff ts1 (.cons sl ε)
      let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
    (fun {_ a} _ l _ mk fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε)
      let (sm, wm, ts3) ← evalLegExprRec litNat mk ts2 (.cons sl ε)
      if lLe a sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := lJoin a sl sm
        let (_, wp2, _) ← fp ts1 (.cons sj ε)
        let (sm2, wm2, _) ← evalLegExprRec litNat mk ts2 (.cons sj ε)
        if lLe a sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
        else none)
    (fun {_ _ u} _ l z _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (sz, wz, ts2) ← evalLegExprRec litNat z ts1 ε
      let (sf1, wf1, ts3) ← ff ts2 (.cons sl (.cons sz ε))
      if lLe u sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := lJoin u sz sf1
        let (sf2, wf2, _) ← ff ts2 (.cons sl (.cons inv0 ε))
        if lLe u sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if lEnvNoI (.cons sl ε) then
          let invI := lBumpI 2 u inv0
          let (sf3, wf3, _) ← ff ts2 (.cons sl (.cons invI ε))
          if lLeStep u sf3 invI then
            let wt ← WorkP.mulTag tg wf3; some (lCollapseI tg u invI, (wl.add wz).add wt, ts3)
          else none
        else none)
    Γ t c

private theorem evalCompRec_query_step {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)) (ts : List FuelTag) (ε : REnv Γ)
    (re : Option (RShp (I.dom g) × WorkP × List FuelTag))
    {fDom : RShp (I.dom g) → RShp (I.dom g)} {fCod : RShp (I.cod g) → RShp (I.cod g)}
    (hE : evalExprRecF litNat ts ε e = re.map (fun (r : _ × WorkP × List FuelTag) => (fDom r.1, r.2)))
    (hDom : ∀ x, fDom x = x) (hCod : ∀ y, fCod y = y) :
    evalCompRecF I H litNat ts ε (.query g e) =
      (do let (se, we, ts1) ← re
          let (so, wq) ← H.qryEval g se
          some (so, we.add wq, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (fCod r.1, r.2)) := by
  rw [evalCompRec_query, hE]
  rcases re with _ | ⟨se, we, ts1⟩
  · rfl
  · exact op_step_eq (H.qryEval g) fDom fCod hDom hCod se we ts1

private theorem evalCompRec_mapComp_tl {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (hsmpL : I.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    (H : RIfHooks A.toIface)
    (qEval : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP))
    (litNat : Bool)
    (hS : ∀ {Γ : List PT} (s : I.smp.Samp) (e : Expr pqxdhOps Γ (I.smp.sDom s)) (ts : List FuelTag) (ε : LEnv Γ),
      evalCompRecF A.toIface H litNat ts (lEnvToR ε) (mapComp tl (.sample s e)) =
        (do let s' := castLegacySamp hsmpL s; let (so, ws) ← legSmpEval s'
            some (castLegacySamp_ty hsmpL s ▸ so, ws, ts)).map
          (fun (r : _ × WorkP × List FuelTag) => (lToR (I.smp.sTy s) r.1, r.2)))
    (hQ : ∀ {Γ : List PT} (g : I.Tag) (e : Expr pqxdhOps Γ (I.dom g)) (ts : List FuelTag) (ε : LEnv Γ),
      evalCompRecF A.toIface H litNat ts (lEnvToR ε) (tl.mapQuery g (mapExpr e)) =
        (do let (se, we, ts1) ← evalLegExprRec litNat e ts ε
            let (so, wq) ← qEval g se; some (so, we.add wq, ts1)).map
          (fun (r : _ × WorkP × List FuelTag) => (lToR (I.cod g) r.1, r.2)))
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) (ts : List FuelTag) (ε : LEnv Γ) :
    evalCompRecF A.toIface H litNat ts (lEnvToR ε) (mapComp tl c) =
      (evalLegCompRec I hsmpL qEval litNat c ts ε).map (fun (r : _ × WorkP × List FuelTag) => (lToR t r.1, r.2)) := by
  induction c generalizing ts with
  | ret e => exact evalExprRec_mapExpr litNat e ts ε
  | sample s e => exact hS s e ts ε
  | query g e => exact hQ g e ts ε
  | bind _ _ ihc ihk =>
      exact opt_bind_congr_map (ihc ts ε) fun sc _ ts1 => opt_bind_congr_map (ihk ts1 (.cons sc ε)) fun _ _ _ => rfl
  | ite b _ _ ihc ihd =>
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat b ts ε) fun sb _ ts1 =>
        opt_bind_congr_map (ihc ts1 ε) fun _ _ ts2 =>
          opt_bind_congr_map (ihd ts2 ε) fun _ _ _ => by
            dsimp only; rw [show lToR .bool sb = sb from rfl]
            cases sb <;> simp only [Option.map, lToR_bot, lToR_join]
  | caseOpt e _ _ ihn ihs =>
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat e ts ε) fun p _ ts1 => by
        rcases p with ⟨tg, ae⟩; dsimp only
        rw [show lToR (.opt _) (tg, ae) = (tg, lToR _ ae) from rfl]
        exact opt_bind_congr_map (ihn ts1 ε) fun _ _ ts2 =>
          opt_bind_congr_map (ihs ts2 (.cons ae ε)) fun _ _ _ => by
            dsimp only; cases tg <;> simp only [Option.map, lToR_bot, lToR_join]
  | caseSum e _ _ ihl ihr =>
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat e ts ε) fun p _ ts1 => by
        rcases p with ⟨tg, al, ar⟩; dsimp only
        rw [show lToR (.sum _ _) (tg, al, ar) = (tg, lToR _ al, lToR _ ar) from rfl]
        exact opt_bind_congr_map (ihl ts1 (.cons al ε)) fun _ _ ts2 =>
          opt_bind_congr_map (ihr ts2 (.cons ar ε)) fun _ _ _ => by
            dsimp only; cases tg <;> simp only [Option.map, lToR_bot, lToR_join]
  | iter _ e _ ihb =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat e ts0 ε) fun se we ts1 =>
        opt_bind_congr_map (ihb ts1 (.cons se ε)) fun sb1 wb1 ts2 => by
          dsimp only; rw [lLe_toR]
          cases lLe _ sb1 se
          · rw [← lToR_join]
            exact opt_bind_congr_map (ihb ts1 (.cons (lJoin _ se sb1) ε)) fun sb2 wb2 _ => by
              dsimp only; rw [lLe_toR]
              cases lLe _ sb2 (lJoin _ se sb1)
              · rw [lEnvNoI_toR]
                cases lEnvNoI ε
                · rfl
                · rw [← lToR_bumpI]
                  exact opt_bind_congr_map (ihb ts1 (.cons (lBumpI 2 _ (lJoin _ se sb1)) ε)) fun sb3 wb3 _ => by
                    dsimp only; rw [lLeStep_toR]
                    cases lLeStep _ sb3 (lBumpI 2 _ (lJoin _ se sb1))
                    · rfl
                    · cases WorkP.mulTag tg wb3 with
                      | none => rfl
                      | some wt => exact congrArg (fun y => some (y, we.add wt, ts2)) (lToR_collapseI tg _ _).symm
              · cases WorkP.mulTag tg wb2 <;> rfl
          · cases WorkP.mulTag tg wb1 <;> rfl
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat l ts0 ε) fun p _ ts1 => by
        rcases p with ⟨ll, sl⟩; dsimp only
        rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl]
        exact opt_bind_congr_map (ihp ts1 (.cons sl ε)) fun _ wp _ => by dsimp only; cases WorkP.mulTag tg wp <;> rfl
  | consumeFirstM _ l _ mk ihp =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat l ts0 ε) fun p wl ts1 => by
        rcases p with ⟨ll, sl⟩; dsimp only
        rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl]
        exact opt_bind_congr_map (ihp ts1 (.cons sl ε)) fun _ wp ts2 =>
          opt_bind_congr_map (evalExprRec_mapExpr litNat mk ts2 (.cons sl ε)) fun sm wm ts3 => by
            dsimp only; rw [lLe_toR]
            cases lLe _ sm sl
            · rw [← lToR_join]
              exact opt_bind_congr_map (ihp ts1 (.cons (lJoin _ sl sm) ε)) fun _ wp2 _ =>
                opt_bind_congr_map (evalExprRec_mapExpr litNat mk ts2 (.cons (lJoin _ sl sm) ε)) fun sm2 wm2 _ => by
                  dsimp only; rw [lLe_toR]
                  cases lLe _ sm2 (lJoin _ sl sm)
                  · rfl
                  · cases WorkP.mulTag tg (wp2.add wm2) <;> rfl
            · cases WorkP.mulTag tg (wp.add wm) <;> rfl
  | foldM _ l z _ ihf =>
      refine opt_bind_congr_pop fun ⟨tg, ts0⟩ => ?_
      exact opt_bind_congr_map (evalExprRec_mapExpr litNat l ts0 ε) fun p wl ts1 => by
        rcases p with ⟨ll, sl⟩; dsimp only
        rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl]
        exact opt_bind_congr_map (evalExprRec_mapExpr litNat z ts1 ε) fun sz wz ts2 =>
          opt_bind_congr_map (ihf ts2 (.cons sl (.cons sz ε))) fun sf1 wf1 ts3 => by
            dsimp only; rw [lLe_toR]
            cases lLe _ sf1 sz
            · rw [← lToR_join]
              exact opt_bind_congr_map (ihf ts2 (.cons sl (.cons (lJoin _ sz sf1) ε))) fun sf2 wf2 _ => by
                dsimp only; rw [lLe_toR]
                cases lLe _ sf2 (lJoin _ sz sf1)
                · have hnoI : rEnvNoI (.cons (lToR _ sl) (lEnvToR ε)) = lEnvNoI (.cons sl ε) := lEnvNoI_toR (.cons sl ε)
                  rw [hnoI]
                  cases lEnvNoI (.cons sl ε)
                  · rfl
                  · rw [← lToR_bumpI]
                    exact opt_bind_congr_map (ihf ts2 (.cons sl (.cons (lBumpI 2 _ (lJoin _ sz sf1)) ε))) fun sf3 wf3 _ => by
                      dsimp only; rw [lLeStep_toR]
                      cases lLeStep _ sf3 (lBumpI 2 _ (lJoin _ sz sf1))
                      · rfl
                      · cases WorkP.mulTag tg wf3 with
                        | none => rfl
                        | some wt => exact congrArg (fun y => some (y, (wl.add wz).add wt, ts3)) (lToR_collapseI tg _ _).symm
                · cases WorkP.mulTag tg wf2 <;> rfl
            · cases WorkP.mulTag tg wf1 <;> rfl

private theorem evalCompRec_mapQuery_prim (H : RIfHooks pqAuthPrimIface) (litNat : Bool)
    {Γ : List PT} (g : primI0.Tag) (e : Expr pqxdhOps Γ (primI0.dom g)) (ts : List FuelTag) (ε : LEnv Γ) :
    evalCompRecF pqAuthPrimIface H litNat ts (lEnvToR ε) (tlAuthPrim.mapQuery g (mapExpr e)) =
      (do let (se, we, ts1) ← evalLegExprRec litNat e ts ε
          let (so, wq) ← legPrimQryEval H g se; some (so, we.add wq, ts1)).map
        (fun (r : _ × WorkP × List FuelTag) => (lToR (primI0.cod g) r.1, r.2)) := by
  cases g with
  | x25519 => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .x25519) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | x25519Base => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .x25519Base) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | isCanonical => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .isCanonical) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | pow8 => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .pow8) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | sigPkGen => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .sigPkGen) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | sigSign m => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl (.sigSign m)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | sigVerify m => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl (.sigVerify m)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | kemKeyGen => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .kemKeyGen) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | kemEncaps => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .kemEncaps) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | kemDecaps => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl .kemDecaps) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | hkdfDerive96 w => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inl (.hkdfDerive96 w)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | rootCreateChain => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr .rootCreateChain) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | chainKdfSeed => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr .chainKdfSeed) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | chainKdfNext => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr .chainKdfNext) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | spqrInitSend p c => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr (.spqrInitSend p c)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | spqrInitRecv p c => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr (.spqrInitRecv p c)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | deriveMsgKeys s => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr (.deriveMsgKeys s)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | aeadEnc a m c => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr (.aeadEnc a m c)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  | aeadDec a c m => refine evalCompRec_query_step pqAuthPrimIface H litNat (.inr (.aeadDec a c m)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)

private theorem evalCompRec_mapQuery_mk (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    {Γ : List PT} (g : mkI0.Tag) (e : Expr pqxdhOps Γ (mkI0.dom g)) (ts : List FuelTag) (ε : LEnv Γ) :
    evalCompRecF pqPrfMkIface H litNat ts (lEnvToR ε) (tlPrfMk.mapQuery g (mapExpr e)) =
      (do let (se, we, ts1) ← evalLegExprRec litNat e ts ε
          let (so, wq) ← legMkQryEval H g se; some (so, we.add wq, ts1)).map
        (fun (r : _ × WorkP × List FuelTag) => (lToR (mkI0.cod g) r.1, r.2)) := by
  rcases g with t | m
  · cases t with
    | x25519 => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inl .x25519)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | x25519Base => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inl .x25519Base)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | isCanonical => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inl .isCanonical)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | pow8 => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inl .pow8)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | sigPkGen => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inl .sigPkGen)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | sigSign m => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inl (.sigSign m))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | sigVerify m => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inl (.sigVerify m))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | kemKeyGen => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inl .kemKeyGen)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | kemEncaps => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inl .kemEncaps)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | kemDecaps => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inl .kemDecaps)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | hkdfDerive96 w => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inl (.hkdfDerive96 w))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | rootCreateChain => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inr .rootCreateChain)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | chainKdfSeed => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inr .chainKdfSeed)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | chainKdfNext => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inr .chainKdfNext)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | spqrInitSend p c => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inr (.spqrInitSend p c))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | spqrInitRecv p c => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inr (.spqrInitRecv p c))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | deriveMsgKeys s => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inr (.deriveMsgKeys s))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | aeadEnc a m c => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inr (.aeadEnc a m c))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | aeadDec a c m => refine evalCompRec_query_step pqPrfMkIface H litNat (.inl (.inr (.aeadDec a c m))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  · refine evalCompRec_query_step pqPrfMkIface H litNat (.inr m) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)

private theorem evalCompR_mapComp_tlAuthPrim (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (litNat : Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps primI0 Γ t) (ts : List FuelTag) (ε : LEnv Γ) :
    evalCompR pqAuthPrimIface H litNat ts (lEnvToR ε) (mapComp tlAuthPrim c) =
      (evalLegCompRec primI0 rfl (legPrimQryEval H) litNat c ts ε).map (fun (r : _ × WorkP × List FuelTag) => (lToR t r.1, r.2)) :=
  (evalCompR_eq_rec _ _ _ _ _ _).trans <|
    evalCompRec_mapComp_tl tlAuthPrim rfl H (legPrimQryEval H) litNat
      (fun s _ ts ε => by
        change evalCompRec pqAuthPrimIface H litNat (mapSamp aiAuthPrim s) ts (lEnvToR ε) =
          (do let (so, ws) ← legSmpEval s; some (so, ws, ts)).map (fun (r : _ × WorkP × List FuelTag) => (lToR s.ty r.1, r.2))
        rw [evalCompR_mapSamp_prim H hSmp litNat ts (lEnvToR ε) s]
        cases legSmpEval s <;> rfl)
      (fun g e ts ε => evalCompRec_mapQuery_prim H litNat g e ts ε) c ts ε

private theorem evalCompR_mapComp_tlPrfMk (H : RIfHooks pqPrfMkIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (litNat : Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps mkI0 Γ t) (ts : List FuelTag) (ε : LEnv Γ) :
    evalCompR pqPrfMkIface H litNat ts (lEnvToR ε) (mapComp tlPrfMk c) =
      (evalLegCompRec mkI0 rfl (legMkQryEval H) litNat c ts ε).map (fun (r : _ × WorkP × List FuelTag) => (lToR t r.1, r.2)) :=
  (evalCompR_eq_rec _ _ _ _ _ _).trans <|
    evalCompRec_mapComp_tl tlPrfMk rfl H (legMkQryEval H) litNat
      (fun s _ ts ε => by
        change evalCompRec pqPrfMkIface H litNat (mapSamp aiPrfMk s) ts (lEnvToR ε) =
          (do let (so, ws) ← legSmpEval s; some (so, ws, ts)).map (fun (r : _ × WorkP × List FuelTag) => (lToR s.ty r.1, r.2))
        rw [evalCompR_mapSamp_mk H hSmp litNat ts (lEnvToR ε) s]
        cases legSmpEval s <;> rfl)
      (fun g e ts ε => evalCompRec_mapQuery_mk H litNat g e ts ε) c ts ε

private theorem evalLegCompRec_liftPrimComp (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps primI0 Γ t) (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegCompRec mkI0 rfl (legMkQryEval H) litNat
        (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) ts ε =
      evalLegCompRec primI0 rfl (legPrimQryEval (primHooksOfMk H)) litNat c ts ε := by
  induction c generalizing ts with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ihc ihk => exact opt_bind_congr (ihc ts ε) fun ⟨sc, _, ts1⟩ => opt_bind_congr (ihk ts1 (.cons sc ε)) fun _ => rfl
  | ite _ _ _ ihc ihd => exact opt_bind_congr rfl fun ⟨_, _, ts1⟩ => opt_bind_congr (ihc ts1 ε) fun ⟨_, _, ts2⟩ => opt_bind_congr (ihd ts2 ε) fun _ => rfl
  | caseOpt _ _ _ ihn ihs => exact opt_bind_congr rfl fun ⟨⟨_, ae⟩, _, ts1⟩ => opt_bind_congr (ihn ts1 ε) fun ⟨_, _, ts2⟩ => opt_bind_congr (ihs ts2 (.cons ae ε)) fun _ => rfl
  | caseSum _ _ _ ihl ihr => exact opt_bind_congr rfl fun ⟨⟨_, al, ar⟩, _, ts1⟩ => opt_bind_congr (ihl ts1 (.cons al ε)) fun ⟨_, _, ts2⟩ => opt_bind_congr (ihr ts2 (.cons ar ε)) fun _ => rfl
  | iter _ _ _ ihb =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr rfl fun ⟨se, _, ts1⟩ =>
          opt_bind_congr (ihb ts1 (.cons se ε)) fun ⟨sb1, _, _⟩ =>
            ite_congr_eq _ rfl <|
              opt_bind_congr (ihb ts1 (.cons (lJoin _ se sb1) ε)) fun ⟨_, _, _⟩ =>
                ite_congr_eq _ rfl <|
                  ite_congr_eq _
                    (opt_bind_congr (ihb ts1 (.cons (lBumpI 2 _ (lJoin _ se sb1)) ε)) fun _ => rfl) rfl
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr rfl fun ⟨⟨_, sl⟩, _, ts1⟩ => opt_bind_congr (ihp ts1 (.cons sl ε)) fun _ => rfl
  | consumeFirstM _ _ _ _ ihp =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr rfl fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr (ihp ts1 (.cons sl ε)) fun ⟨_, _, ts2⟩ =>
            opt_bind_congr rfl fun ⟨sm, _, _⟩ =>
              ite_congr_eq _ rfl <|
                opt_bind_congr (ihp ts1 (.cons (lJoin _ sl sm) ε)) fun _ => rfl
  | foldM _ _ _ _ ihf =>
      exact opt_bind_congr rfl fun ⟨_, ts0⟩ =>
        opt_bind_congr rfl fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          opt_bind_congr rfl fun ⟨sz, _, ts2⟩ =>
            opt_bind_congr (ihf ts2 (.cons sl (.cons sz ε))) fun ⟨sf1, _, _⟩ =>
              ite_congr_eq _ rfl <|
                opt_bind_congr (ihf ts2 (.cons sl (.cons (lJoin _ sz sf1) ε))) fun ⟨_, _, _⟩ =>
                  ite_congr_eq _ rfl <|
                    ite_congr_eq _
                      (opt_bind_congr (ihf ts2 (.cons sl (.cons (lBumpI 2 _ (lJoin _ sz sf1)) ε))) fun _ => rfl) rfl

private theorem evalLegCompRec_bind (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    {Γ : List PT} {a b : PT} (c : Comp pqxdhOps mkI0 Γ a) (k : Comp pqxdhOps mkI0 (a :: Γ) b)
    (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegCompRec mkI0 rfl (legMkQryEval H) litNat (.bind c k) ts ε =
      (do let (sc, wc, ts1) ← evalLegCompRec mkI0 rfl (legMkQryEval H) litNat c ts ε
          let (sk, wk, ts2) ← evalLegCompRec mkI0 rfl (legMkQryEval H) litNat k ts1 (.cons sc ε)
          some (sk, wc.add wk, ts2)) := rfl

private theorem evalLegCompRec_ite (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    {Γ : List PT} {t : PT} (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps mkI0 Γ t)
    (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegCompRec mkI0 rfl (legMkQryEval H) litNat (.ite b c d) ts ε =
      (do let (sb, wb, ts1) ← evalLegExprRec litNat b ts ε
          let (sc, wc, ts2) ← evalLegCompRec mkI0 rfl (legMkQryEval H) litNat c ts1 ε
          let (sd, wd, ts3) ← evalLegCompRec mkI0 rfl (legMkQryEval H) litNat d ts2 ε
          match sb with
          | BoolAbs.bot => some (lBot t, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
          | BoolAbs.ff => some (sd, wb.add wd, ts3) | BoolAbs.top => some (lJoin t sc sd, wb.add (wc.join wd), ts3)) := rfl

private theorem evalLegCompRec_caseOpt (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    {Γ : List PT} {a t : PT} (e : Expr pqxdhOps Γ (.opt a))
    (n : Comp pqxdhOps mkI0 Γ t) (s : Comp pqxdhOps mkI0 (a :: Γ) t)
    (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegCompRec mkI0 rfl (legMkQryEval H) litNat (.caseOpt e n s) ts ε =
      (do let ((tg, ae), we, ts1) ← evalLegExprRec litNat e ts ε
          let (sn, wn, ts2) ← evalLegCompRec mkI0 rfl (legMkQryEval H) litNat n ts1 ε
          let (ss, ws, ts3) ← evalLegCompRec mkI0 rfl (legMkQryEval H) litNat s ts2 (.cons ae ε)
          match tg with
          | .bot => some (lBot t, we, ts3) | .none => some (sn, we.add wn, ts3)
          | .some => some (ss, we.add ws, ts3) | .any => some (lJoin t sn ss, we.add (wn.join ws), ts3)) := rfl

private theorem evalLegCompRec_caseSum (H : RIfHooks pqPrfMkIface) (litNat : Bool)
    {Γ : List PT} {a b t : PT} (e : Expr pqxdhOps Γ (.sum a b))
    (l : Comp pqxdhOps mkI0 (a :: Γ) t) (r : Comp pqxdhOps mkI0 (b :: Γ) t)
    (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegCompRec mkI0 rfl (legMkQryEval H) litNat (.caseSum e l r) ts ε =
      (do let ((tg, al, ar), we, ts1) ← evalLegExprRec litNat e ts ε
          let (sl, wl, ts2) ← evalLegCompRec mkI0 rfl (legMkQryEval H) litNat l ts1 (.cons al ε)
          let (sr, wr, ts3) ← evalLegCompRec mkI0 rfl (legMkQryEval H) litNat r ts2 (.cons ar ε)
          match tg with
          | .bot => some (lBot t, we, ts3) | .inl => some (sl, we.add wl, ts3)
          | .inr => some (sr, we.add wr, ts3) | .any => some (lJoin t sl sr, we.add (wl.join wr), ts3)) := rfl

private noncomputable def checkWp1L {t : PT} (outS : LShp t) (c0 c1 c2 c3 : ℕ) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => lLe t s outS && PqAuthRegimeArms.wpOk c0 c1 c2 c3 wp
  | _ => false

private noncomputable def checkHon1L {t : PT} (outS : LShp t) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, _, []) => lLe t s outS
  | _ => false

private noncomputable def checkShortL {t : PT} : Option (LShp t × WorkP × List FuelTag) → Bool
  | some (_, _, []) => true
  | _ => false

private noncomputable def checkFinL (c0 cOn cOn2 : ℕ) :
    Option (LShp .bool × WorkP × List FuelTag) → Bool
  | some (_, wp, []) => PqAuthRegimeArms.wpOkFin c0 cOn cOn2 wp
  | _ => false

private theorem checkWp1_map_toR {t : PT} (outS : RShp (embedTy t)) (c0 c1 c2 c3 : ℕ)
    (x : Option (LShp t × WorkP × List FuelTag)) :
    checkWp1 outS c0 c1 c2 c3 (x.map (fun r => (lToR t r.1, r.2))) =
      checkWp1L (lOfR t outS) c0 c1 c2 c3 x := by
  rcases x with _ | ⟨s, wp, _ | ⟨_, _⟩⟩ <;> simp [checkWp1, checkWp1L, lLe_toR_ofR]

private theorem checkHon1_map_toR {t : PT} (outS : RShp (embedTy t))
    (x : Option (LShp t × WorkP × List FuelTag)) :
    checkHon1 outS (x.map (fun r => (lToR t r.1, r.2))) = checkHon1L (lOfR t outS) x := by
  rcases x with _ | ⟨s, wp, _ | ⟨_, _⟩⟩ <;> simp [checkHon1, checkHon1L, lLe_toR_ofR]

private theorem checkShort_map_toR {t : PT} (x : Option (LShp t × WorkP × List FuelTag)) :
    checkShort (x.map (fun r => (lToR t r.1, r.2))) = checkShortL x := by
  rcases x with _ | ⟨s, wp, _ | ⟨_, _⟩⟩ <;> rfl

private theorem checkFin_map_toR (c0 cOn cOn2 : ℕ)
    (x : Option (LShp .bool × WorkP × List FuelTag)) :
    checkFin c0 cOn cOn2 (x.map (fun r => (lToR .bool r.1, r.2))) = checkFinL c0 cOn cOn2 x := by
  rcases x with _ | ⟨s, wp, _ | ⟨_, _⟩⟩ <;> rfl

private theorem evalCompR_rawPrimLift1 {a b : PT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (ts : List FuelTag)
    (s : RShp (embedTy a)) (c : Comp pqxdhOps primI0 [a] b) :
    evalCompR pqAuthPrimIface H true ts (.cons s .nil) (rawPrimLift1 c) =
      (evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil)).map
        (fun r => (lToR b r.1, r.2)) := by
  have hEnv : lEnvToR (.cons (lOfR a s) .nil) = .cons s .nil := by simp only [lEnvToR, lToR_ofR]
  rw [← hEnv]; exact evalCompR_mapComp_tlAuthPrim H hSmp true c ts (.cons (lOfR a s) .nil)

private theorem evalCompR_rawMkPrimLift1 {a b : PT} (H : RIfHooks pqPrfMkIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (ts : List FuelTag)
    (s : RShp (embedTy a)) (c : Comp pqxdhOps primI0 [a] b) :
    evalCompR pqPrfMkIface H true ts (.cons s .nil) (rawMkPrimLift1 c) =
      (evalLegCompRec primI0 rfl (legPrimQryEval (primHooksOfMk H)) true c ts (.cons (lOfR a s) .nil)).map
        (fun r => (lToR b r.1, r.2)) := by
  rw [evalCompR_eq_rec, rawMkPrimLift1, evalCompRec_embedPrim, ← evalCompR_eq_rec]
  exact evalCompR_rawPrimLift1 (primHooksOfMk H) hSmp ts s c

private theorem evalCompR_rawMkLift1 {a b : PT} (H : RIfHooks pqPrfMkIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (ts : List FuelTag)
    (s : RShp (embedTy a)) (c : Comp pqxdhOps mkI0 [a] b) :
    evalCompR pqPrfMkIface H true ts (.cons s .nil) (rawMkLift1 c) =
      (evalLegCompRec mkI0 rfl (legMkQryEval H) true c ts (.cons (lOfR a s) .nil)).map
        (fun r => (lToR b r.1, r.2)) := by
  have hEnv : lEnvToR (.cons (lOfR a s) .nil) = .cons s .nil := by simp only [lEnvToR, lToR_ofR]
  rw [← hEnv]; exact evalCompR_mapComp_tlPrfMk H hSmp true c ts (.cons (lOfR a s) .nil)

private theorem checkWp1_rawPrimLift1 {a b : PT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps primI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1L (lOfR b outS) c0 c1 c2 c3
      (evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkWp1 outS c0 c1 c2 c3
      (evalCompR pqAuthPrimIface H true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_rawPrimLift1 H hSmp ts s c, checkWp1_map_toR]; exact h

private theorem checkHon1_rawPrimLift1 {a b : PT} (H : RIfHooks pqAuthPrimIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps primI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (h : checkHon1L (lOfR b outS)
      (evalLegCompRec primI0 rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkHon1 outS (evalCompR pqAuthPrimIface H true ts (.cons s .nil) (rawPrimLift1 c)) = true := by
  rw [evalCompR_rawPrimLift1 H hSmp ts s c, checkHon1_map_toR]; exact h

private theorem checkWp1_rawMkPrimLift1 {a b : PT} (H : RIfHooks pqPrfMkIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps primI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1L (lOfR b outS) c0 c1 c2 c3
      (evalLegCompRec primI0 rfl (legPrimQryEval (primHooksOfMk H)) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkWp1 outS c0 c1 c2 c3
      (evalCompR pqPrfMkIface H true ts (.cons s .nil) (rawMkPrimLift1 c)) = true := by
  rw [evalCompR_rawMkPrimLift1 H hSmp ts s c, checkWp1_map_toR]; exact h

private theorem checkHon1_rawMkPrimLift1 {a b : PT} (H : RIfHooks pqPrfMkIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps primI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (h : checkHon1L (lOfR b outS)
      (evalLegCompRec primI0 rfl (legPrimQryEval (primHooksOfMk H)) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkHon1 outS (evalCompR pqPrfMkIface H true ts (.cons s .nil) (rawMkPrimLift1 c)) = true := by
  rw [evalCompR_rawMkPrimLift1 H hSmp ts s c, checkHon1_map_toR]; exact h

private theorem checkShort_rawMkPrimLift1 {a b : PT} (H : RIfHooks pqPrfMkIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps primI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a))
    (h : checkShortL
      (evalLegCompRec primI0 rfl (legPrimQryEval (primHooksOfMk H)) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkShort (evalCompR pqPrfMkIface H true ts (.cons s .nil) (rawMkPrimLift1 c)) = true := by
  rw [evalCompR_rawMkPrimLift1 H hSmp ts s c, checkShort_map_toR]; exact h

private theorem checkFin_rawMkPrimLift1 {a : PT} (H : RIfHooks pqPrfMkIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps primI0 [a] .bool)
    (ts : List FuelTag) (s : RShp (embedTy a)) (c0 cOn cOn2 : ℕ)
    (h : checkFinL c0 cOn cOn2
      (evalLegCompRec primI0 rfl (legPrimQryEval (primHooksOfMk H)) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkFin c0 cOn cOn2 (evalCompR pqPrfMkIface H true ts (.cons s .nil) (rawMkPrimLift1 c)) = true := by
  rw [evalCompR_rawMkPrimLift1 H hSmp ts s c, checkFin_map_toR]; exact h

private theorem checkWp1_rawMkLift1 {a b : PT} (H : RIfHooks pqPrfMkIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps mkI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1L (lOfR b outS) c0 c1 c2 c3
      (evalLegCompRec mkI0 rfl (legMkQryEval H) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkWp1 outS c0 c1 c2 c3
      (evalCompR pqPrfMkIface H true ts (.cons s .nil) (rawMkLift1 c)) = true := by
  rw [evalCompR_rawMkLift1 H hSmp ts s c, checkWp1_map_toR]; exact h

private theorem checkHon1_rawMkLift1 {a b : PT} (H : RIfHooks pqPrfMkIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps mkI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (h : checkHon1L (lOfR b outS)
      (evalLegCompRec mkI0 rfl (legMkQryEval H) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkHon1 outS (evalCompR pqPrfMkIface H true ts (.cons s .nil) (rawMkLift1 c)) = true := by
  rw [evalCompR_rawMkLift1 H hSmp ts s c, checkHon1_map_toR]; exact h

private theorem checkShort_rawMkLift1 {a b : PT} (H : RIfHooks pqPrfMkIface)
    (hSmp : H.smpEval = authAtomicSmpEval) (c : Comp pqxdhOps mkI0 [a] b)
    (ts : List FuelTag) (s : RShp (embedTy a))
    (h : checkShortL
      (evalLegCompRec mkI0 rfl (legMkQryEval H) true c ts (.cons (lOfR a s) .nil)) = true) :
    checkShort (evalCompR pqPrfMkIface H true ts (.cons s .nil) (rawMkLift1 c)) = true := by
  rw [evalCompR_rawMkLift1 H hSmp ts s c, checkShort_map_toR]; exact h

private theorem compQPredRec_shadowArmC {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (P : I.Tag → Bool) {sh A St R : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps I (A :: St :: Γ) (.prod R St)) :
    compQPredRec I P (shadowArmC (sh := sh) arm) = compQPredRec I P arm := by
  change (compQPredRec I P (compRename _ arm) && true) = _
  rw [compQPredRec_compRename, Bool.and_true]

private theorem compQPredRec_shadowBindC {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (P : I.Tag → Bool) {sh A St R t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps I (A :: St :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps I (t :: A :: St :: Γ) (.prod R St)) :
    compQPredRec I P (shadowBindC pre post) = (compQPredRec I P pre && compQPredRec I P post) := by
  change (compQPredRec I P (compRename _ pre) && (compQPredRec I P (compRename _ post) && true)) = _
  rw [compQPredRec_compRename, compQPredRec_compRename, Bool.and_true]

private theorem compQPredRec_liftM5Comp1 {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {A : AtomicIface T} (tl : TagLift I A)
    (P : A.toIface.Tag → Bool) {a r : PT} (c : Comp pqxdhOps I [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    compQPredRec A.toIface P (liftM5Comp1 tl c e) = compQPredRec A.toIface P (mapComp tl c) := by
  change (true && compQPredRec A.toIface P (compRename _ (mapComp tl c))) = _
  rw [Bool.true_and, compQPredRec_compRename]

private theorem compQPredRec_caseSum {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (P : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.sum a b)) (l : Comp pqAtomicOps I (a :: Γ) t)
    (r : Comp pqAtomicOps I (b :: Γ) t) :
    compQPredRec I P (.caseSum e l r) = (compQPredRec I P l && compQPredRec I P r) := rfl

private theorem compQPredRec_dispatchAuthQ {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (P : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (q : Expr pqAtomicOps Γ authQueryAtomicTy)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) :
    compQPredRec I P (dispatchAuthQ (I := I) (Γ := Γ) (out := out) q a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) =
      (compQPredRec I P a0 && compQPredRec I P a1 && compQPredRec I P a2 && compQPredRec I P a3 &&
       compQPredRec I P a4 && compQPredRec I P a5 && compQPredRec I P a6 && compQPredRec I P a7 &&
       compQPredRec I P a8 && compQPredRec I P a9 && compQPredRec I P a10 && compQPredRec I P a11) := by
  simp only [dispatchAuthQ, compQPredRec_caseSum, compQPredRec_compRename, Bool.and_assoc]

end FastRecEval

theorem eval_finTrue_dom (S : Setup) (K : ℕ) :
    checkFin 1000 72000000 1000000
      (evalCompR pqPrfMkIface pqMkHooksDom true tsFin
        (env1 (prfM5StShpW n0N, (BoolAbs.top, BoolAbs.top)))
        (rawMkPrimLift1 (finalizeAuthM5ClosedKC true S K))) = true := by
  refine checkFin_rawMkPrimLift1 pqMkHooksDom rfl (finalizeAuthM5ClosedKC true S K) _ _ _ _ _ ?_
  krfl

theorem eval_finTrue_short (S : Setup) (K : ℕ) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true tsFin
        (env1 (prfM5StShpW n0N, (BoolAbs.top, BoolAbs.top)))
        (rawMkPrimLift1 (finalizeAuthM5ClosedKC true S K))) = true := by
  refine checkShort_rawMkPrimLift1 pqMkHooksShort rfl (finalizeAuthM5ClosedKC true S K) _ _ ?_
  krfl

theorem eval_slotSend_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 (((prfRespOnOutW, prfM5StShpW nNext), slotMetaShpW nNext), prfIdealShpW nNext)
      3910000000 140000000 230000 0
      (evalCompR pqPrfMkIface pqMkHooksDom true tsSend
        (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), sendShW), prfIdealShpW n0N))
        (rawMkPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk))) = true := by
  refine checkWp1_rawMkPrimLift1 pqMkHooksDom rfl (m5SlotSendClosedHC S K_on K_ro opk) _ _ _ _ _ _ _ ?_
  cases opk <;> krfl

theorem eval_slotSend_short (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true tsSend
        (env1 (((prfM5StShpW n0N, slotMetaShpW n0N), sendShW), prfIdealShpW n0N))
        (rawMkPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk))) = true := by
  refine checkShort_rawMkPrimLift1 pqMkHooksShort rfl (m5SlotSendClosedHC S K_on K_ro opk) _ _ ?_
  cases opk <;> krfl

theorem eval_slotSend_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) (((prfRespSendOutH S, prfM5StShpH nNext), slotMetaShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true tsSend
        (env1 (((prfM5StShpH n0N, slotMetaShpH n0N), sendShH), prfIdealShpH n0N))
        (rawMkPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk))) = true := by
  refine checkHon1_rawMkPrimLift1 pqMkHooksHonest rfl (m5SlotSendClosedHC S K_on K_ro opk) _ _ _ ?_
  cases opk <;> krfl

theorem eval_ckSendInit_dom (S : Setup) (K : ℕ) :
    checkWp1 ((), ckStShpW n0N) 100 0 0 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true [] (.cons (b32, b32) .nil)
        (rawPrimLift1 (ckSendInitDslK S K))) = true := by
  refine checkWp1_rawPrimLift1 pqPrimHooksDom rfl (ckSendInitDslK S K) _ _ _ _ _ _ _ ?_
  krfl

theorem eval_ckSendInit_hon (S : Setup) (K : ℕ) :
    checkHon1 ((), ckStShpH n0N)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true [] (.cons (b32, b32) .nil)
        (rawPrimLift1 (ckSendInitDslK S K))) = true := by
  refine checkHon1_rawPrimLift1 pqPrimHooksHonest rfl (ckSendInitDslK S K) _ _ _ ?_
  krfl

theorem eval_ckSendSend_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 ((prfRespOnOutW, ckStShpW nNext), prfIdealShpW nNext)
      3910000000 140000000 230000 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true tsSend
        (env1 ((ckStShpW n0N, sendShW), prfIdealShpW n0N))
        (rawPrimLift1 (ckSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkWp1_rawPrimLift1 pqPrimHooksDom rfl (ckSendLegSendHC S K_on K_ro opk) _ _ _ _ _ _ _ ?_
  cases opk <;> krfl

theorem eval_ckSendSend_short (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true tsSend
        (env1 ((ckStShpW n0N, sendShW), prfIdealShpW n0N))
        (rawMkPrimLift1 (ckSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkShort_rawMkPrimLift1 pqMkHooksShort rfl (ckSendLegSendHC S K_on K_ro opk) _ _ ?_
  cases opk <;> krfl

theorem eval_ckSendSend_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((prfRespSendOutH S, ckStShpH nNext), prfIdealShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true tsSend
        (env1 ((ckStShpH n0N, sendShH), prfIdealShpH n0N))
        (rawPrimLift1 (ckSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkHon1_rawPrimLift1 pqPrimHooksHonest rfl (ckSendLegSendHC S K_on K_ro opk) _ _ _ ?_
  cases opk <;> krfl

theorem eval_ckSendRecv_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 ((prfRespOnOutW, prfM5StShpW nNext), prfIdealShpW nNext)
      2600000000 900000000 200000 0
      (evalCompR pqAuthPrimIface pqPrimHooksDom true (tsCkRecv opk)
        (env1 ((prfM5StShpW n0N, recvShW), prfIdealShpW n0N))
        (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkWp1_rawPrimLift1 pqPrimHooksDom rfl (ckSendLegRecvHC S K_on K_ro opk) _ _ _ _ _ _ _ ?_
  cases opk <;> krfl

theorem eval_ckSendRecv_short32 (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true (tsCkRecv opk)
        (env1 ((prfM5StShpW n0N, recvShLen32), prfIdealShpW n0N))
        (rawMkPrimLift1 (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkShort_rawMkPrimLift1 pqMkHooksShort rfl (ckSendLegRecvHC S K_on K_ro opk) _ _ ?_
  cases opk <;> krfl

theorem eval_ckSendRecv_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((respRecvOutH S, prfM5StShpH nNext), prfIdealShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsCkRecv opk)
        (env1 ((prfM5StShpH n0N, recvShH), prfIdealShpH n0N))
        (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_rawPrimLift1 pqPrimHooksHonest rfl (ckSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  cases opk <;> krfl

theorem eval_ckSendRecv_honSt (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), prfM5StShpH nNext), prfIdealShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsCkRecv opk)
        (env1 ((prfM5StShpH n0N, recvShW), prfIdealShpH n0N))
        (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_rawPrimLift1 pqPrimHooksHonest rfl (ckSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  cases opk <;> krfl

theorem eval_ckSendRecv_shortKem (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((respRecvShortKemOutH S, prfM5StShpH nNext), prfIdealShpH nNext)
      (evalCompR pqAuthPrimIface pqPrimHooksHonest true (tsCkRecv opk)
        (env1 ((prfM5StShpH n0N, recvShShortH), prfIdealShpH n0N))
        (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_rawPrimLift1 pqPrimHooksHonest rfl (ckSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  cases opk <;> krfl

theorem eval_mkSendInit_dom (S : Setup) (K : ℕ) :
    checkWp1 ((), mkStShpW n0N) 100 0 0 0
      (evalCompR pqPrfMkIface pqMkHooksDom true [] (.cons () .nil)
        (rawMkLift1 (mkSendInitDslK S K))) = true := by
  refine checkWp1_rawMkLift1 pqMkHooksDom rfl (mkSendInitDslK S K) _ _ _ _ _ _ _ ?_
  krfl

theorem eval_mkSendInit_hon (S : Setup) (K : ℕ) :
    checkHon1 ((), mkStShpH n0N)
      (evalCompR pqPrfMkIface pqMkHooksHonest true [] (.cons () .nil)
        (rawMkLift1 (mkSendInitDslK S K))) = true := by
  refine checkHon1_rawMkLift1 pqMkHooksHonest rfl (mkSendInitDslK S K) _ _ _ ?_
  krfl

theorem eval_mkSendSend_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 ((prfRespOnOutW, mkStShpW nNext), prfIdealShpW nNext)
      3910000000 140000000 230000 0
      (evalCompR pqPrfMkIface pqMkHooksDom true tsSend
        (env1 ((mkStShpW n0N, sendShW), prfIdealShpW n0N))
        (rawMkLift1 (mkSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkWp1_rawMkLift1 pqMkHooksDom rfl (mkSendLegSendHC S K_on K_ro opk) _ _ _ _ _ _ _ ?_
  unfold mkSendLegSendHC finishPreparedSendMkChalHC sampleMkSendChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    evalLegCompRec_bind, evalLegCompRec_ite, evalLegCompRec_caseOpt, evalLegCompRec_liftPrimComp]
  cases opk <;> krfl

theorem eval_mkSendSend_short (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true tsSend
        (env1 ((mkStShpW n0N, sendShW), prfIdealShpW n0N))
        (rawMkLift1 (mkSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkShort_rawMkLift1 pqMkHooksShort rfl (mkSendLegSendHC S K_on K_ro opk) _ _ ?_
  unfold mkSendLegSendHC finishPreparedSendMkChalHC sampleMkSendChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    evalLegCompRec_bind, evalLegCompRec_ite, evalLegCompRec_caseOpt, evalLegCompRec_liftPrimComp]
  cases opk <;> krfl

theorem eval_mkSendSend_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((prfRespSendOutH S, mkStShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true tsSend
        (env1 ((mkStShpH n0N, sendShH), prfIdealShpH n0N))
        (rawMkLift1 (mkSendLegSendHC S K_on K_ro opk))) = true := by
  refine checkHon1_rawMkLift1 pqMkHooksHonest rfl (mkSendLegSendHC S K_on K_ro opk) _ _ _ ?_
  unfold mkSendLegSendHC finishPreparedSendMkChalHC sampleMkSendChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    evalLegCompRec_bind, evalLegCompRec_ite, evalLegCompRec_caseOpt, evalLegCompRec_liftPrimComp]
  cases opk <;> krfl

theorem eval_mkSendRecv_dom (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkWp1 ((prfRespOnOutW, mkStShpW nNext), prfIdealShpW nNext)
      2600000000 900000000 200000 0
      (evalCompR pqPrfMkIface pqMkHooksDom true (tsMkRecv opk)
        (env1 ((mkStShpW n0N, recvShW), prfIdealShpW n0N))
        (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkWp1_rawMkLift1 pqMkHooksDom rfl (mkSendLegRecvHC S K_on K_ro opk) _ _ _ _ _ _ _ ?_
  unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    evalLegCompRec_bind, evalLegCompRec_ite, evalLegCompRec_caseOpt, evalLegCompRec_liftPrimComp]
  cases opk <;> krfl

theorem eval_mkSendRecv_short32 (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkShort
      (evalCompR pqPrfMkIface pqMkHooksShort true (tsMkRecv opk)
        (env1 ((mkStShpW n0N, recvShLen32), prfIdealShpW n0N))
        (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkShort_rawMkLift1 pqMkHooksShort rfl (mkSendLegRecvHC S K_on K_ro opk) _ _ ?_
  unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    evalLegCompRec_bind, evalLegCompRec_ite, evalLegCompRec_caseOpt, evalLegCompRec_liftPrimComp]
  cases opk <;> krfl

theorem eval_mkSendRecv_hon (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((respRecvOutH S, mkStShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true (tsMkRecv opk)
        (env1 ((mkStShpH n0N, recvShH), prfIdealShpH n0N))
        (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_rawMkLift1 pqMkHooksHonest rfl (mkSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    evalLegCompRec_bind, evalLegCompRec_ite, evalLegCompRec_caseOpt, evalLegCompRec_liftPrimComp]
  cases opk <;> krfl

theorem eval_mkSendRecv_honSt (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((RShp.join authRespAtomicTy prfRespOnOutW (respRecvOutH S), mkStShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true (tsMkRecv opk)
        (env1 ((mkStShpH n0N, recvShW), prfIdealShpH n0N))
        (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_rawMkLift1 pqMkHooksHonest rfl (mkSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    evalLegCompRec_bind, evalLegCompRec_ite, evalLegCompRec_caseOpt, evalLegCompRec_liftPrimComp]
  cases opk <;> krfl

theorem eval_mkSendRecv_shortKem (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    checkHon1 (t := embedTy _) ((respRecvShortKemOutH S, mkStShpH nNext), prfIdealShpH nNext)
      (evalCompR pqPrfMkIface pqMkHooksHonest true (tsMkRecv opk)
        (env1 ((mkStShpH n0N, recvShShortH), prfIdealShpH n0N))
        (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk))) = true := by
  refine checkHon1_rawMkLift1 pqMkHooksHonest rfl (mkSendLegRecvHC S K_on K_ro opk) _ _ _ ?_
  unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    evalLegCompRec_bind, evalLegCompRec_ite, evalLegCompRec_caseOpt, evalLegCompRec_liftPrimComp]
  cases opk <;> krfl

theorem lits_finTrue (S : Setup) (K : ℕ) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (finalizeAuthM5ClosedKC true S K)) = true := by
  rw [rawMkPrimLift1, compLitsLeBI_embedPrim, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; krfl
theorem lits_slotSend (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkPrimLift1 (m5SlotSendClosedHC S K_on K_ro opk)) = true := by
  rw [rawMkPrimLift1, compLitsLeBI_embedPrim, rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; cases opk <;> krfl
theorem lits_ckSendSend (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (rawPrimLift1 (ckSendLegSendHC S K_on K_ro opk)) = true := by
  rw [rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; cases opk <;> krfl
theorem lits_ckSendRecv (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqAuthPrimIface rfl 4096 (rawPrimLift1 (ckSendLegRecvHC S K_on K_ro opk)) = true := by
  rw [rawPrimLift1, compLitsLeBI_mapComp_tlAuthPrim]; cases opk <;> krfl
theorem lits_mkSendSend (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkLift1 (mkSendLegSendHC S K_on K_ro opk)) = true := by
  rw [rawMkLift1, compLitsLeBI_mapComp_tlPrfMk]
  unfold mkSendLegSendHC finishPreparedSendMkChalHC sampleMkSendChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    legCompLitsLeB_bind, legCompLitsLeB_ite, legCompLitsLeB_caseOpt, legCompLitsLeB_liftPrimComp]
  cases opk <;> krfl
theorem lits_mkSendRecv (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    compLitsLeBI pqPrfMkIface rfl 4096 (rawMkLift1 (mkSendLegRecvHC S K_on K_ro opk)) = true := by
  rw [rawMkLift1, compLitsLeBI_mapComp_tlPrfMk]
  unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    legCompLitsLeB_bind, legCompLitsLeB_ite, legCompLitsLeB_caseOpt, legCompLitsLeB_liftPrimComp]
  cases opk <;> krfl

theorem lits_ckSendInit (S : Setup) {N0 K : ℕ} (hK : K ≤ N0) :
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) (rawPrimLift1 (ckSendInitDslK S K)) :=
  ⟨⟨(Nat.min_le_left _ _).trans hK, trivial⟩, ⟨⟨trivial, trivial⟩, compNatLitsOk_of_leBI _ rfl (Nat.zero_le N0) _ (by krfl)⟩⟩

theorem lits_mkSendInit (S : Setup) {N0 K : ℕ} (hK : K ≤ N0) :
    CompNatLitsOk pqPrfMkIface N0 (AuthAtomicSmpOk N0) (rawMkLift1 (mkSendInitDslK S K)) :=
  ⟨⟨(Nat.min_le_left _ _).trans hK, trivial⟩, ⟨⟨trivial, trivial⟩, compNatLitsOk_of_leBI _ rfl (Nat.zero_le N0) _ (by krfl)⟩⟩

theorem compLoopCaps_embedPrim {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compLoopCaps pqPrfMkIface (embedPrim msgKeyPrfOracle c) = compLoopCaps pqAuthPrimIface c := by
  induction c <;> simp [compLoopCaps, embedPrim, *]

theorem capsOk_o1_hm_hr (S : Setup) (F : AuthKindFuels) :
    F.K_on ≤ o1.eval F ∧ min F.K_on S.N_dh ≤ o1.eval F ∧ F.K_ro ≤ r1.eval F :=
  ⟨by simp [o1, FuelTag.eval], (Nat.min_le_left _ _).trans (by simp [o1, FuelTag.eval]),
   by simp [r1, FuelTag.eval]⟩

theorem capsOk_finTrue (S : Setup) (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (finalizeAuthM5ClosedKC true S F.K_on))) tsFin := by
  let m := min F.K_on S.N_dh
  rw [rawMkPrimLift1, compLoopCaps_embedPrim, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim,
    show legCompLoopCaps primI0 (finalizeAuthM5ClosedKC true S F.K_on) =
      [m, m, m, m, 4 * m, 4 * m, 4 * m, 4 * m, 4 * m, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on] by krfl]
  have h1 : F.K_on ≤ o1.eval F := by simp [o1, FuelTag.eval]
  have hm : m ≤ o1.eval F := (Nat.min_le_left _ _).trans h1
  have hm4 : 4 * m ≤ o4.eval F := by have := Nat.min_le_left F.K_on S.N_dh; simp only [m, o4, FuelTag.eval]; omega
  exact ⟨hm, hm, hm, hm, hm4, hm4, hm4, hm4, hm4, h1, h1, h1, h1, h1, h1, h1, trivial⟩

private theorem capsOk_send18 (S : Setup) (F : AuthKindFuels) :
    CapsOk F (let m := min F.K_on S.N_dh
      [F.K_on, F.K_on, m, m, F.K_on, m, F.K_on, m, F.K_on, m, m, F.K_on, F.K_on, m, m, m, F.K_ro, F.K_ro]) tsSend := by
  obtain ⟨h1, hm, hr⟩ := capsOk_o1_hm_hr S F
  exact ⟨h1, h1, hm, hm, h1, hm, h1, hm, h1, hm, hm, h1, h1, hm, hm, hm, hr, hr, trivial⟩

theorem capsOk_slotSend (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (m5SlotSendClosedHC S F.K_on F.K_ro opk))) tsSend := by
  rw [rawMkPrimLift1, compLoopCaps_embedPrim, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim,
    show legCompLoopCaps primI0 (m5SlotSendClosedHC S F.K_on F.K_ro opk) =
      let m := min F.K_on S.N_dh
      [F.K_on, F.K_on, m, m, F.K_on, m, F.K_on, m, F.K_on, m, m, F.K_on, F.K_on, m, m, m, F.K_ro, F.K_ro] by
        cases opk <;> krfl]
  exact capsOk_send18 S F

theorem capsOk_ckSendSend (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 (ckSendLegSendHC S F.K_on F.K_ro opk))) tsSend ∧
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (ckSendLegSendHC S F.K_on F.K_ro opk))) tsSend := by
  rw [rawMkPrimLift1, compLoopCaps_embedPrim, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim,
    show legCompLoopCaps primI0 (ckSendLegSendHC S F.K_on F.K_ro opk) =
      let m := min F.K_on S.N_dh
      [F.K_on, F.K_on, m, m, F.K_on, m, F.K_on, m, F.K_on, m, m, F.K_on, F.K_on, m, m, m, F.K_ro, F.K_ro] by
        cases opk <;> krfl]
  exact ⟨capsOk_send18 S F, capsOk_send18 S F⟩

theorem capsOk_ckSendRecv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqAuthPrimIface (rawPrimLift1 (ckSendLegRecvHC S F.K_on F.K_ro opk))) (tsCkRecv opk) ∧
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkPrimLift1 (ckSendLegRecvHC S F.K_on F.K_ro opk))) (tsCkRecv opk) := by
  obtain ⟨h1, hm, hr⟩ := capsOk_o1_hm_hr S F
  rw [rawMkPrimLift1, compLoopCaps_embedPrim, rawPrimLift1, compLoopCaps_mapComp_tlAuthPrim,
    show legCompLoopCaps primI0 (ckSendLegRecvHC S F.K_on F.K_ro opk) =
      let m := min F.K_on S.N_dh
      [F.K_on, m] ++ List.replicate (if opk then 5 else 4) F.K_on ++
        [m, m, F.K_ro, F.K_ro, F.K_on, F.K_on, m, m, m, m] by cases opk <;> krfl]
  have hC : CapsOk F (let m := min F.K_on S.N_dh
      [F.K_on, m] ++ List.replicate (if opk then 5 else 4) F.K_on ++
        [m, m, F.K_ro, F.K_ro, F.K_on, F.K_on, m, m, m, m]) (tsCkRecv opk) := by
    cases opk
    · exact ⟨h1, hm, h1, h1, h1, h1, hm, hm, hr, hr, h1, h1, hm, hm, hm, hm, trivial⟩
    · exact ⟨h1, hm, h1, h1, h1, h1, h1, hm, hm, hr, hr, h1, h1, hm, hm, hm, hm, trivial⟩
  exact ⟨hC, hC⟩

theorem capsOk_mkSendSend (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkLift1 (mkSendLegSendHC S F.K_on F.K_ro opk))) tsSend := by
  rw [rawMkLift1, compLoopCaps_mapComp_tlPrfMk,
    show legCompLoopCaps mkI0 (mkSendLegSendHC S F.K_on F.K_ro opk) =
      let m := min F.K_on S.N_dh
      [F.K_on, F.K_on, m, m, F.K_on, m, F.K_on, m, F.K_on, m, m, F.K_on, F.K_on, m, m, m, F.K_ro, F.K_ro] by
        unfold mkSendLegSendHC finishPreparedSendMkChalHC sampleMkSendChalKC
        simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
          legCompLoopCaps_bind, legCompLoopCaps_ite, legCompLoopCaps_caseOpt, legCompLoopCaps_liftPrimComp]
        cases opk <;> krfl]
  exact capsOk_send18 S F

theorem capsOk_mkSendRecv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqPrfMkIface (rawMkLift1 (mkSendLegRecvHC S F.K_on F.K_ro opk))) (tsMkRecv opk) := by
  obtain ⟨h1, hm, hr⟩ := capsOk_o1_hm_hr S F
  rw [rawMkLift1, compLoopCaps_mapComp_tlPrfMk,
    show legCompLoopCaps mkI0 (mkSendLegRecvHC S F.K_on F.K_ro opk) =
      let m := min F.K_on S.N_dh
      [F.K_on, m] ++ List.replicate (if opk then 5 else 4) F.K_on ++
        [m, m, F.K_ro, F.K_ro, F.K_on, F.K_on, F.K_on, F.K_ro, F.K_ro, F.K_on, F.K_on, m, m, m, m] by
        unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
        simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
          legCompLoopCaps_bind, legCompLoopCaps_ite, legCompLoopCaps_caseOpt, legCompLoopCaps_liftPrimComp]
        cases opk <;> krfl]
  cases opk
  · exact ⟨h1, hm, h1, h1, h1, h1, hm, hm, hr, hr, h1, h1, h1, hr, hr, h1, h1, hm, hm, hm, hm, trivial⟩
  · exact ⟨h1, hm, h1, h1, h1, h1, h1, hm, hm, hr, hr, h1, h1, h1, hr, hr, h1, h1, hm, hm, hm, hm, trivial⟩

private theorem compQPredRec_dispatchAuthQ_t {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {P : I.Tag → Bool} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {q : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11}
    (h0 : compQPredRec I P a0 = true) (h1 : compQPredRec I P a1 = true)
    (h2 : compQPredRec I P a2 = true) (h3 : compQPredRec I P a3 = true)
    (h4 : compQPredRec I P a4 = true) (h5 : compQPredRec I P a5 = true)
    (h6 : compQPredRec I P a6 = true) (h7 : compQPredRec I P a7 = true)
    (h8 : compQPredRec I P a8 = true) (h9 : compQPredRec I P a9 = true)
    (h10 : compQPredRec I P a10 = true) (h11 : compQPredRec I P a11 = true) :
    compQPredRec I P (dispatchAuthQ (I := I) (Γ := Γ) (out := out) q a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) = true := by
  rw [compQPredRec_dispatchAuthQ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; rfl

private theorem compQPredRec_shadowArmC_t {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {P : I.Tag → Bool} {sh A St R : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {arm : Comp pqAtomicOps I (A :: St :: Γ) (.prod R St)}
    (h : compQPredRec I P arm = true) : compQPredRec I P (shadowArmC (sh := sh) arm) = true := by
  rw [compQPredRec_shadowArmC]; exact h

private theorem compQPredRec_shadowBindC_t {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {P : I.Tag → Bool} {sh A St R t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (A :: St :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: A :: St :: Γ) (.prod R St)}
    (hp : compQPredRec I P pre = true) (hq : compQPredRec I P post = true) :
    compQPredRec I P (shadowBindC pre post) = true := by
  rw [compQPredRec_shadowBindC, hp, hq]; rfl

private theorem compQPredRec_liftPrim_t {P : pqAuthPrimIface.Tag → Bool} {a r : PT}
    {c : Comp pqxdhOps primI0 [a] r} {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (h : legCompQPredRec primI0 (legPrimTagPred P) c = true) :
    compQPredRec pqAuthPrimIface P (liftM5Comp1 tlAuthPrim c e) = true :=
  (compQPredRec_liftM5Comp1 tlAuthPrim P c e).trans ((compQPredRec_mapComp_tlAuthPrim P c).trans h)

private theorem compQPredRec_liftMk_t {P : pqPrfMkIface.Tag → Bool} {a r : PT}
    {c : Comp pqxdhOps mkI0 [a] r} {Γ : List (Ty pqAtomicSig)} {e : Expr pqAtomicOps Γ (embedTy a)}
    (h : legCompQPredRec mkI0 (legMkTagPred P) c = true) :
    compQPredRec pqPrfMkIface P (liftM5Comp1 tlPrfMk c e) = true :=
  (compQPredRec_liftM5Comp1 tlPrfMk P c e).trans ((compQPredRec_mapComp_tlPrfMk P c).trans h)

private theorem mkSendLegSend_inRange (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    legCompQPredRec mkI0 (legMkTagPred (prfMkTagInRangeB tightWidths)) (mkSendLegSendHC S K_on K_ro opk) = true := by
  unfold mkSendLegSendHC finishPreparedSendMkChalHC sampleMkSendChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    legCompQPredRec_bind, legCompQPredRec_ite, legCompQPredRec_caseOpt, legCompQPredRec_liftPrimComp]
  cases opk <;> krfl

private theorem mkSendLegRecv_inRange (S : Setup) (K_on K_ro : ℕ) (opk : Bool) :
    legCompQPredRec mkI0 (legMkTagPred (prfMkTagInRangeB tightWidths)) (mkSendLegRecvHC S K_on K_ro opk) = true := by
  unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
  simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
    legCompQPredRec_bind, legCompQPredRec_ite, legCompQPredRec_caseOpt, legCompQPredRec_liftPrimComp]
  cases opk <;> krfl

theorem ckSend_inRange_all (S : Setup) (b : QueryBudget) :
    compQPred (authPTagInRangeB tightWidths) (clampPhase1 (prfCkSend1KeyKindProgH S b).init) = true ∧
    compQPred (authPTagInRangeB tightWidths) (prfCkSend1KeyKindProgH S b).handle = true ∧
    compQPred (authPTagInRangeB tightWidths) (prfCkSend1KeyKindProgH S b).finish = true := by
  refine ⟨by krfl, ?_, by rw [compQPred_eq_rec]; krfl⟩
  rw [compQPred_eq_rec]
  unfold prfCkSend1KeyKindProgH; dsimp only; unfold ckSendKindHandleCH
  exact compQPredRec_dispatchAuthQ_t
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowBindC_t (compQPredRec_liftPrim_t (by as_aux_lemma => krfl)) (by as_aux_lemma => krfl))
    (compQPredRec_shadowBindC_t (compQPredRec_liftPrim_t (by as_aux_lemma => krfl)) (by as_aux_lemma => krfl))
    (compQPredRec_shadowBindC_t (compQPredRec_liftPrim_t (by as_aux_lemma => krfl)) (by as_aux_lemma => krfl))
    (compQPredRec_shadowBindC_t (compQPredRec_liftPrim_t (by as_aux_lemma => krfl)) (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t rfl)
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))

theorem mkSend_inRange_all (S : Setup) (b : QueryBudget) :
    compQPred (prfMkTagInRangeB tightWidths) (prfMkSend1KeyKindProgH S b).init = true ∧
    compQPred (prfMkTagInRangeB tightWidths) (prfMkSend1KeyKindProgH S b).handle = true ∧
    compQPred (prfMkTagInRangeB tightWidths) (prfMkSend1KeyKindProgH S b).finish = true := by
  refine ⟨by krfl, ?_, by rw [compQPred_eq_rec]; krfl⟩
  rw [compQPred_eq_rec]
  unfold prfMkSend1KeyKindProgH; dsimp only; unfold mkSendKindHandleCH
  exact compQPredRec_dispatchAuthQ_t
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowBindC_t (compQPredRec_liftMk_t (mkSendLegSend_inRange S _ _ true)) (by as_aux_lemma => krfl))
    (compQPredRec_shadowBindC_t (compQPredRec_liftMk_t (mkSendLegSend_inRange S _ _ false)) (by as_aux_lemma => krfl))
    (compQPredRec_shadowBindC_t (compQPredRec_liftMk_t (mkSendLegRecv_inRange S _ _ true)) (by as_aux_lemma => krfl))
    (compQPredRec_shadowBindC_t (compQPredRec_liftMk_t (mkSendLegRecv_inRange S _ _ false)) (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))
    (compQPredRec_shadowArmC_t rfl)
    (compQPredRec_shadowArmC_t (by as_aux_lemma => krfl))

end PrfShapeKrflCerts

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic
