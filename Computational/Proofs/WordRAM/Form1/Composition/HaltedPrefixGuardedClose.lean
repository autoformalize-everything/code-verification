/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (compFullEMFInst / prefixLiftQueryCodecSpecInst in signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (haltedPurePrefixRed2Guarded in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
-- proof-setup: allow-public-import (PrefixCanonicalInv / GuardedPrefixReachOK in signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
public import Computational.Proofs.WordRAM.Compile.Interface -- proof-setup: allow-public-import gsupp, wireEval in guarded_handlePost_ser_time_le
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer -- proof-setup: allow-public-import bhRespPairSer in guarded_handlePost_ser_time_le
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer -- proof-setup: allow-public-import prefixLiftAnsPred in guarded_handlePost_ser_time_le
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst -- proof-setup: allow-public-import e2eTargetGameCodecSat in guarded_handlePost_ser_time_le
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK -- proof-setup: allow-public-import prefixQTot in guarded_handlePost_ser_time_le
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat -- proof-setup: allow-public-import PrefixReach2Inv in guarded_handlePost_ser_time_le
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD -- proof-setup: allow-public-import PrefixExecSigmaTy, bhQueryTightTD in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1 -- proof-setup: allow-public-import hwPos in guarded_handlePost_ser_time_le
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2 -- proof-setup: allow-public-import prefixLiftIface in guarded_handlePost_ser_time_le
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.LiftCompileJ

/-!
# Guarded 2-Stage `#67 COMP-SESS-1` Master Closer (`HaltedPrefixGuardedClose`)

Untrusted, proofs only (`Computational/Proofs/`). Compiles the bundle-guarded 2-stage reduction
`Rp' := haltedPurePrefixRed2Guarded`: tight AST size/node/cost bounds, `.roQuery` `compCostAtL`/
`exactX` bounds, guarded serializer budgets (`guardedTDS`, `guardedTSP`, `guardedTSR`,
`guardedTSO`) + `guarded_handlePost_ser_time_le`, and `guardedRC2Of`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (e2eOps e2eSig smQT)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec LawfulBitCodec OracleRangeCodec RAMWidthOK RAMWordWindow ShortAnsAt)
open _root_.ReductionDsl (Comp E2ESessionTag Env Expr GameCodec GhostStT Iface Ops Sig
  TwoStageCostedReduction Ty Var atomicE2EOps atomicPureOps atomicSig e2eSessionTargetIface
  keyIndQT keyIndQenc prefixCtxT recvResultDec sidT smRT)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT atomicSmRT)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (defaultPrefixCtxHaltedE
  defaultPrefixCtxHaltedE_cost drvSetBitHaltedE drvSetBitHaltedE_cost drvTy emptyDrvStateHaltedE
  emptyDrvStateHaltedE_cost extSmStepHaltedC localStartHaltedClampedC sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (liftSessionComp)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixKiStepHaltedC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (forwardExtSmC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftRen renComp
  renExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl
  TEmbed guardQ inlRed2 liftC liftE liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE modelPE modelPP)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode bits_pos exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2 size_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhRespPairSer
  bhRespPairSer_tS_le compNatRC2SaveQ)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (prefixLiftAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL compNodes_le_size
  e2eRawTbl_post_size_le35 exprCostAtL five12_le_sessionIOBound redsHalted_prefixRed_size_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
  (bhAnsBudgetTight_le_sessionIOBound compNatFB compNatHB compNatTDC compNatTDF compNatTDI
    compNatTDR compNatTSC compNatTSF compNatTSI encode_bhG_range_le_of_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (bhAns_of_prefixHandleAnsPost
  prefixHandleAnsPost_guard_dflt prefixQTot two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  guardPurePrefixRed2 guardPurePrefixRed2_size_le haltedPurePrefixRed2Guarded qEncBundle32OkPureE
  qEncBundle32OkPureE_eval qEncBundle32OkPureE_roQuery_costAtL_le
  qEncBundle32OkPureE_roQuery_exprExtra_eq_zero)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (PrefixReach2Inv)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp
  (PrefixKiRespLenInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
  (prefixKiPostArm_kiRespLen prefixStartPostArm_kiRespLen)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (CSuppNF PSuppNF
  gsupp_liftPureRed2_phases lowerPrefixOpC lowerPrefixOpC_bind lowerPrefixOpC_caseSum_of_qFree
  lowerPrefixOpC_ite_of_qFree lowerPrefixOpC_ret_of_qFree prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixReach2 PrefixReach2Sem PrefixStateSem prefixReach2_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  bhQueryTightTD bhRespPairSer_time_tight48_sm prefixSat_roQuery_compCostAtL_le
  prefix_XS1_XS2_roQuery_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn
  extSmStepHaltedC_psupp_gen haltedStepLocalSm_prefixSmSem liftPfxExpr
  mprimGuardOn_prefixLiftAnsPred two_prefixQTot_add_two_le_144)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (atomicE2EOps_one_le_cost hwPos
  liftC_cost_le60 modelRawTbl_postLe60)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  e2eSessionTargetIfaceR liftPureRed2 prefixLiftIface prefixSampCode)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compUnInl_cost
  pureifyRed2_size)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionAnsFwd e2eSessionToQ)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)

local instance instBitCodecBhRange {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

/-! ## §1. Tight `Rp'` AST Size, Nodes, Endpoint Phase Costs, & `.roQuery` Bounds -/

section GuardedAstBounds

private theorem inlR_cost_eq {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} {stbl : SampQTbl I T'} (Rt : RestQ S₀ T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O (withOpQ I Emb tbl stbl) Γ t) :
    (Comp.inlR _ Rt c).cost = c.cost := by
  induction c <;> simp_all [Comp.inlR, Comp.cost, Iface.addRest]

@[simp] private theorem inlR_size_local {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} {stbl : SampQTbl I T'} (Rt : RestQ S₀ T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O (withOpQ I Emb tbl stbl) Γ t) :
    (Comp.inlR _ Rt c).size = c.size := by
  induction c <;> simp_all [Comp.inlR, Comp.size, Iface.addRest]

private theorem expr_one_le_size_local {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) : 1 ≤ e.size := by
  cases e with
  | nat n => have := bits_pos n; simp only [Expr.size]; omega
  | mulK k _ | divK k _ | modK k _ => have := bits_pos k; simp only [Expr.size]; omega
  | _ => simp only [Expr.size]; omega

@[simp] private theorem expr_renameM_size_local {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)}
    {t : Ty S₀} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    (e.renameM f).size = e.size := by
  induction e generalizing Γ₂ <;> simp_all [Expr.renameM, Expr.size]

@[simp] private theorem comp_renameM_size_local {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) :
    (c.renameM f).size = c.size := by
  induction c generalizing Γ₂ <;> simp_all [Comp.renameM, Comp.size]

@[simp] private theorem opQ_postE_size_local {S₀ : Sig} {O : Ops S₀} {ι' : Type}
    {T' : OracleSpec ι'} {o : O.Op} (io : OpQ O T' o) (Γ : List (Ty S₀)) :
    (io.postE Γ).size = io.post.size :=
  expr_renameM_size_local _ io.post

private theorem liftE_size_le40_local {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), ((tbl o).get h).post.size ≤ 35)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).size ≤ 40 * e.size := by
  induction e with
  | var _ | unit | bool _ | none | nil => simp only [liftE, Comp.size, Expr.size]; omega
  | nat n => have := bits_pos n; simp only [liftE, Comp.size, Expr.size]; omega
  | @op Γ' o a iha =>
      have ha1 := expr_one_le_size_local a; unfold liftE
      split_ifs with h
      · simp only [Comp.size, Expr.size]
        have hp : (((tbl o).get h).postE Γ').size ≤ 35 :=
          (opQ_postE_size_local ((tbl o).get h) Γ').le.trans (hpost o h)
        have hstep : 1 + 1 + ((((tbl o).get h).postE Γ').size + 1) + 1 ≤ 39 :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hp 1) (1 + 1)) 1
        exact (Nat.add_le_add_right (Nat.add_le_add iha hstep) 1).trans (by omega)
      · simp only [guardQ]; split_ifs <;> simp only [Comp.size, Expr.size] <;> omega
  | mulK k a iha | divK k a iha | modK k a iha =>
      have := bits_pos k; have := expr_one_le_size_local a
      simp only [liftE, guardQ]; split_ifs <;> simp only [Comp.size, Expr.size] <;> omega
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha =>
      have := expr_one_le_size_local a
      simp only [liftE, guardQ]; split_ifs <;> simp only [Comp.size, Expr.size] <;> omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb
  | mapB _ a b iha ihb =>
      have := expr_one_le_size_local a; have := expr_one_le_size_local b
      simp only [liftE, guardQ]
      split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, comp_renameM_size_local] <;> omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      have := expr_one_le_size_local a; have := expr_one_le_size_local b
      have := expr_one_le_size_local c
      simp only [liftE, guardQ]
      split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, Comp.wk2,
        comp_renameM_size_local] <;> omega

private theorem liftC_size_le80_local {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), ((tbl o).get h).post.size ≤ 35)
    (hstbl : ∀ s, stbl s = none) {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).size ≤ 80 * c.size := by
  induction c with
  | ret e => have := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost e; simp only [liftC, Comp.size]; omega
  | bind _ _ _ _ => simp only [liftC, Comp.size]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _ =>
      have := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost b
      simp only [liftC]; split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, comp_renameM_size_local] <;> omega
  | sample s e =>
      have := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost e
      have hs : (stbl s).isSome = false := by rw [hstbl s]; rfl
      cases hq : qFree tbl e
      · simp only [liftC, hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Comp.size, Expr.size]
        omega
      · simp only [liftC, hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Comp.size]
        exact Nat.le_mul_of_pos_left _ (by decide)
  | query _ e =>
      have := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost e
      cases hq : qFree tbl e
      · simp only [liftC, hq, Bool.false_eq_true, ↓reduceIte, Comp.size, Expr.size]; omega
      · simp only [liftC, hq, ↓reduceIte, Comp.size]
        exact Nat.le_mul_of_pos_left _ (by decide)
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
      have := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost e
      simp only [liftC]; split_ifs <;> simp only [Comp.size, Expr.size, comp_renameM_size_local] <;> omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
      have := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost l
      have := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost mk
      simp only [liftC]; split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, comp_renameM_size_local] <;> omega

/-- Tight `Rp'.size ≤ 108,000,000` and `∑ compNodes Rp'.phase ≤ 108,000,000`. -/
theorem haltedPurePrefixRed2Guarded_tight_size_and_nodes_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO))
      nIO) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    Rp'.size ≤ 108000000 ∧
      compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
        compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤ 108000000 := by
  intro qDR qInst Rp'
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  have hUn : R_orig.size ≤ 1349600 :=
    redsHalted_prefixRed_size_le S ℓ Pt MP.P MP.sp.C MP.sp.K qep w nIO hWin.2 b qStart
      qs hk hW (decT := MP.sp.decT) (encT := MP.sp.encT)
  have hRpSz : (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).size ≤
      107968000 := by
    let R_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R_orig)
    have hp := e2eRawTbl_post_size_le35 ℓ Pt (modelPE ℓ Pt (SessG ℓ)) (modelPP ℓ Pt (SessG ℓ))
      MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
    have hL : (liftPureRed2 MP R_sat).size ≤ 80 * R_sat.size := by
      refine (pureifyRed2_size _ _).le.trans ?_
      have h80 := fun {Γ t} (c : Comp _ _ Γ t) => liftC_size_le80_local
        (I := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w (hwPos hWin)))
        (Emb := modelE ℓ Pt (SessG ℓ)) (noStbl _) hp (fun _ => rfl) c
      have h1 := h80 R_sat.init; have h2 := h80 R_sat.handlePre; have h3 := h80 R_sat.chDone
      have h4 := h80 R_sat.resume; have h5 := h80 R_sat.handlePost; have h6 := h80 R_sat.finish
      dsimp only [liftRestRed2, inlRed2, liftRed2, TwoStageCostedReduction.size]
      simp only [inlR_size_local]
      have hsum : R_sat.size = R_sat.init.size + R_sat.handlePre.size + R_sat.chDone.size +
          R_sat.resume.size + R_sat.handlePost.size + R_sat.finish.size := rfl
      dsimp only [modelRawTbl] at *; linarith [h1, h2, h3, h4, h5, h6, hsum]
    have hEq : R_sat.size = R_orig.size := size_reSampR2 _ R_orig
    change (liftPureRed2 MP R_sat).size ≤ 107968000; omega
  have hG : Rp'.size ≤
      (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).size + 400 :=
    guardPurePrefixRed2_size_le S ℓ w _
  have := compNodes_le_size Rp'.init; have := compNodes_le_size Rp'.handlePre
  have := compNodes_le_size Rp'.chDone; have := compNodes_le_size Rp'.resume
  have := compNodes_le_size Rp'.handlePost; have := compNodes_le_size Rp'.finish
  have : Rp'.init.size + Rp'.handlePre.size + Rp'.chDone.size + Rp'.resume.size +
      Rp'.handlePost.size + Rp'.finish.size = Rp'.size := rfl
  clear_value qDR qInst Rp' R_orig; exact ⟨by omega, by omega⟩

private theorem guarded_init_cd_res_cost_le_of_red {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    let Rp' := guardPurePrefixRed2 S ℓ w
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))
    Rp'.init.cost ≤ 122 * (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R.init).cost ∧
      Rp'.chDone.cost ≤ 122 * (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R.chDone).cost ∧
      Rp'.resume.cost ≤ 122 * (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R.resume).cost := by
  intro Rp'
  have h1 := atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  have hP60 := modelRawTbl_postLe60 ℓ Pt (SessG ℓ) MP
  let I_rs := e2eSessionTargetIfaceR ℓ Pt w hw0
  have hB : ∀ {Γ t} (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t),
      (liftC I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c)).cost ≤
        122 * (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c).cost :=
    fun c => (liftC_cost_le60 h1 hP60 _).2
  exact ⟨((compUnInl_cost _ _).trans ((compUnInl_cost _ _).trans (inlR_cost_eq _ _))).le.trans (hB R.init),
    ((compUnInl_cost _ _).trans ((compUnInl_cost _ _).trans (inlR_cost_eq _ _))).le.trans (hB R.chDone),
    ((compUnInl_cost _ _).trans ((compUnInl_cost _ _).trans (inlR_cost_eq _ _))).le.trans (hB R.resume)⟩

/-- Constant upper bounds on `Rp'.init.cost`, `Rp'.chDone.cost`, and `Rp'.resume.cost`. -/
theorem haltedPurePrefixRed2Guarded_init_cd_res_cost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).init.cost ≤ 7500 ∧
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).chDone.cost ≤ 20000 ∧
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume.cost ≤ 13000 := by
  let R := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  obtain ⟨hI, hC, hR⟩ := guarded_init_cd_res_cost_le_of_red S ℓ MP w hw0 R
  have hi0 := emptyDrvStateHaltedE_cost (S := S) (ℓ := ℓ) (Pt := Pt)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (Γ := [.unit]) (.bool false)
  have hc0 := defaultPrefixCtxHaltedE_cost (ℓ := ℓ) (Pt := Pt)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool])
  have hr0 := drvSetBitHaltedE_cost (S := S) (ℓ := ℓ) (Pt := Pt)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (Γ := [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]) (.fst .v0) .v2
  have hIc : (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R.init).cost ≤ 60 := by
    change (Expr.pair (Γ := [.unit]) .unit
      (.pair (emptyDrvStateHaltedE (S := S) (ℓ := ℓ) (Pt := Pt) (.bool false))
        (.nil (t := sessHTy ℓ Pt)))).cost + 1 ≤ 60
    dsimp only [Expr.cost] at hi0 ⊢; omega
  have hCc : (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R.chDone).cost ≤ 163 := by
    change (defaultPrefixCtxHaltedE (ℓ := ℓ) (Pt := Pt)
      (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool])).cost + 1 ≤ 163
    omega
  have hRc : (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R.resume).cost ≤ 106 := by
    change (Expr.pair (Γ := [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool])
      (t := (e2eTargetGameCodec S ℓ Pt).R) (.inl (.inr .v1))
      (.pair (drvSetBitHaltedE (S := S) (ℓ := ℓ) (Pt := Pt) (.fst .v0) .v2)
        (.snd .v0))).cost + 1 ≤ 106
    dsimp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2] at hr0 ⊢; omega
  exact ⟨hI.trans (by omega), hC.trans (by omega), hR.trans (by omega)⟩

private theorem guardPurePrefixRed2_roQuery_ite_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (s : Rp.σ.denote) (sec : SignalPqxdh.Bytes)
    (M : ∀ {Γ t}, Comp (atomicPureOps ℓ Pt) I Γ t → Env Γ → ℕ)
    (E0 : Expr (atomicPureOps ℓ Pt) [Rp.σ, (e2eTargetGameCodec S ℓ Pt).Q] .bool →
      Env [Rp.σ, (e2eTargetGameCodec S ℓ Pt).Q] → ℕ) (c0 B0 B1 : ℕ)
    (hIte : ∀ {t} (g : Expr (atomicPureOps ℓ Pt) [Rp.σ, (e2eTargetGameCodec S ℓ Pt).Q] .bool)
      (c1 c2 : Comp (atomicPureOps ℓ Pt) I [Rp.σ, (e2eTargetGameCodec S ℓ Pt).Q] t) ρ,
      M (.ite g c1 c2) ρ = E0 g ρ + (if g.eval ρ = true then M c1 ρ else M c2 ρ) + c0)
    (hE0 : E0 (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) +
      B0 + c0 ≤ B1)
    (hPre : M Rp.handlePre
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ B0)
    (hPost : M Rp.handlePost
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ B0) :
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Rp' := guardPurePrefixRed2 S ℓ w Rp
    M Rp'.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ B1 ∧
      M Rp'.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ B1 := by
  intro Cd Rp'
  let ρ0 : Env [Rp.σ, (e2eTargetGameCodec S ℓ Pt).Q] :=
    .cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)
  have hev' : (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval ρ0 = true :=
    qEncBundle32OkPureE_eval (Pt := Pt) S ℓ w (σ := Rp.σ) s (.inl (.inl (.roQuery sec)))
  refine ⟨(hIte _ _ _ ρ0).trans_le ?_, (hIte _ _ _ ρ0).trans_le ?_⟩
  · rw [hev']; simp only [↓reduceIte]; exact (Nat.add_le_add_right (Nat.add_le_add_left hPre _) _).trans hE0
  · rw [hev']; simp only [↓reduceIte]; exact (Nat.add_le_add_right (Nat.add_le_add_left hPost _) _).trans hE0

/-- Unconditional `.roQuery` `compCostAtL ≤ 122 * 1690` bound on `Rp'.handlePre` and `Rp'.handlePost`. -/
theorem guarded_roQuery_compCostAtL_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (sec : SignalPqxdh.Bytes) :
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1690 ∧
      compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1690 := by
  have hSat := prefixSat_roQuery_compCostAtL_le S ℓ MP qep w hw0 b qStart qDR qInst k s sec
  let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
  have hg : exprCostAtL (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ 20 :=
    qEncBundle32OkPureE_roQuery_costAtL_le (Pt := Pt) S ℓ w (σ := PrefixExecSigmaTy S ℓ Pt) s sec
  exact guardPurePrefixRed2_roQuery_ite_le S ℓ w Rp s sec
    (fun c ρ => compCostAtL c ρ) (fun g ρ => exprCostAtL g ρ) 1 (122 * 1689) (122 * 1690)
    (fun _ _ _ _ => rfl) (by omega) hSat.1 hSat.2

/-- Unconditional `.roQuery` `exactX` bound on `Rp'.handlePre` and `Rp'.handlePost`. -/
theorem guarded_XS1_XS2_roQuery_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (sec : SignalPqxdh.Bytes) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
    exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * qlen + 10 * w + 1600000 ∧
      exactX qcs.A E EC Rp'.handlePost
          (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * qlen + 10 * w + 1600000 := by
  have hSat := prefix_XS1_XS2_roQuery_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr
    b qStart qDR qInst k s sec
  let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  have hgX : exprExtra (compFullEMFInst ℓ Pt w hWin) (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) = 0 :=
    qEncBundle32OkPureE_roQuery_exprExtra_eq_zero (Pt := Pt) S ℓ w hWin
      (σ := PrefixExecSigmaTy S ℓ Pt) s sec
  exact guardPurePrefixRed2_roQuery_ite_le S ℓ w Rp s sec
    (fun c ρ => exactX _ (compFullEMFInst ℓ Pt w hWin) _ c ρ)
    (fun g ρ => exprExtra (compFullEMFInst ℓ Pt w hWin) g ρ) 0 _ _
    (fun _ _ _ _ => by dsimp only [exactX]; omega) (by omega) hSat.1 hSat.2

end GuardedAstBounds

/-! ## §2. Guarded Serializer Budgets, `guarded_handlePost_ser_time_le`, & `guardedRC2Of` -/

section GuardedRC2AndBudgets

@[expose] def guardedTDS (w nIO : ℕ) : ℕ := bhQueryTightTD w nIO
@[expose] def guardedTSP (nIO : ℕ) : ℕ := 48 * nIO + 9000000
@[expose] def guardedTSR : ℕ := 9000000
@[expose] def guardedTSO (nIO : ℕ) : ℕ := 48 * nIO + 9000000

private def ExtSmRespCap (ℓ capS : ℕ) {Pt : Type} [BitCodec Pt]
    (r : (atomicSmRT ℓ Pt).denote) : Prop :=
  (BitCodec.encode r.1).length ≤ capS ∧
    (BitCodec.encode (r.2.1.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))).length ≤ capS ∧
    (BitCodec.encode r.2.2).length ≤ capS

private theorem respPair_time_le_guardedTSO_of_shortAnsAt {S : Setup} {ℓ qep w n : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤
      guardedTSO (sessionIOBound ℓ qep n) := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have hEnc : (@BitCodec.encode _ (OracleRangeCodec.codec _) _).length ≤ 2 ^ 17 :=
      encode_bhG_range_le_of_shortAnsAt (.inl (.inl kq)) _ hSh
    exact (bhRespPairSer_tS_le S ℓ w Pt (.inl (.inl kq)) r
      (by dsimp only [e2eTargetGameCodecSat] at hEnc; exact hEnc)).trans
      (by dsimp only [guardedTSO]; omega)
  · have hEnc : (@BitCodec.encode _ (OracleRangeCodec.codec _) _).length ≤ 2 ^ 17 :=
      encode_bhG_range_le_of_shortAnsAt (.inl (.inr cq)) _ hSh
    exact (bhRespPairSer_tS_le S ℓ w Pt (.inl (.inr cq)) r
      (by dsimp only [e2eTargetGameCodecSat] at hEnc; exact hEnc)).trans
      (by dsimp only [guardedTSO]; omega)
  · have hEnc := (encode_bhG_range_le_of_shortAnsAt (.inr ⟨i, sq⟩) _ hSh).trans
      (bhAnsBudgetTight_le_sessionIOBound S ℓ qep n (.inr ⟨i, sq⟩))
    have ht : (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩), r) ≤
        48 * (@BitCodec.encode ((BhG S ℓ).Range (.inr ⟨i, sq⟩))
          (OracleRangeCodec.codec _) ((e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, sq⟩) r)).length +
          1200 :=
      bhRespPairSer_time_tight48_sm S ℓ w Pt (π := []) (by decide) i sq r
    have hmul := Nat.mul_le_mul_left 48 hEnc
    dsimp only [guardedTSO]; omega

private theorem addOracleSigma_encode_eq {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    [OracleRangeCodec W₁] [OracleRangeCodec W₂]
    (h₁ : ∀ q (r : W₁.Range q), BitCodec.encode (⟨q, r⟩ : Σ q', W₁.Range q') =
        BitCodec.encode q ++ @BitCodec.encode _ (OracleRangeCodec.codec q) r)
    (h₂ : ∀ q (r : W₂.Range q), BitCodec.encode (⟨q, r⟩ : Σ q', W₂.Range q') =
        BitCodec.encode q ++ @BitCodec.encode _ (OracleRangeCodec.codec q) r) :
    ∀ q (r : (W₁ + W₂).Range q), BitCodec.encode (⟨q, r⟩ : Σ q', (W₁ + W₂).Range q') =
        BitCodec.encode q ++ @BitCodec.encode _ (OracleRangeCodec.codec q) r
  | .inl q, r => by
      change false :: _ = (false :: _) ++ _; rw [h₁ q r, List.cons_append]
  | .inr q, r => by
      change true :: _ = (true :: _) ++ _; rw [h₂ q r, List.cons_append]

private theorem encode_sessG_range_le_of_shortAnsAt {ℓ capS : ℕ}
    (sq : (SessG ℓ).Domain) (a : (SessG ℓ).Range sq)
    (h : ShortAnsAt (SessG ℓ) (fun _ => capS) sq a) :
    (@BitCodec.encode ((SessG ℓ).Range sq) (OracleRangeCodec.codec sq) a).length ≤ capS := by
  have hSig : ∀ (q : (SessG ℓ).Domain) (r : (SessG ℓ).Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q', (SessG ℓ).Range q') =
        BitCodec.encode q ++ @BitCodec.encode _ (OracleRangeCodec.codec q) r :=
    addOracleSigma_encode_eq (addOracleSigma_encode_eq (addOracleSigma_encode_eq
      (addOracleSigma_encode_eq (fun _ _ => rfl) (fun _ _ => rfl))
      (fun _ _ => rfl)) (fun _ _ => rfl)) (fun _ _ => rfl)
  have h' : (BitCodec.encode (⟨sq, a⟩ : Σ q', (SessG ℓ).Range q')).length ≤
      (BitCodec.encode sq).length + capS := h
  rw [hSig sq a, List.length_append] at h'; omega

private theorem shortAnsAt_sessG_of_sum_inr {ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    (sq : (SessG ℓ).Domain) (a : (SessG ℓ).Range sq)
    (h : ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS) (.inr sq) a) :
    ShortAnsAt (SessG ℓ) (fun _ => capS) sq a := by
  have h' : (true :: BitCodec.encode (⟨sq, a⟩ : Σ q', (SessG ℓ).Range q')).length ≤
      (true :: BitCodec.encode sq).length + capS := h
  change (BitCodec.encode (⟨sq, a⟩ : Σ q', (SessG ℓ).Range q')).length ≤
    (BitCodec.encode sq).length + capS
  simp only [List.length_cons] at h'; omega

private theorem qFree_renExpr_local {S₀ : Sig} {O₀ : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O₀ T') {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (ξ : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O₀ Γ₁ t) :
    qFree tbl (renExpr ξ e) = qFree tbl e := by
  induction e generalizing Γ₂ <;> simp [renExpr, qFree, *]

private theorem psupp_extSm_arm {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} (g : E2ESessionTag)
    {P : Env ((e2eSessionTargetIface ℓ Pt).dom g :: Γ) → Prop}
    {retE : Expr (KO ℓ MP) ((e2eSessionTargetIface ℓ Pt).cod g ::
        (e2eSessionTargetIface ℓ Pt).dom g :: Γ) (atomicSmRT ℓ Pt)}
    (hQ : ∀ (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) (_ρt : Env Γ) y,
      (AnsPred.inl (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS))
        (Sum.inr (Sum.inr g)) x y →
      ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt g x)
        (e2eSessionAnsFwd ℓ Pt g x y))
    (hRet : ∀ y x (ρt : Env Γ),
      (@BitCodec.encode ((SessG ℓ).Range (e2eSessionToQ ℓ Pt g x))
        (OracleRangeCodec.codec _) (e2eSessionAnsFwd ℓ Pt g x y)).length ≤ capS →
      ExtSmRespCap ℓ capS (retE.eval (.cons y (.cons x ρt))))
    (hqRet : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) retE = true) :
    PSuppNF ℓ Pt MP w hw0 (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P
      (.bind (.query (I := e2eSessionTargetIface ℓ Pt) g (.var .zero)) (.ret retE))
      (fun _ sr => ExtSmRespCap ℓ capS sr) := by
  unfold PSuppNF
  rw [lowerPrefixOpC_bind,
    show lowerPrefixOpC ℓ Pt MP w hw0 (.query g (.var .zero)) =
      .query (I := prefixOpIface ℓ Pt MP w hw0) (.inr (.inr g)) (.var .zero) from rfl]
  refine CSuppNF.bind (Ra := fun ρ1 y =>
      ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt g (envHd ρ1))
        (e2eSessionAnsFwd ℓ Pt g (envHd ρ1) y))
    (CSuppNF.query _ _ fun ρ1 _ y hy => by rcases ρ1 with _ | ⟨x, ρt⟩; exact hQ x ρt y hy) ?_
  rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 retE hqRet]
  refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
  rcases ρ2 with _ | ⟨y, _ | ⟨x, ρt⟩⟩
  exact hRet y x ρt (encode_sessG_range_le_of_shortAnsAt _ _ hS)

private theorem psupp_forwardExtSm_capS {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} (h1 : 1 ≤ capS)
    {Γ₀ : List (Ty (e2eSig ℓ))} {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
    (sq0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ smQT)
    (hsq0 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) sq0) = true)
    {P' : Env Γ' → Prop} :
    PSuppNF ℓ Pt MP w hw0 (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P'
      (renComp ξ (liftSessionComp (Pt := Pt) (forwardExtSmC sq0)))
      (fun _ sr => ExtSmRespCap ℓ capS sr) := by
  have hNone : ExtSmRespCap ℓ capS (Pt := Pt) (none, (none, none)) := by
    refine ⟨?_, ?_, ?_⟩ <;> (change ([false] : List Bool).length ≤ capS; simp; exact h1)
  have hsq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) sq0)) = true :=
    (qFree_renExpr_local _ ξ _).trans hsq0
  change PSuppNF ℓ Pt MP w hw0 _ P' (.caseSum (renExpr ξ (liftPfxExpr (Pt := Pt) sq0)) _ _) _
  unfold PSuppNF
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ hsq]
  refine CSuppNF.caseSum
    (psupp_extSm_arm .tr (fun ⟨_, _, _⟩ _ _ hy => shortAnsAt_sessG_of_sum_inr _ _ hy)
      (fun _ ⟨_, _, _⟩ _ hL => ⟨hL, hNone.2⟩) rfl) ?_
  change CSuppNF _ _ (lowerPrefixOpC ℓ Pt MP w hw0 (.caseSum (.var .zero) _ _)) _
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
  refine CSuppNF.caseSum
    (psupp_extSm_arm .ch (fun ⟨_, _, _, _⟩ _ _ hy => shortAnsAt_sessG_of_sum_inr _ _ hy)
      (fun _ ⟨_, _, _, _⟩ _ hL => ⟨hL, hNone.2⟩) rfl) ?_
  change CSuppNF _ _ (lowerPrefixOpC ℓ Pt MP w hw0 (.caseSum (.var .zero) _ _)) _
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
  refine CSuppNF.caseSum
    (psupp_extSm_arm .dl (fun ⟨_, _⟩ _ _ hy => shortAnsAt_sessG_of_sum_inr _ _ hy.1)
      (fun _ ⟨_, _⟩ _ hL => ⟨hNone.1, hL, hNone.2.2⟩) rfl) ?_
  change CSuppNF _ _ (lowerPrefixOpC ℓ Pt MP w hw0 (.caseSum (.var .zero) _ _)) _
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
  exact CSuppNF.caseSum
    (psupp_extSm_arm .ij (fun ⟨_, _⟩ _ _ hy => shortAnsAt_sessG_of_sum_inr _ _ hy.1)
      (fun _ ⟨_, _⟩ _ hL => ⟨hNone.1, hL, hNone.2.2⟩) rfl)
    (psupp_extSm_arm .cr (fun _ _ _ hy => shortAnsAt_sessG_of_sum_inr _ _ hy)
      (fun _ _ _ hL => ⟨hNone.1, hNone.2.1, hL⟩) rfl)

private theorem liftC_withCodec2Sat_reSampR2_handlePost_local {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out)
    (A0 : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (ρ : Env [R.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) :
    let I_rs := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
    gsupp (withOpQ I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)) A0
      (wireEval (liftC I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)).handlePost) ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R.handlePost) ρ) := rfl

private theorem guarded_handlePost_ans_or_extSmCap_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qTot : ℕ) (hu144 : 2 * qTot + 2 ≤ 2 ^ 144)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) (kNat : ℕ)
    {gE : Expr (atomicPureOps ℓ Pt) [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] .bool}
    {cPost cPost0 : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cKi : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [keyIndQT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))}
    {cStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [sidT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))}
    {cExtStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (atomicSmQT ℓ Pt), PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (drvTy S ℓ Pt))}
    {cLocStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (atomicSmQT ℓ Pt), PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (PrefixExecSigmaTy S ℓ Pt))}
    (hguard : cPost = .ite gE cPost0 (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
    (hgE : ∀ s t, gE.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
      decide (Bundle32OkProp t))
    (hgs : ∀ ρ, gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A (wireEval cPost0 ρ) =
      gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
          (.caseSum .v1
            (.caseSum .v0 cKi (.bind cStep (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
            (.ite (.eqN (.fst .v0) (.nat kNat))
              (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
              (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))))) ρ))
    (hKi : ∀ m < qTot, ∀ kq : KeyIndQuery S,
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ => (Expr.v0 : Expr (KO ℓ MP) _ _).eval ρ = keyIndQenc kq ∧
          Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)) ∧
          (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO ∧
          PrefixReach2 S ℓ nIO b qStart qTot (m + 1) ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          KindGsInv S ℓ ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)
            ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2.1)
        cKi (fun _ rs => PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧ KindGsInv S ℓ rs.2 ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) rs.2.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) rs.1))
    (hSt : ∀ m < qTot,
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ => PrefixReach2 S ℓ nIO b qStart qTot (m + 1) ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          KindGsInv S ℓ ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)
            ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2.1)
        cStep (fun _ y => PrefixReach2Sem S ℓ b qStart qTot m y.2 ∧ KindGsInv S ℓ y.2 ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) y.2.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) (.inl (.inr y.1))))
    (hExtCap : PSuppNF ℓ Pt MP w (hwPos hWin) A (fun _ => True) cExtStep
      (fun _ y => ExtSmRespCap ℓ nIO y.1))
    (hLoc : ∀ u, u + 1 ≤ 2 ^ 144 → ∀ {P},
      (∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ)) →
      (∀ ρ, P ρ → KindGsInv S ℓ ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ)) →
      PSuppNF ℓ Pt MP w (hwPos hWin) A P cLocStep
        (fun ρ y => PrefixStateSem S ℓ b qStart (u + 1) y.2 ∧ KindGsInv S ℓ y.2 ∧
          PrefixHandleAnsPost ℓ (Pt := Pt) (u + 1) (.inr y.1) ∧
          y.2.1.2.2.2.2.2 = ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2))
    {m : ℕ} (hm : m < qTot) {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (hR2 : PrefixReach2 S ℓ nIO b qStart qTot (m + 1) s) (hGs : KindGsInv S ℓ s)
    (hRs : PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1)
    (hLen : (BitCodec.encode t).length ≤ nIO)
    (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote)
    (hrs : rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
      (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))) :
    PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) rs.1 ∨
      ∃ i sq y1, t = .inr ⟨i, sq⟩ ∧ rs.1 = .inr y1 ∧ ExtSmRespCap ℓ nIO y1 := by
  have hw0 := hwPos hWin
  have hSem := ((prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) s).1 hR2).2.2
  rw [hguard] at hrs; dsimp only [wireEval] at hrs; rw [hgE s t] at hrs
  cases hb0 : decide (Bundle32OkProp t)
  · rw [hb0] at hrs; simp only [Bool.false_eq_true, ↓reduceIte] at hrs
    obtain rfl := mem_gsupp_pure hrs; exact Or.inl (prefixHandleAnsPost_guard_dflt ℓ _)
  · rw [hb0] at hrs; simp only [↓reduceIte] at hrs
    have hb : Bundle32OkProp t := of_decide_eq_true hb0
    rw [hgs _, lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 .v1 _ _ rfl,
      lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 .v0 _ _ rfl,
      lowerPrefixOpC_ite_of_qFree ℓ Pt MP w hw0 (.eqN (.fst .v0) (.nat kNat)) _ _ rfl] at hrs
    rcases t with (kq | cq) | ⟨i, sq⟩
    · let ρk : Env [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
          .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
          PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q] :=
        .cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
          (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq))) .nil)))
      exact Or.inl (hKi m hm kq ρk ⟨rfl, hb, hLen, hR2, hGs, hRs⟩ rs hrs).2.2.2
    · obtain ⟨sv, hsv⟩ : ∃ sv, (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inr cq)) =
          .inl (.inr sv) := ⟨_, rfl⟩
      rw [hsv] at hrs
      let ρv : Env [sidT (ℓ := ℓ) (Pt := Pt) S,
          .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
          PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q] :=
        .cons sv (.cons (.inr sv) (.cons s (.cons (.inl (.inr sv)) .nil)))
      obtain ⟨y, hy, hv⟩ := mem_gsupp_bind (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cStep) ρv) hrs
      obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
      exact Or.inl (hSt m hm ρv ⟨hR2, hGs, hRs⟩ y hy).2.2.2
    · obtain ⟨sm, hsm⟩ : ∃ sm, (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) = .inr sm := by
        rcases sq with (((_ | _) | _) | _) | _ <;> exact ⟨_, rfl⟩
      rw [hsm] at hrs
      let ρs : Env [.prod .nat (atomicSmQT ℓ Pt), PrefixExecSigmaTy S ℓ Pt,
          (e2eTargetGameCodec S ℓ Pt).Q] := .cons sm (.cons s (.cons (.inr sm) .nil))
      have hp : rs ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Comp.ite (.eqN (.fst .v0) (.nat kNat))
            (lowerPrefixOpC ℓ Pt MP w hw0
              (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2))))))
            (lowerPrefixOpC ℓ Pt MP w hw0
              (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))))) ρs) := hrs
      dsimp only [wireEval] at hp
      split at hp
      · obtain ⟨y, hy, hv⟩ := mem_gsupp_bind (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cExtStep) ρs) hp
        obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
        exact Or.inr ⟨i, sq, y.1, rfl, rfl, hExtCap ρs trivial y hy⟩
      · obtain ⟨y, hy, hv⟩ := mem_gsupp_bind (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cLocStep) ρs) hp
        obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
        have hLocOut := hLoc (qTot + 1 + (qTot - (m + 1))) (by omega) (P := fun ρ => ρ = ρs)
          (fun _ h => by subst h; exact hSem) (fun _ h => by subst h; exact hGs) ρs rfl y hy
        rw [show qTot + 1 + (qTot - (m + 1)) + 1 = qTot + 1 + (qTot - m) by omega] at hLocOut
        exact Or.inl hLocOut.2.2.1

section
attribute [local irreducible] wireEval gsupp

/-- Full Stage-2 `Rp'.handlePost` serializer time bound (`≤ guardedTSO nIO`) under `qcs.A`:
covers all 5 branches (guard-false, `.ki`, `.ctl`, promoted external `.sm`, and local `.sm`). -/
theorem guarded_handlePost_ser_time_le {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {m : ℕ} (hm : m < prefixQTot b qStart qs)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (hs : PrefixReach2Inv S ℓ (sessionIOBound ℓ qep n) b qStart (prefixQTot b qStart qs)
      (PrefixCanonicalInv S ℓ b qStart) (m + 1) s)
    (ht : (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n)
    (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote) :
    rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      (prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
      (wireEval (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).handlePost
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, rs.1) + 5) ≤
      guardedTSO (sessionIOBound ℓ qep n) := by
  intro hrs
  have hw0 := hwPos hWin
  have hn1 : 1 ≤ sessionIOBound ℓ qep n :=
    Nat.le_trans (by decide : 1 ≤ 512) (five12_le_sessionIOBound ℓ qep n)
  have hu144 := two_prefixQTot_add_two_le_144 S ℓ qep w n b qStart qs hWin hW
  have huW := two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK hWin hW
  have hMPrim := mprimGuardOn_prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23)
    (sessionIOBound ℓ qep n)
  have hNone : ExtSmRespCap ℓ (sessionIOBound ℓ qep n) (Pt := Pt) (none, (none, none)) := by
    refine ⟨?_, ?_, ?_⟩ <;> (change ([false] : List Bool).length ≤ _; simp; exact hn1)
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
    qStart
  let Γ0 : List (Ty (atomicSig ℓ Pt)) := [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
  let KQ := keyIndQT (ℓ := ℓ) (Pt := Pt) S; let SID := sidT (ℓ := ℓ) (Pt := Pt) S
  let SMQ : Ty (atomicSig ℓ Pt) := .prod .nat (atomicSmQT ℓ Pt)
  let cKi := prefixKiStepHaltedC subs0 b_on (Γ := KQ :: .sum KQ SID :: Γ0) .v2 .v0
  let cStep := localStartHaltedClampedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) b_on qStart false
    (Γ := SID :: .sum KQ SID :: Γ0) .v2 .v0
  let cExtStep := extSmStepHaltedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) b_on nInst (Γ := SMQ :: Γ0)
    (.nat (min k nInst)) (.fst .v1) (.snd .v0)
  let cLocStep := haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
    b_on qStart qInst qep (Γ := SMQ :: Γ0) .v1 (.fst .v0) (.snd .v0)
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let R0_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
  have hPostEq : R_orig.handlePost = .caseSum .v1
      (.caseSum .v0 cKi (.bind cStep (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
      (.ite (.eqN (.fst .v0) (.nat (min k nInst)))
        (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
        (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
  have hDisj := guarded_handlePost_ans_or_extSmCap_for S ℓ MP w (sessionIOBound ℓ qep n) hWin
    b qStart (prefixQTot b qStart qs) hu144
    (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)) (min k nInst)
    (cPost := (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost)
    (cPost0 := (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost)
    (cKi := cKi) (cStep := cStep) (cExtStep := cExtStep) (cLocStep := cLocStep)
    rfl (fun s0 t0 => qEncBundle32OkPureE_eval S ℓ w (σ := PrefixExecSigmaTy S ℓ Pt) s0 t0)
    (fun ρ => (((gsupp_liftPureRed2_phases (W := SessG ℓ) MP R0_sat _).2.2.2.2.1 ρ).trans
      (liftC_withCodec2Sat_reSampR2_handlePost_local S ℓ MP w hw0 R_orig (AnsPred.inl _) ρ)).trans
      (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl _)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ)) hPostEq))
    (fun m0 hm0 kq => prefixKiPostArm_kiRespLen S ℓ MP w (sessionIOBound ℓ qep n) hWin _ b qStart
      (prefixQTot b qStart qs) hMPrim m0 hm0 .v2 .v0 rfl rfl kq)
    (fun m0 hm0 => prefixStartPostArm_kiRespLen S ℓ MP w (sessionIOBound ℓ qep n) hWin _ b qStart
      (prefixQTot b qStart qs) hMPrim m0 hm0 .v2 .v0 rfl rfl)
    ((extSmStepHaltedC_psupp_gen (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw0 := hw0)
        (A := prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
        (P := fun _ => True) (Q_resp := ExtSmRespCap ℓ (sessionIOBound ℓ qep n)) b_on nInst
        (.nat (min k nInst)) (.fst .v1) (.snd .v0) rfl rfl rfl hNone
        (fun ξ sq0 hsq0 => psupp_forwardExtSm_capS hn1 ξ sq0 hsq0)).conseq
      (fun _ h => h) fun _ y _ hy => hy.1)
    (fun u hu {_} hS hG => haltedStepLocalSm_prefixSmSem S ℓ MP qep w hWin hMPrim b qStart qInst
      u hu _ _ _ rfl rfl rfl hS hG)
    hm hs.1 hs.2.1 hs.2.2.2 ht rs hrs
  clear hPostEq R0_sat R_orig cLocStep cExtStep cStep cKi SMQ SID KQ Γ0 subs0 qInst qDR nInst b_on
  rcases hDisj with hPost | ⟨i, sq, y1, rfl, hy1, h1, h2, h3⟩
  · exact respPair_time_le_guardedTSO_of_shortAnsAt t rs.1
      (bhAns_of_prefixHandleAnsPost S ℓ w _ hWin (by dsimp only [prefixQTot] at huW ⊢; omega)
        t rs.1 hPost).1
  · rw [hy1]
    have hLen : (@BitCodec.encode ((BhG S ℓ).Range (.inr ⟨i, sq⟩))
        (OracleRangeCodec.codec _) ((e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, sq⟩) (.inr y1))).length ≤
        sessionIOBound ℓ qep n := by
      rcases sq with (((_ | _) | _) | _) | _
      · exact h1
      · exact h1
      · exact h2
      · exact h2
      · change (BitCodec.encode (y1.2.2.map id)).length ≤ _
        rw [show y1.2.2.map id = y1.2.2 by cases y1.2.2 <;> rfl]; exact h3
    have ht48 : (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩), .inr y1) ≤
        48 * (@BitCodec.encode ((BhG S ℓ).Range (.inr ⟨i, sq⟩))
          (OracleRangeCodec.codec _)
          ((e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, sq⟩) (.inr y1))).length + 1200 :=
      bhRespPairSer_time_tight48_sm S ℓ w Pt (π := []) (by decide) i sq (.inr y1)
    have hmul := Nat.mul_le_mul_left 48 hLen
    dsimp only [guardedTSO]; omega

end

@[expose] def guardedRC2Of {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (xP xO xF : ℕ) : RedCode2 :=
  let nIO := sessionIOBound ℓ qep n
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
  compNatRC2SaveQ (hwFour hWin) E EC Rp' (compNatFB nIO) (compNatHB nIO)
    0 xP 250000 0 xO xF (compNatTDI w) compNatTSI (guardedTDS w nIO) (guardedTSP nIO)
    (compNatTDC w) compNatTSC (compNatTDR w) guardedTSR (guardedTDS w nIO) (guardedTSO nIO)
    (compNatTDF w) compNatTSF

end GuardedRC2AndBudgets

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
