/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightLink  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn

/-!
# Canonical Word-RAM Definitions, Tight Stats, Fuels, & `RedGenOK1HT` for Audit-M5 PRF Arms
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs

open OracleSpec
open CompCompile (ExtCodeC)
open CompCompileOn (QueriesIn)
open CompileRed (RedCode)
open CompileSim (compileRedB)
open CompileSimOn (RedQueriesIn)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aiPrfMk compRename_cost
  compRename_queries embedTy mapAuthPrimQuery mapComp mapComp_queries_le
  one_le_pqAuthPrimIface_qCost tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRespAtomicTy dispatchAuthQ roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase (avl_split_budget_le
  dispatchAuthQ_queries_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseRo (syncRoBothC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH (ofBudget_M_dh_le_M_on)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (liftM5Comp1
  liftM5PrimChal1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (roM5ShadowArmC_queries_zero
  roRootM5ShadowArmC_queries_zero syncM5ShadowRespC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (evalRecvScheduleMkChalKC
  evalTypeAMkChalKC evalTypeARecvMkChalKC mkSendArm_roQuery mkSendArm_roRootQuery mkSendBaseArmC
  mkSendInitDslK mkSendKindInitC mkSendStTy sampleMkSendChalKC syncMkSendShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (finishPreparedSendMkChalHC
  mkSendArm_recvH mkSendArm_sendH mkSendKindHandleCH mkSendKindInitCH mkSendLegRecvHC mkSendLegSendHC
  prfCkSend1KeyKindProgH prfMkSend1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost (ckSendArm_roQuery_cost_le
  ckSendArm_roRootQuery_cost_le ckSendKindFinishCH_bounds ckSendKindHandleCH_bounds
  ckSendKindInitCH_bounds mkSendArm_roQuery_cost_le mkSendArm_roRootQuery_cost_le
  mkSendKindFinishCH_bounds mkSendKindHandleCH_bounds mkSendKindInitCH_bounds
  prfCkSend1KeyKindProgH_handleCost_le_RAM prfCkSend1KeyKindProgH_size_le
  prfCkSend1KeyKindProgH_totalCost_le_RAM prfMkSend1KeyKindProgH_handleCost_le_RAM
  prfMkSend1KeyKindProgH_size_le prfMkSend1KeyKindProgH_totalCost_le_RAM)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (evalSlotTargetForgedChalKC
  m5SlotResLegTy prfMkRecvInitLegC prfMkRecvKindInitC slotBaseArmChalC slotHaltedAtomE slotRoArmC
  slotRoRootArmC slotSyncMetaC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH (m5SlotRecvChalClosedHC
  m5SlotRecvChalHC m5SlotShadowStHTy mkRecvArm_recvH mkRecvArm_sendH prfCkRecv1KeyKindProgH
  prfMkRecv1KeyKindProgH prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost (prfCkRecv1KeyKindProgH_handleCost_le_RAM
  prfCkRecv1KeyKindProgH_size_le prfCkRecv1KeyKindProgH_totalCost_le_RAM
  prfCkRecvKindFinishCH_cost_le prfCkRecvKindHandleCH_bounds prfCkRecvKindInitCH_cost_le
  prfCkRecvKindInitCH_queries_prim_eq prfMkRecv1KeyKindProgH_handleCost_le_RAM
  prfMkRecv1KeyKindProgH_size_le prfMkRecv1KeyKindProgH_totalCost_le_RAM
  prfMkRecvKindFinishCH_cost_le prfMkRecvKindHandleCH_bounds prfMkRecvKindInitCH_cost_le
  prfMkRecvKindInitCH_queries_prim_eq slotRoArmC_cost_le slotRoRootArmC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost (shadowArmC_cost
  shadowArmC_queries shadowBindC_queries shadowInitC_queries)
open Form1.GenOKCAt (DispatchesToS costAtS costAtS_le_arm_cost_of_dispatchesToS costAtS_le_cost)
open Form1.KindFuel (withKindFuels)
open Form1.Pqxdh.AuthC3aRes (queries_unit_le_cost)
open Form1.Pqxdh.CanonComp (AuthPTagInRange PrfMkTagInRange ansBridgeReSamp canonAuthPTagQuery
  canonAuthPrimC canonAuthPrimC_queries canonAuthPrimR canonPrfMkC canonPrfMkC_queries
  canonPrfMkQuery canonPrfMkR canonSaltE fit32VarE mapQueryComp mapQueryRed pqAuthPrimWireSecW
  pqPrfMkWireSecW tightWidths zero32E)
open Form1.Pqxdh.CanonCompInst (PrfMkTagMax)
open Form1.Pqxdh.Desc (natFieldBits_two_pow_22_le)
open Form1.Pqxdh.Link (pqBaseSampFn)
open Form1.Pqxdh.PqCanonClampIn (clampExprSize clampIn1 clampPhase1 clampTypeCost
  cost_clampPhase1_le queries_clampPhase1 redOpsB_pqAuthMFOpB_clampIn1 redQueriesIn_clampIn1
  size_clampIn1_le)
open Form1.Pqxdh.PqCanonFuels (ArmSplit1OK ArmSplitNums authNIO_ge_n canonAuPrimC_cost_le
  cost_widenPBE_le_succ mapQueryComp_cost_le_mul natRC_all_fuels_ok pqCanonKindList
  stepCostBudgetRAM_floor)
open Form1.Pqxdh.PqCanonRes (authKindCounts_le_q_total pqCanonQFix pqCanonQKind pqCanonTSplit
  pqCanonTUnif)
open Form1.Pqxdh.PqCanonSimHoles (authAnsCap fits_of_le_two_pow_24)
open Form1.Pqxdh.PqCanonSplitCosts (SplitCost1Cert)
open Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT canonAuthPrim_pqAuthEMFG_redGenOK1HT
  canonPrfMk_pqAuthEMFG_redGenOK1HT)
open Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_le auPrfMkCapG auPrfMkCapG_le nativeAnsAG
  pqECNatAuthPrimG pqECNatPrfMkG pqECNatReSampG)
open Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO)
open MacroWord.Ser (sEnc)
open Native.Des (LayW)
open Native.DesSlope (NoListLay layMaxK layPhaseDesLen)
open Native.Layout (Lay)
open Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge pqPrfMkAnsBridge)
open Native.PqPhaseCodec (boolLay_phaseDesLen boolSer_len layW_authQ layW_bool layW_pbPair
  layW_unit natRC pbPairLay_phaseDesLen sp_boolSer sp_unitSer unitLay_phaseDesLen unitSer_len)
open Native.PqPhaseLaySer (authQLay authRSer boolLay boolSer pbPairLay unitLay unitSer)
open Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer pqPrfMkQuerySer)
open PqAuthMFTable (pqAuthEMF)
open PqMFAuthM5PrfStatsSend (ckSendH_finish_nb ckSendH_finish_pb ckSendH_handle_nb
  ckSendH_handle_pb ckSendH_inRange ckSendH_init_nb ckSendH_init_pb ckSendH_pqAuthMFOpB
  mkSendH_finish_nb mkSendH_finish_pb mkSendH_handle_nb mkSendH_handle_pb mkSendH_inRange
  mkSendH_init_nb mkSendH_init_pb mkSendH_max32768 mkSendH_pqAuthMFOpB)
open PqMFAuthM5PrfStatsSlot (ckRecvH_finish_nb ckRecvH_finish_pb ckRecvH_handle_nb
  ckRecvH_handle_pb ckRecvH_inRange ckRecvH_init_nb ckRecvH_init_pb ckRecvH_pqAuthMFOpB
  mkRecvH_finish_nb mkRecvH_finish_pb mkRecvH_handle_nb mkRecvH_handle_pb mkRecvH_inRange
  mkRecvH_init_nb mkRecvH_init_pb mkRecvH_max32768 mkRecvH_pqAuthMFOpB)
open PqMFNodesKeyInd (compNB)
open PqMFTightAuth (authPhaseB authPhaseB_clampPhase1 canonAuthPrimC_stats canonPrfMkC_stats
  compNB_clampPhase1)
open PqMFTightAuthCodec (auth_handlePC_small22 natFinishPC_small22 natInitPC_small22
  wordsFor_fb_hb2M_le_two_pow_192)
open PqMFTightLink (TightCert1)
open PqMFTightNoQHM (QuerySerNoQHM noQHM_authRSer noQHM_boolSer noQHM_natFinishPC
  noQHM_natHandlePC noQHM_natInitPC noQHM_pqAuthPrimQuerySer noQHM_pqPrfMkQuerySer noQHM_unitSer)
open PqMFTightRawAuth (PhaseCanonStats generic_auth_raw1)
open PqMFTightReloc (RawStats1)
open PqSampR (pqSampR)
open ReSamp (SampFn cost_reSampC queries_reSampC reSampC reSampI reSampR)
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros wordsFor)
open _root_.MainSecurity.RAMBound (RAMKindBudget)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops PB Sig Ty
  bits bits_mono pqAtomicOps pqAtomicSig reductionSizeBudget)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup authSpec)
open _root_.SignalPqxdh.Costed (authCodec msgKeyPrfOracle pqAuthChalIface pqAuthPrimIface
  pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqxdhOps)
open _root_.SignalPqxdh.Security (authChalIfacePrimQueryWeight authKindCounts
  authPrimIfacePrimQueryWeight authQueryKind le_stepCostBudgetSplit_of_lead_le
  samplerZeroQueryWeight stepCostBudget stepCostBudgetRAM stepCostBudgetSplit
  stepCostBudgetSplitRAM stepCostLead_floor_le)
open _root_.SignalPqxdh.Security.RAM (authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (PT bindV caseOptV letV liftPrimComp
  queryDeriveMk sampleChal)

/-! ## §1. Core Cost, Dispatch, Budget, & Query Helpers -/

private theorem one_le_pqPrfMkIface_qCost (g : pqPrfMkIface.Tag) : 1 ≤ pqPrfMkIface.qCost g := by
  rcases g with t | _
  · exact one_le_pqAuthPrimIface_qCost t
  · dsimp only [pqPrfMkIface, pqAuthChalIface, msgKeyPrfOracle]; omega

private theorem bits_min_send_le_log_sess (S : Setup) (b : QueryBudget) :
    bits (min b.q_total S.N_send_tot) ≤ Nat.log 2 S.N_sess_tot + 1 := by
  have hle : min b.q_total S.N_send_tot ≤ S.N_sess_tot :=
    le_trans (Nat.min_le_right _ _) (by dsimp [Setup.N_sess_tot]; omega)
  have h1 := bits_mono hle; unfold bits at h1 ⊢; omega

private theorem queriesIn_and {Sg : Sig} {O : Ops Sg}
    {ι : Type} {T : OracleSpec ι} {I : Iface Sg T} {P Q : I.Tag → Prop} {Γ t} (c : Comp O I Γ t) :
    QueriesIn P c → QueriesIn Q c → QueriesIn (fun g => P g ∧ Q g) c := by
  induction c with
  | ret _ | sample _ _ => intro _ _; trivial
  | query _ _ => intro hp hq; exact ⟨hp, hq⟩
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro hp hq; exact ⟨ih1 hp.1 hq.1, ih2 hp.2 hq.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => intro hp hq; exact ih hp hq

private theorem totalCost1_sum_le {Sg : Sig} {O : Ops Sg}
    {ι : Type} {T : OracleSpec ι} {I : Iface Sg T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec Sg G} {rIn aIn aOut out : Ty Sg}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    R.init.cost + q * R.handle.cost + R.finish.cost ≤ R.totalCost q := by
  dsimp [CostedReduction.totalCost]
  have := Nat.mul_le_mul_left q
    (le_trans (Nat.le_add_right _ _) (le_max_right I.uCost (R.handle.cost + Cd.codecCost)))
  omega

private theorem arm1_cost_triples {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} {S : Setup} {b : QueryBudget}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    {origInit origHdl origFin origTot cFix cClamp : ℕ} (hC : 10850 * cClamp ≤ 200000000)
    (hi : R.init.cost ≤ 310 * (origInit + cClamp)) (hh : R.handle.cost ≤ 310 * origHdl)
    (hf : R.finish.cost ≤ 310 * origFin) (hSum : origInit + b.q_total * origHdl + origFin ≤ origTot)
    (hHdl0 : origHdl ≤ stepCostBudgetRAM S b) (hTot0 : origTot ≤ stepCostBudgetRAM S b)
    (hFix0 : origInit + origFin ≤ cFix) :
    35 * R.handle.cost ≤ 12000 * stepCostBudgetRAM S b ∧
    35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) ≤ 12000 * stepCostBudgetRAM S b ∧
    35 * (R.init.cost + R.finish.cost) ≤ 10850 * cFix + 200000000 := by
  have hFl := stepCostBudgetRAM_floor S b
  have hqH : b.q_total * R.handle.cost ≤ 310 * (b.q_total * origHdl) := by
    have := Nat.mul_le_mul_left b.q_total hh; rwa [Nat.mul_left_comm] at this
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

local syntax "disp_inr_wrap" num term : term
local macro_rules
  | `(disp_inr_wrap 0 $t) => `($t)
  | `(disp_inr_wrap $n $t) =>
    let m := Lean.Syntax.mkNumLit (toString (n.getNat - 1))
    `(DispatchesToS.caseSum_inr rfl (disp_inr_wrap $m $t))

private theorem dispatchAuthQ_v1_costAtS_kind1_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12} (st : sTy.denote) (q : AuthQuery S) {B₁ : ℕ}
    (hk : authQueryKind q = 1) (hRo : a9.cost ≤ B₁) (hRt : a10.cost ≤ B₁) :
    costAtS (dispatchAuthQ (I := I) (out := out) (Γ := [sTy, authQueryAtomicTy]) .v1
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      B₁ + 20 := by
  let prog := dispatchAuthQ (I := I) (out := out) (Γ := [sTy, authQueryAtomicTy]) .v1
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  cases q with
  | roQuery sec =>
    have hD : DispatchesToS prog (.cons st (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) 18 _ _ :=
      disp_inr_wrap 8 (DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by decide : 18 ≤ 20)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hRo 20)
  | roRootQuery a b =>
    have hD : DispatchesToS prog (.cons st (.cons ((authCodec S).qenc (.roRootQuery a b)) .nil)) 20 _ _ :=
      disp_inr_wrap 9 (DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _))
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (Nat.le_refl 20)
    simp only [compRename_cost] at hL; exact hL.trans (Nat.add_le_add_right hRt 20)
  | _ => simp [authQueryKind] at hk

private theorem cost_canonM5MkQuery {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfMkIface.Tag) (hg : PrfMkTagInRange tightWidths g ∧ PrfMkTagMax 32768 g)
    (e : Expr pqAtomicOps Γ (pqPrfMkIface.dom g)) :
    (canonPrfMkQuery tightWidths g e).cost ≤ 310 * (Comp.query g e).cost := by
  rcases g with t0 | s
  · have hP := canonAuPrimC_cost_le (Comp.query (I := pqAuthPrimIface) t0 e) hg.1
    have hEq : (canonPrfMkQuery tightWidths (.inl t0) e).cost =
        (canonAuthPrimC tightWidths (Comp.query (I := pqAuthPrimIface) t0 e)).cost := by
      rcases t0 with t | t <;> cases t <;>
        simp only [canonPrfMkQuery, canonAuthPTagQuery, canonAuthPrimC, mapQueryComp, Comp.cost]
      all_goals split_ifs with h
      all_goals first | (rcases h with ⟨rfl, rfl⟩; simp only [Comp.cost]) | simp only [Comp.cost]
    rw [hEq]; exact hP
  · let s' : ℕ+ := s
    have hs : s'.val ≤ 32768 := hg.2; have hs1 : 1 ≤ s'.val := s'.pos
    have hss : s'.val = s.val := rfl; have hs32 : (s' + (32 : ℕ+)).val = s'.val + 32 := rfl
    have h32 : (32 : ℕ+).val = 32 := rfl; have hMk : tightWidths.prfMk.val = 32 := rfl
    dsimp only [canonPrfMkQuery, Comp.cost, pqAuthChalIface, msgKeyPrfOracle] at e ⊢
    have h1 := cost_widenPBE_le_succ (show (32 : ℕ+).val ≤ tightWidths.prfMk.val by decide) (zero32E (Γ := Γ))
    have h2 := cost_widenPBE_le_succ (show (32 : ℕ+).val ≤ tightWidths.prfMk.val by decide) (fit32VarE s (Γ := Γ))
    have hz0 : (zero32E (Γ := Γ)).cost ≤ 70 := by
      simp only [zero32E, Expr.cost, AtomicPureOp.cost, List.length_replicate]; decide
    have hf0 : (fit32VarE s (Γ := Γ)).cost ≤ 2 * s'.val + 170 := by
      change (fit32VarE s' (Γ := Γ)).cost ≤ 2 * s'.val + 170
      simp only [fit32VarE, zero32E, Expr.cost, AtomicPureOp.cost, List.length_replicate]; omega
    unfold canonSaltE; simp only [Expr.cost]; change _ ≤ 310 * (e.cost + _); omega

theorem canonM5MkC_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (h1 : QueriesIn (PrfMkTagInRange tightWidths) c) (h2 : QueriesIn (PrfMkTagMax 32768) c) :
    (canonPrfMkC tightWidths c).cost ≤ 310 * c.cost :=
  mapQueryComp_cost_le_mul (K := 310) (by decide)
    (fun g e => canonPrfMkQuery tightWidths g e) cost_canonM5MkQuery c (queriesIn_and c h1 h2)

private theorem shArm_cost_le' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR r Γ} {m : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)} {B : ℕ} (hm : m.cost ≤ B) :
    (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA) m).cost ≤ B + 14 := by rw [shadowArmC_cost]; omega

private theorem stepCostBudgetSplit_eq_RAM (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    stepCostBudgetSplit S b q_off = stepCostBudgetSplitRAM S b q_off := rfl

private abbrev m5AvlB (S : Setup) (F : AuthKindFuels) : ℕ :=
  498016 * (F.M_on + 1) * (F.M_on + 1) + 2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
  2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
  F.M_on * (8500 * bits F.K_cap + 2100) +
  2 ^ 13 * F.M_off * F.M_on + 2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess

private theorem m5_avl_split_le (S : Setup) (b : QueryBudget) {cFix cOn : ℕ}
    (h : let F := AuthKindFuels.ofBudget S b; cFix + F.M_on * cOn + 924 * F.M_on ^ 2 + 308 * F.M_on ≤ m5AvlB S F) :
    let F := AuthKindFuels.ofBudget S b
    cFix + authKindCounts b 0 * cOn + authKindCounts b 1 * (4420 * bits F.K_cap + 1750) ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
  intro F; rw [← stepCostBudgetSplit_eq_RAM]
  have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) + F.M_on * (8500 * bits F.K_cap + 2100) ≤
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
    avl_split_budget_le F.M_on F.M_off
  have hF : cFix + F.M_on * cOn + 924 * F.M_on ^ 2 + 308 * F.M_on ≤ m5AvlB S F := h
  refine le_trans (show cFix + F.M_on * cOn + F.M_off * (4420 * bits F.K_cap + 1750) ≤
      498016 * (F.M_on + 1) * (F.M_on + 1) + 2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
      2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
      2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
      2 ^ 13 * F.M_off * F.M_on + 2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess by
      dsimp only [m5AvlB] at hF; omega)
    (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b (b.q_ro + b.q_roRoot))

private theorem send_split_le (S : Setup) (b : QueryBudget) {c0 : ℕ} (hc0 : c0 ≤ 181500) :
    let F := AuthKindFuels.ofBudget S b
    ((822 + 2 * Nat.log 2 S.N_sess_tot) +
      (320 + 630 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)) +
      authKindCounts b 0 *
        (c0 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap) +
      authKindCounts b 1 * (4420 * bits F.K_cap + 1750) ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
  intro F; apply m5_avl_split_le S b
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  change ((822 + 2 * Nat.log 2 S.N_sess_tot) +
    (320 + 630 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)) +
    F.M_on * (c0 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap) +
    924 * F.M_on ^ 2 + 308 * F.M_on ≤ m5AvlB S F
  dsimp only [m5AvlB]; rw [hKdh, hKon]
  have := Nat.mul_le_mul_left F.M_on
    (show c0 + 15000 * F.M_on + 32768 * F.M_dh + 825 * F.K_ro + 8500 * bits F.K_cap ≤
      181500 + 15825 * F.M_on + 32768 * F.M_dh + 825 * F.M_off + (8500 * bits F.K_cap + 2100) by omega)
  nlinarith

private theorem slot_split_le (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    (1070 + 2 * Nat.log 2 S.N_sess_tot) +
      authKindCounts b 0 *
        (249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro +
          (8500 * bits F.K_cap + 2100)) +
      authKindCounts b 1 * (4420 * bits F.K_cap + 1750) ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
  intro F; apply m5_avl_split_le S b
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
  have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
  have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
  change (1070 + 2 * Nat.log 2 S.N_sess_tot) +
    F.M_on * (249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro +
      (8500 * bits F.K_cap + 2100)) + 924 * F.M_on ^ 2 + 308 * F.M_on ≤ m5AvlB S F
  dsimp only [m5AvlB]; rw [hKdh, hKon]
  have := Nat.mul_le_mul_left F.M_on
    (show 249000 + 5400 * F.M_on + 42300 * F.M_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100) ≤
      249000 + 15907 * F.M_on + 32768 * F.M_dh + 975 * F.M_off + (8500 * bits F.K_cap + 2100) by omega)
  nlinarith

private theorem slot_off_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} (F : AuthKindFuels) {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12}
    (hRo : a9.cost ≤ 4420 * bits F.K_cap + 1644) (hRt : a10.cost ≤ 4420 * bits F.K_cap + 1644)
    (st : m5SlotShadowStHTy.denote) (t : AuthQuery S) (ht : authQueryKind t = 1) :
    costAtS (Comp.ite (I := I)
      (slotHaltedAtomE (Γ := [m5SlotShadowStHTy, (authCodec S).Q]) (.fst .v0))
      (.ret (.pair aNoneAtomicE .v0))
      (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
      (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤ 4420 * bits F.K_cap + 1750 := by
  simp only [costAtS]
  have hC : (slotHaltedAtomE (Γ := [m5SlotShadowStHTy, (authCodec S).Q]) (.fst .v0)).cost ≤ 10 := by
    simp [Expr.cost, Expr.v0]
  split_ifs
  · simp only [Expr.cost, aNoneAtomicE, Expr.v0]; omega
  · refine le_trans (Nat.add_le_add_right (Nat.add_le_add hC
      (dispatchAuthQ_v1_costAtS_kind1_le (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
        (a5 := a5) (a6 := a6) (a7 := a7) (a8 := a8) (a9 := a9) (a10 := a10) (a11 := a11) (a12 := a12)
        st t ht hRo hRt)) 1) ?_
    omega

/-! ## §2. Shared Native `RedCode`, `RawStats1`, Fuel, & Query Engines -/

@[expose] def m5PrfKs (b : QueryBudget) (n : ℕ) (s : ArmSplitNums) : List ℕ :=
  pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000 s

@[expose] def m5PrfNatRC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {rIn : Ty pqAtomicSig} (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ)
    (EC : ExtCodeC pqAtomicOps I)
    (R : CostedReduction pqAtomicOps I (authSpec S) (authCodec S) rIn .unit .bool .bool)
    (inLay : Lay rIn) (hIn : LayW w inLay) : RedCode :=
  let nIO := authNIO n; let mOn := authKindCounts b 0
  let FB := wordsFor w nIO + 2; let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) EC R
    FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (1000000000 + 500000000 * (mOn * (mOn + 1)))
    (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    inLay hIn (unitSer w []) authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3

private theorem mkM5RawStats {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {S : Setup} {b : QueryBudget} {w n : ℕ} {rIn : Ty pqAtomicSig}
    (hs : UnboundedAuthSide S b w n) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by have := hs.1.1; omega))
    (capG : I.Tag → ℕ) (hCap : ∀ g, capG g ≤ authAnsCap)
    (Sr : PqIfaceQuerySer B w) (hNoQHM : QuerySerNoQHM Sr)
    (inLay : Lay rIn) (hIn : LayW w inLay) (hInN : NoListLay inLay = true)
    (hInK : layMaxK inLay ≤ 2 ^ 22) (hInDL : layPhaseDesLen inLay ≤ 5000)
    (P0 P1 : CostedReduction pqAtomicOps I (authSpec S) (authCodec S) rIn .unit .bool .bool)
    (R : CostedReduction pqAtomicOps (reSampI I f) (authSpec S) (authCodec S) rIn .unit .bool .bool)
    (EC : ExtCodeC pqAtomicOps (reSampI I f))
    (hR : R = reSampR f P1)
    (hEC : EC = pqECNatReSampG w (by have := hs.1.1; omega) f hI Sr capG)
    {Ksz Kl sI nI qI sH nH qH sF nF qF nbI nbH nbF L1B L2B L3B WB QB HB : ℕ}
    (hStI : PhaseCanonStats Ksz 25 Kl P0.init P1.init)
    (hStH : PhaseCanonStats Ksz 25 Kl P0.handle P1.handle)
    (hStF : PhaseCanonStats Ksz 25 Kl P0.finish P1.finish)
    (sp : ArmSplitNums) (hpI : authPhaseB sI nI qI P0.init = true)
    (hpH : authPhaseB sH nH qH P0.handle = true) (hpF : authPhaseB sF nF qF P0.finish = true)
    (hnbI : compNB nbI P0.init = true) (hnbH : compNB nbH P0.handle = true)
    (hnbF : compNB nbF P0.finish = true)
    (hSz : P0.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100)
    (hl1 : sI + Kl * qI ≤ 4150000 := by decide) (hr1 : 7 * (nbI + 25 * qI) ≤ 2000000 := by decide)
    (hl2 : sH + Kl * qH ≤ 4150000 := by decide) (hr2 : 7 * (nbH + 25 * qH) ≤ 2000000 := by decide)
    (hl3 : sF + Kl * qF ≤ 4150000 := by decide) (hr3 : 7 * (nbF + 25 * qF) ≤ 2000000 := by decide)
    (hL1B : 12000 + (sI + Kl * qI) + 1 ≤ L1B := by decide)
    (hL2B : 12000 + (sH + Kl * qH) + 1 ≤ L2B := by decide)
    (hL3B : 12000 + (sF + Kl * qF) + 1 ≤ L3B := by decide)
    (hWB : 3 * 776 + 4 * (2 ^ 24 + 2 ^ 12 * 408 + 100 + Ksz * (qI + qH + qF)) +
      41 * (sI + sH + sF + Kl * (qI + qH + qF)) +
      (nI + nH + nF) * (47 * 386) + (qI + qH + qF) * (5 * 386) ≤ WB := by decide)
    (hQB : qI + qH + qF ≤ QB := by decide) (hHB : qI + qH + qF + 3 ≤ HB := by decide)
    (Rd : OracleRAMTransducer)
    (hRd : Rd = withKindFuels (compileRedB 35 w (pqAuthEMF w) EC R
      (m5PrfNatRC b hs.1.1 n EC R inLay hIn)) (m5PrfKs b n sp)) :
    RawStats1 (2 ^ 22) L1B L2B L3B WB QB HB 0 Rd := by
  subst hRd; subst hR; subst hEC
  have hw0 : 0 < w := by have := hs.1.1; omega
  obtain ⟨hFB, hHB'⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  exact generic_auth_raw1 (I := I) hs f hI capG hCap Sr hNoQHM P0 P1
    hStI hStH hStF (m5PrfNatRC b hs.1.1 n _ _ inLay hIn) (m5PrfKs b n sp)
    hpI hpH hpF hnbI hnbH hnbF hSz
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB' l1 (by decide)
        inLay hIn hInN hInK hInDL (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide)
        boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)
    hl1 hr1 hl2 hr2 hl3 hr3 hL1B hL2B hL3B hWB hQB hHB

private theorem mkM5FuelsOK {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {b : QueryBudget} {w n cClamp : ℕ} {rIn : Ty pqAtomicSig}
    (hs : UnboundedAuthSide S b w n) (f : SampFn I)
    (EC : ExtCodeC pqAtomicOps (reSampI I f))
    (inLay : Lay rIn) (hIn : LayW w inLay)
    (P : CostedReduction pqAtomicOps I (authSpec S) (authCodec S) rIn .unit .bool .bool)
    (R0 : CostedReduction pqAtomicOps (reSampI I f) (authSpec S) (authCodec S) rIn .unit .bool .bool)
    (sp : ArmSplitNums) (Rd : OracleRAMTransducer)
    (hRd : Rd = withKindFuels (compileRedB 35 w (pqAuthEMF w) EC R0
      (m5PrfNatRC b hs.1.1 n EC R0 inLay hIn)) (m5PrfKs b n sp))
    (hC : 10850 * cClamp ≤ 200000000)
    (hCosts : R0.init.cost ≤ 310 * (P.init.cost + cClamp) ∧
      R0.handle.cost ≤ 310 * P.handle.cost ∧ R0.finish.cost ≤ 310 * P.finish.cost)
    (hSp : ArmSplit1OK P (authKindCounts b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) sp)
    (hHdl0 : P.handle.cost ≤ stepCostBudgetRAM S b)
    (hTot0 : P.totalCost b.q_total ≤ stepCostBudgetRAM S b) :
    Rd.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    Rd.tInit + b.q_total * Rd.tStep + Rd.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget Rd w n 2 (authKindCounts b) (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  subst hRd
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b) R0 hC hCosts.1 hCosts.2.1 hCosts.2.2
    (totalCost1_sum_le _ b.q_total) hHdl0 hTot0 hSp.fix_le
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    sp hHdl hTot hFix hSp.split_le

private theorem canonPrimReSamp_queries_unit (w : ℕ) (hw : 0 < w)
    {Γ t} (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    (reSampC (pqBaseSampFn w hw : SampFn pqAuthPrimIface) (canonAuthPrimC tightWidths cm)).queries
        (fun _ => 1) (fun _ => 0) = cm.queries (fun _ => 1) (fun _ => 0) :=
  (queries_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw) _ _ _).trans
    (canonAuthPrimC_queries tightWidths (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) cm)

private theorem canonMkReSamp_queries_unit (w : ℕ) (hw : 0 < w)
    {Γ t} (cm : Comp pqAtomicOps pqPrfMkIface Γ t) :
    (reSampC (pqBaseSampFn w hw : SampFn pqPrfMkIface) (canonPrfMkC tightWidths cm)).queries
        (fun _ => 1) (fun _ => 0) = cm.queries (fun _ => 1) (fun _ => 0) :=
  (queries_reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw) _ _ _).trans
    (canonPrfMkC_queries tightWidths (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) (fun _ => rfl) cm)

private theorem queries_le_add {Sg : Sig} {O : Ops Sg}
    {ι : Type} {T : OracleSpec ι} {I : Iface Sg T} (w1 w2 : I.Tag → ℕ) {Γ t} (c : Comp O I Γ t) :
    c.queries (fun g => w1 g + w2 g) (fun _ => 0) ≤
      c.queries w1 (fun _ => 0) + c.queries w2 (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => simp [Comp.queries]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [Comp.queries]; omega
  | iter k _ _ ih | findM k _ _ ih | anyM k _ _ ih | mapM k _ _ ih
  | consumeFirstM k _ _ _ ih | foldM k _ _ _ ih =>
      simp only [Comp.queries]; rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k ih

private abbrev mkChalOnlyW : pqPrfMkIface.Tag → ℕ | .inl _ => 0 | .inr _ => 1
private abbrev mkLegChalOnlyW : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → ℕ
  | .inl _ => 0 | .inr _ => 1

private theorem queries_unit_le_prim_add_chal {Γ t} (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    c.queries (fun _ => 1) (fun _ => 0) ≤
      c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
      c.queries mkChalOnlyW (fun _ => 0) := by
  have hW : (fun _ : pqPrfMkIface.Tag => (1 : ℕ)) =
      (fun g => authChalIfacePrimQueryWeight g + mkChalOnlyW g) := by
    funext g; rcases g with _ | _ <;> rfl
  rw [hW]; exact queries_le_add authChalIfacePrimQueryWeight mkChalOnlyW c

private theorem liftPrimComp_queries_mkChalOnly {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c).queries
      mkLegChalOnlyW (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ | query _ _ => simp [liftPrimComp, Comp.queries, mkLegChalOnlyW]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [liftPrimComp, Comp.queries]; omega
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [liftPrimComp, Comp.queries]; rw [ih]; omega

private theorem mapComp_tlPrfMk_queries_chalOnly {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    (mapComp tlPrfMk c).queries mkChalOnlyW (fun _ => 0) ≤ c.queries mkLegChalOnlyW (fun _ => 0) :=
  mapComp_queries_le tlPrfMk mkLegChalOnlyW (fun _ => 0) mkChalOnlyW
    (fun g => by
      rcases g with t0 | s
      · cases t0 <;> intro _ <;> simp [tlPrfMk, mapAuthPrimQuery, Comp.queries, mkChalOnlyW, mkLegChalOnlyW]
      · intro _; simp [tlPrfMk, Comp.queries, mkChalOnlyW, mkLegChalOnlyW]) c

private theorem liftM5Comp1_tlPrfMk_queries_chalOnly {a r : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5Comp1 tlPrfMk c e).queries mkChalOnlyW (fun _ => 0) ≤
      c.queries mkLegChalOnlyW (fun _ => 0) := by
  unfold liftM5Comp1; simp only [Comp.queries, Nat.zero_add]; erw [compRename_queries]
  exact mapComp_tlPrfMk_queries_chalOnly c

private theorem liftM5PrimChal1_tlPrfMk_queries_chalOnly {a r : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    (e : Expr pqAtomicOps Γ (embedTy a)) :
    (liftM5PrimChal1 tlPrfMk c e).queries mkChalOnlyW (fun _ => 0) = 0 :=
  Nat.eq_zero_of_le_zero ((liftM5Comp1_tlPrfMk_queries_chalOnly _ e).trans_eq
    (liftPrimComp_queries_mkChalOnly c))

private theorem mkM5FinishQueriesLe {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {b : QueryBudget} {rIn : Ty pqAtomicSig}
    (P : CostedReduction pqAtomicOps I (authSpec S) (authCodec S) rIn .unit .bool .bool)
    (hQ : ∀ g, 1 ≤ I.qCost g) (hTot : P.totalCost b.q_total ≤ stepCostBudgetRAM S b)
    (hC : SplitCost1Cert P authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot))) :
    P.finish.queries (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
  have hle := queries_unit_le_cost hQ P.finish
  have hUnif : P.finish.cost ≤ stepCostBudgetRAM S b := by dsimp only [CostedReduction.totalCost] at hTot; omega
  have hSplit : P.finish.cost ≤ stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    have := hC.fix_le; have := hC.split_le; omega
  exact le_min (hle.trans hUnif) (hle.trans hSplit)

private theorem shadowBindC_queries_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : I.Tag → ℕ} {a σR sh t r Γ} {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)} {q : ℕ}
    (h1 : pre.queries w (fun _ => 0) ≤ q) (h2 : post.queries w (fun _ => 0) = 0) :
    (shadowBindC pre post).queries w (fun _ => 0) ≤ q := by rw [shadowBindC_queries]; omega

/-! ## §3. Split-Cost Certificates for All 4 M5 PRF Arms -/

private def mkSendSplitCert {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {b : QueryBudget} {rIn : Ty pqAtomicSig} (c0 : ℕ) (hc0 : c0 ≤ 181500)
    (P : CostedReduction pqAtomicOps I (authSpec S) (authCodec S) rIn .unit .bool .bool)
    (hI : P.init.cost ≤ 820 + 2 * bits (min b.q_total S.N_send_tot))
    (hF : let F := AuthKindFuels.ofBudget S b
      P.finish.cost ≤ 320 + min F.K_on S.N_dh * 630 + (min F.K_on S.N_dh) ^ 2 * 1632 +
        F.K_on * 150 + F.K_on ^ 2 * 14267)
    (hH : let F := AuthKindFuels.ofBudget S b
      P.handle.cost ≤ c0 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap)
    (hOff : let F := AuthKindFuels.ofBudget S b
      ∀ st t, authQueryKind t = 1 → costAtS P.handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
        4420 * bits F.K_cap + 1750) :
    SplitCost1Cert P authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (822 + 2 * Nat.log 2 S.N_sess_tot) +
      (320 + 630 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)
    cOn := c0 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hLog := bits_min_send_le_log_sess S b; dsimp only at hF
      rw [AuthKindFuels.min_K_on_N_dh S b, AuthKindFuels.K_on_eq_M_on S b] at hF
      dsimp only [F] at hF ⊢; omega
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans hH
    off_le := hOff
    split_le := send_split_le S b hc0 }

private def mkSlotSplitCert {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {b : QueryBudget} {rIn : Ty pqAtomicSig}
    (P : CostedReduction pqAtomicOps I (authSpec S) (authCodec S) rIn .unit .bool .bool)
    (hI : P.init.cost ≤ 1050 + 2 * Nat.log 2 S.N_sess_tot) (hF : P.finish.cost ≤ 20)
    (hH : let F := AuthKindFuels.ofBudget S b
      P.handle.cost ≤ 249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro +
        (8500 * bits F.K_cap + 2100))
    (hOff : let F := AuthKindFuels.ofBudget S b
      ∀ st t, authQueryKind t = 1 → costAtS P.handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
        4420 * bits F.K_cap + 1750) :
    SplitCost1Cert P authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := 1070 + 2 * Nat.log 2 S.N_sess_tot
    cOn := 249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro +
      (8500 * bits F.K_cap + 2100)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by omega, on_le := fun _ _ _ => (costAtS_le_cost _ _).trans hH
    off_le := hOff, split_le := slot_split_le S b }

def prfCkSend1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfCkSend1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  mkSendSplitCert 180000 (by decide) (prfCkSend1KeyKindProgH S b)
    (ckSendKindInitCH_bounds S b).1 (ckSendKindFinishCH_bounds S _).1
    (ckSendKindHandleCH_bounds S _).1 fun st t ht =>
      (dispatchAuthQ_v1_costAtS_kind1_le st t (B₁ := 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1660) ht
        ((shArm_cost_le' (ckSendArm_roQuery_cost_le S _)).trans (by omega))
        ((shArm_cost_le' (ckSendArm_roRootQuery_cost_le S _)).trans (by omega))).trans (by omega)

def prfMkSend1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfMkSend1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  mkSendSplitCert 181500 (by decide) (prfMkSend1KeyKindProgH S b)
    (mkSendKindInitCH_bounds S b).1 (mkSendKindFinishCH_bounds S _).1
    (mkSendKindHandleCH_bounds S _).1 fun st t ht =>
      (dispatchAuthQ_v1_costAtS_kind1_le st t (B₁ := 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1660) ht
        ((shArm_cost_le' (mkSendArm_roQuery_cost_le S _)).trans (by omega))
        ((shArm_cost_le' (mkSendArm_roRootQuery_cost_le S _)).trans (by omega))).trans (by omega)

def prfCkRecv1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfCkRecv1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  mkSlotSplitCert (prfCkRecv1KeyKindProgH S b)
    (prfCkRecvKindInitCH_cost_le S b) prfCkRecvKindFinishCH_cost_le
    (prfCkRecvKindHandleCH_bounds S _).1 fun st t ht =>
      slot_off_le (AuthKindFuels.ofBudget S b)
        ((shArm_cost_le' (slotRoArmC_cost_le aiAuthPrim _)).trans (by omega))
        ((shArm_cost_le' (slotRoRootArmC_cost_le aiAuthPrim _)).trans (by omega)) st t ht

def prfMkRecv1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfMkRecv1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  mkSlotSplitCert (prfMkRecv1KeyKindProgH S b)
    (prfMkRecvKindInitCH_cost_le S b) prfMkRecvKindFinishCH_cost_le
    (prfMkRecvKindHandleCH_bounds S _).1 fun st t ht =>
      slot_off_le (AuthKindFuels.ofBudget S b)
        ((shArm_cost_le' (slotRoArmC_cost_le aiPrfMk _)).trans (by omega))
        ((shArm_cost_le' (slotRoRootArmC_cost_le aiPrfMk _)).trans (by omega)) st t ht

/-! ## §4. Parametric Arm Suites (`CkSend`, `CkRecv`, `MkSend`, `MkRecv`) -/

private theorem primInit_cost_le {S : Setup} {w : ℕ} (hw : 0 < w)
    (P : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool)
    (hT : RedQueriesIn (AuthPTagInRange tightWidths) P) :
    (reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 P))).init.cost ≤
      310 * (P.init.cost + 10004) := by
  have hi0 := cost_clampPhase1_le P.init
  have hct : clampTypeCost (.prod (PB 32) (PB 32)) ≤ 10000 := by decide
  have hi := canonAuPrimC_cost_le _ (redQueriesIn_clampIn1 _ _ hT).init
  dsimp only [reSampR]; rw [cost_reSampC]
  dsimp only [canonAuthPrimR, mapQueryRed, canonAuthPrimC, clampIn1] at hi ⊢; omega

private theorem mkPrimCosts {S : Setup} {w : ℕ} (hw : 0 < w)
    (P : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool)
    (R0 : CostedReduction pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw))
      (authSpec S) (authCodec S) (.prod (PB 32) (PB 32)) .unit .bool .bool)
    (hR0 : R0 = reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 P)))
    (hT : RedQueriesIn (AuthPTagInRange tightWidths) P) :
    R0.init.cost ≤ 310 * (P.init.cost + 10004) ∧
    R0.handle.cost ≤ 310 * P.handle.cost ∧ R0.finish.cost ≤ 310 * P.finish.cost := by
  subst hR0
  refine ⟨primInit_cost_le hw P hT, ?_, ?_⟩
  · dsimp only [reSampR]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.handle
  · dsimp only [reSampR]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.finish

private theorem mkMkCosts {S : Setup} {w : ℕ} (hw : 0 < w)
    (P : CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool)
    (R0 : CostedReduction pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w hw))
      (authSpec S) (authCodec S) .unit .unit .bool .bool)
    (hR0 : R0 = reSampR (pqBaseSampFn w hw) (canonPrfMkR tightWidths P))
    (hT : RedQueriesIn (PrfMkTagInRange tightWidths) P)
    (hM : RedQueriesIn (PrfMkTagMax 32768) P) :
    R0.init.cost ≤ 310 * (P.init.cost + 0) ∧
    R0.handle.cost ≤ 310 * P.handle.cost ∧ R0.finish.cost ≤ 310 * P.finish.cost := by
  subst hR0
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [reSampR]; rw [cost_reSampC, Nat.add_zero]; exact canonM5MkC_cost_le _ hT.init hM.init
  · dsimp only [reSampR]; rw [cost_reSampC]; exact canonM5MkC_cost_le _ hT.handle hM.handle
  · dsimp only [reSampR]; rw [cost_reSampC]; exact canonM5MkC_cost_le _ hT.finish hM.finish

private theorem clampIn1_size_le_budget {S : Setup} {b : QueryBudget}
    (P : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool)
    (h : P.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)) :
    (clampIn1 P).size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) + 100 := by
  have h0 := size_clampIn1_le P; dsimp only [clampExprSize] at h0; omega

private theorem mkInit_queries_zero_of {Γ t} (c : Comp pqAtomicOps pqPrfMkIface Γ t) (w : ℕ) (hw : 0 < w)
    (h1 : c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight = 0)
    (h2 : c.queries mkChalOnlyW (fun _ => 0) = 0) :
    (reSampC (pqBaseSampFn w hw : SampFn pqPrfMkIface) (canonPrfMkC tightWidths c)).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonMkReSamp_queries_unit w hw c).trans ?_
  have := queries_unit_le_prim_add_chal c; omega

local macro "close_mk_chal_disp" fIdent:ident hSend:ident hRecv:ident roArm:ident roRoot:ident baseArm:ident flag:ident : tactic => `(tactic| (
  refine dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ mkChalOnlyW (fun _ => 0) (Q := 1)
    ?_ ?_ ?_ ?_ ($hSend true) ($hSend false) ($hRecv true) ($hRecv false)
    (by erw [shadowArmC_queries]; unfold $roArm; simp only [Comp.queries, Nat.add_zero]
        exact (roM5ShadowArmC_queries_zero aiPrfMk $flag ($fIdent).K_cap _ _ (w := mkChalOnlyW)).trans_le (Nat.zero_le 1))
    (by erw [shadowArmC_queries]; unfold $roRoot; simp only [Comp.queries, Nat.add_zero]
        exact (roRootM5ShadowArmC_queries_zero aiPrfMk $flag ($fIdent).K_cap _ _ (w := mkChalOnlyW)).trans_le (Nat.zero_le 1))
    (by erw [shadowArmC_queries]; simp [Comp.queries]) ?_
  all_goals
    erw [shadowArmC_queries]; unfold $baseArm; simp only [Comp.queries, Nat.add_zero]
    erw [liftM5PrimChal1_tlPrfMk_queries_chalOnly]; omega))

private theorem mkSendKindHandleCH_queries_chalOnly (S : Setup) (F : AuthKindFuels) :
    (mkSendKindHandleCH S F).queries mkChalOnlyW (fun _ => 0) ≤ 1 := by
  unfold mkSendKindHandleCH
  have hSync : ∀ {Γ} (rs : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy mkSendStTy)))
      (rb : Expr pqAtomicOps Γ roBothAvlTy),
      (syncMkSendShadowRespC F.K_cap rs rb).queries mkChalOnlyW (fun _ => 0) = 0 := fun _ _ => by
    simp [syncMkSendShadowRespC, Comp.queries, syncRoBothC_queries_zero]
  have hSend : ∀ u, (mkSendArm_sendH S F u).queries mkChalOnlyW (fun _ => 0) ≤ 1 := fun _ => by
    unfold mkSendArm_sendH; refine shadowBindC_queries_le ?_ (hSync _ _)
    refine (liftM5Comp1_tlPrfMk_queries_chalOnly _ _).trans ?_
    unfold mkSendLegSendHC finishPreparedSendMkChalHC sampleMkSendChalKC
    simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
      sampleChal, queryDeriveMk, Comp.queries, liftPrimComp_queries_mkChalOnly, mkLegChalOnlyW]; omega
  have hRecv : ∀ u, (mkSendArm_recvH S F u).queries mkChalOnlyW (fun _ => 0) ≤ 1 := fun _ => by
    unfold mkSendArm_recvH; refine shadowBindC_queries_le ?_ (hSync _ _)
    refine (liftM5Comp1_tlPrfMk_queries_chalOnly _ _).trans ?_
    unfold mkSendLegRecvHC evalRecvScheduleMkChalKC evalTypeARecvMkChalKC evalTypeAMkChalKC
    simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
      queryDeriveMk, Comp.queries, liftPrimComp_queries_mkChalOnly, mkLegChalOnlyW]; omega
  close_mk_chal_disp F hSend hRecv mkSendArm_roQuery mkSendArm_roRootQuery mkSendBaseArmC true

private theorem prfMkRecvKindHandleCH_queries_chalOnly (S : Setup) (F : AuthKindFuels) :
    (prfMkRecvKindHandleCH S F).queries mkChalOnlyW (fun _ => 0) ≤ 1 := by
  unfold prfMkRecvKindHandleCH; simp only [Comp.queries, Nat.zero_max]
  have hSync : ∀ {Γ} (rsm : Expr pqAtomicOps Γ (embedTy m5SlotResLegTy))
      (rb : Expr pqAtomicOps Γ roBothAvlTy),
      (slotSyncMetaC (I := pqPrfMkIface) F.K_cap rsm rb).queries mkChalOnlyW (fun _ => 0) = 0 :=
    fun _ _ => by simp [slotSyncMetaC, Comp.queries, syncM5ShadowRespC_queries_zero]
  have hSend : ∀ u, (mkRecvArm_sendH S F u).queries mkChalOnlyW (fun _ => 0) ≤ 1 := fun _ => by
    unfold mkRecvArm_sendH; refine shadowBindC_queries_le ?_ (hSync _ _)
    exact (liftM5PrimChal1_tlPrfMk_queries_chalOnly _ _).trans_le (Nat.zero_le 1)
  have hRecv : ∀ u, (mkRecvArm_recvH S F u).queries mkChalOnlyW (fun _ => 0) ≤ 1 := fun _ => by
    unfold mkRecvArm_recvH; refine shadowBindC_queries_le ?_ (hSync _ _)
    refine (liftM5Comp1_tlPrfMk_queries_chalOnly _ _).trans ?_
    unfold m5SlotRecvChalClosedHC m5SlotRecvChalHC evalSlotTargetForgedChalKC
    simp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, bindV, caseOptV,
      queryDeriveMk, Comp.queries, liftPrimComp_queries_mkChalOnly, mkLegChalOnlyW]; omega
  close_mk_chal_disp F hSend hRecv slotRoArmC slotRoRootArmC slotBaseArmChalC false

private theorem ckHandle_queries_le_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t) {k : ℕ}
    (hk : k ≤ 128 * min (min b.q_on b.q_total) S.N_dh + 2500)
    (hQ : c.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ k) :
    (reSampC (pqBaseSampFn w hw : SampFn pqAuthPrimIface) (canonAuthPrimC tightWidths c)).queries
      (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := by
  refine (canonPrimReSamp_queries_unit w hw c).trans_le ?_
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]
  change c.queries authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ _; omega

private theorem mkHandle_queries_le_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    {Γ t} (c : Comp pqAtomicOps pqPrfMkIface Γ t) {k : ℕ}
    (hk : k + 1 ≤ 128 * min (min b.q_on b.q_total) S.N_dh + 2500)
    (hQ1 : c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight ≤ k)
    (hQ2 : c.queries mkChalOnlyW (fun _ => 0) ≤ 1) :
    (reSampC (pqBaseSampFn w hw : SampFn pqPrfMkIface) (canonPrfMkC tightWidths c)).queries
      (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := by
  refine (canonMkReSamp_queries_unit w hw c).trans_le ?_
  have := queries_unit_le_prim_add_chal c
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]
  change c.queries (fun _ => 1) (fun _ => 0) ≤ _; omega

local macro "mk_m5_arm_base" tag:ident prog:ident cert:ident cOnExpr:term:max
    iface:term:max wireW:term:max ansBr:term:max capG:term:max hCap:term:max
    qSerFn:term:max hNoQFn:term:max p0Fn:term:max p1Fn:term:max stFn:term:max
    ecDef:term:max inLay:term:max hInLay:term:max hInDL:term:max
    hpIFn:term:max pbH:ident pbF:ident hnbIFn:term:max nbH:ident nbF:ident hSzFn:term:max
    cClamp:num costsFn:term:max hdlLe:ident totLe:ident
    l1:num l2:num l3:num wb:num qb:num hb:num
    genBody:term:max finBody:term:max initQBody:term:max hdlQBody:term:max : command => do
  let sfx := tag.getId.toString
  let mk (a b : String) := Lean.mkIdent (Lean.Name.mkSimple (a ++ sfx ++ b))
  let S := Lean.mkIdent `S; let b := Lean.mkIdent `b
  let splitNums := mk "m5" "SplitNums"; let splitOff := mk "m5" "SplitNums_cOff"
  let splitOn := mk "m5" "SplitNums_cOn"; let splitOK := mk "m5" "SplitOK"
  let canonR := mk "canonM5" "R"; let natRCn := mk "m5" "NatRC"
  let redOf := mk "m5" "RedOf"; let redN := mk "m5" "Red"; let redGe := mk "m5" "Red_of_ge64"
  let rawSt := mk "m5" "_rawStats"; let tightN := mk "m5" "_tight"
  let genOK := mk "canonM5" "_redGenOK1HT"; let fuelsN := mk "m5" "_fuels_ok"
  let finQ := mk "canonM5" "_finish_queries_le"
  let initQ := mk "canonM5" "_init_queries_zero"
  let hdlQ := mk "canonM5" "_handle_queries_le"
  `(section
    @[expose] def $splitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
      let c := $cert S b; ⟨c.cFix, c.cOn, c.cOff⟩
    theorem $splitOff (S : Setup) (b : QueryBudget) :
        ($splitNums S b).cOff = 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1750 := by rfl
    theorem $splitOn ($S : Setup) ($b : QueryBudget) :
        ($splitNums $S $b).cOn = $cOnExpr := by rfl
    theorem $splitOK (S : Setup) (b : QueryBudget) :
        ArmSplit1OK ($prog S b) (authKindCounts b)
          (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ($splitNums S b) :=
      ⟨($cert S b).fix_le, ($cert S b).split_le⟩
    @[expose] def $canonR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
      reSampR (pqBaseSampFn w hw) ($p1Fn ($p0Fn S b))
    @[expose] def $natRCn (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) : RedCode :=
      m5PrfNatRC b hw n ($ecDef w (by omega)) ($canonR S b w (by omega)) $inLay ($hInLay w (by omega))
    @[expose] def $redOf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
        OracleRAMTransducer :=
      withKindFuels
        (compileRedB 35 w (pqAuthEMF w) ($ecDef w (by omega))
          ($canonR S b w (by omega)) ($natRCn S b hw n))
        (m5PrfKs b n ($splitNums S b))
    @[expose] def $redN (S : Setup) (b : QueryBudget) (w n : ℕ) : OracleRAMTransducer :=
      if hw : 64 ≤ w then $redOf S b hw n else $redOf S b (by decide : 64 ≤ 64) n
    theorem $redGe (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
        $redN S b w n = $redOf S b hw n := by unfold $redN; simp [hw]
    theorem $rawSt {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
        RawStats1 (2 ^ 22) $l1 $l2 $l3 $wb $qb $hb 0 ($redOf S b hs.1.1 n) :=
      let hw0 : 0 < w := by have := hs.1.1; omega
      let P0 := $p0Fn S b
      let P1 := $p1Fn P0
      mkM5RawStats (I := $iface) (L1B := $l1) (L2B := $l2) (L3B := $l3) (WB := $wb) (QB := $qb) (HB := $hb)
        hs (pqBaseSampFn w hw0) rfl ($capG authAnsCap) $hCap
        ($qSerFn w (by have := hs.1.1; omega)) ($hNoQFn w (by have := hs.1.1; omega))
        $inLay ($hInLay w (by have := hs.1.1; omega)) rfl (by decide) $hInDL
        P0 P1 ($canonR S b w hw0) ($ecDef w (by have := hs.1.1; omega)) rfl rfl
        ($stFn P0.init) ($stFn P0.handle) ($stFn P0.finish) ($splitNums S b)
        ($hpIFn S b) ($pbH S b) ($pbF S b) ($hnbIFn S b) ($nbH S b) ($nbF S b) ($hSzFn S b)
        (Rd := $redOf S b hs.1.1 n) (hRd := rfl)
    theorem $tightN {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
        TightCert1 (2 ^ 30) ($redN S b w n) := by
      rw [$redGe S b hs.1.1 n]
      exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
        ($rawSt hs) natFieldBits_two_pow_22_le
    theorem $genOK (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
        letI := (($wireW tightWidths).reSamp (pqBaseSampFn w (by have := hs.1.1; omega))).domCodec
        letI := (($wireW tightWidths).reSamp (pqBaseSampFn w (by have := hs.1.1; omega))).pairCodec
        RedGenOK1HT (I := reSampI $iface (pqBaseSampFn w (by have := hs.1.1; omega)))
          35 w RAMMacros.none sEnc
          (nativeAnsAG (ansBridgeReSamp $ansBr (pqBaseSampFn w (by have := hs.1.1; omega))) ($capG authAnsCap))
          (pqAuthEMF w) ($ecDef w (by have := hs.1.1; omega)) ($canonR S b w (by have := hs.1.1; omega)) :=
      $genBody S b hs
    theorem $fuelsN (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
        let R := $redOf S b hs.1.1 n
        R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
        R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
        RAMKindBudget R w n 2 (authKindCounts b) (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
      let hw0 : 0 < w := by have := hs.1.1; omega
      have h := mkM5FuelsOK (I := $iface) hs (pqBaseSampFn w hw0) ($ecDef w (by have := hs.1.1; omega))
        $inLay ($hInLay w (by have := hs.1.1; omega)) ($prog S b) ($canonR S b w hw0)
        ($splitNums S b) ($redOf S b hs.1.1 n) rfl (cClamp := $cClamp) (by decide)
        ($costsFn S b w hw0 ($canonR S b w hw0) rfl)
        ($splitOK S b) ($hdlLe S b) ($totLe S b)
      exact h
    theorem $finQ (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
        ($canonR S b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤
          pqCanonQFix S b (b.q_ro + b.q_roRoot) := $finBody S b w hw
    theorem $initQ (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
        ($canonR S b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0 := $initQBody S b w hw
    theorem $hdlQ (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
        ($canonR S b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤
          pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := $hdlQBody S b w hw
    end)

local macro "mk_m5_prim_arm" tag:ident prog:ident cert:ident cOnExpr:term:max
    pbI:ident pbH:ident pbF:ident nbI:ident nbH:ident nbF:ident
    opsB:ident inR:ident szLe:ident hdlLe:ident totLe:ident
    initQZero:term:max hdlQLe:term:max
    l1:num l2:num l3:num wb:num qb:num hb:num : command =>
  `(mk_m5_arm_base $tag $prog $cert $cOnExpr
      pqAuthPrimIface pqAuthPrimWireSecW pqAuthPrimAnsBridge auAuthPrimCapG
      (auPTagCapG_le (by unfold authAnsCap; decide))
      (fun _ hw => pqAuthPrimQuerySer hw) (fun _ hw => noQHM_pqAuthPrimQuerySer hw)
      (fun S b => clampIn1 ($prog S b)) (canonAuthPrimR tightWidths) (canonAuthPrimC_stats tightWidths)
      (fun w (hw : 0 < w) => pqECNatAuthPrimG w hw authAnsCap)
      (pbPairLay 32 32) (fun w (hw : 8 ≤ w) => layW_pbPair hw 32 32) (by rw [pbPairLay_phaseDesLen]; decide)
      (fun S b => authPhaseB_clampPhase1 ($pbI S b)) $pbH $pbF
      (fun S b => compNB_clampPhase1 ($nbI S b)) $nbH $nbF
      (fun S b => clampIn1_size_le_budget ($prog S b) ($szLe S b))
      10004 (fun S b _ hw R0 hR => mkPrimCosts hw ($prog S b) R0 hR ($inR S b))
      $hdlLe $totLe $l1 $l2 $l3 $wb $qb $hb
      (fun S b {w n} (hs : UnboundedAuthSide S b w n) =>
        canonAuthPrim_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hs.1.1 hs.1.2 (by decide)
          (fits_of_le_two_pow_24 hs.1.1 (by unfold authAnsCap; decide)).1
          (clampIn1 ($prog S b)) (by rw [redOpsB_pqAuthMFOpB_clampIn1]; exact $opsB S b))
      (fun S b w hw => (canonPrimReSamp_queries_unit w hw _).trans_le
        (mkM5FinishQueriesLe ($prog S b) one_le_pqAuthPrimIface_qCost ($totLe S b) ($cert S b)))
      (fun S b w hw => (canonPrimReSamp_queries_unit w hw (clampPhase1 ($prog S b).init)).trans
        (by rw [queries_clampPhase1]; exact $initQZero S b))
      (fun S b w hw => ckHandle_queries_le_of S b w hw _
        (by have : (AuthKindFuels.ofBudget S b).K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b; omega)
        ($hdlQLe S (AuthKindFuels.ofBudget S b))))

local macro "mk_m5_mk_arm" tag:ident prog:ident cert:ident cOnExpr:term:max
    pbI:ident pbH:ident pbF:ident nbI:ident nbH:ident nbF:ident
    opsB:ident inR:ident max32:ident szLe:ident hdlLe:ident totLe:ident
    initQZero:term:max initDef:ident initLeg:ident hdlQLe:term:max hdlChal:ident
    l1:num l2:num l3:num wb:num qb:num hb:num : command =>
  `(mk_m5_arm_base $tag $prog $cert $cOnExpr
      pqPrfMkIface pqPrfMkWireSecW pqPrfMkAnsBridge auPrfMkCapG
      (auPrfMkCapG_le (by unfold authAnsCap; decide))
      (fun _ hw => pqPrfMkQuerySer hw) (fun _ hw => noQHM_pqPrfMkQuerySer hw)
      $prog (canonPrfMkR tightWidths) (canonPrfMkC_stats tightWidths)
      (fun w (hw : 6 ≤ w) => pqECNatPrfMkG w hw authAnsCap)
      unitLay (fun w (_ : 0 < w) => layW_unit w) (by rw [unitLay_phaseDesLen]; decide)
      $pbI $pbH $pbF $nbI $nbH $nbF
      (fun S b => le_trans ($szLe S b) (Nat.le_add_right _ _))
      0 (fun S b _ hw R0 hR => mkMkCosts hw ($prog S b) R0 hR ($inR S b) ($max32 S b))
      $hdlLe $totLe $l1 $l2 $l3 $wb $qb $hb
      (fun S b {w n} (hs : UnboundedAuthSide S b w n) =>
        canonPrfMk_pqAuthEMFG_redGenOK1HT tightWidths (by decide) w authAnsCap hs.1.1 hs.1.2 (by decide)
          (fits_of_le_two_pow_24 hs.1.1 (by unfold authAnsCap; decide)).1 ($prog S b) ($opsB S b))
      (fun S b w hw => (canonMkReSamp_queries_unit w hw _).trans_le
        (mkM5FinishQueriesLe ($prog S b) one_le_pqPrfMkIface_qCost ($totLe S b) ($cert S b)))
      (fun S b w hw => mkInit_queries_zero_of ($prog S b).init w hw ($initQZero S b) (by
        unfold $prog; dsimp only; unfold $initDef; rw [shadowInitC_queries]; unfold $initLeg
        exact Nat.eq_zero_of_le_zero ((mapComp_tlPrfMk_queries_chalOnly _).trans_eq (by
          simp [mkSendInitDslK, prfMkRecvInitLegC, bindV, sampleChal, Comp.queries]))))
      (fun S b w hw => mkHandle_queries_le_of S b w hw _
        (by have : (AuthKindFuels.ofBudget S b).K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b; omega)
        ($hdlQLe S (AuthKindFuels.ofBudget S b)) ($hdlChal S (AuthKindFuels.ofBudget S b))))

mk_m5_prim_arm CkSend prfCkSend1KeyKindProgH prfCkSend1KeyKindProgH_splitCert
  (180000 + 15000 * (AuthKindFuels.ofBudget S b).K_on +
    32768 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
    825 * (AuthKindFuels.ofBudget S b).K_ro + 8500 * bits (AuthKindFuels.ofBudget S b).K_cap)
  ckSendH_init_pb ckSendH_handle_pb ckSendH_finish_pb
  ckSendH_init_nb ckSendH_handle_nb ckSendH_finish_nb
  ckSendH_pqAuthMFOpB ckSendH_inRange prfCkSend1KeyKindProgH_size_le
  prfCkSend1KeyKindProgH_handleCost_le_RAM prfCkSend1KeyKindProgH_totalCost_le_RAM
  (fun S b => (ckSendKindInitCH_bounds S b).2.1) (fun S F => (ckSendKindHandleCH_bounds S F).2.1)
  42781 3392551 49526 225000000 995 998

mk_m5_prim_arm CkRecv prfCkRecv1KeyKindProgH prfCkRecv1KeyKindProgH_splitCert
  (249000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
    42300 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
    975 * (AuthKindFuels.ofBudget S b).K_ro + (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100))
  ckRecvH_init_pb ckRecvH_handle_pb ckRecvH_finish_pb
  ckRecvH_init_nb ckRecvH_handle_nb ckRecvH_finish_nb
  ckRecvH_pqAuthMFOpB ckRecvH_inRange prfCkRecv1KeyKindProgH_size_le
  prfCkRecv1KeyKindProgH_handleCost_le_RAM prfCkRecv1KeyKindProgH_totalCost_le_RAM
  prfCkRecvKindInitCH_queries_prim_eq (fun S F => (prfCkRecvKindHandleCH_bounds S F).2.1)
  42781 3813171 14026 241000000 1020 1023

mk_m5_mk_arm MkSend prfMkSend1KeyKindProgH prfMkSend1KeyKindProgH_splitCert
  (181500 + 15000 * (AuthKindFuels.ofBudget S b).K_on +
    32768 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
    825 * (AuthKindFuels.ofBudget S b).K_ro + 8500 * bits (AuthKindFuels.ofBudget S b).K_cap)
  mkSendH_init_pb mkSendH_handle_pb mkSendH_finish_pb
  mkSendH_init_nb mkSendH_handle_nb mkSendH_finish_nb
  mkSendH_pqAuthMFOpB mkSendH_inRange mkSendH_max32768 prfMkSend1KeyKindProgH_size_le
  prfMkSend1KeyKindProgH_handleCost_le_RAM prfMkSend1KeyKindProgH_totalCost_le_RAM
  (fun S b => (mkSendKindInitCH_bounds S b).2.1) mkSendKindInitCH mkSendKindInitC
  (fun S F => (mkSendKindHandleCH_bounds S F).2.1) mkSendKindHandleCH_queries_chalOnly
  45781 3914551 52151 247000000 1075 1078

mk_m5_mk_arm MkRecv prfMkRecv1KeyKindProgH prfMkRecv1KeyKindProgH_splitCert
  (249000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
    42300 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
    975 * (AuthKindFuels.ofBudget S b).K_ro + (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100))
  mkRecvH_init_pb mkRecvH_handle_pb mkRecvH_finish_pb
  mkRecvH_init_nb mkRecvH_handle_nb mkRecvH_finish_nb
  mkRecvH_pqAuthMFOpB mkRecvH_inRange mkRecvH_max32768 prfMkRecv1KeyKindProgH_size_le
  prfMkRecv1KeyKindProgH_handleCost_le_RAM prfMkRecv1KeyKindProgH_totalCost_le_RAM
  prfMkRecvKindInitCH_queries_prim_eq prfMkRecvKindInitCH prfMkRecvKindInitC
  (fun S F => (prfMkRecvKindHandleCH_bounds S F).2.1) prfMkRecvKindHandleCH_queries_chalOnly
  45781 3988171 14026 248500000 1020 1023

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs
