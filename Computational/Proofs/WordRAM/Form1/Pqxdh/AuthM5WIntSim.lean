/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Closed Audit-M5 `Auth.int` Simulation, Domain, Chain-Halting, & Honest-Response Exports (`AuthM5WIntSim`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Certifies `prfHmacM5_1KeyKindProgH S b` (`canonAuIntM5R`) directly via the shared relational
abstract interpreter `PqAuthRegime*` (`pqHmHooksDom`, `pqHmHooksShort`, `pqHmHooksHonest`)
and instantiates `M5PrfCoreInst` (`AuthM5WPrfCore`) to export with **zero residual hypotheses**:
1. `auIntM5_kernel_closed` (`KernelSim1` for `authM5IntRed`);
2. `auIntM5_dom_hmDomShort_closed` (`CanonDom1` for `AuthHmDomShort (2 ^ 17) ...`);
3. `auIntM5_dom_shortDom_closed` (`CanonDom1` for conjoined `ShortAnsAt ∧ nativeAnsAG` and `AuHmShortDom`);
4. `auIntM5_chain_halts_closed` (`RAMHandleChainHaltsByKind`);
5. `auIntM5_honestResp_closed` (`RAMHandleChainHonestResp`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntSim

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMMacros ShortAnsAt stepFuel)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops PB Sig Ty Var bits pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes QueryBudget Setup authSpec
  prfHmacSpec primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqPrfHmacIface preKeyMsgT)
open _root_.SignalPqxdh.LegacyCosted (authRdec pqPrimIface pqxdhOps)
open _root_.SignalPqxdh.Security (authKindCounts stepCostBudgetRAM)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin intWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT authStateTy bindV caseOptV caseSumV
  eCaseSum hkdfRoC idealAuthSessionTy idealShadowTy letV liftPrimComp natLt preKeyBundleTy primW
  primWS queries_letC queryPrim recvdNoOPKEventTy recvdOPKEventTy recvQTy rootRoC sampleChal
  samplePrim sendQTy sentNoOPKEventTy sentOPKEventTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp (letC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (emptyMuE encPostC hmEncPreC hmEncPreIdC
  hmForgeC hmForgeIdC hmKeyIdC muMk muStTy queryHmacEval)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac aop castLegacySamp castLegacySamp_ty
  compRename compRename_queries embedCtx embedTy embedVar exprRename liftRen mapAuthPrimQuery
  mapComp mapComp_queries_le mapExpr mapOpExpr mapSamp mapSampCast one_le_hmacPrfOracle_qCost
  one_le_pqAuthChalIface_qCost projVal tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy emptyRoBothAvlE roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
  (ofBudget_bits_K_cap_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (dispatchAuthQ_queries_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
  (shadowArmC_queries shadowBindC_queries shadowInitC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5ShadowStTy authM5StateTy emptyAuthM5StateE evalCorruptedTailKC liftM5Comp1
  m5CorruptB m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RegisterB mkKeyTy roM5ShadowArmC
  roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
  (evalIdealRootCacheKC_prim_eq finishAuthM5RecvKC_prim_le liftM5Comp1_queries_le
   liftM5PrimChal1_queries_le liftPrimComp_queries m5CorruptB_prim_eq m5GenOpkB_prim_le
   m5GenSpkB_prim_le m5InitPrin1KeyB_prim_le m5RegisterB_prim_le roM5ShadowArmC_queries_zero
   roRootM5ShadowArmC_queries_zero syncM5ShadowRespC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA
  finishAuthM5SendNoPHC finishNonIdealSendHC prepareAuthM5RecvHC prepareAuthM5SendHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
  (finishUnifSendHC_prim_le prepareAuthM5RecvHC_prim_le prepareAuthM5SendHC_prim_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (RSIntArm
  addNonB2IfSBAtomicE armAMk armAStTy armBMk armBStTy armSForged armSMk armSNonB2 armSSIdx
  armSSendCount armSStTy bumpSendCountIfSE intArmAtomicTy intArmMA intArmMB intArmMS
  intArmStateTy intShadowStTy m5IntARecvSchedC m5IntBRecvPreC m5IntBRecvSchedC m5IntBTagChalC
  m5IntBaseArmC m5IntFinishLegC m5IntInitLegC m5IntSCheckDecC m5IntSRecvSchedC prfHmacM5FinishC
  prfHmacM5InitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (RSIntArmH
  intShadowStHTy m5IntASendTailHC m5IntBSendTailHC m5IntRecvArmHC m5IntRecvHC m5IntSSendTailHC
  m5IntSendArmHC m5IntSendHC prfHmacM5HandleHC prfHmacM5InitHC prfHmacM5_1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
  (prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (pullEnv_get wireEval_renameM)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOps_of_compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin
  compQFit wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats (intM5H_inRange intM5H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS
  costAtS_eq_of_dispatchesToS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (queries_unit_le_cost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqPrfHmac_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (authM5IntKs authM5IntRed
  authM5IntRed_of_ge64 authM5IntSplitNums authM5IntTrans authM5IntXF canonAuIntM5G_redGenOK1HT
  canonAuIntM5NatRC canonAuIntM5R canonAuIntM5_costAtS_on_le canonAuIntM5_hp_le_hm
  intM5H_phases_le prfHmacM5_1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (M5PrfCoreInst
  advGameBounded_to_kindBounds authGame_kind_Zero_or_One canonDom1_of_eq_reSampR
  compQFit_mono_ans_dom inOK_pqCanonHB_of_len_le m5PrfDelta0 m5PrfDelta1 m5PrfDeltaInit pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuHmShortDom
  auHm_shortAnsAt_to_nativeAnsAG guardedQueriesWithin_mono guardedQueriesWithin_of_queries_zero
  intAnsHonest_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PrfHmacTagInRange canonPrfHmacC
  canonPrfHmacR mapQueryComp pqPrfHmacWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage (auth_q_fit
  compOkAt_syncM5ShadowResp compQFit_syncM5ShadowResp gsupp_and gsupp_dispatchAuthQ imp_gsupp
  sat_rshp_le sat_rshp_mono_noM sat_rshp_step sat_rshp_step_sameM sat_rshp_to_next_noM
  valFitsW_of_sat_rshp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (CompOkAt
  b1568 b29 b32 b93 bC bW cK canonDomCast capsOk_of_rawEq checkFin checkHon1 checkHon2
  checkShort checkWp1 checkWp2 compLitsLeBI compNatLitsOk_of_leBI compOkAt_bind
  compOkAt_canonPrfHmacC_dom compOkAt_compRename_eq compOkAt_dispatchAuthQ
  compOkAt_liftM5Comp1_raw compOkAt_mono compOkAt_of_checkFin compOkAt_of_checkHon1
  compOkAt_of_checkHon2 compOkAt_of_checkShort compOkAt_of_checkWp1 compOkAt_of_checkWp2
  compOkAt_reSampHm_transport compOkAt_ret compOkAt_shadowArmC
  compOkAt_shadowBindC compOkAt_shadowFstC compOkAt_shadowInitC compQFit_canonPrfHmacC_reSamp_short
  compQFit_compRename_eq compQFit_dispatchAuthQ compQFit_of_noQueriesB compQPred
  compQPred_compRename compRename_eq_renameM drKeyShpW gsupp_canonPrfHmacC_reSamp_honest
  initKemRecShpW mapQueryComp_eq_self_of_noQueriesB msgKeysShpH msgKeysShpW n0N nNext o1
  opkShpH opkShpW p8PeerShpH p8PeerShpW prfHmacTagInRangeB prinShpH prinShpW pullEnv_of_get r1
  recvKemRecShpW recvShH recvShShortH recvShW renHead2 respOffOutW
  respOffOutW_noDh_and_len roBothAvlShpW sendShH sendShW sessShpW
  sidShp spkShpH spkShpW syncBodyC tagsSmall_std tsSync)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk RIfHooks evalCompR
  compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag LinB NatB REnv RShp WorkP
  pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk RegimeCtx TagsSmall
  regimeCtx_of_unboundedAuthSide_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase (wireRedR_queriesWithin_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk HonestHmAnsR
  PrfHmacDomSmall authQueryBaseShpH_sat authQueryOffShpC_sat authQueryOnShp_sat
  authQueryRecvShortKemShpH_sat authQueryRecvShpH_sat authQuerySendShpH_sat bMaxM
  canonHmReSamp_queries_unit encode_rdec_le_of_respFitR gsupp_mono_ans linOfM pqHmHooksDom
  pqHmHooksDom_sound_plus pqHmHooksHonest pqHmHooksHonest_sound pqHmHooksShort
  pqHmHooksShort_sound pqHmHonestSiteD pqHmRawAns pqHmRawSiteDPlus pqHmReSampAns
  pqHmShortRawAns pqHmShortReSampAns respBaseOutH respBaseOutH_to_respFitR respRecvOutH
  respRecvOutH_to_respFitR respRecvShortKemOutH respRecvShortKemOutH_to_respFitR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmJ auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (authAdv_kind_bounds
  isGameKind0B isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n costAtS_reSampC
  pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOpsB_canonPrfHmacR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (pqCanon1Hp pqCanonHB pqCanonHm
  pqCanonTSMax q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG auPrfHmacCapG_le
  isVarAuthPTag nativeAnsAG pqECNatPrfHmacG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded IntAnsHonest
  RAMHandleChainHaltsByKind RAMHandleChainHonestResp UnboundedAuthSide UnitInHonest authNIO
  pqChalAnsBudget)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (LayOK)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_unit)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (hp2Kind)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth
  authRSer_worstCase_ansCap23_le unitLay unit_layEnc)

private abbrev FK (S : Setup) (b : QueryBudget) : AuthKindFuels := AuthKindFuels.ofBudget S b
private abbrev SatW (w M N0 : ℕ) {t} (s : RShp t) (v : t.denote) : Prop :=
  AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s) v
private abbrev HmDomQ (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote) : Prop :=
  AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ PrfHmacDomSmall g x
private abbrev HmDomOk (w : ℕ) {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :=
  CompOkAt pqPrfHmacIface w pqHmRawAns HmDomQ (pqHmRawSiteDPlus w) c
private abbrev HmHonOk (w : ℕ) {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :=
  CompOkAt pqPrfHmacIface w HonestHmAnsR (fun _ _ => True) (pqHmHonestSiteD w) c
private abbrev HmQFit {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :=
  compQFit pqHmShortRawAns AuHmShortDom c

/-! ## §1. Static Cost, Fuel, `compQPred`, & Per-Phase Query Bounds -/

section StaticHelpers

private abbrev hmI := _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface

private def noVarHm : pqPrfHmacIface.Tag → Bool
  | .inl t => !isVarAuthPTag t
  | .inr _ => true

private theorem noVarHm_dom (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote)
    (hv : noVarHm g = true) :
    AuHmShortDom g x ∧ AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x := by
  rcases g with (t | t) | _
  · exact ⟨trivial, trivial⟩
  · cases t with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases hv
    | _ => exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩

private theorem auHm_compXB_exactX (w : ℕ) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps (auHmJ w hw0) Γ t) :
    CompXB (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) c
      (exactX (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) c) :=
  compXB_exactX (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
    (fun {_} oa =>
      (pqPrfHmac_gsuppFiniteAll (pqBaseSampFn w hw0) authAnsCap oa).subset
        (gsupp_mono_ans (I₁ := auHmJ w hw0) (fun g _ _ hy =>
          le_trans hy (auPrfHmacCapG_le (by unfold authAnsCap; decide) g)) oa)) c

private theorem compQFit_of_compQPred {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (p : I.Tag → Bool)
    (hQ : ∀ g x, p g = true → Q g x) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ), compQPred p c = true → compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h => by
      simp only [compQPred, Bool.and_eq_true] at h
      exact ⟨compQFit_of_compQPred A Q p hQ c ρ h.1,
        fun x _ => compQFit_of_compQPred A Q p hQ k (.cons x ρ) h.2⟩
  | _, _, .ite _ c d, ρ, h => by
      simp only [compQPred, Bool.and_eq_true] at h; dsimp only [compQFit]
      split_ifs <;>
        [exact compQFit_of_compQPred A Q p hQ c ρ h.1;
         exact compQFit_of_compQPred A Q p hQ d ρ h.2]
  | _, _, .caseOpt e n s, ρ, h => by
      simp only [compQPred, Bool.and_eq_true] at h; dsimp only [compQFit]
      cases e.eval ρ <;>
        [exact compQFit_of_compQPred A Q p hQ n ρ h.1;
         exact compQFit_of_compQPred A Q p hQ s _ h.2]
  | _, _, .caseSum e l r, ρ, h => by
      simp only [compQPred, Bool.and_eq_true] at h; dsimp only [compQFit]
      cases e.eval ρ <;>
        [exact compQFit_of_compQPred A Q p hQ l _ h.1;
         exact compQFit_of_compQPred A Q p hQ r _ h.2]
  | _, _, .iter _ _ bd, ρ, h => fun _ _ a _ => compQFit_of_compQPred A Q p hQ bd (.cons a ρ) h
  | _, _, .findM _ _ q, ρ, h | _, _, .anyM _ _ q, ρ, h
  | _, _, .mapM _ _ q, ρ, h | _, _, .consumeFirstM _ _ q _, ρ, h => fun x _ =>
      compQFit_of_compQPred A Q p hQ q (.cons x ρ) h
  | _, _, .foldM _ _ _ f, ρ, h => fun _ _ x _ acc _ =>
      compQFit_of_compQPred A Q p hQ f (.cons x (.cons acc ρ)) h

private theorem compQPred_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (p : I.Tag → Bool) {Γ t} (c : Comp pqAtomicOps I Γ t) :
    compQPred (I := reSampI I f) p (reSampC f c) = compQPred p c := by
  induction c <;> simp_all [reSampC, compQPred]

private theorem compQPred_mapQueryComp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (p : I.Tag → Bool)
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      p g = true → compQPred p (fQ g e) = true)
    {Γ t} (c : Comp pqAtomicOps I Γ t) (hc : compQPred p c = true) :
    compQPred p (mapQueryComp fQ c) = true := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g e => exact hfQ g e hc
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      simp only [compQPred, Bool.and_eq_true] at hc
      simp only [mapQueryComp, compQPred, i1 hc.1, i2 hc.2, Bool.and_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

private theorem compQPred_canonHmReSamp {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (hc : compQPred noVarHm c = true) :
    compQPred (I := auHmJ w hw0) noVarHm
      (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) = true := by
  rw [compQPred_reSampC]
  refine compQPred_mapQueryComp noVarHm _ (fun g e hg => ?_) c hc
  rcases g with (t0 | t0) | _
  · cases t0 <;> rfl
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => cases hg
    | _ => rfl
  · rfl

private theorem canonAuIntM5R_init_finish_compQFit (S : Setup) (b : QueryBudget) (w : ℕ)
    (hw0 : 0 < w) (A : AnsPred (auHmJ w hw0))
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ : ∀ g x, noVarHm g = true → Q_dom g x) :
    (∀ ρ, compQFit A Q_dom (canonAuIntM5R S b w hw0).init ρ) ∧
    (∀ ρ, compQFit A Q_dom (canonAuIntM5R S b w hw0).finish ρ) :=
  ⟨fun ρ => compQFit_of_compQPred A Q_dom noVarHm hQ _ ρ (compQPred_canonHmReSamp hw0 _ (by krfl)),
   fun ρ => compQFit_of_compQPred A Q_dom noVarHm hQ _ ρ (compQPred_canonHmReSamp hw0 _ (by krfl))⟩

private inductive SumDisp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    ∀ {Γ Δ t}, Comp pqAtomicOps I Γ t → Env Γ → ℕ → Comp pqAtomicOps I Δ t → Env Δ → Prop where
  | refl {Γ t} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) : SumDisp c ρ 0 c ρ
  | inl {Γ Δ a b t} {e : Expr pqAtomicOps Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) t}
      {r : Comp pqAtomicOps I (b :: Γ) t} {ρ : Env Γ} {x : a.denote} {d : ℕ}
      {c' : Comp pqAtomicOps I Δ t} {ρ' : Env Δ}
      (he : e.eval ρ = .inl x) (h : SumDisp l (.cons x ρ) d c' ρ') :
      SumDisp (.caseSum e l r) ρ (d + e.cost + 1) c' ρ'
  | inr {Γ Δ a b t} {e : Expr pqAtomicOps Γ (.sum a b)} {l : Comp pqAtomicOps I (a :: Γ) t}
      {r : Comp pqAtomicOps I (b :: Γ) t} {ρ : Env Γ} {y : b.denote} {d : ℕ}
      {c' : Comp pqAtomicOps I Δ t} {ρ' : Env Δ}
      (he : e.eval ρ = .inr y) (h : SumDisp r (.cons y ρ) d c' ρ') :
      SumDisp (.caseSum e l r) ρ (d + e.cost + 1) c' ρ'

private theorem SumDisp.toDispatchesToS {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ t} {c : Comp pqAtomicOps I Γ t} {c' : Comp pqAtomicOps I Δ t}
    {ρ : Env Γ} {ρ' : Env Δ} {k : ℕ} (h : SumDisp c ρ k c' ρ') :
    DispatchesToS c ρ k c' ρ' := by
  induction h with
  | refl c ρ => exact DispatchesToS.refl c ρ
  | inl hv _ ih => exact DispatchesToS.caseSum_inl hv ih
  | inr hv _ ih => exact DispatchesToS.caseSum_inr hv ih

private theorem SumDisp.wireEval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ Δ t} {c : Comp pqAtomicOps I Γ t} {c' : Comp pqAtomicOps I Δ t}
    {ρ : Env Γ} {ρ' : Env Δ} {k : ℕ} (h : SumDisp c ρ k c' ρ') :
    wireEval c ρ = wireEval c' ρ' := by
  induction h with
  | refl => rfl
  | inl hv _ ih => simpa [wireEval, Expr.eval, hv] using ih
  | inr hv _ ih => simpa [wireEval, Expr.eval, hv] using ih

private theorem SumDisp.compQFit_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ Δ t} {c : Comp pqAtomicOps I Γ t} {c' : Comp pqAtomicOps I Δ t}
    {ρ : Env Γ} {ρ' : Env Δ} {k : ℕ} (h : SumDisp c ρ k c' ρ')
    (hf : compQFit A Q c' ρ') : compQFit A Q c ρ := by
  induction h with
  | refl => exact hf
  | inl hv _ ih => simpa [compQFit, hv] using ih hf
  | inr hv _ ih => simpa [compQFit, hv] using ih hf

private theorem int_roArm_noQ {S : Setup} (K : ℕ) :
    compQPred (fun _ => false) (shadowArmC (sh := shA) (σR := intShadowStTy) (Γ := [(authCodec S).Q])
      (.bind (roM5ShadowArmC aiPrfHmac false K (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))) = true ∧
    compQPred (fun _ => false) (shadowArmC (sh := shA) (σR := intShadowStTy) (Γ := [(authCodec S).Q])
      (.bind (roRootM5ShadowArmC aiPrfHmac false K (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))))) = true :=
  ⟨by krfl, by krfl⟩

section IrredOffGuarded
attribute [local irreducible] wireEval compQFit

private theorem canonAuIntM5R_handle_kind1_off (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuIntM5R S b w hw0).σ.denote) (t : AuthQuery S) (hk : (authGame S).kind t ≠ 0) :
    (∀ (A : AnsPred (auHmJ w hw0))
        (Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop),
      compQFit A Q (canonAuIntM5R S b w hw0).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil))) ∧
    (∀ (A : AnsPred (auHmJ w hw0))
        (Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop) (Q_cap : ℕ),
      GuardedQueriesWithin (auHmJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval (canonAuIntM5R S b w hw0).handle
          (.cons st (.cons ((authCodec S).qenc t) .nil)))) ∧
    35 * costAtS (canonAuIntM5R S b w hw0).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (authM5IntSplitNums S b).cOff := by
  let F := FK S b
  let ρ : Env [intShadowStHTy, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  have hArm : ∀ {u : Ty pqAtomicSig}
      (a : Comp pqAtomicOps pqPrfHmacIface (u :: [intShadowStHTy, (authCodec S).Q])
        (.prod (authCodec S).R intShadowStHTy))
      (ha : compQPred (fun _ => false) a = true) (hqa : a.queries (fun _ => 1) (fun _ => 0) = 0)
      {Γ'} (ξ : ∀ {v}, Var (u :: [intShadowStHTy, (authCodec S).Q]) v → Var Γ' v),
      (∀ ρ' A Q, compQFit A Q (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (compRename ξ a))) ρ') ∧
      (∀ ρ' A Q Q_cap, GuardedQueriesWithin (auHmJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (compRename ξ a))) ρ')) ∧
      canonPrfHmacC tightWidths (compRename ξ a) = compRename ξ a := by
    intro u a ha hqa Γ' ξ
    have h0 := (compQPred_compRename _ ξ a).trans ha
    have heq : canonPrfHmacC tightWidths (compRename ξ a) = compRename ξ a :=
      mapQueryComp_eq_self_of_noQueriesB _ _ h0
    exact ⟨fun ρ' A Q => compQFit_of_noQueriesB _
        ((compQPred_reSampC (pqBaseSampFn w hw0) (fun _ => false) _).trans (heq.symm ▸ h0)) ρ',
      fun ρ' A Q Q_cap => guardedQueriesWithin_of_queries_zero A Q Q_cap _ _
        ((canonHmReSamp_queries_unit w hw0 _).trans ((compRename_queries _ _ ξ a).trans hqa)), heq⟩
  have hStep : ∀ {u : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrfHmacIface [intShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R intShadowStHTy))
      (a : Comp pqAtomicOps pqPrfHmacIface (u :: [intShadowStHTy, (authCodec S).Q])
        (.prod (authCodec S).R intShadowStHTy))
      {Γ'} {ξ : ∀ {v}, Var (u :: [intShadowStHTy, (authCodec S).Q]) v → Var Γ' v}
      {ρ' : Env Γ'} {k : ℕ}
      (ha : compQPred (fun _ => false) a = true) (hqa : a.queries (fun _ => 1) (fun _ => 0) = 0)
      (hDrc : SumDisp (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) ρ k
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths (compRename ξ a))) ρ')
      (hDc : SumDisp (canonPrfHmacC tightWidths c) ρ k
        (canonPrfHmacC tightWidths (compRename ξ a)) ρ')
      (hDr : SumDisp c ρ k (compRename ξ a) ρ'),
      (∀ A Q, compQFit A Q (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) ρ) ∧
      (∀ A Q Q_cap, GuardedQueriesWithin (auHmJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) ρ)) ∧
      costAtS (canonPrfHmacC tightWidths c) ρ = costAtS c ρ := fun {u} c a {Γ' ξ ρ' k} ha hqa hDrc hDc hDr => by
    refine ⟨fun A Q => hDrc.compQFit_of ((hArm a ha hqa ξ).1 ρ' A Q),
      fun A Q Q_cap => by
        rw [hDrc.wireEval_eq]
        exact (hArm a ha hqa ξ).2.1 ρ' A Q Q_cap,
      ?_⟩
    rw [costAtS_eq_of_dispatchesToS hDc.toDispatchesToS, costAtS_eq_of_dispatchesToS hDr.toDispatchesToS]; congr 1
    exact congrArg (fun c => costAtS c _) (hArm a ha hqa ξ).2.2
  let Arm (u : Ty pqAtomicSig) :=
    Comp pqAtomicOps pqPrfHmacIface (u :: [intShadowStHTy, (authCodec S).Q]) (.prod (authCodec S).R intShadowStHTy)
  have hRo : ∀ (a0 a1 : Arm .nat) (a2 : Arm (.prod .nat .nat)) (a3 : Arm (.prod .nat (.prod .nat .nat)))
      (a4 a5 : Arm authSendQAtomicTy) (a6 a7 : Arm authRecvQAtomicTy) (a8 : Arm (PB 192))
      (a9 : Arm (.prod (PB 32) (PB 32))) (a10 : Arm .unit) (a11 : Arm (PB 32)),
      compQPred (fun _ => false) a8 = true → compQPred (fun _ => false) a9 = true →
      a8.queries (fun _ => 1) (fun _ => 0) = 0 → a9.queries (fun _ => 1) (fun _ => 0) = 0 →
      let c := _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.dispatchAuthQ
        (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      (∀ A Q, compQFit A Q (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) ρ) ∧
      (∀ A Q Q_cap, GuardedQueriesWithin (auHmJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) ρ)) ∧
      costAtS (canonPrfHmacC tightWidths c) ρ = costAtS c ρ := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 h8 h9 hq8 hq9 c
    cases t with
    | roQuery sec =>
        have hDrc : SumDisp (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) ρ _ _ _ :=
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inl rfl (SumDisp.refl _ _)
        have hDc : SumDisp (canonPrfHmacC tightWidths c) ρ _ _ _ :=
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inl rfl (SumDisp.refl _ _)
        have hDr : SumDisp c ρ _ _ _ :=
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inl rfl (SumDisp.refl _ _)
        exact hStep c a8 h8 hq8 hDrc hDc hDr
    | roRootQuery rk dh =>
        have hDrc : SumDisp (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths c)) ρ _ _ _ :=
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inr rfl <| SumDisp.inl rfl (SumDisp.refl _ _)
        have hDc : SumDisp (canonPrfHmacC tightWidths c) ρ _ _ _ :=
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inr rfl <| SumDisp.inl rfl (SumDisp.refl _ _)
        have hDr : SumDisp c ρ _ _ _ :=
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <| SumDisp.inr rfl <|
          SumDisp.inr rfl <| SumDisp.inl rfl (SumDisp.refl _ _)
        exact hStep c a9 h9 hq9 hDrc hDc hDr
    | _ => exact absurd rfl hk
  have hMain : (∀ A Q, compQFit A Q (canonAuIntM5R S b w hw0).handle ρ) ∧
      (∀ A Q Q_cap, GuardedQueriesWithin (auHmJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval (canonAuIntM5R S b w hw0).handle ρ)) ∧
      costAtS (canonPrfHmacC tightWidths (prfHmacM5HandleHC S F)) ρ =
        costAtS (prfHmacM5HandleHC S F) ρ := by
    have hq8 : (shadowArmC (sh := shA) (σR := intShadowStTy) (Γ := [(authCodec S).Q])
        (.bind (roM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))).queries (fun _ => 1) (fun _ => 0) = 0 := by
      rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
      exact roM5ShadowArmC_queries_zero aiPrfHmac false (fun _ => 1) F.K_cap _ _
    have hq9 : (shadowArmC (sh := shA) (σR := intShadowStTy) (Γ := [(authCodec S).Q])
        (.bind (roRootM5ShadowArmC aiPrfHmac false F.K_cap (.fst .v1) .v0)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))))).queries
          (fun _ => 1) (fun _ => 0) = 0 := by
      rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
      exact roRootM5ShadowArmC_queries_zero aiPrfHmac false (fun _ => 1) F.K_cap _ _
    dsimp only [canonAuIntM5R, canonPrfHmacR, reSampR, prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
    exact hRo _ _ _ _ _ _ _ _ _ _ _ _ (int_roArm_noQ F.K_cap).1 (int_roArm_noQ F.K_cap).2 hq8 hq9
  refine ⟨hMain.1, hMain.2.1, ?_⟩
  have hOffEq : (prfHmacM5_1KeyKindProgH_splitCert S b).cOff = (authM5IntSplitNums S b).cOff :=
    congrArg (·.cOff) (AuthM5WCpaIntBase.authM5IntSplitNums_eq S b)
  have hCert : costAtS (prfHmacM5HandleHC S F) ρ ≤ (authM5IntSplitNums S b).cOff :=
    hOffEq ▸ (prfHmacM5_1KeyKindProgH_splitCert S b).off_le st t ((authGame_kind_Zero_or_One S t).2.mp hk).2
  have hRe := costAtS_reSampC (I := pqPrfHmacIface) (pqBaseSampFn w hw0)
    (canonPrfHmacC tightWidths (prfHmacM5HandleHC S F)) ρ
  exact Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRe.trans hMain.2.2)) hCert)

end IrredOffGuarded

private theorem tlPrfHmac_q1_le {Γ : List (Ty pqAtomicSig)}
    (g : hmI.Tag) (e : Expr pqAtomicOps Γ (embedTy (hmI.dom g))) :
    (tlPrfHmac.mapQuery g e).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  rcases g with t | _
  · cases t <;> exact le_rfl
  · exact le_rfl

private theorem canonAuIntM5R_init_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuIntM5R S b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonHmReSamp_queries_unit w hw (prfHmacM5_1KeyKindProgH S b).init).trans ?_
  dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC]
  rw [shadowInitC_queries]; dsimp only [prfHmacM5InitC, Comp.queries]; rw [Nat.add_zero]
  have h1 := mapComp_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
    tlPrfHmac_q1_le (m5IntInitLegC S b)
  have h0 : (m5IntInitLegC S b).queries (fun _ => 1) (fun _ => 0) = 0 := by
    simp [m5IntInitLegC, bindV, letV, letC, sampleChal, Comp.queries]
  exact Nat.eq_zero_of_le_zero (h1.trans h0.le)

private theorem canonAuIntM5R_finish_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuIntM5R S b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
  rw [show (canonAuIntM5R S b w hw).finish.queries (fun _ => 1) (fun _ => 0) =
      (prfHmacM5_1KeyKindProgH S b).finish.queries (fun _ => 1) (fun _ => 0) from
    canonHmReSamp_queries_unit w hw (prfHmacM5_1KeyKindProgH S b).finish]
  have hle := queries_unit_le_cost (one_le_pqAuthChalIface_qCost one_le_hmacPrfOracle_qCost)
    (prfHmacM5_1KeyKindProgH S b).finish
  have ht := prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
  change _ ≤ stepCostBudgetRAM S b at ht; unfold CostedReduction.totalCost at ht
  have hf := (prfHmacM5_1KeyKindProgH_splitCert S b).fix_le
  have hs := (prfHmacM5_1KeyKindProgH_splitCert S b).split_le
  exact le_min (hle.trans (by omega)) (hle.trans (by omega))

private theorem liftPrimComp_q1 {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c).queries
      (fun _ => 1) (fun _ => 0) = c.queries primW primWS :=
  liftPrimComp_queries (fun _ => 1) (fun _ => 0) c

private theorem m5IntSendHC_q1_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntSendHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := by
  let σ : PT := .prod (.prod (.prod authM5StateTy intArmStateTy) sendQTy) idealShadowTy
  have hPrep := prepareAuthM5SendHC_prim_le false S F.K_on F.K_ro opk
    (Γ₁ := [authM5StateTy, σ]) (Γ₂ := [sendQTy, intArmStateTy, authM5StateTy, σ])
    (Δ := [preKeyBundleTy, idealShadowTy, sendQTy, intArmStateTy, authM5StateTy, σ])
    (.bool false) .zero .zero
  have hA : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
      (p : Var Γ₁ _) (mst : Var Γ₂ _) (aSt : Var Γ₃ _) (sh : Var Γ₄ _),
      (m5IntASendTailHC F.K_on p mst aSt sh (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 20 := by
    intros
    simp only [m5IntASendTailHC, bindV, letV, caseOptV, caseSumV, queries_letC, Comp.queries,
      liftPrimComp_q1, hmEncPreC, hmEncPreIdC, hmKeyIdC, encPostC, sampleChal, samplePrim,
      queryPrim, liftPrimComp, queryHmacEval, finishAuthM5SendNoPHC, finishNonIdealSendHC,
      primW, primWS]
    omega
  have hS : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
      (p : Var Γ₁ _) (mst : Var Γ₂ _) (sSt : Var Γ₃ _) (sh : Var Γ₄ _),
      (m5IntSSendTailHC p mst sSt sh (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 20 := by
    intros
    simp only [m5IntSSendTailHC, bindV, letV, caseOptV, queries_letC, Comp.queries, liftPrimComp_q1,
      sampleChal, queryPrim, liftPrimComp, queryHmacEval, finishAuthM5SendNoPHC, primW]
    omega
  have hB : ∀ {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
      (p : Var Γ₁ _) (mst : Var Γ₂ _) (bSt : Var Γ₃ _) (sh : Var Γ₄ _),
      (m5IntBSendTailHC p mst bSt sh (Δ := Δ)).queries primW primWS ≤ 20 := by
    intros; simp only [m5IntBSendTailHC, bindV, letV, queries_letC, Comp.queries]
    exact (Nat.add_le_add_right (finishUnifSendHC_prim_le _ _ _ _) 0).trans (by omega)
  unfold m5IntSendHC
  cases opk <;>
    simp only [letV, bindV, caseOptV, caseSumV, queries_letC, Comp.queries, liftPrimComp_q1] <;>
    exact (Nat.max_le.mpr ⟨Nat.zero_le _,
      Nat.add_le_add hPrep (Nat.max_le.mpr ⟨Nat.zero_le _,
        Nat.max_le.mpr ⟨Nat.add_le_add_right (hA _ _ _ _) 0,
          Nat.max_le.mpr ⟨Nat.add_le_add_right (hS _ _ _ _) 0,
            Nat.add_le_add_right (hB _ _ _ _) 0⟩⟩⟩)⟩).trans (by omega)

private theorem m5IntRecvHC_q1_le (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    (m5IntRecvHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := by
  let σ : PT := .prod (.prod (.prod authM5StateTy intArmStateTy) recvQTy) idealShadowTy
  have hPrep := prepareAuthM5RecvHC_prim_le false S F.K_on opk
    (Γ₁ := [authM5StateTy, σ]) (Γ₂ := [recvQTy, intArmStateTy, authM5StateTy, σ])
    (Γ₃ := [idealShadowTy, recvQTy, intArmStateTy, authM5StateTy, σ])
    (Δ := [idealShadowTy, recvQTy, intArmStateTy, authM5StateTy, σ]) .zero .zero .zero
  have hRo : ∀ K {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (st : Var Γ₁ _) (e : Expr pqxdhOps Δ _),
      (hkdfRoC K st e (Δ := Δ)).queries primW primWS = 0 := by
    intros; simp [hkdfRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim, primWS]
  have hRoot : ∀ K {Γ₁ Δ : List PT} [Ext Γ₁ Δ] (st : Var Γ₁ _) (e1 e2 : Expr pqxdhOps Δ _),
      (rootRoC K st e1 e2 (Δ := Δ)).queries primW primWS = 0 := by
    intros; simp [rootRoC, letV, caseOptV, bindV, queries_letC, Comp.queries, samplePrim, primWS]
  have hA : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ _) (p : Var Γ₂ _) (aSt : Var Γ₃ _),
      (m5IntARecvSchedC F.K_on F.K_ro mst p aSt (Δ := Δ)).queries primW primWS ≤ 12 := by
    intros
    simp only [m5IntARecvSchedC, hmForgeC, hmForgeIdC, hmKeyIdC, letV, bindV, caseOptV,
      queries_letC, Comp.queries, hRo, hRoot, evalIdealRootCacheKC_prim_eq, evalCorruptedTailKC,
      samplePrim, queryPrim, primW, primWS]
    omega
  have hS : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ _) (p : Var Γ₂ _) (sSt : Var Γ₃ _),
      (m5IntSRecvSchedC F.K_on F.K_ro mst p sSt (Δ := Δ)).queries primW primWS ≤ 12 := by
    intros
    simp only [m5IntSRecvSchedC, m5IntSCheckDecC, letV, bindV, caseOptV, queries_letC, Comp.queries,
      hRo, hRoot, evalIdealRootCacheKC_prim_eq, evalCorruptedTailKC, queryPrim, primW]
    omega
  have hB : ∀ {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
      (mst : Var Γ₁ _) (p : Var Γ₂ _) (bSt : Var Γ₃ _),
      (m5IntBRecvSchedC F.K_on F.K_ro mst p bSt (Δ := Δ)).queries (fun _ => 1) (fun _ => 0) ≤ 12 := by
    intros
    have hPre : ∀ {Γ₁' Γ₂' Γ₃' Δ' : List PT} [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃' Δ']
        (m' : Var Γ₁' _) (p' : Var Γ₂' _) (b' : Var Γ₃' _),
        (m5IntBRecvPreC F.K_on F.K_ro m' p' b' (Δ := Δ')).queries primW primWS ≤ 6 := by
      intros
      simp only [m5IntBRecvPreC, letV, bindV, caseOptV, queries_letC, Comp.queries, hRo, hRoot,
        evalIdealRootCacheKC_prim_eq, evalCorruptedTailKC, queryPrim, primW]
      omega
    have hTag : ∀ {Γ₁' Δ' : List PT} [Ext Γ₁' Δ'] (b' : Var Γ₁' _) (a c d : Expr pqxdhOps Δ' _),
        (m5IntBTagChalC F.K_on b' a c d (Δ := Δ')).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
      intros; simp [m5IntBTagChalC, letV, letC, bindV, queryHmacEval, Comp.queries]
    simp only [m5IntBRecvSchedC, bindV, caseOptV, Comp.queries, liftPrimComp_q1]
    exact (Nat.add_le_add (hPre _ _ _) (Nat.max_le.mpr ⟨Nat.zero_le _,
      Nat.add_le_add_right (hTag _ _ _ _) 0⟩)).trans (by omega)
  unfold m5IntRecvHC
  simp only [letV, bindV, caseOptV, caseSumV, queries_letC, Comp.queries, liftPrimComp_q1]
  exact (Nat.add_le_add hPrep (Nat.max_le.mpr ⟨Nat.zero_le _,
    Nat.add_le_add (Nat.max_le.mpr ⟨Nat.add_le_add_right (hA _ _ _) 0,
      Nat.max_le.mpr ⟨Nat.add_le_add_right (hS _ _ _) 0,
        Nat.add_le_add_right (hB _ _ _) 0⟩⟩)
      (Nat.add_le_add_right (finishAuthM5RecvKC_prim_le false S F.K_on _ _) 0)⟩)).trans (by omega)

private theorem canonAuIntM5R_handle_queries_le (S : Setup) (b : QueryBudget) (q_off w : ℕ)
    (hw : 0 < w) :
    (canonAuIntM5R S b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b q_off 0 := by
  let F := FK S b
  rw [show (canonAuIntM5R S b w hw).handle.queries (fun _ => 1) (fun _ => 0) =
      (prfHmacM5HandleHC S F).queries (fun _ => 1) (fun _ => 0) from
    canonHmReSamp_queries_unit w hw (prfHmacM5HandleHC S F)]
  have hBase : ∀ {arg : PT} {Γ : List (Ty pqAtomicSig)}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) {M : ℕ},
      (step (Γ₁ := [authM5StateTy, .prod authM5StateTy arg])
        (Γ₂ := [arg, authM5StateTy, .prod authM5StateTy arg])
        (Δ := [arg, authM5StateTy, .prod authM5StateTy arg]) .zero .zero).queries primW primWS ≤ M →
      (shadowArmC (sh := shA) (m5IntBaseArmC S step (Γ := Γ))).queries (fun _ => 1) (fun _ => 0) ≤ M := by
    intro arg Γ step M hM
    rw [shadowArmC_queries]; dsimp only [m5IntBaseArmC, Comp.queries]; rw [Nat.add_zero]
    refine (liftM5PrimChal1_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
      tlPrfHmac_q1_le _ _).trans ?_
    unfold primW primWS at hM; simp only [letV, letC, Comp.queries, Nat.zero_add]; exact hM
  have hSend : ∀ opk : Bool,
      (m5IntSendArmHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := by
    intro opk
    refine (shadowBindC_queries (sh := shA) (σR := intShadowStTy) (fun _ => 1) (fun _ => 0)
      (liftM5Comp1 tlPrfHmac (m5IntSendHC S F opk)
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
      (.bind (syncM5ShadowRespC F.K_cap (.fst .v0) (.snd (.fst .v2)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))).trans_le ?_
    simp only [Comp.queries, syncM5ShadowRespC_queries_zero, Nat.add_zero]
    exact (liftM5Comp1_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
      tlPrfHmac_q1_le (m5IntSendHC S F opk) _).trans (m5IntSendHC_q1_le S F opk)
  have hRecv : ∀ opk : Bool,
      (m5IntRecvArmHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := by
    intro opk
    refine (shadowBindC_queries (sh := shA) (σR := intShadowStTy) (fun _ => 1) (fun _ => 0)
      (.bind (liftM5Comp1 tlPrfHmac (m5IntRecvHC S F opk)
          (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
        (.ret (.pair .v0 .v3)))
      (.bind (syncM5ShadowRespC F.K_cap (.fst .v0) (.snd (.fst .v2)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))).trans_le ?_
    simp only [Comp.queries, syncM5ShadowRespC_queries_zero, Nat.add_zero]
    exact (liftM5Comp1_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
      tlPrfHmac_q1_le (m5IntRecvHC S F opk) _).trans (m5IntRecvHC_q1_le S F opk)
  have hHandle : (prfHmacM5HandleHC S F).queries (fun _ => 1) (fun _ => 0) ≤
      26 * min F.K_on S.N_dh + 60 := by
    unfold prfHmacM5HandleHC
    refine dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ?_ ?_ ?_ ?_ (hSend true) (hSend false) (hRecv true) (hRecv false) ?_ ?_ ?_ ?_
    · exact (hBase _ (m5InitPrin1KeyB_prim_le false F.K_on _ _)).trans (by omega)
    · exact (hBase _ (le_of_eq (m5CorruptB_prim_eq false F.K_on _ _))).trans (by omega)
    · exact (hBase _ (m5GenSpkB_prim_le false F.K_on _ _)).trans (by omega)
    · exact (hBase _ (m5GenOpkB_prim_le false F.K_on _ _)).trans (by omega)
    · rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
      exact (le_of_eq (roM5ShadowArmC_queries_zero aiPrfHmac false (fun _ => 1) F.K_cap _ _)).trans (Nat.zero_le _)
    · rw [shadowArmC_queries]; simp only [Comp.queries, Nat.add_zero]
      exact (le_of_eq (roRootM5ShadowArmC_queries_zero aiPrfHmac false (fun _ => 1) F.K_cap _ _)).trans (Nat.zero_le _)
    · simp only [Comp.queries]; omega
    · exact (hBase _ (m5RegisterB_prim_le false _ _)).trans (by omega)
  have hKon : F.K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  exact hHandle.trans (by dsimp only [pqCanonQKind, Matrix.cons_val_zero]; rw [← hKon]; omega)

private theorem auIntM5_stepFuel_ge (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    {hw0 : 0 < w} (n : ℕ) (t : AuthQuery S) :
    let R := canonAuIntM5R S b w hw0
    let rc := canonAuIntM5NatRC S b hw64 n
    let s := authM5IntSplitNums S b
    let tD := 70 * (n + 1) + 30000
    ((authGame S).kind t = 0 →
      (tD + 5) + min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10725 * s.cOn + (4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 ≤
        stepFuel w (phaseFuel 35 rc.step R.handle) (authM5IntKs S b n) (authGame S) t) ∧
    ((authGame S).kind t ≠ 0 →
      (tD + 5) + min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10035 * s.cOff + 30 * (n + 1) + 400000000) + (7 + (2 + 2 * 150000)) + 1 ≤
        stepFuel w (phaseFuel 35 rc.step R.handle) (authM5IntKs S b n) (authGame S) t) := by
  let a := 35 * (canonAuIntM5R S b w hw0).handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))
  let onB := 10725 * (authM5IntSplitNums S b).cOn + (4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
  let offB := 10035 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000
  have hStep : phaseFuel 35 (canonAuIntM5NatRC S b hw64 n).step (canonAuIntM5R S b w hw0).handle =
      ((70 * (n + 1) + 30000) + 5) + a + (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1 := rfl
  refine ⟨fun hk0 => ?_, fun hk1 => ?_⟩
  · dsimp only [authM5IntKs, stepFuel, pqCanonKindList]; rw [hk0, hStep]
    simp only [List.getD_cons_zero]
    exact le_min (by have := Nat.min_le_left a onB; omega) (by have := Nat.min_le_right a onB; omega)
  · dsimp only [authM5IntKs, stepFuel, pqCanonKindList]
    rw [((authGame_kind_Zero_or_One S t).2.mp hk1).1, hStep]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact le_min (by have := Nat.min_le_left a offB; omega) (by have := Nat.min_le_right a offB; omega)

end StaticHelpers

/-! ## §2. `PqAuthRegime` Shapes, `WorkP` Budgets, & `krfl` Certificates (`Auth.int`) -/

section RegimeCerts

private def b93p : LinB := bC 932075
private def b108 : LinB := bC 1080000
private def b120 : LinB := bC 1200000
private def b180 : LinB := bC 1800000

private def tsFin : List FuelTag := List.replicate 6 o1
private def tsSend : List FuelTag := List.replicate 16 o1 ++ [r1, r1] ++ List.replicate 4 o1
private def tsRecv (opk : Bool) : List FuelTag :=
  List.replicate (if opk then 9 else 8) o1 ++ [r1, r1] ++ List.replicate 6 o1 ++
    [r1, r1, r1, o1, r1, r1, r1] ++ List.replicate 7 o1

private def intSentOPKShpW : RShp (embedTy sentOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, BoolAbs.top))))))))
private def intSentNoOPKShpW : RShp (embedTy sentNoOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, BoolAbs.top)))))))
private def intRecvdOPKShpW : RShp (embedTy recvdOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, b93))))))))
private def intRecvdNoOPKShpW : RShp (embedTy recvdNoOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, b93)))))))

private def intSentOPKShpH : RShp (embedTy sentOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (b120, BoolAbs.top))))))))
private def intSentNoOPKShpH : RShp (embedTy sentNoOPKEventTy) :=
  (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (b120, BoolAbs.top)))))))
private def intRecvdOPKShpH : RShp (embedTy recvdOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, b120))))))))
private def intRecvdNoOPKShpH : RShp (embedTy recvdNoOPKEventTy) :=
  (BoolAbs.top, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, (bMaxM, b120)))))))

private def intAuthStShpW (nL : NatB) : RShp (embedTy authStateTy) :=
  (BoolAbs.top, (BoolAbs.top,
    ((nL, (n0N, prinShpW)), ((nL, ((n0N, n0N), spkShpW)), ((nL, ((n0N, (n0N, n0N)), opkShpW)),
    ((nL, sessShpW), ((nL, sidShp), ((nL, (n0N, (n0N, n0N))), ((nL, (n0N, (n0N, n0N))),
    ((nL, (n0N, ((), ((), bMaxM)))), ((nL, intSentOPKShpW), ((nL, intSentNoOPKShpW),
    ((nL, intRecvdOPKShpW), ((nL, intRecvdNoOPKShpW), ((nL, (bMaxM, drKeyShpW)),
    ((nL, ((bMaxM, bMaxM), (b32, b32))), (nL, (bW, bW))))))))))))))))))

private def intAuthStShpH (nL : NatB) : RShp (embedTy authStateTy) :=
  (BoolAbs.top, (BoolAbs.top,
    ((nL, (n0N, prinShpH)), ((nL, ((n0N, n0N), spkShpH)), ((nL, ((n0N, (n0N, n0N)), opkShpH)),
    ((nL, sessShpW), ((nL, sidShp), ((nL, (n0N, (n0N, n0N))), ((nL, (n0N, (n0N, n0N))),
    ((nL, (n0N, ((), ((), bMaxM)))), ((nL, intSentOPKShpH), ((nL, intSentNoOPKShpH),
    ((nL, intRecvdOPKShpH), ((nL, intRecvdNoOPKShpH), ((nL, (bMaxM, drKeyShpW)),
    ((nL, ((bMaxM, bMaxM), (b32, b32))), (nL, (b32, b32))))))))))))))))))

private def intIasShpW : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (bW, (bMaxM, (bMaxM, ((.any, bMaxM), (bW, (bMaxM, (bMaxM, (bW, ((.any, b93),
    (b93, (b108, (b93p, (bMaxM, (drKeyShpW, (b32, (b32, (bW, (bW, msgKeysShpW)))))))))))))))))))

private def intIasShpH : RShp (embedTy idealAuthSessionTy) :=
  (sidShp, (b32, (bMaxM, (bMaxM, ((.any, bMaxM), (b32, (bMaxM, (b1568, (b32, ((.any, b32),
    (bC 8192, (bC 126000, (b108, (linOfM, (drKeyShpW, (b32, (b32, (b32, (b32, msgKeysShpH)))))))))))))))))))

private def intM5StShpW (nL : NatB) : RShp authM5AtomicTy :=
  ((intAuthStShpW nL, ((nL, initKemRecShpW), ((nL, recvKemRecShpW), (nL, intIasShpW)))),
    ((nL, ((sidShp, bW), (b32, b32))), (nL, ((sidShp, b32), msgKeysShpW))))

private def intM5StShpH (nL : NatB) : RShp authM5AtomicTy :=
  ((intAuthStShpH nL, ((nL, initKemRecShpW), ((nL, recvKemRecShpW), (nL, intIasShpH)))),
    ((nL, ((sidShp, b32), (b32, b32))), (nL, ((sidShp, b32), msgKeysShpH))))

private def intIdealShpW (nL : NatB) : RShp shA := (nL, (intIasShpW, p8PeerShpW))
private def intIdealShpH (nL : NatB) : RShp shA := (nL, (intIasShpH, p8PeerShpH))

private def muStShpW (nL : NatB) : RShp (embedTy muStTy) :=
  ((nL, ((SumTag.any, sidShp, nL), (nL, msgKeysShpW))),
   ((nL, ((SumTag.any, sidShp, nL), (b108, b93p))),
    ((nL, (nL, (bC 845668, b32))), BoolAbs.top)))

private def muStShpH (nL : NatB) : RShp (embedTy muStTy) :=
  ((nL, ((SumTag.any, sidShp, nL), (nL, msgKeysShpH))),
   ((nL, ((SumTag.any, sidShp, nL), (bC 126000, b120))),
    ((nL, (nL, (b180, b32))), BoolAbs.top)))

private def mkKeyShpW : RShp (embedTy mkKeyTy) := ((SumTag.any, (sidShp, bW), (b32, bW)), b32)
private def mkKeyShpH : RShp (embedTy mkKeyTy) := ((SumTag.any, (sidShp, b32), (b32, b32)), b32)
private def armAShpW (nL : NatB) : RShp (embedTy armAStTy) :=
  (nL, ((nL, (sidShp, nL)), ((nL, ((sidShp, b32), nL)), (nL, muStShpW nL))))
private def armAShpH (nL : NatB) : RShp (embedTy armAStTy) :=
  (nL, ((nL, (sidShp, nL)), ((nL, ((sidShp, b32), nL)), (nL, muStShpH nL))))
private def armSShpW (nL : NatB) : RShp (embedTy armSStTy) := (nL, (nL, ((nL, bMaxM), BoolAbs.top)))
private def armBShpW (nL : NatB) : RShp (embedTy armBStTy) :=
  (nL, ((nL, bMaxM), ((nL, mkKeyShpW), ((OptTag.any, mkKeyShpW), BoolAbs.top))))
private def armBShpH (nL : NatB) : RShp (embedTy armBStTy) :=
  (nL, ((nL, bMaxM), ((nL, mkKeyShpH), ((OptTag.any, mkKeyShpH), BoolAbs.top))))
private def intArmShpW (nL : NatB) : RShp intArmAtomicTy :=
  (SumTag.any, armAShpW nL, (SumTag.any, armSShpW nL, armBShpW nL))
private def intArmShpH (nL : NatB) : RShp intArmAtomicTy :=
  (SumTag.any, armAShpH nL, (SumTag.any, armSShpW nL, armBShpH nL))

private def intStW (nL : NatB) : RShp intShadowStHTy :=
  (((intM5StShpW nL, roBothAvlShpW nL), intArmShpW nL), intIdealShpW nL)

private def intStH (nL : NatB) : RShp intShadowStHTy :=
  (((intM5StShpH nL, roBothAvlShpW nL), intArmShpH nL), intIdealShpH nL)

private def intRespOnOutW : RShp authRespAtomicTy :=
  let msgW : RShp preKeyMsgT :=
    ((bW, (bW, ((), ((.any, ()), ((), bMaxM))))), (bW, (b93, b93p)))
  let buW := (bW, ((), (bW, (bW, ((.any, ((), bW)), ((), (b29, bW)))))))
  (.any, (), (.any, (bW, bW), (.any, bW, (.any, (bW, bW), (.any, buW,
    (.any, msgW, (.any, (drKeyShpW, (b32, (bW, msgW))),
      (.any, (), (.any, (drKeyShpW, (b32, (bW, b93))),
        (.any, drKeyShpW, (.inl, (b32, b32), RShp.bot _)))))))))))

private def intRespSendOutH (S : Setup) : RShp (authCodec S).R :=
  let dk := (b32, (b32, b32))
  let msg : RShp preKeyMsgT :=
    ((b32, (b32, ((), ((.any, ()), ((), b1568))))), (b32, (bC 8192, ⟨32, 1⟩)))
  (.any, (), (.inr, (bC 0, bC 0), (.inr, bC 0, (.inr, (bC 0, bC 0), (.inr, RShp.bot _,
    (.any, msg, (.any, (dk, (b32, (b32, msg))),
      (.bot, (), (.bot, (dk, (bC 0, (bC 0, bC 0))), (.bot, dk, (.bot, (bC 0, bC 0), RShp.bot _)))))))))))

private def recvShLen32 : RShp authRecvQAtomicTy :=
  (n0N, (n0N, (n0N, ((b32, (b32, ((), ((.any, ()), ((), bMaxM))))), (b32, (bMaxM, bMaxM))))))

private def intN0 (b : QueryBudget) (k : ℕ) : ℕ :=
  max (2 ^ 32) (b.q_total + 2 ^ 20) + 1560 * (k + b.q_total / 500 + 1)

private theorem intN0_ge32 (b : QueryBudget) (k : ℕ) : 2 ^ 32 ≤ intN0 b k := by
  unfold intN0; omega

private theorem int_ctx {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {M k : ℕ} (hM : M ≤ 2 ^ 17) (hk : k ≤ b.q_total + 1) :
    RegimeCtx w M (intN0 b k) (FK S b) :=
  regimeCtx_of_unboundedAuthSide_step hs (hM.trans (by decide)) (by omega)

private theorem sat_intStW_step {w M₁ M₂ a b : ℕ} {s : intShadowStHTy.denote}
    (hs : SatW w M₁ a (intStW nNext) s) (h : a + 1560 ≤ b) :
    SatW w M₂ b (intStW n0N) s :=
  sat_rshp_step (by krfl) (by krfl) h hs

private theorem sat_intStH_step {w M a b : ℕ} {s : intShadowStHTy.denote}
    (hs : SatW w M a (intStH nNext) s) (h : a + 1560 ≤ b) :
    SatW w M b (intStH n0N) s :=
  sat_rshp_step_sameM (by krfl) h hs

private theorem rshp_toAbsVal_mono_M {M₁ M₂ idx N0 : ℕ} (hM : M₁ ≤ M₂) :
    ∀ (t : Ty pqAtomicSig) (s : RShp t),
      AbsVal.Le pqBaseAbs t (RShp.toAbsVal M₁ idx N0 t s) (RShp.toAbsVal M₂ idx N0 t s)
  | .base b₀, a => by
      cases b₀ with
      | pbytes _ | bytes _ =>
          have h1 : a.eval M₁ ≤ a.eval M₂ :=
            Nat.add_le_add_left (Nat.mul_le_mul_left a.aM hM) a.c
          exact ⟨h1, h1, show 9 * a.eval M₁ + 1 ≤ 9 * a.eval M₂ + 1 by omega⟩
      | _ => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | .unit, _ => trivial
  | .bool, _ => BoolAbs.le_refl _
  | .nat, _ => ⟨le_rfl, id⟩
  | .opt t, (_, a) => ⟨OptTag.le_refl _, rshp_toAbsVal_mono_M hM t a⟩
  | .prod t u, (a, b) => ⟨rshp_toAbsVal_mono_M hM t a, rshp_toAbsVal_mono_M hM u b⟩
  | .sum t u, (_, a, b) => ⟨SumTag.le_refl _, rshp_toAbsVal_mono_M hM t a, rshp_toAbsVal_mono_M hM u b⟩
  | .list t, (_, a) => ⟨le_rfl, rshp_toAbsVal_mono_M hM t a⟩
  | .tbl t, a => rshp_toAbsVal_mono_M hM t a

private def rshpNatLeB : (t : Ty pqAtomicSig) → RShp t → RShp t → Bool
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => true
  | .nat, a, b => NatB.le a b
  | .opt t, (_, a), (_, b) => rshpNatLeB t a b
  | .prod t u, (a1, a2), (b1, b2) => rshpNatLeB t a1 b1 && rshpNatLeB u a2 b2
  | .sum t u, (_, a1, a2), (_, b1, b2) => rshpNatLeB t a1 b1 && rshpNatLeB u a2 b2
  | .list t, (l1, a), (l2, b) => NatB.le l1 l2 && rshpNatLeB t a b
  | .tbl t, a, b => rshpNatLeB t a b

private theorem sat_replace_N0_of_natLeB {w M1 M2 idx N1 N2 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (sW sH : RShp t), rshpNatLeB t sW sH = true →
      ∀ (v : t.denote),
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M1 idx N2 t sW) v →
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 idx N1 t sH) v →
        AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 idx N2 t sH) v
  | .base _, _, _, _, _, _, hH | .unit, _, _, _, _, _, hH | .bool, _, _, _, _, _, hH => hH
  | .nat, _, _, h, _, hW, _ => Nat.le_trans hW (NatB.le_eval h)
  | .opt t, (tgW, aW), (tgH, aH), h, v, hW, hH => by
      cases v with
      | none => cases tgH <;> exact hH
      | some x =>
          cases tgW <;> try exact False.elim hW
          all_goals cases tgH <;> try exact False.elim hH
          all_goals exact sat_replace_N0_of_natLeB t aW aH h x hW hH
  | .prod t u, (a1, a2), (b1, b2), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      exact ⟨sat_replace_N0_of_natLeB t a1 b1 h.1 v.1 hW.1 hH.1,
        sat_replace_N0_of_natLeB u a2 b2 h.2 v.2 hW.2 hH.2⟩
  | .sum t u, (tgW, a1, a2), (tgH, b1, b2), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      cases v with
      | inl x =>
          cases tgW <;> try exact False.elim hW
          all_goals cases tgH <;> try exact False.elim hH
          all_goals exact sat_replace_N0_of_natLeB t a1 b1 h.1 x hW hH
      | inr x =>
          cases tgW <;> try exact False.elim hW
          all_goals cases tgH <;> try exact False.elim hH
          all_goals exact sat_replace_N0_of_natLeB u a2 b2 h.2 x hW hH
  | .list t, (l1, a), (l2, b), h, v, hW, hH => by
      simp only [rshpNatLeB, Bool.and_eq_true] at h
      exact ⟨Nat.le_trans hW.1 (NatB.le_eval h.1),
        fun x hx => sat_replace_N0_of_natLeB t a b h.2 x (hW.2 x hx) (hH.2 x hx)⟩
  | .tbl t, a, b, h, v, hW, hH =>
      fun i hi => sat_replace_N0_of_natLeB t a b h (v i) (hW i hi) (hH i hi)

private theorem sat_roBothAvl_to_next {w M₁ M₂ N0 : ℕ} {avl : _}
    (h : SatW w M₁ N0 (roBothAvlShpW n0N) avl) :
    SatW w M₂ N0 (roBothAvlShpW nNext) avl :=
  sat_rshp_to_next_noM (by krfl) (by krfl) h

private theorem sat_intArmH_bumpSendCount_var {w M N0 : ℕ} {Γ : List PT}
    (x : Var Γ intArmStateTy) (ρ : Env (embedCtx Γ))
    (h : SatW w M N0 (intArmShpH n0N) (ρ.get (embedVar x))) :
    SatW w M N0 (intArmShpH nNext)
      ((mapExpr (bumpSendCountIfSE (.var x))).eval ρ) := by
  dsimp only [bumpSendCountIfSE, eCaseSum, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
    armSMk, armSSIdx, armSSendCount, armSNonB2, armSForged, mapExpr, Expr.eval]
  rcases hval : ρ.get (embedVar x) with a | (s | b) <;> rw [hval] at h
  · exact sat_rshp_le (s1 := intArmShpH n0N) (by krfl) (v := .inl a) h
  · have hNext := sat_rshp_le (s1 := intArmShpH n0N) (s2 := intArmShpH nNext) (by krfl) (v := .inr (.inl s)) h
    exact ⟨hNext.1, Nat.le_trans (Nat.add_le_add_right (show s.2.1 ≤ 0 + 0 * 0 + 1 * N0 from h.2.1) 1)
      (by omega : 0 + 0 * 0 + 1 * N0 + 1 ≤ 1560 + 0 * 0 + 1 * N0), hNext.2.2⟩
  · exact sat_rshp_le (s1 := intArmShpH n0N) (by krfl) (v := .inr (.inr b)) h

private theorem encode_nat_le12 {k : ℕ} (hk : k < 31) : (BitCodec.encode k).length ≤ 12 := by
  have h1 := encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 5 := Nat.log_lt_of_lt_pow (by positivity) (by omega)
  omega

private theorem pbLen_const {w M c : ℕ} {k : ℕ+} {bs : Bytes}
    (h : AbsVal.Sat pqBaseAbs w (PB k) (PqAuthRegimeDomain.BaseShp.toAbsVal M (.pbytes k) (bC c)) bs) :
    bs.length ≤ c := by
  have h0 := h.1
  dsimp only [PqAuthRegimeDomain.BaseShp.toAbsVal, bC, LinB.const, LinB.eval,
    PqAuthRegimeDomain.pbDom, PqAuthRegimeDomain.pqLevPred] at h0
  omega

private theorem bEnc_le {bs : Bytes} {c : ℕ} (h : bs.length ≤ c) :
    (BitCodec.encode bs).length ≤ 9 * c + 1 := by
  rw [encode_bytes_len]; omega

private theorem enc_pkm_le {ik ek kct eph pqm act : Bytes} (spkId : UInt32)
    (opk? : Option UInt32) (pqId : UInt32) {c1 c2 c3 c4 c5 c6 : ℕ}
    (h1 : ik.length ≤ c1) (h2 : ek.length ≤ c2) (h3 : kct.length ≤ c3)
    (h4 : eph.length ≤ c4) (h5 : pqm.length ≤ c5) (h6 : act.length ≤ c6) :
    (BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : _root_.SignalPqxdh.PreKeyMsg)).length ≤
      9 * (c1 + c2 + c3 + c4 + c5 + c6) + 250 := by
  have hu : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun _ => by simp [BitCodec.encode]
  have hop : (BitCodec.encode opk?).length ≤ 33 := by
    cases opk? with
    | none => simp [BitCodec.encode]
    | some u => change 1 + (BitCodec.encode u).length ≤ 33; simp [hu]
  change (((BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode spkId ++
    BitCodec.encode opk? ++ BitCodec.encode pqId ++ BitCodec.encode kct) ++
    BitCodec.encode eph ++ BitCodec.encode pqm ++ BitCodec.encode act)).length ≤ _
  simp only [List.length_append, encode_bytes_len, hu]; omega

private theorem enc_dk_le {d1 d2 d3 : Bytes} {c1 c2 c3 : ℕ}
    (h1 : d1.length ≤ c1) (h2 : d2.length ≤ c2) (h3 : d3.length ≤ c3) :
    (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3).length ≤ 9 * (c1 + c2 + c3) + 3 := by
  simp only [List.length_append, encode_bytes_len]; omega

private theorem enc_tag_pair_le {k : ℕ} (hk : k < 31) {a b : Bytes} {ca cb B : ℕ}
    (ha : a.length ≤ ca) (hb : b.length ≤ cb) (hB : 9 * (ca + cb) + 14 ≤ B) :
    (BitCodec.encode k ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ B := by
  have := encode_nat_le12 hk; simp only [List.length_append, encode_bytes_len]; omega

private theorem intRespOnOutW_noDh_and_len {S : Setup} {w M idx N0 n : ℕ}
    {t : AuthQuery S} {v : (authCodec S).R.denote}
    (hv : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal M idx N0 (authCodec S).R intRespOnOutW) v) :
    NoDhSecretsAuth v ∧
      (BitCodec.encode ((authCodec S).rdec t v)).length ≤ n + 8 * 2 ^ 23 + 2048 := by
  rcases v with ⟨⟩ | ⟨a, b⟩ | pk | ⟨a, b⟩ | ⟨ik, spkId, spk, spkSig, opk?, pqId, pqPk, pqSig⟩ |
      ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ |
      ⟨⟨d1, d2, d3⟩, rk, ck, ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩⟩ |
      ⟨⟩ | ⟨⟨d1, d2, d3⟩, rk, ck, pt⟩ | ⟨d1, d2, d3⟩ | ⟨a, b⟩ | _
  · exact ⟨trivial, (encode_nat_le12 (k := 0) (by decide)).trans (by omega)⟩
  · exact ⟨trivial, enc_tag_pair_le (k := 1) (by decide) (pbLen_const hv.1) (pbLen_const hv.2) (by omega)⟩
  · refine ⟨trivial, ?_⟩
    have h1 := bEnc_le (pbLen_const (w := w) hv); have := encode_nat_le12 (k := 2) (by decide)
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length ≤ _
    simp only [List.length_append]; omega
  · exact ⟨trivial, enc_tag_pair_le (k := 3) (by decide) (pbLen_const hv.1) (pbLen_const hv.2) (by omega)⟩
  · obtain ⟨s1, -, s2, s3, sopk, -, s4, s5⟩ := hv
    refine ⟨trivial, ?_⟩
    have hu : ∀ u : UInt32, (BitCodec.encode u).length = 32 := fun _ => by simp [BitCodec.encode]
    have hop : (BitCodec.encode opk?).length ≤ 9 * 14563 + 50 := by
      cases opk? with
      | none => simp [BitCodec.encode]
      | some p =>
          have hp := bEnc_le (pbLen_const sopk.2)
          change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length ≤ _
          simp only [List.length_cons, List.length_append, hu]; dsimp only at *; omega
    have h1 := bEnc_le (pbLen_const s1); have h2 := bEnc_le (pbLen_const s2)
    have h3 := bEnc_le (pbLen_const s3); have h4 := bEnc_le (pbLen_const s4)
    have h5 := bEnc_le (pbLen_const s5); have := encode_nat_le12 (k := 4) (by decide)
    change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode spkId ++
      BitCodec.encode spk ++ BitCodec.encode spkSig ++ BitCodec.encode opk? ++
      BitCodec.encode pqId ++ BitCodec.encode pqPk ++ BitCodec.encode pqSig)).length ≤ _
    simp only [List.length_append, hu]; dsimp only at *; omega
  · obtain ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩ := hv
    have hm := enc_pkm_le spkId opk? pqId (pbLen_const s1) (pbLen_const s2) (pbLen_const s3)
      (pbLen_const s4) (pbLen_const s5) (pbLen_const s6)
    have := encode_nat_le12 (k := 5) (by decide)
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (5 : ℕ) ++
      BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : _root_.SignalPqxdh.PreKeyMsg)).length ≤ _
    simp only [List.length_append]; dsimp only at *; omega
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩⟩ := hv
    have hm := enc_pkm_le spkId opk? pqId (pbLen_const s1) (pbLen_const s2) (pbLen_const s3)
      (pbLen_const s4) (pbLen_const s5) (pbLen_const s6)
    have hdk := enc_dk_le (pbLen_const hd1) (pbLen_const hd2) (pbLen_const hd3)
    have h4 := bEnc_le (pbLen_const hrk); have h5 := bEnc_le (pbLen_const hck)
    have := encode_nat_le12 (k := 6) (by decide)
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++
      BitCodec.encode d3) ++ BitCodec.encode rk ++ BitCodec.encode ck ++
      BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : _root_.SignalPqxdh.PreKeyMsg)).length ≤ _
    simp only [List.length_append] at hdk ⊢; dsimp only at *; omega
  · exact ⟨trivial, (encode_nat_le12 (k := 7) (by decide)).trans (by omega)⟩
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, hpt⟩ := hv
    have hdk := enc_dk_le (pbLen_const hd1) (pbLen_const hd2) (pbLen_const hd3)
    have h4 := bEnc_le (pbLen_const hrk); have h5 := bEnc_le (pbLen_const hck)
    have h6 := bEnc_le (pbLen_const hpt); have := encode_nat_le12 (k := 8) (by decide)
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++
      BitCodec.encode d3) ++ BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pt).length ≤ _
    simp only [List.length_append] at hdk ⊢; dsimp only at *; omega
  · obtain ⟨hd1, hd2, hd3⟩ := hv
    have hdk := enc_dk_le (pbLen_const hd1) (pbLen_const hd2) (pbLen_const hd3)
    have := encode_nat_le12 (k := 9) (by decide)
    refine ⟨trivial, ?_⟩
    change (BitCodec.encode (9 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++ BitCodec.encode d3)).length ≤ _
    simp only [List.length_append] at hdk ⊢; dsimp only at *; omega
  · exact ⟨trivial, enc_tag_pair_le (k := 10) (by decide) (pbLen_const hv.1) (pbLen_const hv.2) (by omega)⟩
  · cases hv

private theorem encode_rdec_le_of_intRespSendOutH {S : Setup} {w idx N0 n : ℕ}
    (hn : authWireMin ≤ n) (t : AuthQuery S) {rv : (authCodec S).R.denote}
    (hr : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal (n / 18) idx N0 (authCodec S).R (intRespSendOutH S)) rv) :
    (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n := by
  have hMin : 400000 ≤ n := le_trans (by decide : 400000 ≤ authWireMin) hn
  rcases rv with ⟨⟩ | _ | _ | _ | _ | ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ |
      ⟨⟨d1, d2, d3⟩, rk, ck, ⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩⟩ |
      _ | _ | _ | _ | _
  · exact (encode_nat_le12 (k := 0) (by decide)).trans (by omega)
  all_goals try exact False.elim hr
  · obtain ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩ := hr
    have hm := enc_pkm_le spkId opk? pqId (pbLen_const s1) (pbLen_const s2) (pbLen_const s3)
      (pbLen_const s4) (pbLen_const s5) (show act.length ≤ 32 + 1 * (n / 18) from s6.1)
    have h0 := encode_nat_le12 (k := 5) (by decide)
    change (BitCodec.encode (5 : ℕ) ++
      BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : _root_.SignalPqxdh.PreKeyMsg)).length ≤ n
    simp only [List.length_append]; dsimp only at *; omega
  · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, ⟨⟨s1, s2, -, -, -, s3⟩, s4, s5, s6⟩⟩ := hr
    have hm := enc_pkm_le spkId opk? pqId (pbLen_const s1) (pbLen_const s2) (pbLen_const s3)
      (pbLen_const s4) (pbLen_const s5) (show act.length ≤ 32 + 1 * (n / 18) from s6.1)
    have hdk := enc_dk_le (pbLen_const hd1) (pbLen_const hd2) (pbLen_const hd3)
    have h4 := bEnc_le (pbLen_const hrk); have h5 := bEnc_le (pbLen_const hck)
    have h0 := encode_nat_le12 (k := 6) (by decide)
    change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++
      BitCodec.encode d3) ++ BitCodec.encode rk ++ BitCodec.encode ck ++
      BitCodec.encode (⟨⟨ik, ek, spkId, opk?, pqId, kct⟩, eph, pqm, act⟩ : _root_.SignalPqxdh.PreKeyMsg)).length ≤ n
    simp only [List.length_append] at hdk ⊢; dsimp only at *; omega

private theorem encode_rdec_le_of_intRecvOutH {S : Setup} {w idx N0 n : ℕ}
    (hn : authWireMin ≤ n) {t : AuthQuery S} (ht : ((authGame S).encQ t).length ≤ n)
    {k' : Fin S.N_id} {j : Fin S.N_recv} {msg : _root_.SignalPqxdh.PreKeyMsg}
    (hkem : 165 ≤ msg.hdr.kemCt.length)
    (htEq : (∃ o, t = .recvOPK k' j o msg) ∨ (∃ l, t = .recvNoOPK k' j l msg))
    {rv : (authCodec S).R.denote}
    (hr : AbsVal.Sat pqBaseAbs w (authCodec S).R
      (RShp.toAbsVal (max (n / 18) msg.aeadCt.length) idx N0 (authCodec S).R (respRecvOutH S)) rv) :
    (BitCodec.encode ((authCodec S).rdec t rv)).length ≤ n := by
  by_cases hle : msg.aeadCt.length ≤ n / 18
  · rw [Nat.max_eq_left hle] at hr
    have hMin : 400000 ≤ n := le_trans (by decide : 400000 ≤ authWireMin) hn
    rcases rv with ⟨⟩ | _ | _ | _ | _ | _ | _ | ⟨⟩ | ⟨⟨d1, d2, d3⟩, rk, ck, pt⟩ | _ | _ | _
    · exact (encode_nat_le12 (k := 0) (by decide)).trans (by omega)
    all_goals try exact False.elim hr
    · exact (encode_nat_le12 (k := 7) (by decide)).trans (by omega)
    · obtain ⟨⟨hd1, hd2, hd3⟩, hrk, hck, hpt⟩ := hr
      have h1 := bEnc_le (pbLen_const hd1); have h2 := bEnc_le (pbLen_const hd2)
      have h3 := bEnc_le (pbLen_const hd3); have h4 := bEnc_le (pbLen_const hrk)
      have h5 := bEnc_le (pbLen_const hck); have h6 := bEnc_le (show pt.length ≤ 0 + 1 * (n / 18) from hpt.1)
      have h0 := encode_nat_le12 (k := 8) (by decide)
      change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode d1 ++ BitCodec.encode d2 ++
        BitCodec.encode d3) ++ BitCodec.encode rk ++ BitCodec.encode ck ++
        BitCodec.encode pt).length ≤ n
      simp only [List.length_append]; dsimp only at *; omega
  · rw [Nat.max_eq_right (Nat.le_of_not_le hle)] at hr
    exact encode_rdec_le_of_respFitR hn t ht rv
      (respRecvOutH_to_respFitR
        (by rcases htEq with ⟨o, rfl⟩ | ⟨l, rfl⟩
            · exact Or.inl ⟨k', j, o, msg, rfl, hkem, le_rfl⟩
            · exact Or.inr ⟨k', j, l, msg, rfl, hkem, le_rfl⟩) hr)

private abbrev env1 {a : PT} (s : RShp (embedTy a)) : REnv [embedTy a] := .cons s .nil

private def rawHmLift1 {a b : PT} (c : Comp pqxdhOps hmI [a] b) :
    Comp pqAtomicOps pqPrfHmacIface [embedTy a] (embedTy b) :=
  mapComp tlPrfHmac c

private abbrev intBaseC {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqAtomicOps pqPrfHmacIface [embedTy (.prod authM5StateTy arg)] (embedTy RSM5) :=
  mapComp tlPrfHmac (liftPrimComp (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
    letV (.snd (.var (.succ .zero))) fun x => step mst x))

private abbrev intInitTailC :
    Comp pqAtomicOps pqPrfHmacIface [embedTy (.prod .unit (.prod authM5StateTy intArmStateTy)), .unit]
      (.prod .unit intShadowStTy) :=
  .ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) emptyRoBothAvlE) (.snd (.snd .v0))))

private abbrev intRoArmBodyC (cap : ℕ) :
    Comp pqAtomicOps pqPrfHmacIface [PB 192, intShadowStTy] (.prod authRespAtomicTy intShadowStTy) :=
  .bind (roM5ShadowArmC aiPrfHmac false cap (.fst .v1) .v0)
    (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))

private abbrev intRoRootArmBodyC (cap : ℕ) :
    Comp pqAtomicOps pqPrfHmacIface [.prod (PB 32) (PB 32), intShadowStTy]
      (.prod authRespAtomicTy intShadowStTy) :=
  .bind (roRootM5ShadowArmC aiPrfHmac false cap (.fst .v1) .v0)
    (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1)))))

/-! ### §2a. `Rec`-based Evaluators (Zero `Comp.brecOn` / `mapComp` / `liftPrimComp` Overhead) -/

section FastRecEval

private abbrev primI := _root_.SignalPqxdh.LegacyCosted.pqPrimIface

-- Atomic `@Expr.rec` / `@Comp.rec` loop caps, lits, `compQPred`, `compRename`, and `evalCompR`
private noncomputable def exprLoopCapsRec {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : List ℕ :=
  @Expr.rec pqAtomicSig pqAtomicOps (fun _ _ _ => List ℕ)
    (fun _ => []) [] (fun _ => []) (fun _ => [])
    (fun _ _ a b => a ++ b) (fun _ _ a b => a ++ b)
    (fun _ _ a => a) (fun _ _ a => a) (fun _ _ a => a)
    (fun _ _ a b => a ++ b) (fun _ _ a b => a ++ b)
    (fun _ a => a) (fun _ _ a b => a ++ b)
    (fun _ _ _ c a b => c ++ a ++ b)
    (fun _ _ a b => a ++ b) (fun _ a => a) (fun _ a => a)
    (fun _ a => a) (fun _ a => a) [] (fun _ a => a)
    (fun _ _ _ e n s => e ++ n ++ s) (fun _ _ _ e l r => e ++ l ++ r)
    (fun _ _ a b => a ++ b) (fun _ _ a => a)
    [] (fun _ _ a b => a ++ b) (fun _ a => a) (fun _ _ a b => a ++ b)
    (fun K _ _ a b => K :: (a ++ b))
    (fun K _ _ l p => K :: (l ++ p)) (fun K _ _ l p => K :: (l ++ p))
    (fun K _ _ l f => K :: (l ++ f)) (fun K _ _ _ l z f => K :: (l ++ z ++ f))
    (fun _ a => a) (fun _ _ m i => m ++ i) (fun _ _ _ m i v => m ++ i ++ v)
    Γ t e

private theorem exprLoopCaps_eq_rec {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    PqAuthRegimeExpr.exprLoopCaps e = exprLoopCapsRec e := by
  induction e <;> simp only [PqAuthRegimeExpr.exprLoopCaps, exprLoopCapsRec, *]

private noncomputable def compLoopCapsRec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) : List ℕ :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I (fun _ _ _ => List ℕ)
    (fun e => exprLoopCapsRec e)
    (fun _ _ a b => a ++ b)
    (fun b _ _ c d => exprLoopCapsRec b ++ c ++ d)
    (fun e _ _ n s => exprLoopCapsRec e ++ n ++ s)
    (fun e _ _ l r => exprLoopCapsRec e ++ l ++ r)
    (fun _ e => exprLoopCapsRec e)
    (fun _ e => exprLoopCapsRec e)
    (fun K e _ b => K :: (exprLoopCapsRec e ++ b))
    (fun K l _ p => K :: (exprLoopCapsRec l ++ p))
    (fun K l _ p => K :: (exprLoopCapsRec l ++ p))
    (fun K l _ f => K :: (exprLoopCapsRec l ++ f))
    (fun K l _ mk p => K :: (exprLoopCapsRec l ++ p ++ exprLoopCapsRec mk))
    (fun K l z _ f => K :: (exprLoopCapsRec l ++ exprLoopCapsRec z ++ f))
    Γ t c

private theorem compLoopCaps_eq_rec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    compLoopCaps I c = compLoopCapsRec I c := by
  induction c <;> simp only [compLoopCaps, compLoopCapsRec, exprLoopCaps_eq_rec, *]

private noncomputable def exprLitsLeBRec (B : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : Bool :=
  @Expr.rec pqAtomicSig pqAtomicOps (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun n => decide (n ≤ B))
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun k _ a => decide (k ≤ 1024) && a)
    (fun k _ a => decide (k ≤ B) && a) (fun k _ a => decide (k ≤ B) && a)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ c a b => c && a && b)
    (fun _ _ a b => a && b) (fun _ a => a) (fun _ a => a)
    (fun _ a => a) (fun _ a => a) true (fun _ a => a)
    (fun _ _ _ e n s => e && n && s) (fun _ _ _ e l r => e && l && r)
    (fun _ _ a b => a && b) (fun _ _ a => a)
    true (fun _ _ a b => a && b) (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ l p => l && p) (fun _ _ _ l p => l && p)
    (fun _ _ _ l f => l && f) (fun _ _ _ _ l z f => l && z && f)
    (fun _ a => a) (fun _ _ m i => m && i) (fun _ _ _ m i v => m && i && v)
    Γ t e

private theorem exprLitsLeB_eq_rec (B : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    PqAuthRegimeArms.exprLitsLeB B e = exprLitsLeBRec B e := by
  induction e <;> simp only [PqAuthRegimeArms.exprLitsLeB, exprLitsLeBRec, *]

private noncomputable def compLitsLeBIRec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (hSmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers 0 Empty) (B : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) : Bool :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I (fun _ _ _ => Bool)
    (fun e => exprLitsLeBRec B e)
    (fun _ _ a b => a && b)
    (fun b _ _ c d => exprLitsLeBRec B b && c && d)
    (fun e _ _ n s => exprLitsLeBRec B e && n && s)
    (fun e _ _ l r => exprLitsLeBRec B e && l && r)
    (fun sm e => (match hSmp ▸ sm with | .index n => decide (n ≤ B) | _ => true) && exprLitsLeBRec B e)
    (fun _ e => exprLitsLeBRec B e)
    (fun _ e _ b => exprLitsLeBRec B e && b)
    (fun _ l _ p => exprLitsLeBRec B l && p)
    (fun _ l _ p => exprLitsLeBRec B l && p)
    (fun _ l _ f => exprLitsLeBRec B l && f)
    (fun _ l _ mk p => exprLitsLeBRec B l && p && exprLitsLeBRec B mk)
    (fun _ l z _ f => exprLitsLeBRec B l && exprLitsLeBRec B z && f)
    Γ t c

private theorem compLitsLeBI_eq_rec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (hSmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers 0 Empty) (B : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    compLitsLeBI I hSmp B c = compLitsLeBIRec I hSmp B c := by
  induction c <;> simp only [compLitsLeBI, compLitsLeBIRec, exprLitsLeB_eq_rec, *]; rfl

private noncomputable def compQPredRec {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (p : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) : Bool :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I (fun _ _ _ => Bool)
    (fun _ => true)
    (fun _ _ a b => a && b)
    (fun _ _ _ c d => c && d)
    (fun _ _ _ n s => n && s)
    (fun _ _ _ l r => l && r)
    (fun _ _ => true)
    (fun g _ => p g)
    (fun _ _ _ b => b)
    (fun _ _ _ b => b)
    (fun _ _ _ b => b)
    (fun _ _ _ b => b)
    (fun _ _ _ _ b => b)
    (fun _ _ _ _ b => b)
    Γ t c

private theorem compQPred_eq_rec {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (p : I.Tag → Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    compQPred p c = compQPredRec p c := by
  induction c <;> simp only [compQPred, compQPredRec, *]

private theorem syncBodyC_noQ (cap : ℕ) :
    compQPred (I := pqPrfHmacIface) (fun _ => false) (syncBodyC (I := pqPrfHmacIface) cap) = true := by
  rw [compQPred_eq_rec]; krfl

private noncomputable def exprRenameRec {S : Sig} {O : Ops S}
    {Γ Δ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (∀ {a}, Var Γ a → Var Δ a) → Expr O Δ t :=
  @Expr.rec S O (fun Γ t _ => ∀ (Δ : List (Ty S)), (∀ {a}, Var Γ a → Var Δ a) → Expr O Δ t)
    (fun v _ ξ => .var (ξ v))
    (fun _ _ => .unit) (fun b _ _ => .bool b) (fun n _ _ => .nat n)
    (fun _ _ fa fb Δ ξ => .add (fa Δ ξ) (fb Δ ξ))
    (fun _ _ fa fb Δ ξ => .sub (fa Δ ξ) (fb Δ ξ))
    (fun k _ fa Δ ξ => .mulK k (fa Δ ξ))
    (fun k _ fa Δ ξ => .divK k (fa Δ ξ))
    (fun k _ fa Δ ξ => .modK k (fa Δ ξ))
    (fun _ _ fa fb Δ ξ => .lt (fa Δ ξ) (fb Δ ξ))
    (fun _ _ fa fb Δ ξ => .eqN (fa Δ ξ) (fb Δ ξ))
    (fun _ fa Δ ξ => .not (fa Δ ξ))
    (fun _ _ fa fb Δ ξ => .and (fa Δ ξ) (fb Δ ξ))
    (fun _ _ _ fc fa fb Δ ξ => .ite (fc Δ ξ) (fa Δ ξ) (fb Δ ξ))
    (fun _ _ fa fb Δ ξ => .pair (fa Δ ξ) (fb Δ ξ))
    (fun _ fa Δ ξ => .fst (fa Δ ξ))
    (fun _ fa Δ ξ => .snd (fa Δ ξ))
    (fun _ fa Δ ξ => .inl (fa Δ ξ))
    (fun _ fa Δ ξ => .inr (fa Δ ξ))
    (fun _ _ => .none)
    (fun _ fa Δ ξ => .some (fa Δ ξ))
    (fun _ _ _ fe fn fs Δ ξ => .caseOpt (fe Δ ξ) (fn Δ ξ) (fs (_ :: Δ) (liftRen ξ)))
    (fun _ _ _ fe fl fr Δ ξ =>
      .caseSum (fe Δ ξ) (fl (_ :: Δ) (liftRen ξ)) (fr (_ :: Δ) (liftRen ξ)))
    (fun _ _ fa fb Δ ξ => .letE (fa Δ ξ) (fb (_ :: Δ) (liftRen ξ)))
    (fun o _ fa Δ ξ => .op o (fa Δ ξ))
    (fun _ _ => .nil)
    (fun _ _ fx fl Δ ξ => .cons (fx Δ ξ) (fl Δ ξ))
    (fun _ fl Δ ξ => .len (fl Δ ξ))
    (fun _ _ fn fl Δ ξ => .take (fn Δ ξ) (fl Δ ξ))
    (fun K _ _ fa fb Δ ξ => .appendL K (fa Δ ξ) (fb Δ ξ))
    (fun K _ _ fl fp Δ ξ => .findB K (fl Δ ξ) (fp (_ :: Δ) (liftRen ξ)))
    (fun K _ _ fl fp Δ ξ => .anyB K (fl Δ ξ) (fp (_ :: Δ) (liftRen ξ)))
    (fun K _ _ fl ff Δ ξ => .mapB K (fl Δ ξ) (ff (_ :: Δ) (liftRen ξ)))
    (fun K _ _ _ fl fz ff Δ ξ =>
      .foldrB K (fl Δ ξ) (fz Δ ξ) (ff (_ :: _ :: Δ) (liftRen (liftRen ξ))))
    (fun _ fa Δ ξ => .tconst (fa Δ ξ))
    (fun _ _ fm fi Δ ξ => .tget (fm Δ ξ) (fi Δ ξ))
    (fun _ _ _ fm fi fv Δ ξ => .tset (fm Δ ξ) (fi Δ ξ) (fv Δ ξ))
    Γ t e Δ

private theorem exprRename_eq_rec {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t) :
    exprRename ξ e = exprRenameRec e ξ := by
  induction e generalizing Δ <;> simp only [exprRename, exprRenameRec] at * <;> simp only [*]

private noncomputable def compRenameRec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (∀ {a}, Var Γ a → Var Δ a) → Comp O I Δ t :=
  @Comp.rec S ι T O I
    (fun Γ t _ => ∀ (Δ : List (Ty S)), (∀ {a}, Var Γ a → Var Δ a) → Comp O I Δ t)
    (fun e _ ξ => .ret (exprRenameRec e ξ))
    (fun _ _ fc fk Δ ξ => .bind (fc Δ ξ) (fk (_ :: Δ) (liftRen ξ)))
    (fun b _ _ fc fd Δ ξ => .ite (exprRenameRec b ξ) (fc Δ ξ) (fd Δ ξ))
    (fun e _ _ fn fs Δ ξ => .caseOpt (exprRenameRec e ξ) (fn Δ ξ) (fs (_ :: Δ) (liftRen ξ)))
    (fun e _ _ fl fr Δ ξ =>
      .caseSum (exprRenameRec e ξ) (fl (_ :: Δ) (liftRen ξ)) (fr (_ :: Δ) (liftRen ξ)))
    (fun s e _ ξ => .sample s (exprRenameRec e ξ))
    (fun g e _ ξ => .query g (exprRenameRec e ξ))
    (fun n e _ fb Δ ξ => .iter n (exprRenameRec e ξ) (fb (_ :: Δ) (liftRen ξ)))
    (fun K l _ fp Δ ξ => .findM K (exprRenameRec l ξ) (fp (_ :: Δ) (liftRen ξ)))
    (fun K l _ fp Δ ξ => .anyM K (exprRenameRec l ξ) (fp (_ :: Δ) (liftRen ξ)))
    (fun K l _ ff Δ ξ => .mapM K (exprRenameRec l ξ) (ff (_ :: Δ) (liftRen ξ)))
    (fun K l _ mk fp Δ ξ =>
      .consumeFirstM K (exprRenameRec l ξ) (fp (_ :: Δ) (liftRen ξ))
        (exprRenameRec mk (liftRen ξ)))
    (fun K l z _ ff Δ ξ =>
      .foldM K (exprRenameRec l ξ) (exprRenameRec z ξ)
        (ff (_ :: _ :: Δ) (liftRen (liftRen ξ))))
    Γ t c Δ

private theorem compRename_eq_rec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp O I Γ t) :
    compRename ξ c = compRenameRec c ξ := by
  induction c generalizing Δ <;>
    simp only [compRename, compRenameRec, exprRename_eq_rec] at * <;> simp only [*]

private theorem intRoArmBodyC_ren {Δ : List (Ty pqAtomicSig)} (cap : ℕ) :
    compRename (renHead2 (Γ := Δ)) (intRoArmBodyC cap) =
      .bind (roM5ShadowArmC aiPrfHmac false cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))) := by
  rw [compRename_eq_rec]; krfl

private theorem intRoRootArmBodyC_ren {Δ : List (Ty pqAtomicSig)} (cap : ℕ) :
    compRename (renHead2 (Γ := Δ)) (intRoRootArmBodyC cap) =
      .bind (roRootM5ShadowArmC aiPrfHmac false cap (.fst .v1) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (addNonB2IfSBAtomicE (.snd .v2) (.fst .v1))))) := by
  rw [compRename_eq_rec]; krfl

-- Atomic `@Ty.rec` / `@Expr.rec` / `@Comp.rec` `evalCompR`
private noncomputable def rBot (t : Ty pqAtomicSig) : RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t)
    (fun b => PqAuthRegimeDomain.BaseShp.bot b)
    () BoolAbs.bot (NatB.const 0)
    (fun _ r => (OptTag.bot, r))
    (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2))
    (fun _ r => (NatB.const 0, r))
    (fun _ r => r)
    t

private noncomputable def rJoin (t : Ty pqAtomicSig) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t)
    (fun b => PqAuthRegimeDomain.BaseShp.join b)
    (fun _ _ => ()) BoolAbs.join NatB.join
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (NatB.join a.1 b.1, r a.2 b.2))
    (fun _ r => r)
    t

private noncomputable def rLe (t : Ty pqAtomicSig) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool)
    (fun b => PqAuthRegimeDomain.BaseShp.le b)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.le
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.le a.1 b.1 && r a.2 b.2)
    (fun _ r => r)
    t

private noncomputable def rLeStep (t : Ty pqAtomicSig) : RShp t → RShp t → Bool :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → Bool)
    (fun b => PqAuthRegimeDomain.BaseShp.le b)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.leStep
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.leStep a.1 b.1 && r a.2 b.2)
    (fun _ r => r)
    t

private noncomputable def rBumpI (d : ℕ) (t : Ty pqAtomicSig) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t)
    (fun _ a => a) id id (NatB.bumpI d)
    (fun _ r a => (a.1, r a.2))
    (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2))
    (fun _ r a => (NatB.bumpI d a.1, r a.2))
    (fun _ r => r)
    t

private noncomputable def rBumpDiff (t : Ty pqAtomicSig) : RShp t → RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t → RShp t)
    (fun _ _ a => a) (fun _ _ => ()) (fun _ b => b) NatB.bumpDiff
    (fun _ r s a => (a.1, r s.2 a.2))
    (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (NatB.bumpDiff s.1 a.1, r s.2 a.2))
    (fun _ r => r)
    t

private noncomputable def rCollapseI (tag : FuelTag) (t : Ty pqAtomicSig) : RShp t → RShp t :=
  @Ty.rec pqAtomicSig (fun t => RShp t → RShp t)
    (fun _ a => a) id id (FuelTag.collapseI tag)
    (fun _ r a => (a.1, r a.2))
    (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2))
    (fun _ r a => (FuelTag.collapseI tag a.1, r a.2))
    (fun _ r => r)
    t

private noncomputable def rEnvGet {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ε : REnv Γ) (v : Var Γ t) : RShp t :=
  @Var.rec pqAtomicSig (fun Γ t _ => REnv Γ → RShp t)
    (fun {_ _} ε => match ε with | .cons a _ => a)
    (fun {_ _ _} _ ih ε => match ε with | .cons _ ε' => ih ε')
    Γ t v ε

private noncomputable def rEnvNoI {Γ : List (Ty pqAtomicSig)} (ε : REnv Γ) : Bool :=
  @REnv.rec (fun _ _ => Bool)
    true
    (fun {t _} a _ ih => rLe t a (rCollapseI (.const 0) t a) && ih)
    Γ ε

private theorem rBot_eq (t : Ty pqAtomicSig) : RShp.bot t = rBot t := by
  induction t <;> simp only [RShp.bot, rBot, *]

private theorem rJoin_eq (t : Ty pqAtomicSig) (a b : RShp t) : RShp.join t a b = rJoin t a b := by
  induction t <;> simp only [RShp.join, rJoin, *]

private theorem rLe_eq (t : Ty pqAtomicSig) (a b : RShp t) : RShp.le t a b = rLe t a b := by
  induction t <;> simp only [RShp.le, rLe, *]

private theorem rLeStep_eq (t : Ty pqAtomicSig) (a b : RShp t) :
    RShp.leStep t a b = rLeStep t a b := by
  induction t <;> simp only [RShp.leStep, rLeStep, *]

private theorem rBumpI_eq (d : ℕ) (t : Ty pqAtomicSig) (a : RShp t) :
    RShp.bumpI d t a = rBumpI d t a := by
  induction t <;> simp only [RShp.bumpI, rBumpI, id, *]

private theorem rBumpDiff_eq (t : Ty pqAtomicSig) (s a : RShp t) :
    RShp.bumpDiff t s a = rBumpDiff t s a := by
  induction t <;> simp only [RShp.bumpDiff, rBumpDiff, *]

private theorem rCollapseI_eq (tag : FuelTag) (t : Ty pqAtomicSig) (a : RShp t) :
    RShp.collapseI tag t a = rCollapseI tag t a := by
  induction t <;> simp only [RShp.collapseI, rCollapseI, id, *]

private theorem rEnvGet_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ε : REnv Γ) (v : Var Γ t) : ε.get v = rEnvGet ε v := by
  induction v with
  | zero => cases ε; rfl
  | succ _ ih => cases ε; exact ih _

private theorem rEnvNoI_eq {Γ : List (Ty pqAtomicSig)} (ε : REnv Γ) : ε.noI = rEnvNoI ε := by
  induction ε <;> simp only [REnv.noI, rEnvNoI, rLe_eq, rCollapseI_eq, *]

private noncomputable def evalExprRec (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Expr.rec pqAtomicSig pqAtomicOps
    (fun Γ t _ => List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun v ts ε => some (rEnvGet ε v, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ =>
      some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN,
        WorkP.zero, ts))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε
      let s := sa.add sb; if s.fitsOk then some (s, wa.add wb, ts2) else none)
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε
      some (sa, wa.add wb, ts2))
    (fun _ _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let s := sa.smul 1024
      if s.fitsOk then some (s, wa, ts1) else none)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (BoolAbs.not sa, wa, ts1))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε
      some (BoolAbs.and sa sb, wa.add wb, ts2))
    (fun {_ t} _ _ _ fc fa fb ts ε => do
      let (sc, wc, ts1) ← fc ts ε; let (sa, wa, ts2) ← fa ts1 ε; let (sb, wb, ts3) ← fb ts2 ε
      match sc with
      | BoolAbs.bot => some (rBot t, wc, ts3)
      | _ => some (rJoin t sa sb, wc.add (wa.join wb), ts3))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε; some ((sa, sb), wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.1, wa, ts1))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.2, wa, ts1))
    (fun {_ _ u} _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inl, sa, rBot u), wa, ts1))
    (fun {_ t _} _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inr, rBot t, sa), wa, ts1))
    (fun {_ t} ts _ => some ((.none, rBot t), WorkP.zero, ts))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((OptTag.some, sa), wa, ts1))
    (fun {_ _ u} _ _ _ fe fn fs ts ε => do
      let ((tg, ae), we, ts1) ← fe ts ε; let (sn, wn, ts2) ← fn ts1 ε
      let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (rBot u, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (rJoin u sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ v} _ _ _ fe fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← fe ts ε
      let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (rBot v, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (rJoin v sl sr, we.add (wl.join wr), ts3))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 (.cons sa ε)
      some (sb, wa.add wb, ts2))
    (fun o _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (s', wo) ← PqAuthRegimeDomain.pqOpEval o sa
      some (s', wa.add wo, ts1))
    (fun {_ t} ts _ => some ((NatB.const 0, rBot t), WorkP.zero, ts))
    (fun {_ t} _ _ fx fl ts ε => do
      let (sx, wx, ts1) ← fx ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', rJoin t sx sl), wx.add wl, ts2) else none)
    (fun _ fl ts ε => do let ((ll, _), wl, ts1) ← fl ts ε; some (ll, wl, ts1))
    (fun _ _ fn fl ts ε => do
      let (_, wn, ts1) ← fn ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε
      some ((ll, sl), wn.add wl, ts2))
    (fun {_ t} _ _ _ fa fb ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sa), wa, ts1) ← fa ts0 ε; let ((_, sb), wb, ts2) ← fb ts1 ε
      some ((tg.toNatB, rJoin t sa sb), wa.add wb, ts2))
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
    (fun {_ _ u} _ _ _ _ fl fz ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (sz, wz, ts2) ← fz ts1 ε
      let (sf1, wf1, ts3) ← ff ts2 (.cons sl (.cons sz ε))
      if rLe u sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := rJoin u sz sf1
        let (sf2, wf2, _) ← ff ts2 (.cons sl (.cons inv0 ε))
        if rLe u sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if rEnvNoI (.cons sl ε) then
          let invI := rBumpDiff u sf2 inv0
          let (sf3, wf3, _) ← ff ts2 (.cons sl (.cons invI ε))
          if rLeStep u sf3 invI then
            let wt ← WorkP.mulTag tg wf3; some (rCollapseI tg u invI, (wl.add wz).add wt, ts3)
          else none
        else none)
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => do
      let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; some (sm, wm.add wi, ts2))
    (fun {_ t} _ _ _ fm fi fv ts ε => do
      let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; let (sv, wv, ts3) ← fv ts2 ε
      some (rJoin t sm sv, (wm.add wi).add wv, ts3))
    Γ t e

private theorem evalExprR_eq_rec (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    PqAuthRegimeExpr.evalExprR litNat ts ε e = evalExprRec litNat e ts ε := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (rEnvGet_eq ε v)
  | unit | bool _ | nat _ => rfl
  | none => exact congrArg (fun x => some ((OptTag.none, x), WorkP.zero, ts)) (rBot_eq _)
  | nil => exact congrArg (fun x => some ((NatB.const 0, x), WorkP.zero, ts)) (rBot_eq _)
  | add a b iha ihb =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a
                 let (sb, wb, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε b
                 let s := sa.add sb; if s.fitsOk then some (s, wa.add wb, ts2) else none) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε
                 let (sb, wb, ts2) ← evalExprRec litNat b ts1 ε
                 let s := sa.add sb; if s.fitsOk then some (s, wa.add wb, ts2) else none)
      simp only [iha, ihb]
  | sub a b iha ihb =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a
                 let (_, wb, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε b
                 some (sa, wa.add wb, ts2)) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε
                 let (_, wb, ts2) ← evalExprRec litNat b ts1 ε
                 some (sa, wa.add wb, ts2))
      simp only [iha, ihb]
  | mulK _ a iha =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a
                 let s := sa.smul 1024; if s.fitsOk then some (s, wa, ts1) else none) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε
                 let s := sa.smul 1024; if s.fitsOk then some (s, wa, ts1) else none)
      simp only [iha]
  | divK _ _ iha | modK _ _ iha | tconst _ iha => exact iha ts ε
  | lt a b iha ihb | eqN a b iha ihb =>
      change (do let (_, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a
                 let (_, wb, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε b
                 some (BoolAbs.top, wa.add wb, ts2)) =
             (do let (_, wa, ts1) ← evalExprRec litNat a ts ε
                 let (_, wb, ts2) ← evalExprRec litNat b ts1 ε
                 some (BoolAbs.top, wa.add wb, ts2))
      simp only [iha, ihb]
  | not a iha =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a; some (BoolAbs.not sa, wa, ts1)) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε; some (BoolAbs.not sa, wa, ts1))
      simp only [iha]
  | and a b iha ihb =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a
                 let (sb, wb, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε b
                 some (BoolAbs.and sa sb, wa.add wb, ts2)) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε
                 let (sb, wb, ts2) ← evalExprRec litNat b ts1 ε
                 some (BoolAbs.and sa sb, wa.add wb, ts2))
      simp only [iha, ihb]
  | ite c a b ihc iha ihb =>
      change (do let (sc, wc, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε c
                 let (sa, wa, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε a
                 let (sb, wb, ts3) ← PqAuthRegimeExpr.evalExprR litNat ts2 ε b
                 match sc with
                 | BoolAbs.bot => some (RShp.bot _, wc, ts3)
                 | _ => some (RShp.join _ sa sb, wc.add (wa.join wb), ts3)) =
             (do let (sc, wc, ts1) ← evalExprRec litNat c ts ε
                 let (sa, wa, ts2) ← evalExprRec litNat a ts1 ε
                 let (sb, wb, ts3) ← evalExprRec litNat b ts2 ε
                 match sc with
                 | BoolAbs.bot => some (rBot _, wc, ts3)
                 | _ => some (rJoin _ sa sb, wc.add (wa.join wb), ts3))
      simp only [ihc, iha, ihb, rBot_eq, rJoin_eq]
  | pair a b iha ihb =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a
                 let (sb, wb, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε b
                 some ((sa, sb), wa.add wb, ts2)) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε
                 let (sb, wb, ts2) ← evalExprRec litNat b ts1 ε
                 some ((sa, sb), wa.add wb, ts2))
      simp only [iha, ihb]
  | fst a iha =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a; some (sa.1, wa, ts1)) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε; some (sa.1, wa, ts1))
      simp only [iha]
  | snd a iha =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a; some (sa.2, wa, ts1)) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε; some (sa.2, wa, ts1))
      simp only [iha]
  | inl a iha =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a; some ((SumTag.inl, sa, RShp.bot _), wa, ts1)) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε; some ((SumTag.inl, sa, rBot _), wa, ts1))
      simp only [iha, rBot_eq]
  | inr a iha =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a; some ((SumTag.inr, RShp.bot _, sa), wa, ts1)) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε; some ((SumTag.inr, rBot _, sa), wa, ts1))
      simp only [iha, rBot_eq]
  | some a iha =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a; some ((OptTag.some, sa), wa, ts1)) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε; some ((OptTag.some, sa), wa, ts1))
      simp only [iha]
  | caseOpt e n s ihe ihn ihs =>
      change (do let ((tg, ae), we, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε e
                 let (sn, wn, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε n
                 let (ss, ws, ts3) ← PqAuthRegimeExpr.evalExprR litNat ts2 (.cons ae ε) s
                 match tg with
                 | .bot => some (RShp.bot _, we, ts3) | .none => some (sn, we.add wn, ts3)
                 | .some => some (ss, we.add ws, ts3) | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)) =
             (do let ((tg, ae), we, ts1) ← evalExprRec litNat e ts ε
                 let (sn, wn, ts2) ← evalExprRec litNat n ts1 ε
                 let (ss, ws, ts3) ← evalExprRec litNat s ts2 (.cons ae ε)
                 match tg with
                 | .bot => some (rBot _, we, ts3) | .none => some (sn, we.add wn, ts3)
                 | .some => some (ss, we.add ws, ts3) | .any => some (rJoin _ sn ss, we.add (wn.join ws), ts3))
      simp only [ihe, ihn, ihs, rBot_eq, rJoin_eq]
  | caseSum e l r ihe ihl ihr =>
      change (do let ((tg, al, ar), we, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε e
                 let (sl, wl, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 (.cons al ε) l
                 let (sr, wr, ts3) ← PqAuthRegimeExpr.evalExprR litNat ts2 (.cons ar ε) r
                 match tg with
                 | .bot => some (RShp.bot _, we, ts3) | .inl => some (sl, we.add wl, ts3)
                 | .inr => some (sr, we.add wr, ts3) | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)) =
             (do let ((tg, al, ar), we, ts1) ← evalExprRec litNat e ts ε
                 let (sl, wl, ts2) ← evalExprRec litNat l ts1 (.cons al ε)
                 let (sr, wr, ts3) ← evalExprRec litNat r ts2 (.cons ar ε)
                 match tg with
                 | .bot => some (rBot _, we, ts3) | .inl => some (sl, we.add wl, ts3)
                 | .inr => some (sr, we.add wr, ts3) | .any => some (rJoin _ sl sr, we.add (wl.join wr), ts3))
      simp only [ihe, ihl, ihr, rBot_eq, rJoin_eq]
  | letE a b iha ihb =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a
                 let (sb, wb, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 (.cons sa ε) b
                 some (sb, wa.add wb, ts2)) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε
                 let (sb, wb, ts2) ← evalExprRec litNat b ts1 (.cons sa ε)
                 some (sb, wa.add wb, ts2))
      simp only [iha, ihb]
  | op o a iha =>
      change (do let (sa, wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε a
                 let (s', wo) ← PqAuthRegimeDomain.pqOpEval o sa; some (s', wa.add wo, ts1)) =
             (do let (sa, wa, ts1) ← evalExprRec litNat a ts ε
                 let (s', wo) ← PqAuthRegimeDomain.pqOpEval o sa; some (s', wa.add wo, ts1))
      simp only [iha]
  | cons x l ihx ihl =>
      change (do let (sx, wx, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε x
                 let ((ll, sl), wl, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε l
                 let ll' := ll.add (NatB.const 1)
                 if ll'.fitsOk then some ((ll', RShp.join _ sx sl), wx.add wl, ts2) else none) =
             (do let (sx, wx, ts1) ← evalExprRec litNat x ts ε
                 let ((ll, sl), wl, ts2) ← evalExprRec litNat l ts1 ε
                 let ll' := ll.add (NatB.const 1)
                 if ll'.fitsOk then some ((ll', rJoin _ sx sl), wx.add wl, ts2) else none)
      simp only [ihx, ihl, rJoin_eq]
  | len l ihl =>
      change (do let ((ll, _), wl, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε l; some (ll, wl, ts1)) =
             (do let ((ll, _), wl, ts1) ← evalExprRec litNat l ts ε; some (ll, wl, ts1))
      simp only [ihl]
  | take n l ihn ihl =>
      change (do let (_, wn, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε n
                 let ((ll, sl), wl, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε l
                 some ((ll, sl), wn.add wl, ts2)) =
             (do let (_, wn, ts1) ← evalExprRec litNat n ts ε
                 let ((ll, sl), wl, ts2) ← evalExprRec litNat l ts1 ε
                 some ((ll, sl), wn.add wl, ts2))
      simp only [ihn, ihl]
  | appendL _ a b iha ihb =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sa), wa, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts0 ε a
                 let ((_, sb), wb, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε b
                 some ((tg.toNatB, RShp.join _ sa sb), wa.add wb, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sa), wa, ts1) ← evalExprRec litNat a ts0 ε
                 let ((_, sb), wb, ts2) ← evalExprRec litNat b ts1 ε
                 some ((tg.toNatB, rJoin _ sa sb), wa.add wb, ts2))
      simp only [iha, ihb, rJoin_eq]
  | findB _ l p ihl ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts0 ε l
                 let (_, wp, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 (.cons sl ε) p
                 let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalExprRec litNat p ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
      simp only [ihl, ihp]
  | anyB _ l p ihl ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts0 ε l
                 let (_, wp, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 (.cons sl ε) p
                 let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalExprRec litNat p ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
      simp only [ihl, ihp]
  | mapB _ l f ihl ihf =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts0 ε l
                 let (sf, wf, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 (.cons sl ε) f
                 let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
                 let (sf, wf, ts2) ← evalExprRec litNat f ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
      simp only [ihl, ihf]
  | foldrB _ l z f ihl ihz ihf =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts0 ε l
                 let (sz, wz, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε z
                 let (sf1, wf1, ts3) ← PqAuthRegimeExpr.evalExprR litNat ts2 (.cons sl (.cons sz ε)) f
                 if RShp.le _ sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
                 else
                   let inv0 := RShp.join _ sz sf1
                   let (sf2, wf2, _) ← PqAuthRegimeExpr.evalExprR litNat ts2 (.cons sl (.cons inv0 ε)) f
                   if RShp.le _ sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
                   else if (REnv.cons sl ε).noI then
                     let invI := RShp.bumpDiff _ sf2 inv0
                     let (sf3, wf3, _) ← PqAuthRegimeExpr.evalExprR litNat ts2 (.cons sl (.cons invI ε)) f
                     if RShp.leStep _ sf3 invI then
                       let wt ← WorkP.mulTag tg wf3; some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
                     else none
                   else none) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
                 let (sz, wz, ts2) ← evalExprRec litNat z ts1 ε
                 let (sf1, wf1, ts3) ← evalExprRec litNat f ts2 (.cons sl (.cons sz ε))
                 if rLe _ sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
                 else
                   let inv0 := rJoin _ sz sf1
                   let (sf2, wf2, _) ← evalExprRec litNat f ts2 (.cons sl (.cons inv0 ε))
                   if rLe _ sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
                   else if rEnvNoI (.cons sl ε) then
                     let invI := rBumpDiff _ sf2 inv0
                     let (sf3, wf3, _) ← evalExprRec litNat f ts2 (.cons sl (.cons invI ε))
                     if rLeStep _ sf3 invI then
                       let wt ← WorkP.mulTag tg wf3; some (rCollapseI tg _ invI, (wl.add wz).add wt, ts3)
                     else none
                   else none)
      simp only [ihl, ihz, ihf, rLe_eq, rJoin_eq, rEnvNoI_eq, rBumpDiff_eq, rLeStep_eq, rCollapseI_eq]
  | tget m i ihm ihi =>
      change (do let (sm, wm, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε m
                 let (_, wi, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε i
                 some (sm, wm.add wi, ts2)) =
             (do let (sm, wm, ts1) ← evalExprRec litNat m ts ε
                 let (_, wi, ts2) ← evalExprRec litNat i ts1 ε
                 some (sm, wm.add wi, ts2))
      simp only [ihm, ihi]
  | tset m i v ihm ihi ihv =>
      change (do let (sm, wm, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε m
                 let (_, wi, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε i
                 let (sv, wv, ts3) ← PqAuthRegimeExpr.evalExprR litNat ts2 ε v
                 some (RShp.join _ sm sv, (wm.add wi).add wv, ts3)) =
             (do let (sm, wm, ts1) ← evalExprRec litNat m ts ε
                 let (_, wi, ts2) ← evalExprRec litNat i ts1 ε
                 let (sv, wv, ts3) ← evalExprRec litNat v ts2 ε
                 some (rJoin _ sm sv, (wm.add wi).add wv, ts3))
      simp only [ihm, ihi, ihv, rJoin_eq]

private noncomputable def evalCompRec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) :
    List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag) :=
  @Comp.rec pqAtomicSig ι T pqAtomicOps I
    (fun Γ t _ => List FuelTag → REnv Γ → Option (RShp t × WorkP × List FuelTag))
    (fun e ts ε => evalExprRec litNat e ts ε)
    (fun _ _ fc fk ts ε => do
      let (sc, wc, ts1) ← fc ts ε; let (sk, wk, ts2) ← fk ts1 (.cons sc ε)
      some (sk, wc.add wk, ts2))
    (fun {_ t} b _ _ fc fd ts ε => do
      let (sb, wb, ts1) ← evalExprRec litNat b ts ε
      let (sc, wc, ts2) ← fc ts1 ε; let (sd, wd, ts3) ← fd ts2 ε
      match sb with
      | BoolAbs.bot => some (rBot t, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3) | BoolAbs.top => some (rJoin t sc sd, wb.add (wc.join wd), ts3))
    (fun {_ _ u} e _ _ fn fs ts ε => do
      let ((tg, ae), we, ts1) ← evalExprRec litNat e ts ε
      let (sn, wn, ts2) ← fn ts1 ε; let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (rBot u, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (rJoin u sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ v} e _ _ fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← evalExprRec litNat e ts ε
      let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (rBot v, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (rJoin v sl sr, we.add (wl.join wr), ts3))
    (fun s e ts ε => do
      let (se, we, ts1) ← evalExprRec litNat e ts ε; let (so, ws) ← H.smpEval s se
      some (so, we.add ws, ts1))
    (fun g e ts ε => do
      let (se, we, ts1) ← evalExprRec litNat e ts ε; let (so, wq) ← H.qryEval g se
      some (so, we.add wq, ts1))
    (fun {_ t} _ e _ fbd ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let (se, we, ts1) ← evalExprRec litNat e ts0 ε
      let (sb1, wb1, ts2) ← fbd ts1 (.cons se ε)
      if rLe t sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := rJoin t se sb1
        let (sb2, wb2, _) ← fbd ts1 (.cons inv0 ε)
        if rLe t sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if rEnvNoI ε then
          let invI := rBumpI 2 t inv0
          let (sb3, wb3, _) ← fbd ts1 (.cons invI ε)
          if rLeStep t sb3 invI then
            let wt ← WorkP.mulTag tg wb3; some (rCollapseI tg t invI, we.add wt, ts2)
          else none
        else none)
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε); let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε); let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
    (fun _ l _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let ((ll, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (sf, wf, ts2) ← ff ts1 (.cons sl ε); let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
    (fun {_ t} _ l _ mk fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let ((ll, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε); let (sm, wm, ts3) ← evalExprRec litNat mk ts2 (.cons sl ε)
      if rLe t sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := rJoin t sl sm
        let (_, wp2, _) ← fp ts1 (.cons sj ε); let (sm2, wm2, _) ← evalExprRec litNat mk ts2 (.cons sj ε)
        if rLe t sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
        else none)
    (fun {_ _ u} _ l z _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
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

private theorem evalCompR_eq_rec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    (H : RIfHooks I) (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (ts : List FuelTag) (ε : REnv Γ) :
    evalCompR I H litNat ts ε c = evalCompRec I H litNat c ts ε := by
  induction c generalizing ts with
  | ret e => exact evalExprR_eq_rec litNat e ts ε
  | bind c k ihc ihk =>
      change (do let (sc, wc, ts1) ← evalCompR I H litNat ts ε c
                 let (sk, wk, ts2) ← evalCompR I H litNat ts1 (.cons sc ε) k
                 some (sk, wc.add wk, ts2)) =
             (do let (sc, wc, ts1) ← evalCompRec I H litNat c ts ε
                 let (sk, wk, ts2) ← evalCompRec I H litNat k ts1 (.cons sc ε)
                 some (sk, wc.add wk, ts2))
      simp only [ihc, ihk]
  | ite b c d ihc ihd =>
      change (do let (sb, wb, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε b
                 let (sc, wc, ts2) ← evalCompR I H litNat ts1 ε c
                 let (sd, wd, ts3) ← evalCompR I H litNat ts2 ε d
                 match sb with
                 | BoolAbs.bot => some (RShp.bot _, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
                 | BoolAbs.ff => some (sd, wb.add wd, ts3)
                 | BoolAbs.top => some (RShp.join _ sc sd, wb.add (wc.join wd), ts3)) =
             (do let (sb, wb, ts1) ← evalExprRec litNat b ts ε
                 let (sc, wc, ts2) ← evalCompRec I H litNat c ts1 ε
                 let (sd, wd, ts3) ← evalCompRec I H litNat d ts2 ε
                 match sb with
                 | BoolAbs.bot => some (rBot _, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
                 | BoolAbs.ff => some (sd, wb.add wd, ts3)
                 | BoolAbs.top => some (rJoin _ sc sd, wb.add (wc.join wd), ts3))
      simp only [evalExprR_eq_rec, ihc, ihd, rBot_eq, rJoin_eq]
  | caseOpt e n s ihn ihs =>
      change (do let ((tg, ae), we, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε e
                 let (sn, wn, ts2) ← evalCompR I H litNat ts1 ε n
                 let (ss, ws, ts3) ← evalCompR I H litNat ts2 (.cons ae ε) s
                 match tg with
                 | .bot => some (RShp.bot _, we, ts3) | .none => some (sn, we.add wn, ts3)
                 | .some => some (ss, we.add ws, ts3)
                 | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)) =
             (do let ((tg, ae), we, ts1) ← evalExprRec litNat e ts ε
                 let (sn, wn, ts2) ← evalCompRec I H litNat n ts1 ε
                 let (ss, ws, ts3) ← evalCompRec I H litNat s ts2 (.cons ae ε)
                 match tg with
                 | .bot => some (rBot _, we, ts3) | .none => some (sn, we.add wn, ts3)
                 | .some => some (ss, we.add ws, ts3)
                 | .any => some (rJoin _ sn ss, we.add (wn.join ws), ts3))
      simp only [evalExprR_eq_rec, ihn, ihs, rBot_eq, rJoin_eq]
  | caseSum e l r ihl ihr =>
      change (do let ((tg, al, ar), we, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε e
                 let (sl, wl, ts2) ← evalCompR I H litNat ts1 (.cons al ε) l
                 let (sr, wr, ts3) ← evalCompR I H litNat ts2 (.cons ar ε) r
                 match tg with
                 | .bot => some (RShp.bot _, we, ts3) | .inl => some (sl, we.add wl, ts3)
                 | .inr => some (sr, we.add wr, ts3)
                 | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)) =
             (do let ((tg, al, ar), we, ts1) ← evalExprRec litNat e ts ε
                 let (sl, wl, ts2) ← evalCompRec I H litNat l ts1 (.cons al ε)
                 let (sr, wr, ts3) ← evalCompRec I H litNat r ts2 (.cons ar ε)
                 match tg with
                 | .bot => some (rBot _, we, ts3) | .inl => some (sl, we.add wl, ts3)
                 | .inr => some (sr, we.add wr, ts3)
                 | .any => some (rJoin _ sl sr, we.add (wl.join wr), ts3))
      simp only [evalExprR_eq_rec, ihl, ihr, rBot_eq, rJoin_eq]
  | sample s e =>
      change (do let (se, we, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε e
                 let (so, ws) ← H.smpEval s se; some (so, we.add ws, ts1)) =
             (do let (se, we, ts1) ← evalExprRec litNat e ts ε
                 let (so, ws) ← H.smpEval s se; some (so, we.add ws, ts1))
      simp only [evalExprR_eq_rec]
  | query g e =>
      change (do let (se, we, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts ε e
                 let (so, wq) ← H.qryEval g se; some (so, we.add wq, ts1)) =
             (do let (se, we, ts1) ← evalExprRec litNat e ts ε
                 let (so, wq) ← H.qryEval g se; some (so, we.add wq, ts1))
      simp only [evalExprR_eq_rec]
  | iter _ e bd ihb =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let (se, we, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts0 ε e
                 let (sb1, wb1, ts2) ← evalCompR I H litNat ts1 (.cons se ε) bd
                 if RShp.le _ sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
                 else
                   let inv0 := RShp.join _ se sb1
                   let (sb2, wb2, _) ← evalCompR I H litNat ts1 (.cons inv0 ε) bd
                   if RShp.le _ sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
                   else if ε.noI then
                     let invI := RShp.bumpI 2 _ inv0
                     let (sb3, wb3, _) ← evalCompR I H litNat ts1 (.cons invI ε) bd
                     if RShp.leStep _ sb3 invI then
                       let wt ← WorkP.mulTag tg wb3; some (RShp.collapseI tg _ invI, we.add wt, ts2)
                     else none
                   else none) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let (se, we, ts1) ← evalExprRec litNat e ts0 ε
                 let (sb1, wb1, ts2) ← evalCompRec I H litNat bd ts1 (.cons se ε)
                 if rLe _ sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
                 else
                   let inv0 := rJoin _ se sb1
                   let (sb2, wb2, _) ← evalCompRec I H litNat bd ts1 (.cons inv0 ε)
                   if rLe _ sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
                   else if rEnvNoI ε then
                     let invI := rBumpI 2 _ inv0
                     let (sb3, wb3, _) ← evalCompRec I H litNat bd ts1 (.cons invI ε)
                     if rLeStep _ sb3 invI then
                       let wt ← WorkP.mulTag tg wb3; some (rCollapseI tg _ invI, we.add wt, ts2)
                     else none
                   else none)
      simp only [evalExprR_eq_rec, ihb, rLe_eq, rJoin_eq, rEnvNoI_eq, rBumpI_eq, rLeStep_eq, rCollapseI_eq]
  | findM _ l p ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts0 ε l
                 let (_, wp, ts2) ← evalCompR I H litNat ts1 (.cons sl ε) p
                 let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalCompRec I H litNat p ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
      simp only [evalExprR_eq_rec, ihp]
  | anyM _ l p ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts0 ε l
                 let (_, wp, ts2) ← evalCompR I H litNat ts1 (.cons sl ε) p
                 let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalCompRec I H litNat p ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
      simp only [evalExprR_eq_rec, ihp]
  | mapM _ l f ihf =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts0 ε l
                 let (sf, wf, ts2) ← evalCompR I H litNat ts1 (.cons sl ε) f
                 let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
                 let (sf, wf, ts2) ← evalCompRec I H litNat f ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
      simp only [evalExprR_eq_rec, ihf]
  | consumeFirstM _ l p mk ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts0 ε l
                 let (_, wp, ts2) ← evalCompR I H litNat ts1 (.cons sl ε) p
                 let (sm, wm, ts3) ← PqAuthRegimeExpr.evalExprR litNat ts2 (.cons sl ε) mk
                 if RShp.le _ sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
                 else
                   let sj := RShp.join _ sl sm
                   let (_, wp2, _) ← evalCompR I H litNat ts1 (.cons sj ε) p
                   let (sm2, wm2, _) ← PqAuthRegimeExpr.evalExprR litNat ts2 (.cons sj ε) mk
                   if RShp.le _ sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
                   else none) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalCompRec I H litNat p ts1 (.cons sl ε)
                 let (sm, wm, ts3) ← evalExprRec litNat mk ts2 (.cons sl ε)
                 if rLe _ sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
                 else
                   let sj := rJoin _ sl sm
                   let (_, wp2, _) ← evalCompRec I H litNat p ts1 (.cons sj ε)
                   let (sm2, wm2, _) ← evalExprRec litNat mk ts2 (.cons sj ε)
                   if rLe _ sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
                   else none)
      simp only [evalExprR_eq_rec, ihp, rLe_eq, rJoin_eq]
  | foldM _ l z f ihf =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← PqAuthRegimeExpr.evalExprR litNat ts0 ε l
                 let (sz, wz, ts2) ← PqAuthRegimeExpr.evalExprR litNat ts1 ε z
                 let (sf1, wf1, ts3) ← evalCompR I H litNat ts2 (.cons sl (.cons sz ε)) f
                 if RShp.le _ sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
                 else
                   let inv0 := RShp.join _ sz sf1
                   let (sf2, wf2, _) ← evalCompR I H litNat ts2 (.cons sl (.cons inv0 ε)) f
                   if RShp.le _ sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
                   else if (REnv.cons sl ε).noI then
                     let invI := RShp.bumpI 2 _ inv0
                     let (sf3, wf3, _) ← evalCompR I H litNat ts2 (.cons sl (.cons invI ε)) f
                     if RShp.leStep _ sf3 invI then
                       let wt ← WorkP.mulTag tg wf3; some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
                     else none
                   else none) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRec litNat l ts0 ε
                 let (sz, wz, ts2) ← evalExprRec litNat z ts1 ε
                 let (sf1, wf1, ts3) ← evalCompRec I H litNat f ts2 (.cons sl (.cons sz ε))
                 if rLe _ sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
                 else
                   let inv0 := rJoin _ sz sf1
                   let (sf2, wf2, _) ← evalCompRec I H litNat f ts2 (.cons sl (.cons inv0 ε))
                   if rLe _ sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
                   else if rEnvNoI (.cons sl ε) then
                     let invI := rBumpI 2 _ inv0
                     let (sf3, wf3, _) ← evalCompRec I H litNat f ts2 (.cons sl (.cons invI ε))
                     if rLeStep _ sf3 invI then
                       let wt ← WorkP.mulTag tg wf3; some (rCollapseI tg _ invI, (wl.add wz).add wt, ts3)
                     else none
                   else none)
      simp only [evalExprR_eq_rec, ihf, rLe_eq, rJoin_eq, rEnvNoI_eq, rBumpI_eq, rLeStep_eq, rCollapseI_eq]

-- Legacy `@Expr.rec` / `@Comp.rec` loop caps & lits (ZERO `mapComp`, ZERO `embedTy`, ZERO `liftPrimComp`!)
private noncomputable def legExprLoopCaps {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) : List ℕ :=
  @Expr.rec SignalPqxdh.LegacyCosted.pqSig pqxdhOps (fun _ _ _ => List ℕ)
    (fun _ => []) [] (fun _ => []) (fun _ => [])
    (fun _ _ a b => a ++ b) (fun _ _ a b => a ++ b)
    (fun _ _ a => a) (fun _ _ a => a) (fun _ _ a => a)
    (fun _ _ a b => a ++ b) (fun _ _ a b => a ++ b)
    (fun _ a => a) (fun _ _ a b => a ++ b)
    (fun _ _ _ c a b => c ++ a ++ b)
    (fun _ _ a b => a ++ b) (fun _ a => a) (fun _ a => a)
    (fun _ a => a) (fun _ a => a) [] (fun _ a => a)
    (fun _ _ _ e n s => e ++ n ++ s) (fun _ _ _ e l r => e ++ l ++ r)
    (fun _ _ a b => a ++ b) (fun _ _ a => a)
    [] (fun _ _ a b => a ++ b) (fun _ a => a) (fun _ _ a b => a ++ b)
    (fun K _ _ a b => K :: (a ++ b))
    (fun K _ _ l p => K :: (l ++ p)) (fun K _ _ l p => K :: (l ++ p))
    (fun K _ _ l f => K :: (l ++ f)) (fun K _ _ _ l z f => K :: (l ++ z ++ f))
    (fun _ a => a) (fun _ _ m i => m ++ i) (fun _ _ _ m i v => m ++ i ++ v)
    Γ t e

private theorem exprLoopCaps_mapExpr {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    PqAuthRegimeExpr.exprLoopCaps (mapExpr e) = legExprLoopCaps e := by
  induction e with
  | op o _ ih => cases o with | inl o => cases o <;> exact ih | inr o => cases o <;> exact ih
  | _ => simp only [mapExpr, PqAuthRegimeExpr.exprLoopCaps, legExprLoopCaps, *]

private noncomputable def legCompLoopCaps {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps I Γ t) : List ℕ :=
  @Comp.rec SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I (fun _ _ _ => List ℕ)
    (fun e => legExprLoopCaps e)
    (fun _ _ a b => a ++ b)
    (fun b _ _ c d => legExprLoopCaps b ++ c ++ d)
    (fun e _ _ n s => legExprLoopCaps e ++ n ++ s)
    (fun e _ _ l r => legExprLoopCaps e ++ l ++ r)
    (fun _ _ => [])
    (fun _ e => legExprLoopCaps e)
    (fun K e _ b => K :: (legExprLoopCaps e ++ b))
    (fun K l _ p => K :: (legExprLoopCaps l ++ p))
    (fun K l _ p => K :: (legExprLoopCaps l ++ p))
    (fun K l _ f => K :: (legExprLoopCaps l ++ f))
    (fun K l _ mk p => K :: (legExprLoopCaps l ++ p ++ legExprLoopCaps mk))
    (fun K l z _ f => K :: (legExprLoopCaps l ++ legExprLoopCaps z ++ f))
    Γ t c

private theorem compLoopCaps_mapComp_tlPrfHmac {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps hmI Γ t) :
    compLoopCaps pqPrfHmacIface (mapComp tlPrfHmac c) = legCompLoopCaps c := by
  induction c with
  | ret e => exact exprLoopCaps_mapExpr e
  | bind c k ihc ihk =>
      change compLoopCaps pqPrfHmacIface (mapComp tlPrfHmac c) ++
          compLoopCaps pqPrfHmacIface (mapComp tlPrfHmac k) = legCompLoopCaps c ++ legCompLoopCaps k
      rw [ihc, ihk]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      change PqAuthRegimeExpr.exprLoopCaps (mapExpr b) ++ compLoopCaps pqPrfHmacIface (mapComp tlPrfHmac c) ++
          compLoopCaps pqPrfHmacIface (mapComp tlPrfHmac d) =
        legExprLoopCaps b ++ legCompLoopCaps c ++ legCompLoopCaps d
      rw [exprLoopCaps_mapExpr, ihc, ihd]
  | sample s _ =>
      change compLoopCaps pqPrfHmacIface (mapSamp aiPrfHmac s) = []
      cases s <;> rfl
  | query g e =>
      rcases g with t | m
      · cases t <;> exact exprLoopCaps_mapExpr e
      · exact exprLoopCaps_mapExpr e
  | iter K e bd ih | findM K e bd ih | anyM K e bd ih | mapM K e bd ih =>
      change K :: (PqAuthRegimeExpr.exprLoopCaps (mapExpr e) ++ compLoopCaps pqPrfHmacIface (mapComp tlPrfHmac bd)) =
        K :: (legExprLoopCaps e ++ legCompLoopCaps bd)
      rw [exprLoopCaps_mapExpr, ih]
  | consumeFirstM K l p mk ih =>
      change K :: (PqAuthRegimeExpr.exprLoopCaps (mapExpr l) ++ compLoopCaps pqPrfHmacIface (mapComp tlPrfHmac p) ++
          PqAuthRegimeExpr.exprLoopCaps (mapExpr mk)) =
        K :: (legExprLoopCaps l ++ legCompLoopCaps p ++ legExprLoopCaps mk)
      rw [exprLoopCaps_mapExpr, exprLoopCaps_mapExpr, ih]
  | foldM K l z f ih =>
      change K :: (PqAuthRegimeExpr.exprLoopCaps (mapExpr l) ++ PqAuthRegimeExpr.exprLoopCaps (mapExpr z) ++
          compLoopCaps pqPrfHmacIface (mapComp tlPrfHmac f)) =
        K :: (legExprLoopCaps l ++ legExprLoopCaps z ++ legCompLoopCaps f)
      rw [exprLoopCaps_mapExpr, exprLoopCaps_mapExpr, ih]

private theorem legCompLoopCaps_liftPrimComp {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI Γ t) :
    legCompLoopCaps (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c) =
      legCompLoopCaps c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c k ihc ihk =>
      change legCompLoopCaps (liftPrimComp c) ++ legCompLoopCaps (liftPrimComp k) =
        legCompLoopCaps c ++ legCompLoopCaps k
      rw [ihc, ihk]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      change legExprLoopCaps b ++ legCompLoopCaps (liftPrimComp c) ++ legCompLoopCaps (liftPrimComp d) =
        legExprLoopCaps b ++ legCompLoopCaps c ++ legCompLoopCaps d
      rw [ihc, ihd]
  | iter K e bd ih | findM K e bd ih | anyM K e bd ih | mapM K e bd ih =>
      change K :: (legExprLoopCaps e ++ legCompLoopCaps (liftPrimComp bd)) =
        K :: (legExprLoopCaps e ++ legCompLoopCaps bd)
      rw [ih]
  | consumeFirstM K l p mk ih =>
      change K :: (legExprLoopCaps l ++ legCompLoopCaps (liftPrimComp p) ++ legExprLoopCaps mk) =
        K :: (legExprLoopCaps l ++ legCompLoopCaps p ++ legExprLoopCaps mk)
      rw [ih]
  | foldM K l z f ih =>
      change K :: (legExprLoopCaps l ++ legExprLoopCaps z ++ legCompLoopCaps (liftPrimComp f)) =
        K :: (legExprLoopCaps l ++ legExprLoopCaps z ++ legCompLoopCaps f)
      rw [ih]

private theorem legCompLoopCaps_bind {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {Γ : List PT} {a b : PT}
    (c : Comp pqxdhOps I Γ a) (k : Comp pqxdhOps I (a :: Γ) b) :
    legCompLoopCaps (.bind c k) = legCompLoopCaps c ++ legCompLoopCaps k := rfl

private theorem legCompLoopCaps_ite {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps I Γ t) :
    legCompLoopCaps (.ite e c d) = legExprLoopCaps e ++ legCompLoopCaps c ++ legCompLoopCaps d := rfl

private theorem legCompLoopCaps_caseOpt {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {Γ : List PT} {a t : PT}
    (e : Expr pqxdhOps Γ (.opt a)) (n : Comp pqxdhOps I Γ t) (s : Comp pqxdhOps I (a :: Γ) t) :
    legCompLoopCaps (.caseOpt e n s) = legExprLoopCaps e ++ legCompLoopCaps n ++ legCompLoopCaps s := rfl

private theorem legCompLoopCaps_caseSum {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T} {Γ : List PT} {a b t : PT}
    (e : Expr pqxdhOps Γ (.sum a b)) (l : Comp pqxdhOps I (a :: Γ) t) (r : Comp pqxdhOps I (b :: Γ) t) :
    legCompLoopCaps (.caseSum e l r) = legExprLoopCaps e ++ legCompLoopCaps l ++ legCompLoopCaps r := rfl

private noncomputable def legExprLitsLeB (B : ℕ) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) : Bool :=
  @Expr.rec SignalPqxdh.LegacyCosted.pqSig pqxdhOps (fun _ _ _ => Bool)
    (fun _ => true) true (fun _ => true) (fun n => Nat.ble n B)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun k _ a => Nat.ble k 1024 && a)
    (fun k _ a => Nat.ble k B && a) (fun k _ a => Nat.ble k B && a)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ c a b => c && a && b)
    (fun _ _ a b => a && b) (fun _ a => a) (fun _ a => a)
    (fun _ a => a) (fun _ a => a) true (fun _ a => a)
    (fun _ _ _ e n s => e && n && s) (fun _ _ _ e l r => e && l && r)
    (fun _ _ a b => a && b) (fun _ _ a => a)
    true (fun _ _ a b => a && b) (fun _ a => a) (fun _ _ a b => a && b)
    (fun _ _ _ a b => a && b)
    (fun _ _ _ l p => l && p) (fun _ _ _ l p => l && p)
    (fun _ _ _ l f => l && f) (fun _ _ _ _ l z f => l && z && f)
    (fun _ a => a) (fun _ _ m i => m && i) (fun _ _ _ m i v => m && i && v)
    Γ t e

private theorem decide_le_eq_sub_beq (a b : ℕ) : decide (a ≤ b) = Nat.ble a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Nat.ble_eq]

private theorem exprLitsLeB_mapExpr (B : ℕ) {Γ : List PT} {t : PT} (e : Expr pqxdhOps Γ t) :
    PqAuthRegimeArms.exprLitsLeB B (mapExpr e) = legExprLitsLeB B e := by
  induction e with
  | op o _ ih => cases o with | inl o => cases o <;> exact ih | inr o => cases o <;> exact ih
  | nat _ | mulK _ _ _ | divK _ _ _ | modK _ _ _ =>
      simp only [mapExpr, PqAuthRegimeArms.exprLitsLeB, legExprLitsLeB, decide_le_eq_sub_beq, *]
  | _ => simp only [mapExpr, PqAuthRegimeArms.exprLitsLeB, legExprLitsLeB, *]

private def legSampLitsLeB (B : ℕ) : SignalPqxdh.LegacyCosted.PSamp → Bool
  | .index n => Nat.ble n B
  | _ => true

private noncomputable def legCompLitsLeB {ι : Type} {T : OracleSpec ι}
    {I : Iface SignalPqxdh.LegacyCosted.pqSig T}
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers) (B : ℕ)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) : Bool :=
  @Comp.rec SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I (fun _ _ _ => Bool)
    (fun e => legExprLitsLeB B e)
    (fun _ _ a b => a && b)
    (fun b _ _ c d => legExprLitsLeB B b && c && d)
    (fun e _ _ n s => legExprLitsLeB B e && n && s)
    (fun e _ _ l r => legExprLitsLeB B e && l && r)
    (fun sm _ => legSampLitsLeB B (castLegacySamp hsmp sm))
    (fun _ e => legExprLitsLeB B e)
    (fun _ e _ b => legExprLitsLeB B e && b)
    (fun _ l _ p => legExprLitsLeB B l && p)
    (fun _ l _ p => legExprLitsLeB B l && p)
    (fun _ l _ f => legExprLitsLeB B l && f)
    (fun _ l _ mk p => legExprLitsLeB B l && p && legExprLitsLeB B mk)
    (fun _ l z _ f => legExprLitsLeB B l && legExprLitsLeB B z && f)
    Γ t c

private theorem compLitsLeBI_mapComp_tlPrfHmac (B : ℕ) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps hmI Γ t) :
    compLitsLeBI pqPrfHmacIface rfl B (mapComp tlPrfHmac c) = legCompLitsLeB rfl B c := by
  induction c with
  | ret e => exact exprLitsLeB_mapExpr B e
  | bind c k ihc ihk =>
      change (compLitsLeBI pqPrfHmacIface rfl B (mapComp tlPrfHmac c) &&
          compLitsLeBI pqPrfHmacIface rfl B (mapComp tlPrfHmac k)) =
        (legCompLitsLeB rfl B c && legCompLitsLeB rfl B k)
      rw [ihc, ihk]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      change (PqAuthRegimeArms.exprLitsLeB B (mapExpr b) &&
          compLitsLeBI pqPrfHmacIface rfl B (mapComp tlPrfHmac c) &&
          compLitsLeBI pqPrfHmacIface rfl B (mapComp tlPrfHmac d)) =
        (legExprLitsLeB B b && legCompLitsLeB rfl B c && legCompLitsLeB rfl B d)
      rw [exprLitsLeB_mapExpr, ihc, ihd]
  | sample s _ =>
      change compLitsLeBI pqPrfHmacIface rfl B (mapSamp aiPrfHmac s) = legSampLitsLeB B s
      cases s <;>
        simp [mapSamp, aop, compLitsLeBI, PqAuthRegimeArms.exprLitsLeB, legSampLitsLeB,
          decide_le_eq_sub_beq, Expr.v0, Expr.v1, Expr.v2]
  | query g e =>
      rcases g with t | m
      · cases t <;> exact exprLitsLeB_mapExpr B e
      · exact exprLitsLeB_mapExpr B e
  | iter _ e bd ih | findM _ e bd ih | anyM _ e bd ih | mapM _ e bd ih =>
      change (PqAuthRegimeArms.exprLitsLeB B (mapExpr e) &&
          compLitsLeBI pqPrfHmacIface rfl B (mapComp tlPrfHmac bd)) =
        (legExprLitsLeB B e && legCompLitsLeB rfl B bd)
      rw [exprLitsLeB_mapExpr, ih]
  | consumeFirstM _ l p mk ih =>
      change (PqAuthRegimeArms.exprLitsLeB B (mapExpr l) &&
          compLitsLeBI pqPrfHmacIface rfl B (mapComp tlPrfHmac p) &&
          PqAuthRegimeArms.exprLitsLeB B (mapExpr mk)) =
        (legExprLitsLeB B l && legCompLitsLeB rfl B p && legExprLitsLeB B mk)
      rw [exprLitsLeB_mapExpr, exprLitsLeB_mapExpr, ih]
  | foldM _ l z f ih =>
      change (PqAuthRegimeArms.exprLitsLeB B (mapExpr l) &&
          PqAuthRegimeArms.exprLitsLeB B (mapExpr z) &&
          compLitsLeBI pqPrfHmacIface rfl B (mapComp tlPrfHmac f)) =
        (legExprLitsLeB B l && legExprLitsLeB B z && legCompLitsLeB rfl B f)
      rw [exprLitsLeB_mapExpr, exprLitsLeB_mapExpr, ih]

private theorem legCompLitsLeB_liftPrimComp (B : ℕ) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI Γ t) :
    legCompLitsLeB rfl B (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c) =
      legCompLitsLeB rfl B c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c k ihc ihk =>
      change (legCompLitsLeB rfl B (liftPrimComp c) && legCompLitsLeB rfl B (liftPrimComp k)) =
        (legCompLitsLeB rfl B c && legCompLitsLeB rfl B k)
      rw [ihc, ihk]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      change (legExprLitsLeB B b && legCompLitsLeB rfl B (liftPrimComp c) &&
          legCompLitsLeB rfl B (liftPrimComp d)) =
        (legExprLitsLeB B b && legCompLitsLeB rfl B c && legCompLitsLeB rfl B d)
      rw [ihc, ihd]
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
    (c : Comp pqxdhOps hmI Γ a) (k : Comp pqxdhOps hmI (a :: Γ) b) :
    legCompLitsLeB rfl B (.bind c k) = (legCompLitsLeB rfl B c && legCompLitsLeB rfl B k) := rfl

private theorem legCompLitsLeB_ite (B : ℕ) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps hmI Γ t) :
    legCompLitsLeB rfl B (.ite e c d) =
      (legExprLitsLeB B e && legCompLitsLeB rfl B c && legCompLitsLeB rfl B d) := rfl

private theorem legCompLitsLeB_caseOpt (B : ℕ) {Γ : List PT} {a t : PT}
    (e : Expr pqxdhOps Γ (.opt a)) (n : Comp pqxdhOps hmI Γ t) (s : Comp pqxdhOps hmI (a :: Γ) t) :
    legCompLitsLeB rfl B (.caseOpt e n s) =
      (legExprLitsLeB B e && legCompLitsLeB rfl B n && legCompLitsLeB rfl B s) := rfl

private theorem legCompLitsLeB_caseSum (B : ℕ) {Γ : List PT} {a b t : PT}
    (e : Expr pqxdhOps Γ (.sum a b)) (l : Comp pqxdhOps hmI (a :: Γ) t) (r : Comp pqxdhOps hmI (b :: Γ) t) :
    legCompLitsLeB rfl B (.caseSum e l r) =
      (legExprLitsLeB B e && legCompLitsLeB rfl B l && legCompLitsLeB rfl B r) := rfl

-- Legacy `LShp`, `LEnv`, `evalLegExprRec`, `evalLegCompRec` (`@Ty.rec` + `@Expr.rec` + `@Comp.rec`)
@[reducible] private noncomputable def LShp (t : PT) : Type :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun _ => Type)
    (fun s => match s with | .bytes _ => LinB | .u32 => Unit)
    Unit BoolAbs NatB
    (fun _ r => OptTag × r)
    (fun _ _ r1 r2 => r1 × r2)
    (fun _ _ r1 r2 => SumTag × r1 × r2)
    (fun _ r => NatB × r)
    (fun _ r => r)
    t

private noncomputable def lToR (t : PT) : LShp t → RShp (embedTy t) :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → RShp (embedTy t))
    (fun s => match s with | .bytes _ => id | .u32 => id)
    id id id
    (fun _ r a => (a.1, r a.2))
    (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2))
    (fun _ r a => (a.1, r a.2))
    (fun _ r => r)
    t

private noncomputable def lOfR (t : PT) : RShp (embedTy t) → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => RShp (embedTy t) → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id)
    id id id
    (fun _ r a => (a.1, r a.2))
    (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2))
    (fun _ r a => (a.1, r a.2))
    (fun _ r => r)
    t

private noncomputable def lBot (t : PT) : LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t)
    (fun s => match s with | .bytes _ => LinB.const 0 | .u32 => ())
    () BoolAbs.bot (NatB.const 0)
    (fun _ r => (OptTag.bot, r))
    (fun _ _ r1 r2 => (r1, r2))
    (fun _ _ r1 r2 => (SumTag.bot, r1, r2))
    (fun _ r => (NatB.const 0, r))
    (fun _ r => r)
    t

private noncomputable def lJoin (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => LinB.join | .u32 => fun _ _ => ())
    (fun _ _ => ()) BoolAbs.join NatB.join
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (NatB.join a.1 b.1, r a.2 b.2))
    (fun _ r => r)
    t

private noncomputable def lLe (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => LinB.le | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.le
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.le a.1 b.1 && r a.2 b.2)
    (fun _ r => r)
    t

private noncomputable def lLeStep (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => LinB.le | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB NatB.leStep
    (fun _ r a b => PqAuthRegimeDomain.optLeB a.1 b.1 && r a.2 b.2)
    (fun _ _ r1 r2 a b => r1 a.1 b.1 && r2 a.2 b.2)
    (fun _ _ r1 r2 a b => PqAuthRegimeDomain.sumLeB a.1 b.1 && r1 a.2.1 b.2.1 && r2 a.2.2 b.2.2)
    (fun _ r a b => NatB.leStep a.1 b.1 && r a.2 b.2)
    (fun _ r => r)
    t

private noncomputable def lBumpI (d : ℕ) (t : PT) : LShp t → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id)
    id id (NatB.bumpI d)
    (fun _ r a => (a.1, r a.2))
    (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2))
    (fun _ r a => (NatB.bumpI d a.1, r a.2))
    (fun _ r => r)
    t

private noncomputable def lBumpDiff (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => fun _ a => a | .u32 => fun _ _ => ())
    (fun _ _ => ()) (fun _ b => b) NatB.bumpDiff
    (fun _ r s a => (a.1, r s.2 a.2))
    (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (NatB.bumpDiff s.1 a.1, r s.2 a.2))
    (fun _ r => r)
    t

private noncomputable def lCollapseI (tag : FuelTag) (t : PT) : LShp t → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t)
    (fun s => match s with | .bytes _ => id | .u32 => id)
    id id (FuelTag.collapseI tag)
    (fun _ r a => (a.1, r a.2))
    (fun _ _ r1 r2 a => (r1 a.1, r2 a.2))
    (fun _ _ r1 r2 a => (a.1, r1 a.2.1, r2 a.2.2))
    (fun _ r a => (FuelTag.collapseI tag a.1, r a.2))
    (fun _ r => r)
    t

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
  rw [← rBot_eq]
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl ih
  | prod _ _ ih1 ih2 => exact Prod.ext ih1 ih2
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext ih1 ih2)
  | list _ ih => exact Prod.ext rfl ih
  | tbl _ ih => exact ih

private theorem lToR_join (t : PT) (a b : LShp t) :
    lToR t (lJoin t a b) = rJoin (embedTy t) (lToR t a) (lToR t b) := by
  rw [← rJoin_eq]
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private theorem lLe_toR (t : PT) (a b : LShp t) :
    rLe (embedTy t) (lToR t a) (lToR t b) = lLe t a b := by
  rw [← rLe_eq]
  induction t with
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
  rw [rLe_eq]
  conv_lhs => rw [← lToR_ofR t b]
  exact lLe_toR t a (lOfR t b)

private theorem lLeStep_toR (t : PT) (a b : LShp t) :
    rLeStep (embedTy t) (lToR t a) (lToR t b) = lLeStep t a b := by
  rw [← rLeStep_eq]
  induction t with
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
  rw [← rBumpI_eq]
  induction t with
  | base s => cases s <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1) (ih2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1) (ih2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih a.2)
  | tbl _ ih => exact ih a

private theorem lToR_bumpDiff (t : PT) (s a : LShp t) :
    lToR t (lBumpDiff t s a) = rBumpDiff (embedTy t) (lToR t s) (lToR t a) := by
  rw [← rBumpDiff_eq]
  induction t with
  | base s' => cases s' <;> rfl
  | unit | bool | nat => rfl
  | opt _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1 a.1) (ih2 s.2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1 a.2.1) (ih2 s.2.2 a.2.2))
  | list _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | tbl _ ih => exact ih s a

private theorem lToR_collapseI (tag : FuelTag) (t : PT) (a : LShp t) :
    lToR t (lCollapseI tag t a) = rCollapseI tag (embedTy t) (lToR t a) := by
  rw [← rCollapseI_eq]
  induction t with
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
    (fun {_ _ _} _ ih ε => match ε with | .cons _ ε' => ih ε')
    Γ t v ε

private noncomputable def lEnvNoI {Γ : List PT} (ε : LEnv Γ) : Bool :=
  @LEnv.rec (fun _ _ => Bool)
    true
    (fun {t _} a _ ih => lLe t a (lCollapseI (.const 0) t a) && ih)
    Γ ε

private noncomputable def lEnvToR : ∀ {Γ : List PT}, LEnv Γ → REnv (embedCtx Γ)
  | _, .nil => .nil
  | _, .cons a ε => .cons (lToR _ a) (lEnvToR ε)

private theorem lEnvGet_toR {Γ : List PT} {t : PT} (ε : LEnv Γ) (v : Var Γ t) :
    rEnvGet (lEnvToR ε) (embedVar v) = lToR t (lEnvGet ε v) := by
  rw [← rEnvGet_eq]
  induction v with
  | zero => cases ε; rfl
  | succ _ ih => cases ε; exact ih _

private theorem lEnvNoI_toR {Γ : List PT} (ε : LEnv Γ) :
    rEnvNoI (lEnvToR ε) = lEnvNoI ε := by
  rw [← rEnvNoI_eq]
  induction ε with
  | nil => rfl
  | cons a ε ih =>
    simp only [lEnvToR, REnv.noI, lEnvNoI, ih, rLe_eq, rCollapseI_eq, ← lToR_collapseI, lLe_toR]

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
    (e : Expr pqxdhOps Γ t) :
    List FuelTag → LEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Expr.rec SignalPqxdh.LegacyCosted.pqSig pqxdhOps
    (fun Γ t _ => List FuelTag → LEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun v ts ε => some (lEnvGet ε v, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ =>
      some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN,
        WorkP.zero, ts))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε
      let s := sa.add sb; if s.fitsOk then some (s, wa.add wb, ts2) else none)
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε
      some (sa, wa.add wb, ts2))
    (fun _ _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let s := sa.smul 1024
      if s.fitsOk then some (s, wa, ts1) else none)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ _ fa fb ts ε => do
      let (_, wa, ts1) ← fa ts ε; let (_, wb, ts2) ← fb ts1 ε; some (BoolAbs.top, wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (BoolAbs.not sa, wa, ts1))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε
      some (BoolAbs.and sa sb, wa.add wb, ts2))
    (fun {_ t} _ _ _ fc fa fb ts ε => do
      let (sc, wc, ts1) ← fc ts ε; let (sa, wa, ts2) ← fa ts1 ε; let (sb, wb, ts3) ← fb ts2 ε
      match sc with
      | BoolAbs.bot => some (lBot t, wc, ts3)
      | _ => some (lJoin t sa sb, wc.add (wa.join wb), ts3))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 ε; some ((sa, sb), wa.add wb, ts2))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.1, wa, ts1))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some (sa.2, wa, ts1))
    (fun {_ _ u} _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inl, sa, lBot u), wa, ts1))
    (fun {_ t _} _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; some ((SumTag.inr, lBot t, sa), wa, ts1))
    (fun {_ t} ts _ => some ((.none, lBot t), WorkP.zero, ts))
    (fun _ fa ts ε => do let (sa, wa, ts1) ← fa ts ε; some ((OptTag.some, sa), wa, ts1))
    (fun {_ _ u} _ _ _ fe fn fs ts ε => do
      let ((tg, ae), we, ts1) ← fe ts ε; let (sn, wn, ts2) ← fn ts1 ε
      let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (lBot u, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (lJoin u sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ v} _ _ _ fe fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← fe ts ε
      let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (lBot v, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (lJoin v sl sr, we.add (wl.join wr), ts3))
    (fun _ _ fa fb ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (sb, wb, ts2) ← fb ts1 (.cons sa ε)
      some (sb, wa.add wb, ts2))
    (fun o _ fa ts ε => do
      let (sa, wa, ts1) ← fa ts ε; let (s', wo) ← legOpEval o sa; some (s', wa.add wo, ts1))
    (fun {_ t} ts _ => some ((NatB.const 0, lBot t), WorkP.zero, ts))
    (fun {_ t} _ _ fx fl ts ε => do
      let (sx, wx, ts1) ← fx ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', lJoin t sx sl), wx.add wl, ts2) else none)
    (fun _ fl ts ε => do let ((ll, _), wl, ts1) ← fl ts ε; some (ll, wl, ts1))
    (fun _ _ fn fl ts ε => do
      let (_, wn, ts1) ← fn ts ε; let ((ll, sl), wl, ts2) ← fl ts1 ε
      some ((ll, sl), wn.add wl, ts2))
    (fun {_ t} _ _ _ fa fb ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sa), wa, ts1) ← fa ts0 ε; let ((_, sb), wb, ts2) ← fb ts1 ε
      some ((tg.toNatB, lJoin t sa sb), wa.add wb, ts2))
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
    (fun {_ _ u} _ _ _ _ fl fz ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
      let ((_, sl), wl, ts1) ← fl ts0 ε; let (sz, wz, ts2) ← fz ts1 ε
      let (sf1, wf1, ts3) ← ff ts2 (.cons sl (.cons sz ε))
      if lLe u sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := lJoin u sz sf1
        let (sf2, wf2, _) ← ff ts2 (.cons sl (.cons inv0 ε))
        if lLe u sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if lEnvNoI (.cons sl ε) then
          let invI := lBumpDiff u sf2 inv0
          let (sf3, wf3, _) ← ff ts2 (.cons sl (.cons invI ε))
          if lLeStep u sf3 invI then
            let wt ← WorkP.mulTag tg wf3; some (lCollapseI tg u invI, (wl.add wz).add wt, ts3)
          else none
        else none)
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => do
      let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; some (sm, wm.add wi, ts2))
    (fun {_ t} _ _ _ fm fi fv ts ε => do
      let (sm, wm, ts1) ← fm ts ε; let (_, wi, ts2) ← fi ts1 ε; let (sv, wv, ts3) ← fv ts2 ε
      some (lJoin t sm sv, (wm.add wi).add wv, ts3))
    Γ t e

private theorem option_bind_map {α β γ : Type} (x : Option α) (f : α → β) (g : β → Option γ) :
    (x.map f).bind g = x.bind (fun a => g (f a)) := by
  cases x <;> rfl

private noncomputable abbrev evalExprRecF (litNat : Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ts : List FuelTag) (ε : REnv Γ) (e : Expr pqAtomicOps Γ t) :=
  evalExprRec litNat e ts ε

private theorem evalExprRec_op (litNat : Bool) {Γ : List (Ty pqAtomicSig)}
    (o : pqAtomicOps.Op) (a : Expr pqAtomicOps Γ (pqAtomicOps.dom o)) (ts : List FuelTag) (ε : REnv Γ) :
    evalExprRecF litNat ts ε (.op o a) =
      (do let (sa, wa, ts1) ← evalExprRecF litNat ts ε a
          let (s', wo) ← PqAuthRegimeDomain.pqOpEval o sa
          some (s', wa.add wo, ts1)) := rfl

private theorem op_step_eq {α β : Type} (f : α → Option (β × WorkP))
    (g : α → α) (h : β → β) (hg : ∀ a, g a = a) (hh : ∀ b, h b = b)
    (sa : α) (wa : WorkP) (ts1 : List FuelTag) :
    ((f (g sa)).bind fun r => some (r.1, wa.add r.2, ts1)) =
    ((f sa).bind fun r => some (r.1, wa.add r.2, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (h r.1, r.2)) := by
  rw [hg sa]; cases f sa with
  | none => rfl
  | some r => simp only [Option.bind, Option.map, hh]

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
  | add a b iha ihb =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 let (sb, wb, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr b)
                 let s := sa.add sb; if s.fitsOk then some (s, wa.add wb, ts2) else none) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 let (sb, wb, ts2) ← evalLegExprRec litNat b ts1 ε
                 let s := sa.add sb; if s.fitsOk then some (s, wa.add wb, ts2) else none).map
               (fun (r : _ × WorkP × List FuelTag) => (lToR .nat r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra =>
        rcases ra with ⟨sa, wa, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihb ts1 ε]
        cases evalLegExprRec litNat b ts1 ε with
        | none => rfl
        | some rb =>
          rcases rb with ⟨sb, wb, ts2⟩
          dsimp only [Option.map, bind, Option.bind, lToR, id]
          have hIf : ∀ (b : Bool),
              (if b = true then some (sa.add sb, wa.add wb, ts2) else none) =
              (if b = true then some (sa.add sb, wa.add wb, ts2) else none).map (fun r => (r.1, r.2)) :=
            fun b => by cases b <;> rfl
          exact hIf (sa.add sb).fitsOk
  | sub a b iha ihb =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 let (_, wb, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr b)
                 some (sa, wa.add wb, ts2)) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 let (_, wb, ts2) ← evalLegExprRec litNat b ts1 ε
                 some (sa, wa.add wb, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR .nat r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra =>
        rcases ra with ⟨sa, wa, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihb ts1 ε]
        cases evalLegExprRec litNat b ts1 ε with
        | none => rfl
        | some rb => rcases rb with ⟨sb, wb, ts2⟩; rfl
  | mulK _ a iha =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 let s := sa.smul 1024; if s.fitsOk then some (s, wa, ts1) else none) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 let s := sa.smul 1024; if s.fitsOk then some (s, wa, ts1) else none).map
               (fun (r : _ × WorkP × List FuelTag) => (lToR .nat r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra => rcases ra with ⟨sa, wa, ts1⟩; dsimp only [Option.map, bind, Option.bind, lToR, id]; split_ifs <;> rfl
  | divK _ a iha | modK _ a iha | tconst a iha => exact iha ts ε
  | lt a b iha ihb | eqN a b iha ihb =>
      change (do let (_, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 let (_, wb, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr b)
                 some (BoolAbs.top, wa.add wb, ts2)) =
             (do let (_, wa, ts1) ← evalLegExprRec litNat a ts ε
                 let (_, wb, ts2) ← evalLegExprRec litNat b ts1 ε
                 some (BoolAbs.top, wa.add wb, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR .bool r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra =>
        rcases ra with ⟨sa, wa, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihb ts1 ε]
        cases evalLegExprRec litNat b ts1 ε with
        | none => rfl
        | some rb => rcases rb with ⟨sb, wb, ts2⟩; rfl
  | not a iha =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 some (BoolAbs.not sa, wa, ts1)) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 some (BoolAbs.not sa, wa, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (lToR .bool r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra => rcases ra with ⟨sa, wa, ts1⟩; rfl
  | and a b iha ihb =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 let (sb, wb, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr b)
                 some (BoolAbs.and sa sb, wa.add wb, ts2)) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 let (sb, wb, ts2) ← evalLegExprRec litNat b ts1 ε
                 some (BoolAbs.and sa sb, wa.add wb, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR .bool r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra =>
        rcases ra with ⟨sa, wa, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihb ts1 ε]
        cases evalLegExprRec litNat b ts1 ε with
        | none => rfl
        | some rb => rcases rb with ⟨sb, wb, ts2⟩; rfl
  | ite c a b ihc iha ihb =>
      change (do let (sc, wc, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr c)
                 let (sa, wa, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr a)
                 let (sb, wb, ts3) ← evalExprRecF litNat ts2 (lEnvToR ε) (mapExpr b)
                 match sc with
                 | BoolAbs.bot => some (rBot _, wc, ts3)
                 | _ => some (rJoin _ sa sb, wc.add (wa.join wb), ts3)) =
             (do let (sc, wc, ts1) ← evalLegExprRec litNat c ts ε
                 let (sa, wa, ts2) ← evalLegExprRec litNat a ts1 ε
                 let (sb, wb, ts3) ← evalLegExprRec litNat b ts2 ε
                 match sc with
                 | BoolAbs.bot => some (lBot _, wc, ts3)
                 | _ => some (lJoin _ sa sb, wc.add (wa.join wb), ts3)).map (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [ihc ts ε]
      cases evalLegExprRec litNat c ts ε with
      | none => rfl
      | some rc =>
        rcases rc with ⟨sc, wc, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [iha ts1 ε]
        cases evalLegExprRec litNat a ts1 ε with
        | none => rfl
        | some ra =>
          rcases ra with ⟨sa, wa, ts2⟩
          dsimp only [Option.map, bind, Option.bind]
          rw [ihb ts2 ε]
          cases evalLegExprRec litNat b ts2 ε with
          | none => rfl
          | some rb =>
            rcases rb with ⟨sb, wb, ts3⟩
            dsimp only [Option.map, bind, Option.bind]
            change (match sc with
              | BoolAbs.bot => some (rBot _, wc, ts3)
              | _ => some (rJoin _ (lToR _ sa) (lToR _ sb), wc.add (wa.join wb), ts3)) =
              (match sc with
              | BoolAbs.bot => some (lBot _, wc, ts3)
              | _ => some (lJoin _ sa sb, wc.add (wa.join wb), ts3)).map
                (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
            cases sc <;> simp only [Option.map, lToR_bot, lToR_join]
  | pair a b iha ihb =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 let (sb, wb, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr b)
                 some ((sa, sb), wa.add wb, ts2)) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 let (sb, wb, ts2) ← evalLegExprRec litNat b ts1 ε
                 some ((sa, sb), wa.add wb, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR (.prod _ _) r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra =>
        rcases ra with ⟨sa, wa, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihb ts1 ε]
        cases evalLegExprRec litNat b ts1 ε with
        | none => rfl
        | some rb => rcases rb with ⟨sb, wb, ts2⟩; rfl
  | fst a iha =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 some (sa.1, wa, ts1)) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 some (sa.1, wa, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra => rcases ra with ⟨sa, wa, ts1⟩; rfl
  | snd a iha =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 some (sa.2, wa, ts1)) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 some (sa.2, wa, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra => rcases ra with ⟨sa, wa, ts1⟩; rfl
  | inl a iha =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 some ((SumTag.inl, sa, rBot _), wa, ts1)) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 some ((SumTag.inl, sa, lBot _), wa, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (lToR (.sum _ _) r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra =>
        rcases ra with ⟨sa, wa, ts1⟩
        exact congrArg (fun x => some ((SumTag.inl, lToR _ sa, x), wa, ts1)) (lToR_bot _).symm
  | inr a iha =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 some ((SumTag.inr, rBot _, sa), wa, ts1)) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 some ((SumTag.inr, lBot _, sa), wa, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (lToR (.sum _ _) r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra =>
        rcases ra with ⟨sa, wa, ts1⟩
        exact congrArg (fun x => some ((SumTag.inr, x, lToR _ sa), wa, ts1)) (lToR_bot _).symm
  | some a iha =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 some ((OptTag.some, sa), wa, ts1)) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 some ((OptTag.some, sa), wa, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (lToR (.opt _) r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra => rcases ra with ⟨sa, wa, ts1⟩; rfl
  | caseOpt e n s ihe ihn ihs =>
      change (do let ((tg, ae), we, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr e)
                 let (sn, wn, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr n)
                 let (ss, ws, ts3) ← evalExprRecF litNat ts2 (.cons ae (lEnvToR ε)) (mapExpr s)
                 match tg with
                 | .bot => some (rBot _, we, ts3) | .none => some (sn, we.add wn, ts3)
                 | .some => some (ss, we.add ws, ts3) | .any => some (rJoin _ sn ss, we.add (wn.join ws), ts3)) =
             (do let ((tg, ae), we, ts1) ← evalLegExprRec litNat e ts ε
                 let (sn, wn, ts2) ← evalLegExprRec litNat n ts1 ε
                 let (ss, ws, ts3) ← evalLegExprRec litNat s ts2 (.cons ae ε)
                 match tg with
                 | .bot => some (lBot _, we, ts3) | .none => some (sn, we.add wn, ts3)
                 | .some => some (ss, we.add ws, ts3) | .any => some (lJoin _ sn ss, we.add (wn.join ws), ts3)).map
               (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [ihe ts ε]
      cases evalLegExprRec litNat e ts ε with
      | none => rfl
      | some re =>
        rcases re with ⟨⟨tg, ae⟩, we, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihn ts1 ε]
        cases evalLegExprRec litNat n ts1 ε with
        | none => rfl
        | some rn =>
          rcases rn with ⟨sn, wn, ts2⟩
          dsimp only [Option.map, bind, Option.bind]
          have hs := ihs ts2 (.cons ae ε)
          change evalExprRecF litNat ts2 (.cons (lToR _ ae) (lEnvToR ε)) (mapExpr s) = _ at hs
          rw [show (lToR (.opt _) (tg, ae)) = (tg, lToR _ ae) from rfl, hs]
          cases evalLegExprRec litNat s ts2 (.cons ae ε) with
          | none => rfl
          | some rs =>
            rcases rs with ⟨ss, ws, ts3⟩
            dsimp only [Option.map, bind, Option.bind]
            cases tg <;> simp only [lToR_bot, lToR_join]
  | caseSum e l r ihe ihl ihr =>
      change (do let ((tg, al, ar), we, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr e)
                 let (sl, wl, ts2) ← evalExprRecF litNat ts1 (.cons al (lEnvToR ε)) (mapExpr l)
                 let (sr, wr, ts3) ← evalExprRecF litNat ts2 (.cons ar (lEnvToR ε)) (mapExpr r)
                 match tg with
                 | .bot => some (rBot _, we, ts3) | .inl => some (sl, we.add wl, ts3)
                 | .inr => some (sr, we.add wr, ts3) | .any => some (rJoin _ sl sr, we.add (wl.join wr), ts3)) =
             (do let ((tg, al, ar), we, ts1) ← evalLegExprRec litNat e ts ε
                 let (sl, wl, ts2) ← evalLegExprRec litNat l ts1 (.cons al ε)
                 let (sr, wr, ts3) ← evalLegExprRec litNat r ts2 (.cons ar ε)
                 match tg with
                 | .bot => some (lBot _, we, ts3) | .inl => some (sl, we.add wl, ts3)
                 | .inr => some (sr, we.add wr, ts3) | .any => some (lJoin _ sl sr, we.add (wl.join wr), ts3)).map
               (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [ihe ts ε]
      cases evalLegExprRec litNat e ts ε with
      | none => rfl
      | some re =>
        rcases re with ⟨⟨tg, al, ar⟩, we, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        have hl := ihl ts1 (.cons al ε)
        change evalExprRecF litNat ts1 (.cons (lToR _ al) (lEnvToR ε)) (mapExpr l) = _ at hl
        rw [show lToR (.sum _ _) (tg, al, ar) = (tg, lToR _ al, lToR _ ar) from rfl, hl]
        cases evalLegExprRec litNat l ts1 (.cons al ε) with
        | none => rfl
        | some rl =>
          rcases rl with ⟨sl, wl, ts2⟩
          dsimp only [Option.map, bind, Option.bind]
          have hr := ihr ts2 (.cons ar ε)
          change evalExprRecF litNat ts2 (.cons (lToR _ ar) (lEnvToR ε)) (mapExpr r) = _ at hr
          rw [hr]
          cases evalLegExprRec litNat r ts2 (.cons ar ε) with
          | none => rfl
          | some rr =>
            rcases rr with ⟨sr, wr, ts3⟩
            dsimp only [Option.map, bind, Option.bind]
            cases tg <;> simp only [lToR_bot, lToR_join]
  | letE a b iha ihb =>
      change (do let (sa, wa, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr a)
                 let (sb, wb, ts2) ← evalExprRecF litNat ts1 (.cons sa (lEnvToR ε)) (mapExpr b)
                 some (sb, wa.add wb, ts2)) =
             (do let (sa, wa, ts1) ← evalLegExprRec litNat a ts ε
                 let (sb, wb, ts2) ← evalLegExprRec litNat b ts1 (.cons sa ε)
                 some (sb, wa.add wb, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [iha ts ε]
      cases evalLegExprRec litNat a ts ε with
      | none => rfl
      | some ra =>
        rcases ra with ⟨sa, wa, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        have hb := ihb ts1 (.cons sa ε)
        change evalExprRecF litNat ts1 (.cons (lToR _ sa) (lEnvToR ε)) (mapExpr b) = _ at hb
        rw [hb]
        cases evalLegExprRec litNat b ts1 (.cons sa ε) with
        | none => rfl
        | some rb => rcases rb with ⟨sb, wb, ts2⟩; rfl
  | op o a iha => exact evalExprRec_mapOpExpr litNat o a ts ε (iha ts ε)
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
      rw [ihx ts ε]
      cases evalLegExprRec litNat x ts ε with
      | none => rfl
      | some rx =>
        rcases rx with ⟨sx, wx, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihl ts1 ε]
        cases evalLegExprRec litNat l ts1 ε with
        | none => rfl
        | some rl =>
          rcases rl with ⟨⟨ll, sl⟩, wl, ts2⟩
          dsimp only [Option.map, bind, Option.bind]
          rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl]
          split
          · exact congrArg (fun y => some ((ll.add (NatB.const 1), y), wx.add wl, ts2)) (lToR_join _ sx sl).symm
          · rfl
  | len l ihl =>
      change (do let ((ll, _), wl, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr l)
                 some (ll, wl, ts1)) =
             (do let ((ll, _), wl, ts1) ← evalLegExprRec litNat l ts ε
                 some (ll, wl, ts1)).map (fun (r : _ × WorkP × List FuelTag) => (lToR .nat r.1, r.2))
      rw [ihl ts ε]
      cases evalLegExprRec litNat l ts ε with
      | none => rfl
      | some rl => rcases rl with ⟨⟨ll, sl⟩, wl, ts1⟩; rfl
  | take n l ihn ihl =>
      change (do let (_, wn, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr n)
                 let ((ll, sl), wl, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr l)
                 some ((ll, sl), wn.add wl, ts2)) =
             (do let (_, wn, ts1) ← evalLegExprRec litNat n ts ε
                 let ((ll, sl), wl, ts2) ← evalLegExprRec litNat l ts1 ε
                 some ((ll, sl), wn.add wl, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR (.list _) r.1, r.2))
      rw [ihn ts ε]
      cases evalLegExprRec litNat n ts ε with
      | none => rfl
      | some rn =>
        rcases rn with ⟨sn, wn, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihl ts1 ε]
        cases evalLegExprRec litNat l ts1 ε with
        | none => rfl
        | some rl => rcases rl with ⟨⟨ll, sl⟩, wl, ts2⟩; rfl
  | appendL _ a b iha ihb =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sa), wa, ts1) ← evalExprRecF litNat ts0 (lEnvToR ε) (mapExpr a)
                 let ((_, sb), wb, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr b)
                 some ((tg.toNatB, rJoin _ sa sb), wa.add wb, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sa), wa, ts1) ← evalLegExprRec litNat a ts0 ε
                 let ((_, sb), wb, ts2) ← evalLegExprRec litNat b ts1 ε
                 some ((tg.toNatB, lJoin _ sa sb), wa.add wb, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR (.list _) r.1, r.2))
      cases PqAuthRegimeExpr.popTag ts with
      | none => rfl
      | some p =>
        rcases p with ⟨tg, ts0⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [iha ts0 ε]
        cases evalLegExprRec litNat a ts0 ε with
        | none => rfl
        | some ra =>
          rcases ra with ⟨⟨la, sa⟩, wa, ts1⟩
          dsimp only [Option.map, bind, Option.bind]
          rw [ihb ts1 ε]
          cases evalLegExprRec litNat b ts1 ε with
          | none => rfl
          | some rb =>
            rcases rb with ⟨⟨lb, sb⟩, wb, ts2⟩
            dsimp only [Option.map, bind, Option.bind]
            rw [show lToR (.list _) (la, sa) = (la, lToR _ sa) from rfl,
                show lToR (.list _) (lb, sb) = (lb, lToR _ sb) from rfl]
            exact congrArg (fun y => some ((tg.toNatB, y), wa.add wb, ts2)) (lToR_join _ sa sb).symm
  | findB _ l p ihl ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRecF litNat ts0 (lEnvToR ε) (mapExpr l)
                 let (_, wp, ts2) ← evalExprRecF litNat ts1 (.cons sl (lEnvToR ε)) (mapExpr p)
                 let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalLegExprRec litNat p ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR (.opt _) r.1, r.2))
      cases PqAuthRegimeExpr.popTag ts with
      | none => rfl
      | some q =>
        rcases q with ⟨tg, ts0⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihl ts0 ε]
        cases evalLegExprRec litNat l ts0 ε with
        | none => rfl
        | some rl =>
          rcases rl with ⟨⟨ll, sl⟩, wl, ts1⟩
          dsimp only [Option.map, bind, Option.bind]
          have hp := ihp ts1 (.cons sl ε)
          change evalExprRecF litNat ts1 (.cons (lToR _ sl) (lEnvToR ε)) (mapExpr p) = _ at hp
          rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl, hp]
          cases evalLegExprRec litNat p ts1 (.cons sl ε) with
          | none => rfl
          | some rp => rcases rp with ⟨sp, wp, ts2⟩; dsimp only [Option.map, bind, Option.bind]; cases WorkP.mulTag tg wp <;> rfl
  | anyB _ l p ihl ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRecF litNat ts0 (lEnvToR ε) (mapExpr l)
                 let (_, wp, ts2) ← evalExprRecF litNat ts1 (.cons sl (lEnvToR ε)) (mapExpr p)
                 let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalLegExprRec litNat p ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR .bool r.1, r.2))
      cases PqAuthRegimeExpr.popTag ts with
      | none => rfl
      | some q =>
        rcases q with ⟨tg, ts0⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihl ts0 ε]
        cases evalLegExprRec litNat l ts0 ε with
        | none => rfl
        | some rl =>
          rcases rl with ⟨⟨ll, sl⟩, wl, ts1⟩
          dsimp only [Option.map, bind, Option.bind]
          have hp := ihp ts1 (.cons sl ε)
          change evalExprRecF litNat ts1 (.cons (lToR _ sl) (lEnvToR ε)) (mapExpr p) = _ at hp
          rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl, hp]
          cases evalLegExprRec litNat p ts1 (.cons sl ε) with
          | none => rfl
          | some rp => rcases rp with ⟨sp, wp, ts2⟩; dsimp only [Option.map, bind, Option.bind]; cases WorkP.mulTag tg wp <;> rfl
  | mapB _ l f ihl ihf =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalExprRecF litNat ts0 (lEnvToR ε) (mapExpr l)
                 let (sf, wf, ts2) ← evalExprRecF litNat ts1 (.cons sl (lEnvToR ε)) (mapExpr f)
                 let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (sf, wf, ts2) ← evalLegExprRec litNat f ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR (.list _) r.1, r.2))
      cases PqAuthRegimeExpr.popTag ts with
      | none => rfl
      | some q =>
        rcases q with ⟨tg, ts0⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihl ts0 ε]
        cases evalLegExprRec litNat l ts0 ε with
        | none => rfl
        | some rl =>
          rcases rl with ⟨⟨ll, sl⟩, wl, ts1⟩
          dsimp only [Option.map, bind, Option.bind]
          have hf := ihf ts1 (.cons sl ε)
          change evalExprRecF litNat ts1 (.cons (lToR _ sl) (lEnvToR ε)) (mapExpr f) = _ at hf
          rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl, hf]
          cases evalLegExprRec litNat f ts1 (.cons sl ε) with
          | none => rfl
          | some rf => rcases rf with ⟨sf, wf, ts2⟩; dsimp only [Option.map, bind, Option.bind]; cases WorkP.mulTag tg wf <;> rfl
  | foldrB _ l z f ihl ihz ihf =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRecF litNat ts0 (lEnvToR ε) (mapExpr l)
                 let (sz, wz, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr z)
                 let (sf1, wf1, ts3) ← evalExprRecF litNat ts2 (.cons sl (.cons sz (lEnvToR ε))) (mapExpr f)
                 if rLe _ sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
                 else
                   let inv0 := rJoin _ sz sf1
                   let (sf2, wf2, _) ← evalExprRecF litNat ts2 (.cons sl (.cons inv0 (lEnvToR ε))) (mapExpr f)
                   if rLe _ sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
                   else if rEnvNoI (REnv.cons sl (lEnvToR ε)) then
                     let invI := rBumpDiff _ sf2 inv0
                     let (sf3, wf3, _) ← evalExprRecF litNat ts2 (.cons sl (.cons invI (lEnvToR ε))) (mapExpr f)
                     if rLeStep _ sf3 invI then
                       let wt ← WorkP.mulTag tg wf3; some (rCollapseI tg _ invI, (wl.add wz).add wt, ts3)
                     else none
                   else none) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (sz, wz, ts2) ← evalLegExprRec litNat z ts1 ε
                 let (sf1, wf1, ts3) ← evalLegExprRec litNat f ts2 (.cons sl (.cons sz ε))
                 if lLe _ sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
                 else
                   let inv0 := lJoin _ sz sf1
                   let (sf2, wf2, _) ← evalLegExprRec litNat f ts2 (.cons sl (.cons inv0 ε))
                   if lLe _ sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
                   else if lEnvNoI (.cons sl ε) then
                     let invI := lBumpDiff _ sf2 inv0
                     let (sf3, wf3, _) ← evalLegExprRec litNat f ts2 (.cons sl (.cons invI ε))
                     if lLeStep _ sf3 invI then
                       let wt ← WorkP.mulTag tg wf3; some (lCollapseI tg _ invI, (wl.add wz).add wt, ts3)
                     else none
                   else none).map (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      cases PqAuthRegimeExpr.popTag ts with
      | none => rfl
      | some p =>
        rcases p with ⟨tg, ts0⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihl ts0 ε]
        cases evalLegExprRec litNat l ts0 ε with
        | none => rfl
        | some rl =>
          rcases rl with ⟨⟨ll, sl⟩, wl, ts1⟩
          dsimp only [Option.map, bind, Option.bind]
          rw [ihz ts1 ε]
          cases evalLegExprRec litNat z ts1 ε with
          | none => rfl
          | some rz =>
            rcases rz with ⟨sz, wz, ts2⟩
            dsimp only [Option.map, bind, Option.bind]
            have hf1 := ihf ts2 (.cons sl (.cons sz ε))
            change evalExprRecF litNat ts2 (.cons (lToR _ sl) (.cons (lToR _ sz) (lEnvToR ε))) (mapExpr f) = _ at hf1
            rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl, hf1]
            cases evalLegExprRec litNat f ts2 (.cons sl (.cons sz ε)) with
            | none => rfl
            | some rf1 =>
              rcases rf1 with ⟨sf1, wf1, ts3⟩
              dsimp only [Option.map, bind, Option.bind]
              rw [lLe_toR]
              split
              · cases WorkP.mulTag tg wf1 <;> rfl
              · rw [← lToR_join]
                have hf2 := ihf ts2 (.cons sl (.cons (lJoin _ sz sf1) ε))
                change evalExprRecF litNat ts2 (.cons (lToR _ sl) (.cons (lToR _ (lJoin _ sz sf1)) (lEnvToR ε))) (mapExpr f) = _ at hf2
                rw [hf2]
                cases evalLegExprRec litNat f ts2 (.cons sl (.cons (lJoin _ sz sf1) ε)) with
                | none => rfl
                | some rf2 =>
                  rcases rf2 with ⟨sf2, wf2, ts4⟩
                  dsimp only [Option.map, bind, Option.bind]
                  rw [lLe_toR]
                  split
                  · cases WorkP.mulTag tg wf2 <;> rfl
                  · have hnoI : rEnvNoI (REnv.cons (lToR _ sl) (lEnvToR ε)) = lEnvNoI (.cons sl ε) :=
                      lEnvNoI_toR (.cons sl ε)
                    rw [hnoI]
                    split
                    · rw [← lToR_bumpDiff]
                      have hf3 := ihf ts2 (.cons sl (.cons (lBumpDiff _ sf2 (lJoin _ sz sf1)) ε))
                      change evalExprRecF litNat ts2 (.cons (lToR _ sl) (.cons (lToR _ (lBumpDiff _ sf2 (lJoin _ sz sf1))) (lEnvToR ε))) (mapExpr f) = _ at hf3
                      rw [hf3]
                      cases evalLegExprRec litNat f ts2 (.cons sl (.cons (lBumpDiff _ sf2 (lJoin _ sz sf1)) ε)) with
                      | none => rfl
                      | some rf3 =>
                        rcases rf3 with ⟨sf3, wf3, ts5⟩
                        dsimp only [Option.map, bind, Option.bind]
                        rw [lLeStep_toR]
                        split
                        · cases WorkP.mulTag tg wf3 with
                          | none => rfl
                          | some wt => simp only [lToR_collapseI]
                        · rfl
                    · rfl
  | tget m i ihm ihi =>
      change (do let (sm, wm, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr m)
                 let (_, wi, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr i)
                 some (sm, wm.add wi, ts2)) =
             (do let (sm, wm, ts1) ← evalLegExprRec litNat m ts ε
                 let (_, wi, ts2) ← evalLegExprRec litNat i ts1 ε
                 some (sm, wm.add wi, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [ihm ts ε]
      cases evalLegExprRec litNat m ts ε with
      | none => rfl
      | some rm =>
        rcases rm with ⟨sm, wm, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihi ts1 ε]
        cases evalLegExprRec litNat i ts1 ε with
        | none => rfl
        | some ri => rcases ri with ⟨si, wi, ts2⟩; rfl
  | tset m i v ihm ihi ihv =>
      change (do let (sm, wm, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr m)
                 let (_, wi, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr i)
                 let (sv, wv, ts3) ← evalExprRecF litNat ts2 (lEnvToR ε) (mapExpr v)
                 some (rJoin _ sm sv, (wm.add wi).add wv, ts3)) =
             (do let (sm, wm, ts1) ← evalLegExprRec litNat m ts ε
                 let (_, wi, ts2) ← evalLegExprRec litNat i ts1 ε
                 let (sv, wv, ts3) ← evalLegExprRec litNat v ts2 ε
                 some (lJoin _ sm sv, (wm.add wi).add wv, ts3)).map (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [ihm ts ε]
      cases evalLegExprRec litNat m ts ε with
      | none => rfl
      | some rm =>
        rcases rm with ⟨sm, wm, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihi ts1 ε]
        cases evalLegExprRec litNat i ts1 ε with
        | none => rfl
        | some ri =>
          rcases ri with ⟨si, wi, ts2⟩
          dsimp only [Option.map, bind, Option.bind]
          rw [ihv ts2 ε]
          cases evalLegExprRec litNat v ts2 ε with
          | none => rfl
          | some rv =>
            rcases rv with ⟨sv, wv, ts3⟩
            dsimp only [Option.map, bind, Option.bind]
            exact congrArg (fun y => some (y, (wm.add wi).add wv, ts3)) (lToR_join _ sm sv).symm

private noncomputable def legSmpEval :
    (s : SignalPqxdh.LegacyCosted.PSamp) → Option (LShp s.ty × WorkP)
  | .bool => some (BoolAbs.top, WorkP.const 6)
  | .index _ => some (NatB.ofN, WorkP.const 6)
  | .bytes32 => some (LinB.const 32, WorkP.const 1442)
  | .random64 => some (LinB.const 64, WorkP.const 5382)
  | .drKey96 => some ((LinB.const 32, (LinB.const 32, LinB.const 32)), WorkP.const 4326)
  | .msgKeys80 => some ((LinB.const 32, (LinB.const 32, LinB.const 16)), WorkP.const 60724)

private theorem evalCompR_mapSamp_hm (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval) (litNat : Bool)
    {Γ : List (Ty pqAtomicSig)} (ts : List FuelTag) (ε : REnv Γ)
    (s : SignalPqxdh.LegacyCosted.PSamp) :
    evalCompR pqPrfHmacIface H litNat ts ε (mapSamp aiPrfHmac s) =
      (legSmpEval s).map (fun (r : _ × WorkP) => (lToR s.ty r.1, r.2, ts)) := by
  rcases H with ⟨smp, qry⟩; dsimp only at hSmp; subst hSmp
  cases s <;> krfl

private noncomputable def legPrimQryEval (H : RIfHooks pqPrfHmacIface) :
    (g : primI.Tag) → LShp (primI.dom g) → Option (LShp (primI.cod g) × WorkP)
  | .x25519, a => H.qryEval (.inl (.inl .x25519)) a
  | .x25519Base, a => H.qryEval (.inl (.inl .x25519Base)) a
  | .isCanonical, a => H.qryEval (.inl (.inl .isCanonical)) a
  | .pow8, a => H.qryEval (.inl (.inl .pow8)) a
  | .sigPkGen, a => H.qryEval (.inl (.inl .sigPkGen)) a
  | .sigSign m, a => H.qryEval (.inl (.inl (.sigSign m))) a
  | .sigVerify m, a => H.qryEval (.inl (.inl (.sigVerify m))) a
  | .kemKeyGen, a => H.qryEval (.inl (.inl .kemKeyGen)) a
  | .kemEncaps, a => H.qryEval (.inl (.inl .kemEncaps)) a
  | .kemDecaps, a => H.qryEval (.inl (.inl .kemDecaps)) a
  | .hkdfDerive96 w, a => H.qryEval (.inl (.inl (.hkdfDerive96 w))) a
  | .rootCreateChain, a => H.qryEval (.inl (.inr .rootCreateChain)) a
  | .chainKdfSeed, a => H.qryEval (.inl (.inr .chainKdfSeed)) a
  | .chainKdfNext, a => H.qryEval (.inl (.inr .chainKdfNext)) a
  | .spqrInitSend p c, a => H.qryEval (.inl (.inr (.spqrInitSend p c))) a
  | .spqrInitRecv p c, a => H.qryEval (.inl (.inr (.spqrInitRecv p c))) a
  | .deriveMsgKeys s, a => H.qryEval (.inl (.inr (.deriveMsgKeys s))) a
  | .aeadEnc a1 m c, a => H.qryEval (.inl (.inr (.aeadEnc a1 m c))) a
  | .aeadDec a1 c m, a => H.qryEval (.inl (.inr (.aeadDec a1 c m))) a

private noncomputable def legHmQryEval (H : RIfHooks pqPrfHmacIface) :
    (g : hmI.Tag) → LShp (hmI.dom g) → Option (LShp (hmI.cod g) × WorkP)
  | .inl t, a => legPrimQryEval H t a
  | .inr m, a => H.qryEval (.inr m) a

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
      let (sc, wc, ts1) ← fc ts ε; let (sk, wk, ts2) ← fk ts1 (.cons sc ε)
      some (sk, wc.add wk, ts2))
    (fun {_ t} b _ _ fc fd ts ε => do
      let (sb, wb, ts1) ← evalLegExprRec litNat b ts ε
      let (sc, wc, ts2) ← fc ts1 ε; let (sd, wd, ts3) ← fd ts2 ε
      match sb with
      | BoolAbs.bot => some (lBot t, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3) | BoolAbs.top => some (lJoin t sc sd, wb.add (wc.join wd), ts3))
    (fun {_ _ u} e _ _ fn fs ts ε => do
      let ((tg, ae), we, ts1) ← evalLegExprRec litNat e ts ε
      let (sn, wn, ts2) ← fn ts1 ε; let (ss, ws, ts3) ← fs ts2 (.cons ae ε)
      match tg with
      | .bot => some (lBot u, we, ts3) | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3) | .any => some (lJoin u sn ss, we.add (wn.join ws), ts3))
    (fun {_ _ _ v} e _ _ fl fr ts ε => do
      let ((tg, al, ar), we, ts1) ← evalLegExprRec litNat e ts ε
      let (sl, wl, ts2) ← fl ts1 (.cons al ε); let (sr, wr, ts3) ← fr ts2 (.cons ar ε)
      match tg with
      | .bot => some (lBot v, we, ts3) | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3) | .any => some (lJoin v sl sr, we.add (wl.join wr), ts3))
    (fun s _ ts _ => do
      let s' := castLegacySamp hsmp s; let (so, ws) ← legSmpEval s'
      some (castLegacySamp_ty hsmp s ▸ so, ws, ts))
    (fun g e ts ε => do
      let (se, we, ts1) ← evalLegExprRec litNat e ts ε
      let (so, wq) ← qryEval g se; some (so, we.add wq, ts1))
    (fun {_ t} _ e _ fbd ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let (se, we, ts1) ← evalLegExprRec litNat e ts0 ε
      let (sb1, wb1, ts2) ← fbd ts1 (.cons se ε)
      if lLe t sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := lJoin t se sb1
        let (sb2, wb2, _) ← fbd ts1 (.cons inv0 ε)
        if lLe t sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if lEnvNoI ε then
          let invI := lBumpI 2 t inv0
          let (sb3, wb3, _) ← fbd ts1 (.cons invI ε)
          if lLeStep t sb3 invI then
            let wt ← WorkP.mulTag tg wb3; some (lCollapseI tg t invI, we.add wt, ts2)
          else none
        else none)
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε); let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
    (fun _ l _ fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε); let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
    (fun _ l _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (sf, wf, ts2) ← ff ts1 (.cons sl ε); let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
    (fun {_ t} _ l _ mk fp ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
      let (_, wp, ts2) ← fp ts1 (.cons sl ε); let (sm, wm, ts3) ← evalLegExprRec litNat mk ts2 (.cons sl ε)
      if lLe t sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := lJoin t sl sm
        let (_, wp2, _) ← fp ts1 (.cons sj ε); let (sm2, wm2, _) ← evalLegExprRec litNat mk ts2 (.cons sj ε)
        if lLe t sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
        else none)
    (fun {_ _ u} _ l z _ ff ts ε => do
      let (tg, ts0) ← PqAuthRegimeExpr.popTag ts; let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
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

private theorem evalCompRec_mapQuery_hm (H : RIfHooks pqPrfHmacIface) (litNat : Bool)
    {Γ : List PT} (g : hmI.Tag) (e : Expr pqxdhOps Γ (hmI.dom g)) (ts : List FuelTag) (ε : LEnv Γ) :
    evalCompRecF pqPrfHmacIface H litNat ts (lEnvToR ε) (tlPrfHmac.mapQuery g (mapExpr e)) =
      (do let (se, we, ts1) ← evalLegExprRec litNat e ts ε
          let (so, wq) ← legHmQryEval H g se
          some (so, we.add wq, ts1)).map
        (fun (r : _ × WorkP × List FuelTag) => (lToR (hmI.cod g) r.1, r.2)) := by
  rcases g with t | m
  · cases t with
    | x25519 => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inl .x25519)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | x25519Base => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inl .x25519Base)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | isCanonical => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inl .isCanonical)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | pow8 => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inl .pow8)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | sigPkGen => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inl .sigPkGen)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | sigSign m => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inl (.sigSign m))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | sigVerify m => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inl (.sigVerify m))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | kemKeyGen => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inl .kemKeyGen)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | kemEncaps => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inl .kemEncaps)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | kemDecaps => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inl .kemDecaps)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | hkdfDerive96 w => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inl (.hkdfDerive96 w))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | rootCreateChain => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inr .rootCreateChain)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | chainKdfSeed => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inr .chainKdfSeed)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | chainKdfNext => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inr .chainKdfNext)) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | spqrInitSend p c => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inr (.spqrInitSend p c))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | spqrInitRecv p c => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inr (.spqrInitRecv p c))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | deriveMsgKeys s => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inr (.deriveMsgKeys s))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | aeadEnc a m c => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inr (.aeadEnc a m c))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
    | aeadDec a c m => refine evalCompRec_query_step pqPrfHmacIface H litNat (.inl (.inr (.aeadDec a c m))) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)
  · refine evalCompRec_query_step pqPrfHmacIface H litNat (.inr m) (mapExpr e) ts (lEnvToR ε) (evalLegExprRec litNat e ts ε) (evalExprRec_mapExpr litNat e ts ε) ?_ ?_ <;> (intro _; rfl)

private theorem evalCompRec_mapComp_tlPrfHmac (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval) (litNat : Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps hmI Γ t) (ts : List FuelTag) (ε : LEnv Γ) :
    evalCompRecF pqPrfHmacIface H litNat ts (lEnvToR ε) (mapComp tlPrfHmac c) =
      (evalLegCompRec hmI rfl (legHmQryEval H) litNat c ts ε).map (fun (r : _ × WorkP × List FuelTag) => (lToR t r.1, r.2)) := by
  induction c generalizing ts with
  | ret e => exact evalExprRec_mapExpr litNat e ts ε
  | bind c k ihc ihk =>
      change (do let (sc, wc, ts1) ← evalCompRecF pqPrfHmacIface H litNat ts (lEnvToR ε) (mapComp tlPrfHmac c)
                 let (sk, wk, ts2) ← evalCompRecF pqPrfHmacIface H litNat ts1 (.cons sc (lEnvToR ε)) (mapComp tlPrfHmac k)
                 some (sk, wc.add wk, ts2)) =
             (do let (sc, wc, ts1) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat c ts ε
                 let (sk, wk, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat k ts1 (.cons sc ε)
                 some (sk, wc.add wk, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [ihc ts ε]
      cases evalLegCompRec hmI rfl (legHmQryEval H) litNat c ts ε with
      | none => rfl
      | some rc =>
        rcases rc with ⟨sc, wc, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        have hk := ihk ts1 (.cons sc ε)
        change evalCompRecF pqPrfHmacIface H litNat ts1 (.cons (lToR _ sc) (lEnvToR ε)) (mapComp tlPrfHmac k) = _ at hk
        rw [hk]
        cases evalLegCompRec hmI rfl (legHmQryEval H) litNat k ts1 (.cons sc ε) with
        | none => rfl
        | some rk => rcases rk with ⟨sk, wk, ts2⟩; rfl
  | ite b c d ihc ihd =>
      change (do let (sb, wb, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr b)
                 let (sc, wc, ts2) ← evalCompRecF pqPrfHmacIface H litNat ts1 (lEnvToR ε) (mapComp tlPrfHmac c)
                 let (sd, wd, ts3) ← evalCompRecF pqPrfHmacIface H litNat ts2 (lEnvToR ε) (mapComp tlPrfHmac d)
                 match sb with
                 | BoolAbs.bot => some (rBot _, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
                 | BoolAbs.ff => some (sd, wb.add wd, ts3)
                 | BoolAbs.top => some (rJoin _ sc sd, wb.add (wc.join wd), ts3)) =
             (do let (sb, wb, ts1) ← evalLegExprRec litNat b ts ε
                 let (sc, wc, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat c ts1 ε
                 let (sd, wd, ts3) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat d ts2 ε
                 match sb with
                 | BoolAbs.bot => some (lBot _, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
                 | BoolAbs.ff => some (sd, wb.add wd, ts3)
                 | BoolAbs.top => some (lJoin _ sc sd, wb.add (wc.join wd), ts3)).map (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [evalExprRec_mapExpr litNat b ts ε]
      cases evalLegExprRec litNat b ts ε with
      | none => rfl
      | some rb =>
        rcases rb with ⟨sb, wb, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihc ts1 ε]
        cases evalLegCompRec hmI rfl (legHmQryEval H) litNat c ts1 ε with
        | none => rfl
        | some rc =>
          rcases rc with ⟨sc, wc, ts2⟩
          dsimp only [Option.map, bind, Option.bind]
          rw [ihd ts2 ε]
          cases evalLegCompRec hmI rfl (legHmQryEval H) litNat d ts2 ε with
          | none => rfl
          | some rd =>
            rcases rd with ⟨sd, wd, ts3⟩
            dsimp only [Option.map, bind, Option.bind]
            change (match sb with
              | BoolAbs.bot => some (rBot _, wb, ts3)
              | BoolAbs.tt => some (lToR _ sc, wb.add wc, ts3)
              | BoolAbs.ff => some (lToR _ sd, wb.add wd, ts3)
              | BoolAbs.top => some (rJoin _ (lToR _ sc) (lToR _ sd), wb.add (wc.join wd), ts3)) =
              (match sb with
              | BoolAbs.bot => some (lBot _, wb, ts3)
              | BoolAbs.tt => some (sc, wb.add wc, ts3)
              | BoolAbs.ff => some (sd, wb.add wd, ts3)
              | BoolAbs.top => some (lJoin _ sc sd, wb.add (wc.join wd), ts3)).map
                (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
            cases sb <;> simp only [Option.map, lToR_bot, lToR_join]
  | caseOpt e n s ihn ihs =>
      change (do let ((tg, ae), we, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr e)
                 let (sn, wn, ts2) ← evalCompRecF pqPrfHmacIface H litNat ts1 (lEnvToR ε) (mapComp tlPrfHmac n)
                 let (ss, ws, ts3) ← evalCompRecF pqPrfHmacIface H litNat ts2 (.cons ae (lEnvToR ε)) (mapComp tlPrfHmac s)
                 match tg with
                 | .bot => some (rBot _, we, ts3) | .none => some (sn, we.add wn, ts3)
                 | .some => some (ss, we.add ws, ts3) | .any => some (rJoin _ sn ss, we.add (wn.join ws), ts3)) =
             (do let ((tg, ae), we, ts1) ← evalLegExprRec litNat e ts ε
                 let (sn, wn, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat n ts1 ε
                 let (ss, ws, ts3) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat s ts2 (.cons ae ε)
                 match tg with
                 | .bot => some (lBot _, we, ts3) | .none => some (sn, we.add wn, ts3)
                 | .some => some (ss, we.add ws, ts3) | .any => some (lJoin _ sn ss, we.add (wn.join ws), ts3)).map
               (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [evalExprRec_mapExpr litNat e ts ε]
      cases evalLegExprRec litNat e ts ε with
      | none => rfl
      | some re =>
        rcases re with ⟨⟨tg, ae⟩, we, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [ihn ts1 ε]
        cases evalLegCompRec hmI rfl (legHmQryEval H) litNat n ts1 ε with
        | none => rfl
        | some rn =>
          rcases rn with ⟨sn, wn, ts2⟩
          dsimp only [Option.map, bind, Option.bind]
          have hs := ihs ts2 (.cons ae ε)
          change evalCompRecF pqPrfHmacIface H litNat ts2 (.cons (lToR _ ae) (lEnvToR ε)) (mapComp tlPrfHmac s) = _ at hs
          rw [show lToR (.opt _) (tg, ae) = (tg, lToR _ ae) from rfl, hs]
          cases evalLegCompRec hmI rfl (legHmQryEval H) litNat s ts2 (.cons ae ε) with
          | none => rfl
          | some rs =>
            rcases rs with ⟨ss, ws, ts3⟩
            dsimp only [Option.map, bind, Option.bind]
            cases tg <;> simp only [lToR_bot, lToR_join]
  | caseSum e l r ihl ihr =>
      change (do let ((tg, al, ar), we, ts1) ← evalExprRecF litNat ts (lEnvToR ε) (mapExpr e)
                 let (sl, wl, ts2) ← evalCompRecF pqPrfHmacIface H litNat ts1 (.cons al (lEnvToR ε)) (mapComp tlPrfHmac l)
                 let (sr, wr, ts3) ← evalCompRecF pqPrfHmacIface H litNat ts2 (.cons ar (lEnvToR ε)) (mapComp tlPrfHmac r)
                 match tg with
                 | .bot => some (rBot _, we, ts3) | .inl => some (sl, we.add wl, ts3)
                 | .inr => some (sr, we.add wr, ts3) | .any => some (rJoin _ sl sr, we.add (wl.join wr), ts3)) =
             (do let ((tg, al, ar), we, ts1) ← evalLegExprRec litNat e ts ε
                 let (sl, wl, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat l ts1 (.cons al ε)
                 let (sr, wr, ts3) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat r ts2 (.cons ar ε)
                 match tg with
                 | .bot => some (lBot _, we, ts3) | .inl => some (sl, we.add wl, ts3)
                 | .inr => some (sr, we.add wr, ts3) | .any => some (lJoin _ sl sr, we.add (wl.join wr), ts3)).map
               (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      rw [evalExprRec_mapExpr litNat e ts ε]
      cases evalLegExprRec litNat e ts ε with
      | none => rfl
      | some re =>
        rcases re with ⟨⟨tg, al, ar⟩, we, ts1⟩
        dsimp only [Option.map, bind, Option.bind]
        have hl := ihl ts1 (.cons al ε)
        change evalCompRecF pqPrfHmacIface H litNat ts1 (.cons (lToR _ al) (lEnvToR ε)) (mapComp tlPrfHmac l) = _ at hl
        rw [show lToR (.sum _ _) (tg, al, ar) = (tg, lToR _ al, lToR _ ar) from rfl, hl]
        cases evalLegCompRec hmI rfl (legHmQryEval H) litNat l ts1 (.cons al ε) with
        | none => rfl
        | some rl =>
          rcases rl with ⟨sl, wl, ts2⟩
          dsimp only [Option.map, bind, Option.bind]
          have hr := ihr ts2 (.cons ar ε)
          change evalCompRecF pqPrfHmacIface H litNat ts2 (.cons (lToR _ ar) (lEnvToR ε)) (mapComp tlPrfHmac r) = _ at hr
          rw [hr]
          cases evalLegCompRec hmI rfl (legHmQryEval H) litNat r ts2 (.cons ar ε) with
          | none => rfl
          | some rr =>
            rcases rr with ⟨sr, wr, ts3⟩
            dsimp only [Option.map, bind, Option.bind]
            cases tg <;> simp only [lToR_bot, lToR_join]
  | sample s _ =>
      change evalCompRecF pqPrfHmacIface H litNat ts (lEnvToR ε) (mapSamp aiPrfHmac s) =
        ((legSmpEval s).bind (fun r => some (r.1, r.2, ts))).map (fun (r : _ × WorkP × List FuelTag) => (lToR s.ty r.1, r.2))
      rw [show evalCompRecF pqPrfHmacIface H litNat ts (lEnvToR ε) (mapSamp aiPrfHmac s) =
            evalCompR pqPrfHmacIface H litNat ts (lEnvToR ε) (mapSamp aiPrfHmac s) from
          (evalCompR_eq_rec _ _ _ _ _ _).symm,
        evalCompR_mapSamp_hm H hSmp litNat ts (lEnvToR ε) s]
      cases legSmpEval s <;> rfl
  | query g e => exact evalCompRec_mapQuery_hm H litNat g e ts ε
  | iter _ e bd ihb =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let (se, we, ts1) ← evalExprRecF litNat ts0 (lEnvToR ε) (mapExpr e)
                 let (sb1, wb1, ts2) ← evalCompRecF pqPrfHmacIface H litNat ts1 (.cons se (lEnvToR ε)) (mapComp tlPrfHmac bd)
                 if rLe _ sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
                 else
                   let inv0 := rJoin _ se sb1
                   let (sb2, wb2, _) ← evalCompRecF pqPrfHmacIface H litNat ts1 (.cons inv0 (lEnvToR ε)) (mapComp tlPrfHmac bd)
                   if rLe _ sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
                   else if rEnvNoI (lEnvToR ε) then
                     let invI := rBumpI 2 _ inv0
                     let (sb3, wb3, _) ← evalCompRecF pqPrfHmacIface H litNat ts1 (.cons invI (lEnvToR ε)) (mapComp tlPrfHmac bd)
                     if rLeStep _ sb3 invI then
                       let wt ← WorkP.mulTag tg wb3; some (rCollapseI tg _ invI, we.add wt, ts2)
                     else none
                   else none) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let (se, we, ts1) ← evalLegExprRec litNat e ts0 ε
                 let (sb1, wb1, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat bd ts1 (.cons se ε)
                 if lLe _ sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
                 else
                   let inv0 := lJoin _ se sb1
                   let (sb2, wb2, _) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat bd ts1 (.cons inv0 ε)
                   if lLe _ sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
                   else if lEnvNoI ε then
                     let invI := lBumpI 2 _ inv0
                     let (sb3, wb3, _) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat bd ts1 (.cons invI ε)
                     if lLeStep _ sb3 invI then
                       let wt ← WorkP.mulTag tg wb3; some (lCollapseI tg _ invI, we.add wt, ts2)
                     else none
                   else none).map (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      cases PqAuthRegimeExpr.popTag ts with
      | none => rfl
      | some p =>
        rcases p with ⟨tg, ts0⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [evalExprRec_mapExpr litNat e ts0 ε]
        cases evalLegExprRec litNat e ts0 ε with
        | none => rfl
        | some re =>
          rcases re with ⟨se, we, ts1⟩
          dsimp only [Option.map, bind, Option.bind]
          have hb1 := ihb ts1 (.cons se ε)
          change evalCompRecF pqPrfHmacIface H litNat ts1 (.cons (lToR _ se) (lEnvToR ε)) (mapComp tlPrfHmac bd) = _ at hb1
          rw [hb1]
          cases evalLegCompRec hmI rfl (legHmQryEval H) litNat bd ts1 (.cons se ε) with
          | none => rfl
          | some rb1 =>
            rcases rb1 with ⟨sb1, wb1, ts2⟩
            dsimp only [Option.map, bind, Option.bind]; rw [lLe_toR]
            split
            · cases WorkP.mulTag tg wb1 <;> rfl
            · rw [← lToR_join]
              have hb2 := ihb ts1 (.cons (lJoin _ se sb1) ε)
              change evalCompRecF pqPrfHmacIface H litNat ts1 (.cons (lToR _ (lJoin _ se sb1)) (lEnvToR ε)) (mapComp tlPrfHmac bd) = _ at hb2
              rw [hb2]
              cases evalLegCompRec hmI rfl (legHmQryEval H) litNat bd ts1 (.cons (lJoin _ se sb1) ε) with
              | none => rfl
              | some rb2 =>
                rcases rb2 with ⟨sb2, wb2, ts3⟩
                dsimp only [Option.map, bind, Option.bind]; rw [lLe_toR]
                split
                · cases WorkP.mulTag tg wb2 <;> rfl
                · rw [lEnvNoI_toR]
                  split
                  · rw [← lToR_bumpI]
                    have hb3 := ihb ts1 (.cons (lBumpI 2 _ (lJoin _ se sb1)) ε)
                    change evalCompRecF pqPrfHmacIface H litNat ts1 (.cons (lToR _ (lBumpI 2 _ (lJoin _ se sb1))) (lEnvToR ε)) (mapComp tlPrfHmac bd) = _ at hb3
                    rw [hb3]
                    cases evalLegCompRec hmI rfl (legHmQryEval H) litNat bd ts1 (.cons (lBumpI 2 _ (lJoin _ se sb1)) ε) with
                    | none => rfl
                    | some rb3 =>
                      rcases rb3 with ⟨sb3, wb3, ts4⟩
                      dsimp only [Option.map, bind, Option.bind]; rw [lLeStep_toR]
                      split
                      · cases WorkP.mulTag tg wb3 with
                        | none => rfl
                        | some wt => simp only [lToR_collapseI]
                      · rfl
                  · rfl
  | findM _ l p ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRecF litNat ts0 (lEnvToR ε) (mapExpr l)
                 let (_, wp, ts2) ← evalCompRecF pqPrfHmacIface H litNat ts1 (.cons sl (lEnvToR ε)) (mapComp tlPrfHmac p)
                 let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat p ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR (.opt _) r.1, r.2))
      cases PqAuthRegimeExpr.popTag ts with
      | none => rfl
      | some q =>
        rcases q with ⟨tg, ts0⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [evalExprRec_mapExpr litNat l ts0 ε]
        cases evalLegExprRec litNat l ts0 ε with
        | none => rfl
        | some rl =>
          rcases rl with ⟨⟨ll, sl⟩, wl, ts1⟩
          dsimp only [Option.map, bind, Option.bind]
          have hp := ihp ts1 (.cons sl ε)
          change evalCompRecF pqPrfHmacIface H litNat ts1 (.cons (lToR _ sl) (lEnvToR ε)) (mapComp tlPrfHmac p) = _ at hp
          rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl, hp]
          cases evalLegCompRec hmI rfl (legHmQryEval H) litNat p ts1 (.cons sl ε) with
          | none => rfl
          | some rp => rcases rp with ⟨sp, wp, ts2⟩; dsimp only [Option.map, bind, Option.bind]; cases WorkP.mulTag tg wp <;> rfl
  | anyM _ l p ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRecF litNat ts0 (lEnvToR ε) (mapExpr l)
                 let (_, wp, ts2) ← evalCompRecF pqPrfHmacIface H litNat ts1 (.cons sl (lEnvToR ε)) (mapComp tlPrfHmac p)
                 let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat p ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR .bool r.1, r.2))
      cases PqAuthRegimeExpr.popTag ts with
      | none => rfl
      | some q =>
        rcases q with ⟨tg, ts0⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [evalExprRec_mapExpr litNat l ts0 ε]
        cases evalLegExprRec litNat l ts0 ε with
        | none => rfl
        | some rl =>
          rcases rl with ⟨⟨ll, sl⟩, wl, ts1⟩
          dsimp only [Option.map, bind, Option.bind]
          have hp := ihp ts1 (.cons sl ε)
          change evalCompRecF pqPrfHmacIface H litNat ts1 (.cons (lToR _ sl) (lEnvToR ε)) (mapComp tlPrfHmac p) = _ at hp
          rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl, hp]
          cases evalLegCompRec hmI rfl (legHmQryEval H) litNat p ts1 (.cons sl ε) with
          | none => rfl
          | some rp => rcases rp with ⟨sp, wp, ts2⟩; dsimp only [Option.map, bind, Option.bind]; cases WorkP.mulTag tg wp <;> rfl
  | mapM _ l f ihf =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalExprRecF litNat ts0 (lEnvToR ε) (mapExpr l)
                 let (sf, wf, ts2) ← evalCompRecF pqPrfHmacIface H litNat ts1 (.cons sl (lEnvToR ε)) (mapComp tlPrfHmac f)
                 let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (sf, wf, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat f ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2)).map (fun (r : _ × WorkP × List FuelTag) => (lToR (.list _) r.1, r.2))
      cases PqAuthRegimeExpr.popTag ts with
      | none => rfl
      | some q =>
        rcases q with ⟨tg, ts0⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [evalExprRec_mapExpr litNat l ts0 ε]
        cases evalLegExprRec litNat l ts0 ε with
        | none => rfl
        | some rl =>
          rcases rl with ⟨⟨ll, sl⟩, wl, ts1⟩
          dsimp only [Option.map, bind, Option.bind]
          have hf := ihf ts1 (.cons sl ε)
          change evalCompRecF pqPrfHmacIface H litNat ts1 (.cons (lToR _ sl) (lEnvToR ε)) (mapComp tlPrfHmac f) = _ at hf
          rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl, hf]
          cases evalLegCompRec hmI rfl (legHmQryEval H) litNat f ts1 (.cons sl ε) with
          | none => rfl
          | some rf => rcases rf with ⟨sf, wf, ts2⟩; dsimp only [Option.map, bind, Option.bind]; cases WorkP.mulTag tg wf <;> rfl
  | consumeFirstM _ l p mk ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalExprRecF litNat ts0 (lEnvToR ε) (mapExpr l)
                 let (_, wp, ts2) ← evalCompRecF pqPrfHmacIface H litNat ts1 (.cons sl (lEnvToR ε)) (mapComp tlPrfHmac p)
                 let (sm, wm, ts3) ← evalExprRecF litNat ts2 (.cons sl (lEnvToR ε)) (mapExpr mk)
                 if rLe _ sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
                 else
                   let sj := rJoin _ sl sm
                   let (_, wp2, _) ← evalCompRecF pqPrfHmacIface H litNat ts1 (.cons sj (lEnvToR ε)) (mapComp tlPrfHmac p)
                   let (sm2, wm2, _) ← evalExprRecF litNat ts2 (.cons sj (lEnvToR ε)) (mapExpr mk)
                   if rLe _ sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
                   else none) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat p ts1 (.cons sl ε)
                 let (sm, wm, ts3) ← evalLegExprRec litNat mk ts2 (.cons sl ε)
                 if lLe _ sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
                 else
                   let sj := lJoin _ sl sm
                   let (_, wp2, _) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat p ts1 (.cons sj ε)
                   let (sm2, wm2, _) ← evalLegExprRec litNat mk ts2 (.cons sj ε)
                   if lLe _ sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
                   else none).map (fun (r : _ × WorkP × List FuelTag) => (lToR (.prod .bool (.list _)) r.1, r.2))
      cases PqAuthRegimeExpr.popTag ts with
      | none => rfl
      | some q =>
        rcases q with ⟨tg, ts0⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [evalExprRec_mapExpr litNat l ts0 ε]
        cases evalLegExprRec litNat l ts0 ε with
        | none => rfl
        | some rl =>
          rcases rl with ⟨⟨ll, sl⟩, wl, ts1⟩
          dsimp only [Option.map, bind, Option.bind]
          have hp1 := ihp ts1 (.cons sl ε)
          change evalCompRecF pqPrfHmacIface H litNat ts1 (.cons (lToR _ sl) (lEnvToR ε)) (mapComp tlPrfHmac p) = _ at hp1
          rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl, hp1]
          cases evalLegCompRec hmI rfl (legHmQryEval H) litNat p ts1 (.cons sl ε) with
          | none => rfl
          | some rp1 =>
            rcases rp1 with ⟨sp1, wp1, ts2⟩
            dsimp only [Option.map, bind, Option.bind]
            have hm1 := evalExprRec_mapExpr litNat mk ts2 (.cons sl ε)
            change evalExprRecF litNat ts2 (.cons (lToR _ sl) (lEnvToR ε)) (mapExpr mk) = _ at hm1
            rw [hm1]
            cases evalLegExprRec litNat mk ts2 (.cons sl ε) with
            | none => rfl
            | some rm1 =>
              rcases rm1 with ⟨sm1, wm1, ts3⟩
              dsimp only [Option.map, bind, Option.bind]; rw [lLe_toR]
              split
              · cases WorkP.mulTag tg (wp1.add wm1) <;> rfl
              · rw [← lToR_join]
                have hp2 := ihp ts1 (.cons (lJoin _ sl sm1) ε)
                change evalCompRecF pqPrfHmacIface H litNat ts1 (.cons (lToR _ (lJoin _ sl sm1)) (lEnvToR ε)) (mapComp tlPrfHmac p) = _ at hp2
                rw [hp2]
                cases evalLegCompRec hmI rfl (legHmQryEval H) litNat p ts1 (.cons (lJoin _ sl sm1) ε) with
                | none => rfl
                | some rp2 =>
                  rcases rp2 with ⟨sp2, wp2, ts4⟩
                  dsimp only [Option.map, bind, Option.bind]
                  have hm2 := evalExprRec_mapExpr litNat mk ts2 (.cons (lJoin _ sl sm1) ε)
                  change evalExprRecF litNat ts2 (.cons (lToR _ (lJoin _ sl sm1)) (lEnvToR ε)) (mapExpr mk) = _ at hm2
                  rw [hm2]
                  cases evalLegExprRec litNat mk ts2 (.cons (lJoin _ sl sm1) ε) with
                  | none => rfl
                  | some rm2 =>
                    rcases rm2 with ⟨sm2, wm2, ts5⟩
                    dsimp only [Option.map, bind, Option.bind]; rw [lLe_toR]
                    split
                    · cases WorkP.mulTag tg (wp2.add wm2) <;> rfl
                    · rfl
  | foldM _ l z f ihf =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalExprRecF litNat ts0 (lEnvToR ε) (mapExpr l)
                 let (sz, wz, ts2) ← evalExprRecF litNat ts1 (lEnvToR ε) (mapExpr z)
                 let (sf1, wf1, ts3) ← evalCompRecF pqPrfHmacIface H litNat ts2 (.cons sl (.cons sz (lEnvToR ε))) (mapComp tlPrfHmac f)
                 if rLe _ sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
                 else
                   let inv0 := rJoin _ sz sf1
                   let (sf2, wf2, _) ← evalCompRecF pqPrfHmacIface H litNat ts2 (.cons sl (.cons inv0 (lEnvToR ε))) (mapComp tlPrfHmac f)
                   if rLe _ sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
                   else if rEnvNoI (REnv.cons sl (lEnvToR ε)) then
                     let invI := rBumpI 2 _ inv0
                     let (sf3, wf3, _) ← evalCompRecF pqPrfHmacIface H litNat ts2 (.cons sl (.cons invI (lEnvToR ε))) (mapComp tlPrfHmac f)
                     if rLeStep _ sf3 invI then
                       let wt ← WorkP.mulTag tg wf3; some (rCollapseI tg _ invI, (wl.add wz).add wt, ts3)
                     else none
                   else none) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (sz, wz, ts2) ← evalLegExprRec litNat z ts1 ε
                 let (sf1, wf1, ts3) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat f ts2 (.cons sl (.cons sz ε))
                 if lLe _ sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
                 else
                   let inv0 := lJoin _ sz sf1
                   let (sf2, wf2, _) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat f ts2 (.cons sl (.cons inv0 ε))
                   if lLe _ sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
                   else if lEnvNoI (.cons sl ε) then
                     let invI := lBumpI 2 _ inv0
                     let (sf3, wf3, _) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat f ts2 (.cons sl (.cons invI ε))
                     if lLeStep _ sf3 invI then
                       let wt ← WorkP.mulTag tg wf3; some (lCollapseI tg _ invI, (wl.add wz).add wt, ts3)
                     else none
                   else none).map (fun (r : _ × WorkP × List FuelTag) => (lToR _ r.1, r.2))
      cases PqAuthRegimeExpr.popTag ts with
      | none => rfl
      | some p =>
        rcases p with ⟨tg, ts0⟩
        dsimp only [Option.map, bind, Option.bind]
        rw [evalExprRec_mapExpr litNat l ts0 ε]
        cases evalLegExprRec litNat l ts0 ε with
        | none => rfl
        | some rl =>
          rcases rl with ⟨⟨ll, sl⟩, wl, ts1⟩
          dsimp only [Option.map, bind, Option.bind]
          rw [evalExprRec_mapExpr litNat z ts1 ε]
          cases evalLegExprRec litNat z ts1 ε with
          | none => rfl
          | some rz =>
            rcases rz with ⟨sz, wz, ts2⟩
            dsimp only [Option.map, bind, Option.bind]
            have hf1 := ihf ts2 (.cons sl (.cons sz ε))
            change evalCompRecF pqPrfHmacIface H litNat ts2 (.cons (lToR _ sl) (.cons (lToR _ sz) (lEnvToR ε))) (mapComp tlPrfHmac f) = _ at hf1
            rw [show lToR (.list _) (ll, sl) = (ll, lToR _ sl) from rfl, hf1]
            cases evalLegCompRec hmI rfl (legHmQryEval H) litNat f ts2 (.cons sl (.cons sz ε)) with
            | none => rfl
            | some rf1 =>
              rcases rf1 with ⟨sf1, wf1, ts3⟩
              dsimp only [Option.map, bind, Option.bind]; rw [lLe_toR]
              split
              · cases WorkP.mulTag tg wf1 <;> rfl
              · rw [← lToR_join]
                have hf2 := ihf ts2 (.cons sl (.cons (lJoin _ sz sf1) ε))
                change evalCompRecF pqPrfHmacIface H litNat ts2 (.cons (lToR _ sl) (.cons (lToR _ (lJoin _ sz sf1)) (lEnvToR ε))) (mapComp tlPrfHmac f) = _ at hf2
                rw [hf2]
                cases evalLegCompRec hmI rfl (legHmQryEval H) litNat f ts2 (.cons sl (.cons (lJoin _ sz sf1) ε)) with
                | none => rfl
                | some rf2 =>
                  rcases rf2 with ⟨sf2, wf2, ts4⟩
                  dsimp only [Option.map, bind, Option.bind]; rw [lLe_toR]
                  split
                  · cases WorkP.mulTag tg wf2 <;> rfl
                  · have hnoI : rEnvNoI (REnv.cons (lToR _ sl) (lEnvToR ε)) = lEnvNoI (.cons sl ε) :=
                      lEnvNoI_toR (.cons sl ε)
                    rw [hnoI]
                    split
                    · rw [← lToR_bumpI]
                      have hf3 := ihf ts2 (.cons sl (.cons (lBumpI 2 _ (lJoin _ sz sf1)) ε))
                      change evalCompRecF pqPrfHmacIface H litNat ts2 (.cons (lToR _ sl) (.cons (lToR _ (lBumpI 2 _ (lJoin _ sz sf1))) (lEnvToR ε))) (mapComp tlPrfHmac f) = _ at hf3
                      rw [hf3]
                      cases evalLegCompRec hmI rfl (legHmQryEval H) litNat f ts2 (.cons sl (.cons (lBumpI 2 _ (lJoin _ sz sf1)) ε)) with
                      | none => rfl
                      | some rf3 =>
                        rcases rf3 with ⟨sf3, wf3, ts5⟩
                        dsimp only [Option.map, bind, Option.bind]; rw [lLeStep_toR]
                        split
                        · cases WorkP.mulTag tg wf3 with
                          | none => rfl
                          | some wt => simp only [lToR_collapseI]
                        · rfl
                    · rfl

private theorem evalCompR_mapComp_tlPrfHmac (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval) (litNat : Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps hmI Γ t) (ts : List FuelTag) (ε : LEnv Γ) :
    evalCompR pqPrfHmacIface H litNat ts (lEnvToR ε) (mapComp tlPrfHmac c) =
      (evalLegCompRec hmI rfl (legHmQryEval H) litNat c ts ε).map (fun (r : _ × WorkP × List FuelTag) => (lToR t r.1, r.2)) :=
  (evalCompR_eq_rec _ _ _ _ _ _).trans (evalCompRec_mapComp_tlPrfHmac H hSmp litNat c ts ε)

private theorem evalLegCompRec_liftPrimComp (H : RIfHooks pqPrfHmacIface) (litNat : Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps primI Γ t) (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegCompRec hmI rfl (legHmQryEval H) litNat
        (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c) ts ε =
      evalLegCompRec primI rfl (legPrimQryEval H) litNat c ts ε := by
  induction c generalizing ts with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind c k ihc ihk =>
      change (do let (sc, wc, ts1) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp c) ts ε
                 let (sk, wk, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp k) ts1 (.cons sc ε)
                 some (sk, wc.add wk, ts2)) =
             (do let (sc, wc, ts1) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat c ts ε
                 let (sk, wk, ts2) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat k ts1 (.cons sc ε)
                 some (sk, wc.add wk, ts2))
      simp only [ihc, ihk]
  | ite b c d ihc ihd =>
      change (do let (sb, wb, ts1) ← evalLegExprRec litNat b ts ε
                 let (sc, wc, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp c) ts1 ε
                 let (sd, wd, ts3) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp d) ts2 ε
                 match sb with
                 | BoolAbs.bot => some (lBot _, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
                 | BoolAbs.ff => some (sd, wb.add wd, ts3)
                 | BoolAbs.top => some (lJoin _ sc sd, wb.add (wc.join wd), ts3)) =
             (do let (sb, wb, ts1) ← evalLegExprRec litNat b ts ε
                 let (sc, wc, ts2) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat c ts1 ε
                 let (sd, wd, ts3) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat d ts2 ε
                 match sb with
                 | BoolAbs.bot => some (lBot _, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
                 | BoolAbs.ff => some (sd, wb.add wd, ts3)
                 | BoolAbs.top => some (lJoin _ sc sd, wb.add (wc.join wd), ts3))
      simp only [ihc, ihd]
  | caseOpt e n s ihn ihs =>
      change (do let ((tg, ae), we, ts1) ← evalLegExprRec litNat e ts ε
                 let (sn, wn, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp n) ts1 ε
                 let (ss, ws, ts3) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp s) ts2 (.cons ae ε)
                 match tg with
                 | .bot => some (lBot _, we, ts3) | .none => some (sn, we.add wn, ts3)
                 | .some => some (ss, we.add ws, ts3) | .any => some (lJoin _ sn ss, we.add (wn.join ws), ts3)) =
             (do let ((tg, ae), we, ts1) ← evalLegExprRec litNat e ts ε
                 let (sn, wn, ts2) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat n ts1 ε
                 let (ss, ws, ts3) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat s ts2 (.cons ae ε)
                 match tg with
                 | .bot => some (lBot _, we, ts3) | .none => some (sn, we.add wn, ts3)
                 | .some => some (ss, we.add ws, ts3) | .any => some (lJoin _ sn ss, we.add (wn.join ws), ts3))
      simp only [ihn, ihs]
  | caseSum e l r ihl ihr =>
      change (do let ((tg, al, ar), we, ts1) ← evalLegExprRec litNat e ts ε
                 let (sl, wl, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp l) ts1 (.cons al ε)
                 let (sr, wr, ts3) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp r) ts2 (.cons ar ε)
                 match tg with
                 | .bot => some (lBot _, we, ts3) | .inl => some (sl, we.add wl, ts3)
                 | .inr => some (sr, we.add wr, ts3) | .any => some (lJoin _ sl sr, we.add (wl.join wr), ts3)) =
             (do let ((tg, al, ar), we, ts1) ← evalLegExprRec litNat e ts ε
                 let (sl, wl, ts2) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat l ts1 (.cons al ε)
                 let (sr, wr, ts3) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat r ts2 (.cons ar ε)
                 match tg with
                 | .bot => some (lBot _, we, ts3) | .inl => some (sl, we.add wl, ts3)
                 | .inr => some (sr, we.add wr, ts3) | .any => some (lJoin _ sl sr, we.add (wl.join wr), ts3))
      simp only [ihl, ihr]
  | iter _ e bd ihb =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let (se, we, ts1) ← evalLegExprRec litNat e ts0 ε
                 let (sb1, wb1, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp bd) ts1 (.cons se ε)
                 if lLe _ sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
                 else
                   let inv0 := lJoin _ se sb1
                   let (sb2, wb2, _) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp bd) ts1 (.cons inv0 ε)
                   if lLe _ sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
                   else if lEnvNoI ε then
                     let invI := lBumpI 2 _ inv0
                     let (sb3, wb3, _) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp bd) ts1 (.cons invI ε)
                     if lLeStep _ sb3 invI then
                       let wt ← WorkP.mulTag tg wb3; some (lCollapseI tg _ invI, we.add wt, ts2)
                     else none
                   else none) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let (se, we, ts1) ← evalLegExprRec litNat e ts0 ε
                 let (sb1, wb1, ts2) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat bd ts1 (.cons se ε)
                 if lLe _ sb1 se then let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
                 else
                   let inv0 := lJoin _ se sb1
                   let (sb2, wb2, _) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat bd ts1 (.cons inv0 ε)
                   if lLe _ sb2 inv0 then let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
                   else if lEnvNoI ε then
                     let invI := lBumpI 2 _ inv0
                     let (sb3, wb3, _) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat bd ts1 (.cons invI ε)
                     if lLeStep _ sb3 invI then
                       let wt ← WorkP.mulTag tg wb3; some (lCollapseI tg _ invI, we.add wt, ts2)
                     else none
                   else none)
      simp only [ihb]
  | findM _ l p ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp p) ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat p ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some ((OptTag.any, sl), wl.add wt, ts2))
      simp only [ihp]
  | anyM _ l p ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp p) ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat p ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wp; some (BoolAbs.top, wl.add wt, ts2))
      simp only [ihp]
  | mapM _ l f ihf =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (sf, wf, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp f) ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2)) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (sf, wf, ts2) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat f ts1 (.cons sl ε)
                 let wt ← WorkP.mulTag tg wf; some ((ll, sf), wl.add wt, ts2))
      simp only [ihf]
  | consumeFirstM _ l p mk ihp =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp p) ts1 (.cons sl ε)
                 let (sm, wm, ts3) ← evalLegExprRec litNat mk ts2 (.cons sl ε)
                 if lLe _ sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
                 else
                   let sj := lJoin _ sl sm
                   let (_, wp2, _) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp p) ts1 (.cons sj ε)
                   let (sm2, wm2, _) ← evalLegExprRec litNat mk ts2 (.cons sj ε)
                   if lLe _ sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
                   else none) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((ll, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (_, wp, ts2) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat p ts1 (.cons sl ε)
                 let (sm, wm, ts3) ← evalLegExprRec litNat mk ts2 (.cons sl ε)
                 if lLe _ sm sl then let wt ← WorkP.mulTag tg (wp.add wm); some ((BoolAbs.top, (ll, sl)), wl.add wt, ts3)
                 else
                   let sj := lJoin _ sl sm
                   let (_, wp2, _) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat p ts1 (.cons sj ε)
                   let (sm2, wm2, _) ← evalLegExprRec litNat mk ts2 (.cons sj ε)
                   if lLe _ sm2 sj then let wt ← WorkP.mulTag tg (wp2.add wm2); some ((BoolAbs.top, (ll, sj)), wl.add wt, ts3)
                   else none)
      simp only [ihp]
  | foldM _ l z f ihf =>
      change (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (sz, wz, ts2) ← evalLegExprRec litNat z ts1 ε
                 let (sf1, wf1, ts3) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp f) ts2 (.cons sl (.cons sz ε))
                 if lLe _ sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
                 else
                   let inv0 := lJoin _ sz sf1
                   let (sf2, wf2, _) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp f) ts2 (.cons sl (.cons inv0 ε))
                   if lLe _ sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
                   else if lEnvNoI (.cons sl ε) then
                     let invI := lBumpI 2 _ inv0
                     let (sf3, wf3, _) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat (liftPrimComp f) ts2 (.cons sl (.cons invI ε))
                     if lLeStep _ sf3 invI then
                       let wt ← WorkP.mulTag tg wf3; some (lCollapseI tg _ invI, (wl.add wz).add wt, ts3)
                     else none
                   else none) =
             (do let (tg, ts0) ← PqAuthRegimeExpr.popTag ts
                 let ((_, sl), wl, ts1) ← evalLegExprRec litNat l ts0 ε
                 let (sz, wz, ts2) ← evalLegExprRec litNat z ts1 ε
                 let (sf1, wf1, ts3) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat f ts2 (.cons sl (.cons sz ε))
                 if lLe _ sf1 sz then let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
                 else
                   let inv0 := lJoin _ sz sf1
                   let (sf2, wf2, _) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat f ts2 (.cons sl (.cons inv0 ε))
                   if lLe _ sf2 inv0 then let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
                   else if lEnvNoI (.cons sl ε) then
                     let invI := lBumpI 2 _ inv0
                     let (sf3, wf3, _) ← evalLegCompRec primI rfl (legPrimQryEval H) litNat f ts2 (.cons sl (.cons invI ε))
                     if lLeStep _ sf3 invI then
                       let wt ← WorkP.mulTag tg wf3; some (lCollapseI tg _ invI, (wl.add wz).add wt, ts3)
                     else none
                   else none)
      simp only [ihf]

private theorem evalLegCompRec_bind (H : RIfHooks pqPrfHmacIface) (litNat : Bool)
    {Γ : List PT} {a b : PT} (c : Comp pqxdhOps hmI Γ a) (k : Comp pqxdhOps hmI (a :: Γ) b)
    (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegCompRec hmI rfl (legHmQryEval H) litNat (.bind c k) ts ε =
      (do let (sc, wc, ts1) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat c ts ε
          let (sk, wk, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat k ts1 (.cons sc ε)
          some (sk, wc.add wk, ts2)) := rfl

private theorem evalLegCompRec_ite (H : RIfHooks pqPrfHmacIface) (litNat : Bool)
    {Γ : List PT} {t : PT} (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps hmI Γ t)
    (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegCompRec hmI rfl (legHmQryEval H) litNat (.ite b c d) ts ε =
      (do let (sb, wb, ts1) ← evalLegExprRec litNat b ts ε
          let (sc, wc, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat c ts1 ε
          let (sd, wd, ts3) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat d ts2 ε
          match sb with
          | BoolAbs.bot => some (lBot t, wb, ts3) | BoolAbs.tt => some (sc, wb.add wc, ts3)
          | BoolAbs.ff => some (sd, wb.add wd, ts3)
          | BoolAbs.top => some (lJoin t sc sd, wb.add (wc.join wd), ts3)) := rfl

private theorem evalLegCompRec_caseOpt (H : RIfHooks pqPrfHmacIface) (litNat : Bool)
    {Γ : List PT} {a t : PT} (e : Expr pqxdhOps Γ (.opt a))
    (n : Comp pqxdhOps hmI Γ t) (s : Comp pqxdhOps hmI (a :: Γ) t)
    (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegCompRec hmI rfl (legHmQryEval H) litNat (.caseOpt e n s) ts ε =
      (do let ((tg, ae), we, ts1) ← evalLegExprRec litNat e ts ε
          let (sn, wn, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat n ts1 ε
          let (ss, ws, ts3) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat s ts2 (.cons ae ε)
          match tg with
          | .bot => some (lBot t, we, ts3) | .none => some (sn, we.add wn, ts3)
          | .some => some (ss, we.add ws, ts3)
          | .any => some (lJoin t sn ss, we.add (wn.join ws), ts3)) := rfl

private theorem evalLegCompRec_caseSum (H : RIfHooks pqPrfHmacIface) (litNat : Bool)
    {Γ : List PT} {a b t : PT} (e : Expr pqxdhOps Γ (.sum a b))
    (l : Comp pqxdhOps hmI (a :: Γ) t) (r : Comp pqxdhOps hmI (b :: Γ) t)
    (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegCompRec hmI rfl (legHmQryEval H) litNat (.caseSum e l r) ts ε =
      (do let ((tg, al, ar), we, ts1) ← evalLegExprRec litNat e ts ε
          let (sl, wl, ts2) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat l ts1 (.cons al ε)
          let (sr, wr, ts3) ← evalLegCompRec hmI rfl (legHmQryEval H) litNat r ts2 (.cons ar ε)
          match tg with
          | .bot => some (lBot t, we, ts3) | .inl => some (sl, we.add wl, ts3)
          | .inr => some (sr, we.add wr, ts3)
          | .any => some (lJoin t sl sr, we.add (wl.join wr), ts3)) := rfl

-- Ultra-fast primitive evaluators (zero `ite`/`dite`/`Decidable`/`HAdd`/`OfNat`/`Option.bind`/`Prod.casesOn`/`Eq.ndrec`, O(1) GMP `Nat.ble`/`Nat.beq`)
private def fLe (a b : ℕ) : Bool := Nat.ble a b

private theorem fLe_iff (a b : ℕ) : fLe a b = true ↔ a ≤ b := by
  simp only [fLe, Nat.ble_eq]

private def fMax (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => b | false => a

private def fMin (a b : ℕ) : ℕ :=
  match Nat.ble a b with | true => a | false => b

private theorem fMax_eq (a b : ℕ) : fMax a b = max a b := by
  unfold fMax; by_cases h : a ≤ b
  · have ht : Nat.ble a b = true := Nat.ble_eq.mpr h
    rw [ht]; exact (Nat.max_eq_right h).symm
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h
    rw [hf]; exact (Nat.max_eq_left (Nat.le_of_not_ge h)).symm

private theorem fMin_eq (a b : ℕ) : fMin a b = min a b := by
  unfold fMin; by_cases h : a ≤ b
  · have ht : Nat.ble a b = true := Nat.ble_eq.mpr h
    rw [ht]; exact (Nat.min_eq_left h).symm
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b; rfl; exact absurd (Nat.ble_eq.mp hb) h
    rw [hf]; exact (Nat.min_eq_right (Nat.le_of_not_ge h)).symm

private def fLinAdd (a b : LinB) : LinB := ⟨Nat.add a.c b.c, Nat.add a.aM b.aM⟩
private theorem fLinAdd_eq (a b : LinB) : fLinAdd a b = a.add b := rfl

private def fNatAdd (a b : NatB) : NatB := ⟨Nat.add a.c b.c, Nat.add a.aI b.aI, Nat.add a.aN b.aN⟩
private theorem fNatAdd_eq (a b : NatB) : fNatAdd a b = a.add b := rfl

private def fNatSmul (k : ℕ) (a : NatB) : NatB := ⟨Nat.mul k a.c, Nat.mul k a.aI, Nat.mul k a.aN⟩
private theorem fNatSmul_eq (k : ℕ) (a : NatB) : fNatSmul k a = a.smul k := rfl

private def fWorkAdd (a b : WorkP) : WorkP :=
  ⟨Nat.add a.c0 b.c0, Nat.add a.cM b.cM, Nat.add a.cOn b.cOn, Nat.add a.cOnM b.cOnM,
   Nat.add a.cOn2 b.cOn2, Nat.add a.cRo b.cRo, Nat.add a.cRoM b.cRoM, Nat.add a.cCap b.cCap,
   Nat.add a.cCapM b.cCapM⟩
private theorem fWorkAdd_eq (a b : WorkP) : fWorkAdd a b = a.add b := rfl

private def fWorkSmul (k : ℕ) (a : WorkP) : WorkP :=
  ⟨Nat.mul k a.c0, Nat.mul k a.cM, Nat.mul k a.cOn, Nat.mul k a.cOnM,
   Nat.mul k a.cOn2, Nat.mul k a.cRo, Nat.mul k a.cRoM, Nat.mul k a.cCap, Nat.mul k a.cCapM⟩
private theorem fWorkSmul_eq (k : ℕ) (a : WorkP) : fWorkSmul k a = a.smul k := rfl

private def fLinJoinCond (a b : LinB) : Bool :=
  match Nat.beq a.aM 0 with
  | true => Nat.ble (Nat.add b.c (Nat.mul 1048576 b.aM)) a.c
  | false => false

private def fLinJoin (a b : LinB) : LinB :=
  match fLinJoinCond a b with
  | true => a
  | false =>
      match fLinJoinCond b a with
      | true => b
      | false => ⟨fMax a.c b.c, fMax a.aM b.aM⟩

private theorem beq0_iff (a : ℕ) : (Nat.beq a 0 = true) ↔ a = 0 := Nat.beq_eq.to_iff
private theorem fLe_raw (a b : ℕ) : (Nat.ble a b = true) ↔ a ≤ b := Nat.ble_eq.to_iff
private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem matchBool_eq_if {α : Type} (c : Bool) (t e : α) :
    (match c with | true => t | false => e) = (if c = true then t else e) := by cases c <;> rfl
private theorem matchBool_and (a b : Bool) : (match a with | true => b | false => false) = (a && b) := by
  cases a <;> rfl
private theorem matchBool_and_true (a b : Bool) :
    ((match a with | true => b | false => false) = true) ↔ (a = true ∧ b = true) := by cases a <;> simp
private theorem matchBool_or_true (a b : Bool) :
    ((match a with | true => true | false => b) = true) ↔ (a = true ∨ b = true) := by cases a <;> simp

private theorem fLinJoinCond_eq (a b : LinB) :
    fLinJoinCond a b = decide (a.aM = 0 ∧ b.c + b.aM * 2 ^ 20 ≤ a.c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinJoinCond, matchBool_and_true, beq0_iff, fLe_raw, nat_add_eq, nat_mul_eq,
    Nat.mul_comm 1048576 b.aM, decide_eq_true_eq, show (2 : ℕ) ^ 20 = 1048576 from rfl]

private theorem fLinJoin_eq (a b : LinB) : fLinJoin a b = a.join b := by
  unfold fLinJoin LinB.join
  rw [fLinJoinCond_eq, fLinJoinCond_eq, fMax_eq, fMax_eq]
  by_cases h1 : a.aM = 0 ∧ b.c + b.aM * 2 ^ 20 ≤ a.c
  · rw [decide_eq_true h1]; exact (ite_eq_left_iff.mpr fun hc => absurd h1 hc).symm
  · rw [decide_eq_false h1]
    refine Eq.trans ?_ (ite_eq_right_iff.mpr fun hc => absurd hc h1).symm
    by_cases h2 : b.aM = 0 ∧ a.c + a.aM * 2 ^ 20 ≤ b.c
    · rw [decide_eq_true h2]; exact (ite_eq_left_iff.mpr fun hc => absurd h2 hc).symm
    · rw [decide_eq_false h2]; exact (ite_eq_right_iff.mpr fun hc => absurd hc h2).symm

private def fLinLe (a b : LinB) : Bool :=
  match Nat.ble a.c b.c with
  | true => Nat.ble a.aM b.aM
  | false => false

private theorem fLinLe_eq (a b : LinB) : fLinLe a b = a.le b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinLe, LinB.le, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq]

private def fLinPick (a b : LinB) : LinB :=
  match Nat.ble (Nat.add a.aM 1) b.aM with
  | true => a
  | false =>
      match Nat.ble (Nat.add b.aM 1) a.aM with
      | true => b
      | false =>
          match Nat.ble a.c b.c with
          | true => a
          | false => b

private theorem fLinPick_eq (a b : LinB) : fLinPick a b = a.pick b := by
  unfold fLinPick LinB.pick
  simp only [matchBool_eq_if, fLe_raw, nat_add_eq]
  split_ifs <;> first | rfl | omega

private def fLinFitsOk (b : LinB) : Bool :=
  match Nat.ble b.c 16777216 with
  | true => Nat.ble b.aM 16
  | false => false

private theorem fLinFitsOk_eq (b : LinB) : fLinFitsOk b = b.fitsOk := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinFitsOk, LinB.fitsOk, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq,
    show (2 : ℕ) ^ 24 = 16777216 from rfl]

private def fNatJoin (a b : NatB) : NatB := ⟨fMax a.c b.c, fMax a.aI b.aI, fMax a.aN b.aN⟩

private theorem fNatJoin_eq (a b : NatB) : fNatJoin a b = a.join b := by
  unfold fNatJoin NatB.join; simp only [fMax_eq]

private def fNatLe (a b : NatB) : Bool :=
  match Nat.ble a.c b.c with
  | true =>
      match Nat.ble a.aI b.aI with
      | true => Nat.ble a.aN b.aN
      | false => false
  | false => false

private theorem fNatLe_eq (a b : NatB) : fNatLe a b = a.le b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatLe, NatB.le, matchBool_and_true, Bool.and_eq_true, fLe_raw, decide_eq_true_eq, and_assoc]

private def fNatLeStep (a b : NatB) : Bool :=
  match Nat.ble a.c (Nat.add b.c b.aI) with
  | true =>
      match Nat.ble a.aI b.aI with
      | true => Nat.ble a.aN b.aN
      | false => false
  | false => false

private theorem fNatLeStep_eq (a b : NatB) : fNatLeStep a b = a.leStep b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatLeStep, NatB.leStep, matchBool_and_true, Bool.and_eq_true, fLe_raw, nat_add_eq,
    decide_eq_true_eq, and_assoc]

private def fNatBumpDiff (s a : NatB) : NatB :=
  match fNatLe s a with
  | true => a
  | false => ⟨a.c, Nat.add a.aI (fMin 2 (fMax 1 (Nat.sub s.c a.c))), a.aN⟩

private theorem fNatBumpDiff_eq (s a : NatB) : fNatBumpDiff s a = NatB.bumpDiff s a := by
  unfold fNatBumpDiff NatB.bumpDiff NatB.bumpI
  rw [fNatLe_eq, fMin_eq, fMax_eq]
  cases s.le a <;> rfl

private def fNatFitsOk (b : NatB) : Bool :=
  match (match Nat.beq b.aI 0 with
    | true => match Nat.beq b.aN 0 with
      | true => Nat.ble (Nat.add b.c 1) 18446744073709551616
      | false => false
    | false => false) with
  | true => true
  | false =>
      match Nat.ble b.c 8589934592 with
      | true =>
          match Nat.ble b.aI 5000 with
          | true => Nat.ble b.aN 10000
          | false => false
      | false => false

private theorem fNatFitsOk_eq (b : NatB) : fNatFitsOk b = b.fitsOk := by
  apply Bool.eq_iff_iff.mpr
  simp only [fNatFitsOk, NatB.fitsOk, matchBool_or_true, matchBool_and_true, Bool.or_eq_true,
    Bool.and_eq_true, beq0_iff, fLe_raw, nat_add_eq, decide_eq_true_eq,
    show (2 : ℕ) ^ 64 = 18446744073709551616 from rfl,
    show (2 : ℕ) ^ 33 = 8589934592 from rfl]
  omega

private def fWorkJoin (a b : WorkP) : WorkP :=
  ⟨fMax a.c0 b.c0, fMax a.cM b.cM, fMax a.cOn b.cOn, fMax a.cOnM b.cOnM, fMax a.cOn2 b.cOn2,
   fMax a.cRo b.cRo, fMax a.cRoM b.cRoM, fMax a.cCap b.cCap, fMax a.cCapM b.cCapM⟩

private theorem fWorkJoin_eq (a b : WorkP) : fWorkJoin a b = a.join b := by
  unfold fWorkJoin WorkP.join; simp only [fMax_eq]

private def fWorkMulTag : FuelTag → WorkP → Option WorkP
  | .const k, p => some (fWorkSmul k p)
  | .kOn m c, p =>
      match Nat.beq p.cOnM 0 with
      | false => none
      | true => match Nat.beq p.cOn2 0 with
        | false => none
        | true => match Nat.beq p.cRo 0 with
          | false => none
          | true => match Nat.beq p.cRoM 0 with
            | false => none
            | true => match Nat.beq p.cCap 0 with
              | false => none
              | true => match Nat.beq p.cCapM 0 with
                | false => none
                | true =>
                    some (fWorkAdd (fWorkSmul c p) ⟨0, 0, Nat.mul m p.c0, Nat.mul m p.cM, Nat.mul m p.cOn, 0, 0, 0, 0⟩)
  | .kRo m c, p =>
      match Nat.beq p.cOn 0 with
      | false => none
      | true => match Nat.beq p.cOnM 0 with
        | false => none
        | true => match Nat.beq p.cOn2 0 with
          | false => none
          | true => match Nat.beq p.cRo 0 with
            | false => none
            | true => match Nat.beq p.cRoM 0 with
              | false => none
              | true => match Nat.beq p.cCap 0 with
                | false => none
                | true => match Nat.beq p.cCapM 0 with
                  | false => none
                  | true =>
                      some (fWorkAdd (fWorkSmul c p) ⟨0, 0, 0, 0, 0, Nat.mul m p.c0, Nat.mul m p.cM, 0, 0⟩)
  | .kCap, p =>
      match Nat.beq p.cOn 0 with
      | false => none
      | true => match Nat.beq p.cOnM 0 with
        | false => none
        | true => match Nat.beq p.cOn2 0 with
          | false => none
          | true => match Nat.beq p.cRo 0 with
            | false => none
            | true => match Nat.beq p.cRoM 0 with
              | false => none
              | true => match Nat.beq p.cCap 0 with
                | false => none
                | true => match Nat.beq p.cCapM 0 with
                  | false => none
                  | true => some ⟨0, 0, 0, 0, 0, 0, 0, p.c0, p.cM⟩

private theorem matchBool_none {α : Type} (c : Bool) (t : Option α) :
    (match c with | false => none | true => t) = (if c = true then t else none) := by cases c <;> rfl

private theorem fWorkMulTag_eq (tg : FuelTag) (p : WorkP) : fWorkMulTag tg p = WorkP.mulTag tg p := by
  cases tg with
  | const k => rfl
  | kOn m c | kRo m c =>
      unfold fWorkMulTag WorkP.mulTag
      simp only [matchBool_none, beq0_iff, fWorkAdd_eq, fWorkSmul_eq]
      split_ifs <;> first | rfl | (exfalso; simp_all)
  | kCap =>
      unfold fWorkMulTag WorkP.mulTag
      simp only [matchBool_none, beq0_iff]
      split_ifs <;> first | rfl | (exfalso; simp_all)

private def fPbIo (s : LinB) : LinB :=
  ⟨Nat.add (Nat.div (Nat.add s.c 62) 32) 1, Nat.div (Nat.add s.aM 31) 32⟩

private noncomputable def fLegOpEval :
    (o : pqxdhOps.Op) → LShp (pqxdhOps.dom o) → Option (LShp (pqxdhOps.cod o) × WorkP)
  | .inl (.lit w v), _ =>
      let n := v.length
      match Nat.ble n 36 with
      | false => none
      | true => match Nat.ble n 16777216 with
        | false => none
        | true =>
            let ib := fPbIo ⟨n, 0⟩
            match fLinFitsOk ib with
            | false => none
            | true =>
                some (⟨n, 0⟩, ⟨Nat.add (Nat.mul 1377 (Nat.add w.val n)) (Nat.mul 1377 (Nat.add 1 ib.c)),
                  Nat.mul 1377 ib.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.cat _ _), (a, b) =>
      let s' := fLinAdd a b
      match fLinFitsOk s' with
      | false => none
      | true =>
          let ia1 := fPbIo a; let ia2 := fPbIo b; let ib := fPbIo s'
          match fLinFitsOk ⟨Nat.add (Nat.add 1 ia1.c) ia2.c, Nat.add ia1.aM ia2.aM⟩ with
          | false => none
          | true => match fLinFitsOk ib with
            | false => none
            | true => some (s', ⟨Nat.add (Nat.mul 38 s'.c) 66, Nat.mul 38 s'.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.cons _ _), a =>
      let s' : LinB := ⟨Nat.add a.c 1, a.aM⟩
      match fLinFitsOk s' with
      | false => none
      | true => match fLinFitsOk (fPbIo a) with
        | false => none
        | true => match fLinFitsOk (fPbIo s') with
          | false => none
          | true => some (s', ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.widen _ _), a =>
      match fLinFitsOk a with
      | false => none
      | true => match fLinFitsOk (fPbIo a) with
        | false => none
        | true => some (a, ⟨6, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.takeK _ k), a =>
      let s' : LinB := ⟨k.val, 0⟩
      match fLinFitsOk s' with
      | false => none
      | true => match fLinFitsOk (fPbIo a) with
        | false => none
        | true => match fLinFitsOk (fPbIo s') with
          | false => none
          | true => some (s', ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.take w), (_, a) =>
      match fLinFitsOk a with
      | false => none
      | true =>
          let ia0 := fPbIo a; let ia : LinB := ⟨Nat.add 2 ia0.c, ia0.aM⟩
          match fLinFitsOk ia with
          | false => none
          | true => match fLinFitsOk ia0 with
            | false => none
            | true =>
                some (a, ⟨Nat.add (Nat.mul 1377 (Nat.add w.val 1)) (Nat.mul 1377 (Nat.add ia.c ia0.c)),
                  Nat.mul 1377 (Nat.add ia.aM ia0.aM), 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.drop _), (_, a) =>
      match fLinFitsOk a with
      | false => none
      | true =>
          let ia0 := fPbIo a
          match fLinFitsOk ⟨Nat.add 2 ia0.c, ia0.aM⟩ with
          | false => none
          | true => match fLinFitsOk ia0 with
            | false => none
            | true => some (a, ⟨Nat.add (Nat.mul 38 a.c) 66, Nat.mul 38 a.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.len _), a =>
      let s' : NatB := ⟨Nat.add a.c (Nat.mul 1048576 a.aM), 0, 0⟩
      match fNatFitsOk s' with
      | false => none
      | true => match fLinFitsOk (fPbIo a) with
        | false => none
        | true => some (s', ⟨13, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl (.eq _ _), (a, b) =>
      let ia1 := fPbIo a; let ia2 := fPbIo b
      match fLinFitsOk ⟨Nat.add (Nat.add 1 ia1.c) ia2.c, Nat.add ia1.aM ia2.aM⟩ with
      | false => none
      | true =>
          let p := fLinPick a b
          some (BoolAbs.top, ⟨Nat.mul 139 (Nat.add (Nat.div p.c 64) 2), Nat.mul 3 p.aM, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inl .varint, _ => some (⟨193, 0⟩, ⟨26163, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr (.lit _), _ => some ((), ⟨4131, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .ofNat, _ => some ((), ⟨16, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .toNat, _ => some (⟨4294967295, 0, 0⟩, ⟨46818, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | .inr .eq, _ => some (BoolAbs.top, ⟨6885, 0, 0, 0, 0, 0, 0, 0, 0⟩)

private theorem optGuard2 {α : Type} (b1 b2 : Bool) (v : α) :
    (match b1 with | false => none | true => match b2 with | false => none | true => some v) =
    (if b1 = true then if b2 = true then some v else none else none) := by
  cases b1 <;> cases b2 <;> rfl

private theorem optGuard3 {α : Type} (b1 b2 b3 : Bool) (v : α) :
    (match b1 with | false => none | true => match b2 with | false => none | true => match b3 with | false => none | true => some v) =
    (if b1 = true then if (b2 && b3) = true then some v else none else none) := by
  cases b1 <;> cases b2 <;> cases b3 <;> rfl

private theorem fLegOpEval_eq (o : pqxdhOps.Op) (a : LShp (pqxdhOps.dom o)) :
    fLegOpEval o a = legOpEval o a := by
  have hFit1 : LinB.fitsOk ⟨1, 0⟩ = true := by rw [← fLinFitsOk_eq]; rfl
  rcases o with o | o
  · cases o with
    | lit w v =>
        dsimp only [fLegOpEval, legOpEval, PqAuthRegimeDomain.pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthExtraOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqLitK, LinB.const, WorkP.lin,
          pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
          bind, Option.bind, Bool.or_false]
        have h0 : fPbIo ⟨v.length, 0⟩ = ⟨(v.length + 62) / 32 + 1, 0⟩ := by
          unfold fPbIo; simp [nat_div_eq]
        have h1 : Nat.ble v.length 36 = decide (v.length ≤ 36) := by
          apply Bool.eq_iff_iff.mpr; simp only [Nat.ble_eq, decide_eq_true_eq]
        have h2 : Nat.ble v.length 16777216 = LinB.fitsOk ⟨v.length, 0⟩ := by
          rw [← fLinFitsOk_eq]; unfold fLinFitsOk
          cases Nat.ble v.length 16777216 <;> rfl
        have h4 : (0 + 31) / 32 = 0 := rfl
        simp only [fLinFitsOk_eq, h0, h1, h2, hFit1, h4, nat_add_eq, nat_mul_eq,
          Bool.or_false, Bool.true_and]
        cases decide (v.length ≤ 36) <;> cases LinB.fitsOk ⟨v.length, 0⟩ <;>
          cases LinB.fitsOk ⟨(v.length + 62) / 32 + 1, 0⟩ <;> rfl
    | cat m n =>
        rcases a with ⟨⟨ac, am⟩, ⟨bc, bm⟩⟩
        dsimp only [fLegOpEval, legOpEval, PqAuthRegimeDomain.pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin, LinB.add, fLinAdd,
          bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact optGuard3 _ _ _ _
    | cons b w =>
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, legOpEval, PqAuthRegimeDomain.pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin,
          bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact optGuard3 _ _ _ _
    | widen w d =>
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, legOpEval, PqAuthRegimeDomain.pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.const,
          bind, Option.bind, Bool.true_or, ↓reduceIte]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_div_eq, Bool.and_self]
        cases LinB.fitsOk ⟨ac, am⟩ <;> cases LinB.fitsOk ⟨(ac + 62) / 32 + 1, (am + 31) / 32⟩ <;> rfl
    | takeK w k =>
        rcases a with ⟨ac, am⟩
        dsimp only [fLegOpEval, legOpEval, PqAuthRegimeDomain.pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, LinB.const, WorkP.lin,
          bind, Option.bind]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Bool.true_or, ↓reduceIte]
        exact optGuard3 _ _ _ _
    | take w =>
        rcases a with ⟨_, a⟩
        dsimp only [fLegOpEval, legOpEval, PqAuthRegimeDomain.pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin,
          pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
          bind, Option.bind, Bool.true_or, ↓reduceIte]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Nat.zero_add]
        cases LinB.fitsOk a <;>
          cases LinB.fitsOk ⟨2 + ((a.c + 62) / 32 + 1), (a.aM + 31) / 32⟩ <;>
          cases LinB.fitsOk ⟨(a.c + 62) / 32 + 1, (a.aM + 31) / 32⟩ <;> rfl
    | drop w =>
        rcases a with ⟨_, a⟩
        dsimp only [fLegOpEval, legOpEval, PqAuthRegimeDomain.pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB, WorkP.lin,
          bind, Option.bind, Bool.true_or, ↓reduceIte]
        simp only [fLinFitsOk_eq, fPbIo, nat_add_eq, nat_mul_eq, nat_div_eq, Nat.zero_add]
        cases LinB.fitsOk a <;>
          cases LinB.fitsOk ⟨2 + ((a.c + 62) / 32 + 1), (a.aM + 31) / 32⟩ <;>
          cases LinB.fitsOk ⟨(a.c + 62) / 32 + 1, (a.aM + 31) / 32⟩ <;> rfl
    | len w =>
        have hOp : pqAuthMFOpB (.pbytesLen w) = true := by
          simp [pqAuthMFOpB, Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB]
        have hOut : PqAuthRegimeDomain.pqOpOut (.pbytesLen w) a = some ⟨Nat.add a.c (Nat.mul 1048576 a.aM), 0, 0⟩ := by
          dsimp only [PqAuthRegimeDomain.pqOpOut, NatB.const]; congr 1; congr 1
          have hpow : (2 : ℕ) ^ 20 = 1048576 := by norm_num
          rw [Nat.mul_comm a.aM (2 ^ 20), hpow]; rfl
        dsimp only [fLegOpEval, legOpEval]
        unfold PqAuthRegimeDomain.pqOpEval
        rw [hOp, hOut]
        dsimp only [bind, Option.bind, ↓reduceIte, RShp.capsOk, PqAuthRegimeDomain.ioCapR,
          PqAuthRegimeDomain.baseIoCap, PqAuthRegimeDomain.pqOpWork, WorkP.const]
        rw [fNatFitsOk_eq, fLinFitsOk_eq, hFit1, Bool.and_true]
        exact optGuard2 _ _ _
    | eq m n =>
        rcases a with ⟨a, b⟩
        dsimp only [fLegOpEval, legOpEval, PqAuthRegimeDomain.pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, pqAuthMFOpB, Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB,
          WorkP.lin, bind, Option.bind, Bool.true_or, ↓reduceIte]
        simp only [fLinFitsOk_eq, fLinPick_eq, fPbIo, hFit1, nat_add_eq, nat_mul_eq, nat_div_eq,
          Bool.and_true]
        cases LinB.fitsOk ⟨1 + ((a.c + 62) / 32 + 1) + ((b.c + 62) / 32 + 1), (a.aM + 31) / 32 + (b.aM + 31) / 32⟩ <;> rfl
    | varint =>
        dsimp only [fLegOpEval, legOpEval, PqAuthRegimeDomain.pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB,
          Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthExtraOpB,
          LinB.const, WorkP.const, bind, Option.bind]
        simp only [← fLinFitsOk_eq]; rfl
  · cases o with
    | lit _ | ofNat | eq =>
        dsimp only [fLegOpEval, legOpEval, PqAuthRegimeDomain.pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, pqAuthMFOpB,
          Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB,
          WorkP.const, bind, Option.bind]
        simp only [← fLinFitsOk_eq]; rfl
    | toNat =>
        dsimp only [fLegOpEval, legOpEval, PqAuthRegimeDomain.pqOpEval, PqAuthRegimeDomain.pqOpOut,
          PqAuthRegimeDomain.pqOpWork, PqAuthRegimeDomain.ioCapR, PqAuthRegimeDomain.baseIoCap,
          RShp.capsOk, pqAuthMFOpB, Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB,
          NatB.const, WorkP.const, bind, Option.bind]
        simp only [← fNatFitsOk_eq, ← fLinFitsOk_eq]; rfl

private noncomputable def FEnv : List PT → Type
  | [] => Unit
  | t :: Γ => LShp t × FEnv Γ

private noncomputable def fEnvGet {Γ : List PT} {t : PT} (v : Var Γ t) : FEnv Γ → LShp t :=
  @Var.rec SignalPqxdh.LegacyCosted.pqSig (fun Γ t _ => FEnv Γ → LShp t)
    (fun {_ _} ε => ε.1)
    (fun {_ _ _} _ ih ε => ih ε.2) Γ t v

private noncomputable def fEnvOfL : ∀ {Γ : List PT}, LEnv Γ → FEnv Γ
  | _, .nil => ()
  | _, .cons a ε => (a, fEnvOfL ε)

private theorem fEnvGet_ofL {Γ : List PT} {t : PT} (ε : LEnv Γ) (v : Var Γ t) :
    fEnvGet v (fEnvOfL ε) = lEnvGet ε v := by
  induction v with
  | zero => cases ε; rfl
  | succ _ ih => cases ε with | cons _ ε' => exact ih ε'

private noncomputable def lJoinF (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => fLinJoin | .u32 => fun _ _ => ())
    (fun _ _ => ()) BoolAbs.join fNatJoin
    (fun _ r a b => (OptTag.join a.1 b.1, r a.2 b.2))
    (fun _ _ r1 r2 a b => (r1 a.1 b.1, r2 a.2 b.2))
    (fun _ _ r1 r2 a b => (SumTag.join a.1 b.1, r1 a.2.1 b.2.1, r2 a.2.2 b.2.2))
    (fun _ r a b => (fNatJoin a.1 b.1, r a.2 b.2))
    (fun _ r => r)
    t

private noncomputable def lLeF (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => fLinLe | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB fNatLe
    (fun _ r a b => match PqAuthRegimeDomain.optLeB a.1 b.1 with | true => r a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match r1 a.1 b.1 with | true => r2 a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match PqAuthRegimeDomain.sumLeB a.1 b.1 with
      | true => match r1 a.2.1 b.2.1 with | true => r2 a.2.2 b.2.2 | false => false
      | false => false)
    (fun _ r a b => match fNatLe a.1 b.1 with | true => r a.2 b.2 | false => false)
    (fun _ r => r)
    t

private noncomputable def lLeStepF (t : PT) : LShp t → LShp t → Bool :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → Bool)
    (fun s => match s with | .bytes _ => fLinLe | .u32 => fun _ _ => true)
    (fun _ _ => true) PqAuthRegimeDomain.boolLeB fNatLeStep
    (fun _ r a b => match PqAuthRegimeDomain.optLeB a.1 b.1 with | true => r a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match r1 a.1 b.1 with | true => r2 a.2 b.2 | false => false)
    (fun _ _ r1 r2 a b => match PqAuthRegimeDomain.sumLeB a.1 b.1 with
      | true => match r1 a.2.1 b.2.1 with | true => r2 a.2.2 b.2.2 | false => false
      | false => false)
    (fun _ r a b => match fNatLeStep a.1 b.1 with | true => r a.2 b.2 | false => false)
    (fun _ r => r)
    t

private noncomputable def lBumpDiffF (t : PT) : LShp t → LShp t → LShp t :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → LShp t → LShp t)
    (fun s => match s with | .bytes _ => fun _ a => a | .u32 => fun _ _ => ())
    (fun _ _ => ()) (fun _ b => b) fNatBumpDiff
    (fun _ r s a => (a.1, r s.2 a.2))
    (fun _ _ r1 r2 s a => (r1 s.1 a.1, r2 s.2 a.2))
    (fun _ _ r1 r2 s a => (a.1, r1 s.2.1 a.2.1, r2 s.2.2 a.2.2))
    (fun _ r s a => (fNatBumpDiff s.1 a.1, r s.2 a.2))
    (fun _ r => r)
    t

private noncomputable def lNoI (t : PT) : LShp t → Bool :=
  @Ty.rec SignalPqxdh.LegacyCosted.pqSig (fun t => LShp t → Bool)
    (fun _ _ => true)
    (fun _ => true) (fun _ => true) (fun a => Nat.beq a.aI 0)
    (fun _ r a => r a.2)
    (fun _ _ r1 r2 a => match r1 a.1 with | true => r2 a.2 | false => false)
    (fun _ _ r1 r2 a => match r1 a.2.1 with | true => r2 a.2.2 | false => false)
    (fun _ r a => match Nat.beq a.1.aI 0 with | true => r a.2 | false => false)
    (fun _ r => r)
    t

private noncomputable def fEnvNoI : ∀ {Γ : List PT}, FEnv Γ → Bool
  | [], _ => true
  | t :: _, (a, ε) => match lNoI t a with | true => fEnvNoI ε | false => false

private theorem lJoinF_eq (t : PT) (a b : LShp t) : lJoinF t a b = lJoin t a b := by
  induction t with
  | base s => cases s <;> [exact fLinJoin_eq a b; rfl]
  | unit | bool => rfl
  | nat => exact fNatJoin_eq a b
  | opt _ ih => exact Prod.ext rfl (ih a.2 b.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 a.1 b.1) (ih2 a.2 b.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 a.2.1 b.2.1) (ih2 a.2.2 b.2.2))
  | list _ ih => exact Prod.ext (fNatJoin_eq a.1 b.1) (ih a.2 b.2)
  | tbl _ ih => exact ih a b

private theorem lLeF_eq (t : PT) (a b : LShp t) : lLeF t a b = lLe t a b := by
  induction t with
  | base s => cases s <;> [exact fLinLe_eq a b; rfl]
  | unit | bool => rfl
  | nat => exact fNatLe_eq a b
  | opt _ ih =>
      exact (matchBool_and _ _).trans (congrArg (PqAuthRegimeDomain.optLeB a.1 b.1 && ·) (ih a.2 b.2))
  | prod _ _ ih1 ih2 =>
      exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      change (match PqAuthRegimeDomain.sumLeB a.1 b.1 with
        | true => match lLeF _ a.2.1 b.2.1 with | true => lLeF _ a.2.2 b.2.2 | false => false
        | false => false) = _
      rw [matchBool_and, matchBool_and, ih1, ih2, ← Bool.and_assoc]; rfl
  | list _ ih =>
      exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (fNatLe_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

private theorem lLeStepF_eq (t : PT) (a b : LShp t) : lLeStepF t a b = lLeStep t a b := by
  induction t with
  | base s => cases s <;> [exact fLinLe_eq a b; rfl]
  | unit | bool => rfl
  | nat => exact fNatLeStep_eq a b
  | opt _ ih =>
      exact (matchBool_and _ _).trans (congrArg (PqAuthRegimeDomain.optLeB a.1 b.1 && ·) (ih a.2 b.2))
  | prod _ _ ih1 ih2 =>
      exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (ih1 a.1 b.1) (ih2 a.2 b.2))
  | sum _ _ ih1 ih2 =>
      change (match PqAuthRegimeDomain.sumLeB a.1 b.1 with
        | true => match lLeStepF _ a.2.1 b.2.1 with | true => lLeStepF _ a.2.2 b.2.2 | false => false
        | false => false) = _
      rw [matchBool_and, matchBool_and, ih1, ih2, ← Bool.and_assoc]; rfl
  | list _ ih =>
      exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (fNatLeStep_eq a.1 b.1) (ih a.2 b.2))
  | tbl _ ih => exact ih a b

private theorem lBumpDiffF_eq (t : PT) (s a : LShp t) : lBumpDiffF t s a = lBumpDiff t s a := by
  induction t with
  | base s' => cases s' <;> rfl
  | unit | bool => rfl
  | nat => exact fNatBumpDiff_eq s a
  | opt _ ih => exact Prod.ext rfl (ih s.2 a.2)
  | prod _ _ ih1 ih2 => exact Prod.ext (ih1 s.1 a.1) (ih2 s.2 a.2)
  | sum _ _ ih1 ih2 => exact Prod.ext rfl (Prod.ext (ih1 s.2.1 a.2.1) (ih2 s.2.2 a.2.2))
  | list _ ih => exact Prod.ext (fNatBumpDiff_eq s.1 a.1) (ih s.2 a.2)
  | tbl _ ih => exact ih s a

private theorem lNoI_eq (t : PT) (a : LShp t) : lNoI t a = lLe t a (lCollapseI (.const 0) t a) := by
  induction t with
  | base s => cases s <;> [simp [lNoI, lLe, lCollapseI, LinB.le]; rfl]
  | unit => rfl
  | bool => cases a <;> rfl
  | nat =>
      dsimp only [lNoI, lLe]
      rw [← fNatLe_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [lCollapseI, FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]
      omega
  | opt _ ih =>
      have h : PqAuthRegimeDomain.optLeB a.1 a.1 = true := by cases a.1 <;> rfl
      simp only [lNoI, lLe, lCollapseI, h, Bool.true_and]; exact ih a.2
  | prod _ _ ih1 ih2 =>
      exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (ih1 a.1) (ih2 a.2))
  | sum _ _ ih1 ih2 =>
      have h : PqAuthRegimeDomain.sumLeB a.1 a.1 = true := by cases a.1 <;> rfl
      change (match lNoI _ a.2.1 with | true => lNoI _ a.2.2 | false => false) = _
      rw [matchBool_and, ih1, ih2]
      simp only [lLe, lCollapseI, h, Bool.true_and]
  | list _ ih =>
      have h : Nat.beq a.1.aI 0 = NatB.le a.1 (FuelTag.collapseI (.const 0) a.1) := by
        rw [← fNatLe_eq]
        apply Bool.eq_iff_iff.mpr
        simp only [FuelTag.collapseI, fNatLe, matchBool_and_true, beq0_iff, fLe_raw]
        omega
      exact (matchBool_and _ _).trans (congrArg₂ (· && ·) h (ih a.2))
  | tbl _ ih => exact ih a

private theorem fEnvNoI_ofL {Γ : List PT} (ε : LEnv Γ) : fEnvNoI (fEnvOfL ε) = lEnvNoI ε := by
  induction ε with
  | nil => rfl
  | cons a _ ih => exact (matchBool_and _ _).trans (congrArg₂ (· && ·) (lNoI_eq _ a) ih)

private def optB {α β : Type} : Option α → (α → Option β) → Option β
  | none, _ => none
  | some a, f => f a

private def bIf {α : Type} : Bool → α → α → α
  | true, t, _ => t
  | false, _, e => e

private theorem optMatch_eq_bind {α β : Type} (x y : Option α) (h : x = y)
    (f g : α → Option β) (hfg : ∀ a, f a = g a) :
    optB x f = (y >>= g) := by
  subst h; cases x with | none => rfl | some a => exact hfg a

private theorem matchBool_ite {α : Type} {c1 c2 : Bool} (hc : c1 = c2) {t1 t2 e1 e2 : α}
    (ht : t1 = t2) (he : e1 = e2) :
    bIf c1 t1 e1 = (if c2 = true then t2 else e2) := by
  subst hc; subst ht; subst he; cases c1 <;> rfl

private noncomputable def evalLegExprFast (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) : List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Expr.rec SignalPqxdh.LegacyCosted.pqSig pqxdhOps
    (fun Γ t _ => List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun v ts ε => some (fEnvGet v ε, WorkP.zero, ts))
    (fun ts _ => some ((), WorkP.zero, ts))
    (fun b ts _ => some (BoolAbs.ofBool b, WorkP.zero, ts))
    (fun k ts _ =>
      some (bIf litNat (bIf (Nat.ble k 1024) ⟨k, 0, 0⟩ NatB.ofN) NatB.ofN, WorkP.zero, ts))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      let s := fNatAdd ra.1 rb.1
      bIf (fNatFitsOk s) (some (s, fWorkAdd ra.2.1 rb.2.1, rb.2.2)) none)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (ra.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa ts ε => optB (fa ts ε) fun ra =>
      let s := fNatSmul 1024 ra.1
      bIf (fNatFitsOk s) (some (s, ra.2.1, ra.2.2)) none)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa ts ε => fa ts ε)
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.top, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (BoolAbs.not ra.1, ra.2.1, ra.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some (BoolAbs.and ra.1 rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun {_ t} _ _ _ fc fa fb ts ε => optB (fc ts ε) fun rc => optB (fa rc.2.2 ε) fun ra =>
      optB (fb ra.2.2 ε) fun rb => match rc.1 with
        | BoolAbs.bot => some (lBot t, rc.2.1, rb.2.2)
        | _ => some (lJoinF t ra.1 rb.1, fWorkAdd rc.2.1 (fWorkJoin ra.2.1 rb.2.1), rb.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
      some ((ra.1, rb.1), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.1, ra.2.1, ra.2.2))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some (ra.1.2, ra.2.1, ra.2.2))
    (fun {_ _ u} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inl, ra.1, lBot u), ra.2.1, ra.2.2))
    (fun {_ t _} _ fa ts ε => optB (fa ts ε) fun ra => some ((SumTag.inr, lBot t, ra.1), ra.2.1, ra.2.2))
    (fun {_ t} ts _ => some ((.none, lBot t), WorkP.zero, ts))
    (fun _ fa ts ε => optB (fa ts ε) fun ra => some ((OptTag.some, ra.1), ra.2.1, ra.2.2))
    (fun {_ _ u} _ _ _ fe fn fs ts ε => optB (fe ts ε) fun re => optB (fn re.2.2 ε) fun rn =>
      optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (lBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (lJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} _ _ _ fe fl fr ts ε => optB (fe ts ε) fun re => optB (fl re.2.2 (re.1.2.1, ε)) fun rl =>
      optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (lBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (lJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun _ _ fa fb ts ε => optB (fa ts ε) fun ra => optB (fb ra.2.2 (ra.1, ε)) fun rb =>
      some (rb.1, fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun o _ fa ts ε => optB (fa ts ε) fun ra => optB (fLegOpEval o ra.1) fun ro =>
      some (ro.1, fWorkAdd ra.2.1 ro.2, ra.2.2))
    (fun {_ t} ts _ => some ((⟨0, 0, 0⟩, lBot t), WorkP.zero, ts))
    (fun {_ t} _ _ fx fl ts ε => optB (fx ts ε) fun rx => optB (fl rx.2.2 ε) fun rl =>
      let ll' : NatB := ⟨Nat.add rl.1.1.c 1, rl.1.1.aI, rl.1.1.aN⟩
      bIf (fNatFitsOk ll') (some ((ll', lJoinF t rx.1 rl.1.2), fWorkAdd rx.2.1 rl.2.1, rl.2.2)) none)
    (fun _ fl ts ε => optB (fl ts ε) fun rl => some (rl.1.1, rl.2.1, rl.2.2))
    (fun _ _ fn fl ts ε => optB (fn ts ε) fun rn => optB (fl rn.2.2 ε) fun rl =>
      some (rl.1, fWorkAdd rn.2.1 rl.2.1, rl.2.2))
    (fun {_ t} _ _ _ fa fb ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fa ts0 ε) fun ra => optB (fb ra.2.2 ε) fun rb =>
          some ((tg.toNatB, lJoinF t ra.1.2 rb.1.2), fWorkAdd ra.2.1 rb.2.1, rb.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fp rl.2.2 (rl.1.2, ε)) fun rp =>
          optB (fWorkMulTag tg rp.2.1) fun wt => some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ _ _ fl ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (ff rl.2.2 (rl.1.2, ε)) fun rf =>
          optB (fWorkMulTag tg rf.2.1) fun wt => some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ _ u} _ _ _ _ fl fz ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (fl ts0 ε) fun rl => optB (fz rl.2.2 ε) fun rz =>
          optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
            bIf (lLeF u rf1.1 rz.1)
              (optB (fWorkMulTag tg rf1.2.1) fun wt => some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
              (let inv0 := lJoinF u rz.1 rf1.1
               optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                 bIf (lLeF u rf2.1 inv0)
                   (optB (fWorkMulTag tg rf2.2.1) fun wt => some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                   (bIf (fEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                     (let invI := lBumpDiffF u rf2.1 inv0
                      optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                        bIf (lLeStepF u rf3.1 invI)
                          (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                            some (lCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                          none)
                     none)))
    (fun _ fa ts ε => fa ts ε)
    (fun _ _ fm fi ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      some (rm.1, fWorkAdd rm.2.1 ri.2.1, ri.2.2))
    (fun {_ t} _ _ _ fm fi fv ts ε => optB (fm ts ε) fun rm => optB (fi rm.2.2 ε) fun ri =>
      optB (fv ri.2.2 ε) fun rv => some (lJoinF t rm.1 rv.1, fWorkAdd (fWorkAdd rm.2.1 ri.2.1) rv.2.1, rv.2.2))
    Γ t e

private theorem evalLegExprFast_eq (litNat : Bool) {Γ : List PT} {t : PT}
    (e : Expr pqxdhOps Γ t) (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegExprFast litNat e ts (fEnvOfL ε) = evalLegExprRec litNat e ts ε := by
  induction e generalizing ts with
  | var v => exact congrArg (fun x => some (x, WorkP.zero, ts)) (fEnvGet_ofL ε v)
  | unit | bool _ | none | nil => rfl
  | nat k =>
      dsimp only [evalLegExprFast, evalLegExprRec]
      cases litNat
      · rfl
      · by_cases h : k ≤ 1024
        · have ht : k.ble 1024 = true := Nat.ble_eq.mpr h
          simp only [bIf, ht, h, ↓reduceIte, NatB.const]
        · have hf : k.ble 1024 = false := by
            cases hb : k.ble 1024; rfl; exact absurd (Nat.ble_eq.mp hb) h
          simp only [bIf, hf, h, ↓reduceIte]
  | divK _ _ ih | modK _ _ ih | tconst _ ih => exact ih ts ε
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih =>
      exact optMatch_eq_bind _ _ (ih ts ε) _ _ fun _ => rfl
  | mulK _ _ ih =>
      exact optMatch_eq_bind _ _ (ih ts ε) _ _ fun ⟨sa, wa, ts1⟩ =>
        matchBool_ite (fNatFitsOk_eq (sa.smul 1024)) rfl rfl
  | op o _ ih =>
      exact optMatch_eq_bind _ _ (ih ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optMatch_eq_bind _ _ (fLegOpEval_eq o sa) _ _ fun _ => rfl
  | add _ _ iha ihb =>
      exact optMatch_eq_bind _ _ (iha ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optMatch_eq_bind _ _ (ihb _ ε) _ _ fun ⟨sb, _, _⟩ =>
          matchBool_ite (fNatFitsOk_eq (sa.add sb)) rfl rfl
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb =>
      exact optMatch_eq_bind _ _ (iha ts ε) _ _ fun ⟨_, _, _⟩ =>
        optMatch_eq_bind _ _ (ihb _ ε) _ _ fun _ => rfl
  | letE _ _ iha ihb =>
      exact optMatch_eq_bind _ _ (iha ts ε) _ _ fun ⟨sa, _, _⟩ =>
        optMatch_eq_bind _ _ (ihb _ (.cons sa ε)) _ _ fun _ => rfl
  | cons _ _ ihx ihl =>
      exact optMatch_eq_bind _ _ (ihx ts ε) _ _ fun ⟨sx, _, _⟩ =>
        optMatch_eq_bind _ _ (ihl _ ε) _ _ fun ⟨⟨ll, sl⟩, _, _⟩ =>
          matchBool_ite (fNatFitsOk_eq (ll.add (NatB.const 1))) (by simp only [lJoinF_eq]; rfl) rfl
  | ite _ _ _ ihc iha ihb =>
      exact optMatch_eq_bind _ _ (ihc ts ε) _ _ fun ⟨sc, _, _⟩ =>
        optMatch_eq_bind _ _ (iha _ ε) _ _ fun ⟨_, _, _⟩ =>
          optMatch_eq_bind _ _ (ihb _ ε) _ _ fun ⟨_, _, _⟩ => by
            cases sc <;> simp only [lJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt _ _ _ ihe ihn ihs =>
      exact optMatch_eq_bind _ _ (ihe ts ε) _ _ fun ⟨⟨tg, ae⟩, _, _⟩ =>
        optMatch_eq_bind _ _ (ihn _ ε) _ _ fun ⟨_, _, _⟩ =>
          optMatch_eq_bind _ _ (ihs _ (.cons ae ε)) _ _ fun ⟨_, _, _⟩ => by
            cases tg <;> simp only [lJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum _ _ _ ihe ihl ihr =>
      exact optMatch_eq_bind _ _ (ihe ts ε) _ _ fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optMatch_eq_bind _ _ (ihl _ (.cons al ε)) _ _ fun ⟨_, _, _⟩ =>
          optMatch_eq_bind _ _ (ihr _ (.cons ar ε)) _ _ fun ⟨_, _, _⟩ => by
            cases tg <;> simp only [lJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | appendL _ _ _ iha ihb =>
      cases ts with
      | nil => rfl
      | cons _ ts0 =>
        exact optMatch_eq_bind _ _ (iha ts0 ε) _ _ fun ⟨⟨_, _⟩, _, _⟩ =>
          optMatch_eq_bind _ _ (ihb _ ε) _ _ fun ⟨⟨_, _⟩, _, _⟩ => by simp only [lJoinF_eq, fWorkAdd_eq]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optMatch_eq_bind _ _ (ihl ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optMatch_eq_bind _ _ (ihp _ (.cons sl ε)) _ _ fun ⟨_, wp, _⟩ =>
            optMatch_eq_bind _ _ (fWorkMulTag_eq tg wp) _ _ fun _ => rfl
  | foldrB _ _ _ _ ihl ihz ihf =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optMatch_eq_bind _ _ (ihl ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optMatch_eq_bind _ _ (ihz _ ε) _ _ fun ⟨sz, _, ts2⟩ =>
            optMatch_eq_bind _ _ (ihf ts2 (.cons sl (.cons sz ε))) _ _ fun ⟨sf1, wf1, _⟩ =>
              matchBool_ite (lLeF_eq _ sf1 sz)
                (optMatch_eq_bind _ _ (fWorkMulTag_eq tg wf1) _ _ fun _ => rfl)
                (optMatch_eq_bind _ _ (by rw [lJoinF_eq]; exact ihf ts2 (.cons sl (.cons (lJoin _ sz sf1) ε))) _ _
                  fun ⟨sf2, wf2, _⟩ =>
                    matchBool_ite (by rw [lJoinF_eq]; exact lLeF_eq _ sf2 (lJoin _ sz sf1))
                      (optMatch_eq_bind _ _ (fWorkMulTag_eq tg wf2) _ _ fun _ => by rw [lJoinF_eq]; rfl)
                      (matchBool_ite (fEnvNoI_ofL (.cons sl ε))
                        (optMatch_eq_bind _ _
                          (by rw [lJoinF_eq, lBumpDiffF_eq]; exact ihf ts2 (.cons sl (.cons (lBumpDiff _ sf2 (lJoin _ sz sf1)) ε))) _ _
                          fun ⟨sf3, wf3, _⟩ =>
                            matchBool_ite (by rw [lJoinF_eq, lBumpDiffF_eq]; exact lLeStepF_eq _ sf3 (lBumpDiff _ sf2 (lJoin _ sz sf1)))
                              (optMatch_eq_bind _ _ (fWorkMulTag_eq tg wf3) _ _ fun _ => by rw [lJoinF_eq, lBumpDiffF_eq]; rfl)
                              rfl)
                        rfl))
  | tset _ _ _ ihm ihi ihv =>
      exact optMatch_eq_bind _ _ (ihm ts ε) _ _ fun ⟨_, _, _⟩ =>
        optMatch_eq_bind _ _ (ihi _ ε) _ _ fun ⟨_, _, _⟩ =>
          optMatch_eq_bind _ _ (ihv _ ε) _ _ fun ⟨_, _, _⟩ => by simp only [lJoinF_eq, fWorkAdd_eq]

private noncomputable def evalLegCompFast {ι : Type} {T : OracleSpec ι}
    (I : Iface SignalPqxdh.LegacyCosted.pqSig T)
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    (qryEval : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP))
    (litNat : Bool) {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t) :
    List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag) :=
  @Comp.rec SignalPqxdh.LegacyCosted.pqSig ι T pqxdhOps I
    (fun Γ t _ => List FuelTag → FEnv Γ → Option (LShp t × WorkP × List FuelTag))
    (fun e ts ε => evalLegExprFast litNat e ts ε)
    (fun _ _ fc fk ts ε => optB (fc ts ε) fun rc => optB (fk rc.2.2 (rc.1, ε)) fun rk =>
      some (rk.1, fWorkAdd rc.2.1 rk.2.1, rk.2.2))
    (fun {_ t} b _ _ fc fd ts ε => optB (evalLegExprFast litNat b ts ε) fun rb =>
      optB (fc rb.2.2 ε) fun rc => optB (fd rc.2.2 ε) fun rd => match rb.1 with
        | BoolAbs.bot => some (lBot t, rb.2.1, rd.2.2)
        | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
        | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
        | BoolAbs.top => some (lJoinF t rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2))
    (fun {_ _ u} e _ _ fn fs ts ε => optB (evalLegExprFast litNat e ts ε) fun re =>
      optB (fn re.2.2 ε) fun rn => optB (fs rn.2.2 (re.1.2, ε)) fun rs => match re.1.1 with
        | .bot => some (lBot u, re.2.1, rs.2.2)
        | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
        | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
        | .any => some (lJoinF u rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2))
    (fun {_ _ _ v} e _ _ fl fr ts ε => optB (evalLegExprFast litNat e ts ε) fun re =>
      optB (fl re.2.2 (re.1.2.1, ε)) fun rl => optB (fr rl.2.2 (re.1.2.2, ε)) fun rr => match re.1.1 with
        | .bot => some (lBot v, re.2.1, rr.2.2)
        | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
        | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
        | .any => some (lJoinF v rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2))
    (fun s _ ts _ => optB (legSmpEval (castLegacySamp hsmp s)) fun rs =>
      some (castLegacySamp_ty hsmp s ▸ rs.1, rs.2, ts))
    (fun g e ts ε => optB (evalLegExprFast litNat e ts ε) fun re => optB (qryEval g re.1) fun rq =>
      some (rq.1, fWorkAdd re.2.1 rq.2, re.2.2))
    (fun {_ t} _ e _ fbd ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat e ts0 ε) fun re =>
          optB (fbd re.2.2 (re.1, ε)) fun rb1 =>
            bIf (lLeF t rb1.1 re.1)
              (optB (fWorkMulTag tg rb1.2.1) fun wt => some (re.1, fWorkAdd re.2.1 wt, rb1.2.2))
              (let inv0 := lJoinF t re.1 rb1.1
               optB (fbd re.2.2 (inv0, ε)) fun rb2 =>
                 bIf (lLeF t rb2.1 inv0)
                   (optB (fWorkMulTag tg rb2.2.1) fun wt => some (inv0, fWorkAdd re.2.1 wt, rb1.2.2))
                   (bIf (fEnvNoI ε)
                     (let invI := lBumpI 2 t inv0
                      optB (fbd re.2.2 (invI, ε)) fun rb3 =>
                        bIf (lLeStepF t rb3.1 invI)
                          (optB (fWorkMulTag tg rb3.2.1) fun wt =>
                            some (lCollapseI tg t invI, fWorkAdd re.2.1 wt, rb1.2.2))
                          none)
                     none)))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some ((OptTag.any, rl.1.2), fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (fWorkMulTag tg rp.2.1) fun wt =>
            some (BoolAbs.top, fWorkAdd rl.2.1 wt, rp.2.2))
    (fun _ l _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (ff rl.2.2 (rl.1.2, ε)) fun rf => optB (fWorkMulTag tg rf.2.1) fun wt =>
            some ((rl.1.1, rf.1), fWorkAdd rl.2.1 wt, rf.2.2))
    (fun {_ t} _ l _ mk fp ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (fp rl.2.2 (rl.1.2, ε)) fun rp => optB (evalLegExprFast litNat mk rp.2.2 (rl.1.2, ε)) fun rm =>
            bIf (lLeF t rm.1 rl.1.2)
              (optB (fWorkMulTag tg (fWorkAdd rp.2.1 rm.2.1)) fun wt =>
                some ((BoolAbs.top, (rl.1.1, rl.1.2)), fWorkAdd rl.2.1 wt, rm.2.2))
              (let sj := lJoinF t rl.1.2 rm.1
               optB (fp rl.2.2 (sj, ε)) fun rp2 =>
                 optB (evalLegExprFast litNat mk rp.2.2 (sj, ε)) fun rm2 =>
                   bIf (lLeF t rm2.1 sj)
                     (optB (fWorkMulTag tg (fWorkAdd rp2.2.1 rm2.2.1)) fun wt =>
                       some ((BoolAbs.top, (rl.1.1, sj)), fWorkAdd rl.2.1 wt, rm.2.2))
                     none))
    (fun {_ _ u} _ l z _ ff ts ε => match ts with
      | [] => none
      | tg :: ts0 => optB (evalLegExprFast litNat l ts0 ε) fun rl =>
          optB (evalLegExprFast litNat z rl.2.2 ε) fun rz =>
            optB (ff rz.2.2 (rl.1.2, rz.1, ε)) fun rf1 =>
              bIf (lLeF u rf1.1 rz.1)
                (optB (fWorkMulTag tg rf1.2.1) fun wt =>
                  some (rz.1, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                (let inv0 := lJoinF u rz.1 rf1.1
                 optB (ff rz.2.2 (rl.1.2, inv0, ε)) fun rf2 =>
                   bIf (lLeF u rf2.1 inv0)
                     (optB (fWorkMulTag tg rf2.2.1) fun wt =>
                       some (inv0, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                     (bIf (fEnvNoI (Γ := _ :: _) (rl.1.2, ε))
                       (let invI := lBumpI 2 u inv0
                        optB (ff rz.2.2 (rl.1.2, invI, ε)) fun rf3 =>
                          bIf (lLeStepF u rf3.1 invI)
                            (optB (fWorkMulTag tg rf3.2.1) fun wt =>
                              some (lCollapseI tg u invI, fWorkAdd (fWorkAdd rl.2.1 rz.2.1) wt, rf1.2.2))
                            none)
                       none)))
    Γ t c

private theorem evalLegCompFast_eq {ι : Type} {T : OracleSpec ι}
    (I : Iface SignalPqxdh.LegacyCosted.pqSig T)
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    (qryEval : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP))
    (litNat : Bool) {Γ : List PT} {t : PT} (c : Comp pqxdhOps I Γ t)
    (ts : List FuelTag) (ε : LEnv Γ) :
    evalLegCompFast I hsmp qryEval litNat c ts (fEnvOfL ε) = evalLegCompRec I hsmp qryEval litNat c ts ε := by
  induction c generalizing ts with
  | ret e => exact evalLegExprFast_eq litNat e ts ε
  | sample s _ =>
      exact optMatch_eq_bind _ _ rfl _ _ fun _ => rfl
  | query g e =>
      exact optMatch_eq_bind _ _ (evalLegExprFast_eq litNat e ts ε) _ _ fun ⟨se, _, _⟩ =>
        optMatch_eq_bind _ _ (rfl : qryEval g se = qryEval g se) _ _ fun _ => rfl
  | bind _ _ ihc ihk =>
      exact optMatch_eq_bind _ _ (ihc ts ε) _ _ fun ⟨sc, _, _⟩ =>
        optMatch_eq_bind _ _ (ihk _ (.cons sc ε)) _ _ fun _ => rfl
  | ite b _ _ ihc ihd =>
      exact optMatch_eq_bind _ _ (evalLegExprFast_eq litNat b ts ε) _ _ fun ⟨sb, _, _⟩ =>
        optMatch_eq_bind _ _ (ihc _ ε) _ _ fun ⟨_, _, _⟩ =>
          optMatch_eq_bind _ _ (ihd _ ε) _ _ fun ⟨_, _, _⟩ => by
            cases sb <;> simp only [lJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseOpt e _ _ ihn ihs =>
      exact optMatch_eq_bind _ _ (evalLegExprFast_eq litNat e ts ε) _ _ fun ⟨⟨tg, ae⟩, _, _⟩ =>
        optMatch_eq_bind _ _ (ihn _ ε) _ _ fun ⟨_, _, _⟩ =>
          optMatch_eq_bind _ _ (ihs _ (.cons ae ε)) _ _ fun ⟨_, _, _⟩ => by
            cases tg <;> simp only [lJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | caseSum e _ _ ihl ihr =>
      exact optMatch_eq_bind _ _ (evalLegExprFast_eq litNat e ts ε) _ _ fun ⟨⟨tg, al, ar⟩, _, _⟩ =>
        optMatch_eq_bind _ _ (ihl _ (.cons al ε)) _ _ fun ⟨_, _, _⟩ =>
          optMatch_eq_bind _ _ (ihr _ (.cons ar ε)) _ _ fun ⟨_, _, _⟩ => by
            cases tg <;> simp only [lJoinF_eq, fWorkJoin_eq, fWorkAdd_eq]
  | iter _ e _ ihb =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optMatch_eq_bind _ _ (evalLegExprFast_eq litNat e ts0 ε) _ _ fun ⟨se, _, ts1⟩ =>
          optMatch_eq_bind _ _ (ihb ts1 (.cons se ε)) _ _ fun ⟨sb1, wb1, _⟩ =>
            matchBool_ite (lLeF_eq _ sb1 se)
              (optMatch_eq_bind _ _ (fWorkMulTag_eq tg wb1) _ _ fun _ => rfl)
              (optMatch_eq_bind _ _ (by rw [lJoinF_eq]; exact ihb ts1 (.cons (lJoin _ se sb1) ε)) _ _
                fun ⟨sb2, wb2, _⟩ =>
                  matchBool_ite (by rw [lJoinF_eq]; exact lLeF_eq _ sb2 (lJoin _ se sb1))
                    (optMatch_eq_bind _ _ (fWorkMulTag_eq tg wb2) _ _ fun _ => by rw [lJoinF_eq]; rfl)
                    (matchBool_ite (fEnvNoI_ofL ε)
                      (optMatch_eq_bind _ _
                        (by rw [lJoinF_eq]; exact ihb ts1 (.cons (lBumpI 2 _ (lJoin _ se sb1)) ε)) _ _
                        fun ⟨sb3, wb3, _⟩ =>
                          matchBool_ite (by rw [lJoinF_eq]; exact lLeStepF_eq _ sb3 (lBumpI 2 _ (lJoin _ se sb1)))
                            (optMatch_eq_bind _ _ (fWorkMulTag_eq tg wb3) _ _ fun _ => by rw [lJoinF_eq]; rfl)
                            rfl)
                      rfl))
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optMatch_eq_bind _ _ (evalLegExprFast_eq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optMatch_eq_bind _ _ (ihp _ (.cons sl ε)) _ _ fun ⟨_, wp, _⟩ =>
            optMatch_eq_bind _ _ (fWorkMulTag_eq tg wp) _ _ fun _ => rfl
  | consumeFirstM _ l _ mk ihp =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optMatch_eq_bind _ _ (evalLegExprFast_eq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, ts1⟩ =>
          optMatch_eq_bind _ _ (ihp ts1 (.cons sl ε)) _ _ fun ⟨_, wp, ts2⟩ =>
            optMatch_eq_bind _ _ (evalLegExprFast_eq litNat mk ts2 (.cons sl ε)) _ _ fun ⟨sm, wm, _⟩ =>
              matchBool_ite (lLeF_eq _ sm sl)
                (optMatch_eq_bind _ _ (fWorkMulTag_eq tg (wp.add wm)) _ _ fun _ => rfl)
                (optMatch_eq_bind _ _ (by rw [lJoinF_eq]; exact ihp ts1 (.cons (lJoin _ sl sm) ε)) _ _
                  fun ⟨_, wp2, _⟩ =>
                    optMatch_eq_bind _ _ (by rw [lJoinF_eq]; exact evalLegExprFast_eq litNat mk ts2 (.cons (lJoin _ sl sm) ε)) _ _
                      fun ⟨sm2, wm2, _⟩ =>
                        matchBool_ite (by rw [lJoinF_eq]; exact lLeF_eq _ sm2 (lJoin _ sl sm))
                          (optMatch_eq_bind _ _ (fWorkMulTag_eq tg (wp2.add wm2)) _ _ fun _ => by rw [lJoinF_eq]; rfl)
                          rfl)
  | foldM _ l z _ ihf =>
      cases ts with
      | nil => rfl
      | cons tg ts0 =>
        exact optMatch_eq_bind _ _ (evalLegExprFast_eq litNat l ts0 ε) _ _ fun ⟨⟨_, sl⟩, _, _⟩ =>
          optMatch_eq_bind _ _ (evalLegExprFast_eq litNat z _ ε) _ _ fun ⟨sz, _, ts2⟩ =>
            optMatch_eq_bind _ _ (ihf ts2 (.cons sl (.cons sz ε))) _ _ fun ⟨sf1, wf1, _⟩ =>
              matchBool_ite (lLeF_eq _ sf1 sz)
                (optMatch_eq_bind _ _ (fWorkMulTag_eq tg wf1) _ _ fun _ => rfl)
                (optMatch_eq_bind _ _ (by rw [lJoinF_eq]; exact ihf ts2 (.cons sl (.cons (lJoin _ sz sf1) ε))) _ _
                  fun ⟨sf2, wf2, _⟩ =>
                    matchBool_ite (by rw [lJoinF_eq]; exact lLeF_eq _ sf2 (lJoin _ sz sf1))
                      (optMatch_eq_bind _ _ (fWorkMulTag_eq tg wf2) _ _ fun _ => by rw [lJoinF_eq]; rfl)
                      (matchBool_ite (fEnvNoI_ofL (.cons sl ε))
                        (optMatch_eq_bind _ _
                          (by rw [lJoinF_eq]; exact ihf ts2 (.cons sl (.cons (lBumpI 2 _ (lJoin _ sz sf1)) ε))) _ _
                          fun ⟨sf3, wf3, _⟩ =>
                            matchBool_ite (by rw [lJoinF_eq]; exact lLeStepF_eq _ sf3 (lBumpI 2 _ (lJoin _ sz sf1)))
                              (optMatch_eq_bind _ _ (fWorkMulTag_eq tg wf3) _ _ fun _ => by rw [lJoinF_eq]; rfl)
                              rfl)
                        rfl))

private noncomputable def fEnvToL : ∀ {Γ : List PT}, FEnv Γ → LEnv Γ
  | [], _ => .nil
  | _ :: _, (a, ε) => .cons a (fEnvToL ε)

private theorem fEnvOfL_toL : ∀ {Γ : List PT} (ε : FEnv Γ), fEnvOfL (fEnvToL ε) = ε
  | [], () => rfl
  | _ :: _, (_, ε) => congrArg _ (fEnvOfL_toL ε)

private theorem evalLegCompFast_liftPrimComp (H : RIfHooks pqPrfHmacIface) (litNat : Bool)
    {Γ : List PT} {t : PT} (c : Comp pqxdhOps primI Γ t) (ts : List FuelTag) (ε : FEnv Γ) :
    evalLegCompFast hmI rfl (legHmQryEval H) litNat
      (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c) ts ε =
      evalLegCompFast primI rfl (legPrimQryEval H) litNat c ts ε := by
  have he := fEnvOfL_toL ε
  rw [← he]
  exact (evalLegCompFast_eq hmI rfl (legHmQryEval H) litNat _ ts (fEnvToL ε)).trans
    ((evalLegCompRec_liftPrimComp H litNat c ts (fEnvToL ε)).trans
      (evalLegCompFast_eq primI rfl (legPrimQryEval H) litNat c ts (fEnvToL ε)).symm)

private def fWpOkG (c0 cM cOn cOn2 cRo cCap : ℕ) (w : WorkP) : Bool :=
  fLe w.c0 c0 && fLe w.cM cM && fLe w.cOn cOn && Nat.beq w.cOnM 0 &&
    fLe w.cRo cRo && fLe w.cCap cCap && fLe w.cOn2 cOn2 &&
    Nat.beq w.cRoM 0 && Nat.beq w.cCapM 0

private theorem fWpOkG_eq (c0 cM cOn cOn2 cRo cCap : ℕ) (w : WorkP) :
    fWpOkG c0 cM cOn cOn2 cRo cCap w = PqAuthRegimeArms.wpOkG c0 cM cOn cOn2 cRo cCap w := by
  apply Bool.eq_iff_iff.mpr
  simp only [fWpOkG, PqAuthRegimeArms.wpOkG, Bool.and_eq_true, fLe_iff, Nat.beq_eq,
    decide_eq_true_eq, beq_iff_eq]

-- Legacy check wrappers avoiding `lToR` on giant output types
private noncomputable def checkWp1L {t : PT} (outS : LShp t) (c0 c1 c2 c3 : ℕ) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, wp, []) => lLeF t s outS && fWpOkG c0 0 c1 0 c2 c3 wp
  | _ => false

private noncomputable def checkWp2L {t1 t2 : PT} (out1 : LShp t1) (out2 : LShp t2)
    (c0 c1 c2 c3 : ℕ) : Option (LShp (.prod t1 t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), wp, []) =>
      lLeF t1 s1 out1 && lLeF t2 s2 out2 && fWpOkG c0 0 c1 0 c2 c3 wp
  | _ => false

private noncomputable def checkHon1L {t : PT} (outS : LShp t) :
    Option (LShp t × WorkP × List FuelTag) → Bool
  | some (s, _, []) => lLeF t s outS
  | _ => false

private noncomputable def checkHon2L {t1 t2 : PT} (out1 : LShp t1) (out2 : LShp t2) :
    Option (LShp (.prod t1 t2) × WorkP × List FuelTag) → Bool
  | some ((s1, s2), _, []) => lLeF t1 s1 out1 && lLeF t2 s2 out2
  | _ => false

private noncomputable def checkShortL {t : PT} : Option (LShp t × WorkP × List FuelTag) → Bool
  | some (_, _, []) => true
  | _ => false

private noncomputable def checkFinL (c0 cOn cOn2 : ℕ) :
    Option (LShp .bool × WorkP × List FuelTag) → Bool
  | some (_, wp, []) => fWpOkG c0 0 cOn cOn2 0 0 wp
  | _ => false

private theorem checkWp1_map_toR {t : PT} (outS : RShp (embedTy t)) (c0 c1 c2 c3 : ℕ)
    (x : Option (LShp t × WorkP × List FuelTag)) :
    checkWp1 outS c0 c1 c2 c3 (x.map (fun r => (lToR t r.1, r.2))) =
      checkWp1L (lOfR t outS) c0 c1 c2 c3 x := by
  rcases x with _ | ⟨s, wp, _ | ⟨_, _⟩⟩ <;>
    simp [checkWp1, checkWp1L, PqAuthRegimeArms.wpOk, fWpOkG_eq, lLeF_eq, lLe_toR_ofR]

private theorem checkWp2_map_toR {t1 t2 : PT} (out1 : RShp (embedTy t1)) (out2 : RShp (embedTy t2))
    (c0 c1 c2 c3 : ℕ) (x : Option (LShp (.prod t1 t2) × WorkP × List FuelTag)) :
    checkWp2 out1 out2 c0 c1 c2 c3 (x.map (fun r => (lToR (.prod t1 t2) r.1, r.2))) =
      checkWp2L (lOfR t1 out1) (lOfR t2 out2) c0 c1 c2 c3 x := by
  rcases x with _ | ⟨⟨s1, s2⟩, wp, _ | ⟨_, _⟩⟩
  · rfl
  · change (RShp.le (embedTy t1) (lToR t1 s1) out1 && RShp.le (embedTy t2) (lToR t2 s2) out2 &&
        PqAuthRegimeArms.wpOk c0 c1 c2 c3 wp) = _
    simp only [lLe_toR_ofR, checkWp2L, PqAuthRegimeArms.wpOk, fWpOkG_eq, lLeF_eq]
  · rfl

private theorem checkHon1_map_toR {t : PT} (outS : RShp (embedTy t))
    (x : Option (LShp t × WorkP × List FuelTag)) :
    checkHon1 outS (x.map (fun r => (lToR t r.1, r.2))) =
      checkHon1L (lOfR t outS) x := by
  rcases x with _ | ⟨s, wp, _ | ⟨_, _⟩⟩ <;> simp [checkHon1, checkHon1L, lLeF_eq, lLe_toR_ofR]

private theorem checkHon2_map_toR {t1 t2 : PT} (out1 : RShp (embedTy t1)) (out2 : RShp (embedTy t2))
    (x : Option (LShp (.prod t1 t2) × WorkP × List FuelTag)) :
    checkHon2 out1 out2 (x.map (fun r => (lToR (.prod t1 t2) r.1, r.2))) =
      checkHon2L (lOfR t1 out1) (lOfR t2 out2) x := by
  rcases x with _ | ⟨⟨s1, s2⟩, wp, _ | ⟨_, _⟩⟩
  · rfl
  · change (RShp.le (embedTy t1) (lToR t1 s1) out1 && RShp.le (embedTy t2) (lToR t2 s2) out2) = _
    simp only [lLe_toR_ofR, checkHon2L, lLeF_eq]
  · rfl

private theorem checkShort_map_toR {t : PT} (x : Option (LShp t × WorkP × List FuelTag)) :
    checkShort (x.map (fun r => (lToR t r.1, r.2))) = checkShortL x := by
  rcases x with _ | ⟨s, wp, _ | ⟨_, _⟩⟩ <;> rfl

private theorem checkFin_map_toR (c0 cOn cOn2 : ℕ)
    (x : Option (LShp .bool × WorkP × List FuelTag)) :
    checkFin c0 cOn cOn2 (x.map (fun r => (lToR .bool r.1, r.2))) = checkFinL c0 cOn cOn2 x := by
  rcases x with _ | ⟨s, wp, _ | ⟨_, _⟩⟩ <;>
    simp [checkFin, checkFinL, PqAuthRegimeArms.wpOkFin, fWpOkG_eq]

private theorem evalCompR_rawHmLift1 {a b : PT} (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval) (ts : List FuelTag)
    (s : RShp (embedTy a)) (c : Comp pqxdhOps hmI [a] b) :
    evalCompR pqPrfHmacIface H true ts (.cons s .nil) (rawHmLift1 c) =
      (evalLegCompFast hmI rfl (legHmQryEval H) true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) := by
  have hEnv : lEnvToR (.cons (lOfR a s) .nil) = .cons s .nil := by
    simp only [lEnvToR, lToR_ofR]
  exact ((congrArg (fun ε => evalCompR pqPrfHmacIface H true ts ε (rawHmLift1 c)) hEnv.symm).trans
    (evalCompR_mapComp_tlPrfHmac H hSmp true c ts (.cons (lOfR a s) .nil))).trans
    (congrArg (Option.map _) (evalLegCompFast_eq hmI rfl (legHmQryEval H) true c ts (.cons (lOfR a s) .nil)).symm)

private theorem evalCompR_mapPrim1 {a b : PT} (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval) (ts : List FuelTag)
    (s : RShp (embedTy a)) (c : Comp pqxdhOps primI [a] b) :
    evalCompR pqPrfHmacIface H true ts (.cons s .nil)
        (mapComp tlPrfHmac (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c)) =
      (evalLegCompFast primI rfl (legPrimQryEval H) true c ts (lOfR a s, ())).map
        (fun r => (lToR b r.1, r.2)) := by
  have hEnv : lEnvToR (.cons (lOfR a s) .nil) = .cons s .nil := by
    simp only [lEnvToR, lToR_ofR]
  exact ((congrArg (fun ε => evalCompR pqPrfHmacIface H true ts ε _) hEnv.symm).trans
    (evalCompR_mapComp_tlPrfHmac H hSmp true _ ts (.cons (lOfR a s) .nil))).trans
    (congrArg (Option.map _) ((evalLegCompRec_liftPrimComp H true c ts _).trans
      (evalLegCompFast_eq primI rfl (legPrimQryEval H) true c ts (.cons (lOfR a s) .nil)).symm))

private theorem checkWp1_rawHmLift1 {a b : PT} (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval)
    (c : Comp pqxdhOps hmI [a] b) (ts : List FuelTag)
    (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1L (lOfR b outS) c0 c1 c2 c3
      (evalLegCompFast hmI rfl (legHmQryEval H) true c ts (lOfR a s, ())) = true) :
    checkWp1 outS c0 c1 c2 c3
      (evalCompR pqPrfHmacIface H true ts (.cons s .nil) (rawHmLift1 c)) = true := by
  rw [evalCompR_rawHmLift1 H hSmp ts s c, checkWp1_map_toR]; exact h

private theorem checkHon1_rawHmLift1 {a b : PT} (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval)
    (c : Comp pqxdhOps hmI [a] b) (ts : List FuelTag)
    (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (h : checkHon1L (lOfR b outS)
      (evalLegCompFast hmI rfl (legHmQryEval H) true c ts (lOfR a s, ())) = true) :
    checkHon1 outS
      (evalCompR pqPrfHmacIface H true ts (.cons s .nil) (rawHmLift1 c)) = true := by
  rw [evalCompR_rawHmLift1 H hSmp ts s c, checkHon1_map_toR]; exact h

private theorem checkShort_rawHmLift1 {a b : PT} (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval)
    (c : Comp pqxdhOps hmI [a] b) (ts : List FuelTag)
    (s : RShp (embedTy a))
    (h : checkShortL
      (evalLegCompFast hmI rfl (legHmQryEval H) true c ts (lOfR a s, ())) = true) :
    checkShort (evalCompR pqPrfHmacIface H true ts (.cons s .nil) (rawHmLift1 c)) = true := by
  rw [evalCompR_rawHmLift1 H hSmp ts s c, checkShort_map_toR]; exact h

private theorem checkFin_rawHmLift1 {a : PT} (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval)
    (c : Comp pqxdhOps hmI [a] .bool) (ts : List FuelTag)
    (s : RShp (embedTy a)) (c0 cOn cOn2 : ℕ)
    (h : checkFinL c0 cOn cOn2
      (evalLegCompFast hmI rfl (legHmQryEval H) true c ts (lOfR a s, ())) = true) :
    checkFin c0 cOn cOn2
      (evalCompR pqPrfHmacIface H true ts (.cons s .nil) (rawHmLift1 c)) = true := by
  rw [evalCompR_rawHmLift1 H hSmp ts s c, checkFin_map_toR]; exact h

private theorem checkWp2_intBaseC {arg : PT} (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval)
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (ts : List FuelTag) (s : RShp (embedTy (.prod authM5StateTy arg)))
    (out1 : RShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy))
    (out2 : RShp (embedTy authM5StateTy))
    (c0 c1 c2 c3 : ℕ)
    (h : checkWp2L (lOfR _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy out1) (lOfR authM5StateTy out2) c0 c1 c2 c3
      (evalLegCompFast primI rfl (legPrimQryEval H) true
        (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
          letV (.snd (.var (.succ .zero))) fun x => step mst x)
        ts (lOfR (.prod authM5StateTy arg) s, ())) = true) :
    checkWp2 out1 out2 c0 c1 c2 c3
      (evalCompR pqPrfHmacIface H true ts (.cons s .nil) (intBaseC step)) = true := by
  rw [intBaseC, evalCompR_mapPrim1 H hSmp ts s, checkWp2_map_toR]; exact h

private theorem checkHon2_intBaseC {arg : PT} (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval)
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (ts : List FuelTag) (s : RShp (embedTy (.prod authM5StateTy arg)))
    (out1 : RShp (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy))
    (out2 : RShp (embedTy authM5StateTy))
    (h : checkHon2L (lOfR _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authRespTy out1) (lOfR authM5StateTy out2)
      (evalLegCompFast primI rfl (legPrimQryEval H) true
        (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
          letV (.snd (.var (.succ .zero))) fun x => step mst x)
        ts (lOfR (.prod authM5StateTy arg) s, ())) = true) :
    checkHon2 out1 out2
      (evalCompR pqPrfHmacIface H true ts (.cons s .nil) (intBaseC step)) = true := by
  rw [intBaseC, evalCompR_mapPrim1 H hSmp ts s, checkHon2_map_toR]; exact h

private theorem checkShort_intBaseC {arg : PT} (H : RIfHooks pqPrfHmacIface)
    (hSmp : H.smpEval = PqAuthRegimePrim.authAtomicSmpEval)
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (ts : List FuelTag) (s : RShp (embedTy (.prod authM5StateTy arg)))
    (h : checkShortL
      (evalLegCompFast primI rfl (legPrimQryEval H) true
        (letV (Γ := [.prod authM5StateTy arg]) (.fst (.var .zero)) fun mst =>
          letV (.snd (.var (.succ .zero))) fun x => step mst x)
        ts (lOfR (.prod authM5StateTy arg) s, ())) = true) :
    checkShort (evalCompR pqPrfHmacIface H true ts (.cons s .nil) (intBaseC step)) = true := by
  rw [intBaseC, evalCompR_mapPrim1 H hSmp ts s, checkShort_map_toR]; exact h

end FastRecEval

private theorem eval_intInitLeg_dom (S : Setup) (b : QueryBudget) :
    checkWp1 ((), (intM5StShpW n0N, intArmShpW n0N)) 100 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true [] (.cons () .nil)
        (rawHmLift1 (m5IntInitLegC S b))) = true :=
  checkWp1_rawHmLift1 pqHmHooksDom rfl (m5IntInitLegC S b) [] () _ 100 0 0 0 (by krfl)

private theorem eval_intInitLeg_hon (S : Setup) (b : QueryBudget) :
    checkHon1 ((), (intM5StShpH n0N, intArmShpH n0N))
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [] (.cons () .nil)
        (rawHmLift1 (m5IntInitLegC S b))) = true :=
  checkHon1_rawHmLift1 pqHmHooksHonest rfl (m5IntInitLegC S b) [] () _ (by krfl)

private theorem eval_intInitTail_dom :
    checkWp1 ((), ((intM5StShpW n0N, roBothAvlShpW n0N), intArmShpW n0N)) 700000 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true []
        (.cons ((), (intM5StShpW n0N, intArmShpW n0N)) (.cons () .nil)) intInitTailC) = true := by
  rw [evalCompR_eq_rec]; krfl

private theorem eval_intInitTail_hon :
    checkHon1 ((), ((intM5StShpH n0N, roBothAvlShpW n0N), intArmShpH n0N))
      (evalCompR pqPrfHmacIface pqHmHooksHonest true []
        (.cons ((), (intM5StShpH n0N, intArmShpH n0N)) (.cons () .nil)) intInitTailC) = true := by
  rw [evalCompR_eq_rec]; krfl

private theorem eval_intFin_dom (K : ℕ) :
    checkFin 0 400000000 10000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true tsFin (.cons (intArmShpW n0N) .nil)
        (rawHmLift1 (m5IntFinishLegC K))) = true :=
  checkFin_rawHmLift1 pqHmHooksDom rfl (m5IntFinishLegC K) tsFin _ 0 400000000 10000000 (by krfl)

private theorem eval_intRo_dom (cap : ℕ) :
    checkWp2 respOffOutW ((intM5StShpW nNext, roBothAvlShpW nNext), intArmShpW nNext)
      600000 0 0 15000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true [cK, cK]
        (.cons bMaxM (.cons ((intM5StShpW n0N, roBothAvlShpW n0N), intArmShpW n0N) .nil))
        (intRoArmBodyC cap)) = true := by
  rw [evalCompR_eq_rec]; krfl

private theorem eval_intRo_hon (cap : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) ((intM5StShpH nNext, roBothAvlShpW nNext), intArmShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [cK, cK]
        (.cons bMaxM (.cons ((intM5StShpH n0N, roBothAvlShpW n0N), intArmShpH n0N) .nil))
        (intRoArmBodyC cap)) = true := by
  refine (congrArg (checkHon2 _ _) (evalCompR_eq_rec _ _ _ _ _ _)).trans ?_; krfl

private theorem eval_intRoRoot_dom (cap : ℕ) :
    checkWp2 respOffOutW ((intM5StShpW nNext, roBothAvlShpW nNext), intArmShpW nNext)
      600000 0 0 15000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true [cK, cK]
        (.cons (bMaxM, bMaxM) (.cons ((intM5StShpW n0N, roBothAvlShpW n0N), intArmShpW n0N) .nil))
        (intRoRootArmBodyC cap)) = true := by
  rw [evalCompR_eq_rec]; krfl

private theorem eval_intRoRoot_hon (cap : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) ((intM5StShpH nNext, roBothAvlShpW nNext), intArmShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [cK, cK]
        (.cons (bMaxM, bMaxM) (.cons ((intM5StShpH n0N, roBothAvlShpW n0N), intArmShpH n0N) .nil))
        (intRoRootArmBodyC cap)) = true := by
  refine (congrArg (checkHon2 _ _) (evalCompR_eq_rec _ _ _ _ _ _)).trans ?_; krfl

private theorem eval_intSyncBody_dom (cap : ℕ) :
    checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) cap)) = true := by
  rw [evalCompR_eq_rec]; krfl

private theorem eval_intSyncBody_hon (cap : ℕ) :
    checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface pqHmHooksHonest true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) cap)) = true := by
  rw [evalCompR_eq_rec]; krfl

private theorem eval_intBase_dom (K : ℕ) :
    checkWp2 intRespOnOutW (intM5StShpW nNext) 20000000 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true [o1] (.cons (intM5StShpW n0N, n0N) .nil)
        (intBaseC fun mst u => m5InitPrin1KeyB false K mst u)) = true ∧
    checkWp2 intRespOnOutW (intM5StShpW nNext) 1000000 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true [o1, o1] (.cons (intM5StShpW n0N, n0N) .nil)
        (intBaseC fun mst u => m5CorruptB false K mst u)) = true ∧
    checkWp2 intRespOnOutW (intM5StShpW nNext) 85000000 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true [o1, o1] (.cons (intM5StShpW n0N, (n0N, n0N)) .nil)
        (intBaseC fun mst x => m5GenSpkB false K mst x)) = true ∧
    checkWp2 intRespOnOutW (intM5StShpW nNext) 20000000 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true [o1] (.cons (intM5StShpW n0N, (n0N, (n0N, n0N))) .nil)
        (intBaseC fun mst x => m5GenOpkB false K mst x)) = true ∧
    checkWp2 intRespOnOutW (intM5StShpW nNext) 80000000 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true [] (.cons (intM5StShpW n0N, bMaxM) .nil)
        (intBaseC fun mst sk => m5RegisterB false mst sk)) = true :=
  ⟨checkWp2_intBaseC pqHmHooksDom rfl (fun mst u => m5InitPrin1KeyB false K mst u) _ _ _ _ _ _ _ _ (by krfl),
   checkWp2_intBaseC pqHmHooksDom rfl (fun mst u => m5CorruptB false K mst u) _ _ _ _ _ _ _ _ (by krfl),
   checkWp2_intBaseC pqHmHooksDom rfl (fun mst x => m5GenSpkB false K mst x) _ _ _ _ _ _ _ _ (by krfl),
   checkWp2_intBaseC pqHmHooksDom rfl (fun mst x => m5GenOpkB false K mst x) _ _ _ _ _ _ _ _ (by krfl),
   checkWp2_intBaseC pqHmHooksDom rfl (fun mst sk => m5RegisterB false mst sk) _ _ _ _ _ _ _ _ (by krfl)⟩

private theorem eval_intBase_short (K : ℕ) :
    checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true [o1] (.cons (intM5StShpW n0N, n0N) .nil)
      (intBaseC fun mst u => m5InitPrin1KeyB false K mst u)) = true ∧
    checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true [o1, o1] (.cons (intM5StShpW n0N, n0N) .nil)
      (intBaseC fun mst u => m5CorruptB false K mst u)) = true ∧
    checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true [o1, o1] (.cons (intM5StShpW n0N, (n0N, n0N)) .nil)
      (intBaseC fun mst x => m5GenSpkB false K mst x)) = true ∧
    checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true [o1] (.cons (intM5StShpW n0N, (n0N, (n0N, n0N))) .nil)
      (intBaseC fun mst x => m5GenOpkB false K mst x)) = true ∧
    checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true [] (.cons (intM5StShpW n0N, bMaxM) .nil)
      (intBaseC fun mst sk => m5RegisterB false mst sk)) = true :=
  ⟨checkShort_intBaseC pqHmHooksShort rfl (fun mst u => m5InitPrin1KeyB false K mst u) _ _ (by krfl),
   checkShort_intBaseC pqHmHooksShort rfl (fun mst u => m5CorruptB false K mst u) _ _ (by krfl),
   checkShort_intBaseC pqHmHooksShort rfl (fun mst x => m5GenSpkB false K mst x) _ _ (by krfl),
   checkShort_intBaseC pqHmHooksShort rfl (fun mst x => m5GenOpkB false K mst x) _ _ (by krfl),
   checkShort_intBaseC pqHmHooksShort rfl (fun mst sk => m5RegisterB false mst sk) _ _ (by krfl)⟩

private theorem eval_intBase_hon (K : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) (intM5StShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [o1] (.cons (intM5StShpH n0N, n0N) .nil)
        (intBaseC fun mst u => m5InitPrin1KeyB false K mst u)) = true ∧
    checkHon2 (respBaseOutH S) (intM5StShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [o1, o1] (.cons (intM5StShpH n0N, n0N) .nil)
        (intBaseC fun mst u => m5CorruptB false K mst u)) = true ∧
    checkHon2 (respBaseOutH S) (intM5StShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [o1, o1] (.cons (intM5StShpH n0N, (n0N, n0N)) .nil)
        (intBaseC fun mst x => m5GenSpkB false K mst x)) = true ∧
    checkHon2 (respBaseOutH S) (intM5StShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [o1] (.cons (intM5StShpH n0N, (n0N, (n0N, n0N))) .nil)
        (intBaseC fun mst x => m5GenOpkB false K mst x)) = true ∧
    checkHon2 (respBaseOutH S) (intM5StShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [] (.cons (intM5StShpH n0N, bMaxM) .nil)
        (intBaseC fun mst sk => m5RegisterB false mst sk)) = true :=
  ⟨checkHon2_intBaseC pqHmHooksHonest rfl (fun mst u => m5InitPrin1KeyB false K mst u) _ _ _ _ (by krfl),
   checkHon2_intBaseC pqHmHooksHonest rfl (fun mst u => m5CorruptB false K mst u) _ _ _ _ (by krfl),
   checkHon2_intBaseC pqHmHooksHonest rfl (fun mst x => m5GenSpkB false K mst x) _ _ _ _ (by krfl),
   checkHon2_intBaseC pqHmHooksHonest rfl (fun mst x => m5GenOpkB false K mst x) _ _ _ _ (by krfl),
   checkHon2_intBaseC pqHmHooksHonest rfl (fun mst sk => m5RegisterB false mst sk) _ _ _ _ (by krfl)⟩

private def fLinLeAtMaxM (k : ℕ) (b : LinB) : Bool :=
  fLe (b.c + b.aM * 116508) k

private theorem fLinLeAtMaxM_eq (k : ℕ) (b : LinB) :
    fLinLeAtMaxM k b = PqAuthRegimePrim.linLeAtMaxM k b := by
  apply Bool.eq_iff_iff.mpr
  simp only [fLinLeAtMaxM, PqAuthRegimePrim.linLeAtMaxM, fLe_iff, decide_eq_true_eq]

private noncomputable def fPrimDomChk :
    (t : _root_.SignalPqxdh.LegacyCosted.PTag) → LShp (primI.dom t) → Bool
  | .x25519, (a, b) => fLinFitsOk a && fLinFitsOk b
  | .x25519Base, a | .pow8, a | .isCanonical, a | .sigPkGen, a | .kemKeyGen, a
  | .hkdfDerive96 _, a | .chainKdfSeed, a | .chainKdfNext, a => fLinFitsOk a
  | .sigSign _, (a, (b, c)) | .sigVerify _, (a, (b, c)) => fLinFitsOk a && (fLinFitsOk b && fLinFitsOk c)
  | .kemEncaps, (a, b) | .kemDecaps, (a, b) | .rootCreateChain, (a, b) => fLinFitsOk a && fLinFitsOk b
  | .deriveMsgKeys _, (a, (_, b)) => fLinFitsOk a && fLinFitsOk b
  | .spqrInitSend _ _, (bk, br) =>
      fLinLeAtMaxM 32 bk && fLinLeAtMaxM 32 br && (fLinFitsOk bk && fLinFitsOk br)
  | .spqrInitRecv _ _, (bk, bm) =>
      fLinLeAtMaxM 32 bk && fLinLeAtMaxM 131072 bm && (fLinFitsOk bk && fLinFitsOk bm)
  | .aeadEnc _ _ _, ((bk1, (bk2, bk3)), (bad, bpt))
  | .aeadDec _ _ _, ((bk1, (bk2, bk3)), (bad, bpt)) =>
      fLinLeAtMaxM 131072 bpt && ((fLinFitsOk bk1 && (fLinFitsOk bk2 && fLinFitsOk bk3)) && (fLinFitsOk bad && fLinFitsOk bpt))

private noncomputable def fPrimShortChk :
    (t : _root_.SignalPqxdh.LegacyCosted.PTag) → LShp (primI.dom t) → Bool
  | .spqrInitSend _ _, (bk, br) => fLinLeAtMaxM 32 bk && fLinLeAtMaxM 32 br
  | .spqrInitRecv _ _, (bk, bm) => fLinLeAtMaxM 32 bk && fLinLeAtMaxM 131072 bm
  | .aeadEnc _ _ _, ((bk1, (bk2, bk3)), (bad, bpt))
  | .aeadDec _ _ _, ((bk1, (bk2, bk3)), (bad, bpt)) =>
      fLinLeAtMaxM 16384 bk1 && fLinLeAtMaxM 16384 bk2 && fLinLeAtMaxM 16384 bk3 &&
      fLinLeAtMaxM 180000 bad && fLinLeAtMaxM 131072 bpt
  | _, _ => true

private noncomputable def fPrimQryDom :
    (t : _root_.SignalPqxdh.LegacyCosted.PTag) → LShp (primI.dom t) → Option (LShp (primI.cod t) × WorkP)
  | t, a =>
      if fPrimDomChk t a then
        match t with
        | .x25519 => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inl .x25519)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inl .x25519),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inl .x25519)) + 192 + 14326) (49 * b.aM))
        | .x25519Base => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inl .x25519Base)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inl .x25519Base),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inl .x25519Base)) + 192 + 14326) (49 * b.aM))
        | .pow8 => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inl .pow8)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inl .pow8),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inl .pow8)) + 192 + 14326) (49 * b.aM))
        | .isCanonical => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inl .isCanonical)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inl .isCanonical),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inl .isCanonical)) + 192 + 14326) (49 * b.aM))
        | .sigPkGen => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inl .sigPkGen)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inl .sigPkGen),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inl .sigPkGen)) + 192 + 14326) (49 * b.aM))
        | .sigSign m => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inl (.sigSign m))) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inl (.sigSign m)),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inl (.sigSign m))) + 192 + 14326) (49 * b.aM))
        | .sigVerify m => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inl (.sigVerify m))) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inl (.sigVerify m)),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inl (.sigVerify m))) + 192 + 14326) (49 * b.aM))
        | .kemKeyGen => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inl .kemKeyGen)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inl .kemKeyGen),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inl .kemKeyGen)) + 192 + 14326) (49 * b.aM))
        | .kemEncaps => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inl .kemEncaps)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inl .kemEncaps),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inl .kemEncaps)) + 192 + 14326) (49 * b.aM))
        | .kemDecaps => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inl .kemDecaps)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inl .kemDecaps),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inl .kemDecaps)) + 192 + 14326) (49 * b.aM))
        | .hkdfDerive96 w => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inl (.hkdfDerive96 w))) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inl (.hkdfDerive96 w)),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inl (.hkdfDerive96 w))) + 192 + 14326) (49 * b.aM))
        | .rootCreateChain => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inr .rootCreateChain)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr .rootCreateChain),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inr .rootCreateChain)) + 192 + 14326) (49 * b.aM))
        | .chainKdfSeed => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inr .chainKdfSeed)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr .chainKdfSeed),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inr .chainKdfSeed)) + 192 + 14326) (49 * b.aM))
        | .chainKdfNext => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inr .chainKdfNext)) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr .chainKdfNext),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inr .chainKdfNext)) + 192 + 14326) (49 * b.aM))
        | .spqrInitSend p c => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inr (.spqrInitSend p c))) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr (.spqrInitSend p c)),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inr (.spqrInitSend p c))) + 192 + 14326) (49 * b.aM))
        | .spqrInitRecv p c => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inr (.spqrInitRecv p c))) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr (.spqrInitRecv p c)),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inr (.spqrInitRecv p c))) + 192 + 14326) (49 * b.aM))
        | .deriveMsgKeys s => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inr (.deriveMsgKeys s))) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr (.deriveMsgKeys s)),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inr (.deriveMsgKeys s))) + 192 + 14326) (49 * b.aM))
        | .aeadEnc a' m c => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inr (.aeadEnc a' m c))) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr (.aeadEnc a' m c)),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inr (.aeadEnc a' m c))) + 192 + 14326) (49 * b.aM))
        | .aeadDec a' c m => let b := PqAuthRegimePrim.prfHmacBitCap (.inl (.inr (.aeadDec a' c m))) a
            some (PqAuthRegimePrim.authPTagWorstOut (.inr (.aeadDec a' c m)),
              WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inl (.inr (.aeadDec a' c m))) + 192 + 14326) (49 * b.aM))
      else none

private noncomputable def fHmQryDom :
    (g : _root_.SignalPqxdh.LegacyCosted.PTag ⊕ ℕ+) → LShp (hmI.dom g) → Option (LShp (hmI.cod g) × WorkP)
  | .inl t, a => fPrimQryDom t a
  | .inr s, a =>
      if fLinFitsOk a then
        let b : LinB := ⟨2 + 9 * a.c, 9 * a.aM⟩
        some (LinB.const 14563,
          WorkP.lin (49 * b.c + 68 * PqQuerySerG.auPrfHmacCapG PqCanonSimHoles.authAnsCap (.inr s) + 192 + 14326) (49 * b.aM))
      else none

private noncomputable def fPrimQryShort :
    (t : _root_.SignalPqxdh.LegacyCosted.PTag) → LShp (primI.dom t) → Option (LShp (primI.cod t) × WorkP)
  | t, a =>
      if fPrimShortChk t a then
        match t with
        | .x25519 => some (PqAuthRegimePrim.authPTagShortOut (.inl .x25519), WorkP.zero)
        | .x25519Base => some (PqAuthRegimePrim.authPTagShortOut (.inl .x25519Base), WorkP.zero)
        | .pow8 => some (PqAuthRegimePrim.authPTagShortOut (.inl .pow8), WorkP.zero)
        | .isCanonical => some (PqAuthRegimePrim.authPTagShortOut (.inl .isCanonical), WorkP.zero)
        | .sigPkGen => some (PqAuthRegimePrim.authPTagShortOut (.inl .sigPkGen), WorkP.zero)
        | .sigSign m => some (PqAuthRegimePrim.authPTagShortOut (.inl (.sigSign m)), WorkP.zero)
        | .sigVerify m => some (PqAuthRegimePrim.authPTagShortOut (.inl (.sigVerify m)), WorkP.zero)
        | .kemKeyGen => some (PqAuthRegimePrim.authPTagShortOut (.inl .kemKeyGen), WorkP.zero)
        | .kemEncaps => some (PqAuthRegimePrim.authPTagShortOut (.inl .kemEncaps), WorkP.zero)
        | .kemDecaps => some (PqAuthRegimePrim.authPTagShortOut (.inl .kemDecaps), WorkP.zero)
        | .hkdfDerive96 w => some (PqAuthRegimePrim.authPTagShortOut (.inl (.hkdfDerive96 w)), WorkP.zero)
        | .rootCreateChain => some (PqAuthRegimePrim.authPTagShortOut (.inr .rootCreateChain), WorkP.zero)
        | .chainKdfSeed => some (PqAuthRegimePrim.authPTagShortOut (.inr .chainKdfSeed), WorkP.zero)
        | .chainKdfNext => some (PqAuthRegimePrim.authPTagShortOut (.inr .chainKdfNext), WorkP.zero)
        | .spqrInitSend p c => some (PqAuthRegimePrim.authPTagShortOut (.inr (.spqrInitSend p c)), WorkP.zero)
        | .spqrInitRecv p c => some (PqAuthRegimePrim.authPTagShortOut (.inr (.spqrInitRecv p c)), WorkP.zero)
        | .deriveMsgKeys s => some (PqAuthRegimePrim.authPTagShortOut (.inr (.deriveMsgKeys s)), WorkP.zero)
        | .aeadEnc a' m c => some (PqAuthRegimePrim.authPTagShortOut (.inr (.aeadEnc a' m c)), WorkP.zero)
        | .aeadDec a' c m => some (PqAuthRegimePrim.authPTagShortOut (.inr (.aeadDec a' c m)), WorkP.zero)
      else none

private noncomputable def fHmQryShort :
    (g : _root_.SignalPqxdh.LegacyCosted.PTag ⊕ ℕ+) → LShp (hmI.dom g) → Option (LShp (hmI.cod g) × WorkP)
  | .inl t, a => fPrimQryShort t a
  | .inr _, _ => some (LinB.const 14563, WorkP.zero)

private noncomputable def fPrimQryHon :
    (t : _root_.SignalPqxdh.LegacyCosted.PTag) → LShp (primI.dom t) → Option (LShp (primI.cod t) × WorkP)
  | .x25519, _ | .x25519Base, _ | .pow8, _ | .sigPkGen, _
  | .chainKdfSeed, _ | .chainKdfNext, _ => some (LinB.const 32, WorkP.zero)
  | .isCanonical, _ | .sigVerify _, _ => some (BoolAbs.top, WorkP.zero)
  | .sigSign _, _ => some (LinB.const 64, WorkP.zero)
  | .kemKeyGen, _ => some ((LinB.const 1568, LinB.const 3168), WorkP.zero)
  | .kemEncaps, _ => some ((.any, (LinB.const 32, LinB.const 1568)), WorkP.zero)
  | .kemDecaps, (_, bct) =>
      let o := if Nat.beq bct.aM 0 && fLe (bct.c + 1) 1568 then (.none, LinB.const 0) else (.any, LinB.const 32)
      some (o, WorkP.zero)
  | .hkdfDerive96 _, _ => some ((LinB.const 32, (LinB.const 32, LinB.const 32)), WorkP.zero)
  | .rootCreateChain, _ => some ((LinB.const 32, LinB.const 32), WorkP.zero)
  | .deriveMsgKeys _, _ => some ((LinB.const 32, (LinB.const 32, LinB.const 16)), WorkP.zero)
  | .spqrInitSend _ _, (bk, br) =>
      let cap := LinB.add bk (LinB.add br (LinB.const 8128))
      if fLinFitsOk cap then some ((.any, (cap, ((.any, LinB.const 32), cap))), WorkP.zero) else none
  | .spqrInitRecv _ _, (bk, bm) =>
      let cap := LinB.add bk (LinB.add bm (LinB.const 8160))
      if fLinFitsOk cap then some ((.any, (cap, (.any, LinB.const 32))), WorkP.zero) else none
  | .aeadEnc _ _ _, (_, (_, bpt)) =>
      let cap := LinB.add bpt (LinB.const 24)
      if fLinFitsOk cap then some (cap, WorkP.zero) else none
  | .aeadDec _ _ _, (_, (_, bct)) =>
      if fLinFitsOk bct then some ((.any, bct), WorkP.zero) else none

private noncomputable def fHmQryHon :
    (g : _root_.SignalPqxdh.LegacyCosted.PTag ⊕ ℕ+) → LShp (hmI.dom g) → Option (LShp (hmI.cod g) × WorkP)
  | .inl t, a => fPrimQryHon t a
  | .inr _, _ => some (LinB.const 32, WorkP.zero)

private theorem linFitsOk_const_true {c : ℕ} (hc : c ≤ 16777216) : LinB.fitsOk (LinB.const c) = true := by
  rw [← fLinFitsOk_eq]
  simp only [fLinFitsOk, LinB.const, matchBool_and_true, fLe_raw]
  exact ⟨hc, by omega⟩

private theorem fPrimQryDom_eq (t : _root_.SignalPqxdh.LegacyCosted.PTag) (a : LShp (primI.dom t)) :
    fPrimQryDom t a = legPrimQryEval pqHmHooksDom t a := by
  have hite {α : Type} {c1 c2 : Bool} {x : α} (h : c1 = c2) :
      (if c1 = true then some x else none) = (if c2 = true then some x else none) := by
    rw [h]
  cases t with
  | x25519Base | pow8 | isCanonical | sigPkGen | kemKeyGen | hkdfDerive96 _ | chainKdfSeed | chainKdfNext =>
      exact hite ((fLinFitsOk_eq a).trans (Bool.true_and _).symm)
  | x25519 | kemEncaps | kemDecaps | rootCreateChain =>
      rcases a with ⟨a1, a2⟩
      exact hite ((congrArg₂ (· && ·) (fLinFitsOk_eq a1) (fLinFitsOk_eq a2)).trans (Bool.true_and _).symm)
  | sigSign _ | sigVerify _ =>
      rcases a with ⟨a1, a2, a3⟩
      exact hite ((congrArg₂ (· && ·) (fLinFitsOk_eq a1)
        (congrArg₂ (· && ·) (fLinFitsOk_eq a2) (fLinFitsOk_eq a3))).trans (Bool.true_and _).symm)
  | deriveMsgKeys _ =>
      rcases a with ⟨a1, _, a3⟩
      exact hite ((congrArg₂ (· && ·) (fLinFitsOk_eq a1)
        ((fLinFitsOk_eq a3).trans (Bool.true_and _).symm)).trans (Bool.true_and _).symm)
  | spqrInitSend _ _ =>
      rcases a with ⟨bk, br⟩
      exact hite (congrArg₂ (· && ·)
        (congrArg₂ (· && ·) (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 32 br))
        (congrArg₂ (· && ·) (fLinFitsOk_eq bk) (fLinFitsOk_eq br)))
  | spqrInitRecv _ _ =>
      rcases a with ⟨bk, bm⟩
      exact hite (congrArg₂ (· && ·)
        (congrArg₂ (· && ·) (fLinLeAtMaxM_eq 32 bk) (fLinLeAtMaxM_eq 131072 bm))
        (congrArg₂ (· && ·) (fLinFitsOk_eq bk) (fLinFitsOk_eq bm)))
  | aeadEnc a' m c =>
      rcases a with ⟨⟨bk1, bk2, bk3⟩, ⟨bad, bpt⟩⟩
      have hcond :
          fPrimDomChk (.aeadEnc a' m c) ((bk1, bk2, bk3), bad, bpt) =
            (PqAuthRegimePrim.prfHmacArgChkDom (.inl (.inr (.aeadEnc a' m c))) ((bk1, bk2, bk3), bad, bpt) &&
              RShp.capsOk (pqPrfHmacIface.dom (.inl (.inr (.aeadEnc a' m c)))) ((bk1, bk2, bk3), bad, bpt)) := by
        dsimp only [fPrimDomChk, PqAuthRegimePrim.prfHmacArgChkDom, PqAuthRegimePrim.authPTagArgChkDom,
          pqPrfHmacIface, _root_.SignalPqxdh.Costed.pqAuthPrimIface, _root_.SignalPqxdh.Costed.AuthPTag.dom,
          _root_.SignalPqxdh.Costed.FirstMsgPTag.dom, _root_.SignalPqxdh.Costed.msgKeysT,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk]
        exact congrArg₂ (· && ·) (fLinLeAtMaxM_eq 131072 bpt)
          (congrArg₂ (· && ·)
            (congrArg₂ (· && ·) (fLinFitsOk_eq bk1) (congrArg₂ (· && ·) (fLinFitsOk_eq bk2) (fLinFitsOk_eq bk3)))
            (congrArg₂ (· && ·) (fLinFitsOk_eq bad) (fLinFitsOk_eq bpt)))
      exact hite hcond
  | aeadDec a' c m =>
      rcases a with ⟨⟨bk1, bk2, bk3⟩, ⟨bad, bpt⟩⟩
      have hcond :
          fPrimDomChk (.aeadDec a' c m) ((bk1, bk2, bk3), bad, bpt) =
            (PqAuthRegimePrim.prfHmacArgChkDom (.inl (.inr (.aeadDec a' c m))) ((bk1, bk2, bk3), bad, bpt) &&
              RShp.capsOk (pqPrfHmacIface.dom (.inl (.inr (.aeadDec a' c m)))) ((bk1, bk2, bk3), bad, bpt)) := by
        dsimp only [fPrimDomChk, PqAuthRegimePrim.prfHmacArgChkDom, PqAuthRegimePrim.authPTagArgChkDom,
          pqPrfHmacIface, _root_.SignalPqxdh.Costed.pqAuthPrimIface, _root_.SignalPqxdh.Costed.AuthPTag.dom,
          _root_.SignalPqxdh.Costed.FirstMsgPTag.dom, _root_.SignalPqxdh.Costed.msgKeysT,
          RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk]
        exact congrArg₂ (· && ·) (fLinLeAtMaxM_eq 131072 bpt)
          (congrArg₂ (· && ·)
            (congrArg₂ (· && ·) (fLinFitsOk_eq bk1) (congrArg₂ (· && ·) (fLinFitsOk_eq bk2) (fLinFitsOk_eq bk3)))
            (congrArg₂ (· && ·) (fLinFitsOk_eq bad) (fLinFitsOk_eq bpt)))
      exact hite hcond

private theorem fHmQryDom_eq (g : _root_.SignalPqxdh.LegacyCosted.PTag ⊕ ℕ+) (a : LShp (hmI.dom g)) :
    fHmQryDom g a = legHmQryEval pqHmHooksDom g a := by
  rcases g with t | s
  · exact fPrimQryDom_eq t a
  · have hite {α : Type} {c1 c2 : Bool} {x : α} (h : c1 = c2) :
        (if c1 = true then some x else none) = (if c2 = true then some x else none) := by
      rw [h]
    exact hite ((fLinFitsOk_eq a).trans (Bool.true_and _).symm)

private theorem fPrimQryShort_eq (t : _root_.SignalPqxdh.LegacyCosted.PTag) (a : LShp (primI.dom t)) :
    fPrimQryShort t a = legPrimQryEval pqHmHooksShort t a := by
  cases t with
  | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
      dsimp only [fPrimQryShort, fPrimShortChk, legPrimQryEval, pqHmHooksShort,
        PqAuthRegimePrim.prfHmacShortEval, PqAuthRegimePrim.prfHmacArgChkShort,
        PqAuthRegimePrim.auShortPTagChk, PqAuthRegimePrim.authPTagArgChkOf,
        PqAuthRegimePrim.prfHmacShortOut]
      simp only [fLinLeAtMaxM_eq]; rfl
  | _ => rfl

private theorem fHmQryShort_eq (g : _root_.SignalPqxdh.LegacyCosted.PTag ⊕ ℕ+) (a : LShp (hmI.dom g)) :
    fHmQryShort g a = legHmQryEval pqHmHooksShort g a := by
  rcases g with t | s
  · exact fPrimQryShort_eq t a
  · rfl

private theorem fPrimQryHon_eq (t : _root_.SignalPqxdh.LegacyCosted.PTag) (a : LShp (primI.dom t)) :
    fPrimQryHon t a = legPrimQryEval pqHmHooksHonest t a := by
  have h0 : LinB.fitsOk (LinB.const 0) = true := linFitsOk_const_true (by omega)
  have h16 : LinB.fitsOk (LinB.const 16) = true := linFitsOk_const_true (by omega)
  have h32 : LinB.fitsOk (LinB.const 32) = true := linFitsOk_const_true (by omega)
  have h64 : LinB.fitsOk (LinB.const 64) = true := linFitsOk_const_true (by omega)
  have h1568 : LinB.fitsOk (LinB.const 1568) = true := linFitsOk_const_true (by omega)
  have h3168 : LinB.fitsOk (LinB.const 3168) = true := linFitsOk_const_true (by omega)
  cases t with
  | x25519 | x25519Base | pow8 | sigPkGen | chainKdfSeed | chainKdfNext =>
      simp only [fPrimQryHon, legPrimQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
        PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, h32, ↓reduceIte]; rfl
  | isCanonical | sigVerify _ => rfl
  | sigSign _ =>
      simp only [fPrimQryHon, legPrimQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
        PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, h64, ↓reduceIte]; rfl
  | kemKeyGen =>
      simp only [fPrimQryHon, legPrimQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
        PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, h1568, h3168, Bool.and_self, ↓reduceIte]; rfl
  | kemEncaps =>
      simp only [fPrimQryHon, legPrimQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
        PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, h32, h1568, Bool.and_self, ↓reduceIte]; rfl
  | kemDecaps =>
      rcases a with ⟨_, bct⟩
      have hc : (Nat.beq bct.aM 0 && fLe (bct.c + 1) 1568) = (bct.aM == 0 && bct.c < 1568) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, Nat.beq_eq, fLe_iff, beq_iff_eq, decide_eq_true_eq]
        omega
      dsimp only [fPrimQryHon, legPrimQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
        PqAuthRegimePrim.authPTagHonestOut]
      rw [hc]
      change some (if (bct.aM == 0 && decide (bct.c < 1568)) = true then (OptTag.none, LinB.const 0) else (OptTag.any, LinB.const 32), WorkP.zero) =
        if LinB.fitsOk (if (bct.aM == 0 && decide (bct.c < 1568)) = true then (OptTag.none, LinB.const 0) else (OptTag.any, LinB.const 32)).2 then
          some (if (bct.aM == 0 && decide (bct.c < 1568)) = true then (OptTag.none, LinB.const 0) else (OptTag.any, LinB.const 32), WorkP.zero)
        else none
      cases (bct.aM == 0 && decide (bct.c < 1568))
      · change some ((OptTag.any, LinB.const 32), WorkP.zero) =
          if LinB.fitsOk (LinB.const 32) then some ((OptTag.any, LinB.const 32), WorkP.zero) else none
        rw [h32]; rfl
      · change some ((OptTag.none, LinB.const 0), WorkP.zero) =
          if LinB.fitsOk (LinB.const 0) then some ((OptTag.none, LinB.const 0), WorkP.zero) else none
        rw [h0]; rfl
  | hkdfDerive96 _ | rootCreateChain =>
      simp only [fPrimQryHon, legPrimQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
        PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, h32, Bool.and_self, ↓reduceIte]; rfl
  | deriveMsgKeys _ =>
      simp only [fPrimQryHon, legPrimQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
        PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, h32, h16, Bool.and_self, ↓reduceIte]; rfl
  | spqrInitSend _ _ =>
      rcases a with ⟨bk, br⟩
      dsimp only [fPrimQryHon, legPrimQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
        PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk]
      simp only [fLinFitsOk_eq, h32, Bool.true_and, Bool.and_self]; rfl
  | spqrInitRecv _ _ =>
      rcases a with ⟨bk, bm⟩
      dsimp only [fPrimQryHon, legPrimQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
        PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk]
      simp only [fLinFitsOk_eq, h32, Bool.and_true]; rfl
  | aeadEnc _ _ _ =>
      rcases a with ⟨_, ⟨_, bpt⟩⟩
      dsimp only [fPrimQryHon, legPrimQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
        PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk]
      simp only [fLinFitsOk_eq]; rfl
  | aeadDec _ _ _ =>
      rcases a with ⟨_, ⟨_, bct⟩⟩
      dsimp only [fPrimQryHon, legPrimQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
        PqAuthRegimePrim.authPTagHonestOut, RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk]
      simp only [fLinFitsOk_eq]; rfl

private theorem fHmQryHon_eq (g : _root_.SignalPqxdh.LegacyCosted.PTag ⊕ ℕ+) (a : LShp (hmI.dom g)) :
    fHmQryHon g a = legHmQryEval pqHmHooksHonest g a := by
  rcases g with t | s
  · exact fPrimQryHon_eq t a
  · cases s
    have h32 : LinB.fitsOk (LinB.const 32) = true := linFitsOk_const_true (by omega)
    simp only [fHmQryHon, legHmQryEval, pqHmHooksHonest, PqAuthRegimePrim.prfHmacHonestOut,
      _root_.SignalPqxdh.Costed.hmacPrfOracle,
      RShp.capsOk, PqAuthRegimeDomain.BaseShp.capsOk, h32, ↓reduceIte]; rfl

private theorem evalLegCompFast_congr_qry {ι : Type} {T : OracleSpec ι}
    (I : Iface SignalPqxdh.LegacyCosted.pqSig T)
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    {q1 q2 : (g : I.Tag) → LShp (I.dom g) → Option (LShp (I.cod g) × WorkP)}
    (hq : ∀ g a, q1 g a = q2 g a) (litNat : Bool) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps I Γ t) (ts : List FuelTag) (ε : FEnv Γ) :
    evalLegCompFast I hsmp q1 litNat c ts ε = evalLegCompFast I hsmp q2 litNat c ts ε := by
  have hf : q1 = q2 := funext fun g => funext fun a => hq g a
  subst hf; rfl

private inductive HmQMode | dom | short | hon

private noncomputable def evalHmM (m : HmQMode) {Γ : List PT} {t : PT} (c : Comp pqxdhOps hmI Γ t)
    (ts : List FuelTag) (ε : FEnv Γ) : Option (LShp t × WorkP × List FuelTag) :=
  evalLegCompFast hmI rfl (match m with | .dom => fHmQryDom | .short => fHmQryShort | .hon => fHmQryHon) true c ts ε

private noncomputable def evalPrimM (m : HmQMode) {Γ : List PT} {t : PT} (c : Comp pqxdhOps primI Γ t)
    (ts : List FuelTag) (ε : FEnv Γ) : Option (LShp t × WorkP × List FuelTag) :=
  evalLegCompFast primI rfl (match m with | .dom => fPrimQryDom | .short => fPrimQryShort | .hon => fPrimQryHon) true c ts ε

private theorem evalHmM_bind (m : HmQMode) {Γ : List PT} {a b : PT}
    (c : Comp pqxdhOps hmI Γ a) (k : Comp pqxdhOps hmI (a :: Γ) b) (ts : List FuelTag) (ε : FEnv Γ) :
    evalHmM m (.bind c k) ts ε =
      optB (evalHmM m c ts ε) (fun rc =>
        optB (evalHmM m k rc.2.2 (rc.1, ε)) (fun rk =>
          some (rk.1, fWorkAdd rc.2.1 rk.2.1, rk.2.2))) := by cases m <;> rfl

private theorem evalHmM_ite (m : HmQMode) {Γ : List PT} {t : PT}
    (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps hmI Γ t) (ts : List FuelTag) (ε : FEnv Γ) :
    evalHmM m (.ite b c d) ts ε =
      optB (evalLegExprFast true b ts ε) (fun rb =>
        optB (evalHmM m c rb.2.2 ε) (fun rc =>
          optB (evalHmM m d rc.2.2 ε) (fun rd =>
            match rb.1 with
            | BoolAbs.bot => some (lBot t, rb.2.1, rd.2.2) | BoolAbs.tt => some (rc.1, fWorkAdd rb.2.1 rc.2.1, rd.2.2)
            | BoolAbs.ff => some (rd.1, fWorkAdd rb.2.1 rd.2.1, rd.2.2)
            | BoolAbs.top => some (lJoinF t rc.1 rd.1, fWorkAdd rb.2.1 (fWorkJoin rc.2.1 rd.2.1), rd.2.2)))) := by cases m <;> rfl

private theorem evalHmM_caseOpt (m : HmQMode) {Γ : List PT} {a t : PT}
    (e : Expr pqxdhOps Γ (.opt a)) (n : Comp pqxdhOps hmI Γ t) (s : Comp pqxdhOps hmI (a :: Γ) t)
    (ts : List FuelTag) (ε : FEnv Γ) :
    evalHmM m (.caseOpt e n s) ts ε =
      optB (evalLegExprFast true e ts ε) (fun re =>
        optB (evalHmM m n re.2.2 ε) (fun rn =>
          optB (evalHmM m s rn.2.2 (re.1.2, ε)) (fun rs =>
            match re.1.1 with
            | .bot => some (lBot t, re.2.1, rs.2.2) | .none => some (rn.1, fWorkAdd re.2.1 rn.2.1, rs.2.2)
            | .some => some (rs.1, fWorkAdd re.2.1 rs.2.1, rs.2.2)
            | .any => some (lJoinF t rn.1 rs.1, fWorkAdd re.2.1 (fWorkJoin rn.2.1 rs.2.1), rs.2.2)))) := by cases m <;> rfl

private theorem evalHmM_caseSum (m : HmQMode) {Γ : List PT} {a b t : PT}
    (e : Expr pqxdhOps Γ (.sum a b)) (l : Comp pqxdhOps hmI (a :: Γ) t) (r : Comp pqxdhOps hmI (b :: Γ) t)
    (ts : List FuelTag) (ε : FEnv Γ) :
    evalHmM m (.caseSum e l r) ts ε =
      optB (evalLegExprFast true e ts ε) (fun re =>
        optB (evalHmM m l re.2.2 (re.1.2.1, ε)) (fun rl =>
          optB (evalHmM m r rl.2.2 (re.1.2.2, ε)) (fun rr =>
            match re.1.1 with
            | .bot => some (lBot t, re.2.1, rr.2.2) | .inl => some (rl.1, fWorkAdd re.2.1 rl.2.1, rr.2.2)
            | .inr => some (rr.1, fWorkAdd re.2.1 rr.2.1, rr.2.2)
            | .any => some (lJoinF t rl.1 rr.1, fWorkAdd re.2.1 (fWorkJoin rl.2.1 rr.2.1), rr.2.2)))) := by cases m <;> rfl

private theorem evalHmM_liftPrimComp (m : HmQMode) {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps primI Γ t) (ts : List FuelTag) (ε : FEnv Γ) :
    evalHmM m (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c) ts ε =
      evalPrimM m c ts ε := by
  cases m
  · exact (evalLegCompFast_congr_qry hmI rfl fHmQryDom_eq true _ ts ε).trans
      ((evalLegCompFast_liftPrimComp pqHmHooksDom true c ts ε).trans
        (evalLegCompFast_congr_qry primI rfl fPrimQryDom_eq true c ts ε).symm)
  · exact (evalLegCompFast_congr_qry hmI rfl fHmQryShort_eq true _ ts ε).trans
      ((evalLegCompFast_liftPrimComp pqHmHooksShort true c ts ε).trans
        (evalLegCompFast_congr_qry primI rfl fPrimQryShort_eq true c ts ε).symm)
  · exact (evalLegCompFast_congr_qry hmI rfl fHmQryHon_eq true _ ts ε).trans
      ((evalLegCompFast_liftPrimComp pqHmHooksHonest true c ts ε).trans
        (evalLegCompFast_congr_qry primI rfl fPrimQryHon_eq true c ts ε).symm)

private theorem checkWp1_rawHmLift1_dom {a b : PT} (c : Comp pqxdhOps hmI [a] b) (ts : List FuelTag)
    (s : RShp (embedTy a)) (outS : RShp (embedTy b)) (c0 c1 c2 c3 : ℕ)
    (h : checkWp1L (lOfR b outS) c0 c1 c2 c3 (evalHmM .dom c ts (lOfR a s, ())) = true) :
    checkWp1 outS c0 c1 c2 c3
      (evalCompR pqPrfHmacIface pqHmHooksDom true ts (.cons s .nil) (rawHmLift1 c)) = true :=
  checkWp1_rawHmLift1 pqHmHooksDom rfl c ts s outS c0 c1 c2 c3
    ((congrArg (checkWp1L (lOfR b outS) c0 c1 c2 c3)
      (evalLegCompFast_congr_qry hmI rfl fHmQryDom_eq true c ts _)).symm.trans h)

private theorem checkHon1_rawHmLift1_hon {a b : PT} (c : Comp pqxdhOps hmI [a] b) (ts : List FuelTag)
    (s : RShp (embedTy a)) (outS : RShp (embedTy b))
    (h : checkHon1L (lOfR b outS) (evalHmM .hon c ts (lOfR a s, ())) = true) :
    checkHon1 outS
      (evalCompR pqPrfHmacIface pqHmHooksHonest true ts (.cons s .nil) (rawHmLift1 c)) = true :=
  checkHon1_rawHmLift1 pqHmHooksHonest rfl c ts s outS
    ((congrArg (checkHon1L (lOfR b outS))
      (evalLegCompFast_congr_qry hmI rfl fHmQryHon_eq true c ts _)).symm.trans h)

private theorem checkShort_rawHmLift1_short {a b : PT} (c : Comp pqxdhOps hmI [a] b) (ts : List FuelTag)
    (s : RShp (embedTy a))
    (h : checkShortL (evalHmM .short c ts (lOfR a s, ())) = true) :
    checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true ts (.cons s .nil) (rawHmLift1 c)) = true :=
  checkShort_rawHmLift1 pqHmHooksShort rfl c ts s
    ((congrArg checkShortL
      (evalLegCompFast_congr_qry hmI rfl fHmQryShort_eq true c ts _)).symm.trans h)

private theorem checkFin_rawHmLift1_dom {a : PT} (c : Comp pqxdhOps hmI [a] .bool) (ts : List FuelTag)
    (s : RShp (embedTy a)) (c0 cOn cOn2 : ℕ)
    (h : checkFinL c0 cOn cOn2 (evalHmM .dom c ts (lOfR a s, ())) = true) :
    checkFin c0 cOn cOn2
      (evalCompR pqPrfHmacIface pqHmHooksDom true ts (.cons s .nil) (rawHmLift1 c)) = true :=
  checkFin_rawHmLift1 pqHmHooksDom rfl c ts s c0 cOn cOn2
    ((congrArg (checkFinL c0 cOn cOn2)
      (evalLegCompFast_congr_qry hmI rfl fHmQryDom_eq true c ts _)).symm.trans h)

private theorem eval_intSend_dom (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkWp1 (t := embedTy RSIntArmH)
      (((intRespOnOutW, intM5StShpW nNext), intArmShpW nNext), intIdealShpW nNext)
      6180000000 150000000 250000 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true tsSend
        (env1 ((((intM5StShpW n0N, intArmShpW n0N), sendShW), intIdealShpW n0N)))
        (rawHmLift1 (m5IntSendHC S F opk))) = true := by
  refine checkWp1_rawHmLift1_dom (m5IntSendHC S F opk) tsSend _ _ _ _ _ _ ?_
  cases opk <;> krfl

private theorem eval_intSend_short (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true tsSend
      (env1 ((((intM5StShpW n0N, intArmShpW n0N), sendShW), intIdealShpW n0N)))
      (rawHmLift1 (m5IntSendHC S F opk))) = true := by
  refine checkShort_rawHmLift1_short (m5IntSendHC S F opk) tsSend _ ?_
  cases opk <;> krfl

private theorem eval_intSend_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon1 (t := embedTy RSIntArmH)
      (((intRespSendOutH S, intM5StShpH nNext), intArmShpH nNext), intIdealShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true tsSend
        (env1 ((((intM5StShpH n0N, intArmShpH n0N), sendShH), intIdealShpH n0N)))
        (rawHmLift1 (m5IntSendHC S F opk))) = true := by
  refine checkHon1_rawHmLift1_hon (m5IntSendHC S F opk) tsSend _ _ ?_
  cases opk <;> krfl

private theorem eval_intRecv_dom (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkWp1 (t := embedTy RSIntArm) ((intRespOnOutW, intM5StShpW nNext), intArmShpW nNext)
      3300000000 900000000 250000 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true (tsRecv opk)
        (env1 ((((intM5StShpW n0N, intArmShpW n0N), recvShW), intIdealShpW n0N)))
        (rawHmLift1 (m5IntRecvHC S F opk))) = true := by
  refine checkWp1_rawHmLift1_dom (m5IntRecvHC S F opk) (tsRecv opk) _ _ _ _ _ _ ?_
  cases opk <;> krfl

private theorem eval_intRecv_short32 (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true (tsRecv opk)
      (env1 ((((intM5StShpW n0N, intArmShpW n0N), recvShLen32), intIdealShpW n0N)))
      (rawHmLift1 (m5IntRecvHC S F opk))) = true := by
  refine checkShort_rawHmLift1_short (m5IntRecvHC S F opk) (tsRecv opk) _ ?_
  cases opk <;> krfl

private theorem eval_intRecv_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon1 (t := embedTy RSIntArm) ((respRecvOutH S, intM5StShpH nNext), intArmShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true (tsRecv opk)
        (env1 ((((intM5StShpH n0N, intArmShpH n0N), recvShH), intIdealShpH n0N)))
        (rawHmLift1 (m5IntRecvHC S F opk))) = true := by
  refine checkHon1_rawHmLift1_hon (m5IntRecvHC S F opk) (tsRecv opk) _ _ ?_
  cases opk <;> krfl

private theorem eval_intRecv_hon_st (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon1 (t := embedTy RSIntArm)
      ((RShp.join authRespAtomicTy intRespOnOutW (respRecvOutH S), intM5StShpH nNext), intArmShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true (tsRecv opk)
        (env1 ((((intM5StShpH n0N, intArmShpH n0N), recvShW), intIdealShpH n0N)))
        (rawHmLift1 (m5IntRecvHC S F opk))) = true := by
  refine checkHon1_rawHmLift1_hon (m5IntRecvHC S F opk) (tsRecv opk) _ _ ?_
  cases opk <;> krfl

private theorem eval_intRecv_shortKem_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon1 (t := embedTy RSIntArm)
      ((respRecvShortKemOutH S, intM5StShpH nNext), intArmShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true (tsRecv opk)
        (env1 ((((intM5StShpH n0N, intArmShpH n0N), recvShShortH), intIdealShpH n0N)))
        (rawHmLift1 (m5IntRecvHC S F opk))) = true := by
  refine checkHon1_rawHmLift1_hon (m5IntRecvHC S F opk) (tsRecv opk) _ _ ?_
  cases opk <;> krfl

private theorem lits_intBase (K : ℕ) :
    compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC fun mst u => m5InitPrin1KeyB false K mst u) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC fun mst u => m5CorruptB false K mst u) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC fun mst x => m5GenSpkB false K mst x) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC fun mst x => m5GenOpkB false K mst x) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC fun mst sk => m5RegisterB false mst sk) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [compLitsLeBI_mapComp_tlPrfHmac, legCompLitsLeB_liftPrimComp]; krfl)

private theorem lits_intMisc (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLitsLeBI pqPrfHmacIface rfl 4096 intInitTailC = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intRoArmBodyC F.K_cap) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intRoRootArmBodyC F.K_cap) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (syncBodyC (I := pqPrfHmacIface) F.K_cap) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (rawHmLift1 (m5IntFinishLegC F.K_on)) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (rawHmLift1 (m5IntSendHC S F opk)) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (rawHmLift1 (m5IntRecvHC S F opk)) = true := by
  refine ⟨by rw [compLitsLeBI_eq_rec]; krfl, by rw [compLitsLeBI_eq_rec]; krfl,
    by rw [compLitsLeBI_eq_rec]; krfl, by rw [compLitsLeBI_eq_rec]; krfl,
    by rw [rawHmLift1, compLitsLeBI_mapComp_tlPrfHmac]; krfl, ?_, ?_⟩
  · rw [rawHmLift1, compLitsLeBI_mapComp_tlPrfHmac]
    unfold m5IntSendHC m5IntASendTailHC m5IntSSendTailHC
    simp only [letV, letC, bindV, caseOptV, caseSumV, legCompLitsLeB_bind, legCompLitsLeB_ite,
      legCompLitsLeB_caseOpt, legCompLitsLeB_caseSum, legCompLitsLeB_liftPrimComp]
    cases opk <;> krfl
  · rw [rawHmLift1, compLitsLeBI_mapComp_tlPrfHmac]
    unfold m5IntRecvHC m5IntBRecvSchedC
    simp only [letV, letC, bindV, caseOptV, caseSumV, legCompLitsLeB_bind,
      legCompLitsLeB_caseOpt, legCompLitsLeB_caseSum, legCompLitsLeB_liftPrimComp]
    cases opk <;> krfl

private theorem lits_intInitLeg (S : Setup) (b : QueryBudget) :
    CompNatLitsOk pqPrfHmacIface (intN0 b 0) (AuthAtomicSmpOk (intN0 b 0))
      (rawHmLift1 (m5IntInitLegC S b)) := by
  have hN : 3 * b.q_total ≤ intN0 b 0 := by unfold intN0; omega
  have hA : intArmMA S b ≤ b.q_total := Nat.min_le_left _ _
  have hS : intArmMS S b ≤ b.q_total := Nat.min_le_left _ _
  have hB : intArmMB S b ≤ b.q_total := Nat.min_le_left _ _
  dsimp only [rawHmLift1, m5IntInitLegC, bindV, letV, letC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v, sampleChal, natLt, armAMk, armSMk, armBMk,
    emptyMuE, muMk, mapComp, mapExpr, mapSampCast, CompNatLitsOk, PqAuthRegimeExpr.ExprNatLitsOk,
    AuthAtomicSmpOk]
  refine ⟨⟨by dsimp only [AuthAtomicSmpOk]; omega, trivial⟩, ⟨trivial, trivial⟩,
    ⟨⟨⟨trivial, by omega⟩, ⟨trivial, trivial, trivial, by omega, trivial, trivial, trivial, trivial⟩,
      ⟨⟨trivial, by omega⟩, ⟨⟨trivial, by omega⟩, by omega, trivial, trivial⟩,
       ⟨⟨⟨trivial, by omega⟩, by omega⟩, trivial, trivial, trivial, trivial⟩⟩⟩,
     ⟨trivial, ?_, trivial⟩⟩⟩
  exact compNatLitsOk_of_leBI pqPrfHmacIface rfl (intN0_ge32 b 0)
    (.ret (mapExpr (emptyAuthM5StateE (Γ := [.bool, .nat, .unit]) (.var .zero)))) (by krfl)

private theorem capsOk_intBase (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqPrfHmacIface (intBaseC fun mst u => m5InitPrin1KeyB false F.K_on mst u)) [o1] ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (intBaseC fun mst u => m5CorruptB false F.K_on mst u)) [o1, o1] ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (intBaseC fun mst x => m5GenSpkB false F.K_on mst x)) [o1, o1] ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (intBaseC fun mst x => m5GenOpkB false F.K_on mst x)) [o1] ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (intBaseC fun mst sk => m5RegisterB false mst sk)) [] := by
  refine ⟨capsOk_of_rawEq ?_, capsOk_of_rawEq ?_, capsOk_of_rawEq ?_,
    capsOk_of_rawEq ?_, capsOk_of_rawEq ?_⟩ <;>
    (rw [compLoopCaps_mapComp_tlPrfHmac, legCompLoopCaps_liftPrimComp]; krfl)

private theorem capsOk_intRoSync (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqPrfHmacIface (intRoArmBodyC F.K_cap)) [cK, cK] ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (intRoRootArmBodyC F.K_cap)) [cK, cK] ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (syncBodyC (I := pqPrfHmacIface) F.K_cap)) tsSync ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntFinishLegC F.K_on))) tsFin := by
  refine ⟨capsOk_of_rawEq (by rw [compLoopCaps_eq_rec]; krfl),
    capsOk_of_rawEq (by rw [compLoopCaps_eq_rec]; krfl),
    capsOk_of_rawEq (by rw [compLoopCaps_eq_rec]; krfl),
    capsOk_of_rawEq (by rw [rawHmLift1, compLoopCaps_mapComp_tlPrfHmac]; krfl)⟩

private theorem capsOk_intSend (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntSendHC S F opk))) tsSend := by
  have hle : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  have hEq : compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntSendHC S F opk)) =
      [F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh,
       F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on,
       F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_ro, F.K_ro,
       F.K_on, F.K_on, F.K_on, F.K_on] := by
    rw [rawHmLift1, compLoopCaps_mapComp_tlPrfHmac]
    unfold m5IntSendHC m5IntASendTailHC m5IntSSendTailHC
    simp only [letV, letC, bindV, caseOptV, caseSumV, legCompLoopCaps_bind, legCompLoopCaps_ite,
      legCompLoopCaps_caseOpt, legCompLoopCaps_caseSum, legCompLoopCaps_liftPrimComp]
    cases opk <;> krfl
  rw [hEq]; simp [CapsOk, FuelTag.eval, tsSend, o1, r1, hle]

private theorem capsOk_intRecv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntRecvHC S F opk))) (tsRecv opk) := by
  have hle : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  have hEq : compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntRecvHC S F opk)) =
      ([F.K_on, min F.K_on S.N_dh] ++ List.replicate (if opk then 5 else 4) F.K_on ++
       [min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_ro, F.K_ro] ++ List.replicate 6 F.K_on ++
       [F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_on, F.K_on] ++
       List.replicate 4 (min F.K_on S.N_dh)) := by
    rw [rawHmLift1, compLoopCaps_mapComp_tlPrfHmac]
    unfold m5IntRecvHC m5IntBRecvSchedC
    simp only [letV, letC, bindV, caseOptV, caseSumV, legCompLoopCaps_bind,
      legCompLoopCaps_caseOpt, legCompLoopCaps_caseSum, legCompLoopCaps_liftPrimComp]
    cases opk <;> krfl
  rw [hEq]; cases opk <;> simp [CapsOk, FuelTag.eval, tsRecv, o1, r1, hle]

private theorem tagsSmall_int {N0 : ℕ} (hN : 1 ≤ N0) (opk : Bool) :
    TagsSmall N0 tsSend ∧ TagsSmall N0 (tsRecv opk) ∧ TagsSmall N0 tsFin ∧
    TagsSmall N0 tsSync ∧ TagsSmall N0 [cK, cK] ∧ TagsSmall N0 [o1] ∧ TagsSmall N0 [o1, o1] := by
  refine ⟨tagsSmall_std hN tsSend (by simp [tsSend]), ?_, tagsSmall_std hN tsFin (by simp [tsFin]),
    tagsSmall_std hN tsSync (by simp [tsSync]), tagsSmall_std hN [cK, cK] (by simp),
    tagsSmall_std hN [o1] (by simp), tagsSmall_std hN [o1, o1] (by simp)⟩
  cases opk <;> exact tagsSmall_std hN _ (by simp [tsRecv])

private theorem compQPred_prfHmacInRange_of_queriesIn :
    ∀ {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t),
      QueriesIn (PrfHmacTagInRange tightWidths) c →
      compQPred (prfHmacTagInRangeB tightWidths) c = true
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g _, h => by
      dsimp only [compQPred, prfHmacTagInRangeB]
      dsimp only [QueriesIn, PrfHmacTagInRange, CanonComp.AuthPTagInRange] at h
      rcases g with (t0 | t0) | _
      · cases t0 <;> first | rfl | exact decide_eq_true h
      · cases t0 <;> first | rfl | exact decide_eq_true h
      · exact decide_eq_true h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      simp only [compQPred, Bool.and_eq_true]
      exact ⟨compQPred_prfHmacInRange_of_queriesIn c h.1,
        compQPred_prfHmacInRange_of_queriesIn k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      compQPred_prfHmacInRange_of_queriesIn b h

private theorem int_inRange_all (S : Setup) (b : QueryBudget) :
    compQPred (prfHmacTagInRangeB tightWidths) (prfHmacM5_1KeyKindProgH S b).init = true ∧
    compQPred (prfHmacTagInRangeB tightWidths) (prfHmacM5_1KeyKindProgH S b).handle = true ∧
    compQPred (prfHmacTagInRangeB tightWidths) (prfHmacM5_1KeyKindProgH S b).finish = true :=
  let h := intM5H_inRange S b
  ⟨compQPred_prfHmacInRange_of_queriesIn _ h.init,
   compQPred_prfHmacInRange_of_queriesIn _ h.handle,
   compQPred_prfHmacInRange_of_queriesIn _ h.finish⟩

private theorem int_ops_phases (S : Setup) (b : QueryBudget) :
    CompOps (fun o => pqAuthMFOpB o = true)
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)).init ∧
    CompOps (fun o => pqAuthMFOpB o = true)
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)).handle ∧
    CompOps (fun o => pqAuthMFOpB o = true)
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)).finish := by
  have h := intM5H_pqAuthMFOpB S b
  rw [← redOpsB_canonPrfHmacR_pqAuthMFOpB tightWidths] at h
  simp only [redOpsB, Bool.and_eq_true] at h
  exact ⟨compOps_of_compOpsB _ _ h.1, compOps_of_compOpsB _ _ h.2.1, compOps_of_compOpsB _ _ h.2.2⟩

private theorem int_domShort_canon {t : AuthPTag} {x : t.dom.denote}
    (h : AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) (.inl t) x) :
    AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) (.inl (CanonComp.canonAuthPTag tightWidths t))
      (canonDomCast tightWidths t x) := by
  rcases t with t0 | t0
  · cases t0 <;> trivial
  · cases t0 with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => exact h
    | _ => trivial

private theorem intOnWorkBound (S : Setup) (b : QueryBudget) (n : ℕ) (hq : 1 ≤ b.q_total)
    {c0 cOn cRo cCap : ℕ} (h0 : c0 ≤ 6200000000) (hOn : cOn ≤ 950000000)
    (hRo : cRo ≤ 300000) (hCap : cCap ≤ 25000000) :
    let F := FK S b
    c0 + cOn * F.K_on + cRo * F.K_ro + cCap * (2 * bits F.K_cap + 2) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (8800 * (authM5IntSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)) := by
  intro F
  have hKon : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hBits : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have h1 := Nat.mul_le_mul_right F.K_on hOn
  have h2 := Nat.mul_le_mul_right F.K_ro hRo
  have h3 := Nat.mul_le_mul_right (2 * bits F.K_cap + 2) hCap
  have h4 := Nat.mul_le_mul_left 950000000 hKon
  have h5 := Nat.mul_le_mul_left 300000 hKro
  have h6 : 25000000 * (2 * bits F.K_cap + 2) ≤ 50000000 * b.q_total + 200000000 := by
    clear * - hBits; omega
  refine le_min (by clear * - hq h0 h1 h2 h3 h4 h5 h6; omega) ?_
  have hSp : (authM5IntSplitNums S b).cOn =
      625500 + 155100 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
        (8500 * bits F.K_cap + 2100) := rfl
  rw [hSp]; clear * - h0 h1 h2 h3; omega

private theorem intOffWorkBound (S : Setup) (b : QueryBudget) (n : ℕ) (hq : 1 ≤ b.q_total)
    {c0 cCap : ℕ} (h0 : c0 ≤ 600000) (hCap : cCap ≤ 15000000) :
    let F := FK S b
    c0 + cCap * (2 * bits F.K_cap + 2) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10000 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000) := by
  intro F
  have hBits : bits F.K_cap ≤ b.q_total + 3 := ofBudget_bits_K_cap_le S b
  have h3 := Nat.mul_le_mul_right (2 * bits F.K_cap + 2) hCap
  have h6 : 15000000 * (2 * bits F.K_cap + 2) ≤ 30000000 * b.q_total + 120000000 := by
    clear * - hBits; omega
  have hSp : (authM5IntSplitNums S b).cOff = 4420 * bits F.K_cap + 1750 := rfl
  rw [hSp]
  exact le_min (by clear * - hq h0 h3 h6; omega) (by clear * - h0 h3; omega)

end RegimeCerts

/-! ## §3. Generic `pqPrfHmacIface` Cert Lifters & Phase Reachability (`init`, `finish`, `handle`) -/

section PhaseReach

private theorem compNatLitsOk_hm_of_leBI {N0 : ℕ} (hN : 4096 ≤ N0)
    {Γ t} (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    (h : compLitsLeBI pqPrfHmacIface rfl 4096 c = true) :
    CompNatLitsOk pqPrfHmacIface N0 (AuthAtomicSmpOk N0) c :=
  compNatLitsOk_of_leBI pqPrfHmacIface rfl hN c h

private theorem cert_hm_dom1 {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqPrfHmacIface Γ t}
    {outS : RShp t} {c0 c1 c2 c3 : ℕ}
    (hCert : checkWp1 outS c0 c1 c2 c3 (evalCompR pqPrfHmacIface pqHmHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfHmacIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqPrfHmacIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {P : t.denote → Prop} {cap : ℕ}
    (hP : ∀ y, SatW w M N0 outS y → P y)
    (hW : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    HmDomOk w c ρ P cap :=
  compOkAt_of_checkWp1 pqPrfHmacIface rfl hCtx (pqHmHooksDom_sound_plus hCtx.hw192 hM)
    hCert hCaps hSm hLits ρ hF hρ hP hW

private theorem cert_hm_dom2 {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqPrfHmacIface Γ (.prod t1 t2)}
    {out1 : RShp t1} {out2 : RShp t2} {c0 c1 c2 c3 : ℕ}
    (hCert : checkWp2 out1 out2 c0 c1 c2 c3 (evalCompR pqPrfHmacIface pqHmHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfHmacIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqPrfHmacIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {cap : ℕ} (hW : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    HmDomOk w c ρ
      (fun y => SatW w M N0 out1 y.1 ∧
        SatW w M N0 out2 y.2) cap :=
  compOkAt_of_checkWp2 pqPrfHmacIface rfl hCtx (pqHmHooksDom_sound_plus hCtx.hw192 hM)
    hCert hCaps hSm hLits ρ hF hρ (fun _ h1 h2 => ⟨h1, h2⟩) hW

private theorem cert_hm_short1 {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqPrfHmacIface Γ t}
    (hCert : checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfHmacIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqPrfHmacIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    HmQFit c ρ :=
  (compOkAt_of_checkShort pqPrfHmacIface rfl hCtx (pqHmHooksShort_sound hM)
    hCert hCaps hSm hLits ρ hF hρ).choose_spec.2.2.1

private theorem cert_hm_hon1 {w M N0 : ℕ} {F : AuthKindFuels} (hCtx : RegimeCtx w M N0 F)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqPrfHmacIface Γ t}
    {outS : RShp t}
    (hCert : checkHon1 outS (evalCompR pqPrfHmacIface pqHmHooksHonest true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfHmacIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqPrfHmacIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, HmHonOk w c ρ
      (fun y => SatW w M N0 outS y) cap :=
  compOkAt_of_checkHon1 pqPrfHmacIface rfl hCtx pqHmHooksHonest_sound
    hCert hCaps hSm hLits ρ hF hρ fun _ h => h

private theorem cert_hm_hon2 {w M N0 : ℕ} {F : AuthKindFuels} (hCtx : RegimeCtx w M N0 F)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqPrfHmacIface Γ (.prod t1 t2)}
    {out1 : RShp t1} {out2 : RShp t2}
    (hCert : checkHon2 out1 out2 (evalCompR pqPrfHmacIface pqHmHooksHonest true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqPrfHmacIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqPrfHmacIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, HmHonOk w c ρ
      (fun y => SatW w M N0 out1 y.1 ∧
        SatW w M N0 out2 y.2) cap :=
  compOkAt_of_checkHon2 pqPrfHmacIface rfl hCtx pqHmHooksHonest_sound
    hCert hCaps hSm hLits ρ hF hρ fun _ h1 h2 => ⟨h1, h2⟩

private theorem compOkAt_intBaseArm {S : Setup} {w : ℕ} {A : AnsPred pqPrfHmacIface}
    {Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqPrfHmacIface} {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    {Γ : List (Ty pqAtomicSig)} (av : (embedTy arg).denote) (s : intShadowStHTy.denote) (ρ : Env Γ)
    {P1 : (embedTy RSM5).denote → Prop} {Pout : (authRespAtomicTy.prod intShadowStHTy).denote → Prop}
    {cap : ℕ} (hCore : CompOkAt pqPrfHmacIface w A Q W (intBaseC step) (.cons (s.1.1.1, av) .nil) P1 cap)
    (hF : EnvFitsW w sEnc (.cons av (.cons s ρ)))
    (hRet : ∀ y, P1 y → Pout (y.1, ((y.2, s.1.1.2), s.1.2), s.2)) :
    CompOkAt pqPrfHmacIface w A Q W (shadowArmC (sh := shA) (m5IntBaseArmC S step))
      (.cons av (.cons s ρ)) Pout cap := by
  have hInner : CompOkAt pqPrfHmacIface w A Q W (m5IntBaseArmC S step) (.cons av (.cons s.1 ρ))
      (fun u => Pout (u.1, u.2, s.2)) (cap + 0) :=
    compOkAt_bind ⟨hF.1, hF.2.1.1, hF.2.2⟩
      (compOkAt_liftM5Comp1_raw tlPrfHmac
        (liftPrimComp (letV (.fst (.var .zero)) fun mst =>
          letV (.snd (.var (.succ .zero))) fun x => step mst x))
        (.pair (.fst (.fst .v1)) .v0) (.cons av (.cons s.1 ρ))
        ⟨hF.1, hF.2.1.1, hF.2.2⟩ ⟨trivial, trivial⟩ rfl hCore)
      fun y _ hy => compOkAt_ret ⟨trivial, ⟨trivial, trivial⟩, trivial⟩ (hRet y hy) (by rfl)
  exact compOkAt_mono (compOkAt_shadowArmC (m5IntBaseArmC S step) av s.1 s.2 ρ hF hInner)
    (fun ⟨_, _, _⟩ ⟨h1, h2⟩ => by dsimp only at h2; subst h2; exact h1) (by omega)

private theorem compOkAt_intSync_dom {S : Setup} {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508) (hN : 4096 ≤ N0)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy)) (avlE : Expr pqAtomicOps Γ roBothAvlTy)
    (hF1 : exprFitsW w sEnc rmE ρ) (hF2 : exprFitsW w sEnc avlE ρ)
    (hX1 : exprWork (pqHmRawSiteDPlus w).f rmE ρ = 0) (hX2 : exprWork (pqHmRawSiteDPlus w).f avlE ρ = 0)
    (hRm : SatW w M N0 (intRespOnOutW, intM5StShpW nNext) (rmE.eval ρ))
    (hAvl : SatW w M N0 (roBothAvlShpW n0N) (avlE.eval ρ)) :
    HmDomOk w
      (syncM5ShadowRespC (I := pqPrfHmacIface) F.K_cap rmE avlE) ρ
      (fun p => SatW w M N0 intRespOnOutW p.1 ∧
        SatW w M N0 (intM5StShpW nNext, roBothAvlShpW nNext) p.2)
      (1000000 + 25000000 * (2 * bits F.K_cap + 2)) :=
  compOkAt_mono (compOkAt_syncM5ShadowResp (I := pqPrfHmacIface)
    (fun z hz hzs =>
      cert_hm_dom1 hCtx hM (eval_intSyncBody_dom F.K_cap) (capsOk_intRoSync F).2.2.1
        (tagsSmall_int (by omega) true).2.2.2.1
        (compNatLitsOk_hm_of_leBI hN _ (lits_intMisc S F true).2.2.2.1)
        (.cons z .nil) ⟨hz, trivial⟩ ⟨hzs, trivial⟩
        (cap := 1000000 + 25000000 * (2 * bits F.K_cap + 2)) (fun _ h => h) (by clear * -; omega))
    ρ hF rmE avlE hF1 hF2 hX1 hX2
    hRm.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hRm.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hAvl)
    (fun _ ⟨h1, h2, h3⟩ => ⟨h1.symm ▸ hRm.1, h2.symm ▸ hRm.2, h3⟩) le_rfl

private theorem compOkAt_intSync_hon {S : Setup} {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0) (rS : RShp authRespAtomicTy)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy)) (avlE : Expr pqAtomicOps Γ roBothAvlTy)
    (hF1 : exprFitsW w sEnc rmE ρ) (hF2 : exprFitsW w sEnc avlE ρ)
    (hX1 : exprWork (pqHmHonestSiteD w).f rmE ρ = 0) (hX2 : exprWork (pqHmHonestSiteD w).f avlE ρ = 0)
    (hRm : SatW w M N0 (rS, intM5StShpH nNext) (rmE.eval ρ))
    (hAvl : SatW w M N0 (roBothAvlShpW n0N) (avlE.eval ρ)) :
    HmHonOk w
      (syncM5ShadowRespC (I := pqPrfHmacIface) F.K_cap rmE avlE) ρ
      (fun p => SatW w M N0 rS p.1 ∧
        SatW w M N0 (intM5StShpH nNext, roBothAvlShpW nNext) p.2)
      (1000000 + 25000000 * (2 * bits F.K_cap + 2)) :=
  compOkAt_mono (compOkAt_syncM5ShadowResp (I := pqPrfHmacIface)
    (fun z hz hzs =>
      compOkAt_of_checkWp1 pqPrfHmacIface rfl hCtx pqHmHooksHonest_sound
        (eval_intSyncBody_hon F.K_cap) (capsOk_intRoSync F).2.2.1 (tagsSmall_int (by omega) true).2.2.2.1
        (compNatLitsOk_hm_of_leBI hN _ (lits_intMisc S F true).2.2.2.1)
        (.cons z .nil) ⟨hz, trivial⟩ ⟨hzs, trivial⟩
        (cap := 1000000 + 25000000 * (2 * bits F.K_cap + 2)) (fun _ h => h) (by clear * -; omega))
    ρ hF rmE avlE hF1 hF2 hX1 hX2
    hRm.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hRm.2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hAvl)
    (fun _ ⟨h1, h2, h3⟩ => ⟨h1.symm ▸ hRm.1, h2.symm ▸ hRm.2, h3⟩) le_rfl

private theorem compOkAt_intRoAny {S : Setup} {w : ℕ} {A : AnsPred pqPrfHmacIface}
    {Q : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqPrfHmacIface} {a : Ty pqAtomicSig}
    {body : Comp pqAtomicOps pqPrfHmacIface [a, intShadowStTy] (.prod authRespAtomicTy intShadowStTy)}
    {bodyExt : Comp pqAtomicOps pqPrfHmacIface [a, intShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy intShadowStTy)}
    (hRen : compRename (renHead2 (Γ := [(authCodec S).Q])) body = bodyExt)
    (av : a.denote) (s : intShadowStHTy.denote) (qv : (authCodec S).Q.denote)
    {P1 : (authRespAtomicTy.prod intShadowStTy).denote → Prop}
    {Pout : (authRespAtomicTy.prod intShadowStHTy).denote → Prop} {cap : ℕ}
    (hBody : CompOkAt pqPrfHmacIface w A Q W body (.cons av (.cons s.1 .nil)) P1 cap)
    (hF : EnvFitsW w sEnc (.cons av (.cons s (.cons qv .nil))))
    (hRet : ∀ u, P1 u → Pout (u.1, u.2, s.2)) :
    CompOkAt pqPrfHmacIface w A Q W (shadowArmC (sh := shA) bodyExt)
      (.cons av (.cons s (.cons qv .nil))) Pout cap :=
  compOkAt_mono
    (compOkAt_shadowArmC bodyExt av s.1 s.2 (.cons qv .nil) hF
      (hRen ▸ compOkAt_compRename_eq (renHead2 (Γ := [(authCodec S).Q]))
        (ρ := .cons av (.cons s.1 (.cons qv .nil))) rfl hBody))
    (fun ⟨_, _, _⟩ ⟨h1, h2⟩ => by dsimp only at h2; subst h2; exact hRet _ h1) le_rfl

private def IntReachW (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (c0 c1 : ℕ) (s : (canonAuIntM5R S b w hw0).σ.denote) : Prop :=
  SatW w 0 (intN0 b (c0 + c1)) (intStW n0N) s

private def IntHonStH (S : Setup) (b : QueryBudget) (w n : ℕ) (hw0 : 0 < w)
    (s : (canonAuIntM5R S b w hw0).σ.denote) : Prop :=
  ∃ N1 : ℕ, SatW w (n / 18) N1 (intStH n0N) s

/-! ### Phase 1: `init` (`dom`, `exactX`, `honest`) -/

private theorem mem_gsupp_wireEval_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t₁ t₂ : Ty pqAtomicSig}
    {c₁ : Comp pqAtomicOps I Γ t₁} {c₂ : Comp pqAtomicOps I (t₁ :: Γ) t₂}
    {ρ : Env Γ} {y : t₂.denote}
    (h : y ∈ gsupp I A (wireEval (.bind c₁ c₂) ρ)) :
    ∃ x ∈ gsupp I A (wireEval c₁ ρ), y ∈ gsupp I A (wireEval c₂ (.cons x ρ)) :=
  mem_gsupp_bind h

private theorem mem_gsupp_wireEval_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {y : t.denote}
    (h : y ∈ gsupp I A (wireEval (.ret e) ρ)) : y = e.eval ρ :=
  mem_gsupp_pure h

private theorem canonAuIntM5R_init_eq (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuIntM5R S b w hw).init =
      reSampC (pqBaseSampFn w hw)
        (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).init) := rfl

private theorem canonAuIntM5R_handle_eq (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuIntM5R S b w hw).handle =
      reSampC (pqBaseSampFn w hw)
        (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle) := rfl

section IrredIntInit
attribute [local irreducible] wireEval gsupp

private theorem int_init_all {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 := pos64 hs.1.1
    compFitsW w sEnc (pqHmReSampAns w hw0) (canonAuIntM5R S b w hw0).init (.cons () .nil) ∧
    (∀ v ∈ gsupp (auHmJ w hw0) (pqHmReSampAns w hw0)
        (wireEval (canonAuIntM5R S b w hw0).init (.cons () .nil)),
      IntReachW S b w hw0 0 0 v.2) ∧
    exactX (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuIntM5R S b w hw0).init (.cons () .nil) ≤ 1000000000 := by
  intro hw0; rw [canonAuIntM5R_init_eq]; let F := FK S b
  have hCtx : RegimeCtx w 0 (intN0 b 0) F := int_ctx hs (Nat.zero_le _) (Nat.zero_le _)
  have hN := intN0_ge32 b 0
  have hF0 : EnvFitsW w sEnc (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) := ⟨trivial, trivial⟩
  have hInitC : HmDomOk w
      (prfHmacM5InitC S b) (.cons (t := (.unit : Ty pqAtomicSig)) () .nil)
      (fun u => SatW w 0 (intN0 b 0) (t := (.prod .unit intShadowStTy)) ((), ((intM5StShpW n0N, roBothAvlShpW n0N), intArmShpW n0N)) u) 1000000000 :=
    compOkAt_mono (compOkAt_bind hF0
      (cert_hm_dom1 hCtx (Nat.zero_le _) (eval_intInitLeg_dom S b) trivial trivial
        (lits_intInitLeg S b) (.cons () .nil) hF0 ⟨trivial, trivial⟩
        (cap := 100) (fun _ h => h) (by omega))
      fun x hfx hx =>
        cert_hm_dom1 hCtx (Nat.zero_le _) eval_intInitTail_dom trivial trivial
          (compNatLitsOk_of_leBI _ rfl (by omega) _ (lits_intMisc S F true).1)
          (.cons x (.cons () .nil)) ⟨hfx, hF0⟩ ⟨hx, trivial, trivial⟩
          (cap := 700000) (fun _ h => h) (by omega)) (fun _ h => h) (by decide)
  have hRaw : HmDomOk w
      (prfHmacM5_1KeyKindProgH S b).init (.cons () .nil)
      (fun u => SatW w 0 (intN0 b 0) (intStW n0N) u.2)
      1000000000 :=
    compOkAt_mono
      (compOkAt_shadowInitC (prfHmacM5InitC S b) .nil (.cons () .nil)
        hF0 hInitC (fun _ _ => trivial) (fun _ => rfl))
      (fun u hu => ⟨hu.1.2, hu.2.symm ▸ ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩) le_rfl
  have hTr := compOkAt_reSampHm_transport hw0 _ (int_ops_phases S b).1
    (compOkAt_canonPrfHmacC_dom hs.1.1 hs.1.2 (fun _ _ => int_domShort_canon) (fun _ _ h => h)
      (prfHmacM5_1KeyKindProgH S b).init (int_inRange_all S b).1 hF0 hRaw)
  exact ⟨hTr.1, hTr.2.1, hTr.2.2.2⟩

private theorem int_init_hon {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let hw0 := pos64 hs.1.1
    ∀ v ∈ gsupp (auHmJ w hw0) HonestHmAnsR
        (wireEval (canonAuIntM5R S b w hw0).init (.cons () .nil)),
      IntHonStH S b w n hw0 v.2 := by
  intro hw0; rw [canonAuIntM5R_init_eq]; let F := FK S b
  refine gsupp_canonPrfHmacC_reSamp_honest hw0 _ (int_inRange_all S b).1 ?_
  have hn : n ≤ 2 ^ 20 := hs.2.2.1; have hN := intN0_ge32 b 0
  have hCtx : RegimeCtx w (n / 18) (intN0 b 0) F := int_ctx hs (by omega) (Nat.zero_le _)
  have hF0 : EnvFitsW w sEnc (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) := ⟨trivial, trivial⟩
  obtain ⟨_, hLeg⟩ := cert_hm_hon1 hCtx (eval_intInitLeg_hon S b) trivial trivial
    (lits_intInitLeg S b) (.cons () .nil) hF0 ⟨trivial, trivial⟩
  intro v hv
  dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC, shadowInitC, prfHmacM5InitC] at hv
  obtain ⟨u, hu, huv⟩ := mem_gsupp_wireEval_bind hv; cases mem_gsupp_wireEval_ret huv
  obtain ⟨x, hx, hxu⟩ := mem_gsupp_wireEval_bind hu
  have hfx := compFitsW_val w sEnc _ _ _ hF0 hLeg.1 x hx
  obtain ⟨_, hTail⟩ := cert_hm_hon1 hCtx eval_intInitTail_hon trivial trivial
    (compNatLitsOk_of_leBI _ rfl (by omega) _ (lits_intMisc S F true).1)
    (.cons x (.cons () .nil)) ⟨hfx, hF0⟩ ⟨hLeg.2.1 x hx, trivial, trivial⟩
  exact ⟨intN0 b 0, (hTail.2.1 u hxu).2, ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩

end IrredIntInit

/-! ### Phase 2: `finish` (`compFitsW`, `exactX ≤ authM5IntXF b`) -/

private theorem int_fin_all {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : c0 + c1 ≤ b.q_total)
    (s : (canonAuIntM5R S b w (pos64 hs.1.1)).σ.denote) (bv : Bool)
    (hS : IntReachW S b w (pos64 hs.1.1) c0 c1 s) :
    let hw0 := pos64 hs.1.1
    compFitsW w sEnc (pqHmReSampAns w hw0) (canonAuIntM5R S b w hw0).finish (.cons s (.cons bv .nil)) ∧
    exactX (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuIntM5R S b w hw0).finish (.cons s (.cons bv .nil)) ≤ authM5IntXF b := by
  have hw0 := pos64 hs.1.1; let F := FK S b; let k := c0 + c1
  have hS : SatW w 0 (intN0 b k) (intStW n0N) s := hS
  have hCtx : RegimeCtx w 0 (intN0 b k) F := int_ctx hs (Nat.zero_le _) (hk.trans (Nat.le_succ _))
  have hN := intN0_ge32 b k
  have hFs : ValFitsW w sEnc intShadowStHTy s := valFitsW_of_sat_rshp hCtx (by krfl) hS
  have hF0 : EnvFitsW w sEnc (.cons (t := intShadowStHTy) s (.cons (t := (.bool : Ty pqAtomicSig)) bv .nil)) :=
    ⟨hFs, trivial, trivial⟩
  have hLeg : HmDomOk w
      (rawHmLift1 (m5IntFinishLegC F.K_on)) (.cons s.1.2 .nil) (fun _ => True) (authM5IntXF b) :=
    compOkAt_of_checkFin pqPrfHmacIface rfl hCtx (pqHmHooksDom_sound_plus hs.1.2 (Nat.zero_le _))
      (eval_intFin_dom F.K_on) (capsOk_intRoSync F).2.2.2 (tagsSmall_int (by clear * - hN; omega) true).2.2.1
      (compNatLitsOk_of_leBI _ rfl (by clear * - hN; omega) _ (lits_intMisc S F true).2.2.2.2.1)
      (.cons s.1.2 .nil) ⟨hFs.1.2, trivial⟩ ⟨hS.1.2, trivial⟩ (by
        have hKon : F.K_on = authKindCounts b 0 := AuthKindFuels.K_on_eq_M_on S b
        unfold authM5IntXF; rw [← hKon]
        have hmul : F.K_on * (F.K_on + 1) = F.K_on * F.K_on + F.K_on := by ring
        rw [hmul]; omega)
  have hRaw : HmDomOk w
      (prfHmacM5_1KeyKindProgH S b).finish (.cons s (.cons bv .nil)) (fun _ => True) (authM5IntXF b) :=
    compOkAt_shadowFstC (prfHmacM5FinishC F) s.1 s.2 (.cons bv .nil) hF0
      (compOkAt_liftM5Comp1_raw tlPrfHmac (m5IntFinishLegC F.K_on) (.snd .v0)
        (.cons s.1 (.cons (t := .bool) bv .nil)) ⟨hFs.1, trivial, trivial⟩ trivial rfl hLeg)
  have hTr := compOkAt_reSampHm_transport hw0 _ (int_ops_phases S b).2.2
    (compOkAt_canonPrfHmacC_dom hs.1.1 hs.1.2 (fun _ _ => int_domShort_canon) (fun _ _ h => h)
      (prfHmacM5_1KeyKindProgH S b).finish (int_inRange_all S b).2.2 hF0 hRaw)
  exact ⟨hTr.1, hTr.2.2.2⟩

/-! ### Phase 3: `handle` (`dom` + `exactX` + `NoDhSecretsAuth` + worst-case `respLen`) -/

private theorem int_handle_dom {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : c0 + c1 < b.q_total)
    (s : (canonAuIntM5R S b w (pos64 hs.1.1)).σ.denote) (t : AuthQuery S)
    (hq : ((authGame S).encQ t).length ≤ n)
    (hS : IntReachW S b w (pos64 hs.1.1) c0 c1 s) :
    let hw0 := pos64 hs.1.1
    compFitsW w sEnc (pqHmReSampAns w hw0) (canonAuIntM5R S b w hw0).handle
      (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    (∀ v ∈ gsupp (auHmJ w hw0) (pqHmReSampAns w hw0)
        (wireEval (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      NoDhSecretsAuth v.1 ∧
      IntReachW S b w hw0 (c0 + if (authGame S).kind t = 0 then 1 else 0)
        (c1 + if (authGame S).kind t = 0 then 0 else 1) v.2 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
        (if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000)) ∧
    compQFit (I := auHmJ w hw0) (pqHmReSampAns w hw0) (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
    exactX (pqHmReSampAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      (if (authGame S).kind t = 0 then
         min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
           (8800 * (authM5IntSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
       else
         min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
           (10000 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000)) := by
  have hw0 := pos64 hs.1.1; let F := FK S b; let k := c0 + c1
  have hS : SatW w 0 (intN0 b k) (intStW n0N) s := hS
  have hAdd : (c0 + if (authGame S).kind t = 0 then 1 else 0) +
      (c1 + if (authGame S).kind t = 0 then 0 else 1) = k + 1 := by
    dsimp only [k]; clear * -; split_ifs <;> omega
  rcases s with ⟨s1, s2⟩
  have hqPos : 1 ≤ b.q_total := by clear * - hk; omega
  have hCtx : RegimeCtx w 0 (intN0 b k) F := int_ctx hs (Nat.zero_le _) (by clear * - hk; omega)
  have hN := intN0_ge32 b k
  have hFs : ValFitsW w sEnc intShadowStHTy (s1, s2) := valFitsW_of_sat_rshp hCtx (by krfl) hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hF0 : EnvFitsW w sEnc (.cons (t := intShadowStHTy) (s1, s2) (.cons ((authCodec S).qenc t) .nil)) :=
    ⟨hFs, hFq, trivial⟩
  let onCap := min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (8800 * (authM5IntSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
  let offCap := min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (10000 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000)
  let Pout : (authCodec S).R.denote × intShadowStHTy.denote → Prop := fun v =>
    NoDhSecretsAuth v.1 ∧
    SatW w 0 (intN0 b (k + 1)) (intStW n0N) v.2 ∧
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
      (if (authGame S).kind t = 0 then n + 8 * 2 ^ 23 + 2048 else 3000)
  let capOut : ℕ := if (authGame S).kind t = 0 then onCap else offCap
  have hStep : ∀ {u : intShadowStHTy.denote},
      SatW w 0 (intN0 b k) (intStW nNext) u →
      SatW w 0 (intN0 b (k + 1)) (intStW n0N) u :=
    fun h => sat_intStW_step h (by clear * -; unfold intN0; omega)
  have hOnPost : ∀ u : (authCodec S).R.denote × intShadowStHTy.denote,
      (SatW w 0 (intN0 b k) intRespOnOutW u.1 ∧
       SatW w 0 (intN0 b k) (intStW nNext) u.2) →
      NoDhSecretsAuth u.1 ∧
      SatW w 0 (intN0 b (k + 1)) (intStW n0N) u.2 ∧
      (BitCodec.encode ((authCodec S).rdec t u.1)).length ≤ n + 8 * 2 ^ 23 + 2048 := fun u hu =>
    let ⟨hnd, hlen⟩ := intRespOnOutW_noDh_and_len (S := S) (n := n) (t := t) hu.1
    ⟨hnd, hStep hu.2, hlen⟩
  have hOffPost : ∀ u : (authCodec S).R.denote × intShadowStHTy.denote,
      (SatW w 0 (intN0 b k) respOffOutW u.1 ∧
       SatW w 0 (intN0 b k) (intStW nNext) u.2) →
      NoDhSecretsAuth u.1 ∧
      SatW w 0 (intN0 b (k + 1)) (intStW n0N) u.2 ∧
      (BitCodec.encode ((authCodec S).rdec t u.1)).length ≤ 3000 := fun u hu =>
    let ⟨hnd, hlen⟩ := respOffOutW_noDh_and_len (S := S) (q := t) hu.1
    ⟨hnd, hStep hu.2, hlen.trans (by decide)⟩
  have hTs := tagsSmall_int (N0 := intN0 b k) (by clear * - hN; omega) true
  have hIdealN := sat_rshp_le (t := shA) (s1 := intIdealShpW n0N) (s2 := intIdealShpW nNext) (by krfl)
    (show SatW w 0 (intN0 b k) (intIdealShpW n0N) s2 from hS.2)
  have hBase : ∀ {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
      {argShp : RShp (embedTy arg)} {ts : List FuelTag} {c0 : ℕ},
      checkWp2 intRespOnOutW (intM5StShpW nNext) c0 0 0 0
        (evalCompR pqPrfHmacIface pqHmHooksDom true ts (.cons (intM5StShpW n0N, argShp) .nil)
          (intBaseC step)) = true →
      CapsOk F (compLoopCaps pqPrfHmacIface (intBaseC step)) ts →
      TagsSmall (intN0 b k) ts → compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC step) = true →
      c0 ≤ 6200000000 → (authGame S).kind t = 0 →
      ∀ (av : (embedTy arg).denote), ValFitsW w sEnc (embedTy arg) av →
        SatW w 0 (intN0 b k) argShp av →
        HmDomOk w
          (shadowArmC (sh := shA) (m5IntBaseArmC S step))
          (.cons av (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil))) Pout capOut := by
    intro arg step argShp ts c0 hCert hCaps hSm hLits hc0 hk0 av hFav hav
    simp only [Pout, capOut, hk0, ↓reduceIte]
    have hCore := cert_hm_dom2 hCtx (Nat.zero_le _) hCert hCaps hSm
      (compNatLitsOk_hm_of_leBI (by clear * - hN; omega) _ hLits)
      (.cons (s1.1.1, av) .nil) ⟨⟨hFs.1.1.1, hFav⟩, trivial⟩ ⟨⟨hS.1.1.1, hav⟩, trivial⟩
      (cap := c0) (by omega)
    exact compOkAt_mono
      (compOkAt_intBaseArm (S := S) step av (s1, s2) (.cons ((authCodec S).qenc t) .nil) hCore
        ⟨hFav, hFs, hFq, trivial⟩ fun _ hy => hOnPost _
          ⟨hy.1, by
            dsimp only [intStW]
            exact ⟨⟨⟨hy.2, sat_roBothAvl_to_next (M₁ := 0) (M₂ := 0)
                (show SatW w 0 (intN0 b k) (roBothAvlShpW n0N) s1.1.2 from hS.1.1.2)⟩,
              sat_rshp_le (t := intArmAtomicTy) (s1 := intArmShpW n0N) (s2 := intArmShpW nNext) (by krfl)
                (show SatW w 0 (intN0 b k) (intArmShpW n0N) s1.2 from hS.1.2)⟩, hIdealN⟩⟩)
      (fun _ h => h)
      ((intOnWorkBound S b n hqPos (c0 := c0) (cOn := 0) (cRo := 0) (cCap := 0)
        hc0 (by decide) (by decide) (by decide)).trans' (by clear * -; omega))
  have hSyncBind : ∀ {a : Ty pqAtomicSig} {xv : a.denote}
      (pre : Comp pqAtomicOps pqPrfHmacIface (a :: intShadowStTy :: shA :: [(authCodec S).Q])
        (.prod (embedTy RSIntArm) shA)) {w1 : ℕ},
      ValFitsW w sEnc a xv →
      HmDomOk w pre
        (.cons xv (.cons s1 (.cons s2 (.cons ((authCodec S).qenc t) .nil))))
        (fun z => SatW w 0 (intN0 b k) (t := (embedTy RSIntArm)) ((intRespOnOutW, intM5StShpW nNext), intArmShpW nNext) z.1 ∧
          SatW w 0 (intN0 b k) (t := shA) (intIdealShpW nNext) z.2) w1 →
      HmDomOk w
        (shadowBindC pre (.bind (syncM5ShadowRespC (I := pqPrfHmacIface) F.K_cap (.fst .v0) (.snd (.fst .v2)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))))
        (.cons xv (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil)))
        (fun v => NoDhSecretsAuth v.1 ∧
          SatW w 0 (intN0 b (k + 1)) (intStW n0N) v.2 ∧
          (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n + 8 * 2 ^ 23 + 2048)
        (w1 + ((1000000 + 25000000 * (2 * bits F.K_cap + 2)) + 0)) := fun {a xv} pre {_} hFxv hPre => by
    refine compOkAt_mono ?_ hOnPost le_rfl
    exact compOkAt_shadowBindC (I := pqPrfHmacIface) pre _ xv s1 s2 (.cons ((authCodec S).qenc t) .nil)
      ⟨hFxv, hFs, hFq, trivial⟩
      (P1 := fun tv sh' => SatW w 0 (intN0 b k) (t := (embedTy RSIntArm)) ((intRespOnOutW, intM5StShpW nNext), intArmShpW nNext) tv ∧
        SatW w 0 (intN0 b k) (t := shA) (intIdealShpW nNext) sh')
      (P2 := fun r st1 sh' => SatW w 0 (intN0 b k) intRespOnOutW r ∧ SatW w 0 (intN0 b k) (intStW nNext) (st1, sh'))
      hPre
      (fun tv _ hftv _ htv => compOkAt_bind ⟨hftv, hFxv, hFs.1, hFq, trivial⟩
        (compOkAt_intSync_dom (S := S) hCtx (Nat.zero_le _) (by clear * - hN; omega)
          (.cons tv (.cons xv (.cons s1 (.cons ((authCodec S).qenc t) .nil))))
          ⟨hftv, hFxv, hFs.1, hFq, trivial⟩ (.fst .v0) (.snd (.fst .v2))
          trivial trivial rfl rfl htv.1.1 hS.1.1.2)
        fun p _ hp => compOkAt_ret (cap := 0) ⟨trivial, ⟨trivial, trivial⟩⟩ ⟨hp.1, ⟨hp.2, htv.1.2⟩, htv.2⟩ (by rfl))
  have hSend : ∀ (opk : Bool) (xv : authSendQAtomicTy.denote), (authGame S).kind t = 0 →
      ValFitsW w sEnc authSendQAtomicTy xv → SatW w 0 (intN0 b k) sendShW xv →
      HmDomOk w (m5IntSendArmHC S F opk) (.cons xv (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil))) Pout capOut := by
    intro opk xv hk0 hFxv hxv; simp only [Pout, capOut, hk0, ↓reduceIte]; unfold m5IntSendArmHC
    have hSendC := cert_hm_dom1 hCtx (Nat.zero_le _) (eval_intSend_dom S F opk)
      (capsOk_intSend S F opk) (tagsSmall_int (by clear * - hN; omega) opk).1
      (compNatLitsOk_hm_of_leBI (by clear * - hN; omega) _ (lits_intMisc S F opk).2.2.2.2.2.1)
      (.cons (((s1.1.1, s1.2), xv), s2) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
      (cap := 6180000000 + 150000000 * F.K_on + 250000 * F.K_ro) (fun _ h => h) (by clear * -; omega)
    exact compOkAt_mono (hSyncBind _ hFxv
      (compOkAt_liftM5Comp1_raw tlPrfHmac (m5IntSendHC S F opk)
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
        (.cons xv (.cons s1 (.cons s2 (.cons ((authCodec S).qenc t) .nil))))
        ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hSendC))
      (fun _ h => h) ((intOnWorkBound S b n hqPos (c0 := 6181000000) (cOn := 150000000) (cRo := 250000)
        (cCap := 25000000) (by decide) (by decide) (by decide) (by decide)).trans' (by dsimp only [F]; clear * -; omega))
  have hRecv : ∀ (opk : Bool) (xv : authRecvQAtomicTy.denote), (authGame S).kind t = 0 →
      ValFitsW w sEnc authRecvQAtomicTy xv → SatW w 0 (intN0 b k) recvShW xv →
      HmDomOk w (m5IntRecvArmHC S F opk) (.cons xv (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil))) Pout capOut := by
    intro opk xv hk0 hFxv hxv; simp only [Pout, capOut, hk0, ↓reduceIte]; unfold m5IntRecvArmHC
    have hRecvC := cert_hm_dom1 hCtx (Nat.zero_le _) (eval_intRecv_dom S F opk)
      (capsOk_intRecv S F opk) (tagsSmall_int (by clear * - hN; omega) opk).2.1
      (compNatLitsOk_hm_of_leBI (by clear * - hN; omega) _ (lits_intMisc S F opk).2.2.2.2.2.2)
      (.cons (((s1.1.1, s1.2), xv), s2) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
      (cap := 3300000000 + 900000000 * F.K_on + 250000 * F.K_ro) (fun _ h => h) (by clear * -; omega)
    exact compOkAt_mono (hSyncBind _ hFxv
      (compOkAt_bind ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩
        (compOkAt_liftM5Comp1_raw tlPrfHmac (m5IntRecvHC S F opk)
          (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
          (.cons xv (.cons s1 (.cons s2 (.cons ((authCodec S).qenc t) .nil))))
          ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hRecvC)
        fun y _ hy => compOkAt_ret ⟨trivial, trivial⟩ ⟨hy, hIdealN⟩ (by rfl)))
      (fun _ h => h) ((intOnWorkBound S b n hqPos (c0 := 3301000000) (cOn := 900000000) (cRo := 250000)
        (cCap := 25000000) (by decide) (by decide) (by decide) (by decide)).trans' (by dsimp only [F]; clear * -; omega))
  have hRo : ∀ {a : Ty pqAtomicSig} {argS : RShp a}
      {body : Comp pqAtomicOps pqPrfHmacIface [a, intShadowStTy] (.prod authRespAtomicTy intShadowStTy)}
      {bodyExt : Comp pqAtomicOps pqPrfHmacIface [a, intShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy intShadowStTy)},
      compRename (renHead2 (Γ := [(authCodec S).Q])) body = bodyExt →
      checkWp2 respOffOutW ((intM5StShpW nNext, roBothAvlShpW nNext), intArmShpW nNext) 600000 0 0 15000000
        (evalCompR pqPrfHmacIface pqHmHooksDom true [cK, cK]
          (.cons argS (.cons ((intM5StShpW n0N, roBothAvlShpW n0N), intArmShpW n0N) .nil)) body) = true →
      CapsOk F (compLoopCaps pqPrfHmacIface body) [cK, cK] →
      compLitsLeBI pqPrfHmacIface rfl 4096 body = true → (authGame S).kind t ≠ 0 →
      ∀ (av : a.denote), ValFitsW w sEnc a av → SatW w 0 (intN0 b k) argS av →
        HmDomOk w (shadowArmC (sh := shA) bodyExt)
          (.cons av (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil))) Pout capOut := by
    intro a argS body bodyExt hRen hC hCp hL hk1 av hFv ha
    simp only [Pout, capOut, hk1, ↓reduceIte]
    have hBody := cert_hm_dom2 hCtx (Nat.zero_le _) hC hCp hTs.2.2.2.2.1
      (compNatLitsOk_hm_of_leBI (by clear * - hN; omega) _ hL)
      (.cons av (.cons s1 .nil)) ⟨hFv, hFs.1, trivial⟩ ⟨ha, hS.1, trivial⟩
      (cap := 600000 + 15000000 * (2 * bits F.K_cap + 2)) (by clear * -; omega)
    exact compOkAt_mono (compOkAt_intRoAny (S := S) hRen av (s1, s2) ((authCodec S).qenc t) hBody
      ⟨hFv, hFs, hFq, trivial⟩ fun _ hu => hOffPost _ ⟨hu.1, by dsimp only [intStW]; exact ⟨hu.2, hIdealN⟩⟩)
      (fun _ h => h) (intOffWorkBound S b n hqPos (by decide) (by decide))
  have hOn := fun (hk0 : (authGame S).kind t = 0) =>
    authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN t hk0 (hq.trans hs.2.2.1)
  have hOff := fun (hk1 : (authGame S).kind t = 1) =>
    authQueryOffShpC_sat (w := w) (nQ := 2 ^ 20) (N0 := intN0 b k) (idx := 0) (M := 0) le_rfl t hk1 (hq.trans hs.2.2.1)
  have hRaw : HmDomOk w
      (prfHmacM5_1KeyKindProgH S b).handle (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil)) Pout capOut := by
    dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
    refine compOkAt_dispatchAuthQ (sTy := intShadowStHTy) _ _ _ _ _ _ _ _ _ _ _ _ (s1, s2) t _ _
      (fun u ht => by
        subst ht; exact hBase (fun mst x => m5InitPrin1KeyB false F.K_on mst x)
          (eval_intBase_dom F.K_on).1 (capsOk_intBase F).1 hTs.2.2.2.2.2.1
          (lits_intBase F.K_on).1 (by decide) rfl u.val hFq (hOn rfl))
      (fun u ht => by
        subst ht; exact hBase (fun mst x => m5CorruptB false F.K_on mst x)
          (eval_intBase_dom F.K_on).2.1 (capsOk_intBase F).2.1 hTs.2.2.2.2.2.2
          (lits_intBase F.K_on).2.1 (by decide) rfl u.val hFq (hOn rfl))
      (fun u j ht => by
        subst ht; exact hBase (fun mst x => m5GenSpkB false F.K_on mst x)
          (eval_intBase_dom F.K_on).2.2.1 (capsOk_intBase F).2.2.1 hTs.2.2.2.2.2.2
          (lits_intBase F.K_on).2.2.1 (by decide) rfl (u.val, j.val) hFq (hOn rfl))
      (fun u j o ht => by
        subst ht; exact hBase (fun mst x => m5GenOpkB false F.K_on mst x)
          (eval_intBase_dom F.K_on).2.2.2.1 (capsOk_intBase F).2.2.2.1 hTs.2.2.2.2.2.1
          (lits_intBase F.K_on).2.2.2.1 (by decide) rfl (u.val, (j.val, o.val)) hFq (hOn rfl))
      (fun _ _ _ _ _ ht => by subst ht; exact hSend true _ rfl hFq (hOn rfl))
      (fun _ _ _ _ _ ht => by subst ht; exact hSend false _ rfl hFq (hOn rfl))
      (fun _ _ _ _ ht => by subst ht; exact hRecv true _ rfl hFq (hOn rfl))
      (fun _ _ _ _ ht => by subst ht; exact hRecv false _ rfl hFq (hOn rfl))
      (fun sec ht => by
        subst ht; exact hRo (body := intRoArmBodyC F.K_cap) (intRoArmBodyC_ren F.K_cap)
          (eval_intRo_dom F.K_cap) (capsOk_intRoSync F).1 (lits_intMisc S F true).2.1 Nat.one_ne_zero sec hFq (hOff rfl))
      (fun rk dh ht => by
        subst ht; exact hRo (body := intRoRootArmBodyC F.K_cap) (intRoRootArmBodyC_ren F.K_cap)
          (eval_intRoRoot_dom F.K_cap) (capsOk_intRoSync F).2.1 (lits_intMisc S F true).2.2.1 Nat.one_ne_zero (rk, dh) hFq (hOff rfl))
      (fun ht => by
        subst ht; simp only [Pout, capOut, show (authGame S).kind .revealDhSecrets = 0 from rfl, ↓reduceIte]
        exact compOkAt_mono (compOkAt_ret ⟨trivial, trivial⟩
          ⟨trivial, AbsVal.sat_mono pqBaseAbs w intShadowStHTy _ _ (s1, s2)
              (RShp.toAbsVal_mono_N0 (N0 := intN0 b k) (N0' := intN0 b (k + 1))
                (by clear * -; unfold intN0; omega) intShadowStHTy (intStW n0N)) hS,
            (encode_nat_le12 (k := 0) (by decide)).trans (by clear * -; omega)⟩ (by rfl))
          (fun _ h => h) (Nat.zero_le _))
      (fun sk ht => by
        subst ht; exact hBase (fun mst x => m5RegisterB false mst x)
          (eval_intBase_dom F.K_on).2.2.2.2 (capsOk_intBase F).2.2.2.2 trivial
          (lits_intBase F.K_on).2.2.2.2 (by decide) rfl sk hFq (hOn rfl))
  have hTr := compOkAt_reSampHm_transport hw0 _ (int_ops_phases S b).2.1
    (compOkAt_canonPrfHmacC_dom hs.1.1 hs.1.2 (fun _ _ => int_domShort_canon) (fun _ _ h => h)
      (prfHmacM5_1KeyKindProgH S b).handle (int_inRange_all S b).2.1 hF0 hRaw)
  exact ⟨hTr.1, fun v hv => let ⟨h1, h2, h3⟩ := hTr.2.1 v hv; ⟨h1, by dsimp only [IntReachW]; rw [hAdd]; exact h2, h3⟩, hTr.2.2.1, hTr.2.2.2⟩

/-! ### Phase 4: `handle` short-answer `compQFit` (`AuHmShortDom`) -/

private def ShortPrimOK {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t)
    (ρ : Env (embedCtx Γ)) (P : (embedTy t).denote → Prop) : Prop :=
  HmQFit (mapComp tlPrfHmac (liftPrimComp c)) ρ ∧
  ∀ v ∈ gsupp pqPrfHmacIface pqHmShortRawAns (wireEval (mapComp tlPrfHmac (liftPrimComp c)) ρ), P v

private theorem shortPrimOK_letV {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {P : (embedTy b).denote → Prop}
    (hk : ShortPrimOK (k .zero) (.cons ((mapExpr e).eval ρ) ρ) P) : ShortPrimOK (letV e k) ρ P :=
  ⟨⟨trivial, fun _ hx => (mem_gsupp_pure hx).symm ▸ hk.1⟩,
   fun v hv => by obtain ⟨_, hx, hv'⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hx; exact hk.2 v hv'⟩

private theorem shortPrimOK_ite_true {Γ : List PT} {t : PT} {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqPrimIface Γ t} {ρ : Env (embedCtx Γ)} {P : (embedTy t).denote → Prop}
    (hb : (mapExpr b).eval ρ = true) (hc : ShortPrimOK c ρ P) : ShortPrimOK (.ite b c d) ρ P :=
  ⟨by change (if (mapExpr b).eval ρ = true then _ else _); rw [hb]; exact hc.1,
   fun v hv => by
     change v ∈ gsupp pqPrfHmacIface pqHmShortRawAns
       (if (mapExpr b).eval ρ = true then wireEval (mapComp tlPrfHmac (liftPrimComp c)) ρ
        else wireEval (mapComp tlPrfHmac (liftPrimComp d)) ρ) at hv
     rw [hb] at hv; exact hc.2 v hv⟩

private theorem prepareAuthM5RecvHC_short_ne32 (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    (ρ : Env (embedCtx Δ))
    (hne : ¬((ρ.get (embedVar (Ext.wk x))).2.2.2.1.1.length = 32 ∧
             (ρ.get (embedVar (Ext.wk x))).2.2.2.1.2.1.length = 32 ∧
             (ρ.get (embedVar (Ext.wk x))).2.2.2.2.1.length = 32)) :
    ShortPrimOK (prepareAuthM5RecvHC false S K_on opk mst x sh) ρ (fun p? => p? = none) := by
  have hFalse : ∀ (b1 b2 b3 : Bool) (h1 h2 e1 : Bytes),
      ¬(h1.length = 32 ∧ h2.length = 32 ∧ e1.length = 32) →
      (!(((((b1 && b2) && b3) && decide (h1.length = 32)) && decide (h2.length = 32)) &&
        decide (e1.length = 32))) = true := by
    intro b1 b2 b3 h1 h2 e1 h
    by_cases c1 : h1.length = 32
    · by_cases c2 : h2.length = 32
      · simp [decide_eq_false (show e1.length ≠ 32 from fun c3 => h ⟨c1, c2, c3⟩)]
      · simp [decide_eq_false c2]
    · simp [decide_eq_false c1]
  unfold prepareAuthM5RecvHC
  refine shortPrimOK_letV (shortPrimOK_letV ?_)
  simp only [Bool.false_eq_true, ↓reduceIte, id_eq]
  refine shortPrimOK_letV (shortPrimOK_letV (shortPrimOK_letV ?_))
  refine shortPrimOK_ite_true ?_ ⟨trivial, fun _ hv => mem_gsupp_pure hv⟩
  exact hFalse _ _ _ _ _ _ hne

private def ShortHmOK {Γ : List PT} {a : PT} (c : Comp pqxdhOps hmI Γ a)
    (ρ : Env (embedCtx Γ)) : Prop :=
  HmQFit (mapComp tlPrfHmac c) ρ

private theorem shortHmOK_letV {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps hmI (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} (hk : ShortHmOK (k .zero) (.cons ((mapExpr e).eval ρ) ρ)) :
    ShortHmOK (letV e k) ρ :=
  ⟨trivial, fun _ hx => (mem_gsupp_pure hx).symm ▸ hk⟩

private theorem shortHmOK_bind_prim_none {Γ : List PT} {a b : PT}
    {p : Comp pqxdhOps pqPrimIface Γ (.opt a)} {n : Comp pqxdhOps hmI (.opt a :: Γ) b}
    {s : Var (a :: .opt a :: Γ) a → Comp pqxdhOps hmI (a :: .opt a :: Γ) b}
    {ρ : Env (embedCtx Γ)}
    (hp : ShortPrimOK p ρ (fun x => x = none)) (hn : ShortHmOK n (.cons (t := embedTy (.opt a)) none ρ)) :
    ShortHmOK (bindV (liftPrimComp p) fun p? => caseOptV (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v p?) n s) ρ := by
  refine ⟨hp.1, fun p? hp? => ?_⟩
  have hpN := hp.2 p? hp?
  dsimp only [mapComp, compQFit, Expr.eval, Env.get, mapExpr, embedVar]; rw [hpN]; exact hn

private theorem m5IntRecv_short_ne32 (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (s : intShadowStHTy.denote) (xv : authRecvQAtomicTy.denote)
    (hne : ¬(xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32)) :
    HmQFit (rawHmLift1 (m5IntRecvHC S F opk))
      (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil) := by
  change ShortHmOK (m5IntRecvHC S F opk) (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
  unfold m5IntRecvHC
  refine shortHmOK_letV (shortHmOK_letV (shortHmOK_letV (shortHmOK_letV ?_)))
  refine shortHmOK_bind_prim_none ?_ trivial
  exact prepareAuthM5RecvHC_short_ne32 S F.K_on opk _ _ _ _ hne

private theorem compQFit_shadowBindC {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfHmacIface (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ)
    (hPre : HmQFit pre (.cons av (.cons sR (.cons sH ρ))))
    (hPost : ∀ z, HmQFit post (.cons z (.cons av (.cons sR ρ)))) :
    HmQFit (shadowBindC pre post)
      (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)) := by
  unfold shadowBindC
  refine ⟨trivial, fun _ h1 => ⟨trivial, fun _ h2 => ?_⟩⟩
  cases mem_gsupp_pure h1; cases mem_gsupp_pure h2
  refine ⟨compQFit_compRename_eq _
      (pullEnv_of_get _ _ (.cons av (.cons sR (.cons sH ρ))) fun _ v => by
        cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl) hPre,
    fun z _ => ⟨⟨trivial, fun _ ht1 => ?_⟩, fun _ _ => trivial⟩⟩
  cases mem_gsupp_pure ht1
  exact compQFit_compRename_eq _
    (pullEnv_of_get _ _ (.cons z.1 (.cons av (.cons sR ρ))) fun _ v => by
      cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl)
    (hPost z.1)

private theorem compQFit_liftM5Comp1 {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps hmI [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    (hQ : HmQFit (rawHmLift1 c) (.cons (e.eval ρ) .nil)) :
    HmQFit (liftM5Comp1 tlPrfHmac c e) ρ := by
  unfold liftM5Comp1
  refine ⟨trivial, fun x hx => ?_⟩; cases mem_gsupp_pure hx
  exact compQFit_compRename_eq
    (fun {u} (v : Var [embedTy a] u) => match v with | .zero => .zero)
    (pullEnv_of_get _ _ (.cons (e.eval ρ) .nil) fun _ v => by
      cases v with | zero => rfl | succ u => nomatch u) hQ

private theorem int_handle_short {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : c0 + c1 < b.q_total)
    (s : (canonAuIntM5R S b w (pos64 hs.1.1)).σ.denote) (t : AuthQuery S)
    (hk0 : (authGame S).kind t = 0) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : IntReachW S b w (pos64 hs.1.1) c0 c1 s) :
    let hw0 := pos64 hs.1.1
    compQFit (I := auHmJ w hw0) (pqHmShortReSampAns w hw0) AuHmShortDom
      (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  have hw0 := pos64 hs.1.1; let k := c0 + c1
  have hS : SatW w 0 (intN0 b k) (intStW n0N) s := hS
  rcases s with ⟨s1, s2⟩
  refine compQFit_canonPrfHmacC_reSamp_short hw0 _ (int_inRange_all S b).2.1 ?_
  let F := FK S b
  have hCtx : RegimeCtx w 0 (intN0 b k) F := int_ctx hs (Nat.zero_le _) (by clear * - hk; omega)
  have hN := intN0_ge32 b k
  have hFs : ValFitsW w sEnc intShadowStHTy (s1, s2) := valFitsW_of_sat_rshp hCtx (by krfl) hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hOn := authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN t hk0 (hq.trans hs.2.2.1)
  have hBase : ∀ {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
      {argShp : RShp (embedTy arg)} {ts : List FuelTag},
      checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true ts
        (.cons (intM5StShpW n0N, argShp) .nil) (intBaseC step)) = true →
      CapsOk F (compLoopCaps pqPrfHmacIface (intBaseC step)) ts →
      TagsSmall (intN0 b k) ts → compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC step) = true →
      ∀ (av : (embedTy arg).denote), ValFitsW w sEnc (embedTy arg) av →
        SatW w 0 (intN0 b k) argShp av →
        HmQFit (shadowArmC (sh := shA) (m5IntBaseArmC S step))
          (.cons av (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil))) := by
    intro arg step argShp ts hCert hCaps hSm hLits av hFav hav
    obtain ⟨_, hOK⟩ := compOkAt_of_checkShort pqPrfHmacIface rfl hCtx (pqHmHooksShort_sound (Nat.zero_le _))
      hCert hCaps hSm (compNatLitsOk_hm_of_leBI (by clear * - hN; omega) _ hLits)
      (.cons (s1.1.1, av) .nil) ⟨⟨hFs.1.1.1, hFav⟩, trivial⟩ ⟨⟨hS.1.1.1, hav⟩, trivial⟩
    exact (compOkAt_intBaseArm (S := S) step av (s1, s2) (.cons ((authCodec S).qenc t) .nil) hOK
      ⟨hFav, hFs, hFq, trivial⟩ (Pout := fun _ => True) fun _ _ => trivial).2.2.1
  have hSyncQ : ∀ {a : Ty pqAtomicSig} (xv : a.denote) (z : (embedTy RSIntArm).denote),
      HmQFit
        (.bind (syncM5ShadowRespC (I := pqPrfHmacIface) F.K_cap (.fst .v0) (.snd (.fst .v2)))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))
        (.cons z (.cons xv (.cons s1 (.cons ((authCodec S).qenc t) .nil)))) := fun _ _ =>
    ⟨compQFit_syncM5ShadowResp (I := pqPrfHmacIface) F.K_cap (syncBodyC_noQ F.K_cap) (.fst .v0) (.snd (.fst .v2)) _, fun _ _ => trivial⟩
  have hSendArm : ∀ (opk : Bool) (xv : authSendQAtomicTy.denote),
      ValFitsW w sEnc authSendQAtomicTy xv →
      SatW w 0 (intN0 b k) sendShW xv →
      HmQFit (m5IntSendArmHC S F opk)
        (.cons xv (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil))) := fun opk xv hFxv hxv =>
    compQFit_shadowBindC _ _ xv s1 s2 (.cons ((authCodec S).qenc t) .nil)
      (compQFit_liftM5Comp1 (m5IntSendHC S F opk) _ _
        (cert_hm_short1 hCtx (Nat.zero_le _) (eval_intSend_short S F opk)
          (capsOk_intSend S F opk) (tagsSmall_int (by omega) opk).1
          (compNatLitsOk_hm_of_leBI (by omega) _ (lits_intMisc S F opk).2.2.2.2.2.1)
          (.cons (((s1.1.1, s1.2), xv), s2) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
          ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩)) (hSyncQ xv)
  have hRecvArm : ∀ (opk : Bool) (xv : authRecvQAtomicTy.denote),
      ValFitsW w sEnc authRecvQAtomicTy xv →
      SatW w 0 (intN0 b k) recvShW xv →
      HmQFit (m5IntRecvArmHC S F opk)
        (.cons xv (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil))) := by
    intro opk xv hFxv hxv
    have hQ : HmQFit (rawHmLift1 (m5IntRecvHC S F opk))
        (.cons (((s1.1.1, s1.2), xv), s2) .nil) := by
      by_cases h32 : xv.2.2.2.1.1.length = 32 ∧ xv.2.2.2.1.2.1.length = 32 ∧ xv.2.2.2.2.1.length = 32
      · have hxv32 : SatW w 0 (intN0 b k) recvShLen32 xv :=
          ⟨hxv.1, hxv.2.1, hxv.2.2.1,
           ⟨sat_pbDom (by clear * - h32; omega : xv.2.2.2.1.1.length ≤ 32),
            sat_pbDom (by clear * - h32; omega : xv.2.2.2.1.2.1.length ≤ 32),
            hxv.2.2.2.1.2.2.1, hxv.2.2.2.1.2.2.2.1, hxv.2.2.2.1.2.2.2.2.1, hxv.2.2.2.1.2.2.2.2.2⟩,
           sat_pbDom (by clear * - h32; omega : xv.2.2.2.2.1.length ≤ 32), hxv.2.2.2.2.2.1, hxv.2.2.2.2.2.2⟩
        exact cert_hm_short1 hCtx (Nat.zero_le _) (eval_intRecv_short32 S F opk)
          (capsOk_intRecv S F opk) (tagsSmall_int (by omega) opk).2.1
          (compNatLitsOk_hm_of_leBI (by omega) _ (lits_intMisc S F opk).2.2.2.2.2.2)
          (.cons (((s1.1.1, s1.2), xv), s2) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
          ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv32⟩, hS.2⟩, trivial⟩
      · exact m5IntRecv_short_ne32 S F opk (s1, s2) xv h32
    exact compQFit_shadowBindC _ _ xv s1 s2 (.cons ((authCodec S).qenc t) .nil)
      ⟨compQFit_liftM5Comp1 (m5IntRecvHC S F opk) _ _ hQ, fun _ _ => trivial⟩ (hSyncQ xv)
  have hTs := tagsSmall_int (N0 := intN0 b k) (by omega) true
  dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  exact compQFit_dispatchAuthQ (sTy := intShadowStHTy) _ _ _ _ _ _ _ _ _ _ _ _ (s1, s2) t
    (fun u ht => by subst ht; exact hBase _ (eval_intBase_short F.K_on).1 (capsOk_intBase F).1 hTs.2.2.2.2.2.1 (lits_intBase F.K_on).1 u.val hFq hOn)
    (fun u ht => by subst ht; exact hBase _ (eval_intBase_short F.K_on).2.1 (capsOk_intBase F).2.1 hTs.2.2.2.2.2.2 (lits_intBase F.K_on).2.1 u.val hFq hOn)
    (fun u j ht => by subst ht; exact hBase (fun mst x => m5GenSpkB false F.K_on mst x) (eval_intBase_short F.K_on).2.2.1 (capsOk_intBase F).2.2.1 hTs.2.2.2.2.2.2 (lits_intBase F.K_on).2.2.1 (u.val, j.val) hFq hOn)
    (fun u j o ht => by subst ht; exact hBase (fun mst x => m5GenOpkB false F.K_on mst x) (eval_intBase_short F.K_on).2.2.2.1 (capsOk_intBase F).2.2.2.1 hTs.2.2.2.2.2.1 (lits_intBase F.K_on).2.2.2.1 (u.val, (j.val, o.val)) hFq hOn)
    (fun _ _ _ _ _ ht => by subst ht; exact hSendArm true _ hFq hOn)
    (fun _ _ _ _ _ ht => by subst ht; exact hSendArm false _ hFq hOn)
    (fun _ _ _ _ ht => by subst ht; exact hRecvArm true _ hFq hOn)
    (fun _ _ _ _ ht => by subst ht; exact hRecvArm false _ hFq hOn)
    (fun _ ht => by rw [ht] at hk0; cases hk0) (fun _ _ ht => by rw [ht] at hk0; cases hk0)
    (fun _ => trivial)
    (fun sk ht => by subst ht; exact hBase (fun mst sk => m5RegisterB false mst sk) (eval_intBase_short F.K_on).2.2.2.2 (capsOk_intBase F).2.2.2.2 trivial (lits_intBase F.K_on).2.2.2.2 sk hFq hOn)

/-! ### Phase 5: `handle` honest-run invariant (`intStH` at `M = n / 18`) & response length `≤ n` -/

private def InGsuppHm {Γ : List PT} {t : PT} (c : Comp pqxdhOps hmI Γ t)
    (ρ : Env (embedCtx Γ)) (v : (embedTy t).denote) : Prop :=
  v ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval (mapComp tlPrfHmac c) ρ)

private theorem mem_gsuppHm_letV {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps hmI (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {v : (embedTy b).denote} (hv : InGsuppHm (letV e k) ρ v) :
    ∃ x, x = (mapExpr e).eval ρ ∧ InGsuppHm (k .zero) (.cons x ρ) v :=
  let ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; ⟨x, mem_gsupp_pure hx, hv'⟩

private theorem mem_gsuppHm_ite {Γ : List PT} {t : PT} {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps hmI Γ t} {ρ : Env (embedCtx Γ)} {v : (embedTy t).denote}
    (hv : InGsuppHm (.ite b c d) ρ v) :
    ((mapExpr b).eval ρ = true ∧ InGsuppHm c ρ v) ∨
    ((mapExpr b).eval ρ = false ∧ InGsuppHm d ρ v) := by
  change v ∈ gsupp pqPrfHmacIface HonestHmAnsR
    (if (mapExpr b).eval ρ = true then wireEval (mapComp tlPrfHmac c) ρ
     else wireEval (mapComp tlPrfHmac d) ρ) at hv
  cases hb : (mapExpr b).eval ρ <;> rw [hb] at hv
  · exact Or.inr ⟨rfl, hv⟩
  · exact Or.inl ⟨rfl, hv⟩

private theorem mem_gsuppHm_liftM5Comp1 {a b : PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps hmI [a] b) (e : Expr pqAtomicOps Γ (embedTy a)) {ρ : Env Γ}
    {v : (embedTy b).denote}
    (hv : v ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval (liftM5Comp1 tlPrfHmac c e) ρ)) :
    InGsuppHm c (.cons (e.eval ρ) .nil) v := by
  unfold liftM5Comp1 at hv; obtain ⟨_, hx, hv'⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hx
  have hEq : wireEval (compRename (fun {a_1} x => match a_1, x with | _, Var.zero => Var.zero)
      (mapComp tlPrfHmac c)) (.cons (e.eval ρ) ρ) =
    wireEval (mapComp tlPrfHmac c) (.cons (e.eval ρ) .nil) := by
    rw [compRename_eq_renameM]
    exact wireEval_renameM (mapComp tlPrfHmac c) _ (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ)
      (fun _ w => by cases w with | zero => rfl | succ u => nomatch u)
  unfold InGsuppHm; exact hEq ▸ hv'

private theorem mem_gsuppHm_shadowBindC {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfHmacIface (t :: a :: σR :: Γ) (.prod r σR))
    (av : a.denote) (sR : σR.denote) (sH : sh.denote) (ρ : Env Γ) {v : (Ty.prod r (.prod σR sh)).denote}
    (hv : v ∈ gsupp pqPrfHmacIface HonestHmAnsR
      (wireEval (shadowBindC pre post) (.cons av (.cons (t := .prod σR sh) (sR, sH) ρ)))) :
    ∃ z, z ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval pre (.cons av (.cons sR (.cons sH ρ)))) ∧
      ∃ q, q ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval post (.cons z.1 (.cons av (.cons sR ρ)))) ∧
        v = (q.1, (q.2, z.2)) := by
  unfold shadowBindC at hv
  obtain ⟨_, h1, hv⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure h1
  obtain ⟨_, h2, hv⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure h2
  obtain ⟨z, hz, hv⟩ := mem_gsupp_bind hv
  rw [compRename_eq_renameM, wireEval_renameM _ _ _ _ (fun _ w => (pullEnv_get _ _ w).symm),
    pullEnv_of_get _ _ (.cons av (.cons sR (.cons sH ρ))) fun _ w => by
      cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ w => cases w <;> rfl] at hz
  obtain ⟨q, hq1, hq2⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hq2
  obtain ⟨_, ht1, hq1⟩ := mem_gsupp_bind hq1; cases mem_gsupp_pure ht1
  rw [compRename_eq_renameM, wireEval_renameM _ _ _ _ (fun _ w => (pullEnv_get _ _ w).symm),
    pullEnv_of_get _ _ (.cons z.1 (.cons av (.cons sR ρ))) fun _ w => by
      cases w with | zero => rfl | succ w => cases w with | zero => rfl | succ w => cases w <;> rfl] at hq1
  exact ⟨z, hz, q, hq1, rfl⟩

private def HmPrimNone {Γ : List PT} {a : PT} (c : Comp pqxdhOps pqPrimIface Γ (.opt a))
    (ρ : Env (embedCtx Γ)) : Prop :=
  ∀ v, InGsuppHm (liftPrimComp c) ρ v → v = none

private theorem hmPrimNone_letV {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) (.opt b)} {ρ : Env (embedCtx Γ)}
    (hk : HmPrimNone (k .zero) (.cons ((mapExpr e).eval ρ) ρ)) : HmPrimNone (letV e k) ρ :=
  fun v hv => by obtain ⟨_, hx, hv'⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hx; exact hk v hv'

private theorem hmPrimNone_if_false {Γ : List PT} {a : PT}
    {f : Comp pqxdhOps pqPrimIface Γ (.opt a) → Comp pqxdhOps pqPrimIface Γ (.opt a)}
    {c : Comp pqxdhOps pqPrimIface Γ (.opt a)} {ρ : Env (embedCtx Γ)} (h : HmPrimNone c ρ) :
    HmPrimNone ((if false then f else id) c) ρ := h

private theorem hmPrimNone_ite_true {Γ : List PT} {a : PT} {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqPrimIface Γ (.opt a)} {ρ : Env (embedCtx Γ)}
    (hb : (mapExpr b).eval ρ = true) (hc : HmPrimNone c ρ) : HmPrimNone (.ite b c d) ρ :=
  fun v hv => by
    rcases mem_gsuppHm_ite (c := liftPrimComp c) (d := liftPrimComp d) hv with ⟨_, h⟩ | ⟨hf, _⟩
    · exact hc v h
    · rw [hb] at hf; cases hf

private theorem prepareAuthM5SendHC_hm_none_of_len_ne (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) (ρ : Env (embedCtx Δ))
    (hne : (ρ.get (embedVar (Ext.wk x))).2.2.2.1.length ≠ (ρ.get (embedVar (Ext.wk x))).2.2.2.2.length) :
    HmPrimNone (prepareAuthM5SendHC false S K_on K_ro opk idealFreshAead mst x) ρ := by
  unfold prepareAuthM5SendHC
  refine hmPrimNone_letV (hmPrimNone_letV (hmPrimNone_if_false
    (hmPrimNone_letV (hmPrimNone_letV (hmPrimNone_letV (hmPrimNone_letV (hmPrimNone_letV (hmPrimNone_letV ?_))))))))
  refine hmPrimNone_ite_true ?_ (fun _ hv => mem_gsupp_pure hv)
  change (!decide ((ρ.get (embedVar (Ext.wk x))).2.2.2.1.length =
    (ρ.get (embedVar (Ext.wk x))).2.2.2.2.length)) = true
  simp [decide_eq_false hne]

private theorem mem_gsuppHm_caseOpt {Γ : List PT} {a b : PT} {e : Expr pqxdhOps Γ (.opt a)}
    {n : Comp pqxdhOps hmI Γ b} {s : Comp pqxdhOps hmI (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {v : (embedTy b).denote}
    (hv : InGsuppHm (.caseOpt e n s) ρ v) :
    ((mapExpr e).eval ρ = none ∧ InGsuppHm n ρ v) ∨
    ∃ x, (mapExpr e).eval ρ = some x ∧ InGsuppHm s (.cons x ρ) v := by
  unfold InGsuppHm at hv ⊢
  dsimp only [mapComp, wireEval] at hv
  cases he : (mapExpr e).eval ρ <;> rw [he] at hv
  · exact Or.inl ⟨rfl, hv⟩
  · exact Or.inr ⟨_, rfl, hv⟩

private theorem mem_gsuppHm_bind {Γ : List PT} {a b : PT}
    {c : Comp pqxdhOps hmI Γ a} {k : Comp pqxdhOps hmI (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {v : (embedTy b).denote}
    (hv : InGsuppHm (.bind c k) ρ v) :
    ∃ x, InGsuppHm c ρ x ∧ InGsuppHm k (.cons x ρ) v :=
  mem_gsupp_bind hv

private theorem mem_gsuppHm_ret {Γ : List PT} {t : PT}
    {e : Expr pqxdhOps Γ t} {ρ : Env (embedCtx Γ)} {v : (embedTy t).denote}
    (hv : InGsuppHm (.ret e) ρ v) : v = (mapExpr e).eval ρ :=
  mem_gsupp_pure hv

section IrredIntSendNe
attribute [local irreducible] wireEval gsupp

private theorem m5IntSend_hon_ne {S : Setup} {w M N0 : ℕ} {F : AuthKindFuels} (opk : Bool)
    {s : intShadowStHTy.denote} {xv : authSendQAtomicTy.denote}
    (hne : xv.2.2.2.1.length ≠ xv.2.2.2.2.length)
    (hS : SatW w M N0 (intStH n0N) s)
    {v : (embedTy RSIntArmH).denote}
    (hv : InGsuppHm (m5IntSendHC S F opk) (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil) v) :
    v.1.1.1 = aNoneAtomicE.eval (.cons (t := (.unit : Ty pqAtomicSig)) () .nil) ∧
    v.1.1.2 = s.1.1.1 ∧ v.2 = s.2 ∧
    SatW w M N0 (intArmShpH nNext) v.1.2 := by
  dsimp only [m5IntSendHC] at hv
  obtain ⟨mst0, hmst, hv⟩ := mem_gsuppHm_letV hv; obtain ⟨arm0, harm, hv⟩ := mem_gsuppHm_letV hv
  obtain ⟨x0, hx0, hv⟩ := mem_gsuppHm_letV hv; obtain ⟨sh0, hsh, hv⟩ := mem_gsuppHm_letV hv
  obtain ⟨_, _, hv⟩ := mem_gsuppHm_letV hv
  have hmst' : mst0 = s.1.1.1 := hmst; have harm' : arm0 = s.1.2 := harm
  have hx0' : x0 = xv := hx0; have hsh' : sh0 = s.2 := hsh
  have hArmS : SatW w M N0 (t := intArmAtomicTy) (intArmShpH n0N) arm0 :=
    harm'.symm ▸ hS.1.2
  rcases mem_gsuppHm_ite hv with ⟨_, ht⟩ | ⟨_, hf⟩
  · have hret := mem_gsuppHm_ret ht
    exact ⟨by rw [hret]; rfl, by rw [hret]; exact hmst', by rw [hret]; exact hsh',
      by rw [hret]; exact sat_intArmH_bumpSendCount_var (.succ (.succ (.succ .zero))) _ hArmS⟩
  · obtain ⟨p?, hp?, hk⟩ := mem_gsuppHm_bind hf
    have hpN : p? = none := prepareAuthM5SendHC_hm_none_of_len_ne S F.K_on F.K_ro opk _ _ _ _
      (by simpa [Env.get, embedVar, Ext.wk, hx0'] using hne) p? hp?
    rcases mem_gsuppHm_caseOpt hk with ⟨_, hn⟩ | ⟨_, hs', _⟩
    · have hret := mem_gsuppHm_ret hn
      exact ⟨by rw [hret]; rfl, by rw [hret]; exact hmst', by rw [hret]; exact hsh',
        by rw [hret]; exact sat_intArmH_bumpSendCount_var (.succ (.succ (.succ (.succ .zero)))) _ hArmS⟩
    · have : p? = some _ := hs'; rw [hpN] at this; exact nomatch this

end IrredIntSendNe

private theorem gsupp_intSend_gen {a t1 sh1 : PT} {aQ r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)} {xv : aQ.denote} {s1 : intShadowStTy.denote}
    {s2 : (embedTy sh1).denote} {ρ : Env Γ}
    (c : Comp pqxdhOps hmI [a] (.prod t1 sh1))
    (e : Expr pqAtomicOps (aQ :: intShadowStTy :: embedTy sh1 :: Γ) (embedTy a))
    (sync : Comp pqAtomicOps pqPrfHmacIface (embedTy t1 :: aQ :: intShadowStTy :: Γ) (.prod r authM5ShadowStTy))
    (armE : Expr pqAtomicOps ((.prod r authM5ShadowStTy) :: embedTy t1 :: aQ :: intShadowStTy :: Γ) intArmAtomicTy)
    {P : (Ty.prod r (.prod intShadowStTy (embedTy sh1))).denote → Prop}
    (hPost : ∀ z, InGsuppHm c (.cons (e.eval (.cons xv (.cons s1 (.cons s2 ρ)))) .nil) z →
      ∀ p ∈ gsupp pqPrfHmacIface HonestHmAnsR (wireEval sync (.cons z.1 (.cons xv (.cons s1 ρ)))),
        P (p.1, ((p.2, armE.eval (.cons p (.cons z.1 (.cons xv (.cons s1 ρ))))), z.2))) :
    ∀ v ∈ gsupp pqPrfHmacIface HonestHmAnsR
        (wireEval (shadowBindC (t := embedTy t1) (liftM5Comp1 tlPrfHmac c e)
          (.bind sync (.ret (.pair (.fst .v0) (.pair (.snd .v0) armE)))))
          (.cons xv (.cons (t := .prod intShadowStTy (embedTy sh1)) (s1, s2) ρ))), P v := by
  intro v hv
  obtain ⟨z, hz, q, hq1, hvEq⟩ := mem_gsuppHm_shadowBindC (liftM5Comp1 tlPrfHmac c e)
    (.bind sync (.ret (.pair (.fst .v0) (.pair (.snd .v0) armE)))) xv s1 s2 ρ hv
  obtain ⟨p, hpg, hqp⟩ := mem_gsupp_bind hq1; cases mem_gsupp_pure hqp
  rw [hvEq]; exact hPost z (mem_gsuppHm_liftM5Comp1 c e hz) p hpg

section IrredIntRecvHon
attribute [local irreducible] wireEval gsupp

private theorem int_sendArm_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    (s : intShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w (n / 18) (intN0 b k) (intStH n0N) s)
    (opk : Bool) (u' : Fin S.N_id) (iVal : ℕ) (bu : _root_.SignalPqxdh.PreKeyBundleInput) (m0 m1 : Bytes)
    (htEq : if opk then ∃ i : Fin S.N_send_opk, i.val = iVal ∧ t = .sendOPK u' i bu m0 m1
            else ∃ i : Fin S.N_send_no_opk, i.val = iVal ∧ t = .sendNoOPK u' i bu m0 m1) :
    ∀ v ∈ gsupp pqPrfHmacIface HonestHmAnsR
        (wireEval (m5IntSendArmHC S (FK S b) opk)
          (.cons (u'.val, (iVal, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
            (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
      SatW w (n / 18) (intN0 b (k + 1)) (intStH n0N) v.2 := by
  rcases s with ⟨s1, s2⟩
  let F := FK S b
  let xv : authSendQAtomicTy.denote := (u'.val, (iVal, (_root_.ReductionDsl.bundleV bu, (m0, m1))))
  change ∀ v ∈ gsupp pqPrfHmacIface HonestHmAnsR
      (wireEval (m5IntSendArmHC S F opk) (.cons xv (.cons (s1, s2) (.cons ((authCodec S).qenc t) .nil)))), _
  have hn : n ≤ 2 ^ 20 := hs.2.2.1; have hN := intN0_ge32 b k
  have hCtx : RegimeCtx w (n / 18) (intN0 b k) F := int_ctx hs (by clear * - hn; omega) (by clear * - hk; omega)
  have hFs : ValFitsW w sEnc intShadowStHTy (s1, s2) := valFitsW_of_sat_rshp hCtx (by krfl) hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hFxv : ValFitsW w sEnc authSendQAtomicTy xv := by
    cases opk <;> (rcases htEq with ⟨i, rfl, hte⟩; rw [hte] at hFq; exact hFq)
  have hStep : ∀ {u : intShadowStHTy.denote},
      SatW w (n / 18) (intN0 b k) (intStH nNext) u →
      SatW w (n / 18) (intN0 b (k + 1)) (intStH n0N) u :=
    fun h => sat_intStH_step h (by clear * -; unfold intN0; omega)
  by_cases hmEq : m0.length = m1.length
  · have hM : m0.length ≤ n / 18 := by
      cases opk <;> (
        rcases htEq with ⟨i, _, hte⟩; rw [hte] at hq
        change (BitCodec.encode (_ : ℕ) ++ BitCodec.encode u' ++ BitCodec.encode i ++
          BitCodec.encode bu ++ BitCodec.encode m0 ++ BitCodec.encode m1).length ≤ n at hq
        simp only [List.length_append, encode_bytes_len] at hq; omega)
    have hqH := authQuerySendShpH_sat (w := w) (M := n / 18) (idx := 0) hs.2.2.2.1 hN hn t
      (by cases opk
          · rcases htEq with ⟨i, _, hte⟩; exact Or.inr ⟨u', i, bu, m0, m1, hte, hM, hmEq.symm.le.trans hM⟩
          · rcases htEq with ⟨i, _, hte⟩; exact Or.inl ⟨u', i, bu, m0, m1, hte, hM, hmEq.symm.le.trans hM⟩) hq
    have hxv : SatW w (n / 18) (intN0 b k) sendShH xv := by
      cases opk <;> (rcases htEq with ⟨i, rfl, hte⟩; rw [hte] at hqH; exact hqH)
    obtain ⟨w1, hSendC⟩ := cert_hm_hon1 hCtx (eval_intSend_hon S F opk) (capsOk_intSend S F opk)
      (tagsSmall_int (by clear * - hN; omega) opk).1
      (compNatLitsOk_hm_of_leBI (by clear * - hN; omega) _ (lits_intMisc S F opk).2.2.2.2.2.1)
      (.cons (((s1.1.1, s1.2), xv), s2) .nil) ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩
      ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
    have hLift := compOkAt_liftM5Comp1_raw tlPrfHmac (m5IntSendHC S F opk)
      (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
      (.cons xv (.cons s1 (.cons s2 (.cons ((authCodec S).qenc t) .nil))))
      ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hSendC
    exact (compOkAt_shadowBindC (I := pqPrfHmacIface)
      (liftM5Comp1 tlPrfHmac (m5IntSendHC S F opk) (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
      (.bind (syncM5ShadowRespC (I := pqPrfHmacIface) F.K_cap (.fst .v0) (.snd (.fst .v2)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))
      xv s1 s2 (.cons ((authCodec S).qenc t) .nil) ⟨hFxv, hFs, hFq, trivial⟩
      (P1 := fun tv sh' => SatW w (n / 18) (intN0 b k) (t := (embedTy RSIntArmH)) (((intRespSendOutH S, intM5StShpH nNext), intArmShpH nNext), intIdealShpH nNext) (tv, sh'))
      (P2 := fun r st1 sh' => (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n ∧
        SatW w (n / 18) (intN0 b (k + 1)) (intStH n0N) (st1, sh'))
      (w1 := w1) (w2 := (1000000 + 25000000 * (2 * bits F.K_cap + 2)) + 0) hLift
      (fun tv sh' hftv _ htv =>
        compOkAt_bind ⟨hftv, hFxv, hFs.1, hFq, trivial⟩
          (compOkAt_intSync_hon (S := S) hCtx (by clear * - hN; omega) (intRespSendOutH S)
            (.cons tv (.cons xv (.cons s1 (.cons ((authCodec S).qenc t) .nil))))
            ⟨hftv, hFxv, hFs.1, hFq, trivial⟩ (.fst .v0) (.snd (.fst .v2))
            trivial trivial rfl rfl htv.1.1 hS.1.1.2)
          fun p _ hp => compOkAt_ret (cap := 0) ⟨trivial, ⟨trivial, trivial⟩⟩
            ⟨encode_rdec_le_of_intRespSendOutH hs.2.1 t hp.1, hStep ⟨⟨hp.2, htv.1.2⟩, htv.2⟩⟩ (by rfl))).2.1
  · unfold m5IntSendArmHC
    refine gsupp_intSend_gen (m5IntSendHC S F opk) (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
      (syncM5ShadowRespC (I := pqPrfHmacIface) F.K_cap (.fst .v0) (.snd (.fst .v2))) (.snd .v1) fun z hz => ?_
    obtain ⟨hr1, hr2, hr3, hr4⟩ := m5IntSend_hon_ne (F := F) opk hmEq hS hz
    have hFz1 : ValFitsW w sEnc (embedTy RSIntArm) z.1 :=
      ⟨⟨by rw [hr1]; trivial, hr2.symm ▸ hFs.1.1.1⟩, valFitsW_of_sat_rshp hCtx (by krfl) hr4⟩
    have hr1S : SatW w (n / 18) (intN0 b k) (t := authRespAtomicTy) (intRespSendOutH S) z.1.1.1 := by rw [hr1]; trivial
    have hSync := compOkAt_intSync_hon (S := S) hCtx (by clear * - hN; omega) (intRespSendOutH S)
      (.cons z.1 (.cons xv (.cons s1 (.cons ((authCodec S).qenc t) .nil))))
      ⟨hFz1, hFxv, hFs.1, hFq, trivial⟩ (.fst .v0) (.snd (.fst .v2)) trivial trivial rfl rfl
      ⟨hr1S, hr2.symm ▸ sat_rshp_le (t := authM5AtomicTy) (s1 := intM5StShpH n0N) (s2 := intM5StShpH nNext)
        (by krfl) hS.1.1.1⟩ hS.1.1.2
    exact (compOkAt_mono hSync (fun _ hps =>
      ⟨encode_rdec_le_of_intRespSendOutH hs.2.1 t hps.1,
       hStep ⟨⟨hps.2, hr4⟩, hr3.symm ▸
         sat_rshp_le (t := shA) (s1 := intIdealShpH n0N) (s2 := intIdealShpH nNext) (by krfl) hS.2⟩⟩) le_rfl).2.1

private theorem int_recvArm_hon_core {S : Setup} {b : QueryBudget} {w n k M : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total) (hM : M ≤ 2 ^ 17)
    (s : intShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w M (intN0 b k) (intStH n0N) s)
    (opk : Bool) (xv : authRecvQAtomicTy.denote) (hFxv : ValFitsW w sEnc authRecvQAtomicTy xv)
    (outR : RShp authRespAtomicTy) {w1 : ℕ}
    (hRecv : HmHonOk w
      (rawHmLift1 (m5IntRecvHC S (FK S b) opk))
      (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
      (fun y => SatW w M (intN0 b k) (t := (embedTy RSIntArm)) ((outR, intM5StShpH nNext), intArmShpH nNext) y) w1) :
    ∀ u ∈ gsupp pqPrfHmacIface HonestHmAnsR
        (wireEval (m5IntRecvArmHC S (FK S b) opk)
          (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      SatW w M (intN0 b k) outR u.1 ∧
      SatW w M (intN0 b (k + 1)) (intStH n0N) u.2 := by
  rcases s with ⟨s1, s2⟩
  let F := FK S b
  have hN := intN0_ge32 b k
  have hCtx : RegimeCtx w M (intN0 b k) F := int_ctx hs hM (by clear * - hk; omega)
  have hFs : ValFitsW w sEnc intShadowStHTy (s1, s2) := valFitsW_of_sat_rshp hCtx (by krfl) hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  exact (compOkAt_shadowBindC (I := pqPrfHmacIface)
    (.bind (liftM5Comp1 tlPrfHmac (m5IntRecvHC S F opk)
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2))
      (.ret (.pair .v0 .v3)))
    (.bind (syncM5ShadowRespC (I := pqPrfHmacIface) F.K_cap (.fst .v0) (.snd (.fst .v2)))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))
    xv s1 s2 (.cons ((authCodec S).qenc t) .nil) ⟨hFxv, hFs, hFq, trivial⟩
    (P1 := fun tv sh' => SatW w M (intN0 b k) (t := (embedTy RSIntArm)) ((outR, intM5StShpH nNext), intArmShpH nNext) tv ∧
      SatW w M (intN0 b k) (t := shA) (intIdealShpH nNext) sh')
    (P2 := fun r st1 sh' => SatW w M (intN0 b k) outR r ∧
      SatW w M (intN0 b (k + 1)) (intStH n0N) (st1, sh'))
    (w1 := w1 + 0) (w2 := (1000000 + 25000000 * (2 * bits F.K_cap + 2)) + 0)
    (compOkAt_bind ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩
      (compOkAt_liftM5Comp1_raw tlPrfHmac (m5IntRecvHC S F opk)
        (.pair (.pair (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) .v2)
        (.cons xv (.cons s1 (.cons s2 (.cons ((authCodec S).qenc t) .nil))))
        ⟨hFxv, hFs.1, hFs.2, hFq, trivial⟩ ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩ rfl hRecv)
      fun y _ hy => compOkAt_ret ⟨trivial, trivial⟩
        ⟨hy, sat_rshp_le (t := shA) (s1 := intIdealShpH n0N) (s2 := intIdealShpH nNext) (by krfl) hS.2⟩ (by rfl))
    (fun tv sh' hftv _ htv =>
      compOkAt_bind ⟨hftv, hFxv, hFs.1, hFq, trivial⟩
        (compOkAt_intSync_hon (S := S) hCtx (by clear * - hN; omega) outR
          (.cons tv (.cons xv (.cons s1 (.cons ((authCodec S).qenc t) .nil))))
          ⟨hftv, hFxv, hFs.1, hFq, trivial⟩ (.fst .v0) (.snd (.fst .v2))
          trivial trivial rfl rfl htv.1.1 hS.1.1.2)
        fun p _ hp => compOkAt_ret (cap := 0) ⟨trivial, ⟨trivial, trivial⟩⟩
          ⟨hp.1, sat_intStH_step ⟨⟨hp.2, htv.1.2⟩, htv.2⟩ (by clear * -; unfold intN0; omega)⟩ (by rfl))).2.1

private theorem cert_intRecv_hon {S : Setup} {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hN : 4096 ≤ N0) (opk : Bool)
    {inS : RShp (((authM5AtomicTy.prod intArmAtomicTy).prod authRecvQAtomicTy).prod shA)}
    {outS : RShp (embedTy RSIntArm)}
    (hCert : checkHon1 outS (evalCompR pqPrfHmacIface pqHmHooksHonest true (tsRecv opk) (.cons inS .nil)
      (rawHmLift1 (m5IntRecvHC S F opk))) = true)
    (ρ : Env [(((authM5AtomicTy.prod intArmAtomicTy).prod authRecvQAtomicTy).prod shA)])
    (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w ((REnv.cons inS .nil).toAbsEnv M 0 N0) ρ) :
    ∃ cap, HmHonOk w
      (rawHmLift1 (m5IntRecvHC S F opk)) ρ
      (fun y => SatW w M N0 outS y) cap :=
  cert_hm_hon1 hCtx hCert (capsOk_intRecv S F opk) (tagsSmall_int (N0 := N0) (by omega) opk).2.1
    (compNatLitsOk_hm_of_leBI hN _ (lits_intMisc S F opk).2.2.2.2.2.2) ρ hF hρ

private theorem int_recvArm_hon {S : Setup} {b : QueryBudget} {w n k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : k < b.q_total)
    (s : intShadowStHTy.denote) (t : AuthQuery S) (hq : ((authGame S).encQ t).length ≤ n)
    (hS : SatW w (n / 18) (intN0 b k) (intStH n0N) s)
    (opk : Bool) (k' : Fin S.N_id) (j : Fin S.N_recv) (oVal : ℕ) (msg : _root_.SignalPqxdh.PreKeyMsg)
    (htEq : if opk then ∃ o : Fin S.N_opk, o.val = oVal ∧ t = .recvOPK k' j o msg
            else ∃ l : Fin S.N_no_opk, l.val = oVal ∧ t = .recvNoOPK k' j l msg) :
    ∀ u ∈ gsupp pqPrfHmacIface HonestHmAnsR
        (wireEval (m5IntRecvArmHC S (FK S b) opk)
          (.cons (k'.val, (j.val, (oVal, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
            (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      (BitCodec.encode ((authCodec S).rdec t u.1)).length ≤ n ∧
      SatW w (n / 18) (intN0 b (k + 1)) (intStH n0N) u.2 := by
  let F := FK S b
  let xv : authRecvQAtomicTy.denote :=
    (k'.val, (j.val, (oVal, _root_.SignalPqxdh.Costed.preKeyMsgV msg)))
  change ∀ u ∈ gsupp pqPrfHmacIface HonestHmAnsR
      (wireEval (m5IntRecvArmHC S F opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))), _
  have hn : n ≤ 2 ^ 20 := hs.2.2.1; have hN := intN0_ge32 b k
  have hCtx0 : RegimeCtx w (n / 18) (intN0 b k) F := int_ctx hs (by clear * - hn; omega) (by clear * - hk; omega)
  have hFs : ValFitsW w sEnc intShadowStHTy s := valFitsW_of_sat_rshp hCtx0 (by krfl) hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  have hFxv : ValFitsW w sEnc authRecvQAtomicTy xv := by
    cases opk <;> (rcases htEq with ⟨o, rfl, hte⟩; rw [hte] at hFq; exact hFq)
  have hSt : ∀ u ∈ gsupp pqPrfHmacIface HonestHmAnsR
      (wireEval (m5IntRecvArmHC S F opk) (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      SatW w (n / 18) (intN0 b (k + 1)) (intStH n0N) u.2 := by
    have hk0 : (authGame S).kind t = 0 := by cases opk <;> (rcases htEq with ⟨o, _, hte⟩; rw [hte]; rfl)
    have hqOn := authQueryOnShp_sat (w := w) (nQ := 2 ^ 20) (idx := 0) hs.2.2.2.1 hN t hk0 (hq.trans hs.2.2.1)
    have hxv0 : SatW w 0 (intN0 b k) recvShW xv := by
      cases opk <;> (rcases htEq with ⟨o, rfl, hte⟩; rw [hte] at hqOn; exact hqOn)
    have hxv0 : SatW w (n / 18) (intN0 b k) recvShW xv :=
      sat_rshp_mono_noM (by krfl) le_rfl hxv0
    obtain ⟨_, hRecv⟩ := cert_intRecv_hon hCtx0 (by clear * - hN; omega) opk (eval_intRecv_hon_st S F opk)
      (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
      ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv0⟩, hS.2⟩, trivial⟩
    exact imp_gsupp (int_recvArm_hon_core hs hk (by omega) s t hq hS opk xv hFxv
      (RShp.join authRespAtomicTy intRespOnOutW (respRecvOutH S)) hRecv) fun _ h => h.2
  refine gsupp_and ?_ hSt
  by_cases hkem : 165 ≤ msg.hdr.kemCt.length
  · let M := max (n / 18) msg.aeadCt.length
    have hMle : M ≤ 2 ^ 17 := by
      have hct : msg.aeadCt.length ≤ n / 9 := by
        cases opk <;> (
          rcases htEq with ⟨o, _, hte⟩; rw [hte] at hq
          change (BitCodec.encode (_ : ℕ) ++ BitCodec.encode k' ++ BitCodec.encode j ++ BitCodec.encode o ++
            ((BitCodec.encode msg.hdr.ikAPk ++ BitCodec.encode msg.hdr.ekAPk ++ BitCodec.encode msg.hdr.spkId ++
              BitCodec.encode msg.hdr.opkId? ++ BitCodec.encode msg.hdr.pqspkId ++ BitCodec.encode msg.hdr.kemCt) ++
              BitCodec.encode msg.ephAPk ++ BitCodec.encode msg.pqRatchetMsg ++ BitCodec.encode msg.aeadCt)).length ≤ n at hq
          simp only [List.length_append, encode_bytes_len] at hq; omega)
      dsimp only [M]; omega
    have hCtxM : RegimeCtx w M (intN0 b k) F := int_ctx hs hMle (by clear * - hk; omega)
    have hSM := AbsVal.sat_mono pqBaseAbs w _ _ _ s
      (rshp_toAbsVal_mono_M (le_max_left (n / 18) msg.aeadCt.length) _ _) hS
    have hqH := authQueryRecvShpH_sat (w := w) (M := M) (idx := 0) hs.2.2.2.1 hN hn t
      (by cases opk
          · rcases htEq with ⟨o, _, hte⟩; exact Or.inr ⟨k', j, o, msg, hte, le_max_right _ _⟩
          · rcases htEq with ⟨o, _, hte⟩; exact Or.inl ⟨k', j, o, msg, hte, le_max_right _ _⟩) hq
    have hxv : SatW w M (intN0 b k) recvShH xv := by
      cases opk <;> (rcases htEq with ⟨o, rfl, hte⟩; rw [hte] at hqH; exact hqH)
    obtain ⟨_, hRecv⟩ := cert_intRecv_hon hCtxM (by clear * - hN; omega) opk (eval_intRecv_hon S F opk)
      (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
      ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨⟨hSM.1.1.1, hSM.1.2⟩, hxv⟩, hSM.2⟩, trivial⟩
    exact imp_gsupp (int_recvArm_hon_core hs hk hMle s t hq hSM opk xv hFxv (respRecvOutH S) hRecv) fun _ h =>
      encode_rdec_le_of_intRecvOutH hs.2.1 hq hkem
        (by cases opk
            · rcases htEq with ⟨o, _, hte⟩; exact Or.inr ⟨o, hte⟩
            · rcases htEq with ⟨o, _, hte⟩; exact Or.inl ⟨o, hte⟩) h.1
  · have hqH := authQueryRecvShortKemShpH_sat (w := w) (M := n / 18) (idx := 0) hs.2.2.2.1 hN hn t
      (by cases opk
          · rcases htEq with ⟨o, _, hte⟩; exact Or.inr ⟨k', j, o, msg, hte, by omega⟩
          · rcases htEq with ⟨o, _, hte⟩; exact Or.inl ⟨k', j, o, msg, hte, by omega⟩) hq
    have hxv : SatW w (n / 18) (intN0 b k) recvShShortH xv := by
      cases opk <;> (rcases htEq with ⟨o, rfl, hte⟩; rw [hte] at hqH; exact hqH)
    obtain ⟨_, hRecv⟩ := cert_intRecv_hon hCtx0 (by clear * - hN; omega) opk (eval_intRecv_shortKem_hon S F opk)
      (.cons (((s.1.1.1, s.1.2), xv), s.2) .nil)
      ⟨⟨⟨⟨hFs.1.1.1, hFs.1.2⟩, hFxv⟩, hFs.2⟩, trivial⟩ ⟨⟨⟨⟨hS.1.1.1, hS.1.2⟩, hxv⟩, hS.2⟩, trivial⟩
    exact imp_gsupp (int_recvArm_hon_core hs hk (by omega) s t hq hS opk xv hFxv (respRecvShortKemOutH S) hRecv) fun u h =>
      encode_rdec_le_of_respFitR hs.2.1 t hq u.1 (respRecvShortKemOutH_to_respFitR (q := t) h.1)

private theorem int_handle_hon {S : Setup} {b : QueryBudget} {w n c0 c1 : ℕ}
    (hs : UnboundedAuthSide S b w n) (hk : c0 + c1 < b.q_total)
    (s : (canonAuIntM5R S b w (pos64 hs.1.1)).σ.denote) (t : AuthQuery S)
    (hq : ((authGame S).encQ t).length ≤ n)
    (hR : IntReachW S b w (pos64 hs.1.1) c0 c1 s)
    (hHon : IntHonStH S b w n (pos64 hs.1.1) s) :
    let hw0 := pos64 hs.1.1
    ∀ v ∈ gsupp (auHmJ w hw0) HonestHmAnsR
        (wireEval (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
      IntHonStH S b w n hw0 v.2 := by
  have hw0 := pos64 hs.1.1; let k := c0 + c1
  obtain ⟨_, hSH⟩ := hHon
  have hS : SatW w (n / 18) (intN0 b k) (intStH n0N) s :=
    sat_replace_N0_of_natLeB intShadowStHTy (intStW n0N) (intStH n0N) (by krfl) s hR hSH
  suffices ∀ v ∈ gsupp (auHmJ w hw0) HonestHmAnsR
      (wireEval (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
      SatW w (n / 18) (intN0 b (k + 1)) (intStH n0N) v.2 from
    fun v hv => let ⟨h1, h2⟩ := this v hv; ⟨h1, intN0 b (k + 1), h2⟩; let F := FK S b
  rw [canonAuIntM5R_handle_eq]
  refine gsupp_canonPrfHmacC_reSamp_honest hw0 _ (int_inRange_all S b).2.1 ?_
  have hn : n ≤ 2 ^ 20 := hs.2.2.1; have hN := intN0_ge32 b k
  have hCtx : RegimeCtx w (n / 18) (intN0 b k) F := int_ctx hs (by clear * - hn; omega) (by clear * - hk; omega)
  have hFs : ValFitsW w sEnc intShadowStHTy s := valFitsW_of_sat_rshp hCtx (by krfl) hS
  have hFq : ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) := auth_q_fit hs hq
  let Ph : (authCodec S).R.denote × intShadowStHTy.denote → Prop := fun v =>
    (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧
    SatW w (n / 18) (intN0 b (k + 1)) (intStH n0N) v.2
  have hPost : ∀ v : (authCodec S).R.denote × intShadowStHTy.denote,
      (SatW w (n / 18) (intN0 b k) (respBaseOutH S) v.1 ∧
       SatW w (n / 18) (intN0 b k) (intStH nNext) v.2) → Ph v :=
    fun v hy => ⟨encode_rdec_le_of_respFitR hs.2.1 t hq v.1 (respBaseOutH_to_respFitR hy.1),
      sat_intStH_step hy.2 (by clear * -; unfold intN0; omega)⟩
  have hTs := tagsSmall_int (N0 := intN0 b k) (by clear * - hN; omega) true
  have hIdealN := sat_rshp_le (t := shA) (s1 := intIdealShpH n0N) (s2 := intIdealShpH nNext) (by krfl) hS.2
  have hBase : ∀ {arg : PT}
      (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
        Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
      {argShp : RShp (embedTy arg)} {ts : List FuelTag},
      checkHon2 (respBaseOutH S) (intM5StShpH nNext)
        (evalCompR pqPrfHmacIface pqHmHooksHonest true ts (.cons (intM5StShpH n0N, argShp) .nil)
          (intBaseC step)) = true →
      CapsOk F (compLoopCaps pqPrfHmacIface (intBaseC step)) ts →
      TagsSmall (intN0 b k) ts → compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC step) = true →
      ∀ (av : (embedTy arg).denote), ValFitsW w sEnc (embedTy arg) av →
        SatW w (n / 18) (intN0 b k) argShp av →
        ∀ v ∈ gsupp pqPrfHmacIface HonestHmAnsR
            (wireEval (shadowArmC (sh := shA) (m5IntBaseArmC S step))
              (.cons av (.cons s (.cons ((authCodec S).qenc t) .nil)))), Ph v := by
    intro arg step argShp ts hCert hCaps hSm hLits av hFav hav
    obtain ⟨_, hOK⟩ := cert_hm_hon2 hCtx hCert hCaps hSm (compNatLitsOk_hm_of_leBI (by clear * - hN; omega) _ hLits)
      (.cons (s.1.1.1, av) .nil) ⟨⟨hFs.1.1.1, hFav⟩, trivial⟩ ⟨⟨hS.1.1.1, hav⟩, trivial⟩
    exact (compOkAt_intBaseArm (S := S) step av s (.cons ((authCodec S).qenc t) .nil) hOK
      ⟨hFav, hFs, hFq, trivial⟩ fun _ hy => hPost _
        ⟨hy.1, ⟨⟨hy.2, sat_roBothAvl_to_next hS.1.1.2⟩,
          sat_rshp_le (t := intArmAtomicTy) (s1 := intArmShpH n0N) (s2 := intArmShpH nNext) (by krfl) hS.1.2⟩,
          hIdealN⟩).2.1
  have hqBase := fun
      (hNS : (∀ u i bu m0 m1, t ≠ .sendOPK u i bu m0 m1) ∧ (∀ u i bu m0 m1, t ≠ .sendNoOPK u i bu m0 m1))
      (hNR : (∀ k j o m, t ≠ .recvOPK k j o m) ∧ (∀ k j l m, t ≠ .recvNoOPK k j l m)) =>
    authQueryBaseShpH_sat (w := w) (M := n / 18) (idx := 0) hs.2.2.2.1 hN hn t hNS hNR hq
  have hqOff := fun (hk1 : (authGame S).kind t = 1) =>
    authQueryOffShpC_sat (w := w) (nQ := 2 ^ 20) (N0 := intN0 b k) (idx := 0) (M := n / 18)
      le_rfl t hk1 (hq.trans hs.2.2.1)
  have hRoH : ∀ {a : Ty pqAtomicSig} {argS : RShp a}
      {body : Comp pqAtomicOps pqPrfHmacIface [a, intShadowStTy] (.prod authRespAtomicTy intShadowStTy)}
      {bodyExt : Comp pqAtomicOps pqPrfHmacIface [a, intShadowStTy, (authCodec S).Q] (.prod authRespAtomicTy intShadowStTy)},
      compRename (renHead2 (Γ := [(authCodec S).Q])) body = bodyExt →
      checkHon2 (respBaseOutH S) ((intM5StShpH nNext, roBothAvlShpW nNext), intArmShpH nNext)
        (evalCompR pqPrfHmacIface pqHmHooksHonest true [cK, cK]
          (.cons argS (.cons ((intM5StShpH n0N, roBothAvlShpW n0N), intArmShpH n0N) .nil)) body) = true →
      CapsOk F (compLoopCaps pqPrfHmacIface body) [cK, cK] →
      compLitsLeBI pqPrfHmacIface rfl 4096 body = true →
      ∀ (av : a.denote), ValFitsW w sEnc a av → SatW w (n / 18) (intN0 b k) argS av →
        ∀ v ∈ gsupp pqPrfHmacIface HonestHmAnsR
            (wireEval (shadowArmC (sh := shA) bodyExt) (.cons av (.cons s (.cons ((authCodec S).qenc t) .nil)))), Ph v := by
    intro a argS body bodyExt hRen hC hCp hL av hFv ha
    obtain ⟨_, hBody⟩ := cert_hm_hon2 hCtx hC hCp hTs.2.2.2.2.1
      (compNatLitsOk_hm_of_leBI (by clear * - hN; omega) _ hL)
      (.cons av (.cons s.1 .nil)) ⟨hFv, hFs.1, trivial⟩ ⟨ha, hS.1, trivial⟩
    exact (compOkAt_intRoAny (S := S) hRen av s ((authCodec S).qenc t) hBody ⟨hFv, hFs, hFq, trivial⟩
      fun _ hu => hPost _ ⟨hu.1, hu.2, hIdealN⟩).2.1
  dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine gsupp_dispatchAuthQ (sTy := intShadowStHTy) _ _ _ _ _ _ _ _ _ _ _ _ s t _
    (fun u ht => by
      subst ht; exact hBase (fun mst x => m5InitPrin1KeyB false F.K_on mst x)
        (eval_intBase_hon F.K_on S).1 (capsOk_intBase F).1 hTs.2.2.2.2.2.1 (lits_intBase F.K_on).1 u.val hFq
        (hqBase ⟨by simp, by simp⟩ ⟨by simp, by simp⟩))
    (fun u ht => by
      subst ht; exact hBase (fun mst x => m5CorruptB false F.K_on mst x)
        (eval_intBase_hon F.K_on S).2.1 (capsOk_intBase F).2.1 hTs.2.2.2.2.2.2 (lits_intBase F.K_on).2.1 u.val hFq
        (hqBase ⟨by simp, by simp⟩ ⟨by simp, by simp⟩))
    (fun u j ht => by
      subst ht; exact hBase (fun mst x => m5GenSpkB false F.K_on mst x)
        (eval_intBase_hon F.K_on S).2.2.1 (capsOk_intBase F).2.2.1 hTs.2.2.2.2.2.2 (lits_intBase F.K_on).2.2.1
        (u.val, j.val) hFq (hqBase ⟨by simp, by simp⟩ ⟨by simp, by simp⟩))
    (fun u j o ht => by
      subst ht; exact hBase (fun mst x => m5GenOpkB false F.K_on mst x)
        (eval_intBase_hon F.K_on S).2.2.2.1 (capsOk_intBase F).2.2.2.1 hTs.2.2.2.2.2.1 (lits_intBase F.K_on).2.2.2.1
        (u.val, (j.val, o.val)) hFq (hqBase ⟨by simp, by simp⟩ ⟨by simp, by simp⟩))
    (fun u' i bu m0 m1 ht => int_sendArm_hon hs hk s t hq hS true u' i.val bu m0 m1 ⟨i, rfl, ht⟩)
    (fun u' i bu m0 m1 ht => int_sendArm_hon hs hk s t hq hS false u' i.val bu m0 m1 ⟨i, rfl, ht⟩)
    (fun k' j o msg ht => int_recvArm_hon hs hk s t hq hS true k' j o.val msg ⟨o, rfl, ht⟩)
    (fun k' j l msg ht => int_recvArm_hon hs hk s t hq hS false k' j l.val msg ⟨l, rfl, ht⟩)
    (fun sec ht => by
      subst ht; exact hRoH (body := intRoArmBodyC F.K_cap) (intRoArmBodyC_ren F.K_cap) (eval_intRo_hon F.K_cap S)
        (capsOk_intRoSync F).1 (lits_intMisc S F true).2.1 sec hFq (hqOff rfl))
    (fun rk dh ht => by
      subst ht; exact hRoH (body := intRoRootArmBodyC F.K_cap) (intRoRootArmBodyC_ren F.K_cap) (eval_intRoRoot_hon F.K_cap S)
        (capsOk_intRoSync F).2.1 (lits_intMisc S F true).2.2.1 (rk, dh) hFq (hqOff rfl))
    (fun ht _ hv => by
      cases mem_gsupp_wireEval_ret hv
      exact ⟨encode_rdec_le_of_respFitR hs.2.1 t hq _
          (by simp [ht, PqAuthRegimePrim.RespFitR, authRdec, projVal, aNoneAtomicE, Expr.eval]),
        AbsVal.sat_mono pqBaseAbs w _ _ _ s
          (RShp.toAbsVal_mono_N0 (N0 := intN0 b k) (N0' := intN0 b (k + 1))
            (by clear * -; unfold intN0; omega) _ _) hS⟩)
    (fun sk ht => by
      subst ht; exact hBase (fun mst x => m5RegisterB false mst x)
        (eval_intBase_hon F.K_on S).2.2.2.2 (capsOk_intBase F).2.2.2.2 trivial (lits_intBase F.K_on).2.2.2.2 sk hFq
        (hqBase ⟨by simp, by simp⟩ ⟨by simp, by simp⟩))

end IrredIntRecvHon

end PhaseReach

/-! ## §4. Unified `M5PrfCoreInst` Instance & Closed Exports (`Auth.int`) -/

section ClosedExports

attribute [local irreducible] prfHmacM5_1KeyKindProgH pqBaseSampFn pqAuthEMF
  pqECNatPrfHmacG authM5IntSplitNums

set_option linter.style.haveILetI false in
private noncomputable def auIntM5CoreInst (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    @M5PrfCoreInst _ _ (primSpec + prfHmacSpec) _ inferInstance inferInstance
      (auHmJ w (pos64 hs.1.1))
      (auHmWS w (pos64 hs.1.1)).domCodec (auHmWS w (pos64 hs.1.1)).pairCodec
      S b w n hs .unit := by
  have hw64 : 64 ≤ w := hs.1.1; have hw192 : w ≤ 192 := hs.1.2; have hw0 : 0 < w := pos64 hw64
  let R := canonAuIntM5R S b w hw0; let sp := authM5IntSplitNums S b; let m0 := authKindCounts b 0
  letI := (auHmWS w hw0).domCodec; letI := (auHmWS w hw0).pairCodec
  exact
    { e := (auHmWS w hw0).wireIso
      cIn := (intWire (authGame S)).cIn
      bridge := (intWire (authGame S)).bridge
      ansBud := pqChalAnsBudget
      InHon := UnitInHonest
      AnsHon := IntAnsHonest
      Ans := pqHmReSampAns w hw0
      ShortDom := AuHmShortDom
      EC := pqECNatPrfHmacG w hw0 authAnsCap
      R := R
      rc := canonAuIntM5NatRC S b hw64 n
      sp := sp
      xFin := authM5IntXF b
      tSOn := 26 * (n + 1) + 3400000000
      respOnMax := n + 8 * 2 ^ 23 + 2048
      tBOn := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10725 * sp.cOn + (4000000000 * (m0 + 1) + 150 * (n + 1)))
      tBOff := min (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
        (10035 * sp.cOff + 30 * (n + 1) + 400000000)
      LX := unitLay
      hLX := layW_unit w
      hnX := rfl
      Reach := IntReachW S b w hw0
      HonSt := IntHonStH S b w n hw0
      hRC := rfl
      hGen := canonAuIntM5G_redGenOK1HT S b hw64 hw192
      hXBI := auHm_compXB_exactX w hw0 R.init
      hXBS := auHm_compXB_exactX w hw0 R.handle
      hXBF := auHm_compXB_exactX w hw0 R.finish
      hReq := let ⟨⟨_, r1⟩, ⟨_, r2⟩, ⟨_, r3⟩⟩ := intM5H_phases_le S b hw64 hw0; ⟨r1, r2, r3⟩
      hHpFin := fun c0 c1 hc0 hc1 => by
        have h := canonAuIntM5_hp_le_hm (n := n) S b hw0
          (q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2) hc0 hc1
        dsimp only [sp, R, pqCanon1Hp, hp2Kind, m5PrfDeltaInit, m5PrfDelta0, m5PrfDelta1] at h ⊢
        generalize (canonAuIntM5R S b w hw0).init.cost = ci at h ⊢
        generalize (canonAuIntM5R S b w hw0).finish.cost = cf at h ⊢
        generalize pqCanonHB w (authNIO n) = hb at h ⊢
        generalize pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n = hm at h ⊢
        omega
      htSOn_max := by have := authNIO_ge_n n; unfold pqCanonTSMax; omega
      hSerOn := fun t r _ hnoDh hrlen => by
        have h23 := authRSer_worstCase_ansCap23_le w (π := []) (by simp) t hnoDh hrlen
        clear * - h23; omega
      hTBOn_delta := by
        have hmin := Nat.min_le_right
          (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10725 * sp.cOn + (4000000000 * (m0 + 1) + 150 * (n + 1)))
        dsimp only [m5PrfDelta0, PqCanonTouchedAt.pqCanonDelta]; omega
      hTBOff_delta := by
        have hmin := Nat.min_le_right
          (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
          (10035 * sp.cOff + 30 * (n + 1) + 400000000)
        dsimp only [m5PrfDelta1, PqCanonTouchedAt.pqCanonDelta]; omega
      hFuelOn := fun t h0 => (auIntM5_stepFuel_ge S b hw64 (hw0 := hw0) n t).1 h0
      hFuelOff := fun t h0 => (auIntM5_stepFuel_ge S b hw64 (hw0 := hw0) n t).2 h0
      hInitIn := fun u _ => by
        cases u; have hbs : (intWire (authGame S)).cIn.encode () = [] := rfl
        have hall := int_init_all hs
        exact ⟨inOK_pqCanonHB_of_len_le hw0 hs.2.2.2.2 (by rw [hbs]; exact Nat.zero_le _),
          by rw [hbs, unit_layEnc]; rfl, by simp [unitLay, LayOK], trivial,
          by rw [hbs]; simp only [unitLay, ndesSlopeTD, laySlope, layConst, List.length_nil]; omega,
          hall.2.2, hall.1⟩
      hStepFits := fun _ _ s t _ _ hsum _ _ hlen hR => (int_handle_dom hs hsum s t hlen hR).1
      hStepOut := fun _ _ s t _ _ hsum _ _ hlen hR v hv => (int_handle_dom hs hsum s t hlen hR).2.1 v hv
      hStepTB := fun _ _ s t _ _ hsum _ _ hlen hR => by
        have hCostUnif := Nat.mul_le_mul_left 35
          (costAtS_le_cost R.handle (.cons s (.cons ((authCodec S).qenc t) .nil)))
        have hxS := (int_handle_dom hs hsum s t hlen hR).2.2.2
        by_cases h0 : (authGame S).kind t = 0
        · have hc_on := canonAuIntM5_costAtS_on_le S b w hw0 s t
            ((authGame_kind_Zero_or_One S t).1.mp h0)
          simp only [h0, ↓reduceIte, sp, m0] at hxS ⊢
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            ((Nat.add_le_add hc_on (le_trans hxS (Nat.min_le_right _ _))).trans (by omega))
        · have hc_off := (canonAuIntM5R_handle_kind1_off S b w hw0 s t h0).2.2
          simp only [h0, ↓reduceIte, sp] at hxS ⊢
          exact le_min (Nat.add_le_add hCostUnif (le_trans hxS (Nat.min_le_left _ _)))
            ((Nat.add_le_add hc_off (le_trans hxS (Nat.min_le_right _ _))).trans (by omega))
      hFinFits := fun _ _ s bv _ _ hsum hR => (int_fin_all hs hsum s bv hR).1
      hFinEx := fun _ _ s bv _ _ hsum hR => (int_fin_all hs hsum s bv hR).2
      hShortToAns := auHm_shortAnsAt_to_nativeAnsAG w hw0
      hAnsHonShort := intAnsHonest_shortAnsAt
      hInHonLen := fun u _ => by cases u; exact Nat.zero_le _
      hInitQ0 := canonAuIntM5R_init_queries_zero S b w hw0
      hFinQ := fun _ _ s bv _ _ _ _ =>
        guardedQueriesWithin_mono (pqHmShortReSampAns w hw0) _ (fun _ => 1) _
          (canonAuIntM5R_finish_queries_le S b w hw0)
          (wireEval_queriesWithin (pqHmShortReSampAns w hw0) _ (fun _ => 1) (fun _ => 0) _ _
            ((canonAuIntM5R_init_finish_compQFit S b w hw0 _ _ fun g x h => (noVarHm_dom g x h).1).2 _))
      hStepQ0 := fun _ _ s t _ _ hlt h0 hlen hR =>
        guardedQueriesWithin_mono (pqHmShortReSampAns w hw0) _ (fun _ => 1) _
          (canonAuIntM5R_handle_queries_le S b (b.q_ro + b.q_roRoot) w hw0)
          (wireEval_queriesWithin (pqHmShortReSampAns w hw0) _ (fun _ => 1) (fun _ => 0) _ _
            (int_handle_short hs hlt s t h0 hlen hR))
      hStepQ1 := fun s t hk =>
        (canonAuIntM5R_handle_kind1_off S b w hw0 s t (by rw [hk]; decide)).2.1
          (pqHmShortReSampAns w hw0) _ (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
      hInitReach := fun u _ v hv => by cases u; exact (int_init_all hs).2.1 v hv
      hInitHon := fun u _ v hvW => by
        cases u
        exact int_init_hon hs v
          (supportWhere_subset_gsupp (I := auHmJ w hw0) HonestHmAnsR _ (fun _ _ _ h => h) _ hvW)
      hStepHon := fun _ _ s t _ _ hlt _ _ hlen hR hSH v hvW =>
        int_handle_hon hs hlt s t hlen hR hSH v
          (supportWhere_subset_gsupp (I := auHmJ w hw0) HonestHmAnsR _ (fun _ _ _ h => h) _ hvW) }

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` `KernelSim1` export** (zero residual hypotheses). -/
theorem auIntM5_kernel_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))
      (intWire (authGame S)) (authM5IntRed S b w n) w b.q_total A.1.run () := by
  have hw64 : 64 ≤ w := hs.1.1; have hw0 : 0 < w := pos64 hw64
  let B_ws := pqPrfHmacWireSecW tightWidths; let f := pqBaseSampFn w hw0
  letI := B_ws.domCodec; letI := B_ws.pairCodec
  letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
  rw [authM5IntRed_of_ge64 S b hw64 n]
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  unfold KernelSim1 Computational.Proofs.WordRAM.Form1.Pqxdh.Link.KernelSim1Aux
  have hK := (auIntM5CoreInst S b hs).kernel_eq hQ hQ0 hQ1 hFit () (Nat.zero_le _)
  dsimp only [M5PrfCoreInst.wire, M5PrfCoreInst.R0, auIntM5CoreInst, auHmJ,
    authM5IntTrans, authM5IntKs] at hK ⊢
  exact hK

private theorem auIntM5_dom_of_bounds (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A₀ : AnsPred (auHmJ w (by have := hs.1.1; omega)))
    (Q_dom₀ : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQ₀ : ∀ g x, noVarHm g = true → Q_dom₀ g x)
    (hStepOn : ∀ {c0 c1 : ℕ} {s : (canonAuIntM5R S b w (by have := hs.1.1; omega)).σ.denote}
      {t : AuthQuery S},
      c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
      (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n →
      IntReachW S b w (by have := hs.1.1; omega) c0 c1 s →
      compQFit A₀ Q_dom₀ (canonAuIntM5R S b w (by have := hs.1.1; omega)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (Ans' : AnsPred pqPrfHmacIface) (hAns₀ : ∀ g x y, Ans' g x y → A₀ g x y)
    (hAns : ∀ g x y, Ans' g x y → pqHmReSampAns w (by have := hs.1.1; omega) g x y)
    (Q_dom : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop)
    (hQdom : ∀ g x, Q_dom₀ g x → Q_dom g x)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ n) oa) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega)) Ans' Q_dom
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)) oa () := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hIF := canonAuIntM5R_init_finish_compQFit S b w hw0 A₀ Q_dom₀ hQ₀
  refine canonDom1_of_eq_reSampR (pqBaseSampFn w hw0) rfl Ans' Q_dom
    (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))
    (canonAuIntM5R S b w hw0) HEq.rfl oa () Ans' HEq.rfl Q_dom HEq.rfl ?_
  exact wireRedR_queriesWithin_reach2 (I := auHmJ w hw0) Ans' Q_dom (canonAuIntM5R S b w hw0)
    (authGame S) (fun t => ((authGame S).encQ t).length ≤ n) (IntReachW S b w hw0) () b.q_total
    (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => (int_init_all hs).2.1 v (gsupp_mono_ans (I₁ := auHmJ w hw0) hAns _ hv))
    (fun _ _ s t hklt _ _ _ _ ht hR v hv =>
      ((int_handle_dom hs hklt s t ht hR).2.1 v (gsupp_mono_ans (I₁ := auHmJ w hw0) hAns _ hv)).2.1)
    (compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom _ _ (hIF.1 (.cons () .nil)))
    (fun _ _ t s hklt _ hc1 hk0 _ ht hR =>
      compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom _ _
        (by by_cases h0 : (authGame S).kind t = 0
            · exact hStepOn (hk0 h0) hc1 hklt h0 ht hR
            · exact (canonAuIntM5R_handle_kind1_off S b w hw0 s t h0).1 A₀ Q_dom₀))
    (fun _ _ s bv _ _ _ _ => compQFit_mono_ans_dom (I := auHmJ w hw0) hAns₀ hQdom _ _ (hIF.2 (.cons s (.cons bv .nil))))
    oa hQ hQ0 hQ1 hFit

/-- **Closed Audit-M5 `Auth.int` `CanonDom1` export** (`AuthHmDomShort (2 ^ 17) ...`). -/
theorem auIntM5_dom_hmDomShort_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (A : BoundedAdv (AuthAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)) A.1.run () := by
  obtain ⟨hQ, hQ0, hQ1⟩ := authAdv_kind_bounds A
  exact auIntM5_dom_of_bounds S b hs (pqHmReSampAns w (by have := hs.1.1; omega))
    (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun g x h => (noVarHm_dom g x h).2)
    (fun _ _ hklt _ ht hR => (int_handle_dom hs hklt _ _ ht hR).2.2.1)
    (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
    (fun _ _ _ h => h) (fun _ _ _ h => h)
    (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (fun _ _ h => h) A.1.run hQ hQ0 hQ1 hFit

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` conjoined-guard `CanonDom1` export** (`AuthMkIntRes.AuHmShortDom`). -/
theorem auIntM5_dom_shortDom_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (oa : OracleComp (unifSpec + authSpec S) Bool)
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa) :
    CanonDom1 (pqBaseSampFn w (by have := hs.1.1; omega))
      (fun g x' y =>
        (∃ a : (primSpec + prfHmacSpec).Range ((pqPrfHmacWireSecW tightWidths).toQ g x'),
          ShortAnsAt (primSpec + prfHmacSpec) pqChalAnsBudget
            ((pqPrfHmacWireSecW tightWidths).toQ g x') a ∧
          (pqPrfHmacWireSecW tightWidths).ansBack g x' a = y) ∧
        nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap) g x' y)
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes.AuHmShortDom
      (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b)) oa () := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  letI := (auHmWS w hw0).domCodec; letI := (auHmWS w hw0).pairCodec
  obtain ⟨hQ, hQ0, hQ1, hFit⟩ := advGameBounded_to_kindBounds hAdv
  refine auIntM5_dom_of_bounds S b hs (pqHmShortReSampAns w hw0) AuHmShortDom
    (fun g x h => (noVarHm_dom g x h).1)
    (fun _ _ hklt h0 ht hR => int_handle_short hs hklt _ _ h0 ht hR) _
    (fun g x' y h => by
      rcases h with ⟨⟨a, ha, rfl⟩, hn⟩
      exact ⟨(shortAnsAt_wireIso_iff (auHmWS w hw0).wireIso pqChalAnsBudget ⟨g, x'⟩ a).mp ha, hn⟩)
    (fun _ _ _ h => h.2)
    Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes.AuHmShortDom
    (fun g x hx => by rcases g with (t | t) | _ <;> [exact hx; (cases t <;> exact hx); exact hx])
    oa hQ hQ0 hQ1 hFit

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` `RAMHandleChainHaltsByKind` export** (zero residual hypotheses). -/
theorem auIntM5_chain_halts_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RAMHandleChainHaltsByKind (intWire (authGame S)) (authM5IntTrans S b hs.1.1 n) w RAMMacros.none
      2 b.q_total (authKindCounts b) (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (pqCanonQKind S b (b.q_ro + b.q_roRoot)) (pqCanonQFix S b (b.q_ro + b.q_roRoot)) n
      (authNIO n) (canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) pqChalAnsBudget := by
  letI := (auHmWS w (pos64 hs.1.1)).domCodec; letI := (auHmWS w (pos64 hs.1.1)).pairCodec
  have h := (auIntM5CoreInst S b hs).chain_halts_and_honestResp.1
  dsimp only [M5PrfCoreInst.wire, M5PrfCoreInst.R0, M5PrfCoreInst.ansBud, auIntM5CoreInst,
    authM5IntTrans, authM5IntKs] at h ⊢
  exact h

set_option linter.style.haveILetI false in
/-- **Closed Audit-M5 `Auth.int` `RAMHandleChainHonestResp` export** (zero residual hypotheses). -/
theorem auIntM5_honestResp_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RAMHandleChainHonestResp (intWire (authGame S)) (authM5IntTrans S b hs.1.1 n) w RAMMacros.none
      2 b.q_total (authKindCounts b) n UnitInHonest IntAnsHonest := by
  letI := (auHmWS w (pos64 hs.1.1)).domCodec; letI := (auHmWS w (pos64 hs.1.1)).pairCodec
  have h := (auIntM5CoreInst S b hs).chain_halts_and_honestResp.2
  dsimp only [M5PrfCoreInst.wire, M5PrfCoreInst.R0, M5PrfCoreInst.InHon, M5PrfCoreInst.AnsHon,
    auIntM5CoreInst, authM5IntTrans, authM5IntKs] at h ⊢
  exact h

end ClosedExports

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntSim
