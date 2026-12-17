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
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface PB Ty Var bits pqAtomicOps pqAtomicSig)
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
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfHmac compRename compRename_queries
  embedCtx embedTy embedVar mapComp mapComp_queries_le mapExpr mapSampCast
  one_le_hmacPrfOracle_qCost one_le_pqAuthChalIface_qCost projVal tlPrfHmac)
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
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk evalCompR
  compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag LinB NatB REnv RShp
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
    intro opk; unfold m5IntSendArmHC; erw [shadowBindC_queries]
    simp only [Comp.queries, syncM5ShadowRespC_queries_zero, Nat.add_zero]
    exact (liftM5Comp1_queries_le tlPrfHmac (fun _ => 1) (fun _ => 0) (fun _ => 1)
      tlPrfHmac_q1_le (m5IntSendHC S F opk) _).trans (m5IntSendHC_q1_le S F opk)
  have hRecv : ∀ opk : Bool,
      (m5IntRecvArmHC S F opk).queries (fun _ => 1) (fun _ => 0) ≤ 26 * min F.K_on S.N_dh + 60 := by
    intro opk; unfold m5IntRecvArmHC; erw [shadowBindC_queries]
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

private theorem eval_intInitLeg_dom (S : Setup) (b : QueryBudget) :
    checkWp1 ((), (intM5StShpW n0N, intArmShpW n0N)) 100 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true [] (.cons () .nil)
        (rawHmLift1 (m5IntInitLegC S b))) = true := by krfl

private theorem eval_intInitLeg_hon (S : Setup) (b : QueryBudget) :
    checkHon1 ((), (intM5StShpH n0N, intArmShpH n0N))
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [] (.cons () .nil)
        (rawHmLift1 (m5IntInitLegC S b))) = true := by krfl

private theorem eval_intInitTail_dom :
    checkWp1 ((), ((intM5StShpW n0N, roBothAvlShpW n0N), intArmShpW n0N)) 700000 0 0 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true []
        (.cons ((), (intM5StShpW n0N, intArmShpW n0N)) (.cons () .nil)) intInitTailC) = true := by krfl

private theorem eval_intInitTail_hon :
    checkHon1 ((), ((intM5StShpH n0N, roBothAvlShpW n0N), intArmShpH n0N))
      (evalCompR pqPrfHmacIface pqHmHooksHonest true []
        (.cons ((), (intM5StShpH n0N, intArmShpH n0N)) (.cons () .nil)) intInitTailC) = true := by krfl

private theorem eval_intFin_dom (K : ℕ) :
    checkFin 0 400000000 10000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true tsFin (.cons (intArmShpW n0N) .nil)
        (rawHmLift1 (m5IntFinishLegC K))) = true := by krfl

private theorem eval_intRo_dom (cap : ℕ) :
    checkWp2 respOffOutW ((intM5StShpW nNext, roBothAvlShpW nNext), intArmShpW nNext)
      600000 0 0 15000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true [cK, cK]
        (.cons bMaxM (.cons ((intM5StShpW n0N, roBothAvlShpW n0N), intArmShpW n0N) .nil))
        (intRoArmBodyC cap)) = true := by krfl

private theorem eval_intRo_hon (cap : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) ((intM5StShpH nNext, roBothAvlShpW nNext), intArmShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [cK, cK]
        (.cons bMaxM (.cons ((intM5StShpH n0N, roBothAvlShpW n0N), intArmShpH n0N) .nil))
        (intRoArmBodyC cap)) = true := by krfl

private theorem eval_intRoRoot_dom (cap : ℕ) :
    checkWp2 respOffOutW ((intM5StShpW nNext, roBothAvlShpW nNext), intArmShpW nNext)
      600000 0 0 15000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true [cK, cK]
        (.cons (bMaxM, bMaxM) (.cons ((intM5StShpW n0N, roBothAvlShpW n0N), intArmShpW n0N) .nil))
        (intRoRootArmBodyC cap)) = true := by krfl

private theorem eval_intRoRoot_hon (cap : ℕ) (S : Setup) :
    checkHon2 (respBaseOutH S) ((intM5StShpH nNext, roBothAvlShpW nNext), intArmShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true [cK, cK]
        (.cons (bMaxM, bMaxM) (.cons ((intM5StShpH n0N, roBothAvlShpW n0N), intArmShpH n0N) .nil))
        (intRoRootArmBodyC cap)) = true := by krfl

private theorem eval_intSyncBody_dom (cap : ℕ) :
    checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface pqHmHooksDom true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) cap)) = true := by krfl

private theorem eval_intSyncBody_hon (cap : ℕ) :
    checkWp1 (roBothAvlShpW nNext) 1000000 0 0 25000000
      (evalCompR pqPrfHmacIface pqHmHooksHonest true tsSync
        (.cons ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N)) .nil)
        (syncBodyC (I := pqPrfHmacIface) cap)) = true := by krfl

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
  ⟨by krfl, by krfl, by krfl, by krfl, by krfl⟩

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
  ⟨by krfl, by krfl, by krfl, by krfl, by krfl⟩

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
  ⟨by krfl, by krfl, by krfl, by krfl, by krfl⟩

private theorem eval_intSend_dom (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkWp1 (t := embedTy RSIntArmH)
      (((intRespOnOutW, intM5StShpW nNext), intArmShpW nNext), intIdealShpW nNext)
      6180000000 150000000 250000 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true tsSend
        (env1 ((((intM5StShpW n0N, intArmShpW n0N), sendShW), intIdealShpW n0N)))
        (rawHmLift1 (m5IntSendHC S F opk))) = true := by cases opk <;> krfl

private theorem eval_intSend_short (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true tsSend
      (env1 ((((intM5StShpW n0N, intArmShpW n0N), sendShW), intIdealShpW n0N)))
      (rawHmLift1 (m5IntSendHC S F opk))) = true := by cases opk <;> krfl

private theorem eval_intSend_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon1 (t := embedTy RSIntArmH)
      (((intRespSendOutH S, intM5StShpH nNext), intArmShpH nNext), intIdealShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true tsSend
        (env1 ((((intM5StShpH n0N, intArmShpH n0N), sendShH), intIdealShpH n0N)))
        (rawHmLift1 (m5IntSendHC S F opk))) = true := by cases opk <;> krfl

private theorem eval_intRecv_dom (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkWp1 (t := embedTy RSIntArm) ((intRespOnOutW, intM5StShpW nNext), intArmShpW nNext)
      3300000000 900000000 250000 0
      (evalCompR pqPrfHmacIface pqHmHooksDom true (tsRecv opk)
        (env1 ((((intM5StShpW n0N, intArmShpW n0N), recvShW), intIdealShpW n0N)))
        (rawHmLift1 (m5IntRecvHC S F opk))) = true := by cases opk <;> krfl

private theorem eval_intRecv_short32 (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkShort (evalCompR pqPrfHmacIface pqHmHooksShort true (tsRecv opk)
      (env1 ((((intM5StShpW n0N, intArmShpW n0N), recvShLen32), intIdealShpW n0N)))
      (rawHmLift1 (m5IntRecvHC S F opk))) = true := by cases opk <;> krfl

private theorem eval_intRecv_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon1 (t := embedTy RSIntArm) ((respRecvOutH S, intM5StShpH nNext), intArmShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true (tsRecv opk)
        (env1 ((((intM5StShpH n0N, intArmShpH n0N), recvShH), intIdealShpH n0N)))
        (rawHmLift1 (m5IntRecvHC S F opk))) = true := by cases opk <;> krfl

private theorem eval_intRecv_hon_st (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon1 (t := embedTy RSIntArm)
      ((RShp.join authRespAtomicTy intRespOnOutW (respRecvOutH S), intM5StShpH nNext), intArmShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true (tsRecv opk)
        (env1 ((((intM5StShpH n0N, intArmShpH n0N), recvShW), intIdealShpH n0N)))
        (rawHmLift1 (m5IntRecvHC S F opk))) = true := by cases opk <;> krfl

private theorem eval_intRecv_shortKem_hon (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    checkHon1 (t := embedTy RSIntArm)
      ((respRecvShortKemOutH S, intM5StShpH nNext), intArmShpH nNext)
      (evalCompR pqPrfHmacIface pqHmHooksHonest true (tsRecv opk)
        (env1 ((((intM5StShpH n0N, intArmShpH n0N), recvShShortH), intIdealShpH n0N)))
        (rawHmLift1 (m5IntRecvHC S F opk))) = true := by cases opk <;> krfl

private theorem lits_intBase (K : ℕ) :
    compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC fun mst u => m5InitPrin1KeyB false K mst u) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC fun mst u => m5CorruptB false K mst u) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC fun mst x => m5GenSpkB false K mst x) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC fun mst x => m5GenOpkB false K mst x) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intBaseC fun mst sk => m5RegisterB false mst sk) = true :=
  ⟨by krfl, by krfl, by krfl, by krfl, by krfl⟩

private theorem lits_intMisc (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compLitsLeBI pqPrfHmacIface rfl 4096 intInitTailC = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intRoArmBodyC F.K_cap) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (intRoRootArmBodyC F.K_cap) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (syncBodyC (I := pqPrfHmacIface) F.K_cap) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (rawHmLift1 (m5IntFinishLegC F.K_on)) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (rawHmLift1 (m5IntSendHC S F opk)) = true ∧
    compLitsLeBI pqPrfHmacIface rfl 4096 (rawHmLift1 (m5IntRecvHC S F opk)) = true :=
  ⟨by krfl, by krfl, by krfl, by krfl, by krfl, by cases opk <;> krfl, by cases opk <;> krfl⟩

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
    CapsOk F (compLoopCaps pqPrfHmacIface (intBaseC fun mst sk => m5RegisterB false mst sk)) [] :=
  ⟨capsOk_of_rawEq (by krfl), capsOk_of_rawEq (by krfl), capsOk_of_rawEq (by krfl),
   capsOk_of_rawEq (by krfl), capsOk_of_rawEq (by krfl)⟩

private theorem capsOk_intRoSync (F : AuthKindFuels) :
    CapsOk F (compLoopCaps pqPrfHmacIface (intRoArmBodyC F.K_cap)) [cK, cK] ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (intRoRootArmBodyC F.K_cap)) [cK, cK] ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (syncBodyC (I := pqPrfHmacIface) F.K_cap)) tsSync ∧
    CapsOk F (compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntFinishLegC F.K_on))) tsFin :=
  ⟨capsOk_of_rawEq (by krfl), capsOk_of_rawEq (by krfl), capsOk_of_rawEq (by krfl),
   capsOk_of_rawEq (by krfl)⟩

private theorem capsOk_intSend (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntSendHC S F opk))) tsSend := by
  have hle : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  have hEq : compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntSendHC S F opk)) =
      [F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh,
       F.K_on, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on,
       F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_ro, F.K_ro,
       F.K_on, F.K_on, F.K_on, F.K_on] := by cases opk <;> krfl
  rw [hEq]; simp [CapsOk, FuelTag.eval, tsSend, o1, r1, hle]

private theorem capsOk_intRecv (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    CapsOk F (compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntRecvHC S F opk))) (tsRecv opk) := by
  have hle : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  have hEq : compLoopCaps pqPrfHmacIface (rawHmLift1 (m5IntRecvHC S F opk)) =
      ([F.K_on, min F.K_on S.N_dh] ++ List.replicate (if opk then 5 else 4) F.K_on ++
       [min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_ro, F.K_ro] ++ List.replicate 6 F.K_on ++
       [F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_on, F.K_on] ++
       List.replicate 4 (min F.K_on S.N_dh)) := by cases opk <;> krfl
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
        subst ht; exact hRo (body := intRoArmBodyC F.K_cap) (by krfl)
          (eval_intRo_dom F.K_cap) (capsOk_intRoSync F).1 (lits_intMisc S F true).2.1 Nat.one_ne_zero sec hFq (hOff rfl))
      (fun rk dh ht => by
        subst ht; exact hRo (body := intRoRootArmBodyC F.K_cap) (by krfl)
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
    ⟨compQFit_syncM5ShadowResp (I := pqPrfHmacIface) F.K_cap (by krfl) (.fst .v0) (.snd (.fst .v2)) _, fun _ _ => trivial⟩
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
      subst ht; exact hRoH (body := intRoArmBodyC F.K_cap) (by krfl) (eval_intRo_hon F.K_cap S)
        (capsOk_intRoSync F).1 (lits_intMisc S F true).2.1 sec hFq (hqOff rfl))
    (fun rk dh ht => by
      subst ht; exact hRoH (body := intRoRootArmBodyC F.K_cap) (by krfl) (eval_intRoRoot_hon F.K_cap S)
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
