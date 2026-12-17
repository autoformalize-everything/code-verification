/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Native  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.Samplers
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Session.LiftCompile

/-!
# Shared `pqAuthSigAndDdhIface` Regime Hooks, `SigGdhCoreInst`, & `fgCoreArm` Certs (`AuthSigV2Reach`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Shared Wave-4 foundation for all three `pqAuthSigAndDdhIface` Audit-M5 arms (`Auth.sig`,
`Auth.gdhSend`, and `Auth.gdhRecv`):
1. `pqAuthSigAndDdhIface` relational hooks (`pqSigDdhHooksDom`, `pqSigDdhHooksShort`,
   `pqSigDdhHooksHonest`) and `canonAuTruncC` transport (`compOkAt_canonAuTruncC_dom`,
   `compQFit_canonAuTruncC_reSamp_short`, `gsupp_canonAuTruncC_reSamp_honest`).
2. `SigGdhCoreInst`: single polymorphic 1-stage phase/kernel/chain-halts/honest-resp engine.
3. Shared `fgCoreArm_*` `evalCompR` certificates and combinators reused across `sig`, `gdhSend`,
   and `gdhRecv`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach

open Classical (propDecidable)
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameWireCodec OracleRAMTransducer RAMCfg RAMMacros RAMProgram
  RAMSnapshot ShortAnsAt TargetWireBridge TransducerWireSpec WireCodec nativeWire ramRunPhase
  restrictAnsAt runnerIOK specAnsAt stepFuel wordsFor)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp CostedReduction Env Expr GameCodec Iface Ops
  PB PTag Sig Ty Var anyML atomicPureOps bits bits_mono consumeFirstML findML foldML handlerImpl
  iterM mapML pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary AuthQuery BoundedAdv Bytes PrimBaseSpec PrimQuery QueryBudget
  Setup authSpec kyberPkLen primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec authRT msgKeysT pqAuthChalIface
  pqAuthPrimIface pqAuthSigAndDdhIface sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authChalIfaceDdhQueryWeight authChalIfacePrimQueryWeight
  authChalIfaceSigQueryWeight authKindCounts authQueryKind samplerZeroQueryWeight stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin gdhWire sigWire)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename compRename_queries
  one_le_pqAuthChalIface_qCost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
  (ofBudget_bits_K_cap_le_bits)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len encode_nat_len_le
  hkdfDerive96_byte_lens sigSign_byte_len)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe (SampSuppSub
  compFitsW_reSampC_of compQFit_reSampC_of gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  compQFit compileRedB wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX loopX_mono)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW ansGuard exprFitsW
  gsupp numRegs opFitsK wireBridge wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK fits_mono regLen)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_extR
  pqAuthEMF_opTableOKSize_opB pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (authPhaseB compNodes_reSampC of_authPhaseB)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (simulateQ_wireRedR wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (pqAuthEMF_extOKOnT_opB_closed)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t unitSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (pqAuthSigDdhQuerySer_t)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_domain)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (supportWhere_subset_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
  (isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_q primAnsHonest_shortAnsAt wirePred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach (pqAuthSigDdh_layEnc_injective
  sEnc_pbytes_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase (kernel_eq_phasesR_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (advGameBounded_to_kindBounds
  authGame_kind_Zero_or_One canonDom1_of_eq_reSampR compQFit_mono_ans_dom compQFit_true
  inOK_pqCanonHB_of_len_le pos64 rem_step_counts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
  (evalRAMPhase_honest_of_phaseOKG_short_wireIso guardedQueriesWithin_of_queries_zero
   ramPhaseHaltsAt_of_phaseOKG_short_wireIso ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out
   wireQueriesWithin_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuKiTruncC_cost_le canonAuTruncC
  canonAuTruncQuery canonAuTruncR canonAuTruncR_queriesIn canonKiTruncC_auth_stats
  pureEval?_canonAuTruncQuery redOpsB_canonAuTruncR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (nativeAnsAG_reSamp_eq
  widenRoom_64_2pow18 widenRoom_64_2pow50 widenRoom_64_authAnsCap_2pow23)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange
  CanonAuthSigDdhTag CanonWidths PBT ansBridgeReSamp canonAuthPTag canonAuthPTagQuery
  canonAuthSigDdhC canonAuthSigDdhQuery canonAuthSigDdhR canonAuthSigDdhR_eval mapQueryComp
  mapQueryRed pqAuthSigDdhW_ofQ_toQ pqAuthSigDdhWireSecW querySerReSamp tightWidths widenAeadDom
  widenDmkDom widenPBE widenPBE_eval widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncQuery
  cost_canonKiTruncQuery_ki truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (MaxLeafLen declLe_truncVal
  exprFitsW_truncE maxLeafLen_of_layNoNat truncE_eval_eq_truncVal truncVal widenRoom_mono_w)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom exprFitsW_widenAeadDom
  exprFitsW_widenDmkDom exprFitsW_widenPBE exprFitsW_widenSigDom exprFitsW_widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (DeclLe truncE truncE_eval_of_declLe)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort CanonDom1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim1Aux pqBaseSampFn
  pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_q_where_halts_queries
  shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (CompOkAt authPTagInRangeB bC
  canonCodCast canonDomCast checkHon1 checkWp1 compOkAt_bind compOkAt_clampPhase1_pbPair32
  compOkAt_compRename_eq compOkAt_ret compQFit_mono_I compRename_eq_renameM renHead)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk RIfHooks
  RIfHooksSound evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (LinB NatB RShp WorkP
  dynX_reSampC_eq_of_suppEq pqBaseAbs sat_pbDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (RegimeCtx)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase (wireRedR_queriesWithin_reach2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk AuthPTagDomQ
  AuthPTagDomSmall HonestPrimAnsR authAtomicSmpEval authAtomicSmpEval_ok authPTagArgChk
  authPTagArgChkDom authPTagArgChkDom_ok authPTagArgChk_ok authPTagBitCap authPTagBitCap_ok
  authPTagDomQ_to_domShort authPTagDomQ_to_varBud authPTagHonestOut authPTagShortOut
  authPTagShortOut_capsOk authPTagWorstOut authPTagWorstOut_capsOk authPTagWorstOut_ok
  gsupp_mono_ans pqBaseSampFn_support_eq pqPrimHooksDom_sound_plus pqPrimHooksHonest_sound
  pqPrimHooksShort_sound pqPrimRawAns pqPrimShortRawAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (armGood)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (isGameKind0B isGameKindNonzeroB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedVal
  clampFixedVal_bounded clampIn1 clampIn1_eval_eq_clamped clampPhase1 clampTypeCost
  cost_clampPhase1_le redQueriesIn_clampIn1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (handleChainHaltsByKind_of_inv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums authNIO_ge_n
  cost_widenPBE_le_succ mapQueryComp_costAtS_le_mul pqCanonKindListOffOn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap
  compReq_pqECNatReSampG_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT canon1_hp_le_hm_offOn
  natFin_phaseOKG_and_touched_at natInit_phaseOKG_and_touched_at natStep_phaseOKG_and_touched_at
  phaseOKG_of_genOKCF pqCanon1HpOffOn pqCanonDeltaOffOn pqCanonFB pqCanonHB pqCanonHm
  pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK pqCanonLayoutOK pqCanonTSMax
  q_total_le_two_pow_192_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auAuthSigDdhCapG_le
  auAuthSigDdhCapG_of_shortAnsAt auPTagCapG nativeAnsAG pqECNatAuthSigDdhCapG
  pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length
  pqEMF_opX_pbytesLen pqEMF_opX_pbytesLit_le pqEMF_opX_pbytesTakeK pqEMF_opX_pbytesWiden
  toQ_ddh_encode_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  GdhInHonest RAMHandleChainHaltsByKind RAMHandleChainHonestResp RAMHandleLoopHonestResp
  SigDdhAnsHonest SigInHonest UnboundedAuthSide authNIO isQueryBoundP_mono_pred liftChalPred
  pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay layConst laySlope ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagAnsFwd authPTagLay_layEnc_primAnswer
  authPTag_dec_ansFwd bool_layOK layNoNat pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge
  pqAuthSigDdhToQ)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (authQ_ndesSlopeTD_le authRSer_tS_le
  layW_authQ layW_bool natFinishPC natHandlePC natRC unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind hp2Kind hp2Kind_step_nonzero
  hp2Kind_step_zero hp2Kind_zero natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits
  boolLay bool_layEnc pbPairLay pbPqLay pbPq_layEnc unitSer valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)

attribute [local instance] propDecidable

/-! ## §1. `pqAuthSigAndDdhIface` Regime Hooks & `canonAuTruncC` Transport -/

abbrev SdT := Ty pqAtomicSig
abbrev AqTy := authQueryAtomicTy
abbrev ArTy := authRespAtomicTy
abbrev SdI := pqAuthSigAndDdhIface
abbrev SdF (S : Setup) (b : QueryBudget) := AuthKindFuels.ofBudget S b
abbrev SdOpX (w : ℕ) := (pqAuthEMF w).opX
abbrev AtExpr := Expr pqAtomicOps
abbrev SdComp := Comp pqAtomicOps SdI
abbrev EwF (w : ℕ) {Γ : List SdT} {t : SdT} (e : AtExpr Γ t) (ρ : Env Γ) : Prop := exprFitsW w sEnc e ρ
abbrev VfW (w : ℕ) (t : SdT) (v : t.denote) : Prop := ValFitsW w sEnc t v
abbrev EfW (w : ℕ) {Γ : List SdT} (ρ : Env Γ) : Prop := EnvFitsW w sEnc ρ
abbrev SdQEnv {S : Setup} {sTy : SdT} (s : sTy.denote) (t : AuthQuery S) :
    Env [sTy, AqTy] := .cons s (.cons ((authCodec S).qenc t) .nil)
abbrev SdPQE {S : Setup} {pTy sTy : SdT} (p : pTy.denote) (s : sTy.denote)
    (t : AuthQuery S) : Env [pTy, sTy, AqTy] := .cons p (SdQEnv s t)
abbrev SdEC (w : ℕ) (hw : 0 < w) := pqECNatAuthSigDdhCapG w hw authAnsCap
abbrev SdSpec := PrimBaseSpec + sigAndDdhSpec
abbrev ChSpec := primSpec + sigAndDdhSpec
abbrev SdBr := pqAuthSigDdhAnsBridge
abbrev SdDom17 := AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)

section SigDdhHooks

private theorem sat_pbDom_c' {w M idx N0 : ℕ} {k : ℕ+} {c : ℕ} {bs : Bytes} (h : bs.length ≤ c) :
    AbsVal.Sat pqBaseAbs w (PB k)
      (RShp.toAbsVal M idx N0 (PB k) (LinB.const c)) bs :=
  sat_pbDom (by simpa [LinB.eval, LinB.const] using h)

/-- Raw worst-case native answer predicate on `pqAuthSigAndDdhIface`. -/
@[expose] def pqSigDdhRawAns : AnsPred SdI :=
  nativeAnsAG SdBr (auAuthSigDdhCapG authAnsCap)

/-- Re-sampled worst-case native answer predicate on `kiSdJ w hw0`. -/
@[expose] def pqSigDdhReSampAns (w : ℕ) (hw0 : 0 < w) : AnsPred (kiSdJ w hw0) :=
  nativeAnsAG (ansBridgeReSamp SdBr (pqBaseSampFn w hw0))
    (auAuthSigDdhCapG authAnsCap)

/-- Re-sampled conjoined `ShortAnsAt ∧ pqSigDdhReSampAns` predicate on `kiSdJ w hw0`. -/
@[expose] def pqSigDdhShortReSampAns (w : ℕ) (hw0 : 0 < w) : AnsPred (kiSdJ w hw0) :=
  let _ := (kiSdWS w hw0).domCodec
  let _ := (kiSdWS w hw0).pairCodec
  fun g x y =>
    ShortAnsAt (wireSpec (kiSdJ w hw0))
      (pqChalAnsBudget ∘ (kiSdWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧
    pqSigDdhReSampAns w hw0 g x y

/-- Truncated worst-case answer predicate satisfied by every `canonAuTruncQuery` output. -/
@[expose] def pqSigDdhTruncAns : AnsPred SdI
  | .inl (.inl .isCanonical), x, y => x.length ≠ 32 → y = false
  | .inl (.inl pt), _, y => DeclLe pt.cod y
  | .inl (.inr fm), x, y => pqPrimRawAns (.inr fm) x y
  | .inr (.inl _), _, y => y.length ≤ 64
  | .inr (.inr ()), x, y => (x.1.length ≠ 32 ∨ x.2.1.length ≠ 32) → y = false

/-- Truncated short-answer predicate for `canonAuTruncQuery` under `ShortAnsAt ∧ pqSigDdhRawAns`. -/
@[expose] def pqSigDdhShortTruncAns : AnsPred SdI
  | .inl (.inl .isCanonical), x, y => x.length ≠ 32 → y = false
  | .inl (.inl pt), _, y => DeclLe pt.cod y
  | .inl (.inr fm), x, y => pqPrimShortRawAns (.inr fm) x y
  | .inr (.inl _), _, y => y.length ≤ 64
  | .inr (.inr ()), x, y => (x.1.length ≠ 32 ∨ x.2.1.length ≠ 32) → y = false

/-- Honest-run answer predicate on `pqAuthSigAndDdhIface` (true on `.isCanonical` and `.ddh`). -/
@[expose] def HonestSigDdhAnsR : AnsPred SdI
  | .inl (.inl .isCanonical), _, _ => True
  | .inl t, x, y => HonestPrimAnsR t x y
  | .inr (.inl _), _, y => y.length = 64
  | .inr (.inr ()), _, _ => True

/-- Short-answer query-domain predicate matching `AuthPTagDomQ` on `.inl` and `True` on `.inr`. -/
@[expose] def SigDdhDomQ :
    (g : SdI.Tag) → (SdI.dom g).denote → Prop
  | .inl t, x => AuthPTagDomQ t x
  | .inr _, _ => True

/-- Argument-length guard ensuring `canonAuTruncQuery` widening and length-check expressions fit. -/
@[expose] def SigDdhDomSmall :
    (g : SdI.Tag) → (SdI.dom g).denote → Prop
  | .inl (.inl .isCanonical), x => x.length ≤ 2 ^ 25
  | .inl t, x => AuthPTagDomSmall t x
  | .inr (.inl _), x => x.length ≤ 2 ^ 25
  | .inr (.inr ()), x => x.1.length ≤ 2 ^ 25 ∧ x.2.1.length ≤ 2 ^ 25

/-- Raw query work weight matching `pqECNatReSampG_queryX_bits_le` on `pqAuthSigAndDdhIface`. -/
@[expose] def pqSigDdhBitsQ (w : ℕ) (g : SdI.Tag)
    (x : (SdI.dom g).denote) : ℕ :=
  49 * (BitCodec.encode (SdBr.toQ g x)).length +
    68 * auAuthSigDdhCapG authAnsCap g + w + 14306

/-- Tight raw `SiteD` on `pqAuthSigAndDdhIface`. -/
@[expose] def pqSigDdhRawSiteD (w : ℕ) : SiteD pqAtomicOps SdI :=
  ⟨SdOpX w, fun _ _ => 6, pqSigDdhBitsQ w⟩

/-- Tight resampled `SiteD` on `kiSdJ w hw0`. -/
@[expose] def pqSigDdhSiteD (w : ℕ) (hw0 : 0 < w) : SiteD pqAtomicOps (kiSdJ w hw0) :=
  ⟨SdOpX w, fun _ _ => 6, pqSigDdhBitsQ w⟩

/-- Pre-`canonAuTruncC` query work weight charging exact `canonAuTruncQuery` overhead per tag. -/
@[expose] def pqSigDdhBitsQPlus (w : ℕ) :
    (g : SdI.Tag) → (SdI.dom g).denote → ℕ
  | .inl (.inl .isCanonical), _ => 80000
  | .inl (.inl pt), x =>
      pqSigDdhBitsQ w (.inl (.inl pt)) x + 15 * auPTagCapG authAnsCap (.inl pt) + 400
  | .inl (.inr fm), x => pqSigDdhBitsQ w (.inl (.inr fm)) x + 20
  | .inr (.inl m), x => pqSigDdhBitsQ w (.inr (.inl m)) x + 15 * 2 ^ 17 + 400
  | .inr (.inr ()), x => 441 * x.2.2.length + 150000

/-- Pre-`canonAuTruncC` `SiteD` on `pqAuthSigAndDdhIface`. -/
@[expose] def pqSigDdhRawSiteDPlus (w : ℕ) : SiteD pqAtomicOps SdI :=
  ⟨SdOpX w, fun _ _ => 6, pqSigDdhBitsQPlus w⟩

/-- Tight declared-width output shape for `PTag` answers (enforced by `truncE`). -/
@[expose] def ptagDeclOut : (pt : PTag) → RShp pt.cod
  | .x25519 | .x25519Base | .pow8 | .sigPkGen => LinB.const 32
  | .isCanonical | .sigVerify _ => BoolAbs.top
  | .sigSign _ => LinB.const 64
  | .kemKeyGen => (LinB.const 1568, LinB.const 3168)
  | .kemEncaps => (.any, (LinB.const 32, LinB.const 1568))
  | .kemDecaps => (.any, LinB.const 32)
  | .hkdfDerive96 _ => (LinB.const 32, (LinB.const 32, LinB.const 32))

private theorem ptagDeclOut_capsOk (pt : PTag) : RShp.capsOk pt.cod (ptagDeclOut pt) = true := by
  cases pt <;> rfl

private theorem ptagDeclOut_ok {w M idx N0 : ℕ} (pt : PTag) (y : pt.cod.denote)
    (hy : DeclLe pt.cod y) :
    AbsVal.Sat pqBaseAbs w pt.cod (RShp.toAbsVal M idx N0 pt.cod (ptagDeclOut pt)) y := by
  have hB : ∀ {k : ℕ+} {c : ℕ} {bs : Bytes}, bs.length ≤ c →
      AbsVal.Sat pqBaseAbs w (PB k) (RShp.toAbsVal M idx N0 (PB k) (LinB.const c)) bs :=
    fun h => sat_pbDom_c' h
  cases pt with
  | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ => exact hB hy
  | isCanonical | sigVerify _ => trivial
  | kemKeyGen => exact ⟨hB hy.1, hB hy.2⟩
  | kemEncaps =>
      cases y with | none => trivial | some v => exact ⟨hB (hy v rfl).1, hB (hy v rfl).2⟩
  | kemDecaps =>
      cases y with | none => trivial | some v => exact hB (hy v rfl)
  | hkdfDerive96 _ => exact ⟨hB hy.1, hB hy.2.1, hB hy.2.2⟩

/-- Worst-case `pqAuthSigAndDdhIface` query hook (returns tight declared shapes on `PTag`/`sign`). -/
@[expose] def sigDdhWorstEvalDom :
    (g : SdI.Tag) → RShp (SdI.dom g) →
      Option (RShp (SdI.cod g) × WorkP)
  | .inl (.inl .isCanonical), a =>
      if RShp.capsOk _ a then some (BoolAbs.top, WorkP.const 80000) else none
  | .inl (.inl pt), a =>
      if RShp.capsOk _ a then
        let b := authPTagBitCap (.inl pt) a
        some (ptagDeclOut pt,
          WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl pt) + 192 + 14755) (49 * b.aM))
      else none
  | .inl (.inr fm), a =>
      if authPTagArgChkDom (.inr fm) a && RShp.capsOk _ a then
        let b := authPTagBitCap (.inr fm) a
        some (authPTagWorstOut (.inr fm),
          WorkP.lin (49 * b.c + 68 * auPTagCapG authAnsCap (.inr fm) + 192 + 14375) (49 * b.aM))
      else none
  | .inr (.inl _), a =>
      if RShp.capsOk _ a then
        let b : LinB := ⟨9 * a.c + 20, 9 * a.aM⟩
        some (LinB.const 64, WorkP.lin (49 * b.c + 83 * 2 ^ 17 + 192 + 14755) (49 * b.aM))
      else none
  | .inr (.inr ()), (ax, (ay, bz)) =>
      if RShp.capsOk (PB 32) ax && RShp.capsOk (PB 32) ay then
        some (BoolAbs.top, WorkP.lin (441 * bz.c + 150000) (441 * bz.aM))
      else none

/-- Short-answer `pqAuthSigAndDdhIface` query hook checking `SigDdhDomQ`. -/
@[expose] def sigDdhShortEval :
    (g : SdI.Tag) → RShp (SdI.dom g) →
      Option (RShp (SdI.cod g) × WorkP)
  | .inl (.inl pt), _ => some (ptagDeclOut pt, WorkP.zero)
  | .inl (.inr fm), a =>
      if authPTagArgChk (.inr fm) a then some (authPTagShortOut (.inr fm), WorkP.zero) else none
  | .inr (.inl _), _ => some (LinB.const 64, WorkP.zero)
  | .inr (.inr ()), _ => some (BoolAbs.top, WorkP.zero)

/-- Honest-run `pqAuthSigAndDdhIface` query hook. -/
@[expose] def sigDdhHonestEval :
    (g : SdI.Tag) → RShp (SdI.dom g) →
      Option (RShp (SdI.cod g) × WorkP)
  | .inl t, a =>
      let o := authPTagHonestOut t a
      if RShp.capsOk t.cod o then some (o, WorkP.zero) else none
  | .inr (.inl _), _ => some (LinB.const 64, WorkP.zero)
  | .inr (.inr ()), _ => some (BoolAbs.top, WorkP.zero)

/-- Worst-case `RIfHooks` for `pqAuthSigAndDdhIface`. -/
@[expose] def pqSigDdhHooksDom : RIfHooks SdI :=
  ⟨authAtomicSmpEval, sigDdhWorstEvalDom⟩

/-- Short-answer `RIfHooks` for `pqAuthSigAndDdhIface`. -/
@[expose] def pqSigDdhHooksShort : RIfHooks SdI :=
  ⟨authAtomicSmpEval, sigDdhShortEval⟩

/-- Honest-run `RIfHooks` for `pqAuthSigAndDdhIface`. -/
@[expose] def pqSigDdhHooksHonest : RIfHooks SdI :=
  ⟨authAtomicSmpEval, sigDdhHonestEval⟩

/-- Zero-query `SiteD` for honest-run and short-answer certification on `pqAuthSigAndDdhIface`. -/
@[expose] def pqSigDdhZeroSiteD (w : ℕ) : SiteD pqAtomicOps SdI :=
  ⟨SdOpX w, fun _ _ => 6, fun _ _ => 0⟩

/-- Compact satisfaction and `CompOkAt` aliases shared across `AuthSigV2Reach`, `AuthGdhReach2`, and close certs. -/
abbrev SdReS (w : ℕ) (hw : 0 < w) := pqSigDdhReSampAns w hw
abbrev SdShReS (w : ℕ) (hw : 0 < w) := pqSigDdhShortReSampAns w hw
abbrev SdTrA := pqSigDdhTruncAns
abbrev SdShTr := pqSigDdhShortTruncAns
abbrev SdHonA := HonestSigDdhAnsR
abbrev SatR (w M N0 : ℕ) {t : Ty pqAtomicSig} (s : RShp t) (x : t.denote) : Prop :=
  AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s) x
abbrev SdDomOk (w : ℕ) {Γ t} :=
  CompOkAt (Γ := Γ) (t := t) SdI w SdTrA
    (fun g x => SdDom17 g x ∧ SigDdhDomSmall g x) (pqSigDdhRawSiteDPlus w)
abbrev SdHonOk (w : ℕ) {Γ t} :=
  CompOkAt (Γ := Γ) (t := t) SdI w SdHonA (fun _ _ => True) (pqSigDdhZeroSiteD w)
abbrev SdShOk (w : ℕ) {Γ t} :=
  CompOkAt (Γ := Γ) (t := t) SdI w SdShTr SigDdhDomQ (pqSigDdhZeroSiteD w)

private theorem bytes_le_2pow25_of_capsOk {w M idx N0 : ℕ} (hM : M ≤ 116508)
    {k : ℕ+} {b : LinB} (hc : RShp.capsOk (PB k) b = true)
    {bs : Bytes} (hs : AbsVal.Sat pqBaseAbs w (PB k) (RShp.toAbsVal M idx N0 (PB k) b) bs) :
    bs.length ≤ 2 ^ 25 :=
  hs.1.trans (LinB.eval_le_of_fitsOk (by omega) hc)

theorem pqSigDdhHooksDom_sound_plus {w M N0 : ℕ} {F : AuthKindFuels} (hw192 : w ≤ 192)
    (hM : M ≤ 116508) :
    RIfHooksSound SdI pqSigDdhHooksDom w M N0 F
      SdTrA (fun g x => SdDom17 g x ∧
        SigDdhDomSmall g x)
      (pqSigDdhRawSiteDPlus w) (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx hidx he x hFx hx := by
    have hPrim := pqPrimHooksDom_sound_plus (w := w) (M := M) (N0 := N0) (F := F) hw192 hM
    have htoQ : ∀ (t : AuthPTag) (x : t.dom.denote),
        (BitCodec.encode (SdBr.toQ (.inl t) x)).length =
          (BitCodec.encode (AuthPTag.enc t x)).length + 1 := fun _ _ => List.length_cons
    have hBits : ∀ (t : AuthPTag) (a : RShp t.dom) (x : t.dom.denote) (kC kE : ℕ),
        AbsVal.Sat pqBaseAbs w t.dom (RShp.toAbsVal M idx N0 t.dom a) x →
        pqSigDdhBitsQ w (.inl t) x + kC * auPTagCapG authAnsCap t + kE ≤
          (WorkP.lin (49 * (authPTagBitCap t a).c + (68 + kC) * auPTagCapG authAnsCap t +
            192 + (14355 + kE)) (49 * (authPTagBitCap t a).aM)).eval F M := fun t a x kC kE hx' => by
      have hb := authPTagBitCap_ok t a x hx'
      have hm : 49 * (authPTagBitCap t a).aM * M = 49 * ((authPTagBitCap t a).aM * M) :=
        Nat.mul_assoc _ _ _
      have hd : (68 + kC) * auPTagCapG authAnsCap t =
          68 * auPTagCapG authAnsCap t + kC * auPTagCapG authAnsCap t := Nat.add_mul _ _ _
      unfold pqSigDdhBitsQ
      dsimp only [auAuthSigDdhCapG, WorkP.eval, WorkP.lin, LinB.eval] at hb ⊢
      rw [htoQ]; omega
    rcases g with (pt | fm) | (m | ⟨⟩)
    · by_cases hcan : pt = .isCanonical
      · subst hcan; dsimp only [pqSigDdhHooksDom, sigDdhWorstEvalDom] at he
        split_ifs at he with hcap; simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨rfl, ⟨trivial, bytes_le_2pow25_of_capsOk hM hcap hx⟩, fun _ _ => trivial, by
          simp [pqSigDdhRawSiteDPlus, pqSigDdhBitsQPlus, WorkP.eval, WorkP.const]⟩
      · have hEval : sigDdhWorstEvalDom (.inl (.inl pt)) a =
            if RShp.capsOk _ a then
              let b := authPTagBitCap (.inl pt) a
              some (ptagDeclOut pt,
                WorkP.lin (49 * b.c + 83 * auPTagCapG authAnsCap (.inl pt) + 192 + 14755)
                  (49 * b.aM))
            else none := by cases pt <;> first | exact absurd rfl hcan | rfl
        have hTr : ∀ y, SdTrA (.inl (.inl pt)) x y ↔ DeclLe pt.cod y := fun y => by
          cases pt <;> first | exact absurd rfl hcan | exact Iff.rfl
        have hBp : pqSigDdhBitsQPlus w (.inl (.inl pt)) x =
            pqSigDdhBitsQ w (.inl (.inl pt)) x + 15 * auPTagCapG authAnsCap (.inl pt) + 400 := by
          cases pt <;> first | exact absurd rfl hcan | rfl
        dsimp only [pqSigDdhHooksDom] at he; rw [hEval] at he; split_ifs at he with hcap
        simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        let bp := authPTagBitCap (.inl pt) a
        have hp := hPrim.qryOk (.inl pt) a (PqAuthRegimePrim.authPTagWorstOut (.inl pt))
          (WorkP.lin (49 * bp.c + 68 * auPTagCapG authAnsCap (.inl pt) + 192 + 14326) (49 * bp.aM))
          idx hidx (by
            simp [PqAuthRegimePrim.pqPrimHooksDom, PqAuthRegimePrim.authPTagWorstEvalDom,
              authPTagArgChkDom, hcap, bp]) x hFx hx
        refine ⟨ptagDeclOut_capsOk pt, ⟨trivial, ?_⟩,
          fun y hy => ptagDeclOut_ok pt y ((hTr y).mp hy), ?_⟩
        · exact (show SigDdhDomSmall (.inl (.inl pt)) x ↔ AuthPTagDomSmall (.inl pt) x by
            cases pt <;> first | exact absurd rfl hcan | exact Iff.rfl).mpr hp.2.1.2
        · dsimp only [pqSigDdhRawSiteDPlus]; rw [hBp]; exact hBits (.inl pt) a x 15 400 hx
    · dsimp only [pqSigDdhHooksDom, sigDdhWorstEvalDom] at he; split_ifs at he with harg
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      let bp := authPTagBitCap (.inr fm) a
      have hp := hPrim.qryOk (.inr fm) a (PqAuthRegimePrim.authPTagWorstOut (.inr fm))
        (WorkP.lin (49 * bp.c + 68 * auPTagCapG authAnsCap (.inr fm) + 192 + 14326) (49 * bp.aM))
        idx hidx (by
          simp [PqAuthRegimePrim.pqPrimHooksDom, PqAuthRegimePrim.authPTagWorstEvalDom, harg, bp])
        x hFx hx
      refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
      dsimp only [pqSigDdhRawSiteDPlus, pqSigDdhBitsQPlus]
      simpa only [Nat.zero_mul, Nat.add_zero] using hBits (.inr fm) a x 0 20 hx
    · dsimp only [pqSigDdhHooksDom, sigDdhWorstEvalDom] at he; split_ifs at he with hcap
      simp only [Option.some.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      refine ⟨rfl, ⟨trivial, bytes_le_2pow25_of_capsOk hM hcap hx⟩,
        fun y hy => sat_pbDom_c' (idx := idx) (N0 := N0) hy, ?_⟩
      let xb : Bytes := x
      have hL : (BitCodec.encode (SdBr.toQ (.inr (.inl m)) x)).length ≤
          9 * xb.length + 10 := by
        change (true :: false :: BitCodec.encode xb).length ≤ 9 * xb.length + 10
        simp only [List.length_cons, bytes_encode_length]; omega
      have hxle : xb.length ≤ a.c + a.aM * M := hx.1
      dsimp only [pqSigDdhRawSiteDPlus, pqSigDdhBitsQPlus, pqSigDdhBitsQ, auAuthSigDdhCapG,
        WorkP.eval, WorkP.lin, LinB.eval]
      have hmul : 49 * (9 * a.aM) * M = 49 * (9 * (a.aM * M)) := by ring
      omega
    · rcases a with ⟨ax, ay, az⟩; rcases x with ⟨xx, xy, xz⟩
      dsimp only [pqSigDdhHooksDom, sigDdhWorstEvalDom] at he; split_ifs at he with hcap
      simp only [Bool.and_eq_true, Option.some.injEq] at hcap he; obtain ⟨rfl, rfl⟩ := he
      refine ⟨rfl, ⟨trivial,
        ⟨bytes_le_2pow25_of_capsOk (idx := idx) (N0 := N0) hM hcap.1 hx.1,
         bytes_le_2pow25_of_capsOk (idx := idx) (N0 := N0) hM hcap.2 hx.2.1⟩⟩,
        fun _ _ => trivial, ?_⟩
      have hzl : xz.length ≤ az.c + az.aM * M := hx.2.2.1
      dsimp only [pqSigDdhRawSiteDPlus, pqSigDdhBitsQPlus, WorkP.eval, WorkP.lin]
      have hmul : 441 * az.aM * M = 441 * (az.aM * M) := Nat.mul_assoc _ _ _
      omega

theorem pqSigDdhHooksShort_sound {w M N0 : ℕ} {F : AuthKindFuels} (hM : M ≤ 116508) :
    RIfHooksSound SdI pqSigDdhHooksShort w M N0 F
      SdShTr SigDdhDomQ (pqSigDdhZeroSiteD w) (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx hidx he x hFx hx := by
    rcases g with (pt | fm) | (m | ⟨⟩)
    · cases he; refine ⟨ptagDeclOut_capsOk pt, trivial, fun y hy => ?_, Nat.zero_le _⟩
      cases pt with
      | isCanonical => trivial
      | _ => exact ptagDeclOut_ok _ y (by simpa only [SdShTr, pqSigDdhShortTruncAns] using hy)
    · dsimp only [pqSigDdhHooksShort, sigDdhShortEval] at he; split_ifs at he with harg; cases he
      exact (pqPrimHooksShort_sound (w := w) (M := M) (N0 := N0) (F := F) hM).qryOk
        (.inr fm) a _ WorkP.zero idx hidx (by
          simp [PqAuthRegimePrim.pqPrimHooksShort, PqAuthRegimePrim.authPTagShortEval, harg])
        x hFx hx
    · cases he
      exact ⟨rfl, trivial, fun y hy => sat_pbDom_c' (idx := idx) (N0 := N0) hy, Nat.zero_le _⟩
    · cases he; exact ⟨rfl, trivial, fun _ _ => trivial, Nat.zero_le _⟩

theorem pqSigDdhHooksHonest_sound {w M N0 : ℕ} {F : AuthKindFuels} :
    RIfHooksSound SdI pqSigDdhHooksHonest w M N0 F
      SdHonA (fun _ _ => True) (pqSigDdhZeroSiteD w) (AuthAtomicSmpOk N0) where
  smpOk s a out wp idx _ hs he x _ _ := authAtomicSmpEval_ok s a out wp idx hs he x
  qryOk g a out wp idx hidx he x hFx hx := by
    have hP := pqPrimHooksHonest_sound (w := w) (M := M) (N0 := N0) (F := F)
    rcases g with (pt | fm) | (m | ⟨⟩)
    · by_cases hcan : pt = .isCanonical
      · subst hcan; cases he; exact ⟨rfl, trivial, fun _ _ => trivial, Nat.zero_le _⟩
      · have hHon : ∀ y, SdHonA (.inl (.inl pt)) x y ↔ HonestPrimAnsR (.inl pt) x y :=
          fun y => by cases pt <;> first | exact absurd rfl hcan | exact Iff.rfl
        have hp := hP.qryOk (.inl pt) a out wp idx hidx he x hFx hx
        exact ⟨hp.1, hp.2.1, fun y hy => hp.2.2.1 y ((hHon y).mp hy), hp.2.2.2⟩
    · exact hP.qryOk (.inr fm) a out wp idx hidx he x hFx hx
    · cases he
      exact ⟨rfl, trivial, fun y hy => sat_pbDom_c' (idx := idx) (N0 := N0) hy.le, Nat.zero_le _⟩
    · cases he; exact ⟨rfl, trivial, fun _ _ => trivial, Nat.zero_le _⟩

/-- Under `SigDdhDomQ`, `ShortAnsAt` under `pqChalAnsBudget` implies `pqSigDdhRawAns`. -/
theorem sigDdhDomQ_to_rawAns (g : SdI.Tag)
    (x : (SdI.dom g).denote) (y : (SdI.cod g).denote)
    (hx : SigDdhDomQ g x)
    (hS : ShortAnsAt (ChSpec) pqChalAnsBudget
      (SdBr.toQ g x) (SdBr.ansFwd g x y)) :
    pqSigDdhRawAns g x y :=
  auAuthSigDdhCapG_of_shortAnsAt g x y hS fun ht => by
    rcases g with t | c
    · exact authPTagDomQ_to_varBud t x hx ht
    · cases ht

private theorem ansFinite_pqSigDdhRawAns (g : SdI.Tag)
    (x : (SdI.dom g).denote) :
    {y | pqSigDdhRawAns g x y}.Finite :=
  ((Set.finite_Iio (auAuthSigDdhCapG authAnsCap g + 1)).biUnion fun n _ =>
    (Set.finite_univ (α := List.Vector Bool n)).image (·.toList)).preimage
      (pqAuthSigDdh_layEnc_injective g x).injOn |>.subset fun y hy => by
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_Iio]
    exact ⟨_, Nat.lt_succ_of_le hy, ⟨_, rfl⟩, Set.mem_univ _, rfl⟩

/-- `GsuppFiniteAll` for `pqSigDdhReSampAns` on `kiSdJ w hw0`. -/
theorem gsuppFiniteAll_pqSigDdhReSampAns (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (kiSdJ w hw0) (SdReS w hw0) :=
  gsupp_finite_of_ansFinite (I := kiSdJ w hw0) (SdReS w hw0) ansFinite_pqSigDdhRawAns

/-- `GsuppFiniteAll` for `pqSigDdhTruncAns` on `pqAuthSigAndDdhIface`. -/
theorem gsuppFiniteAll_pqSigDdhTruncAns :
    GsuppFiniteAll SdI SdTrA := fun oa => by
  have hFinB : ∀ K : ℕ, {bs : Bytes | bs.length ≤ K}.Finite := fun K => by
    induction K with
    | zero =>
        exact (Set.finite_singleton []).subset fun bs h => by
          cases bs with | nil => rfl | cons _ _ => simp at h
    | succ K ih =>
        exact ((Set.finite_singleton []).union (Set.finite_iUnion fun b : UInt8 =>
          ih.image (b :: ·))).subset fun bs h => by
          cases bs with
          | nil => exact Or.inl rfl
          | cons b tl => exact Or.inr (Set.mem_iUnion.2 ⟨b, tl, by simpa using h, rfl⟩)
  have hFinO : ∀ {α : Type} {S : Set α}, S.Finite →
      {o : Option α | match o with | none => True | some x => x ∈ S}.Finite := fun hS =>
    ((Set.finite_singleton none).union (hS.image some)).subset fun o ho => by
      cases o with | none => exact Or.inl rfl | some x => exact Or.inr ⟨x, ho, rfl⟩
  refine gsupp_finite_of_ansFinite (I := SdI) SdTrA (fun g x => ?_) oa
  rcases g with (pt | fm) | (m | ⟨⟩)
  · cases pt with
    | isCanonical | sigVerify _ => exact Set.toFinite _
    | x25519 | x25519Base | pow8 | sigPkGen => exact (hFinB 32).subset fun _ h => h
    | sigSign _ => exact (hFinB 64).subset fun _ h => h
    | kemKeyGen => exact ((hFinB 1568).prod (hFinB 3168)).subset fun _ h => ⟨h.1, h.2⟩
    | kemEncaps =>
        exact (hFinO ((hFinB 32).prod (hFinB 1568))).subset fun y hy => by
          cases y with | none => trivial | some v => exact ⟨(hy v rfl).1, (hy v rfl).2⟩
    | kemDecaps =>
        exact (hFinO (hFinB 32)).subset fun y hy => by
          cases y with | none => trivial | some v => exact hy v rfl
    | hkdfDerive96 _ =>
        exact ((hFinB 32).prod ((hFinB 32).prod (hFinB 32))).subset fun _ h => ⟨h.1, h.2.1, h.2.2⟩
  · exact ansFinite_pqSigDdhRawAns (.inl (.inr fm)) x
  · exact (hFinB 64).subset fun _ h => h
  · exact (Set.toFinite (s := (Set.univ : Set Bool))).subset fun _ _ => trivial

/-- `exactX ≤ dynX` on `kiSdJ w hw0` for any `pqAuthMFOpB`-valid computation. -/
theorem sigDdh_exactX_le_dynX {w : ℕ} (hw0 : 0 < w) {Γ t}
    (cm : Comp pqAtomicOps (kiSdJ w hw0) Γ t)
    (hOps : CompOps (fun o => pqAuthMFOpB o = true) cm) (ρ : Env Γ) :
    exactX (SdReS w hw0) (pqAuthEMF w)
        (SdEC w hw0) cm ρ ≤
      dynX (SdReS w hw0) (pqSigDdhSiteD w hw0) cm ρ :=
  exactX_le_dynX (SdReS w hw0) (pqAuthEMF w)
    (SdEC w hw0) (pqSigDdhSiteD w hw0)
    (gsuppFiniteAll_pqSigDdhReSampAns w hw0)
    (fun e _ => ExprOps
      (fun o => pqAuthMFOpB o = true) e)
    (fun e ρ he => ExprCalls.imp
      (fun _ _ _ => le_refl _) e ρ (exprCalls_of_exprOps e he ρ))
    (fun s _ e ρ _ => le_of_eq (pqECNatReSampG_sampX (B := SdBr) w hw0
      (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer hw0) (auAuthSigDdhCapG authAnsCap) s (e.eval ρ)))
    (fun g _ e ρ _ => pqECNatReSampG_queryX_bits_le (B := SdBr) w hw0
      (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer hw0) (auAuthSigDdhCapG authAnsCap) g (e.eval ρ))
    cm ρ (sitesOK_of_compOps (SdReS w hw0) cm hOps ρ)

/-- `dynX` is unchanged by `reSampC (pqBaseSampFn w hw0)` on `pqAuthSigAndDdhIface`. -/
theorem dynX_reSampC_sigDdh_eq {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : SdComp Γ t) (ρ : Env Γ) :
    dynX (SdReS w hw0) (pqSigDdhSiteD w hw0)
        (reSampC (pqBaseSampFn w hw0) c) ρ =
      dynX pqSigDdhRawAns (pqSigDdhRawSiteD w) c ρ :=
  dynX_reSampC_eq_of_suppEq (pqBaseSampFn w hw0) (pqBaseSampFn_support_eq w hw0)
    (SdReS w hw0) (pqSigDdhSiteD w hw0) c ρ

/-- Closed `RedGenOK1HT` for any `reSampR (pqBaseSampFn w _) (canonAuTruncR tightWidths R)`. -/
theorem sigDdh_redGenOK1HT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : SdT} {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (R : CostedReduction pqAtomicOps SdI G Cd rIn aIn aOut out) (hO : redOpsB pqAuthMFOpB R = true) :
    let hw0 : 0 < w := pos64 hw64
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    RedGenOK1HT (I := kiSdJ w hw0) 35 w RAMMacros.none sEnc (SdReS w hw0)
      (pqAuthEMF w) (SdEC w hw0) (reSampR (pqBaseSampFn w hw0) (canonAuTruncR tightWidths R)) := by
  have hw0 : 0 < w := pos64 hw64; let f : SampFn SdI := pqBaseSampFn w hw0
  let hI : (reSampI SdI f).smp = pqSampR w hw0 := rfl
  let _ := (kiSdWS w hw0).domCodec; let _ := (kiSdWS w hw0).pairCodec
  have hO' : redOpsB pqAuthMFOpB (reSampR f (canonAuTruncR tightWidths R)) = true := by
    rw [KeyIndKernelSim.redOpsB_reSampR, redOpsB_canonAuTruncR_pqAuthMFOpB]; exact hO
  have hQ0 := canonAuTruncR_queriesIn tightWidths R
  let U : (g : SdI.Tag) → (SdI.dom g).denote → Prop := fun g _ => CanonAuthSigDdhTag tightWidths g
  have hQ : CanonComp.RedQueriesArgIn (I := kiSdJ w hw0) U (reSampR f (canonAuTruncR tightWidths R)) :=
    ⟨(CanonComp.queriesArgIn_reSampC f (U := U) _).mpr (CanonComp.QueriesArgIn.of_queriesIn _ hQ0.init),
     (CanonComp.queriesArgIn_reSampC f (U := U) _).mpr (CanonComp.QueriesArgIn.of_queriesIn _ hQ0.handle),
     (CanonComp.queriesArgIn_reSampC f (U := U) _).mpr (CanonComp.QueriesArgIn.of_queriesIn _ hQ0.finish)⟩
  have hcap : Fits w authAnsCap :=
    lt_of_lt_of_le (by unfold authAnsCap; decide : authAnsCap < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hqc := PqCanonTouchedAt.pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35)
    (M := RAMMacros.none) lawful_primSigDdh_domain (querySerReSamp (pqAuthSigDdhQuerySer (w := w) hw0) f)
    (PqCanonTouchedAt.querySerReSamp_t _ f (pqAuthSigDdhQuerySer_t hw0)) ((pqAuthSigDdhWireSecW tightWidths).reSamp f)
    (fun g _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl) (fun g _ _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl)
    (by omega) (fun g => fits_mono (auAuthSigDdhCapG_le (by unfold authAnsCap; decide) g) hcap) U
    (fun g x hg => pqAuthSigDdhW_ofQ_toQ tightWidths g hg x)
  exact PqCanonTouchedAt.gen_of_asmOps_argOnHT (pqAuthEMF w) (atomicSampCodeR w hw0 hI) _
    concreteCompMapCfmCode U (reSampR f (canonAuTruncR tightWidths R))
    (pqAuthEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc (concreteCompMapCfmCode_okHT _ le_rfl)
    hQ (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ hO') (by decide) (by omega)

end SigDdhHooks

/-! ## §1b. `canonAuTruncC` Transport (`Dom` / `Short` / `Honest`), `costAtS ≤ 58`, & Helpers -/

section CanonAuTruncTransport

/-- Decidable `AuthSigDdhTagInRange W` checker for `compQPred`. -/
@[expose] def sigDdhInRangeB (W : CanonWidths) : SdI.Tag → Bool
  | .inl t => authPTagInRangeB W t
  | .inr (.inl m) => decide (m.val ≤ W.sig.val)
  | .inr (.inr ()) => true

theorem sigDdhInRangeB_ok (W : CanonWidths) (g : SdI.Tag)
    (h : sigDdhInRangeB W g = true) : AuthSigDdhTagInRange W g := by
  rcases g with (pt | fm) | (m | ⟨⟩)
  · cases pt <;> simp [sigDdhInRangeB, authPTagInRangeB, AuthSigDdhTagInRange, AuthPTagInRange] at h ⊢ <;> exact h
  · cases fm <;> simp [sigDdhInRangeB, authPTagInRangeB, AuthSigDdhTagInRange, AuthPTagInRange] at h ⊢ <;> exact h
  · simpa [sigDdhInRangeB, AuthSigDdhTagInRange] using h
  · trivial

/-- Extra width filter for `×58` `costAtS` bound on `canonAuTruncC tightWidths`. -/
@[expose] def gdh58ExtraB : SdI.Tag → Bool
  | .inl (.inr (.spqrInitRecv _ c)) => decide (c.val = 8192)
  | .inl (.inr (.aeadDec a c _)) => decide (a.val = 8318 ∧ c.val = 8192)
  | _ => true

/-- Combined `AuthSigDdhTagInRange tightWidths ∧ gdh58ExtraB` checker. -/
@[expose] def gdh58InRangeB (g : SdI.Tag) : Bool :=
  sigDdhInRangeB tightWidths g && gdh58ExtraB g

private theorem envFitsW_cons {w : ℕ} {a : SdT} {Γ : List SdT}
    {x : a.denote} {ρ : Env Γ} (hx : VfW w a x) (hρ : EfW w ρ) :
    EfW w (.cons x ρ) := ⟨hx, hρ⟩

private theorem pbytes_valFitsW {w : ℕ} (hw64 : 64 ≤ w) {k : ℕ+} {bs : Bytes}
    (hbs : bs.length ≤ 2 ^ 26) : ValFitsW w (@sEnc pqAtomicSig _) (PBT k) bs := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hL := sEnc_pbytes_len k bs
  unfold ValFitsW Fits; omega

private theorem gsupp_wireCoins_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A₁ A₂ : AnsPred I) {α : Type} (p : ProbComp α) :
    gsupp I A₁ (simulateQ (wireCoins I) p) = gsupp I A₂ (simulateQ (wireCoins I) p) := by
  have hEq : simulateQ (ansGuard I A₁) (simulateQ (wireCoins I) p) =
      simulateQ (ansGuard I A₂) (simulateQ (wireCoins I) p) := by
    induction p using OracleComp.inductionOn with
    | pure a => simp
    | query_bind q k ih =>
        rw [simulateQ_query_bind, simulateQ_bind, simulateQ_bind]
        simp only [wireCoins, liftM, monadLift]
        congr 1; funext r; exact ih r
  simp only [gsupp, hEq]

private theorem mem_gsupp_bind_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {f : α → OracleComp (unifSpec + wireSpec I) β} {x : α} {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (f x)) : y ∈ gsupp I A (oa >>= f) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
    mem_support_bind_iff]
  exact ⟨some x, hx, hy⟩

private theorem castPB_work {w : ℕ} {Γ : List SdT} {a b : ℕ+} (h : a = b)
    (e : AtExpr Γ (PBT a)) (ρ : Env Γ) :
    exprWork (SdOpX w) (CanonComp.castPB h e) ρ = exprWork (SdOpX w) e ρ := by cases h; rfl

private theorem widenPBE_work {w : ℕ} {k M : ℕ+} (h : k.val ≤ M.val) {Γ}
    (e : AtExpr Γ (PBT k)) (ρ : Env Γ) :
    exprWork (SdOpX w) (widenPBE k M e) ρ ≤ exprWork (SdOpX w) e ρ + 6 := by
  unfold widenPBE; split_ifs with h1 h2
  · rw [castPB_work]; exact Nat.le_add_right _ 6
  · rw [castPB_work]; dsimp only [exprWork]
    have h6 : SdOpX w (.pbytesWiden k (CanonComp.pnatSub M k h2)) (e.eval ρ) = 6 :=
      pqEMF_opX_pbytesWiden w k _ (e.eval ρ)
    omega
  · have hne : k.val ≠ M.val := fun heq => h1 (Subtype.ext heq); omega

private theorem gsupp_query_sigDdh_subset (A : AnsPred SdI)
    (g : SdI.Tag) (x : (SdI.dom g).denote)
    {y : (SdI.cod g).denote}
    (hy : y ∈ gsupp SdI A
      (OracleSpec.query (spec := unifSpec + wireSpec SdI) (Sum.inr ⟨g, x⟩))) :
    A g x y :=
  gsupp_query_inr_subset A g x hy

private theorem canonSigDdh_dom_val (W : CanonWidths) {Γ} (g : SdI.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : AtExpr Γ (SdI.dom g))
    (ρ : Env Γ) :
    (match g with
      | .inl (.inl (.sigSign m)) => (widenSigDom m W.sig e).eval ρ
      | .inl (.inl (.sigVerify m)) => (widenSigDom m W.sig e).eval ρ
      | .inl (.inl (.hkdfDerive96 m)) => (widenPBE m W.hkdf e).eval ρ
      | .inl (.inr (.spqrInitRecv _ c)) => (widenSpqrRecvDom c W.spqrRecvC e).eval ρ
      | .inl (.inr (.deriveMsgKeys s)) => (widenDmkDom s W.dmk e).eval ρ
      | .inl (.inr (.aeadEnc a m _)) => (widenAeadDom a m W.encA W.encM e).eval ρ
      | .inl (.inr (.aeadDec a c _)) => (widenAeadDom a c W.decA W.decC e).eval ρ
      | .inr (.inl m) => (widenPBE m W.sig e).eval ρ
      | _ => e.eval ρ) = e.eval ρ := by
  rcases g with (pt | fm) | (m | u)
  · cases pt with
    | sigSign m | sigVerify m =>
        dsimp only; unfold widenSigDom; split_ifs with h; · subst h; rfl
        · simp only [Expr.eval, Env.get, widenPBE_eval hg]
    | hkdfDerive96 m => exact widenPBE_eval hg e ρ
    | _ => rfl
  · cases fm with
    | spqrInitRecv _ c =>
        dsimp only; unfold widenSpqrRecvDom; split_ifs with h; · subst h; rfl
        · simp only [Expr.eval, Env.get, widenPBE_eval hg.2]
    | deriveMsgKeys s =>
        dsimp only; unfold widenDmkDom; split_ifs with h; · subst h; rfl
        · dsimp only [Expr.eval, Env.get]; rcases e.eval ρ with ⟨k, _ | bs⟩
          · rfl
          · exact Prod.ext rfl (congrArg some (widenPBE_eval hg _ _))
    | aeadEnc a m _ | aeadDec a m _ =>
        dsimp only; unfold widenAeadDom; split_ifs with h; · obtain ⟨rfl, rfl⟩ := h; rfl
        · simp only [Expr.eval, Env.get, widenPBE_eval hg.1, widenPBE_eval hg.2.1]
    | _ => rfl
  · exact widenPBE_eval hg e ρ
  · cases u; rfl

/-- Raw short-answer predicate on `pqAuthSigAndDdhIface` (pre-`reSampC`). -/
@[expose] def pqSigDdhShortRawAns : AnsPred SdI :=
  fun g x y =>
    ShortAnsAt (ChSpec) pqChalAnsBudget
      (SdBr.toQ g x) (SdBr.ansFwd g x y) ∧
    pqSigDdhRawAns g x y

private structure MonadRel {M : Type → Type} [Monad M]
    (R : ∀ {α : Type}, M α → M α → Prop) : Prop where
  pure : ∀ {α} (a : α), R (pure a) (pure a)
  bind : ∀ {α β} {m₁ m₂ : M α} {f₁ f₂ : α → M β},
    R m₁ m₂ → (∀ x, R (f₁ x) (f₂ x)) → R (m₁ >>= f₁) (m₂ >>= f₂)

private theorem MonadRel.iterM {M : Type → Type} [Monad M] {R : ∀ {α}, M α → M α → Prop}
    (h : MonadRel (M := M) R) {α} {f₁ f₂ : α → M α} (hf : ∀ x, R (f₁ x) (f₂ x)) :
    ∀ k a, R (iterM f₁ k a) (iterM f₂ k a)
  | 0, a => h.pure a
  | k + 1, a => h.bind (hf a) fun b => h.iterM hf k b

private theorem MonadRel.findML {M : Type → Type} [Monad M] {R : ∀ {α}, M α → M α → Prop}
    (h : MonadRel (M := M) R) {α} {p₁ p₂ : α → M Bool} (hp : ∀ x, R (p₁ x) (p₂ x)) :
    ∀ xs, R (findML p₁ xs) (findML p₂ xs)
  | [] => h.pure none
  | x :: xs => h.bind (hp x) fun b => by cases b <;> [exact h.findML hp xs; exact h.pure (some x)]

private theorem MonadRel.anyML {M : Type → Type} [Monad M] {R : ∀ {α}, M α → M α → Prop}
    (h : MonadRel (M := M) R) {α} {p₁ p₂ : α → M Bool} (hp : ∀ x, R (p₁ x) (p₂ x)) :
    ∀ xs, R (anyML p₁ xs) (anyML p₂ xs)
  | [] => h.pure false
  | x :: xs => h.bind (hp x) fun b => by cases b <;> [exact h.anyML hp xs; exact h.pure true]

private theorem MonadRel.mapML {M : Type → Type} [Monad M] {R : ∀ {α}, M α → M α → Prop}
    (h : MonadRel (M := M) R) {α β} {f₁ f₂ : α → M β} (hf : ∀ x, R (f₁ x) (f₂ x)) :
    ∀ xs, R (mapML f₁ xs) (mapML f₂ xs)
  | [] => h.pure []
  | x :: xs => h.bind (hf x) fun y => h.bind (h.mapML hf xs) fun ys => h.pure (y :: ys)

private theorem MonadRel.consumeFirstML {M : Type → Type} [Monad M] {R : ∀ {α}, M α → M α → Prop}
    (h : MonadRel (M := M) R) {α} {p₁ p₂ : α → M Bool} (mk : α → α) (hp : ∀ x, R (p₁ x) (p₂ x)) :
    ∀ xs, R (consumeFirstML p₁ mk xs) (consumeFirstML p₂ mk xs)
  | [] => h.pure (false, [])
  | x :: xs => h.bind (hp x) fun b => by
      cases b
      · exact h.bind (h.consumeFirstML mk hp xs) fun r => h.pure (r.1, x :: r.2)
      · exact h.pure (true, mk x :: xs)

private theorem MonadRel.foldML {M : Type → Type} [Monad M] {R : ∀ {α}, M α → M α → Prop}
    (h : MonadRel (M := M) R) {α β} {f₁ f₂ : α → β → M β} (hf : ∀ x a, R (f₁ x a) (f₂ x a)) :
    ∀ xs a, R (foldML f₁ a xs) (foldML f₂ a xs)
  | [], a => h.pure a
  | x :: xs, a => h.bind (hf x a) fun a' => h.foldML hf xs a'

/-- Generic `gsupp` transport across `canonAuTruncQuery` from `A_raw` to `A_tr`. -/
private theorem gsupp_canonAuTruncQuery_sub (W : CanonWidths)
    (A_raw A_tr : AnsPred SdI)
    (hCan : ∀ x y, A_tr (.inl (.inl .isCanonical)) x (decide (x.length = 32) && y))
    (hPT : ∀ (pt : PTag), pt ≠ .isCanonical → ∀ (x : pt.dom.denote) (y : pt.cod.denote),
      A_raw (.inl (canonAuthPTag W (.inl pt))) (canonDomCast W (.inl pt) x)
        (canonCodCast W (.inl pt) y) →
      A_tr (.inl (.inl pt)) x (truncVal pt.cod y))
    (hFM : ∀ (fm : FirstMsgPTag) (x : (AuthPTag.dom (.inr fm)).denote)
      (y : (AuthPTag.cod (.inr fm)).denote),
      A_raw (.inl (canonAuthPTag W (.inr fm))) (canonDomCast W (.inr fm) x)
        (canonCodCast W (.inr fm) y) →
      A_tr (.inl (.inr fm)) x y)
    (hSign : ∀ (m : ℕ+) (x y : Bytes),
      A_raw (.inr (.inl W.sig)) x y → A_tr (.inr (.inl m)) x (y.take 64))
    (hDdh : ∀ x y, A_tr (.inr (.inr ())) x
      ((decide (x.1.length = 32) && decide (x.2.1.length = 32)) && y))
    {Γ} (g : SdI.Tag) (hg : AuthSigDdhTagInRange W g)
    (e : AtExpr Γ (SdI.dom g)) (ρ : Env Γ)
    (y : (SdI.cod g).denote)
    (hy : y ∈ gsupp SdI A_raw (wireEval (canonAuTruncQuery W g e) ρ)) :
    A_tr g (e.eval ρ) y := by
  have hQ1 : ∀ {Δ} (t : SdI.Tag) (e' : AtExpr Δ (SdI.dom t))
      (ρ' : Env Δ) (v : (SdI.cod t).denote),
      v ∈ gsupp SdI A_raw (wireEval (.query t e') ρ') → A_raw t (e'.eval ρ') v :=
    fun t e' ρ' _ hv => gsupp_query_sigDdh_subset A_raw t (e'.eval ρ') hv
  rcases g with (pt | fm) | (m | ⟨⟩)
  · cases pt with
    | isCanonical =>
        obtain ⟨_, hx, hy1⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hx
        obtain ⟨_, hok, hy2⟩ := mem_gsupp_bind hy1; cases mem_gsupp_pure hok
        obtain ⟨y0, _, hy3⟩ := mem_gsupp_bind hy2; cases mem_gsupp_pure hy3
        exact hCan (e.eval ρ) y0
    | x25519 | x25519Base | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
        obtain ⟨y0, hy0, hy1⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hy1
        rw [truncE_eval_eq_truncVal]; exact hPT _ (by nofun) _ _ (hQ1 _ _ _ _ hy0)
    | sigSign m | sigVerify m | hkdfDerive96 m =>
        obtain ⟨y0, hy0, hy1⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hy1
        rw [truncE_eval_eq_truncVal]
        have h1 := hQ1 _ _ _ _ hy0; have hd := canonSigDdh_dom_val W _ hg e ρ
        dsimp only at hd; rw [hd] at h1; exact hPT _ (by nofun) _ _ h1
  · cases fm with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact hFM _ _ _ (hQ1 _ e ρ y hy)
    | deriveMsgKeys s =>
        have h1 := hQ1 (.inl (.inr (.deriveMsgKeys W.dmk))) (widenDmkDom s W.dmk e) ρ y hy
        have hd := canonSigDdh_dom_val W (.inl (.inr (.deriveMsgKeys s))) hg e ρ
        dsimp only at hd; rw [hd] at h1; exact hFM _ _ _ h1
    | spqrInitSend p c =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery] at hy
        split_ifs at hy with h
        · obtain ⟨rfl, rfl⟩ := h; exact hFM _ _ _ (hQ1 (.inl (.inr (.spqrInitSend W.spqrP W.spqrC))) e ρ y hy)
        · obtain ⟨z, hz, hyz⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hyz
          have hz' := hFM (.spqrInitSend p c) (e.eval ρ) z (hQ1 (.inl (.inr (.spqrInitSend W.spqrP W.spqrC))) e ρ z hz)
          rcases z with _ | ⟨_, _, _⟩; exact hz'
          simpa [Expr.eval, Env.get, widenPBE_eval hg.1, widenPBE_eval hg.2] using hz'
    | spqrInitRecv p c =>
        have hd := canonSigDdh_dom_val W (.inl (.inr (.spqrInitRecv p c))) hg e ρ; dsimp only at hd
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery] at hy
        split_ifs at hy with hp
        · subst hp; dsimp only at hy
          have h1 := hQ1 (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) (widenSpqrRecvDom c W.spqrRecvC e) ρ y hy
          rw [hd] at h1; exact hFM _ _ _ h1
        · obtain ⟨z, hz, hyz⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hyz
          have h1 := hQ1 (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) (widenSpqrRecvDom c W.spqrRecvC e) ρ z hz
          rw [hd] at h1; have hz' := hFM (.spqrInitRecv p c) (e.eval ρ) z h1
          rcases z with _ | ⟨_, _⟩; exact hz'; simpa [Expr.eval, Env.get, widenPBE_eval hg.1] using hz'
    | aeadEnc a m c =>
        have hd := canonSigDdh_dom_val W (.inl (.inr (.aeadEnc a m c))) hg e ρ; dsimp only at hd
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery] at hy
        split_ifs at hy with hc
        · subst hc; dsimp only at hy
          have h1 := hQ1 (.inl (.inr (.aeadEnc W.encA W.encM W.encC))) (widenAeadDom a m W.encA W.encM e) ρ y hy
          rw [hd] at h1; exact hFM _ _ _ h1
        · obtain ⟨z, hz, hyz⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hyz
          have h1 := hQ1 (.inl (.inr (.aeadEnc W.encA W.encM W.encC))) (widenAeadDom a m W.encA W.encM e) ρ z hz
          rw [hd] at h1; simpa [Expr.eval, Env.get, widenPBE_eval hg.2.2] using hFM (.aeadEnc a m c) (e.eval ρ) z h1
    | aeadDec a c m =>
        have hd := canonSigDdh_dom_val W (.inl (.inr (.aeadDec a c m))) hg e ρ; dsimp only at hd
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery] at hy
        split_ifs at hy with hm
        · subst hm; dsimp only at hy
          have h1 := hQ1 (.inl (.inr (.aeadDec W.decA W.decC W.decM))) (widenAeadDom a c W.decA W.decC e) ρ y hy
          rw [hd] at h1; exact hFM _ _ _ h1
        · obtain ⟨z, hz, hyz⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hyz
          have h1 := hQ1 (.inl (.inr (.aeadDec W.decA W.decC W.decM))) (widenAeadDom a c W.decA W.decC e) ρ z hz
          rw [hd] at h1; have hz' := hFM (.aeadDec a c m) (e.eval ρ) z h1
          rcases z with _ | pt; exact hz'; simpa [Expr.eval, Env.get, widenPBE_eval hg.2.2] using hz'
  · obtain ⟨y0, hy0, hy1⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hy1
    rw [truncE_eval_eq_truncVal]
    have h1 := hQ1 (.inr (.inl W.sig)) (widenPBE m W.sig (e : AtExpr Γ (PBT m))) ρ y0 hy0
    have hw := widenPBE_eval hg (e : AtExpr Γ (PBT m)) ρ
    change A_raw (.inr (.inl W.sig)) ((widenPBE m W.sig (e : AtExpr Γ (PBT m))).eval ρ) y0 at h1
    rw [hw] at h1; exact hSign m (e.eval ρ) y0 h1
  · obtain ⟨_, hx, hy1⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hx
    obtain ⟨_, hok, hy2⟩ := mem_gsupp_bind hy1; cases mem_gsupp_pure hok
    obtain ⟨y0, _, hy3⟩ := mem_gsupp_bind hy2; cases mem_gsupp_pure hy3
    exact hDdh (e.eval ρ) y0

/-- Structural `gsupp` subset transport across `canonAuTruncC W` from `A_raw` to `A_tr`. -/
private theorem gsupp_canonAuTruncC_sub (W : CanonWidths)
    (A_raw A_tr : AnsPred SdI)
    (hQ : ∀ {Γ} (g : SdI.Tag), AuthSigDdhTagInRange W g →
      ∀ (e : AtExpr Γ (SdI.dom g)) (ρ : Env Γ) y,
        y ∈ gsupp SdI A_raw (wireEval (canonAuTruncQuery W g e) ρ) →
        A_tr g (e.eval ρ) y) :
    ∀ {Γ t} (c : SdComp Γ t), QueriesIn (AuthSigDdhTagInRange W) c → ∀ (ρ : Env Γ),
      gsupp SdI A_raw (wireEval (canonAuTruncC W c) ρ) ⊆
        gsupp SdI A_tr (wireEval c ρ) := by
  have hMR : MonadRel (M := OracleComp (unifSpec + wireSpec SdI))
      (fun m₁ m₂ => gsupp SdI A_raw m₁ ⊆ gsupp SdI A_tr m₂) :=
    ⟨fun _ _ hy => hy, fun hm hf _ hy =>
      let ⟨x, hx, hy'⟩ := mem_gsupp_bind hy; mem_gsupp_bind_of (hm hx) (hf x hy')⟩
  intro Γ t c; induction c with
  | ret _ => intro _ _ _ hy; exact hy
  | sample _ _ => intro _ _ _ hy; dsimp only [canonAuTruncC, mapQueryComp, wireEval] at hy ⊢; rwa [gsupp_wireCoins_eq A_raw A_tr] at hy
  | query g e => intro hg ρ y hy; exact mem_gsupp_query A_tr g (e.eval ρ) y (hQ g hg e ρ y hy)
  | bind _ _ ihc ihk => intro h ρ; exact hMR.bind (ihc h.1 ρ) fun x => ihk h.2 (.cons x ρ)
  | ite _ _ _ ihc ihd => intro h ρ _ hy; dsimp only [canonAuTruncC, mapQueryComp, wireEval] at hy ⊢; split_ifs at hy ⊢ <;> [exact ihc h.1 ρ hy; exact ihd h.2 ρ hy]
  | caseOpt e _ _ ihn ihs => intro h ρ _ hy; dsimp only [canonAuTruncC, mapQueryComp, wireEval] at hy ⊢; cases he : e.eval ρ <;> rw [he] at hy; exact ihn h.1 ρ hy; exact ihs h.2 (.cons _ ρ) hy
  | caseSum e _ _ ihl ihr => intro h ρ _ hy; dsimp only [canonAuTruncC, mapQueryComp, wireEval] at hy ⊢; cases he : e.eval ρ <;> rw [he] at hy; exact ihl h.1 (.cons _ ρ) hy; exact ihr h.2 (.cons _ ρ) hy
  | iter n e _ ihb => intro h ρ; exact hMR.iterM (fun x => ihb h (.cons x ρ)) n (e.eval ρ)
  | findM K l _ ihp => intro h ρ; exact hMR.findML (fun x => ihp h (.cons x ρ)) ((l.eval ρ).take K)
  | anyM K l _ ihp => intro h ρ; exact hMR.anyML (fun x => ihp h (.cons x ρ)) ((l.eval ρ).take K)
  | mapM K l _ ihp => intro h ρ; exact hMR.mapML (fun x => ihp h (.cons x ρ)) ((l.eval ρ).take K)
  | consumeFirstM K l _ mk ihp => intro h ρ; exact hMR.consumeFirstML (fun x => mk.eval (.cons x ρ)) (fun x => ihp h (.cons x ρ)) ((l.eval ρ).take K)
  | foldM K l z _ ihf => intro h ρ; exact hMR.foldML (fun x a => ihf h (.cons x (.cons a ρ))) ((l.eval ρ).take K) (z.eval ρ)

private theorem gsupp_foldML_canonAuTruncC (W : CanonWidths)
    (A_raw A_tr : AnsPred SdI)
    (hSub : ∀ {Γ t} (c : SdComp Γ t),
      QueriesIn (AuthSigDdhTagInRange W) c → ∀ (ρ : Env Γ),
      gsupp SdI A_raw (wireEval (canonAuTruncC W c) ρ) ⊆
        gsupp SdI A_tr (wireEval c ρ))
    {Γ a b} (k : ℕ) (l : AtExpr Γ (.list a)) (z : AtExpr Γ b)
    (f : SdComp (a :: b :: Γ) b)
    (h : QueriesIn (AuthSigDdhTagInRange W) f) (ρ : Env Γ) {acc : b.denote}
    (hacc : acc ∈ gsupp SdI A_raw
      (foldML (fun x y => wireEval (canonAuTruncC W f) (.cons x (.cons y ρ)))
        (z.eval ρ) ((l.eval ρ).take k))) :
    acc ∈ gsupp SdI A_tr
      (foldML (fun x y => wireEval f (.cons x (.cons y ρ)))
        (z.eval ρ) ((l.eval ρ).take k)) := by
  have hs := hSub (.foldM k (.take (.nat k) l) z f) h ρ
  simpa only [canonAuTruncC, mapQueryComp, wireEval, Expr.eval, List.take_take, min_self] using
    hs (by simpa only [canonAuTruncC, mapQueryComp, wireEval, Expr.eval, List.take_take,
      min_self] using hacc)

private theorem pqSigDdhRawAns_fm_canon (W : CanonWidths) (fm : FirstMsgPTag)
    (x : (AuthPTag.dom (.inr fm)).denote) (y : (AuthPTag.cod (.inr fm)).denote)
    (h : pqSigDdhRawAns (.inl (canonAuthPTag W (.inr fm)))
      (canonDomCast W (.inr fm) x) (canonCodCast W (.inr fm) y)) :
    pqPrimRawAns (.inr fm) x y := by
  have hEnc : ∀ (t : AuthPTag) (u : t.dom.denote) (v : t.cod.denote),
      layEnc sEnc (pqAuthPrimAnsBridge.codLay t) v =
        BitCodec.encode (authPTagAnsFwd t u v) :=
    fun t u v => by
      have h1 := authPTagLay_layEnc_primAnswer t u
        (authPTagAnsFwd t u v)
      rwa [authPTag_dec_ansFwd] at h1
  have hCap : auAuthSigDdhCapG authAnsCap (.inl (canonAuthPTag W (.inr fm))) =
      auPTagCapG authAnsCap (.inr fm) := by cases fm <;> rfl
  have hEq : (layEnc sEnc (pqAuthPrimAnsBridge.codLay (canonAuthPTag W (.inr fm)))
        (canonCodCast W (.inr fm) y)).length =
      (layEnc sEnc (pqAuthPrimAnsBridge.codLay (.inr fm)) y).length := by
    rw [hEnc _ (canonDomCast W (.inr fm) x), hEnc (.inr fm) x]; cases fm <;> rfl
  change (layEnc sEnc (pqAuthPrimAnsBridge.codLay (canonAuthPTag W (.inr fm)))
    (canonCodCast W (.inr fm) y)).length ≤ auAuthSigDdhCapG authAnsCap (.inl (canonAuthPTag W (.inr fm))) at h
  change (layEnc sEnc (pqAuthPrimAnsBridge.codLay (.inr fm)) y).length ≤ auPTagCapG authAnsCap (.inr fm)
  rw [← hEq, ← hCap]; exact h

private theorem shortAnsAt_sum_inl_to_prim (q : PrimQuery)
    (a : primSpec.Range q)
    (h : ShortAnsAt (ChSpec) pqChalAnsBudget (.inl q) a) :
    ShortAnsAt primSpec pqPrimAnsBudget q a := by
  unfold ShortAnsAt at h ⊢
  have h1 : (BitCodec.encode (⟨Sum.inl q, a⟩ :
      Σ r : (ChSpec).Domain, (ChSpec).Range r)).length =
      (BitCodec.encode (⟨q, a⟩ : Σ r : primSpec.Domain, primSpec.Range r)).length + 1 := List.length_cons
  have h2 : (BitCodec.encode (Sum.inl q : (ChSpec).Domain)).length =
      (BitCodec.encode q).length + 1 := List.length_cons
  change (BitCodec.encode (⟨q, a⟩ : Σ r : primSpec.Domain, primSpec.Range r)).length ≤
    (BitCodec.encode q).length + pqChalAnsBudget (X := sigAndDdhSpec) (.inl q)
  omega

private theorem gsupp_canonAuTruncC_tr (W : CanonWidths) (A_raw A_tr : AnsPred SdI)
    (hCan : ∀ x y, A_tr (.inl (.inl .isCanonical)) x (decide (x.length = 32) && y))
    (hPT : ∀ (pt : PTag), pt ≠ .isCanonical → ∀ x y, A_tr (.inl (.inl pt)) x (truncVal pt.cod y))
    (hFM : ∀ (fm : FirstMsgPTag) x y,
      A_raw (.inl (canonAuthPTag W (.inr fm))) (canonDomCast W (.inr fm) x)
        (canonCodCast W (.inr fm) y) → A_tr (.inl (.inr fm)) x y)
    (hSign : ∀ m x (y : Bytes), A_tr (.inr (.inl m)) x (y.take 64))
    (hDdh : ∀ x y, A_tr (.inr (.inr ())) x
      ((decide (x.1.length = 32) && decide (x.2.1.length = 32)) && y))
    {Γ t} (c : SdComp Γ t)
    (hIn : QueriesIn (AuthSigDdhTagInRange W) c) (ρ : Env Γ) :
    gsupp SdI A_raw (wireEval (canonAuTruncC W c) ρ) ⊆
      gsupp SdI A_tr (wireEval c ρ) :=
  gsupp_canonAuTruncC_sub W A_raw A_tr
    (fun g hg e ρ' y hy => gsupp_canonAuTruncQuery_sub W A_raw A_tr
      hCan (fun pt hne x y _ => hPT pt hne x y) hFM (fun m x y _ => hSign m x y) hDdh
      g hg e ρ' y hy) c hIn ρ

private theorem gsupp_canonAuTruncC_dom (W : CanonWidths) {Γ t}
    (c : SdComp Γ t) (hIn : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ) :
    gsupp SdI pqSigDdhRawAns (wireEval (canonAuTruncC W c) ρ) ⊆
      gsupp SdI SdTrA (wireEval c ρ) :=
  gsupp_canonAuTruncC_tr W pqSigDdhRawAns SdTrA
    (fun _ _ hne => by rw [decide_eq_false hne]; rfl)
    (fun pt hne _ y => (show SdTrA (.inl (.inl pt)) _ (truncVal pt.cod y) ↔
        DeclLe pt.cod (truncVal pt.cod y) by
      cases pt <;> first | exact absurd rfl hne | exact Iff.rfl).mpr (declLe_truncVal pt.cod y))
    (fun fm x y h => pqSigDdhRawAns_fm_canon W fm x y h)
    (fun _ _ y => List.length_take_le 64 y)
    (fun _ _ hne => by rcases hne with h1 | h2; rw [decide_eq_false h1]; rfl; rw [decide_eq_false h2, Bool.and_false]; rfl)
    c hIn ρ

private theorem gsupp_canonAuTruncC_short (W : CanonWidths) {Γ t}
    (c : SdComp Γ t) (hIn : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ) :
    gsupp SdI pqSigDdhShortRawAns (wireEval (canonAuTruncC W c) ρ) ⊆
      gsupp SdI SdShTr (wireEval c ρ) :=
  gsupp_canonAuTruncC_tr W pqSigDdhShortRawAns SdShTr
    (fun _ _ hne => by rw [decide_eq_false hne]; rfl)
    (fun pt hne _ y => (show SdShTr (.inl (.inl pt)) _ (truncVal pt.cod y) ↔
        DeclLe pt.cod (truncVal pt.cod y) by
      cases pt <;> first | exact absurd rfl hne | exact Iff.rfl).mpr (declLe_truncVal pt.cod y))
    (fun fm x y h =>
      ⟨shortAnsAt_sum_inl_to_prim _ _ (by
        cases fm with
        | spqrInitSend _ _ => rcases y with _ | ⟨_, _ | _, _⟩ <;> exact h.1
        | spqrInitRecv _ _ => rcases y with _ | ⟨_, _ | _⟩ <;> exact h.1
        | aeadDec _ _ _ => cases y <;> exact h.1
        | _ => exact h.1),
       pqSigDdhRawAns_fm_canon W fm x y h.2⟩)
    (fun _ _ y => List.length_take_le 64 y)
    (fun _ _ hne => by rcases hne with h1 | h2; rw [decide_eq_false h1]; rfl; rw [decide_eq_false h2, Bool.and_false]; rfl)
    c hIn ρ

private theorem declLe_of_honestPrimAnsR (pt : PTag) (x : pt.dom.denote) (y : pt.cod.denote)
    (h : HonestPrimAnsR (.inl pt) x y) : DeclLe pt.cod y := by
  obtain ⟨u, ⟨P, hP, _, hu⟩, rfl⟩ := h
  cases pt with
  | isCanonical | sigVerify _ => trivial
  | x25519 =>
      have hu' := (mem_support_pure_iff _ _).mp hu
      simpa [AuthPTag.dec, PTag.dec, hu', DeclLe] using (hP.x25519_len x.1 x.2).le
  | x25519Base =>
      have hu' := (mem_support_pure_iff _ _).mp hu
      simpa [AuthPTag.dec, PTag.dec, hu', DeclLe] using (hP.x25519Base_len x).le
  | pow8 =>
      have hu' := (mem_support_pure_iff _ _).mp hu
      simpa [AuthPTag.dec, PTag.dec, hu', DeclLe] using (hP.pow8_len x).le
  | sigPkGen =>
      have hu' := (mem_support_pure_iff _ _).mp hu
      simpa [AuthPTag.dec, PTag.dec, hu', hP.sigPkGen_eq_x25519Base, DeclLe] using
        (hP.x25519Base_len x).le
  | sigSign _ =>
      have hu' := (mem_support_pure_iff _ _).mp hu
      simpa [AuthPTag.dec, PTag.dec, hu', DeclLe] using (sigSign_byte_len hP x.1 x.2.1 x.2.2).le
  | kemKeyGen =>
      have hu' := (mem_support_pure_iff _ _).mp hu; have hk := hP.kemKeyGen_valid x
      simpa [AuthPTag.dec, PTag.dec, hu', DeclLe, kyberPkLen] using
        And.intro hk.1.le hk.2.le
  | kemEncaps =>
      have hu' := (mem_support_pure_iff _ _).mp hu
      dsimp only [AuthPTag.dec, PTag.dec, DeclLe]; rw [hu']
      rcases heq : P.kemEncaps x.1 x.2 with _ | ⟨ss, ct⟩
      · intro _ h; cases h
      · intro _ hp; cases hp; have hk := hP.kemEncaps_len x.1 x.2 ss ct heq; exact ⟨hk.1.le, hk.2.le⟩
  | kemDecaps =>
      have hu' := (mem_support_pure_iff _ _).mp hu
      dsimp only [AuthPTag.dec, PTag.dec, DeclLe]; rw [hu']
      rcases heq : P.kemDecaps x.1 x.2 with _ | ss
      · intro _ h; cases h
      · intro _ hs; cases hs; exact (hP.kemDecaps_len x.1 x.2 ss heq).le
  | hkdfDerive96 _ =>
      have hu' := (mem_support_pure_iff _ _).mp hu; have hd := hkdfDerive96_byte_lens hP x
      dsimp only [AuthPTag.dec, PTag.dec, DeclLe]; rw [hu']; exact ⟨hd.1.le, hd.2.1.le, hd.2.2.le⟩

private theorem gsupp_canonAuTruncC_honest (W : CanonWidths) {Γ t}
    (c : SdComp Γ t) (hIn : QueriesIn (AuthSigDdhTagInRange W) c)
    (ρ : Env Γ) :
    gsupp SdI SdHonA (wireEval (canonAuTruncC W c) ρ) ⊆
      gsupp SdI SdHonA (wireEval c ρ) :=
  gsupp_canonAuTruncC_sub W SdHonA SdHonA
    (fun g hg e ρ' y hy => gsupp_canonAuTruncQuery_sub W SdHonA SdHonA
      (fun _ _ => trivial)
      (fun pt hne x y hy => by
        have h' : HonestPrimAnsR (.inl pt) x y := by
          cases pt <;> first | exact absurd rfl hne | exact hy
        have hte := truncE_eval_of_declLe pt.cod (.var .zero) (.cons y .nil)
          (declLe_of_honestPrimAnsR pt x y h')
        rw [truncE_eval_eq_truncVal] at hte; change truncVal pt.cod y = y at hte; rw [hte]
        cases pt <;> first | exact absurd rfl hne | exact hy)
      (fun fm _ _ h => by cases fm <;> exact h)
      (fun _ _ y hy => by rw [List.take_of_length_le hy.le]; exact hy)
      (fun _ _ => trivial) g hg e ρ' y hy) c hIn ρ

/-- `compQFit` transport across `canonAuTruncC W` for any predicate invariant under tag widening. -/
private theorem compQFit_canonAuTruncC (W : CanonWidths)
    (A_raw A_tr : AnsPred SdI)
    (Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop)
    (hSub : ∀ {Γ t} (c : SdComp Γ t),
      QueriesIn (AuthSigDdhTagInRange W) c → ∀ (ρ : Env Γ),
      gsupp SdI A_raw (wireEval (canonAuTruncC W c) ρ) ⊆
        gsupp SdI A_tr (wireEval c ρ))
    (hCanQ : ∀ x, Q (.inl (.inl .isCanonical)) x)
    (hDdhQ : ∀ x, Q (.inr (.inr ())) x)
    (hSignQ : ∀ m x, Q (.inr (.inl m)) x)
    (hWiden : ∀ (t : AuthPTag) (x : t.dom.denote), Q (.inl t) x →
      Q (.inl (canonAuthPTag W t)) (canonDomCast W t x)) :
    ∀ {Γ t} (c : SdComp Γ t),
      QueriesIn (AuthSigDdhTagInRange W) c → ∀ (ρ : Env Γ),
      compQFit A_tr Q c ρ → compQFit A_raw Q (canonAuTruncC W c) ρ := by
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro _ _ _; trivial
  | query g e =>
      intro hg ρ hq
      rcases g with (pt | fm) | (m | ⟨⟩)
      · have h1 := hWiden (.inl pt) (e.eval ρ) hq
        cases pt with
        | isCanonical =>
            exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨hCanQ _, fun _ _ => trivial⟩⟩⟩
        | x25519 | x25519Base | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
            exact ⟨hq, fun _ _ => trivial⟩
        | sigSign m | sigVerify m | hkdfDerive96 m =>
            have hd := canonSigDdh_dom_val W _ hg e ρ
            exact ⟨by simpa only [canonAuthSigDdhQuery, canonAuthPTagQuery, compQFit,
              canonAuthPTag, canonDomCast, hd] using h1, fun _ _ => trivial⟩
      · dsimp only [compQFit] at hq
        have h1 := hWiden (.inr fm) (e.eval ρ) hq
        cases fm with
        | rootCreateChain | chainKdfSeed | chainKdfNext => exact hq
        | deriveMsgKeys _ =>
            have hd := canonSigDdh_dom_val W _ hg e ρ
            simpa only [canonAuTruncC, mapQueryComp, canonAuTruncQuery, canonKiTruncQuery,
              canonAuthSigDdhQuery, canonAuthPTagQuery, compQFit, canonAuthPTag, canonDomCast, hd] using h1
        | spqrInitSend _ _ =>
            dsimp only [canonAuTruncC, mapQueryComp, canonAuTruncQuery, canonKiTruncQuery,
              canonAuthSigDdhQuery, canonAuthPTagQuery]
            split_ifs with h
            · obtain ⟨rfl, rfl⟩ := h; exact hq
            · exact ⟨h1, fun _ _ => trivial⟩
        | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
            have hd := canonSigDdh_dom_val W _ hg e ρ
            dsimp only [canonAuTruncC, mapQueryComp, canonAuTruncQuery, canonKiTruncQuery,
              canonAuthSigDdhQuery, canonAuthPTagQuery]
            split_ifs with h
            · subst h; simpa only [compQFit, canonAuthPTag, canonDomCast, hd] using h1
            · exact ⟨by simpa only [compQFit, canonAuthPTag, canonDomCast, hd] using h1, fun _ _ => trivial⟩
      · exact ⟨hSignQ W.sig _, fun _ _ => trivial⟩
      · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨hDdhQ _, fun _ _ => trivial⟩⟩⟩
  | bind c _ ihc ihk =>
      intro h ρ hq
      exact ⟨ihc h.1 ρ hq.1, fun x hx => ihk h.2 (.cons x ρ) (hq.2 x (hSub c h.1 ρ hx))⟩
  | ite _ _ _ ihc ihd =>
      intro h ρ hq; dsimp only [canonAuTruncC, mapQueryComp, compQFit] at hq ⊢
      split_ifs at hq ⊢; exact ihc h.1 ρ hq; exact ihd h.2 ρ hq
  | caseOpt e _ _ ihn ihs =>
      intro h ρ hq; dsimp only [canonAuTruncC, mapQueryComp, compQFit] at hq ⊢
      cases he : e.eval ρ <;> rw [he] at hq
      · exact ihn h.1 ρ hq
      · exact ihs h.2 (.cons _ ρ) hq
  | caseSum e _ _ ihl ihr =>
      intro h ρ hq; dsimp only [canonAuTruncC, mapQueryComp, compQFit] at hq ⊢
      cases he : e.eval ρ <;> rw [he] at hq
      · exact ihl h.1 (.cons _ ρ) hq
      · exact ihr h.2 (.cons _ ρ) hq
  | iter _ e b ihb =>
      intro h ρ hq k hk a ha; exact ihb h (.cons a ρ) (hq k hk a (hSub (.iter k e b) h ρ ha))
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp | consumeFirstM _ _ _ _ ihp =>
      intro h ρ hq x hx; exact ihp h (.cons x ρ) (hq x hx)
  | foldM _ l z f ihf =>
      intro h ρ hq k hk x hx acc hacc
      exact ihf h (.cons x (.cons acc ρ))
        (hq k hk x hx acc (gsupp_foldML_canonAuTruncC W A_raw A_tr hSub k l z f h ρ hacc))

private theorem exprFitsW_pbytesLen32 {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ} (e : AtExpr Γ (PB 32)) (ρ : Env Γ) (he : EwF w e ρ)
    (hl : (e.eval ρ).length ≤ 2 ^ 25) :
    EwF w (.op (O := pqAtomicOps) (.pbytesLen 32) e) ρ := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  refine ⟨he, ?_, ?_⟩
  · show Fits w (e.eval ρ).length; unfold Fits; omega
  · have hio : pqAtomicOps.ioW (.pbytesLen 32) (e.eval ρ) ≤ 2 ^ 21 + 2 := by
      dsimp only [pqAtomicOps, atomicPureOps, Ops.ioW,
        AtomicPureOp.dom, AtomicPureOp.cod,
        AtomicPureOp.eval, Ty.io, AtomicSort.io]
      have hb : bits (e.eval ρ).length ≤ 26 :=
        (bits_mono hl).trans (by decide)
      omega
    unfold Fits opFitsK
    have h1 : 16 * w ≤ 16 * 192 := Nat.mul_le_mul_left 16 hw192
    have h2 := Nat.mul_le_mul h1 (Nat.add_le_add_right hio 1); omega

private theorem exprFitsW_pbytesLit32_nil {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ} (ρ : Env Γ) :
    EwF w (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit) ρ := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  refine ⟨trivial, pbytes_valFitsW hw64 (show ([] : Bytes).length ≤ 2 ^ 26 by decide), ?_⟩
  have hio : pqAtomicOps.ioW (.pbytesLit 32 []) () = 2 := by decide
  rw [hio]; unfold Fits opFitsK; omega

private theorem valFitsW_cod_sigDdh_raw {w : ℕ} (hw64 : 64 ≤ w) (g : SdI.Tag)
    (x : (SdI.dom g).denote) (y : (SdI.cod g).denote)
    (hy : pqSigDdhRawAns g x y) : VfW w (SdI.cod g) y := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hcap : auAuthSigDdhCapG authAnsCap g ≤ 2 ^ 23 :=
    auAuthSigDdhCapG_le (by unfold authAnsCap; decide) g
  have hL : (layEnc sEnc (SdBr.codLay g) y).length ≤ 2 ^ 23 := hy.trans hcap
  have hNo : layNoNat (SdBr.codLay g) = true := by
    rcases g with (pt | fm) | (m | u)
    · cases pt <;> rfl
    · cases fm <;> rfl
    · rfl
    · cases u; rfl
  have hM := maxLeafLen_of_layNoNat (SdBr.codLay g) hNo y hL
  have hB : ∀ {k : ℕ+} {bs : Bytes}, bs.length ≤ 2 ^ 23 / 9 → VfW w (PB k) bs :=
    fun h => pbytes_valFitsW hw64 (by omega)
  rcases g with (pt | fm) | (m | u)
  · cases pt with
    | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ => exact hB hM
    | isCanonical | sigVerify _ => trivial
    | kemKeyGen => exact ⟨hB hM.1, hB hM.2⟩
    | kemEncaps =>
        cases y with | none => trivial | some v => exact ⟨hB (hM v rfl).1, hB (hM v rfl).2⟩
    | kemDecaps =>
        cases y with | none => trivial | some v => exact hB (hM v rfl)
    | hkdfDerive96 _ => exact ⟨hB hM.1, hB hM.2.1, hB hM.2.2⟩
  · cases fm with
    | rootCreateChain => exact ⟨hB hM.1, hB hM.2⟩
    | chainKdfSeed | chainKdfNext => exact hB hM
    | spqrInitSend _ _ =>
        rcases y with _ | ⟨a, _ | b, c⟩
        · trivial
        · exact ⟨hB (hM _ rfl).1, trivial, hB (hM _ rfl).2.2⟩
        · exact ⟨hB (hM _ rfl).1, hB ((hM _ rfl).2.1 b rfl), hB (hM _ rfl).2.2⟩
    | spqrInitRecv _ _ =>
        rcases y with _ | ⟨a, _ | b⟩
        · trivial
        · exact ⟨hB (hM _ rfl).1, trivial⟩
        · exact ⟨hB (hM _ rfl).1, hB ((hM _ rfl).2 b rfl)⟩
    | deriveMsgKeys _ => exact ⟨hB hM.1, hB hM.2.1, hB hM.2.2⟩
    | aeadEnc _ _ _ => exact hB hM
    | aeadDec _ _ _ => cases y with | none => trivial | some v => exact hB (hM v rfl)
  · exact hB hM
  · cases u; trivial

private theorem compFitsW_canonAuTruncC_dom (W : CanonWidths) {w : ℕ} (hw64 : 64 ≤ w)
    (hw192 : w ≤ 192) :
    ∀ {Γ t} (c : SdComp Γ t),
      QueriesIn (AuthSigDdhTagInRange W) c → ∀ (ρ : Env Γ), EfW w ρ →
      compFitsW w sEnc SdTrA c ρ → compQFit SdTrA SigDdhDomSmall c ρ →
      compFitsW w sEnc pqSigDdhRawAns (canonAuTruncC W c) ρ := by
  have hRoom25 : WidenRoom w (2 ^ 25) :=
    (widenRoom_mono_w (by omega) hw64 widenRoom_64_2pow50).mono (by decide)
  have hRoomAns : WidenRoom w (2 ^ 23 / 9) :=
    widenRoom_mono_w (by omega) hw64 widenRoom_64_authAnsCap_2pow23
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hCapMax : ∀ (g : SdI.Tag) (x : (SdI.dom g).denote) (y : (SdI.cod g).denote),
      pqSigDdhRawAns g x y → MaxLeafLen (2 ^ 23 / 9) (SdI.cod g) y := fun g _ y hy =>
    maxLeafLen_of_layNoNat (SdBr.codLay g)
      (by rcases g with (pt | fm) | (_ | ⟨⟩) <;> first | cases pt <;> rfl | cases fm <;> rfl | rfl)
      y (hy.trans (auAuthSigDdhCapG_le (by unfold authAnsCap; decide) g))
  have hQVal := valFitsW_cod_sigDdh_raw hw64
  have hTruncQ : ∀ {Γ} (g' : SdI.Tag) (e' : AtExpr Γ (SdI.dom g')) (ρ : Env Γ), EwF w e' ρ →
      compFitsW w sEnc pqSigDdhRawAns (truncQ (.query g' e')) ρ := fun g' e' ρ hf' =>
    ⟨⟨hf', fun y hy => hQVal g' _ y hy⟩, fun y hy => by
      have hraw := gsupp_query_sigDdh_subset pqSigDdhRawAns g' _ hy
      exact ⟨hQVal g' _ y hraw,
        exprFitsW_truncE hRoomAns _ (.var .zero) (.cons y ρ) trivial (hCapMax g' _ y hraw)⟩⟩
  have hFmWrap : ∀ {Γ t} (g' : SdI.Tag) (e' : AtExpr Γ (SdI.dom g'))
      (rE : AtExpr (SdI.cod g' :: Γ) t) (ρ : Env Γ), EwF w e' ρ →
      (∀ z, MaxLeafLen (2 ^ 23 / 9) (SdI.cod g') z → EwF w rE (.cons z ρ)) →
      compFitsW w sEnc pqSigDdhRawAns (.bind (.query g' e') (.ret rE)) ρ := fun g' e' rE ρ hf' hr =>
    ⟨⟨hf', fun y hy => hQVal g' _ y hy⟩, fun z hz => by
      have hraw := gsupp_query_sigDdh_subset pqSigDdhRawAns g' _ hz
      exact ⟨hQVal g' _ z hraw, hr z (hCapMax g' _ z hraw)⟩⟩
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro _ _ _ hf _; exact hf
  | query g e =>
      intro hg ρ hEnv hf hsm; obtain ⟨hf, _⟩ := hf; have hvE := exprFitsW_val w sEnc e ρ hEnv hf
      rcases g with (pt | fm) | (m | ⟨⟩)
      · cases pt with
        | isCanonical =>
            refine ⟨hf, fun x hx => ?_⟩; cases mem_gsupp_pure hx
            refine ⟨hvE, ⟨exprFitsW_pbytesLen32 hw64 hw192 (.var .zero) (.cons (e.eval ρ) ρ) trivial hsm,
              show Fits w 32 by unfold Fits; omega⟩, fun ok hok => ?_⟩
            cases mem_gsupp_pure hok
            refine ⟨trivial, ⟨⟨trivial, ?_⟩, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩
            split_ifs; · trivial
            · exact exprFitsW_pbytesLit32_nil hw64 hw192 _
        | x25519 | x25519Base | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps => exact hTruncQ _ e ρ hf
        | sigSign m => exact hTruncQ (.inl (.inl (.sigSign W.sig))) (widenSigDom m W.sig e) ρ (exprFitsW_widenSigDom hRoom25 hg e ρ hf hsm)
        | sigVerify m => exact hTruncQ (.inl (.inl (.sigVerify W.sig))) (widenSigDom m W.sig e) ρ (exprFitsW_widenSigDom hRoom25 hg e ρ hf hsm)
        | hkdfDerive96 m => exact hTruncQ (.inl (.inl (.hkdfDerive96 W.hkdf))) (widenPBE m W.hkdf e) ρ (exprFitsW_widenPBE hRoom25 hg e ρ hf hsm)
      · cases fm with
        | rootCreateChain | chainKdfSeed | chainKdfNext => exact ⟨hf, fun y hy => hQVal _ _ y hy⟩
        | deriveMsgKeys s =>
            have hsm' : ∀ bs ∈ (e.eval ρ).2, bs.length ≤ 2 ^ 25 := fun bs hbs => by
              rcases h2 : (e.eval ρ).2 with _ | b
              · rw [h2] at hbs; cases hbs
              · dsimp only [compQFit, SigDdhDomSmall, AuthPTagDomSmall] at hsm
                rw [h2] at hbs hsm; cases Option.some.inj hbs; exact hsm
            exact ⟨exprFitsW_widenDmkDom hRoom25 hg e ρ hf hsm', fun y hy => hQVal _ _ y hy⟩
        | spqrInitSend p c =>
            dsimp only [canonAuTruncC, mapQueryComp, canonAuTruncQuery, canonKiTruncQuery,
              canonAuthSigDdhQuery, canonAuthPTagQuery]
            split_ifs with h
            · obtain ⟨rfl, rfl⟩ := h; exact ⟨hf, fun y hy => hQVal _ _ y hy⟩
            · exact hFmWrap _ _ _ ρ hf fun z hM => by
                rcases z with _ | ⟨_, _, _⟩; · exact ⟨trivial, trivial⟩
                · exact ⟨trivial, ⟨exprFitsW_widenPBE hRoomAns hg.1 _ _ trivial (hM _ rfl).1,
                    trivial, exprFitsW_widenPBE hRoomAns hg.2 _ _ trivial (hM _ rfl).2.2⟩⟩
        | spqrInitRecv p c =>
            have hE := exprFitsW_widenSpqrRecvDom hRoom25 hg.2 e ρ hf hsm
            dsimp only [canonAuTruncC, mapQueryComp, canonAuTruncQuery, canonKiTruncQuery,
              canonAuthSigDdhQuery, canonAuthPTagQuery]
            split_ifs with hp
            · subst hp; exact ⟨hE, fun y hy => hQVal _ _ y hy⟩
            · exact hFmWrap _ _ _ ρ hE fun z hM => by
                rcases z with _ | ⟨_, _⟩; · exact ⟨trivial, trivial⟩
                · exact ⟨trivial, ⟨exprFitsW_widenPBE hRoomAns hg.1 _ _ trivial (hM _ rfl).1, trivial⟩⟩
        | aeadEnc a m c =>
            have hE := exprFitsW_widenAeadDom hRoom25 hg.1 hg.2.1 e ρ hf hsm.1 hsm.2
            dsimp only [canonAuTruncC, mapQueryComp, canonAuTruncQuery, canonKiTruncQuery,
              canonAuthSigDdhQuery, canonAuthPTagQuery]
            split_ifs with hc
            · subst hc; exact ⟨hE, fun y hy => hQVal _ _ y hy⟩
            · exact hFmWrap _ _ _ ρ hE fun _ hM => exprFitsW_widenPBE hRoomAns hg.2.2 _ _ trivial hM
        | aeadDec a c m =>
            have hE := exprFitsW_widenAeadDom hRoom25 hg.1 hg.2.1 e ρ hf hsm.1 hsm.2
            dsimp only [canonAuTruncC, mapQueryComp, canonAuTruncQuery, canonKiTruncQuery,
              canonAuthSigDdhQuery, canonAuthPTagQuery]
            split_ifs with hm
            · subst hm; exact ⟨hE, fun y hy => hQVal _ _ y hy⟩
            · exact hFmWrap _ _ _ ρ hE fun z hM => by
                rcases z with _ | pt; · exact ⟨trivial, trivial⟩
                · exact ⟨trivial, exprFitsW_widenPBE hRoomAns hg.2.2 _ _ trivial (hM pt rfl)⟩
      · exact hTruncQ (.inr (.inl W.sig)) (widenPBE m W.sig e) ρ (exprFitsW_widenPBE hRoom25 hg e ρ hf hsm)
      · refine ⟨hf, fun x hx => ?_⟩; cases mem_gsupp_pure hx
        refine ⟨hvE, ⟨⟨exprFitsW_pbytesLen32 hw64 hw192 (.fst (.var .zero)) (.cons (e.eval ρ) ρ)
            trivial hsm.1, show Fits w 32 by unfold Fits; omega⟩,
          ⟨exprFitsW_pbytesLen32 hw64 hw192 (.fst (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
            trivial hsm.2, show Fits w 32 by unfold Fits; omega⟩⟩, fun ok hok => ?_⟩
        cases mem_gsupp_pure hok
        refine ⟨trivial, ⟨⟨trivial, ?_⟩, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩
        split_ifs; · trivial
        · exact ⟨exprFitsW_pbytesLit32_nil hw64 hw192 _, exprFitsW_pbytesLit32_nil hw64 hw192 _, trivial⟩
  | bind c _ ihc ihk =>
      intro h ρ hEnv hf hsm
      refine ⟨ihc h.1 ρ hEnv hf.1 hsm.1, fun x hx => ?_⟩
      have hx' := gsupp_canonAuTruncC_dom W c h.1 ρ hx
      exact ⟨(hf.2 x hx').1, ihk h.2 (.cons x ρ) (envFitsW_cons (hf.2 x hx').1 hEnv)
        (hf.2 x hx').2 (hsm.2 x hx')⟩
  | ite _ _ _ ihc ihd =>
      intro h ρ hEnv hf hsm; dsimp only [canonAuTruncC, mapQueryComp, compFitsW, compQFit] at hf hsm ⊢
      refine ⟨hf.1, ?_⟩; split_ifs at hf hsm ⊢; exact ihc h.1 ρ hEnv hf.2 hsm; exact ihd h.2 ρ hEnv hf.2 hsm
  | caseOpt e _ _ ihn ihs =>
      intro h ρ hEnv hf hsm; dsimp only [canonAuTruncC, mapQueryComp, compFitsW, compQFit] at hf hsm ⊢
      have hv := exprFitsW_val w sEnc e ρ hEnv hf.1
      refine ⟨hf.1, ?_⟩; cases he : e.eval ρ <;> rw [he] at hf hsm
      · exact ihn h.1 ρ hEnv hf.2 hsm
      · rw [he] at hv; exact ihs h.2 (.cons _ ρ) (envFitsW_cons hv hEnv) hf.2 hsm
  | caseSum e _ _ ihl ihr =>
      intro h ρ hEnv hf hsm; dsimp only [canonAuTruncC, mapQueryComp, compFitsW, compQFit] at hf hsm ⊢
      have hv := exprFitsW_val w sEnc e ρ hEnv hf.1
      refine ⟨hf.1, ?_⟩; cases he : e.eval ρ <;> rw [he] at hf hsm hv
      · exact ihl h.1 (.cons _ ρ) (envFitsW_cons hv hEnv) hf.2 hsm
      · exact ihr h.2 (.cons _ ρ) (envFitsW_cons hv hEnv) hf.2 hsm
  | iter _ e b ihb =>
      intro h ρ hEnv hf hsm
      refine ⟨hf.1, hf.2.1, fun k hk a ha => ?_⟩
      have ha' := gsupp_canonAuTruncC_dom W (.iter k e b) h ρ ha
      exact ⟨(hf.2.2 k hk a ha').1, ihb h (.cons a ρ) (envFitsW_cons (hf.2.2 k hk a ha').1 hEnv)
        (hf.2.2 k hk a ha').2 (hsm k hk a ha')⟩
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      intro h ρ hEnv hf hsm
      have hlv := exprFitsW_val w sEnc l ρ hEnv hf.2.1
      exact ⟨hf.1, hf.2.1, fun x hx =>
        ihp h (.cons x ρ) (envFitsW_cons (hlv.2 x (List.mem_of_mem_take hx)) hEnv) (hf.2.2 x hx) (hsm x hx)⟩
  | consumeFirstM _ l _ _ ihp =>
      intro h ρ hEnv hf hsm
      have hlv := exprFitsW_val w sEnc l ρ hEnv hf.2.1
      exact ⟨hf.1, hf.2.1, fun x hx =>
        ⟨ihp h (.cons x ρ) (envFitsW_cons (hlv.2 x (List.mem_of_mem_take hx)) hEnv)
          (hf.2.2 x hx).1 (hsm x hx), (hf.2.2 x hx).2⟩⟩
  | foldM _ l z f ihf =>
      intro h ρ hEnv hf hsm
      have hlv := exprFitsW_val w sEnc l ρ hEnv hf.2.1
      refine ⟨hf.1, hf.2.1, hf.2.2.1, fun k hk x hx acc hacc => ?_⟩
      have hacc' := gsupp_foldML_canonAuTruncC W _ _ (gsupp_canonAuTruncC_dom W) k l z f h ρ hacc
      have hE := hf.2.2.2 k hk x hx acc hacc'
      exact ⟨hE.1, ihf h (.cons x (.cons acc ρ))
        (envFitsW_cons (hlv.2 x (List.mem_of_getElem? hx)) (envFitsW_cons hE.1 hEnv))
        hE.2 (hsm k hk x hx acc hacc')⟩

private theorem truncE_work_ptag {w : ℕ} (pt : PTag) (hne : pt ≠ .isCanonical)
    {Γ} (ρ : Env Γ) (y : pt.cod.denote) (x : pt.dom.denote)
    (hy : pqSigDdhRawAns (.inl (.inl pt)) x y) :
    exprWork (SdOpX w) (truncE pt.cod (.var .zero)) (.cons y ρ) ≤
      15 * auPTagCapG authAnsCap (.inl pt) + 380 := by
  have hM := maxLeafLen_of_layNoNat (SdBr.codLay (.inl (.inl pt)))
    (by cases pt <;> rfl) y hy
  set cap := auPTagCapG authAnsCap (.inl pt)
  have hTk : ∀ (k : ℕ+) (bs : Bytes), bs.length ≤ cap / 9 →
      SdOpX w (.pbytesTakeK k k) bs ≤ 5 * cap + 66 := fun k bs hbs => by
    have heq : SdOpX w (.pbytesTakeK k k) bs = 38 * bs.length + 66 :=
      pqEMF_opX_pbytesTakeK w k k bs
    omega
  cases pt with
  | isCanonical => exact absurd rfl hne
  | sigVerify _ => dsimp only [truncE, exprWork]; omega
  | x25519 | x25519Base | pow8 | sigPkGen =>
      have h1 := hTk 32 y hM
      simp only [truncE, exprWork, Expr.eval, Env.get, cap] at h1 ⊢; omega
  | sigSign _ =>
      have h1 := hTk 64 y hM
      simp only [truncE, exprWork, Expr.eval, Env.get, cap] at h1 ⊢; omega
  | kemKeyGen =>
      have h1 := hTk 1568 y.1 hM.1; have h2 := hTk 3168 y.2 hM.2
      simp only [truncE, exprWork, Expr.eval, Env.get, cap] at h1 h2 ⊢; omega
  | kemEncaps =>
      cases y with
      | none => simp only [truncE, exprWork, Expr.eval, Env.get, Option.elim]; omega
      | some v =>
          have h1 := hTk 32 v.1 (hM v rfl).1; have h2 := hTk 1568 v.2 (hM v rfl).2
          simp only [truncE, exprWork, Expr.eval, Env.get, Option.elim, cap] at h1 h2 ⊢; omega
  | kemDecaps =>
      cases y with
      | none => simp only [truncE, exprWork, Expr.eval, Env.get, Option.elim]; omega
      | some v =>
          have h1 := hTk 32 v (hM v rfl)
          simp only [truncE, exprWork, Expr.eval, Env.get, Option.elim, cap] at h1 ⊢; omega
  | hkdfDerive96 _ =>
      have h1 := hTk 32 y.1 hM.1; have h2 := hTk 32 y.2.1 hM.2.1; have h3 := hTk 32 y.2.2 hM.2.2
      simp only [truncE, exprWork, Expr.eval, Env.get, cap] at h1 h2 h3 ⊢; omega

private theorem dynX_canonAuTruncQuery_dom (W : CanonWidths) {w : ℕ} (hw64 : 64 ≤ w)
    (hw192 : w ≤ 192) {Γ} (g : SdI.Tag) (hg : AuthSigDdhTagInRange W g)
    (e : AtExpr Γ (SdI.dom g)) (ρ : Env Γ) :
    dynX pqSigDdhRawAns (pqSigDdhRawSiteD w) (canonAuTruncQuery W g e) ρ ≤
      exprWork (SdOpX w) e ρ + pqSigDdhBitsQPlus w g (e.eval ρ) := by
  have hCs : ∀ {α : Type} {S : Set α} {f : α → ℕ} {B : ℕ},
      (∀ x ∈ S, f x ≤ B) → sSup (f '' S) ≤ B := fun {α S f B} h => by
    by_cases hne : (f '' S).Nonempty
    · exact csSup_le hne fun _ ⟨x, hx, hEq⟩ => hEq ▸ h x hx
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _
  have hLit32 : SdOpX w (.pbytesLit 32 []) () ≤ 46818 := by
    have h := pqAuthEMF_opTableOKSize_opB w hw64 (.pbytesLit 32 []) rfl ()
    have hc : pqAtomicOps.cost (.pbytesLit 32 []) = 32 := rfl
    have hs : pqSz w (.pbytesLit 32 []) () = 2 := rfl
    rw [hc, hs] at h; exact h.trans (by decide)
  have hLen32 : ∀ (bs : Bytes), SdOpX w (.pbytesLen 32) bs = 13 := fun _ => rfl
  have hwAead : ∀ {a m a' m' : ℕ+} (ha : a ≤ a') (hm : m ≤ m')
      (e' : AtExpr Γ (.prod msgKeysT (.prod (PBT a) (PBT m)))),
      exprWork (SdOpX w) (widenAeadDom a m a' m' e') ρ ≤ exprWork (SdOpX w) e' ρ + 12 := fun ha hm e' => by
    unfold widenAeadDom; split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact Nat.le_add_right _ 12
    · dsimp only [exprWork]
      have h1 := widenPBE_work (w := w) ha (.fst (.snd (.var .zero))) (.cons (e'.eval ρ) ρ)
      have h2 := widenPBE_work (w := w) hm (.snd (.snd (.var .zero))) (.cons (e'.eval ρ) ρ)
      dsimp only [exprWork] at h1 h2; omega
  have hZeroAnd : ∀ {t0 : SdT} (x0 : t0.denote) (ok : Bool) (S : Set Bool),
      sSup ((fun y0 => exprWork (SdOpX w) (.and .v1 .v0) (.cons y0 (.cons ok (.cons x0 ρ)))) '' S) ≤ 0 :=
    fun _ _ _ => hCs fun _ _ => by change 0 + 0 ≤ 0; omega
  rcases g with (pt | fm) | (m | ⟨⟩)
  · have hPtagPost : ∀ {pt : PTag} (e' : AtExpr Γ (SdI.dom (.inl (.inl pt)))) (_hnc : pt ≠ .isCanonical),
        sSup ((fun x => exprWork (SdOpX w) (truncE (AuthPTag.cod (.inl pt)) (.var .zero)) (.cons x ρ)) ''
            gsupp SdI pqSigDdhRawAns (wireEval (.query (I := SdI) (.inl (.inl pt)) e') ρ)) ≤
          15 * auPTagCapG authAnsCap (.inl pt) + 380 := fun {pt} e' hnc =>
      hCs fun y hy => truncE_work_ptag (w := w) pt hnc ρ y (e'.eval ρ)
        (gsupp_query_sigDdh_subset pqSigDdhRawAns (.inl (.inl pt)) _ hy)
    have hwSig : ∀ {m : ℕ+} (hm : m ≤ W.sig) (e' : AtExpr Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))),
        exprWork (SdOpX w) (widenSigDom m W.sig e') ρ ≤ exprWork (SdOpX w) e' ρ + 6 := fun hm e' => by
      unfold widenSigDom; split_ifs with h
      · subst h; exact Nat.le_add_right _ 6
      · dsimp only [exprWork]
        have h1 := widenPBE_work (w := w) hm (.fst (.snd (.var .zero))) (.cons (e'.eval ρ) ρ)
        dsimp only [exprWork] at h1; omega
    cases pt with
    | isCanonical =>
        dsimp only [canonAuTruncQuery, dynX, pqSigDdhRawSiteD, pqSigDdhBitsQPlus]
        refine Nat.add_le_add_left (hCs fun x hx => ?_) _
        cases mem_gsupp_pure hx
        change (0 + SdOpX w (.pbytesLen 32) (e.eval ρ) + 0) + _ ≤ _; rw [hLen32]
        refine (Nat.add_le_add_left (hCs fun ok hok => ?_) 13).trans (by decide : 13 + 79987 ≤ 80000)
        have hokEq : ok = decide ((e.eval ρ : Bytes).length = 32) := mem_gsupp_pure hok
        have h2 : (BitCodec.encode (2 : ℕ)).length ≤ 12 := (encode_nat_len_le 2).trans (by decide)
        have hew : exprWork (SdOpX w) (.ite .v0 .v1 (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit))
            (.cons ok (.cons (e.eval ρ) ρ)) ≤ 46818 := by
          change 0 + max 0 (0 + SdOpX w (.pbytesLit 32 []) ()) ≤ 46818; omega
        have hqLen : ∀ (bs : Bytes), (BitCodec.encode (SdBr.toQ (.inl (.inl .isCanonical)) bs)).length ≤
            9 * bs.length + 14 := fun bs => by
          change (false :: (BitCodec.encode (2 : ℕ) ++ BitCodec.encode bs)).length ≤ _
          simp only [List.length_cons, List.length_append, encode_bytes_len]; omega
        by_cases h32 : (e.eval ρ : Bytes).length = 32
        · have hokT : ok = true := hokEq.trans (decide_eq_true h32); subst hokT
          have := hqLen (e.eval ρ)
          have hq : pqSigDdhBitsQ w (.inl (.inl .isCanonical)) (e.eval ρ) ≤ 30000 := by
            dsimp only [pqSigDdhBitsQ, auAuthSigDdhCapG, auPTagCapG]; omega
          exact (Nat.add_le_add (Nat.add_le_add hew hq) (hZeroAnd _ _ _)).trans (by omega)
        · have hokF : ok = false := hokEq.trans (decide_eq_false h32); subst hokF
          have := hqLen []
          have hq : pqSigDdhBitsQ w (.inl (.inl .isCanonical)) [] ≤ 16000 := by
            dsimp only [pqSigDdhBitsQ, auAuthSigDdhCapG, auPTagCapG, List.length_nil] at this ⊢; omega
          exact (Nat.add_le_add (Nat.add_le_add hew hq) (hZeroAnd _ _ _)).trans (by omega)
    | x25519 | x25519Base | pow8 | sigPkGen | kemKeyGen | kemEncaps | kemDecaps =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, truncQ, canonAuthSigDdhQuery,
          canonAuthPTagQuery, dynX, pqSigDdhRawSiteD, pqSigDdhBitsQPlus]
        have hpost := hPtagPost e (by nofun); omega
    | sigSign m =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, truncQ, canonAuthSigDdhQuery,
          canonAuthPTagQuery, dynX, pqSigDdhRawSiteD, pqSigDdhBitsQPlus]
        have hd := canonSigDdh_dom_val W (.inl (.inl (.sigSign m))) hg e ρ; dsimp only at hd
        have hw := hwSig hg e; have hpost := hPtagPost (pt := .sigSign W.sig) (widenSigDom m W.sig e) (by nofun)
        have hqEq : pqSigDdhBitsQ w (.inl (.inl (.sigSign W.sig))) ((widenSigDom m W.sig e).eval ρ) =
            pqSigDdhBitsQ w (.inl (.inl (.sigSign m))) (e.eval ρ) := by rw [hd]; rfl
        rw [hqEq]; dsimp only [auPTagCapG, AuthPTag.cod, PTag.cod] at hpost ⊢; omega
    | sigVerify m =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, truncQ, canonAuthSigDdhQuery,
          canonAuthPTagQuery, dynX, pqSigDdhRawSiteD, pqSigDdhBitsQPlus]
        have hd := canonSigDdh_dom_val W (.inl (.inl (.sigVerify m))) hg e ρ; dsimp only at hd
        have hw := hwSig hg e; have hpost := hPtagPost (pt := .sigVerify W.sig) (widenSigDom m W.sig e) (by nofun)
        have hqEq : pqSigDdhBitsQ w (.inl (.inl (.sigVerify W.sig))) ((widenSigDom m W.sig e).eval ρ) =
            pqSigDdhBitsQ w (.inl (.inl (.sigVerify m))) (e.eval ρ) := by rw [hd]; rfl
        rw [hqEq]; dsimp only [auPTagCapG, AuthPTag.cod, PTag.cod] at hpost ⊢; omega
    | hkdfDerive96 m =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, truncQ, canonAuthSigDdhQuery,
          canonAuthPTagQuery, dynX, pqSigDdhRawSiteD, pqSigDdhBitsQPlus]
        have hw := widenPBE_work (w := w) hg e ρ
        have hpost := hPtagPost (pt := .hkdfDerive96 W.hkdf) (widenPBE m W.hkdf e) (by nofun)
        have hqEq : pqSigDdhBitsQ w (.inl (.inl (.hkdfDerive96 W.hkdf))) ((widenPBE m W.hkdf e).eval ρ) =
            pqSigDdhBitsQ w (.inl (.inl (.hkdfDerive96 m))) (e.eval ρ) := by rw [widenPBE_eval hg]; rfl
        rw [hqEq]; dsimp only [auPTagCapG, AuthPTag.cod, PTag.cod] at hpost ⊢; omega
  · cases fm with
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery,
          pqSigDdhBitsQPlus, dynX, pqSigDdhRawSiteD]; omega
    | deriveMsgKeys s =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery,
          pqSigDdhBitsQPlus, dynX, pqSigDdhRawSiteD]
        have hd := canonSigDdh_dom_val W (.inl (.inr (.deriveMsgKeys s))) hg e ρ; dsimp only at hd
        have hw : exprWork (SdOpX w) (widenDmkDom s W.dmk e) ρ ≤ exprWork (SdOpX w) e ρ + 6 := by
          unfold widenDmkDom; split_ifs with h
          · subst h; exact Nat.le_add_right _ 6
          · simp only [exprWork, Expr.eval, Env.get]; rcases (e.eval ρ).2 with _ | bs
            · dsimp only [Option.elim]; omega
            · dsimp only [Option.elim]
              have h1 := widenPBE_work (w := w) hg (.var .zero) (.cons (t := PBT s) bs (.cons (e.eval ρ) ρ))
              dsimp only [exprWork] at h1; omega
        have hqEq : pqSigDdhBitsQ w (.inl (.inr (.deriveMsgKeys W.dmk))) ((widenDmkDom s W.dmk e).eval ρ) =
            pqSigDdhBitsQ w (.inl (.inr (.deriveMsgKeys s))) (e.eval ρ) := by rw [hd]; rfl
        rw [hqEq]; omega
    | spqrInitSend p c =>
        have hqEq : pqSigDdhBitsQ w (.inl (.inr (.spqrInitSend W.spqrP W.spqrC))) (e.eval ρ) =
            pqSigDdhBitsQ w (.inl (.inr (.spqrInitSend p c))) (e.eval ρ) := rfl
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery, pqSigDdhBitsQPlus]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; dsimp only [dynX, pqSigDdhRawSiteD]; omega
        · dsimp only [dynX, pqSigDdhRawSiteD]; rw [hqEq]
          refine (Nat.add_le_add_left (hCs fun z _ => by
            rcases z with _ | ⟨a, b, d⟩; · change 0 + 0 ≤ 12; omega
            · let T := Ty.prod (PBT W.spqrP) (.prod (.opt (PBT 32)) (PBT W.spqrC))
              have h1 := widenPBE_work (w := w) hg.1 (.fst (.var .zero)) (.cons (t := T) (a, b, d) (.cons (t := .opt T) (some (a, b, d)) ρ))
              have h2 := widenPBE_work (w := w) hg.2 (.snd (.snd (.var .zero))) (.cons (t := T) (a, b, d) (.cons (t := .opt T) (some (a, b, d)) ρ))
              dsimp only [exprWork] at h1 h2; simp only [exprWork, Expr.eval, Env.get, Option.elim]; omega) _).trans (by omega)
    | spqrInitRecv p c =>
        have hd := canonSigDdh_dom_val W (.inl (.inr (.spqrInitRecv p c))) hg e ρ; dsimp only at hd
        have hw : exprWork (SdOpX w) (widenSpqrRecvDom c W.spqrRecvC e) ρ ≤ exprWork (SdOpX w) e ρ + 6 := by
          unfold widenSpqrRecvDom; split_ifs with h
          · subst h; exact Nat.le_add_right _ 6
          · dsimp only [exprWork]; have h1 := widenPBE_work (w := w) hg.2 (.snd (.var .zero)) (.cons (e.eval ρ) ρ)
            dsimp only [exprWork] at h1; omega
        have hqEq : pqSigDdhBitsQ w (.inl (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) ((widenSpqrRecvDom c W.spqrRecvC e).eval ρ) =
            pqSigDdhBitsQ w (.inl (.inr (.spqrInitRecv p c))) (e.eval ρ) := by rw [hd]; rfl
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery, pqSigDdhBitsQPlus]
        split_ifs with hp
        · subst hp; dsimp only [dynX, pqSigDdhRawSiteD]; rw [hqEq]; omega
        · dsimp only [dynX, pqSigDdhRawSiteD]; rw [hqEq]
          refine (Nat.add_le_add_left (hCs fun z _ => by
            rcases z with _ | ⟨a, b⟩; · change 0 + 0 ≤ 6; omega
            · let T := Ty.prod (PBT W.spqrP) (.opt (PBT 32))
              have h1 := widenPBE_work (w := w) hg.1 (.fst (.var .zero)) (.cons (t := T) (a, b) (.cons (t := .opt T) (some (a, b)) ρ))
              dsimp only [exprWork] at h1; simp only [exprWork, Expr.eval, Env.get, Option.elim]; omega) _).trans (by omega)
    | aeadEnc a m c =>
        have hd := canonSigDdh_dom_val W (.inl (.inr (.aeadEnc a m c))) hg e ρ; dsimp only at hd
        have hw := hwAead hg.1 hg.2.1 e
        have hqEq : pqSigDdhBitsQ w (.inl (.inr (.aeadEnc W.encA W.encM W.encC))) ((widenAeadDom a m W.encA W.encM e).eval ρ) =
            pqSigDdhBitsQ w (.inl (.inr (.aeadEnc a m c))) (e.eval ρ) := by rw [hd]; rfl
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery, pqSigDdhBitsQPlus]
        split_ifs with hc
        · subst hc; dsimp only [dynX, pqSigDdhRawSiteD]; rw [hqEq]; omega
        · dsimp only [dynX, pqSigDdhRawSiteD]; rw [hqEq]
          refine (Nat.add_le_add_left (hCs fun z _ => by
            have h1 := widenPBE_work (w := w) hg.2.2 (.var .zero) (.cons (t := PBT W.encC) z ρ)
            dsimp only [exprWork] at h1; omega) _).trans (by omega)
    | aeadDec a c m =>
        have hd := canonSigDdh_dom_val W (.inl (.inr (.aeadDec a c m))) hg e ρ; dsimp only at hd
        have hw := hwAead hg.1 hg.2.1 e
        have hqEq : pqSigDdhBitsQ w (.inl (.inr (.aeadDec W.decA W.decC W.decM))) ((widenAeadDom a c W.decA W.decC e).eval ρ) =
            pqSigDdhBitsQ w (.inl (.inr (.aeadDec a c m))) (e.eval ρ) := by rw [hd]; rfl
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery, pqSigDdhBitsQPlus]
        split_ifs with hm
        · subst hm; dsimp only [dynX, pqSigDdhRawSiteD]; rw [hqEq]; omega
        · dsimp only [dynX, pqSigDdhRawSiteD]; rw [hqEq]
          refine (Nat.add_le_add_left (hCs fun z _ => by
            rcases z with _ | pt; · change 0 + 0 ≤ 6; omega
            · have h1 := widenPBE_work (w := w) hg.2.2 (.var .zero) (.cons (t := PBT W.decM) pt (.cons (t := .opt (PBT W.decM)) (some pt) ρ))
              dsimp only [exprWork] at h1; simp only [exprWork, Expr.eval, Env.get, Option.elim]; omega) _).trans (by omega)
  · dsimp only [canonAuTruncQuery, canonKiTruncQuery, truncQ, canonAuthSigDdhQuery, dynX,
      pqSigDdhRawSiteD, pqSigDdhBitsQPlus]
    have hw := widenPBE_work (w := w) hg (e : AtExpr Γ (PBT m)) ρ
    have hqEq : pqSigDdhBitsQ w (.inr (.inl W.sig)) ((widenPBE m W.sig (e : AtExpr Γ (PBT m))).eval ρ) =
        pqSigDdhBitsQ w (.inr (.inl m)) (e.eval ρ) := by rw [widenPBE_eval hg (e : AtExpr Γ (PBT m)) ρ]; rfl
    have hpost : sSup ((fun y => exprWork (SdOpX w) (truncE (PB 64) (.var .zero)) (.cons y ρ)) ''
        gsupp SdI pqSigDdhRawAns (wireEval (.query (I := SdI) (.inr (.inl W.sig))
          (widenPBE m W.sig (e : AtExpr Γ (PBT m)))) ρ)) ≤ 15 * 2 ^ 17 + 380 :=
      hCs fun y hy => by
        have hM : y.length ≤ 2 ^ 17 / 9 := maxLeafLen_of_layNoNat (SdBr.codLay (.inr (.inl W.sig))) rfl y
          (gsupp_query_sigDdh_subset pqSigDdhRawAns (.inr (.inl W.sig)) _ hy)
        have heq : SdOpX w (.pbytesTakeK 64 64) y = 38 * y.length + 66 := pqEMF_opX_pbytesTakeK w 64 64 y
        change 0 + SdOpX w (.pbytesTakeK 64 64) y ≤ _; omega
    exact (Nat.add_le_add (Nat.add_le_add hw (le_of_eq hqEq)) hpost).trans
      (show exprWork (SdOpX w) (e : AtExpr Γ (PBT m)) ρ + 6 +
            pqSigDdhBitsQ w (.inr (.inl m)) (e.eval ρ) + (15 * 2 ^ 17 + 380) ≤
          exprWork (SdOpX w) (e : AtExpr Γ (PBT m)) ρ +
            (pqSigDdhBitsQ w (.inr (.inl m)) (e.eval ρ) + 15 * 2 ^ 17 + 400) by omega)
  · dsimp only [canonAuTruncQuery, dynX, pqSigDdhRawSiteD, pqSigDdhBitsQPlus]; set xv := e.eval ρ
    refine Nat.add_le_add_left (hCs fun x hx => ?_) _; cases mem_gsupp_pure hx
    change (0 + SdOpX w (.pbytesLen 32) xv.1 + 0 + (0 + SdOpX w (.pbytesLen 32) xv.2.1 + 0)) + _ ≤ _
    rw [hLen32, hLen32]
    refine (Nat.add_le_add_left (hCs fun ok hok => ?_) 26).trans
      (by omega : 26 + (441 * xv.2.2.length + 149974) ≤ 441 * xv.2.2.length + 150000)
    have hokEq : ok = (decide (xv.1.length = 32) && decide (xv.2.1.length = 32)) := mem_gsupp_pure hok
    have hew : exprWork (SdOpX w) (.ite .v0 .v1 (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit)
        (.pair (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit) (.snd (.snd .v1)))))
        (.cons ok (.cons (e.eval ρ) ρ)) ≤ 93636 := by
      change 0 + max 0 ((0 + SdOpX w (.pbytesLit 32 []) ()) + ((0 + SdOpX w (.pbytesLit 32 []) ()) + 0)) ≤ 93636; omega
    have hqBound : ∀ a b : Bytes, pqSigDdhBitsQ w (.inr (.inr ())) (a, b, xv.2.2) ≤
        441 * (a.length + b.length + xv.2.2.length) + 16000 := fun a b => by
      dsimp only [pqSigDdhBitsQ, auAuthSigDdhCapG]
      have htoQ := toQ_ddh_encode_len a b xv.2.2
      change 49 * (BitCodec.encode (pqAuthSigDdhToQ (.inr (.inr ())) (a, b, xv.2.2))).length + 68 * 8 + w + 14306 ≤ _
      rw [htoQ]; omega
    by_cases h32 : xv.1.length = 32 ∧ xv.2.1.length = 32
    · have hokT : ok = true := by rw [hokEq]; simp [h32.1, h32.2]
      subst hokT; have hq : pqSigDdhBitsQ w (.inr (.inr ())) xv ≤ 441 * xv.2.2.length + 45000 := by
        have := hqBound xv.1 xv.2.1; rw [h32.1, h32.2] at this
        change pqSigDdhBitsQ w (.inr (.inr ())) (xv.1, xv.2.1, xv.2.2) ≤ _; omega
      exact (Nat.add_le_add (Nat.add_le_add hew hq) (hZeroAnd _ _ _)).trans (by omega)
    · have hokF : ok = false := by
        rw [hokEq]; by_cases h1 : xv.1.length = 32
        · rw [decide_eq_false (fun h2 => h32 ⟨h1, h2⟩), Bool.and_false]
        · rw [decide_eq_false h1]; rfl
      subst hokF; have hq := hqBound [] []; simp only [List.length_nil, Nat.zero_add] at hq
      exact (Nat.add_le_add (Nat.add_le_add hew hq) (hZeroAnd _ _ _)).trans (by omega)

private theorem dynX_canonAuTruncC_dom (W : CanonWidths) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    ∀ {Γ t} (c : SdComp Γ t),
      QueriesIn (AuthSigDdhTagInRange W) c → ∀ (ρ : Env Γ),
      dynX pqSigDdhRawAns (pqSigDdhRawSiteD w) (canonAuTruncC W c) ρ ≤
        dynX SdTrA (pqSigDdhRawSiteDPlus w) c ρ := by
  have hSup : ∀ {S₁ S₂ : Set ℕ}, (∀ a ∈ S₁, ∃ b ∈ S₂, a ≤ b) → S₂.Finite → sSup S₁ ≤ sSup S₂ := by
    intro S₁ S₂ hle hF'
    by_cases hne : S₁.Nonempty
    · exact csSup_le hne fun a ha => by
        obtain ⟨b, hb, hab⟩ := hle a ha; exact hab.trans (le_csSup hF'.bddAbove hb)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le _
  have hfin : GsuppFiniteAll SdI SdTrA :=
    gsuppFiniteAll_pqSigDdhTruncAns
  intro Γ t c; induction c with
  | ret _ | sample _ _ => intro _ _; rfl
  | query g e => intro hg ρ; exact dynX_canonAuTruncQuery_dom W hw64 hw192 g hg e ρ
  | bind c _ ihc ihk =>
      intro h ρ; dsimp only [canonAuTruncC, mapQueryComp, dynX]
      refine Nat.add_le_add (ihc h.1 ρ) (hSup ?_ ((hfin (wireEval c ρ)).image _))
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, gsupp_canonAuTruncC_dom W c h.1 ρ hx, rfl⟩, ihk h.2 (.cons x ρ)⟩
  | ite _ _ _ ihc ihd =>
      intro h ρ; dsimp only [canonAuTruncC, mapQueryComp, dynX]
      split_ifs <;> [exact Nat.add_le_add_left (ihc h.1 ρ) _; exact Nat.add_le_add_left (ihd h.2 ρ) _]
  | caseOpt e _ _ ihn ihs =>
      intro h ρ; dsimp only [canonAuTruncC, mapQueryComp, dynX]
      cases e.eval ρ <;> [exact Nat.add_le_add_left (ihn h.1 ρ) _; exact Nat.add_le_add_left (ihs h.2 (.cons _ ρ)) _]
  | caseSum e _ _ ihl ihr =>
      intro h ρ; dsimp only [canonAuTruncC, mapQueryComp, dynX]
      cases e.eval ρ <;> [exact Nat.add_le_add_left (ihl h.1 (.cons _ ρ)) _; exact Nat.add_le_add_left (ihr h.2 (.cons _ ρ)) _]
  | iter n e bd ihb =>
      intro h ρ; dsimp only [canonAuTruncC, mapQueryComp, dynX]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left n (hSup ?_ ?_)) _
      · rintro _ ⟨k, hk, a, ha, rfl⟩
        exact ⟨_, ⟨k, hk, a, gsupp_canonAuTruncC_dom W (.iter k e bd) h ρ ha, rfl⟩, ihb h (.cons a ρ)⟩
      · exact ((Set.finite_Iio n).biUnion fun k _ =>
          (hfin (iterM (fun a => wireEval bd (.cons a ρ)) k (e.eval ρ))).image _).subset
          fun _ ⟨k, hk, a, ha, hEq⟩ => Set.mem_biUnion (x := k) hk ⟨a, ha, hEq.symm⟩
  | findM K l _ ihp | anyM K l _ ihp | mapM K l _ ihp =>
      intro h ρ; dsimp only [canonAuTruncC, mapQueryComp, dynX]
      exact Nat.add_le_add_left (loopX_mono K
        (l.eval ρ) _ _ fun x _ => ihp h (.cons x ρ)) _
  | consumeFirstM K l _ _ ihp =>
      intro h ρ; dsimp only [canonAuTruncC, mapQueryComp, dynX]
      exact Nat.add_le_add_left (loopX_mono K
        (l.eval ρ) _ _ fun x _ => Nat.add_le_add_right (ihp h (.cons x ρ)) _) _
  | foldM K l z f ihf =>
      intro h ρ; dsimp only [canonAuTruncC, mapQueryComp, dynX]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left K (hSup ?_ ?_)) _
      · rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
        exact ⟨_, ⟨k, hk, x, hx, acc,
          gsupp_foldML_canonAuTruncC W _ _ (gsupp_canonAuTruncC_dom W) k l z f h ρ hacc, rfl⟩,
          ihf h (.cons x (.cons acc ρ))⟩
      · exact ((Set.finite_Iio K).biUnion fun k _ =>
          (List.finite_toSet ((l.eval ρ).take K)).biUnion fun x _ =>
            (hfin (foldML (fun a b => wireEval f (.cons a (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k))).image _).subset
          fun _ ⟨k, hk, x, hx, acc, hacc, hEq⟩ =>
            Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, hacc, hEq.symm⟩)

/-- Transport worst-case `CompOkAt` across `canonAuTruncC tightWidths` + `reSampC`. -/
theorem compOkAt_canonAuTruncC_reSamp_dom {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ t} (c : SdComp Γ t)
    (hIn : QueriesIn (AuthSigDdhTagInRange tightWidths) c)
    (hOps : CompOps (fun o => pqAuthMFOpB o = true)
      (reSampC (pqBaseSampFn w (pos64 hw64)) (canonAuTruncC tightWidths c)))
    {ρ : Env Γ} (hEnv : EfW w ρ) {P : t.denote → Prop} {cap : ℕ}
    (hc : CompOkAt SdI w SdTrA
      (fun g x => SdDom17 g x ∧ SigDdhDomSmall g x)
      (pqSigDdhRawSiteDPlus w) c ρ P cap) :
    let hw0 := pos64 hw64
    let cm := reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)
    compFitsW w sEnc (SdReS w hw0) cm ρ ∧
    (∀ y ∈ gsupp (kiSdJ w hw0) (SdReS w hw0) (wireEval cm ρ), P y) ∧
    compQFit (I := kiSdJ w hw0) (SdReS w hw0)
      (SdDom17) cm ρ ∧
    exactX (SdReS w hw0) (pqAuthEMF w) (SdEC w hw0) cm ρ ≤
      cap := by
  have hw0 := pos64 hw64
  let f : SampFn SdI := pqBaseSampFn w hw0
  have hSub : SampSuppSub f := fun s x y hy => (pqBaseSampFn_support_eq w hw0 s x) ▸ hy
  have hFits0 := compFitsW_canonAuTruncC_dom tightWidths hw64 hw192 c hIn ρ hEnv hc.1
    (compQFit_mono_I (fun _ _ h => h.2) c ρ hc.2.2.1)
  have hQ0 := compQFit_canonAuTruncC tightWidths pqSigDdhRawAns SdTrA
    (SdDom17) (gsupp_canonAuTruncC_dom tightWidths)
    (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial)
    (fun t x h => by rcases t with pt | fm <;> [cases pt <;> exact h; cases fm <;> exact h])
    c hIn ρ (compQFit_mono_I (fun _ _ h => h.1) c ρ hc.2.2.1)
  have hFitsR : compFitsW w sEnc (SdReS w hw0) (reSampC f (canonAuTruncC tightWidths c)) ρ :=
    compFitsW_reSampC_of f hSub
      pqSigDdhRawAns (canonAuTruncC tightWidths c) ρ hFits0
  refine ⟨hFitsR, ?_, ?_, ?_⟩
  · intro y hy
    exact hc.2.1 y (gsupp_canonAuTruncC_dom tightWidths c hIn ρ
      (gsupp_reSampC_subset f hSub pqSigDdhRawAns _ ρ y hy))
  · exact compQFit_reSampC_of f hSub pqSigDdhRawAns (SdDom17)
      (canonAuTruncC tightWidths c) ρ hQ0
  · calc exactX (SdReS w hw0) (pqAuthEMF w) (SdEC w hw0)
            (reSampC f (canonAuTruncC tightWidths c)) ρ
        ≤ dynX (SdReS w hw0) (pqSigDdhSiteD w hw0)
            (reSampC f (canonAuTruncC tightWidths c)) ρ := sigDdh_exactX_le_dynX hw0 _ hOps ρ
      _ = dynX pqSigDdhRawAns (pqSigDdhRawSiteD w) (canonAuTruncC tightWidths c) ρ :=
          dynX_reSampC_sigDdh_eq hw0 _ ρ
      _ ≤ dynX SdTrA (pqSigDdhRawSiteDPlus w) c ρ :=
          dynX_canonAuTruncC_dom tightWidths hw64 hw192 c hIn ρ
      _ ≤ cap := hc.2.2.2

/-- Transport short-answer `compQFit` across `canonAuTruncC tightWidths` + `reSampC`. -/
theorem compQFit_canonAuTruncC_reSamp_short {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : SdComp Γ t)
    (hIn : QueriesIn (AuthSigDdhTagInRange tightWidths) c) {ρ : Env Γ}
    (hq : compQFit SdShTr SigDdhDomQ c ρ) :
    compQFit (I := kiSdJ w hw0) (SdShReS w hw0) SigDdhDomQ
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)) ρ := by
  let f : SampFn SdI := pqBaseSampFn w hw0
  have hSub : SampSuppSub f := fun s x y hy => (pqBaseSampFn_support_eq w hw0 s x) ▸ hy
  have hQ0 := compQFit_canonAuTruncC tightWidths pqSigDdhShortRawAns SdShTr
    SigDdhDomQ (gsupp_canonAuTruncC_short tightWidths)
    (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial)
    (fun t x h => by rcases t with pt | fm <;> [cases pt <;> exact h; cases fm <;> exact h])
    c hIn ρ hq
  have hEq : SdShReS w hw0 = (pqSigDdhShortRawAns : AnsPred (kiSdJ w hw0)) := by
    funext g x y
    let _ := (kiSdWS w hw0).domCodec; let _ := (kiSdWS w hw0).pairCodec
    dsimp only [SdShReS, pqSigDdhShortReSampAns, pqSigDdhShortRawAns, pqSigDdhReSampAns, pqSigDdhRawAns]
    have hS : ShortAnsAt (wireSpec (kiSdJ w hw0)) (pqChalAnsBudget ∘ (kiSdWS w hw0).wireIso.toQ) ⟨g, x⟩ y ↔
        ShortAnsAt (ChSpec) pqChalAnsBudget
          (SdBr.toQ g x) (SdBr.ansFwd g x y) := by
      have h := shortAnsAt_wireIso_iff (kiSdWS w hw0).wireIso pqChalAnsBudget ⟨g, x⟩
        ((pqAuthSigDdhWireSecW tightWidths).ansFwd g x y)
      have hback : (kiSdWS w hw0).wireIso.ansBack ⟨g, x⟩
          ((pqAuthSigDdhWireSecW tightWidths).ansFwd g x y) = y := by
        rcases g with (pt | fm) | (m | ⟨⟩)
        · cases pt <;> rfl
        · cases fm with
          | rootCreateChain | chainKdfSeed | chainKdfNext | aeadEnc _ _ _ | aeadDec _ _ _ => rfl
          | deriveMsgKeys _ => rfl
          | spqrInitSend _ _ => rcases y with _ | ⟨a, _ | b, c⟩ <;> rfl
          | spqrInitRecv _ _ => rcases y with _ | ⟨a, _ | b⟩ <;> rfl
        · rfl
        · rfl
      rw [hback] at h
      have htoQ : ShortAnsAt (ChSpec) pqChalAnsBudget
            ((kiSdWS w hw0).wireIso.toQ ⟨g, x⟩) ((pqAuthSigDdhWireSecW tightWidths).ansFwd g x y) ↔
          ShortAnsAt (ChSpec) pqChalAnsBudget
            (SdBr.toQ g x) (SdBr.ansFwd g x y) := by
        rcases g with t | (m | ⟨⟩) <;> exact Iff.rfl
      exact h.symm.trans htoQ
    exact propext (and_congr hS (by rw [nativeAnsAG_reSamp_eq]))
  rw [hEq]
  exact compQFit_reSampC_of f hSub pqSigDdhShortRawAns SigDdhDomQ _ ρ hQ0

/-- Transport honest `gsupp` postcondition across `canonAuTruncC tightWidths` + `reSampC`. -/
theorem gsupp_canonAuTruncC_reSamp_honest {w : ℕ} (hw0 : 0 < w) {Γ t}
    (c : SdComp Γ t)
    (hIn : QueriesIn (AuthSigDdhTagInRange tightWidths) c) {ρ : Env Γ} {P : t.denote → Prop}
    (hP : ∀ y ∈ gsupp SdI SdHonA (wireEval c ρ), P y) :
    ∀ y ∈ gsupp (kiSdJ w hw0) SdHonA
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c)) ρ), P y := by
  let f : SampFn SdI := pqBaseSampFn w hw0
  have hSub : SampSuppSub f := fun s x y hy => (pqBaseSampFn_support_eq w hw0 s x) ▸ hy
  intro y hy
  exact hP y (gsupp_canonAuTruncC_honest tightWidths c hIn ρ
    (gsupp_reSampC_subset f hSub SdHonA _ ρ y hy))

/-- Pointwise `CompOkAt` transport across `clampPhase1` on `PB 32` inputs (`sig`). -/
theorem compOkAt_clampPhase1_pb32 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I}
    (hOp : W.f = SdOpX w)
    {out : SdT} (c : Comp pqAtomicOps I [PB 32] out)
    (x : Bytes) (hx : x.length ≤ 2 ^ 20) {P : out.denote → Prop} {cap : ℕ}
    (hc : CompOkAt I w A Q W c (.cons (x.take 32) .nil) P cap) :
    CompOkAt I w A Q W (clampPhase1 c) (.cons x .nil) P (40000000 + cap) := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hEnv : EfW w (.cons (t := PB 32) x .nil) :=
    envFitsW_cons (pbytes_valFitsW hw64 (by omega)) trivial
  have hTkIo : Fits w (opFitsK * w *
      (pqAtomicOps.ioW (.pbytesTakeK 32 32) x + 1)) := by
    have hio : pqAtomicOps.ioW (.pbytesTakeK 32 32) x ≤ 2 ^ 20 := by
      dsimp only [pqAtomicOps, atomicPureOps, Ops.ioW,
        AtomicPureOp.dom, AtomicPureOp.cod,
        AtomicPureOp.eval, Ty.io, AtomicSort.io]
      rw [List.length_take]; omega
    unfold Fits opFitsK
    have h1 : 16 * w ≤ 16 * 192 := Nat.mul_le_mul_left 16 hw192
    have h2 := Nat.mul_le_mul h1 (Nat.add_le_add_right hio 1); omega
  have hE : EwF w (clampFixedE (PB 32) (.var .zero)) (.cons x .nil) :=
    ⟨trivial, pbytes_valFitsW hw64 (by change (x.take 32).length ≤ 2 ^ 26; rw [List.length_take]; omega),
      hTkIo⟩
  have hW : exprWork W.f (clampFixedE (PB 32) (.var .zero)) (.cons x .nil) ≤ 40000000 := by
    rw [hOp]; dsimp only [clampFixedE, exprWork, Expr.eval]
    change 0 + SdOpX w (.pbytesTakeK 32 32) x ≤ 40000000
    have h1 : SdOpX w (.pbytesTakeK 32 32) x = 38 * x.length + 66 :=
      pqEMF_opX_pbytesTakeK w 32 32 x
    rw [h1]; omega
  dsimp only [clampPhase1]
  refine compOkAt_bind hEnv (compOkAt_ret (cap := 40000000) hE (P := fun v => v = x.take 32) rfl hW) ?_
  intro v _ hv; subst hv
  exact compOkAt_compRename_eq renClamp1 rfl hc

private theorem cost_canonAuTruncQuery_58 {Γ} (g : SdI.Tag)
    (hg : gdh58InRangeB g = true) (e : AtExpr Γ (SdI.dom g)) :
    (canonAuTruncQuery tightWidths g e).cost ≤ 58 * (Comp.query g e).cost := by
  have ⟨hRB, hEB⟩ := Bool.and_eq_true_iff.mp hg
  have hR := sigDdhInRangeB_ok tightWidths g hRB
  have hb32 : bits 32 = 6 := by decide
  have hcLen : AtomicPureOp.cost 0 (.pbytesLen 32) ≤ 40 := by decide
  have hcLit : AtomicPureOp.cost 0 (.pbytesLit 32 []) ≤ 40 := by decide
  have hTW :
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  have hAeadCost : ∀ {a m a' m' : ℕ+} (ha : a ≤ a') (hm : m ≤ m')
      (e' : AtExpr Γ (.prod msgKeysT (.prod (PBT a) (PBT m)))),
      (widenAeadDom a m a' m' e').cost ≤ e'.cost + a'.val + m'.val + 26 := fun {a m a' m'} ha hm e' => by
    by_cases h : a = a' ∧ m = m'
    · obtain ⟨rfl, rfl⟩ := h; simp only [widenAeadDom, and_self, ↓reduceDIte]; omega
    · have h1 := cost_widenPBE_le_succ ha
        (.fst (.snd (.var .zero)) :
          AtExpr (.prod msgKeysT (.prod (PBT a) (PBT m)) :: Γ) (PBT a))
      have h2 := cost_widenPBE_le_succ hm
        (.snd (.snd (.var .zero)) :
          AtExpr (.prod msgKeysT (.prod (PBT a) (PBT m)) :: Γ) (PBT m))
      simp only [widenAeadDom, h, ↓reduceDIte, Expr.cost] at h1 h2 ⊢; omega
  rcases g with (pt | fm) | (m | ⟨⟩)
  · by_cases hcan : pt = .isCanonical
    · subst hcan; have hq1 : AuthPTag.qCost (.inl .isCanonical) = 33 := rfl
      dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
        pqAtomicOps, atomicPureOps]
      rw [hq1, hb32]; omega
    · have hEq : canonAuTruncQuery tightWidths (.inl (.inl pt)) e =
          canonKiTruncQuery tightWidths (.inl (.inl pt)) e := by
        cases pt <;> first | exact absurd rfl hcan | rfl
      rw [hEq]; exact cost_canonKiTruncQuery_ki (.inl (.inl pt)) hR e
  · dsimp only [AuthSigDdhTagInRange, AuthPTagInRange] at hR
    dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
    cases fm with
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
        exact Nat.le_mul_of_pos_left _ (by decide)
    | deriveMsgKeys s =>
        dsimp only [Comp.cost]; by_cases h : s = tightWidths.dmk
        · subst h; simp only [widenDmkDom, ↓reduceDIte]; omega
        · have hw := cost_widenPBE_le_succ hR
            (.var .zero : AtExpr (PBT s :: .prod (PBT 32) (.opt (PBT s)) :: Γ) (PBT s))
          have hs1 : 1 ≤ s.val := s.pos
          simp only [widenDmkDom, h, ↓reduceDIte, Expr.cost, AuthPTag.qCost,
            FirstMsgPTag.qCost] at hw ⊢; omega
    | spqrInitSend p c =>
        by_cases h : p = tightWidths.spqrP ∧ c = tightWidths.spqrC
        · obtain ⟨rfl, rfl⟩ := h; simp only [and_self, ↓reduceDIte]; omega
        · let innerT := Ty.prod (PBT tightWidths.spqrP) (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC))
          have h1 := cost_widenPBE_le_succ hR.1 (.fst (.var .zero) : AtExpr (innerT :: .opt innerT :: Γ) _)
          have h2 := cost_widenPBE_le_succ hR.2 (.snd (.snd (.var .zero)) : AtExpr (innerT :: .opt innerT :: Γ) _)
          have hp1 : 1 ≤ p.val := p.pos; have hc1 : 1 ≤ c.val := c.pos
          simp only [h, ↓reduceDIte, Comp.cost, Expr.cost, AuthPTag.qCost,
            FirstMsgPTag.qCost] at h1 h2 ⊢; omega
    | spqrInitRecv p c =>
        have hc8 : c.val = 8192 := by simpa [gdh58ExtraB] using hEB
        have hd : (widenSpqrRecvDom c tightWidths.spqrRecvC e).cost ≤ e.cost + 8210 := by
          by_cases h : c = tightWidths.spqrRecvC
          · subst h; simp only [widenSpqrRecvDom, ↓reduceDIte]; omega
          · have h1 := cost_widenPBE_le_succ hR.2 (.snd (.var .zero) : AtExpr ((.prod (PBT 32) (PBT c)) :: Γ) _)
            simp only [widenSpqrRecvDom, h, ↓reduceDIte, Expr.cost] at h1 ⊢; omega
        by_cases hp : p = tightWidths.spqrP
        · subst hp; simp only [↓reduceDIte, Comp.cost, AuthPTag.qCost,
            FirstMsgPTag.qCost]; omega
        · let innerT := Ty.prod (PBT tightWidths.spqrP) (.opt (PBT 32))
          have h1 := cost_widenPBE_le_succ hR.1 (.fst (.var .zero) : AtExpr (innerT :: .opt innerT :: Γ) _)
          simp only [hp, ↓reduceDIte, Comp.cost, Expr.cost, AuthPTag.qCost,
            FirstMsgPTag.qCost] at h1 ⊢; omega
    | aeadEnc a m c =>
        have ha1 : 1 ≤ a.val := a.pos; have hm1 : 1 ≤ m.val := m.pos; have hd := hAeadCost hR.1 hR.2.1 e
        by_cases hc : c = tightWidths.encC
        · subst hc; simp only [↓reduceDIte, Comp.cost, AuthPTag.qCost, FirstMsgPTag.qCost]; omega
        · have h1 := cost_widenPBE_le_succ hR.2.2 (.var .zero : AtExpr (PBT tightWidths.encC :: Γ) _)
          simp only [hc, ↓reduceDIte, Comp.cost, Expr.cost, AuthPTag.qCost, FirstMsgPTag.qCost] at h1 ⊢; omega
    | aeadDec a c m =>
        have hac : a.val = 8318 ∧ c.val = 8192 := by simpa [gdh58ExtraB] using hEB
        have hd := hAeadCost hR.1 hR.2.1 e
        by_cases hm : m = tightWidths.decM
        · subst hm; simp only [↓reduceDIte, Comp.cost, AuthPTag.qCost, FirstMsgPTag.qCost]; omega
        · have h1 := cost_widenPBE_le_succ hR.2.2
            (.var .zero : AtExpr (PBT tightWidths.decM :: .opt (PBT tightWidths.decM) :: Γ) _)
          simp only [hm, ↓reduceDIte, Comp.cost, Expr.cost, AuthPTag.qCost, FirstMsgPTag.qCost] at h1 ⊢; omega
  · exact cost_canonKiTruncQuery_ki (.inr (.inl m)) hR e
  · have hq2 : sigAndDdhOracle.qCost (.inr ()) = 97 := rfl
    dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1, pqAtomicOps, atomicPureOps]
    rw [hq2, hb32]; omega

/-- Per-input `costAtS ≤ 58 ×` bound for `canonAuTruncC tightWidths` on `gdh58InRangeB`-clean comps. -/
theorem canonAuTruncC_costAtS_le58 {Γ t} (c : SdComp Γ t)
    (hc : QueriesIn (fun g => gdh58InRangeB g = true) c) (ρ : Env Γ) :
    costAtS (canonAuTruncC tightWidths c) ρ ≤ 58 * costAtS c ρ :=
  mapQueryComp_costAtS_le_mul (K := 58) (by decide)
    (fun g e => canonAuTruncQuery tightWidths g e)
    (fun g e ρ' => pureEval?_canonAuTruncQuery tightWidths g e ρ')
    (fun g hg e => cost_canonAuTruncQuery_58 g hg e) c hc ρ

end CanonAuTruncTransport

/-! ## §2. Shared 1-Stage `SigGdhCoreInst` Engine & Polymorphic `queryCaps` Closer -/

section SigGdhCoreEngine

/-! ### 2a. `SigDdh` Short-Answer, Honest-Answer, Layout, & Off-On Fuel Helpers -/

theorem sigDdhAnsHonest_shortAnsAt :
    ∀ (q : ChSpec.Domain) (u : ChSpec.Range q),
      SigDdhAnsHonest q u → ShortAnsAt ChSpec pqChalAnsBudget q u :=
  PqCanonKeyIndExec.sigDdhAnsHonest_shortAnsAt

set_option linter.style.haveILetI false in
theorem sigDdh_shortAnsAt_to_reSampAns (w : ℕ) (hw : 0 < w) :
    letI : BitCodec (wireSpec (kiSdJ w hw)).Domain := (kiSdWS w hw).domCodec
    letI : BitCodec (Σ g : (kiSdJ w hw).Tag, ((kiSdJ w hw).dom g).denote) := (kiSdWS w hw).domCodec
    letI : BitCodec (Σ q : (wireSpec (kiSdJ w hw)).Domain, (wireSpec (kiSdJ w hw)).Range q) :=
      (kiSdWS w hw).pairCodec
    letI : BitCodec (Σ q : (Σ g : (kiSdJ w hw).Tag, ((kiSdJ w hw).dom g).denote),
        (wireSpec (kiSdJ w hw)).Range q) := (kiSdWS w hw).pairCodec
    ∀ g x y, SigDdhDomQ g x →
      ShortAnsAt (wireSpec (kiSdJ w hw)) (pqChalAnsBudget ∘ (kiSdWS w hw).wireIso.toQ) ⟨g, x⟩ y →
      SdReS w hw g x y := by
  letI := (kiSdWS w hw).domCodec; letI := (kiSdWS w hw).pairCodec
  intro g x y hDom hShort
  have hFwd : ShortAnsAt ChSpec pqChalAnsBudget (SdBr.toQ g x) (SdBr.ansFwd g x y) := by
    rcases g with _ | (_ | _) <;> exact hShort
  exact sigDdhDomQ_to_rawAns g x y hDom hFwd

set_option linter.style.haveILetI false in
theorem supportWhere_sigDdhHonestR_sub_gsupp {w : ℕ} (hw0 : 0 < w) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (kiSdJ w hw0)) α) :
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let e := (kiSdWS w hw0).wireIso
    supportWhere (fun q y => ∃ a, SigDdhAnsHonest (e.toQ q) a ∧ e.ansBack q a = y) oa ⊆
      gsupp (kiSdJ w hw0) SdHonA oa :=
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  supportWhere_subset_gsupp (I := kiSdJ w hw0) SdHonA _
    (fun g x y ⟨a, ha, hEq⟩ => by
      rcases g with (pt | fm) | (m | u)
      · cases pt with
        | isCanonical => trivial
        | _ => exact ⟨a, ha, hEq⟩
      · exact ⟨a, ha, hEq⟩
      · exact hEq ▸ ha
      · trivial) oa

theorem sigInHonest_cIn_len_le {S : Setup} {n : ℕ} {pk : Bytes} (hpk : SigInHonest pk) :
    ((sigWire (authGame S)).cIn.encode pk).length ≤ authNIO n := by
  have h1 := bytes_encode_length pk
  have h2 : pk.length ≤ 32 := hpk
  change (BitCodec.encode pk).length ≤ authNIO n
  unfold authNIO; omega

theorem gdhInHonest_cIn_len_le {S : Setup} {n : ℕ} {uv : Bytes × Bytes} (huv : GdhInHonest uv) :
    ((gdhWire (authGame S)).cIn.encode uv).length ≤ authNIO n := by
  have h1 := bytes_encode_length uv.1
  have h2 := bytes_encode_length uv.2
  have hu : uv.1.length ≤ 32 := huv.1
  have hv : uv.2.length ≤ 32 := huv.2
  change (BitCodec.encode uv.1 ++ BitCodec.encode uv.2).length ≤ authNIO n
  rw [List.length_append]; unfold authNIO; omega

theorem pbPqLay_ndesSlopeTD_le {w nIO len : ℕ} (hw192 : w ≤ 192) (hlen : len ≤ nIO) :
    ndesSlopeTD (pbPqLay 32) w len ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope (pbPqLay 32) + 2 ≤ 70 := by decide
  have hc : layConst (pbPqLay 32) ≤ 29000 := by decide
  have hm := Nat.mul_le_mul hs hlen; simp only [ndesSlopeTD]; omega

theorem pbPairLay_ndesSlopeTD_le {w nIO len : ℕ} (hw192 : w ≤ 192) (hlen : len ≤ nIO) :
    ndesSlopeTD (pbPairLay 32 32) w len ≤ 70 * (nIO + 1) + 30000 := by
  have hs : laySlope (pbPairLay 32 32) + 2 ≤ 70 := by decide
  have hc : layConst (pbPairLay 32 32) ≤ 29000 := by decide
  have hm := Nat.mul_le_mul hs hlen; simp only [ndesSlopeTD]; omega

private theorem boolLay_ndesSlopeTD_le {w nIO : ℕ} (hw192 : w ≤ 192) (bv : Bool) :
    ndesSlopeTD boolLay w (BitCodec.encode bv).length ≤ 70 * (nIO + 1) + 30000 := by
  have hlen : (BitCodec.encode bv).length = 1 := by cases bv <;> rfl
  rw [hlen]; simp only [boolLay, ndesSlopeTD, laySlope, layConst]; omega

private theorem authQLay_ndesSlopeTD_le {S : Setup} {w n : ℕ} (hw192 : w ≤ 192) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) :
    ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ 70 * (n + 1) + 30000 := by
  have h1 := authQ_ndesSlopeTD_le (w := w) t ht
  change ndesSlopeTD authQLay w (BitCodec.encode t).length ≤ 70 * (n + 1) + 30000; omega

private theorem phaseOKG_mono_rel {S₀ : Sig} {O : Ops S₀}
    {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Ans : AnsPred I} {p : RAMProgram numRegs} {fuel : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀}
    {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₁)
    (hImp : ∀ pq b, Rel₁ pq b → Rel₂ pq b) :
    PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    h1, h2, h3, h4, h5, h6, h7, h8, fun v c' hpc hfd hvg =>
      let ⟨hp1, hp2, hp3, hp4⟩ := h9 v c' hpc hfd hvg
      ⟨hp1, hp2, hp3, hImp _ _ hp4⟩⟩

theorem guardedQueriesWithin_of_compQFit_le {S₁ : Sig} {O₁ : Ops S₁}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} (A : AnsPred I₁)
    (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) {Q_cap : ℕ} {Γ : List (Ty S₁)} {t : Ty S₁}
    (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap) (hQ : compQFit A Q cm ρ) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) :=
  wireQueriesWithin_mono Q (fun _ => 1) _ hle
    (wireEval_queriesWithin A Q (fun _ => 1)
      (fun _ => 0) cm ρ hQ)

theorem reSampC_queries_unit {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Γ : List SdT} {t : SdT} (c : Comp pqAtomicOps I Γ t) :
    (reSampC f c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) :=
  queries_reSampC f (fun _ => 1) (fun _ => 0) c

theorem canonAuTruncC_queries_unit (W : CanonWidths) :
    ∀ {Γ : List SdT} {t : SdT}
      (c : SdComp Γ t),
      (canonAuTruncC W c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
  have hQ : ∀ {Γ} (g : SdI.Tag)
      (e : AtExpr Γ (SdI.dom g)),
      (canonAuTruncQuery W g e).queries (fun _ => 1) (fun _ => 0) = 1 := fun g e => by
    rcases g with (pt | fm) | (_ | ⟨⟩)
    · cases pt <;> rfl
    · cases fm with
      | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => rfl
      | spqrInitSend _ _ =>
          dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
          split_ifs with h
          · rcases h with ⟨rfl, rfl⟩; rfl
          · rfl
      | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
          dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
          split_ifs with h
          · subst h; rfl
          · rfl
    · rfl
    · rfl
  intro Γ t c; induction c with
  | ret _ | sample _ _ => rfl
  | query g e => exact hQ g e
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [canonAuTruncC, mapQueryComp, Comp.queries] at ih1 ih2 ⊢; rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [canonAuTruncC, mapQueryComp, Comp.queries] at ih ⊢; rw [ih]

theorem clampPhase1_queries_unit {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : SdT} (c : Comp pqAtomicOps I [rIn] out) :
    (clampPhase1 c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
  unfold clampPhase1
  split_ifs
  · dsimp only [Comp.queries]
    rw [Nat.zero_add, compRename_queries]
  · rfl

theorem compReq_reSamp_canonAuTrunc_le {w : ℕ} (hw64 : 64 ≤ w) {L0 S0 Q0 N0 : ℕ} {Γ t}
    (c0 : SdComp Γ t)
    (hPB : authPhaseB L0 S0 Q0 c0 = true) (hNB : compNB N0 c0 = true)
    (hRc : 7 * (N0 + 40 * Q0) ≤ 2000000) :
    let hw0 : 0 < w := pos64 hw64
    compReq (pqAuthEMF w) (SdEC w hw0)
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths c0)) ≤ 2000000 := by
  intro hw0
  let f : SampFn SdI := pqBaseSampFn w hw0
  obtain ⟨_, _, pQ⟩ := of_authPhaseB hPB
  have mN := compNodes_le_of_nb hNB
  obtain ⟨_, _, _, hN, _⟩ := canonKiTruncC_auth_stats tightWidths c0
  let EC0 := KernelSimCompile.pqECNatReSamp w hw0 f rfl
    (pqAuthSigDdhQuerySer (w := w) hw0) authAnsCap
  have hReqEq : compReq (pqAuthEMF w) (SdEC w hw0)
        (reSampC f (canonAuTruncC tightWidths c0)) =
      compReq (pqAuthEMF w) EC0 (reSampC f (canonAuTruncC tightWidths c0)) :=
    compReq_pqECNatReSampG_eq (I := SdI) (pqAuthEMF w) w hw0 f rfl
      (pqAuthSigDdhQuerySer (w := w) hw0)
      (auAuthSigDdhCapG authAnsCap) authAnsCap _
  have cR : compReq (pqAuthEMF w) EC0 (reSampC f (canonAuTruncC tightWidths c0)) ≤
      7 * compNodes (reSampC f (canonAuTruncC tightWidths c0)) :=
    compReq_le_nodes (pqAuthEMF w) EC0 (by decide) (pqAuthEMF_extR w hw64)
      (KernelSimCompile.pqECNatReSamp_extRC w hw0 f rfl
        (pqAuthSigDdhQuerySer (w := w) hw0)
        authAnsCap) _
  rw [hReqEq]
  simp only [compNodes_reSampC] at cR
  have h2 : compNodes (canonAuTruncC tightWidths c0) ≤ N0 + 40 * Q0 :=
    le_trans hN (Nat.add_le_add mN (Nat.mul_le_mul_left _ pQ))
  omega

@[expose] def sigGdhKs (b : QueryBudget) (n : ℕ) (sp : ArmSplitNums) : List ℕ :=
  pqCanonKindListOffOn 10850 (authKindCounts b 0) n 280 100 6800050000 sp

@[expose] def sigGdhDeltaInit (n initCost : ℕ) : ℕ :=
  (70 * (authNIO n + 1) + 30000) + (35 * initCost + 1000000000)

@[expose] def sigGdhDelta0 (b : QueryBudget) (n : ℕ) (sp : ArmSplitNums) : ℕ :=
  pqCanonDeltaOffOn 10850 (authKindCounts b 0) n 280 100 6800050000 sp 0

@[expose] def sigGdhDelta1 (b : QueryBudget) (n : ℕ) (sp : ArmSplitNums) : ℕ :=
  pqCanonDeltaOffOn 10850 (authKindCounts b 0) n 280 100 6800050000 sp 1

theorem sigGdh_tB_on_le_delta0 (b : QueryBudget) (n tB : ℕ) (sp : ArmSplitNums)
    (hb : tB ≤ 10725 * sp.cOn + 4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1)) :
    (70 * (n + 1) + 30000) + tB ≤ sigGdhDelta0 b n sp := by
  dsimp only [sigGdhDelta0, pqCanonDeltaOffOn]; omega

theorem sigGdh_tB_off_le_delta1 (b : QueryBudget) (n tB : ℕ) (sp : ArmSplitNums)
    (hb : tB ≤ 10835 * sp.cOff + 160000000 * authKindCounts b 0 + 30 * (n + 1) + 400000000) :
    (70 * (n + 1) + 30000) + tB ≤ sigGdhDelta1 b n sp := by
  dsimp only [sigGdhDelta1, pqCanonDeltaOffOn]; omega

theorem sigGdh_hp2Kind_add_fin_le_hm {S : Setup} {b : QueryBudget} {w n c0 c1 cInit cFin xFin : ℕ}
    (hs : UnboundedAuthSide S b w n) (sp : ArmSplitNums)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)) +
      50000000 * authKindCounts b 1 + 60 * ((authKindCounts b 0 + 1) * (n + 1)))
    (hFix : 35 * (cInit + cFin) ≤ 10850 * sp.cFix + 200000000)
    (hSplit : sp.cFix + authKindCounts b 0 * sp.cOn + authKindCounts b 1 * sp.cOff ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot))
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let nIO := authNIO n
    hp2Kind (pqCanonHB w nIO) (sigGdhDeltaInit n cInit) (sigGdhDelta0 b n sp) (sigGdhDelta1 b n sp)
        c0 c1 +
      ((70 * (nIO + 1) + 30000) + (35 * cFin + xFin)) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) nIO n := by
  have hw0 : 0 < w := pos64 hs.1.1
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2
  have h := canon1_hp_le_hm_offOn (mult := 10850) (kSl0 := 280) (kSl1 := 100)
    (constOn := 6800050000) S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl
    hc0 hc1 (by decide) (by decide) (by decide) hxFin sp hFix hSplit
  dsimp only [pqCanon1HpOffOn, hp2Kind, sigGdhDeltaInit, sigGdhDelta0, sigGdhDelta1] at h ⊢
  omega

private theorem stepFuel_pqCanonKindListOffOn_one {ιG : Type} {G : OracleSpec ιG}
    (w tStep mult mOn n k0 k1 cA : ℕ) (sp : ArmSplitNums)
    (game : GameWireCodec G) (t : G.Domain) (hk1 : game.kind t = 1) :
    stepFuel w tStep (pqCanonKindListOffOn mult mOn n k0 k1 cA sp) game t =
      min tStep ((mult * sp.cOff + 160000000 * mOn + 400000000 + k1 * (n + 1) + 400000) +
        runnerIOK * ((game.encQ t).length / w + 1)) := by
  dsimp only [stepFuel, pqCanonKindListOffOn]; rw [hk1]
  simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

theorem sigGdh_stepFuel_ge_off (S : Setup) (b : QueryBudget) {w : ℕ} (n hCost : ℕ)
    (sp : ArmSplitNums) (t : AuthQuery S) (hk1 : (authGame S).kind t ≠ 0) :
    let m0 := authKindCounts b 0
    let tStep := ((70 * (n + 1) + 30000) + 5) +
      (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
      (7 + (2 + 2 * (26 * (n + 1) + 3400000000))) + 1
    let tD := 70 * (n + 1) + 30000
    let tB := min (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (10835 * sp.cOff + 160000000 * m0 + 30 * (n + 1) + 400000000)
    (tD + 5) + tB + (7 + (2 + 2 * 150000)) + 1 ≤
      stepFuel w tStep (sigGdhKs b n sp) (authGame S) t := by
  dsimp only [sigGdhKs]
  rw [stepFuel_pqCanonKindListOffOn_one w _ 10850 (authKindCounts b 0) n 280 100 6800050000 sp
    (authGame S) t ((authGame_kind_Zero_or_One S t).2.mp hk1).1]
  have hb1 := Nat.min_le_left
    (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10835 * sp.cOff + 160000000 * authKindCounts b 0 + 30 * (n + 1) + 400000000)
  have hb2 := Nat.min_le_right
    (35 * hCost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
    (10835 * sp.cOff + 160000000 * authKindCounts b 0 + 30 * (n + 1) + 400000000)
  exact le_min (by omega) (by omega)

/-! ### 2b. Polymorphic 1-Stage `SigGdhCoreInst` Engine -/

set_option linter.style.haveILetI false in
structure SigGdhCoreInst (S : Setup) (b : QueryBudget) (w n : ℕ)
    (hs : UnboundedAuthSide S b w n) (rIn out : SdT) where
  cIn : WireCodec rIn.denote
  cOut : WireCodec out.denote
  InHon : rIn.denote → Prop
  R : CostedReduction pqAtomicOps (kiSdJ w (pos64 hs.1.1)) (authSpec S) (authCodec S)
    rIn .unit .bool out
  rc : RedCode
  sp : ArmSplitNums
  xFin : ℕ
  tSOn : ℕ
  respOnMax : ℕ
  tBOn : ℕ
  tBOff : ℕ
  LX : Lay rIn
  hLX : LayW w LX
  hnX : NoListLay LX = true
  SR_out : NSerI w sEnc regLen out []
  hSR_out_t : NSerIT SR_out
  POut : out.denote → Prop
  Reach : ℕ → ℕ → R.σ.denote → Prop
  HonSt : R.σ.denote → Prop
  hRC : rc = natRC (pos64 hs.1.1) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap) R
    (wordsFor w (authNIO n) + 2) (wordsFor w (authNIO n) + 2 + 3 + 2000000)
    1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) xFin
    (70 * (authNIO n + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (authNIO n + 1) + 30000) (100 * (authNIO n + 1) + 40000000)
    LX hLX (unitSer w []) authQLay (layW_authQ hs.1.1) (authRSer w [])
    boolLay (layW_bool w) SR_out 3
  hGen :
    letI := (kiSdWS w (pos64 hs.1.1)).domCodec
    letI := (kiSdWS w (pos64 hs.1.1)).pairCodec
    RedGenOK1HT (I := kiSdJ w (pos64 hs.1.1)) 35 w RAMMacros.none sEnc
      (SdReS w (pos64 hs.1.1)) (pqAuthEMF w)
      (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap) R
  hReq : compReq (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap) R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap) R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap) R.finish ≤ 2000000
  hHpFin : ∀ c0 c1, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
    hp2Kind (pqCanonHB w (authNIO n)) (sigGdhDeltaInit n R.init.cost)
      (sigGdhDelta0 b n sp) (sigGdhDelta1 b n sp) c0 c1 +
      ((70 * (authNIO n + 1) + 30000) + (35 * R.finish.cost + xFin)) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n
  htSOn_max : tSOn ≤ pqCanonTSMax (authNIO n)
  hSerOn : ∀ t r, (authGame S).kind t = 0 → NoDhSecretsAuth r →
    (BitCodec.encode ((authCodec S).rdec t r)).length ≤ respOnMax →
    5 + (authRSer w []).time r + 5 ≤ tSOn
  hTBOn_delta : (70 * (n + 1) + 30000) + tBOn ≤ sigGdhDelta0 b n sp
  hTBOff_delta : (70 * (n + 1) + 30000) + tBOff ≤ sigGdhDelta1 b n sp
  hFuelOn : ∀ t, (authGame S).kind t = 0 →
    ((70 * (n + 1) + 30000) + 5) + tBOn + (7 + (2 + 2 * tSOn)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) (sigGdhKs b n sp) (authGame S) t
  hFuelOff : ∀ t, (authGame S).kind t ≠ 0 →
    ((70 * (n + 1) + 30000) + 5) + tBOff + (7 + (2 + 2 * 150000)) + 1 ≤
      stepFuel w (phaseFuel 35 rc.step R.handle) (sigGdhKs b n sp) (authGame S) t
  hFinSer : ∀ o, POut o → 5 + SR_out.time o + 5 ≤ 100 * (authNIO n + 1) + 40000000
  hFinDec : ∀ o, POut o →
    cOut.decode (SR_out.bits o) = some (o, []) ∧ cOut.decodeOut (SR_out.bits o) = o
  hInitIn : ∀ x, (cIn.encode x).length ≤ authNIO n →
    InOK w (pqCanonHB w (authNIO n)) (cIn.encode x) ∧
    cIn.encode x = layEnc sEnc LX x ∧ LayOK sEnc LX x ∧ VfW w rIn x ∧
    ndesSlopeTD LX w (cIn.encode x).length ≤ 70 * (authNIO n + 1) + 30000 ∧
    exactX (SdReS w (pos64 hs.1.1)) (pqAuthEMF w)
      (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap) R.init (.cons x .nil) ≤ 1000000000 ∧
    compFitsW w sEnc (SdReS w (pos64 hs.1.1)) R.init (.cons x .nil)
  hStep : ∀ c0 c1 s (t : AuthQuery S),
    c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
    ((authGame S).encQ t).length ≤ n → Reach c0 c1 s →
    compFitsW w sEnc (SdReS w (pos64 hs.1.1)) R.handle
      (SdQEnv s t) ∧
    (∀ v ∈ gsupp (kiSdJ w (pos64 hs.1.1)) (SdReS w (pos64 hs.1.1))
      (wireEval R.handle (SdQEnv s t)),
      NoDhSecretsAuth v.1 ∧
      Reach (c0 + if (authGame S).kind t = 0 then 1 else 0)
            (c1 + if (authGame S).kind t = 0 then 0 else 1) v.2 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤
        (if (authGame S).kind t = 0 then respOnMax else 3000)) ∧
    35 * costAtS R.handle (SdQEnv s t) +
      exactX (SdReS w (pos64 hs.1.1)) (pqAuthEMF w)
        (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap) R.handle
        (SdQEnv s t) ≤
      if (authGame S).kind t = 0 then tBOn else tBOff
  hFin : ∀ c0 c1 s bv, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
    c0 + c1 ≤ b.q_total → Reach c0 c1 s →
    compFitsW w sEnc (SdReS w (pos64 hs.1.1)) R.finish (.cons s (.cons bv .nil)) ∧
    (∀ o ∈ gsupp (kiSdJ w (pos64 hs.1.1)) (SdReS w (pos64 hs.1.1))
      (wireEval R.finish (.cons s (.cons bv .nil))), POut o) ∧
    exactX (SdReS w (pos64 hs.1.1)) (pqAuthEMF w)
      (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap) R.finish (.cons s (.cons bv .nil)) ≤ xFin
  hInHonLen : ∀ x, InHon x → (cIn.encode x).length ≤ authNIO n
  hInitQ0 : R.init.queries (fun _ => 1) (fun _ => 0) = 0
  hFinQ : ∀ c0 c1 s bv, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
    c0 + c1 ≤ b.q_total → Reach c0 c1 s →
    GuardedQueriesWithin (kiSdJ w (pos64 hs.1.1))
      (SdShReS w (pos64 hs.1.1)) SigDdhDomQ (fun _ => 1)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot)) (wireEval R.finish (.cons s (.cons bv .nil)))
  hStepQ0 : ∀ c0 c1 s (t : AuthQuery S),
    c0 < authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    (authGame S).kind t = 0 → ((authGame S).encQ t).length ≤ n → Reach c0 c1 s →
    GuardedQueriesWithin (kiSdJ w (pos64 hs.1.1))
      (SdShReS w (pos64 hs.1.1)) SigDdhDomQ (fun _ => 1)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
      (wireEval R.handle (SdQEnv s t))
  hStepQ1 : ∀ s (t : AuthQuery S), (authGame S).kind t = 1 →
    GuardedQueriesWithin (kiSdJ w (pos64 hs.1.1))
      (SdShReS w (pos64 hs.1.1)) SigDdhDomQ (fun _ => 1)
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
      (wireEval R.handle (SdQEnv s t))
  hInitReach : ∀ x, (cIn.encode x).length ≤ authNIO n →
    ∀ v ∈ gsupp (kiSdJ w (pos64 hs.1.1)) (SdReS w (pos64 hs.1.1))
      (wireEval R.init (.cons x .nil)), Reach 0 0 v.2
  hInitHon : ∀ x, InHon x →
    ∀ v ∈ gsupp (kiSdJ w (pos64 hs.1.1)) SdHonA (wireEval R.init (.cons x .nil)),
      HonSt v.2
  hStepHon : ∀ c0 c1 s (t : AuthQuery S),
    c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 → c0 + c1 < b.q_total →
    ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
    ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
    ((authGame S).encQ t).length ≤ n → Reach c0 c1 s → HonSt s →
    ∀ v ∈ gsupp (kiSdJ w (pos64 hs.1.1)) SdHonA
      (wireEval R.handle (SdQEnv s t)),
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ n ∧ HonSt v.2

namespace SigGdhCoreInst

variable {S : Setup} {b : QueryBudget} {w n : ℕ} {hs : UnboundedAuthSide S b w n}
  {rIn out : SdT}

abbrev wire (C : SigGdhCoreInst S b w n hs rIn out) :
    TransducerWireSpec (authSpec S) (ChSpec) (SdSpec)
      rIn.denote Unit Bool out.denote :=
  { cIn := C.cIn, cAIn := nativeWire (), cAOut := nativeWire false, cOut := C.cOut,
    game := authGame S, bridge := (sigWire (authGame S)).bridge }

abbrev R0 (C : SigGdhCoreInst S b w n hs rIn out) : OracleRAMTransducer :=
  compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (pos64 hs.1.1) authAnsCap) C.R C.rc

abbrev red (C : SigGdhCoreInst S b w n hs rIn out) : OracleRAMTransducer :=
  withKindFuels C.R0 (sigGdhKs b n C.sp)

private theorem xb (w : ℕ) (hw : 0 < w) {Γ t}
    (cm : Comp pqAtomicOps (kiSdJ w hw) Γ t) :
    CompXB (SdReS w hw) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw authAnsCap) cm
      (exactX (SdReS w hw) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw authAnsCap) cm) :=
  compXB_exactX (SdReS w hw) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw authAnsCap)
    (gsuppFiniteAll_pqSigDdhReSampAns w hw) cm

private theorem compilePhase_natHandlePC_indep_t {I : Iface pqAtomicSig (SdSpec)}
    (hw : 0 < w) (EC : ExtCodeC pqAtomicOps I) (FB room xMax lB tD₁ tS₁ tD₂ tS₂ : ℕ)
    {Qt Rt : SdT} (LQ : Lay Qt) (hLQ : LayW w LQ)
    (SR : NSerI w sEnc regLen Rt [])
    (dst : ℕ) {Γ t} (cm : Comp pqAtomicOps I Γ t) :
    compilePhase w (pqAuthEMF w) EC (natHandlePC hw FB room xMax lB tD₁ tS₁ LQ hLQ SR dst) cm =
      compilePhase w (pqAuthEMF w) EC (natHandlePC hw FB room xMax lB tD₂ tS₂ LQ hLQ SR dst) cm :=
  rfl

private abbrev hp2 (C : SigGdhCoreInst S b w n hs rIn out) (c0 c1 : ℕ) : ℕ :=
  hp2Kind (pqCanonHB w (authNIO n)) (sigGdhDeltaInit n C.R.init.cost)
    (sigGdhDelta0 b n C.sp) (sigGdhDelta1 b n C.sp) c0 c1

private abbrev hm (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n

private abbrev inv2 (C : SigGdhCoreInst S b w n hs rIn out) (c0 c1 : ℕ) :=
  NatInv2Kind w sEnc (pqCanonHB w (authNIO n)) (sigGdhDeltaInit n C.R.init.cost)
    (sigGdhDelta0 b n C.sp) (sigGdhDelta1 b n C.sp) c0 c1 (hm S b n) C.R.σ

private abbrev spB (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)

private abbrev sFuel (C : SigGdhCoreInst S b w n hs rIn out) (t : AuthQuery S) : ℕ :=
  stepFuel w (phaseFuel 35 C.rc.step C.R.handle) (sigGdhKs b n C.sp) (authGame S) t

set_option linter.style.haveILetI false in
private theorem init_core (C : SigGdhCoreInst S b w n hs rIn out)
    (x : rIn.denote) (hx : (C.cIn.encode x).length ≤ authNIO n) :
    let hw0 := pos64 hs.1.1
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    PhaseOKG w RAMMacros.none sEnc (SdReS w hw0) C.R0.initP C.R0.tInit
      (RAMSnapshot.empty numRegs) (C.cIn.encode x) C.R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × C.R.σ.denote) =>
        (C.wire.withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
          C.inv2 0 0 p.2 z.2) ∧
    (∀ {oBits : List Bool} {c_end : RAMCfg numRegs},
      some (oBits, c_end) ∈ supportWhere (wireAnsPred (SdReS w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none C.R0.initP C.R0.tInit
          (RAMSnapshot.empty numRegs) (C.cIn.encode x)) →
      ∀ a ∈ c_end.touched, a < spB S b n) := by
  let hw0 := pos64 hs.1.1; letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  let nIO := authNIO n; let E := pqAuthEMF w; let EC := SdEC w hw0
  obtain ⟨hinI, hxEnc, hxOK, hxFit, htDI, hExI, hFitsI⟩ := C.hInitIn x hx
  have htSI_max : 10000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hHm0 : pqCanonHB w nIO + sigGdhDeltaInit n C.R.init.cost ≤ hm S b n := by
    have h0 := C.hHpFin 0 0 (Nat.zero_le _) (Nat.zero_le _); rw [hp2Kind_zero] at h0
    exact Nat.le_of_add_right_le h0
  have hBoth := natInit_phaseOKG_and_touched_at (I := kiSdJ w hw0) (B := spB S b n) hw0
    RAMMacros.none sEnc (SdReS w hw0) E EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
    (compReq E EC C.R.init) (pqCanonHB w nIO + sigGdhDeltaInit n C.R.init.cost) (hm S b n)
    1000000000 (35 * C.R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 C.rc.init C.R.init) (pqCanonHm_add_ts_le S b (n := n) htSI_max)
    C.LX C.hLX C.hnX (unitSer w []) (unitSer_t w []) C.R.init (C.hGen.init (xb w hw0 C.R.init))
    le_rfl (C.wire.withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut
    (pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSI_max hs.2.2.2.2)
    (pqCanonLayoutOK C.hReq.1) le_rfl hHm0 (C.cIn.encode x) hinI hxEnc hxOK hxFit htDI
    (unitSer_tS_le w) (fun _ => rfl) (Nat.add_le_add_left hExI (35 * C.R.init.cost))
    (by rw [C.hRC]; exact le_rfl) hFitsI
  rw [C.hRC] at hBoth; dsimp only [natRC] at hBoth
  refine ⟨?_, fun ho => ?_⟩
  · dsimp only [R0, compileRedB, mkTransducer]
    rw [C.hRC]; dsimp only [natRC]
    exact phaseOKG_mono_rel hBoth.1 fun _ _ ⟨hd, hinv⟩ =>
      ⟨hd, by dsimp only [inv2, NatInv2Kind]; rw [hp2Kind_zero]; exact hinv⟩
  · dsimp only [R0, compileRedB, mkTransducer] at ho
    rw [C.hRC] at ho; dsimp only [natRC] at ho; exact hBoth.2 ho

set_option linter.style.haveILetI false in
private theorem step_core (C : SigGdhCoreInst S b w n hs rIn out)
    {c0 c1 : ℕ} (snap : RAMSnapshot numRegs) (s : C.R.σ.denote)
    (t : AuthQuery S) (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 < b.q_total)
    (hk0 : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hk1 : (authGame S).kind t ≠ 0 → c1 < authKindCounts b 1)
    (hlen : ((authGame S).encQ t).length ≤ n)
    (hInv : C.inv2 c0 c1 snap s) (hR : C.Reach c0 c1 s) :
    let hw0 := pos64 hs.1.1
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let EC := SdEC w hw0
    let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
    let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
    PhaseOKG w RAMMacros.none sEnc (SdReS w hw0)
      (compilePhase w (pqAuthEMF w) EC C.rc.step C.R.handle)
      (C.sFuel t) snap ((authGame S).encQ t) C.R.handle (SdQEnv s t) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × C.R.σ.denote) =>
        (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧ C.inv2 c0' c1' p.2 v.2) ∧
    ((∀ a ∈ snap.touched, a < spB S b n) →
      ∀ {oBits : List Bool} {c_end : RAMCfg numRegs},
        some (oBits, c_end) ∈ supportWhere (wireAnsPred (SdReS w hw0))
          (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none
            (compilePhase w (pqAuthEMF w) EC C.rc.step C.R.handle)
            (C.sFuel t) snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < spB S b n) ∧
    (∀ {oBits : List Bool} {c_end : RAMCfg numRegs},
      some (oBits, c_end) ∈ supportWhere (wireAnsPred (SdReS w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none
          (compilePhase w (pqAuthEMF w) EC C.rc.step C.R.handle)
          (C.sFuel t) snap ((authGame S).encQ t)) →
      oBits = BitCodec.encode ((authGame S).decR t oBits)) := by
  have hw64 := hs.1.1; let hw0 := pos64 hw64
  letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  let nIO := authNIO n; let E := pqAuthEMF w; let EC := SdEC w hw0
  let c0' := c0 + if (authGame S).kind t = 0 then 1 else 0
  let c1' := c1 + if (authGame S).kind t = 0 then 0 else 1
  have hc0' : c0' ≤ authKindCounts b 0 := by
    dsimp only [c0']; split_ifs with h0; exact Nat.succ_le_of_lt (hk0 h0); exact hc0
  have hc1' : c1' ≤ authKindCounts b 1 := by
    dsimp only [c1']; split_ifs with h0; exact hc1; exact Nat.succ_le_of_lt (hk1 h0)
  have hinS := inOK_pqCanonHB_of_len_le hw0 hs.2.2.2.2 (le_trans hlen (authNIO_ge_n n))
  let tD := 70 * (n + 1) + 30000
  let tS := if (authGame S).kind t = 0 then C.tSOn else 150000
  let tB := if (authGame S).kind t = 0 then C.tBOn else C.tBOff
  let Pser : authRT.denote → Prop := fun r =>
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤
        if (authGame S).kind t = 0 then C.respOnMax else 3000
  have htS_max : tS ≤ pqCanonTSMax nIO := by
    dsimp only [tS]; split_ifs; exact C.htSOn_max; unfold pqCanonTSMax; omega
  have hBS := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htS_max
  have htS_ok : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ tS := fun r ⟨hnoDh, hrlen⟩ => by
    dsimp only [tS]; split_ifs with h0
    · simp only [h0, ↓reduceIte] at hrlen; exact C.hSerOn t r h0 hnoDh hrlen
    · simp only [h0, ↓reduceIte] at hrlen; have := authRSer_tS_le w t hnoDh hrlen; omega
  let ρ : Env [C.R.σ, (authCodec S).Q] := .cons s (.cons ((authCodec S).qenc t) .nil)
  have ⟨hStF, hStO, hStTB⟩ := C.hStep c0 c1 s t hc0 hc1 hsum hk0 hk1 hlen hR
  have hPG : ∀ v ∈ gsupp (kiSdJ w hw0) (SdReS w hw0) (wireEval C.R.handle ρ),
      Pser v.1 := fun v hv => let ⟨h1, _, h3⟩ := hStO v hv; ⟨h1, h3⟩
  have hΔ_ok : C.hp2 c0 c1 + (tD + tB) ≤ C.hp2 c0' c1' := by
    dsimp only [hp2, c0', c1', tB, tD]; by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte, Nat.add_zero]; rw [← hp2Kind_step_zero]
      exact Nat.add_le_add_left C.hTBOn_delta _
    · simp only [h0, ↓reduceIte, Nat.add_zero]; rw [← hp2Kind_step_nonzero]
      exact Nat.add_le_add_left C.hTBOff_delta _
  let pc := natHandlePC hw0 (pqCanonFB w nIO) (compReq E EC C.R.handle) 0 (compLen E EC C.R.handle)
    tD tS authQLay (layW_authQ hw64) (authRSer w []) 3
  have hfuel_ok : pc.tPre + tB + pc.tSuf + 1 ≤ C.sFuel t := by
    dsimp only [pc, natHandlePC, tD, tB, tS]; by_cases h0 : (authGame S).kind t = 0
    · simp only [h0, ↓reduceIte]; exact C.hFuelOn t h0
    · simp only [h0, ↓reduceIte]; exact C.hFuelOff t h0
  have hCodeEq : compilePhase w E EC C.rc.step C.R.handle = compilePhase w E EC pc C.R.handle := by
    rw [C.hRC]
    exact compilePhase_natHandlePC_indep_t hw0 EC (pqCanonFB w nIO) (compReq E EC C.R.handle) _
      (compLen E EC C.R.handle) _ _ tD tS authQLay (layW_authQ hw64) (authRSer w []) 3 C.R.handle
  have hOut_dec : ∀ r, Pser r → (authGame S).decR t ((authRSer w []).bits r) =
      (authCodec S).rdec t r := fun r ⟨hnoDh, _⟩ => by
    rw [authRSer_bits w [] t hnoDh, authGame_decR_encode]
  let B_any := max (spB S b n) (snap.touched.sup id + 1)
  have hsnap_any : ∀ a ∈ snap.touched, a < B_any := fun _ ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)
  have mkStep : ∀ {B_t : ℕ}, hm S b n + tS ≤ B_t → (∀ a ∈ snap.touched, a < B_t) →
      ∀ {β : Type} (rd : authRT.denote → β) (dec : List Bool → β),
      (∀ r, Pser r → dec ((authRSer w []).bits r) = rd r) →
      PhaseOKG w RAMMacros.none sEnc (SdReS w hw0) (compilePhase w E EC pc C.R.handle)
        (C.sFuel t) snap ((authGame S).encQ t) C.R.handle ρ id
        (fun p v => dec p.1 = rd v.1 ∧ C.inv2 c0' c1' p.2 v.2) ∧
      (∀ {oBits : List Bool} {c_end : RAMCfg numRegs},
        some (oBits, c_end) ∈ supportWhere (wireAnsPred (SdReS w hw0))
          (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none
            (compilePhase w E EC pc C.R.handle) (C.sFuel t) snap ((authGame S).encQ t)) →
        ∀ a ∈ c_end.touched, a < B_t) := fun {B_t} hB_t hsnap_t {_} rd dec hOut_t =>
    natStep_phaseOKG_and_touched_at (I := kiSdJ w hw0) (B := B_t) hw0 RAMMacros.none sEnc
      (SdReS w hw0) E EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC C.R.handle)
      (C.hp2 c0 c1) (C.hp2 c0' c1') (hm S b n) 0 tB tD tS (C.sFuel t) hB_t authQLay
      (layW_authQ hw64) authQLay_noList (authRSer w []) (authRSer_t w []) C.R.handle
      (C.hGen.handleAt (xb w hw0 C.R.handle)) le_rfl rd dec Pser hPG
      (pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htS_max hs.2.2.2.2)
      (pqCanonLayoutOK C.hReq.2.1) hΔ_ok (Nat.le_of_add_right_le (C.hHpFin c0' c1' hc0' hc1'))
      htS_ok hOut_t snap hsnap_t hInv ((authGame S).encQ t) hinS (authQ_layEnc S t)
      (authQ_layOK S t) (authQ_valFitsW_of_fits hs.2.2.2.1 hw64 t hinS.1)
      (authQLay_ndesSlopeTD_le hs.1.2 t hlen) hStTB hfuel_ok hStF
  refine ⟨by rw [hCodeEq]; exact (mkStep (le_trans hBS (Nat.le_max_left _ _)) hsnap_any
      ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).1,
    fun hsnap_tch oBits c_end ho => by
      rw [hCodeEq] at ho
      exact (mkStep hBS hsnap_tch ((authCodec S).rdec t) ((authGame S).decR t) hOut_dec).2 ho,
    fun {oBits c_end} ho => by
      rw [hCodeEq] at ho
      obtain ⟨out', c', hsome, -, -, v, -, hvg, hrel⟩ :=
        phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (SdReS w hw0)
          (fun _ _ => True) _ _ snap ((authGame S).encQ t) C.R.handle ρ id _
          (mkStep (le_trans hBS (Nat.le_max_left _ _)) hsnap_any
            (fun r => (authRSer w []).bits r) id (fun _ _ => rfl)).1
          (compQFit_true _ _ _) (wireAnsPred (SdReS w hw0)) (fun _ _ _ _ hy => hy)
          (some (oBits, c_end)) ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
      have hout_eq : oBits = (authRSer w []).bits v.1 := hrel.1
      rw [hout_eq, authRSer_bits w [] t (hStO v hvg).1, authGame_decR_encode]⟩

set_option linter.style.haveILetI false in
private theorem fin_core (C : SigGdhCoreInst S b w n hs rIn out)
    {c0 c1 : ℕ} (snap : RAMSnapshot numRegs) (s : C.R.σ.denote) (bv : Bool)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1)
    (hsum : c0 + c1 ≤ b.q_total) (hInv : C.inv2 c0 c1 snap s) (hR : C.Reach c0 c1 s) :
    let hw0 := pos64 hs.1.1
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    PhaseOKG w RAMMacros.none sEnc (SdReS w hw0) C.R0.finishP C.R0.tFin snap
      (C.wire.cAOut.encode bv) C.R.finish (.cons s (.cons bv .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) =>
        (C.wire.withBridge (wireBridgeT (kiSdJ w hw0))).cOut.decodeOut p.1 = o) ∧
    ((∀ a ∈ snap.touched, a < spB S b n) →
      ∀ {oBits : List Bool} {c_end : RAMCfg numRegs},
        some (oBits, c_end) ∈ supportWhere (wireAnsPred (SdReS w hw0))
          (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none C.R0.finishP C.R0.tFin snap
            (C.wire.cAOut.encode bv)) →
        ∀ a ∈ c_end.touched, a < spB S b n) ∧
    (∀ {oBits : List Bool} {c_end : RAMCfg numRegs},
      some (oBits, c_end) ∈ supportWhere (wireAnsPred (SdReS w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none C.R0.finishP C.R0.tFin snap
          (C.wire.cAOut.encode bv)) →
      ∃ o' tail, C.wire.cOut.decode oBits = some (o', tail)) := by
  let hw0 := pos64 hs.1.1; letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  let nIO := authNIO n; let E := pqAuthEMF w; let EC := SdEC w hw0
  have htSF_max : 100 * (nIO + 1) + 40000000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWF := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSF_max hs.2.2.2.2
  have hbv_len : (C.wire.cAOut.encode bv).length ≤ authNIO n := by
    have h1 : (C.wire.cAOut.encode bv).length = 1 := by cases bv <;> rfl
    have h512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
    have hn := authNIO_ge_n n; omega
  have hinF := inOK_pqCanonHB_of_len_le hw0 hs.2.2.2.2 hbv_len
  have htDF := boolLay_ndesSlopeTD_le (nIO := nIO) hs.1.2 bv
  have hgF := C.hGen.finish (xb w hw0 C.R.finish)
  have hLayF : LayoutOK (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC C.R.finish) :=
    pqCanonLayoutOK C.hReq.2.2
  have hΔF := C.hHpFin c0 c1 hc0 hc1
  have ⟨hFitsF, hPO, hExF⟩ := C.hFin c0 c1 s bv hc0 hc1 hsum hR
  have htBF := Nat.add_le_add_left hExF (35 * C.R.finish.cost)
  let pc := natFinishPC hw0 (pqCanonFB w nIO) (compReq E EC C.R.finish) C.xFin
    (compLen E EC C.R.finish) (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    boolLay (layW_bool w) C.SR_out 3
  have hdsBits := desSerOKG_of_V (O := pqAtomicOps) (A := SdReS w hw0) (cm := C.R.finish)
    (natDesSerOK_finishVR_at (I := kiSdJ w hw0) hw0 RAMMacros.none sEnc (pqCanonFB w nIO)
      (pqCanonHB w nIO) 3 (compReq E EC C.R.finish) (C.hp2 c0 c1) (hm S b n) C.xFin
      (compLen E EC C.R.finish) (35 * C.R.finish.cost + C.xFin) (70 * (nIO + 1) + 30000)
      (100 * (nIO + 1) + 40000000) boolLay (layW_bool w) rfl C.SR_out
      (compileComp w E EC C.R.finish pc.offs pc.dst pc.pre.length) (hgF.toGenOKCF.1 _ _ _)
      (fun bs' o => bs' = C.SR_out.bits o ∧ C.POut o) C.POut
      (fun v => v ∈ gsupp (kiSdJ w hw0) (SdReS w hw0)
        (wireEval C.R.finish (.cons s (.cons bv .nil))))
      hPO hWF hLayF hΔF C.hFinSer (fun o ho => ⟨rfl, hPO o ho⟩) snap s hInv
      (C.wire.cAOut.encode bv) hinF (bool_layEnc bv).symm
      (bool_layOK bv) trivial htDF)
  have hPhaseBits := phaseOKG_of_genOKCF (fuel := phaseFuel 35 pc C.R.finish) hgF.toGenOKCF pc le_rfl
    snap (C.wire.cAOut.encode bv) (.cons s (.cons bv .nil)) htBF le_rfl id
    (fun (p : List Bool × RAMSnapshot numRegs) o => p.1 = C.SR_out.bits o ∧ C.POut o) hdsBits hFitsF
  have hFinTouched := natFin_phaseOKG_and_touched_at (I := kiSdJ w hw0) (B := spB S b n) hw0
    RAMMacros.none sEnc (SdReS w hw0) E EC (pqCanonFB w nIO) (pqCanonHB w nIO) 3
    (compReq E EC C.R.finish) (C.hp2 c0 c1) (hm S b n) C.xFin (35 * C.R.finish.cost + C.xFin)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000) (phaseFuel 35 pc C.R.finish)
    (pqCanonHm_add_ts_le S b (n := n) htSF_max) boolLay (layW_bool w) rfl C.SR_out C.hSR_out_t
    C.R.finish hgF le_rfl (C.wire.withBridge (wireBridgeT (kiSdJ w hw0))).cOut.decodeOut
    C.POut (b := bv) (s := s) hPO hWF hLayF hΔF C.hFinSer (fun o ho => (C.hFinDec o ho).2) snap
  refine ⟨?_, fun hsnap_tch oBits c_end ho => ?_, fun {oBits c_end} ho => ?_⟩
  · dsimp only [R0, compileRedB, mkTransducer]
    rw [C.hRC]; dsimp only [natRC]
    exact phaseOKG_mono_rel hPhaseBits fun _ o ⟨heq, ho⟩ => by rw [heq]; exact (C.hFinDec o ho).2
  · dsimp only [R0, compileRedB, mkTransducer] at ho
    rw [C.hRC] at ho; dsimp only [natRC] at ho
    exact (hFinTouched hsnap_tch hInv (C.wire.cAOut.encode bv) hinF (bool_layEnc bv).symm
      (bool_layOK bv) trivial htDF htBF le_rfl hFitsF).2 ho
  · dsimp only [R0, compileRedB, mkTransducer] at ho
    rw [C.hRC] at ho; dsimp only [natRC] at ho
    obtain ⟨out', c', hsome, -, -, o, -, -, hout⟩ :=
      phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (SdReS w hw0)
        (fun _ _ => True) _ _ snap (C.wire.cAOut.encode bv) C.R.finish (.cons s (.cons bv .nil)) id _
        hPhaseBits (compQFit_true _ _ _) (wireAnsPred (SdReS w hw0))
        (fun _ _ _ _ hy => hy) (some (oBits, c_end)) ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
    dsimp only at hout
    exact ⟨o, [], by rw [hout.1]; exact (C.hFinDec o hout.2).1⟩

set_option linter.style.haveILetI false in
theorem toKernelSim1 (C : SigGdhCoreInst S b w n hs rIn out)
    (Rd : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S)
      rIn .unit .bool out)
    (hR : C.R = reSampR (pqBaseSampFn w (pos64 hs.1.1)) Rd)
    (Ans' : AnsPred SdI)
    (hSub : ∀ g x y, Ans' g x y → SdReS w (pos64 hs.1.1) g x y)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ n) oa)
    (x : rIn.denote) (hx : (C.cIn.encode x).length ≤ authNIO n) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (pos64 hs.1.1)) Ans' Rd
      C.wire C.red w b.q_total oa x := by
  let hw0 := pos64 hs.1.1; letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  unfold KernelSim1 KernelSim1Aux
  rw [← hR]
  exact kernel_eq_phasesR_reach2 C.R w RAMMacros.none sEnc (SdReS w hw0)
    (fun t => ((authGame S).encQ t).length ≤ n)
    (compilePhase w (pqAuthEMF w) (SdEC w hw0) C.rc.init C.R.init)
    (compilePhase w (pqAuthEMF w) (SdEC w hw0) C.rc.step C.R.handle)
    (compilePhase w (pqAuthEMF w) (SdEC w hw0) C.rc.fin C.R.finish)
    (phaseFuel 35 C.rc.init C.R.init) (phaseFuel 35 C.rc.step C.R.handle)
    (phaseFuel 35 C.rc.fin C.R.finish) (sigGdhKs b n C.sp)
    (C.wire.withBridge (wireBridgeT (kiSdJ w hw0))) C.inv2 C.Reach x b.q_total
    (authKindCounts b 0) (authKindCounts b 1) (C.hInitReach x hx)
    (fun c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR' v hv =>
      ((C.hStep c0 c1 s t hc0 hc1 hklt hk0 hk1 ht hR').2.1 v hv).2.1)
    (C.init_core x hx).1
    (fun c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hInv hR' =>
      (C.step_core snap s t hc0 hc1 hklt hk0 hk1 ht hInv hR').1)
    (fun c0 c1 snap s bv hc0 hc1 hsum hInv hR' => (C.fin_core snap s bv hc0 hc1 hsum hInv hR').1)
    (fun _ => oa) (fun _ => hQ) (fun _ => hQ0) (fun _ => hQ1) (fun _ => hFit)
    (implA (kiSdJ w hw0) Ans') (fun g x' y hy => hSub g x' y (answersIn_implA Ans' g x' y hy))

set_option linter.style.haveILetI false in
theorem chain_halts_and_honestResp (C : SigGdhCoreInst S b w n hs rIn out) :
    let q_off := b.q_ro + b.q_roRoot
    let nIO := authNIO n
    RAMHandleChainHaltsByKind C.wire C.red w RAMMacros.none 2 b.q_total (authKindCounts b)
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQFix S b q_off)
      n nIO (canonSpace S b q_off nIO) pqChalAnsBudget ∧
    RAMHandleChainHonestResp C.wire C.red w RAMMacros.none 2 b.q_total (authKindCounts b)
      n C.InHon SigDdhAnsHonest := by
  let hw0 := pos64 hs.1.1; letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  let q_off := b.q_ro + b.q_roRoot; let nIO := authNIO n; let Sp := spB S b n
  let e := (kiSdWS w hw0).wireIso
  let AnsS : AnsPred (kiSdJ w hw0) := SdShReS w hw0
  let Inv := fun (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : C.R.σ.denote) =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
    C.inv2 (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) snap s
  let Rch := fun (k : ℕ) (rem : Fin 2 → ℕ) (s : C.R.σ.denote) =>
    rem 0 ≤ authKindCounts b 0 ∧ rem 1 ≤ authKindCounts b 1 ∧
    (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1) + k ≤ b.q_total ∧
    C.Reach (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) s
  have hShortToAns := sigDdh_shortAnsAt_to_reSampAns w hw0
  have hMonoI : ∀ x (hx : (C.cIn.encode x).length ≤ nIO),
      PhaseOKG w RAMMacros.none sEnc (SdReS w hw0) C.R0.initP C.R0.tInit
        (RAMSnapshot.empty numRegs) (C.cIn.encode x) C.R.init (.cons x .nil) id
        (fun p z => (C.wire.withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
          Inv b.q_total (authKindCounts b) p.2 z.2) := fun x hx =>
    phaseOKG_mono_rel (C.init_core x hx).1 fun _ _ ⟨hd, hinv⟩ =>
      ⟨hd, le_rfl, le_rfl, by simp, by simpa only [Nat.sub_self] using hinv⟩
  have hGQ_step : ∀ k rem s (t : AuthQuery S) (kk : Fin 2),
      (authGame S).kind t = kk.val → 0 < rem kk → ((authGame S).encQ t).length ≤ n →
      Rch (k + 1) rem s →
      GuardedQueriesWithin (kiSdJ w hw0) AnsS SigDdhDomQ (fun _ => 1)
        (pqCanonQKind S b q_off kk) (wireEval C.R.handle (SdQEnv s t)) :=
    fun k rem s t kk hk hrem hlen ⟨hr0, hr1, hsum, hR2⟩ => by
      fin_cases kk
      · obtain ⟨hlt, hk0, _⟩ := rem_step_counts b hk hrem hr0 hr1 hsum
        exact C.hStepQ0 _ _ s t (hk0 hk) (Nat.sub_le _ _) hlt hk hlen hR2
      · exact C.hStepQ1 s t hk
  refine ⟨?_, ?_⟩
  · exact handleChainHaltsByKind_of_inv C.wire C.red w RAMMacros.none 2
      b.q_total (authKindCounts b) (pqCanonQFix S b q_off) (pqCanonQKind S b q_off)
      (pqCanonQFix S b q_off) n nIO Sp pqChalAnsBudget
      (fun k rem snap => (∀ a ∈ snap.touched, a < Sp) ∧ armGood Inv Rch k rem snap)
      (fun x hx => ramPhaseHaltsAt_of_phaseOKG_short_wireIso e w RAMMacros.none
        sEnc (SdReS w hw0) SigDdhDomQ _ _ (pqCanonQFix S b q_off) Sp
        pqChalAnsBudget _ _ C.R.init (.cons x .nil) id _ _ (hMonoI x hx) hShortToAns
        (guardedQueriesWithin_of_queries_zero AnsS SigDdhDomQ (pqCanonQFix S b q_off) _ _ C.hInitQ0)
        (fun ho => (C.init_core x hx).2 ho)
        (fun outBits _ v ht _ hvg hrel =>
          ⟨ht, ⟨(), outBits, rfl⟩, ht, v.2, hrel.2, le_rfl, le_rfl, by simp,
            by simpa only [Nat.sub_self] using C.hInitReach x hx v hvg⟩))
      (fun k rem snap ⟨hT, s, hI, hRc⟩ bv _ => by
        have hC := C.fin_core snap s bv (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) hI.2.2.2 hRc.2.2.2
        exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none
          sEnc (SdReS w hw0) SigDdhDomQ _ _ (pqCanonQFix S b q_off) Sp
          pqChalAnsBudget snap _ C.R.finish (.cons s (.cons bv .nil)) id _
          (fun oBits => ∃ o' tail, C.wire.cOut.decode oBits = some (o', tail)) _
          hC.1 hShortToAns (C.hFinQ _ _ s bv (Nat.sub_le _ _) (Nat.sub_le _ _) (by omega) hRc.2.2.2)
          (fun ho => ⟨hC.2.1 hT ho, hC.2.2 ho⟩) (fun _ _ _ ht hDec _ _ _ => ⟨ht, hDec⟩))
      (fun k rem snap ⟨hT, s, hI, hRc⟩ t kk hk hrem hlen => by
        obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
          rem_step_counts b hk hrem hI.1 hI.2.1 hI.2.2.1
        have hC := C.step_core snap s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen
          hI.2.2.2 hRc.2.2.2
        exact ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none
          sEnc (SdReS w hw0) SigDdhDomQ _ _ (pqCanonQKind S b q_off kk) Sp
          pqChalAnsBudget snap _ C.R.handle (SdQEnv s t) id _
          (fun oBits => oBits = BitCodec.encode ((authGame S).decR t oBits)) _
          (phaseOKG_mono_rel (Rel₂ := fun p v =>
              (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
                Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2)
            hC.1 fun _ _ ⟨hd, hN'⟩ => ⟨hd, hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩)
          hShortToAns (hGQ_step k rem s t kk hk hrem hlen hRc)
          (fun ho => ⟨hC.2.1 hT ho, hC.2.2 ho⟩)
          (fun _ _ v ht hCan _ hvg hrel =>
            ⟨ht, hCan, ht, v.2, hrel.2, hr0', hr1', hsum', by
              rw [he0, he1]
              exact ((C.hStep _ _ s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen
                hRc.2.2.2).2.1 v hvg).2.1⟩))
  · let Good_hon := fun k rem (snap : RAMSnapshot numRegs) =>
      ∃ s : C.R.σ.denote, Inv k rem snap s ∧ Rch k rem s ∧ C.HonSt s
    have hLoop : ∀ k rem snap, Good_hon k rem snap →
        RAMHandleLoopHonestResp C.wire C.red w RAMMacros.none 2 n SigDdhAnsHonest k rem snap := by
      intro k; induction k with
      | zero => intro _ _ _; trivial
      | succ k ih =>
          rintro rem snap ⟨s, hI, hRc, hSt⟩ t kk hk hrem hlen p hp
          obtain ⟨hlt, hk0, hk1, hr0', hr1', hsum', he0, he1⟩ :=
            rem_step_counts b hk hrem hI.1 hI.2.1 hI.2.2.1
          have hC := C.step_core snap s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen
            hI.2.2.2 hRc.2.2.2
          have hp' := evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
            (SdReS w hw0) SigDdhDomQ _ _ (pqCanonQKind S b q_off kk) pqChalAnsBudget
            SigDdhAnsHonest snap _ C.R.handle (SdQEnv s t) id _
            (fun oBits => oBits = BitCodec.encode ((authGame S).decR t oBits))
            (fun oBits snap' => oBits = BitCodec.encode ((authGame S).decR t oBits) ∧
              oBits.length ≤ n ∧ Good_hon k (Function.update rem kk (rem kk - 1)) snap')
            (phaseOKG_mono_rel (Rel₂ := fun p v =>
                (authGame S).decR t p.1 = (authCodec S).rdec t v.1 ∧
                  Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2)
              hC.1 fun _ _ ⟨hd, hN'⟩ => ⟨hd, hr0', hr1', hsum', by rw [he0, he1]; exact hN'⟩)
            sigDdhAnsHonest_shortAnsAt hShortToAns (hGQ_step k rem s t kk hk hrem hlen hRc)
            (fun ho => hC.2.2 ho)
            (fun oBits _ v hCan hvW hvg hrel => by
              obtain ⟨hlenR, hSt'⟩ :=
                C.hStepHon _ _ s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen hRc.2.2.2 hSt
                  v (supportWhere_sigDdhHonestR_sub_gsupp hw0 _ hvW)
              exact ⟨hCan, by rw [hCan, hrel.1]; exact hlenR, v.2, hrel.2,
                ⟨hr0', hr1', hsum', by
                  rw [he0, he1]
                  exact ((C.hStep _ _ s t (Nat.sub_le _ _) (Nat.sub_le _ _) hlt hk0 hk1 hlen
                    hRc.2.2.2).2.1 v hvg).2.1⟩, hSt'⟩) p hp
          exact ⟨hp'.1, hp'.2.1, ih _ _ hp'.2.2⟩
    intro x hx p₀ hp₀
    have hxFit := C.hInHonLen x hx
    exact hLoop b.q_total (authKindCounts b) p₀.2
      (evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc
        (SdReS w hw0) SigDdhDomQ _ _ (pqCanonQFix S b q_off) pqChalAnsBudget
        SigDdhAnsHonest (RAMSnapshot.empty numRegs) (C.cIn.encode x) C.R.init (.cons x .nil) id _
        (fun _ => True) (fun _ snap₀ => Good_hon b.q_total (authKindCounts b) snap₀)
        (hMonoI x hxFit) sigDdhAnsHonest_shortAnsAt hShortToAns
        (guardedQueriesWithin_of_queries_zero AnsS SigDdhDomQ (pqCanonQFix S b q_off) _ _ C.hInitQ0)
        (fun _ => trivial)
        (fun _ _ v _ hvW hvg hrel =>
          ⟨v.2, hrel.2, ⟨le_rfl, le_rfl, by simp,
              by simpa only [Nat.sub_self] using C.hInitReach x hxFit v hvg⟩,
            C.hInitHon x hx v (supportWhere_sigDdhHonestR_sub_gsupp hw0 _ hvW)⟩)
        p₀ hp₀)

theorem toCanonDom1 (C : SigGdhCoreInst S b w n hs rIn out)
    (Rd : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S)
      rIn .unit .bool out)
    (hR : C.R = reSampR (pqBaseSampFn w (pos64 hs.1.1)) Rd)
    (Ans' : AnsPred SdI)
    (hSub : ∀ g x y, Ans' g x y → SdReS w (pos64 hs.1.1) g x y)
    (Q_dom : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : AllGameQueries
      (fun t => ((authGame S).encQ t).length ≤ n) oa)
    (x : rIn.denote) (hx : (C.cIn.encode x).length ≤ authNIO n)
    (hQI : compQFit (I := kiSdJ w (pos64 hs.1.1)) Ans' Q_dom C.R.init (.cons x .nil))
    (hQS : ∀ c0 c1 s (t : AuthQuery S),
      c0 + c1 < b.q_total → c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
      ((authGame S).kind t = 0 → c0 < authKindCounts b 0) →
      ((authGame S).kind t ≠ 0 → c1 < authKindCounts b 1) →
      ((authGame S).encQ t).length ≤ n → C.Reach c0 c1 s →
      compQFit (I := kiSdJ w (pos64 hs.1.1)) Ans' Q_dom C.R.handle
        (SdQEnv s t))
    (hQF : ∀ c0 c1 s bv, c0 ≤ authKindCounts b 0 → c1 ≤ authKindCounts b 1 →
      c0 + c1 ≤ b.q_total → C.Reach c0 c1 s →
      compQFit (I := kiSdJ w (pos64 hs.1.1)) Ans' Q_dom C.R.finish (.cons s (.cons bv .nil))) :
    CanonDom1 (pqBaseSampFn w (pos64 hs.1.1)) Ans' Q_dom Rd oa x := by
  let hw0 := pos64 hs.1.1
  have hgw := wireRedR_queriesWithin_reach2 (I := kiSdJ w hw0) (aOut := .bool) Ans' Q_dom C.R
    (authGame S) (fun t => ((authGame S).encQ t).length ≤ n) C.Reach x b.q_total
    (authKindCounts b 0) (authKindCounts b 1)
    (fun v hv => C.hInitReach x hx v (gsupp_mono_ans (I₁ := kiSdJ w hw0) hSub _ hv))
    (fun c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR' v hv =>
      ((C.hStep c0 c1 s t hc0 hc1 hklt hk0 hk1 ht hR').2.1 v
        (gsupp_mono_ans (I₁ := kiSdJ w hw0) hSub _ hv)).2.1)
    hQI (fun c0 c1 t s => hQS c0 c1 s t) hQF oa hQ hQ0 hQ1 hFit
  rw [hR] at hgw
  exact ⟨hgw⟩

end SigGdhCoreInst

/-! ### 2c. Polymorphic Truncation Emulation & `queryCaps` Closer for All `SigDdh` Arms -/

section SigDdhQueryCaps

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle pqAuthChalIface pqAuthSigAndDdhIface

abbrev sdQ (q : SdSpec.Domain) : OracleComp SdSpec (SdSpec.Range q) :=
  liftM (SdSpec.query q)

@[expose] def assocSigDdhPred (p : ChSpec.Domain → Bool) : SdSpec.Domain → Bool
  | .inl (.inl _) => false
  | .inl (.inr q) => p (.inl q)
  | .inr q => p (.inr q)

@[expose] def truncChalAns : (q : SdSpec.Domain) → SdSpec.Range q → SdSpec.Range q
  | .inl (.inl _), v => v
  | .inl (.inr q), v =>
      match q, v with
      | .x25519 _ _, y | .x25519Base _, y | .pow8 _, y | .sigPkGen _, y => y.take 32
      | .isCanonical _, y | .sigVerify _ _ _, y => y
      | .sigSign _ _ _, y => y.take 64
      | .kemKeyGen _, y => (y.1.take 1568, y.2.take 3168)
      | .kemEncaps _ _, none => none
      | .kemEncaps _ _, some p => some (p.1.take 32, p.2.take 1568)
      | .kemDecaps _ _, none => none
      | .kemDecaps _ _, some s => some (s.take 32)
      | .hkdfDerive96 _, ⟨rk, ckA, ckB⟩ => ⟨rk.take 32, ckA.take 32, ckB.take 32⟩
      | .rootCreateChain _ _, y | .chainKdfSeed _, y | .chainKdfNext _, y
      | .spqrInitSend _ _, y | .spqrInitRecv _ _, y | .deriveMsgKeys _ _, y
      | .aeadEnc _ _ _, y | .aeadDec _ _ _, y => y
  | .inr (.inl (.sign _)), v => v.take 64
  | .inr (.inr _), v => v

@[expose] def truncChalImpl : QueryImpl SdSpec (OracleComp SdSpec)
  | .inl (.inr (.isCanonical x)) =>
      let ok := decide (x.length = 32)
      (fun y => ok && y) <$> sdQ (.inl (.inr (.isCanonical (if ok then x else []))))
  | .inr (.inr (X, Y, Z)) =>
      let ok := decide (X.length = 32) && decide (Y.length = 32)
      (fun y => ok && y) <$> sdQ (.inr (.inr (if ok then (X, Y, Z) else ([], [], Z))))
  | q => truncChalAns q <$> sdQ q

private theorem simulateQ_liftM_query_eq {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) (q : spec₁.Domain) :
    simulateQ impl (liftM (spec₁.query q) : OracleComp spec₁ (spec₁.Range q)) = impl q := by
  simp

private theorem isQueryBoundP_simulateQ_truncChalImpl (p : SdSpec.Domain → Bool)
    (hpCan : ∀ x, p (.inl (.inr (.isCanonical x))) = p (.inl (.inr (.isCanonical []))))
    (hpDdh : ∀ X Y Z, p (.inr (.inr (X, Y, Z))) = p (.inr (.inr ([], [], Z))))
    {α : Type} (oa : OracleComp SdSpec α) {m : ℕ}
    (h : IsQueryBoundP oa (fun q => p q = true) m) :
    IsQueryBoundP (simulateQ truncChalImpl oa) (fun q => p q = true) m := by
  have hStep : ∀ (q q' : SdSpec.Domain) (fn : SdSpec.Range q' → SdSpec.Range q)
      (mx : SdSpec.Range q → OracleComp SdSpec α) {m : ℕ}, p q' = p q →
      (∀ u k, IsQueryBoundP (mx u) (fun r => p r = true) k →
        IsQueryBoundP (simulateQ truncChalImpl (mx u)) (fun r => p r = true) k) →
      IsQueryBoundP (sdQ q >>= mx) (fun r => p r = true) m →
      IsQueryBoundP ((fn <$> sdQ q') >>= fun u => simulateQ truncChalImpl (mx u))
        (fun r => p r = true) m := fun q q' fn mx _ hpq ih0 h0 => by
    rw [bind_map_left]; rw [OracleComp.isQueryBoundP_query_bind_iff] at h0 ⊢; rw [hpq]
    by_cases hp : p q = true
    · simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at h0 ⊢
      exact ⟨h0.1, fun raw => ih0 (fn raw) _ (h0.2 (fn raw))⟩
    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, not_false_eq_true,
        true_or, ↓reduceIte, true_and] at h0 ⊢
      exact fun raw => ih0 (fn raw) _ (h0 (fn raw))
  induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind q mx ih =>
      rw [simulateQ_query_bind]
      rcases q with (_ | pq) | (_ | ⟨X, Y, Z⟩)
      · exact hStep _ _ _ mx rfl (fun u _ => ih u) h
      · cases pq with
        | isCanonical x =>
            exact hStep _ _ _ mx (by split_ifs <;> [rfl; exact (hpCan x).symm]) (fun u _ => ih u) h
        | _ => exact hStep _ _ _ mx rfl (fun u _ => ih u) h
      · exact hStep _ _ _ mx rfl (fun u _ => ih u) h
      · exact hStep _ _ _ mx (by split_ifs <;> [rfl; exact (hpDdh X Y Z).symm]) (fun u _ => ih u) h

private theorem liftP_query_bind_sigDdh {α : Type} (u : unifSpec.Domain)
    (g : unifSpec.Range u → ProbComp α) :
    SdI.liftP (liftM (unifSpec.query u) >>= g) =
      sdQ (.inl (.inl u)) >>= fun v => SdI.liftP (g v) := by
  dsimp only [Iface.liftP]; rw [simulateQ_query_bind]; rfl

private theorem canonAuTruncQuery_eval_eq_simulateQ_trunc (W : CanonWidths)
    {Γ : List SdT} (g : SdI.Tag) (e : AtExpr Γ (SdI.dom g)) (ρ : Env Γ) :
    (canonAuTruncQuery W g e).eval ρ =
      simulateQ truncChalImpl ((canonAuthSigDdhQuery W g e).eval ρ) := by
  have hTruncLeaf : ∀ {pt : PTag} {Δ} (e' : AtExpr Δ (SdI.dom (.inl (.inl pt))))
      (_hnc : pt ≠ .isCanonical) (ρ' : Env Δ),
      (truncQ (Comp.query (I := SdI) (.inl (.inl pt)) e')).eval ρ' =
        simulateQ truncChalImpl ((Comp.query (I := SdI) (.inl (.inl pt)) e').eval ρ') := by
    intro pt Δ e' hnc ρ'
    change ((pt.dec (ℓ := 0) (Pt := Empty) (e'.eval ρ') <$>
        sdQ (.inl (.inr (pt.enc (ℓ := 0) (Pt := Empty) (e'.eval ρ'))))) >>=
        fun x => pure ((truncE (SdI.cod (.inl (.inl pt))) (.var .zero)).eval (.cons x ρ'))) =
      simulateQ truncChalImpl (pt.dec (ℓ := 0) (Pt := Empty) (e'.eval ρ') <$>
        sdQ (.inl (.inr (pt.enc (ℓ := 0) (Pt := Empty) (e'.eval ρ')))))
    rw [simulateQ_map, simulateQ_liftM_query_eq, bind_map_left]
    have himpl : truncChalImpl (.inl (.inr (pt.enc (ℓ := 0) (Pt := Empty) (e'.eval ρ')))) =
        truncChalAns (.inl (.inr (pt.enc (ℓ := 0) (Pt := Empty) (e'.eval ρ')))) <$>
          sdQ (.inl (.inr (pt.enc (ℓ := 0) (Pt := Empty) (e'.eval ρ')))) := by
      cases pt <;> first | exact absurd rfl hnc | rfl
    rw [himpl, _root_.Functor.map_map, map_eq_bind_pure_comp]
    congr 1; funext r; dsimp only [Function.comp]; congr 1; rw [truncE_eval_eq_truncVal]
    cases pt with
    | isCanonical => exact absurd rfl hnc
    | kemEncaps | kemDecaps => cases r <;> rfl
    | hkdfDerive96 _ => cases r; rfl
    | _ => rfl
  have hIdFm : ∀ (fm' : FirstMsgPTag) {Δ} (e' : AtExpr Δ (SdI.dom (.inl (.inr fm')))) (ρ' : Env Δ),
      simulateQ truncChalImpl ((Comp.query (I := SdI) (.inl (.inr fm')) e').eval ρ') =
        (Comp.query (I := SdI) (.inl (.inr fm')) e').eval ρ' := by
    intro fm' Δ e' ρ'
    change simulateQ truncChalImpl (fm'.dec (e'.eval ρ') <$> sdQ (.inl (.inr (fm'.enc (e'.eval ρ'))))) = _
    rw [simulateQ_map, simulateQ_liftM_query_eq]
    have himpl : truncChalImpl (.inl (.inr (fm'.enc (e'.eval ρ')))) =
        sdQ (.inl (.inr (fm'.enc (e'.eval ρ')))) := by
      cases fm' <;> (dsimp only [FirstMsgPTag.enc, truncChalImpl, truncChalAns]; exact id_map _)
    rw [himpl]; rfl
  have hBindRetFm : ∀ (fm' : FirstMsgPTag) {t}
      (e₁ : AtExpr Γ (SdI.dom (.inl (.inr fm')))) (e₂ : AtExpr (SdI.cod (.inl (.inr fm')) :: Γ) t),
      simulateQ truncChalImpl
          ((Comp.bind (Comp.query (I := SdI) (.inl (.inr fm')) e₁) (.ret e₂)).eval ρ) =
        (Comp.bind (Comp.query (I := SdI) (.inl (.inr fm')) e₁) (.ret e₂)).eval ρ :=
    fun fm' _ e₁ e₂ => by
      change simulateQ truncChalImpl ((Comp.query (I := SdI) (.inl (.inr fm')) e₁).eval ρ >>=
        fun x => pure (e₂.eval (.cons x ρ))) = _
      simp only [simulateQ_bind, simulateQ_pure, hIdFm]; rfl
  rcases g with (pt | fm) | (m | ⟨⟩)
  · cases pt with
    | isCanonical =>
        let x : Bytes := e.eval ρ; let ok : Bool := decide (x.length = 32)
        change (((id : Bool → Bool) <$> sdQ (.inl (.inr (.isCanonical (if ok then x else []))))) >>=
            fun y => pure (ok && y)) =
          simulateQ truncChalImpl ((id : Bool → Bool) <$> sdQ (.inl (.inr (.isCanonical x))))
        rw [id_map, id_map, simulateQ_liftM_query_eq]
        dsimp only [truncChalImpl]; rw [map_eq_bind_pure_comp]; rfl
    | sigSign m => exact hTruncLeaf (pt := .sigSign W.sig) (widenSigDom m W.sig e) (by nofun) ρ
    | sigVerify m => exact hTruncLeaf (pt := .sigVerify W.sig) (widenSigDom m W.sig e) (by nofun) ρ
    | hkdfDerive96 m => exact hTruncLeaf (pt := .hkdfDerive96 W.hkdf) (widenPBE m W.hkdf e) (by nofun) ρ
    | _ => exact hTruncLeaf e (by nofun) ρ
  · cases fm with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ => exact (hIdFm _ _ ρ).symm
    | spqrInitSend _ _ =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
        split_ifs with h; · obtain ⟨rfl, rfl⟩ := h; exact (hIdFm _ _ ρ).symm
        · exact (hBindRetFm _ _ _).symm
    | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
        dsimp only [canonAuTruncQuery, canonKiTruncQuery, canonAuthSigDdhQuery, canonAuthPTagQuery]
        split_ifs with h; · subst h; exact (hIdFm _ _ ρ).symm
        · exact (hBindRetFm _ _ _).symm
  · dsimp only [canonAuTruncQuery, canonKiTruncQuery, truncQ, canonAuthSigDdhQuery]
    change (((fun r => r) <$> sdQ (.inr (.inl (.sign ((widenPBE m W.sig e).eval ρ))))) >>=
      fun x => pure ((truncE (PBT 64) (.var .zero)).eval (.cons x ρ))) =
      simulateQ truncChalImpl ((fun r => r) <$> sdQ (.inr (.inl (.sign ((widenPBE m W.sig e).eval ρ)))))
    rw [simulateQ_map, simulateQ_liftM_query_eq, bind_map_left]
    dsimp only [truncChalImpl]; rw [_root_.Functor.map_map, map_eq_bind_pure_comp]; rfl
  · rcases hEq : (e.eval ρ : Bytes × Bytes × Bytes) with ⟨X, Y, Z⟩
    dsimp only [canonAuTruncQuery, canonAuthSigDdhQuery]
    change (((id : Bool → Bool) <$> sdQ (.inr (.inr
        (if decide ((e.eval ρ).1.length = 32) && decide ((e.eval ρ).2.1.length = 32)
          then e.eval ρ else ([], [], (e.eval ρ).2.2))))) >>=
      fun y => pure ((decide ((e.eval ρ).1.length = 32) && decide ((e.eval ρ).2.1.length = 32)) && y)) =
      simulateQ truncChalImpl ((id : Bool → Bool) <$> sdQ (.inr (.inr (e.eval ρ))))
    rw [hEq, id_map, id_map, simulateQ_liftM_query_eq]
    dsimp only [truncChalImpl]; rw [map_eq_bind_pure_comp]; rfl

private theorem canonAuTruncC_eval_eq_simulateQ_trunc (W : CanonWidths) :
    ∀ {Γ : List SdT} {t : SdT} (c : SdComp Γ t) (ρ : Env Γ),
      (canonAuTruncC W c).eval ρ = simulateQ truncChalImpl ((canonAuthSigDdhC W c).eval ρ) := by
  have hMR : MonadRel (M := OracleComp SdSpec) (fun m₁ m₂ => m₁ = simulateQ truncChalImpl m₂) :=
    ⟨fun _ => by simp, fun hm hf => by rw [simulateQ_bind, hm]; congr 1; funext x; exact hf x⟩
  have hU : ∀ {α} (m : ProbComp α), simulateQ truncChalImpl (SdI.liftP m) = SdI.liftP m := by
    intro α m; induction m using OracleComp.inductionOn with
    | pure _ => simp [Iface.liftP]
    | query_bind u _ ih =>
        rw [liftP_query_bind_sigDdh, simulateQ_bind, simulateQ_liftM_query_eq]
        dsimp only [truncChalImpl, truncChalAns]; rw [bind_map_left]; congr 1; funext v; exact ih v
  intro Γ t c; induction c with
  | ret _ => intro _; simp [canonAuTruncC, canonAuthSigDdhC, mapQueryComp]
  | sample _ _ => intro _; exact (hU _).symm
  | query g e => intro ρ; exact canonAuTruncQuery_eval_eq_simulateQ_trunc W g e ρ
  | bind _ _ ihc ihk => intro ρ; exact hMR.bind (ihc ρ) fun x => ihk (.cons x ρ)
  | ite b _ _ ihc ihd => intro ρ; simp only [canonAuTruncC, canonAuthSigDdhC, mapQueryComp, Comp.eval]; cases b.eval ρ <;> [exact ihd ρ; exact ihc ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; simp only [canonAuTruncC, canonAuthSigDdhC, mapQueryComp, Comp.eval]; cases e.eval ρ <;> [exact ihn ρ; exact ihs (.cons _ ρ)]
  | caseSum e _ _ ihl ihr => intro ρ; simp only [canonAuTruncC, canonAuthSigDdhC, mapQueryComp, Comp.eval]; cases e.eval ρ <;> [exact ihl (.cons _ ρ); exact ihr (.cons _ ρ)]
  | iter m e _ ih => intro ρ; exact hMR.iterM (fun x => ih (.cons x ρ)) m (e.eval ρ)
  | findM K l _ ih => intro ρ; exact hMR.findML (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | anyM K l _ ih => intro ρ; exact hMR.anyML (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | mapM K l _ ih => intro ρ; exact hMR.mapML (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | consumeFirstM K l _ mk ih => intro ρ; exact hMR.consumeFirstML (fun x => mk.eval (.cons x ρ)) (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | foldM K l z _ ih => intro ρ; exact hMR.foldML (fun x a => ih (.cons x (.cons a ρ))) ((l.eval ρ).take K) (z.eval ρ)

private theorem canonAuTruncR_eval_eq_simulateQ_trunc {κ : Type} {G : OracleSpec.{0, 0} κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : SdT}
    (W : CanonWidths) (R : CostedReduction pqAtomicOps SdI G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (canonAuTruncR W R).eval Adv x = simulateQ truncChalImpl ((canonAuthSigDdhR W R).eval Adv x) := by
  have hSimAdv : ∀ {α σ : Type} (h₁ h₂ : QueryImpl (unifSpec + G) (StateT σ (OracleComp SdSpec)))
      (_hh : ∀ q s, (h₁ q).run s = simulateQ truncChalImpl ((h₂ q).run s))
      (m : OracleComp (unifSpec + G) α) (s : σ),
      (simulateQ h₁ m).run s = simulateQ truncChalImpl ((simulateQ h₂ m).run s) := by
    intro α σ h₁ h₂ hh m; induction m using OracleComp.inductionOn with
    | pure _ => intro _; simp
    | query_bind q k ih =>
        intro s
        have hr : ∀ h : QueryImpl (unifSpec + G) (StateT σ (OracleComp SdSpec)),
            (simulateQ h (liftM ((unifSpec + G).query q) >>= k)).run s =
              (h q).run s >>= fun p => (simulateQ h (k p.1)).run p.2 := fun _ => by
          rw [simulateQ_query_bind, StateT.run_bind]; rfl
        rw [hr h₁, hr h₂, simulateQ_bind, hh q s]; congr 1; funext p; exact ih p.1 p.2
  dsimp only [CostedReduction.eval, CostedReduction.impl, canonAuTruncR, canonAuthSigDdhR, mapQueryRed]
  change (canonAuTruncC W R.init).eval (.cons x .nil) >>= _ =
    simulateQ truncChalImpl ((canonAuthSigDdhC W R.init).eval (.cons x .nil) >>= _)
  rw [simulateQ_bind, canonAuTruncC_eval_eq_simulateQ_trunc W R.init]
  congr 1; funext st0
  have hh : ∀ (q : (unifSpec + G).Domain) (s : R.σ.denote),
      (handlerImpl (C := Cd) (canonAuTruncC W R.handle) q).run s =
        simulateQ truncChalImpl ((handlerImpl (C := Cd) (canonAuthSigDdhC W R.handle) q).run s) := fun q s => by
    rcases q with u | _
    · have hu : ∀ (c : SdComp [R.σ, Cd.Q] (.prod Cd.R R.σ)),
          (handlerImpl (C := Cd) c (.inl u)).run s = sdQ (.inl (.inl u)) >>= fun v => pure (v, s) := fun _ => by
        simp [handlerImpl, StateT.run_lift]; rfl
      rw [hu, hu, simulateQ_bind, simulateQ_liftM_query_eq]
      dsimp only [truncChalImpl, truncChalAns]; rw [bind_map_left]; rfl
    · simp only [handlerImpl, StateT.run_mk, simulateQ_bind,
        canonAuTruncC_eval_eq_simulateQ_trunc W R.handle]; simp
  change ((simulateQ (handlerImpl (canonAuTruncC W R.handle)) (Adv st0.1)).run st0.2 >>=
      fun res => (canonAuTruncC W R.finish).eval (.cons res.2 (.cons res.1 .nil))) =
    simulateQ truncChalImpl
      ((simulateQ (handlerImpl (canonAuthSigDdhC W R.handle)) (Adv st0.1)).run st0.2 >>=
        fun res => (canonAuthSigDdhC W R.finish).eval (.cons res.2 (.cons res.1 .nil)))
  rw [simulateQ_bind, hSimAdv _ _ hh (Adv st0.1) st0.2]
  congr 1; funext res; exact canonAuTruncC_eval_eq_simulateQ_trunc W R.finish _

private structure QPres (P : SdSpec.Domain → Prop) [DecidablePred P]
    {α : Type} (m₁ m₂ : OracleComp SdSpec α) : Prop where
  run : ∀ {β : Type} (ob₁ ob₂ : α → OracleComp SdSpec β),
    (∀ y ∈ support m₂, ∀ k', IsQueryBoundP (ob₂ y) P k' → IsQueryBoundP (ob₁ y) P k') →
    ∀ k, IsQueryBoundP (m₂ >>= ob₂) P k → IsQueryBoundP (m₁ >>= ob₁) P k

private theorem QPres.pure {P : SdSpec.Domain → Prop} [DecidablePred P] {α : Type} {a : α} :
    QPres P (pure a) (pure a) := ⟨fun _ _ hob k h => by
  simp only [pure_bind] at h ⊢; exact hob a (by simp) k h⟩

private theorem QPres.bind {P : SdSpec.Domain → Prop} [DecidablePred P]
    {α β : Type} {m₁ m₂ : OracleComp SdSpec α} {f₁ f₂ : α → OracleComp SdSpec β}
    (hm : QPres P m₁ m₂) (hf : ∀ x ∈ support m₂, QPres P (f₁ x) (f₂ x)) :
    QPres P (m₁ >>= f₁) (m₂ >>= f₂) := ⟨fun ob₁ ob₂ hob k h => by
  rw [bind_assoc] at h ⊢
  exact hm.run _ _ (fun x hx k' => (hf x hx).run ob₁ ob₂ (fun y hy =>
    hob y (by simp only [mem_support_bind_iff]; exact ⟨x, hx, hy⟩)) k') k h⟩

private theorem isQueryBoundP_liftP_bind_of_supp {α : Type}
    (P : SdSpec.Domain → Prop) [DecidablePred P]
    (hInl : ∀ u, ¬ P (.inl (.inl u))) (m₁ m₂ : ProbComp α) (hSupp : support m₁ ⊆ support m₂) :
    QPres P (SdI.liftP m₁) (SdI.liftP m₂) := by
  have hEq : ∀ (m : ProbComp α), support (SdI.liftP m) = support m := fun m => by
    induction m using OracleComp.inductionOn with
    | pure _ => simp [Iface.liftP]
    | query_bind u _ ih =>
        rw [liftP_query_bind_sigDdh]; ext y
        simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and]
        exact exists_congr fun v => Set.ext_iff.mp (ih v) y
  have hL : ∀ {β} (m : ProbComp α) (f : α → OracleComp SdSpec β) k,
      IsQueryBoundP (SdI.liftP m >>= f) P k ↔ ∀ a ∈ support m, IsQueryBoundP (f a) P k := fun m f k => by
    induction m using OracleComp.inductionOn with
    | pure _ => simp [Iface.liftP]
    | query_bind u _ ih =>
        rw [liftP_query_bind_sigDdh, bind_assoc, isQueryBoundP_query_bind_iff]
        simp only [hInl u, not_false_eq_true, true_or, ↓reduceIte, true_and,
          mem_support_bind_iff, support_query, Set.mem_univ, true_and]
        exact ⟨fun h a ⟨v, hv⟩ => (ih v).mp (h v) a hv, fun h v => (ih v).mpr (fun a ha => h a ⟨v, ha⟩)⟩
  refine ⟨fun ob₁ ob₂ hob k h2 => ?_⟩
  rw [hL] at h2 ⊢; intro a ha; exact hob a (by rw [hEq]; exact hSupp ha) k (h2 a (hSupp ha))

private theorem isQueryBoundP_reSampC_of_eval (f : SampFn SdI)
    (hf : ∀ s x, support (f s x) = support (SdI.smp.samp s x))
    (P : SdSpec.Domain → Prop) [DecidablePred P] (hInl : ∀ u, ¬ P (.inl (.inl u))) :
    ∀ {Γ t} (c : SdComp Γ t) (ρ : Env Γ), QPres P ((reSampC f c).eval ρ) (c.eval ρ) := by
  have hMR : MonadRel (M := OracleComp SdSpec) (QPres P) :=
    ⟨fun _ => QPres.pure, fun hm hf => QPres.bind hm fun x _ => hf x⟩
  intro Γ t c; induction c with
  | ret _ => intro _; exact QPres.pure
  | sample s e => intro ρ; exact isQueryBoundP_liftP_bind_of_supp P hInl _ _ (by change support (f s (e.eval ρ)) ⊆ _; rw [hf])
  | query g e =>
      intro ρ; refine ⟨fun ob₁ ob₂ hob k h2 => ?_⟩
      dsimp only [reSampC, Comp.eval, reSampI] at h2 ⊢
      rw [bind_map_left, isQueryBoundP_query_bind_iff] at h2 ⊢
      have hmem : ∀ raw, SdI.dec g (e.eval ρ) raw ∈ support ((Comp.query (I := SdI) g e).eval ρ) := fun raw => by
        change SdI.dec g (e.eval ρ) raw ∈ support (SdI.dec g (e.eval ρ) <$> sdQ (SdI.enc g (e.eval ρ)))
        rw [support_map]; exact ⟨raw, by simp, rfl⟩
      by_cases hp : P (SdI.enc g (e.eval ρ))
      · simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at h2 ⊢
        exact ⟨h2.1, fun raw => hob _ (hmem raw) (k - 1) (h2.2 raw)⟩
      · simp only [hp, not_false_eq_true, true_or, ↓reduceIte, true_and] at h2 ⊢
        exact fun raw => hob _ (hmem raw) k (h2 raw)
  | bind _ _ ihc ihk => intro ρ; exact hMR.bind (ihc ρ) fun x => ihk (.cons x ρ)
  | ite b _ _ ihc ihd => intro ρ; dsimp only [reSampC, Comp.eval]; cases b.eval ρ <;> [exact ihd ρ; exact ihc ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; dsimp only [reSampC, Comp.eval]; cases e.eval ρ <;> [exact ihn ρ; exact ihs (.cons _ ρ)]
  | caseSum e _ _ ihl ihr => intro ρ; dsimp only [reSampC, Comp.eval]; cases e.eval ρ <;> [exact ihl (.cons _ ρ); exact ihr (.cons _ ρ)]
  | iter n e _ ih => intro ρ; exact hMR.iterM (fun x => ih (.cons x ρ)) n (e.eval ρ)
  | findM K l _ ih => intro ρ; exact hMR.findML (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | anyM K l _ ih => intro ρ; exact hMR.anyML (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | mapM K l _ ih => intro ρ; exact hMR.mapML (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | consumeFirstM K l _ mk ih => intro ρ; exact hMR.consumeFirstML (fun x => mk.eval (.cons x ρ)) (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | foldM K l z _ ih => intro ρ; exact hMR.foldML (fun x a => ih (.cons x (.cons a ρ))) ((l.eval ρ).take K) (z.eval ρ)

private theorem isQueryBoundP_reSampR_of_eval {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : SdT}
    (f : SampFn SdI) (hf : ∀ s x, support (f s x) = support (SdI.smp.samp s x))
    (Rd : CostedReduction pqAtomicOps SdI G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (P : SdSpec.Domain → Prop) [DecidablePred P] (hInl : ∀ u, ¬ P (.inl (.inl u))) {k : ℕ}
    (h2 : IsQueryBoundP (Rd.eval Adv x) P k) :
    IsQueryBoundP ((reSampR f Rd).eval Adv x) P k := by
  dsimp only [CostedReduction.eval, CostedReduction.impl, reSampR] at h2 ⊢
  refine (isQueryBoundP_reSampC_of_eval f hf P hInl Rd.init (.cons x .nil)).run _ _ (fun p₀ _ k₀ => ?_) k h2
  suffices ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (s : Rd.σ.denote) (k₀ : ℕ),
      IsQueryBoundP ((simulateQ (handlerImpl Rd.handle) oa).run s >>=
        fun p => Rd.finish.eval (.cons p.2 (.cons p.1 .nil))) P k₀ →
      IsQueryBoundP ((simulateQ (handlerImpl (reSampC f Rd.handle)) oa).run s >>=
        fun p => (reSampC f Rd.finish).eval (.cons p.2 (.cons p.1 .nil))) P k₀ from
    this (Adv p₀.1) p₀.2 k₀
  intro oa; induction oa using OracleComp.inductionOn with
  | pure bv =>
      intro s k₀ h; simp only [simulateQ_pure, StateT.run_pure, pure_bind] at h ⊢
      simpa using (isQueryBoundP_reSampC_of_eval f hf P hInl Rd.finish
        (.cons s (.cons bv .nil))).run pure pure (fun _ _ _ hx => hx) k₀ (by simpa using h)
  | query_bind q mx ih =>
      intro s k₀ h; rcases q with u | t
      · have hs : ∀ {I' : Iface pqAtomicSig SdSpec}
            (hFwd : I'.fwdU u = sdQ (.inl (.inl u)))
            (hd : Comp pqAtomicOps I' [Rd.σ, Cd.Q] (.prod Cd.R Rd.σ)),
            (simulateQ (handlerImpl hd) (liftM ((unifSpec + G).query (.inl u)) >>= mx)).run s =
              sdQ (.inl (.inl u)) >>= fun v => (simulateQ (handlerImpl hd) (mx v)).run s := fun hFwd _ => by
          rw [simulateQ_query_bind]; simp [handlerImpl, StateT.run_bind, StateT.run_lift, hFwd]
        rw [hs rfl, bind_assoc, isQueryBoundP_query_bind_iff] at h
        rw [hs rfl, bind_assoc, isQueryBoundP_query_bind_iff]
        simp only [hInl u, not_false_eq_true, true_or, ↓reduceIte, true_and] at h ⊢
        exact fun v => ih v s k₀ (h v)
      · have hs : ∀ {I' : Iface pqAtomicSig SdSpec}
            (hd : Comp pqAtomicOps I' [Rd.σ, Cd.Q] (.prod Cd.R Rd.σ)),
            (simulateQ (handlerImpl hd) (liftM ((unifSpec + G).query (.inr t)) >>= mx)).run s =
              hd.eval (.cons s (.cons (Cd.qenc t) .nil)) >>=
                fun p => (simulateQ (handlerImpl hd) (mx (Cd.rdec t p.1))).run p.2 := fun _ => by
          rw [simulateQ_query_bind]; simp [handlerImpl, StateT.run_bind, StateT.run_mk, bind_map_left]
        rw [hs, bind_assoc] at h; rw [hs, bind_assoc]
        exact (isQueryBoundP_reSampC_of_eval f hf P hInl Rd.handle
          (.cons s (.cons (Cd.qenc t) .nil))).run _ _ (fun p _ k₁ => ih (Cd.rdec t p.1) p.2 k₁) k₀ h

private theorem isQueryBoundP_of_wireBridge_sigDdh
    (f : SampFn SdI) (p : ChSpec.Domain → Bool) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (reSampI SdI f)) α) {m : ℕ}
    (h : IsQueryBoundP (simulateQ (wireBridge (reSampI SdI f)) oa)
      (fun q => assocSigDdhPred p q = true) m) :
    IsQueryBoundP oa (fun q => wirePred ((pqAuthSigDdhWireSecW tightWidths).reSamp f) p q = true) m := by
  let J := reSampI SdI f
  induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | ⟨g, x⟩
      · have hsim : simulateQ (wireBridge J) (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= mx) =
            sdQ (.inl (.inl u)) >>= fun v => simulateQ (wireBridge J) (mx v) := by
          rw [simulateQ_query_bind]; rfl
        rw [hsim, isQueryBoundP_query_bind_iff] at h; rw [isQueryBoundP_query_bind_iff]
        simp only [assocSigDdhPred, wirePred, Bool.false_eq_true, not_false_eq_true,
          true_or, ↓reduceIte, true_and] at h ⊢
        exact fun v => ih v (h v)
      · have hsim : simulateQ (wireBridge J) (liftM ((unifSpec + wireSpec J).query (.inr ⟨g, x⟩)) >>= mx) =
            sdQ (SdI.enc g x) >>= fun a => simulateQ (wireBridge J) (mx (SdI.dec g x a)) := by
          rw [simulateQ_query_bind]; simp [wireBridge, wireSpec]; rfl
        rw [hsim, isQueryBoundP_query_bind_iff] at h
        have hpeq : assocSigDdhPred p (SdI.enc g x) =
            wirePred ((pqAuthSigDdhWireSecW tightWidths).reSamp f) p (.inr ⟨g, x⟩) := by
          rcases g with _ | (_ | ⟨⟩) <;> rfl
        have hsurj : ∀ y : (SdI.cod g).denote, ∃ a, SdI.dec g x a = y := fun y => by
          rcases g with t | (_ | ⟨⟩)
          · exact ⟨SdBr.ansFwd (.inl t) x y, SdBr.back_fwd (.inl t) x y⟩
          · exact ⟨y, rfl⟩
          · exact ⟨y, rfl⟩
        rw [hpeq] at h; rw [isQueryBoundP_query_bind_iff]
        by_cases hp : wirePred ((pqAuthSigDdhWireSecW tightWidths).reSamp f) p (.inr ⟨g, x⟩) = true
        · simp only [hp, not_true_eq_false, false_or, ↓reduceIte] at h ⊢
          exact ⟨h.1, fun y => let ⟨a, ha⟩ := hsurj y; ih y (ha ▸ h.2 a)⟩
        · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, not_false_eq_true,
            true_or, ↓reduceIte, true_and] at h ⊢
          exact fun y => let ⟨a, ha⟩ := hsurj y; ih y (ha ▸ h a)

/-- **Polymorphic `wireRedR` challenger-query bound** for ANY `pqAuthSigAndDdhIface` reduction `PH`
(`sig`, `gdhSend`, or `gdhRecv`). -/
theorem wireRedR_queryCaps_sigDdh {S : Setup} {rIn out : SdT} {w : ℕ} (hw : 0 < w)
    (PH : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S) rIn .unit .bool out)
    (hInR : RedQueriesIn (AuthSigDdhTagInRange tightWidths) PH) (p : ChSpec.Domain → Bool)
    (hpCan : ∀ z, assocSigDdhPred p (.inl (.inr (.isCanonical z))) =
      assocSigDdhPred p (.inl (.inr (.isCanonical []))))
    (hpDdh : ∀ X Y Z, assocSigDdhPred p (.inr (.inr (X, Y, Z))) =
      assocSigDdhPred p (.inr (.inr ([], [], Z))))
    {oa : OracleComp (unifSpec + authSpec S) Bool} (x : rIn.denote) {m : ℕ}
    (hEval : IsQueryBoundP (PH.eval (fun _ => oa) (clampFixedVal rIn x))
      (fun q => assocSigDdhPred p q = true) m) :
    IsQueryBoundP (wireRedR (reSampR (pqBaseSampFn w hw) (canonAuTruncR tightWidths (clampIn1 PH)))
        (fun _ => oa) x)
      (fun q => wirePred ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w hw)) p q = true) m := by
  have hf : ∀ s z, support ((pqBaseSampFn w hw : SampFn SdI) s z) = support (SdI.smp.samp s z) :=
    fun s z => OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw s z)
  refine isQueryBoundP_of_wireBridge_sigDdh (pqBaseSampFn w hw) p _ ?_
  rw [simulateQ_wireRedR]
  refine isQueryBoundP_reSampR_of_eval (pqBaseSampFn w hw) hf
    (canonAuTruncR tightWidths (clampIn1 PH)) (fun _ => oa) x _
    (fun _ => by simp [assocSigDdhPred]) ?_
  rw [canonAuTruncR_eval_eq_simulateQ_trunc]
  refine isQueryBoundP_simulateQ_truncChalImpl (assocSigDdhPred p) hpCan hpDdh _ ?_
  rw [canonAuthSigDdhR_eval tightWidths _ (redQueriesIn_clampIn1 _ _ hInR),
    clampIn1_eval_eq_clamped]
  exact hEval

end SigDdhQueryCaps

end SigGdhCoreEngine

/-! ## §3. Shared Syntactic Tag/Query, `litNat=false`, Shape Intersection, & Closed-Cert Helpers -/

section SharedClosedCertHelpers

/-- True iff `g` is one of the 4 variable-width `FirstMsgPTag` tags whose domain needs `SigDdhDomQ`. -/
@[expose] def isVarSigDdhTagB : SdI.Tag → Bool
  | .inl (.inr (.spqrInitSend _ _)) | .inl (.inr (.spqrInitRecv _ _))
  | .inl (.inr (.aeadEnc _ _ _)) | .inl (.inr (.aeadDec _ _ _)) => true
  | _ => false

/-- Decidable check that every query tag in a `pqAuthSigAndDdhIface` computation satisfies `p`. -/
@[expose] def compTagsAllB (p : SdI.Tag → Bool) :
    ∀ {Γ t}, SdComp Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => p g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compTagsAllB p c && compTagsAllB p k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compTagsAllB p b

theorem queriesIn_of_compTagsAllB (p : SdI.Tag → Bool) :
    ∀ {Γ t} (c : SdComp Γ t),
      compTagsAllB p c = true → QueriesIn (fun g => p g = true) c
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query _ _, h => h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      ⟨queriesIn_of_compTagsAllB p c h1, queriesIn_of_compTagsAllB p k h2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => queriesIn_of_compTagsAllB p b h

theorem compQFit_of_compTagsAllB (p : SdI.Tag → Bool)
    {A : AnsPred SdI}
    {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    (hQ : ∀ g x, p g = true → Q g x) :
    ∀ {Γ t} (c : SdComp Γ t) (ρ : Env Γ),
      compTagsAllB p c = true → compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      ⟨compQFit_of_compTagsAllB p hQ c ρ h1, fun _ _ => compQFit_of_compTagsAllB p hQ k _ h2⟩
  | _, _, .ite _ c k, ρ, h =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      by dsimp only [compQFit]; split_ifs
         · exact compQFit_of_compTagsAllB p hQ c ρ h1
         · exact compQFit_of_compTagsAllB p hQ k ρ h2
  | _, _, .caseOpt e c k, ρ, h =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      by dsimp only [compQFit]; cases e.eval ρ <;>
         [exact compQFit_of_compTagsAllB p hQ c ρ h1; exact compQFit_of_compTagsAllB p hQ k _ h2]
  | _, _, .caseSum e c k, ρ, h =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      by dsimp only [compQFit]; cases e.eval ρ <;>
         [exact compQFit_of_compTagsAllB p hQ c _ h1; exact compQFit_of_compTagsAllB p hQ k _ h2]
  | _, _, .iter _ _ b, ρ, h => fun _ _ a _ => compQFit_of_compTagsAllB p hQ b (.cons a ρ) h
  | _, _, .findM _ _ b, ρ, h | _, _, .anyM _ _ b, ρ, h | _, _, .mapM _ _ b, ρ, h
  | _, _, .consumeFirstM _ _ b _, ρ, h => fun x _ => compQFit_of_compTagsAllB p hQ b (.cons x ρ) h
  | _, _, .foldM _ _ _ b, ρ, h => fun _ _ x _ acc _ =>
      compQFit_of_compTagsAllB p hQ b (.cons x (.cons acc ρ)) h

theorem sigDdhDomQ_of_not_var (g : SdI.Tag)
    (x : (SdI.dom g).denote) (h : (!isVarSigDdhTagB g) = true) :
    SigDdhDomQ g x := by
  rcases g with (pt | fm) | (m | ⟨⟩)
  · trivial
  · cases fm <;> first | (simp [isVarSigDdhTagB] at h; done) | exact trivial
  · trivial
  · trivial

theorem queries_unit_le_sum :
    ∀ {Γ t} (c : SdComp Γ t),
      c.queries (fun _ => 1) (fun _ => 0) ≤
        c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
        c.queries authChalIfaceSigQueryWeight samplerZeroQueryWeight +
        c.queries authChalIfaceDdhQueryWeight samplerZeroQueryWeight
  | _, _, .ret _ | _, _, .sample _ _ => Nat.zero_le _
  | _, _, .query g _ => by
      rcases g with _ | (_ | _) <;>
        simp [Comp.queries, authChalIfacePrimQueryWeight, authChalIfaceSigQueryWeight,
          authChalIfaceDdhQueryWeight]
  | _, _, .bind c k => by
      dsimp only [Comp.queries]
      have h1 := queries_unit_le_sum c; have h2 := queries_unit_le_sum k
      exact (Nat.add_le_add h1 h2).trans (by omega)
  | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [Comp.queries]
      have h1 := queries_unit_le_sum c; have h2 := queries_unit_le_sum k
      exact max_le
        (h1.trans (Nat.add_le_add (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)))
        (h2.trans (Nat.add_le_add (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)))
  | _, _, .iter m _ b | _, _, .findM m _ b | _, _, .anyM m _ b | _, _, .mapM m _ b
  | _, _, .consumeFirstM m _ b _ | _, _, .foldM m _ _ b => by
      dsimp only [Comp.queries]; have h := queries_unit_le_sum b
      have hm := Nat.mul_le_mul_left m h; rw [Nat.mul_add, Nat.mul_add] at hm; exact hm

theorem queries_zero_of_tagB (p : SdI.Tag → Bool)
    (wt : SdI.Tag → ℕ) (hz : ∀ g, p g = true → wt g = 0) :
    ∀ {Γ t} (c : SdComp Γ t),
      compTagsAllB p c = true → c.queries wt samplerZeroQueryWeight = 0
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g _, h => hz g h
  | _, _, .bind c k, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [Comp.queries]
      rw [queries_zero_of_tagB p wt hz c h1, queries_zero_of_tagB p wt hz k h2]
  | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [Comp.queries]
      rw [queries_zero_of_tagB p wt hz c h1, queries_zero_of_tagB p wt hz k h2]; rfl
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      dsimp only [Comp.queries]; rw [queries_zero_of_tagB p wt hz b h, Nat.mul_zero]

theorem queries_zero_of_noQ {Γ t} (c : SdComp Γ t)
    (h : compTagsAllB (fun _ => false) c = true) :
    c.queries (fun _ => 1) (fun _ => 0) = 0 :=
  queries_zero_of_tagB (fun _ => false) (fun _ => 1) (fun _ hg => by cases hg) c h

theorem compTagsAllB_mono {p q : SdI.Tag → Bool}
    (hpq : ∀ g, p g = true → q g = true) :
    ∀ {Γ t} (c : SdComp Γ t),
      compTagsAllB p c = true → compTagsAllB q c = true
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g _, h => hpq g h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨compTagsAllB_mono hpq c h1, compTagsAllB_mono hpq k h2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => compTagsAllB_mono hpq b h

theorem compTagsAllB_compRename (p : SdI.Tag → Bool)
    {Γ Δ} (ξ : ∀ {u}, Var Γ u → Var Δ u) :
    ∀ {t} (c : SdComp Γ t),
      compTagsAllB p (compRename ξ c) = compTagsAllB p c
  | _, .ret _ | _, .sample _ _ | _, .query _ _ => rfl
  | _, .bind c k | _, .ite _ c k | _, .caseOpt _ c k | _, .caseSum _ c k => by
      dsimp only [compRename, compTagsAllB]
      rw [compTagsAllB_compRename p _ c, compTagsAllB_compRename p _ k]
  | _, .iter _ _ b | _, .findM _ _ b | _, .anyM _ _ b | _, .mapM _ _ b
  | _, .consumeFirstM _ _ b _ | _, .foldM _ _ _ b => by
      dsimp only [compRename, compTagsAllB]; exact compTagsAllB_compRename p _ b

theorem compTagsAllB_dispatchAuthQ (p : SdI.Tag → Bool)
    {Γ : List SdT} {out : SdT}
    (qE : AtExpr Γ AqTy)
    {a0 a1 : SdComp (.nat :: Γ) out}
    {a2 : SdComp (.prod .nat .nat :: Γ) out}
    {a3 : SdComp (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a4 a5 : SdComp (authSendQAtomicTy :: Γ) out}
    {a6 a7 : SdComp (authRecvQAtomicTy :: Γ) out}
    {a8 : SdComp (PB 192 :: Γ) out}
    {a9 : SdComp (.prod (PB 32) (PB 32) :: Γ) out}
    {a10 : SdComp (.unit :: Γ) out}
    {a11 : SdComp (PB 32 :: Γ) out}
    (h0 : compTagsAllB p a0 = true) (h1 : compTagsAllB p a1 = true)
    (h2 : compTagsAllB p a2 = true) (h3 : compTagsAllB p a3 = true)
    (h4 : compTagsAllB p a4 = true) (h5 : compTagsAllB p a5 = true)
    (h6 : compTagsAllB p a6 = true) (h7 : compTagsAllB p a7 = true)
    (h8 : compTagsAllB p a8 = true) (h9 : compTagsAllB p a9 = true)
    (h10 : compTagsAllB p a10 = true) (h11 : compTagsAllB p a11 = true) :
    compTagsAllB p (dispatchAuthQ qE a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) = true := by
  dsimp only [dispatchAuthQ, compTagsAllB]
  simp only [compTagsAllB_compRename, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; rfl

theorem queries_unit_le_cost :
    ∀ {Γ t} (c : SdComp Γ t),
      c.queries (fun _ => 1) (fun _ => 0) ≤ c.cost
  | _, _, .ret _ | _, _, .sample _ _ => Nat.zero_le _
  | _, _, .query g _ => by
      dsimp only [Comp.queries, Comp.cost]
      have h : 1 ≤ SdI.qCost g :=
        one_le_pqAuthChalIface_qCost (C := sigAndDdhOracle)
          (fun t => by rcases t with _ | _ <;> (simp [sigAndDdhOracle]; try omega)) g
      exact h.trans (Nat.le_add_left _ _)
  | _, _, .bind c k => by
      dsimp only [Comp.queries, Comp.cost]
      exact (Nat.add_le_add (queries_unit_le_cost c) (queries_unit_le_cost k)).trans (Nat.le_add_right _ _)
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [Comp.queries, Comp.cost]
      exact (max_le_max (queries_unit_le_cost c) (queries_unit_le_cost d)).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  | _, _, .iter n _ b | _, _, .findM n _ b | _, _, .anyM n _ b | _, _, .mapM n _ b
  | _, _, .foldM n _ _ b => by
      dsimp only [Comp.queries, Comp.cost]
      exact (Nat.mul_le_mul_left n ((queries_unit_le_cost b).trans (Nat.le_add_right _ _))).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  | _, _, .consumeFirstM n _ b _ => by
      dsimp only [Comp.queries, Comp.cost]
      exact (Nat.mul_le_mul_left n ((queries_unit_le_cost b).trans
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))).trans
        ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

@[expose] def compFlatUnitQ : ∀ {Γ t}, SdComp Γ t → Option ℕ
  | _, _, .ret _ | _, _, .sample _ _ => some 0
  | _, _, .query _ _ => some 1
  | _, _, .bind c k => match compFlatUnitQ c, compFlatUnitQ k with
      | some a, some b => some (a + b) | _, _ => none
  | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      match compFlatUnitQ c, compFlatUnitQ k with
      | some a, some b => some (max a b) | _, _ => none
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      match compFlatUnitQ b with | some 0 => some 0 | _ => none

theorem queries_unit_le_of_flat :
    ∀ {Γ t} (c : SdComp Γ t) {k},
      compFlatUnitQ c = some k → c.queries (fun _ => 1) (fun _ => 0) ≤ k
  | _, _, .ret _, _, h | _, _, .sample _ _, _, h => by cases h; exact Nat.zero_le _
  | _, _, .query _ _, _, h => by cases h; exact le_rfl
  | _, _, .bind c k, _, h => by
      dsimp only [compFlatUnitQ] at h
      rcases hc : compFlatUnitQ c with _ | a <;> rcases hk : compFlatUnitQ k with _ | b <;>
        simp [hc, hk] at h
      subst h; exact Nat.add_le_add (queries_unit_le_of_flat c hc) (queries_unit_le_of_flat k hk)
  | _, _, .ite _ c k, _, h | _, _, .caseOpt _ c k, _, h | _, _, .caseSum _ c k, _, h => by
      dsimp only [compFlatUnitQ] at h
      rcases hc : compFlatUnitQ c with _ | a <;> rcases hk : compFlatUnitQ k with _ | b <;>
        simp [hc, hk] at h
      subst h; exact max_le_max (queries_unit_le_of_flat c hc) (queries_unit_le_of_flat k hk)
  | _, _, .iter _ _ b, _, h | _, _, .findM _ _ b, _, h | _, _, .anyM _ _ b, _, h
  | _, _, .mapM _ _ b, _, h | _, _, .consumeFirstM _ _ b _, _, h | _, _, .foldM _ _ _ b, _, h => by
      dsimp only [compFlatUnitQ] at h
      rcases hb : compFlatUnitQ b with _ | (_ | _) <;> simp [hb] at h
      subst h
      have h0 := Nat.eq_zero_of_le_zero (queries_unit_le_of_flat b hb)
      dsimp only [Comp.queries]; rw [h0, Nat.mul_zero]

/-- `litNat = false` single-component `checkWp1` wrapper on `SdI`. -/
theorem compOkAt_of_checkWp1F {w M N0 : ℕ} {F : AuthKindFuels}
    {H : RIfHooks SdI} {A : AnsPred SdI} {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} {sOk : SdI.smp.Samp → Prop}
    (hWf : W.f = SdOpX w) (hCtx : RegimeCtx w M N0 F) (hH : RIfHooksSound SdI H w M N0 F A Q W sOk)
    {Γ t} {ts : List PqAuthRegimeDomain.FuelTag} {ε : PqAuthRegimeDomain.REnv Γ}
    {c : SdComp Γ t} {outS : RShp t} {c0 c1 c2 c3 : ℕ}
    (hCert : checkWp1 outS c0 c1 c2 c3 (evalCompR SdI H false ts ε c) = true)
    (hCaps : PqAuthRegimeExpr.CapsOk F (PqAuthRegimeComp.compLoopCaps SdI c) ts)
    (hSm : PqAuthRegimeExpr.TagsSmall N0 ts) (hLits : CompNatLitsOk SdI N0 sOk c)
    (ρ : Env Γ) (hF : EfW w ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {OutP : t.denote → Prop} {cap : ℕ}
    (hOut : ∀ y, SatR w M N0 outS y → OutP y)
    (hCapW : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    CompOkAt SdI w A Q W c ρ OutP cap := by
  rcases he : evalCompR SdI H false ts ε c with _ | ⟨s, wp, _ | _⟩
  · simp [checkWp1, he] at hCert
  · simp only [checkWp1, he, Bool.and_eq_true] at hCert
    have hOK := PqAuthRegimeArms.compOkAt_of_evalCompR (I := SdI) (litNat := false)
      hWf hCtx hH he hCaps hSm hLits ρ hF hρ
    exact ⟨hOK.1, fun y hy => hOut y (AbsVal.sat_mono pqBaseAbs w t _ _ y
        (RShp.toAbsVal_le t s outS hCert.1) (hOK.2.1 y hy)),
      hOK.2.2.1, hOK.2.2.2.trans ((PqAuthRegimeArms.wpOk_eval hCert.2 F M).trans hCapW)⟩
  · simp [checkWp1, he] at hCert

/-- `litNat = false` single-component `checkHon1` wrapper on `SdI`. -/
theorem compOkAt_of_checkHon1F {w M N0 : ℕ} {F : AuthKindFuels}
    {H : RIfHooks SdI} {A : AnsPred SdI} {Q : ∀ g : SdI.Tag, (SdI.dom g).denote → Prop}
    {W : SiteD pqAtomicOps SdI} {sOk : SdI.smp.Samp → Prop}
    (hWf : W.f = SdOpX w) (hCtx : RegimeCtx w M N0 F) (hH : RIfHooksSound SdI H w M N0 F A Q W sOk)
    {Γ t} {ts : List PqAuthRegimeDomain.FuelTag} {ε : PqAuthRegimeDomain.REnv Γ}
    {c : SdComp Γ t} {outS : RShp t}
    (hCert : checkHon1 outS (evalCompR SdI H false ts ε c) = true)
    (hCaps : PqAuthRegimeExpr.CapsOk F (PqAuthRegimeComp.compLoopCaps SdI c) ts)
    (hSm : PqAuthRegimeExpr.TagsSmall N0 ts) (hLits : CompNatLitsOk SdI N0 sOk c)
    (ρ : Env Γ) (hF : EfW w ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {OutP : t.denote → Prop} (hOut : ∀ y, SatR w M N0 outS y → OutP y) :
    ∃ cap, CompOkAt SdI w A Q W c ρ OutP cap := by
  rcases he : evalCompR SdI H false ts ε c with _ | ⟨s, wp, _ | _⟩
  · simp [checkHon1, he] at hCert
  · simp only [checkHon1, he] at hCert
    have hOK := PqAuthRegimeArms.compOkAt_of_evalCompR (I := SdI) (litNat := false)
      hWf hCtx hH he hCaps hSm hLits ρ hF hρ
    exact ⟨_, hOK.1, fun y hy => hOut y (AbsVal.sat_mono pqBaseAbs w t _ _ y
        (RShp.toAbsVal_le t s outS hCert) (hOK.2.1 y hy)), hOK.2.2.1, hOK.2.2.2⟩
  · simp [checkHon1, he] at hCert

theorem toAbsVal_mono_M {M1 M2 I N0 : ℕ} (hM : M1 ≤ M2) :
    ∀ (t : SdT) (a : RShp t),
      AbsVal.Le pqBaseAbs t (RShp.toAbsVal M1 I N0 t a) (RShp.toAbsVal M2 I N0 t a)
  | .base s, a => by
      cases s with
      | pbytes _ | bytes _ =>
          have hL : a.eval M1 ≤ a.eval M2 := by
            simp only [LinB.eval]; exact Nat.add_le_add_left (Nat.mul_le_mul_left a.aM hM) a.c
          exact ⟨hL, hL, show 9 * a.eval M1 + 1 ≤ 9 * a.eval M2 + 1 by omega⟩
      | _ => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | .unit, _ => trivial
  | .bool, _ => BoolAbs.le_refl _
  | .nat, _ => ⟨le_rfl, id⟩
  | .opt t, (_, a) =>
      ⟨OptTag.le_refl _, toAbsVal_mono_M hM t a⟩
  | .prod t u, (a, b) => ⟨toAbsVal_mono_M hM t a, toAbsVal_mono_M hM u b⟩
  | .sum t u, (_, a, b) =>
      ⟨SumTag.le_refl _,
       toAbsVal_mono_M hM t a, toAbsVal_mono_M hM u b⟩
  | .list t, (_, a) => ⟨le_rfl, toAbsVal_mono_M hM t a⟩
  | .tbl t, a => toAbsVal_mono_M hM t a

@[expose] def natBLe0 (a b : NatB) : Bool := decide (a.c ≤ b.c) && decide (a.aN ≤ b.aN)

@[expose] def sameNats : ∀ (t : SdT), RShp t → RShp t → Bool
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => true
  | .nat, sH, sW => natBLe0 sW sH
  | .prod a b, sH, sW => sameNats a sH.1 sW.1 && sameNats b sH.2 sW.2
  | .opt a, sH, sW => sameNats a sH.2 sW.2
  | .sum a b, sH, sW => sameNats a sH.2.1 sW.2.1 && sameNats b sH.2.2 sW.2.2
  | .list a, sH, sW => natBLe0 sW.1 sH.1 && sameNats a sH.2 sW.2
  | .tbl a, sH, sW => sameNats a sH sW

theorem sat_inter_N0_M :
    ∀ (t : SdT) (sH sW : RShp t), sameNats t sH sW = true →
    ∀ {w M_H M_W N0 N0' : ℕ} {v : t.denote},
      AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M_H 0 N0' t sH) v →
      AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M_W 0 N0 t sW) v →
      AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M_H 0 N0 t sH) v
  | .base _, _, _, _, _, _, _, _, _, _, hH, _ => hH
  | .unit, _, _, _, _, _, _, _, _, _, hH, _ => hH
  | .bool, _, _, _, _, _, _, _, _, _, hH, _ => hH
  | .nat, sH, sW, h, _, _, _, N0, _, _, _, hW => by
      simp only [sameNats, natBLe0, Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [RShp.toAbsVal, AbsVal.Sat, NatB.eval] at hW ⊢
      simp only [Nat.mul_zero, Nat.add_zero] at hW ⊢
      exact hW.trans (Nat.add_le_add h.1 (Nat.mul_le_mul_right N0 h.2))
  | .prod a b, sH, sW, h, _, _, _, _, _, _, hH, hW => by
      simp only [sameNats, Bool.and_eq_true] at h
      exact ⟨sat_inter_N0_M a sH.1 sW.1 h.1 hH.1 hW.1, sat_inter_N0_M b sH.2 sW.2 h.2 hH.2 hW.2⟩
  | .opt a, (tH, aH), (tW, aW), h, _, _, _, _, _, v, hH, hW => by
      cases tH <;> cases tW <;> cases v <;>
        first | exact False.elim hH | exact False.elim hW | exact trivial
              | exact sat_inter_N0_M a aH aW h hH hW
  | .sum a b, (tH, aH, bH), (tW, aW, bW), h, _, _, _, _, _, v, hH, hW => by
      simp only [sameNats, Bool.and_eq_true] at h
      cases tH <;> cases tW <;> cases v <;>
        first | exact False.elim hH | exact False.elim hW
              | exact sat_inter_N0_M a aH aW h.1 hH hW
              | exact sat_inter_N0_M b bH bW h.2 hH hW
  | .list a, (lH, aH), (lW, aW), h, _, _, _, N0, _, _, hH, hW => by
      simp only [sameNats, natBLe0, Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [RShp.toAbsVal, AbsVal.Sat, NatB.eval] at hH hW ⊢
      simp only [Nat.mul_zero, Nat.add_zero] at hW ⊢
      exact ⟨hW.1.trans (Nat.add_le_add h.1.1 (Nat.mul_le_mul_right N0 h.1.2)),
        fun x hx => sat_inter_N0_M a aH aW h.2 (hH.2 x hx) (hW.2 x hx)⟩
  | .tbl a, sH, sW, h, _, _, _, _, _, _, hH, hW => fun i hi =>
      sat_inter_N0_M a sH sW h (hH i hi) (hW i hi)

theorem pb32_valFitsW {w : ℕ} (hw64 : 64 ≤ w) {x : Bytes} (hx : x.length ≤ 2 ^ 20) :
    ValFitsW w (@sEnc pqAtomicSig _) (PB 32) x := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have he := encode_bytes_len x
  exact valFitsW_of_noNatList (@sEnc pqAtomicSig _) (pbPqLay 32) rfl x
    (by rw [pbPq_layEnc 32 x]; unfold Fits; omega)

theorem pbPair32_valFitsW {w : ℕ} (hw64 : 64 ≤ w) {uv : Bytes × Bytes}
    (h1 : uv.1.length ≤ 2 ^ 20) (h2 : uv.2.length ≤ 2 ^ 20) :
    ValFitsW w (@sEnc pqAtomicSig _) (.prod (PB 32) (PB 32)) uv :=
  ⟨pb32_valFitsW hw64 h1, pb32_valFitsW hw64 h2⟩

theorem sigIn_len_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {x : Bytes}
    (hx : ((sigWire (authGame S)).cIn.encode x).length ≤ authNIO n) : x.length ≤ 2 ^ 20 := by
  have h1 := encode_bytes_len x
  have h2 : authNIO n ≤ 2 ^ 20 + 2 ^ 18 := by
    unfold authNIO; have := hs.2.2.1; change n ≤ 2 ^ 20 at this; omega
  change (BitCodec.encode x).length ≤ authNIO n at hx; omega

theorem gdhIn_lens_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {uv : Bytes × Bytes}
    (huv : ((gdhWire (authGame S)).cIn.encode uv).length ≤ authNIO n) :
    uv.1.length ≤ 2 ^ 20 ∧ uv.2.length ≤ 2 ^ 20 := by
  have he1 := encode_bytes_len uv.1; have he2 := encode_bytes_len uv.2
  have hNio : authNIO n ≤ 2 ^ 20 + 2 ^ 18 := by
    unfold authNIO; have := hs.2.2.1; change n ≤ 2 ^ 20 at this; omega
  change (BitCodec.encode uv.1 ++ BitCodec.encode uv.2).length ≤ authNIO n at huv
  rw [List.length_append] at huv; omega

theorem avlHeightCap_K_cap_le_390 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (hq1 : 1 ≤ b.q_total) :
    avlHeightCap (SdF S b).K_cap ≤ 390 := by
  have h1 := ofBudget_bits_K_cap_le_bits S b
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2
  have hb193 : bits b.q_total ≤ 193 := by
    have hlt : b.q_total < 2 ^ 193 := by omega
    unfold bits; have := Nat.log_lt_of_lt_pow (by omega) hlt; omega
  dsimp only [SdF, avlHeightCap] at h1 ⊢; omega

theorem sigDdh_hHpFin_of_fix {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {rIn out : SdT}
    (PH : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S) rIn .unit .bool out)
    (sp : ArmSplitNums) {xFin c0 c1 : ℕ}
    (hIn : RedQueriesIn (AuthSigDdhTagInRange tightWidths) PH)
    (hCt : clampTypeCost rIn ≤ 10000) (hFix0 : PH.init.cost + PH.finish.cost ≤ sp.cFix)
    (hSplit : sp.cFix + authKindCounts b 0 * sp.cOn + authKindCounts b 1 * sp.cOff ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot))
    (hXFin : xFin ≤ 1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)) +
      50000000 * authKindCounts b 1)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    let R := reSampR (pqBaseSampFn w (pos64 hs.1.1)) (canonAuTruncR tightWidths (clampIn1 PH))
    hp2Kind (pqCanonHB w (authNIO n)) (sigGdhDeltaInit n R.init.cost)
        (sigGdhDelta0 b n sp) (sigGdhDelta1 b n sp) c0 c1 +
      ((70 * (authNIO n + 1) + 30000) + (35 * R.finish.cost + xFin)) ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hi0 := cost_clampPhase1_le PH.init
  have hInR := redQueriesIn_clampIn1 _ _ hIn
  have hi := canonAuKiTruncC_cost_le _ hInR.init; have hf := canonAuKiTruncC_cost_le _ hInR.finish
  have hFix : 35 * ((reSampR (pqBaseSampFn w (pos64 hs.1.1))
        (canonAuTruncR tightWidths (clampIn1 PH))).init.cost +
      (reSampR (pqBaseSampFn w (pos64 hs.1.1))
        (canonAuTruncR tightWidths (clampIn1 PH))).finish.cost) ≤ 10850 * sp.cFix + 200000000 := by
    dsimp only [reSampR, canonAuTruncR, mapQueryRed, clampIn1]
    rw [cost_reSampC, cost_reSampC]; dsimp only [canonAuTruncC] at hi hf; omega
  exact sigGdh_hp2Kind_add_fin_le_hm hs sp (hXFin.trans (Nat.le_add_right _ _)) hFix hSplit hc0 hc1

theorem sigDdh_finQ_of_cost {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {σ out : SdT} (fin : SdComp [σ, .bool] out)
    (hIn : QueriesIn (AuthSigDdhTagInRange tightWidths) fin)
    (hNoVar : compTagsAllB (fun g => !isVarSigDdhTagB g) fin = true)
    (hTot : fin.cost ≤ stepCostBudgetRAM S b)
    (hSp : fin.cost ≤ stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) (s : σ.denote) (bv : Bool) :
    GuardedQueriesWithin (kiSdJ w hw0) (SdShReS w hw0) SigDdhDomQ (fun _ => 1)
      (pqCanonQFix S b (b.q_ro + b.q_roRoot))
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths fin)) (.cons s (.cons bv .nil))) := by
  have hQLe : (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths fin)).queries
      (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
    rw [reSampC_queries_unit, canonAuTruncC_queries_unit tightWidths]
    exact (queries_unit_le_cost fin).trans (le_min hTot hSp)
  exact guardedQueriesWithin_of_compQFit_le _ _ _ _ hQLe
    (compQFit_canonAuTruncC_reSamp_short hw0 fin hIn
      (compQFit_of_compTagsAllB _ sigDdhDomQ_of_not_var _ _ hNoVar))

set_option linter.style.haveILetI false in
/-- Shared 3-predicate `queryCaps` closer for `SigGdhCoreInst` (`sig`, `gdhSend`, `gdhRecv`). -/
theorem SigGdhCoreInst.queryCaps_fin3 {S : Setup} {b : QueryBudget} {w n : ℕ}
    {hs : UnboundedAuthSide S b w n} {rIn out : SdT}
    (C : SigGdhCoreInst S b w n hs rIn out)
    (PH : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S) rIn .unit .bool out)
    (hR : C.R = reSampR (pqBaseSampFn w (pos64 hs.1.1)) (canonAuTruncR tightWidths (clampIn1 PH)))
    (hInR : RedQueriesIn (AuthSigDdhTagInRange tightWidths) PH)
    (preds : Fin 3 → ChSpec.Domain → Bool) (caps : Fin 3 → ℕ)
    (hpCan : ∀ j z, assocSigDdhPred (preds j) (.inl (.inr (.isCanonical z))) =
      assocSigDdhPred (preds j) (.inl (.inr (.isCanonical []))))
    (hpDdh : ∀ j X Y Z, assocSigDdhPred (preds j) (.inr (.inr (X, Y, Z))) =
      assocSigDdhPred (preds j) (.inr (.inr ([], [], Z))))
    (hInitNoVar : compTagsAllB (fun g => !isVarSigDdhTagB g) (clampPhase1 PH.init) = true)
    (hFinNoVar : compTagsAllB (fun g => !isVarSigDdhTagB g) PH.finish = true)
    (hQS : ∀ c0 c1 s (t : AuthQuery S), c0 + c1 < b.q_total →
      ((authGame S).encQ t).length ≤ n → C.Reach c0 c1 s →
      compQFit (I := kiSdJ w (pos64 hs.1.1)) (SdShReS w (pos64 hs.1.1)) SigDdhDomQ
        C.R.handle (SdQEnv s t))
    (hBnd : ∀ (A : BoundedAdv (AuthAdversary S) b) (x' : rIn.denote) (j : Fin 3),
      @IsQueryBoundP _ _ _ (PH.eval (fun _ => A.1.run) x')
        (fun q => assocSigDdhPred (preds j) q = true)
        (fun _q => instDecidableEqBool _ true) (caps j)) :
    ∀ x, C.InHon x → (C.cIn.encode x).length ≤ authNIO n → ∀ oa,
      AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa → AuthAdvOK S b oa →
      ∀ j : Fin 3,
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := ChSpec) pqChalAnsBudget)
            (C.red.evalKernel w RAMMacros.none C.wire (fun _ => oa) x b.q_total))
          (fun q => liftChalPred (W := specAnsAt ChSpec pqChalAnsBudget) (preds j) q = true)
          (caps j) := by
  intro x _ hx oa hAdv hAdvOK j
  let hw0 := pos64 hs.1.1; let hIn := redQueriesIn_clampIn1 _ _ hInR
  let trR := canonAuTruncR tightWidths (clampIn1 PH)
  obtain ⟨hQ, hQ0, hQ1, hFit⟩ := advGameBounded_to_kindBounds hAdv
  let AnsS : AnsPred SdI := SdShReS w hw0
  have hAns : ∀ g x' (a : ChSpec.Range ((pqAuthSigDdhWireSecW tightWidths).toQ g x')),
      SigDdhDomQ g x' → ShortAnsAt ChSpec pqChalAnsBudget ((pqAuthSigDdhWireSecW tightWidths).toQ g x') a →
      AnsS g x' ((pqAuthSigDdhWireSecW tightWidths).ansBack g x' a) := fun g x' a hq ha => by
    letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
    have hSh := (shortAnsAt_wireIso_iff (kiSdWS w hw0).wireIso pqChalAnsBudget ⟨g, x'⟩ a).mp ha
    exact ⟨hSh, sigDdh_shortAnsAt_to_reSampAns w hw0 g x' _ hq hSh⟩
  have hInitQ : compQFit (I := kiSdJ w hw0) AnsS SigDdhDomQ C.R.init (.cons x .nil) := by
    rw [hR]; exact compQFit_canonAuTruncC_reSamp_short hw0 (clampIn1 PH).init hIn.init
      (compQFit_of_compTagsAllB _ sigDdhDomQ_of_not_var _ (.cons x .nil) hInitNoVar)
  have hFinQ : ∀ (s : C.R.σ.denote) (bv : Bool),
      compQFit (I := kiSdJ w hw0) AnsS SigDdhDomQ C.R.finish (.cons s (.cons bv .nil)) :=
    (show ∀ (R' : CostedReduction pqAtomicOps (kiSdJ w hw0) (authSpec S) (authCodec S) rIn .unit .bool out),
        R' = reSampR (pqBaseSampFn w hw0) trR →
        ∀ (s : R'.σ.denote) (bv : Bool),
          compQFit (I := kiSdJ w hw0) AnsS SigDdhDomQ R'.finish (.cons s (.cons bv .nil)) by
      rintro _ rfl s bv
      exact compQFit_canonAuTruncC_reSamp_short hw0 _ hIn.finish
        (compQFit_of_compTagsAllB _ sigDdhDomQ_of_not_var _ _ hFinNoVar)) C.R hR
  exact isQueryBoundP_evalKernel_restrictAnsAt_of_kernelSim1_q (pqAuthSigDdhWireSecW tightWidths)
    (pqBaseSampFn w hw0) AnsS SigDdhDomQ pqChalAnsBudget (preds j) trR C.wire C.red w b.q_total oa x hAns
    (C.toKernelSim1 trR hR AnsS (fun _ _ _ h => h.2) hQ hQ0 hQ1 hFit x hx)
    (C.toCanonDom1 trR hR AnsS (fun _ _ _ h => h.2) SigDdhDomQ hQ hQ0 hQ1 hFit x hx hInitQ
      (fun c0 c1 s t hsum _ _ _ _ hlen hR' => hQS c0 c1 s t hsum hlen hR')
      (fun _ _ s bv _ _ _ _ => hFinQ s bv))
    (wireRedR_queryCaps_sigDdh hw0 PH hInR (preds j) (hpCan j) (hpDdh j) x
      (hBnd ⟨⟨oa⟩, hAdvOK⟩ (clampFixedVal rIn x) j))

/-- Shared `KernelSim1` + `CanonDom1` pair for `adv_eq` across `sig`, `gdhSend`, `gdhRecv`. -/
theorem SigGdhCoreInst.toKernelSimAndCanonDom {S : Setup} {b : QueryBudget} {w n : ℕ}
    {hs : UnboundedAuthSide S b w n} {rIn out : SdT}
    (C : SigGdhCoreInst S b w n hs rIn out)
    (PH : CostedReduction pqAtomicOps SdI (authSpec S) (authCodec S) rIn .unit .bool out)
    (hR : C.R = reSampR (pqBaseSampFn w (pos64 hs.1.1)) (canonAuTruncR tightWidths (clampIn1 PH)))
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hQ0 : IsQueryBoundP oa (fun q => isGameKind0B (authGame S) q = true) (authKindCounts b 0))
    (hQ1 : IsQueryBoundP oa (fun q => isGameKindNonzeroB (authGame S) q = true) (authKindCounts b 1))
    (hFit : AllGameQueries (fun t => ((authGame S).encQ t).length ≤ n) oa)
    (hQI : ∀ x, C.InHon x → compQFit (I := kiSdJ w (pos64 hs.1.1))
      (SdReS w (pos64 hs.1.1)) SdDom17 C.R.init (.cons x .nil))
    (hQS : ∀ c0 c1 s (t : AuthQuery S), c0 + c1 < b.q_total →
      ((authGame S).encQ t).length ≤ n → C.Reach c0 c1 s →
      compQFit (I := kiSdJ w (pos64 hs.1.1)) (SdReS w (pos64 hs.1.1)) SdDom17 C.R.handle (SdQEnv s t))
    (hQF : ∀ c0 c1 s bv, c0 + c1 ≤ b.q_total → C.Reach c0 c1 s →
      compQFit (I := kiSdJ w (pos64 hs.1.1)) (SdReS w (pos64 hs.1.1)) SdDom17 C.R.finish (.cons s (.cons bv .nil)))
    (x : rIn.denote) (hx : C.InHon x) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (pos64 hs.1.1)) pqSigDdhRawAns
        (canonAuTruncR tightWidths (clampIn1 PH)) C.wire C.red w b.q_total oa x ∧
      CanonDom1 (pqBaseSampFn w (pos64 hs.1.1)) pqSigDdhRawAns SdDom17
        (canonAuTruncR tightWidths (clampIn1 PH)) oa x :=
  ⟨C.toKernelSim1 _ hR pqSigDdhRawAns (fun _ _ _ h => h) hQ hQ0 hQ1 hFit x (C.hInHonLen x hx),
   C.toCanonDom1 _ hR pqSigDdhRawAns (fun _ _ _ h => h) SdDom17
      hQ hQ0 hQ1 hFit x (C.hInHonLen x hx) (hQI x hx)
      (fun c0 c1 s t hsum _ _ _ _ hlen hR' => hQS c0 c1 s t hsum hlen hR')
      (fun c0 c1 s bv _ _ hsum hR' => hQF c0 c1 s bv hsum hR')⟩

end SharedClosedCertHelpers

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigV2Reach
