/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KindFitsInit`, `KindFitsStep`, `KindFitsFin`, `KindStepFuel` in exports)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations
-- proof-setup: allow-public-import (`compTwoOpsInst` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (`compKindQueryCodecSpec17` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`modelRAMTime`, `modelRAMTimeByKind` in exported signatures)
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
-- proof-setup: allow-public-import (`SetupFits32` / `SampleableType` in exported signatures)
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
-- proof-setup: allow-public-import (`mpArgsOfBundle` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBDl
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBKi
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
import Computational.Proofs.WordRAM.Compile.Auto.Analyzer
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindArms
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindH7Asm
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import ProofLib.Solvers

/-!
# V2 Unified PrepStart, FinishStart, KiFuel, & Spec17 StepFuel (`CompRegimeKindV2Fuel`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Consolidates the entire
`HaltedKindV2PrepStart` + `HaltedKindV2Fs` + `HaltedKindV2KiFuel` + `HaltedKindV2StepFuel`
stack into a single regime-factored fuel engine, exporting only the 4 Spec17 obligations
consumed by `HaltedKindP6Closed`:
- `kindFitsInit_spec17`
- `kindFitsFin`
- `kindFitsStep_spec17_true`
- `kindStepFuel_spec17_true`
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Fuel

open scoped BigOperators
open OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMSnapshot RAMWidthOK RAMWordWindow
  ramTime)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime0 ramTimeK)
open _root_.SignalPqxdh (KeyIndQuery Primitives QueryBudget SessionId Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit bhQueryKind
  bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.Costed (e2eOps)
open CryptoVerification.E2E.Costed renaming
  FinT → cFinT, PB → cPB, PU32 → cPU32, BV256 → cBV256, IdKey → cIdKey,
  keyIndQT → cKeyIndQT, keyIndRT → cKeyIndRT, sidT → cSidT
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs kindWire modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort AtomicSpqrKemOp AtomicSymOp B
  BV256 Comp CostedReduction E2EKeyIndTag Env Expr FinT IdKey Iface Ops PB PK Sig Ty U32
  UniformSamplerTag Var atomicPureOps atomicSig bits bits_mono drKeyT drRecvChainT
  drSenderChainT e2eKeyIndTargetIface ghostPartsT hdrOfV hdrV keyIndQdec
  keyIndQenc liftRen sidOfV sidT)
open SessionPrim (SessOp)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhDrvAcceptIkOkE bhDrvInitiateIkOkE
  bhNoOpkRespPromotedE bhOpkRespPromotedE e2eMirrorSendEntryTy kqAcceptHdr? kqAsAcceptOPK?
  kqAsCorruptIK? kqAsInitiateNoOPK? kqAsInitiateOPK? kqR1 kqR2 kqR3 kqR4 kqR5 optSumLeft?
  optSumRight? sumRight?)
open Computational.Proofs.E2E.Dsl.E2EStateRepr renaming
  bhE2EGuardE → rGuardE, e2eSidEqE → rSidEqE, guardFindBundleE → rFindBndE,
  guardCheckPrinOpkE → rChkOpkE, bhBaseOpkOkE → rBaseOpkE, mbPrins → rMbPrins,
  mbOpks → rMbOpks, prepStartSpkE → rPrepStartSpkE
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (castExprTy drvBitE drvTy
  emptyDrvStateAtomicE finishKindClampedE finishSpkWithPqrClampedBodyE
  finishStartSpkHaltedClampedC finishStartSpkHaltedClampedE initKemFailSessionTrackE2EE
  initKemTrackE2EE initKindC kiQueryOkClampedE liftE2EExpr liftE2EExpr_cost liftE2EExpr_eval
  liftE2EOp liftLet1E liftPureOp mirrorClampedE prepStartSpkClampedE sessHTy spkBodyArgTy wk1E)
open Computational.Proofs.E2E.Dsl.KindRedHalted (eval_mkAtomicRevealSpkSkE
  eval_mkAtomicTestSessionE keyIndQdec_keyIndQenc krIsDrKeyRespAtomicE mkAtomicRevealSpkSkE
  mkAtomicTestSessionE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eInstMetaTy e2eMirrorBaseTy
  e2eMirrorBundleEntryTy e2eMirrorOpkEntryTy e2eMirrorPrinEntryTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bndIkB bndOpkB bndPqB bndSpkB eAny eCaseOpt
  eCaseSum eFind eLet ext_refl_wk ext_step_wk finValE hdrEkA hdrIkA hdrOpkId hdrPqId hdrSpkId
  mkStepAPqxdhHooks nat2EqE nat3EqE nat4EqE optMapE sidEqE sidKeyE v v_def)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBDl (redsHalted_kindRed_handle_cost_ge_dl_prep)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBKi (redsHalted_kindRed_handle_cost_ge_ki)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin
  (finishSpkWithPqrClampedBodyE_cost_eq finishStartSpkHaltedClampedCostAct
  redsHalted_kindRed_handle_cost_ge_prepFin)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (bhBaseOpkOkE bhE2EGuardE drvBase
  drvConsumedOpks drvCorrPrins drvInstMeta drvInsts drvRevAndConsumed drvRevSpks
  drvSetInstsAndMetaE e2eSidEqE extractDrKey32E extractSpkSk32E finishStartSlotE
  finishStartSpkGenE guardCheckPrinOpkE guardCorrOkE guardFindBundleE guardOpkAvailableE imOpkId
  imRespPrin imRespSpkIdx initFixedSpkAliceE initFixedSpkBobE initFixedSpkGsE listSnocE mbBundles
  mbOpks mbPrins mbSends miHdr miSid)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp eval_e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVal
  liftVar)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE liftIface qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl e2eRest e2eWireBij
  modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (E2EPureOp bundleT
  e2eSessionTargetIface hdrT)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables renaming sidT → ctSidT
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoExprOKRel PostTrue
  RelTrue absEnvOfAEnv absValOfShp autoExprRel_and autoExprRel_anyB autoExprRel_caseOpt_check
  autoExprRel_caseSum_check autoExprRel_eqN autoExprRel_findB autoExprRel_fst
  autoExprRel_ite_simple autoExprRel_letE autoExprRel_nat autoExprRel_none_check
  autoExprRel_op_hook autoExprRel_pair autoExprRel_snd autoExprRel_some_check autoExprRel_var
  sat_absEnvOfAEnv_of_envSat sat_absValOfShp_of_natRange shpBaseAbs)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_two_pow)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW numRegs
  opFitsK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navSteps)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_le_min)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (encode_idKey_len)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
  (eighteen_ell_add_28_le_sessionIOBound haltedPureKindRedSat_handle_eq kindStepShp_of_parts)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS compKindAnsPred
  compKindQueryCode e2eOpCod_adm e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits isNonHmacSessOp
  isPow8E2EOp keyIndRespLay keyIndRespLay_layEnc keyIndRespLay_valFitsW layKB layK_sLay_le
  pqxdhOpDomSer shortAnsAt_kindWire_iff wordBaseTD)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindArms (chArmKCOK17 crArmBudget17
  ijArmBudget17 recvTailBudget sendArmHandleBudget trArmKCOK_17_cap17)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (FinishStartCert KEOK.and
  KEOK.caseOptEq KEOK.fst KEOK.iteEq KEOK.letEq KEOK.mono KEOK.not KEOK.struct KEOK.vacuous
  KindGsInv haltedStepCtx isStruct isStruct_fits isStruct_noOps kiQueryOk_kindOK_ro stepQepC)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem (e_fs
  finishStart_keok_of_hwalk)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindH7Asm (GlueHyps asmB braid_keok
  dlArmBudget17 filterB finFuel haltedStepCertG_of_parts inlFuel kindStep_envFitsW_of_ramWidthOK
  negInitBudget17 prepB prepFuel prepOuterB_le_1000_prepCost recvTailBudget_xq17_close_le
  recvTailCtPre_holds recvTailKCOK_xq17 topFuel trackFuel trackK trkArgC trkLitC u64_keok)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core (AExpr KACtx KAOp KATy
  KCOK.mono KECtx KEOp KEOK.liftLet1 KEOK.snocAtomic KEOK.some KEOK.tabledSimple KEOK.zeroWork
  KEOK.zeroWork_eq KETy KindQC KindQDom costGateOpW kBij kIface kQC17 kQT kRT kRaw kTgt qDec rDec exists_liftEnv exprOps_liftE2EExpr_pure
  exprOps_mono fits_of_lt64 fits_opFitsK_of_le40 isZeroWork keok_of_autoExprOKRel keok_of_costGate
  kindBaseAbs kindPureCostHooks kindPureCostHooks_sound kindPureOpIo kindPureOpWork
  kindReach_bOn_iff mirror_kindOK mk_t24_sharp_cap pureifyComp_renameM sat_tightShp
  sessDomSer_noNat_time_le sessOp_toQ_len_le spqrQryOK_negInit_xq17_sharp tightB tightShp
  tyFlatNoNat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  compCostAtL_le_cost haltedPureKindRedCd_roQuery_compCostAtL_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_queriesIn_active withCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindF1 kindNatRC kindXS
  le_stepFuel_two phaseFuel_step_le_kindF0)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
  (drReceiveSemNF_full)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind
  KCOK.caseSum_pure KCOK.conseq KCOK.ret KCOK.sample_bv256 KEOK.caseSum KEOK.conseq
  KEOK.ghostStateJoin lowerKindE_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (baseCap codecShp
  sat_sid)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFitsFin
  KindFitsInit KindFitsStep KindStepFuel KindStepSem KindStepShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps
  finishKindClampedE_fits finishKindClampedE_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK (bhDomain_ki_encode_le
  compKindAnsPred_keyInd_encode_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK renaming
  KindReach.prin_pk_le → kindReach_prin_pk_le
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindFS kindInvN kindQTot
  kindReach kindReach_base kindReach_gsInv)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (kindDrvShpK
  kindReachShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK KindOK.anyM
  KindOK.bind KindOK.conseq KindOK.query KindOK.ret KindOK.sample compOps_isPure_liftE_kind
  compXB_and_exactX_le_dynX_rkSiteD haltedPureKindRedSat_phases_eq_lowerKindC inlR_renameM
  lowerKindC lowerKindC_bind lowerKindC_query_pure lowerKindC_ret lowerKindC_sample_pure
  lowerKindE lowerKindE_pure pureifyComp pureifyComp_eq_of_eq pureifyExpr pureifyExpr_eval
  rkPureOpW rkSiteD untabled_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.caseOpt KEOK.letE KEOK.pair KEOK.pure KEOK.tabledOp KindReach compKindQueryCode17
  compKindQueryCodecSpec17 kindDrvShp kindUniformShp xq17_keyInd_le xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations
  (kindStepSem_of_ansReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem (kindQTot_lt144
  kindStepAnsReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
  (CompKindQueryCodecSpec TwoUncoveredInlineOps eighteen_ell_add_26_le_sessionIOBound
  extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatTDS compNatTSS
  two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  compKindSampCode e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos pureKindRedOf)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compFullEMF compUnInl
  exprUnInl)
open Computational.Proofs.WordRAM.Native.DesCost (layK)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserPrefixed)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer prefixedFlatSer
  prefixedFlatSer_bits regQ_ge13 sEnc_eq_aEnc sessDomTy sessDom_noTbl sessDom_tyFlat sessOpFlat
  sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (ghostJoinPartsShpW)

/-! ## §1. Unified `bhE2EGuardE` Cost-Gated `AutoAbsIntV2` Engine & `prepStartSpk_kindOK` -/

local notation "bEnc" => BitCodec.encode
private abbrev bOn := onlineClampedBudget
private abbrev sLim (S : Setup) (b : QueryBudget) := min b.q_total S.N_send_tot
private abbrev kLim (S : Setup) (b : QueryBudget) (qStart : ℕ) :=
  min qStart (min b.q_total S.N_send_tot)
private abbrev dkT (S : Setup) (ℓ : ℕ) := (e2eDrvStateTy S ℓ).prod (cKeyIndQT S)
private abbrev gcSat (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :=
  e2eTargetGameCodecSat S ℓ Pt w
private abbrev prepSpkE {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : KACtx ℓ Pt} (b : QueryBudget) (qStart : ℕ) :=
  prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γ) b qStart
private abbrev kiQOkE {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : KACtx ℓ Pt} (b : QueryBudget) (qStart : ℕ) :=
  kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γ) b qStart

section SharedGuard
local notation "QDOM" => (fun _ _ => True)

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

local notation "EO" => KEOp ℓ MP
local notation "AOp" => KAOp ℓ MP
local notation "POp" => atomicPureOps ℓ Pt
local notation "LE" => liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C)
  (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
local notation "AOK" =>
  AutoExprOKRel (O := POp) w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)

local notation "aE" => aEnc ℓ Pt
local notation "kBA" => kindBaseAbs ℓ Pt
local notation "lΓ" => liftCtx (Pt := Pt)
local notation "lT" => liftTy (Pt := Pt)
private abbrev gPS (S : Setup) (ℓ : ℕ) : KETy ℓ :=
  .prod (e2eDrvStateTy S ℓ) (cSidT S)
private abbrev gUJ (S : Setup) (ℓ : ℕ) : KETy ℓ :=
  .prod (cFinT S.N_id) (cFinT S.N_recv)

private theorem keok_triv [BitCodec Pt] {cap : ℕ} {hWin : RAMWordWindow w}
    {qc : KindQC S ℓ w Pt MP hWin} {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt} {P : Env Γ → Prop}
    {e : Expr AOp Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e QDOM B' :=
  KEOK.conseq h (fun _ hp _ => hp) (fun _ _ _ _ _ => trivial) hB

private theorem keok_renameM [BitCodec Pt] {cap : ℕ} {hWin : RAMWordWindow w}
    {qc : KindQC S ℓ w Pt MP hWin} {Q_dom : KindQDom S ℓ w Pt MP hWin}
    {Γ Δ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {e : Expr AOp Γ t} {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) (hpull : ∀ ρ', P' ρ' → EnvFitsW w aE ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w aE ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (f v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (e.renameM f) Q' B := by
  unfold KEOK; rw [lowerKindE_renameM]; exact he.renameM f hpull

private def guardSid1E (b : QueryBudget) (qStart : ℕ) (isRepr : Bool) : Expr EO [gPS S ℓ] .bool :=
  eAny (kLim S b qStart) (drvInsts (.fst (v (.zero : Var [gPS S ℓ] _)))) fun d =>
    (match isRepr with | false => e2eSidEqE | true => rSidEqE)
      (miSid (v d)) (.snd (v (.zero : Var [gPS S ℓ] _)))

private def guardFindSendE (b : QueryBudget) (isRepr : Bool) :
    Expr EO [gPS S ℓ] (.opt (e2eMirrorSendEntryTy S ℓ)) :=
  eFind (sLim S b) (mbSends (drvBase (.fst (v (.zero : Var [gPS S ℓ] _))))) fun sbh =>
    (match isRepr with | false => e2eSidEqE | true => rSidEqE)
      (.fst (v sbh)) (.snd (v (.zero : Var [gPS S ℓ] _)))

private def guardFindBndE (b : QueryBudget) (isRepr : Bool) :
    Expr EO [e2eMirrorSendEntryTy S ℓ, gPS S ℓ] (.opt (gUJ S ℓ)) :=
  (match isRepr with | false => guardFindBundleE | true => rFindBndE) (min b.q_total S.N_spk_tot)
    (mbBundles (drvBase (.fst (.var (.succ .zero)))))
    (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero)))

private def guardChkOpkE (b : QueryBudget) (isRepr : Bool) :
    Expr EO [gUJ S ℓ, e2eMirrorSendEntryTy S ℓ, gPS S ℓ] .bool :=
  (match isRepr with | false => guardCheckPrinOpkE | true => rChkOpkE)
    b.q_total (min b.q_total S.N_opk_tot)
    (drvBase (.fst (.var (.succ (.succ .zero)))))
    (.var .zero) (.fst (.snd (.var (.succ .zero))))

private def guardOpkAvailE (b : QueryBudget) (qStart : ℕ) :
    Expr EO [gUJ S ℓ, e2eMirrorSendEntryTy S ℓ, gPS S ℓ] .bool :=
  guardOpkAvailableE (kLim S b qStart) b.q_total (drvInstMeta (.fst (.var (.succ (.succ .zero)))))
    (drvConsumedOpks (.fst (.var (.succ (.succ .zero)))))
    (.var .zero) (.fst (.snd (.var (.succ .zero))))

private def guardCorrOkSubE (b : QueryBudget) :
    Expr EO [gUJ S ℓ, e2eMirrorSendEntryTy S ℓ, gPS S ℓ] .bool :=
  guardCorrOkE b.q_total (drvCorrPrins (.fst (.var (.succ (.succ .zero)))))
    (.fst (.var .zero)) (.fst (.snd (.var (.succ .zero))))

private def guardInnerRaw (isRepr : Bool) (b : QueryBudget) (qStart : ℕ) :
    Expr EO [gPS S ℓ] (.opt (.prod hdrT (.prod bundleT (gUJ S ℓ)))) :=
  let nI := kLim S b qStart
  let ps : Var [gPS S ℓ] _ := .zero
  .ite (guardSid1E (S := S) (ℓ := ℓ) (MP := MP) b qStart isRepr) .none
    (eCaseOpt (guardFindSendE (S := S) (ℓ := ℓ) (MP := MP) b isRepr) .none fun sbh =>
      .ite (eAny nI (drvInsts (.fst (v ps))) fun d => e2ePureOp (.pbytesEq 32 32)
            (.pair (hdrEkA (miHdr (v d))) (hdrEkA (.snd (.snd (v sbh))))))
        .none
        (eCaseOpt (guardFindBndE (S := S) (ℓ := ℓ) (MP := MP) b isRepr) .none fun uj =>
          .ite (.and (.and (guardChkOpkE (S := S) (ℓ := ℓ) (MP := MP) b isRepr)
                (guardOpkAvailE (S := S) (ℓ := ℓ) (MP := MP) b qStart))
              (guardCorrOkSubE (S := S) (ℓ := ℓ) (MP := MP) b))
            (.some (.pair (.snd (.snd (v sbh))) (.pair (.fst (.snd (v sbh))) (v uj))))
            .none))

private def guardInner (isRepr : Bool) (b : QueryBudget) (qStart : ℕ) :=
  LE (guardInnerRaw (S := S) (ℓ := ℓ) (MP := MP) isRepr b qStart)

private def fsGuardRen {Γ : KECtx ℓ} : ∀ ⦃u⦄, Var (lΓ [gPS S ℓ]) u →
      Var (lT (gPS S ℓ) :: lΓ Γ) u
  | _, .zero => .zero

private theorem pure_of_e2e_lift {Γ : KECtx ℓ} {t : KETy ℓ}
    (e : Expr EO Γ t) (h : ExprOps (Sum.elim (fun _ => True) (fun _ => False)) e) :
    ExprOps IsPureE2EOp (LE e) :=
  exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;>
    [exact trivial; exact ho.elim; exact ho.elim])
    _ (exprOps_liftE2EExpr_pure (fun _ => True) e h)

private theorem bits_le32 {m : ℕ} (hm : m ≤ 2 ^ 32) : bits m ≤ 33 :=
  (bits_mono hm).trans (by decide : bits (2 ^ 32) ≤ 33)

section Cost0Combinators
variable {S₀ : Sig} {O : Ops S₀} {enc : ∀ b : S₀.Base, S₀.den b → List Bool}
  {B : BaseAbs S₀ enc} {opW : (o : O.Op) → (O.dom o).denote → ℕ}
  {Γ : List (Ty S₀)} {ε : AbsEnv B Γ}

local notation "A0" => AutoExprOKRel w enc B opW

private theorem findB_cost0 {t : Ty S₀} {K : ℕ} {l : Expr O Γ (.list t)}
    {p : Expr O (t :: Γ) .bool} {ul : AbsVal B (.list t)} {Pl}
    (hK : Fits w K) (hl : A0 ε RelTrue l ul Pl 0)
    (hp : A0 (.cons ul.2 ε) RelTrue p .top PostTrue 0) :
    A0 ε RelTrue (.findB K l p) (.any, ul.2) PostTrue 0 :=
  autoExprRel_findB hK hl hp (by simp)

private theorem anyB_cost0 {t : Ty S₀} {K : ℕ} {l : Expr O Γ (.list t)}
    {p : Expr O (t :: Γ) .bool} {ul : AbsVal B (.list t)} {Pl}
    (hK : Fits w K) (hl : A0 ε RelTrue l ul Pl 0)
    (hp : A0 (.cons ul.2 ε) RelTrue p .top PostTrue 0) :
    A0 ε RelTrue (.anyB K l p) .top PostTrue 0 :=
  autoExprRel_anyB hK hl hp (by simp)

private theorem letE_cost0 {t u : Ty S₀} {x : Expr O Γ t} {body : Expr O (t :: Γ) u}
    {ux : AbsVal B t} {ub : AbsVal B u} {Px} (hx : A0 ε RelTrue x ux Px 0)
    (hb : A0 (.cons ux ε) RelTrue body ub PostTrue 0) :
    A0 ε RelTrue (.letE x body) ub PostTrue 0 :=
  autoExprRel_letE hx (fun _ _ _ _ _ _ => trivial) hb (by simp)

private theorem and_cost0 {a b : Expr O Γ .bool} {Pa Pb}
    (ha : A0 ε RelTrue a BoolAbs.top Pa 0) (hb : A0 ε RelTrue b BoolAbs.top Pb 0) :
    A0 ε RelTrue (.and a b) BoolAbs.top PostTrue 0 :=
  autoExprRel_and (ab := BoolAbs.top) ha hb le_rfl

private theorem ite_cost0 {t : Ty S₀} {c : Expr O Γ .bool} {a b : Expr O Γ t}
    {Pc} {u : AbsVal B t} (hc : A0 ε RelTrue c BoolAbs.top Pc 0)
    (ha : A0 ε RelTrue a u PostTrue 0) (hb : A0 ε RelTrue b u PostTrue 0) :
    A0 ε RelTrue (.ite c a b) u PostTrue 0 :=
  autoExprRel_ite_simple (bc := BoolAbs.top) hc ha hb le_rfl le_rfl

private theorem caseOpt_cost0 {a t : Ty S₀} {e : Expr O Γ (.opt a)}
    {en : Expr O Γ t} {es : Expr O (a :: Γ) t} {tg : OptTag} {ae : AbsVal B a}
    {Pe} {u : AbsVal B t} (he : A0 ε RelTrue e (tg, ae) Pe 0)
    (hn : A0 ε RelTrue en u PostTrue 0) (hs : A0 (.cons ae ε) RelTrue es u PostTrue 0) :
    A0 ε RelTrue (.caseOpt e en es) u PostTrue 0 :=
  autoExprRel_caseOpt_check (tg := tg) (ae := ae) (Rn := RelTrue) (Rs := RelTrue)
    he (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) hn hs le_rfl le_rfl

private theorem caseSum_cost0 {a b t : Ty S₀} {e : Expr O Γ (.sum a b)}
    {el : Expr O (a :: Γ) t} {er : Expr O (b :: Γ) t} {as : AbsVal B (.sum a b)}
    {Pe} {u : AbsVal B t} (he : A0 ε RelTrue e as Pe 0)
    (hl : A0 (.cons as.2.1 ε) RelTrue el u PostTrue 0)
    (hr : A0 (.cons as.2.2 ε) RelTrue er u PostTrue 0) :
    A0 ε RelTrue (.caseSum e el er) u PostTrue 0 :=
  autoExprRel_caseSum_check (tg := as.1) (al := as.2.1) (ar := as.2.2)
    (Rl := RelTrue) (Rr := RelTrue) he (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) hl hr le_rfl le_rfl
end Cost0Combinators

private theorem fits_opFitsK_of_hFio {nIO X : ℕ} (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hX : 16 * (X + 1) ≤ nIO + 2 ^ 20) : Fits w (opFitsK * w * (X + 1)) := by
  refine fits_mono hFio ?_; dsimp only [opFitsK]; rw [Nat.mul_comm 16 w, Nat.mul_assoc]
  exact Nat.mul_le_mul_left w hX

private def guardOpVal [BitCodec Pt] : (o : AtomicPureOp) → AbsVal kBA ((POp).dom o) →
      AbsVal kBA ((POp).cod o)
  | .finEq _, _ | .pu32Eq, _ | .pbytesEq _ _, _ | .bytesEq _ _, _ => BoolAbs.top
  | .finVal n, _ => { cap := n - 1 }
  | .pu32ToNat, _ => { cap := 2 ^ 32 - 1 }
  | .pu32OfNat, _ => (1, 32)
  | o, _ => AbsVal.bot kBA ((POp).cod o)

private def guardOpIo [BitCodec Pt] : (o : AtomicPureOp) → AbsVal kBA ((POp).dom o) → ℕ
  | .finEq _, _ | .pu32Eq, _ => 4
  | .finVal _, _ | .pu32ToNat, _ | .pu32OfNat, _ => 2
  | .pbytesEq m₁ m₂, a => kindPureOpIo ℓ Pt (.pbytesEq m₁ m₂) a
  | .bytesEq m₁ m₂, a => kindPureOpIo ℓ Pt (.bytesEq m₁ m₂) a
  | _, _ => 0

private def guardOpCond [BitCodec Pt] : (o : AtomicPureOp) → AbsVal kBA ((POp).dom o) → Prop
  | .finEq n, _ | .finVal n, _ => n ≤ 2 ^ 32
  | .pu32Eq, _ | .pu32ToNat, _ => True
  | .pu32OfNat, a => a.cap ≤ 2 ^ 32
  | .pbytesEq m₁ m₂, a | .bytesEq m₁ m₂, a =>
      35 + 13 * (min a.1.2 a.2.2 / 64) ≤ 27200 * (m₁.val + m₂.val)
  | _, _ => False

private def guardOpHooks [BitCodec Pt] : OpAbsHooks POp kBA where
  opVal := guardOpVal (ℓ := ℓ) (Pt := Pt)
  opIo := guardOpIo (ℓ := ℓ) (Pt := Pt)
  opWork _ _ := 0
  opCond := guardOpCond (ℓ := ℓ) (Pt := Pt)

private theorem guardOpHooks_sound [BitCodec Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) :
    (guardOpHooks (ℓ := ℓ) (Pt := Pt)).Sound w (costGateOpW ℓ w 27200 Pt) := by
  intro o a x hfx hsat hc
  have hKC := kindPureCostHooks_sound ℓ w 27200 Pt hWin hPt o a x hfx hsat
  cases o with
  | finEq n | finVal n | pu32Eq | pu32ToNat | pu32OfNat =>
      have ⟨_, hio, hw⟩ := hKC (by
        try have := bits_le32 hc
        dsimp only [kindPureCostHooks, kindPureOpWork, kindPureOpIo, atomicPureOps, AtomicPureOp.cost]
        bound_solve)
      refine ⟨?_, hio.trans (by
        try have := bits_le32 hc
        dsimp only [kindPureCostHooks, kindPureOpIo, guardOpHooks, guardOpIo]; bound_solve), hw⟩
      first
        | exact trivial
        | exact Nat.le_pred_of_lt x.isLt
        | exact Nat.le_pred_of_lt x.toNat_lt
        | exact ⟨le_rfl, by
            change (bEnc (BitVec.ofNat 32 x)).length ≤ 32; rw [encode_bv_length]⟩
  | pbytesEq _ _ | bytesEq _ _ => have ⟨_, hio, hw⟩ := hKC hc; exact ⟨trivial, hio, hw⟩
  | _ => exact hc.elim

private abbrev guardPsU [BitCodec Pt] (S : Setup) (ℓ nIO nInst k : ℕ) :
    AbsVal (kindBaseAbs ℓ Pt) (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S)) :=
  absValOfShp (enc := aEnc ℓ Pt) (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
    (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)), codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))

local macro "guard_dsimp" : tactic => `(tactic|
  dsimp only [guardInner, guardInnerRaw, guardSid1E, guardFindSendE, guardFindBndE,
    guardChkOpkE, guardOpkAvailE, guardCorrOkSubE, e2eSidEqE, guardFindBundleE,
    guardCheckPrinOpkE, guardOpkAvailableE, guardCorrOkE, bhBaseOpkOkE, rFindBndE,
    rChkOpkE, rBaseOpkE, rMbPrins, rMbOpks, drvInsts, drvInstMeta, drvConsumedOpks,
    drvBase, drvCorrPrins, mbSends, mbBundles, mbPrins, mbOpks, miSid, miHdr, imRespPrin,
    imRespSpkIdx, imOpkId, bndSpkB, bndPqB, bndIkB, bndOpkB, hdrEkA, hdrSpkId, hdrPqId,
    optMapE, eLet, eCaseOpt, eCaseSum, eFind, eAny, e2ePureOp, v, Ext.wk, Ext.refl,
    Ext.step, liftE2EExpr, liftE2EOp, liftPureOp, castExprTy, liftVar, pureifyExpr, exprUnInl,
    guardPsU, gPS, gUJ, drvTy, e2eDrvStateTy, e2eModelInstTy, e2eInstMetaTy,
    e2eMirrorBaseTy, e2eMirrorPrinEntryTy, e2eMirrorBundleEntryTy, e2eMirrorOpkEntryTy,
    e2eMirrorSendEntryTy, bundleT, hdrT, sidT, cSidT, ctSidT, cFinT, cPB, cPU32,
    CryptoVerification.E2E.Costed.sidT,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT,
    CryptoVerification.E2E.Costed.FinT, CryptoVerification.E2E.Costed.PB,
    CryptoVerification.E2E.Costed.PU32, liftCtx,
    liftTy, absValOfShp, tightShp, tightB, kindDrvShp, kindUniformShp, codecShp, baseCap])

local macro "guard_leaf" hWin:ident : tactic => `(tactic| (
  (try dsimp only [kindBaseAbs, shpBaseAbs, guardOpHooks, guardOpVal, guardOpIo,
    guardOpCond, kindPureOpWork, kindPureOpIo, liftPureOp, AtomicPureOp.cost, PNat.val_ofNat])
  (try simp only [Nat.add_eq, Nat.succ_eq_add_one])
  first
    | (apply fits_opFitsK_of_le40 $hWin; omega)
    | (apply fits_of_lt64 $hWin; omega)
    | omega))

local macro "guard_auto_run_core" hWin:ident hPt:ident : tactic => `(tactic| (
  guard_dsimp
  auto_expr_v2 (guardOpHooks (ℓ := ℓ) (Pt := Pt)) (guardOpHooks_sound (ℓ := ℓ) (Pt := Pt) $hWin $hPt)
    join:= (dsimp only [AbsVal.join, BoolAbs.join, NatAbs.join, OptTag.join, kindBaseAbs, shpBaseAbs])
    lemmas:=[@anyB_cost0, @findB_cost0, @letE_cost0]
    leaf:= (guard_leaf $hWin)))

local macro "guard_auto_run" hWin:ident hPt:ident hFio:ident : tactic => `(tactic| (
  guard_dsimp
  auto_expr_v2 (guardOpHooks (ℓ := ℓ) (Pt := Pt)) (guardOpHooks_sound (ℓ := ℓ) (Pt := Pt) $hWin $hPt)
    join:= (dsimp only [AbsVal.join, BoolAbs.join, NatAbs.join, OptTag.join, kindBaseAbs, shpBaseAbs])
    lemmas:=[@anyB_cost0, @findB_cost0, @letE_cost0]
    leaf:= (
      (try dsimp only [kindBaseAbs, shpBaseAbs, guardOpHooks, guardOpVal, guardOpIo,
        guardOpCond, kindPureOpWork, kindPureOpIo, liftPureOp, AtomicPureOp.cost, PNat.val_ofNat])
      (try simp only [Nat.add_eq, Nat.succ_eq_add_one])
      first
        | (apply fits_opFitsK_of_le40 $hWin; omega)
        | (apply fits_opFitsK_of_hFio $hFio; omega)
        | (apply fits_of_lt64 $hWin; omega)
        | omega)))

private theorem guardSub_pure (isRepr : Bool) (b : QueryBudget) (qStart : ℕ) :
    ExprOps IsPureE2EOp (guardInner (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) isRepr b qStart) ∧
    ExprOps IsPureE2EOp (LE (guardSid1E (S := S) (ℓ := ℓ) (MP := MP) b qStart isRepr)) ∧
    ExprOps IsPureE2EOp (LE (guardFindSendE (S := S) (ℓ := ℓ) (MP := MP) b isRepr)) ∧
    ExprOps IsPureE2EOp (LE (guardFindBndE (S := S) (ℓ := ℓ) (MP := MP) b isRepr)) ∧
    ExprOps IsPureE2EOp (LE (guardChkOpkE (S := S) (ℓ := ℓ) (MP := MP) b isRepr)) ∧
    ExprOps IsPureE2EOp (LE (guardOpkAvailE (S := S) (ℓ := ℓ) (MP := MP) b qStart)) ∧
    ExprOps IsPureE2EOp (LE (guardCorrOkSubE (S := S) (ℓ := ℓ) (MP := MP) b)) := by
  have hS1 : ExprOps (Sum.elim (fun _ => True) (fun _ => False))
      (guardSid1E (S := S) (ℓ := ℓ) (MP := MP) b qStart isRepr) := by
    cases isRepr <;> simp [guardSid1E, e2eSidEqE, rSidEqE, sidEqE, nat4EqE, nat3EqE, nat2EqE,
      sidKeyE, finValE, drvInsts, miSid, eLet, eCaseSum, eAny, v, e2ePureOp, ExprOps, Sum.elim]
  have hFS : ExprOps (Sum.elim (fun _ => True) (fun _ => False))
      (guardFindSendE (S := S) (ℓ := ℓ) (MP := MP) b isRepr) := by
    cases isRepr <;> simp [guardFindSendE, e2eSidEqE, rSidEqE, sidEqE, nat4EqE, nat3EqE, nat2EqE,
      sidKeyE, finValE, drvBase, mbSends, eLet, eCaseSum, eFind, v, e2ePureOp, ExprOps, Sum.elim]
  have hFB : ExprOps (Sum.elim (fun _ => True) (fun _ => False))
      (guardFindBndE (S := S) (ℓ := ℓ) (MP := MP) b isRepr) := by
    cases isRepr <;> simp [guardFindBndE, guardFindBundleE, rFindBndE, drvBase, mbBundles,
      bndSpkB, bndPqB, hdrSpkId, hdrPqId, optMapE, eCaseOpt, eLet, eFind, v, e2ePureOp, ExprOps, Sum.elim]
  have hCO : ExprOps (Sum.elim (fun _ => True) (fun _ => False))
      (guardChkOpkE (S := S) (ℓ := ℓ) (MP := MP) b isRepr) := by
    cases isRepr <;> simp [guardChkOpkE, guardCheckPrinOpkE, rChkOpkE, bhBaseOpkOkE, rBaseOpkE,
      rMbPrins, rMbOpks, drvBase, mbPrins, mbOpks, bndIkB, bndOpkB, eLet, eCaseOpt, eAny, v,
      e2ePureOp, ExprOps, Sum.elim]
  have hOA : ExprOps (Sum.elim (fun _ => True) (fun _ => False))
      (guardOpkAvailE (S := S) (ℓ := ℓ) (MP := MP) b qStart) := by
    simp [guardOpkAvailE, guardOpkAvailableE, drvInstMeta, drvConsumedOpks, imRespPrin,
      imRespSpkIdx, imOpkId, bndOpkB, eLet, eCaseOpt, eAny, v, e2ePureOp, ExprOps, Sum.elim]
  have hCC : ExprOps (Sum.elim (fun _ => True) (fun _ => False))
      (guardCorrOkSubE (S := S) (ℓ := ℓ) (MP := MP) b) := by
    simp [guardCorrOkSubE, guardCorrOkE, drvCorrPrins, bndOpkB, eLet, eCaseOpt, eAny, v,
      e2ePureOp, ExprOps, Sum.elim]
  have hInner : ExprOps (Sum.elim (fun _ => True) (fun _ => False))
      (guardInnerRaw (S := S) (ℓ := ℓ) (MP := MP) isRepr b qStart) := by
    unfold guardInnerRaw
    simp [ExprOps, eCaseOpt, eAny, drvInsts, hdrEkA, miHdr, v, e2ePureOp, Sum.elim,
      hS1, hFS, hFB, hCO, hOA, hCC]
  exact ⟨pure_of_e2e_lift _ hInner, pure_of_e2e_lift _ hS1, pure_of_e2e_lift _ hFS,
    pure_of_e2e_lift _ hFB, pure_of_e2e_lift _ hCO, pure_of_e2e_lift _ hOA, pure_of_e2e_lift _ hCC⟩

private theorem natLit_cost0 [BitCodec Pt] (hWin : RAMWordWindow w)
    {Γ : KACtx ℓ Pt} {ε : AbsEnv kBA Γ} (k : ℕ)
    (hk : k ≤ 2 ^ 32) : AOK ε RelTrue (.nat k) { cap := 2 ^ 32 } PostTrue 0 :=
  fun _ _ _ _ => ⟨fits_of_lt64 hWin (by omega), hk, trivial, le_rfl⟩

private theorem finVal_cost0 [BitCodec Pt] (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) {Γ : KACtx ℓ Pt}
    {ε : AbsEnv kBA Γ} {n : ℕ} (hn : n ≤ 2 ^ 32)
    {e : Expr POp Γ (.base (.fin n))} {a : AbsVal kBA (.base (.fin n))}
    (he : AOK ε RelTrue e a PostTrue 0) :
    AOK ε RelTrue (.op (O := POp) (.finVal n) e) { cap := 2 ^ 32 } PostTrue 0 :=
  fun ρ hF hSat hR => by
    have h := autoExprRel_op_hook (guardOpHooks (ℓ := ℓ) (Pt := Pt))
      (guardOpHooks_sound (ℓ := ℓ) (Pt := Pt) hWin hPt) (.finVal n) he { cap := n - 1 } 2 0 hn rfl rfl rfl
      (fits_of_lt64 hWin (by show n - 1 < 2 ^ 64; omega))
      (fits_opFitsK_of_le40 hWin (by omega)) le_rfl ρ hF hSat hR
    exact ⟨h.1, h.2.1.trans ((Nat.sub_le n 1).trans hn), trivial, h.2.2.2⟩

private theorem guardSidEq_pure {Δ : KECtx ℓ} : ExprOps IsPureE2EOp (LE (sidEqE
      (mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT (e2eSessionTargetIface ℓ))
      (.fst (.var (Var.zero : Var (.prod (cSidT S) (cSidT S) :: Δ) _)))
      (.snd (.var (Var.zero : Var (.prod (cSidT S) (cSidT S) :: Δ) _))))) := by
  refine pure_of_e2e_lift _ ?_
  simp [sidEqE, nat4EqE, nat3EqE, nat2EqE, sidKeyE, finValE, eCaseSum, v,
    e2ePureOp, ExprOps, Sum.elim]

private theorem guardSidKey_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hPt : ∀ p : Pt, (bEnc p).length ≤ 768)
    {Δ : KECtx ℓ} {εΔ : AbsEnv kBA (lΓ Δ)}
    {s : Expr EO Δ (cSidT S)} {a : AbsVal kBA (sidT (ℓ := ℓ) (Pt := Pt) S)}
    (hsP : ExprOps IsPureE2EOp (LE s)) (hs : AOK εΔ RelTrue (pureifyExpr (LE s) hsP) a PostTrue 0)
    (hP : ExprOps IsPureE2EOp (LE (sidKeyE
      (mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        (e2eSessionTargetIface ℓ)) s))) :
    AOK εΔ RelTrue (pureifyExpr _ hP)
      ({ cap := 2 ^ 32 }, ({ cap := 2 ^ 32 }, ({ cap := 2 ^ 32 }, { cap := 2 ^ 32 })))
      PostTrue 0 := by
  dsimp only [sidKeyE, finValE, mkStepAPqxdhHooks, eCaseSum, e2ePureOp, v, Ext.wk,
    Ext.refl, Ext.step, liftE2EExpr, liftE2EOp, liftPureOp, liftVar, castExprTy,
    pureifyExpr, exprUnInl]
  have p4 : ∀ {Γ} {ε : AbsEnv kBA Γ} {e0 e1 e2 e3 : Expr POp Γ .nat},
      AOK ε RelTrue e0 { cap := 2 ^ 32 } PostTrue 0 →
      AOK ε RelTrue e1 { cap := 2 ^ 32 } PostTrue 0 →
      AOK ε RelTrue e2 { cap := 2 ^ 32 } PostTrue 0 →
      AOK ε RelTrue e3 { cap := 2 ^ 32 } PostTrue 0 →
      AOK ε RelTrue (.pair e0 (.pair e1 (.pair e2 e3)))
        ({ cap := 2 ^ 32 }, ({ cap := 2 ^ 32 }, ({ cap := 2 ^ 32 }, { cap := 2 ^ 32 })))
        PostTrue 0 := fun h0 h1 h2 h3 =>
    autoExprRel_pair h0 (autoExprRel_pair h1 (autoExprRel_pair h2 h3 le_rfl) le_rfl) le_rfl
  let fv {Γ} {ε : AbsEnv kBA Γ} {n} (hn : n ≤ 2 ^ 32) {e} {a}
      (he : AOK ε RelTrue e a PostTrue 0) := finVal_cost0 hWin hPt hn he
  let nl {Γ} {ε : AbsEnv kBA Γ} (k : ℕ) (hk : k ≤ 2 ^ 32) :=
    natLit_cost0 (ℓ := ℓ) (Pt := Pt) hWin (ε := ε) k hk
  refine caseSum_cost0 hs ?_ (caseSum_cost0 (autoExprRel_var Var.zero) ?_
    (caseSum_cost0 (autoExprRel_var Var.zero) ?_ ?_))
  · exact p4 (nl 0 (by omega)) (fv hS.1 (autoExprRel_fst (autoExprRel_var Var.zero)))
      (fv hS.2.2.2.2.1 (autoExprRel_snd (autoExprRel_var Var.zero))) (nl 0 (by omega))
  · exact p4 (nl 1 (by omega)) (fv hS.1 (autoExprRel_fst (autoExprRel_var Var.zero)))
      (fv hS.2.2.2.2.2 (autoExprRel_snd (autoExprRel_var Var.zero))) (nl 0 (by omega))
  · exact p4 (nl 2 (by omega)) (fv hS.1 (autoExprRel_fst (autoExprRel_var Var.zero)))
      (fv hS.2.1 (autoExprRel_fst (autoExprRel_snd (autoExprRel_var Var.zero))))
      (fv hS.2.2.1 (autoExprRel_snd (autoExprRel_snd (autoExprRel_var Var.zero))))
  · exact p4 (nl 3 (by omega)) (fv hS.1 (autoExprRel_fst (autoExprRel_var Var.zero)))
      (fv hS.2.1 (autoExprRel_fst (autoExprRel_snd (autoExprRel_var Var.zero))))
      (fv hS.2.2.2.1 (autoExprRel_snd (autoExprRel_snd (autoExprRel_var Var.zero))))

private theorem sidKey_pure {Δ : KECtx ℓ} {s : Expr EO Δ (cSidT S)}
    (hs : ExprOps (Sum.elim (fun _ => True) (fun _ => False)) s) :
    ExprOps IsPureE2EOp (LE (sidKeyE
      (mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        (e2eSessionTargetIface ℓ)) s)) := by
  refine pure_of_e2e_lift _ ?_
  simp only [sidKeyE, finValE, eCaseSum, v, e2ePureOp, ExprOps, Sum.elim, hs, and_self]

private theorem nat4Eq_auto [BitCodec Pt] {Γ : KACtx ℓ Pt} {ε : AbsEnv kBA Γ}
    {e1 e2 : Expr POp Γ (.prod .nat (.prod .nat (.prod .nat .nat)))}
    {a1 a2 : AbsVal kBA (.prod .nat (.prod .nat (.prod .nat .nat)))}
    (h1 : AOK ε RelTrue e1 a1 PostTrue 0) (h2 : AOK ε RelTrue e2 a2 PostTrue 0) :
    AOK ε RelTrue (.and (.eqN (.fst e1) (.fst e2))
      (.and (.eqN (.fst (.snd e1)) (.fst (.snd e2)))
        (.and (.eqN (.fst (.snd (.snd e1))) (.fst (.snd (.snd e2))))
          (.eqN (.snd (.snd (.snd e1))) (.snd (.snd (.snd e2))))))) BoolAbs.top PostTrue 0 :=
  and_cost0 (autoExprRel_eqN (autoExprRel_fst h1) (autoExprRel_fst h2) le_rfl)
    (and_cost0 (autoExprRel_eqN (autoExprRel_fst (autoExprRel_snd h1))
        (autoExprRel_fst (autoExprRel_snd h2)) le_rfl)
      (and_cost0 (autoExprRel_eqN (autoExprRel_fst (autoExprRel_snd (autoExprRel_snd h1)))
          (autoExprRel_fst (autoExprRel_snd (autoExprRel_snd h2))) le_rfl)
        (autoExprRel_eqN (autoExprRel_snd (autoExprRel_snd (autoExprRel_snd h1)))
          (autoExprRel_snd (autoExprRel_snd (autoExprRel_snd h2))) le_rfl)))

private theorem pureify_lift_letE {Δ : KECtx ℓ} {a b : KETy ℓ}
    (x : Expr EO Δ a) (y : Expr EO (a :: Δ) b) (h : ExprOps IsPureE2EOp (LE (.letE x y))) :
    pureifyExpr (LE (.letE x y)) h = .letE (pureifyExpr (LE x) h.1) (pureifyExpr (LE y) h.2) := rfl

private theorem pureify_lift_anyB {Δ : KECtx ℓ} {a : KETy ℓ}
    (K : ℕ) (l : Expr EO Δ (.list a)) (p : Expr EO (a :: Δ) .bool)
    (h : ExprOps IsPureE2EOp (LE (.anyB K l p))) :
    pureifyExpr (LE (.anyB K l p)) h = .anyB K (pureifyExpr (LE l) h.1) (pureifyExpr (LE p) h.2) := rfl

private theorem pureify_lift_findB {Δ : KECtx ℓ} {a : KETy ℓ}
    (K : ℕ) (l : Expr EO Δ (.list a)) (p : Expr EO (a :: Δ) .bool)
    (h : ExprOps IsPureE2EOp (LE (.findB K l p))) :
    pureifyExpr (LE (.findB K l p)) h = .findB K (pureifyExpr (LE l) h.1) (pureifyExpr (LE p) h.2) := rfl

private theorem pureify_lift_nat4Eq {Δ : KECtx ℓ}
    (x y : Expr EO Δ (.prod .nat (.prod .nat (.prod .nat .nat))))
    (hx : ExprOps IsPureE2EOp (LE x)) (hy : ExprOps IsPureE2EOp (LE y))
    (h : ExprOps IsPureE2EOp (LE (nat4EqE x y))) :
    pureifyExpr (LE (nat4EqE x y)) h =
      .and (.eqN (.fst (pureifyExpr (LE x) hx)) (.fst (pureifyExpr (LE y) hy)))
        (.and (.eqN (.fst (.snd (pureifyExpr (LE x) hx))) (.fst (.snd (pureifyExpr (LE y) hy))))
          (.and (.eqN (.fst (.snd (.snd (pureifyExpr (LE x) hx)))) (.fst (.snd (.snd (pureifyExpr (LE y) hy)))))
            (.eqN (.snd (.snd (.snd (pureifyExpr (LE x) hx)))) (.snd (.snd (.snd (pureifyExpr (LE y) hy))))))) := rfl

private theorem guardSidEqBody_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hPt : ∀ p : Pt, (bEnc p).length ≤ 768)
    {Δ : KECtx ℓ} {εΔ : AbsEnv kBA (lΓ Δ)}
    {a1 a2 : AbsVal kBA (sidT (ℓ := ℓ) (Pt := Pt) S)}
    (hP : ExprOps IsPureE2EOp (LE (sidEqE
      (mkStepAPqxdhHooks ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT (e2eSessionTargetIface ℓ))
      (.fst (.var (Var.zero : Var (.prod (cSidT S) (cSidT S) :: Δ) _)))
      (.snd (.var (Var.zero : Var (.prod (cSidT S) (cSidT S) :: Δ) _)))))) :
    AOK (.cons (a1, a2) εΔ) RelTrue (pureifyExpr _ hP) BoolAbs.top PostTrue 0 := by
  let εP : AbsEnv kBA (lΓ (.prod (cSidT S) (cSidT S) :: Δ)) := .cons (a1, a2) εΔ
  have hV0 := autoExprRel_var (O := POp) (w := w) (enc := aE)
    (B := kBA) (opW := costGateOpW ℓ w 27200 Pt) (ε := εP) (R := RelTrue) Var.zero
  have hP1 := sidKey_pure (S := S) (MP := MP) (Δ := .prod (cSidT S) (cSidT S) :: Δ)
    (s := .fst (.var .zero)) trivial
  have hP2 := sidKey_pure (S := S) (MP := MP) (Δ := .prod (cSidT S) (cSidT S) :: Δ)
    (s := .snd (.var .zero)) trivial
  have hK1 := guardSidKey_auto (MP := MP) hWin hS hPt (εΔ := εP)
    (s := .fst (.var (Var.zero : Var (.prod (cSidT S) (cSidT S) :: Δ) _))) (a := a1)
    trivial (autoExprRel_fst hV0) hP1
  have hK2 := guardSidKey_auto (MP := MP) hWin hS hPt (εΔ := εP)
    (s := .snd (.var (Var.zero : Var (.prod (cSidT S) (cSidT S) :: Δ) _))) (a := a2)
    trivial (autoExprRel_snd hV0) hP2
  dsimp only [sidEqE] at hP ⊢
  rw [pureify_lift_nat4Eq (MP := MP) _ _ hP1 hP2]
  exact nat4Eq_auto hK1 hK2

section GuardAutoSub
variable [BitCodec Pt] {b : QueryBudget} {qStart nIO nInst k : ℕ}
  (hWin : RAMWordWindow w) (hS : SetupFits32 S) (hqF : Fits w b.q_total)
  (hPt : ∀ p : Pt, (bEnc p).length ≤ 768)
include hWin hS hqF hPt

local notation "gU" => guardPsU (Pt := Pt) S ℓ nIO nInst k

omit hqF in
private theorem rSidEq_loop_auto {tE : KETy ℓ} {uE : AbsVal kBA (lT (.prod (cSidT S) tE))}
    (hP : ExprOps IsPureE2EOp (LE (rSidEqE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (.fst (v (Var.zero : Var (.prod (cSidT S) tE :: [gPS S ℓ]) _)))
      (.snd (v (Var.succ Var.zero : Var (.prod (cSidT S) tE :: [gPS S ℓ]) _))) :
      Expr EO (.prod (cSidT S) tE :: [gPS S ℓ]) .bool))) :
    AOK (.cons uE (.cons gU .nil)) RelTrue
      (pureifyExpr (LE (rSidEqE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.fst (v (Var.zero : Var (.prod (cSidT S) tE :: [gPS S ℓ]) _)))
        (.snd (v (Var.succ Var.zero : Var (.prod (cSidT S) tE :: [gPS S ℓ]) _))) :
        Expr EO (.prod (cSidT S) tE :: [gPS S ℓ]) .bool)) hP)
      BoolAbs.top PostTrue 0 := by
  dsimp only [rSidEqE, eLet, v, Ext.wk, Ext.refl, Ext.step] at hP ⊢
  rw [pureify_lift_letE (MP := MP)]
  exact letE_cost0 (autoExprRel_pair (Pa := PostTrue) (autoExprRel_fst (autoExprRel_var Var.zero))
      (autoExprRel_snd (autoExprRel_var (.succ Var.zero))) le_rfl)
    (guardSidEqBody_auto (MP := MP) (Δ := [.prod (cSidT S) tE, gPS S ℓ]) hWin hS hPt
      (guardSidEq_pure (S := S) (MP := MP)))

private theorem guardSid1_auto (isRepr : Bool)
    (hP : ExprOps IsPureE2EOp (LE (guardSid1E (S := S) (ℓ := ℓ) (MP := MP) b qStart isRepr))) :
    AOK (.cons gU .nil) RelTrue (pureifyExpr _ hP) BoolAbs.top PostTrue 0 := by
  have hqI : Fits w (kLim S b qStart) := fits_mono (fits_mono hqF (min_le_left _ _)) (min_le_right _ _)
  cases isRepr
  · rcases hS with ⟨_, _, _, _, _, _⟩; guard_auto_run_core hWin hPt
  · dsimp only [guardSid1E, drvInsts, miSid, eAny, v, Ext.wk, Ext.refl, Ext.step] at hP ⊢
    rw [pureify_lift_anyB (MP := MP)]
    exact anyB_cost0 hqI (autoExprRel_fst (autoExprRel_snd (autoExprRel_snd
      (autoExprRel_snd (autoExprRel_fst (autoExprRel_var Var.zero))))))
      (rSidEq_loop_auto (MP := MP) hWin hS hPt hP.2)

private theorem guardFindSend_auto (isRepr : Bool)
    (hP : ExprOps IsPureE2EOp (LE (guardFindSendE (S := S) (ℓ := ℓ) (MP := MP) b isRepr))) :
    AOK (.cons gU .nil) RelTrue (pureifyExpr _ hP) (.any, gU.1.1.2.2.2.2) PostTrue 0 := by
  have hqSend : Fits w (sLim S b) := fits_mono hqF (min_le_left _ _)
  cases isRepr
  · rcases hS with ⟨_, _, _, _, _, _⟩; guard_auto_run_core hWin hPt
  · dsimp only [guardFindSendE, drvBase, mbSends, eFind, v, Ext.wk, Ext.refl, Ext.step] at hP ⊢
    rw [pureify_lift_findB (MP := MP)]
    exact findB_cost0 hqSend (autoExprRel_snd (autoExprRel_snd (autoExprRel_snd
      (autoExprRel_fst (autoExprRel_fst (autoExprRel_var Var.zero))))))
      (rSidEq_loop_auto (MP := MP) hWin hS hPt hP.2)

private theorem guardFindBnd_auto (isRepr : Bool) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hP : ExprOps IsPureE2EOp (LE (guardFindBndE (S := S) (ℓ := ℓ) (MP := MP) b isRepr))) :
    AOK (.cons gU.1.1.2.2.2.2 (.cons gU .nil)) RelTrue
      (pureifyExpr _ hP) (.any, gU.1.1.2.1.2.1) PostTrue 0 := by
  have := hS.1; have := hS.2.1; have := hS.2.2.1
  have hqSpk : Fits w (min b.q_total S.N_spk_tot) := fits_mono hqF (min_le_left _ _)
  cases isRepr <;> guard_auto_run hWin hPt hFio

private theorem guardChkOpk_auto (isRepr : Bool) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hP : ExprOps IsPureE2EOp (LE (guardChkOpkE (S := S) (ℓ := ℓ) (MP := MP) b isRepr))) :
    AOK (.cons gU.1.1.2.1.2.1 (.cons gU.1.1.2.2.2.2 (.cons gU .nil))) RelTrue
      (pureifyExpr _ hP) BoolAbs.top PostTrue 0 := by
  have := hS.1; have := hS.2.1; have := hS.2.2.1
  have hqOpk : Fits w (min b.q_total S.N_opk_tot) := fits_mono hqF (min_le_left _ _)
  cases isRepr <;> guard_auto_run hWin hPt hFio

private theorem guardOpkAvail_auto
    (hP : ExprOps IsPureE2EOp (LE (guardOpkAvailE (S := S) (ℓ := ℓ) (MP := MP) b qStart))) :
    AOK (.cons gU.1.1.2.1.2.1 (.cons gU.1.1.2.2.2.2 (.cons gU .nil))) RelTrue
      (pureifyExpr _ hP) BoolAbs.top PostTrue 0 := by
  rcases hS with ⟨_, _, _, _, _, _⟩
  have hqI : Fits w (kLim S b qStart) := fits_mono (fits_mono hqF (min_le_left _ _)) (min_le_right _ _)
  guard_auto_run_core hWin hPt

private theorem guardCorrOk_auto
    (hP : ExprOps IsPureE2EOp (LE (guardCorrOkSubE (S := S) (ℓ := ℓ) (MP := MP) b))) :
    AOK (.cons gU.1.1.2.1.2.1 (.cons gU.1.1.2.2.2.2 (.cons gU .nil))) RelTrue
      (pureifyExpr _ hP) BoolAbs.top PostTrue 0 := by
  rcases hS with ⟨_, _, _, _, _, _⟩; guard_auto_run_core hWin hPt
end GuardAutoSub

section GuardKeok
variable [BitCodec Pt] {cap : ℕ} {hWin : RAMWordWindow w} {qc : KindQC S ℓ w Pt MP hWin}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "rkW" => rkPureOpW ℓ Pt w
local notation "gIn" => guardInner (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP)

private theorem guardInner_keok (isRepr : Bool) {b : QueryBudget} {qStart nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) : KE (fun (ρ₁ : Env (lΓ [gPS S ℓ])) =>
        Sat aE (drvTy S ℓ Pt) (tightShp _ (kindDrvShp S ℓ nIO nInst k)) (envHd ρ₁).1)
      (gIn isRepr b qStart) (fun ρ₁ y => y = (gIn isRepr b qStart).eval ρ₁)
      (27200 * (gIn isRepr b qStart).cost) := by
  have hqI : Fits w (kLim S b qStart) :=
    fits_mono (fits_mono hqF (min_le_left _ _)) (min_le_right _ _)
  obtain ⟨hPure, hP1, hP2, hP3, hP4, hP5, hP6⟩ :=
    guardSub_pure (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) isRepr b qStart
  let psU := guardPsU (Pt := Pt) S ℓ nIO nInst k
  let sbhU := psU.1.1.2.2.2.2; let ujU := psU.1.1.2.1.2.1
  let outU : AbsVal (kBA) (lT (.opt (.prod hdrT (.prod bundleT (gUJ S ℓ))))) :=
    (.any, (sbhU.2.2, (sbhU.2.1, ujU)))
  have hAuto : AOK (.cons psU .nil) RelTrue (pureifyExpr (gIn isRepr b qStart) hPure) outU PostTrue 0 := by
    dsimp only [guardInner, guardInnerRaw, eCaseOpt, eAny, eFind, liftE2EExpr, pureifyExpr, exprUnInl]
    refine ite_cost0 (guardSid1_auto (MP := MP) hWin hS hqF hPt isRepr hP1)
      (autoExprRel_none_check (wOut := 0) trivial)
      (caseOpt_cost0 (guardFindSend_auto (MP := MP) hWin hS hqF hPt isRepr hP2)
        (autoExprRel_none_check (wOut := 0) trivial)
        (ite_cost0 (Pc := PostTrue) ?_ (autoExprRel_none_check (wOut := 0) trivial)
          (caseOpt_cost0 (guardFindBnd_auto (MP := MP) hWin hS hqF hPt isRepr hFio hP3)
            (autoExprRel_none_check (wOut := 0) trivial)
            (ite_cost0 (and_cost0 (and_cost0
                (guardChkOpk_auto (MP := MP) hWin hS hqF hPt isRepr hFio hP4)
                (guardOpkAvail_auto (MP := MP) hWin hS hqF hPt hP5))
              (guardCorrOk_auto (MP := MP) hWin hS hqF hPt hP6))
              ?_ (autoExprRel_none_check (wOut := 0) trivial)))))
    · dsimp only [psU, sbhU, ujU]; guard_auto_run hWin hPt hFio
    · dsimp only [v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftVar, pureifyExpr, exprUnInl, outU]
      let ε3 : AbsEnv kBA _ := .cons ujU (.cons sbhU (.cons psU .nil))
      have hV0 := autoExprRel_var (O := POp) (w := w) (enc := aE) (B := kBA)
        (opW := costGateOpW ℓ w 27200 Pt) (ε := ε3) (R := RelTrue) Var.zero
      have hV1 := autoExprRel_var (O := POp) (w := w) (enc := aE) (B := kBA)
        (opW := costGateOpW ℓ w 27200 Pt) (ε := ε3) (R := RelTrue) (.succ Var.zero)
      exact autoExprRel_some_check (autoExprRel_pair (autoExprRel_snd (autoExprRel_snd hV1))
        (autoExprRel_pair (autoExprRel_fst (autoExprRel_snd hV1)) hV0 le_rfl) le_rfl) trivial
  exact keok_of_costGate (C := 27200) (U := outU) (Post := PostTrue) _ hPure hAuto
    (fun ρ hP _ => by
      rcases ρ with _ | ⟨x, ρ0⟩; cases ρ0
      exact ⟨⟨sat_absValOfShp_of_natRange w _ _ _ ⟨hP, sat_sid hS 0 x.2⟩, trivial⟩, trivial⟩)
    (fun _ _ _ _ _ => rfl) le_rfl
end GuardKeok

private theorem bhE2EGuardE_hit_mem {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (qStart nP nB nO nS : ℕ)
    {Γ : KECtx ℓ} (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (cSidT S)) (ρ : Env Γ) {hit}
    (h : (bhE2EGuardE qStart nP nB nO nS σE sidE).eval ρ = some hit) :
    (∃ sbh ∈ (σE.eval ρ).1.2.2.2, hit.1 = sbh.2.2) ∧
    (∃ e ∈ (σE.eval ρ).1.1, hit.2.1.1 = e.2) := by
  simp only [bhE2EGuardE, guardCheckPrinOpkE, eLet, eCaseOpt, eAny, eFind, drvInsts, drvBase,
    mbSends, mbPrins, bndIkB, v, Ext.wk, Expr.eval, Env.get] at h
  split at h; · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  rename_i sbh hsbh
  have hsbh_mem := List.mem_of_mem_take (List.mem_of_find?_eq_some hsbh)
  split at h; · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  split at h
  · rename_i hchk; cases h
    simp only [Bool.and_eq_true, List.any_eq_true] at hchk
    obtain ⟨e, hm, _, heq⟩ := hchk.1.1.1
    simp only [eval_e2ePureOp, E2EPureOp.eval, Expr.eval, Env.get, beq_iff_eq] at heq
    exact ⟨⟨sbh, hsbh_mem, rfl⟩, ⟨e, List.mem_of_mem_take hm, heq.symm⟩⟩
  · exact absurd h (by simp)

private theorem pbLen_le_of_sat_2p17 [BitCodec Pt] {s₁ : ℕ}
    {x : (PB (ℓ := ℓ) (Pt := Pt) 32).denote} (h : Sat aE (PB 32) (s₁, 2 ^ 17) x) :
    x.length ≤ 2 ^ 17 := by
  have h2 : (aE (.pbytes 32) x).length ≤ 2 ^ 17 := h.2
  rw [aEnc_pbytes_length] at h2; bound_solve

private theorem bhE2EGuardE_hit_ik_lens [BitCodec Pt] {nIO nInst k : ℕ}
    (qStart nP nB nO nS : ℕ) {Γ : KECtx ℓ}
    (σE : Expr EO Γ (e2eDrvStateTy S ℓ)) (sidE : Expr EO Γ (cSidT S))
    (ρ : Env (lΓ Γ))
    (hdrv : Sat aE (drvTy S ℓ Pt) (tightShp _ (kindDrvShp S ℓ nIO nInst k)) ((LE σE).eval ρ))
    {hit : (lT (.prod hdrT (.prod bundleT (gUJ S ℓ)))).denote}
    (h : (LE (bhE2EGuardE qStart nP nB nO nS σE sidE)).eval ρ = some hit) :
    hit.1.1.length ≤ 2 ^ 17 ∧ hit.2.1.1.length ≤ 2 ^ 17 := by
  obtain ⟨ρ0, rfl⟩ := exists_liftEnv (Pt := Pt) ρ
  rw [liftE2EExpr_eval] at h hdrv
  generalize hg : (bhE2EGuardE qStart nP nB nO nS σE sidE).eval ρ0 = g at h
  cases g with
  | none => cases h
  | some hit0 =>
      obtain ⟨⟨sbh, hsbh, hhdr⟩, ⟨e, he, hikB⟩⟩ :=
        bhE2EGuardE_hit_mem qStart nP nB nO nS σE sidE ρ0 hg
      cases h
      have h1 : Sat aE (lT (cPB 32))
          (tightShp (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k)).1.2.2.2.2.2.2.1
          (liftVal (Pt := Pt) sbh.2.2).1 :=
        (hdrv.1.2.2.2.2 (liftVal (Pt := Pt) sbh) (List.mem_map_of_mem hsbh)).2.2.1
      have h2 : Sat aE (lT (cPB 32))
          (tightShp (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k)).1.1.2.2
          (liftVal (Pt := Pt) e.2) :=
        (hdrv.1.1.2 (liftVal (Pt := Pt) e) (List.mem_map_of_mem he)).2
      rw [← congrArg (liftVal (Pt := Pt)) hhdr] at h1
      rw [← congrArg (liftVal (Pt := Pt)) hikB] at h2
      exact ⟨pbLen_le_of_sat_2p17 h1, pbLen_le_of_sat_2p17 h2⟩

private theorem guardRaw_eq_let_ren (isRepr : Bool) {Γ : KECtx ℓ} (b : QueryBudget) (qStart : ℕ)
    (σE : Expr EO Γ (e2eDrvStateTy S ℓ)) (sidE : Expr EO Γ (cSidT S)) :
    (match isRepr with | false => bhE2EGuardE | true => rGuardE) (kLim S b qStart) b.q_total
      (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot) (sLim S b) σE sidE =
    .letE (.pair σE sidE) ((guardInnerRaw (S := S) (ℓ := ℓ) (MP := MP) isRepr b qStart).renameM
      (fun ⦃u⦄ (v : Var [gPS S ℓ] u) => match v with | .zero => .zero | .succ v => nomatch v)) := by
  cases isRepr <;> rfl

private theorem renameM_castExprTy {S₀ : Sig} {O : Ops S₀} {Γ Δ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (h : t₁ = t₂) (e : Expr O Γ t₁) (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (castExprTy h e).renameM f = castExprTy h (e.renameM f) := by
  cases h; rfl

private theorem liftE2EExpr_renameM {Γ Δ : KECtx ℓ} {t : KETy ℓ} (e : Expr EO Γ t)
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (g : ∀ ⦃u⦄, Var (lΓ Γ) u → Var (lΓ Δ) u)
    (hfg : ∀ ⦃u⦄ (v : Var Γ u), g (liftVar (Pt := Pt) v) = liftVar (Pt := Pt) (f v)) :
    LE (e.renameM f) = (LE e).renameM g := by
  have hL : ∀ {Γ' Δ' : KECtx ℓ} {a : KETy ℓ}
      {f' : ∀ ⦃u⦄, Var Γ' u → Var Δ' u}
      {g' : ∀ ⦃u⦄, Var (lΓ Γ') u → Var (lΓ Δ') u},
      (∀ ⦃u⦄ (v : Var Γ' u), g' (liftVar (Pt := Pt) v) = liftVar (Pt := Pt) (f' v)) →
      ∀ ⦃u⦄ (v : Var (a :: Γ') u),
        liftRen g' (liftVar (Pt := Pt) v) = liftVar (Pt := Pt) (liftRen f' v) := by
    intro _ _ _ _ _ h _ v; cases v with | zero => rfl | succ v => simp only [liftVar, liftRen, h]
  induction e generalizing Δ with
  | var v => simp only [liftE2EExpr, Expr.renameM, hfg]
  | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih => simp only [liftE2EExpr, Expr.renameM, renameM_castExprTy, ih f g hfg]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      simp only [liftE2EExpr, Expr.renameM, ih f g hfg]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb => simp only [liftE2EExpr, Expr.renameM, iha f g hfg, ihb f g hfg]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      simp only [liftE2EExpr, Expr.renameM, ihc f g hfg, iha f g hfg, ihb f g hfg]
  | letE _ _ iha ihb | anyB _ _ _ iha ihb | findB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      simp only [liftE2EExpr, Expr.renameM, iha f g hfg]; exact congrArg _ (ihb _ _ (hL hfg))
  | caseOpt _ _ _ ihe ihn ihs =>
      simp only [liftE2EExpr, Expr.renameM, ihe f g hfg, ihn f g hfg]
      exact congrArg _ (ihs _ _ (hL hfg))
  | caseSum _ _ _ ihe ihl ihr =>
      simp only [liftE2EExpr, Expr.renameM, ihe f g hfg]
      exact congrArg₂ _ (ihl _ _ (hL hfg)) (ihr _ _ (hL hfg))
  | foldrB _ _ _ _ ihl ihz ihf =>
      simp only [liftE2EExpr, Expr.renameM, ihl f g hfg, ihz f g hfg]
      exact congrArg _ (ihf _ _ (hL (Δ' := _ :: Δ) (hL hfg)))

private theorem guardLift_eq_let_ren (isRepr : Bool) {Γ : KECtx ℓ} (b : QueryBudget) (qStart : ℕ)
    (σE : Expr EO Γ (e2eDrvStateTy S ℓ)) (sidE : Expr EO Γ (cSidT S)) :
    LE ((match isRepr with | false => bhE2EGuardE | true => rGuardE) (kLim S b qStart) b.q_total
      (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot) (sLim S b)
      σE sidE) =
    .letE (.pair (LE σE) (LE sidE))
      ((guardInner (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) isRepr b qStart).renameM
        (fsGuardRen (S := S) (ℓ := ℓ) (Pt := Pt) (Γ := Γ))) := by
  rw [guardRaw_eq_let_ren (S := S) (MP := MP) isRepr b qStart σE sidE]
  dsimp only [liftE2EExpr, guardInner]
  rw [liftE2EExpr_renameM (MP := MP) _ _ (fsGuardRen (S := S) (ℓ := ℓ) (Pt := Pt) (Γ := Γ))
    (fun _ v => by cases v with | zero => rfl | succ v => cases v)]

section GuardKeok2
variable [BitCodec Pt] {cap : ℕ} {hWin : RAMWordWindow w} {qc : KindQC S ℓ w Pt MP hWin}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "rkW" => rkPureOpW ℓ Pt w
local notation "gIn" => guardInner (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP)

private theorem bhE2EGuardE_keok {b : QueryBudget} {qStart nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) {Γ : KECtx ℓ}
    {σE : Expr EO Γ (e2eDrvStateTy S ℓ)} {sidE : Expr EO Γ (cSidT S)}
    {P : Env (lΓ Γ) → Prop} (hσ0 : isZeroWork (LE σE) = true)
    (hsid0 : isZeroWork (LE sidE) = true)
    (hσSat : ∀ ρ, P ρ →
      Sat aE (drvTy S ℓ Pt) (tightShp _ (kindDrvShp S ℓ nIO nInst k)) ((LE σE).eval ρ)) :
    KE P (LE (bhE2EGuardE (kLim S b qStart) b.q_total
        (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot) (sLim S b)
        σE sidE))
      (fun _ y => ∀ hit, y = some hit → hit.1.1.length ≤ 2 ^ 17 ∧ hit.2.1.1.length ≤ 2 ^ 17)
      (27200 * (gIn false b qStart).cost) := by
  rw [guardLift_eq_let_ren (S := S) (MP := MP) false]
  refine KEOK.mono (KEOK.letE (Ba := 0) (Bb := 27200 * (gIn false b qStart).cost)
      (KEOK.zeroWork_eq (B := 0) (.pair (LE σE) (LE sidE)) (by simp [isZeroWork, hσ0, hsid0])) ?_) (by omega)
  refine keok_renameM (e := gIn false b qStart) (Q := fun ρ₁ y => y = (gIn false b qStart).eval ρ₁)
    (fsGuardRen (S := S) (ℓ := ℓ) (Pt := Pt) (Γ := Γ))
    (guardInner_keok false (MP := MP) (b := b) (qStart := qStart) (nIO := nIO) (nInst := nInst)
      (k := k) hS hqF hFio hPt) ?_
  intro ρ₂ ⟨hP, hpsEq⟩ hρ₂; cases ρ₂ with | cons ps ρ₁ =>
  have hdrv₂ : Sat aE (drvTy S ℓ Pt) (tightShp _ (kindDrvShp S ℓ nIO nInst k)) ps.1 := by
    simp only [envHd, envTl, Expr.eval] at hpsEq ⊢; rw [hpsEq]; exact hσSat ρ₁ hP
  refine ⟨.cons ps .nil, hdrv₂, ⟨hρ₂.1, trivial⟩,
    (fun _ v => by cases v with | zero => rfl | succ v => cases v), fun y hy hit hh => ?_⟩
  have hEv : (LE (bhE2EGuardE (Γ := [gPS S ℓ]) (kLim S b qStart) b.q_total
      (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot) (sLim S b)
      (.fst (.var .zero)) (.snd (.var .zero)))).eval (.cons ps .nil) = some hit := by
    rw [guardLift_eq_let_ren (S := S) (MP := MP) false]
    change ((gIn false b qStart).renameM (fsGuardRen (S := S) (ℓ := ℓ) (Pt := Pt) (Γ := [gPS S ℓ]))).eval
      (.cons (ps.1, ps.2) (.cons ps .nil)) = some hit
    rw [Expr.renameM_eval (gIn false b qStart) (ρ₁ := .cons ps .nil)
      (fun _ v => by cases v with | zero => rfl | succ v => cases v), ← hy]; exact hh
  exact bhE2EGuardE_hit_ik_lens _ _ _ _ _ (Γ := [gPS S ℓ]) (.fst (.var .zero)) (.snd (.var .zero))
    (.cons ps .nil) hdrv₂ hEv

private theorem prepStartSpk_kindOK [DecidableEq Pt] [Zero Pt]
    {Γ' : KACtx ℓ Pt} {m qTot nIO qStart : ℕ} {b : QueryBudget} {B : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w (min b.q_on b.q_total)) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (bEnc p).length = k)
    (hB : 27200 * (prepSpkE (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (bOn b) qStart
        (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')
        (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost ≤ B) :
    KE (fun (ρ : Env (.prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')) =>
        m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (envHd ρ).1)
      (prepSpkE (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (bOn b) qStart
        (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      QDOM B := by
  have hPt : ∀ p : Pt, (bEnc p).length ≤ 768 := by
    obtain ⟨k, hk, h⟩ := hPtW; intro p; rw [h p]; bound_solve
  let b' := bOn b
  have hCost : 27200 * (gIn true b' qStart).cost ≤ B := by
    have h1 : (gIn true b' qStart).cost ≤
        (prepSpkE (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) b' qStart
          (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
            (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')
          (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost := by
      dsimp only [prepSpkE, prepStartSpkClampedE, liftLet1E, Expr.wkTop1]
      rw [Expr.cost, Expr.renameM_cost, liftE2EExpr_cost]
      dsimp only [rPrepStartSpkE, optMapE, eCaseOpt]
      rw [show rGuardE _ _ _ _ _ _ _ = _ from guardRaw_eq_let_ren (S := S) (MP := MP) true b' qStart _ _]
      rw [show (gIn true b' qStart).cost = (guardInnerRaw (S := S) (ℓ := ℓ) (MP := MP) true b' qStart).cost
        from liftE2EExpr_cost _]
      simp only [Expr.cost, Expr.renameM_cost]; bound_solve
    exact (Nat.mul_le_mul_left 27200 h1).trans hB
  dsimp only [prepSpkE, prepStartSpkClampedE]
  refine keok_triv (KEOK.liftLet1 (Qb := fun _ _ => True) (Bb := 27200 * (gIn true b' qStart).cost + 0)
      (KEOK.zeroWork_eq (B := 0) (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero))) rfl)
      ?_ (fun _ _ _ _ _ _ => trivial)) (by bound_solve)
  dsimp only [rPrepStartSpkE, optMapE, eCaseOpt, v, liftE2EExpr]
  refine KEOK.caseOpt (Qe := fun _ _ => True) (Bbody := 0) ?_
    (KEOK.zeroWork (B := 0) .none rfl (fun _ _ => trivial))
    (KEOK.zeroWork (B := 0) (.some (.snd (.snd (.var .zero)))) rfl (fun _ _ => trivial))
  rw [guardLift_eq_let_ren (S := S) (MP := MP) true b' qStart]
  refine KEOK.mono (KEOK.letE (Ba := 0) (Bb := 27200 * (gIn true b' qStart).cost)
      (KEOK.zeroWork_eq (B := 0) (.pair (.fst (.var .zero)) (.snd (.var .zero))) rfl) ?_) (by bound_solve)
  refine keok_renameM (e := gIn true b' qStart) (Q := fun ρ₁ y => y = (gIn true b' qStart).eval ρ₁)
    (Q' := fun _ _ => True) (fsGuardRen (S := S) (ℓ := ℓ) (Pt := Pt) (Γ := [gPS S ℓ]))
    (guardInner_keok true (MP := MP) (b := b') (qStart := qStart) (nIO := nIO)
      (nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) (k := qTot - (m + 1))
      hS hqF hFio hPt) ?_
  intro ρ₂ ⟨⟨ρ', ⟨_, hR⟩, hxEq⟩, hpsEq⟩ hρ₂
  rcases ρ₂ with _ | ⟨ps, _ | ⟨x, _⟩⟩; rcases ρ' with _ | ⟨x', _⟩
  simp only [envHd, envTl, Expr.eval, Env.get] at hxEq hpsEq ⊢
  refine ⟨.cons ps .nil, ?_, ⟨hρ₂.1, trivial⟩,
    (fun _ v => by cases v with | zero => rfl | succ v => cases v), fun _ _ => trivial⟩
  rw [hpsEq, hxEq]; exact sat_tightShp _ _ _ hR.2.1
end GuardKeok2
end SharedGuard

/-! ## §2. Unified `FinishStartCert` (`xq17_flatSess_le`, Key Extractors, `InitFixedSpk`) -/

section FinishStart
variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

local notation "EO" => KEOp ℓ MP
local notation "LE" => liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
  (decT := MP.sp.decT) (encT := MP.sp.encT)
local notation "AOp" => KAOp ℓ MP
local notation "POp" => atomicPureOps ℓ Pt
local notation "QDOM" => (fun _ _ => True)

local notation "aE" => aEnc ℓ Pt
local notation "kBA" => kindBaseAbs ℓ Pt
local notation "rkW" => rkPureOpW ℓ Pt w
local notation "lΓ" => liftCtx (Pt := Pt)
local notation "lT" => liftTy (Pt := Pt)
private theorem xq17_sess_noNat [Inhabited Pt] (hWin : RAMWordWindow w) (op : SessOp)
    (ao : (AOp).Op) (ho : (kRaw S ℓ Pt MP ao).isSome = true)
    (hnh : isNonHmacE2EOp ao = true) (hpow : isPow8E2EOp ao = false)
    (hRaw : ∀ n, e2eOpRawExt ℓ ao n = e2eOpRawExt ℓ ao 0)
    (hnd : (kIface S ℓ w Pt MP hWin).dom (.inl (.inl ⟨ao, ho⟩)) = sessDomTy ℓ Pt op)
    (hflatOp : sessOpFlat op = true)
    (x : ((kIface S ℓ w Pt MP hWin).dom (.inl (.inl ⟨ao, ho⟩))).denote)
    (hTime : (e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w ao ho hnh).2.time x =
      (NSerS.ofNSerI (prefixedFlatSer (w := w) regQ_ge13 ([false, true] ++ sessOpTagBits op)
        (sessDomTy ℓ Pt op) (sessDom_tyFlat op hflatOp))).time (hnd ▸ x))
    (hBits : (e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w ao ho hnh).2.bits x =
      (NSerS.ofNSerI (prefixedFlatSer (w := w) regQ_ge13 ([false, true] ++ sessOpTagBits op)
        (sessDomTy ℓ Pt op) (sessDom_tyFlat op hflatOp))).bits (hnd ▸ x))
    (hnhS : isNonHmacSessOp op = true) (hnn : tyFlatNoNat (sessDomTy ℓ Pt op) = true)
    (Kl Cap Raw N B : ℕ)
    (hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
        (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨ao, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP _ ao ho))) ≤ Kl)
    (hcap : e2eOpGuardCap ℓ ao = Cap) (hraw : e2eOpRawExt ℓ ao 0 = Raw)
    (henc : (((sessDomTy ℓ Pt op).bitCodec (sessDom_noTbl op)).encode (hnd ▸ x)).length + 22 ≤ N)
    (hB : 54 * N + (2 * Raw + (Kl + 1) * (Cap + 1) + 7420) ≤ B) :
    (kQC17 S ℓ w Pt MP hWin).XQ (.inl (.inl ⟨ao, ho⟩)) x + 6 ≤ B :=
  mk_t24_sharp_cap S ℓ w Pt MP hWin ao ho hnh hpow hRaw x (by
      rw [hTime, hBits]
      exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] op hflatOp hnhS hnn (hnd ▸ x))
    Kl Cap Raw N B hk hcap hraw
    ((sessOp_toQ_len_le S ℓ w Pt MP hWin op ao ho hnh hnhS hnd x
      ((congrArg List.length (hBits.trans (prefixedFlatSer_bits (w := w) regQ_ge13
        ([false, true] ++ sessOpTagBits op) (sessDomTy ℓ Pt op) (sessDom_tyFlat op hflatOp) (hnd ▸ x)))).trans
        List.length_append)).trans (by bound_solve))
    hB

local macro "fs_layK" : tactic => `(tactic|
  ((refine (layK_sLay_le ℓ Pt _ _).trans ?_);
   dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
     AtomicSymOp.cod, AtomicSpqrKemOp.cod, B, PK, BV256, layKB]; bound_solve))

private theorem xq17_sessionKeyPairGen_le [Inhabited Pt] (hWin : RAMWordWindow w)
    (x : ((kIface S ℓ w Pt MP hWin).dom
      (.inl (.inl ⟨.inr (.inr (.inl .sessionKeyPairGen)), rfl⟩))).denote) :
    (kQC17 S ℓ w Pt MP hWin).XQ
      (.inl (.inl ⟨.inr (.inr (.inl .sessionKeyPairGen)), rfl⟩)) x + 6 ≤ 600000 :=
  xq17_sess_noNat hWin (.sym .sessionKeyPairGen) _ rfl rfl rfl (fun _ => rfl) rfl rfl x rfl rfl
    rfl rfl 306 1024 131072 278 600000 (by fs_layK)
    rfl (by dsimp only [e2eOpRawExt]; bound_solve) (by rw [encode_bv_length x]) (by bound_solve)

private theorem xq17_spqrV1InitOp_le [Inhabited Pt] (hWin : RAMWordWindow w)
    (x : ((kIface S ℓ w Pt MP hWin).dom
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrV1InitOp))), rfl⟩))).denote) :
    (kQC17 S ℓ w Pt MP hWin).XQ
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrV1InitOp))), rfl⟩)) x + 6 ≤ 20027648 :=
  xq17_sess_noNat hWin (.spqr .spqrV1InitOp) _ rfl rfl rfl (fun _ => rfl) rfl rfl x rfl rfl
    rfl rfl 300 65536 131072 512 20027648 (by fs_layK)
    (by dsimp only [e2eOpGuardCap]; bound_solve) (by dsimp only [e2eOpRawExt]; bound_solve)
    (by let x0 : Bool × BitVec 256 := x
        change (bEnc x0.1 ++ bEnc x0.2).length + 22 ≤ 512
        rw [List.length_append, encode_bv_length x0.2]
        have : (bEnc x0.1).length = 1 := rfl; bound_solve) (by bound_solve)

private theorem xq17_sessRcc_le [Inhabited Pt] (hWin : RAMWordWindow w)
    (x : ((kIface S ℓ w Pt MP hWin).dom
      (.inl (.inl ⟨.inr (.inr (.inl .sessionRootCreateChain)), rfl⟩))).denote) :
    (kQC17 S ℓ w Pt MP hWin).XQ
      (.inl (.inl ⟨.inr (.inr (.inl .sessionRootCreateChain)), rfl⟩)) x + 6 ≤ 839296 :=
  xq17_sess_noNat hWin (.sym .sessionRootCreateChain) _ rfl rfl rfl (fun _ => rfl) rfl rfl x rfl rfl
    rfl rfl 500 1024 131072 1024 839296 (by fs_layK)
    rfl (by dsimp only [e2eOpRawExt]; bound_solve)
    (by let x0 : BitVec 256 × PublicKey × BitVec 256 := x
        change (bEnc x0.1 ++ (bEnc x0.2.1 ++ bEnc x0.2.2)).length + 22 ≤ 1024
        rw [List.length_append, List.length_append, encode_bv_length x0.1,
          encode_publicKey_length x0.2.1, encode_bv_length x0.2.2]; bound_solve) (by bound_solve)

private theorem sat_sum_inr_val {a b : KATy ℓ Pt} {sa : Shp a} {sb : Shp b}
    {v : (Ty.sum a b).denote} {y : b.denote}
    (h : Sat aE (.sum a b) (sa, sb) v) (heq : v = Sum.inr y) : Sat aE b sb y := by
  rw [heq] at h; exact h

private theorem sat_sum_inr {O : Ops (atomicSig ℓ Pt)} {Γ : KACtx ℓ Pt}
    {a b : KATy ℓ Pt} {sa : Shp a} {sb : Shp b} {ρ : Env (b :: .sum a b :: Γ)}
    (h : Sat aE (.sum a b) (sa, sb) (envHd (envTl ρ)))
    (heq : Sum.inr (envHd ρ) = (Expr.var (O := O) .zero).eval (envTl ρ)) :
    Sat aE b sb (envHd ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact sat_sum_inr_val h heq.symm

private theorem sat_sum_inl {O : Ops (atomicSig ℓ Pt)} {Γ : KACtx ℓ Pt}
    {a b : KATy ℓ Pt} {sa : Shp a} {sb : Shp b} {ρ : Env (a :: .sum a b :: Γ)}
    (h : Sat aE (.sum a b) (sa, sb) (envHd (envTl ρ)))
    (heq : Sum.inl (envHd ρ) = (Expr.var (O := O) .zero).eval (envTl ρ)) :
    Sat aE a sa (envHd ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
  simp only [Expr.eval, Env.get, envHd, envTl] at heq h ⊢; rw [← heq] at h; exact h

private theorem pq_len_le_352000_of_sat_cap {s₁ : ℕ} (bs : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (h : Sat aE (B (ℓ := ℓ) (Pt := Pt) 32) (s₁, 2 ^ 16) bs) : bs.length ≤ 352000 := by
  have h2 : (aE (.bytes 32) bs).length ≤ 2 ^ 16 := h.2
  rw [aEnc_bytes_length] at h2; bound_solve

private theorem sat_ghostJoinPartsShpW_zero_of_proj (x : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hx7 : x.2.2.2.2.2.2.2.1 = 0)
    (hcl : x.2.2.2.2.2.2.2.2.1.length ≤ 5) (hce : ∀ e ∈ x.2.2.2.2.2.2.2.2.1, e ≤ 0)
    (hrl : x.2.2.2.2.2.2.2.2.2.2.1.length ≤ 5)
    (hrc : ∀ rc ∈ x.2.2.2.2.2.2.2.2.2.2.1, rc.2.2.length ≤ 2000)
    (hpq : x.2.2.2.2.2.2.2.2.2.2.2.length ≤ 352000) :
    Sat aE (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinPartsShpW 0) x := by
  rcases x with ⟨_, ver, locId, remId?, rk, prevCtr, _, ep, cEps, sc?, rcs, pq⟩
  dsimp only at hx7 hcl hce hrl hrc hpq; subst hx7
  have hbv : ∀ {n} (v : BitVec n), (bEnc v).length ≤ n := fun v => (encode_bv_length v).le
  have hid : ∀ k : IdentityKey, (bEnc k).length ≤ 256 := fun k => (encode_idKey_len k).le
  have hpk : ∀ p : PublicKey, (bEnc p).length ≤ 256 := fun p => (pk_len p).le
  dsimp only [ghostPartsT, drRecvChainT, drSenderChainT, PK, IdKey, BV256, U32, B,
    ghostJoinPartsShpW, Sat, atomicSig]
  refine ⟨trivial, ⟨le_rfl, hbv ver⟩, ⟨le_rfl, hid locId⟩, ?_, ⟨le_rfl, hbv rk⟩, ⟨le_rfl, hbv prevCtr⟩,
    trivial, le_rfl, ⟨hcl, hce⟩, ?_, ⟨hrl, ?_⟩,
    ⟨by change (pq.length + 31) / 32 ≤ 11000; bound_solve,
     by change (aE (.bytes 32) pq).length ≤ 9 * 352000 + 1; rw [aEnc_bytes_length]; bound_solve⟩⟩
  · cases remId? with | none => exact trivial | some r => exact ⟨le_rfl, hid r⟩
  · cases sc? with
    | none => exact trivial
    | some sc =>
        rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
        exact ⟨⟨⟨le_rfl, hpk pub⟩, ⟨le_rfl, hbv priv⟩⟩, ⟨⟨le_rfl, hbv ck⟩, ⟨le_rfl, hbv idx⟩⟩⟩
  · rintro ⟨pub, ⟨ck?, mks⟩⟩ hmem
    refine ⟨⟨le_rfl, hpk pub⟩, ?_, ⟨hrc _ hmem, fun m _ => ⟨⟨le_rfl, hbv m.1⟩, ⟨le_rfl, hbv m.2⟩⟩⟩⟩
    cases ck? with | none => exact trivial | some ck => exact ⟨⟨le_rfl, hbv ck.1⟩, ⟨le_rfl, hbv ck.2⟩⟩

private theorem bits_le_succ (n : ℕ) : bits n ≤ n + 1 := by
  unfold bits; have := Nat.log_le_self 2 n; bound_solve

private def pbytesExtractHooks : OpAbsHooks POp kBA where
  opVal
    | .pbytesLen _, a => ⟨a.2 / 9, false⟩
    | .pbytesToBv256, _ => (1, 256)
    | o, _ => AbsVal.bot kBA ((POp).cod o)
  opIo
    | .pbytesLen _, a => a.2 / 288 + (a.2 / 9 + 1) / 256 + 3
    | .pbytesToBv256, a => a.2 / 288 + 3
    | _, _ => 0
  opWork
    | .pbytesLen m, a =>
        1600 * ((m.val + 31) / 32 + m.val + 2) + 1600 * (a.2 / 288 + (a.2 / 9 + 1) / 256 + 3)
    | .pbytesToBv256, a => 1600 * 32 + 1600 * (a.2 / 288 + 3)
    | _, _ => 0
  opCond
    | .pbytesLen _, _ | .pbytesToBv256, _ => True
    | _, _ => False

private theorem pbytesExtractHooks_sound :
    (pbytesExtractHooks (ℓ := ℓ) (Pt := Pt)).Sound w (rkW) := by
  intro o a x _ hsat hc
  cases o with
  | pbytesLen m =>
      have hm : (aE (.pbytes m) x).length ≤ a.2 := hsat.2; rw [aEnc_pbytes_length] at hm
      have hlen : x.length ≤ a.2 / 9 := by bound_solve
      have hb := (bits_mono hlen).trans (bits_le_succ _)
      have hio : (POp).ioW (.pbytesLen m) x ≤ a.2 / 288 + (a.2 / 9 + 1) / 256 + 3 := by
        change (x.length + 31) / 32 + 1 + (bits x.length / 256 + 1) ≤ _; bound_solve
      have hcost : (POp).cost (.pbytesLen m) ≤ (m.val + 31) / 32 + m.val + 2 := by
        have := bits_le_succ m.val; change (m.val + 31) / 32 + bits m.val + 1 ≤ _; bound_solve
      refine ⟨hlen, hio, ?_⟩
      dsimp only [rkPureOpW, compSz, pbytesExtractHooks]; bound_solve
  | pbytesToBv256 =>
      have hm : (aE (.pbytes 32) x).length ≤ a.2 := hsat.2; rw [aEnc_pbytes_length] at hm
      have hio : (POp).ioW .pbytesToBv256 x ≤ a.2 / 288 + 3 := by
        change ((x.length + 31) / 32 + 1) + 1 ≤ _; bound_solve
      refine ⟨⟨le_rfl, by change (bEnc _).length ≤ 256; rw [encode_bv_length]⟩, hio, ?_⟩
      dsimp only [rkPureOpW, compSz, pbytesExtractHooks, atomicPureOps, AtomicPureOp.cost,
        Ops.ioW, Ty.io, AtomicSort.io]; omega
  | _ => exact hc.elim

private theorem u32Lit_fits (hWin : RAMWordWindow w) (v : BitVec 32) :
    True ∧ ValFitsW w aE (U32 (ℓ := ℓ) (Pt := Pt)) v ∧ Fits w (opFitsK * w * (1 + 1 + 1)) := by
  have := hWin.1; have := hWin.2
  exact ⟨trivial,
    fits_of_lt64 hWin (by change (bEnc v).length < 2 ^ 64; rw [encode_bv_length]; omega),
    fits_of_lt64 hWin (by dsimp only [opFitsK]; omega)⟩

section FsExtract
variable {cap : ℕ} {hWin : RAMWordWindow w} {qc : KindQC S ℓ w Pt MP hWin}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "AE" => AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkW)

private theorem keok_caseSum_none_left {Γ : KACtx ℓ Pt}
    {a b t : KATy ℓ Pt} {ee : Expr AOp Γ (.sum a b)} {er : Expr AOp (b :: Γ) (.opt t)}
    {P : Env Γ → Prop} {Br : ℕ} (he : isZeroWork ee = true)
    (hr : KE (fun ρ' => P (envTl ρ') ∧ Sum.inr (envHd ρ') = ee.eval (envTl ρ')) er QDOM Br) :
    KE P (.caseSum ee .none er) QDOM Br :=
  keok_triv (KEOK.caseSum (Be := 0) (Bbody := Br) (Qe := fun ρ v => v = ee.eval ρ)
    (Q := fun _ _ => True) (KEOK.zeroWork_eq (B := 0) ee he)
    (KEOK.zeroWork (B := Br) .none rfl (fun _ _ => trivial)) hr) (by omega)

private theorem pbLen32_auto (hWin : RAMWordWindow w) {Γ : KACtx ℓ Pt}
    {ε : AbsEnv kBA Γ} {e : Expr POp Γ (PB (ℓ := ℓ) (Pt := Pt) 32)} {Pe}
    (he : AE ε RelTrue e (456, 2 ^ 17) Pe 0) :
    AE ε RelTrue (.eqN (.op (O := POp) (.pbytesLen 32) e) (.nat 32)) BoolAbs.top PostTrue 2000000 :=
  autoExprRel_eqN
    (autoExprRel_op_hook (pbytesExtractHooks (ℓ := ℓ) (Pt := Pt)) (pbytesExtractHooks_sound (w := w))
      (.pbytesLen 32) he _ _ _ trivial rfl rfl rfl
      (fits_of_lt64 hWin (by dsimp only [pbytesExtractHooks, kindBaseAbs, shpBaseAbs]; omega))
      (fits_opFitsK_of_le40 hWin (by dsimp only [pbytesExtractHooks]; omega))
      (wOut := 2000000) (by dsimp only [pbytesExtractHooks, PNat.val_ofNat]; omega))
    (autoExprRel_nat (O := POp) (w := w) (enc := aE) (B := kBA)
      (opW := rkW) (ε := ε) (R := RelTrue) 32 (fits_of_lt64 hWin (by omega)))
    (by omega)

private theorem pbToBv_auto (hWin : RAMWordWindow w) {Γ : KACtx ℓ Pt}
    {ε : AbsEnv kBA Γ} {e : Expr POp Γ (PB (ℓ := ℓ) (Pt := Pt) 32)} {Pe}
    (he : AE ε RelTrue e (456, 2 ^ 17) Pe 0) :
    AE ε RelTrue (.op (O := POp) .pbytesToBv256 e) (1, 256) PostTrue 2000000 :=
  autoExprRel_op_hook (pbytesExtractHooks (ℓ := ℓ) (Pt := Pt)) (pbytesExtractHooks_sound (w := w))
    .pbytesToBv256 he _ _ _ trivial rfl rfl rfl
    (fits_of_lt64 hWin (by dsimp only [pbytesExtractHooks, kindBaseAbs, shpBaseAbs]; omega))
    (fits_opFitsK_of_le40 hWin (by dsimp only [pbytesExtractHooks]; omega))
    (wOut := 2000000) (by dsimp only [pbytesExtractHooks]; omega)

private theorem keok_auto_single {Γ : KACtx ℓ Pt} {a t : KATy ℓ Pt}
    {P : Env (a :: Γ) → Prop} (e : Expr AOp [a] t) (u : AbsVal kBA t) {B : ℕ}
    (hp : ExprOps IsPureE2EOp e)
    (hleaf : AE (absEnvOfAEnv (enc := aE) (.cons (tightShp a (codecShp (2 ^ 17) _)) .nil))
      RelTrue (pureifyExpr e hp) u PostTrue B)
    (hsat : ∀ ρ, P ρ → Sat aE a (tightShp a (codecShp (2 ^ 17) _)) (envHd ρ)) :
    KE P (e.renameM (fun {_} v => match v with | .zero => .zero | .succ v => nomatch v))
      QDOM B := by
  refine keok_renameM (Q := fun _ _ => True) (Q' := fun _ _ => True)
    (fun {_} v => match v with | .zero => .zero | .succ v => nomatch v)
    (keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom)
      (Q := fun _ _ => True)
      (P := fun (ρ : Env [a]) => Sat aE a (tightShp a (codecShp (2 ^ 17) _)) (envHd ρ))
      e hp hleaf
      (fun ρ hρ => by
        rcases ρ with _ | ⟨_, ρ0⟩; cases ρ0
        exact ⟨sat_absEnvOfAEnv_of_envSat w _ _ ⟨hρ, trivial⟩, trivial⟩)
      (fun _ _ _ _ _ => trivial)) ?_
  intro ρ hP hF; rcases ρ with _ | ⟨x, _⟩
  exact ⟨.cons x .nil, hsat _ hP, ⟨hF.1, trivial⟩,
    (fun _ v => by cases v with | zero => rfl | succ v => nomatch v), fun _ _ => trivial⟩

private theorem extractDrKey32E_keok {Γ : KECtx ℓ} (argE : Expr EO Γ cKeyIndRT)
    (harg : isZeroWork (LE argE) = true) : KE (fun ρ => Sat aE (kRT ℓ Pt)
        (tightShp _ (codecShp (2 ^ 17) _)) ((LE argE).eval ρ))
      (LE (extractDrKey32E argE)) QDOM (2 ^ 27) := by
  dsimp only [extractDrKey32E, eCaseSum, e2ePureOp, v, Ext.wk, liftE2EExpr, liftE2EOp, liftPureOp,
    castExprTy, liftVar]
  refine keok_caseSum_none_left harg ?_
  iterate 7 refine keok_caseSum_none_left rfl ?_
  refine keok_triv (KEOK.caseSum (Be := 0) (Bbody := 2 ^ 27) (ee := .var .zero)
    (Qe := fun ρ v => v = (Expr.var .zero).eval ρ) (Q := fun _ _ => True)
    (KEOK.zeroWork_eq (B := 0) (.var .zero) rfl) ?_
    (KEOK.zeroWork (B := 2 ^ 27) .none rfl (fun _ _ => trivial))) (by omega)
  let pb3T : KATy ℓ Pt := .prod (PB 32) (.prod (PB 32) (PB 32))
  let opL (x : Expr AOp [pb3T] (PB 32)) : Expr AOp [pb3T] .bool :=
    .eqN (.op (O := AOp) (Sum.inl (Sum.inl (AtomicPureOp.pbytesLen 32))) x) (.nat 32)
  let opB (x : Expr AOp [pb3T] (PB 32)) : Expr AOp [pb3T] BV256 :=
    .op (O := AOp) (Sum.inl (Sum.inl AtomicPureOp.pbytesToBv256)) x
  let body1 : Expr AOp [pb3T] (.opt (.prod (.prod BV256 BV256) BV256)) :=
    .ite (.and (.and (opL (.fst (.var .zero))) (opL (.fst (.snd (.var .zero)))))
        (opL (.snd (.snd (.var .zero)))))
      (.some (.pair (.pair (opB (.fst (.var .zero))) (opB (.fst (.snd (.var .zero)))))
        (opB (.snd (.snd (.var .zero)))))) .none
  refine keok_auto_single body1 (OptTag.any, (((1, 256), (1, 256)), (1, 256)))
    (by simp [body1, opL, opB, ExprOps, IsPureE2EOp]) ?_ fun ρ hP => ?_
  · dsimp only [body1, opL, opB, pureifyExpr, exprUnInl, absEnvOfAEnv, absValOfShp, tightShp,
      tightB, codecShp, baseCap, drKeyT, pb3T, PB]
    let ε3 : AbsEnv kBA [pb3T] := .cons ((456, 2 ^ 17), (456, 2 ^ 17), (456, 2 ^ 17)) .nil
    change AutoExprOKRel _ _ _ _ ε3 _ _ _ _ _
    have hV0 := autoExprRel_var (O := POp) (w := w) (enc := aE)
      (B := kBA) (opW := rkW) (ε := ε3) (R := RelTrue) Var.zero
    have h1 := autoExprRel_fst hV0; have h2 := autoExprRel_fst (autoExprRel_snd hV0)
    have h3 := autoExprRel_snd (autoExprRel_snd hV0)
    exact autoExprRel_ite_simple (bc := BoolAbs.top)
      (autoExprRel_and (autoExprRel_and (pbLen32_auto hWin h1) (pbLen32_auto hWin h2)
          (wOut := 4000000) (by omega)) (pbLen32_auto hWin h3) (wOut := 6000000) (by omega))
      (autoExprRel_some_check (autoExprRel_pair (autoExprRel_pair (pbToBv_auto hWin h1)
          (pbToBv_auto hWin h2) (wOut := 4000000) (by omega))
        (pbToBv_auto hWin h3) (wOut := 6000000) (by omega)) trivial)
      (autoExprRel_none_check (wOut := 0) trivial) (by omega) (by omega)
  · have h1 := sat_sum_inr_val hP.1.1.1.1.1.1.1.1.1 hP.1.1.1.1.1.1.1.1.2.symm
    exact sat_sum_inl (sat_sum_inr (sat_sum_inr (sat_sum_inr (sat_sum_inr
      (sat_sum_inr (sat_sum_inr (sat_sum_inr h1 hP.1.1.1.1.1.1.1.2) hP.1.1.1.1.1.1.2)
        hP.1.1.1.1.1.2) hP.1.1.1.1.2) hP.1.1.1.2) hP.1.1.2) hP.1.2) hP.2

private theorem extractSpkSk32E_keok {Γ : KECtx ℓ} (argE : Expr EO Γ cKeyIndRT)
    (harg : isZeroWork (LE argE) = true) : KE (fun ρ => Sat aE (kRT ℓ Pt)
        (tightShp _ (codecShp (2 ^ 17) _)) ((LE argE).eval ρ))
      (LE (extractSpkSk32E argE)) QDOM (2 ^ 26) := by
  dsimp only [extractSpkSk32E, eCaseSum, e2ePureOp, v, Ext.wk, liftE2EExpr, liftE2EOp, liftPureOp,
    castExprTy, liftVar]
  refine keok_caseSum_none_left harg ?_
  iterate 9 refine keok_caseSum_none_left rfl ?_
  let body1 : Expr AOp [PB 32] (.opt BV256) :=
    .ite (.eqN (.op (O := AOp) (Sum.inl (Sum.inl (AtomicPureOp.pbytesLen 32))) (.var .zero)) (.nat 32))
      (.some (.op (O := AOp) (Sum.inl (Sum.inl AtomicPureOp.pbytesToBv256)) (.var .zero))) .none
  refine keok_auto_single body1 (OptTag.any, (1, 256))
    (by simp [body1, ExprOps, IsPureE2EOp]) ?_ fun ρ hP => ?_
  · dsimp only [body1, pureifyExpr, exprUnInl, absEnvOfAEnv, absValOfShp, tightShp, tightB,
      codecShp, baseCap, PB]
    let ε1 : AbsEnv kBA [PB (ℓ := ℓ) (Pt := Pt) 32] := .cons (456, 2 ^ 17) .nil
    change AutoExprOKRel _ _ _ _ ε1 _ _ _ _ _
    have hV0 := autoExprRel_var (O := POp) (w := w) (enc := aE)
      (B := kBA) (opW := rkW) (ε := ε1) (R := RelTrue) Var.zero
    exact autoExprRel_ite_simple (bc := BoolAbs.top) (pbLen32_auto hWin hV0)
      (autoExprRel_some_check (pbToBv_auto hWin hV0) trivial)
      (autoExprRel_none_check (wOut := 0) trivial) (by omega) (by omega)
  · have h1 := sat_sum_inr_val hP.1.1.1.1.1.1.1.1.1.1 hP.1.1.1.1.1.1.1.1.1.2.symm
    exact sat_sum_inr (sat_sum_inr (sat_sum_inr (sat_sum_inr (sat_sum_inr
      (sat_sum_inr (sat_sum_inr (sat_sum_inr (sat_sum_inr h1 hP.1.1.1.1.1.1.1.1.2)
        hP.1.1.1.1.1.1.1.2) hP.1.1.1.1.1.1.2) hP.1.1.1.1.1.2) hP.1.1.1.1.2) hP.1.1.1.2)
      hP.1.1.2) hP.1.2) hP.2

private theorem keok_z0 {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    {P : Env Γ → Prop} {e : Expr AOp Γ t} {B : ℕ} (he : isZeroWork e = true := by rfl) :
    KE P e QDOM B :=
  KEOK.zeroWork (Q := fun _ _ => True) (B := B) e he (fun _ _ => trivial)
end FsExtract

section FsSpec17
variable [Inhabited Pt] (hWin : RAMWordWindow w)

local notation "QC17" => compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
local notation "KE17" => KEOK S ℓ w (2 ^ 17) MP hWin QC17 QDOM
local notation "gIn" => guardInner (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP)
local notation "z0" => keok_z0 (B := 0)

private theorem keok_fsOp_triv [Zero Pt] (hℓ : ℓ < 10 ^ 6) {Γ : KACtx ℓ Pt}
    {P : Env Γ → Prop} (o : (AOp).Op) (ho : (kRaw S ℓ Pt MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true)
    (hpost0 : isZeroWork (((kRaw S ℓ Pt MP o).get ho).postE Γ) = true) {Bq : ℕ}
    (a : Expr AOp Γ ((AOp).dom o)) (ha : isZeroWork a = true := by rfl)
    (hxq : ∀ x, (QC17).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq) :
    KE17 P (.op (O := AOp) o a) QDOM (0 + Bq) :=
  KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC17) (Q_dom := QDOM)
    (Q := fun _ _ => True) (Bq := Bq) hℓ (by norm_num) o ho hnh hpost0 a
    (KEOK.zeroWork_eq (B := 0) a ha) (fun _ x _ _ => ⟨hxq x, trivial⟩) (fun _ _ _ _ _ _ => trivial)

private theorem keok_kpg [Zero Pt] (hℓ : ℓ < 10 ^ 6) {Γ : KACtx ℓ Pt} {P : Env Γ → Prop}
    (a : Expr AOp Γ BV256) (ha : isZeroWork a = true := by rfl) :
    KE17 P (.op (O := AOp) (Sum.inr (Sum.inr (Sum.inl .sessionKeyPairGen))) a)
      QDOM (0 + 600000) :=
  keok_fsOp_triv hWin hℓ _ rfl rfl rfl a ha (xq17_sessionKeyPairGen_le hWin)

private theorem keok_spqrInit [Zero Pt] (hℓ : ℓ < 10 ^ 6) {Γ : KACtx ℓ Pt} {P : Env Γ → Prop}
    (a : Expr AOp Γ (.prod .bool BV256)) (ha : isZeroWork a = true := by rfl) :
    KE17 P (.op (O := AOp) (Sum.inr (Sum.inr (Sum.inr (Sum.inl .spqrV1InitOp)))) a)
      (fun _ (bs : (B (ℓ := ℓ) (Pt := Pt) 32).denote) => bs.length ≤ 352000) (0 + 20027648) :=
  KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC17) (Q_dom := QDOM)
    (Bq := 20027648) hℓ (by norm_num) (Sum.inr (Sum.inr (Sum.inr (Sum.inl .spqrV1InitOp))))
    rfl rfl rfl a (KEOK.zeroWork_eq (B := 0) a ha)
    (fun _ x _ _ => ⟨xq17_spqrV1InitOp_le hWin x, trivial⟩)
    (fun _ _ y _ _ hsy => pq_len_le_352000_of_sat_cap y hsy)

private theorem keok_sessRcc [Zero Pt] (hℓ : ℓ < 10 ^ 6) {Γ : KACtx ℓ Pt} {P : Env Γ → Prop}
    (a : Expr AOp Γ (.prod BV256 (.prod PK BV256))) (ha : isZeroWork a = true := by rfl) :
    KE17 P (.op (O := AOp) (Sum.inr (Sum.inr (Sum.inl .sessionRootCreateChain))) a)
      QDOM (0 + 839296) :=
  keok_fsOp_triv hWin hℓ _ rfl rfl rfl a ha (xq17_sessRcc_le hWin)

private theorem keok_ghostJoin0 {Γ : KACtx ℓ Pt} {P : Env Γ → Prop}
    (a : Expr AOp Γ (ghostPartsT (ℓ := ℓ) (Pt := Pt)))
    (hp : ExprOps IsPureE2EOp a := by simp [ExprOps, IsPureE2EOp])
    (hf : ∀ ρ, P ρ → EnvFitsW w aE ρ → exprFitsW w aE (pureifyExpr a hp) ρ)
    (hs : ∀ ρ, P ρ → Sat aE (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinPartsShpW 0) (a.eval ρ))
    (hw : ∀ ρ, P ρ → EnvFitsW w aE ρ → exprWork (rkW) (pureifyExpr a hp) ρ ≤ 5000000 := by
      intro _ _ _; simp only [pureifyExpr, exprUnInl, exprWork, rkPureOpW, compSz,
        atomicPureOps, AtomicPureOp.cost, Ops.ioW, Ty.io, AtomicSort.io]; norm_num) :
    KE17 P (.op (O := AOp) (Sum.inl (Sum.inl .ghostStateJoin)) a) QDOM 1705000000 :=
  keok_triv (B := 5000000 + 1700000000)
    (KEOK.ghostStateJoin (cap := 2 ^ 17) (epMax := 0) hWin (by norm_num) (a := a) hp
      (KEOK.pure a hp hf (fun ρ h _ => hs ρ h) hw)) (by norm_num)

private theorem initFixedSpkBobE_keok [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    {Γ : KECtx ℓ} {idsE : Expr EO Γ (.prod cIdKey cIdKey)}
    {keysE : Expr EO Γ (.prod cBV256 (.prod (.prod cBV256 cBV256) cBV256))}
    {P : Env (lΓ Γ) → Prop} (hids : isZeroWork (LE idsE) = true)
    (hkeys : isZeroWork (LE keysE) = true) :
    KE17 P (LE (initFixedSpkBobE idsE keysE)) QDOM 1730000000 := by
  dsimp only [initFixedSpkBobE, eLet, e2ePureOp, e2eCryptoOp, v, Ext.wk, liftE2EExpr, liftE2EOp,
    liftPureOp, castExprTy, liftVar]
  refine KEOK.mono (KEOK.letE (Ba := 0) (Bb := (0 + 600000) + ((0 + 20027648) + 1705000000))
    (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hids, hkeys])) ?_) (by norm_num)
  refine KEOK.letE (keok_kpg hWin hℓ _) (KEOK.letE (keok_spqrInit hWin hℓ _) ?_)
  exact keok_ghostJoin0 hWin _ (hf := fun _ _ _ => by
      simp only [pureifyExpr, exprUnInl, exprFitsW, atomicPureOps, AtomicPureOp.eval,
        Ops.ioW, Ty.io, AtomicSort.io]
      exact ⟨trivial, u32Lit_fits hWin _, trivial, trivial, trivial, u32Lit_fits hWin _, trivial,
        fits_of_lt64 hWin (by norm_num), trivial, ⟨trivial, trivial, u32Lit_fits hWin _⟩,
        trivial, trivial⟩)
    (hs := fun ρ h => by
      cases ρ with | cons _ _ =>
      simp only [Expr.eval, Env.get, envHd, envTl] at h ⊢
      exact sat_ghostJoinPartsShpW_zero_of_proj _ rfl (by simp) (by simp) (by simp) (by simp) h.2)

private theorem initFixedSpkAliceE_keok [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    {Γ : KECtx ℓ} {idsE : Expr EO Γ (.prod cIdKey cIdKey)}
    {keysE : Expr EO Γ (.prod cBV256 (.prod (.prod cBV256 cBV256) (.prod cBV256 cBV256)))}
    {P : Env (lΓ Γ) → Prop} (hids : isZeroWork (LE idsE) = true)
    (hkeys : isZeroWork (LE keysE) = true) :
    KE17 P (LE (initFixedSpkAliceE idsE keysE)) QDOM 1730000000 := by
  dsimp only [initFixedSpkAliceE, eLet, eCaseOpt, e2ePureOp, e2eCryptoOp, v, Ext.wk, liftE2EExpr,
    liftE2EOp, liftPureOp, castExprTy, liftVar]
  refine KEOK.mono (KEOK.letE (Ba := 0)
    (Bb := ((0 + 600000) + ((0 + 600000) + (0 + 20027648))) + ((0 + 839296) + 1705000000))
    (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hids, hkeys])) ?_) (by norm_num)
  refine KEOK.letE (KEOK.pair (KEOK.fst (keok_kpg hWin hℓ _))
    (KEOK.pair (keok_kpg hWin hℓ _) (keok_spqrInit hWin hℓ _))) ?_
  refine KEOK.caseOpt (Bbody := 1705000000) (keok_sessRcc hWin hℓ _) ?_ ?_ <;>
    exact keok_ghostJoin0 hWin _ (hf := fun _ _ _ => by
      simp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, List.length_nil, atomicPureOps,
        AtomicPureOp.eval, Ops.ioW, Ty.io, AtomicSort.io]
      exact ⟨trivial, u32Lit_fits hWin _, trivial, trivial, trivial, u32Lit_fits hWin _,
        trivial, fits_of_lt64 hWin (by omega),
        ⟨fits_of_lt64 hWin (by omega), trivial, fits_of_lt64 hWin (by omega)⟩,
        by first | exact trivial | exact ⟨trivial, trivial, u32Lit_fits hWin _⟩,
        ⟨⟨trivial, ⟨trivial, u32Lit_fits hWin _⟩, trivial⟩, trivial, fits_of_lt64 hWin (by omega)⟩,
        trivial⟩)
      (hs := fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
        simp only [Expr.eval, Env.get, envHd, envTl] at h ⊢
        exact sat_ghostJoinPartsShpW_zero_of_proj _ rfl (by simp) (by simp) (by simp) (by simp) h.1.2.2.2)

private theorem initFixedSpkGsE_keok [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    {Γ : KECtx ℓ} {idsE : Expr EO Γ (.prod cIdKey cIdKey)}
    {argE : Expr EO Γ (.prod cBV256 (.prod (.prod (.prod cBV256 cBV256) (.prod cBV256 cBV256)) .bool))}
    {P : Env (lΓ Γ) → Prop} (hids : isZeroWork (LE idsE) = true)
    (harg : isZeroWork (LE argE) = true) :
    KE17 P (LE (initFixedSpkGsE idsE argE)) QDOM 3500000000 := by
  dsimp only [initFixedSpkGsE, eLet, v, Ext.wk, liftE2EExpr]
  refine KEOK.mono (KEOK.letE
    (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hids, harg]))
    (keok_triv (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (keok_triv (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ _ => True)
        (initFixedSpkAliceE_keok (S := S) (MP := MP) (Γ := _ :: Γ) hWin hℓ rfl rfl)
        (initFixedSpkBobE_keok (S := S) (MP := MP) (Γ := _ :: Γ) hWin hℓ rfl rfl)) le_rfl)
      (keok_z0 (B := 0))) le_rfl)) (by norm_num)

private theorem finishStartSlotE_keok [Zero Pt] (hℓ : ℓ < 10 ^ 6) {Γ : KECtx ℓ}
    {guardHitE : Expr EO Γ (.prod (cSidT S) (.prod hdrT (.prod bundleT (gUJ S ℓ))))}
    {argsE : Expr EO Γ (.prod cKeyIndRT (.prod cKeyIndRT (.prod cBV256 (.opt .bool))))}
    {P : Env (lΓ Γ) → Prop} (hg0 : isZeroWork (LE guardHitE) = true)
    (ha0 : isZeroWork (LE argsE) = true)
    (hik : ∀ ρ, P ρ →
      ((LE guardHitE).eval ρ).2.1.1.length ≤ 2 ^ 17 ∧ ((LE guardHitE).eval ρ).2.2.1.1.length ≤ 2 ^ 17)
    (hkr : ∀ ρ, P ρ → Sat aE (kRT ℓ Pt) (tightShp _ (codecShp (2 ^ 17) _)) ((LE argsE).eval ρ).1 ∧
      Sat aE (kRT ℓ Pt) (tightShp _ (codecShp (2 ^ 17) _)) ((LE argsE).eval ρ).2.1) :
    KE17 P (LE (finishStartSlotE guardHitE argsE)) QDOM 3800000000 := by
  dsimp only [finishStartSlotE, hdrOpkId, hdrIkA, bndIkB, eLet, eCaseOpt, e2ePureOp, v, Ext.wk,
    liftE2EExpr, liftE2EOp, liftPureOp, castExprTy, liftVar]
  refine KEOK.mono (KEOK.letE (Ba := 0) (Bb := 2 ^ 27 + 3650000000)
    (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hg0, ha0])) ?_) (by norm_num)
  refine KEOK.caseOpt (Bbody := 3650000000)
    (KEOK.conseq (extractDrKey32E_keok (S := S) (MP := MP) (hWin := hWin) (.fst (.snd (.var .zero))) rfl)
      (fun ρ' ⟨hP, hpEq⟩ _ => by
        cases ρ' with | cons _ ρ₀ =>
        simp only [envHd, envTl, Expr.eval, Env.get, liftE2EExpr, liftVar] at hpEq ⊢
        rw [hpEq]; exact (hkr ρ₀ hP).1) (fun _ _ _ _ _ => trivial) le_rfl)
    (keok_z0 (B := 3650000000)) ?_
  refine KEOK.caseOpt (Bbody := 3580000000)
    (KEOK.conseq (extractSpkSk32E_keok (S := S) (MP := MP) (hWin := hWin)
        (.fst (.snd (.snd (.var (.succ .zero))))) rfl)
      (fun ρ' ⟨⟨hP, hpEq⟩, _⟩ _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨_, ρ₀⟩⟩
        simp only [envHd, envTl, Expr.eval, Env.get, liftE2EExpr, liftVar] at hpEq ⊢
        rw [hpEq]; exact (hkr ρ₀ hP).2) (fun _ _ _ _ _ => trivial) (by norm_num))
    (keok_z0 (B := 3580000000)) ?_
  have hidWork : ∀ bs : List UInt8, bs.length ≤ 2 ^ 17 → rkW .idKeyOfPbytes bs ≤ 30000000 ∧
      Fits w (16 * w * ((POp).ioW .idKeyOfPbytes bs + 1)) := by
    intro bs hbs; have := hWin.1; have := hWin.2
    have hio : (POp).ioW .idKeyOfPbytes bs = (bs.length + 31) / 32 + 1 + 2 := rfl
    have : (bs.length + 31) / 32 ≤ 2 ^ 12 + 1 := by omega
    refine ⟨?_, fits_of_lt64 hWin (by rw [hio]; nlinarith)⟩
    dsimp only [rkPureOpW, compSz, atomicPureOps, AtomicPureOp.cost, Ops.ioW, Ty.io, AtomicSort.io]
    omega
  have hidValFit : ∀ k : IdentityKey, ValFitsW w aE ((POp).cod .idKeyOfPbytes) k :=
    fun k => fits_of_lt64 hWin (by
      change (bEnc k).length < 2 ^ 64; rw [encode_idKey_len]; omega)
  refine keok_triv (B := 80000000 + ((0 + (0 + (0 + (0 + (0 + (0 + 3500000000)))))) + 0))
    (KEOK.letE (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) (fun ρ h _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ₀⟩⟩⟩
          have hpEq := h.1.1.2; simp only [envHd, envTl, Expr.eval] at hpEq; subst hpEq
          have ⟨h1, h2⟩ := hik ρ₀ h.1.1.1; simp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval]
          exact ⟨⟨⟨trivial, hidValFit _, (hidWork _ h1).2⟩, ⟨trivial, hidValFit _, (hidWork _ h2).2⟩⟩,
            trivial, trivial, trivial, trivial⟩)
        (fun _ _ _ => trivial)
        (fun ρ h _ => by
          rcases ρ with _ | ⟨a2, _ | ⟨a1, _ | ⟨p, ρ₀⟩⟩⟩
          have hpEq : p = ((LE guardHitE).eval ρ₀, (LE argsE).eval ρ₀) := h.1.1.2
          have ⟨h1, h2⟩ := hik ρ₀ h.1.1.1
          have hw1 := (hidWork _ h1).1; have hw2 := (hidWork _ h2).1
          simp only [pureifyExpr, exprUnInl, exprWork, Expr.eval]
          change 0 + rkW .idKeyOfPbytes p.1.2.1.1 +
            (0 + rkW .idKeyOfPbytes p.1.2.2.1.1) + (0 + (0 + (0 + 0))) ≤ 80000000
          rw [hpEq]; dsimp only; omega))
      (keok_triv (KEOK.some (KEOK.pair (KEOK.pair z0 (KEOK.pair z0 (KEOK.pair z0
        (KEOK.pair z0 (KEOK.pair z0 (KEOK.caseOpt (Bbody := 3500000000) z0 (keok_z0 (B := 3500000000))
          (keok_triv (KEOK.some (Qa := fun _ _ => True)
            (initFixedSpkGsE_keok (S := S) (MP := MP) (Γ := _ :: _ :: _ :: _ :: _ :: Γ) hWin hℓ rfl rfl))
            le_rfl))))))) z0)) le_rfl)) (by omega)

private theorem finishSpkWithPqrClampedBodyE_keok [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    {b : QueryBudget} {qStart nIO qTot : ℕ} (hS : SetupFits32 S)
    (hqF : Fits w b.q_total) (hF1 : Fits w (kLim S b qStart + 1))
    (hFio : Fits w (w * (nIO + 2 ^ 20))) (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) : KE17
      (fun (ρ₁ : Env [lT (spkBodyArgTy S ℓ)]) =>
        Sat aE (drvTy S ℓ Pt) (tightShp _ (kindDrvShp S ℓ nIO qTot qTot)) (envHd ρ₁).2.1 ∧
        Sat aE (kRT ℓ Pt) (tightShp _ (codecShp (2 ^ 17) _)) (envHd ρ₁).2.2.2.1 ∧
        Sat aE (kRT ℓ Pt) (tightShp _ (codecShp (2 ^ 17) _)) (envHd ρ₁).2.2.2.2.1)
      (LE (finishSpkWithPqrClampedBodyE b qStart)) QDOM
      (27200 * (gIn false b qStart).cost + 4000000000) := by
  dsimp only [finishSpkWithPqrClampedBodyE, liftE2EExpr]
  refine keok_triv (B := (0 + (27200 * (gIn false b qStart).cost + 3800000000)) + (2 ^ 27 + 0))
    (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?_ ?_) (by omega)
  · dsimp only [finishStartSpkGenE, eLet, eCaseOpt, v, Ext.wk, liftE2EExpr]
    refine KEOK.letE (Qb := fun _ _ => True) (KEOK.zeroWork_eq (B := 0) (.pair (.pair _ _) _) rfl) ?_
    refine KEOK.caseOpt (Bbody := 3800000000)
      (a := lT (.prod hdrT (.prod bundleT (gUJ S ℓ))))
      (Qe := fun _ y => ∀ hit, y = some hit → hit.1.1.length ≤ 2 ^ 17 ∧ hit.2.1.1.length ≤ 2 ^ 17)
      ?_ (keok_z0 (B := 3800000000)) ?_
    · refine bhE2EGuardE_keok (MP := MP) (b := b) (qStart := qStart) (nIO := nIO) (nInst := qTot)
        (k := qTot) (Γ := _ :: [spkBodyArgTy S ℓ]) hS hqF hFio hPt rfl rfl
        fun (.cons _ (.cons _ _)) ⟨⟨hdrv, _, _⟩, hpEq⟩ => by
          simp only [envHd, envTl, Expr.eval, Env.get, liftE2EExpr, liftVar] at hpEq ⊢; rw [hpEq]; exact hdrv
    · refine KEOK.caseOpt (Bbody := 0) (Qe := fun _ _ => True) ?_ z0 ?_
      · refine finishStartSlotE_keok (S := S) (MP := MP) (Γ := _ :: _ :: [spkBodyArgTy S ℓ])
          hWin hℓ rfl rfl (fun (.cons hit _) h => h.2 hit rfl)
          (fun (.cons _ (.cons _ (.cons _ _))) h => by
            have hpEq := h.1.2; simp only [Expr.eval, envHd, envTl] at hpEq ⊢; rw [hpEq]
            exact ⟨h.1.1.2.1, h.1.1.2.2⟩)
      · dsimp only [drvSetInstsAndMetaE, listSnocE, eLet, v, Ext.wk, drvBase, drvCorrPrins,
          drvRevSpks, drvRevAndConsumed, drvInsts, drvInstMeta, liftE2EExpr]
        refine KEOK.pure _ (by simp [ExprOps]) (fun _ _ _ => by
            simp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, List.length_nil]
            repeat (first | exact hF1 | exact fits_of_lt64 hWin (by norm_num) | exact trivial | constructor))
          (fun _ _ _ => trivial) (fun _ _ _ => by simp [pureifyExpr, exprUnInl, exprWork])
  · refine KEOK.caseOpt (Bbody := 0) (Qe := fun _ _ => True) ?_ z0 z0
    exact KEOK.conseq (extractDrKey32E_keok (S := S) (MP := MP) (hWin := hWin)
        (Γ := [spkBodyArgTy S ℓ]) (.fst (.snd (.snd (.snd (.var .zero))))) rfl)
      (fun (.cons _ _) hP _ => hP.2.1) (fun _ _ _ _ _ => trivial) le_rfl

private theorem initKemFailSessionTrackE2EE_keok [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    {Γ : KACtx ℓ Pt} {P : Env (BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) → Prop} :
    KE17 P (initKemFailSessionTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (.var .zero)) QDOM 1220000000 := by
  have hNeg := spqrQryOK_negInit_xq17_sharp S ℓ w Pt MP hWin
  dsimp only [initKemFailSessionTrackE2EE, initKemTrackE2EE]
  refine keok_triv (KEOK.pair (KEOK.letE (Qb := fun _ _ => True) (KEOK.zeroWork_eq (B := 0) (.var .zero) rfl)
      (keok_triv (KEOK.pair (u64_keok (S := S) (MP := MP) (hWin := hWin) (cap := 2 ^ 17) (qc := QC17) (Q_dom := QDOM))
        (KEOK.pair z0 (KEOK.pair (KEOK.pair
            (braid_keok (S := S) (MP := MP) (hWin := hWin) (cap := 2 ^ 17) (qc := QC17) (Q_dom := QDOM) hℓ (by norm_num) hNeg (by norm_num) true)
            (braid_keok (S := S) (MP := MP) (hWin := hWin) (cap := 2 ^ 17) (qc := QC17) (Q_dom := QDOM) hℓ (by norm_num) hNeg (by norm_num) false))
          z0))) le_rfl)) z0) (by unfold trkArgC trkLitC; norm_num)

private theorem finishStartCert_spec17_true [DecidableEq Pt] [Zero Pt] (b : QueryBudget) (nIO qStart qTot : ℕ)
    (hS : SetupFits32 S) (hq144 : qTot ≤ 2 ^ 144) (hqF1 : Fits w (min b.q_on b.q_total + 1))
    (hFio : Fits w (w * (nIO + 2 ^ 20))) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) :
    FinishStartCert S ℓ w (2 ^ 17) Pt MP hWin QC17 QDOM b nIO qStart qTot
      (27200 * finishStartSpkHaltedClampedCostAct S (bOn b) qStart + 6000000000) := by
  refine finishStart_keok_of_hwalk (hWin := hWin) (Qwalk := fun _ _ => True) hS hq144 le_rfl ?_
  have hqF : Fits w (bOn b).q_total := fits_mono hqF1 (Nat.le_succ _)
  have hF1 : Fits w (min qStart (min (bOn b).q_total S.N_send_tot) + 1) :=
    fits_mono hqF1 (Nat.succ_le_succ (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hCost : 27200 * (gIn false (bOn b) qStart).cost ≤
      27200 * finishStartSpkHaltedClampedCostAct S (bOn b) qStart := by
    refine Nat.mul_le_mul_left 27200 ?_
    have hbody := finishSpkWithPqrClampedBodyE_cost_eq (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
      (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (bOn b) qStart
    have h1 : (gIn false (bOn b) qStart).cost ≤
        (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (bOn b) qStart).cost := by
      rw [show (gIn false (bOn b) qStart).cost =
        (guardInnerRaw (S := S) (ℓ := ℓ) (MP := MP) false (bOn b) qStart).cost from liftE2EExpr_cost _]
      dsimp only [finishSpkWithPqrClampedBodyE, finishStartSpkGenE, eLet, eCaseOpt, v, Ext.wk]
      rw [show bhE2EGuardE _ _ _ _ _ _ _ = _ from guardRaw_eq_let_ren (S := S) (MP := MP) false (bOn b) qStart _ _]
      simp only [Expr.cost, Expr.renameM_cost]; omega
    rw [hbody] at h1; unfold finishStartSpkHaltedClampedCostAct; omega
  dsimp only [e_fs, finishStartSpkHaltedClampedE]
  refine keok_triv (KEOK.letE (Qb := fun _ _ => True) (KEOK.zeroWork_eq (B := 0) (.fst .v4) rfl)
    (KEOK.letE (Qb := fun _ _ => True) (KEOK.liftLet1
        (KEOK.zeroWork_eq (B := 0) (.pair (wk1E _) (.pair _ (.pair (wk1E _)
          (.pair (wk1E _) (.pair (wk1E _) (wk1E _)))))) rfl)
        (KEOK.conseq (finishSpkWithPqrClampedBodyE_keok (MP := MP) (b := bOn b)
            (qStart := qStart) (nIO := nIO) (qTot := qTot) hWin hℓ hS hqF hF1 hFio hPt)
          (fun (.cons _ _) ⟨ρ', ⟨hEnv, hShEq⟩, hArgEq⟩ _ => by
            rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
            simp only [envHd, envTl, Expr.eval, Env.get, wk1E, Expr.v4, Expr.v2, Expr.v1, Expr.v0] at hArgEq hShEq ⊢
            rw [hArgEq, hShEq]; dsimp only [Expr.renameM, Expr.eval, Env.get]
            have hD := hEnv.2.2.2.2.1.1.1; dsimp only [tightShp, kindReachShp] at hD
            rw [show kindDrvShpK S ℓ nIO qTot (Pt := Pt) = kindDrvShp S ℓ nIO qTot qTot by
              unfold kindDrvShpK kindDrvShp; simp] at hD
            exact ⟨hD, hEnv.2.2.1, hEnv.2.1⟩)
          (fun _ _ _ _ _ => trivial) le_rfl) (fun _ _ _ _ _ _ => trivial))
      (KEOK.caseOpt (Bbody := 1220000000) z0 (keok_z0 (B := 1220000000))
        (KEOK.mono (KEOK.caseOpt (Bbody := 1220000000) z0 (keok_z0 (B := 1220000000))
          (keok_triv (KEOK.pair z0 (KEOK.pair z0 (KEOK.snocAtomic _ hF1 z0
            (initKemFailSessionTrackE2EE_keok (S := S) (MP := MP) hWin hℓ)))) (by omega)))
          (by omega))))) (by omega)
end FsSpec17
end FinishStart

/-! ## §3. `kiQueryOk` Decidable Certificate (`pow8`, `InitiateIk`, `AcceptIk`, `NoOpk`, `Opk`) -/

section KiFuel
local notation "QDOM" => (fun _ _ => True)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

local notation "AOp" => KAOp ℓ MP
local notation "POp" => atomicPureOps ℓ Pt

local notation "aE" => aEnc ℓ Pt
local notation "kBA" => kindBaseAbs ℓ Pt
local notation "lΓ" => liftCtx (Pt := Pt)
local notation "lT" => liftTy (Pt := Pt)
private theorem pow8_isSome (MP : ModelPrimArgs ℓ Pt) : (kRaw S ℓ Pt MP
      (.inr (.inr (.inr (.inr .pow8))) : (AOp).Op)).isSome = true := rfl

private theorem pow8_enc_len [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (x : List UInt8) : (bEnc (⟨.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩), x⟩ :
      Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
        ((compKindIface S ℓ Pt MP w hw).dom g').denote)).length ≤ 9 * x.length + 15 := by
  change (false :: false :: (bEnc (3 : ℕ) ++ bEnc x)).length ≤ _
  have h3 : (bEnc (3 : ℕ)).length ≤ 12 :=
    (encode_nat_length_le 3).trans (by show 2 * bits 3 + 2 ≤ 12; decide)
  rw [List.length_cons, List.length_cons, List.length_append, bytes_encode_length x]; bound_solve

private theorem loopX_le_mul_mem {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map f).length • c :=
    List.sum_le_length_nsmul _ c fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact hf x (List.mem_of_mem_take hx)
  rw [List.length_map, smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

private theorem pbytesEq_work_le {w : ℕ} [BitCodec Pt] (hw : 64 ≤ w) (a b : List UInt8)
    (ha : a.length ≤ 2 ^ 14) : rkPureOpW ℓ Pt w (.pbytesEq 32 32) (a, b) ≤ 29987 := by
  change blobEqExtra w (bEnc a).length (bEnc b).length ≤ 29987
  refine (blobEqExtra_le_min w _ _).trans ?_
  rw [bytes_encode_length a]
  have h1 : min (9 * a.length + 1) (bEnc b).length / w ≤ (9 * 2 ^ 14 + 1) / 64 :=
    Nat.div_le_div (by bound_solve) hw (by bound_solve)
  bound_solve

private theorem takeK_facts {w : ℕ} [BitCodec Pt] (hWin : RAMWordWindow w)
    {Γ' : KACtx ℓ Pt} (ρ : Env Γ') (y : List UInt8) (hy : 9 * y.length + 1 ≤ 2 ^ 17) :
    exprFitsW w (aE) (Expr.op (O := POp) (.pbytesTakeK 32 32) (.var .zero) :
          Expr POp (PB 32 :: Γ') (PB 32)) (.cons y ρ) ∧
      exprWork (rkPureOpW ℓ Pt w) (Expr.op (O := POp) (.pbytesTakeK 32 32) (.var .zero) :
          Expr POp (PB 32 :: Γ') (PB 32)) (.cons y ρ) ≤ 836800 := by
  have : (List.take 32 y).length ≤ 32 := List.length_take_le _ _
  have := hWin.2
  refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
  · show Fits w (aE (.pbytes 32) (List.take 32 y)).length
    rw [aEnc_pbytes_length]; exact fits_of_lt64 hWin (by bound_solve)
  · show Fits w (16 * w * (((y.length + 31) / 32 + 1) + (((List.take 32 y).length + 31) / 32 + 1) + 1))
    exact fits_of_lt64 hWin (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hWin.2)
      (by bound_solve : _ ≤ 460)) (by decide))
  · show 0 + (1600 * (32 + 32) + 1600 * (((y.length + 31) / 32 + 1) +
        (((List.take 32 y).length + 31) / 32 + 1))) ≤ 836800; bound_solve

private theorem eqOp_facts {w : ℕ} [BitCodec Pt] (hWin : RAMWordWindow w)
    {Γ' : KACtx ℓ Pt} (ρ : Env Γ') (a b : List UInt8) (Lb : ℕ)
    (ha : a.length ≤ 2 ^ 14) (hb : b.length ≤ Lb)
    (hF : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Lb + 31) / 32 + 5))) : exprFitsW w (aE)
        (Expr.op (O := POp) (.pbytesEq 32 32) (.var .zero) :
          Expr POp ((PB 32).prod (PB 32) :: Γ') .bool) (.cons (a, b) ρ) ∧
      exprWork (rkPureOpW ℓ Pt w) (Expr.op (O := POp) (.pbytesEq 32 32) (.var .zero) :
          Expr POp ((PB 32).prod (PB 32) :: Γ') .bool) (.cons (a, b) ρ) ≤ 29987 := by
  refine ⟨⟨trivial, trivial, Nat.lt_of_le_of_lt ?_ hF⟩,
    by simp only [exprWork, Nat.zero_add]; exact pbytesEq_work_le hWin.1 a b ha⟩
  show 16 * w * ((1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1)) + 1 + 1) ≤ _
  exact Nat.mul_le_mul_left _ (by bound_solve)

private theorem lowerKindE_anyB_nq [BitCodec Pt] (w : ℕ) (hw : 0 < w)
    {Γ : KACtx ℓ Pt} {a : KATy ℓ Pt} (K : ℕ)
    (el : Expr AOp Γ (.list a)) (ep : Expr AOp (a :: Γ) .bool)
    (hq : qFree (kRaw S ℓ Pt MP) (.anyB K el ep) = false) :
    lowerKindE S ℓ MP w hw (.anyB K el ep) = .bind (lowerKindE S ℓ MP w hw el)
        (.anyM K (.var .zero) ((lowerKindE S ℓ MP w hw ep).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have heq : Comp.inlR (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (kRaw S ℓ Pt MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (kRaw S ℓ Pt MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)) (.anyB K el ep)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ el))
      (.anyM K (.var .zero) ((Comp.inlR _ _ (liftE _ _ _ _ ep)).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR]; rw [inlR_renameM]
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq heq _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw el, trivial,
    (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ep)⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  exact congrArg (Comp.bind _) (congrArg (Comp.anyM K (.var .zero))
    (pureifyComp_renameM (MP := MP) (liftRen (fun ⦃_⦄ v => .succ v)) _
      (compOps_isPure_liftE_kind S ℓ MP w hw ep)
      ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ep))))

private theorem exprOps_op_var_of_untabled {Γ : KACtx ℓ Pt}
    (o : (AOp).Op) (ho : kRaw S ℓ Pt MP o = none) :
    ExprOps IsPureE2EOp (Expr.op o (.var .zero) : Expr AOp ((AOp).dom o :: Γ) ((AOp).cod o)) :=
  ⟨untabled_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho, trivial⟩

private theorem lowerKindE_op_nq [BitCodec Pt] (w : ℕ) (hw : 0 < w)
    {Γ : KACtx ℓ Pt} (o : (AOp).Op) (ho : kRaw S ℓ Pt MP o = none) (a : Expr AOp Γ ((AOp).dom o))
    (hq : qFree (kRaw S ℓ Pt MP) (.op o a) = false) :
    lowerKindE S ℓ MP w hw (.op o a) = .bind (lowerKindE S ℓ MP w hw a)
        (.ret (pureifyExpr (.op o (.var .zero)) (exprOps_op_var_of_untabled (S := S) (MP := MP) o ho))) := by
  have heq : Comp.inlR (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (kRaw S ℓ Pt MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (kRaw S ℓ Pt MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)) (.op o a)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ a)) (.ret (.op o (.var .zero))) := by
    dsimp only [liftE, guardQ]
    simp only [ho, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]; rfl
  dsimp only [lowerKindE]
  exact (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw a, exprOps_op_var_of_untabled (S := S) (MP := MP) o ho⟩).trans rfl

private theorem bits_le32_div {m : ℕ} (hm : m ≤ 2 ^ 32) : bits m / 256 = 0 := by
  have := bits_le32 hm; bound_solve

private theorem finEq_ioW {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N × Fin N) :
    (POp).ioW (.finEq N) a = 4 := by
  change (1 + (bits a.1.val / 256 + 1) + (bits a.2.val / 256 + 1)) + 1 = 4
  rw [bits_le32_div (by have := a.1.isLt; bound_solve),
    bits_le32_div (by have := a.2.isLt; bound_solve)]

private theorem finVal_ioW {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N) :
    (POp).ioW (.finVal N) a = 2 := by
  change (bits a.val / 256 + 1) + (bits a.val / 256 + 1) = 2
  rw [bits_le32_div (by have := a.isLt; bound_solve)]

private theorem pu32ToNat_ioW (a : UInt32) : (POp).ioW .pu32ToNat a = 2 := by
  change 1 + (bits a.toNat / 256 + 1) = 2; rw [bits_le32_div (Nat.le_of_lt a.toNat_lt)]

private theorem fits_io_le4 {w k : ℕ} (hWin : RAMWordWindow w) (hk : k ≤ 4) :
    Fits w (16 * w * (k + 1)) := by
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hWin.2) (Nat.add_le_add_right hk 1)
  exact fits_of_lt64 hWin (by bound_solve)

private theorem init_ikB_len {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : KECtx ℓ}
    {a0 : KETy ℓ} {N Nb : ℕ} (ρ : Env (lΓ Γ))
    (q : (lT (a0.prod (cKeyIndQT S))).denote)
    (hk : (bEnc (qDec q.2)).length ≤ N) (hNb : N ≤ 9 * Nb + 1) :
    (∀ {u}, some u = (liftE2EExpr (Pt := Pt) (kqAsInitiateOPK? (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Expr.var (Γ := a0.prod (cKeyIndQT S) :: Γ) .zero).snd)).eval (.cons q ρ) →
        List.length (α := UInt8) u.2.2.1 ≤ Nb) ∧
    (∀ {u}, some u = (liftE2EExpr (Pt := Pt) (kqAsInitiateNoOPK? (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) (Expr.var (Γ := a0.prod (cKeyIndQT S) :: Γ) .zero).snd)).eval (.cons q ρ) →
        List.length (α := UInt8) u.2.2.1 ≤ Nb) := by
  have hBnd {α β : Type} [BitCodec α] [BitCodec β] (tag : ℕ) (a : α) (i : β)
      (bnd : (bundleT (ℓ := ℓ)).denote)
      (h : (bEnc tag ++ bEnc a ++ bEnc i ++ (bEnc bnd.1 ++ bEnc bnd.2.1 ++ bEnc bnd.2.2.1 ++
         bEnc bnd.2.2.2.1 ++ bEnc bnd.2.2.2.2.1 ++
         bEnc bnd.2.2.2.2.2.1 ++ bEnc bnd.2.2.2.2.2.2.1 ++
         bEnc bnd.2.2.2.2.2.2.2)).length ≤ N) :
      List.length (α := UInt8) bnd.1 ≤ Nb := by
    simp only [List.length_append, bytes_encode_length bnd.1] at h; bound_solve
  rcases q with ⟨_, y⟩
  constructor <;> intro u hs <;>
    (rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨a, i, bnd⟩ | ⟨a, i, bnd⟩ | ⟨_, _, _, _⟩ |
        ⟨_, _, _, _⟩ | _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
     all_goals first
       | exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
       | (obtain rfl := Option.some.inj (hs.trans (show _ = some (a, (i, bnd)) from rfl))
          first | exact hBnd 4 a i bnd hk | exact hBnd 5 a i bnd hk))

private theorem acc_hdr_len {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : KECtx ℓ}
    {a0 : KETy ℓ} {N : ℕ} (ρ : Env (lΓ Γ))
    (q : (lT (a0.prod (cKeyIndQT S))).denote) {u}
    (hs : some u = (liftE2EExpr (Pt := Pt) (kqAcceptHdr? (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (Expr.var (Γ := a0.prod (cKeyIndQT S) :: Γ) .zero).snd)).eval (.cons q ρ))
    (hk : (bEnc (qDec q.2)).length ≤ N) :
    List.length (α := UInt8) u.1 ≤ N := by
  have hHdr {α β γ : Type} [BitCodec α] [BitCodec β] [BitCodec γ]
      (tag : ℕ) (k : α) (j : β) (o : γ) (hd : (hdrT (ℓ := ℓ)).denote)
      (h : (bEnc tag ++ bEnc k ++ bEnc j ++ bEnc o ++
        (bEnc hd.1 ++ bEnc hd.2.1 ++ bEnc hd.2.2.1 ++
         bEnc hd.2.2.2.1 ++ bEnc hd.2.2.2.2.1 ++
         bEnc hd.2.2.2.2.2)).length ≤ N) :
      List.length (α := UInt8) hd.1 ≤ N := by
    simp only [List.length_append, bytes_encode_length hd.1] at h; bound_solve
  rcases q with ⟨_, y⟩
  rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨k, j, o, hd⟩ |
    ⟨k, j, o, hd⟩ | _ | _ | ⟨⟩ | _ | _ | _
  on_goal 7 => obtain rfl := Option.some.inj (hs.trans (show _ = some hd from rfl)); exact hHdr 6 k j o u hk
  on_goal 7 => obtain rfl := Option.some.inj (hs.trans (show _ = some hd from rfl)); exact hHdr 7 k j o u hk
  all_goals exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)

private theorem val_of_acceptOPK (x : (kQT S ℓ Pt).denote) {u j o hdr}
    (h : qDec x = .acceptOPK u j o hdr) :
    x = .inr (.inr (.inr (.inr (.inr (.inr (.inl (u, (j, (o, hdrV hdr))))))))) := by
  rcases x with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ |
    ⟨_, _, _, _⟩ | _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | (simp only [qDec, keyIndQdec, KeyIndQuery.acceptOPK.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    | (simp [qDec, keyIndQdec] at h)

private theorem acceptOPK_of_some {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : KECtx ℓ}
    {a0 : KETy ℓ} (ρ : Env (lΓ Γ))
    (q : (lT (a0.prod (cKeyIndQT S))).denote) {u : _}
    (hs : some u = (liftE2EExpr (Pt := Pt) (kqAsAcceptOPK? (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (Expr.var (Γ := a0.prod (cKeyIndQT S) :: Γ) .zero).snd)).eval (.cons q ρ)) :
    ∃ a j o hdr, qDec q.2 = .acceptOPK a j o hdr := by
  rcases q with ⟨_, y⟩
  rcases y with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨a, j, o, hd⟩ |
    ⟨_, _, _, _⟩ | _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | exact absurd (hs.trans (show _ = none from rfl)) (Option.some_ne_none _)
    | exact ⟨a, j, o, hdrOfV hd, rfl⟩

section KiKeok
variable {w cap : ℕ} [BitCodec Pt] {hWin : RAMWordWindow w} {qc : KindQC S ℓ w Pt MP hWin}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "rkW" => rkPureOpW ℓ Pt w

private theorem keok_anyB_nq {Γ : KACtx ℓ Pt} {a : KATy ℓ Pt}
    {P : Env Γ → Prop} (K M : ℕ) {el : Expr AOp Γ (.list a)} {ep : Expr AOp (a :: Γ) .bool}
    (hq : qFree (kRaw S ℓ Pt MP) (.anyB K el ep) = false)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hK : Fits w K)
    (hl : KE P el (fun ρ l => (l.take K).length ≤ M ∧ ∀ x ∈ l.take K, ElemOK ρ x) Bl)
    (hp : KE (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) ep QDOM Bp) :
    KE P (.anyB K el ep) QDOM (Bl + M * Bp) := by
  unfold KEOK; rw [lowerKindE_anyB_nq (S := S) (MP := MP) w (hwPos hWin) K el ep hq]
  have htail : KindOK w aE (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q_dom
      (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
      (fun (ρ' : Env (.list a :: Γ)) => P (envTl ρ') ∧
        ((List.take K (envHd ρ')).length ≤ M ∧ ∀ x ∈ List.take K (envHd ρ'), ElemOK (envTl ρ') x))
      (.anyM K (.var .zero) ((lowerKindE S ℓ MP w (hwPos hWin) ep).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
      QDOM (0 + M * Bp) :=
    KindOK.anyM (Bl := 0) (Bp := Bp) K M (.var .zero) _ (ElemOK := fun ρ' x => ElemOK (envTl ρ') x) hK
      (fun ρ' ⟨_, hlen, hel⟩ _ => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨trivial, le_rfl, hlen, hel⟩)
      (hp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (fun ρ'' ⟨⟨hP, _⟩, hel⟩ hρ'' => by
        rcases ρ'' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
        exact ⟨.cons x ρ, ⟨hP, hel⟩, ⟨hρ''.1, hρ''.2.2⟩, fun _ v => by cases v <;> rfl, fun _ h => h⟩))
  exact (hl.bind htail).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem keok_op_nq {Γ : KACtx ℓ Pt} (o : (AOp).Op)
    (ho : kRaw S ℓ Pt MP o = none) {a : Expr AOp Γ ((AOp).dom o)}
    (hq : qFree (kRaw S ℓ Pt MP) (.op o a) = false)
    {P : Env Γ → Prop} {Qa : Env Γ → ((AOp).dom o).denote → Prop}
    {Q : Env Γ → ((AOp).cod o).denote → Prop} {Ba Bop : ℕ} (ha : KE P a Qa Ba)
    (hop : ∀ ρ x, P ρ → EnvFitsW w aE ρ → Qa ρ x → ValFitsW w aE _ x →
      let pe := pureifyExpr (.op o (.var .zero)) (exprOps_op_var_of_untabled (S := S) (MP := MP) (Γ := Γ) o ho)
      exprFitsW w aE pe (.cons x ρ) ∧
        Q ρ ((Expr.op o (.var .zero) : Expr AOp ((AOp).dom o :: Γ) _).eval (.cons x ρ)) ∧
        exprWork (rkW) pe (.cons x ρ) ≤ Bop) :
    KE P (.op o a) Q (Ba + Bop) := by
  unfold KEOK; rw [lowerKindE_op_nq (S := S) (MP := MP) w (hwPos hWin) o ho a hq]
  exact ha.bind (KindOK.ret _ _ _
    (fun ρ' ⟨hP, hqa⟩ hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; exact (hop ρ x hP hρ'.2 hqa hρ'.1).1)
    (fun ρ' ⟨hP, hqa⟩ hρ' => by
      rcases ρ' with _ | ⟨x, ρ⟩; rw [pureifyExpr_eval]; exact (hop ρ x hP hρ'.2 hqa hρ'.1).2.1)
    (fun ρ' ⟨hP, hqa⟩ hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; exact (hop ρ x hP hρ'.2 hqa hρ'.1).2.2))

private theorem pow8_tabled_keok [Inhabited Pt] [Zero Pt] {Γ : KACtx ℓ Pt}
    {P : Env Γ → Prop} {e : Expr AOp Γ (PB 32)} {L Bq : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hs : isStruct e = true)
    (he : ∀ ρ, P ρ → List.length (α := UInt8) (e.eval ρ) ≤ L)
    (hq : ∀ x : List UInt8, x.length ≤ L →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bq ∧
      Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x) :
    KE P (.op (O := AOp) (Sum.inr (Sum.inr (Sum.inr (Sum.inr .pow8)))) e)
      (fun _ y => List.length (α := UInt8) y ≤ 32) (0 + Bq + 836800) :=
  KEOK.tabledOp hWin hℓ hcap _ (pow8_isSome MP) rfl e
    (Qa := fun _ b => List.length (α := UInt8) b ≤ L) (Ba := 0)
    (KEOK.struct _ hs he) (fun _ _ _ hx => hq _ hx)
    (fun ρ x y _ _ _ _ _ hsat => by
      have hT := takeK_facts (ℓ := ℓ) hWin (.cons x ρ) y
        ((aEnc_pbytes_length ℓ Pt 32 y).symm.trans_le hsat.2)
      exact ⟨hT.1, List.length_take_le _ _, hT.2⟩)

private theorem bhDrvInitiateIkOkE_keok [Inhabited Pt] [Zero Pt]
    {Γe : KECtx ℓ} {Γ : KACtx ℓ Pt} {A B : KETy ℓ} (r : ∀ ⦃t⦄, Var (lΓ
      (A.prod (B.prod bundleT) :: (e2eMirrorBaseTy S ℓ).prod (cKeyIndQT S) :: Γe)) t → Var Γ t)
    (nPrins Lk Bk Lb Bb : ℕ) {P : Env Γ → Prop}
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hK : Fits w nPrins)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Lb + 31) / 32 + 5)))
    (hqryB : ∀ x : List UInt8, x.length ≤ Lb →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bb ∧
      Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hqryK : ∀ x : List UInt8, x.length ≤ Lk →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bk ∧
      Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hP : ∀ ρ, P ρ → (∀ x ∈ (ρ.get (r (.succ .zero))).1.1,
        List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ Lk) ∧
      List.length (α := UInt8) (ρ.get (r .zero)).2.2.1 ≤ Lb) :
    KE P (Expr.renameM r (liftE2EExpr (Pt := Pt) (bhDrvInitiateIkOkE (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) nPrins
      (.fst (.var (.succ .zero))) (.snd (.snd (.var .zero))))))
      QDOM (nPrins * (Bk + 900000) + (Bb + 840000)) := by
  change KE P (.letE (.pair (.fst (.fst (.var (r (.succ .zero)))))
        (.pair (.fst (.snd (.snd (.var (r .zero)))))
          (.op (O := AOp) (Sum.inr (Sum.inr (Sum.inr (Sum.inr .pow8))))
            (.fst (.snd (.snd (.var (r .zero))))))))
      (.not (.anyB nPrins (.fst (.var .zero))
        (.and (.op (O := AOp) (Sum.inl (Sum.inl (.pbytesEq 32 32)))
            (.pair (.op (O := AOp) (Sum.inr (Sum.inr (Sum.inr (Sum.inr .pow8)))) (.snd (.var .zero)))
              (.snd (.snd (.var (.succ .zero))))))
          (.not (.op (O := AOp) (Sum.inl (Sum.inl (.pbytesEq 32 32)))
            (.pair (.snd (.var .zero)) (.fst (.snd (.var (.succ .zero))))))))))) _ _
  refine KindOK.conseq (P := P) (Q := fun _ _ => True)
    (B := (0 + (0 + (0 + Bb + 836800))) + (0 + nPrins * (Bk + 900000)))
    ?_ (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine KEOK.letE (hWin := hWin) (Ba := 0 + (0 + (0 + Bb + 836800)))
    (Bb := 0 + nPrins * (Bk + 900000))
    (KEOK.pair (hWin := hWin) (Ba := 0) (Bb := 0 + (0 + Bb + 836800))
      (Qa := fun ρ l => l = (ρ.get (r (.succ .zero))).1.1)
      (KEOK.struct _ rfl (fun _ _ => rfl))
      (KEOK.pair (hWin := hWin) (Ba := 0) (Bb := 0 + Bb + 836800)
        (Qa := fun ρ b => b = (ρ.get (r .zero)).2.2.1)
        (Qb := fun _ y => List.length (α := UInt8) y ≤ 32)
        (KEOK.struct _ rfl (fun _ _ => rfl))
        (pow8_tabled_keok hℓ hcap rfl (fun ρ hp => (hP ρ hp).2) hqryB))) ?_
  refine KEOK.not (Qa := fun _ _ => True) (KindOK.conseq (Q := fun _ _ => True)
    (B := 0 + nPrins * (Bk + 900000)) ?_ (fun _ h => h) (fun _ _ _ h => h) le_rfl)
    (fun _ _ _ _ => trivial)
  refine keok_anyB_nq (hWin := hWin) nPrins nPrins (Bl := 0) (Bp := Bk + 900000)
    (ElemOK := fun ρ' x => x ∈ ((envTl ρ').get (r (.succ .zero))).1.1) rfl hK
    (KEOK.struct _ rfl fun ρ' hp => by
      rcases ρ' with _ | ⟨⟨l, _, _⟩, ρ⟩; obtain ⟨-, hl, -, -⟩ := hp
      change l = (ρ.get (r (.succ .zero))).1.1 at hl; subst hl
      exact ⟨List.length_take_le _ _, fun _ hx => List.mem_of_mem_take hx⟩) ?_
  refine KindOK.conseq (Q := fun _ _ => True) (B := 0 + Bk + 836800 + 0 + 29987 + 29987)
    ?_ (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine KEOK.and (hWin := hWin) (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?_ ?_
    (fun _ _ _ _ _ _ => trivial)
  · refine keok_op_nq _ rfl rfl (KEOK.pair (hWin := hWin) (Ba := 0 + Bk + 836800) (Bb := 0)
        (Qa := fun _ y => List.length (α := UInt8) y ≤ 32)
        (Qb := fun _ y => List.length (α := UInt8) y ≤ 32)
        (pow8_tabled_keok hℓ hcap rfl (fun ρ' hp => by
            rcases ρ' with _ | ⟨e, _ | ⟨⟨_, _, _⟩, ρ⟩⟩; exact ((hP ρ hp.1.1).1 e hp.2).2) hqryK)
        (KEOK.struct _ rfl fun ρ' hp => by
          rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact hp.1.2.2.2))
      (fun ρ ⟨x1, x2⟩ _ _ hx _ => by
        have hE := eqOp_facts (ℓ := ℓ) hWin ρ x1 x2 32 (hx.1.trans (by norm_num)) hx.2
          (fits_of_lt64 hWin
            (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hWin.2)) (by norm_num)))
        exact ⟨hE.1, trivial, hE.2⟩)
  · refine KEOK.not (Qa := fun _ _ => True)
      (KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) ?_ (fun _ _ _ => trivial) ?_)
      (fun _ _ _ _ => trivial)
    · intro ρ' hp _; rcases ρ' with _ | ⟨e, _ | ⟨⟨_, b, _⟩, ρ⟩⟩
      obtain ⟨⟨hPρ, -, hb, -⟩, he⟩ := hp
      change b = (ρ.get (r .zero)).2.2.1 at hb; subst hb
      exact ⟨⟨trivial, trivial⟩,
        (eqOp_facts (ℓ := ℓ) hWin ρ e.2 _ Lb ((hP ρ hPρ).1 e he).1 (hP ρ hPρ).2 hFop).1.2⟩
    · intro ρ' hp _; rcases ρ' with _ | ⟨e, _ | ⟨⟨_, b, _⟩, ρ⟩⟩
      obtain ⟨⟨hPρ, -, hb, -⟩, he⟩ := hp
      change b = (ρ.get (r .zero)).2.2.1 at hb; subst hb
      show exprWork (rkW) (Expr.op (O := POp) (.pbytesEq 32 32)
        (.pair (.snd (.var .zero)) (.fst (.snd (.var (.succ .zero)))))) _ ≤ _
      simp only [exprWork, Nat.zero_add]
      exact pbytesEq_work_le hWin.1 e.2 (ρ.get (r .zero)).2.2.1 ((hP ρ hPρ).1 e he).1

private theorem bhDrvAcceptIkOkE_keok {Γe : KECtx ℓ} {Γ : KACtx ℓ Pt}
    (r : ∀ ⦃t⦄, Var (lΓ
      (hdrT :: (e2eMirrorBaseTy S ℓ).prod (cKeyIndQT S) :: Γe)) t → Var Γ t)
    (nPrins Lh : ℕ) {P : Env Γ → Prop} (hK : Fits w nPrins)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Lh + 31) / 32 + 5)))
    (hP : ∀ ρ, P ρ →
      (∀ x ∈ (ρ.get (r (.succ .zero))).1.1, List.length (α := UInt8) x.2 ≤ 2 ^ 14) ∧
      List.length (α := UInt8) (ρ.get (r .zero)).1 ≤ Lh) :
    KE P (Expr.renameM r (liftE2EExpr (Pt := Pt) (bhDrvAcceptIkOkE (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) nPrins
      (.fst (.var (.succ .zero))) (.var .zero)))) QDOM (30000 * nPrins) := by
  change KE P (.letE (.pair (.fst (.fst (.var (r (.succ .zero))))) (.fst (.var (r .zero))))
      (.anyB nPrins (.fst (.var .zero)) (.op (O := AOp) (Sum.inl (Sum.inl (.pbytesEq 32 32)))
          (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero))))))) _ _
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) ?_ (fun _ _ _ => trivial) ?_
  · intro ρ hp _; obtain ⟨hpr, hh⟩ := hP ρ hp
    refine ⟨⟨trivial, trivial⟩, hK, trivial, fun x hx => ⟨⟨trivial, trivial⟩, trivial, ?_⟩⟩
    exact (eqOp_facts (ℓ := ℓ) hWin ρ x.2 _ Lh (hpr x (List.mem_of_mem_take hx)) hh hFop).1.2.2
  · intro ρ hp _; obtain ⟨hpr, -⟩ := hP ρ hp
    have hw := loopX_le_mul_mem nPrins 29987 (ρ.get (r (.succ .zero))).1.1
      (fun x hx => pbytesEq_work_le (ℓ := ℓ) (Pt := Pt) hWin.1 x.2 (ρ.get (r .zero)).1 (hpr x hx))
    simp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, Env.get, Nat.zero_add]; omega

private theorem opt_finEq_work_le {N : ℕ} (hN : N ≤ 2 ^ 32) (ox : Option (Fin N)) (y : Fin N) :
    Option.elim ox 0 (fun v => rkW (.finEq N) (v, y)) ≤ 9600 := by
  cases ox with
  | none => exact Nat.zero_le _
  | some _ => change 1600 * 2 + 1600 * (POp).ioW (.finEq N) _ ≤ 9600; rw [finEq_ioW hN]

private theorem bhNoOpkResp_keok {Γe : KECtx ℓ} {Γ : KACtx ℓ Pt}
    (r : ∀ ⦃t⦄, Var (lΓ (cFinT S.N_id :: dkT S ℓ :: Γe)) t → Var Γ t)
    (nInst : ℕ) {P : Env Γ → Prop} (hK : Fits w nInst) (hN : S.N_id ≤ 2 ^ 32) :
    KE P (Expr.renameM r (liftE2EExpr (Pt := Pt) (.not (bhNoOpkRespPromotedE (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) nInst
      (drvInstMeta (.fst (.var (.succ .zero)))) (.var .zero))))) QDOM (9600 * nInst) := by
  change KE P
    (.not (.letE (.pair (.fst (.snd (.snd (.snd (.snd (.fst (.var (r (.succ .zero))))))))) (.var (r .zero)))
      (.anyB nInst (.fst (.var .zero))
        (.and (.caseOpt (.fst (.snd (.snd (.var .zero)))) (.bool false)
            (.op (O := AOp) (Sum.inl (Sum.inl (.finEq S.N_id)))
              (.pair (.var .zero) (.snd (.var (.succ (.succ .zero)))))))
          (.caseOpt (.snd (.snd (.snd (.snd (.var .zero))))) (.bool true) (.bool false)))))) _ _
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) ?_ (fun _ _ _ => trivial) ?_
  · intro _ _ _; simp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, Env.get]
    refine ⟨⟨trivial, trivial⟩, hK, trivial, fun x _ => ⟨⟨trivial, ?_⟩, trivial, ?_⟩⟩
    · cases x.2.2.1 with | none => trivial | some _ =>
        exact ⟨⟨trivial, trivial⟩, trivial, by rw [finEq_ioW hN]; exact fits_io_le4 hWin le_rfl⟩
    · cases x.2.2.2.2 <;> trivial
  · intro _ _ _; simp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, Env.get, Nat.zero_add, Nat.add_zero]
    refine (loopX_le_mul_mem nInst 9600 _ fun x _ => ?_).trans_eq (Nat.mul_comm _ _)
    rw [show Option.elim x.2.2.2.2 0 (fun _ => 0) = 0 by cases x.2.2.2.2 <;> rfl, Nat.add_zero]
    exact opt_finEq_work_le (ℓ := ℓ) (Pt := Pt) (w := w) hN x.2.2.1 _

private theorem bhOpkResp_keok {Γe : KECtx ℓ} {Γ : KACtx ℓ Pt} (r : ∀ ⦃t⦄, Var (lΓ
      ((cFinT S.N_id).prod ((cFinT S.N_recv).prod ((cFinT S.N_opk).prod hdrT)) ::
        dkT S ℓ :: Γe)) t → Var Γ t)
    (nInst : ℕ) {P : Env Γ → Prop} (hK : Fits w nInst)
    (hNid : S.N_id ≤ 2 ^ 32) (hNrecv : S.N_recv ≤ 2 ^ 32) (hNopk : S.N_opk ≤ 2 ^ 32) :
    KE P (Expr.renameM r (liftE2EExpr (Pt := Pt) (.not (bhOpkRespPromotedE (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) nInst
      (drvInstMeta (.fst (.var (.succ .zero)))) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
      (.fst (.snd (.snd (.var .zero)))))))) QDOM (73600 * nInst + 4800) := by
  change KE P
    (.not (.letE (.pair (.fst (.snd (.snd (.snd (.snd (.fst (.var (r (.succ .zero)))))))))
        (.pair (.fst (.var (r .zero))) (.pair (.fst (.snd (.var (r .zero))))
          (.op (O := AOp) (Sum.inl (Sum.inl (.finVal S.N_opk))) (.fst (.snd (.snd (.var (r .zero)))))))))
      (.anyB nInst (.fst (.var .zero)) (.and (.and
            (.caseOpt (.fst (.snd (.snd (.var .zero)))) (.bool false)
              (.op (O := AOp) (Sum.inl (Sum.inl (.finEq S.N_id)))
                (.pair (.var .zero) (.fst (.snd (.var (.succ (.succ .zero))))))))
            (.caseOpt (.fst (.snd (.snd (.snd (.var .zero))))) (.bool false)
              (.op (O := AOp) (Sum.inl (Sum.inl (.finEq S.N_recv)))
                (.pair (.var .zero) (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))
          (.caseOpt (.snd (.snd (.snd (.snd (.var .zero))))) (.bool false)
            (.eqN (.op (O := AOp) (Sum.inl (Sum.inl .pu32ToNat)) (.var .zero))
              (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))))))) _ _
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) ?_ (fun _ _ _ => trivial) ?_
  · intro _ _ _; simp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, Env.get]
    refine ⟨⟨trivial, trivial, trivial, trivial,
        fits_of_lt64 hWin (lt_of_lt_of_le (lt_of_lt_of_le (Fin.isLt _) hNopk) (by norm_num)),
        by rw [finVal_ioW hNopk]; exact fits_io_le4 hWin (by omega)⟩,
      hK, trivial, fun x _ => ⟨⟨⟨trivial, ?_⟩, trivial, ?_⟩, trivial, ?_⟩⟩
    · cases x.2.2.1 with | none => trivial | some _ =>
        exact ⟨⟨trivial, trivial⟩, trivial, by rw [finEq_ioW hNid]; exact fits_io_le4 hWin le_rfl⟩
    · cases x.2.2.2.1 with | none => trivial | some _ =>
        exact ⟨⟨trivial, trivial⟩, trivial, by rw [finEq_ioW hNrecv]; exact fits_io_le4 hWin le_rfl⟩
    · cases x.2.2.2.2 with | none => trivial | some v =>
        exact ⟨⟨trivial, fits_of_lt64 hWin (lt_of_lt_of_le v.toNat_lt (by omega)),
          by rw [pu32ToNat_ioW]; exact fits_io_le4 hWin (by omega)⟩, trivial⟩
  · intro ρ _ _; simp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, Env.get, Nat.zero_add, Nat.add_zero]
    have hfv : rkW (.finVal S.N_opk) (ρ.get (r .zero)).2.2.1 = 4800 := by
      change 1600 * 1 + 1600 * (POp).ioW (.finVal S.N_opk) _ = 4800; rw [finVal_ioW hNopk]
    have hloop := loopX_le_mul_mem nInst 73600 (ρ.get (r (.succ .zero))).1.2.2.2.2.1
      (f := fun x =>
        ((Option.elim x.2.2.1 0 fun v => rkW (.finEq S.N_id) (v, (ρ.get (r .zero)).1)) +
          Option.elim x.2.2.2.1 0 fun v => rkW (.finEq S.N_recv) (v, (ρ.get (r .zero)).2.1)) +
        Option.elim x.2.2.2.2 0 fun v => rkW .pu32ToNat v) fun x _ => by
      have h1 := opt_finEq_work_le (ℓ := ℓ) (Pt := Pt) (w := w) hNid x.2.2.1 (ρ.get (r .zero)).1
      have h2 := opt_finEq_work_le (ℓ := ℓ) (Pt := Pt) (w := w) hNrecv x.2.2.2.1 (ρ.get (r .zero)).2.1
      have h3 : Option.elim x.2.2.2.2 0 (fun v => rkW .pu32ToNat v) ≤ 54400 := by
        cases x.2.2.2.2 with | none => exact Nat.zero_le _ | some _ =>
          change 1600 * 32 + 1600 * (POp).ioW .pu32ToNat _ ≤ 54400; rw [pu32ToNat_ioW]
      exact Nat.add_le_add (Nat.add_le_add h1 h2) h3
    exact (Nat.add_le_add hfv.le hloop).trans (by omega)

local macro "kle" : tactic => `(tactic| ((try simp only [Nat.mul_add, Nat.add_mul]); omega))
local macro "kstruct'" : tactic => `(tactic| (refine KEOK.struct _ ?_ ?_ <;>
  first | rfl | (intros; rfl) | (intros; trivial) | simp only [isStruct, Bool.and_self, *]))
local macro "ren_refl2" : tactic => `(tactic| (
  intro _ v
  rcases v with _ | v
  · rfl
  rcases v with _ | v
  · rfl
  nomatch v))
local macro "ren_refl3" : tactic => `(tactic| (
  intro _ v
  rcases v with _ | v
  · rfl
  rcases v with _ | v
  · rfl
  rcases v with _ | v
  · rfl
  nomatch v))
local macro "vac_acc" hacc:ident hs:ident : tactic => `(tactic| (
  have hx := val_of_acceptOPK _ $hacc
  simp only [kqAsInitiateNoOPK?, kqAsInitiateOPK?, kqAsCorruptIK?, kqR5, kqR4, kqR3, kqR2, kqR1,
    optSumLeft?, optSumRight?, sumRight?, liftE2EExpr, Expr.renameM, Expr.eval, liftRen,
    Env.get, hx] at $hs:ident
  exact absurd $hs (Option.some_ne_none _)))

section KiDec
variable [Inhabited Pt] [Zero Pt] (b : QueryBudget) (qStart : ℕ)
  {Γ : KACtx ℓ Pt} (σE : AExpr ℓ MP Γ (drvTy S ℓ Pt)) (kqE : AExpr ℓ MP Γ (kQT S ℓ Pt))
  (hσ : isStruct σE = true) (hk : isStruct kqE = true) {P : Env Γ → Prop}
  (Lk Bk N Bb : ℕ) (hK : Fits w b.q_total)
  (hKi : Fits w (kLim S b qStart)) (hNid : S.N_id ≤ 2 ^ 32)
  (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (N + 31) / 32 + 5)))
  (hPk : ∀ ρ, P ρ → ∀ x ∈ (σE.eval ρ).1.1,
    List.length (α := UInt8) x.2 ≤ 2 ^ 14 ∧ List.length (α := UInt8) x.2 ≤ Lk)
  (hPq : ∀ ρ, P ρ → (bEnc (qDec (kqE.eval ρ))).length ≤ N)

include hσ hk Lk N hK hKi hNid hFop hPk hPq

omit [Inhabited Pt] [Zero Pt] in
private theorem kiQueryOk_branch_true (hNrecv : S.N_recv ≤ 2 ^ 32) (hNopk : S.N_opk ≤ 2 ^ 32) :
    KE (fun ρ => P ρ ∧ ∃ a j o hdr, qDec (kqE.eval ρ) = .acceptOPK a j o hdr)
      (kiQOkE (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) b qStart σE kqE) QDOM
      (b.q_total * (Bk + 900000) + (Bb + 840000) + 9600 * kLim S b qStart) := by
  let Γ2 : KECtx ℓ := [dkT S ℓ, dkT S ℓ]
  have hmin_le : kLim S b qStart ≤ b.q_total :=
    le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have hTot : 0 + (0 + (30000 * b.q_total + (73600 * kLim S b qStart + 4800))) ≤
      b.q_total * (Bk + 900000) + (Bb + 840000) + 9600 * kLim S b qStart := by
    have : 900000 * b.q_total ≤ b.q_total * (Bk + 900000) := by
      rw [Nat.mul_add, Nat.mul_comm 900000]; exact Nat.le_add_left _ _
    omega
  refine KEOK.mono (KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
    (Bb := 0 + (30000 * b.q_total + (73600 * kLim S b qStart + 4800))) (by kstruct') ?_) hTot
  refine KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
    (Bb := 30000 * b.q_total + (73600 * kLim S b qStart + 4800)) (by kstruct') ?_
  refine KEOK.and (S := S) (Pt := Pt) (hWin := hWin) (Ba := 30000 * b.q_total)
    (Bb := 73600 * kLim S b qStart + 4800) (Qa := fun _ _ => True) (Qb := fun _ _ => True)
    ?_ ?_ (fun _ _ _ _ _ _ => trivial)
  · refine KEOK.mono (KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
      (Bb := 0 + 30000 * b.q_total) (by kstruct') ?_) (by omega)
    refine KEOK.mono (KEOK.iteEq (S := S) (Pt := Pt) (hWin := hWin) (Bc := 0)
      (Bbody := 30000 * b.q_total) rfl (by kstruct') (KEOK.mono (by kstruct') (Nat.zero_le _)) ?_) (by omega)
    refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
      (Bbody := 30000 * b.q_total) (by kstruct') ?_ ?_) (by omega)
    · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 30000 * b.q_total) (by kstruct') ?_ ?_) (by omega)
      · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
          (Bbody := 30000 * b.q_total) (by kstruct') (KEOK.mono (by kstruct') (Nat.zero_le _)) ?_) (by omega)
        try simp only [v_def, ext_step_wk, ext_refl_wk]
        refine bhDrvAcceptIkOkE_keok (Γe := Γ2) _ b.q_total N hK hFop fun ρ' h => ?_
        rcases ρ' with _ | ⟨_, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, -⟩, hs⟩ := h
        have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
        have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
        refine ⟨by show ∀ y ∈ dq.1.1, _; rw [hσ1]; exact fun y hy => (hPk _ hP y hy).1,
          acc_hdr_len (Γ := Γ2) (.cons p (.cons x .nil)) dq
            (hs.trans (Expr.renameM_eval _ (by ren_refl3))) (hq ▸ hPq _ hP)⟩
      · refine KEOK.vacuous _ _ _ fun ρ' h => by
          rcases ρ' with _ | ⟨_, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
          simp only [envHd_cons, envTl_cons] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨_, _, _, _, _, hacc⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, hs⟩ := h
          subst h3 h2 h1; vac_acc hacc hs
    · refine KEOK.vacuous _ _ _ fun ρ' h => by
        rcases ρ' with _ | ⟨_, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at h
        obtain ⟨⟨⟨⟨⟨⟨_, _, _, _, _, hacc⟩, h1⟩, h2⟩, h3⟩, -⟩, hs⟩ := h
        subst h3 h2 h1; vac_acc hacc hs
  · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
      (Bbody := 73600 * kLim S b qStart + 4800) (by kstruct') ?_ ?_) (Nat.zero_add _).le
    · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 73600 * kLim S b qStart + 4800) (by kstruct') (KEOK.mono (by kstruct') (Nat.zero_le _)) ?_)
        (Nat.zero_add _).le
      try simp only [v_def, ext_step_wk, ext_refl_wk]
      exact bhOpkResp_keok (Γe := [dkT S ℓ]) _ _ hKi hNid hNrecv hNopk
    · refine KEOK.vacuous _ _ _ fun ρ' h => by
        rcases ρ' with _ | ⟨_, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at h
        obtain ⟨⟨⟨⟨_, _, _, _, _, hacc⟩, h1⟩, h2⟩, hs⟩ := h
        subst h2 h1; vac_acc hacc hs

private theorem kiQueryOk_branch_false (Nb : ℕ) (hNb : N ≤ 9 * Nb + 1) (hNbN : Nb ≤ N)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hqryB : ∀ x : List UInt8, x.length ≤ Nb →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bb ∧
      Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hqryK : ∀ x : List UInt8, x.length ≤ Lk →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bk ∧
      Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x) :
    KE (fun ρ => P ρ ∧ ¬ ∃ a j o hdr, qDec (kqE.eval ρ) = .acceptOPK a j o hdr)
      (kiQOkE (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) b qStart σE kqE) QDOM
      (b.q_total * (Bk + 900000) + (Bb + 840000) + 9600 * kLim S b qStart) := by
  let Γ2 : KECtx ℓ := [dkT S ℓ, dkT S ℓ]
  have hFopB : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (Nb + 31) / 32 + 5)) :=
    fits_mono hFop (Nat.mul_le_mul_left _ (by omega))
  refine KEOK.mono (KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
    (Bb := 0 + ((b.q_total * (Bk + 900000) + (Bb + 840000)) + 9600 * kLim S b qStart))
    (by kstruct') ?_) (by kle)
  refine KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
    (Bb := (b.q_total * (Bk + 900000) + (Bb + 840000)) + 9600 * kLim S b qStart) (by kstruct') ?_
  refine KEOK.and (S := S) (Pt := Pt) (hWin := hWin) (Ba := b.q_total * (Bk + 900000) + (Bb + 840000))
    (Bb := 9600 * kLim S b qStart) (Qa := fun _ _ => True) (Qb := fun _ _ => True)
    ?_ ?_ (fun _ _ _ _ _ _ => trivial)
  · refine KEOK.mono (KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
      (Bb := 0 + (b.q_total * (Bk + 900000) + (Bb + 840000))) (by kstruct') ?_) (by kle)
    refine KEOK.mono (KEOK.iteEq (S := S) (Pt := Pt) (hWin := hWin) (Bc := 0)
      (Bbody := b.q_total * (Bk + 900000) + (Bb + 840000)) rfl (by kstruct')
      (KEOK.mono (by kstruct') (Nat.zero_le _)) ?_) (by kle)
    refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
      (Bbody := b.q_total * (Bk + 900000) + (Bb + 840000)) (by kstruct') ?_ ?_) (by kle)
    · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := b.q_total * (Bk + 900000) + (Bb + 840000)) (by kstruct') ?_ ?_) (by kle)
      · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
          (Bbody := 30000 * b.q_total) (by kstruct') (KEOK.mono (by kstruct') (Nat.zero_le _)) ?_) (by kle)
        try simp only [v_def, ext_step_wk, ext_refl_wk]
        refine bhDrvAcceptIkOkE_keok (Γe := Γ2) _ b.q_total N hK hFop fun ρ' h => ?_
        rcases ρ' with _ | ⟨_, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, -⟩, hs⟩ := h
        have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
        have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
        refine ⟨by show ∀ y ∈ dq.1.1, _; rw [hσ1]; exact fun y hy => (hPk _ hP y hy).1,
          acc_hdr_len (Γ := Γ2) (.cons p (.cons x .nil)) dq
            (hs.trans (Expr.renameM_eval _ (by ren_refl3))) (hq ▸ hPq _ hP)⟩
      · refine KEOK.mono (KEOK.and (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
          (Bb := b.q_total * (Bk + 900000) + (Bb + 840000)) (Qa := fun _ _ => True)
          (Qb := fun _ _ => True) (by kstruct') ?_ (fun _ _ _ _ _ _ => trivial)) (by kle)
        try simp only [v_def, ext_step_wk, ext_refl_wk]
        refine bhDrvInitiateIkOkE_keok (Γe := Γ2) _ b.q_total Lk Bk Nb Bb hℓ hcap hK hFopB hqryB hqryK
          fun ρ' h => by
            rcases ρ' with _ | ⟨_, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
            simp only [envHd_cons, envTl_cons] at h
            obtain ⟨⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, hs⟩ := h
            have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
            have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
            exact ⟨by show ∀ y ∈ dq.1.1, _; rw [hσ1]; exact hPk _ hP,
              (init_ikB_len (Γ := Γ2) (.cons p (.cons x .nil)) dq (hq ▸ hPq _ hP) hNb).2
                (hs.trans (Expr.renameM_eval _ (by ren_refl3)))⟩
    · refine KEOK.mono (KEOK.and (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0)
        (Bb := b.q_total * (Bk + 900000) + (Bb + 840000)) (Qa := fun _ _ => True)
        (Qb := fun _ _ => True) (by kstruct') ?_ (fun _ _ _ _ _ _ => trivial)) (by kle)
      try simp only [v_def, ext_step_wk, ext_refl_wk]
      refine bhDrvInitiateIkOkE_keok (Γe := Γ2) _ b.q_total Lk Bk Nb Bb hℓ hcap hK hFopB hqryB hqryK
        fun ρ' h => by
          rcases ρ' with _ | ⟨_, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
          simp only [envHd_cons, envTl_cons] at h
          obtain ⟨⟨⟨⟨⟨⟨hP, _⟩, h1⟩, h2⟩, h3⟩, -⟩, hs⟩ := h
          have hq : dq.2 = kqE.eval ρ := by subst h3 h2 h1; rfl
          have hσ1 : dq.1.1 = (σE.eval ρ).1.1 := by subst h3 h2 h1; rfl
          exact ⟨by show ∀ y ∈ dq.1.1, _; rw [hσ1]; exact hPk _ hP,
            (init_ikB_len (Γ := Γ2) (.cons p (.cons x .nil)) dq (hq ▸ hPq _ hP) hNb).1
              (hs.trans (Expr.renameM_eval _ (by ren_refl3)))⟩
  · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
      (Bbody := 9600 * kLim S b qStart) (by kstruct') ?_ ?_) (Nat.zero_add _).le
    · refine KEOK.mono (KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0)
        (Bbody := 0) (by kstruct') (by kstruct') ?_) (Nat.zero_le _)
      refine KEOK.vacuous _ _ _ fun ρ' h => by
        rcases ρ' with _ | ⟨_, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at h
        obtain ⟨⟨⟨⟨⟨_, hnot⟩, h1⟩, h2⟩, -⟩, hs⟩ := h
        have hq : p.2 = kqE.eval ρ := by subst h2 h1; rfl
        have hAcc := acceptOPK_of_some (Γ := [dkT S ℓ])
          (.cons x .nil) p (hs.trans (Expr.renameM_eval _ (by ren_refl2)))
        rw [hq] at hAcc; exact hnot hAcc
    · try simp only [v_def, ext_step_wk, ext_refl_wk]
      exact bhNoOpkResp_keok (Γe := [dkT S ℓ]) _ _ hKi hNid

private theorem kiQueryOk_kindOK_dec (Nb : ℕ) (hNb : N ≤ 9 * Nb + 1) (hNbN : Nb ≤ N)
    (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) (hNrecv : S.N_recv ≤ 2 ^ 32) (hNopk : S.N_opk ≤ 2 ^ 32)
    (hqryB : ∀ x : List UInt8, x.length ≤ Nb →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bb ∧
      Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x)
    (hqryK : ∀ x : List UInt8, x.length ≤ Lk →
      qc.XQ (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ Bk ∧
      Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x) :
    KE P (kiQOkE (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) b qStart σE kqE) QDOM
      (b.q_total * (Bk + 900000) + (Bb + 840000) + 9600 * kLim S b qStart) := by
  have ht := kiQueryOk_branch_true (hWin := hWin) (qc := qc) (Q_dom := Q_dom) (cap := cap)
    b qStart σE kqE hσ hk Lk Bk N Bb hK hKi hNid hFop hPk hPq hNrecv hNopk
  have hf := kiQueryOk_branch_false (hWin := hWin) (qc := qc) (Q_dom := Q_dom) (cap := cap)
    b qStart σE kqE hσ hk Lk Bk N Bb hK hKi hNid hFop hPk hPq Nb hNb hNbN hℓ hcap hqryB hqryK
  exact ⟨⟨fun ρ hp hρ => Classical.byCases (fun hr => ht.sok.fits ρ ⟨hp, hr⟩ hρ) (fun hr => hf.sok.fits ρ ⟨hp, hr⟩ hρ),
    fun ρ hp hρ y hy => Classical.byCases (fun hr => ht.sok.post ρ ⟨hp, hr⟩ hρ y hy) (fun hr => hf.sok.post ρ ⟨hp, hr⟩ hρ y hy),
    fun ρ hp hρ => Classical.byCases (fun hr => ht.sok.dyn ρ ⟨hp, hr⟩ hρ) (fun hr => hf.sok.dyn ρ ⟨hp, hr⟩ hρ)⟩,
    fun ρ hp hρ => Classical.byCases (fun hr => ht.qfit ρ ⟨hp, hr⟩ hρ) (fun hr => hf.qfit ρ ⟨hp, hr⟩ hρ)⟩
end KiDec
end KiKeok
end KiFuel

/-! ## §4. Spec17 Handle Arms, Bounds, & Four Public Exports (`HaltedKindP6Closed` Seam) -/

section Spec17Step
local notation "QDOM" => (fun _ _ => True)

private abbrev stTy (S : Setup) (ℓ : ℕ) {Pt : Type} : KATy ℓ Pt :=
  .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))

private abbrev finPairT (S : Setup) (ℓ : ℕ) {Pt : Type} : KATy ℓ Pt :=
  .prod (FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (FinT (ℓ := ℓ) (Pt := Pt) S.N_recv)

private abbrev kiCtx (S : Setup) (ℓ : ℕ) (Pt : Type) : KACtx ℓ Pt :=
  kQT S ℓ Pt ::
    .sum (kQT S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S) ::
    stTy S ℓ :: [(e2eTargetGameCodec S ℓ Pt).Q]

private abbrev psCtx (S : Setup) (ℓ : ℕ) (Pt : Type) : KACtx ℓ Pt :=
  .prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) :: sidT (ℓ := ℓ) (Pt := Pt) S ::
    .sum (kQT S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S) :: stTy S ℓ ::
    [(e2eTargetGameCodec S ℓ Pt).Q]

section HandleDefs
variable {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)

local notation "AOp" => KAOp ℓ MP

private def kiArmC (b : QueryBudget) (qStart : ℕ) {X : KATy ℓ Pt} {Γ : KACtx ℓ Pt} :
    Comp AOp (kTgt S ℓ Pt) (kQT S ℓ Pt :: X :: stTy S ℓ :: Γ)
      (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .ite (kiQueryOkClampedE (bOn b) qStart (.fst .v2) .v0) (.bind (.query E2EKeyIndTag.keyInd .v0)
      (.ret (.pair (.inl (.inl .v0))
        (.pair (mirrorClampedE (bOn b) (.fst .v3) .v1 .v0) (.snd .v3)))))
    (.ret (.pair (.inl (.inl (.inl .unit))) .v2))

private def startArmC (b : QueryBudget) (qStart : ℕ) {X : KATy ℓ Pt} {Γ : KACtx ℓ Pt} :
    Comp AOp (kTgt S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ)
      (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .bind (.bind (.ret (.pair .v2 .v0))
    (.caseOpt (prepStartSpkClampedE (bOn b) qStart (.fst (.fst .v0)) (.snd .v0))
      (.ret (.pair .none (.fst .v0)))
      (.bind (.query E2EKeyIndTag.keyInd (mkAtomicTestSessionE (.snd .v1)))
        (.ite (krIsDrKeyRespAtomicE .v0)
          (.bind (.query E2EKeyIndTag.keyInd (mkAtomicRevealSpkSkE .v1))
            (.bind (.sample (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
              (finishStartSpkHaltedClampedC (bOn b) qStart
                (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)))
          (.ret (.pair .none (.fst .v2)))))))
    (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))

private def drArmC (qep : ℕ) (b : QueryBudget) (qStart qInst : ℕ) {Γ : KACtx ℓ Pt} :
    Comp AOp (kTgt S ℓ Pt) (.prod .nat (atomicSmQT ℓ Pt) :: stTy S ℓ :: Γ)
      (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .bind (haltedStepLocalSmGenC
      (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (kTgt S ℓ Pt) rfl (bOn b) qStart qInst qep
      .v1 (.fst .v0) (.snd .v0))
    (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))

private def kindHandleE (qep : ℕ) (b : QueryBudget) (qStart qInst : ℕ) :
    Comp AOp (kTgt S ℓ Pt) [stTy S ℓ, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .caseSum .v1 (.caseSum .v0 (kiArmC S ℓ MP b qStart) (startArmC S ℓ MP b qStart))
    (drArmC S ℓ MP qep b qStart qInst)
end HandleDefs

section ArmKCOK
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w} {qc : KindQC S ℓ w Pt MP hWin} {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "AOp" => KAOp ℓ MP
local notation "KC" => KCOK S ℓ w cap MP hWin qc Q_dom
local notation "KC17" => KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
local notation "KE17" => KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
local notation "kT17" => KEOK.struct (S := S) (ℓ := ℓ) (w := w) (cap := 2 ^ 17) (Pt := Pt)
  (MP := MP) (hWin := hWin) (qc := qc) (Q_dom := Q_dom) (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial)

private theorem kcok_vacuous {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    {P : Env Γ → Prop} (c : Comp AOp (kTgt S ℓ Pt) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) (hP : ∀ ρ, ¬ P ρ) : KC P c Q B :=
  ⟨⟨fun ρ hp _ => absurd hp (hP ρ), fun ρ hp _ _ _ => absurd hp (hP ρ),
    fun ρ hp _ => absurd hp (hP ρ)⟩, fun ρ hp _ => absurd hp (hP ρ)⟩

private theorem kcok_exists_pre {α : Type} {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt} {P : α → Env Γ → Prop}
    {c : Comp AOp (kTgt S ℓ Pt) Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ a, KC (P a) c Q B) : KC (fun ρ => ∃ a, P a ρ) c Q B :=
  ⟨⟨fun ρ ⟨a, ha⟩ hρ => (h a).sok.fits ρ ha hρ,
    fun ρ ⟨a, ha⟩ hρ y hy => (h a).sok.post ρ ha hρ y hy,
    fun ρ ⟨a, ha⟩ hρ => (h a).sok.dyn ρ ha hρ⟩, fun ρ ⟨a, ha⟩ hρ => (h a).qfit ρ ha hρ⟩

private theorem kcok_queryStruct {Γ : KACtx ℓ Pt} {P : Env Γ → Prop} (g : (kTgt S ℓ Pt).Tag)
    (e : Expr AOp Γ ((kTgt S ℓ Pt).dom g)) (hs : isStruct e = true)
    {Q : Env Γ → ((kTgt S ℓ Pt).cod g).denote → Prop} {Bq : ℕ}
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      qc.XQ (.inl (.inr (.inr g))) (e.eval ρ) + 6 ≤ Bq ∧ Q_dom (.inl (.inr (.inr g))) (e.eval ρ))
    (hans : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → ∀ y,
      compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap (.inl (.inr (.inr g))) (e.eval ρ) y →
      ValFitsW w (aEnc ℓ Pt) ((kIface S ℓ w Pt MP hWin).cod (.inl (.inr (.inr g)))) y ∧ Q ρ y) :
    KC P (.query g e) Q Bq := by
  have h0 := isStruct_noOps e hs
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  unfold KCOK; rw [lowerKindC_query_pure S ℓ MP w (hwPos hWin) g e hpure]
  refine (KindOK.query (Be := 0) (Bq := Bq) _ Q_dom (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
    (.inl (.inr (.inr g))) (pureifyExpr e hpure) (fun ρ hp hρ => ?_) (fun ρ hp hρ y hy => ?_)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · refine ⟨(exprFitsW_pureifyExpr e hpure ρ).2 (isStruct_fits w _ e ρ hs),
      (exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)).le, ?_⟩
    have h1 := hq ρ hp hρ; rw [← pureifyExpr_eval e hpure ρ] at h1; exact h1
  · have h1 := hans ρ hp hρ y; rw [← pureifyExpr_eval e hpure ρ] at h1; exact h1 hy

private theorem kindHandle_kcok_of_arms (qep : ℕ) (b : QueryBudget)
    (qStart qInst nIO qTot m : ℕ) (QIn : (e2eTargetGameCodec S ℓ Pt).Q.denote → Prop)
    (G : (stTy S ℓ (Pt := Pt)).denote → Prop) {Bk Bs Bd : ℕ}
    (hk : KC (fun (ρ : Env (kiCtx S ℓ Pt)) =>
      m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧
      QIn (.inl (.inl (ρ.get .zero)))) (kiArmC S ℓ MP b qStart) QDOM Bk)
    (hs : KC (fun (ρ : Env (sidT (ℓ := ℓ) (Pt := Pt) S ::
        .sum (kQT S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S) ::
        stTy S ℓ :: [(e2eTargetGameCodec S ℓ Pt).Q])) =>
      m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧
      QIn (.inl (.inr (ρ.get .zero)))) (startArmC S ℓ MP b qStart) QDOM Bs)
    (hd : KC (fun (ρ : Env (haltedStepCtx S ℓ Pt [(e2eTargetGameCodec S ℓ Pt).Q])) =>
      (m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
        QIn (.inr (ρ.get .zero))) ∧ G (ρ.get (.succ .zero)))
      (drArmC S ℓ MP qep b qStart qInst) QDOM Bd) :
    KC (fun ρ => m < qTot ∧ (KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧
        G (ρ.get .zero)) ∧ QIn (ρ.get (.succ .zero)))
      (kindHandleE S ℓ MP qep b qStart qInst) QDOM (max (max Bk Bs) Bd) := by
  refine KCOK.conseq (KCOK.caseSum_pure (Bbody := max (max Bk Bs) Bd) (Be := 0)
      (by simp [ExprOps, Expr.v1])
      (KEOK.struct _ rfl (Q := fun ρ x => x = ρ.get (.succ .zero)) (fun _ _ => rfl)) ?_ ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (Nat.zero_add _).le
  · refine KCOK.conseq (KCOK.caseSum_pure (Bbody := max Bk Bs) (Be := 0)
        (by simp [ExprOps, Expr.v0])
        (KEOK.struct _ rfl (Q := fun ρ x => x = ρ.get .zero) (fun _ _ => rfl)) ?_ ?_)
      (fun _ h _ => h) (fun _ _ _ _ h => h) ((Nat.zero_add _).le.trans (le_max_left _ _))
    · refine KCOK.conseq hk (fun ρ h _ => ?_) (fun _ _ _ _ h => h) (le_max_left _ _)
      rcases ρ with _ | ⟨kq, _ | ⟨x, _ | ⟨_, _ | ⟨q, _⟩⟩⟩⟩; obtain ⟨⟨⟨hm, ⟨hR, -⟩, hQ⟩, hx⟩, hkq⟩ := h
      have hx' : Sum.inl x = q := hx; have hkq' : Sum.inl kq = x := hkq; subst hx' hkq'
      exact ⟨hm, hR, hQ⟩
    · refine KCOK.conseq hs (fun ρ h _ => ?_) (fun _ _ _ _ h => h) (le_max_right _ _)
      rcases ρ with _ | ⟨sid, _ | ⟨x, _ | ⟨_, _ | ⟨q, _⟩⟩⟩⟩; obtain ⟨⟨⟨hm, ⟨hR, -⟩, hQ⟩, hx⟩, hsid⟩ := h
      have hx' : Sum.inl x = q := hx; have hsid' : Sum.inr sid = x := hsid; subst hx' hsid'
      exact ⟨hm, hR, hQ⟩
  · refine KCOK.conseq hd (fun ρ h _ => ?_) (fun _ _ _ _ h => h) (le_max_right _ _)
    rcases ρ with _ | ⟨y, _ | ⟨_, _ | ⟨q, _⟩⟩⟩; obtain ⟨⟨hm, ⟨hR, hG⟩, hQ⟩, hy⟩ := h
    have hy' : Sum.inr y = q := hy; subst hy'; exact ⟨⟨hm, hR, hQ⟩, hG⟩

private theorem ansVF_of_ramWordWindow : ∀ x y, compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)
        (.inl (.inr (.inr E2EKeyIndTag.keyInd))) x y →
      ValFitsW w (aEnc ℓ Pt)
        ((kIface S ℓ w Pt MP hWin).cod (.inl (.inr (.inr E2EKeyIndTag.keyInd)))) y := by
  intro _ y hA
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  dsimp only [compKindAnsPred] at hA
  have hlen : (layEnc (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) y).length < 2 ^ w := by
    rw [keyIndRespLay_layEnc ℓ Pt y]
    exact lt_of_le_of_lt ((shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA)
      (lt_of_lt_of_le (by decide : 2 ^ 17 < 2 ^ 64) h2pow)
  exact keyIndRespLay_valFitsW ℓ w Pt y hlen

private theorem kiArm_kcok (b : QueryBudget) (qStart nIO qTot m : ℕ) (hS : SetupFits32 S)
    {X : KATy ℓ Pt} {Γ : KACtx ℓ Pt}
    (Pk : Env (kQT S ℓ Pt :: X :: stTy S ℓ :: Γ) → Prop) {Bki Bq : ℕ}
    (hFq : Fits w qTot) (hFs : Fits w (min (bOn b).q_total S.N_spk_tot))
    (hFo : Fits w (min (bOn b).q_total S.N_opk_tot)) (hKI : KE17
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧ Pk ρ)
      (kiQOkE (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (bOn b) qStart (.fst .v2) .v0)
      QDOM Bki)
    (hXQ : ∀ ρ, Pk ρ → qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) (ρ.get .zero) + 6 ≤ Bq ∧
      Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) (ρ.get .zero))
    (hPq : ∀ ρ, Pk ρ → (bEnc (qDec (ρ.get .zero))).length ≤ nIO) :
    KC17 (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧ Pk ρ)
      (kiArmC S ℓ MP b qStart) QDOM (Bki + (Bq + 0)) := by
  refine KCOK.ite hKI ?_ (KCOK.mono (KCOK.ret kT17) (Nat.zero_le _))
  refine KCOK.bind (Qa := fun _ y => (bEnc (rDec y)).length ≤ 2 ^ 17)
    (kcok_queryStruct _ _ rfl (fun ρ h _ => hXQ ρ h.1.2.2) (fun _ _ _ y hy =>
      ⟨ansVF_of_ramWordWindow (hWin := hWin) _ y hy, compKindAnsPred_keyInd_encode_le MP (hwPos hWin) _ y hy⟩)) ?_
  refine KCOK.ret (KEOK.conseq (KEOK.pair kT17 (KEOK.pair
      (mirror_kindOK (nIO := nIO) (qStart := qStart) (qTot := qTot) (m := m) (Q_dom := Q_dom)
        (qc := qc) hS (bOn b) 0 hFq hFs hFo) kT17))
    (fun (.cons _ ρ) ⟨⟨⟨hm, hR, hPk⟩, _⟩, hkr⟩ _ => ⟨hm, (kindReach_bOn_iff _ _).2 hR, hPq ρ hPk, hkr⟩)
    (fun _ _ _ _ _ => trivial) (by omega))

private theorem startArm_kcok (b : QueryBudget) (qStart nIO qTot m : ℕ)
    {X : KATy ℓ Pt} {Γ : KACtx ℓ Pt}
    (Ps : Env (sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ) → Prop) {Bp Bq1 Bq2 Bf : ℕ}
    (hPS : KE17 (fun (ρ : Env (.prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) ::
          sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ)) =>
        m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero).1)
      (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (bOn b) qStart
        (.fst (.fst (.var .zero))) (.snd (.var .zero))) QDOM Bp)
    (hFS : FinishStartCert S ℓ w (2 ^ 17) Pt MP hWin qc Q_dom b nIO qStart qTot Bf)
    (hXQ1 : ∀ ρ : Env (finPairT S ℓ (Pt := Pt) :: .prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) ::
        sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ),
      qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
        ((mkAtomicTestSessionE (O := AOp) (.snd (.var (.succ .zero)))).eval ρ) + 6 ≤ Bq1 ∧
      Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
        ((mkAtomicTestSessionE (O := AOp) (.snd (.var (.succ .zero)))).eval ρ))
    (hXQ2 : ∀ ρ : Env (kRT ℓ Pt :: finPairT S ℓ (Pt := Pt) ::
        .prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) :: sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ),
      qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
        ((mkAtomicRevealSpkSkE (O := AOp) (.var (.succ .zero))).eval ρ) + 6 ≤ Bq2 ∧
      Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
        ((mkAtomicRevealSpkSkE (O := AOp) (.var (.succ .zero))).eval ρ)) :
    KC17 (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧ Ps ρ)
      (startArmC S ℓ MP b qStart) QDOM (0 + (Bp + (Bq1 + (Bq2 + (6 + Bf)))) + 0) := by
  refine KCOK.bind (Qa := fun _ _ => True) ?_ (KCOK.ret kT17)
  refine KCOK.bind (Qa := fun ρ x => x = (ρ.get (.succ (.succ .zero)), ρ.get .zero))
    (KCOK.ret (KEOK.struct _ rfl (fun _ _ => rfl))) ?_
  refine KCOK.caseOpt (Qe := fun _ _ => True)
    (KEOK.conseq hPS (fun (.cons p ρ) ⟨⟨hm, hR, _⟩, hp⟩ _ => by
      have hp' : p = (ρ.get (.succ (.succ .zero)), ρ.get .zero) := hp; subst hp'; exact ⟨hm, hR⟩)
      (fun _ _ _ _ _ => trivial) le_rfl) (KCOK.mono (KCOK.ret kT17) (Nat.zero_le _)) ?_
  refine KCOK.bind (Qa := fun _ y => (bEnc (rDec y)).length ≤ 2 ^ 17)
    (kcok_queryStruct _ _ rfl (fun ρ _ _ => hXQ1 ρ) (fun _ _ _ y hy =>
      ⟨ansVF_of_ramWordWindow (hWin := hWin) _ y hy, compKindAnsPred_keyInd_encode_le MP (hwPos hWin) _ y hy⟩)) ?_
  refine KCOK.conseq (KCOK.ite (Q := fun _ _ => True) (Bb := 0) (Bbody := Bq2 + (6 + Bf)) kT17 ?_
      (KCOK.conseq (KCOK.ret kT17) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (Nat.zero_le _)))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.bind (Qa := fun _ y => (bEnc (rDec y)).length ≤ 2 ^ 17)
    (kcok_queryStruct _ _ rfl (fun ρ _ _ => hXQ2 ρ) (fun _ _ _ y hy =>
      ⟨ansVF_of_ramWordWindow (hWin := hWin) _ y hy, compKindAnsPred_keyInd_encode_le MP (hwPos hWin) _ y hy⟩)) ?_
  refine KCOK.bind (KCOK.sample_bv256 hWin) ?_
  unfold FinishStartCert at hFS
  exact KCOK.ret (KEOK.conseq (hFS m _) (fun ρ h _ => by
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨p, ρ⟩⟩⟩⟩⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨hm, hR, -⟩, hp⟩, -⟩, hk1⟩, -⟩, hk2⟩, -⟩ := h
    have hp' : p = (ρ.get (.succ (.succ .zero)), ρ.get .zero) := hp; subst hp'
    exact ⟨hm, hR, hk2, hk1⟩) (fun _ _ _ _ _ => trivial) le_rfl)

private theorem satNil {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} {s : Shp (.list t)} : Sat enc (.list t) s [] :=
  ⟨Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil⟩

private theorem initKind_kindOK (nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ) :
    KC17 (fun (_ : Env [.unit]) => True) (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))))
      (fun _ y => KindReach S ℓ nIO b qStart qTot qTot y.2) 5000000 := by
  unfold KCOK
  rw [lowerKindC_bind, lowerKindC_ret, initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ MP w _ _ .unit (by simp [ExprOps]), lowerKindC_ret,
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps, emptyDrvStateAtomicE]),
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps])]
  refine (KindOK.bind (Qa := fun _ d => KindReach S ℓ nIO b qStart qTot qTot (d, []))
    (KindOK.bind (Qa := fun _ _ => True) (Bc := 6) (Bk := 0)
      (KindOK.sample (Be := 0) (Bs := 6) _ _ _ _ _ ?_ ?_) (KindOK.ret _ _ _ ?_ ?_ ?_))
    (KindOK.ret (B := 0) _ _ _ ?_ ?_ ?_)).conseq (fun _ h => h) (fun _ _ _ h => h) (by norm_num)
  · intro ρ _ _
    exact ⟨(exprFitsW_pureifyExpr _ _ _).2 (by simp [exprFitsW]),
      (exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ _ (by simp [ExprOps]))).le, le_rfl⟩
  · intro _ _ _ _ _; exact ⟨trivial, trivial⟩
  · intro _ _ _; exact (exprFitsW_pureifyExpr _ _ _).2 (by simp [exprFitsW, emptyDrvStateAtomicE])
  · intro _ _ _
    erw [pureifyExpr_eval]; simp only [emptyDrvStateAtomicE, Expr.eval]
    exact ⟨le_rfl, ⟨⟨satNil, satNil, satNil, satNil⟩, satNil, ⟨satNil, satNil⟩, satNil, satNil,
      ⟨trivial, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil⟩,
      trivial, trivial⟩, fun _ h => absurd h List.not_mem_nil,
      ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩, fun _ h => absurd h List.not_mem_nil⟩
  · intro ρ _ _
    exact (exprWork_eq_zero_of_noOps _ _ ρ
      (exprOps_noOps_pureifyExpr _ _ (by simp [ExprOps, emptyDrvStateAtomicE]))).le
  · intro _ _ _; exact (exprFitsW_pureifyExpr _ _ _).2 (by simp [exprFitsW])
  · intro ρ h _; erw [pureifyExpr_eval]; cases ρ with | cons _ _ => exact h.2
  · intro ρ _ _
    exact (exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ _ (by simp [ExprOps]))).le
end ArmKCOK

private abbrev pow8B' (w N : ℕ) : ℕ := 49 * (9 * N + 15) + wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 81

private theorem pow8_XQ_le17' (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (N : ℕ) (x : List UInt8) (hx : x.length ≤ N) :
    (kQC17 S ℓ w Pt MP hWin).XQ
      (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ pow8B' w N := by
  let hw := hwPos hWin; let Bij := compKindBij S ℓ Pt MP w hw
  let o0 : (KAOp ℓ MP).Op := .inr (.inr (.inr (.inr .pow8)))
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w hw)
    (e2eKeyIndWireBijR S ℓ Pt w hw) w o0 rfl rfl x)
  have ht : (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).time x ≤
      24 * ((pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).bits x).length + 18 := by
    simp only [pqxdhOpDomSer, prefixedFlatSer, nserPrefixed, flatSer, nserBase, List.length_append,
      navCode, List.length_cons, navSteps]; simp; bound_solve
  dsimp only [e2eOpSer, NSerS.ofNSerI, o0] at hb; rw [hb] at ht
  rw [show (e2eWireBij ℓ Pt (keyIndSpec S) MP (e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (e2eKeyIndWireBijR S ℓ Pt w hw)).toQ (.inl (.inl ⟨o0, rfl⟩)) x =
      Bij.toQ (.inl (.inl ⟨o0, rfl⟩)) x from rfl] at ht
  rw [xq17_op_eq S ℓ w (2 ^ 17) Pt MP hw (hwFour hWin) ⟨_, pow8_isSome (S := S) MP⟩ x]
  have h2 := pow8_enc_len (S := S) MP w hw x
  have hxq : (compKindQueryCode S ℓ Pt MP w hw (hwFour hWin) (2 ^ 17)).XQ (.inl (.inl ⟨o0, rfl⟩)) x ≤
      49 * (bEnc (Bij.toQ (.inl (.inl ⟨o0, rfl⟩)) x)).length +
        wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 75 := by
    simp +zeta only [compKindQueryCode, e2eOpGuardCap, e2eOpRawExt, e2eOpSer, NSerS.ofNSerI]
    change 0 + 2 * (5 + (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).time x + 5) +
      ((bEnc (Bij.toQ (.inl (.inl ⟨o0, rfl⟩)) x)).length + 2 ^ 17) +
      2 ^ 17 + 5 + wordBaseTD w (2 ^ 17) + 14 ≤ _
    bound_solve
  dsimp only [o0, Bij] at hxq
  have h2' : (bEnc ((compKindBij S ℓ Pt MP w hw).toQ
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), pow8_isSome (S := S) MP⟩)) x)).length ≤
      9 * x.length + 15 := h2
  unfold pow8B'; bound_solve

private theorem kiArm_le_kindXS {w q m nIO Bq h : ℕ} (hw : 18 ≤ w) (hm : m ≤ q)
    (hBq : Bq ≤ 102 * (nIO + 1)) (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) (hL : 151 * q ≤ h) :
    (q * (pow8B' w 14563 + 900000) + (pow8B' w (nIO / 9 + 1) + 840000) + 9600 * m) + (Bq + 0) ≤
      kindXS h nIO := by
  have hwb : wordBaseTD w (2 ^ 17) ≤ 87436 := by
    unfold wordBaseTD; have hnot : ¬ w < 18 := by bound_solve
    have hdiv : 2 ^ 17 / w ≤ 2 ^ 17 / 18 := Nat.div_le_div_left hw (by decide)
    simp only [hnot, ↓reduceIte, Nat.add_zero]; bound_solve
  have hX : pow8B' w 14563 + 900000 + 9600 ≤ 51000 * 151 := by unfold pow8B'; bound_solve
  have hY : pow8B' w (nIO / 9 + 1) ≤ 441 * (nIO / 9 + 1) + 350573 := by unfold pow8B'; bound_solve
  have h49 : 441 * (nIO / 9) ≤ 49 * nIO := by
    have := Nat.mul_le_mul_left 49 (Nat.mul_div_le nIO 9); rw [← Nat.mul_assoc] at this; exact this
  have hqS : q * (pow8B' w 14563 + 900000) + 9600 * q ≤ 51000 * (151 * q) := by
    have h1 := Nat.mul_le_mul_right q hX
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (pow8B' w 14563 + 900000) q] at h1; exact h1
  have hqL : 51000 * (151 * q) ≤ 51000 * h := Nat.mul_le_mul_left _ hL
  have hmq : 9600 * m ≤ 9600 * q := Nat.mul_le_mul_left _ hm
  have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [e28] at hnIO; unfold kindXS; linarith

private theorem drArm_le_kindXS_arith {cPrep cDl h Bprep Btr Bch Brt nIO : ℕ}
    (hLB : cPrep + cDl ≤ h) (hPrep : Bprep ≤ 51000 * cPrep + (24 * nIO + 3004800))
    (hTr : Btr ≤ 51000 * cDl + 255 * nIO) (hCh : Bch ≤ 51000 * cDl + 255 * nIO)
    (hRt : Brt ≤ 51000 * cDl + 255 * nIO) (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) :
    asmB 0 Bprep 0 (2 * negInitBudget17 + trackK) 0 Btr Bch Brt ≤ kindXS h nIO := by
  have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  have eK : trackK = 8388608 := by unfold trackK; decide
  rw [e28] at hnIO
  have hM : max Btr (max Bch Brt) ≤ 51000 * cDl + 255 * nIO := max_le hTr (max_le hCh hRt)
  have hL : 51000 * cPrep + 51000 * cDl ≤ 51000 * h := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 51000 hLB
  unfold asmB kindXS negInitBudget17; rw [eK]
  simp only [Nat.zero_add, Nat.add_zero, Nat.zero_le, max_eq_right]; bound_solve

private theorem encode_fin32_len {M : ℕ} (hM : M ≤ 2 ^ 32) (i : Fin M) :
    (bEnc i).length ≤ 68 := by
  have := bits_le32 (Nat.le_of_lt (lt_of_lt_of_le i.isLt hM))
  have := encode_nat_length_le i.val; change (bEnc i.val).length ≤ 68; omega

private theorem encode_small_nat_len {k : ℕ} (hk : k ≤ 2 ^ 4) : (bEnc k).length ≤ 12 := by
  have := (bits_mono hk).trans (by rw [bits_two_pow] : bits (2 ^ 4) ≤ 5)
  have := encode_nat_length_le k; omega

private theorem encode_sid_len {S : Setup} (hS : SetupFits32 S) (sid : SessionId S) :
    (bEnc sid).length ≤ 216 := by
  have h2 {M₁ M₂ : ℕ} (tag : ℕ) (h1 : M₁ ≤ 2 ^ 32) (h2 : M₂ ≤ 2 ^ 32) (u : Fin M₁) (i : Fin M₂)
      (ht : tag ≤ 2 ^ 4) : (bEnc tag ++ bEnc u ++ bEnc i).length ≤ 216 := by
    have := encode_small_nat_len ht; have := encode_fin32_len h1 u; have := encode_fin32_len h2 i
    simp only [List.length_append]; omega
  have h3 {M₁ M₂ M₃ : ℕ} (tag : ℕ) (h1 : M₁ ≤ 2 ^ 32) (h2 : M₂ ≤ 2 ^ 32) (h3 : M₃ ≤ 2 ^ 32)
      (k : Fin M₁) (j : Fin M₂) (o : Fin M₃) (ht : tag ≤ 2 ^ 4) :
      (bEnc tag ++ bEnc k ++ bEnc j ++ bEnc o).length ≤ 216 := by
    have := encode_small_nat_len ht; have := encode_fin32_len h1 k
    have := encode_fin32_len h2 j; have := encode_fin32_len h3 o
    simp only [List.length_append]; omega
  rcases hS with ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩
  rcases sid with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩
  · exact h2 0 hId hSendOpk u i (by decide)
  · exact h2 1 hId hSendNoOpk u i (by decide)
  · exact h3 2 hId hRecv hOpk k j o (by decide)
  · exact h3 3 hId hRecv hNoOpk k j l (by decide)

private theorem xq17_kiSmall_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (q : KeyIndQuery S)
    (hq : (bEnc q).length ≤ 229) : (kQC17 S ℓ w Pt MP hWin).XQ
      (.inl (.inr (.inr .keyInd))) (keyIndQenc (ℓ := ℓ) (Pt := Pt) q) + 6 ≤ 1320030000 := by
  have hx := xq17_keyInd_le S ℓ w Pt MP hWin (keyIndQenc (ℓ := ℓ) (Pt := Pt) q)
  dsimp only [kQC17, kBij] at hx
  have htoQ : (bEnc ((kBij S ℓ w Pt MP hWin).toQ
      (.inl (.inr (.inr .keyInd))) (keyIndQenc (ℓ := ℓ) (Pt := Pt) q))).length ≤ 230 := by
    change (true :: bEnc (qDec (keyIndQenc (ℓ := ℓ) (Pt := Pt) q))).length ≤ 230
    dsimp only [qDec]; rw [keyIndQdec_keyIndQenc, List.length_cons]; omega
  dsimp only [kQC17, kBij] at htoQ ⊢; omega

private theorem xq17_keyInd_of_qdec_le_nIO (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (qep n : ℕ)
    (kq : ((kIface S ℓ w Pt MP hWin).dom (.inl (.inr (.inr .keyInd)))).denote)
    (hN : (bEnc (qDec kq)).length ≤ sessionIOBound ℓ qep n) : (kQC17 S ℓ w Pt MP hWin).XQ
      (.inl (.inr (.inr .keyInd))) kq + 6 ≤ 102 * (sessionIOBound ℓ qep n + 1) := by
  have h1 := xq17_keyInd_le S ℓ w Pt MP hWin kq
  have hlen : (bEnc ((kBij S ℓ w Pt MP hWin).toQ (.inl (.inr (.inr .keyInd))) kq)).length =
      (bEnc (qDec kq)).length + 1 := rfl
  have h2 := eighteen_ell_add_28_le_sessionIOBound ℓ qep n; norm_num at h2
  dsimp only [kQC17, kBij] at h1 hlen ⊢; rw [hlen] at h1; omega

private theorem fits_of_le_ramT {w T n X : ℕ} (hW : RAMWidthOK w T n) (hX : X ≤ T) : Fits w X := by
  unfold MainSecurity.RAMBound.RAMWidthOK at hW
  have hlt : (T + n + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).mp
      (Nat.lt_of_succ_le hW)
  have := Nat.le_mul_of_pos_right (T + n + 1) (by omega : 0 < w + 1); unfold Fits; omega

private def QInT (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w nIO : ℕ)
    (q : (e2eTargetGameCodec S ℓ Pt).Q.denote) : Prop :=
  ∃ t : (BhG S ℓ).Domain, (bEnc t).length ≤ nIO ∧ (gcSat S ℓ Pt w).qenc t = q

private def QInRo (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w nIO : ℕ)
    (q : (e2eTargetGameCodec S ℓ Pt).Q.denote) : Prop :=
  ∃ sec, (bEnc ((.inl (.inl (.roQuery sec))) : (BhG S ℓ).Domain)).length ≤ nIO ∧
    (gcSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec))) = q

private theorem qInT_ki {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt] {kq'}
    (h : QInT S ℓ Pt w nIO (.inl (.inl kq'))) : (bEnc (qDec kq')).length ≤ nIO := by
  obtain ⟨t, ht, hq⟩ := h; rcases t with (kq | _) | ⟨_, _⟩
  · have hkq : keyIndQenc (ℓ := ℓ) (Pt := Pt) kq = kq' := by simpa [gcSat, e2eTargetGameCodecSat] using hq
    subst hkq; dsimp only [qDec]; rw [keyIndQdec_keyIndQenc]; exact bhDomain_ki_encode_le kq ht
  · simp [gcSat, e2eTargetGameCodecSat] at hq
  · simp [gcSat, e2eTargetGameCodecSat] at hq

private theorem qInRo_ki {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt] {kq'}
    (h : QInRo S ℓ Pt w nIO (.inl (.inl kq'))) : (∃ sec, qDec kq' = .roQuery sec) ∧
    (bEnc (qDec kq')).length ≤ nIO := by
  obtain ⟨sec, ht, hq⟩ := h
  have hkq : keyIndQenc (ℓ := ℓ) (Pt := Pt) (.roQuery sec) = kq' := by
    simpa [gcSat, e2eTargetGameCodecSat] using hq
  subst hkq; dsimp only [qDec]; rw [keyIndQdec_keyIndQenc]; exact ⟨⟨sec, rfl⟩, bhDomain_ki_encode_le _ ht⟩

section Spec17Arith
variable {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}

local notation "nIO" => sessionIOBound ℓ qep n
local notation "qDR" => ∑ i ∈ Finset.range qStart, qs i
local notation "qInst" => Finset.sup (Finset.range qStart) qs
local notation "qTot" => kindQTot b qStart qs
local notation "WOK" => RAMWidthOK w
  (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO

private theorem drArm_le_kindXS_xq17 {Pt : Type} (MP : ModelPrimBundle ℓ Pt)
    (hw : 35 ≤ w) (hℓ : ℓ ≤ 999999) : asmB 0 (prepB b nIO) 0 (2 * negInitBudget17 + trackK) 0
        (sendArmHandleBudget ℓ qInst (stepQepC qInst qep))
        (sendArmHandleBudget ℓ qInst (stepQepC qInst qep))
        (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ qInst
          (stepQepC qInst qep) nIO) ≤
      kindXS (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
        b qStart qDR qInst).kindRed.handle.cost nIO := by
  have hLB := redsHalted_kindRed_handle_cost_ge_dl_prep (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
    MP.sP.decT MP.sP.encT b qStart qDR qInst
  have hPO := prepOuterB_le_1000_prepCost (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sP.C)
    (K := MP.sP.K) (Pt := Pt) (decT := MP.sP.decT) (encT := MP.sP.encT) b
    (min qStart (min (bOn b).q_total S.N_send_tot))
  refine drArm_le_kindXS_arith hLB ?_ (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    (recvTailBudget_xq17_close_le (ℓ := ℓ) (q := qInst) (qep := stepQepC qInst qep) (w := w)
      (Wc := nIO) hw hℓ) (two_pow_28_le_sessionIOBound ℓ qep n)
  unfold prepB filterB
  exact Nat.add_le_add (hPO.trans (Nat.mul_le_mul_right _ (by norm_num)))
    (Nat.add_le_add_left (by norm_num) _)

private theorem qTot_lin_le_T : 2 ^ 26 * 25001 * (qTot + 1) ≤
      2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) := by
  have hcost : 2 ^ 10 * (b.q_total + qStart + qDR + 1) * 25001 ≤
      bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
    have hmfj : maxForwardJumps = 25000 := rfl
    refine Nat.le_min.mpr ⟨(by
        simp only [bhE2ECostBudget]; rw [hmfj]
        exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)),
      (by
        simp only [bhE2ECostBudgetSplit]; rw [hmfj]
        exact le_trans (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_add_right _ _))⟩
  have hM : 2 ^ 16 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
      1024 * ((b.q_total + qStart + qDR + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    simp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0]; exact Nat.le_add_right _ _
  have e : (2 : ℕ) ^ 26 * 25001 * (qTot + 1) =
      2 ^ 16 * (2 ^ 10 * (b.q_total + qStart + qDR + 1) * 25001) := by unfold kindQTot; ring
  rw [e]; exact le_trans (Nat.mul_le_mul_left (2 ^ 16) hcost)
    (le_trans (le_trans (Nat.le_add_right _ _) hM) (by omega))

private theorem spec17_fits_all (hWin : RAMWordWindow w) (hW : WOK) :
    Fits w (min b.q_on b.q_total + 1) ∧ Fits w qTot ∧ Fits w (4 * (w * (nIO + 2 ^ 20))) := by
  have hA := qTot_lin_le_T (S := S) (ℓ := ℓ) (qep := qep) (n := n) (b := b) (qStart := qStart) (qs := qs)
  have h1 : qTot + 1 ≤ 2 ^ 26 * 25001 * (qTot + 1) := Nat.le_mul_of_pos_left _ (by norm_num)
  have h2 : min b.q_on b.q_total + 1 ≤ qTot + 1 :=
    Nat.succ_le_succ (le_trans (min_le_right _ _) (by show b.q_total ≤ b.q_total + qStart + qDR; omega))
  refine ⟨fits_of_le_ramT hW (le_trans h2 (le_trans h1 hA)),
    fits_of_le_ramT hW (le_trans (Nat.le_succ _) (le_trans h1 hA)), fits_of_le_ramT hW ?_⟩
  have hM : 1024 * ((b.q_total + qStart + qDR + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    simp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0]; omega
  have := Nat.le_mul_of_pos_left (nIO + 1) (by omega : 0 < b.q_total + qStart + qDR + 1)
  have := Nat.mul_le_mul_right (nIO + 2 ^ 20) hWin.2
  have := Nat.mul_le_mul_left (2 ^ 26 * 25001) (by omega : 1 ≤ qTot + 1); omega

private theorem stepFuelNumH {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (bEnc p).length = k) (hW : WOK) :
    GlueHyps (Pt := Pt) ℓ qep w n b qStart qs ∧ qTot ≤ 2 ^ 144 ∧
      ∀ k ≤ qTot, Fits w (qInst + stepQepC qInst qep + k + 2 ^ 34) := by
  have hcost : 2 ^ 10 * (qInst + ℓ + 1) ≤ bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
    have h0 : 2 ^ 10 * (b.q_total + qStart + qDR + 1) * (qInst + ℓ + 1) ≤
        bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ :=
      Nat.le_min.mpr ⟨(by
          simp only [bhE2ECostBudget]
          exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)),
        (by
          simp only [bhE2ECostBudgetSplit]
          exact le_trans (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_add_right _ _))⟩
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) h0
  have hM : 67108864 * (qInst + ℓ + 1) + 1024 * ((qTot + 1) * (nIO + 1)) ≤
      modelRAMTime S ℓ qep b qStart qs nIO := by
    have hm : 2 ^ 16 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
        1024 * ((qTot + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
      simp only [modelRAMTime, kindQTot, ramTime, ramTimeK, ramQueryIOK, ramTime0]
      exact Nat.le_add_right _ _
    rw [show 67108864 * (qInst + ℓ + 1) = 2 ^ 16 * (2 ^ 10 * (qInst + ℓ + 1)) by ring]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcost) _) hm
  have hXP : (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hW
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _) (Nat.pow_le_pow_right (by decide) hW)
  have hn28 : 276824064 ≤ nIO := by have h := two_pow_28_le_sessionIOBound ℓ qep n; norm_num at h; exact h
  have hqS : qStart ≤ qTot := Nat.le_add_right_of_le (Nat.le_add_left qStart b.q_total)
  have hSt : stepQepC qInst qep ≤ qInst + 4 := Nat.min_le_right _ _
  have h144 := (kindQTot_lt144 S ℓ qep w n b qStart qs hWin hW).le
  have hArith : qStart + qTot + 8589934592 < 2 ^ w ∧ 16 * w * (nIO + 4 * ℓ + 8388608) < 2 ^ w ∧
      ∀ k ≤ qTot, qInst + stepQepC qInst qep + k + 17179869184 < 2 ^ w := by
    set n0 := nIO; set Q := qTot; set qI := qInst; set sq := stepQepC qI qep
    set M := modelRAMTime S ℓ qep b qStart qs n0; set K := modelRAMTimeByKind S ℓ qep b qStart qs n0
    set X := 2 * (M + K) + n0 + 1
    have hXdef : X = 2 * (M + K) + n0 + 1 := rfl
    have hQn : Q * 268435456 ≤ (Q + 1) * (n0 + 1) := Nat.mul_le_mul (Nat.le_succ Q) (by linarith)
    have hn1 : n0 + 1 ≤ (Q + 1) * (n0 + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)
    generalize (Q + 1) * (n0 + 1) = R at hM hQn hn1
    have h16 : 16 * (n0 + 4 * ℓ + 8388608) ≤ X := by linarith
    have hw16 : 16 * w * (n0 + 4 * ℓ + 8388608) ≤ (w + 1) * (16 * (n0 + 4 * ℓ + 8388608)) := by
      rw [Nat.mul_comm 16 w, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ w)
    have hY := le_trans hw16 ((Nat.mul_le_mul_left (w + 1) h16).trans_eq (Nat.mul_comm (w + 1) X))
    have hXw : X ≤ X * (w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
    generalize X * (w + 1) = Y at hXP hXw hY; generalize 16 * w * (n0 + 4 * ℓ + 8388608) = Z at hY ⊢
    exact ⟨by linarith, by linarith, fun k hk => by linarith⟩
  obtain ⟨hA, hB, hC⟩ := hArith
  exact ⟨⟨fun p => by obtain ⟨k, hk, hp⟩ := hPtW; rw [hp p]; omega, hℓ,
      by unfold Fits; rw [show (2 : ℕ) ^ 33 = 8589934592 by norm_num]; exact hA,
      by unfold Fits; rw [show (2 : ℕ) ^ 23 = 8388608 by norm_num]; exact hB⟩,
    h144, fun k hk => by unfold Fits; rw [show (2 : ℕ) ^ 34 = 17179869184 by norm_num]; exact hC k hk⟩

private abbrev handleMainB {Pt : Type} (MP : ModelPrimBundle ℓ Pt) : ℕ :=
  let MPa := mpArgsOfBundle MP
  let Bki := (bOn b).q_total * (pow8B' w 14563 + 900000) +
    (pow8B' w (nIO / 9 + 1) + 840000) + 9600 * min qStart (min (bOn b).q_total S.N_send_tot)
  let Bp := 27200 * (prepSpkE (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MPa) (bOn b) qStart
    (Γ := psCtx S ℓ Pt) (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost
  let Bf := 27200 * finishStartSpkHaltedClampedCostAct S (bOn b) qStart + 6000000000
  let Bd := asmB 0 (prepB b nIO) 0 (2 * negInitBudget17 + trackK) 0
    (sendArmHandleBudget ℓ qInst (stepQepC qInst qep)) (sendArmHandleBudget ℓ qInst (stepQepC qInst qep))
    (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ qInst (stepQepC qInst qep) nIO)
  max (max (Bki + (102 * (nIO + 1) + 0)) (0 + (Bp + (1320030000 + (1320030000 + (6 + Bf)))) + 0)) (Bd + 0)

private theorem spec17_handle_kcok_main {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimBundle ℓ Pt) (hWin : RAMWordWindow w)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (bEnc p).length = k) (hS : SetupFits32 S)
    (hW : WOK) (hℓ : ℓ < 10 ^ 6) : let MPa := mpArgsOfBundle MP
    let qc17 := compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin)
    KCOK S ℓ w (2 ^ 17) MPa hWin qc17 QDOM
      (fun ρ => ∃ m, m < qTot ∧ (KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧
          KindGsInv S ℓ (ρ.get .zero)) ∧ QInT S ℓ Pt w nIO (ρ.get (.succ .zero)))
      (kindHandleE S ℓ MPa qep b qStart qInst) QDOM
      (handleMainB (S := S) (ℓ := ℓ) (qep := qep) (w := w) (n := n) (b := b) (qStart := qStart) (qs := qs) MP) := by
  intro MPa qc17
  have hℓ' : ℓ ≤ 999999 := by omega
  have hPt : ∀ p : Pt, (bEnc p).length ≤ 768 := by
    obtain ⟨k, hk, hk'⟩ := hPtW; intro p; rw [hk' p]; omega
  obtain ⟨hQ1, hFqT, hN4⟩ := spec17_fits_all hWin hW
  have hqF : Fits w (min b.q_on b.q_total) := fits_mono hQ1 (Nat.le_succ _)
  have hK : Fits w (bOn b).q_total := hqF
  have hKi : Fits w (min qStart (min (bOn b).q_total S.N_send_tot)) :=
    fits_mono hK (le_trans (min_le_right _ _) (min_le_left _ _))
  have hFs : Fits w (min (bOn b).q_total S.N_spk_tot) := fits_mono hK (min_le_left _ _)
  have hFo : Fits w (min (bOn b).q_total S.N_opk_tot) := fits_mono hK (min_le_left _ _)
  obtain ⟨hH, hk, hFq⟩ := stepFuelNumH (S := S) hWin hℓ hPtW hW
  have hFio : Fits w (w * (nIO + 2 ^ 20)) := fits_mono hN4 (Nat.le_mul_of_pos_left _ (by omega))
  have hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)) := by
    refine fits_mono hN4 ?_
    calc 16 * w * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)
        = w * (16 * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)) := by ring
      _ ≤ w * (4 * (nIO + 2 ^ 20)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (w * (nIO + 2 ^ 20)) := by ring
  have hSem : KindStepSem S ℓ MP qep w n hWin b qStart qs :=
    kindStepSem_of_ansReach S ℓ MP qep w n hWin b qStart qs
      (kindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs hW
        (drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MPa)))
  have hShp : KindStepShp S ℓ MP qep w n hWin b qStart qs :=
    kindStepShp_of_parts S ℓ MP qep w n hWin b qStart qs hk hSem
  have hFS := finishStartCert_spec17_true (S := S) (ℓ := ℓ) (w := w) (Pt := Pt) (MP := MPa)
    hWin b nIO qStart qTot hS hk hQ1 hFio hℓ hPt
  have hDR := haltedStepCertG_of_parts S ℓ MP qep w n hWin b qStart qs qc17 QDOM
    (KindGsInv S ℓ) hShp hSem
    (topFuel S ℓ MP qep w n hWin b qStart qs _ _ _) (prepFuel S ℓ MP qep w n hWin b qStart qs _ _ _ hS)
    (inlFuel S ℓ MP qep w n hWin b qStart qs _ _ _)
    (trackFuel S ℓ MP qep w n hWin b qStart qs _ _ _ negInitBudget17
      (spqrQryOK_negInit_xq17_sharp S ℓ w Pt MPa hWin))
    (finFuel S ℓ MP qep w n hWin b qStart qs _ _ _) (trArmKCOK_17_cap17 S ℓ Pt MPa w hWin hℓ hPt)
    (chArmKCOK17 S ℓ Pt MPa w hWin (2 ^ 17) hℓ' (by norm_num) hPt)
    (recvTailKCOK_xq17 S ℓ Pt MPa w hWin (2 ^ 17) hℓ' le_rfl hPt)
    hH (fun _ h => h) (recvTailCtPre_holds S ℓ MP qep w n b qStart qs (KindGsInv S ℓ)) hk hFq hH.2.2.2
  have hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO := two_pow_28_le_sessionIOBound ℓ qep n
  refine kcok_exists_pre fun m => kindHandle_kcok_of_arms qep b qStart qInst nIO qTot m
    (QInT S ℓ Pt w nIO) (KindGsInv S ℓ) ?_ ?_
    (KCOK.bind (Qa := fun _ _ => True)
      (KCOK.conseq (hDR m _) (fun _ h _ => h) (fun _ _ _ _ _ => trivial) le_rfl)
      (KCOK.ret (KEOK.struct _ rfl (fun _ _ => trivial))))
  · refine kiArm_kcok b qStart nIO qTot m hS
      (fun ρ => QInT S ℓ Pt w nIO (.inl (.inl (ρ.get .zero)))) hFqT hFs hFo ?_
      (fun ρ h => ⟨xq17_keyInd_of_qdec_le_nIO S ℓ w Pt MPa hWin qep n _ (qInT_ki h), trivial⟩)
      (fun ρ h => qInT_ki h)
    exact kiQueryOk_kindOK_dec (bOn b) qStart (.fst .v2) .v0 rfl rfl
      14563 (pow8B' w 14563) nIO (pow8B' w (nIO / 9 + 1)) hK hKi hS.1 hFop
      (fun ρ h => kindReach_prin_pk_le h.2.1) (fun ρ h => qInT_ki h.2.2)
      (nIO / 9 + 1) (by omega) (by omega) hℓ (by decide) hS.2.1 hS.2.2.1
      (fun x hx => ⟨pow8_XQ_le17' S ℓ w Pt MPa hWin _ x hx, trivial⟩)
      (fun x hx => ⟨pow8_XQ_le17' S ℓ w Pt MPa hWin _ x hx, trivial⟩)
  · refine startArm_kcok b qStart nIO qTot m
      (fun ρ => QInT S ℓ Pt w nIO (.inl (.inr (ρ.get .zero))))
      (KEOK.conseq (prepStartSpk_kindOK hS hqF hFio hPtW le_rfl)
        (fun (.cons _ _) h _ => h) (fun _ _ _ _ h => h) le_rfl) hFS
      (fun ρ => ⟨(by rw [eval_mkAtomicTestSessionE]; exact xq17_kiSmall_le MPa hWin _ (by
        change (bEnc (8 : ℕ) ++ bEnc (sidOfV _)).length ≤ 229
        dsimp only [Expr.eval]
        have := encode_small_nat_len (k := 8) (by decide)
        have := encode_sid_len hS (sidOfV (ρ.get (.succ .zero)).2)
        rw [List.length_append]; omega)), trivial⟩)
      (fun ρ => ⟨(by rw [eval_mkAtomicRevealSpkSkE]; exact xq17_kiSmall_le MPa hWin _ (by
        change (bEnc (13 : ℕ) ++ bEnc _ ++ bEnc _).length ≤ 229
        dsimp only [Expr.eval]
        have := encode_small_nat_len (k := 13) (by decide)
        have := encode_fin32_len hS.1 (ρ.get (.succ .zero)).1
        have := encode_fin32_len hS.2.1 (ρ.get (.succ .zero)).2
        simp only [List.length_append]; omega)), trivial⟩)

private theorem fsArm_arith (cPrep cFin h : ℕ) (hPF : cPrep + cFin ≤ h)
    (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) :
    0 + (27200 * cPrep + (1320030000 + (1320030000 + (6 + (27200 * cFin + 6000000000))))) + 0 ≤
      kindXS h nIO := by
  have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [e28] at hnIO; unfold kindXS; linarith

private theorem roQuery_arith (c x B : ℕ) (hw : w ≤ 192) (hℓ : 18 * ℓ + 2 ^ 26 ≤ nIO)
    (hc : c ≤ 122 * B) (hx : x ≤ 107 * (nIO + 1)) (hB : 1610 ≤ B) :
    215 * nIO + w + 2200 + 5 + (35 * c + x) + (14 + (3 + 2 * (64 * (18 * ℓ + 2 ^ 26) + 38000))) + 1 ≤
      35 * (122 * B) + 60500 * B + 450 * (nIO + 1) := by
  generalize (2 : ℕ) ^ 26 = K at hℓ ⊢; linarith

private theorem getD_two_zero (f0 f1 d : ℕ) : [f0, f1].getD 0 d = f0 := rfl
private theorem getD_two_one (f0 f1 d : ℕ) : [f0, f1].getD 1 d = f1 := rfl
private theorem kindWire_kind_eq {Pt : Type} (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain) :
    (kindWire S ℓ Pt).game.kind t = (bhQueryKind t).val := rfl

private theorem kindNatRC_step_tPre_tSuf {Pt : Type} [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt)
    (hWin : RAMWordWindow w) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) nIO) :
    (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step.tPre = compNatTDS w nIO + 5 ∧
      (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step.tSuf = 14 + (3 + 2 * compNatTSS ℓ) :=
  ⟨rfl, rfl⟩

private theorem haltedPureKindRedSat_roQuery_compCostAtL_le {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (s : (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).σ.denote)
    (sec : SignalPqxdh.Bytes) :
    compCostAtL (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).handle
      (.cons s (.cons ((gcSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
      122 * (2 * bits (bOn b).q_total + 1610) :=
  (haltedPureKindRedCd_roQuery_compCostAtL_le S ℓ Pt MP qep w (hwPos hWin) b qStart qDR qInst
    (gcSat S ℓ Pt w) rfl rfl s _ sec rfl).1

private theorem kindStep_dyn_le_kindFS {Pt : Type} [BitCodec Pt] (MP : ModelPrimBundle ℓ Pt)
    (hWin : RAMWordWindow w) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) nIO)
    (XS : Env [(haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst).σ,
      (gcSat S ℓ Pt w).Q] → ℕ)
    (t : (BhG S ℓ).Domain)
    (s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst).σ.denote)
    (hXS : XS (.cons s (.cons ((gcSat S ℓ Pt w).qenc t) .nil)) ≤
      (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step.xMax)
    (hXS1 : ∀ sec, t = .inl (.inl (.roQuery sec)) →
      XS (.cons s (.cons ((gcSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        107 * (nIO + 1)) :
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := gcSat S ℓ Pt w; let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
      XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤
      kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs t := by
  intro Rk Cd rc
  obtain ⟨hpre, hsuf⟩ := kindNatRC_step_tPre_tSuf (S := S) (ℓ := ℓ) (qep := qep) (w := w) (n := n)
    (b := b) (qStart := qStart) (qs := qs) MP hWin twoOps qcs
  have hxs : XS (.cons s (.cons (Cd.qenc t) .nil)) ≤ rc.step.xMax := hXS
  have hT : rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
      XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤ phaseFuel 35 rc.step Rk.handle := by
    have hc := compCostAtL_le_cost Rk.handle (.cons s (.cons (Cd.qenc t) .nil))
    unfold phaseFuel; omega
  refine le_stepFuel_two w _ _ _ _ (kindWire S ℓ Pt).game t hT ?_
  rw [kindWire_kind_eq]
  by_cases h1 : bhQueryKind t = 1
  · have hsec : ∃ sec, t = .inl (.inl (.roQuery sec)) := by
      rcases t with ((q | _) | _)
      · cases q <;> simp_all [bhQueryKind]
      · simp [bhQueryKind] at h1
      · simp [bhQueryKind] at h1
    obtain ⟨sec, rfl⟩ := hsec; rw [h1, Fin.val_one, getD_two_one]
    have hc := haltedPureKindRedSat_roQuery_compCostAtL_le (S := S) (ℓ := ℓ) (qep := qep)
      (b := b) (qStart := qStart) (qs := qs) (mpArgsOfBundle MP) hWin s sec
    rw [hpre, hsuf]; unfold kindF1 compNatTDS compNatTSS bhQueryTD
    exact roQuery_arith (ℓ := ℓ) (qep := qep) (w := w) (n := n) _ _ _ hWin.2
      (eighteen_ell_add_26_le_sessionIOBound ℓ qep n) hc (hXS1 sec rfl) (by omega)
  · have h0 : (bhQueryKind t).val = 0 := by
      have := (bhQueryKind t).isLt; have : (bhQueryKind t).val ≠ 1 := fun h => h1 (Fin.ext h); omega
    rw [h0, getD_two_zero]
    exact hT.trans (phaseFuel_step_le_kindF0 S ℓ MP qep w n hWin b qStart qs twoOps qcs)
end Spec17Arith
end Spec17Step

/-- **H4a (`KindFitsInit`) at Spec17.** -/
public theorem kindFitsInit_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    KindFitsInit S ℓ MP qep w n hWin b qStart qs
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  dsimp only [KindFitsInit]
  obtain ⟨hI, -, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w hWin
    b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  rw [sEnc_eq_aEnc ℓ Pt,
    show qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17) from rfl, hI]
  exact (initKind_kindOK (S := S) (ℓ := ℓ) (MP := mpArgsOfBundle MP) (hWin := hWin)
    (qc := qcs.qc) (Q_dom := fun _ _ => True) (sessionIOBound ℓ qep n) b qStart
    (kindQTot b qStart qs)).sok.fits (.cons () .nil) trivial ⟨trivial, trivial⟩

private structure CompFitsWBox {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) : Prop where
  run : compFitsW w enc A c ρ

private theorem unbox7 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I) {σ : Ty S₀}
    (c : Comp O I [σ, .bool] .bool) (P₁ : ℕ → Prop)
    (P₂ : ℕ → RAMSnapshot numRegs → σ.denote → Prop) (P₃ : ℕ → σ.denote → Prop)
    (h : ∀ ρ, CompFitsWBox w enc A c ρ) :
    ∀ m snap s bOut, P₁ m → P₂ m snap s → P₃ m s → compFitsW w enc A c (.cons s (.cons bOut .nil)) :=
  fun _ _ s bOut _ _ _ => (h (.cons s (.cons bOut .nil))).run

private theorem lowerKindC_finishKindClampedE_fitsBox {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    (hKi : Fits w (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
    (ρ : Env [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) :
    CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
      (lowerKindC S ℓ MP w hw (.ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
        (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (onlineClampedBudget b) qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1))) ρ := by
  refine ⟨?_⟩
  have h0 := finishKindClampedE_noOps (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) S (onlineClampedBudget b) qStart
  have hpure : ExprOps IsPureE2EOp (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
      (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (onlineClampedBudget b) qStart
      (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1) :=
    ExprOps.mono (fun _ hf => hf.elim) _ h0
  rw [lowerKindC_ret, lowerKindE_pure _ _ _ _ _ _ hpure]
  exact (exprFitsW_pureifyExpr _ hpure _).2 (finishKindClampedE_fits S (onlineClampedBudget b) qStart w _ hKi ρ)

private theorem withCodecSat_pureKindRedOf_finish_fitsBox {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (R_orig : CostedReduction (KAOp ℓ MP)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    (h : ∀ ρ, CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A (lowerKindC S ℓ MP w hw R_orig.finish) ρ) :
    ∀ ρ, CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
      (withCodecSat w (pureKindRedOf S ℓ Pt MP w hw R_orig)).finish ρ := h

private theorem redsHalted_kindRed_finish_fitsBox {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : 0 < w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    (h : ∀ ρ : Env [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool],
      CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
        (lowerKindC S ℓ MP w hw (.ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
          (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          (onlineClampedBudget b) qStart
          (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1))) ρ) :
    ∀ ρ, CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
      (lowerKindC S ℓ MP w hw (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT
        MP.sp.encT b qStart qDR qInst).kindRed.finish) ρ := h

/-- **H4b (`KindFitsFin`).** -/
public theorem kindFitsFin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs :=
  let hKi : Fits w (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) :=
    fits_mono (fits_mono (spec17_fits_all hWin hW).1 (Nat.le_succ _))
      (le_trans (min_le_right _ _) (min_le_left _ _))
  @unbox7 (atomicSig ℓ Pt) (atomicPureOps ℓ Pt) _ _
    (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    w (@sEnc (atomicSig ℓ Pt) _) qcs.A
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish
    (fun m => m ≤ kindQTot b qStart qs)
    (kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindReach S ℓ MP qep w n hWin b qStart qs)
    (withCodecSat_pureKindRedOf_finish_fitsBox S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (redsHalted (Pt := Pt) S ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
        (mpArgsOfBundle MP).sp.K qep (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
        b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed
      qcs.A
      (redsHalted_kindRed_finish_fitsBox S ℓ (mpArgsOfBundle MP) qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) qcs.A
        (lowerKindC_finishKindClampedE_fitsBox S ℓ (mpArgsOfBundle MP) w (hwPos hWin) b qStart
          qcs.A hKi)))

/-- **H3 (`KindFitsStep`) at Spec17.** -/
public theorem kindFitsStep_spec17_true {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    [SampleableType Pt] : let nIO := sessionIOBound ℓ qep n; let MPa := mpArgsOfBundle MP
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    SetupFits32 S →
    RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
    ℓ < 10 ^ 6 →
    KindFitsStep S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa twoOps qcs hS hW hℓ
  have hMain := spec17_handle_kcok_main (S := S) (ℓ := ℓ) (qep := qep) (n := n) (b := b)
    (qStart := qStart) (qs := qs) MP hWin hPtW hS hW hℓ
  dsimp only [KindFitsStep]; intro m t snap s ht hm hI hR
  rw [show qcs.A = compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17) from rfl,
    haltedPureKindRedSat_handle_eq]
  exact hMain.sok.fits _ ⟨m, hm, hR, t, ht, rfl⟩
    (kindStep_envFitsW_of_ramWidthOK S ℓ MP qep w n hWin b qStart qs twoOps qcs hW t ht hI)

/-- **H7 (`KindStepFuel`) at Spec17.** -/
public theorem kindStepFuel_spec17_true {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    let nIO := sessionIOBound ℓ qep n; let MPa := mpArgsOfBundle MP
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    SetupFits32 S →
    RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
    ℓ < 10 ^ 6 →
    KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa twoOps qcs hS hW hℓ
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := kindQTot b qStart qs
  let Rk := haltedPureKindRedSat S ℓ MPa qep w hWin b qStart qDR qInst
  let Cd := e2eTargetGameCodecSat S ℓ Pt w; let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let qc17 := compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin)
  have hℓ' : ℓ ≤ 999999 := by omega
  have hMain := spec17_handle_kcok_main (S := S) (ℓ := ℓ) (qep := qep) (n := n) (b := b)
    (qStart := qStart) (qs := qs) MP hWin hPtW hS hW hℓ
  obtain ⟨hQ1, hFqT, -⟩ := spec17_fits_all hWin hW
  have hK : Fits w (onlineClampedBudget b).q_total := fits_mono hQ1 (Nat.le_succ _)
  have hRo : KCOK S ℓ w (2 ^ 17) MPa hWin qc17 (fun _ _ => True)
      (fun ρ => ∃ m, m < qTot ∧ (KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧
          KindGsInv S ℓ (ρ.get .zero)) ∧ QInRo S ℓ Pt w nIO (ρ.get (.succ .zero)))
      (kindHandleE S ℓ MPa qep b qStart qInst) (fun _ _ => True)
      (max (max (0 + (102 * (nIO + 1) + 0)) 0) 0) :=
    kcok_exists_pre (Q_dom := fun _ _ => True) fun m => kindHandle_kcok_of_arms qep b qStart qInst nIO qTot m
      (QInRo S ℓ Pt w nIO) (KindGsInv S ℓ)
      (kiArm_kcok (Q_dom := fun _ _ => True) b qStart nIO qTot m hS
        (fun ρ => QInRo S ℓ Pt w nIO (.inl (.inl (ρ.get .zero))))
        hFqT (fits_mono hK (min_le_left _ _)) (fits_mono hK (min_le_left _ _))
        (kiQueryOk_kindOK_ro (onlineClampedBudget b) qStart (.fst .v2) .v0 rfl rfl 0
          (fun _ h => (qInRo_ki h.2.2).1))
        (fun _ h => ⟨xq17_keyInd_of_qdec_le_nIO S ℓ w Pt MPa hWin qep n _ (qInRo_ki h).2, trivial⟩)
        (fun _ h => (qInRo_ki h).2))
      (kcok_vacuous (Q_dom := fun _ _ => True) _ _ _ fun _ h => by
        obtain ⟨_, -, hq⟩ := h.2.2; simp [gcSat, e2eTargetGameCodecSat] at hq)
      (kcok_vacuous (Q_dom := fun _ _ => True) _ _ _ fun _ h => by
        obtain ⟨_, -, hq⟩ := h.1.2.2; simp [gcSat, e2eTargetGameCodecSat] at hq)
  have hB : handleMainB (S := S) (ℓ := ℓ) (qep := qep) (w := w) (n := n) (b := b) (qStart := qStart) (qs := qs) MP ≤ rc.step.xMax := by
    have hnIO := two_pow_28_le_sessionIOBound ℓ qep n
    exact max_le (max_le
      (kiArm_le_kindXS (w := w) (m := min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
        (by have := hWin.1; omega) (le_trans (min_le_right _ _) (min_le_left _ _)) le_rfl hnIO
        (redsHalted_kindRed_handle_cost_ge_ki S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst))
      (fsArm_arith _ _ _ (redsHalted_kindRed_handle_cost_ge_prepFin S ℓ MPa.P MPa.sp.C MPa.sp.K qep
        MPa.sp.decT MPa.sp.encT b qStart qDR qInst (Γ₀ := (psCtx S ℓ Pt).tail)) hnIO))
      ((Nat.add_zero _).le.trans (drArm_le_kindXS_xq17 (S := S) (ℓ := ℓ) (qep := qep) (w := w) (n := n)
        (b := b) (qStart := qStart) (qs := qs) MP (by have := hWin.1; omega) hℓ'))
  have hHeq := haltedPureKindRedSat_handle_eq S ℓ MPa qep w hWin b qStart qDR qInst
  have hX := (compXB_and_exactX_le_dynX_rkSiteD (cap := 2 ^ 17) MPa hWin hLaw qc17 Rk.handle
    (haltedPureKindRedSat_queriesIn_active S ℓ MPa qep w hWin b qStart qDR qInst).handle).2
  intro m t snap s ht hm hinv hR
  have hE : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons (Cd.qenc t) .nil)) := by
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact kindStep_envFitsW_of_ramWidthOK S ℓ MP qep w n hWin b qStart qs twoOps qcs hW t ht hinv
  refine kindStep_dyn_le_kindFS MP hWin twoOps qcs
    (exactX qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt MPa w (hwPos hWin)) qcs.qc) Rk.handle)
    t s ?_ ?_
  · refine (hX _).trans ?_; rw [hHeq]
    exact (hMain.sok.dyn (.cons s (.cons (Cd.qenc t) .nil))
      ⟨m, hm, ⟨kindReach_base S ℓ MP qep w n hWin b qStart qs hR,
        kindReach_gsInv S ℓ MP qep w n hWin b qStart qs hR⟩, t, ht, rfl⟩ hE).trans hB
  · intro sec hsec; subst hsec; refine (hX _).trans ?_; rw [hHeq]
    exact (hRo.sok.dyn (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil))
      ⟨m, hm, ⟨kindReach_base S ℓ MP qep w n hWin b qStart qs hR,
        kindReach_gsInv S ℓ MP qep w n hWin b qStart qs hR⟩, sec, ht, rfl⟩ hE).trans (by simp; omega)
end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Fuel
