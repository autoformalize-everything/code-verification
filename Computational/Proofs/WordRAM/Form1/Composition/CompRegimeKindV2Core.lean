/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`AutoAbsIntV2` & `HaltedKind` shared signatures)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
-- proof-setup: allow-public-import (`drvTy`, `sessHTy`, `mirrorClampedBodyE`, `liftLet1E`, `snocAtomicE`)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (`mkKindSubprogramsHaltedClamped`, `HaltedLocalSmKindStepInst`)
public import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
-- proof-setup: allow-public-import (`onlineClampedBudget`)
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
-- proof-setup: allow-public-import (`spqrSendComp`)
public import Computational.Proofs.E2E.Dsl.SpqrSimSend
-- proof-setup: allow-public-import (`e2eOpGuardCap`, `e2eOpSer`, `compKindAnsPred`)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`SpqrRecvKCOKStmt`, `SpqrQryOK`, `bLen`, `drIe`, `drOO`, `liftDrC`)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore
-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF`)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp
-- proof-setup: allow-public-import (`KindReachSem`, `KindAnsSemSm`)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem
-- proof-setup: allow-public-import (`KEOK`, `KCOK`, `KindReach`, `compKindQueryCode17`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`hwFour`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
-- proof-setup: allow-public-import (`sessDomSer`, `flatSer`)
public import Computational.Proofs.WordRAM.Native.SessQuerySer
-- proof-setup: allow-public-import (`ofCapAndNat`)
public import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks

/-!
# Unified V2 Core Engine, Mirror/Handle Semantics, `PureBnd`, & SPQR (`CompRegimeKindV2Core`)

Untrusted, proofs only (`std3` axioms, `0` option raises). Consolidates
`HaltedKindV2Base` and `HaltedKindV2Spqr` into one compact shared core module.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Primitives QueryBudget Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.Costed renaming
  U8 → cU8, U32 → cU32, U64 → cU64, B → cB, BV256 → cBV256, BV512 → cBV512,
  spqrChainT → cSpqrChainT, spqrDirT → cSpqrDirT, spqrEpochLinkT → cSpqrEpochLinkT,
  spqrParamsT → cSpqrParamsT, spqrPrevEntryT → cSpqrPrevEntryT, spqrStatePartsT → cSpqrStatePartsT,
  spqrVnT → cSpqrVnT, keyIndQT → cKeyIndQT, keyIndRT → cKeyIndRT,
  sidT → cSidT, bundleT → cBundleT, hdrT → cHdrT
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicGroupOp AtomicPureOp AtomicSort AtomicSpqrKemOp AtomicSymOp B
  BV128 BV256 BV512 Comp Env Expr FinT Iface Ops PB PK PU32 PlainT PtT Sig Ty U8 U32 U64 Var
  atomicE2EOps atomicPureOps atomicSig bits e2eKeyIndTargetIface keyIndQT keyIndRT keyIndQdec
  keyIndRdec sidT signalHdrT spqrChainT spqrDirT spqrEpochLinkT spqrParamsT spqrPrevEntryT
  spqrStatePartsT spqrVnT)
open SessionPrim (SessOp)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhBaseMirrorE bhE2EMirrorE drvBase drvConsumedOpks
  drvCorrPrins drvRevSpks kqAsAcceptOPK? kqAsCorruptIK? kqAsGenOPK? kqAsGenSPK? kqAsInitPrin?
  kqAsInitiateNoOPK? kqAsInitiateOPK? kqAsRevealSpkSk? kqInitSend? kqR1 kqR2 kqR3 kqR4 kqR5 kqR6
  kqR7 kqR8 kqR9 kqR10 kqR11 kqR12 krAsAcceptFreshResp? krAsBundleResp? krAsCorrResp?
  krAsDrKeyResp? krAsHdrResp? krAsInitPrinResp? krAsPkResp? krAsSpkSkResp? krR1 krR2 krR3 krR4
  krR5 krR6 krR7 krR8 krR9 mbBundles mbOpks mbPrins mbSends optSumLeft? optSumRight? optZipE
  sumLeft? sumRight?)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy liftE2ECoinComp liftE2EOp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter renaming liftE2EExpr → liftDrE
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT atomicSmRT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE drvTy
  finishStartSpkHaltedClampedE liftE2EExpr liftLet1E liftPureOp mirrorClampedBodyE mirrorClampedE
  sessHTy snocAtomicE)
open Computational.Proofs.E2E.Dsl.KindRedHalted (kindHandleHalted kindStartStepHaltedC
  mkAtomicRevealSpkSkE mkAtomicTestSessionE)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (HaltedLocalSmKindStepInst
  mkKindSubprogramsHaltedClamped)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eMirrorBaseTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bndPqB bndSpkB eCaseOpt eLet isSomeE optMapE
  orE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes renaming v → pV
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (clearLinkSendNext clearLinkSendNextExpr
  clearSendPrefixV eval_linksClearSendPrefixExpr eval_listDropExpr eval_listGetExpr
  eval_listSetExpr linksClearSendPrefixExpr listDropExpr listGetExpr listSetExpr
  spqrAddEpochOptComp spqrBraidRecvC spqrBraidSendC spqrChainAddEpochC spqrChainFromVnC
  spqrChainNextKeyC spqrChainSendKeyComp spqrEpochIdxExpr spqrNegotiateInitC spqrResolveChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrChainRecvKeyComp spqrDirKeyComp
  spqrDirKeyFwdComp spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrListRevExpr
  spqrPrevGcExpr spqrPrevGcFuelExpr spqrPrevGetExpr spqrPrevGetFuelExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp spqrRecvGreaterComp
  spqrRecvPrepStateComp spqrRecvV1BodyComp spqrRunRecvChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftEnv liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork exprWork_le_add exprWork_le_cost_on
  foldrX foldrX_le_mul loopX_le_mul)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE liftIface qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
  (AutoExprOKRel absValOfShp sat_absValOfShp_of_natRange shpBaseAbs)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW numRegs
  opFitsK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra_le_min)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
  (compKindAnsPred compKindQueryCode compKindQueryCode_XQ_static_le e2eOpCod_adm
  e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits e2eOpSer_stk_le
  flatTimeConst_le_B isDynAnsE2EOp isNonHmacSessOp isPow8E2EOp layKB layK_sLay_le
  noTblConstB noTblSer_bits sessOpTagBits_len_le shortAnsAt_kindWire_iff)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore
  (KEOK.mono KEOK.struct SpqrQryOK SpqrRecvKCOKStmt bLen drIe drOO isStruct
  isStruct_noOps liftDrC spqrAOp spqrAOp_tabled spqrKTag spqrRecvAddA
  spqrRecvBudget spqrRecvConstK spqrRecvCrkA spqrRecvGlueK spqrRecvJoinK
  spqrRecvPrepA spqrRecvResA spqrRecvSlope)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
  (KCOK.bind KCOK.conseq KCOK.iter_pure KCOK.ret KEOK.conseq
  KEOK.spqrParsePreamble KEOK.spqrStateJoin KEOK.spqrStateSplit
  lowerKindC_renameM lowerKindE_renameM spqrChainT_io_le_layEnc)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (CSuppNF CSuppNF.sample
  KESuppNF KSuppNF KSuppNF.and KSuppNF.bind KSuppNF.caseOpt_nq KSuppNF.caseOpt_pure
  KSuppNF.caseSum_pure KSuppNF.conseq KSuppNF.ite_nq KSuppNF.ite_pure KSuppNF.query_pure
  KSuppNF.ret_pure kSuppNF_iff_cSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp
  (lowerKindE_some_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
  (baseCap codecShp sat_keyIndQ_of_encode_le sat_keyIndR_of_encode_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem
  (KindAnsSemSm KindReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
  (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK KindOK.query
  KindOK.ret compKindAnsPred_sat_op compKindAnsPred_valFitsW compOps_isPure_liftE_kind
  compUnInl_renameM inlR_renameM lowerKindC_sample_pure lowerKindE_pure lowerKindE_tabledOp
  pureifyComp pureifyComp_eq_of_eq pureifyExpr pureifyExpr_eval rkPureOpW rkPureOpW_le_1600
  rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.letE KEOK.pair KEOK.pure KEOK.tabledOp KindReach compKindQueryCode17 ghostSnapWFW_mono
  isPureE2EOp_of_qFree kindDrvShp kindOK_ret_unpack kindSessHShp_le kindUniformShp xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos tblPostOps_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compUnInl
  exprOps_exprUnInl exprUnInl)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserOpt nserPrefixed nserProd
  nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatTimeConst prefixedFlatSer
  prefixedFlatSer_bits regQ_ge13 sessDomSer sessDomTy sessDom_noTbl sessDom_tyFlat sessOpFlat
  sessOpTagBits tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons
  exprFitsW_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks
  (spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  ofCapAndNat sessPureHooks sessPureHooks_sound)

abbrev KATy (ℓ : ℕ) (Pt : Type) := Ty (atomicSig ℓ Pt)
abbrev KACtx (ℓ : ℕ) (Pt : Type) := List (Ty (atomicSig ℓ Pt))
abbrev KETy (ℓ : ℕ) := Ty (e2eSig ℓ)
abbrev KECtx (ℓ : ℕ) := List (Ty (e2eSig ℓ))
abbrev KAOp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
abbrev KEOp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
abbrev AExpr (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  Expr (KAOp ℓ MP)
abbrev KindQC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :=
  QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))
abbrev KindQDom (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :=
  ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop
abbrev kIface (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :=
  compKindIface S ℓ Pt MP w (hwPos hWin)
abbrev kBij (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :=
  compKindBij S ℓ Pt MP w (hwPos hWin)
abbrev kQC17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :=
  compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
abbrev kTgt (S : Setup) (ℓ : ℕ) (Pt : Type) := e2eKeyIndTargetIface S ℓ Pt
abbrev kQT (S : Setup) (ℓ : ℕ) (Pt : Type) := keyIndQT (ℓ := ℓ) (Pt := Pt) S
abbrev kRT (ℓ : ℕ) (Pt : Type) := keyIndRT (ℓ := ℓ) (Pt := Pt)
abbrev kRaw (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) :=
  modelRawTbl ℓ Pt (keyIndSpec S) MP
abbrev qDec {S : Setup} {ℓ : ℕ} {Pt : Type} := keyIndQdec (S := S) (ℓ := ℓ) (Pt := Pt)
abbrev rDec {ℓ : ℕ} {Pt : Type} := keyIndRdec (ℓ := ℓ) (Pt := Pt)
local notation "bEnc" => BitCodec.encode

/-! ## §1. `AutoAbsIntV2` Engine for `HaltedKind` -/

section V2Engine
/-- Base-sort abstract domain for `atomicSig ℓ Pt` mirroring `NatRange.Shp`. -/
abbrev kindBaseAbs (ℓ : ℕ) (Pt : Type) [BitCodec Pt] : BaseAbs (atomicSig ℓ Pt) (aEnc ℓ Pt) :=
  shpBaseAbs (atomicSig ℓ Pt) (aEnc ℓ Pt)

/-- Project an `AbsVal (shpBaseAbs S enc) t` back to `NatRange.Shp t`. -/
@[expose] def shpOfAbsVal {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} :
    (t : Ty S) → AbsVal (shpBaseAbs S enc) t → Shp t
  | .base _, s => s
  | .unit, _ | .bool, _ => ()
  | .nat, a => a.cap
  | .opt t, a => shpOfAbsVal t a.2
  | .prod t u, a => (shpOfAbsVal t a.1, shpOfAbsVal u a.2)
  | .sum t u, a => (shpOfAbsVal t a.2.1, shpOfAbsVal u a.2.2)
  | .list t, a => (a.1, shpOfAbsVal t a.2)
  | .tbl t, a => shpOfAbsVal t a

theorem natRange_of_absVal_sat {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} (w : ℕ) :
    ∀ (t : Ty S) (a : AbsVal (shpBaseAbs S enc) t) (v : t.denote),
      t.NoTbl → AbsVal.Sat (shpBaseAbs S enc) w t a v →
      Sat enc t (shpOfAbsVal t a) v
  | .base _, _, _, _, h => h
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .opt _, _, none, _, _ => trivial
  | .nat, _, _, _, h => h
  | .opt t, (tag, a), some x, ht, h => by
      cases tag with
      | bot | none => exact h.elim
      | some | any => exact natRange_of_absVal_sat w t a x ht h
  | .prod t u, a, v, ht, h => ⟨natRange_of_absVal_sat w t a.1 v.1 ht.1 h.1,
       natRange_of_absVal_sat w u a.2 v.2 ht.2 h.2⟩
  | .sum t _, (tag, a, _), .inl x, ht, h => by
      cases tag with
      | bot | inr => exact h.elim
      | inl | any => exact natRange_of_absVal_sat w t a x ht.1 h
  | .sum _ u, (tag, _, b), .inr y, ht, h => by
      cases tag with
      | bot | inl => exact h.elim
      | inr | any => exact natRange_of_absVal_sat w u b y ht.2 h
  | .list t, a, _, ht, h => ⟨h.1, fun x hx => natRange_of_absVal_sat w t a.2 x ht (h.2 x hx)⟩
  | .tbl _, _, _, ht, _ => nomatch ht

private theorem atomicPureOp_dom_noTbl (ℓ : ℕ) (Pt : Type) (o : AtomicPureOp) :
    ((atomicPureOps ℓ Pt).dom o).NoTbl := by
  cases o <;> trivial

/-- Sharp per-op I/O word bound overriding `sessPureHooks.opIo`. -/
@[expose] def kindPureOpIo (ℓ : ℕ) (Pt : Type) [BitCodec Pt] : (o : AtomicPureOp) →
      AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → ℕ
  | .finEq n, _ => 2 * (bits n / 256) + 4
  | .finVal n, _ => 2 * (bits n / 256) + 2
  | .pu32Eq, _ => 4
  | .pu32OfNat, a => bits a.cap / 256 + 2
  | .pu32ToNat, _ => 2
  | .pbytesEq _ _, a | .bytesEq _ _, a => a.1.2 / 288 + a.2.2 / 288 + 6
  | o, a => (sessPureHooks ℓ Pt).opIo o (shpOfAbsVal _ a)

private theorem bytes_io_le_div288 {n m : ℕ} (h : 9 * n + 1 ≤ m) :
    (n + 31) / 32 + 1 ≤ m / 288 + 2 := by
  have h1 : 9 * (n + 31) ≤ m + 287 := by omega
  have h2 := Nat.div_le_div_right (c := 288) h1
  rw [show (288 : ℕ) = 9 * 32 from rfl, Nat.mul_div_mul_left _ _ (by decide)] at h2
  omega

private theorem kindPureOpIo_sound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) (o : AtomicPureOp)
    (a : AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o))
    (x : ((atomicPureOps ℓ Pt).dom o).denote)
    (hsat : AbsVal.Sat (kindBaseAbs ℓ Pt) w ((atomicPureOps ℓ Pt).dom o) a x) :
    (atomicPureOps ℓ Pt).ioW o x ≤ kindPureOpIo ℓ Pt o a := by
  cases o with
  | finEq n =>
    rcases x with ⟨x₁, x₂⟩
    have := _root_.ReductionDsl.bits_mono (Nat.le_of_lt x₁.isLt)
    have := _root_.ReductionDsl.bits_mono (Nat.le_of_lt x₂.isLt)
    change 1 + (bits x₁.val / 256 + 1) + (bits x₂.val / 256 + 1) + 1 ≤ 2 * (bits n / 256) + 4
    omega
  | finVal n =>
    have := _root_.ReductionDsl.bits_mono (Nat.le_of_lt x.isLt)
    change (bits x.val / 256 + 1) + (bits x.val / 256 + 1) ≤ 2 * (bits n / 256) + 2
    omega
  | pu32Eq => exact le_rfl
  | pu32OfNat =>
    have := _root_.ReductionDsl.bits_mono hsat
    change (bits x / 256 + 1) + 1 ≤ bits a.cap / 256 + 2; omega
  | pu32ToNat =>
    have h1 := _root_.ReductionDsl.bits_mono (Nat.le_of_lt x.toNat_lt)
    have h32 : bits (2 ^ 32) = 33 := by decide
    change 1 + (bits x.toNat / 256 + 1) ≤ 2; omega
  | pbytesEq _ _ | bytesEq _ _ =>
    rcases x with ⟨x₁, x₂⟩
    have h1 : 9 * x₁.length + 1 ≤ a.1.2 := by first | exact aEnc_pbytes_length ℓ Pt _ x₁ ▸ hsat.1.2 | exact aEnc_bytes_length ℓ Pt _ x₁ ▸ hsat.1.2
    have h2 : 9 * x₂.length + 1 ≤ a.2.2 := by first | exact aEnc_pbytes_length ℓ Pt _ x₂ ▸ hsat.2.2 | exact aEnc_bytes_length ℓ Pt _ x₂ ▸ hsat.2.2
    have := bytes_io_le_div288 h1; have := bytes_io_le_div288 h2
    change 1 + ((x₁.length + 31) / 32 + 1) + ((x₂.length + 31) / 32 + 1) + 1 ≤
      a.1.2 / 288 + a.2.2 / 288 + 6; omega
  | _ =>
    exact (sessPureHooks_sound ℓ Pt hPt _ (shpOfAbsVal _ a) x
      (natRange_of_absVal_sat w _ a x (atomicPureOp_dom_noTbl ℓ Pt _) hsat)).2

/-- Sharp per-op work bound for `rkPureOpW`. -/
@[expose] def kindPureOpWork (ℓ : ℕ) (Pt : Type) [BitCodec Pt] : (o : AtomicPureOp) →
      AbsVal (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).dom o) → ℕ
  | .bytesEq _ _, a | .pbytesEq _ _, a => 35 + 13 * (min a.1.2 a.2.2 / 64)
  | o, a => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * kindPureOpIo ℓ Pt o a

/-- Zero-excess cost-gated operator weight: `rkPureOpW o x - C * cost o`. -/
@[expose] def costGateOpW (ℓ w C : ℕ) (Pt : Type) [BitCodec Pt] :
    (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ :=
  fun o x => rkPureOpW ℓ Pt w o x - C * (atomicPureOps ℓ Pt).cost o

/-- `AutoAbsIntV2` hooks certifying `rkPureOpW o x ≤ C * cost o`. -/
@[expose] def kindPureCostHooks (ℓ C : ℕ) (Pt : Type) [BitCodec Pt] :
    OpAbsHooks (atomicPureOps ℓ Pt) (kindBaseAbs ℓ Pt) where
  opVal o a := absValOfShp _ ((sessPureHooks ℓ Pt).opShp o (shpOfAbsVal _ a))
  opIo o a := kindPureOpIo ℓ Pt o a
  opWork _ _ := 0
  opCond o a := kindPureOpWork ℓ Pt o a ≤ C * (atomicPureOps ℓ Pt).cost o

theorem kindPureCostHooks_sound (ℓ w C : ℕ) (Pt : Type) [BitCodec Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) :
    (kindPureCostHooks ℓ C Pt).Sound w (costGateOpW ℓ w C Pt) := by
  intro o a x _ hsat hcond
  have hsx := natRange_of_absVal_sat w _ a x (atomicPureOp_dom_noTbl ℓ Pt o) hsat
  have hio := kindPureOpIo_sound ℓ w Pt hPt o a x hsat
  refine ⟨sat_absValOfShp_of_natRange w _ _ _
    (sessPureHooks_sound ℓ Pt hPt o (shpOfAbsVal _ a) x hsx).1, hio, ?_⟩
  have hw : rkPureOpW ℓ Pt w o x ≤ kindPureOpWork ℓ Pt o a := by
    cases o with
    | bytesEq _ _ | pbytesEq _ _ =>
      rcases x with ⟨x₁, x₂⟩
      have hdiv : min (bEnc x₁).length (bEnc x₂).length / w ≤ min a.1.2 a.2.2 / 64 :=
        (Nat.div_le_div_right (min_le_min hsat.1.2 hsat.2.2)).trans
          (Nat.div_le_div_left hWin.1 (by decide))
      have hb := blobEqExtra_le_min w (bEnc x₁).length (bEnc x₂).length
      dsimp only [rkPureOpW, kindPureOpWork]; omega
    | _ =>
      dsimp only [rkPureOpW, compSz, kindPureOpWork]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 1600 hio) _
  exact (Nat.sub_eq_zero_of_le (hw.trans hcond)).le

private theorem exprOps_true {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) : Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps (fun _ => True) e := by
  induction e <;> simp [Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps, *]

/-- If `exprWork (fun o x => opX o x - C * O.cost o) e ρ ≤ 0`, then
`exprWork opX e ρ ≤ C * e.cost`. -/
theorem exprWork_le_mul_cost_of_sub_zero {S₀ : Sig} {O : Ops S₀}
    {opX : (o : O.Op) → (O.dom o).denote → ℕ} {C : ℕ}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ)
    (h0 : exprWork (fun o x => opX o x - C * O.cost o) e ρ ≤ 0) :
    exprWork opX e ρ ≤ C * e.cost := by
  have h1 := exprWork_le_add (P := fun _ => True) (f := opX)
    (f₁ := fun o x => opX o x - C * O.cost o) (f₂ := fun o _ => C * O.cost o)
    (fun _ _ _ => by omega) e (exprOps_true e) ρ
  have h2 := exprWork_le_cost_on (P := fun _ => True)
    (opX := fun o _ => C * O.cost o) (cOp := C) (fun _ _ _ => le_rfl)
    e (exprOps_true e) ρ
  omega

section AutoToKEOK
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {qc : KindQC S ℓ w Pt MP hWin}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "AE" => AExpr ℓ MP
local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom

local notation "aE" => aEnc ℓ Pt
local notation "kBA" => kindBaseAbs ℓ Pt

/-- Lift a `costGateOpW`-certified `AutoExprOKRel` to `KEOK` at budget `C * e.cost`. -/
theorem keok_of_costGate {C : ℕ} {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt} {ε : AbsEnv kBA Γ}
    {R : Env Γ → Prop} (e : AE Γ t) (hp : ExprOps IsPureE2EOp e)
    {U : AbsVal kBA t} {Post : Env Γ → t.denote → Prop}
    (h : AutoExprOKRel w aE kBA (costGateOpW ℓ w C Pt) ε R (pureifyExpr e hp) U Post 0)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hP : ∀ ρ, P ρ → EnvFitsW w aE ρ → AbsEnv.Sat kBA w ε ρ ∧ R ρ)
    (hQ : ∀ ρ, P ρ → EnvFitsW w aE ρ → AbsVal.Sat kBA w t U (e.eval ρ) → Post ρ (e.eval ρ) →
      Q ρ (e.eval ρ)) (hB : C * e.cost ≤ B) : KE P e Q B := by
  refine KEOK.pure e hp (fun ρ hp0 hρ => (h ρ hρ (hP ρ hp0 hρ).1 (hP ρ hp0 hρ).2).1)
    (fun ρ hp0 hρ => by
      obtain ⟨_, hout, hpost, _⟩ := h ρ hρ (hP ρ hp0 hρ).1 (hP ρ hp0 hρ).2
      rw [pureifyExpr_eval] at hout hpost; exact hQ ρ hp0 hρ hout hpost)
    (fun ρ hp0 hρ => by
      have hle := exprWork_le_mul_cost_of_sub_zero (pureifyExpr e hp) ρ
        (h ρ hρ (hP ρ hp0 hρ).1 (hP ρ hp0 hρ).2).2.2.2
      have hc : (pureifyExpr e hp).cost = e.cost := by
        simp only [pureifyExpr, PureifyOps.exprUnInl_cost]
      rw [hc] at hle; exact hle.trans hB)

/-- Lift an `AutoExprOKRel` certificate on `pureifyExpr e hp` into `KEOK`. -/
theorem keok_of_autoExprOKRel {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt} {ε : AbsEnv kBA Γ}
    {R : Env Γ → Prop} (e : AE Γ t) (hp : ExprOps IsPureE2EOp e)
    {U : AbsVal kBA t} {Post : Env Γ → t.denote → Prop} {B : ℕ}
    (h : AutoExprOKRel w aE kBA (rkPureOpW ℓ Pt w) ε R (pureifyExpr e hp) U Post B)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} (hP : ∀ ρ, P ρ → AbsEnv.Sat kBA w ε ρ ∧ R ρ)
    (hQ : ∀ ρ y, P ρ → AbsVal.Sat kBA w t U y → Post ρ y → Q ρ y) : KE P e Q B :=
  KEOK.pure e hp (fun ρ hp0 hF => (h ρ hF (hP ρ hp0).1 (hP ρ hp0).2).1) (fun ρ hp0 hF => by
      have hr := h ρ hF (hP ρ hp0).1 (hP ρ hp0).2
      rw [pureifyExpr_eval e hp ρ] at hr; exact hQ ρ _ hp0 hr.2.1 hr.2.2.1)
    (fun ρ hp0 hF => (h ρ hF (hP ρ hp0).1 (hP ρ hp0).2).2.2.2)
end AutoToKEOK
end V2Engine

/-! ## §2. Core Arithmetic, `layEnc`, `XQ17`, `renameM`, `liftEnv`, & `tightShp` -/

section CoreUtils
theorem fits_of_lt64 {w n : ℕ} (hWin : RAMWordWindow w) (hn : n < 2 ^ 64) : Fits w n :=
  Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hWin.1)

theorem fits_opFitsK_of_le40 {w X : ℕ} (hWin : RAMWordWindow w)
    (hX : X ≤ 2 ^ 40) : Fits w (opFitsK * w * (X + 1)) :=
  fits_of_lt64 hWin (Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ hWin.2) (Nat.succ_le_succ hX)) (by norm_num [opFitsK]))

theorem bits_le_of_le_pow {n k : ℕ} (h : n ≤ 2 ^ k) : bits n ≤ k + 1 := by
  unfold bits
  have := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by norm_num)] at this; omega

section LayEnc
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem layEnc_bool (b : Bool) : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt .bool trivial) b).length = 1 := by
  simp only [sLay, layEnc, List.length_singleton]

theorem layEnc_base (b : (atomicSig ℓ Pt).Base)
    (hb : (Ty.base (S := atomicSig ℓ Pt) b).NoTbl) (v : (atomicSig ℓ Pt).den b) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.base b) hb) v).length = (aEnc ℓ Pt b v).length := by
  simp only [sLay, layEnc]

theorem layEnc_opt_none {t : KATy ℓ Pt} (ht : (Ty.opt t).NoTbl) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) ht) none).length = 1 := by
  simp only [sLay, layEnc, List.length_singleton]

theorem layEnc_opt_some {t : KATy ℓ Pt} (htO : (Ty.opt t).NoTbl) (ht : t.NoTbl) (a : t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) htO) (some a)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length := by
  have : htO = ht := Subsingleton.elim _ _; subst this; simp only [sLay, layEnc, List.length_cons]; omega

theorem layEnc_prod {t u : KATy ℓ Pt} (hp : (Ty.prod t u).NoTbl)
    (ht : t.NoTbl) (hu : u.NoTbl) (a : t.denote) (b : u.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod t u) hp) (a, b)).length =
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length +
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt u hu) b).length := by
  simp only [sLay, layEnc, List.length_append]
end LayEnc

/-- Flat type without `.nat` leaves (so `flatSer` time has slope `24`). -/
@[expose] def tyFlatNoNat {S₀ : Sig} : Ty S₀ → Bool
  | .unit | .bool | .base _ => true
  | .nat | .list _ | .tbl _ => false
  | .opt t => tyFlatNoNat t
  | .prod t u | .sum t u => tyFlatNoNat t && tyFlatNoNat u

theorem flatSer_noNat_time_le {S₀ : Sig} [_root_.ReductionDsl.SigCodec S₀]
    {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (h : tyFlat t = true) (_ : tyFlatNoNat t = true) (π : List Bool) (v : t.denote),
      (flatSer (w := w) h13 t h π).time v ≤
        24 * ((flatSer (w := w) h13 t h π).bits v).length + flatTimeConst t π
  | .base _, _, _, _, _ => by simp only [flatSer, nserBase, flatTimeConst]; omega
  | .unit, _, _, _, _ => by
      simp only [flatSer, nserUnit, flatTimeConst, List.length_nil]; omega
  | .bool, _, _, _, _ => by
      simp only [flatSer, nserBool, flatTimeConst, List.length_singleton]; omega
  | .nat, _, hnn, _, _ | .list _, _, hnn, _, _ | .tbl _, _, hnn, _, _ =>
      Bool.noConfusion hnn
  | .opt _, _, _, _, none => by
      simp only [flatSer, nserOpt, flatTimeConst, List.length_singleton]; omega
  | .opt t, h, hnn, π, some a => by
      have ih := flatSer_noNat_time_le (w := w) h13 t h hnn (π ++ [false]) a
      simp only [flatSer, nserOpt, flatTimeConst, List.length_cons]; omega
  | .prod t u, h, hnn, π, v => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hnt, hnu⟩ := Bool.and_eq_true_iff.1 hnn
      have ih1 := flatSer_noNat_time_le (w := w) h13 t ht hnt (π ++ [false]) v.1
      have ih2 := flatSer_noNat_time_le (w := w) h13 u hu hnu (π ++ [true]) v.2
      simp only [flatSer, nserProd, flatTimeConst, List.length_append]; omega
  | .sum t u, h, hnn, π, .inl a => by
      have ih := flatSer_noNat_time_le (w := w) h13 t (Bool.and_eq_true_iff.1 h).1
        (Bool.and_eq_true_iff.1 hnn).1 (π ++ [true]) a
      have := Nat.le_max_left (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega
  | .sum t u, h, hnn, π, .inr b => by
      have ih := flatSer_noNat_time_le (w := w) h13 u (Bool.and_eq_true_iff.1 h).2
        (Bool.and_eq_true_iff.1 hnn).2 (π ++ [true]) b
      have := Nat.le_max_right (flatTimeConst t (π ++ [true])) (flatTimeConst u (π ++ [true]))
      simp only [flatSer, nserSum, flatTimeConst, List.length_cons]; omega

theorem sessDomSer_noNat_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : SessOp)
    (ho : sessOpFlat o = true) (hnh : isNonHmacSessOp o = true)
    (hnn : tyFlatNoNat (sessDomTy ℓ Pt o) = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).time x ≤
      24 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x).length + 900 := by
  have ht := flatSer_noNat_time_le (w := w) h13 (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho) hnn [] x
  have hc1 := flatTimeConst_le_B (sessDomTy ℓ Pt o) []
  have hc2 : noTblConstB (sessDomTy ℓ Pt o) 0 ≤ 900 := by
    rcases o with os | og | osp | _ | _ | oc | _
    · cases os <;> first | exact Bool.noConfusion hnh |
        (dsimp only [sessDomTy, AtomicSymOp.dom, PB, B, PK, PtT, PU32, U32, U64,
          BV128, BV256, BV512, PlainT, signalHdrT, noTblConstB]; omega)
    · cases og <;> (dsimp only [sessDomTy, AtomicGroupOp.dom, PB, B, PK, PtT,
        PU32, U32, U64, BV128, BV256, BV512, PlainT, noTblConstB]; omega)
    · cases osp <;> first | exact Bool.noConfusion ho |
        (dsimp only [sessDomTy, AtomicSpqrKemOp.dom, PB, B, PK, PtT, PU32, U8,
          U32, U64, BV128, BV256, BV512, PlainT, spqrParamsT, spqrVnT, spqrDirT,
          spqrPrevEntryT, spqrEpochLinkT, spqrChainT, noTblConstB]; omega)
    · dsimp only [sessDomTy, PtT, noTblConstB]; omega
    · dsimp only [sessDomTy, PK, noTblConstB]; omega
    · cases oc <;> dsimp only [sessDomTy, PK, B, noTblConstB] <;> omega
    · dsimp only [sessDomTy, noTblConstB]; omega
  simp only [sessDomSer, prefixedFlatSer, nserPrefixed, List.length_append,
    List.length_nil] at hc1 ⊢
  omega

theorem xq17_static_t24_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (o : (KAOp ℓ MP).Op)
    (ho : (kRaw S ℓ Pt MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true) (hpowF : isPow8E2EOp o = false)
    (hRawStat : ∀ n, e2eOpRawExt ℓ o n = e2eOpRawExt ℓ o 0)
    (x : ((kIface S ℓ w Pt MP hWin).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (ht24 : (e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.time x ≤
      24 * ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh).2.bits
        x).length + 900)
    (Kl : ℕ)
    (hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
            (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))).cod (.inl (.inl ⟨o, ho⟩)))
            (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) ≤ Kl) :
    (kQC17 S ℓ w Pt MP hWin).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
      54 * (bEnc ((kBij S ℓ w Pt MP hWin).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
        2 * e2eOpRawExt ℓ o 0 + (Kl + 1) * (e2eOpGuardCap ℓ o + 1) + 10 * w + 5500 := by
  let Bij := kBij S ℓ w Pt MP hWin
  let g0 : (kIface S ℓ w Pt MP hWin).Tag := .inl (.inl ⟨o, ho⟩)
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w o ho hnh x)
  rw [hb] at ht24
  have hst := e2eOpSer_stk_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w o ho hnh
  have hmul := Nat.mul_le_mul_right (e2eOpGuardCap ℓ o + 1) (Nat.add_le_add_right hk 1)
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
      (.inl (.inl ⟨o, ho⟩)) x + 6 ≤
    54 * (bEnc (Bij.toQ g0 x)).length + _ + _ + 10 * w + 5500
  simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true,
    ↓reduceIte, hRawStat]
  unfold ndesTD
  dsimp only [Bij, kBij, compKindBij, g0] at ht24 hst hmul ⊢
  omega

theorem exprOps_mono {S₀ : Sig} {O : Ops S₀} {P₁ P₂ : O.Op → Prop}
    (hP : ∀ o, P₁ o → P₂ o) {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
    (h : ExprOps P₁ e) : ExprOps P₂ e :=
  ExprOps.mono hP e h

private theorem exprOps_castExprTy {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    ExprOps P (castExprTy h e) ↔ ExprOps P e := by cases h; exact Iff.rfl

theorem exprOps_liftE2EExpr_pure {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (Q : AtomicPureOp → Prop) {Γ : KECtx ℓ} {t : KETy ℓ} (e : Expr (e2eOps ℓ P C K decT encT) Γ t)
    (h : ExprOps (fun o => Sum.elim (fun p => Q (liftPureOp p)) (fun _ => False) o) e) :
    ExprOps (Sum.elim (Sum.elim Q (fun _ => False)) (fun _ => False))
      (liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | op o _ ih =>
    rcases o with p | _
    · exact (exprOps_castExprTy _ _).2 ⟨h.1, (exprOps_castExprTy _ _).2 (ih h.2)⟩
    · exact h.1.elim
  | _ => simp only [liftE2EExpr, ExprOps] at h ⊢; try tauto

theorem exprOps_pureifyExpr_of {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (Q : AtomicPureOp → Prop) {Γ : KACtx ℓ Pt}
    {t : KATy ℓ Pt} (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (hp : ExprOps IsPureE2EOp e)
    (h : ExprOps (Sum.elim (Sum.elim Q (fun _ => False)) (fun _ => False)) e) :
    ExprOps Q (pureifyExpr e hp) :=
  exprOps_exprUnInl _ _ (exprOps_exprUnInl (P := Sum.elim Q (fun _ => False)) e _ h)

/-- Type-cast inverse of `liftVal`. -/
@[expose] def unliftVal {ℓ : ℕ} {Pt : Type} {t : KETy ℓ}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

theorem liftVal_unliftVal {ℓ : ℕ} {Pt : Type} {t : KETy ℓ}
    (y : (liftTy (Pt := Pt) t).denote) : liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

theorem exists_liftEnv {ℓ : ℕ} {Pt : Type} : ∀ {Γ : KECtx ℓ} (ρ : Env (liftCtx (Pt := Pt) Γ)),
      ∃ ρ0 : Env Γ, liftEnv ρ0 = ρ
  | [], .nil => ⟨.nil, rfl⟩
  | _ :: _, .cons x ρ => by
      obtain ⟨ρ0, h⟩ := exists_liftEnv ρ
      refine ⟨.cons (unliftVal x) ρ0, ?_⟩
      show Env.cons (liftVal (unliftVal x)) (liftEnv ρ0) = .cons x ρ
      rw [h, liftVal_unliftVal]

/-- Tighten `.pbytes w` block count from encoding cap `s.2`. -/
@[expose] def tightB : AtomicSort → ℕ × ℕ → ℕ × ℕ
  | .pbytes w, s => (s.2 / (9 * (w : ℕ)) + 1, s.2)
  | _, s => s

@[expose] def tightShp {ℓ : ℕ} {Pt : Type} : (t : KATy ℓ Pt) → Shp t → Shp t
  | .base b, s => tightB b s
  | .unit, s | .bool, s | .nat, s => s
  | .opt t, s => tightShp t s
  | .prod t u, s | .sum t u, s => (tightShp t s.1, tightShp u s.2)
  | .list t, s => (s.1, tightShp t s.2)
  | .tbl t, s => tightShp t s

theorem sat_tightB {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (b : AtomicSort) (s : ℕ × ℕ)
    (v : (atomicSig ℓ Pt).den b) (h : Sat (aEnc ℓ Pt) (.base b) s v) :
    Sat (aEnc ℓ Pt) (.base b) (tightB b s) v := by
  cases b with
  | pbytes w =>
    obtain ⟨_, h2⟩ := h; refine ⟨?_, h2⟩
    have hl := aEnc_pbytes_length ℓ Pt w v
    change (aEnc ℓ Pt (.pbytes w) v).length ≤ s.2 at h2; rw [hl] at h2
    have e1 : (List.length (α := UInt8) v + (w : ℕ) - 1) / (w : ℕ) ≤
        (List.length (α := UInt8) v + (w : ℕ)) / (w : ℕ) :=
      Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ w.pos] at e1
    have e2 : List.length (α := UInt8) v / (w : ℕ) ≤ (s.2 / 9) / (w : ℕ) :=
      Nat.div_le_div_right (by omega)
    rw [Nat.div_div_eq_div_mul] at e2
    change (List.length (α := UInt8) v + (w : ℕ) - 1) / (w : ℕ) ≤ s.2 / (9 * (w : ℕ)) + 1
    omega
  | _ => exact h

theorem sat_tightShp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : KATy ℓ Pt) (s : Shp t) (v : t.denote),
      Sat (aEnc ℓ Pt) t s v → Sat (aEnc ℓ Pt) t (tightShp t s) v
  | .base b, s, v, h => sat_tightB b s v h
  | .unit, _, _, h | .bool, _, _, h | .nat, _, _, h => h
  | .opt _, _, none, _ => trivial
  | .opt t, s, some a, h => sat_tightShp t s a h
  | .prod t u, s, v, h => ⟨sat_tightShp t s.1 v.1 h.1, sat_tightShp u s.2 v.2 h.2⟩
  | .sum t _, s, .inl a, h => sat_tightShp t s.1 a h
  | .sum _ u, s, .inr a, h => sat_tightShp u s.2 a h
  | .list t, s, _, h => ⟨h.1, fun x hx => sat_tightShp t s.2 x (h.2 x hx)⟩
  | .tbl t, s, m, h => fun i => by
      simp only [tightShp]; exact sat_tightShp t s (m i) (h i)
end CoreUtils

/-! ## §3. `KSuppNF` Extensions -/

section KSuppKind
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

local notation "KO" => KAOp ℓ MP
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
local notation "KS" => KSuppNF S ℓ MP w hw
local notation "KES" => KESuppNF S ℓ MP w hw

theorem KSuppNF.sample_pure {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : KACtx ℓ Pt} {P : Env Γ → Prop} (s : (KI).smp.Samp)
    (e : Expr KO Γ ((KI).smp.sDom s)) (he : ExprOps IsPureE2EOp e)
    {R : Env Γ → ((KI).smp.sTy s).denote → Prop} (h : ∀ ρ, P ρ →
      ∀ y ∈ support ((compKindIface S ℓ Pt MP w hw).smp.samp s (e.eval ρ)), R ρ y) :
    KS A P (.sample s e) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_sample_pure S ℓ MP w hw s e he]
  exact CSuppNF.sample _ _ fun ρ hp y hy => h ρ hp y (Eq.mp (congrArg
    (fun z => y ∈ support ((compKindIface S ℓ Pt MP w hw).smp.samp s z))
    (pureifyExpr_eval e he ρ)) hy)

theorem KSuppNF.ite_gen {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt} {P : Env Γ → Prop}
    (b : Expr KO Γ .bool) {c d : Comp KO KI Γ t} {R : Env Γ → t.denote → Prop}
    (hc : KS A P c R) (hd : KS A P d R) : KS A P (.ite b c d) R := by
  cases hq : qFree (kRaw S ℓ Pt MP) b
  · exact KSuppNF.ite_nq b hq (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
      (hc.conseq (fun _ h => h.1) fun _ _ _ h => h)
      (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)
  · exact KSuppNF.ite_pure b (isPureE2EOp_of_qFree (keyIndSpec S) MP b hq)
      (hc.conseq (fun _ h => h.1) fun _ _ _ h => h)
      (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem KSuppNF.caseOpt_gen {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : KACtx ℓ Pt} {a t : KATy ℓ Pt} {P : Env Γ → Prop}
    (e : Expr KO Γ (.opt a)) {n : Comp KO KI Γ t} {s : Comp KO KI (a :: Γ) t}
    {R : Env Γ → t.denote → Prop} (hn : KS A P n R)
    (hs : KS A (fun ρ' => P (envTl ρ')) s (fun ρ' y => R (envTl ρ') y)) :
    KS A P (.caseOpt e n s) R := by
  cases hq : qFree (kRaw S ℓ Pt MP) e
  · exact KSuppNF.caseOpt_nq e hq (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
      (hn.conseq (fun _ h => h.1) fun _ _ _ h => h)
      (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)
  · exact KSuppNF.caseOpt_pure e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)
      (hn.conseq (fun _ h => h.1) fun _ _ _ h => h)
      (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem KESuppNF.renameM_pull {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ Δ : KACtx ℓ Pt} {t : KATy ℓ Pt} {P : Env Γ → Prop} {P' : Env Δ → Prop} {e : Expr KO Γ t}
    {R : Env Γ → t.denote → Prop} {R' : Env Δ → t.denote → Prop}
    (h : KES A P e R) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (hpull : ∀ ρ', P' ρ' → ∃ ρ, P ρ ∧
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ ∀ y, R ρ y → R' ρ' y) :
    KES A P' (e.renameM ξ) R' := by
  change KS A P' ((Comp.ret (I := KI) e).renameM ξ) R'
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_renameM]
  exact CompRegimeKindSupp.CSuppNF.renameM_pull (kSuppNF_iff_cSuppNF.1 h) ξ hpull

theorem KESuppNF.wkTop1 {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {u t : KATy ℓ Pt} {Γ : KACtx ℓ Pt}
    {Q : Env [u] → Prop} {e : Expr KO [u] t} {R : Env [u] → t.denote → Prop} (h : KES A Q e R) :
    KES A (Γ := u :: Γ) (fun ρ => Q (.cons (envHd ρ) .nil)) (Expr.wkTop1 e)
      (fun ρ y => R (.cons (envHd ρ) .nil) y) := by
  refine KESuppNF.renameM_pull h _ fun ρ' hp => ?_
  cases ρ' with
  | cons x _ =>
      refine ⟨.cons x .nil, hp, fun _ v => ?_, fun _ hy => hy⟩
      cases v with | zero => rfl | succ v' => exact nomatch v'

theorem KESuppNF.liftLet1E {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {argTy retTy : KETy ℓ} {Γ : KACtx ℓ Pt}
    {P : Env Γ → Prop} {argE : Expr KO Γ (liftTy (Pt := Pt) argTy)}
    {bodyE : Expr (KEOp ℓ MP) [argTy] retTy}
    {Ra : Env Γ → (liftTy (Pt := Pt) argTy).denote → Prop}
    {Q : Env [liftTy (Pt := Pt) argTy] → Prop}
    {Rb : Env [liftTy (Pt := Pt) argTy] → (liftTy (Pt := Pt) retTy).denote → Prop}
    {R : Env Γ → (liftTy (Pt := Pt) retTy).denote → Prop}
    (ha : KES A P argE Ra) (hb : KES A Q (liftE2EExpr (Pt := Pt) bodyE) Rb)
    (hQ : ∀ ρ x, P ρ → Ra ρ x → Q (.cons x .nil))
    (hR : ∀ ρ x y, P ρ → Ra ρ x → Rb (.cons x .nil) y → R ρ y) :
    KES A P (liftLet1E argE bodyE) R := by
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E]
  refine CompRegimeKindSupp.KESuppNF.letE ha ?_
  refine CompRegimeKindSupp.KESuppNF.conseq (KESuppNF.wkTop1 (Γ := Γ) hb) ?_ ?_
  · intro ρ' hp; cases ρ' with | cons x ρ => exact hQ ρ x hp.1 hp.2
  · intro ρ' y hp hy; cases ρ' with | cons x ρ => exact hR ρ x y hp.1 hp.2 hy

theorem KSuppNF.query_keyInd {Γ : KACtx ℓ Pt} {P : Env Γ → Prop}
    (e : Expr KO Γ ((KI).dom .keyInd)) (he : ExprOps IsPureE2EOp e)
    {R : Env Γ → ((KI).cod .keyInd).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y, (bEnc (keyIndRdec y)).length ≤ cap → R ρ y) :
    KS (compKindAnsPred S ℓ Pt MP w hw cap) P (Comp.query (I := KI) .keyInd e) R :=
  KSuppNF.query_pure .keyInd e he fun ρ hp y hA => by
    dsimp only [compKindAnsPred] at hA
    exact h ρ hp y ((shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA)
end KSuppKind

/-! ## §4. Mirror Certificates -/

section MirrorV2
variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "EO" => e2eOps ℓ P C K decT encT
local notation "LE" => liftE2EExpr (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
local notation "LT" => liftTy (Pt := Pt)

local macro "mir_unfold" : tactic => `(tactic| simp only [mirrorClampedBodyE,
  bhE2EMirrorE, bhBaseMirrorE, kqInitSend?, kqAsInitPrin?, kqAsGenSPK?,
  kqAsGenOPK?, kqAsInitiateOPK?, kqAsInitiateNoOPK?, kqAsAcceptOPK?,
  kqAsCorruptIK?, kqAsRevealSpkSk?, kqR1, kqR2, kqR3, kqR4, kqR5, kqR6, kqR7,
  kqR8, kqR9, kqR10, kqR11, kqR12, krAsInitPrinResp?, krAsPkResp?,
  krAsBundleResp?, krAsHdrResp?, krAsAcceptFreshResp?, krAsDrKeyResp?,
  krAsCorrResp?, krAsSpkSkResp?, krR1, krR2, krR3, krR4, krR5, krR6, krR7,
  krR8, krR9, sumLeft?, sumRight?, optSumLeft?, optSumRight?, optZipE, drvBase,
  drvCorrPrins, drvRevSpks, drvConsumedOpks, mbPrins, mbBundles, mbOpks,
  mbSends, bndSpkB, bndPqB, optMapE, orE, isSomeE, eLet, eCaseOpt, pV, Expr.v0,
  Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftVar])

theorem mirBody_noOps (S : Setup) (b : QueryBudget) :
    ExprOps (fun _ => False) (LE (mirrorClampedBodyE (ℓ := ℓ) S b)) := by
  mir_unfold; simp only [ExprOps, and_self]

theorem mirBody_eval_rest (S : Setup) (b : QueryBudget) :
    ∀ ρ1, ((LE (mirrorClampedBodyE (ℓ := ℓ) S b)).eval ρ1).2.2.2 =
      (ρ1.get .zero).1.2.2.2 := fun _ => by
  simp only [mirrorClampedBodyE, bhE2EMirrorE, eLet, liftE2EExpr, Expr.eval]; rfl

private theorem kindUniformShp_le_k {ℓ : ℕ} {Pt : Type} (s e k₁ k₂ n₁ n₂ : ℕ)
    (hk : k₁ ≤ k₂) (hn : n₁ ≤ n₂) : ∀ (t : KATy ℓ Pt),
      Shp.Le t (kindUniformShp s e k₁ n₁ t) (kindUniformShp s e k₂ n₂ t)
  | .base _ => ⟨le_rfl, le_rfl⟩
  | .unit | .bool => trivial
  | .nat => hn
  | .opt t | .tbl t => kindUniformShp_le_k s e k₁ k₂ n₁ n₂ hk hn t
  | .prod t u | .sum t u => ⟨kindUniformShp_le_k s e k₁ k₂ n₁ n₂ hk hn t,
       kindUniformShp_le_k s e k₁ k₂ n₁ n₂ hk hn u⟩
  | .list t => ⟨hk, kindUniformShp_le_k s e k₁ k₂ n₁ n₂ hk hn t⟩

section MirrorSub
variable [BitCodec Pt] {w : ℕ} {Γ : KECtx ℓ} {a b : KETy ℓ} {ρ : Env (liftCtx (Pt := Pt) Γ)}

local notation "aE" => aEnc ℓ Pt
local notation "SA" => Sat (aEnc ℓ Pt)
local notation "EF" => exprFitsW w (aEnc ℓ Pt)

private theorem sat_sumLeft? {sa : Shp (LT a)} {sb : Shp (LT b)} {e : Expr EO Γ (.sum a b)}
    (h : SA (.sum (LT a) (LT b)) (sa, sb) ((LE e).eval ρ)) : SA (.opt (LT a)) sa ((LE (sumLeft? e)).eval ρ) := by
  dsimp only [sumLeft?, Expr.v0, liftE2EExpr, liftVar, Expr.eval, Env.get]
  cases h1 : (LE e).eval ρ with | inl _ => rw [h1] at h; exact h | inr _ => exact trivial

private theorem sat_sumRight? {sa : Shp (LT a)} {sb : Shp (LT b)} {e : Expr EO Γ (.sum a b)}
    (h : SA (.sum (LT a) (LT b)) (sa, sb) ((LE e).eval ρ)) : SA (.opt (LT b)) sb ((LE (sumRight? e)).eval ρ) := by
  dsimp only [sumRight?, Expr.v0, liftE2EExpr, liftVar, Expr.eval, Env.get]
  cases h1 : (LE e).eval ρ with | inl _ => exact trivial | inr _ => rw [h1] at h; exact h

private theorem sat_optSumLeft? {sa : Shp (LT a)} {sb : Shp (LT b)} {e : Expr EO Γ (.opt (.sum a b))}
    (h : SA (.opt (.sum (LT a) (LT b))) (sa, sb) ((LE e).eval ρ)) :
    SA (.opt (LT a)) sa ((LE (optSumLeft? e)).eval ρ) := by
  dsimp only [optSumLeft?, Expr.v0, liftE2EExpr, liftVar, Expr.eval, Env.get]
  cases h1 : (LE e).eval ρ with
  | none => exact trivial | some s => rw [h1] at h; cases s with | inl _ => exact h | inr _ => exact trivial

private theorem sat_optSumRight? {sa : Shp (LT a)} {sb : Shp (LT b)} {e : Expr EO Γ (.opt (.sum a b))}
    (h : SA (.opt (.sum (LT a) (LT b))) (sa, sb) ((LE e).eval ρ)) :
    SA (.opt (LT b)) sb ((LE (optSumRight? e)).eval ρ) := by
  dsimp only [optSumRight?, Expr.v0, liftE2EExpr, liftVar, Expr.eval, Env.get]
  cases h1 : (LE e).eval ρ with
  | none => exact trivial | some s => rw [h1] at h; cases s with | inl _ => exact trivial | inr _ => exact h

private theorem sat_optZipE {sa : Shp (LT a)} {sb : Shp (LT b)}
    {ea : Expr EO Γ (.opt a)} {eb : Expr EO Γ (.opt b)}
    (ha : SA (.opt (LT a)) sa ((LE ea).eval ρ)) (hb : SA (.opt (LT b)) sb ((LE eb).eval ρ)) :
    SA (.opt (.prod (LT a) (LT b))) (sa, sb) ((LE (optZipE ea eb)).eval ρ) := by
  dsimp only [optZipE, eLet, eCaseOpt, pV, Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftVar, Expr.eval, Env.get]
  cases h1 : (LE ea).eval ρ with
  | none => exact trivial
  | some _ => cases h2 : (LE eb).eval ρ with
    | none => exact trivial | some _ => rw [h1] at ha; rw [h2] at hb; exact ⟨ha, hb⟩

private theorem fits_sumLeft? {e : Expr EO Γ (.sum a b)} (h : EF (LE e) ρ) : EF (LE (sumLeft? e)) ρ :=
  ⟨h, by cases (LE e).eval ρ <;> trivial⟩
private theorem fits_sumRight? {e : Expr EO Γ (.sum a b)} (h : EF (LE e) ρ) : EF (LE (sumRight? e)) ρ :=
  ⟨h, by cases (LE e).eval ρ <;> trivial⟩
private theorem fits_optSumLeft? {e : Expr EO Γ (.opt (.sum a b))} (h : EF (LE e) ρ) : EF (LE (optSumLeft? e)) ρ :=
  ⟨h, by cases (LE e).eval ρ with | none => trivial | some s => exact ⟨trivial, by cases s <;> trivial⟩⟩
private theorem fits_optSumRight? {e : Expr EO Γ (.opt (.sum a b))} (h : EF (LE e) ρ) : EF (LE (optSumRight? e)) ρ :=
  ⟨h, by cases (LE e).eval ρ with | none => trivial | some s => exact ⟨trivial, by cases s <;> trivial⟩⟩

private theorem fits_optZipE {ea : Expr EO Γ (.opt a)} {eb : Expr EO Γ (.opt b)}
    (ha : EF (LE ea) ρ) (hb : EF (LE eb) ρ) : EF (LE (optZipE ea eb)) ρ := by
  dsimp only [optZipE, eLet, eCaseOpt, orE, isSomeE, pV, Ext.wk, Ext.refl, Ext.step,
    liftE2EExpr, liftVar, exprFitsW, Expr.eval, Env.get]
  refine ⟨⟨ha, hb⟩, trivial, ?_⟩
  cases (LE ea).eval ρ with | none => trivial | some _ => exact ⟨trivial, by cases (LE eb).eval ρ <;> trivial⟩
end MirrorSub

private def NoLNT {S₀ : Sig} : Ty S₀ → Prop
  | .base _ | .unit | .bool => True
  | .nat | .list _ | .tbl _ => False
  | .opt t => NoLNT t
  | .prod t u | .sum t u => NoLNT t ∧ NoLNT u

private theorem codecShp_le_unif {M s e k n : ℕ} (hs : M / 288 + 1 ≤ s)
    (h500 : 500 ≤ s) (he : M ≤ e) (he17 : 2 ^ 17 ≤ e) : ∀ (t : KATy ℓ Pt), NoLNT t →
      Shp.Le t (codecShp M t) (kindUniformShp s e k n t)
  | .base b, _ => by
      cases b <;> dsimp only [codecShp, baseCap, kindUniformShp, Shp.Le] <;>
        exact ⟨by omega, by omega⟩
  | .unit, _ | .bool, _ => trivial
  | .nat, h | .list _, h | .tbl _, h => h.elim
  | .opt t, h => codecShp_le_unif hs h500 he he17 t h
  | .prod t u, ⟨ht, hu⟩ | .sum t u, ⟨ht, hu⟩ =>
      ⟨codecShp_le_unif hs h500 he he17 t ht, codecShp_le_unif hs h500 he he17 u hu⟩

section MirrorBit
variable [BitCodec Pt]
local notation "aE" => aEnc ℓ Pt
local notation "SA" => Sat (aEnc ℓ Pt)
local notation "lΓ" => liftCtx (Pt := Pt)
private theorem sat_cons_list {t : KATy ℓ Pt} {k : ℕ}
    {st : Shp t} {x : t.denote} {xs : List t.denote} (hx : SA t st x)
    (hxs : SA (.list t) (k, st) xs) : SA (.list t) (k + 1, st) (x :: xs) :=
  ⟨Nat.succ_le_succ hxs.1, fun y hy => (List.mem_cons.1 hy).elim (· ▸ hx) (hxs.2 y)⟩

private theorem sat_kqInitSend? {S : Setup} {nIO k : ℕ}
    {Γ : KECtx ℓ} {kqE : Expr EO Γ (cKeyIndQT S)} {ρ : Env (lΓ Γ)}
    (hkq : SA (LT (cKeyIndQT S)) (codecShp (nIO + 2 ^ 12) _) ((LE kqE).eval ρ)) :
    SA (.opt (LT (.prod (cSidT S) cBundleT))) (kindUniformShp 500 (2 ^ 17) k (2 ^ 32) _,
       kindUniformShp (nIO + 500) (nIO + 2 ^ 17) k (2 ^ 32) _)
      ((LE (kqInitSend? kqE)).eval ρ) := by
  dsimp only [kqInitSend?, eLet, eCaseOpt, optMapE, pV, Ext.wk, Ext.refl, Ext.step,
    liftE2EExpr, liftVar, Expr.eval, Env.get]
  let ρ1 : Env (lΓ (cKeyIndQT S :: Γ)) := .cons ((LE kqE).eval ρ) ρ
  have h4 := sat_optSumRight? (sat_optSumRight? (sat_optSumRight?
    (sat_sumRight? (e := (.var .zero : Expr EO (cKeyIndQT S :: Γ) (.sum _ _))) (ρ := ρ1) hkq)))
  have hopk := sat_optSumLeft? h4
  have hnoopk := sat_optSumLeft? (sat_optSumRight? h4)
  have hleB := codecShp_le_unif (ℓ := ℓ) (Pt := Pt) (M := nIO + 2 ^ 12)
    (s := nIO + 500) (e := nIO + 2 ^ 17) (k := k) (n := 2 ^ 32)
    (by omega) (by omega) (by omega) (by omega) (LT cBundleT) (by repeat constructor)
  cases ho : (LE (kqAsInitiateOPK? (Γ := cKeyIndQT S :: Γ) (.var .zero))).eval ρ1 with
  | some _ =>
      change SA _ _ ((LE (kqAsInitiateOPK? (Γ := cKeyIndQT S :: Γ) (.var .zero))).eval ρ1) at hopk
      rw [ho] at hopk
      exact ⟨⟨hopk.1, hopk.2.1⟩, sat_mono (aEnc ℓ Pt) _ _ _ _ hleB hopk.2.2⟩
  | none =>
      cases hno : (LE (kqAsInitiateNoOPK? (Γ := cKeyIndQT S :: Γ) (.var .zero))).eval ρ1 with
      | none => trivial
      | some _ =>
          change SA _ _
            ((LE (kqAsInitiateNoOPK? (Γ := cKeyIndQT S :: Γ) (.var .zero))).eval ρ1) at hnoopk
          rw [hno] at hnoopk
          exact ⟨⟨hnoopk.1, hnoopk.2.1⟩, sat_mono (aEnc ℓ Pt) _ _ _ _ hleB hnoopk.2.2⟩

private theorem fits_kqInitSend? {S : Setup} {w : ℕ} {Γ : KECtx ℓ} {kqE : Expr EO Γ (cKeyIndQT S)}
    {ρ : Env (lΓ Γ)} (hkq : exprFitsW w aE (LE kqE) ρ) :
    exprFitsW w aE (LE (kqInitSend? kqE)) ρ := by
  dsimp only [kqInitSend?, eLet, eCaseOpt, optMapE, pV, Ext.wk, Ext.refl, Ext.step,
    liftE2EExpr, liftVar, exprFitsW]
  let ρ1 : Env (lΓ (cKeyIndQT S :: Γ)) := .cons ((LE kqE).eval ρ) ρ
  have f0 : exprFitsW w aE
      (LE (.var .zero : Expr EO (cKeyIndQT S :: Γ) (.sum _ _))) ρ1 := trivial
  have f4 := fits_optSumRight? (fits_optSumRight? (fits_optSumRight? (fits_sumRight? f0)))
  refine ⟨hkq, fits_optSumLeft? f4, ?_⟩
  cases (LE (kqAsInitiateOPK? (Γ := cKeyIndQT S :: Γ) (.var .zero))).eval ρ1 with
  | some _ => trivial
  | none =>
      refine ⟨fits_optSumLeft? (fits_optSumRight? f4), ?_⟩
      cases (LE (kqAsInitiateNoOPK? (Γ := cKeyIndQT S :: Γ) (.var .zero))).eval ρ1 <;> trivial

private theorem sat_list_mono {t : KATy ℓ Pt} {k₁ k₂ : ℕ}
    {s₁ s₂ : Shp t} {xs : List t.denote} (hk : k₁ ≤ k₂) (h : Shp.Le t s₁ s₂)
    (hxs : SA (.list t) (k₁, s₁) xs) : SA (.list t) (k₂, s₂) xs :=
  sat_mono (aEnc ℓ Pt) (.list t) (k₁, s₁) (k₂, s₂) xs ⟨hk, h⟩ hxs

private theorem sat_ite {A : KATy ℓ Pt} {s : Shp A}
    {c : Bool} {a b : A.denote} (ht : SA A s a) (hf : SA A s b) :
    SA A s (if c = true then a else b) := by
  cases c <;> assumption

local macro "sat_opt_cons_tac" ho:term "," hxs:term "," hsm:term "," hf:term : tactic =>
  `(tactic| (split
             <;> [exact sat_list_mono (Nat.le_succ _) $hsm $hxs;
                  (rename_i _ hz_eq;
                   have hz := $ho; erw [hz_eq] at hz;
                   exact sat_cons_list ($hf hz) (sat_list_mono le_rfl $hsm $hxs))]))

private theorem bhBaseMirrorE_sat {S : Setup} {nIO nInst k : ℕ} {Γ : KECtx ℓ}
    {dsE : Expr EO Γ (e2eMirrorBaseTy S ℓ)}
    {kqE : Expr EO Γ (cKeyIndQT S)} {krE : Expr EO Γ cKeyIndRT} {ρ : Env (lΓ Γ)}
    (h1 : SA _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)).1 ((LE dsE).eval ρ))
    (hqS : SA (LT (cKeyIndQT S)) (codecShp (nIO + 2 ^ 12) _) ((LE kqE).eval ρ))
    (hrS : SA (LT cKeyIndRT) (codecShp (2 ^ 17) _) ((LE krE).eval ρ)) :
    SA _ (kindDrvShp S ℓ nIO nInst (k + 1) (Pt := Pt)).1
      ((LE (bhBaseMirrorE dsE kqE krE)).eval ρ) := by
  let Γb := Ty.prod (e2eMirrorBaseTy S ℓ) (.prod (cKeyIndQT S) cKeyIndRT) :: Γ
  let ρb : Env (lΓ Γb) := .cons ((LE dsE).eval ρ, (LE kqE).eval ρ, (LE krE).eval ρ) ρ
  have hqS' : SA (.sum _ _) (codecShp (nIO + 2 ^ 12) _)
      ((LE (.fst (.snd (.var .zero)) : Expr EO Γb (.sum _ _))).eval ρb) := hqS
  have hrS' : SA (.sum _ _) (codecShp (2 ^ 17) _)
      ((LE (.snd (.snd (.var .zero)) : Expr EO Γb (.sum _ _))).eval ρb) := hrS
  have hqR2 := sat_optSumRight? (sat_sumRight? hqS')
  have hqR3 := sat_optSumRight? hqR2
  have hrR1 := sat_sumRight? hrS'
  have hrR2 := sat_optSumRight? hrR1
  have hrR4 := sat_optSumRight? (sat_optSumRight? hrR2)
  have hle17 := fun (t : KATy ℓ Pt) (ht : NoLNT t) =>
    codecShp_le_unif (ℓ := ℓ) (Pt := Pt) (M := 2 ^ 17) (s := 500) (e := 2 ^ 17)
      (k := k + 1) (n := 2 ^ 32) (by norm_num) le_rfl le_rfl le_rfl t ht
  have hk1 : k ≤ k + 1 := Nat.le_succ k
  have hsm := fun t => kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) 500 (2 ^ 17) k
    (k + 1) (2 ^ 32) (2 ^ 32) hk1 le_rfl t
  have hmbPrinsZ := sat_optZipE (sat_sumLeft? hqS') (sat_optSumLeft? hrR1)
  have hmbBndZ := sat_optZipE (sat_optSumLeft? hqR2) (sat_optSumLeft? hrR4)
  have hmbOpkZ := sat_optZipE (sat_optSumLeft? hqR3) (sat_optSumLeft? hrR2)
  have hmbSendZ := sat_optZipE (sat_kqInitSend? (nIO := nIO) (k := k + 1) (Γ := Γb)
      (kqE := .fst (.snd (.var .zero))) (ρ := ρb) hqS')
    (sat_optSumLeft? (sat_optSumRight? hrR4))
  dsimp only [bhBaseMirrorE, mbPrins, mbBundles, mbOpks, mbSends, eLet, eCaseOpt,
    pV, Ext.wk, Ext.refl, Ext.step, bndSpkB, bndPqB, liftE2EExpr, liftVar, Expr.eval, Env.get]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [Env.get, kqAsInitPrin?, krAsInitPrinResp?, krR1]
    sat_opt_cons_tac hmbPrinsZ, h1.1, (hsm _),
      (fun hz => ⟨hz.1, sat_mono (aEnc ℓ Pt) _ _ _ _ (hle17 _ trivial) hz.2.1⟩)
  · dsimp only [Env.get, kqAsGenSPK?, krAsBundleResp?, kqR1, kqR2, krR1, krR2, krR3, krR4]
    sat_opt_cons_tac hmbBndZ, h1.2.1, (hsm _),
      (fun hz => ⟨hz.1, sat_mono (aEnc ℓ Pt) _ _ _ _ (hle17 _ trivial) hz.2.2.2.1,
        sat_mono (aEnc ℓ Pt) _ _ _ _ (hle17 _ trivial) hz.2.2.2.2.2.2.2.1⟩)
  · dsimp only [Env.get, kqAsGenOPK?, krAsPkResp?, kqR1, kqR2, kqR3, krR1, krR2]
    sat_opt_cons_tac hmbOpkZ, h1.2.2.1, (hsm _),
      (fun hz => ⟨hz.1, sat_mono (aEnc ℓ Pt) _ _ _ _ (hle17 _ trivial) hz.2⟩)
  · dsimp only [Env.get, krAsHdrResp?, krR1, krR2, krR3, krR4, krR5]
    sat_opt_cons_tac hmbSendZ, h1.2.2.2,
      ⟨hsm _, kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) (nIO + 500) (nIO + 2 ^ 17) k
        (k + 1) (2 ^ 32) (2 ^ 32) hk1 le_rfl _, hsm _⟩,
      (fun hz => ⟨hz.1.1, hz.1.2, sat_mono (aEnc ℓ Pt) (LT cHdrT) (codecShp (2 ^ 17) _)
          (kindUniformShp 500 (2 ^ 17) (k + 1) (2 ^ 32) _) _
          (hle17 (LT cHdrT) (by repeat constructor)) hz.2⟩)

private theorem bhE2EMirrorE_sat {S : Setup} {nIO nInst k : ℕ}
    {Γ : KECtx ℓ} {σE : Expr EO Γ (e2eDrvStateTy S ℓ)}
    {kqE : Expr EO Γ (cKeyIndQT S)} {krE : Expr EO Γ cKeyIndRT} {ρ : Env (lΓ Γ)}
    (h1 : SA (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k) ((LE σE).eval ρ))
    (hqS : SA (LT (cKeyIndQT S)) (codecShp (nIO + 2 ^ 12) _) ((LE kqE).eval ρ))
    (hrS : SA (LT cKeyIndRT) (codecShp (2 ^ 17) _) ((LE krE).eval ρ)) :
    SA (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst (k + 1))
      ((LE (bhE2EMirrorE σE kqE krE)).eval ρ) := by
  let Γe := Ty.prod (e2eDrvStateTy S ℓ) (.prod (cKeyIndQT S) cKeyIndRT) :: Γ
  let ρe : Env (lΓ Γe) := .cons ((LE σE).eval ρ, (LE kqE).eval ρ, (LE krE).eval ρ) ρ
  have hqS' : SA (.sum _ _) (codecShp (nIO + 2 ^ 12) _)
      ((LE (.fst (.snd (.var .zero)) : Expr EO Γe (.sum _ _))).eval ρe) := hqS
  have hrS' : SA (.sum _ _) (codecShp (2 ^ 17) _)
      ((LE (.snd (.snd (.var .zero)) : Expr EO Γe (.sum _ _))).eval ρe) := hrS
  have hqR1 := sat_sumRight? hqS'
  have hqR6 := sat_optSumRight? (sat_optSumRight? (sat_optSumRight?
    (sat_optSumRight? (sat_optSumRight? hqR1))))
  have hqR12 := sat_optSumRight? (sat_optSumRight? (sat_optSumRight?
    (sat_optSumRight? (sat_optSumRight? (sat_optSumRight? hqR6)))))
  have hrR3 := sat_optSumRight? (sat_optSumRight? (sat_sumRight? hrS'))
  have hrR9 := sat_optSumRight? (sat_optSumRight? (sat_optSumRight?
    (sat_optSumRight? (sat_optSumRight? (sat_optSumRight? hrR3)))))
  have hk1 : k ≤ k + 1 := Nat.le_succ k
  have hsm := fun t => kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) 500 (2 ^ 17) k
    (k + 1) (2 ^ 32) (2 ^ 32) hk1 le_rfl t
  have hcorrZ := sat_optZipE (sat_optSumLeft? hqR1) (sat_optSumLeft? hrR3)
  have hrevZ := sat_optZipE (sat_optSumRight? hqR12) (sat_optSumRight? hrR9)
  have htail : SA _ (kindDrvShp S ℓ nIO nInst (k + 1)).2.2.2 ((LE σE).eval ρ).2.2.2 := by
    refine sat_mono (aEnc ℓ Pt) _ _ _ _ ?_ h1.2.2.2
    have hm1 : min nInst k ≤ min nInst (k + 1) := min_le_min_left nInst hk1
    dsimp only [kindDrvShp]
    exact ⟨⟨hm1, hsm _, hsm _, hsm _, hsm _, hsm _,
        kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) (2 * ℓ + 2 ^ 21)
          (18 * ℓ + 2 ^ 25) k (k + 1) (k + 2 ^ 32) (k + 1 + 2 ^ 32) hk1 (by omega) _⟩,
      ⟨hm1, hsm _⟩,
      kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) 500 (2 ^ 17) 0 0 0 0 le_rfl le_rfl _,
      trivial, trivial⟩
  dsimp only [bhE2EMirrorE, drvBase, drvCorrPrins, drvRevSpks, drvConsumedOpks,
    eLet, eCaseOpt, pV, Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftVar, Expr.eval, Env.get]
  refine ⟨bhBaseMirrorE_sat (S := S) (nIO := nIO) (nInst := nInst) (k := k) (Γ := Γe)
      (ρ := ρe) (dsE := .fst (.fst (.var .zero))) (kqE := .fst (.snd (.var .zero)))
      (krE := .snd (.snd (.var .zero))) h1.1 hqS' hrS', ?_, ⟨?_, ?_⟩, htail⟩
  · dsimp only [Env.get, kqAsCorruptIK?, krAsCorrResp?, kqR1, krR1, krR2, krR3]
    sat_opt_cons_tac hcorrZ, h1.2.1, (hsm _), (fun hz => hz.1)
  · dsimp only [Env.get, kqAsRevealSpkSk?, krAsSpkSkResp?, kqR1, kqR2, kqR3, kqR4,
      kqR5, kqR6, kqR7, kqR8, kqR9, kqR10, kqR11, kqR12, krR1, krR2, krR3, krR4,
      krR5, krR6, krR7, krR8, krR9]
    sat_opt_cons_tac hrevZ, h1.2.2.1.1, (hsm _), (fun hz => hz.1)
  · dsimp only [Env.get, kqAsAcceptOPK?, kqR1, kqR2, kqR3, kqR4, kqR5, kqR6]
    cases hacc : (LE (optSumLeft? (optSumRight? (optSumRight? (optSumRight?
        (optSumRight? (optSumRight? (sumRight? (Γ := Γe) (.fst (.snd (.var .zero))))))))))).eval ρe with
    | none => exact sat_list_mono hk1 (hsm _) h1.2.2.1.2
    | some u =>
        dsimp only [Env.get]
        have hu : SA _ (codecShp (nIO + 2 ^ 12) _) u := by
          have h := sat_optSumLeft? hqR6; rw [hacc] at h; exact h
        exact sat_ite
          (sat_cons_list ⟨hu.1, hu.2.1, hu.2.2.1⟩ (sat_list_mono le_rfl (hsm _) h1.2.2.1.2))
          (sat_list_mono hk1 (hsm _) h1.2.2.1.2)

/-- `Fits`-free mirror output-shape theorem. -/
theorem mirBody_sat (S : Setup) (hS : SignalPqxdh.SetupFits32 S)
    (b : QueryBudget) (nIO nInst k : ℕ) :
    ∀ ρ1, SA (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k) (ρ1.get .zero).1 →
      (bEnc (qDec (ρ1.get .zero).2.1)).length ≤ nIO →
      (bEnc (rDec (ρ1.get .zero).2.2)).length ≤ 2 ^ 17 →
      SA (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst (k + 1))
        ((LE (mirrorClampedBodyE (ℓ := ℓ) S b)).eval ρ1) := by
  intro ρ1 h1 hq hr
  rcases ρ1 with _ | ⟨⟨drv, kq, kr⟩, ρ0⟩; cases ρ0
  let Γm := [Ty.prod (e2eDrvStateTy S ℓ) (.prod (cKeyIndQT S) cKeyIndRT)]
  let ρm : Env (lΓ Γm) := .cons (drv, kq, kr) .nil
  have h1' : SA (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k)
      ((LE (.fst (.var .zero) : Expr EO Γm _)).eval ρm) := h1
  have hqS : SA _ (codecShp (nIO + 2 ^ 12) _)
      ((LE (.fst (.snd (.var .zero)) : Expr EO Γm _)).eval ρm) :=
    sat_keyIndQ_of_encode_le hS (Nat.le_add_left _ _) _ (hq.trans (Nat.le_add_right _ _))
  have hrS : SA _ (codecShp (2 ^ 17) _)
      ((LE (.snd (.snd (.var .zero)) : Expr EO Γm _)).eval ρm) :=
    sat_keyIndR_of_encode_le (Nat.pow_le_pow_right (by decide) (by decide)) _ hr
  have hM := bhE2EMirrorE_sat (S := S) (nIO := nIO) (nInst := nInst) (k := k)
    (Γ := Γm) (ρ := ρm) (σE := .fst (.var .zero)) (kqE := .fst (.snd (.var .zero)))
    (krE := .snd (.snd (.var .zero))) h1' hqS hrS
  have hk1 : k ≤ k + 1 := Nat.le_succ k
  have hsm := fun t => kindUniformShp_le_k (ℓ := ℓ) (Pt := Pt) 500 (2 ^ 17) k
    (k + 1) (2 ^ 32) (2 ^ 32) hk1 le_rfl t
  dsimp only [mirrorClampedBodyE, drvBase, mbPrins, mbBundles, mbOpks, mbSends,
    liftE2EExpr, Expr.eval, Env.get]
  exact ⟨⟨hM.1.1, sat_ite hM.1.2.1 (sat_list_mono hk1 (hsm _) h1.1.2.1),
    sat_ite hM.1.2.2.1 (sat_list_mono hk1 (hsm _) h1.1.2.2.1), hM.1.2.2.2⟩, hM.2⟩

local macro "fits_optZip_cons" ha:term "," hb:term "," hrest:term : tactic =>
  `(tactic| (refine ⟨fits_optZipE $ha $hb, ?_⟩;
             cases (LE (optZipE _ _)).eval _ with | none => trivial | some _ => exact $hrest))

private theorem bhBaseMirrorE_fits {S : Setup} {w nIO nInst k : ℕ}
    {Γ : KECtx ℓ} {dsE : Expr EO Γ (e2eMirrorBaseTy S ℓ)}
    {kqE : Expr EO Γ (cKeyIndQT S)} {krE : Expr EO Γ cKeyIndRT}
    {ρ : Env (lΓ Γ)} (hk : Fits w (k + 1))
    (h1 : SA _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)).1 ((LE dsE).eval ρ))
    (hds : exprFitsW w aE (LE dsE) ρ := by trivial)
    (hkq : exprFitsW w aE (LE kqE) ρ := by trivial)
    (hkr : exprFitsW w aE (LE krE) ρ := by trivial) :
    exprFitsW w aE (LE (bhBaseMirrorE dsE kqE krE)) ρ := by
  let Γb := Ty.prod (e2eMirrorBaseTy S ℓ) (.prod (cKeyIndQT S) cKeyIndRT) :: Γ
  let ρb : Env (lΓ Γb) := .cons ((LE dsE).eval ρ, (LE kqE).eval ρ, (LE krE).eval ρ) ρ
  have fB0 : exprFitsW w aE (LE (.fst (.snd (.var .zero)) : Expr EO Γb (.sum _ _))) ρb := trivial
  have fR0 : exprFitsW w aE (LE (.snd (.snd (.var .zero)) : Expr EO Γb (.sum _ _))) ρb := trivial
  have fB2 := fits_optSumRight? (fits_sumRight? fB0)
  have fR1 := fits_sumRight? fR0; have fR2 := fits_optSumRight? fR1
  have fR4 := fits_optSumRight? (fits_optSumRight? fR2)
  have fcons : ∀ {α : Type} (xs : List α), xs.length ≤ k → Fits w (xs.length + 1) :=
    fun _ hx => Nat.lt_of_le_of_lt (Nat.succ_le_succ hx) hk
  dsimp only [bhBaseMirrorE, mbPrins, mbBundles, mbOpks, mbSends, eLet, eCaseOpt,
    pV, Ext.wk, Ext.refl, Ext.step, bndSpkB, bndPqB, liftE2EExpr, liftVar, exprFitsW, Expr.eval, Env.get]
  refine ⟨⟨hds, hkq, hkr⟩, ?_, ?_, ?_, ?_⟩
  · fits_optZip_cons (fits_sumLeft? fB0), (fits_optSumLeft? fR1), ⟨⟨trivial, trivial⟩, trivial, fcons _ h1.1.1⟩
  · fits_optZip_cons (fits_optSumLeft? fB2), (fits_optSumLeft? fR4), ⟨⟨trivial, trivial, trivial⟩, trivial, fcons _ h1.2.1.1⟩
  · fits_optZip_cons (fits_optSumLeft? (fits_optSumRight? fB2)), (fits_optSumLeft? fR2), ⟨⟨trivial, trivial⟩, trivial, fcons _ h1.2.2.1.1⟩
  · fits_optZip_cons (fits_kqInitSend? (Γ := Γb) (kqE := .fst (.snd (.var .zero))) (ρ := ρb) trivial),
      (fits_optSumLeft? (fits_optSumRight? fR4)), ⟨⟨trivial, trivial, trivial⟩, trivial, fcons _ h1.2.2.2.1⟩

private theorem ite_prop {c : Prop} [Decidable c] {P Q : Prop} (ht : P) (hf : Q) : if c then P else Q := by
  by_cases h : c <;> simp only [h, ↓reduceIte]; exact ht; exact hf

private theorem bhE2EMirrorE_fits {S : Setup} {w nIO nInst k : ℕ}
    {Γ : KECtx ℓ} {σE : Expr EO Γ (e2eDrvStateTy S ℓ)}
    {kqE : Expr EO Γ (cKeyIndQT S)} {krE : Expr EO Γ cKeyIndRT}
    {ρ : Env (lΓ Γ)} (hk : Fits w (k + 1))
    (h1 : SA (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k) ((LE σE).eval ρ))
    (hσ : exprFitsW w aE (LE σE) ρ := by trivial)
    (hkq : exprFitsW w aE (LE kqE) ρ := by trivial)
    (hkr : exprFitsW w aE (LE krE) ρ := by trivial) :
    exprFitsW w aE (LE (bhE2EMirrorE σE kqE krE)) ρ := by
  let Γe := Ty.prod (e2eDrvStateTy S ℓ) (.prod (cKeyIndQT S) cKeyIndRT) :: Γ
  let ρe : Env (lΓ Γe) := .cons ((LE σE).eval ρ, (LE kqE).eval ρ, (LE krE).eval ρ) ρ
  have fq0 : exprFitsW w aE (LE (.fst (.snd (.var .zero)) : Expr EO Γe (.sum _ _))) ρe := trivial
  have fr0 : exprFitsW w aE (LE (.snd (.snd (.var .zero)) : Expr EO Γe (.sum _ _))) ρe := trivial
  have fq1 := fits_sumRight? fq0
  have fq6 := fits_optSumRight? (fits_optSumRight? (fits_optSumRight? (fits_optSumRight? (fits_optSumRight? fq1))))
  have fq12 := fits_optSumRight? (fits_optSumRight? (fits_optSumRight? (fits_optSumRight? (fits_optSumRight? (fits_optSumRight? fq6)))))
  have fr3 := fits_optSumRight? (fits_optSumRight? (fits_sumRight? fr0))
  have fr9 := fits_optSumRight? (fits_optSumRight? (fits_optSumRight? (fits_optSumRight? (fits_optSumRight? (fits_optSumRight? fr3)))))
  have fcons : ∀ {α : Type} (xs : List α), xs.length ≤ k → Fits w (xs.length + 1) :=
    fun _ hx => Nat.lt_of_le_of_lt (Nat.succ_le_succ hx) hk
  dsimp only [bhE2EMirrorE, drvBase, drvCorrPrins, drvRevSpks, drvConsumedOpks,
    eLet, eCaseOpt, orE, isSomeE, pV, Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftVar, exprFitsW, Expr.eval, Env.get]
  refine ⟨⟨hσ, hkq, hkr⟩, bhBaseMirrorE_fits (S := S) (nIO := nIO) (nInst := nInst) (k := k) (Γ := Γe) (ρ := ρe) hk h1.1,
    ?_, ⟨?_, ?_⟩, trivial⟩
  · fits_optZip_cons (fits_optSumLeft? fq1), (fits_optSumLeft? fr3), ⟨trivial, trivial, fcons _ h1.2.1.1⟩
  · fits_optZip_cons (fits_optSumRight? fq12), (fits_optSumRight? fr9), ⟨trivial, trivial, fcons _ h1.2.2.1.1.1⟩
  · refine ⟨fits_optSumLeft? fq6, ?_⟩
    cases (LE (kqAsAcceptOPK? _)).eval _ with
    | none => trivial
    | some u =>
        have fr0' : exprFitsW w aE (LE (.snd (.snd (.var (.succ .zero))) : Expr EO (_ :: Γe) (.sum _ _))) (.cons u ρe) := trivial
        have fr7' := fits_optSumRight? (fits_optSumRight? (fits_optSumRight?
          (fits_optSumRight? (fits_optSumRight? (fits_optSumRight? (fits_sumRight? fr0'))))))
        refine ⟨⟨⟨fits_optSumLeft? fr7', by cases (LE _).eval _ <;> trivial⟩,
          ⟨fits_optSumLeft? (fits_optSumRight? fr7'), by cases (LE _).eval _ <;> trivial⟩⟩, ?_⟩
        exact ite_prop ⟨⟨trivial, trivial, trivial⟩, trivial, fcons _ h1.2.2.1.2.1⟩ trivial

private theorem mirBody_fits (S : Setup) (b : QueryBudget)
    (w nIO nInst k : ℕ) (hk : Fits w (k + 1)) (hs : Fits w (min b.q_total S.N_spk_tot))
    (ho : Fits w (min b.q_total S.N_opk_tot))
    (ρ1 : Env [Ty.prod (drvTy S ℓ Pt) (.prod (kQT S ℓ Pt) (kRT ℓ Pt))])
    (h1 : SA (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k) (ρ1.get .zero).1) :
    exprFitsW w aE (LE (mirrorClampedBodyE (ℓ := ℓ) S b)) ρ1 := by
  rcases ρ1 with _ | ⟨⟨drv, kq, kr⟩, ρ0⟩; cases ρ0
  let Γm := [Ty.prod (e2eDrvStateTy S ℓ) (.prod (cKeyIndQT S) cKeyIndRT)]
  let ρm : Env (lΓ Γm) := .cons (drv, kq, kr) .nil
  dsimp only [mirrorClampedBodyE, liftE2EExpr, exprFitsW]
  refine ⟨bhE2EMirrorE_fits (S := S) (nIO := nIO) (nInst := nInst) (k := k) (Γ := Γm) (ρ := ρm) hk h1, ?_⟩
  dsimp only [drvBase, mbPrins, mbBundles, mbOpks, mbSends, liftE2EExpr, exprFitsW, Expr.eval, Env.get]
  exact ⟨⟨trivial, ⟨⟨trivial, hs⟩, by simp⟩, ⟨⟨trivial, ho⟩, by simp⟩, trivial⟩, trivial⟩
end MirrorBit

/-- `mirror` `KEOK` certificate. -/
theorem mirror_kindOK {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {qc : KindQC S ℓ w Pt MP hWin}
    {Q_dom : KindQDom S ℓ w Pt MP hWin}
    (hS : SignalPqxdh.SetupFits32 S) (b : QueryBudget) (nIO qStart qTot m : ℕ)
    {t2 : KATy ℓ Pt} {Γ0 : KACtx ℓ Pt} (B : ℕ)
    (hFq : Fits w qTot) (hFs : Fits w (min b.q_total S.N_spk_tot))
    (hFo : Fits w (min b.q_total S.N_opk_tot)) : KEOK S ℓ w cap MP hWin qc Q_dom
      (Γ := kRT ℓ Pt :: kQT S ℓ Pt :: t2 :: .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0)
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ .zero)))) ∧
        (bEnc (qDec (ρ.get (.succ .zero)))).length ≤ nIO ∧
        (bEnc (rDec (ρ.get .zero))).length ≤ 2 ^ 17)
      (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b (.fst .v3) .v1 .v0)
      (fun ρ drv' => KindReach S ℓ nIO b qStart qTot m
        (drv', (ρ.get (.succ (.succ (.succ .zero)))).2)) B := by
  let mb := mirrorClampedBodyE (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) S b
  let me := mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b
    (Γ := kRT ℓ Pt :: kQT S ℓ Pt :: t2 ::
      .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0) (.fst .v3) .v1 .v0
  let x1 (ρ : Env (kRT ℓ Pt :: kQT S ℓ Pt :: t2 ::
      .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0)) :
      (Ty.prod (drvTy S ℓ Pt) (.prod (kQT S ℓ Pt) (kRT ℓ Pt))).denote :=
    ((ρ.get (.succ (.succ (.succ .zero)))).1, (ρ.get (.succ .zero), ρ.get .zero))
  have h0' : ExprOps (fun _ => False) me := by
    simp only [me, mirrorClampedE, liftLet1E, Expr.wkTop1, ExprOps, exprOps_renameM]
    exact ⟨⟨trivial, trivial, trivial⟩, mirBody_noOps (Pt := Pt) S b⟩
  have hpure := exprOps_mono (P₂ := IsPureE2EOp) (fun _ hf => hf.elim) _ h0'
  refine KEOK.pure me hpure (fun ρ ⟨hm, hR, _, _⟩ _ => ?_)
    (fun ρ ⟨hm, hR, hq, hr⟩ _ => ?_) (fun ρ _ _ => ?_)
  · rw [exprFitsW_pureifyExpr]; simp only [me, mirrorClampedE, liftLet1E, Expr.wkTop1, exprFitsW]
    refine ⟨by simp [Expr.v0, Expr.v1, Expr.v3, exprFitsW], ?_⟩
    refine (exprFitsW_renameM w _ _ _ (Env.cons (x1 ρ) Env.nil) _
      (fun _ v => by cases v with | zero => rfl | succ v => nomatch v)).2 ?_
    exact mirBody_fits (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) S b w nIO _ (qTot - (m + 1))
      (lt_of_le_of_lt (by omega) hFq) hFs hFo (Env.cons (x1 ρ) Env.nil) hR.2.1
  · have hev : me.eval ρ = (liftE2EExpr (Pt := Pt) mb).eval (Env.cons (x1 ρ) Env.nil) := by
      simp only [me, mirrorClampedE, liftLet1E, Expr.eval]; exact Expr.wkTop1_eval _ _ _
    rw [hev]
    have hrest := mirBody_eval_rest (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) S b (Env.cons (x1 ρ) Env.nil)
    obtain ⟨hm1, hdrv, hgs, hsh, htr⟩ := hR
    have hsat := mirBody_sat (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) S hS b nIO
      (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1) (qTot - (m + 1))
      (Env.cons (x1 ρ) Env.nil) hdrv hq hr
    have hk_eq : qTot - (m + 1) + 1 = qTot - m := by omega
    rw [hk_eq] at hsat
    have hk : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
    refine ⟨by omega, hsat, fun d hd gs hgs0 => ?_, sat_mono (aEnc ℓ Pt)
      (.list (sessHTy ℓ Pt)) _ _ _ ⟨min_le_min_left _ hk, kindSessHShp_le ℓ hk⟩ hsh, htr⟩
    have hd' : d ∈ (ρ.get (.succ (.succ (.succ .zero)))).1.2.2.2.1 := hrest ▸ hd
    exact ⟨ghostSnapWFW_mono hk (hgs d hd' gs hgs0).1, ghostSnapWFW_mono hk (hgs d hd' gs hgs0).2⟩
  · rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0')]
    exact Nat.zero_le B
end MirrorV2

/-! ## §5. `ReachSem` & `kindHandleSemNF` -/

section ReachSemV2
theorem kindReach_bOn_iff {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget}
    {qStart qTot : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) :
    KindReach S ℓ nIO (onlineClampedBudget b) qStart qTot m s ↔
      KindReach S ℓ nIO b qStart qTot m s := by
  have h : min (onlineClampedBudget b).q_on (onlineClampedBudget b).q_total =
      min b.q_on b.q_total := by
    show min b.q_on (min b.q_on b.q_total) = min b.q_on b.q_total
    rw [← Nat.min_assoc, Nat.min_self]
  unfold KindReach; rw [h]

/-- Handle answer semantics: `KindAnsSemSm` on `sm`, `True` on `ki`/`fs`. -/
@[expose] def KindAnsSemH (S : Setup) (ℓ : ℕ) {Pt : Type} (qTot m : ℕ) :
    ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R).denote → Prop
  | .inl _ => True
  | .inr a => KindAnsSemSm ℓ qTot m a

abbrev fsCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : KACtx ℓ Pt) : KACtx ℓ Pt :=
  BV256 (ℓ := ℓ) (Pt := Pt) :: kRT ℓ Pt ::
    kRT ℓ Pt ::
    .prod (FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) ::
    .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ'

abbrev stCtx (S : Setup) (ℓ : ℕ) (Pt : Type) (Γ' : KACtx ℓ Pt) : KACtx ℓ Pt :=
  .prod .nat (atomicSmQT ℓ Pt) ::
    .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ'

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

local notation "AE" => AExpr ℓ MP
local notation "kAP" => compKindAnsPred S ℓ Pt MP w hw cap

omit [BitCodec Pt] in
theorem mirrorClampedE_pure (b : QueryBudget) {Γ : KACtx ℓ Pt}
    (σE : AE Γ (drvTy S ℓ Pt)) (kqE : AE Γ (kQT S ℓ Pt)) (krE : AE Γ (kRT ℓ Pt))
    (hσ : ExprOps IsPureE2EOp σE) (hkq : ExprOps IsPureE2EOp kqE)
    (hkr : ExprOps IsPureE2EOp krE) :
    ExprOps IsPureE2EOp (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
      (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      b σE kqE krE) := by
  have h0 := mirBody_noOps (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) S b
  simp only [mirrorClampedE, liftLet1E, Expr.wkTop1, ExprOps, exprOps_renameM]
  exact ⟨⟨hσ, hkq, hkr⟩, exprOps_mono (fun _ hf => hf.elim) _ h0⟩

omit [BitCodec Pt] in
theorem mirrorClampedE_rest (b : QueryBudget) {Γ : KACtx ℓ Pt}
    (σE : AE Γ (drvTy S ℓ Pt)) (kqE : AE Γ (kQT S ℓ Pt)) (krE : AE Γ (kRT ℓ Pt)) (ρ : Env Γ) :
    ((mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b σE kqE krE).eval ρ).2.2.2 =
      (σE.eval ρ).2.2.2 := by
  have hev : (mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b σE kqE krE).eval ρ =
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (mirrorClampedBodyE (ℓ := ℓ) S b)).eval
        (.cons (σE.eval ρ, (kqE.eval ρ, krE.eval ρ)) .nil) := by
    simp only [mirrorClampedE, liftLet1E, Expr.eval]; exact Expr.wkTop1_eval _ _ _
  rw [hev]
  exact mirBody_eval_rest (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) S b _

omit [BitCodec Pt] in
private theorem kindReachSem_succ {b : QueryBudget} {qStart qTot m : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReachSem S ℓ b qStart qTot (m + 1) s) : KindReachSem S ℓ b qStart qTot m s := by
  obtain ⟨hm1, hgs, hlen, htr⟩ := h
  have hk := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  exact ⟨(Nat.le_succ m).trans hm1,
    fun d hd gs hgs0 => ⟨ghostSnapWFW_mono hk (hgs d hd gs hgs0).1,
      ghostSnapWFW_mono hk (hgs d hd gs hgs0).2⟩, hlen, htr⟩

/-- NF semantic triple of the whole halted handle. -/
theorem kindHandleSemNF
    {TrackInv : ℕ → Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack
      MP.sp.C.F _root_.CryptoVerification.E2E.Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT TrackInv)
    (b bOn bH : QueryBudget) (qStart qDR qep qTot m : ℕ)
    (Qh : ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q).denote → Prop)
    (hbOn : bOn.q_total ≤ min b.q_on b.q_total)
    (hFin : bOn.q_total ≤ min b.q_on b.q_total → ∀ Γ' : KACtx ℓ Pt,
      KESuppNF S ℓ MP w hw (kAP) (Γ := fsCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧
          KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
          (bEnc (rDec (ρ.get (.succ .zero)))).length ≤ cap ∧
          (bEnc (rDec (ρ.get (.succ (.succ .zero))))).length ≤ cap)
        (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
          (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
        (fun _ y => KindReachSem S ℓ b qStart qTot m y.2))
    (hStep : ∀ Γ' : KACtx ℓ Pt,
      KSuppNF S ℓ MP w hw (kAP) (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
          Qh (.inr (ρ.get .zero)))
        (smStep.stepC bH qStart qDR qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => KindReachSem S ℓ b qStart qTot m y.2))
    (hStepAns : ∀ Γ' : KACtx ℓ Pt,
      KSuppNF S ℓ MP w hw (kAP) (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
          Qh (.inr (ρ.get .zero)))
        (smStep.stepC bH qStart qDR qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => KindAnsSemSm ℓ qTot m y.1)) :
    KSuppNF S ℓ MP w hw (kAP)
      (fun ρ => m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get .zero) ∧
        Qh (ρ.get (.succ .zero)))
      (kindHandleHalted (mkKindSubprogramsHaltedClamped smStep bOn) bH qStart qDR qep)
      (fun _ y => KindAnsSemH S ℓ qTot m y.1 ∧ KindReachSem S ℓ b qStart qTot m y.2) := by
  dsimp only [kindHandleHalted, kindStartStepHaltedC, mkKindSubprogramsHaltedClamped]
  refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v1]) ?_ ?_
  · refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v0]) ?_ ?_
    · refine KSuppNF.ite_gen _ ?_ ?_
      · refine KSuppNF.bind (KSuppNF.query_keyInd (R := fun _ _ => True) _
          (by simp [ExprOps, Expr.v0]) fun _ _ _ _ => trivial) ?_
        refine KSuppNF.ret_pure _ ?_ ?_
        · simp only [ExprOps, Expr.v0, Expr.v1, Expr.v3, true_and, and_true]
          exact mirrorClampedE_pure _ _ _ _ (by simp [ExprOps]) (by simp [ExprOps]) (by simp [ExprOps])
        · intro ρ hp
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
          simp only [envTl_cons, envHd_cons] at hp
          refine ⟨trivial, ?_⟩
          have h' := kindReachSem_succ hp.1.1.1.2.1
          unfold KindReachSem at h' ⊢
          dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v3, Env.get]
          rw [mirrorClampedE_rest _ _ _ _ _]; exact h'
      · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) fun ρ hp => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          simp only [envTl_cons, envHd_cons] at hp
          exact ⟨trivial, kindReachSem_succ hp.1.1.2.1⟩
    · refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (.opt .nat)
          (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote) =>
          KindReachSem S ℓ b qStart qTot m y.2) ?_
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
          rcases ρ with _ | ⟨_, _⟩; exact ⟨trivial, hp.2⟩)
      refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (Ty.prod (drvTy S ℓ Pt)
          (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S)).denote) =>
          m < qTot ∧ KindReachSem S ℓ b qStart qTot (m + 1) y.1)
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0, Expr.v2]) fun ρ hp => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          simp only [envTl_cons, envHd_cons] at hp; exact ⟨hp.1.1.1, hp.1.1.2.1⟩) ?_
      refine KSuppNF.caseOpt_gen _ (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
          rcases ρ with _ | ⟨_, _⟩; exact kindReachSem_succ hp.2.2) ?_
      refine KSuppNF.bind (KSuppNF.query_keyInd (R := fun _ y => (bEnc (rDec y)).length ≤ cap) _
        (by simp [mkAtomicTestSessionE, ExprOps, Expr.v1]) fun _ _ _ hy => hy) ?_
      refine KSuppNF.ite_gen _ ?_ (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact kindReachSem_succ hp.1.2.2)
      refine KSuppNF.bind (KSuppNF.query_keyInd (R := fun _ y => (bEnc (rDec y)).length ≤ cap) _
        (by simp [mkAtomicRevealSpkSkE, ExprOps, Expr.v1]) fun _ _ _ hy => hy) ?_
      refine KSuppNF.bind (KSuppNF.sample_pure (R := fun _ _ => True) _ _
        (by simp [ExprOps]) fun _ _ _ _ => trivial) ?_
      refine (hFin hbOn _).conseq (fun ρ hp => ?_) fun _ _ _ h => h
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
      exact ⟨hp.1.1.1.2.1, hp.1.1.1.2.2, hp.1.2, hp.1.1.2⟩
  · refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt)
        (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote) =>
        KindReachSem S ℓ b qStart qTot m y.2 ∧ KindAnsSemSm ℓ qTot m y.1)
      (((hStep _).and (hStepAns _)).conseq ?_ fun _ _ _ h => h)
      (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
        rcases ρ with _ | ⟨_, _⟩; exact ⟨hp.2.2, hp.2.1⟩)
    intro ρ hp
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
    simp only [envTl_cons, envHd_cons] at hp
    obtain ⟨⟨hm, hR, hQ⟩, hq⟩ := hp; exact ⟨hm, hR, hq ▸ hQ⟩
end ReachSemV2

/-! ## §6. `isZeroWork` & `KEOK` Combinators -/

section ZeroWorkAndKEOK
@[expose] def isZeroWork {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil
  | _, _, .nat 0 => true
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => isZeroWork a
  | _, _, .and a b | _, _, .eqN a b | _, _, .pair a b | _, _, .letE a b =>
      isZeroWork a && isZeroWork b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c =>
      isZeroWork a && isZeroWork b && isZeroWork c
  | _, _, _ => false

theorem isZeroWork_noOps {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      isZeroWork e = true → ExprOps (fun _ => False) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intro _; trivial
  | nat n => cases n with | zero => intro _; trivial | succ _ => intro h; exact Bool.noConfusion h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | len _ ih | tconst _ ih => exact ih
  | and _ _ ih1 ih2 | eqN _ _ ih1 ih2 | pair _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      intro h; simp only [isZeroWork, Bool.and_eq_true] at h; exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 =>
      intro h; simp only [isZeroWork, Bool.and_eq_true] at h
      exact ⟨ih1 h.1.1, ih2 h.1.2, ih3 h.2⟩
  | _ => intro h; simp [isZeroWork] at h

theorem isZeroWork_fits {S₀ : Sig} {O : Ops S₀} (w : ℕ) (h0 : Fits w 0)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      isZeroWork e = true → exprFitsW w enc e ρ := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intro _ _; trivial
  | nat n => cases n with | zero => intro _ _; exact h0 | succ _ => intro _ h; exact Bool.noConfusion h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | len _ ih | tconst _ ih => exact ih
  | and _ _ ih1 ih2 | eqN _ _ ih1 ih2 | pair _ _ ih1 ih2 =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h; exact ⟨ih1 ρ h.1, ih2 ρ h.2⟩
  | letE _ _ ih1 ih2 =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h; exact ⟨ih1 ρ h.1, ih2 _ h.2⟩
  | ite _ _ _ ih1 ih2 ih3 =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h
      refine ⟨ih1 ρ h.1.1, ?_⟩; split; exact ih2 ρ h.1.2; exact ih3 ρ h.2
  | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h
      refine ⟨ih1 ρ h.1.1, ?_⟩; split; exact ih2 _ h.1.2; exact ih3 _ h.2
  | _ => intro _ h; simp [isZeroWork] at h

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {qc : KindQC S ℓ w Pt MP hWin}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "AOp" => KAOp ℓ MP
local notation "AE" => AExpr ℓ MP
local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "eIR" => e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)
local notation "opW" => rkPureOpW ℓ Pt w
local notation "mRT" => modelRawTbl ℓ Pt (keyIndSpec S) MP

theorem KEOK.zeroWork {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    {P : Env Γ → Prop} (e : AE Γ t) (h : isZeroWork e = true)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) : KE P e Q B := by
  have h0 := isZeroWork_noOps e h
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  refine KEOK.pure e hpure (fun ρ _ _ => (exprFitsW_pureifyExpr e hpure ρ).2
      (isZeroWork_fits w (fits_of_lt64 hWin (by norm_num)) _ e ρ h))
    (fun ρ hp _ => hq ρ hp)
    (fun ρ _ _ => (exprWork_eq_zero_of_noOps _ _ ρ
      (exprOps_noOps_pureifyExpr _ hpure h0)).le.trans (Nat.zero_le B))

theorem KEOK.zeroWork_eq {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    {P : Env Γ → Prop} (e : AE Γ t) (h : isZeroWork e = true) {B : ℕ} :
    KE P e (fun ρ y => y = e.eval ρ) B := KEOK.zeroWork e h (fun _ _ => rfl)

theorem KEOK.some {Γ : KACtx ℓ Pt} {a : KATy ℓ Pt}
    {P : Env Γ → Prop} {ea : AE Γ a} {Qa : Env Γ → a.denote → Prop} {Ba : ℕ}
    (ha : KE P ea Qa Ba) : KE P (.some ea) (fun ρ y => ∃ x, y = some x ∧ Qa ρ x) Ba := by
  by_cases hq : qFree (mRT) (.some ea) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.some ea) hq
    unfold KEOK at ha ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hp] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.some ea) hp]
    refine KindOK.ret _ _ _ (fun ρ hP hρ => (kindOK_ret_unpack ha ρ hP hρ).1) (fun ρ hP hρ => by
        have hqa := (kindOK_ret_unpack ha ρ hP hρ).2.1
        rw [pureifyExpr_eval ea hp ρ] at hqa; rw [pureifyExpr_eval (.some ea) hp ρ]; exact ⟨_, rfl, hqa⟩)
      (fun ρ hP hρ => (kindOK_ret_unpack ha ρ hP hρ).2.2)
  · unfold KEOK
    rw [lowerKindE_some_nq S ℓ MP w (hwPos hWin) ea (Bool.eq_false_iff.2 hq)]
    refine (ha.bind (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by dsimp only [exprFitsW])
      (fun ρ' ⟨_, hqa⟩ _ => by rcases ρ' with _ | ⟨x, _⟩; exact ⟨x, rfl, hqa⟩)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KEOK.tabledSimple [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30) {Γ : KACtx ℓ Pt} (o : (AOp).Op)
    (ho : (mRT o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (hpost0 : isZeroWork (((mRT o).get ho).postE Γ) = true)
    (a : AE Γ ((AOp).dom o)) {P : Env Γ → Prop}
    {Qa : Env Γ → ((AOp).dom o).denote → Prop} {Q : Env Γ → ((AOp).cod o).denote → Prop}
    {Ba Bq : ℕ} (ha : KE P a Qa Ba) (hqry : ∀ ρ x, P ρ → Qa ρ x →
      qc.XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq ∧ Q_dom (.inl (.inl ⟨o, ho⟩)) x)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (kIface S ℓ w Pt MP hWin).cod (.inl (.inl ⟨o, ho⟩))
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y →
      Q ρ ((((mRT o).get ho).postE Γ).eval (.cons y (.cons x ρ)))) :
    KE P (.op o a) Q (Ba + Bq) := by
  refine KEOK.conseq (KEOK.tabledOp hWin hℓ hcap o ho hnh a (Ba := Ba) (Bq := Bq)
    (Bpost := 0) ha hqry fun ρ x y hP _ hqa _ _ hsy => by
      have hno := isZeroWork_noOps _ hpost0
      let pe := ((mRT o).get ho).postE Γ
      have hp : ExprOps IsPureE2EOp pe :=
        (exprOps_renameM _ _).2 (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho)
      refine ⟨(exprFitsW_pureifyExpr pe hp _).2
        (isZeroWork_fits w (fits_of_lt64 hWin (by norm_num)) _ pe _ hpost0), ?_, ?_⟩
      · rw [pureifyExpr_eval pe hp _]; exact hQ ρ x y hP hqa hsy
      · rw [exprWork_eq_zero_of_noOps _ _ _ (exprOps_noOps_pureifyExpr _ hp hno)])
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)

theorem KEOK.liftLet1 {argTy retTy : KETy ℓ} {Γ : KACtx ℓ Pt} {P : Env Γ → Prop}
    {argE : AE Γ (liftTy (Pt := Pt) argTy)}
    {bodyE : Expr (KEOp ℓ MP) [argTy] retTy}
    {Qa : Env Γ → (liftTy (Pt := Pt) argTy).denote → Prop}
    {Qb : Env [liftTy (Pt := Pt) argTy] → (liftTy (Pt := Pt) retTy).denote → Prop}
    {Q : Env Γ → (liftTy (Pt := Pt) retTy).denote → Prop} {Ba Bb : ℕ}
    (harg : KE P argE Qa Ba)
    (hbody : KE (fun ρ1 => ∃ ρ, P ρ ∧ Qa ρ (envHd ρ1)) (liftE2EExpr (Pt := Pt) bodyE) Qb Bb)
    (hq : ∀ ρ x y, P ρ → Qa ρ x → Qb (.cons x .nil) y → Q ρ y) :
    KE P (liftLet1E argE bodyE) Q (Ba + Bb) := by
  unfold liftLet1E; refine KEOK.letE harg ?_
  unfold KEOK at hbody ⊢; rw [Expr.wkTop1, lowerKindE_renameM]
  refine hbody.renameM _ fun ρ' ⟨hP, hQa⟩ hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, ⟨ρ, hP, hQa⟩, ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => by cases v with | zero => rfl | succ v => cases v), fun y hQb => hq ρ x y hP hQa hQb⟩

theorem KEOK.tabledOpLay [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30) {Γ : KACtx ℓ Pt} (o : (AOp).Op) (ho : (mRT o).isSome = true)
    (hnh : isNonHmacE2EOp o = true) (a : AE Γ ((AOp).dom o))
    {P : Env Γ → Prop} {Qa : Env Γ → ((AOp).dom o).denote → Prop}
    {Q : Env Γ → ((AOp).cod o).denote → Prop} {Ba Bq Bpost : ℕ} (ha : KE P a Qa Ba)
    (hqry : ∀ ρ x, P ρ → Qa ρ x →
      qc.XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq ∧ Q_dom (.inl (.inl ⟨o, ho⟩)) x)
    (hpost : ∀ ρ x y, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x → ValFitsW w (aEnc ℓ Pt) _ x →
      let codT := (kIface S ℓ w Pt MP hWin).cod (.inl (.inl ⟨o, ho⟩))
      ValFitsW w (aEnc ℓ Pt) codT y →
      (∀ hn : codT.NoTbl, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT hn) y).length ≤ e2eOpGuardCap ℓ o) →
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y →
      let pe := pureifyExpr (((mRT o).get ho).postE Γ)
        ((exprOps_renameM _ _).2 (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho))
      exprFitsW w (aEnc ℓ Pt) pe (.cons y (.cons x ρ)) ∧ Q ρ (pe.eval (.cons y (.cons x ρ))) ∧
        exprWork (opW) pe (.cons y (.cons x ρ)) ≤ Bpost) :
    KE P (.op o a) Q (Ba + Bq + Bpost) := by
  have hpPost : ExprOps IsPureE2EOp (((mRT o).get ho).postE Γ) :=
    (exprOps_renameM _ _).2 (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho)
  unfold KEOK; rw [lowerKindE_tabledOp S ℓ MP w (hwPos hWin) o ho a hpPost]
  refine (ha.bind ((KindOK.query (Be := 0) (Bq := Bq) _ Q_dom
    (rkSiteD S ℓ Pt MP w (hwPos hWin) qc) (.inl (.inl ⟨o, ho⟩)) (.var .zero)
    (Q := fun _ y =>
      let codT := (kIface S ℓ w Pt MP hWin).cod (.inl (.inl ⟨o, ho⟩))
      ValFitsW w (aEnc ℓ Pt) codT y ∧
        (∀ hn : codT.NoTbl, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT hn) y).length ≤ e2eOpGuardCap ℓ o) ∧
        Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y)
    (fun ρ' ⟨hP, hqa⟩ _ => by rcases ρ' with _ | ⟨x, ρ⟩; exact ⟨trivial, le_rfl, hqry ρ x hP hqa⟩)
    (fun _ _ _ y hA => ⟨compKindAnsPred_valFitsW MP hWin hℓ hcap (.inl (.inl ⟨o, ho⟩)) hnh _ y hA,
       compKindAnsPred_valFitsW MP hWin hℓ hcap (.inl (.inl ⟨o, ho⟩)) hnh _ y hA,
       fun _ => (compKindAnsPred_sat_op MP hWin o ho hnh _ y hA).1,
       (compKindAnsPred_sat_op MP hWin o ho hnh _ y hA).2⟩)).bind
    (KindOK.ret _ _ _ (B := Bpost) (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hly, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hly hsy).1)
      (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hly, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hly hsy).2.1)
      (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hly, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hly hsy).2.2)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

omit [BitCodec Pt] in
theorem pureifyComp_renameM {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₀ : Iface (atomicSig ℓ Pt) T₀} {Γ Δ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp AOp I₀ Γ t)
    (hc : CompOps IsPureE2EOp c) (hc' : CompOps IsPureE2EOp (c.renameM ξ)) :
    pureifyComp (c.renameM ξ) hc' = (pureifyComp c hc).renameM ξ := by
  dsimp only [pureifyComp]
  have hc1 := (PureifyOps.compOps_isInl_of_pure c hc).1
  have hc2 := PureifyOps.compOps_compUnInl c hc1 (PureifyOps.compOps_isInl_of_pure c hc).2
  have hm := (compOps_renameM (compUnInl c hc1) ξ).2 hc2
  have h1 := compUnInl_renameM ξ c hc1 (PureifyOps.compOps_isInl_of_pure _ hc').1
  have hStep : ∀ {O₁ O₂ : Ops (atomicSig ℓ Pt)} {c₁ c₂ : Comp (Ops.sum O₁ O₂) I₀ Δ t}
      (he : c₁ = c₂) (h₁ h₂), compUnInl c₁ h₁ = compUnInl c₂ h₂ := by rintro _ _ _ _ rfl _ _; rfl
  exact (hStep h1 _ hm).trans (compUnInl_renameM ξ (compUnInl c hc1) hc2 hm)

private theorem keok_bin_of_comb {Γ : KACtx ℓ Pt} {ta tb tr : KATy ℓ Pt} {P : Env Γ → Prop}
    {ea : AE Γ ta} {eb : AE Γ tb} (e : AE Γ tr)
    (comb : AE (tb :: ta :: Γ) tr) (hcomb : ExprOps IsPureE2EOp comb)
    {Qa : Env Γ → ta.denote → Prop} {Qb : Env Γ → tb.denote → Prop}
    {Ba Bb : ℕ} (ha : KE P ea Qa Ba) (hb : KE P eb Qb Bb) (hpure_sub : ∀ hq : qFree mRT e = true,
      let hp := isPureE2EOp_of_qFree (keyIndSpec S) MP e hq
      ∃ hpa : ExprOps IsPureE2EOp ea, ∃ hpb : ExprOps IsPureE2EOp eb,
        ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (pureifyExpr ea hpa) ρ →
          exprFitsW w (aEnc ℓ Pt) (pureifyExpr eb hpb) ρ →
          exprFitsW w (aEnc ℓ Pt) (pureifyExpr e hp) ρ ∧
          exprWork (opW) (pureifyExpr e hp) ρ ≤ exprWork (opW) (pureifyExpr ea hpa) ρ +
              exprWork (opW) (pureifyExpr eb hpb) ρ)
    (hlift : liftE eIR (modelE ℓ Pt (keyIndSpec S)) mRT (noStbl eIR) e =
      guardQ mRT e (.bind (liftE eIR (modelE ℓ Pt (keyIndSpec S)) mRT (noStbl eIR) ea)
        (.bind (Comp.wk1 (liftE eIR (modelE ℓ Pt (keyIndSpec S)) mRT (noStbl eIR) eb)) (.ret comb))))
    (hfit : ∀ ρ a b, P ρ → Qa ρ a → Qb ρ b →
      exprFitsW w (aEnc ℓ Pt) (pureifyExpr comb hcomb) (.cons b (.cons a ρ)))
    (hwork : ∀ ρ a b, exprWork (opW) (pureifyExpr comb hcomb) (.cons b (.cons a ρ)) ≤ 0) :
    KE P e (fun _ _ => True) (Ba + Bb) := by
  by_cases hq : qFree mRT e = true
  · obtain ⟨hpa, hpb, hsub⟩ := hpure_sub hq
    have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP e hq
    unfold KEOK at ha hb ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) eb hpb] at hb
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) e hp]
    refine KindOK.ret _ _ _ (fun ρ hP hρ => (hsub ρ hP hρ (kindOK_ret_unpack ha ρ hP hρ).1
        (kindOK_ret_unpack hb ρ hP hρ).1).1) (fun _ _ _ => trivial)
      (fun ρ hP hρ => (hsub ρ hP hρ (kindOK_ret_unpack ha ρ hP hρ).1 (kindOK_ret_unpack hb ρ hP hρ).1).2.trans
        (Nat.add_le_add (kindOK_ret_unpack ha ρ hP hρ).2.2 (kindOK_ret_unpack hb ρ hP hρ).2.2))
  · have hEq : Comp.inlR (withOpQ eIR (modelE ℓ Pt (keyIndSpec S)) mRT (noStbl eIR))
        (e2eRest ℓ Pt (keyIndSpec S)) (liftE eIR (modelE ℓ Pt (keyIndSpec S)) mRT (noStbl eIR) e) =
      .bind (Comp.inlR _ _ (liftE _ _ _ _ ea))
        (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb))) (.ret comb)) := by
      rw [hlift]; dsimp only [guardQ]; simp only [Bool.eq_false_iff.2 hq, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Comp.inlR, Comp.wk1]; rw [inlR_renameM]
    have hlow : HaltedKindSimBase.lowerKindE S ℓ MP w (hwPos hWin) e =
        .bind (HaltedKindSimBase.lowerKindE S ℓ MP w (hwPos hWin) ea)
          (.bind (HaltedKindSimBase.lowerKindE S ℓ MP w (hwPos hWin) eb).wk1 (.ret (pureifyExpr comb hcomb))) := by
      dsimp only [HaltedKindSimBase.lowerKindE]
      refine (pureifyComp_eq_of_eq hEq _ ⟨compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) ea,
        (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb), hcomb⟩).trans ?_
      dsimp only [pureifyComp, pureifyExpr, compUnInl]
      exact congrArg (Comp.bind _) (congrArg (Comp.bind · (.ret _))
        (pureifyComp_renameM (fun ⦃_⦄ v => .succ v) _ (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb)
          ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb))))
    unfold KEOK; rw [hlow]
    refine (ha.bind ((hb.renameM (Q' := fun ρ' y => Qb (envTl ρ') y) (fun ⦃_⦄ v => .succ v)
      (fun ρ' ⟨hP, _⟩ hρ' => by rcases ρ' with _ | ⟨_, ρ⟩; exact ⟨ρ, hP, hρ'.2, fun _ _ => rfl, fun _ h => h⟩)).bind
      (KindOK.ret _ _ _ (B := 0)
        (fun ρ'' ⟨⟨hP, hqa⟩, hqb⟩ _ => by rcases ρ'' with _ | ⟨b, _ | ⟨a, ρ⟩⟩; exact hfit ρ a b hP hqa hqb)
        (fun _ _ _ => trivial)
        (fun ρ'' _ _ => by rcases ρ'' with _ | ⟨b, _ | ⟨a, ρ⟩⟩; exact hwork ρ a b)))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KEOK.snocAtomic {Γ : KACtx ℓ Pt} {τ : KATy ℓ Pt}
    (K : ℕ) (hK : Fits w (K + 1)) {P : Env Γ → Prop} {xsE : AE Γ (.list τ)} {xE : AE Γ τ}
    {Qxs : Env Γ → List τ.denote → Prop} {Qx : Env Γ → τ.denote → Prop}
    {Bxs Bx : ℕ} (hxs : KE P xsE Qxs Bxs) (hx : KE P xE Qx Bx) :
    KE P (snocAtomicE K xsE xE) (fun _ _ => True) (Bxs + Bx) := by
  unfold snocAtomicE
  have h1 : Fits w 1 := fits_of_lt64 hWin (by decide)
  have hsing : KE P (.cons xE .nil) (fun _ _ => True) (Bx + 0) :=
    keok_bin_of_comb (.cons xE .nil) (.cons (.var (.succ .zero)) (.var .zero)) ⟨trivial, trivial⟩
      hx (KEOK.zeroWork_eq (B := 0) .nil rfl)
      (fun hq => ⟨(isPureE2EOp_of_qFree (keyIndSpec S) MP _ hq).1, trivial,
        fun _ _ _ hfa _ => ⟨⟨hfa, trivial, h1⟩, le_rfl⟩⟩)
      rfl (fun _ _ _ _ _ hl => by subst hl; exact ⟨trivial, trivial, h1⟩) (fun _ _ _ => le_rfl)
  refine KEOK.mono ?_ (show Bxs + (Bx + 0) ≤ Bxs + Bx by omega)
  exact keok_bin_of_comb (.appendL (K + 1) xsE (.cons xE .nil))
    (.appendL (K + 1) (.var (.succ .zero)) (.var .zero)) (by simp [ExprOps]) hxs hsing
    (fun hq => ⟨(isPureE2EOp_of_qFree (keyIndSpec S) MP _ hq).1,
      (isPureE2EOp_of_qFree (keyIndSpec S) MP _ hq).2,
      fun _ _ _ hfa hfb => ⟨⟨hK, hfa, hfb⟩, le_rfl⟩⟩)
    rfl (fun _ _ _ _ _ _ => by simp only [pureifyExpr, exprUnInl, exprFitsW]; exact ⟨hK, trivial, trivial⟩) (fun _ _ _ => le_rfl)
end ZeroWorkAndKEOK

/-! ## §7. Compact `PureBnd`, `staticPureBound`, & SPQR Tabled-Op Combinators -/

section PureBndEngine
/-- Pure expression fit-and-work certificate on precondition `P` at budget `B`. -/
@[expose] def PureBnd (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt} (e : AExpr ℓ MP Γ t) (P : Env Γ → Prop) (B : ℕ) : Prop :=
  ∃ hp : ExprOps IsPureE2EOp e, ∀ ρ, P ρ → exprFitsW w (aEnc ℓ Pt) (pureifyExpr e hp) ρ ∧
    exprWork (rkPureOpW ℓ Pt w) (pureifyExpr e hp) ρ ≤ B

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {qc : KindQC S ℓ w Pt MP hWin}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "AOp" => KAOp ℓ MP
local notation "ATy" => KATy ℓ Pt
local notation "ACtx" => KACtx ℓ Pt
local notation "AE" => AExpr ℓ MP
local notation "PB" => PureBnd ℓ w Pt MP
local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "KC" => KCOK S ℓ w cap MP hWin qc Q_dom
local notation "pF" => exprFitsW w (aEnc ℓ Pt)
local notation "pW" => exprWork (rkPureOpW ℓ Pt w)
local notation "opW" => rkPureOpW ℓ Pt w
local notation "aE" => aEnc ℓ Pt
local notation "POp" => atomicPureOps ℓ Pt

theorem KCOK.mono {Γ : ACtx} {t : ATy} {P : Env Γ → Prop} {c : Comp AOp (kTgt S ℓ Pt) Γ t}
    {Q : Env Γ → t.denote → Prop} {B B' : ℕ} (h : KC P c Q B) (hB : B ≤ B') : KC P c Q B' :=
  KCOK.conseq h (fun _ hp _ => hp) (fun _ _ _ _ hq => hq) hB

theorem PureBnd.toKEOK {Γ : ACtx} {t : ATy} {e : AE Γ t} {P : Env Γ → Prop} {B : ℕ}
    (h : PB e P B) : KE P e (fun ρ y => y = e.eval ρ) B :=
  KEOK.pure e h.1 (fun ρ hP _ => (h.2 ρ hP).1) (fun _ _ _ => rfl) (fun ρ hP _ => (h.2 ρ hP).2)

theorem PureBnd.toKEOK_post {Γ : ACtx} {t : ATy} {e : AE Γ t} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : PB e P B) (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KE P e Q B :=
  KEOK.conseq h.toKEOK (fun _ hp _ => hp) (fun ρ _ hp _ hy => hy ▸ hq ρ hp) le_rfl

theorem PureBnd.conseq {Γ : ACtx} {t : ATy} {e : AE Γ t} {P₁ P₂ : Env Γ → Prop} {B₁ B₂ : ℕ}
    (h : PB e P₁ B₁) (hP : ∀ ρ, P₂ ρ → P₁ ρ) (hB : B₁ ≤ B₂) : PB e P₂ B₂ :=
  ⟨h.1, fun ρ h2 => ⟨(h.2 ρ (hP ρ h2)).1, (h.2 ρ (hP ρ h2)).2.trans hB⟩⟩

theorem PureBnd.mono {Γ : ACtx} {t : ATy} {e : AE Γ t} {P : Env Γ → Prop} {B₁ B₂ : ℕ}
    (h : PB e P B₁) (hB : B₁ ≤ B₂) : PB e P B₂ :=
  h.conseq (fun _ hp => hp) hB

theorem PureBnd.zw (hWin : RAMWordWindow w) {Γ : ACtx} {t : ATy} {P : Env Γ → Prop}
    (e : AE Γ t) (h : isZeroWork e = true) : PB e P 0 := by
  have h0 := isZeroWork_noOps e h
  have hp : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  exact ⟨hp, fun ρ _ => ⟨(exprFitsW_pureifyExpr e hp ρ).2
    (isZeroWork_fits w (fits_of_lt64 hWin (by decide)) _ e ρ h),
    (exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr e hp h0)).le⟩⟩

theorem PureBnd.nat {Γ : ACtx} {P : Env Γ → Prop} (n : ℕ) (hn : Fits w n) :
    PB (.nat n : AE Γ .nat) P 0 := ⟨trivial, fun _ _ => ⟨hn, le_rfl⟩⟩

theorem PureBnd.snd {Γ : ACtx} {a b : ATy} {e : AE Γ (.prod a b)} {P : Env Γ → Prop} {B : ℕ}
    (h : PB e P B) : PB (.snd e) P B := h
theorem PureBnd.some {Γ : ACtx} {a : ATy} {e : AE Γ a} {P : Env Γ → Prop} {B : ℕ}
    (h : PB e P B) : PB (.some e) P B := h
theorem PureBnd.not {Γ : ACtx} {e : AE Γ .bool} {P : Env Γ → Prop} {B : ℕ}
    (h : PB e P B) : PB (.not e) P B := h

local macro "pb_bin_pf" ha:ident hb:ident : term =>
  `(⟨⟨$ha.1, $hb.1⟩, fun ρ hP => ⟨⟨($ha.2 ρ hP).1, ($hb.2 ρ hP).1⟩,
    Nat.add_le_add ($ha.2 ρ hP).2 ($hb.2 ρ hP).2⟩⟩)

theorem PureBnd.pair {Γ : ACtx} {a b : ATy} {ea : AE Γ a} {eb : AE Γ b}
    {P : Env Γ → Prop} {Ba Bb : ℕ} (ha : PB ea P Ba) (hb : PB eb P Bb) :
    PB (.pair ea eb) P (Ba + Bb) := pb_bin_pf ha hb

theorem PureBnd.eqN {Γ : ACtx} {ea eb : AE Γ .nat} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PB ea P Ba) (hb : PB eb P Bb) : PB (.eqN ea eb) P (Ba + Bb) := pb_bin_pf ha hb

theorem PureBnd.and {Γ : ACtx} {ea eb : AE Γ .bool} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PB ea P Ba) (hb : PB eb P Bb) : PB (.and ea eb) P (Ba + Bb) := pb_bin_pf ha hb

theorem PureBnd.take {Γ : ACtx} {a : ATy} {en : AE Γ .nat} {el : AE Γ (.list a)}
    {P : Env Γ → Prop} {Bn Bl : ℕ} (hn : PB en P Bn) (hl : PB el P Bl) :
    PB (.take en el) P (Bn + Bl) := pb_bin_pf hn hl

theorem PureBnd.add {Γ : ACtx} {ea eb : AE Γ .nat} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PB ea P Ba) (hb : PB eb P Bb)
    (hfit : ∀ ρ, P ρ → Fits w (ea.eval ρ + eb.eval ρ)) : PB (.add ea eb) P (Ba + Bb) := by
  refine ⟨⟨ha.1, hb.1⟩, fun ρ hP => ⟨⟨(ha.2 ρ hP).1, (hb.2 ρ hP).1, ?_⟩,
    Nat.add_le_add (ha.2 ρ hP).2 (hb.2 ρ hP).2⟩⟩
  change Fits w ((pureifyExpr ea ha.1).eval ρ + (pureifyExpr eb hb.1).eval ρ)
  rw [pureifyExpr_eval, pureifyExpr_eval]; exact hfit ρ hP

theorem PureBnd.mulK {Γ : ACtx} (k : ℕ) {ea : AE Γ .nat} {P : Env Γ → Prop} {Ba : ℕ}
    (hk : Fits w k) (ha : PB ea P Ba) (hfit : ∀ ρ, P ρ → Fits w (k * ea.eval ρ)) :
    PB (.mulK k ea) P Ba := by
  refine ⟨ha.1, fun ρ hP => ⟨⟨hk, (ha.2 ρ hP).1, ?_⟩, (ha.2 ρ hP).2⟩⟩
  change Fits w (k * (pureifyExpr ea ha.1).eval ρ); rw [pureifyExpr_eval]; exact hfit ρ hP

theorem PureBnd.divK {Γ : ACtx} (k : ℕ) {ea : AE Γ .nat} {P : Env Γ → Prop} {Ba : ℕ}
    (hk : Fits w k) (ha : PB ea P Ba) : PB (.divK k ea) P Ba :=
  ⟨ha.1, fun ρ hP => ⟨⟨hk, (ha.2 ρ hP).1⟩, (ha.2 ρ hP).2⟩⟩

theorem PureBnd.cons {Γ : ACtx} {a : ATy} {ex : AE Γ a} {el : AE Γ (.list a)}
    {P : Env Γ → Prop} {Bx Bl : ℕ} (hx : PB ex P Bx) (hl : PB el P Bl)
    (hfit : ∀ ρ, P ρ → Fits w ((el.eval ρ).length + 1)) : PB (.cons ex el) P (Bx + Bl) := by
  refine ⟨⟨hx.1, hl.1⟩, fun ρ hP => ⟨⟨(hx.2 ρ hP).1, (hl.2 ρ hP).1, ?_⟩,
    Nat.add_le_add (hx.2 ρ hP).2 (hl.2 ρ hP).2⟩⟩
  change Fits w (((pureifyExpr el hl.1).eval ρ).length + 1)
  rw [pureifyExpr_eval]; exact hfit ρ hP

theorem PureBnd.appendL {Γ : ACtx} {a : ATy} (K : ℕ) {ea eb : AE Γ (.list a)}
    {P : Env Γ → Prop} {Ba Bb : ℕ} (hK : Fits w K) (ha : PB ea P Ba) (hb : PB eb P Bb) :
    PB (.appendL K ea eb) P (Ba + Bb) :=
  ⟨⟨ha.1, hb.1⟩, fun ρ hP => ⟨⟨hK, (ha.2 ρ hP).1, (hb.2 ρ hP).1⟩,
    Nat.add_le_add (ha.2 ρ hP).2 (hb.2 ρ hP).2⟩⟩

theorem PureBnd.letE {Γ : ACtx} {a b : ATy} {ea : AE Γ a} {eb : AE (a :: Γ) b}
    {P : Env Γ → Prop} {Ba Bb : ℕ} (ha : PB ea P Ba)
    (hb : PB eb (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) Bb) :
    PB (.letE ea eb) P (Ba + Bb) := by
  refine ⟨⟨ha.1, hb.1⟩, fun ρ hP => ?_⟩
  have h1 := ha.2 ρ hP; have h2 := hb.2 (.cons (ea.eval ρ) ρ) ⟨hP, rfl⟩
  have hev := pureifyExpr_eval ea ha.1 ρ
  refine ⟨⟨h1.1, ?_⟩, ?_⟩
  · change exprFitsW w aE (pureifyExpr eb hb.1) (.cons ((pureifyExpr ea ha.1).eval ρ) ρ)
    rw [hev]; exact h2.1
  · change exprWork (opW) (pureifyExpr ea ha.1) ρ +
      exprWork (opW) (pureifyExpr eb hb.1) (.cons ((pureifyExpr ea ha.1).eval ρ) ρ) ≤ Ba + Bb
    rw [hev]; exact Nat.add_le_add h1.2 h2.2

private theorem PureBnd.letE_drop {Γ : ACtx} {a b : ATy} {ea : AE Γ a} {eb : AE (a :: Γ) b}
    {P : Env Γ → Prop} {Ba Bb : ℕ} (ha : PB ea P Ba) (hb : PB eb (fun _ => True) Bb) :
    PB (.letE ea eb) P (Ba + Bb) :=
  ha.letE (hb.conseq (fun _ _ => trivial) le_rfl)

theorem PureBnd.ite {Γ : ACtx} {t : ATy} {ec : AE Γ .bool} {ea eb : AE Γ t}
    {P : Env Γ → Prop} {Bc Ba Bb : ℕ} (hc : PB ec P Bc) (ha : PB ea P Ba) (hb : PB eb P Bb) :
    PB (.ite ec ea eb) P (Bc + max Ba Bb) := by
  refine ⟨⟨hc.1, ha.1, hb.1⟩, fun ρ hP => ?_⟩
  have h1 := hc.2 ρ hP; have h2a := ha.2 ρ hP; have h2b := hb.2 ρ hP
  change (pF (pureifyExpr ec hc.1) ρ ∧
      if (pureifyExpr ec hc.1).eval ρ = true then pF (pureifyExpr ea ha.1) ρ else pF (pureifyExpr eb hb.1) ρ) ∧
    pW (pureifyExpr ec hc.1) ρ + max (pW (pureifyExpr ea ha.1) ρ) (pW (pureifyExpr eb hb.1) ρ) ≤ Bc + max Ba Bb
  rw [pureifyExpr_eval ec hc.1 ρ]
  exact ⟨⟨h1.1, by split; exact h2a.1; exact h2b.1⟩, by have := h1.2; have := h2a.2; have := h2b.2; omega⟩

theorem PureBnd.caseOpt {Γ : ACtx} {a t : ATy} {ee : AE Γ (.opt a)} {en : AE Γ t}
    {es : AE (a :: Γ) t} {P : Env Γ → Prop} {Be Bn Bs : ℕ} (he : PB ee P Be)
    (hn : PB en (fun ρ => P ρ ∧ ee.eval ρ = none) Bn)
    (hs : PB es (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = Option.some (envHd ρ')) Bs) :
    PB (.caseOpt ee en es) P (Be + max Bn Bs) := by
  refine ⟨⟨he.1, hn.1, hs.1⟩, fun ρ hP => ?_⟩
  have h1 := he.2 ρ hP; have hev := pureifyExpr_eval ee he.1 ρ
  dsimp only [pureifyExpr, exprUnInl, exprFitsW, exprWork] at h1 ⊢; dsimp only [pureifyExpr, exprUnInl] at hev; rw [hev]
  cases hev0 : ee.eval ρ with
  | none =>
      have h2 := hn.2 ρ ⟨hP, hev0⟩; dsimp only [pureifyExpr, exprUnInl] at h2
      exact ⟨⟨h1.1, h2.1⟩, by have := h1.2; have := h2.2; dsimp only [Option.elim]; omega⟩
  | some x =>
      have h2 := hs.2 (.cons x ρ) ⟨hP, hev0⟩; dsimp only [pureifyExpr, exprUnInl] at h2
      exact ⟨⟨h1.1, h2.1⟩, by have := h1.2; have := h2.2; dsimp only [Option.elim]; omega⟩

theorem PureBnd.caseSum {Γ : ACtx} {a b t : ATy} {ee : AE Γ (.sum a b)}
    {el : AE (a :: Γ) t} {er : AE (b :: Γ) t} {P : Env Γ → Prop} {Be Bl Br : ℕ} (he : PB ee P Be)
    (hl : PB el (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = .inl (envHd ρ')) Bl)
    (hr : PB er (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = .inr (envHd ρ')) Br) :
    PB (.caseSum ee el er) P (Be + max Bl Br) := by
  refine ⟨⟨he.1, hl.1, hr.1⟩, fun ρ hP => ?_⟩
  have h1 := he.2 ρ hP; have hev := pureifyExpr_eval ee he.1 ρ
  dsimp only [pureifyExpr, exprUnInl, exprFitsW, exprWork] at h1 ⊢; dsimp only [pureifyExpr, exprUnInl] at hev; rw [hev]
  cases hev0 : ee.eval ρ with
  | inl x =>
      have h2 := hl.2 (.cons x ρ) ⟨hP, hev0⟩; dsimp only [pureifyExpr, exprUnInl] at h2
      exact ⟨⟨h1.1, h2.1⟩, by have := h1.2; have := h2.2; dsimp only [Sum.elim]; omega⟩
  | inr y =>
      have h2 := hr.2 (.cons y ρ) ⟨hP, hev0⟩; dsimp only [pureifyExpr, exprUnInl] at h2
      exact ⟨⟨h1.1, h2.1⟩, by have := h1.2; have := h2.2; dsimp only [Sum.elim]; omega⟩

theorem PureBnd.atomicOp (hWin : RAMWordWindow w) {Γ : ACtx} (o : AtomicPureOp)
    (a : AE Γ ((POp).dom o)) {P : Env Γ → Prop} {Ba Bo : ℕ} (ha : PB a P Ba)
    (hvf : ∀ ρ, P ρ → ValFitsW w aE ((POp).cod o) ((POp).eval o (a.eval ρ)))
    (hio : ∀ ρ, P ρ → (POp).ioW o (a.eval ρ) ≤ 2 ^ 40)
    (hwork : ∀ ρ, P ρ → opW o (a.eval ρ) ≤ Bo) :
    PB (Expr.op (O := AOp) (.inl (.inl o)) a) P (Ba + Bo) := by
  refine ⟨⟨trivial, ha.1⟩, fun ρ hP => ?_⟩
  have h1 := ha.2 ρ hP
  change (pF (pureifyExpr a ha.1) ρ ∧
      ValFitsW w aE ((POp).cod o) ((POp).eval o ((pureifyExpr a ha.1).eval ρ)) ∧
      Fits w (opFitsK * w * ((POp).ioW o ((pureifyExpr a ha.1).eval ρ) + 1))) ∧
    pW (pureifyExpr a ha.1) ρ + opW o ((pureifyExpr a ha.1).eval ρ) ≤ Ba + Bo
  rw [pureifyExpr_eval a ha.1 ρ]
  exact ⟨⟨h1.1, hvf ρ hP, fits_opFitsK_of_le40 hWin (hio ρ hP)⟩, Nat.add_le_add h1.2 (hwork ρ hP)⟩

theorem foldr_inv_len {α β : Type} (f : α → β → β) (z : β) (Inv : ℕ → β → Prop)
    (hz : Inv 0 z) (hstep : ∀ x m acc, Inv m acc → Inv (m + 1) (f x acc)) :
    ∀ xs : List α, Inv xs.length (xs.foldr f z)
  | [] => hz
  | x :: xs => hstep x xs.length _ (foldr_inv_len f z Inv hz hstep xs)

private theorem foldrX_le_of_inv {α β : Type} (f : α → β → β) (g : α → β → ℕ)
    (z : β) (Inv : ℕ → β → Prop) (Bf K : ℕ) (hz : Inv 0 z)
    (hstep : ∀ x m acc, m < K → Inv m acc → Inv (m + 1) (f x acc))
    (hg : ∀ x m acc, m < K → Inv m acc → g x acc ≤ Bf) : ∀ xs : List α, xs.length ≤ K →
      Inv xs.length (xs.foldr f z) ∧ foldrX f g xs z ≤ xs.length * Bf
  | [], _ => ⟨hz, Nat.zero_le _⟩
  | x :: xs, hlen => by
      have hlt : xs.length < K := by simp only [List.length_cons] at hlen; omega
      obtain ⟨hinv, hwx⟩ := foldrX_le_of_inv f g z Inv Bf K hz hstep hg xs (le_of_lt hlt)
      have := hg x xs.length _ hlt hinv
      exact ⟨hstep x xs.length _ hlt hinv, by simp only [foldrX, List.length_cons, Nat.succ_mul]; omega⟩

theorem PureBnd.foldrB_inv {Γ : KACtx ℓ Pt} {a b : KATy ℓ Pt} (K : ℕ) (hK : Fits w K)
    {el : AE Γ (.list a)} {ez : AE Γ b} {ef : AE (a :: b :: Γ) b}
    {P : Env Γ → Prop} {Bl Bz Bf : ℕ} (Inv : Env Γ → ℕ → b.denote → Prop)
    (hl : PB el P Bl) (hz : PB ez P Bz) (hz_inv : ∀ ρ, P ρ → Inv ρ 0 (ez.eval ρ))
    (hf_step : ∀ ρ x m acc, P ρ → m < K → Inv ρ m acc →
      Inv ρ (m + 1) (ef.eval (.cons x (.cons acc ρ))))
    (hf : PB ef (fun ρ' => ∃ m < K, P (envTl (envTl ρ')) ∧
      Inv (envTl (envTl ρ')) m (envHd (envTl ρ'))) Bf) :
    PB (.foldrB K el ez ef) P (Bl + Bz + K * Bf) := by
  obtain ⟨hpl, hbl⟩ := hl; obtain ⟨hpz, hbz⟩ := hz; obtain ⟨hpf, hbf⟩ := hf
  refine ⟨⟨hpl, hpz, hpf⟩, fun ρ hP => ?_⟩
  have hevl := pureifyExpr_eval el hpl ρ; have hevz := pureifyExpr_eval ez hpz ρ
  have hfold_eq : ∀ s : List a.denote,
      s.foldr (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ))) (ez.eval ρ) =
      s.foldr (fun y acc => ef.eval (.cons y (.cons acc ρ))) (ez.eval ρ) :=
    fun s => by congr 1; funext y acc; exact pureifyExpr_eval ef hpf _
  have htake_len : ((el.eval ρ).take K).length ≤ K := by simp only [List.length_take]; omega
  refine ⟨⟨hK, (hbl ρ hP).1, (hbz ρ hP).1, ?_⟩, ?_⟩
  · intro j x hj
    change (List.take K ((pureifyExpr el hpl).eval ρ))[j]? = Option.some x at hj
    change exprFitsW w aE (pureifyExpr ef hpf) (.cons x (.cons
      ((List.drop (j + 1) (List.take K ((pureifyExpr el hpl).eval ρ))).foldr
        (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ)))
        ((pureifyExpr ez hpz).eval ρ)) ρ))
    rw [hevl] at hj ⊢; rw [hevz]
    have hjlt : j < ((el.eval ρ).take K).length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj; cases hj
    set suf := ((el.eval ρ).take K).drop (j + 1)
    have hsuf_lt : suf.length < K := by simp only [suf, List.length_drop]; omega
    rw [hfold_eq suf]
    have hinv := (foldrX_le_of_inv (fun y acc => ef.eval (.cons y (.cons acc ρ)))
      (fun _ _ => 0) (ez.eval ρ) (Inv ρ) 0 K (hz_inv ρ hP)
      (fun y m acc hm hi => hf_step ρ y m acc hP hm hi) (fun _ _ _ _ _ => le_rfl)
      suf (le_of_lt hsuf_lt)).1
    exact (hbf (.cons x (.cons _ ρ)) ⟨suf.length, hsuf_lt, by dsimp only [envTl]; exact hP,
      by dsimp only [envTl, envHd]; exact hinv⟩).1
  · change exprWork (opW) (pureifyExpr el hpl) ρ + exprWork (opW) (pureifyExpr ez hpz) ρ +
      foldrX (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ)))
        (fun y acc => exprWork (opW) (pureifyExpr ef hpf) (.cons y (.cons acc ρ)))
        (((pureifyExpr el hpl).eval ρ).take K) ((pureifyExpr ez hpz).eval ρ) ≤ Bl + Bz + K * Bf
    have := (hbl ρ hP).2; have := (hbz ρ hP).2
    have hfx := (foldrX_le_of_inv (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ)))
      (fun y acc => exprWork (opW) (pureifyExpr ef hpf) (.cons y (.cons acc ρ)))
      (ez.eval ρ) (Inv ρ) Bf K (hz_inv ρ hP)
      (fun y m acc hm hi => by rw [pureifyExpr_eval ef hpf]; exact hf_step ρ y m acc hP hm hi)
      (fun y m acc hm hi => (hbf (.cons y (.cons acc ρ)) ⟨m, hm, hP, hi⟩).2)
      ((el.eval ρ).take K) htake_len).2
    have := Nat.mul_le_mul_right Bf htake_len
    rw [hevl, hevz]; omega

/-- Upper bound on `rkPureOpW` for fixed-width / small `AtomicPureOp`s. -/
@[expose] def smallPureOpWork (o : AtomicPureOp) : Option ℕ :=
  AtomicPureOp.casesOn (motive := fun _ => Option ℕ) o
    (fun k v => if Nat.ble k.val 64 && Nat.ble v.length 64 then
      some (1600 * (k.val + v.length + 5)) else none)
    (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun _ _ => none)
    (fun _ => none) (fun _ => none) (fun _ => none) (fun _ _ => none) none
    (fun k v => if Nat.ble k.val 64 && Nat.ble v.length 64 then
      some (1600 * (k.val + v.length + 5)) else none)
    (fun _ _ => none) none none (fun _ _ => none) (fun _ _ => none)
    (fun _ _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ _ => none) (fun _ _ => none) (fun _ => none) (fun _ => none)
    (fun _ => some 4800) none (some 56000) (some 8000) (some 8000) (some 8000)
    (fun _ => some 4800) none (some 17600) (some 8000) (some 8000)
    (fun _ => some 4800) none (some 56000) (some 8000) (some 8000) (some 8000)
    (some 8000) none
    (fun _ => some 6400) none (some 107200) (some 9600) (some 9600) (some 9600)
    (some 9600) (some 8000)
    none none (fun _ => none) (fun _ => none) (fun _ => none) none none none none
    (fun _ => some 9600) (some 9600) (some 57600) none (some 57600) none
    (fun _ => some 11200) none none none none (some 12800) none none none (some 12800)
    none none none none none none none none none none none none none none none none
    none none none none none

@[expose] def optAdd (a b : Option ℕ) : Option ℕ :=
  Option.casesOn a none fun x => Option.casesOn b none fun y => some (x + y)

@[expose] def optMax (a b : Option ℕ) : Option ℕ :=
  Option.casesOn a none fun x => Option.casesOn b none fun y => some (max x y)

@[expose] def optMul (k : ℕ) (a : Option ℕ) : Option ℕ :=
  Option.casesOn a none fun x => some (k * x)

/-- Computable static pure fit-and-work checker on `Expr (atomicE2EOps ...)`. -/
@[expose] noncomputable def staticPureBound {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {Γ : KACtx ℓ Pt}
    {t : KATy ℓ Pt} (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) : Option ℕ :=
  Expr.rec (motive := fun _ _ _ => Option ℕ)
    (var := fun _ => some 0) (unit := some 0) (bool := fun _ => some 0)
    (nat := fun n => if Nat.ble n 1000000000 then some 0 else none)
    (add := fun _ _ _ _ => none) (sub := fun _ _ a b => optAdd a b)
    (mulK := fun _ _ _ => none)
    (divK := fun k _ a => if Nat.ble k 1000000000 then a else none)
    (modK := fun k _ a => if Nat.ble k 1000000000 then a else none)
    (lt := fun _ _ a b => optAdd a b) (eqN := fun _ _ a b => optAdd a b)
    (not := fun _ a => a) (and := fun _ _ a b => optAdd a b)
    (ite := fun _ _ _ c a b => optAdd c (optMax a b))
    (pair := fun _ _ a b => optAdd a b) (fst := fun _ a => a)
    (snd := fun _ a => a) (inl := fun _ a => a) (inr := fun _ a => a)
    (none := some 0) (some := fun _ a => a)
    (caseOpt := fun _ _ _ c a b => optAdd c (optMax a b))
    (caseSum := fun _ _ _ c a b => optAdd c (optMax a b))
    (letE := fun _ _ a b => optAdd a b)
    (op := fun o _ a => Sum.casesOn o
      (fun o1 => Sum.casesOn o1 (fun op => optAdd a (smallPureOpWork op)) (fun _ => none))
      (fun _ => none))
    (nil := some 0) (cons := fun _ _ _ _ => none) (len := fun _ a => a)
    (take := fun _ _ a b => optAdd a b)
    (appendL := fun K _ _ a b => if Nat.ble K 1000000000 then optAdd a b else none)
    (findB := fun K _ _ l p => if Nat.ble K 1000000000 then optAdd l (optMul K p) else none)
    (anyB := fun K _ _ l p => if Nat.ble K 1000000000 then optAdd l (optMul K p) else none)
    (mapB := fun K _ _ l p => if Nat.ble K 1000000000 then optAdd l (optMul K p) else none)
    (foldrB := fun K _ _ _ l z f =>
      if Nat.ble K 1000000000 then optAdd (optAdd l z) (optMul K f) else none)
    (tconst := fun _ a => a) (tget := fun _ _ a b => optAdd a b)
    (tset := fun _ _ _ m i a => optAdd (optAdd m i) a) e

private theorem optAdd_eq_some {a b : Option ℕ} {n : ℕ} (h : optAdd a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ x + y = n := by
  cases a <;> cases b <;> cases h; exact ⟨_, _, rfl, rfl, rfl⟩

private theorem optMax_eq_some {a b : Option ℕ} {n : ℕ} (h : optMax a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ max x y = n := by
  cases a <;> cases b <;> cases h; exact ⟨_, _, rfl, rfl, rfl⟩

private theorem optMul_eq_some {k : ℕ} {a : Option ℕ} {n : ℕ}
    (h : optMul k a = some n) : ∃ x, a = some x ∧ k * x = n := by
  cases a <;> cases h; exact ⟨_, rfl, rfl⟩

private theorem fits_of_ble_1G {w n : ℕ} (hWin : RAMWordWindow w)
    (h : Nat.ble n 1000000000 = true) : Fits w n :=
  fits_of_lt64 hWin (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h) (by decide))

private theorem valFits_bv {w n : ℕ} (hWin : RAMWordWindow w)
    (hn : Nat.ble n 512 = true) (v : BitVec n) : Fits w (bEnc v).length := by
  rw [encode_bv_length]
  exact fits_of_lt64 hWin (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hn) (by decide))

private theorem valFits_pu32 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (v : UInt32) : ValFitsW w (aEnc ℓ Pt) PU32 v := by
  change Fits w (bEnc v).length
  have hl : (bEnc v).length = 32 := List.length_ofFn
  rw [hl]; exact fits_of_lt64 hWin (by decide)

private abbrev SmallOpOK (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (o : AtomicPureOp) (Bo : ℕ) (x : ((atomicPureOps ℓ Pt).dom o).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x) ∧
  (atomicPureOps ℓ Pt).ioW o x ≤ 2 ^ 40 ∧ rkPureOpW ℓ Pt w o x ≤ Bo

private theorem smallOp_const {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : AtomicPureOp) (cCost cIo cBo Bo : ℕ) (hBo : some cBo = some Bo)
    (x : ((atomicPureOps ℓ Pt).dom o).denote)
    (hvf : ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x))
    (hc : (atomicPureOps ℓ Pt).cost o = cCost) (hio : (atomicPureOps ℓ Pt).ioW o x = cIo)
    (hsz : compSz ℓ Pt w o x = (atomicPureOps ℓ Pt).ioW o x)
    (hle : Nat.ble cIo 100 = true) (hw : Nat.ble (1600 * cCost + 1600 * cIo) cBo = true) :
    SmallOpOK ℓ w Pt o Bo x := by
  cases hBo
  refine ⟨hvf, hio ▸ (Nat.le_of_ble_eq_true hle).trans (by decide),
    (rkPureOpW_le_1600 ℓ Pt w o x).trans ?_⟩
  rw [hc, hsz, hio]; exact Nat.le_of_ble_eq_true hw

private theorem smallOp_toNat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : AtomicPureOp) (cCost k cBo Bo : ℕ) (hBo : some cBo = some Bo)
    (x : ((atomicPureOps ℓ Pt).dom o).denote) (n : ℕ) (hn : n < 2 ^ k) (hk : Nat.ble k 64 = true)
    (hvf : ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x))
    (hc : (atomicPureOps ℓ Pt).cost o = cCost)
    (hio : (atomicPureOps ℓ Pt).ioW o x = 1 + (bits n / 256 + 1))
    (hsz : compSz ℓ Pt w o x = (atomicPureOps ℓ Pt).ioW o x)
    (hw : Nat.ble (1600 * cCost + 3200) cBo = true) : SmallOpOK ℓ w Pt o Bo x := by
  cases hBo
  have hk' := Nat.le_of_ble_eq_true hk; have hw' := Nat.le_of_ble_eq_true hw
  have hb := (bits_le_of_le_pow (le_of_lt hn)).trans (Nat.add_le_add_right hk' 1)
  have hd : bits n / 256 = 0 := Nat.div_eq_of_lt (by omega)
  refine ⟨hvf, by rw [hio, hd]; decide, (rkPureOpW_le_1600 ℓ Pt w o x).trans ?_⟩
  rw [hc, hsz, hio, hd]; omega

private theorem lt64_2p8 : 2 ^ 8 < 2 ^ 64 := by decide
private theorem lt64_2p32 : 2 ^ 32 < 2 ^ 64 := by decide

private theorem smallOp_lit_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : AtomicPureOp) (k len Bo : ℕ)
    (h : (if Nat.ble k 64 && Nat.ble len 64 then some (1600 * (k + len + 5)) else none) = some Bo)
    (hdom : ((atomicPureOps ℓ Pt).dom o).denote = Unit)
    (hvf : len ≤ 64 → ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o (hdom ▸ ())))
    (hio : (atomicPureOps ℓ Pt).ioW o (hdom ▸ ()) = 1 + ((len + 31) / 32 + 1))
    (hc : (atomicPureOps ℓ Pt).cost o = k + len)
    (hsz : compSz ℓ Pt w o (hdom ▸ ()) = (atomicPureOps ℓ Pt).ioW o (hdom ▸ ())) :
    SmallOpOK ℓ w Pt o Bo (hdom ▸ ()) := by
  split at h
  · rename_i hcnd; cases h
    have hk' := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.1 hcnd).1
    have hv' := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.1 hcnd).2
    refine ⟨hvf hv', by rw [hio]; omega, (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_⟩
    rw [hc, hsz, hio]; omega
  · cases h

private theorem smallOp_bv256_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : AtomicPureOp) (Bo : ℕ) (h : some 57600 = some Bo)
    (x : ((atomicPureOps ℓ Pt).dom o).denote) (len : ℕ) (hl : len = 32)
    (hvf : len = 32 → ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x))
    (hio : (atomicPureOps ℓ Pt).ioW o x = 1 + (len + 31) / 32 + 1)
    (hc : (atomicPureOps ℓ Pt).cost o = 32 := by rfl)
    (hsz : compSz ℓ Pt w o x = (atomicPureOps ℓ Pt).ioW o x := by rfl) :
    SmallOpOK ℓ w Pt o Bo x :=
  smallOp_const o 32 3 57600 Bo h x (hvf hl) hc (by rw [hio, hl]) hsz rfl rfl

private theorem smallPureOpWork_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (o : AtomicPureOp) {Bo : ℕ}
    (h : smallPureOpWork o = some Bo) (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    SmallOpOK ℓ w Pt o Bo x := by
  let n0 {β : Type} {P : β → Prop} (h : none = some Bo) (x : β) : P x := nomatch h
  let n1 {α : Type} {β : α → Type} {P : ∀ a, β a → Prop} (a : α) (h : none = some Bo)
    (x : β a) : P a x := nomatch h
  let n2 {α γ : Type} {β : α → γ → Type} {P : ∀ a b, β a b → Prop} (a : α) (b : γ)
    (h : none = some Bo) (x : β a b) : P a b x := nomatch h
  let bv {n : ℕ} (v : BitVec n) (hn : Nat.ble n 512 = true := by decide) := valFits_bv hWin hn v
  let pu (v : UInt32) := valFits_pu32 (ℓ := ℓ) (Pt := Pt) hWin v
  let sc (o : AtomicPureOp) (c i b : ℕ) (h : some b = some Bo) (x)
      (hvf : ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x))
      (hc : (atomicPureOps ℓ Pt).cost o = c := by rfl)
      (hi : (atomicPureOps ℓ Pt).ioW o x = i := by rfl)
      (hs : compSz ℓ Pt w o x = (atomicPureOps ℓ Pt).ioW o x := by rfl)
      (hl : Nat.ble i 100 = true := by decide)
      (hw : Nat.ble (1600 * c + 1600 * i) b = true := by decide) :=
    smallOp_const (ℓ := ℓ) (w := w) (Pt := Pt) o c i b Bo h x hvf hc hi hs hl hw
  revert h x
  exact AtomicPureOp.casesOn
    (motive := fun o => smallPureOpWork o = some Bo → ∀ x, SmallOpOK ℓ w Pt o Bo x) o
    (fun k v h _ => smallOp_lit_ok (.pbytesLit k v) k.val v.length Bo h rfl
      (fun hv => fits_of_lt64 hWin (by rw [aEnc_pbytes_length]; change 9 * v.length + 1 < 2 ^ 64; omega))
      rfl rfl rfl) n2 n2 n2 n2 n1 n1 n1 n2 n0
    (fun k v h _ => smallOp_lit_ok (.bytesLit k v) k.val v.length Bo h rfl
      (fun hv => fits_of_lt64 hWin (by rw [aEnc_bytes_length]; change 9 * v.length + 1 < 2 ^ 64; omega))
      rfl rfl rfl) n2 n0 n0 n2 n2 n2 n1 n1 n1 n2 n2 n1 n1
    (fun k h x => sc _ 1 2 4800 h x (pu k)) n0
    (fun h x => smallOp_toNat .pu32ToNat 32 32 56000 Bo h x x.toNat x.toBitVec.isLt rfl
      (fits_of_lt64 hWin (lt_trans x.toBitVec.isLt lt64_2p32)) rfl rfl rfl rfl)
    (fun h x => sc _ 1 4 8000 h x trivial) (fun h x => sc _ 1 2 8000 h x (bv _))
    (fun h x => sc _ 1 2 8000 h x (pu _)) (fun v h x => sc _ 1 2 4800 h x (bv v)) n0
    (fun h x => smallOp_toNat .u8ToNat 8 8 17600 Bo h x x.toNat x.isLt rfl
      (fits_of_lt64 hWin (lt_trans x.isLt lt64_2p8)) rfl rfl rfl rfl)
    (fun h x => sc _ 1 4 8000 h x trivial) (fun h x => sc _ 1 4 8000 h x trivial)
    (fun v h x => sc _ 1 2 4800 h x (bv v)) n0
    (fun h x => smallOp_toNat .u32ToNat 32 32 56000 Bo h x x.toNat x.isLt rfl
      (fits_of_lt64 hWin (lt_trans x.isLt lt64_2p32)) rfl rfl rfl rfl)
    (fun h x => sc _ 1 4 8000 h x trivial) (fun h x => sc _ 1 4 8000 h x trivial)
    (fun h x => sc _ 1 4 8000 h x (bv _)) (fun h x => sc _ 1 4 8000 h x (bv _)) n0
    (fun v h x => sc _ 2 2 6400 h x (bv v)) n0
    (fun h x => smallOp_toNat .u64ToNat 64 64 107200 Bo h x x.toNat x.isLt rfl
      (fits_of_lt64 hWin x.isLt) rfl rfl rfl rfl)
    (fun h x => sc _ 2 4 9600 h x trivial) (fun h x => sc _ 2 4 9600 h x trivial)
    (fun h x => sc _ 2 4 9600 h x (bv _)) (fun h x => sc _ 2 4 9600 h x (bv _))
    (fun h x => sc _ 1 2 8000 h x (bv _)) n0 n0 n1 n1 n1 n0 n0 n0 n0
    (fun v h x => sc _ 2 2 9600 h x (bv v)) (fun h x => sc _ 2 4 9600 h x trivial)
    (fun h x => smallOp_bv256_ok .bv256ToPbytes32 Bo h x (_root_.SignalPqxdh.word256ToBytes x).length
      List.length_ofFn (fun hl => fits_of_lt64 hWin (by
        rw [aEnc_pbytes_length]; change 9 * (_root_.SignalPqxdh.word256ToBytes x).length + 1 < 2 ^ 64; rw [hl]; decide)) rfl)
    n0
    (fun h x => smallOp_bv256_ok .bv256ToBytes32 Bo h x (CryptoGames.HMAC.keyToBytes32 x).length
      List.length_ofFn (fun hl => fits_of_lt64 hWin (by
        rw [aEnc_bytes_length]; change 9 * (CryptoGames.HMAC.keyToBytes32 x).length + 1 < 2 ^ 64; rw [hl]; decide)) rfl)
    n0 (fun v h x => sc _ 3 3 11200 h x (bv v)) n0 n0 n0 n0
    (fun h x => sc _ 2 6 12800 h x trivial) n0 n0 n0
    (fun h x => sc _ 2 6 12800 h x trivial)
    n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0 n0

theorem PureBnd.ofStatic (hWin : RAMWordWindow w) {Γ : KACtx ℓ Pt}
    {t : KATy ℓ Pt} {P : Env Γ → Prop} (e : AE Γ t) {B : ℕ}
    (h : staticPureBound e = Option.some B) : PB e P B := by
  induction e generalizing B with
  | var _ | unit | bool _ | none | nil =>
      cases h; exact ⟨trivial, fun _ _ => ⟨trivial, le_rfl⟩⟩
  | nat n =>
      dsimp only [staticPureBound] at h; split at h
      · cases h; exact ⟨trivial, fun _ _ => ⟨fits_of_ble_1G hWin ‹_›, le_rfl⟩⟩
      · cases h
  | add _ _ | mulK _ _ | cons _ _ => cases h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih
  | len _ ih | tconst _ ih => exact ih h
  | divK k _ ih | modK k _ ih =>
      dsimp only [staticPureBound] at h; split at h
      · obtain ⟨hpa, hba⟩ := ih h
        exact ⟨hpa, fun ρ hP => ⟨⟨fits_of_ble_1G hWin ‹_›, (hba ρ hP).1⟩, (hba ρ hP).2⟩⟩
      · cases h
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb =>
      obtain ⟨_, _, h1, h2, rfl⟩ := optAdd_eq_some h
      obtain ⟨hpa, hba⟩ := iha h1; obtain ⟨hpb, hbb⟩ := ihb h2
      exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩,
        Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩
  | letE _ _ iha ihb =>
      obtain ⟨_, _, h1, h2, rfl⟩ := optAdd_eq_some h
      exact (iha h1).letE_drop (ihb h2)
  | ite _ _ _ ihc iha ihb =>
      obtain ⟨_, _, h1, hm, rfl⟩ := optAdd_eq_some h
      obtain ⟨_, _, h2, h3, rfl⟩ := optMax_eq_some hm
      exact (ihc h1).ite (iha h2) (ihb h3)
  | caseOpt _ _ _ ihc iha ihb =>
      obtain ⟨_, _, h1, hm, rfl⟩ := optAdd_eq_some h
      obtain ⟨_, _, h2, h3, rfl⟩ := optMax_eq_some hm
      exact (ihc h1).caseOpt ((iha h2).conseq (fun _ _ => trivial) le_rfl)
        ((ihb h3).conseq (fun _ _ => trivial) le_rfl)
  | caseSum _ _ _ ihc iha ihb =>
      obtain ⟨_, _, h1, hm, rfl⟩ := optAdd_eq_some h
      obtain ⟨_, _, h2, h3, rfl⟩ := optMax_eq_some hm
      exact (ihc h1).caseSum ((iha h2).conseq (fun _ _ => trivial) le_rfl)
        ((ihb h3).conseq (fun _ _ => trivial) le_rfl)
  | op o _ ih =>
      rcases o with (o | _) | _
      · obtain ⟨_, _, h1, ho, rfl⟩ := optAdd_eq_some h
        exact PureBnd.atomicOp hWin o _ (ih h1) (fun _ _ => (smallPureOpWork_ok hWin o ho _).1)
          (fun _ _ => (smallPureOpWork_ok hWin o ho _).2.1)
          (fun _ _ => (smallPureOpWork_ok hWin o ho _).2.2)
      · cases h
      · cases h
  | appendL K _ _ iha ihb =>
      dsimp only [staticPureBound] at h; split at h
      · obtain ⟨_, _, h1, h2, rfl⟩ := optAdd_eq_some h
        exact PureBnd.appendL K (fits_of_ble_1G hWin ‹_›) (iha h1) (ihb h2)
      · cases h
  | findB K _ _ ihl ihp | anyB K _ _ ihl ihp | mapB K _ _ ihl ihp =>
      dsimp only [staticPureBound] at h; split at h
      · obtain ⟨_, _, h1, hkp, rfl⟩ := optAdd_eq_some h
        obtain ⟨_, h2, rfl⟩ := optMul_eq_some hkp
        obtain ⟨hpl, hbl⟩ := ihl h1; obtain ⟨hpp, hbp⟩ := ihp (P := fun _ => True) h2
        exact ⟨⟨hpl, hpp⟩, fun ρ hP =>
          ⟨⟨fits_of_ble_1G hWin ‹_›, (hbl ρ hP).1, fun x _ => (hbp (.cons x ρ) trivial).1⟩,
           Nat.add_le_add (hbl ρ hP).2 (loopX_le_mul K _ _ fun x => (hbp (.cons x ρ) trivial).2)⟩⟩
      · cases h
  | foldrB K _ _ _ ihl ihz ihf =>
      dsimp only [staticPureBound] at h; split at h
      · obtain ⟨_, _, hlz, hkf, rfl⟩ := optAdd_eq_some h
        obtain ⟨_, _, h1, h2, rfl⟩ := optAdd_eq_some hlz
        obtain ⟨Bf, h3, rfl⟩ := optMul_eq_some hkf
        obtain ⟨hpl, hbl⟩ := ihl h1; obtain ⟨hpz, hbz⟩ := ihz h2
        obtain ⟨hpf, hbf⟩ := ihf (P := fun _ => True) h3
        exact ⟨⟨hpl, hpz, hpf⟩, fun ρ hP =>
          ⟨⟨fits_of_ble_1G hWin ‹_›, (hbl ρ hP).1, (hbz ρ hP).1, fun _ _ _ => (hbf _ trivial).1⟩,
           Nat.add_le_add (Nat.add_le_add (hbl ρ hP).2 (hbz ρ hP).2)
             (foldrX_le_mul _ K Bf _ _ fun x y => (hbf (.cons x (.cons y ρ)) trivial).2)⟩⟩
      · cases h
  | tset _ _ _ ihm ihi iha =>
      obtain ⟨_, _, hmi, h3, rfl⟩ := optAdd_eq_some h
      obtain ⟨_, _, h1, h2, rfl⟩ := optAdd_eq_some hmi
      obtain ⟨hpm, hbm⟩ := ihm h1; obtain ⟨hpi, hbi⟩ := ihi h2; obtain ⟨hpa, hba⟩ := iha h3
      exact ⟨⟨hpm, hpi, hpa⟩, fun ρ hP => ⟨⟨(hbm ρ hP).1, (hbi ρ hP).1, (hba ρ hP).1⟩,
         Nat.add_le_add (Nat.add_le_add (hbm ρ hP).2 (hbi ρ hP).2) (hba ρ hP).2⟩⟩

theorem PureBnd.u8OfNat (hWin : RAMWordWindow w) {Γ : KACtx ℓ Pt}
    {a : AE Γ .nat} {P : Env Γ → Prop} {Ba : ℕ} (ha : PB a P Ba)
    (hbound : ∀ ρ, P ρ → a.eval ρ < 2 ^ 64) : PB (Expr.op (O := KAOp ℓ MP)
      (.inl (.inl .u8OfNat)) a) P (Ba + 8000) :=
  PureBnd.atomicOp hWin (Bo := 8000) .u8OfNat a ha (fun _ _ => valFits_bv hWin (by norm_num) _)
    (fun ρ hP => by
      have := bits_le_of_le_pow (le_of_lt (hbound ρ hP))
      simp only [_root_.ReductionDsl.Ops.ioW, Ty.io, AtomicSort.io]; omega)
    (fun ρ hP => by
      have := bits_le_of_le_pow (le_of_lt (hbound ρ hP))
      refine (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_
      simp only [compSz, _root_.ReductionDsl.Ops.ioW, Ty.io, AtomicPureOp.cost, AtomicSort.io]
      omega)

private theorem pureBnd_bytesEq_nil35 (hWin : RAMWordWindow w)
    {Γ : KACtx ℓ Pt} {a : AE Γ (B 35)} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PB a P Ba) (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ 2 ^ 20) : PB (Expr.op (O := KAOp ℓ MP)
      (.inl (.inl (.bytesEq 35 35)))
      (.pair a (Expr.op (O := KAOp ℓ MP)
        (.inl (.inl (.bytesLit 35 []))) .unit))) P (Ba + 53000000) :=
  (PureBnd.atomicOp hWin (Bo := 120000) (.bytesEq 35 35) _
    (ha.pair (PureBnd.ofStatic hWin _ rfl)) (fun _ _ => trivial)
    (fun ρ hP => by
      have := hlen ρ hP
      change 1 + (((a.eval ρ).length + 31) / 32 + 1) +
        ((([] : List (BitVec 8)).length + 31) / 32 + 1) + 1 ≤ 2 ^ 40
      simp only [List.length_nil]; omega)
    (fun ρ _ => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
      change 1600 * (35 + 35) + 1600 * (min (a.eval ρ).length ([] : List (BitVec 8)).length / w + 1) ≤ _
      simp only [List.length_nil, Nat.min_zero, Nat.zero_div]; omega))).mono
    (by change Ba + (0 + 1600 * (35 + 0 + 5)) + 120000 ≤ Ba + 53000000; omega)
end PureBndEngine

/-! ## §8. SPQR Tabled Combinators & §9. Sharp `XQ17` Bounds -/

section SpqrTabled
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  (hWin : RAMWordWindow w) {qc : KindQC S ℓ w Pt MP hWin} {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "AOp" => KAOp ℓ MP
local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom

theorem KEOK.ofStatic {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    {P : Env Γ → Prop} (e : AExpr ℓ MP Γ t) {B B' : ℕ}
    (h : staticPureBound e = Option.some B) (hB : B ≤ B') : KE P e (fun ρ y => y = e.eval ρ) B' :=
  ((PureBnd.ofStatic hWin e h).mono hB).toKEOK

theorem KEOK.ofStatic_true {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    {P : Env Γ → Prop} (e : AExpr ℓ MP Γ t) {B B' : ℕ}
    (h : staticPureBound e = Option.some B) (hB : B ≤ B') : KE P e (fun _ _ => True) B' :=
  ((PureBnd.ofStatic hWin e h).mono hB).toKEOK_post fun _ _ => trivial

private theorem keok_spqrTabledLay [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30) {Γ : KACtx ℓ Pt} (op : AtomicSpqrKemOp)
    {N Bq Ba : ℕ} (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    (a : AExpr ℓ MP Γ ((AOp).dom (spqrAOp ℓ MP op))) {P : Env Γ → Prop}
    {Qa : Env Γ → ((AOp).dom (spqrAOp ℓ MP op)).denote → Prop}
    {Q : Env Γ → ((AOp).cod (spqrAOp ℓ MP op)).denote → Prop} (ha : KE P a Qa Ba)
    (hqlen : ∀ ρ x, P ρ → Qa ρ x → (bEnc ((kBij S ℓ w Pt MP hWin).toQ
        (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (kIface S ℓ w Pt MP hWin).cod (spqrKTag S ℓ Pt MP w hWin op)
      (∀ hn : codT.NoTbl, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT hn) y).length ≤
        e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) →
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) 0 codT) y → Q ρ y) :
    KE P (.op (spqrAOp ℓ MP op) a) Q (Ba + Bq) :=
  KEOK.mono (KEOK.tabledOpLay (hWin := hWin) hℓ hcap (spqrAOp ℓ MP op)
    (spqrAOp_tabled S ℓ Pt MP op) (by cases op <;> rfl) a (Ba := Ba) (Bq := Bq)
    (Bpost := 0) ha (fun ρ x hP hx => hQry x (hqlen ρ x hP hx))
    (fun ρ x y hP _ hx _ _ hly hsy => ⟨trivial, hQ ρ x y hP hx hly hsy, le_rfl⟩)) (by omega)

theorem KEOK.spqrTabledD [Inhabited Pt] [Zero Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {Γ : KACtx ℓ Pt} (op : AtomicSpqrKemOp) {N Bq Ba : ℕ}
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    (a : AExpr ℓ MP Γ ((AOp).dom (spqrAOp ℓ MP op))) {P : Env Γ → Prop}
    {Qa : Env Γ → ((AOp).dom (spqrAOp ℓ MP op)).denote → Prop}
    {Q : Env Γ → ((AOp).cod (spqrAOp ℓ MP op)).denote → Prop} (ha : KE P a Qa Ba)
    (hqlen : ∀ ρ x, P ρ → Qa ρ x → (bEnc ((kBij S ℓ w Pt MP hWin).toQ
        (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (kIface S ℓ w Pt MP hWin).cod (spqrKTag S ℓ Pt MP w hWin op)
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) 0 codT) y → Q ρ y) :
    KE P (.op (spqrAOp ℓ MP op) a) Q (Ba + Bq) :=
  keok_spqrTabledLay hWin hℓ hcap op hQry a ha hqlen fun ρ x y hP hx _ => hQ ρ x y hP hx
end SpqrTabled

theorem sessOp_toQ_len_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (op : SessOp) (ao : (KAOp ℓ MP).Op)
    (ho : (kRaw S ℓ Pt MP ao).isSome = true)
    (hnh : isNonHmacE2EOp ao = true) (hnhS : isNonHmacSessOp op = true)
    (hnd : (kIface S ℓ w Pt MP hWin).dom (.inl (.inl ⟨ao, ho⟩)) = sessDomTy ℓ Pt op)
    (x : ((kIface S ℓ w Pt MP hWin).dom (.inl (.inl ⟨ao, ho⟩))).denote)
    (hser : ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w ao ho hnh).2.bits x).length =
      ([false, true] ++ sessOpTagBits op).length +
        (((sessDomTy ℓ Pt op).bitCodec (sessDom_noTbl op)).encode (hnd ▸ x)).length) :
    (bEnc ((kBij S ℓ w Pt MP hWin).toQ (.inl (.inl ⟨ao, ho⟩)) x)).length ≤
      22 + (((sessDomTy ℓ Pt op).bitCodec (sessDom_noTbl op)).encode (hnd ▸ x)).length := by
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w ao ho hnh x)
  have ht := sessOpTagBits_len_le op hnhS
  have hpre : ([false, true] ++ sessOpTagBits op).length ≤ 22 := by
    rw [List.length_append]; change 2 + (sessOpTagBits op).length ≤ 22
    generalize (sessOpTagBits op).length = tlen at ht ⊢; omega
  have heq : (bEnc ((kBij S ℓ w Pt MP hWin).toQ (.inl (.inl ⟨ao, ho⟩)) x)).length =
      ([false, true] ++ sessOpTagBits op).length +
        (((sessDomTy ℓ Pt op).bitCodec (sessDom_noTbl op)).encode (hnd ▸ x)).length :=
    hb.symm.trans hser
  omega

theorem dlBraidRecv_toQ_len (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (x : ((kIface S ℓ w Pt MP hWin).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrBraidRecv)).denote) :
    (bEnc ((kBij S ℓ w Pt MP hWin).toQ (spqrKTag S ℓ Pt MP w hWin .spqrBraidRecv) x)).length ≤
      86 + bLen ℓ Pt x.1 + bLen ℓ Pt x.2.2 := by
  have h := sessOp_toQ_len_le S ℓ w Pt MP hWin (.spqr .spqrBraidRecv)
    (spqrAOp ℓ MP .spqrBraidRecv) (spqrAOp_tabled S ℓ Pt MP .spqrBraidRecv) rfl rfl rfl x
    (by change ([false, true] ++ sessOpTagBits (.spqr .spqrBraidRecv) ++ _).length = _
        exact List.length_append)
  have h64 := encode_bv_length x.2.1
  have hdom : (((sessDomTy ℓ Pt (.spqr .spqrBraidRecv)).bitCodec
      (sessDom_noTbl (.spqr .spqrBraidRecv))).encode x).length =
      bLen ℓ Pt x.1 + ((bEnc x.2.1).length + bLen ℓ Pt x.2.2) := by
    change (aEnc ℓ Pt (.bytes 32) x.1 ++ (bEnc x.2.1 ++ aEnc ℓ Pt (.bytes 32) x.2.2)).length = _
    simp only [bLen, List.length_append]
  dsimp only [spqrKTag] at *; rw [hdom] at h; omega

section XQSpqrSharp
variable (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)

local notation "KI" => compKindIface S ℓ Pt MP w (hwPos hWin)
local notation "KB" => compKindBij S ℓ Pt MP w (hwPos hWin)
local notation "XQ17" => QueryCode.XQ (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
local notation "mRT" => modelRawTbl ℓ Pt (keyIndSpec S) MP
local notation "eIR" => e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)

theorem mk_t24_sharp_cap (o : (KAOp ℓ MP).Op) (ho : (mRT o).isSome = true)
    (hnh : isNonHmacE2EOp o = true) (hpowF : isPow8E2EOp o = false)
    (hRawStat : ∀ n, e2eOpRawExt ℓ o n = e2eOpRawExt ℓ o 0)
    (x : ((KI).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (ht24 : (e2eOpSer MP (eIR) w o ho hnh).2.time x ≤
      24 * ((e2eOpSer MP (eIR) w o ho hnh).2.bits x).length + 900)
    (Kl Cap Raw N B : ℕ)
    (hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP (eIR)).cod (.inl (.inl ⟨o, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) ≤ Kl)
    (hcap : e2eOpGuardCap ℓ o = Cap) (hraw : e2eOpRawExt ℓ o 0 = Raw)
    (hq : (bEnc ((KB).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤ N)
    (hB : 54 * N + (2 * Raw + (Kl + 1) * (Cap + 1) + 7420) ≤ B) :
    XQ17 (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ B := by
  have := (ramWordWindow_ge64 hWin).2
  have h := xq17_static_t24_le S ℓ w Pt MP hWin o ho hnh hpowF hRawStat x ht24 Kl hk
  dsimp only [kQC17, kBij] at h; rw [hcap, hraw] at h; omega

local macro "xq_layK" : tactic => `(tactic|
  exact (layK_sLay_le ℓ Pt _ _).trans (by
    dsimp only [spqrAOp, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
      modelRawTbl, e2eRawTbl, AtomicSpqrKemOp.cod, AtomicSymOp.cod, B, U32, U64, BV256,
      spqrParamsT, spqrDirT, spqrPrevEntryT, spqrEpochLinkT, spqrChainT, layKB]; omega))

private theorem xq17_spqrChainNextKey_sharp (N Bnd : ℕ) (hB : 54 * N + 821996 ≤ Bnd)
    (ho : (mRT (spqrAOp ℓ MP .spqrChainNextKey)).isSome = true)
    (x : ((KI).dom (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩))).denote)
    (hq : (bEnc ((KB).toQ (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩)) x)).length ≤ N) :
    XQ17 (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩)) x + 6 ≤ Bnd :=
  mk_t24_sharp_cap S ℓ w Pt MP hWin _ ho rfl rfl (fun _ => rfl) x
    (sessDomSer_noNat_time_le w regQ_ge13 [false, true] (.spqr .spqrChainNextKey) rfl rfl rfl x)
    537 1024 131072 N Bnd (by xq_layK) rfl (by change 2 ^ 17 = 131072; norm_num) hq (by omega)

theorem xq17_spqrChainNextKey_sharp_1024
    (ho : (mRT (spqrAOp ℓ MP .spqrChainNextKey)).isSome = true)
    (x : ((KI).dom (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩))).denote)
    (hq : (bEnc ((KB).toQ (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩)) x)).length ≤ 1024) :
    XQ17 (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩)) x + 6 ≤ 877296 :=
  xq17_spqrChainNextKey_sharp S ℓ w Pt MP hWin 1024 877296 (by norm_num) ho x hq

theorem xq17_spqrChainNextKey_sharp_6p1M
    (ho : (mRT (spqrAOp ℓ MP .spqrChainNextKey)).isSome = true)
    (x : ((KI).dom (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩))).denote)
    (hq : (bEnc ((KB).toQ (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩)) x)).length ≤ 6100000) :
    XQ17 (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainNextKey, ho⟩)) x + 6 ≤ 330222000 :=
  xq17_spqrChainNextKey_sharp S ℓ w Pt MP hWin 6100000 330222000 (by norm_num) ho x hq

theorem xq17_spqrNegotiateInit_sharp_6p1M
    (ho : (mRT (spqrAOp ℓ MP .spqrNegotiateInit)).isSome = true)
    (x : ((KI).dom (.inl (.inl ⟨spqrAOp ℓ MP .spqrNegotiateInit, ho⟩))).denote)
    (hq : (bEnc ((KB).toQ (.inl (.inl ⟨spqrAOp ℓ MP .spqrNegotiateInit, ho⟩)) x)).length ≤ 6100000) :
    XQ17 (.inl (.inl ⟨spqrAOp ℓ MP .spqrNegotiateInit, ho⟩)) x + 6 ≤ 598900000 :=
  mk_t24_sharp_cap S ℓ w Pt MP hWin _ ho rfl rfl (fun _ => rfl) x
    (sessDomSer_noNat_time_le w regQ_ge13 [false, true] (.spqr .spqrNegotiateInit) rfl rfl rfl x)
    254 1048576 1048576 6100000 598900000 (by xq_layK) (by dsimp only [e2eOpGuardCap, spqrAOp]; norm_num)
      (by dsimp only [e2eOpRawExt, spqrAOp]; norm_num) hq (by norm_num)

theorem xq17_spqrChainFromVn_sharp_6p1M (ho : (mRT (spqrAOp ℓ MP .spqrChainFromVn)).isSome = true)
    (x : ((KI).dom (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainFromVn, ho⟩))).denote)
    (hq : (bEnc ((KB).toQ (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainFromVn, ho⟩)) x)).length ≤ 6100000) :
    XQ17 (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainFromVn, ho⟩)) x + 6 ≤ 351960000 :=
  mk_t24_sharp_cap S ℓ w Pt MP hWin _ ho rfl rfl (fun _ => rfl) x
    (sessDomSer_noNat_time_le w regQ_ge13 [false, true] (.spqr .spqrChainFromVn) rfl rfl rfl x)
    2813 2048 8388608 6100000 351960000 (by xq_layK) rfl (by dsimp only [e2eOpRawExt, spqrAOp]; norm_num) hq (by norm_num)

theorem mk_static_xq17_le (o : (KAOp ℓ MP).Op) (ho : (mRT o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (x : ((KI).dom (.inl (.inl ⟨o, ho⟩))).denote) (Kl Cap Raw N B : ℕ)
    (hk : layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP (eIR)).cod (.inl (.inl ⟨o, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) ≤ Kl)
    (hcap : e2eOpGuardCap ℓ o = Cap) (hraw : e2eOpRawExt ℓ o 0 = Raw)
    (hq : (bEnc ((KB).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤ N)
    (hB : 321 * N + 2 * Raw + (Kl + 1) * (Cap + 1) + 7426 ≤ B) :
    XQ17 (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ B := by
  have := (ramWordWindow_ge64 hWin).2
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  have h1 := compKindQueryCode_XQ_static_le S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin)
    o ho hdynF hpowF x
  dsimp only at h1
  have hmul := Nat.mul_le_mul_right (e2eOpGuardCap ℓ o + 1) (Nat.add_le_add_right hk 1)
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ
      (.inl (.inl ⟨o, ho⟩)) x ≤
    321 * (bEnc ((KB).toQ (.inl (.inl ⟨o, ho⟩)) x)).length + _ + _ + 10 * w + 5500 at h1
  rw [hraw] at h1; rw [hcap] at hmul h1; omega

theorem xq17_spqrChainAddEpoch_sharp_6p1M
    (ho : (mRT (spqrAOp ℓ MP .spqrChainAddEpoch)).isSome = true)
    (x : ((KI).dom (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainAddEpoch, ho⟩))).denote)
    (hq : (bEnc ((KB).toQ (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainAddEpoch, ho⟩)) x)).length ≤ 6100000) :
    XQ17 (.inl (.inl ⟨spqrAOp ℓ MP .spqrChainAddEpoch, ho⟩)) x + 6 ≤ 19081100000 :=
  mk_static_xq17_le S ℓ w Pt MP hWin _ ho rfl rfl x 2850 6000000 8388608 6100000 19081100000
    (by xq_layK) rfl (by dsimp only [e2eOpRawExt, spqrAOp]; norm_num) hq (by norm_num)

theorem xq17_chainStep_sharp_1024 (ho : (mRT (.inr (.inr (.inl .chainStep)))).isSome = true)
    (x : ((KI).dom (.inl (.inl ⟨.inr (.inr (.inl .chainStep)), ho⟩))).denote)
    (hq : (bEnc ((KB).toQ (.inl (.inl ⟨.inr (.inr (.inl .chainStep)), ho⟩)) x)).length ≤ 1024) :
    XQ17 (.inl (.inl ⟨.inr (.inr (.inl .chainStep)), ho⟩)) x + 6 ≤ 839296 :=
  mk_t24_sharp_cap S ℓ w Pt MP hWin _ ho rfl rfl (fun _ => rfl) x
    (sessDomSer_noNat_time_le w regQ_ge13 [false, true] (.sym .chainStep) rfl rfl rfl x)
    500 1024 131072 1024 839296 (by xq_layK) rfl (by dsimp only [e2eOpRawExt]; norm_num) hq (by norm_num)

theorem spqrQryOK_negInit_xq17_sharp : SpqrQryOK S ℓ w Pt MP hWin (kQC17 S ℓ w Pt MP hWin)
      (fun _ _ => True) .spqrNegotiateInit 6100000 600000000 :=
  fun x hx => ⟨(xq17_spqrNegotiateInit_sharp_6p1M S ℓ w Pt MP hWin
    (spqrAOp_tabled S ℓ Pt MP .spqrNegotiateInit) x hx).trans (by decide), trivial⟩
end XQSpqrSharp

/-! ## §10. SPQR Invariants, `layEnc`/`io` Algebra, & Query Wire-Length Bounds -/

section SpqrAlgebra
private abbrev spqrVnWorkShpK (ℓ : ℕ) (Pt : Type) : Shp (spqrVnT (ℓ := ℓ) (Pt := Pt)) :=
  ((2, 577), ((1, 32), ((1, 32), ((1, 32), (1, 32)))))

private def ChainK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrChainT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) ch).length ≤
    6000000

private def ChainJoinK (ℓ : ℕ) (Pt : Type)
    (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤ 6250000

private def PartsK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (p : (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (∀ b, p.1 = some b → bLen ℓ Pt b ≤ 2 ^ 20) ∧
  Sat (aEnc ℓ Pt) (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) p.2.1 ∧
  (∀ ch, p.2.2 = some ch → ChainK ℓ Pt ch)

private abbrev entriesIo (ℓ : ℕ) (Pt : Type)
    (es : (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).denote) : ℕ :=
  (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).io es

private abbrev dirIo (ℓ : ℕ) (Pt : Type) (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) : ℕ :=
  (spqrDirT (ℓ := ℓ) (Pt := Pt)).io d

private def LinkListOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (orig lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks ≤
    (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io orig ∧
  ∀ lk ∈ lks, ∀ d, lk.1 = some d → bLen ℓ Pt d.2.1 ≤ 6000000

private theorem io_list_cons {S₀ : Sig} {t : Ty S₀} (x : t.denote)
    (xs : List t.denote) : (Ty.list t).io (x :: xs) = t.io x + (Ty.list t).io xs := by
  simp only [Ty.io, List.map_cons, List.sum_cons]; omega

private theorem io_list_nil_le {S₀ : Sig} {t : Ty S₀} :
    ∀ xs : List t.denote, (Ty.list t).io [] ≤ (Ty.list t).io xs
  | [] => le_rfl
  | _ :: xs => by have := io_list_nil_le (t := t) xs; rw [io_list_cons]; omega

private theorem list_io_take {S₀ : Sig} {t : Ty S₀} :
    ∀ (l : List t.denote) (n : ℕ), (Ty.list t).io (l.take n) ≤ (Ty.list t).io l
  | [], _ => by simp
  | _ :: xs, 0 => by have := io_list_nil_le (t := t) xs; simp only [List.take_zero]; rw [io_list_cons]; omega
  | _ :: xs, n + 1 => by
      have := list_io_take xs n; simp only [List.take_succ_cons]; rw [io_list_cons, io_list_cons]; omega

private theorem list_io_drop {S₀ : Sig} {t : Ty S₀} :
    ∀ (l : List t.denote) (n : ℕ), (Ty.list t).io (l.drop n) ≤ (Ty.list t).io l
  | [], _ => by simp
  | _, 0 => le_rfl
  | _ :: xs, n + 1 => by have := list_io_drop xs n; simp only [List.drop_succ_cons]; rw [io_list_cons]; omega

private theorem list_io_set {S₀ : Sig} {t : Ty S₀} (k : ℕ) (a x : t.denote)
    (hx : t.io x ≤ t.io a + k) : ∀ (l : List t.denote) (i : ℕ), l[i]? = some a →
      (Ty.list t).io (l.set i x) ≤ (Ty.list t).io l + k
  | [], _, h => by simp at h
  | _ :: _, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp only [List.set_cons_zero]; rw [io_list_cons, io_list_cons]; omega
  | _ :: ys, i + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      have := list_io_set k a x hx ys i h
      simp only [List.set_cons_succ]; rw [io_list_cons, io_list_cons]; omega

private theorem entriesIo_eq_len (ℓ : ℕ) (Pt : Type) :
    ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote, entriesIo ℓ Pt es = 1 + 3 * es.length
  | [] => rfl
  | x :: xs => by
      have ih := entriesIo_eq_len ℓ Pt xs
      have hx : (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).io x = 3 := rfl
      unfold entriesIo at ih ⊢; rw [io_list_cons, hx, ih, List.length_cons]; omega

private theorem dirIo_eq (ℓ : ℕ) (Pt : Type) (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    dirIo ℓ Pt d = 1 + 1 + (1 + ((d.2.1.length + 31) / 32 + 1) +
      (1 + entriesIo ℓ Pt d.2.2.1 + ((d.2.2.2.length + 31) / 32 + 1))) := rfl

section SpqrAlgVars
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

local notation "sCh" => spqrChainT (ℓ := ℓ) (Pt := Pt)
local notation "sDir" => spqrDirT (ℓ := ℓ) (Pt := Pt)
local notation "sLk" => spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)
local notation "sPe" => spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)
local notation "sPa" => spqrStatePartsT (ℓ := ℓ) (Pt := Pt)
local notation "sPr" => spqrParamsT (ℓ := ℓ) (Pt := Pt)
local notation "aN" => adm_noTbl _ rfl
local notation "lP" => layEnc_prod _ aN aN
local notation "lOS" => layEnc_opt_some _ aN

private abbrev layLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (t : KATy ℓ Pt) (h : t.NoTbl) (v : t.denote) : ℕ :=
  (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t h) v).length

local notation "aE" => aEnc ℓ Pt

private theorem layEnc_list_nil' {t : KATy ℓ Pt} (h : (Ty.list t).NoTbl) :
    layLen ℓ Pt (.list t) h ([] : List t.denote) = 1 := by
  simp only [layLen, sLay, layEnc, layEncList, List.length_singleton]

private theorem layEnc_list_cons' {t : KATy ℓ Pt} (h : (Ty.list t).NoTbl)
    (ht : t.NoTbl) (a : t.denote) (l : List t.denote) :
    layLen ℓ Pt (.list t) h (a :: l) = 1 + layLen ℓ Pt t ht a + layLen ℓ Pt (.list t) h l := by
  have hp : h = ht := Subsingleton.elim _ _
  subst hp; simp only [layLen, sLay, layEnc, layEncList, List.length_cons, List.length_append]; omega

private theorem layEnc_prevEntries_len :
    ∀ es : List (sPe).denote, layLen ℓ Pt (.list sPe) aN es = 1 + 289 * es.length
  | [] => by rw [layEnc_list_nil']; simp
  | (u, k) :: rest => by
      have := layEnc_prevEntries_len rest
      have : (aE .u32 u).length = 32 := encode_bv_length _
      have : (aE .bv256 k).length = 256 := encode_bv_length _
      rw [layEnc_list_cons' _ aN, layLen, lP, layEnc_base, layEnc_base, List.length_cons]; omega

private abbrev constDirShp (ℓ : ℕ) (Pt : Type) : Shp (spqrDirT (ℓ := ℓ) (Pt := Pt)) :=
  ((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316))))

private theorem layEnc_spqrDirOpt_len_le (d? : Option (sDir).denote)
    (hs : Sat aE (.opt sDir) (constDirShp ℓ Pt) d?) : layLen ℓ Pt (.opt sDir) aN d? ≤ 637016 := by
  cases d? with
  | none => dsimp only [layLen]; rw [layEnc_opt_none]; omega
  | some d =>
      rcases d with ⟨ctr, next, es, tail⟩
      have : (aE .u32 ctr).length = 32 := encode_bv_length _
      have : (aE (.bytes 32) next).length ≤ 577 := hs.2.1.2
      have : es.length ≤ 2201 := hs.2.2.1.1
      have := layEnc_prevEntries_len (ℓ := ℓ) (Pt := Pt) es
      have : (aE (.bytes 35) tail).length ≤ 316 := hs.2.2.2.2
      dsimp only [layLen] at *; rw [lOS, lP, layEnc_base, lP, layEnc_base, lP, layEnc_base]; omega

private theorem layEnc_spqrLinks_len_le : ∀ lks : List (sLk).denote,
      (∀ lk ∈ lks, Sat aE sLk (constDirShp ℓ Pt, constDirShp ℓ Pt) lk) →
      layLen ℓ Pt (.list sLk) aN lks ≤ 1 + 1274033 * lks.length
  | [], _ => by rw [layEnc_list_nil']; omega
  | (s?, r?) :: rest, h => by
      have h0 := h (s?, r?) List.mem_cons_self
      have := layEnc_spqrDirOpt_len_le s? h0.1; have := layEnc_spqrDirOpt_len_le r? h0.2
      have := layEnc_spqrLinks_len_le rest fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [layEnc_list_cons' _ aN, layLen, lP, List.length_cons]; dsimp only [layLen] at *; omega

private theorem layEnc_spqrParamsOpt_le (pr? : Option (sPr).denote) :
    layLen ℓ Pt (.opt sPr) aN pr? ≤ 65 := by
  cases pr? with
  | none => dsimp only [layLen]; rw [layEnc_opt_none]; omega
  | some p =>
      rcases p with ⟨p1, p2⟩
      have : (aE .u32 p1).length = 32 := encode_bv_length _
      have : (aE .u32 p2).length = 32 := encode_bv_length _
      dsimp only [layLen]; rw [lOS, lP, layEnc_base, layEnc_base]; omega

private theorem chainK_of_constShp {ch : (sCh).denote}
    (h : Sat aE spqrChainT spqrStatePartsConstShp.2.2 ch) : ChainK ℓ Pt ch := by
  rcases ch with ⟨dir, curEp, lks, nextRoot, sendEp, params?⟩
  have : lks.length ≤ 4 := h.2.2.1.1; have := layEnc_spqrLinks_len_le lks h.2.2.1.2
  have : (aE (.bytes 32) nextRoot).length ≤ 577 := h.2.2.2.1.2
  have := layEnc_spqrParamsOpt_le (ℓ := ℓ) (Pt := Pt) params?
  have : (aE .u32 dir).length = 32 := encode_bv_length _
  have : (aE .u64 curEp).length = 64 := encode_bv_length _
  have : (aE .u64 sendEp).length = 64 := encode_bv_length _
  unfold ChainK; dsimp only [layLen] at *
  rw [lP, layEnc_base, lP, layEnc_base, lP, lP, layEnc_base, lP, layEnc_base]; omega

private theorem partsKOfSplit {p : (sPa).denote}
    (hp : Sat aE spqrStatePartsT spqrStatePartsConstShp p) : PartsK ℓ Pt p :=
  ⟨fun _ hb => by have h1 := hp.1; rw [hb] at h1; exact h1.2.trans (by show (576001 : ℕ) ≤ 1048576; omega),
   hp.2.1, fun _ hch => by have h2 := hp.2.2; rw [hch] at h2; exact chainK_of_constShp h2⟩

private theorem spqrStateParts_io_le_join (p : (sPa).denote)
    (h1 : ∀ b, p.1 = some b → bLen ℓ Pt b ≤ 2 ^ 20)
    (h2 : Sat aE (.opt spqrVnT) (spqrVnWorkShpK ℓ Pt) p.2.1)
    (h3 : ∀ ch, p.2.2 = some ch → ChainJoinK ℓ Pt ch) : (sPa).io p ≤ 6300000 := by
  rcases p with ⟨v1?, vn?, ch?⟩
  have hv1 : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? ≤ 3643 := by
    cases v1? with
    | none => change 1 ≤ 3643; omega
    | some v1 =>
        have : 9 * v1.length + 1 ≤ 2 ^ 20 := aEnc_bytes_length ℓ Pt 32 v1 ▸ h1 v1 rfl
        dsimp only [B, Ty.io, AtomicSort.io]; omega
  have hvn : (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? ≤ 20 := by
    cases vn? with
    | none => change 1 ≤ 20; omega
    | some vn =>
        rcases vn with ⟨ak, u1, u2, pr?⟩
        have : (ak.length + 31) / 32 ≤ 2 := h2.1.1
        have hpr : (Ty.opt sPr).io pr? ≤ 4 := by
          cases pr? <;> [change 1 ≤ 4; change 1 + (1 + 1 + 1) ≤ 4] <;> omega
        have : (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io (some (ak, (u1, (u2, pr?)))) =
            6 + ((ak.length + 31) / 32 + 1) + (Ty.opt sPr).io pr? := by
          dsimp only [spqrVnT, U32, B, Ty.io, AtomicSort.io]; omega
        omega
  have hch : (Ty.opt sCh).io ch? ≤ 6250001 := by
    cases ch? with
    | none => change 1 ≤ 6250001; omega
    | some ch => have hc := h3 ch rfl; unfold ChainJoinK at hc; change 1 + _ ≤ _; omega
  change 1 + (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? +
    (1 + (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? + (Ty.opt sCh).io ch?) ≤ 6300000; omega

private theorem links_mem_layEnc_le : ∀ (lks : List (sLk).denote) (lk : (sLk).denote), lk ∈ lks →
      layLen ℓ Pt sLk aN lk ≤ layLen ℓ Pt (.list sLk) aN lks
  | [], _, h => by simp at h
  | _ :: ys, lk, h => by
      rw [layEnc_list_cons' _ aN]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := links_mem_layEnc_le ys lk h; omega

private theorem chain_link_dir_bounds (ch : (sCh).denote) (hch : ChainK ℓ Pt ch) (lk : (sLk).denote)
    (hmem : lk ∈ ch.2.2.1) (d : (sDir).denote) (hd : lk.1 = some d ∨ lk.2 = some d) :
    bLen ℓ Pt d.2.1 ≤ 6000000 ∧ d.2.2.2.length ≤ 2 ^ 20 := by
  have h1 : bLen ℓ Pt d.2.1 ≤ layLen ℓ Pt sLk aN lk ∧
      (aE (.bytes 35) d.2.2.2).length ≤ layLen ℓ Pt sLk aN lk := by
    rcases lk with ⟨s?, r?⟩
    dsimp only [layLen]; rw [lP]
    rcases hd with h1 | h2 <;>
    · dsimp only at *; subst_vars; rcases d with ⟨ctr, next, es, tail⟩
      rw [lOS, lP, lP, lP, layEnc_base (.bytes 32), layEnc_base (.bytes 35)]
      dsimp only [bLen]; omega
  have := links_mem_layEnc_le ch.2.2.1 lk hmem
  have : layLen ℓ Pt (.list sLk) aN ch.2.2.1 ≤ layLen ℓ Pt sCh aN ch := by
    rcases ch with ⟨_, _, _, _, _, _⟩
    simp only [layLen, spqrChainT, sLay, layEnc, List.length_append]; omega
  have h1r := h1.2; rw [aEnc_bytes_length] at h1r; unfold ChainK at hch; dsimp only [layLen] at *
  have : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  exact ⟨by omega, by omega⟩

private theorem chainK_to_joinK (ch : (sCh).denote) (hch : ChainK ℓ Pt ch) : ChainJoinK ℓ Pt ch := by
  have := spqrChainT_io_le_layEnc (ℓ := ℓ) (Pt := Pt) ch
  unfold ChainK at hch; unfold ChainJoinK; omega

private theorem chain_replace_links_joinK (ch : (sCh).denote) (hch : ChainK ℓ Pt ch)
    (lks' : List (sLk).denote) (hlks : (Ty.list sLk).io lks' ≤ (Ty.list sLk).io ch.2.2.1 + 30000) :
    ChainJoinK ℓ Pt (ch.1, (ch.2.1, (lks', ch.2.2.2))) := by
  have h0 := spqrChainT_io_le_layEnc (ℓ := ℓ) (Pt := Pt) ch
  unfold ChainK at hch; unfold ChainJoinK
  rcases ch with ⟨a, b, L, c⟩; dsimp only at hlks h0 ⊢
  let cT : KATy ℓ Pt := .prod (B 32) (.prod U64 (.opt spqrParamsT))
  change 1 + (U32 (ℓ := ℓ) (Pt := Pt)).io a + (1 + (U64 (ℓ := ℓ) (Pt := Pt)).io b +
    (1 + (Ty.list sLk).io lks' + cT.io c)) ≤ 6250000
  change 1 + (U32 (ℓ := ℓ) (Pt := Pt)).io a + (1 + (U64 (ℓ := ℓ) (Pt := Pt)).io b +
    (1 + (Ty.list sLk).io L + cT.io c)) ≤ _ at h0
  omega

private theorem chain_set_recv_joinK (ch : (sCh).denote) (hch : ChainK ℓ Pt ch) (i : ℕ)
    (lk : (sLk).denote) (hlk : (ch.2.2.1.take 4)[i]? = some lk) (d d' : (sDir).denote)
    (hd : lk.2 = some d) (hd' : dirIo ℓ Pt d' ≤ dirIo ℓ Pt d + 30000) :
    ChainJoinK ℓ Pt (ch.1, (ch.2.1, ((ch.2.2.1.take 4).set i (lk.1, some d'), ch.2.2.2))) := by
  have hx : (sLk).io (lk.1, some d') ≤ (sLk).io lk + 30000 := by
    rcases lk with ⟨s, r⟩; dsimp only at hd ⊢; subst hd
    change 1 + (Ty.opt sDir).io s + (1 + dirIo ℓ Pt d') ≤ 1 + (Ty.opt sDir).io s + (1 + dirIo ℓ Pt d) + 30000; omega
  have := list_io_set 30000 lk (lk.1, some d') hx (ch.2.2.1.take 4) i hlk
  have := list_io_take ch.2.2.1 4
  exact chain_replace_links_joinK ch hch _ (by omega)

private theorem chain_set_send_joinK (ch : (sCh).denote) (hch : ChainK ℓ Pt ch) (lks : List (sLk).denote)
    (hlks : LinkListOK ℓ Pt ch.2.2.1 lks) (i : ℕ) (lk : (sLk).denote) (hlk : (lks.take 4)[i]? = some lk)
    (d : (sDir).denote) (hd : lk.1 = some d) (ctr' : BitVec 32) (nk : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (hnk : bLen ℓ Pt nk ≤ 1024) (sendEp' : BitVec 64) :
    ChainJoinK ℓ Pt (ch.1, (ch.2.1, ((lks.take 4).set i (some (ctr', (nk, d.2.2)), lk.2),
      (ch.2.2.2.1, (sendEp', ch.2.2.2.2.2))))) := by
  have : 9 * nk.length + 1 ≤ 1024 := aEnc_bytes_length ℓ Pt 32 nk ▸ hnk
  have : dirIo ℓ Pt (ctr', (nk, d.2.2)) ≤ dirIo ℓ Pt d + 30000 := by rw [dirIo_eq, dirIo_eq]; dsimp only; omega
  have hx : (sLk).io (some (ctr', (nk, d.2.2)), lk.2) ≤ (sLk).io lk + 30000 := by
    rcases lk with ⟨s, r⟩; dsimp only at hd ⊢; subst hd
    change 1 + (1 + dirIo ℓ Pt (ctr', (nk, d.2.2))) + (Ty.opt sDir).io r ≤
      1 + (1 + dirIo ℓ Pt d) + (Ty.opt sDir).io r + 30000; omega
  have := list_io_set 30000 lk _ hx (lks.take 4) i hlk; have := list_io_take lks 4
  have hio_eq : (sCh).io (ch.1, (ch.2.1, ((lks.take 4).set i (some (ctr', (nk, d.2.2)), lk.2),
        (ch.2.2.2.1, (sendEp', ch.2.2.2.2.2))))) =
      (sCh).io (ch.1, (ch.2.1, ((lks.take 4).set i (some (ctr', (nk, d.2.2)), lk.2), ch.2.2.2))) := by
    rcases ch with ⟨_, _, _, _, _, _⟩; rfl
  unfold ChainJoinK; rw [hio_eq]
  exact chain_replace_links_joinK ch hch _ (by have := hlks.1; omega)

omit [BitCodec Pt] in
private theorem clearLinkSendNext_io_le (x : (sLk).denote) :
    (sLk).io (clearLinkSendNext (ℓ := ℓ) x) ≤ (sLk).io x := by
  rcases x with ⟨s?, r?⟩
  cases s? with
  | none => exact le_rfl
  | some s =>
      change 1 + (1 + dirIo ℓ Pt (s.1, ([], s.2.2))) + (Ty.opt sDir).io r? ≤
        1 + (1 + dirIo ℓ Pt s) + (Ty.opt sDir).io r?
      rw [dirIo_eq, dirIo_eq]; dsimp only
      have : (([] : List (BitVec 8)).length + 31) / 32 + 1 = 1 := rfl; rw [this]; omega

private theorem linkListOK_clearSendPrefix : ∀ (n : ℕ) (lks : List (sLk).denote),
      (∀ lk ∈ lks, ∀ d, lk.1 = some d → bLen ℓ Pt d.2.1 ≤ 6000000) →
      LinkListOK ℓ Pt lks (clearSendPrefixV (ℓ := ℓ) n lks)
  | 0, _, h | _ + 1, [], h => ⟨le_rfl, h⟩
  | n + 1, lk :: rest, h => by
      have ih := linkListOK_clearSendPrefix n rest fun x hx => h x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, fun x hx d hd => ?_⟩
      · simp only [clearSendPrefixV]; rw [io_list_cons, io_list_cons]
        have := clearLinkSendNext_io_le (ℓ := ℓ) (Pt := Pt) lk; have := ih.1; omega
      · simp only [clearSendPrefixV, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rcases lk with ⟨s?, _⟩
          cases s? with
          | none => simp [clearLinkSendNext] at hd
          | some _ =>
              simp only [clearLinkSendNext, Option.map_some, Option.some.injEq] at hd; subst hd
              unfold bLen; rw [aEnc_bytes_length, List.length_nil]; norm_num
        · exact ih.2 x hx d hd

private theorem sat_opt_bv256 (k : BitVec 256) : Sat aE (.opt BV256) (1, 256) (some k) := by
  have hlen : (aE .bv256 k).length = 256 := encode_bv_length k
  dsimp only [Sat, BV256, atomicSig, AtomicSort.blocks]; rw [hlen]; exact ⟨le_rfl, le_rfl⟩

private theorem chainK_of_optLay {N : ℕ} (hN : N ≤ 6000001) (y : Option (sCh).denote)
    (h : ∀ hn, layLen ℓ Pt (.opt sCh) hn y ≤ N) : ∀ ch, y = some ch → ChainK ℓ Pt ch := by
  rintro ch rfl; have h1 := h aN; dsimp only [layLen] at h1
  rw [lOS] at h1; unfold ChainK; omega

private theorem chainK_of_prodOptLay {N : ℕ} (hN : N ≤ 6000002) (y : Bool × Option (sCh).denote)
    (h : ∀ hn, layLen ℓ Pt (.prod .bool (.opt sCh)) hn y ≤ N) :
    ∀ ch, y.2 = some ch → ChainK ℓ Pt ch := by
  rcases y with ⟨_, _⟩; rintro ch rfl; have h1 := h aN; dsimp only [layLen] at h1
  rw [layEnc_prod (t := .bool) _ trivial aN, layEnc_bool, lOS] at h1
  unfold ChainK; omega

private theorem nk_bLen_of_lay
    (y : Bool × Option ((B (ℓ := ℓ) (Pt := Pt) 32).denote × BitVec 32 × BitVec 256))
    (h : ∀ hn, layLen ℓ Pt (.prod .bool (.opt (.prod (B 32) (.prod U32 BV256)))) hn y ≤ 1024) :
    ∀ o, y.2 = some o → bLen ℓ Pt o.1 ≤ 768 := by
  rcases y with ⟨_, _⟩; rintro ⟨_, c, v⟩ rfl; have h1 := h aN; dsimp only [layLen] at h1
  rw [layEnc_prod (t := .bool) _ trivial aN, layEnc_bool, lOS, lP,
    layEnc_base (.bytes 32), lP, layEnc_base .u32, layEnc_base .bv256] at h1
  have : (aE .u32 c).length = 32 := encode_bv_length _
  have : (aE .bv256 v).length = 256 := encode_bv_length _
  dsimp only [bLen]; omega
end SpqrAlgVars

section SpqrToQ
variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}

local notation "aN" => adm_noTbl _ rfl
local notation "lP" => layEnc_prod _ aN aN

private abbrev spqrDomTy (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (op : AtomicSpqrKemOp) : Type :=
  ((kIface S ℓ w Pt MP hWin).dom (spqrKTag S ℓ Pt MP w hWin op)).denote

private abbrev spqrToQLen (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (op : AtomicSpqrKemOp)
    (x : spqrDomTy S ℓ w Pt MP hWin op) : ℕ :=
  (bEnc ((kBij S ℓ w Pt MP hWin).toQ (spqrKTag S ℓ Pt MP w hWin op) x)).length

local notation "spqrDom" => spqrDomTy S ℓ w Pt MP hWin
local notation "spqrQL" => spqrToQLen S ℓ w Pt MP hWin

private theorem spqrOp_toQ_len (op : AtomicSpqrKemOp) (x : spqrDom op)
    (hser : ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w
        (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op) rfl).2.bits x).length =
      ([false, true] ++ sessOpTagBits (.spqr op) ++
        ((sessDomTy ℓ Pt (.spqr op)).bitCodec (sessDom_noTbl _)).encode x).length) :
    spqrQL op x ≤ 22 + layLen ℓ Pt (sessDomTy ℓ Pt (.spqr op)) (sessDom_noTbl _) x := by
  have h := sessOp_toQ_len_le S ℓ w Pt MP hWin (.spqr op) (spqrAOp ℓ MP op)
    (spqrAOp_tabled S ℓ Pt MP op) rfl rfl rfl x (hser.trans List.length_append)
  have hsl := congrArg List.length (sLay_layEnc (ℓ := ℓ) (Pt := Pt)
    (sessDomTy ℓ Pt (.spqr op)) (sessDom_noTbl _) x)
  dsimp only [spqrToQLen, spqrKTag, layLen] at h hsl ⊢; rw [← hsl] at h; omega

private theorem spqrFlat_toQ_len (op : AtomicSpqrKemOp) (hflat : sessOpFlat (.spqr op) = true)
    (x : spqrDom op) :
    spqrQL op x ≤ 22 + layLen ℓ Pt (sessDomTy ℓ Pt (.spqr op)) (sessDom_noTbl _) x :=
  spqrOp_toQ_len op x (by
    cases op <;> first
      | exact absurd hflat (by decide)
      | exact congrArg List.length (prefixedFlatSer_bits (S := atomicSig ℓ Pt) (w := w) regQ_ge13
          ([false, true] ++ sessOpTagBits (.spqr _)) (sessDomTy ℓ Pt (.spqr _))
          (sessDom_tyFlat _ hflat) x))

private theorem spqrNegotiateInit_toQ_len_le (x : spqrDom .spqrNegotiateInit)
    (hx : (aEnc ℓ Pt (.bytes 32) x.2.2).length ≤ 577) : spqrQL .spqrNegotiateInit x ≤ 6100000 := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrNegotiateInit rfl x
  rcases x with ⟨v, d, _⟩; dsimp only [layLen] at hx h
  have : (aEnc ℓ Pt .u8 v).length = 8 := encode_bv_length _
  have : (aEnc ℓ Pt .u32 d).length = 32 := encode_bv_length _
  rw [lP, layEnc_base, lP, layEnc_base, layEnc_base] at h; omega

private theorem spqrBraidRecv_toQ_len_le {W : ℕ} (x : spqrDom .spqrBraidRecv)
    (hv1 : bLen ℓ Pt x.1 ≤ 2 ^ 20) (hrem : bLen ℓ Pt x.2.2 ≤ W) :
    spqrQL .spqrBraidRecv x ≤ W + 2 ^ 21 := by
  have := dlBraidRecv_toQ_len S ℓ w Pt MP hWin x
  have : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  dsimp only [spqrToQLen]; omega

private theorem spqrBraidSend_toQ_len_le (x : spqrDom .spqrBraidSend)
    (hx : bLen ℓ Pt x.1 ≤ 2 ^ 20) : spqrQL .spqrBraidSend x ≤ 1050000 := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrBraidSend rfl x
  rcases x with ⟨_, rc⟩; dsimp only [bLen, layLen] at hx h
  have : (aEnc ℓ Pt .bv512 rc).length = 512 := encode_bv_length _
  rw [lP, layEnc_base, layEnc_base] at h
  have : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  omega

private theorem spqrChainFromVn_toQ_len_le (x : spqrDom .spqrChainFromVn)
    (hx : Sat (aEnc ℓ Pt) (spqrVnT (ℓ := ℓ) (Pt := Pt)) (spqrVnWorkShpK ℓ Pt) x) :
    spqrQL .spqrChainFromVn x ≤ 6100000 := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrChainFromVn rfl x
  rcases x with ⟨ak, u1, u2, pr?⟩
  have : (aEnc ℓ Pt (.bytes 32) ak).length ≤ 577 := hx.1.2
  have : (aEnc ℓ Pt .u32 u1).length = 32 := encode_bv_length _
  have : (aEnc ℓ Pt .u32 u2).length = 32 := encode_bv_length _
  have := layEnc_spqrParamsOpt_le (ℓ := ℓ) (Pt := Pt) pr?
  dsimp only [layLen] at *
  rw [lP, layEnc_base, lP, layEnc_base, lP, layEnc_base] at h; omega

private theorem spqrChainAddEpoch_toQ_len_le (x : spqrDom .spqrChainAddEpoch)
    (hx : ChainK ℓ Pt x.1) : spqrQL .spqrChainAddEpoch x ≤ 6100000 := by
  have hq := spqrOp_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrChainAddEpoch x
    (congrArg (fun l => ([false, true] ++ sessOpTagBits (.spqr .spqrChainAddEpoch) ++ l).length)
      (noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) (sessDom_noTbl _) [] x))
  rcases x with ⟨ch, ep, sec⟩; dsimp only at hx; unfold ChainK at hx
  have : (aEnc ℓ Pt .u64 ep).length = 64 := encode_bv_length _
  have : (aEnc ℓ Pt .bv256 sec).length = 256 := encode_bv_length _
  have h2 : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod U64 BV256) aN) (ep, sec)).length = 320 := by
    rw [lP, layEnc_base, layEnc_base]; omega
  have hl : layLen ℓ Pt (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) (sessDom_noTbl _)
      (ch, ep, sec) ≤ 6000320 := by
    dsimp only [layLen]; rw [lP, h2]; omega
  exact hq.trans (by omega)

private theorem spqrChainNextKey_toQ_len_le {L N : ℕ} (hLN : L + 64 ≤ N)
    (x : spqrDom .spqrChainNextKey) (hx : bLen ℓ Pt x.1 ≤ L) :
    spqrQL .spqrChainNextKey x ≤ N := by
  have h := spqrFlat_toQ_len (S := S) (MP := MP) (hWin := hWin) .spqrChainNextKey rfl x
  rcases x with ⟨_, u⟩; dsimp only [bLen, layLen] at hx h
  have : (aEnc ℓ Pt .u32 u).length = 32 := encode_bv_length _
  rw [lP, layEnc_base, layEnc_base] at h; omega
end SpqrToQ
end SpqrAlgebra

/-! ## §11. Pure List/SPQR Helper `PureBnd`s & §12. Shared Chain Sub-Certificates -/

section PureHelpers
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

local notation "PB" => PureBnd ℓ w Pt MP
local notation "LE" => liftDrE (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
local notation "dOO" => drOO ℓ MP
local notation "lΓ" => liftCtx (Pt := Pt)

local notation "aE" => aEnc ℓ Pt
local notation "POp" => atomicPureOps ℓ Pt
private theorem foldr_snd_len_le {α β : Type} (f : α → ℕ × List β → ℕ × List β)
    (hf : ∀ x acc, (f x acc).2.length ≤ acc.2.length + 1) (n0 : ℕ) (xs : List α) :
    (xs.foldr f (n0, [])).2.length ≤ xs.length :=
  foldr_inv_len f (n0, []) (fun m acc => acc.2.length ≤ m) le_rfl
    (fun x _ acc h => (hf x acc).trans (Nat.add_le_add_right h 1)) xs

section PureHelpersW
variable (hWin : RAMWordWindow w)
include hWin
local notation "pbZ" => PureBnd.zw hWin _ rfl
local notation "pbS" => PureBnd.ofStatic hWin _ rfl

private theorem pureBnd_foldr_consLen {Γ : KACtx ℓ Pt} {a b : KATy ℓ Pt} {P : Env Γ → Prop}
    (K : ℕ) (hK : K ≤ 1000000000) {el : AExpr ℓ MP Γ (.list a)}
    {ez : AExpr ℓ MP Γ (.prod .nat (.list b))}
    {ef : AExpr ℓ MP (a :: .prod .nat (.list b) :: Γ) (.prod .nat (.list b))}
    {Bl Bz Bf : ℕ} (hl : PB el P Bl) (hz : PB ez P Bz) (hz0 : ∀ ρ, P ρ → (ez.eval ρ).2.length ≤ 0)
    (hstep : ∀ ρ x m acc, P ρ → m < K → acc.2.length ≤ m →
      (ef.eval (.cons x (.cons acc ρ))).2.length ≤ m + 1)
    (hf : PB ef (fun ρ' => ∃ m < K, P (envTl (envTl ρ')) ∧ (envHd (envTl ρ')).2.length ≤ m) Bf) :
    PB (.snd (.foldrB K el ez ef)) P (Bl + Bz + K * Bf) :=
  PureBnd.snd (PureBnd.foldrB_inv K (fits_of_lt64 hWin (by omega))
    (fun _ m (acc : ℕ × List b.denote) => acc.2.length ≤ m) hl hz hz0 hstep hf)

omit [BitCodec Pt] in
private theorem fits_cons_v2 {Γ : KACtx ℓ Pt}
    {c a b : KATy ℓ Pt} {Q : Prop} {K : ℕ} (hK : K ≤ 1000000000)
    (ρ : Env (c :: a :: .prod .nat (.list b) :: Γ))
    (h : ∃ m < K, Q ∧ (envHd (envTl (envTl ρ))).2.length ≤ m) :
    Fits w (((Expr.snd (.var (.succ (.succ .zero))) :
      AExpr ℓ MP (c :: a :: .prod .nat (.list b) :: Γ) (.list b)).eval ρ).length + 1) := by
  obtain ⟨_, _, _, hi⟩ := h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩
  simp only [envTl, envHd] at hi
  exact fits_of_lt64 hWin (by change acc.2.length + 1 < 2 ^ 64; omega)

private theorem pb_foldr_cons_step {Γ : KACtx ℓ Pt}
    {a b c : KATy ℓ Pt} {P : Env Γ → Prop} {K Bf : ℕ} (hK : K ≤ 1000000000)
    {e0 : AExpr ℓ MP (a :: .prod .nat (.list b) :: Γ) c}
    {en : AExpr ℓ MP (c :: a :: .prod .nat (.list b) :: Γ) .nat}
    {ex : AExpr ℓ MP (c :: a :: .prod .nat (.list b) :: Γ) b}
    (h0 : staticPureBound e0 = some 0) (hn : isZeroWork en = true)
    (hx : PB ex (fun ρ => (∃ m < K, P (envTl (envTl (envTl ρ))) ∧
      (envHd (envTl (envTl ρ))).2.length ≤ m) ∧ envHd ρ = e0.eval (envTl ρ)) Bf) :
    PB (.letE e0 (.pair en (.cons ex (.snd (.var (.succ (.succ .zero)))))))
      (fun ρ' => ∃ m < K, P (envTl (envTl ρ')) ∧ (envHd (envTl ρ')).2.length ≤ m)
      (0 + (0 + (Bf + 0))) :=
  PureBnd.letE (PureBnd.ofStatic hWin _ h0) (PureBnd.pair (PureBnd.zw hWin _ hn)
      (PureBnd.cons hx pbZ fun ρ h => fits_cons_v2 hWin hK ρ h.1))

private theorem pb_foldr_ite_step {Γ : KACtx ℓ Pt}
    {a b c : KATy ℓ Pt} {P : Env Γ → Prop} {K : ℕ} (hK : K ≤ 1000000000)
    {e0 : AExpr ℓ MP (a :: .prod .nat (.list b) :: Γ) c}
    {en : AExpr ℓ MP (c :: a :: .prod .nat (.list b) :: Γ) .nat}
    {ec : AExpr ℓ MP (c :: a :: .prod .nat (.list b) :: Γ) .bool}
    {ex : AExpr ℓ MP (c :: a :: .prod .nat (.list b) :: Γ) b}
    (h0 : staticPureBound e0 = some 0) (hn : isZeroWork en = true)
    (hc : staticPureBound ec = some 0)
    (hx : PB ex (fun ρ => (∃ m < K, P (envTl (envTl (envTl ρ))) ∧
      (envHd (envTl (envTl ρ))).2.length ≤ m) ∧ envHd ρ = e0.eval (envTl ρ)) 0) :
    PB (.letE e0 (.pair en (.ite ec (.cons ex (.snd (.var (.succ (.succ .zero)))))
        (.snd (.var (.succ (.succ .zero)))))))
      (fun ρ' => ∃ m < K, P (envTl (envTl ρ')) ∧ (envHd (envTl ρ')).2.length ≤ m)
      (0 + (0 + (0 + max (0 + 0) 0))) :=
  PureBnd.letE (PureBnd.ofStatic hWin _ h0) (PureBnd.pair (PureBnd.zw hWin _ hn)
      (PureBnd.ite (PureBnd.ofStatic hWin _ hc)
        (PureBnd.cons hx pbZ fun ρ h => fits_cons_v2 hWin hK ρ h.1) pbZ))

private theorem pureBnd_listGet {Γ : KECtx ℓ}
    {t : KETy ℓ} {P : Env (lΓ Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {idx : Expr dOO Γ .nat} {l : Expr dOO Γ (.list t)} {Bi Bl : ℕ}
    (hi : PB (LE idx) P Bi) (hl : PB (LE l) P Bl) : PB (LE (listGetExpr K idx l)) P (Bi + Bl) :=
  (PureBnd.letE_drop (hi.pair hl) (Bb := 0) (PureBnd.ofStatic hWin _ (by
    dsimp only [liftDrE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, staticPureBound, optAdd, optMax, optMul]
    rw [show Nat.ble K 1000000000 = true by rw [Nat.ble_eq]; exact hK]; rfl))).mono (by omega)

private theorem pureBnd_listDrop {Γ : KECtx ℓ}
    {t : KETy ℓ} {P : Env (lΓ Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {n : Expr dOO Γ .nat} {l : Expr dOO Γ (.list t)} {Bn Bl : ℕ}
    (hn : PB (LE n) P Bn) (hl : PB (LE l) P Bl) : PB (LE (listDropExpr K n l)) P (Bn + Bl) := by
  unfold listDropExpr; dsimp only [liftDrE]
  refine (PureBnd.letE_drop (hn.pair hl) (Bb := 0) ((pureBnd_foldr_consLen hWin K hK pbZ
    (PureBnd.ofStatic hWin _ (B := 0) (by
      dsimp only [liftDrE, Expr.v0, staticPureBound, optAdd]
      rw [show Nat.ble K 1000000000 = true by rw [Nat.ble_eq]; exact hK]; rfl))
    (fun _ _ => le_rfl)
    (fun _ _ m _ _ _ hi => by
      simp only [liftDrE, Expr.v0, Expr.v1, Expr.v3, liftVar, Expr.eval, Env.get]
      split_ifs; exact Nat.succ_le_succ hi; exact hi.trans (Nat.le_succ m))
    (pb_foldr_ite_step hWin hK rfl rfl rfl pbZ)).mono
    (by simp only [Nat.max_self, Nat.add_zero, Nat.mul_zero]; omega))).mono (by omega)

private theorem pureBnd_listSet {Γ : KECtx ℓ}
    {t : KETy ℓ} {P : Env (lΓ Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {idx : Expr dOO Γ .nat} {val : Expr dOO Γ t} {l : Expr dOO Γ (.list t)} {Bi Bv Bl : ℕ}
    (hi : PB (LE idx) P Bi) (hv : PB (LE val) P Bv) (hl : PB (LE l) P Bl) :
    PB (LE (listSetExpr K idx val l)) P (Bi + Bv + Bl) := by
  unfold listSetExpr; dsimp only [liftDrE]
  refine (PureBnd.letE_drop (hi.pair (hv.pair hl)) (Bb := 0) ((pureBnd_foldr_consLen hWin K hK pbZ
    (PureBnd.ofStatic hWin _ (B := 0) (by
      dsimp only [liftDrE, Expr.v0, staticPureBound, optAdd]
      rw [show Nat.ble K 1000000000 = true by rw [Nat.ble_eq]; exact hK]; rfl))
    (fun _ _ => le_rfl)
    (fun _ _ _ _ _ _ hi => by
      simp only [liftDrE, Expr.v0, Expr.v1, Expr.v3, liftVar, Expr.eval, Env.get, List.length_cons]
      omega)
    (pb_foldr_cons_step hWin hK rfl rfl pbZ)).mono (by omega))).mono (by omega)

private theorem pureBnd_spqrEpochIdx {Γ : KECtx ℓ}
    {P : Env (lΓ Γ) → Prop} {curEp : Expr dOO Γ cU64} {linksLen : Expr dOO Γ .nat}
    {epoch : Expr dOO Γ cU64} {Bc Bl Be : ℕ} (hc : PB (LE curEp) P Bc) (hl : PB (LE linksLen) P Bl)
    (he : PB (LE epoch) P Be) :
    PB (LE (spqrEpochIdxExpr curEp linksLen epoch)) P (Bc + Bl + Be + 126400) :=
  (PureBnd.letE_drop (hc.pair (hl.pair he)) pbS).mono (by omega)

private theorem pureBnd_linksClearSendPrefix {Γ : KECtx ℓ}
    {P : Env (lΓ Γ) → Prop} {n : Expr dOO Γ .nat} {lks : Expr dOO Γ (.list cSpqrEpochLinkT)}
    {Bn Bl : ℕ} (hn : PB (LE n) P Bn) (hl : PB (LE lks) P Bl) :
    PB (LE (linksClearSendPrefixExpr n lks)) P (Bn + Bl + 236800) := by
  unfold linksClearSendPrefixExpr; dsimp only [liftDrE]
  refine (PureBnd.letE_drop (hn.pair hl) (Bb := 236800) ((pureBnd_foldr_consLen hWin 4 (by decide)
    pbZ pbS (fun _ _ => le_rfl)
    (fun _ _ _ _ _ _ hi => by
      simp only [liftDrE, Expr.v0, Expr.v1, Expr.v3, liftVar, Expr.eval, Env.get, List.length_cons]
      omega)
    (pb_foldr_cons_step hWin (K := 4) (by decide) rfl rfl
      ((pbS).mono (by decide : _ ≤ 59200)))).mono (by omega))).mono (by omega)

private theorem pureBnd_spqrListRev {Γ : KECtx ℓ}
    {t : KETy ℓ} {P : Env (lΓ Γ) → Prop} (K : ℕ) (hK : K ≤ 1000000000)
    {dflt : Expr dOO Γ t} {l : Expr dOO Γ (.list t)} {Bd Bl : ℕ}
    (hd : PB (LE dflt) P Bd) (hl : PB (LE l) P Bl) : PB (LE (spqrListRevExpr K dflt l)) P (Bd + Bl) := by
  have hK' : Fits w K := fits_of_lt64 hWin (by omega)
  have hle : Nat.ble K 1000000000 = true := by rw [Nat.ble_eq]; exact hK
  unfold spqrListRevExpr; dsimp only [liftDrE]
  refine (PureBnd.letE_drop (hd.pair ((PureBnd.nat K hK').take hl)) (Bb := 0)
    ((PureBnd.letE_drop pbZ (Bb := 0) ((PureBnd.letE_drop (PureBnd.ofStatic hWin _ (B := 0) (by
        dsimp only [liftDrE, Expr.v0, Expr.v1, Expr.v2, staticPureBound, optAdd, optMul]
        rw [hle]; rfl)) (Bb := 0)
        ((pureBnd_foldr_consLen hWin K hK pbZ pbZ (fun _ _ => le_rfl) (fun _ _ _ _ _ _ hi => by
            simp only [liftDrE, Expr.v0, Expr.v1, Expr.v3, Expr.v4, liftVar, Expr.eval, Env.get,
              List.length_cons]; omega)
          (pb_foldr_cons_step hWin hK rfl rfl pbS)).mono (by omega))).mono (by omega))).mono
        (by omega))).mono (by omega)

private theorem pureBnd_bytesLen32 {Γ : KACtx ℓ Pt}
    {a : AExpr ℓ MP Γ (B 32)} {P : Env Γ → Prop} {Ba : ℕ} (ha : PB a P Ba)
    (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ 666666) : PB (Expr.op (O := KAOp ℓ MP)
      (.inl (.inl (.bytesLen 32))) a) P (Ba + 34000000) := by
  have hio : ∀ ρ, P ρ → (POp).ioW (.bytesLen 32) (a.eval ρ) ≤ 21000 := fun ρ hP => by
    have hl := hlen ρ hP; have := bits_le_of_le_pow (k := 20) (le_trans hl (by norm_num))
    change ((a.eval ρ).length + 31) / 32 + 1 + (bits (a.eval ρ).length / 256 + 1) ≤ 21000; omega
  exact PureBnd.atomicOp hWin (Bo := 34000000) (.bytesLen 32) a ha
    (fun ρ hP => fits_of_lt64 hWin (lt_of_le_of_lt (hlen ρ hP) (by norm_num)))
    (fun ρ hP => (hio ρ hP).trans (by norm_num))
    (fun ρ hP => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
      have := hio ρ hP; change 1600 * 8 + 1600 * (POp).ioW (.bytesLen 32) (a.eval ρ) ≤ _; omega))

private theorem pureBnd_spqrPrevGet {Γ : KECtx ℓ}
    {P : Env (lΓ Γ) → Prop} {es : Expr dOO Γ (.list cSpqrPrevEntryT)} {tl : Expr dOO Γ (cB 35)}
    {atIdx curCtr maxOoo : Expr dOO Γ cU32} {Be Bt Ba Bc Bm : ℕ} (he : PB (LE es) P Be)
    (ht : PB (LE tl) P Bt) (ha : PB (LE atIdx) P Ba) (hc : PB (LE curCtr) P Bc)
    (hm : PB (LE maxOoo) P Bm) (htlen : ∀ ρ, P ρ → ((LE tl).eval ρ).length ≤ 2 ^ 20) :
    PB (LE (spqrPrevGetExpr es tl atIdx curCtr maxOoo)) P (Be + Bt + Ba + Bc + Bm + 100000000) := by
  unfold spqrPrevGetExpr spqrPrevGetFuelExpr; dsimp only [liftDrE]
  refine (PureBnd.letE ((he.pair ht).pair (ha.pair (hc.pair hm))) (Bb := 100000000) ((PureBnd.ite
      (PureBnd.not (pureBnd_bytesEq_nil35 hWin pbZ fun ρ ⟨hP, heq⟩ => by
        rcases ρ with _ | ⟨_, ρ⟩
        simp only [liftDrE, Expr.v0, liftVar, envTl, envHd, Expr.eval, Env.get] at heq hP ⊢
        rw [heq]; exact htlen ρ hP)) pbZ
      ((PureBnd.ite pbS pbZ (PureBnd.ite pbS pbZ (PureBnd.letE_drop pbS
        (PureBnd.caseOpt pbS pbZ (PureBnd.letE_drop pbS
          (PureBnd.caseOpt (pureBnd_listGet hWin 2201 (by decide) pbZ pbZ) pbZ
            (PureBnd.some (((pbS).take (pureBnd_listSet hWin 2201 (by decide) pbZ pbS pbZ)).pair
              pbZ)))))))).conseq (fun _ _ => trivial) le_rfl)).mono (by decide))).mono (by omega)

private theorem pureBnd_spqrPrevGc {Γ : KECtx ℓ}
    {P : Env (lΓ Γ) → Prop} {es : Expr dOO Γ (.list cSpqrPrevEntryT)}
    {curKey maxOoo : Expr dOO Γ cU32} {trimSize : Expr dOO Γ .nat} {Be Bc Bm Bt : ℕ}
    (he : PB (LE es) P Be) (hc : PB (LE curKey) P Bc) (hm : PB (LE maxOoo) P Bm)
    (ht : PB (LE trimSize) P Bt) :
    PB (LE (spqrPrevGcExpr es curKey maxOoo trimSize)) P (Be + Bc + Bm + Bt + 2 ^ 27) := by
  unfold spqrPrevGcExpr spqrPrevGcFuelExpr; dsimp only [liftDrE]
  have hK : Fits w 4201 := fits_of_lt64 hWin (by decide)
  refine (PureBnd.letE_drop (((PureBnd.nat 4201 hK).take he).pair (hc.pair (hm.pair ht)))
    (Bb := 2 ^ 27) ?_).mono (by omega)
  refine (PureBnd.letE_drop pbZ (Bb := 100000000) ?_).mono (by decide)
  refine (PureBnd.ite (Bb := 99000000) pbS pbZ ?_).mono (by decide)
  refine (PureBnd.ite (Bb := 98000000) pbS pbZ ?_).mono (by decide)
  refine (PureBnd.letE_drop (Bb := 97000000) pbS ?_).mono (by decide)
  refine (PureBnd.letE_drop (Bb := 96000000) pbS ?_).mono (by decide)
  refine (PureBnd.letE_drop (Ba := 0 + 0 + 4201 * 8000) (Bb := 0 + 0 + 4201 * 0) ?_ ?_).mono
    (by decide)
  · exact PureBnd.foldrB_inv 4201 hK (Bl := 0) (Bz := 0) (Bf := 8000)
      (fun _ m (acc : ℕ × (ℕ × (ℕ → (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote))) => acc.1 ≤ m)
      pbZ pbS (fun _ _ => le_rfl)
      (fun _ _ m _ _ _ hi => by
        dsimp only [liftDrE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval]
        simp only [Env.get]; split_ifs <;> omega)
      (PureBnd.ite (Bc := 0) (Ba := 8000) (Bb := 0) pbS
        (PureBnd.ite (Bc := 8000) (Ba := 0) (Bb := 0) ((pbS).mono (by decide)) pbS
          ((PureBnd.pair (PureBnd.add pbZ pbS fun ρ h => by
            obtain ⟨_, _, _, hi⟩ := h; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
            exact fits_of_lt64 hWin (by
              simp only [liftDrE, Expr.v1, liftVar, Expr.eval, Env.get, envTl, envHd] at hi ⊢; omega))
            pbS).mono (by decide))) pbZ)
  · exact PureBnd.some ((pureBnd_foldr_consLen hWin 4201 (by decide) pbZ pbZ (fun _ _ => le_rfl)
      (fun _ _ m _ _ _ hi => by
        dsimp only [liftDrE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar, Expr.eval]
        simp only [Env.get]; split_ifs; exact Nat.succ_le_succ hi; exact hi.trans (Nat.le_succ m))
      (pb_foldr_ite_step hWin (K := 4201) (by decide) rfl rfl rfl pbS)).mono
      (by simp only [Nat.max_self, Nat.add_zero, Nat.mul_zero]; omega))

private theorem pureBnd_spqrAssembleMsg
    {Γ : KACtx ℓ Pt} {a : AExpr ℓ MP Γ (.prod U64 (.prod U32 (B 64)))}
    {P : Env Γ → Prop} {Ba : ℕ} (ha : PB a P Ba)
    (hsfx : ∀ ρ, P ρ → (aE (.bytes 64) (a.eval ρ).2.2).length ≤ 2 ^ 20) :
    PB (Expr.op (O := KAOp ℓ MP) (.inl (.inl .spqrAssembleMsg)) a) P (Ba + 6000000) := by
  have hout : ∀ x : (Ty.prod U64 (.prod U32 (B (ℓ := ℓ) (Pt := Pt) 64))).denote,
      ((POp).eval .spqrAssembleMsg x).length ≤ 96 := fun _ => List.length_take_le (32 * 3) _
  have hio : ∀ ρ, P ρ → (POp).ioW .spqrAssembleMsg (a.eval ρ) ≤ 3700 := fun ρ hP => by
    have hs := hsfx ρ hP; rw [aEnc_bytes_length] at hs; have := hout (a.eval ρ)
    change 1 + 1 + (1 + 1 + (((a.eval ρ).2.2.length + 31) / 32 + 1)) +
      ((((POp).eval .spqrAssembleMsg (a.eval ρ)).length + 31) / 32 + 1) ≤ 3700; omega
  exact PureBnd.atomicOp hWin (Bo := 6000000) .spqrAssembleMsg a ha
    (fun ρ _ => fits_of_lt64 hWin (by rw [aEnc_bytes_length]; have := hout (a.eval ρ); omega))
    (fun ρ hP => (hio ρ hP).trans (by norm_num))
    (fun ρ hP => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
      have := hio ρ hP; change 1600 * 6 + 1600 * (POp).ioW .spqrAssembleMsg (a.eval ρ) ≤ _; omega))
end PureHelpersW

omit [BitCodec Pt] in
private theorem spqrListRev_length_le {Γ : KECtx ℓ} {t : KETy ℓ}
    (K : ℕ) (dflt : Expr dOO Γ t) (l : Expr dOO Γ (.list t)) (ρ : Env (lΓ Γ)) :
    ((LE (spqrListRevExpr K dflt l)).eval ρ).length ≤ K := by
  simp only [spqrListRevExpr, liftDrE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, liftVar,
    Expr.eval, Env.get]
  exact (foldr_snd_len_le _ (fun _ acc => by simp only [List.length_cons]; omega) _ _).trans
    (by simp only [List.length_take]; omega)

private theorem eval_ite_none_some {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)}
    {a : Ty S₀} {c : Expr O Γ .bool} {f : Expr O Γ (.opt a)} {ρ : Env Γ} {y : a.denote}
    (h : (Expr.ite c .none f).eval ρ = some y) : f.eval ρ = some y := by
  dsimp only [Expr.eval] at h
  by_cases hc : c.eval ρ = true <;> simp only [hc, ite_true] at h
  · cases h
  · exact h

private theorem eval_caseOpt_none_some {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)}
    {a b : Ty S₀} {e : Expr O Γ (.opt a)} {s : Expr O (a :: Γ) (.opt b)} {ρ : Env Γ}
    {y : b.denote} (h : (Expr.caseOpt e .none s).eval ρ = some y) :
    ∃ x, s.eval (.cons x ρ) = some y := by
  dsimp only [Expr.eval] at h
  cases he : e.eval ρ with
  | none => rw [he] at h; cases h
  | some x => rw [he] at h; exact ⟨x, h⟩

private theorem eval_letE_some {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a b : Ty S₀}
    {e : Expr O Γ a} {body : Expr O (a :: Γ) (.opt b)} {ρ : Env Γ} {y : b.denote}
    (h : (Expr.letE e body).eval ρ = some y) : body.eval (.cons (e.eval ρ) ρ) = some y := h

private theorem eval_ite_some_cases {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)}
    {a : Ty S₀} {c : Expr O Γ .bool} {t f : Expr O Γ (.opt a)} {ρ : Env Γ} {y : a.denote}
    (h : (Expr.ite c t f).eval ρ = some y) : t.eval ρ = some y ∨ f.eval ρ = some y := by
  dsimp only [Expr.eval] at h
  by_cases hc : c.eval ρ = true <;> simp only [hc, ite_true] at h
  · exact Or.inl h
  · exact Or.inr h

omit [BitCodec Pt] in
private theorem spqrPrevGet_len_le {Γ : KECtx ℓ}
    (es : Expr dOO Γ (.list cSpqrPrevEntryT)) (tl : Expr dOO Γ (cB 35))
    (atIdx curCtr maxOoo : Expr dOO Γ cU32) (ρ : Env (lΓ Γ))
    (res : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote × BitVec 256)
    (hres : (LE (spqrPrevGetExpr es tl atIdx curCtr maxOoo)).eval ρ = some res) :
    res.1.length ≤ 2201 := by
  unfold spqrPrevGetExpr spqrPrevGetFuelExpr at hres
  have h1 := eval_letE_some (eval_ite_none_some (eval_ite_none_some (eval_ite_none_some (eval_letE_some hres))))
  obtain ⟨_, h2⟩ := eval_caseOpt_none_some h1
  obtain ⟨_, h3⟩ := eval_caseOpt_none_some (eval_letE_some h2)
  injection h3 with h3'; rw [← h3']; dsimp only [liftDrE, Expr.eval]; simp only [List.length_take]
  refine (Nat.min_le_right _ _).trans ?_; dsimp only [listSetExpr, liftDrE, Expr.eval]
  exact (foldr_snd_len_le _ (fun _ acc => by
    change (_ :: acc.2).length ≤ acc.2.length + 1; simp only [List.length_cons, le_refl]) _ _).trans
    (by simp only [List.length_take]; omega)

private theorem ite_cons_len_le {α : Type} {c : Prop} [Decidable c] {x : α} {l : List α} :
    (if c then x :: l else l).length ≤ l.length + 1 := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, List.length_cons, le_refl]
  · simp only [hc, ↓reduceIte]; exact Nat.le_succ _

omit [BitCodec Pt] in
private theorem spqrPrevGc_io_le {Γ : KECtx ℓ}
    (es : Expr dOO Γ (.list cSpqrPrevEntryT)) (curKey maxOoo : Expr dOO Γ cU32)
    (trimSize : Expr dOO Γ .nat) (ρ : Env (lΓ Γ))
    (l : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote)
    (hl : (LE (spqrPrevGcExpr es curKey maxOoo trimSize)).eval ρ = some l) :
    entriesIo ℓ Pt l ≤ entriesIo ℓ Pt ((LE es).eval ρ) := by
  have hlen : l.length ≤ ((LE es).eval ρ).length := by
    unfold spqrPrevGcExpr spqrPrevGcFuelExpr at hl
    rcases eval_ite_some_cases (eval_letE_some (eval_letE_some hl)) with h1 | h1
    · injection h1 with h1'; rw [← h1']; exact List.length_take_le' 4201 _
    · have h2 := eval_letE_some (eval_letE_some (eval_letE_some (eval_ite_none_some h1)))
      injection h2 with h2'; rw [← h2']; dsimp only [liftDrE, Expr.eval]
      exact (foldr_snd_len_le _ (fun _ _ => ite_cons_len_le) _ _).trans
        ((List.length_take_le' 4201 _).trans (List.length_take_le' 4201 _))
  rw [entriesIo_eq_len, entriesIo_eq_len]; omega

omit [BitCodec Pt] in
private theorem eval_lift_listGet4 {Γ : KECtx ℓ}
    (idx : Expr dOO Γ .nat) (l : Expr dOO Γ (.list cSpqrEpochLinkT)) (ρ : Env (lΓ Γ)) :
    (LE (listGetExpr 4 idx l)).eval ρ = (((LE l).eval ρ).take 4)[(LE idx).eval ρ]? := by
  have he := eval_listGetExpr (O := dOO) (t := cSpqrEpochLinkT) 4 (idx := .var .zero)
    (l := .var (.succ .zero)) (.cons ((LE idx).eval ρ) (.cons (((LE l).eval ρ).take 4) .nil))
    (by dsimp only [Expr.eval, Env.get]; exact List.length_take_le 4 _)
  simp only [listGetExpr, liftDrE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar,
    Expr.eval, Env.get, List.take_take] at he ⊢
  exact (he : _ = _)

omit [BitCodec Pt] in
private theorem eval_lift_listSet4 {Γ : KECtx ℓ}
    (idx : Expr dOO Γ .nat) (val : Expr dOO Γ cSpqrEpochLinkT)
    (l : Expr dOO Γ (.list cSpqrEpochLinkT)) (ρ : Env (lΓ Γ)) :
    (LE (listSetExpr 4 idx val l)).eval ρ =
      (((LE l).eval ρ).take 4).set ((LE idx).eval ρ) ((LE val).eval ρ) := by
  have he := eval_listSetExpr (O := dOO) (t := cSpqrEpochLinkT) 4 (idx := .var .zero)
    (val := .var (.succ .zero)) (l := .var (.succ (.succ .zero)))
    (.cons ((LE idx).eval ρ) (.cons ((LE val).eval ρ) (.cons (((LE l).eval ρ).take 4) .nil)))
    (by dsimp only [Expr.eval, Env.get]; exact List.length_take_le 4 _)
  simp only [listSetExpr, liftDrE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar,
    Expr.eval, Env.get, List.take_take] at he ⊢
  exact (he : _ = _)

omit [BitCodec Pt] in
private theorem eval_lift_listDrop4 {Γ : KECtx ℓ}
    (n : Expr dOO Γ .nat) (l : Expr dOO Γ (.list cSpqrEpochLinkT)) (ρ : Env (lΓ Γ)) :
    (LE (listDropExpr 4 n l)).eval ρ = (((LE l).eval ρ).take 4).drop ((LE n).eval ρ) := by
  have he := eval_listDropExpr (O := dOO) (t := cSpqrEpochLinkT) 4 (n := .var .zero)
    (l := .var (.succ .zero)) (.cons ((LE n).eval ρ) (.cons (((LE l).eval ρ).take 4) .nil))
    (by dsimp only [Expr.eval, Env.get]; exact List.length_take_le 4 _)
  simp only [listDropExpr, liftDrE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, liftVar,
    Expr.eval, Env.get, List.take_take] at he ⊢
  exact (he : _ = _)

omit [BitCodec Pt] in
private theorem eval_lift_linksClearSendPrefix {Γ : KECtx ℓ}
    (n : Expr dOO Γ .nat) (links : Expr dOO Γ (.list cSpqrEpochLinkT))
    (ρ : Env (lΓ Γ)) (hlen : ((LE links).eval ρ).length ≤ 4) :
    (LE (linksClearSendPrefixExpr n links)).eval ρ =
      clearSendPrefixV (ℓ := ℓ) ((LE n).eval ρ) ((LE links).eval ρ) := by
  have he := eval_linksClearSendPrefixExpr (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) (Pt := Pt) (Γ := [.nat, .list cSpqrEpochLinkT])
    (n := .var .zero) (links := .var (.succ .zero))
    (.cons ((LE n).eval ρ) (.cons ((LE links).eval ρ) .nil)) hlen
  have hbl1 : ∀ {Γ' : KECtx ℓ} (ρ' : Env Γ'),
      (e2ePureOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.bytesLit 32 []) .unit).eval ρ' = [] := fun _ => rfl
  have hbl2 : ∀ {Γ' : KECtx ℓ} (ρ' : Env (lΓ Γ')),
      (LE (e2ePureOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.bytesLit 32 []) .unit)).eval ρ' = [] := fun _ => rfl
  dsimp only [linksClearSendPrefixExpr, clearLinkSendNextExpr, liftDrE, Expr.v0, Expr.v1,
    Expr.v2, Expr.v3, liftVar, Expr.eval] at he ⊢
  simp only [Env.get, List.take_of_length_le hlen, hbl1, hbl2] at he ⊢
  change @Eq (List (cSpqrEpochLinkT (ℓ := ℓ)).denote) _ _; rw [← he]
  congr 1; congr 1; funext x acc
  by_cases hlt : acc.1 - 1 < (LE n).eval ρ
  · simp only [hlt, decide_true, ↓reduceIte]; cases x.1 <;> rfl
  · simp [hlt]
end PureHelpers

section SharedChain
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {qc : KindQC S ℓ w Pt MP hWin}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "KC" => KCOK S ℓ w cap MP hWin qc Q_dom
local notation "pF" => exprFitsW w (aEnc ℓ Pt)
local notation "pW" => exprWork (rkPureOpW ℓ Pt w)
local notation "AC" => Comp (KAOp ℓ MP) (e2eKeyIndTargetIface S ℓ Pt)

private theorem keokT {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    {P : Env Γ → Prop} (e : AExpr ℓ MP Γ t) (hs : isStruct e = true) :
    KE P e (fun _ _ => True) 0 := KEOK.struct e hs fun _ _ => trivial

private theorem kcok_ret_none {Γ : KACtx ℓ Pt}
    {a : KATy ℓ Pt} {P : Env Γ → Prop} {Q : Env Γ → a.denote → Prop} {B : ℕ} :
    KC P (.ret (.none : AExpr ℓ MP Γ (.opt a))) (fun ρ y => ∀ x, y = some x → Q ρ x) B :=
  KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ _ h => nomatch h)) (Nat.zero_le B)

private theorem kcok_ret_none_sat {Γ : KACtx ℓ Pt}
    {a : KATy ℓ Pt} {s : Shp a} {P : Env Γ → Prop} {B : ℕ} :
    KC P (.ret (.none : AExpr ℓ MP Γ (.opt a))) (fun _ y => Sat (aEnc ℓ Pt) (.opt a) s y) B :=
  KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun _ _ => trivial)) (Nat.zero_le B)

private theorem liftDrC_kcok {Γ : KECtx ℓ} {t : KETy ℓ}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} {c : Comp (drOO ℓ MP) (drIe ℓ) Γ t}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (h : KC P (liftDrC S ℓ MP c) Q B) :
    KC P (liftE2ECoinComp (kTgt S ℓ Pt) rfl c) Q B := h

private theorem kcok_ite_true {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    {P : Env Γ → Prop} {ec : AExpr ℓ MP Γ .bool} {ct cf : AC Γ t}
    {Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ} (hc : KE P ec (fun _ _ => True) Bc)
    (ht : KC P ct Q Bbody) (hf : KC P cf Q Bbody) : KC P (.ite ec ct cf) Q (Bc + Bbody) :=
  KCOK.ite hc (KCOK.conseq ht (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl)
    (KCOK.conseq hf (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl)

private theorem kcok_bind_true {Γ : KACtx ℓ Pt}
    {a b : KATy ℓ Pt} {P : Env Γ → Prop} {ca : AC Γ a} {cb : AC (a :: Γ) b}
    {Q : Env Γ → b.denote → Prop} {Ba Bb : ℕ} (ha : KC P ca (fun _ _ => True) Ba)
    (hb : KC (fun ρ => P (envTl ρ)) cb (fun ρ y => Q (envTl ρ) y) Bb) :
    KC P (.bind ca cb) Q (Ba + Bb) :=
  KCOK.bind ha (KCOK.conseq hb (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl)

private theorem kcok_caseOpt_true {Γ : KACtx ℓ Pt}
    {a t : KATy ℓ Pt} {P : Env Γ → Prop} {ee : AExpr ℓ MP Γ (.opt a)}
    {cn : AC Γ t} {cs : AC (a :: Γ) t} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : KE P ee (fun _ _ => True) Be) (hn : KC P cn Q Bbody)
    (hs : KC (fun ρ => P (envTl ρ)) cs (fun ρ y => Q (envTl ρ) y) Bbody) :
    KC P (.caseOpt ee cn cs) Q (Be + Bbody) :=
  KCOK.caseOpt he (KCOK.conseq hn (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl)
    (KCOK.conseq hs (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl)

private theorem kcok_bindOpt_gen {Γ : KACtx ℓ Pt} {a b : KATy ℓ Pt}
    {P : Env Γ → Prop} {Qa : Env Γ → Option a.denote → Prop} {c1 : AC Γ (.opt a)}
    {e : AExpr ℓ MP (.opt a :: Γ) (.opt a)} {en : AExpr ℓ MP (.opt a :: Γ) (.opt b)}
    {cs : AC (a :: .opt a :: Γ) (.opt b)} {Q : Env Γ → (Ty.opt b).denote → Prop} {B1 B2 : ℕ}
    (hc1 : KC P c1 Qa B1) (he : e = .var .zero) (hen : en = .none) (hnone : ∀ ρ, P ρ → Q ρ none)
    (hs : KC (fun ρ' => P (envTl (envTl ρ')) ∧ Qa (envTl (envTl ρ')) (some (envHd ρ')))
      cs (fun ρ' y => Q (envTl (envTl ρ')) y) B2) :
    KC P (.bind c1 (.caseOpt e (.ret en) cs)) Q (B1 + (0 + B2)) := by
  subst he hen
  exact KCOK.bind hc1 (KCOK.caseOpt (Qe := fun ρ o => Qa (envTl ρ) o)
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2)
    (KCOK.mono (B := 0) (KCOK.ret (KEOK.struct _ rfl fun ρ h => hnone _ h.1.1)) (Nat.zero_le _))
    (KCOK.conseq hs (fun _ h _ => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h) le_rfl))

private theorem kcok_bindOpt {Γ : KACtx ℓ Pt} {a b : KATy ℓ Pt}
    {P : Env Γ → Prop} {Qa : Env Γ → Option a.denote → Prop} {c1 : AC Γ (.opt a)}
    {e : AExpr ℓ MP (.opt a :: Γ) (.opt a)} {en : AExpr ℓ MP (.opt a :: Γ) (.opt b)}
    {cs : AC (a :: .opt a :: Γ) (.opt b)} {Q : Env Γ → b.denote → Prop} {B1 B2 : ℕ}
    (hc1 : KC P c1 Qa B1) (he : e = .var .zero) (hen : en = .none)
    (hs : KC (fun ρ' => P (envTl (envTl ρ')) ∧ Qa (envTl (envTl ρ')) (some (envHd ρ')))
      cs (fun ρ' (y : (Ty.opt b).denote) => ∀ x, y = some x → Q (envTl (envTl ρ')) x) B2) :
    KC P (.bind c1 (.caseOpt e (.ret en) cs))
      (fun ρ (y : (Ty.opt b).denote) => ∀ x, y = some x → Q ρ x) (B1 + (0 + B2)) :=
  kcok_bindOpt_gen (b := b) hc1 he hen (fun _ _ _ h => nomatch h) hs

private theorem kcok_bindOpt_sat {Γ : KACtx ℓ Pt} {a b : KATy ℓ Pt}
    {s : Shp b} {P : Env Γ → Prop} {Qa : Env Γ → Option a.denote → Prop} {c1 : AC Γ (.opt a)}
    {e : AExpr ℓ MP (.opt a :: Γ) (.opt a)} {en : AExpr ℓ MP (.opt a :: Γ) (.opt b)}
    {cs : AC (a :: .opt a :: Γ) (.opt b)} {B1 B2 : ℕ}
    (hc1 : KC P c1 Qa B1) (he : e = .var .zero) (hen : en = .none)
    (hs : KC (fun ρ' => P (envTl (envTl ρ')) ∧ Qa (envTl (envTl ρ')) (some (envHd ρ')))
      cs (fun _ (y : (Ty.opt b).denote) => Sat (aEnc ℓ Pt) (.opt b) s y) B2) :
    KC P (.bind c1 (.caseOpt e (.ret en) cs))
      (fun _ (y : (Ty.opt b).denote) => Sat (aEnc ℓ Pt) (.opt b) s y) (B1 + (0 + B2)) :=
  kcok_bindOpt_gen (b := b) hc1 he hen (fun _ _ => trivial) hs
end SharedChain

section SpqrChains
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) {qc : KindQC S ℓ w Pt MP hWin}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "KC" => KCOK S ℓ w cap MP hWin qc Q_dom
local notation "pF" => exprFitsW w (aEnc ℓ Pt)
local notation "pW" => exprWork (rkPureOpW ℓ Pt w)
local notation "LE" => liftDrE (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
local notation "LC" => liftDrC S ℓ MP
local notation "SQ" => SpqrQryOK S ℓ w Pt MP hWin qc Q_dom
local notation "TR" => (fun _ _ => True)
local notation "dOO" => drOO ℓ MP
local notation "lΓ" => liftCtx (Pt := Pt)
local notation "pbZ" => PureBnd.zw hWin _ rfl
local notation "pbS" => PureBnd.ofStatic hWin _ rfl
local notation "kT" => keokT _ rfl
local notation "kSt" => KEOK.struct _ rfl
local notation "kOS" => KEOK.ofStatic_true hWin _ rfl (by decide)
local notation "kOS0" => KEOK.ofStatic_true hWin _ rfl le_rfl
local notation "SpqrB32Sat" => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1)
local notation "SpqrResSat" => Sat (aEnc ℓ Pt) (Ty.opt (Ty.prod (B 32) (Ty.opt BV256))) ((11000, 9 * 352000 + 1), (1, 256))
local notation "VnSat" => Sat (aEnc ℓ Pt) (Ty.opt spqrVnT) (spqrVnWorkShpK ℓ Pt)
local notation "KeySat" => Sat (aEnc ℓ Pt) (Ty.opt BV256) (1, 256)

local notation "aE" => aEnc ℓ Pt
local notation "POp" => atomicPureOps ℓ Pt
local notation "sCh" => spqrChainT (ℓ := ℓ) (Pt := Pt)
local notation "sDir" => spqrDirT (ℓ := ℓ) (Pt := Pt)
local notation "sLk" => spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)
local notation "sPa" => spqrStatePartsT (ℓ := ℓ) (Pt := Pt)
local notation "lCC" => liftE2ECoinComp (kTgt S ℓ Pt) rfl

omit [Inhabited Pt] [Zero Pt] in
private theorem pb_chainSet4_ret (hWin : RAMWordWindow w) {Γ : KECtx ℓ} {t : KETy ℓ}
    {P : Env (lΓ Γ) → Prop} (e1 : Expr dOO Γ cU32) (e2 : Expr dOO Γ cU64)
    (eIdx : Expr dOO Γ .nat) (eVal : Expr dOO Γ cSpqrEpochLinkT)
    (eLks : Expr dOO Γ (.list cSpqrEpochLinkT))
    (eRest : Expr dOO Γ (.prod (cB 32) (.prod cU64 (.opt cSpqrParamsT)))) (eOut : Expr dOO Γ t)
    (h1 : isZeroWork (LE e1) = true := by rfl) (h2 : isZeroWork (LE e2) = true := by rfl)
    (hi : isZeroWork (LE eIdx) = true := by rfl) (hv : isZeroWork (LE eVal) = true := by rfl)
    (hl : isZeroWork (LE eLks) = true := by rfl) (hr : isZeroWork (LE eRest) = true := by rfl)
    (ho : isZeroWork (LE eOut) = true := by rfl) :
    PureBnd ℓ w Pt MP
      (LE (.some (.pair (.pair e1 (.pair e2 (.pair (listSetExpr 4 eIdx eVal eLks) eRest))) eOut)))
      P (0 + 0 + (0 + 0 + (0 + 0 + 0 + 0)) + 0) :=
  (PureBnd.some (PureBnd.pair
    (PureBnd.pair (PureBnd.zw hWin _ h1) (PureBnd.pair (PureBnd.zw hWin _ h2)
      (PureBnd.pair (pureBnd_listSet hWin 4 (by decide)
        (PureBnd.zw hWin _ hi) (PureBnd.zw hWin _ hv) (PureBnd.zw hWin _ hl))
        (PureBnd.zw hWin _ hr))))
    (PureBnd.zw hWin _ ho))).mono (by omega)

omit [Inhabited Pt] [Zero Pt] in
private theorem keok_spqrJoin_ret {Γ : KACtx ℓ Pt} {P : Env Γ → Prop}
    (a : AExpr ℓ MP Γ (sPa)) (ha : isStruct a = true)
    (hio : ∀ ρ, P ρ → (sPa).io (a.eval ρ) ≤ 6300000) :
    KE P (.op (O := KAOp ℓ MP) (Sum.inl (Sum.inl AtomicPureOp.spqrStateJoin)) a)
      (fun _ y => SpqrB32Sat y) (0 + 10200000000) :=
  KEOK.conseq (KEOK.spqrStateJoin hWin (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps a ha))
    (KEOK.struct a ha hio)) (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl

omit [Inhabited Pt] [Zero Pt] in
private theorem kcok_ret_joinSat {Γ : KACtx ℓ Pt} {P : Env Γ → Prop} (a : AExpr ℓ MP Γ (sPa))
    (k : AExpr ℓ MP Γ (.opt BV256)) (ha : isStruct a = true) (hk : isStruct k = true)
    (hio : ∀ ρ, P ρ → (sPa).io (a.eval ρ) ≤ 6300000) (hsat : ∀ ρ, P ρ → KeySat (k.eval ρ)) :
    KC P (.ret (.some (.pair (.op (O := KAOp ℓ MP)
        (Sum.inl (Sum.inl AtomicPureOp.spqrStateJoin)) a) k)))
      (fun _ y => SpqrResSat y) ((0 + 10200000000) + 0) :=
  KCOK.ret (KEOK.conseq (KEOK.some (KEOK.pair (Qb := fun _ y => KeySat y)
    (keok_spqrJoin_ret hWin a ha hio) (KEOK.struct k hk hsat)))
    (fun _ h _ => h) (fun _ _ _ _ ⟨_, heq, hv⟩ => heq ▸ hv) le_rfl)

omit [Inhabited Pt] [Zero Pt] in
private theorem kcok_spqrStateSplit {Γ : KACtx ℓ Pt} {t : KATy ℓ Pt}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {Bc : ℕ}
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) (a : AExpr ℓ MP Γ (B 32)) (ha : isStruct a = true)
    (hlen : ∀ ρ, P ρ → bLen ℓ Pt (a.eval ρ) ≤ 2 ^ 25) {cn : Comp (KAOp ℓ MP) (kTgt S ℓ Pt) Γ t}
    {cs : Comp (KAOp ℓ MP) (kTgt S ℓ Pt) (sPa :: Γ) t}
    (hcn : KC (fun ρ => P ρ ∧ ((POp).eval .spqrStateSplit (a.eval ρ) = none → True)) cn Q Bc)
    (hcs : KC (fun ρ' => P (envTl ρ') ∧ PartsK ℓ Pt (envHd ρ')) cs (fun ρ' y => Q (envTl ρ') y) Bc) :
    KC P (.caseOpt (.op (O := KAOp ℓ MP)
        (Sum.inl (Sum.inl AtomicPureOp.spqrStateSplit)) a) cn cs) Q ((0 + 400000000) + Bc) :=
  KCOK.caseOpt (Qe := fun _ o => ∀ p, o = some p → PartsK ℓ Pt p)
    (KEOK.conseq (KEOK.spqrStateSplit hWin hPt
      (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps a ha))
      (KEOK.struct a ha fun ρ h => by
        have : 9 * (a.eval ρ).length + 1 ≤ 2 ^ 25 := aEnc_bytes_length ℓ Pt 32 (a.eval ρ) ▸ hlen ρ h
        have : (2 : ℕ) ^ 25 = 33554432 := by decide
        have : (2 : ℕ) ^ 22 = 4194304 := by decide
        change (a.eval ρ).length ≤ 2 ^ 22; omega))
      (fun _ h _ => h) (fun _ y _ _ h p hp => by rw [hp] at h; exact partsKOfSplit h.1) le_rfl)
    (KCOK.conseq hcn (fun _ h _ => ⟨h.1, fun _ => trivial⟩) (fun _ _ _ _ h => h) le_rfl)
    (KCOK.conseq hcs (fun ρ' h _ => by rcases ρ' with _ | ⟨p, _⟩; exact ⟨h.1, h.2 p rfl⟩)
      (fun _ _ _ _ h => h) le_rfl)

section SpqrChainsHC
variable (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
include hℓ hcap
private theorem spqrResolveChain_kcok {BqFromVn : ℕ} (hQry : SQ .spqrChainFromVn 6100000 BqFromVn)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    (vn? : Expr dOO Γ (.opt cSpqrVnT)) (ch? : Expr dOO Γ (.opt cSpqrChainT)) {Bvn Bch : ℕ}
    (hvn : KE P (LE vn?) (fun _ v => VnSat v) Bvn)
    (hch : KE P (LE ch?) (fun _ c => ∀ ch, c = some ch → ChainK ℓ Pt ch) Bch) :
    KC P (LC (spqrResolveChainComp (drIe ℓ) vn? ch?))
      (fun _ c => ∀ ch, c = some ch → ChainK ℓ Pt ch) (Bvn + Bch + BqFromVn) := by
  unfold spqrResolveChainComp spqrChainFromVnC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := Bch + (Bvn + (0 + BqFromVn))) ?_ (by omega)
  refine KCOK.caseOpt hch ?_ (KCOK.mono (B := 0)
    (KCOK.ret (kSt fun ρ h ch hch' => by rcases ρ with _ | ⟨_, _⟩; exact h.2 ch hch')) (by omega))
  refine KCOK.caseOpt (KEOK.conseq hvn (fun _ h _ => h.1) (fun _ _ _ _ h => h) le_rfl) kcok_ret_none ?_
  exact KCOK.ret (keok_spqrTabledLay hWin hℓ hcap .spqrChainFromVn hQry _
    (Qa := fun _ v => Sat aE spqrVnT (spqrVnWorkShpK ℓ Pt) v)
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2)
    (fun _ x _ hx => spqrChainFromVn_toQ_len_le x hx)
    (fun _ _ y _ _ hly _ => chainK_of_optLay (N := 2048) (by decide) y hly))

private theorem spqrAddEpochOpt_kcok
    {BqAdd : ℕ} (hQry : SQ .spqrChainAddEpoch 6100000 BqAdd) {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    (ch : Expr dOO Γ cSpqrChainT) (epSec? : Expr dOO Γ (.opt (.prod cU64 cBV256))) {Bch Bep : ℕ}
    (hch : KE P (LE ch) (fun _ c => ChainK ℓ Pt c) Bch) (hep : KE P (LE epSec?) TR Bep) :
    KC P (LC (spqrAddEpochOptComp (drIe ℓ) ch epSec?))
      (fun _ c => ∀ ch', c = some ch' → ChainK ℓ Pt ch') (Bch + Bep + BqAdd) := by
  unfold spqrAddEpochOptComp spqrChainAddEpochC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := (Bch + Bep) + (0 + ((0 + BqAdd) + 0))) ?_ (by omega)
  refine KCOK.bind
    (KCOK.ret (KEOK.conseq (KEOK.pair hch hep) (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)) ?_
  refine kcok_caseOpt_true kT (KCOK.mono (B := 0) (KCOK.ret (kSt fun ρ h ch' hch' => by
      rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact (Option.some.inj hch') ▸ h.2)) (by omega)) ?_
  refine KCOK.bind (KCOK.ret (keok_spqrTabledLay hWin hℓ hcap .spqrChainAddEpoch hQry _
    (Qa := fun _ x => ChainK ℓ Pt x.1)
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact h.2)
    (fun _ x _ hx => spqrChainAddEpoch_toQ_len_le x hx)
    (fun _ _ y _ _ hly _ => chainK_of_prodOptLay (N := 6000000) (by decide) y hly))) ?_
  exact KCOK.ret (kSt fun ρ h ch' hch' => by rcases ρ with _ | ⟨_, _⟩; exact h.2 ch' hch')

private theorem nextKey_keok {L N Bq : ℕ}
    (hLN : L + 64 ≤ N) (hQry : SQ .spqrChainNextKey N Bq) {Γ : KACtx ℓ Pt} {P : Env Γ → Prop}
    (a : AExpr ℓ MP Γ (.prod (B 32) U32)) {Ba : ℕ}
    (ha : KE P a (fun _ x => bLen ℓ Pt x.1 ≤ L) Ba) :
    KE P (.op (spqrAOp ℓ MP .spqrChainNextKey) a)
      (fun _ y => ∀ o, y.2 = some o → bLen ℓ Pt o.1 ≤ 768) (Ba + Bq) :=
  keok_spqrTabledLay hWin hℓ hcap .spqrChainNextKey hQry a ha
    (fun _ x _ hx => spqrChainNextKey_toQ_len_le hLN x hx)
    (fun _ _ y _ _ hly _ => nk_bLen_of_lay y hly)

/-! ## §13. Receive Chain & `spqrRecvKCOK` -/

private theorem keyAdvance_kcok {BqNk : ℕ}
    (hNk : SQ .spqrChainNextKey 1024 BqNk) {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    (ctr0 : Expr dOO Γ cU32) (next0 : Expr dOO Γ (cB 32))
    (entries0 : Expr dOO Γ (.list cSpqrPrevEntryT))
    (atIdx maxOoo : Expr dOO Γ cU32) (E : Env (lΓ Γ) → ℕ)
    (hPair : KE P (LE (.pair (.pair ctr0 next0) (.pair entries0 (.pair atIdx maxOoo))))
      (fun ρ y => bLen ℓ Pt y.1.2 ≤ 6000000 ∧ entriesIo ℓ Pt y.2.1 ≤ E ρ) 0) :
    KC P (LC (spqrKeyAdvanceComp (drIe ℓ) ctr0 next0 entries0 atIdx maxOoo))
      (fun ρ r => ∀ x, r = some x →
        bLen ℓ Pt x.2.1 ≤ 6000000 ∧ entriesIo ℓ Pt x.2.2 ≤ E ρ + 20000)
      (25000 * BqNk + 2 ^ 30) := by
  unfold spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrChainNextKeyC liftDrC
  dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := 0 +
      (200000 + (0 + (35000000 + ((0 + 25000 * (0 + ((0 + BqNk) + 40000))) + 100000)))))
    ?_ (by norm_num; omega)
  refine KCOK.bind (KCOK.ret hPair) ?_
  refine kcok_bind_true (KCOK.ret kOS) ?_
  refine kcok_ite_true kOS0 ?_ (KCOK.mono (B := 0) (KCOK.ret (kSt fun ρ h x hx => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; injection hx with hx'; subst hx'
      exact ⟨h.2.1, le_trans h.2.2 (Nat.le_add_right _ _)⟩)) (by omega))
  refine KCOK.ite (Qb := fun (ρ : Env (lΓ (.prod .nat .nat ::
      .prod (.prod cU32 (cB 32)) (.prod (.list cSpqrPrevEntryT) (.prod cU32 cU32)) :: Γ))) b =>
      b = true → bLen ℓ Pt (envHd (envTl ρ)).1.2 ≤ 768)
    (PureBnd.toKEOK_post (B := 35000000) ?hguard fun ρ _ htrue => by
      rcases ρ with _ | ⟨_, _ | ⟨s, _⟩⟩
      simp only [liftDrE, Expr.v1, Expr.eval, Bool.and_eq_true] at htrue
      have hlen : s.1.2.length = 32 := of_decide_eq_true htrue.1
      simp only [envHd, envTl]; unfold bLen; rw [aEnc_bytes_length, hlen]; decide) ?_ kcok_ret_none
  case hguard =>
    dsimp only [liftDrE]
    exact (((pureBnd_bytesLen32 hWin pbZ fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨s, _⟩⟩
      have : 9 * s.1.2.length + 1 ≤ 6000000 := aEnc_bytes_length ℓ Pt 32 s.1.2 ▸ h.2.1
      change s.1.2.length ≤ 666666; omega).eqN pbS).and pbS).mono (by decide)
  refine KCOK.bind (KCOK.iter_pure 25000 (Be := 0) (Bb := 0 + ((0 + BqNk) + 40000))
      (by repeat (first | exact trivial | constructor))
      (fun _ j (acc : ℕ × List (BitVec 32 × BitVec 256) × List (BitVec 8) × BitVec 32) =>
        acc.2.1.length ≤ j ∧ bLen ℓ Pt acc.2.2.1 ≤ 768)
      (fits_of_lt64 hWin (by decide))
      ((pbZ).toKEOK_post fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨Nat.zero_le _, h.2 rfl⟩)
      (fun j hj => by
        refine kcok_ite_true kOS0 ?_ (KCOK.mono (B := 0) (KCOK.ret (kSt fun ρ h => by
            rcases ρ with _ | ⟨_, _⟩; exact ⟨Nat.le_succ_of_le h.2.1, h.2.2⟩)) (by omega))
        refine KCOK.bind
          (Qa := fun _ (y : Bool × Option (List (BitVec 8) × BitVec 32 × BitVec 256)) =>
            ∀ x, y.2 = some x → bLen ℓ Pt x.1 ≤ 768)
          (KCOK.ret (nextKey_keok hWin hℓ hcap (L := 768) (N := 1024) (by decide) hNk _
            (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.2))) ?_
        refine KCOK.mono (B := 0 + 40000) ?_ (by omega)
        refine KCOK.caseOpt (a := .prod (B (ℓ := ℓ) (Pt := Pt) 32)
            (.prod (U32 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))))
          (Qe := fun _ o => ∀ (x : List (BitVec 8) × BitVec 32 × BitVec 256),
            o = some x → bLen ℓ Pt x.1 ≤ 768)
          (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2)
          (KCOK.mono (B := 0) (KCOK.ret (kSt fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
            exact ⟨Nat.le_succ_of_le h.1.1.2.1, h.1.1.2.2⟩)) (by omega))
          (KCOK.ret (PureBnd.toKEOK_post ((PureBnd.letE pbS (PureBnd.pair pbZ (PureBnd.pair
              (PureBnd.ite (Bc := 40000) ((pbS).mono (by decide))
                (PureBnd.cons pbZ pbZ fun ρ h => by
                  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩⟩
                  have : acc.2.1.length ≤ j := h.1.1.1.2.1
                  exact fits_of_lt64 hWin (by change acc.2.1.length + 1 < 2 ^ 64; omega))
                pbZ) pbZ))).mono (by decide))
            fun ρ h => by
              rcases ρ with _ | ⟨o, _ | ⟨_, _ | ⟨acc, _⟩⟩⟩
              have : acc.2.1.length ≤ j := h.1.1.2.1
              dsimp only [liftDrE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, liftVar, Expr.eval]
              simp only [Env.get]; refine ⟨?_, h.2 o rfl⟩
              split_ifs; simp only [List.length_cons]; omega; omega)))) ?_
  refine KCOK.ret (PureBnd.toKEOK_post ?hfin fun ρ0 h x hx => by
    rcases ρ0 with _ | ⟨acc, _ | ⟨a0, _ | ⟨s, ρ⟩⟩⟩; injection hx with hx'; subst hx'
    refine ⟨h.2.2.trans (by decide), ?_⟩
    let Γf := Ty.prod .nat (.prod (.list cSpqrPrevEntryT) (.prod (cB 32) cU32)) ::
      .prod .nat .nat ::
      .prod (.prod cU32 (cB 32)) (.prod (.list cSpqrPrevEntryT) (.prod cU32 cU32)) :: Γ
    have := spqrListRev_length_le (MP := MP) (Γ := Γf) 2000
      (.pair (e2ePureOp (.u32Lit 0#32) .unit) (e2ePureOp (.bv256Lit 0#256) .unit))
      (.fst (.snd .v0)) (.cons acc (.cons a0 (.cons s ρ)))
    set revL := (LE (spqrListRevExpr (Γ := Γf) 2000
      (.pair (e2ePureOp (.u32Lit 0#32) .unit) (e2ePureOp (.bv256Lit 0#256) .unit))
      (.fst (.snd .v0)))).eval (.cons acc (.cons a0 (.cons s ρ)))
    have : ((s.2.1 ++ revL).take 4201).length ≤ s.2.1.length + 2000 := by
      simp only [List.length_take, List.length_append]; omega
    have hio0 : entriesIo ℓ Pt s.2.1 ≤ E ρ := h.1.1.2.2
    change entriesIo ℓ Pt ((s.2.1 ++ revL).take 4201) ≤ E ρ + 20000
    rw [entriesIo_eq_len] at hio0 ⊢; omega)
  case hfin =>
    dsimp only [liftDrE]
    exact (PureBnd.some (PureBnd.pair pbZ (PureBnd.pair pbZ
      (PureBnd.appendL 4201 (fits_of_lt64 hWin (by decide)) pbZ
        ((pureBnd_spqrListRev hWin 2000 (by decide) (Bd := 40000)
          ((pbS).mono (by decide)) pbZ).mono (B₂ := 40000) (by decide)))))).mono (by decide)

private theorem dirKeyFwd_kcok {BqNk BqNkF : ℕ}
    (hNk : SQ .spqrChainNextKey 1024 BqNk) (hNkF : SQ .spqrChainNextKey 6100000 BqNkF)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (ctr0 : Expr dOO Γ cU32)
    (next0 : Expr dOO Γ (cB 32)) (entriesInit : Expr dOO Γ (.list cSpqrPrevEntryT))
    (atIdx maxOoo : Expr dOO Γ cU32) (trimSize : Expr dOO Γ .nat) (E : Env (lΓ Γ) → ℕ) {Be : ℕ}
    (hPair : KE P (LE (.pair (.pair ctr0 next0) (.pair entriesInit (.pair atIdx (.pair maxOoo trimSize)))))
      (fun ρ y => bLen ℓ Pt y.1.2 ≤ 6000000 ∧ entriesIo ℓ Pt y.2.1 ≤ E ρ) Be) :
    KC P (LC (spqrDirKeyFwdComp (drIe ℓ) ctr0 next0 entriesInit atIdx maxOoo trimSize))
      (fun ρ r => ∀ x, r = some x → dirIo ℓ Pt x.1 ≤ E ρ + 25000 ∧ KeySat (some x.2))
      (Be + 25000 * BqNk + BqNkF + 2 ^ 31) := by
  unfold spqrDirKeyFwdComp spqrChainNextKeyC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := Be + ((25000 * BqNk + 2 ^ 30) +
      (0 + ((0 + 0 + 0 + 0 + 2 ^ 27) + ((0 + BqNkF) + (0 + 100000)))))) ?_ (by norm_num; omega)
  refine KCOK.bind (KCOK.ret hPair) ?_
  refine kcok_bindOpt (keyAdvance_kcok hWin hℓ hcap hNk
    (.fst (.fst .v0)) (.snd (.fst .v0)) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd .v0)))) (fun ρ => E (envTl ρ))
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact ⟨h.2.1, h.2.2⟩)) rfl rfl ?_
  refine KCOK.caseOpt (Qe := fun ρ o => ∀ (l : List (BitVec 32 × BitVec 256)),
      o = some l → entriesIo ℓ Pt l ≤ E (envTl (envTl (envTl ρ))) + 20000)
    (PureBnd.toKEOK_post (pureBnd_spqrPrevGc hWin pbZ pbZ pbZ pbZ) fun ρ h l hl => by
        rcases ρ with _ | ⟨x, _ | ⟨y, _ | ⟨z, ρ0⟩⟩⟩
        exact (spqrPrevGc_io_le (MP := MP)
          (Γ := (.prod cU32 (.prod (cB 32) (.list cSpqrPrevEntryT))) ::
            (.opt (.prod cU32 (.prod (cB 32) (.list cSpqrPrevEntryT)))) ::
            (.prod (.prod cU32 (cB 32))
              (.prod (.list cSpqrPrevEntryT) (.prod cU32 (.prod cU32 .nat)))) :: Γ)
          (.snd (.snd .v0)) (.fst .v0) (.fst (.snd (.snd (.snd .v2))))
          (.snd (.snd (.snd (.snd .v2)))) (.cons x (.cons y (.cons z ρ0))) l hl).trans
            (h.2 x rfl).2) kcok_ret_none ?_
  refine KCOK.bind (KCOK.ret (nextKey_keok hWin hℓ hcap (L := 6000000) (N := 6100000) (by decide)
    hNkF _ (kSt fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨x, _⟩⟩; exact (h.1.2 x rfl).1))) ?_
  refine KCOK.caseOpt (Qe := fun _ y => ∀ (o : List (BitVec 8) × BitVec 32 × BitVec 256),
      y = some o → bLen ℓ Pt o.1 ≤ 768)
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none ?_
  exact KCOK.ret (((pbS).mono (by decide : _ ≤ 100000)).toKEOK_post fun ρ h x hx => by
    rcases ρ with _ | ⟨o, _ | ⟨_, _ | ⟨l, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ0⟩⟩⟩⟩⟩⟩
    injection hx with hx'; subst hx'
    have : 9 * o.1.length + 1 ≤ 768 := aEnc_bytes_length ℓ Pt 32 o.1 ▸ h.2 o rfl
    have : entriesIo ℓ Pt l ≤ E ρ0 + 20000 := h.1.1.2 l rfl
    refine ⟨?_, sat_opt_bv256 o.2.2⟩; rw [dirIo_eq]
    change 1 + 1 + (1 + ((o.1.length + 31) / 32 + 1) +
      (1 + entriesIo ℓ Pt l + ((0 + 31) / 32 + 1))) ≤ E ρ0 + 25000; omega)

private theorem dirKey_kcok {BqNk BqNkF : ℕ}
    (hNk : SQ .spqrChainNextKey 1024 BqNk) (hNkF : SQ .spqrChainNextKey 6100000 BqNkF)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (recvDir : Expr dOO Γ cSpqrDirT)
    (atIdx maxJump maxOoo : Expr dOO Γ cU32) (trimSize : Expr dOO Γ .nat) (D : Env (lΓ Γ) → ℕ)
    (hPair : KE P (LE (.pair recvDir (.pair atIdx (.pair maxJump (.pair maxOoo trimSize)))))
      (fun ρ y => bLen ℓ Pt y.1.2.1 ≤ 6000000 ∧ dirIo ℓ Pt y.1 ≤ D ρ ∧ y.1.2.2.2.length ≤ 2 ^ 20) 0) :
    KC P (LC (spqrDirKeyComp (drIe ℓ) recvDir atIdx maxJump maxOoo trimSize))
      (fun ρ r => ∀ x, r = some x → dirIo ℓ Pt x.1 ≤ D ρ + 30000 ∧ KeySat (some x.2))
      (25000 * BqNk + BqNkF + 2 ^ 32) := by
  unfold spqrDirKeyComp liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := 0 + (16000 + max ((0 + 0 + 0 + 0 + 0 + 100000000) + 100000)
      (16000 + (32000 + (32000 + (32000 + 25000 * BqNk + BqNkF + 2 ^ 31)))))) ?_ (by norm_num; omega)
  refine KCOK.bind (KCOK.ret hPair) ?_
  refine kcok_ite_true kOS
    (KCOK.mono (B := (0 + 0 + 0 + 0 + 0 + 100000000) + 100000) ?hPrev (le_max_left _ _))
    (KCOK.mono (B := 16000 + (32000 + (32000 + (32000 + 25000 * BqNk + BqNkF + 2 ^ 31))))
      ?hFwd (le_max_right _ _))
  case hPrev =>
    refine KCOK.caseOpt (Qe := fun _ o => ∀ (res : List (BitVec 32 × BitVec 256) × BitVec 256),
        o = some res → res.1.length ≤ 2201)
      (PureBnd.toKEOK_post (pureBnd_spqrPrevGet hWin pbZ pbZ pbZ pbZ pbZ
        (fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.2.2))
        (fun ρ _ res hres => spqrPrevGet_len_le (.fst (.snd (.snd (.fst .v0))))
          (.snd (.snd (.snd (.fst .v0)))) (.fst (.snd .v0)) (.fst (.fst .v0))
          (.fst (.snd (.snd (.snd .v0)))) ρ res hres))
      kcok_ret_none
      (KCOK.ret (((pbS).mono (by decide : _ ≤ 100000)).toKEOK_post fun ρ0 h x hx => by
        rcases ρ0 with _ | ⟨res, _ | ⟨y, ρ⟩⟩; injection hx with hx'; subst hx'
        refine ⟨?_, sat_opt_bv256 res.2⟩
        have := h.2 res rfl; have hdio : dirIo ℓ Pt y.1 ≤ D ρ := h.1.2.2.1
        dsimp only [liftDrE, Expr.v0, Expr.v1, liftVar, Expr.eval]; simp only [Env.get, envTl]
        rw [dirIo_eq] at hdio ⊢; have := entriesIo_eq_len ℓ Pt res.1
        have hnil : (([] : List (BitVec 8)).length + 31) / 32 + 1 = 1 := rfl
        change 1 + 1 + (1 + ((y.1.2.1.length + 31) / 32 + 1) +
          (1 + entriesIo ℓ Pt res.1 + ((([] : List (BitVec 8)).length + 31) / 32 + 1))) ≤ D ρ + 30000
        rw [hnil]; omega))
  case hFwd =>
    refine kcok_ite_true kOS kcok_ret_none ?_
    refine kcok_ite_true kOS kcok_ret_none ?_
    refine kcok_ite_true kOS kcok_ret_none ?_
    let Γ1 := Ty.prod cSpqrDirT (.prod cU32 (.prod cU32 (.prod cU32 .nat))) :: Γ
    have hEnt : KE
        (fun (ρ0 : Env (lΓ Γ1)) => P (envTl ρ0) ∧ (bLen ℓ Pt (envHd ρ0).1.2.1 ≤ 6000000 ∧
          dirIo ℓ Pt (envHd ρ0).1 ≤ D (envTl ρ0) ∧ (envHd ρ0).1.2.2.2.length ≤ 2 ^ 20))
        (LE (.ite (Γ := Γ1) (e2ePureOp .u32Lt (.pair (e2ePureOp .u32Add
            (.pair (.fst (.fst .v0)) (.fst (.snd (.snd (.snd .v0)))))) (.fst (.snd .v0))))
          .nil (.fst (.snd (.snd (.fst .v0)))))) (fun ρ es => entriesIo ℓ Pt es ≤ D (envTl ρ)) 32000 :=
      ((pbS).mono (by decide : _ ≤ 32000)).toKEOK_post fun ρ0 h => by
        rcases ρ0 with _ | ⟨y, ρ⟩; have hdio : dirIo ℓ Pt y.1 ≤ D ρ := h.2.2.1
        rw [dirIo_eq] at hdio
        dsimp only [liftDrE, Expr.v0, liftVar, Expr.eval, envTl]
        split_ifs
        · change entriesIo ℓ Pt [] ≤ D ρ; rw [entriesIo_eq_len]; simp only [List.length_nil]; omega
        · change entriesIo ℓ Pt y.1.2.2.1 ≤ D ρ; omega
    refine KCOK.conseq (dirKeyFwd_kcok hWin hℓ hcap hNk hNkF (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))
      _ (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
      (fun ρ => D (envTl ρ))
      (KEOK.conseq (KEOK.pair (KEOK.pair kT (KEOK.struct (Q := fun _ x => bLen ℓ Pt x ≤ 6000000) (B := 0) _ rfl
          fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.1))
        (KEOK.pair hEnt (KEOK.pair kT (KEOK.pair kT kT))))
        (fun _ h _ => h) (fun _ _ _ _ h => ⟨h.1.2, h.2.1⟩) (by omega)))
      (fun _ h _ => h) (fun ρ r _ _ h x hx => ⟨by have := (h x hx).1; omega, (h x hx).2⟩) le_rfl

private theorem chainRecvKey_kcok {BqNk BqNkF : ℕ}
    (hNk : SQ .spqrChainNextKey 1024 BqNk) (hNkF : SQ .spqrChainNextKey 6100000 BqNkF)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (ch : Expr dOO Γ cSpqrChainT)
    (epoch : Expr dOO Γ cU64) (index : Expr dOO Γ cU32) {Bch Bep Bi : ℕ}
    (hch : KE P (LE ch) (fun _ c => ChainK ℓ Pt c) Bch) (hep : KE P (LE epoch) TR Bep)
    (hi : KE P (LE index) TR Bi) : KC P (LC (spqrChainRecvKeyComp (drIe ℓ) ch epoch index))
      (fun _ r => ∀ p, r = some p → ChainJoinK ℓ Pt p.1 ∧ KeySat p.2)
      (Bch + Bep + Bi + 25000 * BqNk + BqNkF + 2 ^ 33) := by
  unfold spqrChainRecvKeyComp liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := (Bch + (Bep + Bi)) + (40000 + ((0 + 0 + 0 + 126400) +
      ((0 + 0) + (0 + (0 + (200000 + ((25000 * BqNk + BqNkF + 2 ^ 32) +
        (0 + (0 + 0 + (0 + 0 + (0 + 0 + 0 + 0)) + 0)))))))))) ?_ (by norm_num; omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq (KEOK.pair hch (KEOK.pair hep hi))
    (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)) ?_
  refine kcok_ite_true kOS (KCOK.mono (B := 0) (KCOK.ret (kSt fun ρ h p hp => by
      rcases ρ with _ | ⟨⟨c, _⟩, _⟩; injection hp with hp'; subst hp'
      exact ⟨chainK_to_joinK c h.2, trivial⟩)) (by omega)) ?_
  refine kcok_caseOpt_true
    (PureBnd.toKEOK_post (pureBnd_spqrEpochIdx hWin pbZ pbZ pbZ) (fun _ _ => trivial))
    kcok_ret_none ?_
  refine KCOK.caseOpt
    (Qe := fun (ρ : Env (lΓ (.nat :: .prod cSpqrChainT (.prod cU64 cU32) :: Γ))) o =>
      o = ((envHd (envTl ρ)).1.2.2.1.take 4)[envHd ρ]?)
    (PureBnd.toKEOK_post (pureBnd_listGet hWin 4 (by decide) pbZ pbZ) fun ρ _ => by
        rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩
        exact eval_lift_listGet4 (MP := MP) .v0 (.fst (.snd (.snd (.fst .v1)))) _)
    kcok_ret_none ?_
  refine KCOK.caseOpt (Qe := fun (ρ : Env (lΓ (cSpqrEpochLinkT :: _))) o => o = (envHd ρ).2)
    (kSt fun ρ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) kcok_ret_none ?_
  refine kcok_caseOpt_true kT kcok_ret_none ?_
  refine kcok_bind_true (KCOK.ret (PureBnd.toKEOK_post ?hdefs (fun _ _ => trivial))) ?_
  case hdefs =>
    dsimp only [liftDrE]
    exact (PureBnd.letE (Ba := 40000) ((pbS).mono (by decide))
      (PureBnd.pair (Ba := 40000) ((pbS).mono (by decide)) (PureBnd.pair pbZ
        ((PureBnd.add (Ba := 60000) (PureBnd.divK 10 (fits_of_lt64 hWin (by decide))
          (PureBnd.mulK 11 (fits_of_lt64 hWin (by decide)) ((pbS).mono (by decide)) fun ρ _ => by
              rcases ρ with _ | ⟨v, _⟩
              exact fits_of_lt64 hWin (by have := v.isLt; change 11 * v.toNat < 2 ^ 64; omega)))
          pbS fun ρ _ => by
            rcases ρ with _ | ⟨v, _⟩
            exact fits_of_lt64 hWin (by
              have := v.isLt; change 11 * v.toNat / 10 + 1 < 2 ^ 64; omega)).mono (B₂ := 60000) (by decide))))).mono
      (by decide)
  refine kcok_bindOpt (Qa := fun ρ o => ∀ (x : (sDir).denote × BitVec 256), o = some x →
      dirIo ℓ Pt x.1 ≤ dirIo ℓ Pt (envHd (envTl (envTl ρ))) + 30000 ∧
      KeySat (some x.2))
    (liftDrC_kcok (dirKey_kcok hWin hℓ hcap hNk hNkF .v2 (.snd (.snd .v5)) (.fst .v0)
      (.fst (.snd .v0)) (.snd (.snd .v0)) (fun ρ => dirIo ℓ Pt (envHd (envTl (envTl ρ))))
      (kSt fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨d, _ | ⟨lk, _ | ⟨_, _ | ⟨⟨c, _⟩, _⟩⟩⟩⟩⟩⟩
        have hdb := chain_link_dir_bounds c h.1.1.2 lk
          (List.mem_of_mem_take (List.mem_of_getElem? h.1.2.symm)) d (Or.inr h.2.symm)
        exact ⟨hdb.1, le_rfl, hdb.2⟩))) rfl rfl ?_
  refine KCOK.ret (PureBnd.toKEOK_post ?hset fun ρ h p hp => by
    rcases ρ with _ | ⟨dk, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨d, _ | ⟨lk, _ | ⟨idx, _ | ⟨⟨c, _⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
    simp only [envHd, envTl] at h; injection hp with hp'; subst hp'
    have hdk := h.2 dk rfl; refine ⟨?_, hdk.2⟩
    have hset' := chain_set_recv_joinK c h.1.1.1.2 idx lk h.1.1.2.symm d dk.1 h.1.2.symm hdk.1
    dsimp only [liftDrE, Expr.eval]; rw [eval_lift_listSet4]
    dsimp only [liftDrE, Expr.v0, Expr.v5, Expr.v6, Expr.v7, liftVar, Expr.eval]
    simp only [Env.get]; exact hset')
  case hset =>
    dsimp only [liftDrE]
    exact PureBnd.some (PureBnd.pair (PureBnd.pair pbZ (PureBnd.pair pbZ
      (PureBnd.pair (pureBnd_listSet hWin 4 (by decide) pbZ pbZ pbZ) pbZ))) pbZ)

private theorem recvPrepState_kcok {BqNeg BqFromVn : ℕ}
    (hNeg : SQ .spqrNegotiateInit 6100000 BqNeg) (hFromVn : SQ .spqrChainFromVn 6100000 BqFromVn)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (parts : Expr dOO Γ cSpqrStatePartsT)
    (msgVer curVer : Expr dOO Γ cU8) (stillNeg : Expr dOO Γ .bool)
    (hPair : KE P (LE (.pair parts (.pair msgVer (.pair curVer stillNeg))))
      (fun _ y => PartsK ℓ Pt y.1) 0) :
    KC P (LC (spqrRecvPrepStateComp (drIe ℓ) parts msgVer curVer stillNeg))
      (fun _ o => ∀ p, o = some p → PartsK ℓ Pt p) (BqNeg + BqFromVn + 48000) := by
  unfold spqrRecvPrepStateComp spqrNegotiateInitC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := 0 +
      (16000 + (32000 + (0 + ((0 + BqNeg) + (0 + ((0 + 0 + BqFromVn) + (0 + 0)))))))) ?_ (by omega)
  refine KCOK.bind (KCOK.ret hPair) ?_
  refine kcok_ite_true kOS (KCOK.mono (B := 0) (KCOK.ret (kSt fun ρ h p hp' => by
      rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact (Option.some.inj hp') ▸ h.2)) (by omega)) ?_
  refine kcok_ite_true kOS kcok_ret_none ?_
  refine KCOK.caseOpt (Qe := fun _ v => VnSat v)
    (kSt fun ρ h => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact h.2.2.1) kcok_ret_none ?_
  refine KCOK.bind (KCOK.ret (KEOK.spqrTabledD hWin hℓ hcap .spqrNegotiateInit hNeg _
    (Qa := fun _ x => (aE (.bytes 32) x.2.2).length ≤ 577)
    (Q := fun _ y => ∀ o, y.2 = some o → ∀ b, o = some b → bLen ℓ Pt b ≤ 2 ^ 20)
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.1.2)
    (fun _ x _ hx => spqrNegotiateInit_toQ_len_le x hx)
    (fun _ _ y _ _ hsy _ ho _ hb => by
      have h2 := hsy.2; rw [ho] at h2; rw [hb] at h2
      exact h2.2.trans (by unfold e2eOpGuardCap; dsimp only [ofCapAndNat]; exact le_rfl)))) ?_
  refine KCOK.caseOpt (Qe := fun _ y => ∀ o, y = some o → ∀ b, o = some b → bLen ℓ Pt b ≤ 2 ^ 20)
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none ?_
  exact kcok_bindOpt (spqrResolveChain_kcok hWin hℓ hcap hFromVn (.some .v2) (.snd (.snd (.fst .v3)))
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h.1.1.2)
    (kSt fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact h.1.1.1.2.2.2)) rfl rfl
    (KCOK.ret (kSt fun ρ h p hp' => by
      rcases ρ with _ | ⟨ch, _ | ⟨_, _ | ⟨v1?, _ | ⟨_, _⟩⟩⟩⟩; injection hp' with hp''; subst hp''
      exact ⟨fun b hb => h.1.2 v1? rfl b hb, trivial, fun c hc => (Option.some.inj hc) ▸ h.2 ch rfl⟩))

omit [Inhabited Pt] [Zero Pt] hℓ hcap in
private theorem sat_empty_bytes32 : SpqrB32Sat ([] : List (BitVec 8)) :=
  ⟨by change (([] : List (BitVec 8)).length + 31) / 32 ≤ 11000; decide,
   by change (aE (.bytes 32) []).length ≤ 9 * 352000 + 1; rw [aEnc_bytes_length, List.length_nil]; decide⟩

private theorem spqrResolveAddTail_kcok
    {BqFromVn BqAdd Btail : ℕ} (hFromVn : SQ .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SQ .spqrChainAddEpoch 6100000 BqAdd) {Γ : KECtx ℓ}
    {R T : KETy ℓ} {P : Env (lΓ (.prod (.prod (.opt cSpqrVnT) (.opt cSpqrChainT))
      (.prod (.opt (.prod cU64 cBV256)) R) :: Γ)) → Prop}
    {Q : Env (lΓ (.prod (.prod (.opt cSpqrVnT) (.opt cSpqrChainT))
      (.prod (.opt (.prod cU64 cBV256)) R) :: Γ)) → (liftTy (Pt := Pt) T).denote → Prop}
    (hvn : ∀ ρ, P ρ → VnSat (envHd ρ).1.1)
    (hch : ∀ ρ, P ρ → ∀ ch, (envHd ρ).1.2 = some ch → ChainK ℓ Pt ch)
    (cTail : Comp (KAOp ℓ MP) (kTgt S ℓ Pt) (lΓ (cSpqrChainT :: .opt cSpqrChainT :: cSpqrChainT ::
        .opt cSpqrChainT :: .prod (.prod (.opt cSpqrVnT) (.opt cSpqrChainT))
          (.prod (.opt (.prod cU64 cBV256)) R) :: Γ)) (.opt (liftTy (Pt := Pt) T)))
    (htail : KC (fun ρ => P (envTl (envTl (envTl (envTl ρ)))) ∧ ChainK ℓ Pt (envHd ρ)) cTail
      (fun ρ r => ∀ p, r = some p → Q (envTl (envTl (envTl (envTl ρ)))) p) Btail) :
    KC P (.bind (lCC (spqrResolveChainComp (drIe ℓ) (.fst (.fst .v0)) (.snd (.fst .v0))))
        (.caseOpt (.var .zero) (.ret .none) (.bind (lCC
              (spqrAddEpochOptComp (drIe ℓ) .v0 (.fst (.snd .v2))))
            (.caseOpt (.var .zero) (.ret .none) cTail))))
      (fun ρ r => ∀ p, r = some p → Q ρ p)
      ((0 + 0 + BqFromVn) + (0 + ((0 + 0 + BqAdd) + (0 + Btail)))) := by
  refine kcok_bindOpt (liftDrC_kcok (spqrResolveChain_kcok hWin hℓ hcap hFromVn
    (.fst (.fst .v0)) (.snd (.fst .v0))
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact hvn _ h)
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact hch _ h))) rfl rfl ?_
  let Γa := cSpqrChainT :: .opt cSpqrChainT ::
    .prod (.prod (.opt cSpqrVnT) (.opt cSpqrChainT)) (.prod (.opt (.prod cU64 cBV256)) R) :: Γ
  refine kcok_bindOpt
    (Qa := fun _ c => ∀ (ch' : (liftTy (Pt := Pt) cSpqrChainT).denote), c = some ch' → ChainK ℓ Pt ch')
    (liftDrC_kcok (Γ := Γa) (spqrAddEpochOpt_kcok hWin hℓ hcap hAdd (Γ := Γa) (Bch := 0) (Bep := 0)
      .v0 (.fst (.snd .v2))
      (KEOK.struct (Q := fun _ c => ChainK ℓ Pt c) (B := 0) _ rfl
        fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.2 c rfl) kT)) rfl rfl ?_
  exact KCOK.conseq htail (fun ρ h _ => by rcases ρ with _ | ⟨c, _⟩; exact ⟨h.1.1, h.2 c rfl⟩)
    (fun _ _ _ _ h => h) le_rfl

private theorem runRecvChain_kcok {BqFromVn BqAdd BqNk BqNkF : ℕ}
    (hFromVn : SQ .spqrChainFromVn 6100000 BqFromVn) (hAdd : SQ .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SQ .spqrChainNextKey 1024 BqNk) (hNkF : SQ .spqrChainNextKey 6100000 BqNkF)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (vn? : Expr dOO Γ (.opt cSpqrVnT))
    (ch? : Expr dOO Γ (.opt cSpqrChainT)) (epSec? : Expr dOO Γ (.opt (.prod cU64 cBV256)))
    (msgEpoch : Expr dOO Γ cU64) (msgIdx : Expr dOO Γ cU32)
    (hPair : KE P (LE (.pair (.pair vn? ch?) (.pair epSec? (.pair msgEpoch msgIdx))))
      (fun _ y => VnSat y.1.1 ∧ ∀ ch, y.1.2 = some ch → ChainK ℓ Pt ch) 0) :
    KC P (LC (spqrRunRecvChainComp (drIe ℓ) vn? ch? epSec? msgEpoch msgIdx))
      (fun _ r => ∀ p, r = some p → ChainJoinK ℓ Pt p.1 ∧ KeySat p.2)
      (BqFromVn + BqAdd + 25000 * BqNk + BqNkF + 2 ^ 33 + 100000) := by
  unfold spqrRunRecvChainComp liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := 0 + (20000 + ((0 + 0 + BqFromVn) + (0 + ((0 + 0 + BqAdd) +
      (0 + (0 + 20000 + 0 + 25000 * BqNk + BqNkF + 2 ^ 33))))))) ?_ (by omega)
  refine KCOK.bind (KCOK.ret hPair) ?_
  refine kcok_ite_true kOS kcok_ret_none ?_
  refine spqrResolveAddTail_kcok hWin hℓ hcap hFromVn hAdd
    (fun _ h => h.2.1) (fun _ h => h.2.2) _ ?_
  exact liftDrC_kcok (chainRecvKey_kcok hWin hℓ hcap hNk hNkF .v0
    (e2ePureOp .u64Sub (.pair (.fst (.snd (.snd .v4))) (e2ePureOp (.u64Lit 1#64) .unit)))
    (.snd (.snd (.snd .v4))) (Bep := 20000) (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kOS kT)

omit [Inhabited Pt] [Zero Pt] hℓ hcap in
private theorem keok_emptyRes {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} :
    KE P (LE (.some (.pair (e2ePureOp (.bytesLit 32 []) .unit) (.none : Expr dOO Γ (.opt cBV256)))))
      (fun _ y => SpqrResSat y) 100000 :=
  ((pbS).mono (by decide)).toKEOK_post fun _ _ => ⟨sat_empty_bytes32, trivial⟩

private theorem greater_kcok {BqFromVn BqNk BqNkF : ℕ}
    (hFromVn : SQ .spqrChainFromVn 6100000 BqFromVn) (hNk : SQ .spqrChainNextKey 1024 BqNk)
    (hNkF : SQ .spqrChainNextKey 6100000 BqNkF) {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    (parts : Expr dOO Γ cSpqrStatePartsT) (msgIdx : Expr dOO Γ cU32)
    (hPair : KE P (LE (.pair parts msgIdx)) (fun _ y => PartsK ℓ Pt y.1) 0) :
    KC P (LC (spqrRecvGreaterComp (drIe ℓ) parts msgIdx)) (fun _ y => SpqrResSat y)
      (BqFromVn + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 20000) := by
  unfold spqrRecvGreaterComp liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := 0 + ((0 + 0 + BqFromVn) +
      (0 + ((0 + 10000 + 0 + 25000 * BqNk + BqNkF + 2 ^ 33) + (0 + ((0 + 10200000000) + 0))))))
    ?_ (by omega)
  refine KCOK.bind (KCOK.ret hPair) ?_
  let Γ1 := Ty.prod cSpqrStatePartsT cU32 :: Γ
  refine kcok_bindOpt_sat (spqrResolveChain_kcok hWin hℓ hcap hFromVn (Γ := Γ1)
    (.fst (.snd (.fst .v0))) (.snd (.snd (.fst .v0)))
    (kSt fun ρ h => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact h.2.2.1)
    (kSt fun ρ h => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact h.2.2.2)) rfl rfl ?_
  refine kcok_bindOpt_sat (chainRecvKey_kcok hWin hℓ hcap hNk hNkF
    (Γ := cSpqrChainT :: .opt cSpqrChainT :: Γ1) .v0 (e2ePureOp (.u64Lit 0#64) .unit) (.snd .v2)
    (kSt fun ρ h => by rcases ρ with _ | ⟨c, _⟩; exact h.2 c rfl) kOS kT) rfl rfl ?_
  exact kcok_ret_joinSat hWin _ _ rfl rfl (fun ρ h => by
      rcases ρ with _ | ⟨r, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨p, _⟩, _⟩⟩⟩⟩⟩
      exact spqrStateParts_io_le_join (p.1, (p.2.1, some r.1)) h.1.1.2.1 h.1.1.2.2.1
        fun _ hc => Option.some.inj hc ▸ (h.2 r rfl).1)
    (fun ρ h => by rcases ρ with _ | ⟨r, _⟩; exact (h.2 r rfl).2)

private theorem v1Body_kcok
    {BqFromVn BqAdd BqNk BqNkF W BqBraidW : ℕ} (hBraid : SQ .spqrBraidRecv (W + 2 ^ 21) BqBraidW)
    (hFromVn : SQ .spqrChainFromVn 6100000 BqFromVn) (hAdd : SQ .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SQ .spqrChainNextKey 1024 BqNk) (hNkF : SQ .spqrChainNextKey 6100000 BqNkF)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    (stateParts : Expr dOO Γ cSpqrStatePartsT) (msgEp : Expr dOO Γ cU64) (msgIdx : Expr dOO Γ cU32)
    (msgRem : Expr dOO Γ (cB 32))
    (hPair : KE P (LE (.pair stateParts (.pair msgEp (.pair msgIdx msgRem))))
      (fun _ y => PartsK ℓ Pt y.1 ∧ bLen ℓ Pt y.2.2.2 ≤ W) 0) :
    KC P (LC (spqrRecvV1BodyComp (drIe ℓ) stateParts msgEp msgIdx msgRem))
      (fun _ y => SpqrResSat y)
      (BqBraidW + BqFromVn + BqAdd + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 200000) := by
  unfold spqrRecvV1BodyComp spqrBraidRecvC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := 0 + (0 + max 100000 ((0 + BqBraidW) +
      (0 + ((BqFromVn + BqAdd + 25000 * BqNk + BqNkF + 2 ^ 33 + 100000) +
        (0 + ((0 + 10200000000) + 0))))))) ?_ (by omega)
  refine KCOK.bind (KCOK.ret hPair) ?_
  refine KCOK.caseOpt (Qe := fun _ v1? => ∀ b, v1? = some b → bLen ℓ Pt b ≤ 2 ^ 20)
    (kSt fun ρ h b hb => by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact h.2.1.1 b hb)
    (KCOK.mono (B := 100000) (KCOK.ret (keok_emptyRes (S := S) (ℓ := ℓ) (cap := cap) (Pt := Pt)
      (MP := MP) (qc := qc) (Q_dom := Q_dom) (Γ := _ :: Γ) hWin)) (le_max_left _ _))
    (KCOK.mono (B := (0 + BqBraidW) + (0 + ((BqFromVn + BqAdd + 25000 * BqNk +
      BqNkF + 2 ^ 33 + 100000) + (0 + ((0 + 10200000000) + 0))))) ?_ (le_max_right _ _))
  refine KCOK.bind (KCOK.ret (KEOK.spqrTabledD hWin hℓ hcap .spqrBraidRecv hBraid _
    (Qa := fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 20 ∧ bLen ℓ Pt x.2.2 ≤ W)
    (Q := fun _ y => ∀ (o : Option (BitVec 64 × BitVec 256) × List (BitVec 8)),
      y.2.2 = some o → bLen ℓ Pt o.2 ≤ 2 ^ 20)
    (kSt fun ρ h => by rcases ρ with _ | ⟨v1, _ | ⟨⟨_, _, _, _⟩, _⟩⟩; exact ⟨h.2 v1 rfl, h.1.2.2⟩)
    (fun _ x _ hx => spqrBraidRecv_toQ_len_le x hx.1 hx.2)
    (fun _ _ y _ _ hsy _ ho => by
      have h2 := hsy.2.2; rw [ho] at h2
      exact h2.2.2.trans (by unfold e2eOpGuardCap; dsimp only [ofCapAndNat]; exact le_rfl)))) ?_
  refine KCOK.caseOpt (Qe := fun _ y => ∀ (o : Option (BitVec 64 × BitVec 256) × List (BitVec 8)),
      y = some o → bLen ℓ Pt o.2 ≤ 2 ^ 20)
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none_sat ?_
  let Γ' := Ty.prod (.opt (.prod cU64 cBV256)) (cB 32) ::
    .prod .bool (.prod .bool (.opt (.prod (.opt (.prod cU64 cBV256)) (cB 32)))) ::
    cB 32 :: .prod cSpqrStatePartsT (.prod cU64 (.prod cU32 (cB 32))) :: Γ
  refine kcok_bindOpt_sat (Qa := fun _ r? => ∀ (p : (sCh).denote × Option (BitVec 256)),
      r? = some p → ChainJoinK ℓ Pt p.1 ∧ KeySat p.2)
    (liftDrC_kcok (Γ := Γ') (runRecvChain_kcok (Γ := Γ') hWin hℓ hcap hFromVn hAdd hNk hNkF
      (.fst (.snd (.fst .v3))) (.snd (.snd (.fst .v3))) (.fst .v0) (.fst (.snd .v3))
      (.fst (.snd (.snd .v3)))
      (kSt fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
        exact ⟨h.1.1.1.2.1.2.1, h.1.1.1.2.1.2.2⟩))) rfl rfl ?_
  exact kcok_ret_joinSat hWin _ _ rfl rfl (fun ρ h => by
      rcases ρ with _ | ⟨r, _ | ⟨_, _ | ⟨o, _⟩⟩⟩
      exact spqrStateParts_io_le_join (some o.2, (none, some r.1))
        (fun _ hb => Option.some.inj hb ▸ h.1.2 o rfl) trivial
        (fun _ hc => Option.some.inj hc ▸ (h.2 r rfl).1))
    (fun ρ h => by rcases ρ with _ | ⟨r, _⟩; exact (h.2 r rfl).2)

/-! ## §14. Send Chain Helpers -/

private theorem spqrChainSendKey_kcok {BqNk : ℕ}
    (hNk : SQ .spqrChainNextKey 6100000 BqNk) {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    (ch : Expr dOO Γ cSpqrChainT) (epoch : Expr dOO Γ cU64) {Bch Bep : ℕ}
    (hch : KE P (LE ch) (fun _ c => ChainK ℓ Pt c) Bch) (hep : KE P (LE epoch) TR Bep) :
    KC P (LC (spqrChainSendKeyComp (drIe ℓ) ch epoch))
      (fun _ y => ∀ v, y = some v → ChainJoinK ℓ Pt v.1) (Bch + Bep + 20000000 + BqNk) := by
  unfold spqrChainSendKeyComp spqrChainNextKeyC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := (Bch + Bep) + (16000 + ((0 + 0 + 0 + 126400) +
      (300000 + ((0 + 0) + (0 + ((0 + BqNk) +
        (0 + (0 + 0 + (0 + 0 + (0 + 0 + 0 + 0)) + 0))))))))) ?_ (by omega)
  refine KCOK.bind (KCOK.ret (KEOK.conseq (KEOK.pair hch hep)
    (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)) ?_
  refine kcok_ite_true kOS kcok_ret_none ?_
  refine kcok_caseOpt_true
    (PureBnd.toKEOK_post (pureBnd_spqrEpochIdx hWin pbZ pbZ pbZ) (fun _ _ => trivial))
    kcok_ret_none ?_
  refine KCOK.bind (KCOK.ret (PureBnd.toKEOK_post (B := 300000)
    (Q := fun (ρ : Env (lΓ (.nat :: .prod cSpqrChainT cU64 :: Γ)))
      (res : BitVec 64 × List (sLk).denote × ℕ) =>
      LinkListOK ℓ Pt (envHd (envTl ρ)).1.2.2.1 res.2.1) ?hprep
    fun ρ h => by
      rcases ρ with _ | ⟨idx, _ | ⟨⟨c, ep⟩, ρ₀⟩⟩
      have hmem0 : ∀ lk ∈ c.2.2.1, ∀ d, lk.1 = some d → bLen ℓ Pt d.2.1 ≤ 6000000 :=
        fun lk hm d hd => (chain_link_dir_bounds c h.2 lk hm d (Or.inl hd)).1
      dsimp only [liftDrE, Expr.v0, Expr.v1, liftVar, Expr.eval, envTl, envHd]; simp only [Env.get]
      split_ifs
      · exact ⟨le_rfl, hmem0⟩
      · let ρd : Env (lΓ (.nat :: .nat :: .nat :: .prod cSpqrChainT cU64 :: Γ)) :=
          .cons (idx - (idx - 1)) (.cons (idx - 1) (.cons idx (.cons (c, ep) ρ₀)))
        have hdrop_eq := eval_lift_listDrop4 (MP := MP)
          (Γ := .nat :: .nat :: .nat :: .prod cSpqrChainT cU64 :: Γ)
          .v1 (.fst (.snd (.snd (.fst .v3)))) ρd
        dsimp only [ρd, liftDrE, Expr.v1, Expr.v3, liftVar, Expr.eval] at hdrop_eq
        simp only [Env.get] at hdrop_eq
        have hd_len : ((c.2.2.1.take 4).drop (idx - 1)).length ≤ 4 := by
          have := List.length_take_le 4 c.2.2.1; simp only [List.length_drop]; omega
        have hclr_eq := eval_lift_linksClearSendPrefix (MP := MP)
          (Γ := .nat :: .nat :: .nat :: .prod cSpqrChainT cU64 :: Γ) .v0
          (listDropExpr 4 .v1 (.fst (.snd (.snd (.fst .v3)))))
          ρd (by dsimp only [ρd, Expr.v1, Expr.v3]; rw [hdrop_eq]; exact hd_len)
        dsimp only [ρd, Expr.v0, Expr.v1, Expr.v3] at hclr_eq; rw [hdrop_eq] at hclr_eq; dsimp only [Expr.v0, Expr.v1, Expr.v3]
        change LinkListOK ℓ Pt c.2.2.1 _; rw [hclr_eq]
        dsimp only [liftDrE, liftVar, Expr.eval]; simp only [Env.get]
        have hclr := linkListOK_clearSendPrefix (ℓ := ℓ) (Pt := Pt) (idx - (idx - 1))
          ((c.2.2.1.take 4).drop (idx - 1))
          fun lk hm => hmem0 lk (List.mem_of_mem_take (List.mem_of_mem_drop hm))
        exact ⟨hclr.1.trans ((list_io_drop _ _).trans (list_io_take _ _)), hclr.2⟩)) ?_
  case hprep =>
    dsimp only [liftDrE]
    exact (PureBnd.ite pbS pbZ (PureBnd.letE_drop pbS (PureBnd.letE_drop pbS
      ((pbZ).pair ((pureBnd_linksClearSendPrefix hWin pbZ
        (pureBnd_listDrop hWin 4 (by decide) pbZ pbZ)).pair pbZ))))).mono (by decide)
  refine KCOK.caseOpt (Qe := fun (ρ : Env (lΓ (.prod cU64 (.prod (.list cSpqrEpochLinkT) .nat) ::
      .nat :: .prod cSpqrChainT cU64 :: Γ))) o => o = ((envHd ρ).2.1.take 4)[(envHd ρ).2.2]?)
    (PureBnd.toKEOK_post (pureBnd_listGet hWin 4 (by decide) pbZ pbZ) fun ρ _ => by
        rcases ρ with _ | ⟨_, _⟩
        exact eval_lift_listGet4 (MP := MP) (.snd (.snd .v0)) (.fst (.snd .v0)) _)
    kcok_ret_none ?_
  refine KCOK.caseOpt (Qe := fun (ρ : Env (lΓ (cSpqrEpochLinkT :: _))) o => o = (envHd ρ).1)
    (kSt fun ρ _ => by rcases ρ with _ | ⟨_, _⟩; rfl) kcok_ret_none ?_
  refine KCOK.bind (KCOK.ret (nextKey_keok hWin hℓ hcap (L := 6000000) (N := 6100000) (by decide)
    hNk _ (kSt fun ρ h => by
      rcases ρ with _ | ⟨d, _ | ⟨lk, _ | ⟨_, _⟩⟩⟩
      exact h.1.1.2.2 lk (List.mem_of_mem_take (List.mem_of_getElem? h.1.2.symm)) d h.2.symm))) ?_
  refine KCOK.caseOpt (Qe := fun _ y => ∀ (o : List (BitVec 8) × BitVec 32 × BitVec 256),
      y = some o → bLen ℓ Pt o.1 ≤ 768)
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none ?_
  refine KCOK.ret ((pb_chainSet4_ret hWin
    (.fst (.fst .v6)) (.fst (.snd (.fst .v6))) (.snd (.snd .v4))
    (.pair (.some (.pair (.fst (.snd .v0)) (.pair (.fst .v0) (.snd (.snd .v2))))) (.snd .v3))
    (.fst (.snd .v4))
    (.pair (.fst (.snd (.snd (.snd (.fst .v6)))))
      (.pair (.fst .v4) (.snd (.snd (.snd (.snd (.snd (.fst .v6))))))))
    (.snd .v0)).toKEOK_post ?_)
  intro ρ h v hv
  rcases ρ with _ | ⟨nk, _ | ⟨_, _ | ⟨d, _ | ⟨lk, _ | ⟨res, _ | ⟨_, _ | ⟨⟨c, _⟩, _⟩⟩⟩⟩⟩⟩⟩
  simp only [envHd, envTl] at h; injection hv with hv'; subst hv'
  have hcj := chain_set_send_joinK c h.1.1.1.1.1.2 res.2.1 h.1.1.1.1.2 res.2.2 lk h.1.1.1.2.symm
    d h.1.1.2.symm nk.2.1 nk.1 ((h.2 nk rfl).trans (by decide)) res.1
  dsimp only [liftDrE, Expr.eval]; rw [eval_lift_listSet4]
  dsimp only [liftDrE, Expr.v0, Expr.v2, Expr.v3, Expr.v4, Expr.v6, liftVar, Expr.eval]
  simp only [Env.get]; exact hcj

private theorem spqrRunSendChain_kcok {BqFromVn BqAdd BqNk : ℕ}
    (hFromVn : SQ .spqrChainFromVn 6100000 BqFromVn) (hAdd : SQ .spqrChainAddEpoch 6100000 BqAdd)
    (hNk : SQ .spqrChainNextKey 6100000 BqNk) {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop}
    (vn? : Expr dOO Γ (.opt cSpqrVnT)) (ch? : Expr dOO Γ (.opt cSpqrChainT))
    (epSec? : Expr dOO Γ (.opt (.prod cU64 cBV256))) (msgEpoch : Expr dOO Γ cU64)
    (hPair : KE P (LE (.pair (.pair vn? ch?) (.pair epSec? msgEpoch))) (fun _ y => VnSat y.1.1 ∧
        ∀ ch, y.1.2 = some ch → ChainK ℓ Pt ch) 0) :
    KC P (LC (spqrRunSendChainComp (drIe ℓ) vn? ch? epSec? msgEpoch))
      (fun _ y => ∀ v, y = some v → ChainJoinK ℓ Pt v.1)
      (25000000 + BqFromVn + BqAdd + BqNk) := by
  unfold spqrRunSendChainComp liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := 0 + ((0 + 0 + BqFromVn) +
      (0 + ((0 + 0 + BqAdd) + (0 + (20000 + (0 + 20000 + 20000000 + BqNk))))))) ?_ (by omega)
  refine KCOK.bind (KCOK.ret hPair) ?_
  refine spqrResolveAddTail_kcok hWin hℓ hcap hFromVn hAdd
    (fun _ h => h.2.1) (fun _ h => h.2.2) _ ?_
  refine kcok_ite_true kOS kcok_ret_none ?_
  exact liftDrC_kcok (spqrChainSendKey_kcok hWin hℓ hcap hNk .v0
    (e2ePureOp .u64Sub (.pair (.snd (.snd .v4)) (e2ePureOp (.u64Lit 1#64) .unit))) (Bep := 20000)
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kOS)
end SpqrChainsHC

omit [Inhabited Pt] [Zero Pt] in
private theorem keok_spqrAssembleMsg_ret {Γ : KACtx ℓ Pt} {P : Env Γ → Prop}
    (a : AExpr ℓ MP Γ (.prod U64 (.prod U32 (B 64)))) (ha : isZeroWork a = true)
    (hsfx : ∀ ρ, P ρ → (aE (.bytes 64) (a.eval ρ).2.2).length ≤ 2 ^ 20) :
    KE P (.op (O := KAOp ℓ MP) (.inl (.inl .spqrAssembleMsg)) a)
      (fun _ y => bLen ℓ Pt y ≤ 865) (0 + 6000000) :=
  (pureBnd_spqrAssembleMsg hWin (PureBnd.zw hWin a ha) hsfx).toKEOK_post fun _ _ => by
    refine (le_of_eq (aEnc_bytes_length ℓ Pt 32 _)).trans ?_
    have h96 : ∀ x, 9 * (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length + 1 ≤ 865 := fun x => by
      have : (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length ≤ 96 :=
        List.length_take_le (32 * 3) _
      omega
    dsimp only [Expr.eval, atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.Ops.sum, Sum.elim]
    exact h96 _

/-- **`KCOK` certificate for `spqrSendComp`.** -/
theorem spqrSend_kcok_of (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 768) {BqBraid BqFromVn BqAdd BqNk : ℕ}
    (hBraid : SQ .spqrBraidSend 1050000 BqBraid) (hFromVn : SQ .spqrChainFromVn 6100000 BqFromVn)
    (hAdd : SQ .spqrChainAddEpoch 6100000 BqAdd) (hNk : SQ .spqrChainNextKey 6100000 BqNk)
    {Γ : KECtx ℓ} {P : Env (lΓ Γ) → Prop} (e : Expr dOO Γ (.prod (cB 32) cBV512))
    {Be : ℕ} (he : KE P (LE e) (fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 25) Be) :
    KC P (LC (spqrSendComp (drIe ℓ) e)) (fun _ y => ∀ v, y = some v →
        SpqrB32Sat v.1 ∧ bLen ℓ Pt v.2.2 ≤ 865)
      (Be + 10700000000 + BqBraid + BqFromVn + BqAdd + BqNk) := by
  unfold spqrSendComp spqrBraidSendC liftDrC; dsimp only [liftE2ECoinComp]
  refine KCOK.mono (B := Be + ((0 + 400000000) +
      (0 + max 150000 ((0 + BqBraid) + (0 + ((25000000 + BqFromVn + BqAdd + BqNk) +
        (0 + ((0 + 10200000000) + (0 + (0 + 6000000)))))))))) ?_ (by omega)
  refine KCOK.bind (KCOK.ret he) ?_
  refine kcok_spqrStateSplit hWin hPt _ rfl
    (fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none ?_
  refine KCOK.caseOpt (Qe := fun _ o => ∀ v1, o = some v1 → bLen ℓ Pt v1 ≤ 2 ^ 20)
    (kSt fun ρ h v1 hv1 => by rcases ρ with _ | ⟨_, _⟩; exact h.2.1 v1 hv1)
    (KCOK.mono (B := 150000) (KCOK.ret (((pbS).mono (by decide)).toKEOK_post fun _ _ v hv => by
      injection hv with hv'; subst hv'
      exact ⟨sat_empty_bytes32,
        by change (aE (.bytes 32) []).length ≤ 865; rw [aEnc_bytes_length, List.length_nil]; decide⟩)) (le_max_left _ _))
    (KCOK.mono (B := (0 + BqBraid) + (0 + ((25000000 + BqFromVn + BqAdd + BqNk) +
      (0 + ((0 + 10200000000) + (0 + (0 + 6000000))))))) ?_ (le_max_right _ _))
  refine KCOK.bind (KCOK.ret (KEOK.spqrTabledD hWin hℓ hcap .spqrBraidSend hBraid _
    (Qa := fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 20)
    (Q := fun _ y =>
      ∀ (br : List (BitVec 8) × BitVec 64 × Option (BitVec 64 × BitVec 256) × List (BitVec 8)),
        y.2 = some br → bLen ℓ Pt br.1 ≤ 2 ^ 20 ∧ (aE (.bytes 64) br.2.2.2).length ≤ 2 ^ 20)
    (kSt fun ρ h => by rcases ρ with _ | ⟨v1, _⟩; exact h.2 v1 rfl)
    (fun _ x _ hx => spqrBraidSend_toQ_len_le x hx)
    (fun _ _ y _ _ hsy _ hbr => by
      rcases y with ⟨_, _⟩; dsimp only at hbr; subst hbr
      have hcap_le : e2eOpGuardCap ℓ (spqrAOp ℓ MP .spqrBraidSend) ≤ 2 ^ 20 := le_rfl
      exact ⟨hsy.2.1.2.trans hcap_le, hsy.2.2.2.2.2.trans hcap_le⟩))) ?_
  refine KCOK.caseOpt (Qe := fun _ o =>
      ∀ (br : List (BitVec 8) × BitVec 64 × Option (BitVec 64 × BitVec 256) × List (BitVec 8)),
        o = some br → bLen ℓ Pt br.1 ≤ 2 ^ 20 ∧ (aE (.bytes 64) br.2.2.2).length ≤ 2 ^ 20)
    (kSt fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2) kcok_ret_none ?_
  refine kcok_bindOpt (Qa := fun _ y => ∀ (v : (sCh).denote × BitVec 32 × BitVec 256),
      y = some v → ChainJoinK ℓ Pt v.1)
    (spqrRunSendChain_kcok hWin hℓ hcap hFromVn hAdd hNk
      (Γ := (.prod (cB 32) (.prod cU64 (.prod (.opt (.prod cU64 cBV256)) (cB 64)))) ::
        (.prod .bool (.opt (.prod (cB 32) (.prod cU64 (.prod (.opt (.prod cU64 cBV256)) (cB 64)))))) ::
        cB 32 :: cSpqrStatePartsT :: .prod (cB 32) cBV512 :: Γ)
      (.fst (.snd .v3)) (.snd (.snd .v3)) (.fst (.snd (.snd .v0))) (.fst (.snd .v0))
      (kSt fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
        exact ⟨h.1.1.1.2.2.1, h.1.1.1.2.2.2⟩)) rfl rfl ?_
  refine KCOK.ret (KEOK.conseq (KEOK.some (KEOK.pair (keok_spqrJoin_ret hWin _ rfl fun ρ h => by
      rcases ρ with _ | ⟨rc, _ | ⟨_, _ | ⟨br, _ | ⟨_, _ | ⟨_, _ | ⟨parts, _⟩⟩⟩⟩⟩⟩
      exact spqrStateParts_io_le_join (some br.1, (parts.2.1, some rc.1))
        (fun _ hb => Option.some.inj hb ▸ (h.1.2 br rfl).1) h.1.1.1.1.2.2.1
        (fun _ hc => Option.some.inj hc ▸ h.2 rc rfl))
    (KEOK.pair (Qa := TR) (Qb := fun _ y => bLen ℓ Pt y ≤ 865) kT
      (keok_spqrAssembleMsg_ret hWin _ rfl fun ρ h => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨br, _⟩⟩⟩; exact (h.1.2 br rfl).2))))
    (fun _ h _ => h) (fun _ _ _ _ ⟨_, heq, hv⟩ _ hv' => by
      rw [heq] at hv'; cases hv'; exact ⟨hv.1, hv.2.2⟩) le_rfl)
end SpqrChains

/-- **Full `SpqrRecvKCOKStmt` certificate** (`spqrRecvComp`). -/
theorem spqrRecvKCOK (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (qc : KindQC S ℓ w Pt MP hWin)
    (Q_dom : KindQDom S ℓ w Pt MP hWin) : SpqrRecvKCOKStmt S ℓ w cap Pt MP hWin qc Q_dom := by
  intro _ _ hℓ hcap hPt BqNeg BqFromVn BqAdd BqNk BqNkF BqBraid
    ⟨hNeg, hFromVn, hAdd, hNk, hNkF, hBraid⟩ W_msg hWFit Γ P e Be he
  unfold spqrRecvComp liftDrC; dsimp only [liftE2ECoinComp]
  have hFit32 : Fits w (16 * w * (W_msg + 32)) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hWFit
  refine KCOK.mono (B := Be + ((0 + 12 * W_msg + 50000) + ((0 + 400000000) + (100000 +
      (20000 + (30000 + (20000 + (20000 +
        max (BqFromVn + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 20000)
          ((BqNeg + BqFromVn + 48000) +
            (0 + (BqBraid W_msg + BqFromVn + BqAdd + 25000 * BqNk + BqNkF +
              2 ^ 33 + 10200000000 + 200000)))))))))))
    ?_ (by
      unfold spqrRecvBudget spqrRecvSlope spqrRecvConstK spqrRecvJoinK spqrRecvGlueK
        spqrRecvResA spqrRecvAddA spqrRecvCrkA spqrRecvPrepA
      have : (2 : ℕ) ^ 30 = 1073741824 := by decide
      have : (2 : ℕ) ^ 33 = 8589934592 := by decide
      have : (2 : ℕ) ^ 16 = 65536 := by decide
      omega)
  refine KCOK.bind (KCOK.ret he) ?_
  refine KCOK.caseOpt (KEOK.spqrParsePreamble hWin hFit32
    (ExprOps.mono (fun _ hf => hf.elim) _ (isStruct_noOps _ rfl))
    (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact h.2.2)) kcok_ret_none_sat ?_
  refine kcok_spqrStateSplit hWin hPt _ rfl
    (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.1.2.1) kcok_ret_none_sat ?_
  refine kcok_bind_true (KCOK.ret (PureBnd.toKEOK_post ?hhdr fun _ _ => trivial)) ?_
  case hhdr =>
    dsimp only [liftDrE, e2ePureOp, liftE2EOp, castExprTy]
    exact (PureBnd.letE (Ba := 30000) ((PureBnd.ofStatic hWin _ rfl).mono (by decide))
      (PureBnd.pair (PureBnd.zw hWin _ rfl) (PureBnd.caseOpt (Bn := 30000) (PureBnd.zw hWin _ rfl)
          ((PureBnd.ofStatic hWin _ rfl).mono (by decide))
          (PureBnd.pair (PureBnd.u8OfNat hWin (PureBnd.ofStatic hWin _ rfl) fun ρ _ => by
              rcases ρ with _ | ⟨vn, _⟩; exact lt_trans vn.2.2.1.isLt lt64_2p32)
            (PureBnd.zw hWin _ rfl))))).mono (by decide)
  let Γ' := Ty.prod cU8 (.prod cU8 .bool) :: cSpqrStatePartsT ::
    .prod cU8 (.prod cU64 (.prod cU32 (cB 32))) :: .prod (cB 32) (cB 32) :: Γ
  let kOS' := fun {Γ0 : KACtx ℓ Pt} {P0 : Env Γ0 → Prop} {t0 : KATy ℓ Pt}
      {e0 : AExpr ℓ MP Γ0 t0} {B0 B0' : ℕ} (h0 : staticPureBound e0 = some B0) (hb : B0 ≤ B0') =>
    KEOK.ofStatic_true (S := S) (ℓ := ℓ) (w := w) (cap := cap) (Pt := Pt) (MP := MP)
      (qc := qc) (Q_dom := Q_dom) (P := P0) hWin e0 h0 hb
  refine kcok_ite_true (kOS' rfl (by decide)) kcok_ret_none_sat ?_
  refine kcok_ite_true (kOS' rfl (by decide)) kcok_ret_none_sat ?_
  refine kcok_ite_true (kOS' rfl (by decide))
    (KCOK.mono (B := 100000) (KCOK.ret (keok_emptyRes (S := S) (ℓ := ℓ) (cap := cap) (Pt := Pt)
      (MP := MP) (qc := qc) (Q_dom := Q_dom) (Γ := Γ') hWin)) (by omega)) ?_
  refine kcok_ite_true (kOS' rfl (by decide))
    (KCOK.mono (B := BqFromVn + 25000 * BqNk + BqNkF + 2 ^ 33 + 10200000000 + 20000)
      (liftDrC_kcok (Γ := Γ') (greater_kcok (Γ := Γ') hWin hℓ hcap hFromVn hNk hNkF .v1
        (.fst (.snd (.snd .v2)))
        (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.2))) (le_max_left _ _))
    (KCOK.mono (B := (BqNeg + BqFromVn + 48000) +
        (0 + (BqBraid W_msg + BqFromVn + BqAdd + 25000 * BqNk + BqNkF +
          2 ^ 33 + 10200000000 + 200000))) ?_ (le_max_right _ _))
  refine kcok_bindOpt_sat (Qa := fun _ o => ∀ p, o = some p → PartsK ℓ Pt p)
    (liftDrC_kcok (Γ := Γ') (recvPrepState_kcok (Γ := Γ') hWin hℓ hcap hNeg hFromVn .v1 (.fst .v2)
      (.fst .v0) (.snd (.snd .v0))
      (KEOK.struct _ rfl fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.2))) rfl rfl ?_
  let Γ'' := cSpqrStatePartsT :: .opt cSpqrStatePartsT :: Γ'
  exact liftDrC_kcok (Γ := Γ'') (v1Body_kcok (Γ := Γ'') hWin hℓ hcap (hBraid W_msg) hFromVn hAdd
    hNk hNkF .v0 (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.snd (.snd (.snd .v4)))
    (KEOK.struct _ rfl fun ρ h => by
      rcases ρ with _ | ⟨p, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨pre, _⟩⟩⟩⟩⟩
      exact ⟨h.2 p rfl, h.1.1.2 pre rfl⟩))
end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core
