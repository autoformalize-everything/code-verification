/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.SokD  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.Des  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesCost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesSlope  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.E2EStateRepr  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M2Interfaces  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.CompSites
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.OpIface
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.LiftCompileJ

/-!
# 2-Stage `SOKD`, Tight `DesSlope` (`68 * n`), `exactX`/`dynX`, & Budget Assembly (`HaltedPrefixSOKD`, L3)

Untrusted, proofs only (`Computational/Proofs/`). Provides:
1. Concrete `Shp` witnesses (`uniformShp`, `prefixPauseShp`, `prefixQueryShp`, `PrefixExecSigmaTy`)
   and `sat_prefixQueryShp_of_qIn` (§1).
2. Tight `65 * |bs|` `DesI` slope (`bhQueryTightTD := 68 * n + w + 2200`), `bhQueryDes_desOK_tight`,
   `bhRespPairSer_time_tight48_sm`, and `prefixLiftQueryCode_XQ_sess_tight_le` (§2).
3. Unconditional phase `exactX`/`dynX` bounds (`prefix_XI_eq_zero`, `prefix_XR_eq_zero`,
   `prefix_XC_le`, `prefix_XS1_XS2_roQuery_le`, 0 `maxHeartbeats`) (§3).
4. `.roQuery` `compCostAtL`, per-query `stepFuel`, and tight `compHandle_dsPost_tight` (§4).
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMBinOp RAMCfg RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMWordWindow packBits stepFuel wordsFor)
open SignalPqxdh (CryptoWellFormedPrimitivesδ HandshakeHdr KeyIndQuery PreKeyBundleInput Primitives
  QueryBudget SessionId Setup)
open SignalPqxdh.NativeCodecs (instBitCodecHandshakeHdr instBitCodecKeyIndQuery
  instBitCodecPreKeyBundleInput)
open SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhQueryKind e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG bhGame prefixWire)
open ReductionDsl (AtomicPqxdhOp AtomicPureOp AtomicSort B BV256 BV512 Comp E2ESessionTag Env Expr
  FinT GameCodec IdKey Iface Ops PB PU32 PlainT Sig TwoStageCostedReduction Ty Var atomicE2EOps
  atomicPureOps atomicSig bits bundleT bundleV drKeyT e2eGameCodec e2eSessionTargetIface hdrT hdrV
  keyIndQT keyIndQenc partyToBool prefixCtxT recvResultT sidT sidV smQT smQenc)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhDrvKiQueryOkE drvBase drvInstMeta e2eDrvStateTy
  kiQueryOkE kqAcceptHdr? kqAsAcceptNoOPK? kqAsAcceptOPK? kqAsCorruptIK? kqAsInitiateNoOPK?
  kqAsInitiateOPK? kqAsRevealDhSecrets? kqAsTestSession? kqR1 kqR10 kqR2 kqR3 kqR4 kqR5 kqR6 kqR7
  kqR8 kqR9 optSumLeft? optSumRight? sumRight?)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (defaultPrefixCtxHaltedE drvTy e2ePureE
  kiStepBodyClampedC kiStepHaltedClampedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp liftE2EExpr liftSessionComp
  sessHTy)
open Computational.Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealBodyClampedG pqxdh1KeyRealStepClampedC
  pqxdh1KeyRealStepClampedG)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (ro1KeyRealB)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bindV eCaseOpt eLet isNoneE isSomeE
  mkStepAPqxdhHooks optMapE orE rDrKeyE rsE v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted prefixHandlePreHalted
  prefixRedHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (drvSt)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftVar renComp renExpr
  wk1Comp wk1Ren)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl SampQTbl TEmbed
  guardQ liftC liftE liftIface qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2ePbTake e2eRawTbl e2eRest
  e2eWireBij modelRawTbl pqxdhRawEntry pqxdhRawPost)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv2N desSerOKG_of_V upd2_apply)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameRepr Repr gsupp numRegs
  regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree QFree.append det_ite_false
  det_ite_true det_seq det_straight noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desProdP1 desProdP2
  desRestoreR desSumArmP desSumArmP_facts)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode navCode_length_le rC rD
  rN rONE rR rSB rWR rX rZ set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC_parts sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app det_point)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK Repr_valFitsW
  desStore_facts loadCfg ramLoad_eq regC regLen regOut regSt regT regX stStoreCode stStoreCode_safe
  writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer Safe SafeAll exec
  execs)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN DesFPreN)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (DesNode NSerSP SubNav
  bhGame_decR_bhRespPairSer bhQueryDesCode bhQueryDesCode_length bhQueryDesLen bhQueryNode
  bhRespPairSer bhRespPairSer_bits boolLayA boolLayA_layEnc boolLayA_layOK branchBitCap
  clampShiftRegCode compHandlePC desProdNode e2eTargetGameCodecSat getInl getInr keyIndQLayA_layEnc
  keyIndQLayA_layOK kiOrCtlLayA kiOrCtlLayA_desLenN kiOrCtlLayA_layConst kiOrCtlLayA_layW
  kiOrCtlLayA_noList kiOrCtlLayA_noNatList natDesSerOK_haltVS natSerSufS ndesNatShift nsersCaseSub
  nsersConst nsersRaiseStk nsersSub pairQLoadCode pairQLoadCode_exec pairQLoadCode_safe
  sidLayA_layEnc sidLayA_layOK smChPayLay smChPayLay_layW smDlPayLay smDlPayLay_layW smQDes
  smTrPayLay smTrPayLay_layW sumDispatch wrapInlCap wrapInrCap)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS e2eOpGuardCap e2eOpRawExt
  e2eOpSer e2eOpSer_bits e2eSessChalSer e2eSessChalSer_bits e2eSessChalSer_time_le isPow8E2EOp layKB
  layK_sLay_le noTblBitSlope noTblConst noTblSer noTblSer_time_le optBaseTailTD pqxdhOpDomSer
  pqxdhOpDomSer_time_le prefixLiftAnsPred prefixLiftQueryCode rrGuardTime)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  haltedPurePrefixRed2Cd haltedPurePrefixRed2Cd_roQuery_compCostAtL_le withGameCodec2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst
  compFullEMFInst_opTableOKSize exactX_le_dynX_size_on prefixLiftAnsPred_active_finite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPurePrefixRed2Sat
  haltedPurePrefixRed2Sat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  e2eSessionWireBijR liftPureRed2 prefixLiftIface prefixSampCode prefixWireBij)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append)
open Computational.Proofs.WordRAM.Native.Code (cpFrameLen rdFix_length rdNat rdNat_length)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag rdAll)
open Computational.Proofs.WordRAM.Native.DesComb (arm_coreQ layEnc_sum_inl layEnc_sum_inr ndesOpt
  ndesOptAlloc ndesOptTime ndesProd ndesSum ndesSumAlloc ndesSumTime prod_core tag_read)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs bitsAt_norm div_le_wordsFor div_split
  load_facts nwP nwP_facts nwP_length nwP_safe qfree_nwP)
open Computational.Proofs.WordRAM.Native.DesI (NDesPost NDesPre NScratch leafQ_of_rd leaf_ok
  ndesBase ndesBool ndesFix ndesNat ndesUnit nscr_ne rdPre_of)
open Computational.Proofs.WordRAM.Native.DesSlope (DesFOKN.toDesOK NoListLay NoListTag
  desPrologueN_length keep_regSt layConst layDesLenN ndes_len_eq_layDesLenN nwRegs_regC_rZ
  regX_ne_regHp tagConst)
open Computational.Proofs.WordRAM.Native.DesTag (ndesTag ntagCons ntagConsAlloc ntagConsTime ntagOne)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay LayOK TagLay layEnc tagPay)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size rdNatT)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserConst regLen_ge13 valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (aFrame list_frameOK sLay sLay_layEnc
  vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (regQ_ge13)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD

open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (OpFreeExpr
  dynX_compUnInl dynX_inlR dynX_renameM dynX_wk1 dynX_wk2 exprCalls_true_all
  exprWork_eq_zero_of_opFree exprWork_renameM liftE_of_qFree qFree_of_opFree siteDInl siteDInlR
  sitesOK_true_all wireEval_renameM wireEval_wk1 wireEval_wk2)

local instance instBhGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

/-! ## §1. Concrete `Shp` Witnesses (`prefixPauseShp`, `prefixQueryShp`, `prefixStateShp`) -/

section Shapes

/-- Type-directed uniform shape capping every `.nat` leaf by `natCap`, every `.list` length by
`listCap`, and every `.base` leaf by `(wordCap, bitCap)`. -/
@[expose] def uniformShp {S₀ : Sig} (natCap listCap wordCap bitCap : ℕ) : (t : Ty S₀) → Shp t
  | .base _ => (wordCap, bitCap)
  | .unit | .bool => ()
  | .nat => natCap
  | .opt t | .tbl t => uniformShp natCap listCap wordCap bitCap t
  | .prod t u | .sum t u =>
      (uniformShp natCap listCap wordCap bitCap t, uniformShp natCap listCap wordCap bitCap u)
  | .list t => (listCap, uniformShp natCap listCap wordCap bitCap t)

theorem uniformShp_mono {S₀ : Sig} {n₁ n₂ l₁ l₂ w₁ w₂ b₁ b₂ : ℕ}
    (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂) (hw : w₁ ≤ w₂) (hb : b₁ ≤ b₂) :
    ∀ t : Ty S₀, Shp.Le t (uniformShp n₁ l₁ w₁ b₁ t) (uniformShp n₂ l₂ w₂ b₂ t)
  | .base _ => ⟨hw, hb⟩
  | .unit | .bool => trivial
  | .nat => hn
  | .opt t | .tbl t => uniformShp_mono hn hl hw hb t
  | .prod t u | .sum t u => ⟨uniformShp_mono hn hl hw hb t, uniformShp_mono hn hl hw hb u⟩
  | .list t => ⟨hl, uniformShp_mono hn hl hw hb t⟩

/-- Pause-payload shape `prefixPauseShp qStart := qStart + 1` on `Rp.π = .opt .nat`. -/
@[expose] def prefixPauseShp {ℓ : ℕ} {Pt : Type} (qStart : ℕ) :
    Shp (.opt .nat : Ty (atomicSig ℓ Pt)) :=
  qStart + 1

/-- Query shape on `(e2eTargetGameCodecSat S ℓ Pt w).Q` at wire bit-cap `nIO`. -/
@[expose] def prefixQueryShp (S : Setup) (ℓ w nIO : ℕ) (Pt : Type) :
    Shp (e2eTargetGameCodecSat S ℓ Pt w).Q :=
  uniformShp (2 ^ (w - 2)) 0 nIO nIO (e2eTargetGameCodecSat S ℓ Pt w).Q

/-- Explicit state type `Rp.σ` of `haltedPurePrefixRed2Sat` (`drvTy.prod (.list sessHTy)`). -/
abbrev PrefixExecSigmaTy (S : Setup) (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))

theorem haltedPurePrefixRed2Sat_sigma_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w : ℕ) (hw0 : 0 < w) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).σ =
      PrefixExecSigmaTy S ℓ Pt := rfl

private theorem ceil_div_le_succ (a : ℕ) (m : ℕ+) : (a + m.val - 1) / m.val ≤ a + 1 := by
  have hm : 0 < m.val := m.pos
  have hle : a + m.val ≤ (a + 2) * m.val := by nlinarith [hm]
  have hlt : a + m.val - 1 < (a + 2) * m.val := by omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).2 hlt)

private theorem pbytes_blocks_le_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ+) (xs : List UInt8) :
    (atomicSig ℓ Pt).sz (.pbytes m) xs ≤ (aEnc ℓ Pt (.pbytes m) xs).length := by
  have := aEnc_pbytes_length ℓ Pt m xs; have := ceil_div_le_succ xs.length m
  change (xs.length + m.val - 1) / m.val ≤ (aEnc ℓ Pt (.pbytes m) xs).length; omega

private theorem bytes_blocks_le_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ+)
    (xs : List (BitVec 8)) :
    (atomicSig ℓ Pt).sz (.bytes m) xs ≤ (aEnc ℓ Pt (.bytes m) xs).length := by
  have := aEnc_bytes_length ℓ Pt m xs; have := ceil_div_le_succ xs.length m
  change (xs.length + m.val - 1) / m.val ≤ (aEnc ℓ Pt (.bytes m) xs).length; omega

private theorem sat_finT_of_le32 {ℓ nIO N : ℕ} {Pt : Type} [BitCodec Pt]
    (hN : N ≤ 2 ^ 32) (hIO68 : 68 ≤ nIO) (u : Fin N) :
    Sat (aEnc ℓ Pt) (FinT (ℓ := ℓ) (Pt := Pt) N) (nIO, nIO) u := by
  have hb : bits u.val ≤ 33 :=
    (bits_mono (le_of_lt (lt_of_lt_of_le u.isLt hN))).trans (by decide : bits (2 ^ 32) ≤ 33)
  have henc : (aEnc ℓ Pt (.fin N) u).length ≤ 2 * bits u.val + 2 := encode_nat_length_le u.val
  dsimp only [FinT, Sat, atomicSig, AtomicSort.blocks]; omega

private theorem sat_sidV_of_fits32 {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hS : SetupFits32 S) (hIO68 : 68 ≤ nIO) (sid : SessionId S) :
    Sat (aEnc ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S)
      (uniformShp (2 ^ (w - 2)) 0 nIO nIO _) (sidV sid) := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hS
  cases sid with
  | sendOPK u i => exact ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hSendOpk hIO68 i⟩
  | sendNoOPK u i => exact ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hSendNoOpk hIO68 i⟩
  | recvOPK k j o =>
      exact ⟨sat_finT_of_le32 hId hIO68 k, sat_finT_of_le32 hRecv hIO68 j, sat_finT_of_le32 hOpk hIO68 o⟩
  | recvNoOPK k j l =>
      exact ⟨sat_finT_of_le32 hId hIO68 k, sat_finT_of_le32 hRecv hIO68 j, sat_finT_of_le32 hNoOpk hIO68 l⟩

private theorem sat_pu32_of_io {ℓ nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hIO32 : 32 ≤ nIO) (v : UInt32) :
    Sat (aEnc ℓ Pt) (PU32 (ℓ := ℓ) (Pt := Pt)) (nIO, nIO) v := by
  dsimp only [PU32, Sat, atomicSig, AtomicSort.blocks]
  rw [show (aEnc ℓ Pt .pu32 v).length = 32 from encode_bitVec_length v.toBitVec]
  exact ⟨by omega, hIO32⟩

private theorem sat_pb_of_encode_le {ℓ nIO : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ+)
    (xs : SignalPqxdh.Bytes) (hle : (BitCodec.encode xs).length ≤ nIO) :
    Sat (aEnc ℓ Pt) (PB (ℓ := ℓ) (Pt := Pt) m) (nIO, nIO) xs :=
  ⟨(pbytes_blocks_le_encode m xs).trans hle, hle⟩

private theorem sat_b32_of_encode_le {ℓ nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (c : Bytes) (hc : (BitCodec.encode c).length ≤ nIO) :
    Sat (aEnc ℓ Pt) (B (ℓ := ℓ) (Pt := Pt) 32) (nIO, nIO) c :=
  ⟨(bytes_blocks_le_encode 32 c).trans hc, hc⟩

private theorem sat_plain_of_le {ℓ nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hIO1 : 1 ≤ nIO) (m : (PlainT (ℓ := ℓ) (Pt := Pt)).denote) (hm : 8 * ℓ ≤ nIO) :
    Sat (aEnc ℓ Pt) (PlainT (ℓ := ℓ) (Pt := Pt)) (nIO, nIO) m := by
  dsimp only [PlainT, Sat, atomicSig, AtomicSort.blocks]
  rw [show (aEnc ℓ Pt .plain m).length = 8 * ℓ from encode_plain_length ℓ m]
  exact ⟨by omega, hm⟩

private theorem sat_opt_bv512 {ℓ nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hIO512 : 512 ≤ nIO) (r? : Option (BitVec 512)) :
    Sat (aEnc ℓ Pt) (.opt (BV512 (ℓ := ℓ) (Pt := Pt))) (nIO, nIO) r? := by
  cases r? with
  | none => exact trivial
  | some r =>
      dsimp only [BV512, Sat, atomicSig, AtomicSort.blocks]
      rw [show (aEnc ℓ Pt .bv512 r).length = 512 from encode_bitVec_length r]
      exact ⟨by omega, hIO512⟩

private theorem sat_bundleV_w {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hIO32 : 32 ≤ nIO) (b : PreKeyBundleInput) (hb : (BitCodec.encode b).length ≤ nIO) :
    Sat (aEnc ℓ Pt) (bundleT (ℓ := ℓ) (Pt := Pt))
      (uniformShp (2 ^ (w - 2)) 0 nIO nIO _) (bundleV b) := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  have hlen : (BitCodec.encode ikB).length + ((BitCodec.encode spkId).length +
      ((BitCodec.encode spkB).length + ((BitCodec.encode spkSig).length +
        ((BitCodec.encode opkB?).length + ((BitCodec.encode pqspkId).length +
          ((BitCodec.encode pqspkB).length + (BitCodec.encode pqspkSig).length)))))) =
      (BitCodec.encode (PreKeyBundleInput.mk ikB spkId spkB spkSig opkB? pqspkId pqspkB pqspkSig)).length := by
    delta instBitCodecPreKeyBundleInput; simp [SignalPqxdh.NativeCodecs.enc, List.length_append]
  refine ⟨sat_pb_of_encode_le 32 ikB (by omega), sat_pu32_of_io hIO32 spkId,
    sat_pb_of_encode_le 32 spkB (by omega), sat_pb_of_encode_le 64 spkSig (by omega), ?_,
    sat_pu32_of_io hIO32 pqspkId, sat_pb_of_encode_le 1568 pqspkB (by omega),
    sat_pb_of_encode_le 64 pqspkSig (by omega)⟩
  cases opkB? with
  | none => exact trivial
  | some p =>
      rcases p with ⟨oid, opk⟩
      have hopk : 1 + ((BitCodec.encode oid).length + (BitCodec.encode opk).length) =
          (BitCodec.encode (some (oid, opk))).length := by
        change _ = (true :: (BitCodec.encode oid ++ BitCodec.encode opk)).length
        simp [List.length_append]; omega
      exact ⟨sat_pu32_of_io hIO32 oid, sat_pb_of_encode_le 32 opk (by omega)⟩

private theorem sat_hdrV_w {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hIO32 : 32 ≤ nIO) (h : HandshakeHdr) (hh : (BitCodec.encode h).length ≤ nIO) :
    Sat (aEnc ℓ Pt) (hdrT (ℓ := ℓ) (Pt := Pt))
      (uniformShp (2 ^ (w - 2)) 0 nIO nIO _) (hdrV h) := by
  rcases h with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  have hlen : (BitCodec.encode ikAPk).length + ((BitCodec.encode ekAPk).length +
      ((BitCodec.encode spkId).length + ((BitCodec.encode opkId?).length +
        ((BitCodec.encode pqspkId).length + (BitCodec.encode kemCt).length)))) =
      (BitCodec.encode (HandshakeHdr.mk ikAPk ekAPk spkId opkId? pqspkId kemCt)).length := by
    delta instBitCodecHandshakeHdr; simp [SignalPqxdh.NativeCodecs.enc, List.length_append]
  refine ⟨sat_pb_of_encode_le 32 ikAPk (by omega), sat_pb_of_encode_le 32 ekAPk (by omega),
    sat_pu32_of_io hIO32 spkId, ?_, sat_pu32_of_io hIO32 pqspkId,
    sat_pb_of_encode_le 1568 kemCt (by omega)⟩
  cases opkId? with | none => exact trivial | some oid => exact sat_pu32_of_io hIO32 oid

/-- Every valid incoming wire query `t : (BhG S ℓ).Domain` with `(BitCodec.encode t).length ≤ nIO`
satisfies `Sat (aEnc ℓ Pt) _ (prefixQueryShp S ℓ w nIO Pt) ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)`
under `SetupFits32 S`, `64 ≤ w`, and `512 ≤ nIO`. -/
theorem sat_prefixQueryShp_of_qIn {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hS : SetupFits32 S) (_hw64 : 64 ≤ w) (hIO512 : 512 ≤ nIO)
    (t : (BhG S ℓ).Domain) (ht : (BitCodec.encode t).length ≤ nIO) :
    Sat (aEnc ℓ Pt) (e2eTargetGameCodecSat S ℓ Pt w).Q
      (prefixQueryShp S ℓ w nIO Pt) ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) := by
  have ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hS
  have hIO32 : 32 ≤ nIO := by omega
  have hIO68 : 68 ≤ nIO := by omega
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have hkq : (BitCodec.encode kq).length ≤ nIO := by
      change (false :: false :: BitCodec.encode kq).length ≤ nIO at ht
      simp only [List.length_cons] at ht; omega
    dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, prefixQueryShp, uniformShp, Sat]
    cases kq with
    | initPrin u | corruptIK u => exact sat_finT_of_le32 hId hIO68 u
    | genSPK u j | revealSpkSk u j =>
        exact ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hRecv hIO68 j⟩
    | genOPK u j o =>
        exact ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hRecv hIO68 j,
          sat_finT_of_le32 hOpk hIO68 o⟩
    | initiateOPK u i bnd =>
        refine ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hSendOpk hIO68 i,
          sat_bundleV_w (w := w) hIO32 bnd ?_⟩
        delta instBitCodecKeyIndQuery at hkq
        simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq; omega
    | initiateNoOPK u i bnd =>
        refine ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hSendNoOpk hIO68 i,
          sat_bundleV_w (w := w) hIO32 bnd ?_⟩
        delta instBitCodecKeyIndQuery at hkq
        simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq; omega
    | acceptOPK u j o hdr =>
        refine ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hRecv hIO68 j,
          sat_finT_of_le32 hOpk hIO68 o, sat_hdrV_w (w := w) hIO32 hdr ?_⟩
        delta instBitCodecKeyIndQuery at hkq
        simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq; omega
    | acceptNoOPK u j l hdr =>
        refine ⟨sat_finT_of_le32 hId hIO68 u, sat_finT_of_le32 hRecv hIO68 j,
          sat_finT_of_le32 hNoOpk hIO68 l, sat_hdrV_w (w := w) hIO32 hdr ?_⟩
        delta instBitCodecKeyIndQuery at hkq
        simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq; omega
    | testSession sid | revealSessionKey sid => exact sat_sidV_of_fits32 (w := w) hS hIO68 sid
    | roQuery sec =>
        refine sat_pb_of_encode_le 192 sec ?_
        delta instBitCodecKeyIndQuery at hkq
        simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq; omega
    | revealDhSecrets => exact trivial
    | registerKey sk =>
        refine sat_pb_of_encode_le 32 sk ?_
        delta instBitCodecKeyIndQuery at hkq
        simp only [SignalPqxdh.NativeCodecs.enc, List.length_append] at hkq; omega
  · cases cq with
    | startDR sid => exact sat_sidV_of_fits32 (w := w) hS hIO68 sid
  · have hsq : (BitCodec.encode sq).length ≤ nIO := by
      change (true :: (BitCodec.encode i ++ BitCodec.encode sq)).length ≤ nIO at ht
      simp only [List.length_cons, List.length_append] at ht; omega
    dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, prefixQueryShp,
      uniformShp, Sat]
    refine ⟨Nat.min_le_right i (2 ^ (w - 2)), ?_⟩
    rcases sq with (((⟨pt, m, r?⟩ | ⟨pt, m0, m1, r?⟩) | ⟨pt, c⟩) | ⟨pt, c⟩) | pt
    · have hm : 8 * ℓ ≤ nIO := by
        have h1 := encode_plain_length ℓ m
        change (false :: false :: false :: false ::
          (BitCodec.encode pt ++ (BitCodec.encode m ++ BitCodec.encode r?))).length ≤ nIO at hsq
        simp only [List.length_cons, List.length_append] at hsq; omega
      exact ⟨trivial, sat_plain_of_le (by omega) m hm, sat_opt_bv512 hIO512 r?⟩
    · have hm0 : 8 * ℓ ≤ nIO := by
        have h1 := encode_plain_length ℓ m0
        change (false :: false :: false :: true :: (BitCodec.encode pt ++ (BitCodec.encode m0 ++
          (BitCodec.encode m1 ++ BitCodec.encode r?)))).length ≤ nIO at hsq
        simp only [List.length_cons, List.length_append] at hsq; omega
      exact ⟨trivial, sat_plain_of_le (by omega) m0 hm0, sat_plain_of_le (by omega) m1 hm0, sat_opt_bv512 hIO512 r?⟩
    · have hc : (BitCodec.encode c).length ≤ nIO := by
        change (false :: false :: true :: (BitCodec.encode pt ++ BitCodec.encode c)).length ≤ nIO at hsq
        simp only [List.length_cons, List.length_append] at hsq; omega
      exact ⟨trivial, sat_b32_of_encode_le c hc⟩
    · have hc : (BitCodec.encode c).length ≤ nIO := by
        change (false :: true :: (BitCodec.encode pt ++ BitCodec.encode c)).length ≤ nIO at hsq
        simp only [List.length_cons, List.length_append] at hsq; omega
      exact ⟨trivial, sat_b32_of_encode_le c hc⟩
    · exact trivial

end Shapes

/-! ## §2. Tight `65 * |bs|` `DesI` Slope, `bhQueryDes_desOK_tight`, `bhRespPairSer` & `XQ` Bounds -/

section TightCodecBounds

mutual

private theorem ndes_tight_cost {S₀ : Sig} {w : ℕ} (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S₀} (L : Lay t) (hL : LayW w L),
    NoListLay L = true → ∀ v : t.denote,
      (ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v ≤
        65 * (layEnc enc L v).length + layConst L
  | _, .unit, _, _, _ => by simp [ndes, ndesUnit, layConst]
  | _, .bool, _, _, _ => by simp [ndes, ndesBool, layConst, layEnc]
  | _, .nat, _, _, v => by simp [ndes, ndesNat, layConst, layEnc, rdNatT]; omega
  | _, .natFix k, _, _, _ => by simp [ndes, ndesFix, layConst]
  | _, .base b fr, _, _, v => by
      have := wordsFor_le_self w (enc b v).length
      simp only [ndes, ndesBase, layConst, layEnc]; omega
  | _, .opt L, hL, hn, none => by
      simp [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layConst, layEnc]; omega
  | _, .opt L, hL, hn, some a => by
      have ih := ndes_tight_cost enc hw L hL hn a
      simp only [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layConst, layEnc, List.length_cons] at ih ⊢; omega
  | _, .sum L M, hL, hn, .inl a => by
      have ih := ndes_tight_cost enc hw L hL.1 (Bool.and_eq_true_iff.1 hn).1 a
      have : layConst L ≤ max (layConst L) (layConst M) := le_max_left _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, layConst, layEnc, List.length_cons] at ih ⊢; omega
  | _, .sum L M, hL, hn, .inr b => by
      have ih := ndes_tight_cost enc hw M hL.2 (Bool.and_eq_true_iff.1 hn).2 b
      have : layConst M ≤ max (layConst L) (layConst M) := le_max_right _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, layConst, layEnc, List.length_cons] at ih ⊢; omega
  | _, .prod L M, hL, hn, v => by
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih1 := ndes_tight_cost enc hw L hL.1 hn1 v.1
      have ih2 := ndes_tight_cost enc hw M hL.2 hn2 v.2
      simp only [ndes, ndesProd, layConst, layEnc, List.length_append] at ih1 ih2 ⊢; omega
  | _, .list _, _, hn, _ => Bool.noConfusion hn
  | _, .tag T, hL, hn, v => by
      have ih := ntag_tight_cost enc hw T hL.2 hn v
      simp only [ndes, ndesTag, layConst, layEnc, rdNatT, List.length_append] at ih ⊢; omega

private theorem ntag_tight_cost {S₀ : Sig} {w : ℕ} (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S₀} (T : TagLay t) (hT : TagW w T),
    NoListTag T = true → ∀ v : t.denote,
      (ntag w enc hw T hT).alloc v + (ntag w enc hw T hT).time v ≤
        65 * (tagPay enc T v).length + tagConst T
  | _, .one L, hT, hn, v => by
      simpa only [ntag, ntagOne, tagConst, tagPay] using ndes_tight_cost enc hw L hT hn v
  | _, .cons L T, hT, hn, .inl a => by
      have ih := ndes_tight_cost enc hw L hT.1 (Bool.and_eq_true_iff.1 hn).1 a
      have : layConst L ≤ max (layConst L) (tagConst T) := le_max_left _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagConst, tagPay] at ih ⊢; omega
  | _, .cons L T, hT, hn, .inr b => by
      have ih := ntag_tight_cost enc hw T hT.2 (Bool.and_eq_true_iff.1 hn).2 b
      have : tagConst T ≤ max (layConst L) (tagConst T) := le_max_right _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagConst, tagPay] at ih ⊢; omega

end

/-- Tight linear time/heap budget of the existing `bhQueryDesCode` (`68 * n + w + 2200`). -/
@[expose] def bhQueryTightTD (w n : ℕ) : ℕ := 68 * n + w + 2200

private theorem encode_party_eq' (pt : Party) :
    BitCodec.encode pt = BitCodec.encode (partyToBool pt) := by
  cases pt <;> rfl

private theorem layOK_opt_allA {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool} {t : Ty S₀}
    (L : Lay t) (h : ∀ x : t.denote, LayOK enc L x) :
    ∀ v : (Ty.opt t).denote, LayOK enc (.opt L) v
  | none => by simp [LayOK]
  | some a => by simpa [LayOK] using h a

private theorem smTrPayLay_layOK' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (Ty.prod (S := atomicSig ℓ Pt) .bool (.prod PlainT (.opt BV512))).denote) :
    LayOK (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v := by
  rcases v with ⟨_, m, r?⟩
  simp only [smTrPayLay, sLay, LayOK, aFrame, Option.getD_some]
  exact ⟨trivial, vector_bv8_length (n := ℓ) m,
    layOK_opt_allA _ (fun r => by simp only [LayOK]; exact encode_bitVec_length (w := 512) r) r?⟩

private theorem smChPayLay_layOK' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (Ty.prod (S := atomicSig ℓ Pt) .bool
      (.prod PlainT (.prod PlainT (.opt BV512)))).denote) :
    LayOK (aEnc ℓ Pt) (smChPayLay ℓ Pt) v := by
  rcases v with ⟨_, m0, m1, r?⟩
  simp only [smChPayLay, sLay, LayOK, aFrame, Option.getD_some]
  exact ⟨trivial, vector_bv8_length (n := ℓ) m0, vector_bv8_length (n := ℓ) m1,
    layOK_opt_allA _ (fun r => by simp only [LayOK]; exact encode_bitVec_length (w := 512) r) r?⟩

private theorem smDlPayLay_layOK' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (Ty.prod (S := atomicSig ℓ Pt) .bool (B 32)).denote) :
    LayOK (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v := by
  rcases v with ⟨_, c⟩
  simp only [smDlPayLay, sLay, LayOK, aFrame, Option.getD_some]
  exact ⟨trivial, list_frameOK (α := BitVec 8) 8 encode_bitVec_length c⟩

private theorem clampShiftRegCode_safe {w k : ℕ} (hk : k < w) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) : SafeAll w (clampShiftRegCode k) c := by
  have hfk : Fits w k := lt_trans hk Nat.lt_two_pow_self
  have hshl : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hf2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right (by decide) hk
  simp +decide [clampShiftRegCode, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
    h1, hshl, hfk, hf2k, fits_mono hf2k (Nat.sub_le _ _)]

private theorem clampShiftRegCode_facts (k : ℕ) (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs (clampShiftRegCode k) c).data.regs rN = min (c.data.regs rN) (2 ^ k) ∧
    (execs (clampShiftRegCode k) c).data.mem = c.data.mem ∧
    (∀ i, i ≠ rD → i ≠ rX → i ≠ rN →
      (execs (clampShiftRegCode k) c).data.regs i = c.data.regs i) := by
  have hshl : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  refine ⟨?_, rfl, fun i hD hX hN => by simp +decide [clampShiftRegCode, execs, exec, set_regs, hD, hX, hN]⟩
  have hmin : 2 ^ k - (2 ^ k - c.data.regs rN) = min (c.data.regs rN) (2 ^ k) := by
    have := Nat.two_pow_pos k; rw [Nat.min_def]; split_ifs <;> omega
  simpa +decide [clampShiftRegCode, execs, exec, set_regs, RAMBinOp.eval, h1, hshl] using hmin

section DesNodeTight

variable {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
  {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)

private theorem ndesNatShift_ok {k : ℕ} (hk : k < w) (o v : ℕ)
    (hc : BlockAt p o ((ndesNatShift (S₀ := S₀) w k).code o)) :
    ∃ g, DetB (spec := spec) w M p o 53
      (NDesPre w (BitCodec.encode v) 0) g
      (NDesPost w enc .nat (min v (2 ^ k)) (BitCodec.encode v) 0)
      (rdNatT v + 5) := by
  simp only [ndesNatShift] at hc
  have hb52 : (rdNat o ++ clampShiftRegCode k).length = 52 := by simp [rdNat_length, clampShiftRegCode]
  obtain ⟨hbR, hbC⟩ := blockAt_app (blockAt_app hc hb52).1 (rdNat_length o)
  obtain ⟨gR, hgR⟩ := (rdAll w spec M p).1 o v hbR
  rw [rdNat_length] at hgR
  have hC : DetB (spec := spec) w M p (o + 48) 4 (fun c => c.data.regs rONE = 1)
      (execs (clampShiftRegCode k)) (fun _ _ => True) 4 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (clampShiftRegCode k) (o + 48)
      hbC).mono' (fun c h1 => clampShiftRegCode_safe hk c h1) (fun _ _ _ _ => trivial) le_rfl
  have hRC := det_seq
    (hgR.mono' (Pre' := NDesPre w (BitCodec.encode v) 0) (fun c hpre => rdPre_of hpre)
      (fun _ _ _ h => h) le_rfl)
    hC (fun _ _ hpre hpost =>
      (hpost.2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hpre.one)
  have hf2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right (by decide) hk
  have hv' : Fits w (min v (2 ^ k)) := fits_mono hf2k (Nat.min_le_right v (2 ^ k))
  have hcapLe : 2 ^ k ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt hf2k
  refine leaf_ok (spec := spec) (enc := enc) (t := .nat) (min v (2 ^ k)) _ 0 (rdNatT v + 4) 52 rN _
    hb52 o _ (hRC.mono' (fun _ h => h) (fun c _ hpre hq => ?_) le_rfl) hc
  obtain ⟨⟨hN, hSB, hM, hRg⟩, -⟩ := hq
  have h1' := (hRg rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.one
  obtain ⟨hNc, hMc, hRgc⟩ := clampShiftRegCode_facts k (gR c) h1'
  exact leafQ_of_rd (w := w) (enc := enc) (t := .nat) (min v (2 ^ k)) _ _ (fun _ _ _ => ⟨rfl, hv'⟩) c _
    ⟨by rw [hNc, hN, Nat.min_assoc, Nat.min_eq_right hcapLe],
     by rw [hRgc rSB (by decide) (by decide) (by decide), hSB],
     by rw [hMc, hM],
     fun i d1 d2 d3 d4 d5 d6 => by rw [hRgc i d4 d1 d5, hRg i d1 d2 d3 d4 d5 d6]⟩

private theorem wrapSumArm_core {t t' : Ty S₀} (A : DesNode w t)
    (rTag : Fin numRegs) (hTag : rTag = rZ ∨ rTag = rONE) (tagVal : ℕ)
    (hTagVal : ∀ c0 : RAMCfg numRegs, c0.data.regs rONE = 1 → c0.data.regs rZ = 0 →
      c0.data.regs rTag = tagVal)
    (o nA tA : ℕ) (bs : List Bool) (a : t.denote) (v' : t'.denote)
    (hPb : BlockAt p o (desSumArmP rTag))
    (hRb : BlockAt p (o + 7 + A.len) desRestoreR)
    (hA : ∃ gA, DetB (spec := spec) w M p (o + 7) A.len (NDesPre w bs nA) gA
      (NDesPost w enc t a bs nA) tA)
    (hRep : ∀ (hb hp : ℕ) (mem : ℕ → ℕ), 0 < hp → hb ≤ hp → mem hp = tagVal →
      Repr w enc (hp + 3) (hp + (3 + nA)) mem t a (mem (hp + 1)) →
      Repr w enc hb (hp + (3 + nA)) mem t' v' hp) :
    ∃ g, DetB (spec := spec) w M p o (7 + (A.len + 2))
      (NDesPre w bs (3 + nA)) g (NDesPost w enc t' v' bs (3 + nA)) (7 + (tA + 2)) := by
  obtain ⟨gA, hgA⟩ := hA
  refine det_point _ _ (fun c0 _ hpre => ?_)
  have hpre0 : NDesPre w ([] ++ bs) (1 + 2 + nA) c0 := by
    simpa [show 1 + 2 + nA = 3 + nA by omega] using hpre
  have hRhp := hpre.Rhp; have hfitH := hpre.fitH; have h1 := hpre.one
  obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rTag hTag c0 h1
  rw [hTagVal c0 h1 hpre.zero] at mP
  have hsafeP : SafeAll w (desSumArmP rTag) c0 := by
    rcases hTag with rfl | rfl <;>
    · simp +decide [desSumArmP, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
      exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
  obtain ⟨gE, hE⟩ := arm_coreQ (spec := spec) (M := M) (p := p) (enc := enc)
    (t := t) (t' := t') a v' [] bs nA A.len tA gA (desSumArmP rTag) 7 1 o c0 c0
    (Q := fun _ => True) rfl hPb
    (hgA.mono' (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    hRb hpre0 hsafeP (by rw [rPR]) (by rw [rPHp])
    (by simp [rPo rSB (by decide) (by decide) (by decide) (by decide)])
    (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh)
    (by rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self])
    (by rw [mP, Function.update_self])
    (fun x hx hout => by
      rw [mP, Function.update_of_ne (by rcases hout with h' | h' <;> omega),
        Function.update_of_ne (by rcases hout with h' | h' <;> omega), Function.update_of_ne hx])
    (fun mem hlow hr hb' hle =>
      hRep hb' (c0.data.regs regHp) mem (by omega) hle
        (by rw [hlow _ (by omega) (by omega), mP, Function.update_of_ne (by omega), Function.update_self]) hr)
    trivial
  exact ⟨gE, hE.mono' (fun _ h => h) (fun _ _ e hq => by subst e; simpa using hq rfl) le_rfl⟩

private theorem wrapInlCap_ok {t u : Ty S₀} (A : DesNode w t)
    (o nA tA : ℕ) (bs : List Bool) (a : t.denote)
    (hc : BlockAt p o ((wrapInlCap u A).code o))
    (hA : BlockAt p (o + 7) (A.code (o + 7)) →
      ∃ gA, DetB (spec := spec) w M p (o + 7) A.len (NDesPre w bs nA) gA
        (NDesPost w enc t a bs nA) tA) :
    ∃ g, DetB (spec := spec) w M p o (wrapInlCap u A).len
      (NDesPre w bs (3 + nA)) g
      (NDesPost w enc (.sum t u) (.inl a) bs (3 + nA)) (7 + (tA + 2)) := by
  simp only [wrapInlCap] at hc ⊢
  obtain ⟨hPb, hrest⟩ := blockAt_app hc (by rfl : (desSumArmP rZ).length = 7)
  obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
  exact wrapSumArm_core (t' := .sum t u) M p A rZ (Or.inl rfl) 0 (fun _ _ hz => hz) o nA tA bs a (.inl a)
    hPb hRb (hA hAc) (fun _ _ _ hpos hle htag hr => ⟨by omega, hle, by omega, htag, Repr_lower_all (by omega) t a _ hr⟩)

private theorem wrapInrCap_ok {t u : Ty S₀} (B : DesNode w u)
    (o nB tB : ℕ) (bs : List Bool) (bv : u.denote)
    (hc : BlockAt p o ((wrapInrCap t B).code o))
    (hB : BlockAt p (o + 7) (B.code (o + 7)) →
      ∃ gB, DetB (spec := spec) w M p (o + 7) B.len (NDesPre w bs nB) gB
        (NDesPost w enc u bv bs nB) tB) :
    ∃ g, DetB (spec := spec) w M p o (wrapInrCap t B).len
      (NDesPre w bs (3 + nB)) g
      (NDesPost w enc (.sum t u) (.inr bv) bs (3 + nB)) (7 + (tB + 2)) := by
  simp only [wrapInrCap] at hc ⊢
  obtain ⟨hPb, hrest⟩ := blockAt_app hc (by rfl : (desSumArmP rONE).length = 7)
  obtain ⟨hBc, hRb⟩ := blockAt_app hrest (B.code_length _)
  exact wrapSumArm_core (t' := .sum t u) M p B rONE (Or.inr rfl) 1 (fun _ h1 _ => h1) o nB tB bs bv (.inr bv)
    hPb hRb (hB hBc) (fun _ _ _ hpos hle htag hr => ⟨by omega, hle, by omega, htag, Repr_lower_all (by omega) u bv _ hr⟩)

private theorem branchBitCap_pre {b : Bool} {bs : List Bool} {n target : ℕ}
    {c0 c1 : RAMCfg numRegs} (hpre : NDesPre w (b :: bs) n c0)
    (r1SB : c1.data.regs rSB = c0.data.regs rSB + 1)
    (m1 : c1.data.mem = c0.data.mem)
    (r1o : ∀ i, ¬ NScratch i → c1.data.regs i = c0.data.regs i) :
    NDesPre w bs n (goto c1 target) := by
  refine ⟨hpre.wpos, (r1o rONE (by decide)).trans hpre.one, (r1o rZ (by decide)).trans hpre.zero,
    (r1o rWR (by decide)).trans hpre.wr, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [goto_data, m1, r1o rC (by decide), r1SB]
    exact (bitsAt_append (xs := [b]) (ys := bs)).mp hpre.bits |>.2
  · simp only [goto_data, r1o rC (by decide), r1SB, r1o rR (by decide)]
    have hsr := hpre.sR; simp only [List.length_cons] at hsr
    have hdv : (c0.data.regs rSB + 1 + bs.length) / w =
        (c0.data.regs rSB + (bs.length + 1)) / w := by congr 1; omega
    omega
  · simp only [goto_data, r1o rR (by decide), r1o regHp (by decide)]; exact hpre.Rhp
  · simp only [goto_data, r1o rC (by decide), r1SB]
    exact fits_mono hpre.fitS (by simp only [List.length_cons]; omega)
  · simp only [goto_data, r1o regHp (by decide)]
    exact fits_mono hpre.fitH (by simp only [List.length_cons]; omega)

private theorem branchBitCap_ok_false {t : Ty S₀} (onFalse onTrue : DesNode w t)
    (o nF tF : ℕ) (bs : List Bool) (v : t.denote)
    (hc : BlockAt p o ((branchBitCap onFalse onTrue).code o))
    (hF : BlockAt p (o + 16 + onTrue.len + 2) (onFalse.code (o + 16 + onTrue.len + 2)) →
      ∃ gF, DetB (spec := spec) w M p (o + 16 + onTrue.len + 2) onFalse.len
        (NDesPre w bs nF) gF (NDesPost w enc t v bs nF) tF) :
    ∃ g, DetB (spec := spec) w M p o (branchBitCap onFalse onTrue).len
      (NDesPre w (false :: bs) nF) g
      (NDesPost w enc t v (false :: bs) nF) ((16 * 1 + 8) + (tF + 2)) := by
  simp only [branchBitCap] at hc ⊢
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, _, hT⟩ := iteC_parts (p := p) hI
  simp only [onTrue.code_length, onFalse.code_length] at hbr hj hT
  obtain ⟨gF, hgF⟩ := hF hT
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨g0, hD0, _, r1N, r1SB, m1, r1o⟩ :=
    tag_read (spec := spec) (M := M) (p := p) (rdAll w) false bs nF o c0 hpc hpre hRd
  obtain ⟨c1, hc1⟩ : ∃ c1, g0 c0 = c1 := ⟨_, rfl⟩
  rw [hc1] at r1N r1SB m1 r1o
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
  have hI2 := det_ite_true (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hgF
    (fun _ _ e => by subst e; simp [condHolds, r1N, h1Z])
    (fun _ _ e => by subst e; exact branchBitCap_pre hpre r1SB m1 r1o)
  refine ⟨_, (det_seq hD0 hI2 (fun _ _ e _ => by rw [e, hc1])).mono' (fun _ h => h)
    (fun _ _ e ⟨_, hpF, sbF, repF, memF, regsF⟩ _ => by
      subst e; subst hc1
      simp only [goto_data, r1o regHp (by decide), r1SB, m1, r1o rR (by decide)] at hpF sbF repF memF
      exact ⟨hpF, by simp only [List.length_cons]; omega, repF, memF,
        fun i hi hh => (regsF i hi hh).trans (r1o i hi)⟩) le_rfl⟩

private theorem branchBitCap_ok_true {t : Ty S₀} (onFalse onTrue : DesNode w t)
    (o nT tT : ℕ) (bs : List Bool) (v : t.denote)
    (hc : BlockAt p o ((branchBitCap onFalse onTrue).code o))
    (hT : BlockAt p (o + 16 + 1) (onTrue.code (o + 16 + 1)) →
      ∃ gT, DetB (spec := spec) w M p (o + 16 + 1) onTrue.len
        (NDesPre w bs nT) gT (NDesPost w enc t v bs nT) tT) :
    ∃ g, DetB (spec := spec) w M p o (branchBitCap onFalse onTrue).len
      (NDesPre w (true :: bs) nT) g
      (NDesPost w enc t v (true :: bs) nT) ((16 * 1 + 8) + (tT + 2)) := by
  simp only [branchBitCap] at hc ⊢
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, _⟩ := iteC_parts (p := p) hI
  simp only [onTrue.code_length, onFalse.code_length] at hbr hj
  obtain ⟨gT, hgT⟩ := hT hE
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨g0, hD0, _, r1N, r1SB, m1, r1o⟩ :=
    tag_read (spec := spec) (M := M) (p := p) (rdAll w) true bs nT o c0 hpc hpre hRd
  obtain ⟨c1, hc1⟩ : ∃ c1, g0 c0 = c1 := ⟨_, rfl⟩
  rw [hc1] at r1N r1SB m1 r1o
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
  have hI2 := det_ite_false (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hgT
    (fun _ _ e => by subst e; simp [condHolds, r1N, h1Z])
    (fun _ _ e => by subst e; exact branchBitCap_pre hpre r1SB m1 r1o)
  refine ⟨_, (det_seq hD0 hI2 (fun _ _ e _ => by rw [e, hc1])).mono' (fun _ h => h)
    (fun _ _ e ⟨_, hpT, sbT, repT, memT, regsT⟩ _ => by
      subst e; subst hc1
      simp only [goto_data, r1o regHp (by decide), r1SB, m1, r1o rR (by decide)] at hpT sbT repT memT
      exact ⟨hpT, by simp only [goto_data, sbT, List.length_cons]; omega, repT, memT,
        fun i hi hh => (regsT i hi hh).trans (r1o i hi)⟩) le_rfl⟩

private theorem smQDes_tight_ok {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    (sq : (SessG ℓ).Domain) (hf : Fits w (BitCodec.encode sq).length) :
    ∃ n t0, n + t0 ≤ 65 * (BitCodec.encode sq).length + 700 ∧
      ∀ o, BlockAt p o ((smQDes ℓ w Pt hw).code o) →
        ∃ g, DetB (spec := spec) w M p o (smQDes ℓ w Pt hw).len
          (NDesPre w (BitCodec.encode sq) n) g
          (NDesPost w (aEnc ℓ Pt) (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc sq)
            (BitCodec.encode sq) n) t0 := by
  let DTr := ndes w (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW
  let DCh := ndes w (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW
  let DDl := ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW
  let DCr := ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial
  rcases sq with (((⟨pt, m, r?⟩ | ⟨pt, m0, m1, r?⟩) | ⟨pt, c⟩) | ⟨pt, c⟩) | pt
  · let v0 : (Ty.prod (S := atomicSig ℓ Pt) .bool (.prod PlainT (.opt BV512))).denote :=
      (partyToBool pt, (m, r?))
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (pt, m, r?)))) : (SessG ℓ).Domain) =
        false :: false :: false :: false :: layEnc (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v0 := by
      rw [smTrPayLay, sLay_layEnc]; change false :: false :: false :: false ::
        (BitCodec.encode pt ++ (BitCodec.encode m ++ BitCodec.encode r?)) = _; rw [encode_party_eq']; rfl
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smTrPayLay ℓ Pt) rfl v0
      (fits_mono (hbs ▸ hf) (by simp only [List.length_cons]; omega))
    have hsc : DTr.alloc v0 + DTr.time v0 ≤ 65 * (layEnc (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v0).length + 378 := by
      have h1 := ndes_tight_cost (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW rfl v0
      have hco : layConst (smTrPayLay ℓ Pt) = 378 := by simp [smTrPayLay, sLay, aFrame, layConst, Frame.size]
      rw [hco] at h1; exact h1
    refine ⟨3 + DTr.alloc v0, 24 + ((24 + ((24 + ((24 + ((7 + (DTr.time v0 + 2)) + 2)) + 2)) + 2)) + 2),
      by rw [hbs]; simp only [List.length_cons]; omega, fun o hc => ?_⟩
    rw [hbs]
    exact branchBitCap_ok_false M p _ _ o _ _ _ _ hc fun h1 =>
      branchBitCap_ok_false M p _ _ _ _ _ _ _ h1 fun h2 =>
        branchBitCap_ok_false M p _ _ _ _ _ _ _ h2 fun h3 =>
          branchBitCap_ok_false M p _ _ _ _ _ _ _ h3 fun h4 =>
            wrapInlCap_ok M p (.ofNDesI DTr) _ _ _ _ _ h4 fun h5 =>
              DTr.ok M p _ v0 (smTrPayLay_layOK' v0) hvf0 h5
  · let v0 : (Ty.prod (S := atomicSig ℓ Pt) .bool (.prod PlainT (.prod PlainT (.opt BV512)))).denote :=
      (partyToBool pt, (m0, (m1, r?)))
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inr (pt, m0, m1, r?)))) : (SessG ℓ).Domain) =
        false :: false :: false :: true :: layEnc (aEnc ℓ Pt) (smChPayLay ℓ Pt) v0 := by
      rw [smChPayLay, sLay_layEnc]; change false :: false :: false :: true ::
        (BitCodec.encode pt ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r?))) = _
      rw [encode_party_eq']; rfl
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smChPayLay ℓ Pt) rfl v0
      (fits_mono (hbs ▸ hf) (by simp only [List.length_cons]; omega))
    have hsc : DCh.alloc v0 + DCh.time v0 ≤ 65 * (layEnc (aEnc ℓ Pt) (smChPayLay ℓ Pt) v0).length + 537 := by
      have h1 := ndes_tight_cost (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW rfl v0
      have hco : layConst (smChPayLay ℓ Pt) = 537 := by simp [smChPayLay, sLay, aFrame, layConst, Frame.size]
      rw [hco] at h1; exact h1
    refine ⟨3 + (3 + DCh.alloc v0),
      24 + ((24 + ((24 + ((24 + ((7 + ((7 + (DCh.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      by rw [hbs]; simp only [List.length_cons]; omega, fun o hc => ?_⟩
    rw [hbs]
    exact branchBitCap_ok_false M p _ _ o _ _ _ _ hc fun h1 =>
      branchBitCap_ok_false M p _ _ _ _ _ _ _ h1 fun h2 =>
        branchBitCap_ok_false M p _ _ _ _ _ _ _ h2 fun h3 =>
          branchBitCap_ok_true M p _ _ _ _ _ _ _ h3 fun h4 =>
            wrapInrCap_ok M p _ _ _ _ _ _ h4 fun h5 =>
              wrapInlCap_ok M p (.ofNDesI DCh) _ _ _ _ _ h5 fun h6 =>
                DCh.ok M p _ v0 (smChPayLay_layOK' v0) hvf0 h6
  · let v0 : (Ty.prod (S := atomicSig ℓ Pt) .bool (B 32)).denote := (partyToBool pt, c)
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (pt, c))) : (SessG ℓ).Domain) =
        false :: false :: true :: layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0 := by
      rw [smDlPayLay, sLay_layEnc]; change false :: false :: true :: (BitCodec.encode pt ++ BitCodec.encode c) = _
      rw [encode_party_eq']; rfl
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smDlPayLay ℓ Pt) rfl v0
      (fits_mono (hbs ▸ hf) (by simp only [List.length_cons]; omega))
    have hsc : DDl.alloc v0 + DDl.time v0 ≤ 65 * (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length + 184 := by
      have h1 := ndes_tight_cost (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl v0
      have hco : layConst (smDlPayLay ℓ Pt) = 184 := by simp [smDlPayLay, sLay, aFrame, layConst, Frame.size]
      rw [hco] at h1; exact h1
    refine ⟨3 + (3 + (3 + DDl.alloc v0)),
      24 + ((24 + ((24 + ((7 + ((7 + ((7 + (DDl.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      by rw [hbs]; simp only [List.length_cons]; omega, fun o hc => ?_⟩
    rw [hbs]
    exact branchBitCap_ok_false M p _ _ o _ _ _ _ hc fun h1 =>
      branchBitCap_ok_false M p _ _ _ _ _ _ _ h1 fun h2 =>
        branchBitCap_ok_true M p _ _ _ _ _ _ _ h2 fun h3 =>
          wrapInrCap_ok M p _ _ _ _ _ _ h3 fun h4 =>
            wrapInrCap_ok M p _ _ _ _ _ _ h4 fun h5 =>
              wrapInlCap_ok M p (.ofNDesI DDl) _ _ _ _ _ h5 fun h6 =>
                DDl.ok M p _ v0 (smDlPayLay_layOK' v0) hvf0 h6
  · let v0 : (Ty.prod (S := atomicSig ℓ Pt) .bool (B 32)).denote := (partyToBool pt, c)
    have hbs : BitCodec.encode (Sum.inl (Sum.inr (pt, c)) : (SessG ℓ).Domain) =
        false :: true :: layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0 := by
      rw [smDlPayLay, sLay_layEnc]; change false :: true :: (BitCodec.encode pt ++ BitCodec.encode c) = _
      rw [encode_party_eq']; rfl
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smDlPayLay ℓ Pt) rfl v0
      (fits_mono (hbs ▸ hf) (by simp only [List.length_cons]; omega))
    have hsc : DDl.alloc v0 + DDl.time v0 ≤ 65 * (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length + 184 := by
      have h1 := ndes_tight_cost (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl v0
      have hco : layConst (smDlPayLay ℓ Pt) = 184 := by simp [smDlPayLay, sLay, aFrame, layConst, Frame.size]
      rw [hco] at h1; exact h1
    refine ⟨3 + (3 + (3 + (3 + DDl.alloc v0))),
      24 + ((24 + ((7 + ((7 + ((7 + ((7 + (DDl.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      by rw [hbs]; simp only [List.length_cons]; omega, fun o hc => ?_⟩
    rw [hbs]
    exact branchBitCap_ok_false M p _ _ o _ _ _ _ hc fun h1 =>
      branchBitCap_ok_true M p _ _ _ _ _ _ _ h1 fun h2 =>
        wrapInrCap_ok M p _ _ _ _ _ _ h2 fun h3 =>
          wrapInrCap_ok M p _ _ _ _ _ _ h3 fun h4 =>
            wrapInrCap_ok M p _ _ _ _ _ _ h4 fun h5 =>
              wrapInlCap_ok M p (.ofNDesI DDl) _ _ _ _ _ h5 fun h6 =>
                DDl.ok M p _ v0 (smDlPayLay_layOK' v0) hvf0 h6
  · let v0 : Bool := partyToBool pt
    have hbs : BitCodec.encode (Sum.inr pt : (SessG ℓ).Domain) =
        true :: layEnc (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) v0 := by
      rw [boolLayA_layEnc]; change true :: BitCodec.encode pt = _; rw [encode_party_eq']
    have hsc : DCr.alloc v0 + DCr.time v0 ≤ 65 * (layEnc (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) v0).length + 25 :=
      ndes_tight_cost (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl v0
    refine ⟨3 + (3 + (3 + (3 + DCr.alloc v0))),
      24 + ((7 + ((7 + ((7 + ((7 + (DCr.time v0 + 2)) + 2)) + 2)) + 2)) + 2),
      by rw [hbs]; simp only [List.length_cons]; omega, fun o hc => ?_⟩
    rw [hbs]
    exact branchBitCap_ok_true M p _ _ o _ _ _ _ hc fun h1 =>
      wrapInrCap_ok M p _ _ _ _ _ _ h1 fun h2 =>
        wrapInrCap_ok M p _ _ _ _ _ _ h2 fun h3 =>
          wrapInrCap_ok M p _ _ _ _ _ _ h3 fun h4 =>
            wrapInrCap_ok M p (.ofNDesI DCr) _ _ _ _ _ h4 fun h5 =>
              DCr.ok M p _ v0 (boolLayA_layOK v0) trivial h5

private theorem desProdNode_ok' {t u : Ty S₀} (A : DesNode w t) (B : DesNode w u)
    (o n1 n2 t1 t2 : ℕ) (bs1 bs2 : List Bool) (v1 : t.denote) (v2 : u.denote)
    (hc : BlockAt p o ((desProdNode A B).code o))
    (hA : BlockAt p (o + 6) (A.code (o + 6)) →
      ∃ gA, DetB (spec := spec) w M p (o + 6) A.len (NDesPre w bs1 n1) gA
        (NDesPost w enc t v1 bs1 n1) t1)
    (hB : BlockAt p (o + 6 + A.len + 1) (B.code (o + 6 + A.len + 1)) →
      ∃ gB, DetB (spec := spec) w M p (o + 6 + A.len + 1) B.len (NDesPre w bs2 n2) gB
        (NDesPost w enc u v2 bs2 n2) t2) :
    ∃ g, DetB (spec := spec) w M p o (desProdNode A B).len
      (NDesPre w (bs1 ++ bs2) (3 + n1 + n2)) g
      (NDesPost w enc (.prod t u) (v1, v2) (bs1 ++ bs2) (3 + n1 + n2))
      (6 + (t1 + (1 + (t2 + 2)))) := by
  simp only [desProdNode] at hc ⊢
  obtain ⟨hP1, hrest⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
  obtain ⟨hAc, hrest⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨hP2, hrest⟩ := blockAt_app hrest (by rfl : desProdP2.length = 1)
  obtain ⟨hBc, hP3⟩ := blockAt_app hrest (B.code_length _)
  obtain ⟨gA, hgA⟩ := hA hAc; obtain ⟨gB, hgB⟩ := hB hBc
  exact prod_core (spec := spec) v1 v2 bs1 bs2 n1 n2 A.len B.len t1 t2 o gA gB hgA hgB hP1 hP2 hP3

private theorem desNode_desFOKN' {t : Ty S₀} (D : DesNode w t) (hw : 0 < w)
    (o hb : ℕ) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : ℕ → ℕ)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v →
      ∃ n t0, n + t0 + bs.length + w + 16 ≤ tD bs.length ∧
        (BlockAt p (o + 8) (D.code (o + 8)) →
          ∃ gD, DetB (spec := spec) w M p (o + 8) D.len
            (NDesPre w bs n) gD (NDesPost w enc t v bs n) t0))
    (hc : BlockAt p o (nwP w inp off ++ (D.code (o + 8) ++ [.load dstR rR]))) :
    DesFOKN (spec := spec) w M enc p o (8 + D.len + 1) hb inp off inLen dstR Keep t tD In := by
  intro pre bs v hv
  obtain ⟨n, t0, hbd, hDok⟩ := hIn bs v hv
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w inp off)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest (D.code_length (o + 8))
  rw [show o + 8 + D.len = o + (8 + D.len) by omega] at hbL
  obtain ⟨gD, hD⟩ := hDok hbD
  have hplen := fun xs => packBits_length hw xs
  let Pre := DesFPreN w hb inp off inLen (tD bs.length) pre bs
  have hP : DetB (spec := spec) w M p o 8 Pre (execs (nwP w inp off)) (fun _ _ => True) 8 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w inp off) o hbP).mono'
      (fun c h => by
        obtain ⟨hoff, -, -, hin, -, -, hfit⟩ := h
        rw [hplen, List.length_append] at hin
        have := div_le_wordsFor (w := w) (pre.length + bs.length)
        have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
        exact nwP_safe hw hr c (fits_mono hfit (by rw [hoff]; omega)) (fits_mono hfit (by omega)))
      (fun _ _ _ _ => trivial) le_rfl
  have hL : DetB (spec := spec) w M p (o + (8 + D.len)) 1 (fun _ => True)
      (execs [.load dstR rR]) (fun _ _ => True) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.load dstR rR] _ hbL).mono'
      (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
  have h1 := det_seq hP hD (fun c _ hpre _ => by
    obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ := nwP_facts (w := w) hr c
    obtain ⟨hoff, -, hW, hin, -, -, hfit⟩ := hpre
    rw [hplen, List.length_append] at hin
    have := div_le_wordsFor (w := w) (pre.length + bs.length)
    have := div_split hw pre.length bs.length
    have := Nat.mod_lt pre.length hw
    have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
    rw [hoff] at rC1 rSB1
    refine ⟨hw, rONE1, rZ1, rWR1, ?_, by rw [rC1, rSB1, rR1]; omega, by rw [rR1, rHp1]; omega,
      by rw [rC1, rSB1]; exact fits_mono hfit (by omega),
      by rw [rHp1]; exact fits_mono hfit (by omega)⟩
    rw [m1, rC1, rSB1]; exact bitsAt_norm hw (bitsAt_of_packBits_append hw hW))
  have h2 := det_seq h1 hL (fun _ _ _ _ => trivial)
  have hNQ := noQ_of_block hc ((qfree_nwP w inp off).append ((D.qfree (o + 8)).append (qfree_lit rfl)))
  rw [show (nwP w inp off ++ (D.code (o + 8) ++ [RAMInstr.load dstR rR])).length = 8 + D.len + 1 by
    simp [nwP_length, D.code_length]; omega] at hNQ
  refine ⟨_, h2.mono (fun _ h => h) ?_ (by omega)⟩
  rintro c _ ⟨hpc, hpre⟩ ⟨hpc', rfl, ⟨⟨_, hHp, _, hRep, hMem, hRegs⟩, _⟩⟩
  have hq := DetB.queries h2 hNQ hpc hpre
  obtain ⟨m1, -, -, -, -, -, rR1, rHp1, r1o⟩ := nwP_facts (w := w) hr c
  obtain ⟨mL, rLd, rLo⟩ := load_facts dstR (gD (execs (nwP w inp off) c))
  obtain ⟨-, -, -, -, -, hbhp, -⟩ := hpre
  have hRR : (gD (execs (nwP w inp off) c)).data.regs rR = c.data.regs regHp + 1 := by
    rw [hRegs rR (by decide) (by decide), rR1]
  have hHp' : (execs [.load dstR rR] (gD (execs (nwP w inp off) c))).data.regs regHp =
      c.data.regs regHp + 2 + n := by rw [rLo regHp (Ne.symm hdH), hHp, rHp1]
  refine ⟨hpc', ?_, (by rw [hHp']; omega), (by rw [hHp']; omega),
    (fun a ha => by rw [mL, hMem a (by rw [rR1]; omega) (Or.inl (by rw [rHp1]; omega)), m1]),
    hq, fun i hi => ?_⟩
  · rw [hHp', mL, rLd, hRR]
    have := hRep hb (by rw [rHp1]; omega); rwa [rHp1, rR1] at this
  · obtain ⟨hs, hh, h1', hz, hwr, hcc, hrr, hd⟩ := hKeep i hi
    obtain ⟨-, ht, -, -, -, hsb⟩ := nscr_ne hs
    rw [rLo i hd, hRegs i hs hh, r1o i hwr ht hcc hsb h1' hz hrr hh]

private theorem bhQueryNode_tight_ok {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    (t : (BhG S ℓ).Domain) (hf : Fits w ((bhGame S ℓ).encQ t).length) :
    ∃ n t0, n + t0 ≤ 65 * ((bhGame S ℓ).encQ t).length + 2099 ∧
      ∀ o, BlockAt p o ((bhQueryNode S ℓ w Pt hw4).code o) →
        ∃ g, DetB (spec := spec) w M p o (bhQueryNode S ℓ w Pt hw4).len
          (NDesPre w ((bhGame S ℓ).encQ t) n) g
          (NDesPost w (aEnc ℓ Pt) (e2eTargetGameCodecSat S ℓ Pt w).Q
            ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) ((bhGame S ℓ).encQ t) n) t0 := by
  have hw0 : 0 < w := by omega
  let DKi := ndes w (aEnc ℓ Pt) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) (kiOrCtlLayA_layW S hw4)
  have hKiArm : ∀ (t0 : (BhG S ℓ).Domain)
      (v0 : (Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)).denote),
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t0 = .inl v0 →
      (bhGame S ℓ).encQ t0 = false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0 →
      LayOK (aEnc ℓ Pt) (kiOrCtlLayA S) v0 →
      Fits w ((bhGame S ℓ).encQ t0).length →
      ∃ n t1, n + t1 ≤ 65 * ((bhGame S ℓ).encQ t0).length + 2099 ∧
        ∀ o, BlockAt p o ((bhQueryNode S ℓ w Pt hw4).code o) →
          ∃ g, DetB (spec := spec) w M p o (bhQueryNode S ℓ w Pt hw4).len
            (NDesPre w ((bhGame S ℓ).encQ t0) n) g
            (NDesPost w (aEnc ℓ Pt) (e2eTargetGameCodecSat S ℓ Pt w).Q
              ((e2eTargetGameCodecSat S ℓ Pt w).qenc t0) ((bhGame S ℓ).encQ t0) n) t1 := by
    intro t0 v0 hqv hbs hl0 hf0'
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (kiOrCtlLayA S) (kiOrCtlLayA_noNatList S) v0
      (fits_mono (hbs ▸ hf0') (by simp only [List.length_cons]; omega))
    have hsc : DKi.alloc v0 + DKi.time v0 ≤
        65 * (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length + 2061 := by
      have h1 := ndes_tight_cost (aEnc ℓ Pt) hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4)
        (kiOrCtlLayA_noList S) v0
      rw [kiOrCtlLayA_layConst] at h1; exact h1
    refine ⟨3 + DKi.alloc v0, 24 + ((7 + (DKi.time v0 + 2)) + 2),
      by rw [hbs]; simp only [List.length_cons]; omega, fun o hc => ?_⟩
    rw [hqv, hbs]
    exact branchBitCap_ok_false M p _ _ o _ _ _ _ hc fun h1 =>
      wrapInlCap_ok M p (.ofNDesI DKi) _ _ _ _ _ h1 fun h2 => DKi.ok M p _ v0 hl0 hvf0 h2
  rcases t with (kq | cq) | ⟨i, sq⟩
  · exact hKiArm _ (.inl (keyIndQenc kq)) rfl
      (by rw [kiOrCtlLayA, layEnc_sum_inl, keyIndQLayA_layEnc]; rfl)
      (by rw [kiOrCtlLayA]; unfold LayOK; exact keyIndQLayA_layOK (ℓ := ℓ) (Pt := Pt) S kq) hf
  · cases cq with
    | startDR sid =>
      exact hKiArm _ (.inr (sidV sid)) rfl
        (by rw [kiOrCtlLayA, layEnc_sum_inr, sidLayA_layEnc]; rfl)
        (by rw [kiOrCtlLayA]; unfold LayOK; exact sidLayA_layOK (ℓ := ℓ) (Pt := Pt) S (sidV sid)) hf
  · have hbs : (bhGame S ℓ).encQ (.inr ⟨i, sq⟩) = true :: (BitCodec.encode i ++ BitCodec.encode sq) := rfl
    have hfsq : Fits w (BitCodec.encode sq).length :=
      fits_mono (hbs ▸ hf) (by simp only [List.length_cons, List.length_append]; omega)
    obtain ⟨n2, t2, hsc2, hok2⟩ := smQDes_tight_ok (Pt := Pt) (spec := spec) M p hw0 sq hfsq
    refine ⟨3 + (3 + 0 + n2), 24 + ((7 + ((6 + ((rdNatT i + 5) + (1 + (t2 + 2)))) + 2)) + 2),
      by rw [hbs]; simp only [rdNatT, List.length_cons, List.length_append]; omega, fun o hc => ?_⟩
    rw [hbs]
    exact branchBitCap_ok_true M p _ _ o _ _ _ _ hc fun h1 =>
      wrapInrCap_ok M p _ _ _ _ _ _ h1 fun h2 =>
        desProdNode_ok' M p (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)
          _ 0 n2 (rdNatT i + 5) t2 (BitCodec.encode i) (BitCodec.encode sq)
          (min i (2 ^ (w - 2))) (smQenc sq) h2
          (fun hcA => ndesNatShift_ok (enc := aEnc ℓ Pt) M p (by omega) _ i hcA)
          (fun hcB => hok2 _ hcB)

end DesNodeTight

private theorem smQDes_len' (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w) :
    (smQDes ℓ w Pt hw).len = 717 := by
  have h1 : (ndes w (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW).len = 127 := by
    rw [ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW rfl]
    simp [smTrPayLay, sLay, aFrame, layDesLenN, cpFrameLen]
  have h2 : (ndes w (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW).len = 169 := by
    rw [ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW rfl]
    simp [smChPayLay, sLay, aFrame, layDesLenN, cpFrameLen]
  have h3 : (ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW).len = 103 := by
    rw [ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl]
    simp [smDlPayLay, sLay, aFrame, layDesLenN, cpFrameLen]
  have h4 : (ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial).len = 17 := rfl
  simp only [smQDes, branchBitCap, wrapInlCap, wrapInrCap, DesNode.ofNDesI, h1, h2, h3, h4]

private theorem bhQueryNode_len_eq' (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) :
    4 + (8 + (bhQueryNode S ℓ w Pt hw4).len + 1) = bhQueryDesLen := by
  have hw0 : 0 < w := by omega
  have hkiL : (ndes w (@sEnc (atomicSig ℓ Pt) _) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S)
      (kiOrCtlLayA_layW S hw4)).len = 8206 := by
    rw [ndes_len_eq_layDesLenN _ hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4) (kiOrCtlLayA_noList S),
      kiOrCtlLayA_desLenN]
  have hsm := smQDes_len' ℓ w Pt hw0
  simp [bhQueryNode, branchBitCap, wrapInlCap, wrapInrCap, desProdNode, ndesNatShift,
    DesNode.ofNDesI, hkiL, hsm, bhQueryDesLen]

/-- **`Phase.DesOK` for the existing `bhQueryDesCode` at `bhQueryTightTD w |bs| = 68 * |bs| + w + 2200`.** -/
theorem bhQueryDes_desOK_tight {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : ℕ) (In : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop)
    (hIn : ∀ bs q, In bs q → ∃ t : (BhG S ℓ).Domain,
      bs = (bhGame S ℓ).encQ t ∧
      q = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
      Fits w bs.length ∧
      bhQueryTightTD w bs.length ≤ T)
    (hc : BlockAt p o (bhQueryDesCode S ℓ w Pt hw4 o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o bhQueryDesLen HB T
      (e2eTargetGameCodecSat S ℓ Pt w).Q In := by
  have hw0 : 0 < w := by omega
  obtain ⟨hpro, hnw⟩ := blockAt_app hc desPrologueN_length
  let innerTD : ℕ → ℕ := fun n => 66 * n + w + 2115
  have hinner := desNode_desFOKN' (spec := spec) M p (bhQueryNode S ℓ w Pt hw4) hw0 (o + 4) HB
    regC rZ regT regX (· = regSt) innerTD In nwRegs_regC_rZ regX_ne_regHp keep_regSt
    (fun bs q h => by
      obtain ⟨t, rfl, rfl, hfit, _⟩ := hIn bs q h
      obtain ⟨n0, t0, hsc, hok⟩ := bhQueryNode_tight_ok (S := S) (ℓ := ℓ) (Pt := Pt) (spec := spec) M p hw4 t hfit
      exact ⟨n0, t0, by dsimp only [innerTD]; omega, fun hcB => hok (o + 4 + 8) hcB⟩) hnw
  have hd := DesFOKN.toDesOK hpro hinner rfl fun bs q hq =>
    le_trans (by dsimp only [innerTD, bhQueryTightTD]; omega) (hIn bs q hq).choose_spec.2.2.2
  exact @Eq.ndrec ℕ (4 + (8 + (bhQueryNode S ℓ w Pt hw4).len + 1))
    (fun L => DesOK (spec := spec) w M (aEnc ℓ Pt) p o L HB T
      (e2eTargetGameCodecSat S ℓ Pt w).Q In)
    hd bhQueryDesLen (bhQueryNode_len_eq' S ℓ w Pt hw4)

private theorem nav_app_leA (π s : List Bool) :
    (navCode (π ++ s)).length ≤ 2 * π.length + 2 * s.length + 1 := by
  simpa [Nat.mul_add, Nat.add_assoc] using navCode_length_le (π ++ s)

/-- Tight `48 * |bits| + 1200` step bound on `bhRespPairSer` for every `SMQuery` `t = .inr ⟨i, sq⟩`. -/
theorem bhRespPairSer_time_tight48_sm (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    {π : List Bool} (hπ : π.length ≤ 1) (i : ℕ) (sq : (SessG ℓ).Domain)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) :
    (bhRespPairSer S ℓ w Pt π).time ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩), r) ≤
      48 * (@BitCodec.encode ((BhG S ℓ).Range (Sum.inr ⟨i, sq⟩))
        (OracleRangeCodec.codec (G := BhG S ℓ) (Sum.inr ⟨i, sq⟩))
        ((e2eTargetGameCodecSat S ℓ Pt w).rdec (Sum.inr ⟨i, sq⟩) r)).length + 1200 := by
  rw [← bhRespPairSer_bits S ℓ w Pt π (.inr ⟨i, sq⟩) r]
  have hn0 := navCode_length_le π
  have hn_f := nav_app_leA π [false]
  have hn_t := nav_app_leA π [true]
  have hn_ftt : (navCode (π ++ [false] ++ [true] ++ [true])).length ≤ 2 * π.length + 7 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true]
  have hn_fttt : (navCode (π ++ [false] ++ [true] ++ [true] ++ [true])).length ≤ 2 * π.length + 9 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true, true]
  have hn_ftttt : (navCode (π ++ [false] ++ [true] ++ [true] ++ [true] ++ [true])).length ≤ 2 * π.length + 11 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true, true, true]
  have hn_fttttt : (navCode (π ++ [false] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).length ≤
      2 * π.length + 13 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true, true, true, true]
  dsimp only [List.length_cons, List.length_nil] at hn_f hn_t
  rcases r with _ | ⟨w?, rr?, st?⟩
  · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
      NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
      NSerS.ofNSerI, nserConst, SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInr,
      getInl, getInr]
    simp only [List.length_singleton]; omega
  · have hB32 : let πs := π ++ [true] ++ [true] ++ [false]
        (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial πs).time w? ≤
        48 * ((noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial πs).bits w?).length + 60 := by
      intro πs
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial πs w?
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) (B 32)) = 48 := rfl
      have hc1 : (navCode πs).length ≤ 9 := by
        simpa [πs, List.append_assoc] using le_trans (nav_app_leA π [true, true, false]) (by simp; omega)
      have hc2 : (navCode (πs ++ [false])).length ≤ 11 := by
        simpa [πs, List.append_assoc] using le_trans (nav_app_leA π [true, true, false, false]) (by simp; omega)
      rw [hsl] at ha; simp only [noTblConst] at ha; omega
    have hRR : let πs := π ++ [true] ++ [true] ++ [true] ++ [false]
        (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
          (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs).time rr? ≤
        48 * ((noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
          (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs).bits rr?).length +
        450 := by
      intro πs
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs rr?
      have hsl : noTblBitSlope (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) = 48 := by simp [noTblBitSlope]
      have hπs : πs.length ≤ 5 := by simp [πs]; omega
      have c0 := navCode_length_le πs
      have c1 := navCode_length_le (πs ++ [false])
      have c6 := navCode_length_le (πs ++ [false] ++ [true] ++ [false])
      have c7 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [false])
      have c8 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [true])
      have c9 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [true] ++ [false])
      simp only [List.length_append, List.length_singleton] at c1 c6 c7 c8 c9
      rw [hsl] at ha; simp only [noTblConst] at ha; omega
    rcases sq with (((_ | _) | _) | _) | _
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr] at hB32 ⊢; omega
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr] at hB32 ⊢; omega
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr] at hRR ⊢; omega
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr] at hRR ⊢; omega
    · let πs := π ++ [true] ++ [true] ++ [true] ++ [true]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt ReductionDsl.GhostStT) trivial πs st?
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) ReductionDsl.GhostStT) = 48 := rfl
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) ReductionDsl.GhostStT) πs ≤ 80 := by
        have hπs : πs.length ≤ 5 := by simp [πs]; omega
        have c0 := navCode_length_le πs
        have c1 := navCode_length_le (πs ++ [false])
        simp only [List.length_append, List.length_singleton] at c1
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr, πs] at ha hco ⊢; omega

/-- Tight `SessG ℓ` `XQ` bound (`98 * qlen + 382 * capS + 10 * w + 2000`). -/
theorem prefixLiftQueryCode_XQ_sess_tight_le (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (gS : E2ESessionTag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inr (.inr gS)))).denote) :
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inr (.inr gS))) x ≤
      98 * (BitCodec.encode (⟨.inl (.inr (.inr gS)), x⟩ :
          Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
            ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length +
        382 * capS + 10 * w + 2000 := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  change (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inr (.inr gS))) x ≤
    98 * (BitCodec.encode (Bij.toQ (.inl (.inr (.inr gS))) x)).length + 382 * capS + 10 * w + 2000
  have ht := e2eSessChalSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS x
  have hb : ((e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS).bits x).length =
      (BitCodec.encode (Bij.toQ (.inl (.inr (.inr gS))) x)).length :=
    congrArg List.length (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS x)
  rw [hb] at ht
  have hkB32 : layK (sLay ℓ Pt (.opt (B 32)) (adm_noTbl _ rfl)) ≤ 185 :=
    le_trans (layK_sLay_le ℓ Pt _ _) (by dsimp only [B, layKB]; decide)
  have hkRR : layK (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) ≤ 346 :=
    le_trans (layK_sLay_le ℓ Pt _ _) (by dsimp only [recvResultT, PlainT, layKB]; decide)
  have hmB32 := Nat.mul_le_mul_right (capS + 1) (Nat.add_le_add_right hkB32 1)
  have hmRR := Nat.mul_le_mul_right (capS + 1) (Nat.add_le_add_right hkRR 1)
  cases gS <;>
  · simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI, ndesTD, rrGuardTime, optBaseTailTD]
    dsimp only [Bij] at ht hmB32 hmRR ⊢; omega

private theorem prefixLiftQueryCode_XQ_hkdf96_le (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .hkdfDerive96))))).isSome = true)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩))).denote) :
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag :=
      .inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩)
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g0 x ≤
      98 * (BitCodec.encode (⟨g0, x⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
          ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length +
        10 * w + 800000 := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
    .inr (.inr (.inr (.inr .hkdfDerive96)))
  change (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inl ⟨o0, ho⟩)) x ≤
    98 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x)).length + 10 * w + 800000
  have hnh : Inst2.isNonHmacE2EOp o0 = true := rfl
  have hpowF : isPow8E2EOp o0 = false := rfl
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eSessionTargetIfaceR ℓ Pt w hw0)
    (e2eSessionWireBijR ℓ Pt w hw0) w o0 ho hnh x)
  have ht := pqxdhOpDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .hkdfDerive96 x
  dsimp only [e2eOpSer, NSerS.ofNSerI, o0] at hb
  rw [hb, show (e2eWireBij ℓ Pt (SessG ℓ) MP (e2eSessionTargetIfaceR ℓ Pt w hw0)
      (e2eSessionWireBijR ℓ Pt w hw0)).toQ (.inl (.inl ⟨o0, ho⟩)) x = Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x
    from rfl] at ht
  have hk : layK (sLay ℓ Pt (drKeyT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) ≤ 465 :=
    le_trans (layK_sLay_le ℓ Pt _ _) (by dsimp only [drKeyT, PB, layKB]; decide)
  have hmul := Nat.mul_le_mul_right 1025 (Nat.add_le_add_right hk 1)
  simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte,
    e2eOpGuardCap, e2eOpRawExt, e2eOpSer, NSerS.ofNSerI]
  unfold ndesTD
  dsimp only [Bij, o0, e2eIface, liftIface, Iface.addRest, withOpQ, Sum.elim, Option.get,
    modelRawTbl, e2eRawTbl, pqxdhRawEntry, AtomicPqxdhOp.cod] at ht hk hmul ⊢
  omega

end TightCodecBounds

/-! ## §3. Unconditional `exactX ≤ dynX` & Phase `dynX` Bounds -/

section PhaseDynX

private def prefixSiteD (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] (w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS) :
    SiteD (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) :=
  SiteD.ofSize 1600 1600 (compSz ℓ Pt w) (fun _ _ => 6) (fun g x => qcs.qc.XQ g x + 6)

private theorem prefix_exactX_le_dynX {ℓ : ℕ} (qep w n : ℕ)
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)) Γ t)
    (hU : QueriesIn e2eActiveTag cm) (ρ : Env Γ) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    exactX qcs.A (compFullEMFInst ℓ Pt w hWin)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc) cm ρ ≤
    dynX qcs.A (prefixSiteD ℓ Pt w MP (hwPos hWin) qcs) cm ρ := by
  intro qcs
  refine exactX_le_dynX_size_on qcs.A (compFullEMFInst ℓ Pt w hWin)
    (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc)
    (prefixLiftAnsPred_active_finite (capM := 9 * ℓ + 2 ^ 23) (capS := sessionIOBound ℓ qep n)
      hLaw MP (hwPos hWin))
    (compFullEMFInst_opTableOKSize ℓ Pt w hWin) (fun _ _ => 6) (fun g x => qcs.qc.XQ g x + 6)
    (fun _ _ => True) (fun _ _ _ => exprCalls_true_all _ _)
    (fun s' _ e ρ' _ => by
      change (prefixSampCode ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') + 6 ≤ 6
      have h0 : (prefixSampCode ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') = 0 := by
        dsimp only [prefixSampCode, atomicSampCodeR]
        exact unifSampCodeR_XS (atomicBaseRand ℓ Pt w (hwPos hWin)) rfl s' (e.eval ρ')
      rw [h0])
    (fun _ _ _ _ _ => le_rfl) cm hU ρ (sitesOK_true_all qcs.A cm ρ)

section LiftDynX

variable {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
  (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))

private theorem dynX_liftE_eq_zero_of_opFree {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) (h : OpFreeExpr e = true) :
    dynX A W (liftE I E tbl stbl e) ρ = 0 := by
  rw [liftE_of_qFree I E tbl stbl e (qFree_of_opFree tbl e h)]
  exact exprWork_eq_zero_of_opFree W.f e ρ h

private theorem dynX_liftC_bind_ret_opFree {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) (he : OpFreeExpr e = true) :
    dynX A W (liftC I E tbl stbl (.bind (.ret e) k)) ρ ≤
      dynX A W (liftC I E tbl stbl k) (.cons (e.eval ρ) ρ) := by
  dsimp only [liftC]; rw [liftE_of_qFree I E tbl stbl e (qFree_of_opFree tbl e he)]
  simp only [dynX, exprWork_eq_zero_of_opFree W.f e ρ he, Nat.zero_add]
  refine csSup_le' ?_; rintro _ ⟨_, hx, rfl⟩; cases mem_gsupp_pure hx; exact le_rfl

private theorem dynX_liftC_bind_tail_opFree {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O I Γ a) (e' : Expr O (a :: Γ) b) (ρ : Env Γ) (he' : OpFreeExpr e' = true) :
    dynX A W (liftC I E tbl stbl (.bind c (.ret e'))) ρ =
      dynX A W (liftC I E tbl stbl c) ρ := by
  dsimp only [liftC]; rw [liftE_of_qFree I E tbl stbl e' (qFree_of_opFree tbl e' he')]
  simp only [dynX]
  have hsup : sSup ((fun x => exprWork W.f e' (.cons x ρ)) ''
      gsupp _ A (wireEval (liftC I E tbl stbl c) ρ)) = 0 :=
    Nat.eq_zero_of_le_zero (csSup_le' fun _ ⟨x, _, h⟩ => h ▸ (exprWork_eq_zero_of_opFree W.f e' (.cons x ρ) he').le)
  rw [hsup, Nat.add_zero]

private theorem dynX_liftC_caseSum_opFree {Γ : List (Ty S₀)} {a b c : Ty S₀}
    (e : Expr O Γ (.sum a b)) (l : Comp O I (a :: Γ) c) (r : Comp O I (b :: Γ) c) (ρ : Env Γ)
    (he : OpFreeExpr e = true) :
    dynX A W (liftC I E tbl stbl (.caseSum e l r)) ρ =
      Sum.elim (fun x => dynX A W (liftC I E tbl stbl l) (.cons x ρ))
        (fun y => dynX A W (liftC I E tbl stbl r) (.cons y ρ)) (e.eval ρ) := by
  dsimp only [liftC]; rw [ite_eq_left (qFree_of_opFree tbl e he)]
  simp only [dynX, exprWork_eq_zero_of_opFree W.f e ρ he, Nat.zero_add]

private theorem dynX_liftC_ret_le_of_opFree {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) {B : ℕ} (h : OpFreeExpr e = true) :
    dynX A W (liftC I E tbl stbl (.ret e)) ρ ≤ B := by
  dsimp only [liftC]; rw [dynX_liftE_eq_zero_of_opFree I E tbl stbl A W e ρ h]; exact Nat.zero_le B

private theorem dynX_liftC_ret_le_of_qFree {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) {B : ℕ} (hq : qFree tbl e = true) (hw : exprWork W.f e ρ ≤ B) :
    dynX A W (liftC I E tbl stbl (.ret e)) ρ ≤ B := by
  dsimp only [liftC]; rw [liftE_of_qFree I E tbl stbl e hq]; exact hw

private theorem dynX_liftC_bind_tail_le_opFree {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c : Comp O I Γ a) (e' : Expr O (a :: Γ) b) (ρ : Env Γ) {B : ℕ}
    (he' : OpFreeExpr e' = true) (hc : dynX A W (liftC I E tbl stbl c) ρ ≤ B) :
    dynX A W (liftC I E tbl stbl (.bind c (.ret e'))) ρ ≤ B := by
  rwa [dynX_liftC_bind_tail_opFree I E tbl stbl A W c e' ρ he']

private theorem dynX_liftC_caseSum_le_inl {Γ : List (Ty S₀)} {a b c : Ty S₀}
    (e : Expr O Γ (.sum a b)) (l : Comp O I (a :: Γ) c) (r : Comp O I (b :: Γ) c) (ρ : Env Γ)
    {x : a.denote} {B : ℕ} (he : OpFreeExpr e = true) (hev : e.eval ρ = .inl x)
    (hl : dynX A W (liftC I E tbl stbl l) (.cons x ρ) ≤ B) :
    dynX A W (liftC I E tbl stbl (.caseSum e l r)) ρ ≤ B := by
  rw [dynX_liftC_caseSum_opFree I E tbl stbl A W e l r ρ he, hev]; exact hl

private theorem dynX_liftC_caseSum_le_inr {Γ : List (Ty S₀)} {a b c : Ty S₀}
    (e : Expr O Γ (.sum a b)) (l : Comp O I (a :: Γ) c) (r : Comp O I (b :: Γ) c) (ρ : Env Γ)
    {y : b.denote} {B : ℕ} (he : OpFreeExpr e = true) (hev : e.eval ρ = .inr y)
    (hr : dynX A W (liftC I E tbl stbl r) (.cons y ρ) ≤ B) :
    dynX A W (liftC I E tbl stbl (.caseSum e l r)) ρ ≤ B := by
  rw [dynX_liftC_caseSum_opFree I E tbl stbl A W e l r ρ he, hev]; exact hr

private def ZeroLift {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) : Prop :=
  wireEval (liftE I E tbl stbl e) ρ = pure (e.eval ρ) ∧
  dynX A W (liftE I E tbl stbl e) ρ = 0 ∧
  exprWork W.f e ρ = 0

private theorem dynX_bind_pure_zero {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I)
    {Γ : List (Ty S₀)} {a b : Ty S₀} (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b)
    (ρ : Env Γ) {x : a.denote}
    (hw : wireEval c ρ = pure x) (hc : dynX A W c ρ = 0) (hk : dynX A W k (.cons x ρ) = 0) :
    dynX A W (.bind c k) ρ = 0 := by
  simp only [dynX, hc, hw, Nat.zero_add]
  exact Nat.eq_zero_of_le_zero (csSup_le' fun _ ⟨_, hy, h⟩ => by cases mem_gsupp_pure hy; exact h ▸ hk.le)

private theorem zeroLift_opFree {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ)
    (h : OpFreeExpr e = true) : ZeroLift I E tbl stbl A W e ρ := by
  have hw := exprWork_eq_zero_of_opFree W.f e ρ h
  have hl := liftE_of_qFree I E tbl stbl e (qFree_of_opFree tbl e h)
  exact ⟨by rw [hl]; rfl, by rw [hl]; exact hw, hw⟩

private theorem guardQ_zeroLift {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
    (c : Comp O (withOpQ I E tbl stbl) Γ t) (ρ : Env Γ) (hw : exprWork W.f e ρ = 0)
    (hc : wireEval c ρ = pure (e.eval ρ) ∧ dynX A W c ρ = 0) :
    wireEval (guardQ tbl e c) ρ = pure (e.eval ρ) ∧ dynX A W (guardQ tbl e c) ρ = 0 ∧ exprWork W.f e ρ = 0 := by
  dsimp only [guardQ]; split_ifs
  · exact ⟨rfl, hw, hw⟩
  · exact ⟨hc.1, hc.2, hw⟩

private theorem zeroLift_letE {Γ : List (Ty S₀)} {a b : Ty S₀} (x : Expr O Γ a) (k : Expr O (a :: Γ) b)
    (ρ : Env Γ) (hx : ZeroLift I E tbl stbl A W x ρ)
    (hk : ZeroLift I E tbl stbl A W k (.cons (x.eval ρ) ρ)) :
    ZeroLift I E tbl stbl A W (.letE x k) ρ :=
  guardQ_zeroLift I E tbl stbl A W _ _ ρ (by simp only [exprWork, hx.2.2, hk.2.2])
    ⟨by simp only [wireEval, hx.1, hk.1, pure_bind, Expr.eval],
     dynX_bind_pure_zero A W _ _ ρ hx.1 hx.2.1 hk.2.1⟩

private theorem zeroLift_and {Γ : List (Ty S₀)} (a b : Expr O Γ .bool) (ρ : Env Γ)
    (ha : ZeroLift I E tbl stbl A W a ρ) (hb : ZeroLift I E tbl stbl A W b ρ) :
    ZeroLift I E tbl stbl A W (.and a b) ρ :=
  guardQ_zeroLift I E tbl stbl A W _ _ ρ (by simp only [exprWork, ha.2.2, hb.2.2])
    ⟨by simp only [wireEval, ha.1, (wireEval_wk1 _ (a.eval ρ) ρ).trans hb.1, pure_bind, Expr.eval, Env.get],
     dynX_bind_pure_zero A W _ _ ρ ha.1 ha.2.1
       (dynX_bind_pure_zero A W _ _ _ ((wireEval_wk1 _ _ _).trans hb.1) ((dynX_wk1 A W _ _ _).trans hb.2.1) rfl)⟩

private theorem zeroLift_ite {Γ : List (Ty S₀)} {t : Ty S₀} (c : Expr O Γ .bool) (a b : Expr O Γ t)
    (ρ : Env Γ) (hc : ZeroLift I E tbl stbl A W c ρ) (ha : ZeroLift I E tbl stbl A W a ρ)
    (hb : ZeroLift I E tbl stbl A W b ρ) : ZeroLift I E tbl stbl A W (.ite c a b) ρ := by
  refine guardQ_zeroLift I E tbl stbl A W _ _ ρ
    (by simp only [exprWork, hc.2.2, ha.2.2, hb.2.2, Nat.max_self]) ⟨?_, dynX_bind_pure_zero A W _ _ ρ hc.1 hc.2.1 ?_⟩
  · simp only [wireEval, hc.1, pure_bind, Expr.eval, Env.get]
    split_ifs <;> [exact (wireEval_wk1 _ _ _).trans ha.1; exact (wireEval_wk1 _ _ _).trans hb.1]
  · simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
    split_ifs <;> [exact (dynX_wk1 A W _ _ _).trans ha.2.1; exact (dynX_wk1 A W _ _ _).trans hb.2.1]

private theorem zeroLift_caseOpt_none {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ (.opt a)) (n : Expr O Γ b) (s : Expr O (a :: Γ) b) (ρ : Env Γ)
    (he : ZeroLift I E tbl stbl A W e ρ) (hnone : e.eval ρ = none)
    (hn : ZeroLift I E tbl stbl A W n ρ) : ZeroLift I E tbl stbl A W (.caseOpt e n s) ρ :=
  guardQ_zeroLift I E tbl stbl A W _ _ ρ
    (by simp only [exprWork, he.2.2, hnone, hn.2.2, Option.elim, Nat.zero_add])
    ⟨by simp only [wireEval, he.1, pure_bind, hnone, Expr.eval, Env.get]
        exact (wireEval_wk1 (a := .opt a) _ none ρ).trans hn.1,
     dynX_bind_pure_zero A W _ _ ρ he.1 he.2.1 (by
       simp only [dynX, exprWork, Expr.eval, Env.get, hnone, Option.elim, Nat.zero_add]
       exact (dynX_wk1 (a := .opt a) A W _ none ρ).trans hn.2.1)⟩

private theorem dynX_liftC_ite_zeroLift_le {Γ : List (Ty S₀)} {t : Ty S₀} (b : Expr O Γ .bool)
    (c d : Comp O I Γ t) (ρ : Env Γ) {B : ℕ} (hb : ZeroLift I E tbl stbl A W b ρ)
    (hc : dynX A W (liftC I E tbl stbl c) ρ ≤ B) (hd : dynX A W (liftC I E tbl stbl d) ρ ≤ B) :
    dynX A W (liftC I E tbl stbl (.ite b c d)) ρ ≤ B := by
  dsimp only [liftC]; split_ifs
  · simp only [dynX, hb.2.2, Nat.zero_add]; split_ifs <;> [exact hc; exact hd]
  · simp only [dynX, hb.2.1, hb.1, Nat.zero_add]
    refine csSup_le' ?_; rintro _ ⟨_, hx, rfl⟩; cases mem_gsupp_pure hx
    simp only [exprWork, Expr.eval, Env.get, Nat.zero_add]
    split_ifs <;> rw [dynX_wk1] <;> [exact hc; exact hd]

private theorem dynX_liftC_ret_op_some_le {Γ : List (Ty S₀)} (o : O.Op) (a : Expr O Γ (O.dom o))
    (ρ : Env Γ) (ho : (tbl o).isSome = true) (ha : OpFreeExpr a = true) {B₁ B₂ B : ℕ}
    (hQ : W.q (.inl ⟨o, ho⟩) (a.eval ρ) ≤ B₁)
    (hPost : ∀ r : (((tbl o).get ho).raw).denote, A (.inl ⟨o, ho⟩) (a.eval ρ) r →
      exprWork W.f (((tbl o).get ho).postE _) (.cons r (.cons (a.eval ρ) ρ)) ≤ B₂)
    (hSum : B₁ + B₂ ≤ B) :
    dynX A W (liftC I E tbl stbl (.ret (.op o a))) ρ ≤ B := by
  dsimp only [liftC, liftE]
  rw [dite_eq_left ho, liftE_of_qFree I E tbl stbl a (qFree_of_opFree tbl a ha)]
  simp only [dynX, exprWork_eq_zero_of_opFree W.f a ρ ha, Expr.eval, Nat.zero_add]
  refine csSup_le' ?_; rintro _ ⟨_, hv, rfl⟩; cases mem_gsupp_pure hv
  dsimp only [dynX, exprWork, Expr.eval, Env.get]; rw [Nat.zero_add]
  refine (Nat.add_le_add hQ (csSup_le' ?_)).trans hSum
  rintro _ ⟨r, hr, rfl⟩; exact hPost r (gsupp_query_inr_subset A (.inl ⟨o, ho⟩) (a.eval ρ) hr)

end LiftDynX

private def siteDPureE2E {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (W : SiteD (atomicPureOps ℓ Pt) I) : SiteD (atomicE2EOps ℓ P C K decT encT) I :=
  siteDInl (siteDInl W)

private def prefixLiftSiteD0 {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS) :
    SiteD (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))) :=
  siteDInlR (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0)))
    (e2eRest ℓ Pt (SessG ℓ)) (siteDPureE2E (prefixSiteD ℓ Pt w MP hw0 qcs))

private theorem exactX_liftPureRed2_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (R₀ : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hAct : Compile.CompileSim2On.RedQueriesIn2 e2eActiveTag
      (Inst2.liftPureRed2 MP
        (HaltedInst.withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R₀)))) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := Inst2.liftPureRed2 MP
      (HaltedInst.withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R₀))
    let A0 : AnsPred _ := fun g x y => qcs.A (.inl g) x y
    let W0 := prefixLiftSiteD0 ℓ w MP (hwPos hWin) qcs
    let L := fun {Γ t} (c : Comp _ _ Γ t) =>
      liftC _ (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c)
    (∀ ρ B, dynX A0 W0 (L R₀.init) ρ ≤ B → exactX qcs.A E EC Rp.init ρ ≤ B) ∧
    (∀ ρ B, dynX A0 W0 (L R₀.chDone) ρ ≤ B → exactX qcs.A E EC Rp.chDone ρ ≤ B) ∧
    (∀ ρ B, dynX A0 W0 (L R₀.resume) ρ ≤ B → exactX qcs.A E EC Rp.resume ρ ≤ B) ∧
    (∀ ρ B, dynX A0 W0 (L R₀.handlePre) ρ ≤ B → exactX qcs.A E EC Rp.handlePre ρ ≤ B) ∧
    (∀ ρ B, dynX A0 W0 (L R₀.handlePost) ρ ≤ B → exactX qcs.A E EC Rp.handlePost ρ ≤ B) := by
  intro qcs E EC Rp A0 W0 L
  have step : ∀ {Γ t} (c : Comp _ _ Γ t) (h1 h2)
      (hU : QueriesIn e2eActiveTag (PureifyOps.compUnInl (PureifyOps.compUnInl
        (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) (L c)) h1) h2)) (ρ : Env Γ) (B : ℕ),
      dynX A0 W0 (L c) ρ ≤ B →
      exactX qcs.A E EC (PureifyOps.compUnInl (PureifyOps.compUnInl
        (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) (L c)) h1) h2) ρ ≤ B := fun c h1 h2 hU ρ B hB =>
    (prefix_exactX_le_dynX qep w n MP hWin hLaw hPtW hP hSpqr _ hU ρ).trans
      (((dynX_compUnInl _ _ _ _ ρ).trans ((dynX_compUnInl _ _ _ _ ρ).trans
        (dynX_inlR _ _ _ _ _ ρ))).le.trans hB)
  exact ⟨step R₀.init _ _ hAct.init, step R₀.chDone _ _ hAct.chDone, step R₀.resume _ _ hAct.resume,
    step R₀.handlePre _ _ hAct.handlePre, step R₀.handlePost _ _ hAct.handlePost⟩

/-- **`Rp.init` has `exactX = 0` (`XI (.cons () .nil) = 0`)**. -/
theorem prefix_XI_eq_zero {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    exactX qcs.A E EC Rp.init (.cons () .nil) = 0 := by
  show exactX _ _ _ _ _ = 0
  have hAct := haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  have hB := (exactX_liftPureRed2_le S ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
    hAct).1
  refine Nat.eq_zero_of_le_zero (hB (.cons () .nil) 0 ?_)
  dsimp only [redsHalted, prefixRedHalted, reSampC]
  exact dynX_liftC_ret_le_of_opFree _ _ _ _ _ _ _ _ rfl

/-- **`Rp.resume` has `exactX = 0` (`XR (.cons s (.cons pv (.cons y .nil))) = 0` for ALL `s, pv, y`)**. -/
theorem prefix_XR_eq_zero {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).σ.denote)
    (pv : (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).π.denote)
    (y : Bool) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    exactX qcs.A E EC Rp.resume (.cons s (.cons pv (.cons y .nil))) = 0 := by
  show exactX _ _ _ _ _ = 0
  have hAct := haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  have hB := (exactX_liftPureRed2_le S ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
    hAct).2.2.1
  refine Nat.eq_zero_of_le_zero (hB (.cons s (.cons pv (.cons y .nil))) 0 ?_)
  dsimp only [redsHalted, prefixRedHalted, reSampC]
  exact dynX_liftC_ret_le_of_opFree _ _ _ _ _ _ _ _ rfl

/-- **`Rp.chDone` has `exactX ≤ 250000` (`XC (.cons s (.cons bOut .nil)) ≤ 250000` for ALL `s, bOut`)**. -/
theorem prefix_XC_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).σ.denote)
    (bOut : Bool) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    exactX qcs.A E EC Rp.chDone (.cons s (.cons bOut .nil)) ≤ 250000 := by
  show exactX _ _ _ _ _ ≤ 250000
  have hAct := haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  have hB := (exactX_liftPureRed2_le S ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
    hAct).2.1
  refine hB (.cons s (.cons bOut .nil)) 250000 ?_
  dsimp only [redsHalted, prefixRedHalted, reSampC]
  refine dynX_liftC_ret_le_of_qFree _ _ _ _ _ _ _ _ rfl ?_
  dsimp only [prefixSubprogramsHalted, defaultPrefixCtxHaltedE, e2ePureE, exprWork, Expr.eval,
    prefixLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, prefixSiteD, SiteD.ofSize, compSz,
    atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW,
    Ty.io, Sig.io, atomicSig, AtomicSort.io, PB, IdKey, BV256, atomicE2EOps,
    _root_.ReductionDsl.atomicAdapterOps, Ops.sum]
  simp only [PNat.val_ofNat, List.length_nil]; omega

private theorem hkdf96_wire_len_le_roQuery_len (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .hkdfDerive96))))).isSome = true)
    (sec : SignalPqxdh.Bytes) :
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag :=
      .inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩)
    (BitCodec.encode (⟨g0, sec⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
        ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length ≤
      (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length + 32 := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  have hro : (BitCodec.encode (Sum.inl (Sum.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length =
      2 + (BitCodec.encode (KeyIndQuery.roQuery sec : KeyIndQuery S)).length := by
    change (false :: false :: BitCodec.encode (KeyIndQuery.roQuery sec : KeyIndQuery S)).length = _
    simp only [List.length_cons]; omega
  have hsec_le : (BitCodec.encode sec).length ≤
      (BitCodec.encode (Sum.inl (Sum.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length := by
    have : (BitCodec.encode (KeyIndQuery.roQuery sec : KeyIndQuery S)).length =
        (BitCodec.encode (9 : ℕ)).length + (BitCodec.encode sec).length := by
      delta instBitCodecKeyIndQuery; simp only [SignalPqxdh.NativeCodecs.enc, List.length_append]
    omega
  change (BitCodec.encode (Bij.toQ (.inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩)) sec)).length ≤ _
  rw [show Bij.toQ (.inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩)) sec =
      Sum.inl (Sum.inl (SignalPqxdh.PrimQuery.hkdfDerive96 sec)) from rfl]
  have hprim : (BitCodec.encode (Sum.inl (Sum.inl (SignalPqxdh.PrimQuery.hkdfDerive96 sec)) :
      (MPrimG ℓ Pt + SessG ℓ).Domain)).length =
      2 + (BitCodec.encode (SignalPqxdh.PrimQuery.hkdfDerive96 sec)).length := by
    change (false :: false :: BitCodec.encode (SignalPqxdh.PrimQuery.hkdfDerive96 sec)).length = _
    simp only [List.length_cons]; omega
  rw [hprim]; delta SignalPqxdh.NativeCodecs.instBitCodecPrimQuery
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append]
  have : bits 10 ≤ 5 := by decide
  have := encode_nat_length_le 10; omega

private theorem hkdf96_rawDk_len_le {Pt : Type} [BitCodec Pt]
    (ℓ w capM capS : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .hkdfDerive96))))).isSome = true)
    (sec : SignalPqxdh.Bytes) (rawDk : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote)
    (hAns : prefixLiftAnsPred ℓ Pt MP w hw0 capM capS
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), ho⟩)) sec rawDk) :
    rawDk.1.length + rawDk.2.1.length + rawDk.2.2.length ≤ 120 := by
  have hShort :
      (false :: false :: (BitCodec.encode (SignalPqxdh.PrimQuery.hkdfDerive96 sec) ++
        BitCodec.encode (α := SignalPqxdh.DRKey)
          (_root_.ReductionDsl.drKeyOfV (ℓ := ℓ) (Pt := Pt) rawDk))).length ≤
      (false :: false :: BitCodec.encode (SignalPqxdh.PrimQuery.hkdfDerive96 sec)).length + 1024 :=
    hAns rfl
  simp only [List.length_cons, List.length_append] at hShort
  have hdr : (BitCodec.encode (α := SignalPqxdh.DRKey)
      (_root_.ReductionDsl.drKeyOfV (ℓ := ℓ) (Pt := Pt) rawDk)).length =
      (BitCodec.encode rawDk.1).length + (BitCodec.encode rawDk.2.1).length +
        (BitCodec.encode rawDk.2.2).length := by
    delta SignalPqxdh.NativeCodecs.instBitCodecDRKey
    simp only [SignalPqxdh.NativeCodecs.enc, _root_.ReductionDsl.drKeyOfV, List.length_append]
  rw [hdr, encode_bytes_len rawDk.1, encode_bytes_len rawDk.2.1, encode_bytes_len rawDk.2.2] at hShort
  omega

private theorem zeroLift_kiQueryOkE_roQuery {S : Setup} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt] {ℓ w capS : ℕ} {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS)
    (nPrins nInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (d : (drvTy S ℓ Pt).denote) (sec : SignalPqxdh.Bytes) (ρ : Env Γ) :
    let τ0 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
      .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)
    ZeroLift (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (fun g x y => qcs.A (.inl g) x y)
      (prefixLiftSiteD0 ℓ w MP hw0 qcs)
      (renExpr wk1Ren (liftE2EExpr (Pt := Pt) (Γ := [τ0])
        (kiQueryOkE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) nPrins nInst (Γ := [τ0]) (.fst .v0) (.snd .v0))))
      (.cons (d, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) ρ) := by
  dsimp only
  unfold kiQueryOkE bhDrvKiQueryOkE
  dsimp only [eLet, eCaseOpt, liftE2EExpr, renExpr]
  refine zeroLift_letE _ _ _ _ _ _ _ _ _ (zeroLift_opFree _ _ _ _ _ _ _ _ rfl) ?_
  refine zeroLift_and _ _ _ _ _ _ _ _ _ ?_ ?_
  · refine zeroLift_letE _ _ _ _ _ _ _ _ _ (zeroLift_opFree _ _ _ _ _ _ _ _ rfl) ?_
    refine zeroLift_ite _ _ _ _ _ _ _ _ _ _ (zeroLift_opFree _ _ _ _ _ _ _ _ rfl)
      (zeroLift_opFree _ _ _ _ _ _ _ _ rfl) ?_
    refine zeroLift_caseOpt_none _ _ _ _ _ _ _ _ _ _ (zeroLift_opFree _ _ _ _ _ _ _ _ rfl) rfl ?_
    refine zeroLift_caseOpt_none _ _ _ _ _ _ _ _ _ _ (zeroLift_opFree _ _ _ _ _ _ _ _ rfl) rfl ?_
    exact zeroLift_caseOpt_none _ _ _ _ _ _ _ _ _ _ (zeroLift_opFree _ _ _ _ _ _ _ _ rfl) rfl
      (zeroLift_opFree _ _ _ _ _ _ _ _ rfl)
  · refine zeroLift_caseOpt_none _ _ _ _ _ _ _ _ _ _ (zeroLift_opFree _ _ _ _ _ _ _ _ rfl) rfl ?_
    exact zeroLift_caseOpt_none _ _ _ _ _ _ _ _ _ _ (zeroLift_opFree _ _ _ _ _ _ _ _ rfl) rfl
      (zeroLift_opFree _ _ _ _ _ _ _ _ rfl)

private theorem env_get_zero {S : Sig} {τ : Ty S} {Γ : List (Ty S)}
    (x : τ.denote) (ρ : Env Γ) : (Env.cons x ρ).get Var.zero = x := rfl

private theorem exprWork_hkdf96_postE_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .hkdfDerive96))))).isSome = true)
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (rawDk : (((modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .hkdfDerive96))))).get ho).raw).denote)
    (arg0 : ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom
      (.inr (.inr (.inr (.inr .hkdfDerive96))))).denote)
    (ρ : Env Δ) (hDkLen : rawDk.1.length + rawDk.2.1.length + rawDk.2.2.length ≤ 120) :
    exprWork (prefixLiftSiteD0 ℓ w MP hw0 qcs).f
      (((modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .hkdfDerive96))))).get ho).postE Δ)
      (.cons rawDk (.cons arg0 ρ)) ≤ 750000 := by
  dsimp only [OpQ.postE]
  rw [exprWork_renameM _ _ (_root_.ReductionDsl.get_top2Ren rawDk arg0 ρ)]
  let rawDk0 : (AtomicPqxdhOp.cod ℓ Pt .hkdfDerive96).denote := rawDk
  let arg0' : (AtomicPqxdhOp.dom ℓ Pt .hkdfDerive96).denote := arg0
  change exprWork (prefixLiftSiteD0 ℓ w MP hw0 qcs).f
    (pqxdhRawPost ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT .hkdfDerive96)
    (.cons rawDk0 (.cons arg0' .nil)) ≤ 750000
  dsimp only [pqxdhRawPost, e2ePbTake, exprWork, Expr.eval]
  repeat erw [env_get_zero]
  dsimp only [AtomicPqxdhOp.cod, AtomicPqxdhOp.dom, prefixLiftSiteD0, siteDPureE2E, siteDInlR,
    siteDInl, prefixSiteD, SiteD.ofSize, compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, PB,
    drKeyT, atomicE2EOps, _root_.ReductionDsl.atomicAdapterOps, Ops.sum]
  simp only [PNat.val_ofNat]
  have h0 : rawDk0.1.length + rawDk0.2.1.length + rawDk0.2.2.length ≤ 120 := hDkLen
  have := List.length_take_le 32 rawDk0.1; have := List.length_take_le 32 rawDk0.2.1
  have := List.length_take_le 32 rawDk0.2.2; omega

private theorem dynX_pqxdh1KeyRealStep_roQuery_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (nAdv : ℕ) (sec : SignalPqxdh.Bytes) {Γ : List (Ty (atomicSig ℓ Pt))}
    (d : (drvTy S ℓ Pt).denote) (ρ : Env Γ) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let A0 : AnsPred _ := fun g x y => qcs.A (.inl g) x y
    let W0 := prefixLiftSiteD0 ℓ w MP (hwPos hWin) qcs
    let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
    dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
        (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
          (renComp wk1Ren (liftSessionComp (Pt := Pt)
            (Γ := [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)])
            (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
              (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) nAdv
              (drvSt (.fst .v0)) (.snd .v0))))))
      (.cons (d, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) ρ) ≤
      98 * qlen + 10 * w + 1600000 := by
  intro qcs A0 W0 qlen
  have hHkdf := prefixLiftQueryCode_XQ_hkdf96_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
    Pt MP (hwPos hWin) (hwFour hWin) rfl sec
  have hLen := hkdf96_wire_len_le_roQuery_len S ℓ w Pt MP (hwPos hWin) rfl sec
  dsimp only [pqxdh1KeyRealStepClampedC, pqxdh1KeyRealStepClampedG, pqxdh1KeyRealBodyClampedG,
    liftSessionComp, liftE2EExpr, renComp, reSampC]
  refine (dynX_liftC_bind_ret_opFree _ _ _ _ _ _ _ _ _ rfl).trans ?_
  refine (dynX_liftC_bind_ret_opFree _ _ _ _ _ _ _ _ _ rfl).trans ?_
  refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
  refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
  refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
  refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
  refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
  refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
  refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
  refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
  refine dynX_liftC_caseSum_le_inr _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
  refine dynX_liftC_caseSum_le_inl _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
  dsimp only [ro1KeyRealB, mkStepAPqxdhHooks, bindV, rsE, rDrKeyE, v, e2eCryptoOp,
    liftSessionComp, liftE2EExpr, renComp, reSampC]
  refine dynX_liftC_bind_tail_le_opFree _ _ _ _ _ _ _ _ _ rfl ?_
  refine dynX_liftC_ret_op_some_le _ _ _ _ _ _ _ _ _ rfl rfl
    (B₁ := 98 * qlen + 10 * w + 850000) (B₂ := 750000) ?_ ?_ (by omega)
  · change W0.q (.inl ⟨.inr (.inr (.inr (.inr .hkdfDerive96))), rfl⟩) sec ≤ 98 * qlen + 10 * w + 850000
    dsimp +zeta only [W0, prefixLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, prefixSiteD,
      SiteD.ofSize, qcs, prefixLiftQueryCodecSpecInst, qlen] at hHkdf hLen ⊢
    omega
  · intro rawDk hAns
    exact exprWork_hkdf96_postE_le ℓ w MP (hwPos hWin) qcs rfl rawDk _ _
      (hkdf96_rawDk_len_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n) MP (hwPos hWin) rfl sec rawDk hAns)

private theorem opFreeExpr_renExpr {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) : ∀ {Δ : List (Ty S₀)} (f : ∀ {u}, Var Γ u → Var Δ u),
    OpFreeExpr (renExpr f e) = OpFreeExpr e := by
  induction e <;> intro Δ f <;> simp only [renExpr, OpFreeExpr, *]

private theorem opFreeExpr_liftE2EExpr {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (e : Expr (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps
      ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) (h : OpFreeExpr e = true) :
    OpFreeExpr (liftE2EExpr (Pt := Pt) e) = true := by
  induction e <;>
    simp_all only [liftE2EExpr, OpFreeExpr, Bool.and_eq_true, Bool.false_eq_true, and_self]

private theorem opFree_kiStepBody_tail {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} {Γ : List (Ty (atomicSig ℓ Pt))} :
    let τ0 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
      .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)
    let τ1 : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ) :=
      .prod CryptoVerification.E2E.Costed.keyIndRT
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)
    OpFreeExpr (renExpr
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen (wk1Ren (Γ := Γ)))
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := [τ1, τ0])
        (.pair (.fst .v0)
          (Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EMirrorE
            (Computational.Proofs.E2E.Dsl.M3Interfaces.drvSetStE (.fst (.var (.succ .zero))) (.snd .v0))
            (.snd (.var (.succ .zero))) (.fst .v0))))) = true := by
  dsimp only; rw [opFreeExpr_renExpr]; exact opFreeExpr_liftE2EExpr _ rfl

private theorem dynX_kiStepBodyClampedC_roQuery_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (qStart : ℕ) (b : QueryBudget) (sec : SignalPqxdh.Bytes)
    {Γ : List (Ty (atomicSig ℓ Pt))} (d : (drvTy S ℓ Pt).denote) (ρ : Env Γ) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let A0 : AnsPred _ := fun g x y => qcs.A (.inl g) x y
    let W0 := prefixLiftSiteD0 ℓ w MP (hwPos hWin) qcs
    let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
    dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
        (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
          (wk1Comp (liftSessionComp (Pt := Pt) (kiStepBodyClampedC (Pt := Pt) qStart b)))))
      (.cons (d, keyIndQenc (S := S) (ℓ := ℓ) (Pt := Pt) (.roQuery sec)) ρ) ≤
      98 * qlen + 10 * w + 1600000 := by
  intro qcs A0 W0 qlen
  dsimp only [kiStepBodyClampedC, liftSessionComp, wk1Comp, renComp, reSampC]
  refine dynX_liftC_ite_zeroLift_le _ _ _ _ _ _ _ _ _ _
    (zeroLift_kiQueryOkE_roQuery qcs _ _ d sec ρ) ?_
    (dynX_liftC_ret_le_of_opFree _ _ _ _ _ _ _ _ rfl)
  refine dynX_liftC_bind_tail_le_opFree _ _ _ _ _ _ _ _ _
    (opFree_kiStepBody_tail (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP)) ?_
  exact dynX_pqxdh1KeyRealStep_roQuery_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ sec d ρ

private theorem dynX_kiStepHaltedClampedC_roQuery_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (sec : SignalPqxdh.Bytes)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (ρ0 : Env (keyIndQT (ℓ := ℓ) (Pt := Pt) S ::
      Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S) ::
      PrefixExecSigmaTy S ℓ Pt :: Γ))
    (hkq0 : ρ0.get .zero = keyIndQenc (.roQuery sec)) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let A0 : AnsPred _ := fun g x y => qcs.A (.inl g) x y
    let W0 := prefixLiftSiteD0 ℓ w MP (hwPos hWin) qcs
    let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
    dynX A0 W0
      (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
        (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
          (.bind (.ret (.pair
              (.var (.succ (.succ .zero)) : Expr _ _ (PrefixExecSigmaTy S ℓ Pt))
              (.var .zero)))
            (.bind (kiStepHaltedClampedC qStart (onlineClampedBudget b)
                (.fst (.fst (.var .zero))) (.snd (.var .zero)))
              (.ret (.pair (.fst (.var .zero))
                (.pair (.snd (.var .zero)) (.snd (.fst (.var (.succ .zero)))))))
              : Comp _ _ _ (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))))))
      ρ0 ≤ 98 * qlen + 10 * w + 1600000 := by
  intro qcs A0 W0 qlen
  dsimp only [reSampC]
  refine (dynX_liftC_bind_ret_opFree _ _ _ _ _ _ _ _ _ rfl).trans ?_
  refine dynX_liftC_bind_tail_le_opFree _ _ _ _ _ _ _ _ _ rfl ?_
  dsimp only [kiStepHaltedClampedC, lift1Comp, reSampC]
  refine dynX_liftC_bind_tail_le_opFree _ _ _ _ _ _ _ _ _ rfl ?_
  refine (dynX_liftC_bind_ret_opFree _ _ _ _ _ _ _ _ _ rfl).trans ?_
  dsimp only [Expr.eval, Env.get]; rw [hkq0]
  exact dynX_kiStepBodyClampedC_roQuery_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr qStart
    (onlineClampedBudget b) sec _ _

/-- **Unconditional `.roQuery` `exactX` bounds on `Rp.handlePre` and `Rp.handlePost`** (`XS₁` and `XS₂`). -/
theorem prefix_XS1_XS2_roQuery_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).σ.denote)
    (sec : SignalPqxdh.Bytes) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
    exactX qcs.A E EC Rp.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * qlen + 10 * w + 1600000 ∧
      exactX qcs.A E EC Rp.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * qlen + 10 * w + 1600000 := by
  show exactX _ _ _ _ _ ≤ _ ∧ exactX _ _ _ _ _ ≤ _
  have hAct := haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  have hB := (exactX_liftPureRed2_le S ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
    hAct).2.2.2
  constructor
  · refine hB.1 _ _ ?_
    dsimp only [redsHalted, prefixRedHalted, prefixHandlePreHalted, e2eTargetGameCodec, reSampC]
    refine dynX_liftC_caseSum_le_inl _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inl _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_bind_tail_le_opFree _ _ _ _ _ _ _ _ _ rfl ?_
    exact dynX_kiStepHaltedClampedC_roQuery_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart sec _ rfl
  · refine hB.2 _ _ ?_
    dsimp only [redsHalted, prefixRedHalted, prefixHandlePostHalted, e2eTargetGameCodec, reSampC]
    refine dynX_liftC_caseSum_le_inl _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    refine dynX_liftC_caseSum_le_inl _ _ _ _ _ _ _ _ _ _ rfl rfl ?_
    exact dynX_kiStepHaltedClampedC_roQuery_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart sec _ rfl

end PhaseDynX

/-! ## §4. `.roQuery` `compCostAtL`, `stepFuel`, & Tight `DesSerOKG` Wrappers -/

section BudgetAssembly

private theorem liftPureRed2_withCodec2Sat_eq_cd {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (R₀ : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    liftPureRed2 MP (HaltedInst.withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀)) =
    withGameCodec2 (liftPureRed2 MP (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))
      (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl :=
  HaltedInst.liftPureRed2_withCodec2Sat MP w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀)

private theorem compCostAtL_pre_post_of_red2_eq {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {R₁ R₂ : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool}
    (h : R₁ = R₂) (s₁ : R₁.σ.denote) (s₂ : R₂.σ.denote) (hs : HEq s₁ s₂)
    (qVal : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) (B : ℕ)
    (hB : compCostAtL R₂.handlePre (.cons s₂ (.cons qVal .nil)) ≤ B ∧
          compCostAtL R₂.handlePost (.cons s₂ (.cons qVal .nil)) ≤ B) :
    compCostAtL R₁.handlePre (.cons s₁ (.cons qVal .nil)) ≤ B ∧
      compCostAtL R₁.handlePost (.cons s₁ (.cons qVal .nil)) ≤ B := by
  subst h; cases eq_of_heq hs; exact hB

/-- **Unconditional `.roQuery` `compCostAtL` bound on `haltedPurePrefixRed2Sat`** (`≤ 122 * 1689`). -/
theorem prefixSat_roQuery_compCostAtL_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).σ.denote)
    (sec : SignalPqxdh.Bytes) :
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    compCostAtL Rp.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1689 ∧
      compCostAtL Rp.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1689 := by
  show compCostAtL _ _ ≤ 122 * 1689 ∧ compCostAtL _ _ ≤ 122 * 1689
  have heq : haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k =
      haltedPurePrefixRed2Cd S ℓ Pt MP qep w hw0 b qStart qDR qInst k
        (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl :=
    liftPureRed2_withCodec2Sat_eq_cd MP hw0
      ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
  have hσ := congrArg TwoStageCostedReduction.σ heq
  let s' := cast (congrArg Ty.denote hσ) s
  have hcd := haltedPurePrefixRed2Cd_roQuery_compCostAtL_le S ℓ Pt MP qep w hw0 b qStart qDR qInst k
    (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl s'
    ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) sec rfl
  exact compCostAtL_pre_post_of_red2_eq heq s s' (cast_heq (congrArg Ty.denote hσ) s).symm
    _ (122 * 1689) ⟨hcd.1, hcd.2.1⟩

/-- **Per-query `stepFuel` bounds (`fP` and `fO`)** for `prefixRC2`. -/
theorem prefixRC2_stepFuel_bounds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (pcPre pcPost : PhaseCode)
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ π : Ty (atomicSig ℓ Pt)}
    (cmPre : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
            (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π σ))))
    (cmPost : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    (b₁ b₂ : ℕ) (t : (BhG S ℓ).Domain) :
    let ws := prefixWire S ℓ Pt
    let a₁ := phaseFuel 35 pcPre cmPre
    let a₂ := phaseFuel 35 pcPost cmPost
    let fP := min a₁ (if ws.game.kind t = 0 then a₁ else b₁)
    let fO := min a₂ (if ws.game.kind t = 0 then a₂ else b₂)
    fP ≤ stepFuel w a₁ [a₁, b₁] ws.game t ∧
    fO ≤ stepFuel w a₂ [a₂, b₂] ws.game t := by
  intro ws a₁ a₂ fP fO
  have hkind : ws.game.kind t = 0 ∨ ws.game.kind t = 1 := by
    dsimp only [ws, prefixWire, bhGame, MainSecurity.nativeGameCodecR, MainSecurity.nativeGameCodec]
    rcases t with (kq | _) | _
    · cases kq <;> simp [bhQueryKind]
    · simp [bhQueryKind]
    · simp [bhQueryKind]
  have hArm : ∀ a b, min a (if ws.game.kind t = 0 then a else b) ≤ stepFuel w a [a, b] ws.game t := fun a b => by
    refine le_stepFuel (Nat.min_le_left _ _) ?_
    rcases hkind with hk0 | hk1
    · rw [hk0]; simp only [↓reduceIte, List.getD, List.getElem?_cons_zero, Option.getD_some]
      exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
    · rw [hk1]; simp only [Nat.one_ne_zero, ↓reduceIte, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some]
      exact (Nat.min_le_right _ _).trans (Nat.le_add_right _ _)
  exact ⟨hArm a₁ b₁, hArm a₂ b₂⟩

/-- **Tight Stage-2 `DesSerOKG` wrapper (`compHandle_dsPost_tight`)** using `bhQueryDes_desOK_tight`. -/
theorem compHandle_dsPost_tight {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    {m : ℕ} (hm : m < q₂) {snap : RAMSnapshot numRegs} {s : σ.denote} {t : (BhG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ (m + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTightTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
      (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : (BhG S ℓ).Range t × σ.denote) =>
        p.1 = @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t)
            ((bhGame S ℓ).decR t p.1) ∧
          (bhGame S ℓ).decR t p.1 = q.1 ∧
          Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ m p.2 q.2) := by
  have hw0 : 0 < w := by omega
  set pc := compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t
  obtain ⟨-, hWH⟩ := hW; obtain ⟨hdst, hHB0, hFB⟩ := hL; obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ (q₁ + q₂ + 1)
  have hk1 : (q₁ + q₂ + 1 - (m + 1) + 1) * Δ + Δ ≤ (q₁ + q₂ + 1 - m + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (q₁ + q₂ + 1 - m + 1) * Δ ≤ (q₁ + q₂ + 1 + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (q₁ + q₂ + 1 + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) :=
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, by rw [hhp0]; exact fits_mono hWH (by omega)⟩
  have h0 : BlockAt P 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++ (stStoreCode FB ++ (body ++
      (pairQLoadCode dst 1 ++ (natSerSufS 2 (bhRespPairSer S ℓ w Pt []) (bhQueryDesLen + 5 + lB + 14) ++
        [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compHandlePC, List.append_assoc]; exact blockAt_whole _
  let InSingle : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop :=
    fun bs' q' => bs' = bs ∧ q' = (e2eTargetGameCodecSat S ℓ Pt w).qenc t
  have hDes := bhQueryDes_desOK_tight (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0
    HB tD InSingle (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  let PserP : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R).denote → Prop :=
    fun qr => qr.1 = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time qr + 5) ≤ tS
  refine desSerOKG_of_V (natDesSerOK_haltVS hw0 M (aEnc ℓ Pt) pc body lB tB bhQueryDesLen 2 3 HB Hm
    tD tS (bhQueryDesCode S ℓ w Pt hw4 0) (bhRespPairSer S ℓ w Pt []) (stStoreCode FB)
    (pairQLoadCode dst 1) HB (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB rfl rfl rfl rfl
    (by simp [hpcDef, compHandlePC, stStoreCode]) (by simp [hpcDef, compHandlePC, pairQLoadCode])
    _ hDes PserP (fun bs' qr => bs' = (bhRespPairSer S ℓ w Pt []).bits qr) (fun _ h => h.2)
    (fun _ _ => rfl) snap bs _ hload _ ⟨rfl, rfl⟩ hDpre _
    (t := .prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
    (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2)) _ _ ?_)
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    desStore_facts w (aEnc ℓ Pt) FB HB tD (e2eTargetGameCodecSat S ℓ Pt w).Q
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8; rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => by
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w (aEnc ℓ Pt) hagree (by omega) σ s _ hinv3
  have e1 : c1.data.regs regFp = FB := f1
  have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
  refine ⟨stStoreCode_safe w FB cD (fits_mono hFm (by omega)), ?_, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) [0, 1] ∧
      (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧ c1.data.regs regFp + dst + room ≤ HB ∧
      HB ≤ c1.data.regs regHp ∧ Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    rw [e1, e2]
    exact ⟨⟨hs, f7, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
      fits_mono hFm (by omega), ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ σ s _ hs,
        Repr_valFitsW w (aEnc ℓ Pt) _ _ _ _ _ _ f7, trivial⟩⟩
  · intro v c' ⟨d1, d2, d3, ⟨xp0, xp1, xp2, xrR, xsR⟩, d5⟩ hG
    simp only [e1, e2, hpcDef, compHandlePC] at d1 d2 d3 xp0 xp1 xp2 xrR xsR d5
    obtain ⟨g1, g2, g3, -, g5⟩ := pairQLoadCode_exec dst 1 c'; rw [d1] at g2 g5
    set cL := execs (pairQLoadCode dst 1) c' with hcL
    obtain ⟨u0, u1, u2⟩ := upd2_apply c'.data.mem (c'.data.mem (FB + 1))
      (c'.data.mem (c'.data.mem (FB + dst))) (c'.data.regs regHp)
    have hagBody : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
        (c'.data.mem (FB + 1)) := by
      rw [d5 (FB + 1) (by omega) (Or.inl (by omega))]; exact Repr_transfer w (aEnc ℓ Pt) hagBody d2 _ _ _ f7
    have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem :=
      fun a _ ha => by rw [g5]; exact u2 a ha
    have hmL0 : cL.data.mem (c'.data.regs regHp) = c'.data.mem (FB + 1) := by rw [g5]; exact u0
    have hmL1 : cL.data.mem (c'.data.regs regHp + 1) = c'.data.mem (c'.data.mem (FB + dst)) := by rw [g5]; exact u1
    have htS_pos := hResp v hG
    refine ⟨pairQLoadCode_safe w dst 1 c'
      (by rw [d1]; exact fits_mono hFm (by omega)) (by rw [d1]; exact fits_mono hFm (by omega))
      (fits_mono hFm (by omega)) (fits_mono hFm (by omega))
      (by rw [d1]; exact fits_mono hFm (by omega)) (fits_mono hWH (by omega)),
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1), ⟨rfl, hResp v hG⟩,
      ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
    · rw [g1, g3]
      refine ⟨by omega, by omega, le_rfl, ?_, ?_⟩
      · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
      · rw [hmL1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ xrR
    · intro c'' o1 o3 _ o5 o6
      have hDec := bhGame_decR_bhRespPairSer S ℓ w Pt [] t v.1
      refine ⟨by rw [o1, hDec, bhRespPairSer_bits S ℓ w Pt [] t v.1], by rw [o1]; exact hDec, ?_⟩
      simp only [Inv2N, InvN, haltSnap]; rw [o3, g3, o5, g2]
      exact ⟨by omega, by omega, Repr_stable w (aEnc ℓ Pt)
        (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha) σ v.2 _ xsR⟩

end BudgetAssembly

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
