/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import FsG, Fig8DFG, advWire, fsQ, gameOf, ratchetCostBudgetN, and sessionRAMTimeMax appear in public signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import TEmbed and liftRed appear in public wOpSamp signatures
public import Computational.Proofs.ReductionDsl.OpQuerySessBij  -- proof-setup: allow-public-import sessTblL appears in public wOpSamp signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import CompXB and compReq appear in public signatures
public import Computational.Proofs.WordRAM.Compile.InlineOps  -- proof-setup: allow-public-import InlineTbl appears in public dynSessionMapsAt signatures
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in public dynSessionMapsAt default arguments
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, gsupp, and wireEval appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import LayoutOK appears in public layout signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampI and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in public signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in public signatures
public import Computational.Proofs.WordRAM.Session.DslMaps  -- proof-setup: allow-public-import dslMaps appears in public dynSessionMapsAt agreement signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynBFs, dynBFsU, and defaultIdKey appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8SmDFCodecCode, dynFig8XS, dynSessionRAMReds, and mkDynOuterDFRedParams appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSessAdvSimHolesAt and dynSessionMapsAt appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fsCapNat appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, ptStbl, reSampEC, sessBaseIface, sessReSampFn, sessReSampWireBij, and withAtomicSmp appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessBaseExtCodeC and sessPureExtCode appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import wOpSamp appears in public wOpSamp signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8DFRMatch appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fsaeadHeaderWireBij appears in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import wireBridgeT appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fsAnsCap, sessQueryMaxF8, sessionClassesAbs, sharedWF_df, and sharedWF_fs appear in public signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import AdvEqW appears in public agreement and congruence signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import Fig8DFROutBound appears in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import outerDFQinOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerDFDelta, outerDFTD, outerDFTS, outerDFXF, outerDFXI, outerDFXS, outerDst, outerFB, outerHB, and outerPhaseCostCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fsChalAnsA_opCap, fsSessQueryCode_opCap, and sessOpAnsCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in public dynSessionMapsAt signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB appears in public signatures
import Computational.Proofs.WordRAM.ProofLibBridge
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.ChallSimDFInst
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles
import Computational.Proofs.WordRAM.Session.OuterDFFsPkg
import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
import Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore
import Computational.Proofs.WordRAM.Session.OuterDFRedNodes
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost

/-!
# Dynamic `#56` (`dynBFs`) & `#59` (`dynBFsU`) `OuterDF` Closers (`Session/OuterDFDynFsHoles`)

**Not trusted.** Transfers `OuterDFFsPkg.dfPkg_B_fs2`, `OuterDFFsPkg.dfPkg_B_fs3`, and
`OuterDFFsPkg.dfPkg_B_fs_u` along `elimDynRed` via `ElimDynTransfer` +
`Fig8DynFsAuthNoLIds.noLIdsRed_dynBFsExt` / `noLIdsRed_dynBFsUExt` + `QueryR 7` on
`fsSessQueryCode_opCap`, closing `NatCodecHolesRB`, query bounds, and `dynSessionMapsAt`
`AdvEqW` agreement + RAM congruence.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (MakesAtMostQueries)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes Fig8AdvDF ratchetCostBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw)
open CryptoVerification.E2E.RAM (Fig8DFG FsG PtPrfG SessPrimArgs advWire fsQ gameOf runAdv
  sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK
  RAMWordWindow TransducerWireSpec nativeGameCodecR)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty Var fig8SmIfaceDF
  atomicFig8Ops atomicPureOps atomicSamplers atomicSessionOps atomicSig extractPtPrfBaseIface
  fig8SmCodecDF fsaeadHeaderIface liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFDynFsHoles
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)

open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC
  liftC_cost_le liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine (env_get_cons_succ
  env_get_cons_zero)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1
  run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW ansGuard exprFitsW gsupp
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdKey
  dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed elimDynRed_eval instDynComp instDynExpr
  instDynRed liftRed_elimDynRed_totalQueries_eq noLIdsC noLIdsE pureOpLiftFig8 pureOpLiftSession
  ren2 ren3 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1
  valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFsExt dynBFsExt_inst dynBFsU
  dynBFsUExt dynBFsUExt_inst dynBFsU_eval dynBFs_eval)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynBFsU_gen_session dynBFs_gen_session
  dynFig8SmDFCodecCode dynFig8XS dynSessionRAMReds mkDynOuterDFRedParams)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_renameM_iff
  compNodes_renameM exactX_le_of_compXB exactX_renameM_eq nat_sSup_le reSampC_elimDynComp
  reSampC_instDynComp wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (compNodes_liftC_elimDynComp_le
  cost_liftC_elimDynComp_le maxLIdsC maxLIdsC_eq_zero_of_noLIds pureOpEmbSession
  wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (atomicSessionOps_tabled_cost_pos compileFig8Adv
  dropSamplePtC dropSamplePtC_cost fig8ToSessOps fig8ToSessOps_eval fig8ToSessOps_totalCost
  inlOpsC inlOpsC_cost inlOpsE inlOpsRed isSamplePt liftSessBaseRed noSamp noSamplePt_liftC ptStbl
  reSampEC sessBaseIface sessPtIface sessReSampFn sessReSampWireBij withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds (noLIdsRed_dynBFsExt
  noLIdsRed_dynBFsUExt)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (outerDFQOutBounds_clamped
  ratchetCostBudget_eq_native)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  liftRed_totalQueries_wOpSamp_le_totalCost postLe_sessTblL wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (fig8_q_lt_of_slice)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij fsaeadHeader_fwdU)
open Computational.Proofs.WordRAM.Session.FsCongrInst (sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReC_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxF8 sessionClassesAbs
  sharedWF_df sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (sharedWF_fs_imp_fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound
  dfStepTD dfStepTS)
open Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles (comp_queries_renameM
  dynOuterDF_congr_and_agree_of_nat fig8DFROutBound_iff_fig8ROutBound
  natCodecHolesRB_df_of_abstract_R_re)
open Computational.Proofs.WordRAM.Session.OuterDFFsPkg (dfPkg_B_fs2 dfPkg_B_fs3 dfPkg_B_fs_u)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (dfQueryFit)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore (
  v1SessionRedsHaltedClamped_B_fs_dslRedWFit v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFRedNodes (B_fs_srcNodes_of_bounds2
  B_fs_srcNodes_of_bounds3 B_fs_u_srcNodes_of_bounds fsOpCap_queryR outerHLay_of_nodes)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_fs2 outerDFHCost_B_fs3
  outerDFHCost_B_fs_u)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (OuterDFHCost
  outerDFQinOf outerDFQinOf_hQin outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFDelta outerDFTD outerDFTS
  outerDFXF outerDFXI outerDFXS outerDst outerFB outerHB outerPhaseCostCap outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (mkSpkSessBaseParamsSpqr
  mkSpkSessCoinParamsSpqr)

/-! ## §1. `inlOpsExtE` / `inlOpsExtC` / `inlOpsExtRed` & `fig8ToSessOps` Commutation -/

section InlOpsExt

variable {ℓ : ℕ} {Pt : Type} {O₁ O₂ : Ops (atomicSig ℓ Pt)}

private def inlOpsExtE : {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (dynExtOps O₁) Γ t → Expr (dynExtOps (Ops.sum O₁ O₂)) Γ t
  | _, _, .var v => .var v | _, _, .unit => .unit | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n | _, _, .none => .none | _, _, .nil => .nil
  | _, _, .add a b => .add (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .sub a b => .sub (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .mulK k a => .mulK k (inlOpsExtE a) | _, _, .divK k a => .divK k (inlOpsExtE a)
  | _, _, .modK k a => .modK k (inlOpsExtE a)
  | _, _, .lt a b => .lt (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .eqN a b => .eqN (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .not a => .not (inlOpsExtE a) | _, _, .and a b => .and (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .ite c a b => .ite (inlOpsExtE c) (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .pair a b => .pair (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .fst a => .fst (inlOpsExtE a) | _, _, .snd a => .snd (inlOpsExtE a)
  | _, _, .inl a => .inl (inlOpsExtE a) | _, _, .inr a => .inr (inlOpsExtE a)
  | _, _, .some a => .some (inlOpsExtE a)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsExtE e) (inlOpsExtE n) (inlOpsExtE s)
  | _, _, .caseSum e l r => .caseSum (inlOpsExtE e) (inlOpsExtE l) (inlOpsExtE r)
  | _, _, .letE e b => .letE (inlOpsExtE e) (inlOpsExtE b)
  | _, _, .op (Sum.inl o) a => @Expr.op _ (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inl (Sum.inl o)) (inlOpsExtE a)
  | _, _, .op (Sum.inr (.idKey isB)) a => @Expr.op _ (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inr (.idKey isB)) (inlOpsExtE a)
  | _, _, .op (Sum.inr (.lIds66 odd)) a => @Expr.op _ (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inr (.lIds66 odd)) (inlOpsExtE a)
  | _, _, .cons x l => .cons (inlOpsExtE x) (inlOpsExtE l) | _, _, .len l => .len (inlOpsExtE l)
  | _, _, .take n l => .take (inlOpsExtE n) (inlOpsExtE l)
  | _, _, .appendL K a b => .appendL K (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .findB K l p => .findB K (inlOpsExtE l) (inlOpsExtE p)
  | _, _, .anyB K l p => .anyB K (inlOpsExtE l) (inlOpsExtE p)
  | _, _, .mapB K l f => .mapB K (inlOpsExtE l) (inlOpsExtE f)
  | _, _, .foldrB K l z f => .foldrB K (inlOpsExtE l) (inlOpsExtE z) (inlOpsExtE f)
  | _, _, .tconst a => .tconst (inlOpsExtE a) | _, _, .tget m i => .tget (inlOpsExtE m) (inlOpsExtE i)
  | _, _, .tset m i a => .tset (inlOpsExtE m) (inlOpsExtE i) (inlOpsExtE a)

private def inlOpsExtC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp (dynExtOps O₁) I Γ t → Comp (dynExtOps (Ops.sum O₁ O₂)) I Γ t
  | _, _, .ret e => .ret (inlOpsExtE e)
  | _, _, .bind c k => .bind (inlOpsExtC c) (inlOpsExtC k)
  | _, _, .ite b c d => .ite (inlOpsExtE b) (inlOpsExtC c) (inlOpsExtC d)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsExtE e) (inlOpsExtC n) (inlOpsExtC s)
  | _, _, .caseSum e l r => .caseSum (inlOpsExtE e) (inlOpsExtC l) (inlOpsExtC r)
  | _, _, .sample s e => .sample s (inlOpsExtE e) | _, _, .query g e => .query g (inlOpsExtE e)
  | _, _, .iter n e body => .iter n (inlOpsExtE e) (inlOpsExtC body)
  | _, _, .findM K l p => .findM K (inlOpsExtE l) (inlOpsExtC p)
  | _, _, .anyM K l p => .anyM K (inlOpsExtE l) (inlOpsExtC p)
  | _, _, .mapM K l f => .mapM K (inlOpsExtE l) (inlOpsExtC f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K (inlOpsExtE l) (inlOpsExtC p) (inlOpsExtE mk)
  | _, _, .foldM K l z f => .foldM K (inlOpsExtE l) (inlOpsExtE z) (inlOpsExtC f)

private def inlOpsExtRed {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps O₁) I G Cd rIn aIn aOut out) :
    CostedReduction (dynExtOps (Ops.sum O₁ O₂)) I G Cd rIn aIn aOut out :=
  ⟨R.σ, inlOpsExtC R.init, inlOpsExtC R.handle, inlOpsExtC R.finish⟩

private theorem noLIdsE_inlOpsExtE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O₁) Γ t) : noLIdsE (inlOpsExtE (O₂ := O₂) e) = noLIdsE e := by
  induction e with
  | op o _ ih => rcases o with _ | (_ | _) <;> first | exact ih | rfl
  | _ => simp only [inlOpsExtE, noLIdsE, *]

private theorem noLIdsC_inlOpsExtC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O₁) I Γ t) :
    noLIdsC (inlOpsExtC (O₂ := O₂) c) = noLIdsC c := by
  induction c <;> simp only [inlOpsExtC, noLIdsC, noLIdsE_inlOpsExtE, *]

private theorem inlOpsE_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)} (e : Expr O₁ Γ t) :
    inlOpsE (O₂ := O₂) (e.renameM ξ) = (inlOpsE (O₂ := O₂) e).renameM ξ := by
  induction e generalizing Δ with
  | op o _ iha => exact congrArg (Expr.op (O := Ops.sum O₁ O₂) (Sum.inl o)) (iha ξ)
  | _ => simp only [Expr.renameM, inlOpsE, *]

private theorem inlOpsC_renameM {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₁ I Γ t) :
    inlOpsC (O₂ := O₂) (c.renameM ξ) = (inlOpsC (O₂ := O₂) c).renameM ξ := by
  induction c generalizing Δ <;> simp only [Comp.renameM, inlOpsC, inlOpsE_renameM, *]

end InlOpsExt

section Fig8ExtToSessExt

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}

local notation "O_spqr" => ReductionDsl.atomicSpqrKemOps ℓ Pt C K
local notation "O_ptc" => Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT)
local notation "LiftF8" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "LiftSess" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam

private theorem fig8ToSess_elimDynExpr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t) :
    inlOpsE (O₂ := O_spqr) (inlOpsE (O₂ := O_ptc) (elimDynExpr LiftF8 e)) =
      elimDynExpr LiftSess (inlOpsExtE (inlOpsExtE e)) := by
  induction e with
  | op o _ iha =>
    rcases o with o | (isB | odd)
    · exact congrArg (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o))) iha
    · cases isB <;> simp only [inlOpsExtE, elimDynExpr, inlOpsE, Bool.false_eq_true, ↓reduceIte, iha]
    · cases odd <;> (dsimp only [inlOpsExtE, elimDynExpr, inlOpsE]; rw [iha]; rfl)
  | _ => simp only [inlOpsExtE, elimDynExpr, inlOpsE, *]

private theorem fig8ToSess_instDynExpr (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t) :
    inlOpsE (O₂ := O_spqr) (inlOpsE (O₂ := O_ptc) (instDynExpr LiftF8 idA idB e)) =
      instDynExpr LiftSess idA idB (inlOpsExtE (inlOpsExtE e)) := by
  induction e with
  | op o _ iha =>
    rcases o with o | (isB | odd)
    · exact congrArg (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o))) iha
    · cases isB <;> (simp only [inlOpsExtE, instDynExpr, ← iha]; rfl)
    · cases odd <;> (simp only [inlOpsExtE, instDynExpr, ← iha]; rfl)
  | _ => simp only [inlOpsExtE, instDynExpr, inlOpsE, *]

private theorem fig8ToSess_elimDynComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t) :
    inlOpsC (O₂ := O_spqr) (inlOpsC (O₂ := O_ptc) (elimDynComp LiftF8 c)) =
      elimDynComp LiftSess (inlOpsExtC (inlOpsExtC c)) := by
  induction c <;> simp only [inlOpsExtC, elimDynComp, inlOpsC, fig8ToSess_elimDynExpr, *]

private theorem fig8ToSess_instDynComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t) :
    inlOpsC (O₂ := O_spqr) (inlOpsC (O₂ := O_ptc) (instDynComp LiftF8 idA idB c)) =
      instDynComp LiftSess idA idB (inlOpsExtC (inlOpsExtC c)) := by
  induction c <;> simp only [inlOpsExtC, instDynComp, inlOpsC, fig8ToSess_instDynExpr, *]

private theorem fig8ToSessOps_elimDynRed {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I G Cd rIn aIn aOut out) :
    fig8ToSessOps K decT (elimDynRed LiftF8 R) =
      elimDynRed LiftSess (inlOpsExtRed (O₂ := O_spqr) (inlOpsExtRed (O₂ := O_ptc) R)) := by
  dsimp only [fig8ToSessOps, inlOpsRed, elimDynRed, inlOpsExtRed, inlOpsC, inlOpsE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [inlOpsC_renameM, fig8ToSess_elimDynComp]

private theorem fig8ToSessOps_instDynRed {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I G Cd rIn aIn aOut out) :
    fig8ToSessOps K decT (instDynRed LiftF8 idA idB R) =
      instDynRed LiftSess idA idB (inlOpsExtRed (O₂ := O_spqr) (inlOpsExtRed (O₂ := O_ptc) R)) := by
  dsimp only [fig8ToSessOps, inlOpsRed, instDynRed, inlOpsExtRed]
  simp only [fig8ToSess_instDynComp]

end Fig8ExtToSessExt

/-! ## §2. Extended `.pt` Sampler Commutation (`DropSamplePtBridge`) -/

section DropSamplePtBridge

private def extPtSampFn {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₀ : Iface (atomicSig ℓ Pt) T} {J : Iface (atomicSig ℓ Pt) T'}
    (f : SampFn (withBaseSmp J)) : SampFn (withAtomicSmp I₀)
  | .bool, x => f .bool x | .index n, x => f (.index n) x
  | .base .bv128, x => f (.base .bv128) x | .base .bv256, x => f (.base .bv256) x
  | .base .bv512, x => f (.base .bv512) x
  | .base .pt, x => (atomicSamplers ℓ Pt).samp (.base .pt) x

private def reSampStbl {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (f : SampFn I) (stbl : SampQTbl I T') : SampQTbl (reSampI I f) T' :=
  fun s => match stbl s with | none => none | some sq => some { q := sq.q, dec := sq.dec }

private theorem isSome_reSampStbl {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (f : SampFn I) (stbl : SampQTbl I T') (s : I.smp.Samp) :
    (reSampStbl f stbl s).isSome = (stbl s).isSome := by
  dsimp only [reSampStbl]; cases stbl s <;> rfl

section ToLiftF
variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)}
  {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I₀ : Iface (atomicSig ℓ Pt) T}
  (fPt : SampFn (withAtomicSmp I₀)) (Emb : TEmbed T T') (tbl : OpQTbl O T')
  (stbl : SampQTbl (withAtomicSmp I₀) T')

local notation "sSig" => atomicSig ℓ Pt
local notation "J_re" => withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)

private def toLiftF : {Γ : List (Ty sSig)} → {t : Ty sSig} →
    Comp O (withOpQ (withAtomicSmp I₀) Emb tbl stbl) Γ t → Comp O J_re Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (toLiftF c) (toLiftF k)
  | _, _, .ite b c d => .ite b (toLiftF c) (toLiftF d)
  | _, _, .caseOpt e n s => .caseOpt e (toLiftF n) (toLiftF s)
  | _, _, .caseSum e l r => .caseSum e (toLiftF l) (toLiftF r)
  | _, _, .sample s e => .sample (I := J_re) s e
  | _, _, .query qg e =>
      match qg with
      | Sum.inl g => .query (I := J_re) (Sum.inl g) e
      | Sum.inr (Sum.inl ⟨s, hs⟩) =>
          .query (I := J_re) (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl fPt stbl s).trans hs⟩)) e
      | Sum.inr (Sum.inr g) => .query (I := J_re) (Sum.inr (Sum.inr g)) e
  | _, _, .iter n e body => .iter n e (toLiftF body)
  | _, _, .findM K l p => .findM K l (toLiftF p)
  | _, _, .anyM K l p => .anyM K l (toLiftF p)
  | _, _, .mapM K l g => .mapM K l (toLiftF g)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (toLiftF p) mk
  | _, _, .foldM K l z g => .foldM K l z (toLiftF g)

private theorem toLiftF_renameM {Γ Δ : List (Ty sSig)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty sSig} (d : Comp O (withOpQ (withAtomicSmp I₀) Emb tbl stbl) Γ t) :
    toLiftF fPt Emb tbl stbl (d.renameM ξ) = (toLiftF fPt Emb tbl stbl d).renameM ξ := by
  induction d generalizing Δ with
  | ret _ | sample _ _ => rfl
  | query qg _ => rcases qg with _ | (⟨_, _⟩ | _) <;> rfl
  | _ => simp only [Comp.renameM, toLiftF, *]

private theorem toLiftF_liftE {Γ : List (Ty sSig)} {t : Ty sSig} (e : Expr O Γ t) :
    toLiftF fPt Emb tbl stbl (liftE (withAtomicSmp I₀) Emb tbl stbl e) =
      liftE (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih =>
    dsimp only [liftE]; split_ifs
    · dsimp only [toLiftF]; rw [ih]; rfl
    · unfold guardQ; split_ifs <;> simp [toLiftF, ih]
  | _ => dsimp only [liftE, guardQ]; split_ifs <;> simp [toLiftF, Comp.wk1, Comp.wk2, toLiftF_renameM, *]

private theorem toLiftF_liftC {Γ : List (Ty sSig)} {t : Ty sSig}
    (c : Comp O (withAtomicSmp I₀) Γ t) :
    toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I₀) Emb tbl stbl c) =
      liftC (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl) (reSampC fPt c) := by
  induction c with
  | ret e => exact toLiftF_liftE fPt Emb tbl stbl e
  | bind _ _ ihc ihk => simp [reSampC, liftC, toLiftF, ihc, ihk]
  | sample s e =>
    dsimp only [reSampC, liftC, guardQ]
    have hq : @qFree _ O _ _ tbl _ ((reSampI (withAtomicSmp I₀) fPt).smp.sDom s) e = qFree tbl e := rfl
    have hsEq := isSome_reSampStbl fPt stbl s
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true (hsEq.trans hs)), hq]
      cases hqb : qFree tbl e <;> simp [toLiftF, toLiftF_liftE] <;> rfl
    · rw [dite_eq_right_of_eq_false (eq_false hs),
        dite_eq_right_of_eq_false (eq_false (by rw [hsEq]; exact hs)), hq]
      cases hqb : qFree tbl e <;> simp [toLiftF, toLiftF_liftE] <;> rfl
  | query g e =>
    dsimp only [reSampC, liftC, guardQ]
    have hq : @qFree _ O _ _ tbl _ ((reSampI (withAtomicSmp I₀) fPt).dom g) e = qFree tbl e := rfl
    rw [hq]; cases hqb : qFree tbl e <;> simp [toLiftF, toLiftF_liftE] <;> rfl
  | _ => dsimp only [reSampC, liftC]; split_ifs <;> simp [toLiftF, Comp.wk1, toLiftF_liftE, toLiftF_renameM, *]

private theorem cost_toLiftF_eq {Γ : List (Ty sSig)} {t : Ty sSig}
    (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t) :
    (toLiftF fPt Emb tbl stbl d).cost = d.cost := by
  induction d with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with _ | (⟨_, _⟩ | _) <;> rfl
  | _ => simp only [toLiftF, Comp.cost, *]

end ToLiftF

section TagFwd
variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)}
  {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I₀ : Iface (atomicSig ℓ Pt) T}
  {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl (withAtomicSmp I₀) T'}
  (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))

local notation "sSig" => atomicSig ℓ Pt
local notation "J_src" => withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
  (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl)
local notation "J_dst" => reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f

private abbrev mapTag : (J_src).Tag → (J_dst).Tag
  | .inl g => .inl g
  | .inr (.inl ⟨s, hs⟩) => .inr (.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)
  | .inr (.inr g) => .inr (.inr g)

private def ansLiftF (Ans : AnsPred J_dst) : AnsPred J_src
  | .inl g, x, y => Ans (.inl g) x y
  | .inr (.inl ⟨s, hs⟩), x, y => Ans (mapTag f (.inr (.inl ⟨s, hs⟩))) x y
  | .inr (.inr g), x, y => Ans (.inr (.inr g)) x y

private def liftPtEC' (EC : ExtCodeC O J_dst) : ExtCodeC O J_src where
  ite := EC.ite; iteLen := EC.iteLen; iteReq := EC.iteReq
  caseOpt := EC.caseOpt; caseOptLen := EC.caseOptLen; caseOptReq := EC.caseOptReq
  caseSum := EC.caseSum; caseSumLen := EC.caseSumLen; caseSumReq := EC.caseSumReq
  iter := EC.iter; iterLen := EC.iterLen; iterReq := EC.iterReq
  findM := EC.findM; findMLen := EC.findMLen; findMReq := EC.findMReq
  anyM := EC.anyM; anyMLen := EC.anyMLen; anyMReq := EC.anyMReq
  mapM := EC.mapM; mapMLen := EC.mapMLen; mapMReq := EC.mapMReq
  consumeFirstM := EC.consumeFirstM; consumeFirstMLen := EC.consumeFirstMLen; consumeFirstMReq := EC.consumeFirstMReq
  foldM := EC.foldM; foldMLen := EC.foldMLen; foldMReq := EC.foldMReq
  sample
    | .bool, ge, le => EC.sample .bool ge le | .index n, ge, le => EC.sample (.index n) ge le
    | .base .bv128, ge, le => EC.sample (.base .bv128) ge le | .base .bv256, ge, le => EC.sample (.base .bv256) ge le
    | .base .bv512, ge, le => EC.sample (.base .bv512) ge le | .base .pt, _, _ => fun _ _ _ => []
  sampleLen
    | .bool, le => EC.sampleLen .bool le | .index n, le => EC.sampleLen (.index n) le
    | .base .bv128, le => EC.sampleLen (.base .bv128) le | .base .bv256, le => EC.sampleLen (.base .bv256) le
    | .base .bv512, le => EC.sampleLen (.base .bv512) le | .base .pt, _ => 0
  sampleReq
    | .bool, re => EC.sampleReq .bool re | .index n, re => EC.sampleReq (.index n) re
    | .base .bv128, re => EC.sampleReq (.base .bv128) re | .base .bv256, re => EC.sampleReq (.base .bv256) re
    | .base .bv512, re => EC.sampleReq (.base .bv512) re | .base .pt, _ => 0
  sampX
    | .bool, x => EC.sampX .bool x | .index n, x => EC.sampX (.index n) x
    | .base .bv128, x => EC.sampX (.base .bv128) x | .base .bv256, x => EC.sampX (.base .bv256) x
    | .base .bv512, x => EC.sampX (.base .bv512) x | .base .pt, _ => 0
  query g ge le := EC.query (mapTag f g) ge le
  queryLen g le := EC.queryLen (mapTag f g) le
  queryReq g re := EC.queryReq (mapTag f g) re
  queryX
    | .inl g, x => EC.queryX (.inl g) x
    | .inr (.inl ⟨s, hs⟩), x => EC.queryX (mapTag f (.inr (.inl ⟨s, hs⟩))) x
    | .inr (.inr g), x => EC.queryX (.inr (.inr g)) x

private def tagFwd : QueryImpl (unifSpec + wireSpec J_src) (OracleComp (unifSpec + wireSpec J_dst))
  | .inl u => liftM ((unifSpec + wireSpec J_dst).query (.inl u))
  | .inr ⟨.inl g, x⟩ => liftM ((unifSpec + wireSpec J_dst).query (.inr ⟨.inl g, x⟩))
  | .inr ⟨.inr (.inl ⟨s, hs⟩), x⟩ =>
      liftM ((unifSpec + wireSpec J_dst).query (.inr ⟨.inr (.inl ⟨s, (isSome_reSampStbl _ stbl s).symm.trans hs⟩), x⟩))
  | .inr ⟨.inr (.inr g), x⟩ => liftM ((unifSpec + wireSpec J_dst).query (.inr ⟨.inr (.inr g), x⟩))

private theorem simulateQ_tagFwd_bind {α : Type} (q : (unifSpec + wireSpec J_src).Domain)
    (mx : (unifSpec + wireSpec J_src).Range q → OracleComp (unifSpec + wireSpec J_src) α) :
    simulateQ (tagFwd (O := O) f) (liftM ((unifSpec + wireSpec J_src).query q) >>= mx) =
      tagFwd (O := O) f q >>= fun v => simulateQ (tagFwd (O := O) f) (mx v) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]; rfl

private theorem support_tagFwd_eq {β : Type} (M : OracleComp (unifSpec + wireSpec J_src) β) :
    support (simulateQ (tagFwd (O := O) f) M) = support M := by
  have hmem : ∀ {ιQ : Type} {S : OracleSpec ιQ} (q₀ : S.Domain) (a : S.Range q₀),
      a ∈ support (liftM (OracleSpec.query q₀) : OracleComp S _) := fun _ a => by
    rw [support_liftM]; exact ⟨a, rfl⟩
  induction M using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q mx ih =>
    rw [simulateQ_tagFwd_bind]
    rcases q with u | ⟨g | (⟨s, hs⟩ | g), x⟩ <;>
    · dsimp only [tagFwd]; ext z; rw [mem_support_bind_iff, mem_support_bind_iff]
      exact ⟨fun ⟨a, _, ha⟩ => ⟨a, hmem _ a, (ih a) ▸ ha⟩,
             fun ⟨a, _, ha⟩ => ⟨a, hmem _ a, (ih a).symm ▸ ha⟩⟩

open Classical in
private theorem ansGuard_tagFwd_run (Ans : AnsPred J_dst) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J_src) α) :
    (simulateQ (ansGuard J_dst Ans) (simulateQ (tagFwd (O := O) f) oa)).run =
      simulateQ (tagFwd (O := O) f) (simulateQ (ansGuard J_src (ansLiftF f Ans)) oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [OptionT.run_pure]
  | query_bind q mx ih =>
    have hite : ∀ (p q : Prop) [Decidable p] [Decidable q] (_ : p = q)
        (a : OracleComp (unifSpec + wireSpec J_dst) (Option α))
        (b : OracleComp (unifSpec + wireSpec J_src) (Option α)),
        a = simulateQ (tagFwd (O := O) f) b →
        (if p then a else pure none) = simulateQ (tagFwd (O := O) f) (if q then b else pure none) := by
      intro p _ _ _ h a b hab; subst h; by_cases hp : p <;> simp [hp, hab]
    have hL0 := congrArg (fun z => (simulateQ (ansGuard J_dst Ans) z).run) (simulateQ_tagFwd_bind f q mx)
    rcases q with u | ⟨g, x⟩
    · have hL := hL0.trans (run_simulateQ_ansGuard_inl Ans u _)
      have hR := (congrArg (simulateQ (tagFwd (O := O) f))
        (run_simulateQ_ansGuard_inl (ansLiftF f Ans) u mx)).trans (simulateQ_tagFwd_bind f (.inl u) _)
      exact hL.trans ((bind_congr ih).trans hR.symm)
    · have hR := (congrArg (simulateQ (tagFwd (O := O) f))
        (run_simulateQ_ansGuard_inr (ansLiftF f Ans) g x mx)).trans (simulateQ_tagFwd_bind f (.inr ⟨g, x⟩) _)
      rw [hL0, hR]
      rcases g with g | (⟨s, hs⟩ | g) <;>
      · dsimp only [tagFwd, ansLiftF]
        refine (run_simulateQ_ansGuard_inr Ans _ _ _).trans (bind_congr fun y => ?_)
        exact hite _ _ rfl _ _ (ih y)

private theorem gsupp_tagFwd_eq (Ans : AnsPred J_dst) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J_src) α) :
    gsupp J_dst Ans (simulateQ (tagFwd (O := O) f) oa) = gsupp J_src (ansLiftF f Ans) oa := by
  dsimp only [gsupp]; rw [ansGuard_tagFwd_run, support_tagFwd_eq]

private theorem ansLiftF_finiteAll {Ans : AnsPred J_dst} (hfin : GsuppFiniteAll J_dst Ans) :
    GsuppFiniteAll J_src (ansLiftF f Ans) := fun {α} oa => by
  rw [← gsupp_tagFwd_eq f Ans oa]; exact hfin (simulateQ (tagFwd (O := O) f) oa)

private theorem wireCoins_tagFwd {α : Type} (p : ProbComp α) :
    simulateQ (wireCoins J_dst) p = simulateQ (tagFwd (O := O) f) (simulateQ (wireCoins J_src) p) := by
  rw [← QueryImpl.simulateQ_compose]; congr 1

private theorem wireEval_dropSamplePt_eq_tagFwd {Γ : List (Ty sSig)} {t : Ty sSig}
    (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
    (hd : noSamp isSamplePt d = true) (ρ : Env Γ) :
    wireEval (reSampC f (dropSamplePtC d hd)) ρ =
      simulateQ (tagFwd (O := O) f) (wireEval (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ) := by
  have hIter : ∀ {t : Ty sSig} (g₁ : t.denote → OracleComp (unifSpec + wireSpec J_dst) t.denote)
      (g₂ : t.denote → OracleComp (unifSpec + wireSpec J_src) t.denote),
      (∀ a, g₁ a = simulateQ (tagFwd (O := O) f) (g₂ a)) →
      ∀ n a, ReductionDsl.iterM g₁ n a = simulateQ (tagFwd (O := O) f) (ReductionDsl.iterM g₂ n a) := by
    intro _ g₁ g₂ hg n; induction n with
    | zero => intro _; simp [ReductionDsl.iterM]
    | succ _ ih => intro a; simp only [ReductionDsl.iterM, hg a, simulateQ_bind]; exact bind_congr ih
  have hFind : ∀ {t : Ty sSig} (p₁ : t.denote → OracleComp _ Bool) (p₂ : t.denote → OracleComp _ Bool),
      (∀ x, p₁ x = simulateQ (tagFwd (O := O) f) (p₂ x)) →
      ∀ xs, ReductionDsl.findML p₁ xs = simulateQ (tagFwd (O := O) f) (ReductionDsl.findML p₂ xs) := by
    intro _ p₁ p₂ hp xs; induction xs with
    | nil => simp [ReductionDsl.findML]
    | cons x _ ih => simp only [ReductionDsl.findML, hp x, simulateQ_bind]; exact bind_congr fun b => by cases b <;> simp [ih]
  have hAny : ∀ {t : Ty sSig} (p₁ : t.denote → OracleComp _ Bool) (p₂ : t.denote → OracleComp _ Bool),
      (∀ x, p₁ x = simulateQ (tagFwd (O := O) f) (p₂ x)) →
      ∀ xs, ReductionDsl.anyML p₁ xs = simulateQ (tagFwd (O := O) f) (ReductionDsl.anyML p₂ xs) := by
    intro _ p₁ p₂ hp xs; induction xs with
    | nil => simp [ReductionDsl.anyML]
    | cons x _ ih => simp only [ReductionDsl.anyML, hp x, simulateQ_bind]; exact bind_congr fun b => by cases b <;> simp [ih]
  have hMap : ∀ {t u : Ty sSig} (g₁ : t.denote → OracleComp _ u.denote) (g₂ : t.denote → OracleComp _ u.denote),
      (∀ x, g₁ x = simulateQ (tagFwd (O := O) f) (g₂ x)) →
      ∀ xs, ReductionDsl.mapML g₁ xs = simulateQ (tagFwd (O := O) f) (ReductionDsl.mapML g₂ xs) := by
    intro _ _ g₁ g₂ hg xs; induction xs with
    | nil => simp [ReductionDsl.mapML]
    | cons x _ ih => simp only [ReductionDsl.mapML, hg x, simulateQ_bind]; exact bind_congr fun _ => by simp [ih]
  have hCfm : ∀ {t : Ty sSig} (p₁ : t.denote → OracleComp _ Bool) (p₂ : t.denote → OracleComp _ Bool)
      (mk : t.denote → t.denote), (∀ x, p₁ x = simulateQ (tagFwd (O := O) f) (p₂ x)) →
      ∀ xs, ReductionDsl.consumeFirstML p₁ mk xs = simulateQ (tagFwd (O := O) f) (ReductionDsl.consumeFirstML p₂ mk xs) := by
    intro _ p₁ p₂ _ hp xs; induction xs with
    | nil => simp [ReductionDsl.consumeFirstML]
    | cons x _ ih =>
      simp only [ReductionDsl.consumeFirstML, hp x, simulateQ_bind]
      exact bind_congr fun b => by cases b <;> simp [ih]
  have hFold : ∀ {t u : Ty sSig} (g₁ : t.denote → u.denote → OracleComp _ u.denote)
      (g₂ : t.denote → u.denote → OracleComp _ u.denote),
      (∀ x acc, g₁ x acc = simulateQ (tagFwd (O := O) f) (g₂ x acc)) →
      ∀ xs z0, ReductionDsl.foldML g₁ z0 xs = simulateQ (tagFwd (O := O) f) (ReductionDsl.foldML g₂ z0 xs) := by
    intro _ _ g₁ g₂ hg xs; induction xs with
    | nil => intro _; simp [ReductionDsl.foldML]
    | cons x _ ih => intro z0; simp only [ReductionDsl.foldML, hg x z0, simulateQ_bind]; exact bind_congr ih
  induction d with
  | ret _ => simp [dropSamplePtC, reSampC, toLiftF, wireEval]
  | query g e =>
    rcases g with g | (⟨s, hs⟩ | g)
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd (O := O) f) (Sum.inr ⟨Sum.inl g, e.eval ρ⟩)).symm
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd (O := O) f)
        (Sum.inr ⟨Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl _ stbl s).trans hs⟩), e.eval ρ⟩)).symm
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd (O := O) f) (Sum.inr ⟨Sum.inr (Sum.inr g), e.eval ρ⟩)).symm
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact wireCoins_tagFwd f _ | (solve | cases hd)
  | bind _ _ ihc ihk =>
    simp only [dropSamplePtC, reSampC, toLiftF, wireEval, ihc _ ρ, simulateQ_bind]
    exact bind_congr fun x => ihk _ (.cons x ρ)
  | ite _ _ _ ihc ihd => simp only [dropSamplePtC, reSampC, toLiftF, wireEval]; split_ifs <;> [exact ihc _ ρ; exact ihd _ ρ]
  | caseOpt e _ _ ihn ihs => simp only [dropSamplePtC, reSampC, toLiftF, wireEval]; cases e.eval ρ <;> [exact ihn _ ρ; exact ihs _ _]
  | caseSum e _ _ ihl ihr => simp only [dropSamplePtC, reSampC, toLiftF, wireEval]; cases e.eval ρ <;> [exact ihl _ _; exact ihr _ _]
  | iter n e _ ih => exact hIter _ _ (fun a => ih hd (.cons a ρ)) n (e.eval ρ)
  | findM K l _ ih => exact hFind _ _ (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | anyM K l _ ih => exact hAny _ _ (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | mapM K l _ ih => exact hMap _ _ (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | consumeFirstM K l _ mk ih => exact hCfm _ _ (fun x => mk.eval (.cons x ρ)) (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | foldM K l z _ ih => exact hFold _ _ (fun x acc => ih hd (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)

private theorem gsupp_dropSamplePt_iter (Ans : AnsPred J_dst) {Γ : List (Ty sSig)} {t : Ty sSig}
    (e : Expr O Γ t) (body : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) (t :: Γ) t)
    (hd : noSamp isSamplePt body = true) (ρ : Env Γ) (j : ℕ) :
    gsupp J_dst Ans (ReductionDsl.iterM (fun a => wireEval (reSampC f (dropSamplePtC body hd)) (.cons a ρ)) j (e.eval ρ)) =
      gsupp J_src (ansLiftF f Ans) (ReductionDsl.iterM (fun a => wireEval (toLiftF _ Emb tbl stbl body) (.cons a ρ)) j (e.eval ρ)) := by
  have hw := wireEval_dropSamplePt_eq_tagFwd f (.iter j e body) hd ρ
  dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval] at hw; rw [hw, gsupp_tagFwd_eq f Ans]

private theorem gsupp_dropSamplePt_fold (Ans : AnsPred J_dst) {Γ : List (Ty sSig)} {t u : Ty sSig}
    (l : Expr O Γ t.list) (z : Expr O Γ u)
    (g : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) (t :: u :: Γ) u)
    (hd : noSamp isSamplePt g = true) (ρ : Env Γ) (j : ℕ) :
    gsupp J_dst Ans (ReductionDsl.foldML (fun x acc => wireEval (reSampC f (dropSamplePtC g hd)) (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)) =
      gsupp J_src (ansLiftF f Ans) (ReductionDsl.foldML (fun x acc => wireEval (toLiftF _ Emb tbl stbl g) (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)) := by
  have hw := wireEval_dropSamplePt_eq_tagFwd f (.foldM j (.take (.nat j) l) z g) hd ρ
  dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval, Expr.eval] at hw
  simp only [List.take_take, min_self] at hw; rw [hw, gsupp_tagFwd_eq f Ans]

private theorem compFitsW_dropSamplePt_iff_toLiftF {w : ℕ} (enc : (b : (sSig).Base) → (sSig).den b → List Bool)
    (Ans : AnsPred J_dst) {Γ : List (Ty sSig)} {t : Ty sSig}
    (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
    (hd : noSamp isSamplePt d = true) (ρ : Env Γ) :
    compFitsW w enc Ans (reSampC f (dropSamplePtC d hd)) ρ ↔
      compFitsW w enc (ansLiftF f Ans) (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ := by
  induction d with
  | ret _ => exact Iff.rfl
  | query g _ => rcases g with _ | (⟨_, _⟩ | _) <;> exact Iff.rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Iff.rfl | (solve | cases hd)
  | bind c _ ihc ihk =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    rw [wireEval_dropSamplePt_eq_tagFwd f c (Bool.and_eq_true_iff.mp hd).1 ρ, gsupp_tagFwd_eq f Ans]
    exact and_congr (ihc _ ρ) (forall_congr' fun x => imp_congr_right fun _ => and_congr_right fun _ => ihk _ (.cons x ρ))
  | ite _ _ _ ihc ihd =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    exact and_congr_right fun _ => by split_ifs <;> [exact ihc _ ρ; exact ihd _ ρ]
  | caseOpt e _ _ ihn ihs =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    exact and_congr_right fun _ => by cases e.eval ρ <;> [exact ihn _ ρ; exact ihs _ _]
  | caseSum e _ _ ihl ihr =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    exact and_congr_right fun _ => by cases e.eval ρ <;> [exact ihl _ _; exact ihr _ _]
  | iter _ e body ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    simp only [gsupp_dropSamplePt_iter f Ans e body hd ρ, ih hd]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]; simp only [ih hd]
  | foldM _ l z g ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    simp only [gsupp_dropSamplePt_fold f Ans l z g hd ρ, ih hd]

private theorem exactX_dropSamplePt_eq_toLiftF (Ans : AnsPred J_dst) (E : ExtCode O) (EC : ExtCodeC O J_dst)
    {Γ : List (Ty sSig)} {t : Ty sSig}
    (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
    (hd : noSamp isSamplePt d = true) (ρ : Env Γ) :
    exactX Ans E EC (reSampC f (dropSamplePtC d hd)) ρ =
      exactX (ansLiftF f Ans) E (liftPtEC' f EC) (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ := by
  induction d with
  | ret _ => rfl
  | query g _ => rcases g with _ | (⟨_, _⟩ | _) <;> rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | (solve | cases hd)
  | bind c _ ihc ihk =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    rw [ihc _ ρ, wireEval_dropSamplePt_eq_tagFwd f c (Bool.and_eq_true_iff.mp hd).1 ρ, gsupp_tagFwd_eq f Ans]
    simp only [ihk]
  | ite _ _ _ ihc ihd => dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]; rw [ihc _ ρ, ihd _ ρ]
  | caseOpt e _ _ ihn ihs =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    cases e.eval ρ <;> simp only [Option.elim_none, Option.elim_some, ihn _ ρ, ihs]
  | caseSum e _ _ ihl ihr =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    cases e.eval ρ <;> simp only [Sum.elim_inl, Sum.elim_inr, ihl, ihr]
  | iter _ e body ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    simp only [gsupp_dropSamplePt_iter f Ans e body hd ρ, ih hd]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]; simp only [ih hd]
  | foldM _ l z g ih =>
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    simp only [gsupp_dropSamplePt_fold f Ans l z g hd ρ, ih hd]

private theorem compNodes_dropSamplePt_eq_toLiftF {Γ : List (Ty sSig)} {t : Ty sSig}
    (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
    (hd : noSamp isSamplePt d = true) :
    compNodes (reSampC f (dropSamplePtC d hd)) =
      compNodes (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) := by
  induction d with
  | ret _ => rfl
  | query g _ => rcases g with _ | (⟨_, _⟩ | _) <;> rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | (solve | cases hd)
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [dropSamplePtC, reSampC, toLiftF, compNodes, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => simp only [dropSamplePtC, reSampC, toLiftF, compNodes, ih hd]

end TagFwd

private theorem maxLIdsC_reSampC_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t) :
    maxLIdsC (reSampC f c) = maxLIdsC c := by
  induction c <;> simp only [reSampC, maxLIdsC, *] <;> rfl

end DropSamplePtBridge

/-! ## §3. Unified `liftReC` Transfers for `elimDynComp` (`noLIdsC = true`) -/

section LiftReElimDyn

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)

private theorem liftReC_elimDynComp_transfers (hWin : RAMWordWindow w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ t)
    (hno : noLIdsC c = true) :
    let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let c_elim := liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp LiftF c)
    let c_inst := liftReC C K Dh encPt encT decT lam I hw0 (instDynComp LiftF idA idB c)
    (∀ ρ : Env Γ, wireEval c_elim (appendEnv ρ (.cons (idA, idB) .nil)) = wireEval c_inst ρ) ∧
    (∀ ρ : Env Γ, compFitsW w (aEnc ℓ Pt) Ans c_inst ρ →
      compFitsW w (aEnc ℓ Pt) Ans c_elim (appendEnv ρ (.cons (idA, idB) .nil))) ∧
    (∀ ρ : Env Γ, exactX Ans E_sess EC_re c_elim (appendEnv ρ (.cons (idA, idB) .nil)) ≤
      exactX Ans E_sess EC_re c_inst ρ) ∧
    compNodes c_elim ≤ 9 * compNodes c_inst ∧
    c_elim.cost ≤ c_inst.cost := by
  intro LiftF f E_sess EC_re c_elim c_inst
  let L_s := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let emb := pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt W I
  let J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let fPt : SampFn (withAtomicSmp I) := extPtSampFn (I₀ := I) f
  let I_f := reSampI (withAtomicSmp I) fPt
  let stbl_f := reSampStbl fPt stbl
  let c_sess := inlOpsExtC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
    (inlOpsExtC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c)
  let c_f : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I_f Γ t := reSampC fPt c_sess
  have hmax0 : maxLIdsC c_f = 0 := by
    rw [maxLIdsC_reSampC_eq]; apply maxLIdsC_eq_zero_of_noLIds
    rw [noLIdsC_inlOpsExtC, noLIdsC_inlOpsExtC]; exact hno
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fun _ => rfl
  have hElimEq : toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I) Emb tbl stbl
        (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))) =
      liftC I_f Emb tbl stbl_f (elimDynComp L_s c_f) := by
    rw [fig8ToSess_elimDynComp K decT c, toLiftF_liftC, reSampC_elimDynComp]
  have hInstEq : toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I) Emb tbl stbl
        (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))) =
      liftC I_f Emb tbl stbl_f (instDynComp L_s idA idB c_f) := by
    rw [fig8ToSess_instDynComp K decT idA idB c, toLiftF_liftC, reSampC_instDynComp]
  let d_elim := liftC (withAtomicSmp I) Emb tbl stbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))
  let hd_elim := noSamplePt_liftC W I tbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))
  let d_inst := liftC (withAtomicSmp I) Emb tbl stbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))
  let hd_inst := noSamplePt_liftC W I tbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))
  have hc_elim : c_elim = reSampC f (dropSamplePtC (J := J) d_elim hd_elim) := rfl
  have hc_inst : c_inst = reSampC f (dropSamplePtC (J := J) d_inst hd_inst) := rfl
  refine ⟨fun ρ => ?_, fun ρ hfit => ?_, fun ρ => ?_, ?_, ?_⟩
  · rw [hc_elim, hc_inst, wireEval_dropSamplePt_eq_tagFwd f d_elim hd_elim _,
      wireEval_dropSamplePt_eq_tagFwd f d_inst hd_inst _, hElimEq, hInstEq,
      wireEval_liftC_elimDynComp_eq emb I_f Emb tbl stbl_f hTbl idA idB c_f ρ]
  · rw [hc_inst, compFitsW_dropSamplePt_iff_toLiftF f (aEnc ℓ Pt) Ans d_inst hd_inst ρ, hInstEq] at hfit
    rw [hc_elim, compFitsW_dropSamplePt_iff_toLiftF f (aEnc ℓ Pt) Ans d_elim hd_elim _, hElimEq]
    exact compFitsW_liftC_elimDynComp emb hWin I_f Emb tbl stbl_f hTbl (ansLiftF f Ans) idA idB c_f ρ hfit
  · rw [hc_elim, hc_inst, exactX_dropSamplePt_eq_toLiftF f Ans E_sess EC_re d_elim hd_elim _,
      exactX_dropSamplePt_eq_toLiftF f Ans E_sess EC_re d_inst hd_inst _, hElimEq, hInstEq]
    have hle := exactX_liftC_elimDynComp_le emb I_f Emb tbl stbl_f hTbl (ansLiftF f Ans)
      (ansLiftF_finiteAll f hfin) E_sess (liftPtEC' f EC_re) idA idB c_f ρ
    rwa [hmax0, Nat.mul_zero, Nat.add_zero] at hle
  · rw [hc_elim, hc_inst, compNodes_dropSamplePt_eq_toLiftF f d_elim hd_elim,
      compNodes_dropSamplePt_eq_toLiftF f d_inst hd_inst, hElimEq, hInstEq]
    exact compNodes_liftC_elimDynComp_le emb I_f Emb tbl stbl_f hTbl idA idB c_f
  · rw [hc_elim, hc_inst, cost_reSampC, cost_reSampC,
      dropSamplePtC_cost (J := J) d_elim hd_elim, dropSamplePtC_cost (J := J) d_inst hd_inst,
      ← cost_toLiftF_eq fPt Emb tbl stbl d_elim, ← cost_toLiftF_eq fPt Emb tbl stbl d_inst, hElimEq, hInstEq]
    have hle := cost_liftC_elimDynComp_le emb I_f Emb tbl stbl_f hTbl idA idB c_f
    rwa [hmax0, Nat.mul_zero, Nat.add_zero] at hle

end LiftReElimDyn

/-! ## §4. Phase Wrappers, Echo Evaluation, Query Equalities, & Generic `DFSimPkg → NatCodecHolesRB` -/

private theorem dynFsNodes_fits7 : 7 * (9 * (32 * fig8SrcNodes) + 32) + 4 ≤ 2 ^ 36 := by
  simp only [fig8SrcNodes]; bound_solve

private theorem expr_renameM_cost {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {u : Ty S}
    (ξ : ∀ ⦃v⦄, Var Γ v → Var Δ v) (e : Expr O Γ u) : (e.renameM ξ).cost = e.cost := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]

private theorem comp_renameM_cost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {u : Ty S} (ξ : ∀ ⦃v⦄, Var Γ v → Var Δ v) (cm : Comp O I Γ u) :
    (cm.renameM ξ).cost = cm.cost := by
  induction cm generalizing Δ <;> simp only [Comp.renameM, Comp.cost, expr_renameM_cost, *]

section WrapPhases

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
  {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}

private def wrapInit {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    Comp O J [dynInTy .unit] (Ty.prod .unit (Ty.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
    (.bind (c.renameM ren2) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))

private def wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) :
    Comp O J [Ty.prod σ (IdsT ℓ Pt), Q] (Ty.prod R (Ty.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
    (.bind (c.renameM ren3) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))

private def wrapFin {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) : Comp O J [Ty.prod σ (IdsT ℓ Pt), .bool] .bool :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (c.renameM ren3)))

private theorem compNodes_wrapInit {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    compNodes (wrapInit c) ≤ compNodes c + 32 := by
  dsimp only [wrapInit, dynInTy, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2]
  rw [compNodes_renameM]; bound_solve

private theorem compNodes_wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) :
    compNodes (wrapHdl c) ≤ compNodes c + 32 := by
  dsimp only [wrapHdl, compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v3]
  rw [compNodes_renameM]; bound_solve

private theorem compNodes_wrapFin {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) :
    compNodes (wrapFin c) ≤ compNodes c + 32 := by
  dsimp only [wrapFin, compNodes, exprNodes, Expr.v0, Expr.v2]
  rw [compNodes_renameM]; bound_solve

private theorem cost_wrapInit {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    (wrapInit c).cost ≤ c.cost + 32 := by
  dsimp only [wrapInit, dynInTy, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  rw [comp_renameM_cost]; bound_solve

private theorem cost_wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) :
    (wrapHdl c).cost ≤ c.cost + 32 := by
  dsimp only [wrapHdl, Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v3]
  rw [comp_renameM_cost]; bound_solve

private theorem cost_wrapFin {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) :
    (wrapFin c).cost ≤ c.cost + 32 := by
  dsimp only [wrapFin, Comp.cost, Expr.cost, Expr.v0, Expr.v2]
  rw [comp_renameM_cost]; bound_solve

private theorem ren2_get (idA idB : IdentityKey) (ρTail : Env [dynInTy (ℓ := ℓ) (Pt := Pt) .unit])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [.unit, IdsT ℓ Pt] u) :
    (Env.cons () (.cons (idA, idB) ρTail)).get (ren2 v) =
      (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)).get v := by
  rcases v with _ | ⟨_ | v⟩ <;> first | rfl | (solve | cases v)

private theorem ren3_get {σ bTy : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (s₀ : σ.denote) (qv : bTy.denote) (ρTail : Env [Ty.prod σ (IdsT ℓ Pt), bTy])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [σ, bTy, IdsT ℓ Pt] u) :
    (Env.cons s₀ (.cons qv (.cons (idA, idB) ρTail))).get (ren3 v) =
      (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)).get v := by
  rcases v with _ | ⟨_ | ⟨_ | v⟩⟩ <;> first | rfl | (solve | cases v)

private theorem wireEval_wrapInit {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    wireEval (wrapInit c) (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) =
      (wireEval c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)) >>=
        fun v => pure (v.1, (v.2, (idA, idB)))) := by
  simp only [wrapInit, wireEval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_cons_zero, env_get_cons_succ, pure_bind]
  rw [wireEval_renameM_eq ren2 c (ren2_get idA idB _)]

private theorem wireEval_wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote) :
    wireEval (wrapHdl c) (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) =
      (wireEval c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)) >>=
        fun v => pure (v.1, (v.2, (idA, idB)))) := by
  simp only [wrapHdl, wireEval, Expr.eval, Expr.v0, Expr.v2, Expr.v3, env_get_cons_zero, env_get_cons_succ, pure_bind]
  rw [wireEval_renameM_eq ren3 c (ren3_get idA idB s₀ qv _)]

private theorem compFitsW_wrapInit {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ))
    (hc : compFitsW w (aEnc ℓ Pt) Ans c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)))
    (hOut : ∀ v ∈ gsupp J Ans (wireEval c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil))),
      ValFitsW w (aEnc ℓ Pt) σ v.2) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapInit c) (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) := by
  dsimp only [wrapInit, compFitsW, exprFitsW]
  refine ⟨trivial, fun x₁ hx₁ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v0, env_get_cons_zero] at hx₁; cases mem_gsupp_pure hx₁
  refine ⟨valFitsW_idsT hw9 idA idB, trivial, fun x₂ hx₂ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v1, env_get_cons_zero, env_get_cons_succ] at hx₂; cases mem_gsupp_pure hx₂
  refine ⟨trivial, (compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren2 c (ren2_get idA idB _)).mpr hc, fun v hv => ?_⟩
  rw [wireEval_renameM_eq ren2 c (ren2_get idA idB _)] at hv
  exact ⟨⟨trivial, hOut v hv⟩, ⟨trivial, trivial, trivial⟩⟩

private theorem compFitsW_wrapHdl {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J)
    {σ Q R : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote)
    (hsVal : ValFitsW w (aEnc ℓ Pt) σ s₀) (hqVal : ValFitsW w (aEnc ℓ Pt) Q qv)
    (hc : compFitsW w (aEnc ℓ Pt) Ans c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)))
    (hOut : ∀ v ∈ gsupp J Ans (wireEval c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil))),
      ValFitsW w (aEnc ℓ Pt) (Ty.prod R σ) v) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapHdl c)
      (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) := by
  dsimp only [wrapHdl, compFitsW, exprFitsW]
  refine ⟨trivial, fun x₁ hx₁ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v0, env_get_cons_zero] at hx₁; cases mem_gsupp_pure hx₁
  refine ⟨valFitsW_idsT hw9 idA idB, trivial, fun x₂ hx₂ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_cons_zero, env_get_cons_succ] at hx₂; cases mem_gsupp_pure hx₂
  refine ⟨hqVal, trivial, fun x₃ hx₃ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_cons_zero, env_get_cons_succ] at hx₃; cases mem_gsupp_pure hx₃
  refine ⟨hsVal, (compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren3 c (ren3_get idA idB s₀ qv _)).mpr hc, fun v hv => ?_⟩
  rw [wireEval_renameM_eq ren3 c (ren3_get idA idB s₀ qv _)] at hv
  exact ⟨hOut v hv, ⟨trivial, trivial, trivial⟩⟩

private theorem compFitsW_wrapFin {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) (s₀ : σ.denote) (b : Bool) (hsVal : ValFitsW w (aEnc ℓ Pt) σ s₀)
    (hc : compFitsW w (aEnc ℓ Pt) Ans c (appendEnv (.cons s₀ (.cons b .nil)) (.cons (idA, idB) .nil))) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapFin c)
      (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)) := by
  dsimp only [wrapFin, compFitsW, exprFitsW]
  refine ⟨trivial, fun x₁ hx₁ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v0, env_get_cons_zero] at hx₁; cases mem_gsupp_pure hx₁
  refine ⟨valFitsW_idsT hw9 idA idB, trivial, fun x₂ hx₂ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_cons_zero, env_get_cons_succ] at hx₂; cases mem_gsupp_pure hx₂
  refine ⟨trivial, trivial, fun x₃ hx₃ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_cons_zero, env_get_cons_succ] at hx₃; cases mem_gsupp_pure hx₃
  exact ⟨hsVal, (compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren3 c (ren3_get idA idB s₀ b _)).mpr hc⟩

private theorem exactX_bind_ret_zero (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ a) (k : Comp O J (a :: Γ) u) (ρ : Env Γ) (he : exprExtra E e ρ = 0) :
    exactX Ans E EC (.bind (.ret e) k) ρ ≤ exactX Ans E EC k (.cons (e.eval ρ) ρ) := by
  dsimp only [exactX]; rw [he, Nat.zero_add]
  refine nat_sSup_le ?_; rintro _ ⟨x, hx, rfl⟩
  simp only [wireEval] at hx; cases mem_gsupp_pure hx; exact le_rfl

private theorem exactX_bind_ret_tail_zero (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (c : Comp O J Γ a) (e : Expr O (a :: Γ) u) (ρ : Env Γ) (he : ∀ x, exprExtra E e (.cons x ρ) = 0) :
    exactX Ans E EC (.bind c (.ret e)) ρ ≤ exactX Ans E EC c ρ := by
  have hsup0 : sSup ((fun x => exprExtra E e (.cons x ρ)) '' gsupp J Ans (wireEval c ρ)) ≤ 0 :=
    nat_sSup_le fun _ ⟨x, _, h⟩ => h ▸ (he x).le
  dsimp only [exactX]; bound_solve

private theorem exactX_wrapInit_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    exactX Ans E EC (wrapInit c) (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) ≤
      exactX Ans E EC c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] := Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil
  refine (exactX_bind_ret_zero Ans E EC (.fst .v0) _ ρ0 rfl).trans ((exactX_bind_ret_zero Ans E EC (.snd .v1) _ _ rfl).trans ?_)
  dsimp only [ρ0]; simp only [Expr.eval, Expr.v0, Expr.v1, env_get_cons_zero, env_get_cons_succ]
  refine (exactX_bind_ret_tail_zero Ans E EC _ _ _ (fun _ => rfl)).trans ?_
  rw [exactX_renameM_eq Ans E EC ren2 c (ren2_get idA idB ρ0)]

private theorem exactX_wrapHdl_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {σ Q R : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote) :
    exactX Ans E EC (wrapHdl c) (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) ≤
      exactX Ans E EC c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [Ty.prod σ (IdsT ℓ Pt), Q] := Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)
  refine (exactX_bind_ret_zero Ans E EC (.snd .v0) _ ρ0 rfl).trans
    ((exactX_bind_ret_zero Ans E EC .v2 _ _ rfl).trans ((exactX_bind_ret_zero Ans E EC (.fst .v2) _ _ rfl).trans ?_))
  dsimp only [ρ0]; simp only [Expr.eval, Expr.v0, Expr.v2, env_get_cons_zero, env_get_cons_succ]
  refine (exactX_bind_ret_tail_zero Ans E EC _ _ _ (fun _ => rfl)).trans ?_
  rw [exactX_renameM_eq Ans E EC ren3 c (ren3_get idA idB s₀ qv ρ0)]

private theorem exactX_wrapFin_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) (s₀ : σ.denote) (b : Bool) :
    exactX Ans E EC (wrapFin c) (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)) ≤
      exactX Ans E EC c (appendEnv (.cons s₀ (.cons b .nil)) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [Ty.prod σ (IdsT ℓ Pt), .bool] := Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)
  refine (exactX_bind_ret_zero Ans E EC (.snd .v0) _ ρ0 rfl).trans
    ((exactX_bind_ret_zero Ans E EC .v2 _ _ rfl).trans ((exactX_bind_ret_zero Ans E EC (.fst .v2) _ _ rfl).trans ?_))
  dsimp only [ρ0]; simp only [Expr.eval, Expr.v0, Expr.v2, env_get_cons_zero, env_get_cons_succ]
  rw [exactX_renameM_eq Ans E EC ren3 c (ren3_get idA idB s₀ b ρ0)]

end WrapPhases

section LiftRePhases
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lRC" => liftReC C K Dh encPt encT decT lam I
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "LiftF8" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam

private theorem reSampR_fig8DF_phases_eq_gen (hw0 : 0 < w) {rIn : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction aFig8Ops (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) rIn .unit .bool .bool) :
    let R_re := reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    R_re.init = lRC hw0 R₀.init ∧ R_re.handle = lRC hw0 R₀.handle ∧ R_re.finish = lRC hw0 R₀.finish :=
  ⟨rfl, rfl, rfl⟩

private theorem elimDynRed_liftReC_phases_df_gen (hw0 : 0 < w)
    (R_ext : CostedReduction (dynExtOps aFig8Ops) (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool) :
    let R_re := reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (elimDynRed LiftF8 R_ext)))
    R_re.init = wrapInit (lRC hw0 (elimDynComp LiftF8 R_ext.init)) ∧
    R_re.handle = wrapHdl (lRC hw0 (elimDynComp LiftF8 R_ext.handle)) ∧
    R_re.finish = wrapFin (lRC hw0 (elimDynComp LiftF8 R_ext.finish)) := by
  intro R_re
  obtain ⟨hI, hH, hF⟩ := reSampR_fig8DF_phases_eq_gen (K := K) (decT := decT) hw0 (elimDynRed LiftF8 R_ext)
  refine ⟨?_, ?_, ?_⟩
  · rw [hI]; dsimp only [elimDynRed, wrapInit]; rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_renameM]; rfl
  · rw [hH]; dsimp only [elimDynRed, wrapHdl]; rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_bind, liftReC_renameM]; rfl
  · rw [hF]; dsimp only [elimDynRed, wrapFin]; rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_renameM]; rfl

private theorem elimDynRed_liftReC_cost_le_df_gen (hw0 : 0 < w)
    (R_ext : CostedReduction (dynExtOps aFig8Ops) (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool) :
    let R_re := reSampR (sReFn hw0) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (elimDynRed LiftF8 R_ext)))
    R_re.init.cost ≤ (lRC hw0 (elimDynComp LiftF8 R_ext.init)).cost + 32 ∧
    R_re.handle.cost ≤ (lRC hw0 (elimDynComp LiftF8 R_ext.handle)).cost + 32 ∧
    R_re.finish.cost ≤ (lRC hw0 (elimDynComp LiftF8 R_ext.finish)).cost + 32 := by
  intro R_re
  obtain ⟨hI, hH, hF⟩ := elimDynRed_liftReC_phases_df_gen (K := K) (decT := decT) hw0 R_ext
  exact ⟨hI ▸ cost_wrapInit _, hH ▸ cost_wrapHdl _, hF ▸ cost_wrapFin _⟩

private theorem elimDynRed_outerHLay_gen {n : ℕ} (hWin : RAMWordWindow w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : QueryR 7 (reSampQC (sReFn (pos_of_ramWordWindow hWin)) qc))
    (R_ext : CostedReduction (dynExtOps aFig8Ops) (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (R_def : CostedReduction aFig8Ops (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInstDef : instDynRed LiftF8 defaultIdKey defaultIdKey R_ext = R_def)
    (hI : compNodes (lRC (pos_of_ramWordWindow hWin) (elimDynComp LiftF8 R_ext.init)) ≤
      9 * compNodes (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 defaultIdKey defaultIdKey R_ext.init)))
    (hH : compNodes (lRC (pos_of_ramWordWindow hWin) (elimDynComp LiftF8 R_ext.handle)) ≤
      9 * compNodes (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 defaultIdKey defaultIdKey R_ext.handle)))
    (hF : compNodes (lRC (pos_of_ramWordWindow hWin) (elimDynComp LiftF8 R_ext.finish)) ≤
      9 * compNodes (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 defaultIdKey defaultIdKey R_ext.finish)))
    (hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧ compNodes R_def.finish ≤ fig8SrcNodes) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sReFn hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (elimDynRed LiftF8 R_ext)))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
  subst hInstDef; intro hw0 f E_sess EC_re R_re
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W) hw0 (instDynRed LiftF8 defaultIdKey defaultIdKey R_ext)
  obtain ⟨hIdI, hIdH, hIdF⟩ := reSampR_fig8DF_phases_eq_gen (K := K) (decT := decT) hw0 (instDynRed LiftF8 defaultIdKey defaultIdKey R_ext)
  rw [hIdI] at hNI; rw [hIdH] at hNH; rw [hIdF] at hNF; dsimp only [instDynRed] at hNI hNH hNF
  obtain ⟨hPhI, hPhH, hPhF⟩ := elimDynRed_liftReC_phases_df_gen (K := K) (decT := decT) hw0 R_ext
  exact outerHLay_of_nodes (n := n) (C_R := 7) (N := 9 * (32 * fig8SrcNodes) + 32)
    hWin le_rfl dynFsNodes_fits7 qc hqc (elimDynRed LiftF8 R_ext)
    ⟨by rw [hPhI]; exact (compNodes_wrapInit _).trans (Nat.add_le_add_right (hI.trans (Nat.mul_le_mul_left 9 (hNI.trans (Nat.mul_le_mul_left 32 hSrcDef.1)))) 32),
     by rw [hPhH]; exact (compNodes_wrapHdl _).trans (Nat.add_le_add_right (hH.trans (Nat.mul_le_mul_left 9 (hNH.trans (Nat.mul_le_mul_left 32 hSrcDef.2.1)))) 32),
     by rw [hPhF]; exact (compNodes_wrapFin _).trans (Nat.add_le_add_right (hF.trans (Nat.mul_le_mul_left 9 (hNF.trans (Nat.mul_le_mul_left 32 hSrcDef.2.2)))) 32)⟩

end LiftRePhases

private theorem elimDynRed_echoEval {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps O) I G Cd .unit .unit .bool .bool)
    (R_stat : CostedReduction O I G Cd .unit .unit .bool .bool) (hInst : instDynRed L idA idB R_ext = R_stat) :
    ∀ Z,
      ({ σ := (elimDynRed L R_ext).σ, init := (elimDynRed L R_ext).init, handle := (elimDynRed L R_ext).handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction O I G Cd (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z) ((idA, idB), ()) =
      ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle, finish := .ret (.var (.succ .zero)) } :
        CostedReduction O I G Cd .unit .unit .bool .bool).eval (fun _ => Z) () := by
  subst hInst; intro Z
  let R_echo : CostedReduction (dynExtOps O) I G Cd .unit .unit .bool .bool :=
    { σ := R_ext.σ, init := R_ext.init, handle := R_ext.handle, finish := .ret (.var (.succ .zero)) }
  have hL :
      ({ σ := (elimDynRed L R_ext).σ, init := (elimDynRed L R_ext).init, handle := (elimDynRed L R_ext).handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction O I G Cd (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z) ((idA, idB), ()) =
      (elimDynRed L R_echo).eval (fun _ => Z) ((idA, idB), ()) := by
    dsimp only [R_echo, elimDynRed, elimDynComp, elimDynExpr, wkBotVar, Comp.renameM, Expr.renameM,
      ren3, CostedReduction.eval, CostedReduction.impl, Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get]
    refine bind_congr fun _ => bind_congr fun _ => ?_; simp only [pure_bind]; rfl
  rw [hL, elimDynRed_eval L idA idB R_echo (fun _ => Z) ()]; rfl

section AutoVars

variable {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec ι}

local notation "sSig" => atomicSig ℓ Pt

private theorem elimDynComp_queries_eq {O : Ops sSig} (L : PureOpLift ℓ Pt O) {I : Iface sSig T}
    (idA idB : IdentityKey) (wQ : I.Tag → ℕ) (wsQ : I.smp.Samp → ℕ)
    {Γ : List (Ty sSig)} {t : Ty sSig} (c : Comp (dynExtOps O) I Γ t) :
    (elimDynComp L c).queries wQ wsQ = (instDynComp L idA idB c).queries wQ wsQ := by
  induction c <;> simp only [elimDynComp, instDynComp, Comp.queries, *]

/-- Exact per-phase unlifted query-count equality between `elimDynRed` and `instDynRed`. -/
theorem elimDynRed_phases_queries_eq {O : Ops sSig} (L : PureOpLift ℓ Pt O) {κ : Type} {I : Iface sSig T}
    {G : OracleSpec κ} {Cd : GameCodec sSig G} {rIn aIn aOut out : Ty sSig}
    (idA idB : IdentityKey) (wQ : I.Tag → ℕ) (wsQ : I.smp.Samp → ℕ)
    (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) :
    (elimDynRed L R).init.queries wQ wsQ = (instDynRed L idA idB R).init.queries wQ wsQ ∧
    (elimDynRed L R).handle.queries wQ wsQ = (instDynRed L idA idB R).handle.queries wQ wsQ ∧
    (elimDynRed L R).finish.queries wQ wsQ = (instDynRed L idA idB R).finish.queries wQ wsQ := by
  dsimp only [elimDynRed, instDynRed]
  simp only [Comp.queries, comp_queries_renameM, elimDynComp_queries_eq L idA idB wQ wsQ, Nat.zero_add, Nat.add_zero]
  exact ⟨trivial, trivial, trivial⟩

/-- Exact unlifted `totalQueries` equality between `elimDynRed` and `instDynRed`. -/
theorem elimDynRed_totalQueries_eq {O : Ops sSig} (L : PureOpLift ℓ Pt O) {κ : Type} {I : Iface sSig T}
    {G : OracleSpec κ} {Cd : GameCodec sSig G} {rIn aIn aOut out : Ty sSig}
    (idA idB : IdentityKey) (wQ : I.Tag → ℕ) (wsQ : I.smp.Samp → ℕ)
    (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) (qRun : ℕ) :
    (elimDynRed L R).totalQueries wQ wsQ qRun = (instDynRed L idA idB R).totalQueries wQ wsQ qRun := by
  obtain ⟨hI, hH, hF⟩ := elimDynRed_phases_queries_eq L idA idB wQ wsQ R
  simp only [CostedReduction.totalQueries, hI, hH, hF]

end AutoVars

/-- Exact lifted `totalQueries` equality after `fig8ToSessOps` + `liftRed` on `sessTblL` / `ptStbl`. -/
theorem liftRed_fig8ToSessOps_elimDynRed_totalQueries_eq {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW κ : Type} {W : OracleSpec ιW}
    {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) G Cd rIn aIn aOut out)
    (wQ : (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)).Tag → ℕ)
    (wsQ : (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)).smp.Samp → ℕ)
    (qRun : ℕ) : (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext))).totalQueries
        wQ wsQ qRun =
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (fig8ToSessOps K decT (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext))).totalQueries
        wQ wsQ qRun := by
  rw [fig8ToSessOps_elimDynRed K decT R_ext, fig8ToSessOps_instDynRed K decT idA idB R_ext]
  exact liftRed_elimDynRed_totalQueries_eq (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (fun _ => rfl) idA idB wQ wsQ _ qRun

private theorem elimDynRed_wOpSamp_le_of_totalCost {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW κ : Type} {W : OracleSpec ιW}
    {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) G Cd rIn aIn aOut out)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd (dynInTy rIn) aIn aOut out)
    (hR_dyn : R_dyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd rIn aIn aOut out)
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_stat)
    {qRun c : ℕ} (hc : R_stat.totalCost qRun ≤ c) :
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (fig8ToSessOps K decT R_dyn)).totalQueries
        (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
        (fun _ => 0) qRun ≤ c := by
  subst hR_dyn hInst
  rw [liftRed_fig8ToSessOps_elimDynRed_totalQueries_eq K decT idA idB R_ext]
  refine (liftRed_totalQueries_wOpSamp_le_totalCost
    (fun o ho => atomicSessionOps_tabled_cost_pos (ℓ := ℓ) (Pt := Pt) (W := W) o ho)
    (fun s hs => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | (solve | cases hs) | simp [ReductionDsl.AtomicUnifBase.cost])
    (fig8ToSessOps K decT (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext)) qRun).trans ?_
  rwa [fig8ToSessOps_totalCost]

section NatCodecAssembly

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBase" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" hWin:max => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)
local notation "J_reOf" hWin:max => reSampI sBase (sReFn hWin)
local notation "E_s" => sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
local notation "EC_reOf" hWin:max qc:max => reSampEC (sReFn hWin) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)
local notation "LiftF8" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "lRC" hWin:max c:max => liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) c

omit [Inhabited Pt] [OracleRangeCodec W] in
private theorem elimDynRed_dfSimPkg_to_natCodecHolesRB_with_outMatch (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (J_reOf hWin)} (hfin : GsuppFiniteAll (J_reOf hWin) Ans)
    (qc : QueryCode sBase) {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (R_init : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (J_reOf hWin) [dynInTy .unit] (Ty.prod .unit (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_hdl : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (J_reOf hWin) [Ty.prod R_ext.σ (IdsT ℓ Pt), (fig8SmCodecDF ℓ Pt).Q] (Ty.prod (fig8SmCodecDF ℓ Pt).R (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_fin : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (J_reOf hWin) [Ty.prod R_ext.σ (IdsT ℓ Pt), .bool] .bool)
    (hPh : R_init = wrapInit (lRC hWin (elimDynComp LiftF8 R_ext.init)) ∧
      R_hdl = wrapHdl (lRC hWin (elimDynComp LiftF8 R_ext.handle)) ∧
      R_fin = wrapFin (lRC hWin (elimDynComp LiftF8 R_ext.finish)))
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInst : instDynRed LiftF8 idA idB R_ext = R_id)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc Q_in qFuel xI xS xF R_id)
    (hGen : let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) hI
      let R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (J_reOf hWin)
        (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
        { σ := Ty.prod R_ext.σ (IdsT ℓ Pt), init := R_init, handle := R_hdl, finish := R_fin }
      @RedGenOK1 _ _ _ _ (J_reOf hWin) _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none
        (aEnc ℓ Pt) Ans E_s (EC_reOf hWin qc) R_re)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧ (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : dfStepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS)
    (hLay : LayoutOK FB HB dst (compReq E_s (EC_reOf hWin qc) R_init) ∧
      LayoutOK FB HB dst (compReq E_s (EC_reOf hWin qc) R_hdl) ∧
      LayoutOK FB HB dst (compReq E_s (EC_reOf hWin qc) R_fin) ∧ sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔOfCosts : (lRC hWin (elimDynComp LiftF8 R_ext.init)).cost ≤ (lRC hWin (instDynComp LiftF8 idA idB R_ext.init)).cost →
      (lRC hWin (elimDynComp LiftF8 R_ext.handle)).cost ≤ (lRC hWin (instDynComp LiftF8 idA idB R_ext.handle)).cost →
      (lRC hWin (elimDynComp LiftF8 R_ext.finish)).cost ≤ (lRC hWin (instDynComp LiftF8 idA idB R_ext.finish)).cost →
      tD + (35 * R_init.cost + xI) ≤ Δ ∧ tD + (35 * R_hdl.cost + xS) ≤ Δ ∧ tD + (35 * R_fin.cost + xF) ≤ Δ) :
    let hw0 := pos_of_ramWordWindow hWin
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (J_reOf hWin)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
      { σ := Ty.prod R_ext.σ (IdsT ℓ Pt), init := R_init, handle := R_hdl, finish := R_fin }
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ (J_reOf hWin) _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_s (EC_reOf hWin qc) R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT (J_reOf hWin)))
        Reach_dyn ((idA, idB), ()) qFuel ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp (J_reOf hWin) Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_s (EC_reOf hWin qc) R_re.handle XS ∧ ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E_s (EC_reOf hWin qc) R_re.finish XF ∧ ∀ k s b, k ≤ qFuel → Reach_dyn k s →
          XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ qFuel → Reach_dyn k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  subst hInst; intro hw0 BR R_re _cc
  have hw9 : 9 ≤ w := by have := hWin.1; omega
  obtain ⟨hWI, hFI, hXI_le, _, hcI⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.init hNo.1
  obtain ⟨hWH, hFH, hXH_le, _, hcH⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.handle hNo.2.1
  obtain ⟨_, hFF, hXF_le, _, hcF⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.finish hNo.2.2
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay
  obtain ⟨hΔI, hΔS, hΔF⟩ := hΔOfCosts hcI hcH hcF
  obtain ⟨hPhI', hPhH', hPhF'⟩ := hPh
  let Reach_dyn : ℕ → R_re.σ.denote → Prop := fun k s => pkg.Reach k s.1 ∧ s.2 = (idA, idB)
  let c_id_init := lRC hWin (instDynComp LiftF8 idA idB R_ext.init)
  let c_id_hdl := lRC hWin (instDynComp LiftF8 idA idB R_ext.handle)
  let c_id_fin := lRC hWin (instDynComp LiftF8 idA idB R_ext.finish)
  have hWireInit : wireEval R_re.init (.cons ((idA, idB), ()) .nil) =
      (wireEval c_id_init (.cons () .nil) >>= fun v => pure (v.1, (v.2, (idA, idB)))) :=
    (congrArg (fun c => wireEval c (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)) hPhI').trans
      ((wireEval_wrapInit idA idB _).trans (by rw [hWI (.cons () .nil)]))
  have hWireHdl : ∀ (s₀ : R_ext.σ.denote) (qv : (fig8SmCodecDF ℓ Pt).Q.denote),
      wireEval R_re.handle (.cons (s₀, (idA, idB)) (.cons qv .nil) : Env [R_re.σ, (fig8SmCodecDF ℓ Pt).Q]) =
        (wireEval c_id_hdl (.cons s₀ (.cons qv .nil)) >>= fun v => pure (v.1, (v.2, (idA, idB)))) :=
    fun s₀ qv =>
      (congrArg (fun c => wireEval c (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB))
        (Env.cons (t := (fig8SmCodecDF ℓ Pt).Q) qv .nil))) hPhH').trans
        ((wireEval_wrapHdl idA idB _ s₀ qv).trans (by rw [hWH (.cons s₀ (.cons qv .nil))]))
  have hOutDF : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp (J_reOf hWin) Ans
      (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
      Fig8DFRMatch tq v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 := by
    rintro k tq ⟨s₀, _⟩ hk htq ⟨hs₀, rfl⟩ v hv
    rw [hWireHdl s₀] at hv; obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hvEq
    have hm := pkg.outMatch k tq s₀ hk htq hs₀
      (pkg.reachVal (k + 1) s₀ (by omega) hs₀) (pkg.qinVal tq htq) w₀ hw₀
    exact ⟨hm.1, hm.2.1⟩
  have hFitsInit : compFitsW w (aEnc ℓ Pt) Ans R_init (.cons ((idA, idB), ()) .nil) :=
    hPhI'.symm ▸ compFitsW_wrapInit hw9 Ans idA idB _ (hFI (.cons () .nil) pkg.fitsInit) fun v hv => by
      rw [hWI (.cons () .nil)] at hv; exact pkg.reachVal qFuel v.2 le_rfl (pkg.reachInit v hv)
  have hFitsStepFree : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_hdl (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) := by
    rintro k tq ⟨s₀, _⟩ hk htq ⟨hs₀, rfl⟩
    let qv := (fig8SmCodecDF ℓ Pt).qenc tq
    have hsVal := pkg.reachVal (k + 1) s₀ (by omega) hs₀; have hqVal := pkg.qinVal tq htq
    have hIdFits := pkg.fitsStep k tq s₀ hk htq hs₀ hsVal hqVal
    exact hPhH'.symm ▸ compFitsW_wrapHdl hw9 Ans idA idB _ s₀ qv hsVal hqVal
      (hFH (.cons s₀ (.cons qv .nil)) hIdFits) fun v hv => by
        rw [hWH (.cons s₀ (.cons qv .nil))] at hv
        exact compFitsW_val w (aEnc ℓ Pt) Ans c_id_hdl (.cons s₀ (.cons qv .nil))
          ⟨hsVal, hqVal, trivial⟩ hIdFits v hv
  have hFitsFinFree : ∀ k s b, k ≤ qFuel → Reach_dyn k s →
      compFitsW w (aEnc ℓ Pt) Ans R_fin (.cons s (.cons b .nil)) := by
    rintro k ⟨s₀, _⟩ b hk ⟨hs₀, rfl⟩
    have hsVal := pkg.reachVal k s₀ hk hs₀
    exact hPhF'.symm ▸ compFitsW_wrapFin hw9 Ans idA idB _ s₀ b hsVal
      (hFF (.cons s₀ (.cons b .nil)) (pkg.fitsFin k s₀ b hk hs₀ hsVal))
  obtain ⟨XI_id, hXI_id, hbI_id⟩ := pkg.xInit
  obtain ⟨XS_id, hXS_id, hbS_id⟩ := pkg.xStep
  obtain ⟨XF_id, hXF_id, hbF_id⟩ := pkg.xFin
  have hXInitEx : ∃ XI, CompXB Ans E_s (EC_reOf hWin qc) R_re.init XI ∧
      XI (.cons ((idA, idB), ()) .nil) ≤ xI :=
    ⟨exactX Ans E_s (EC_reOf hWin qc) R_re.init,
      compXB_exactX Ans E_s (EC_reOf hWin qc) hfin R_re.init,
      (le_of_eq_of_le (congrArg (fun c => exactX Ans E_s (EC_reOf hWin qc) c
          (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)) hPhI')
        ((exactX_wrapInit_le Ans E_s (EC_reOf hWin qc) idA idB _).trans (hXI_le (.cons () .nil)))).trans
        ((exactX_le_of_compXB hXI_id _).trans hbI_id)⟩
  have hXStepEx : ∃ XS, CompXB Ans E_s (EC_reOf hWin qc) R_re.handle XS ∧
      ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
        XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ xS := by
    refine ⟨exactX Ans E_s (EC_reOf hWin qc) R_re.handle,
      compXB_exactX Ans E_s (EC_reOf hWin qc) hfin R_re.handle, ?_⟩
    rintro k tq ⟨s₀, _⟩ hk htq ⟨hs₀, rfl⟩; let qv := (fig8SmCodecDF ℓ Pt).qenc tq
    exact (le_of_eq_of_le (congrArg (fun c => exactX Ans E_s (EC_reOf hWin qc) c
        (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB))
          (Env.cons (t := (fig8SmCodecDF ℓ Pt).Q) qv .nil))) hPhH')
      ((exactX_wrapHdl_le Ans E_s (EC_reOf hWin qc) idA idB _ s₀ qv).trans
        (hXH_le (.cons s₀ (.cons qv .nil))))).trans
      ((exactX_le_of_compXB hXS_id _).trans
        (hbS_id k tq s₀ hk htq hs₀ (pkg.reachVal (k + 1) s₀ (by omega) hs₀) (pkg.qinVal tq htq)))
  have hXFinEx : ∃ XF, CompXB Ans E_s (EC_reOf hWin qc) R_re.finish XF ∧
      ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF := by
    refine ⟨exactX Ans E_s (EC_reOf hWin qc) R_re.finish,
      compXB_exactX Ans E_s (EC_reOf hWin qc) hfin R_re.finish, ?_⟩
    rintro k ⟨s₀, _⟩ b hk ⟨hs₀, rfl⟩
    exact (le_of_eq_of_le (congrArg (fun c => exactX Ans E_s (EC_reOf hWin qc) c
        (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB))
          (Env.cons (t := .bool) b .nil))) hPhF')
      ((exactX_wrapFin_le Ans E_s (EC_reOf hWin qc) idA idB _ s₀ b).trans
        (hXF_le (.cons s₀ (.cons b .nil))))).trans
      ((exactX_le_of_compXB hXF_id _).trans (hbF_id k s₀ b hk hs₀ (pkg.reachVal k s₀ hk hs₀)))
  exact ⟨Reach_dyn,
    natCodecHolesRB_df_of_abstract_R_re hWin hLawfulPt hPt hI qc idA idB R_re Reach_dyn hGen
      hQin hQMaxFit htD htS_min htS hLayI hLayS hLayF hHBq hWidth hΔI hΔS hΔF
      hXInitEx hXStepEx hXFinEx hFitsInit hFitsStepFree hFitsFinFree hOutDF
      (fun v hv => by
        rw [hWireInit] at hv; obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv
        cases mem_gsupp_pure hvEq; exact ⟨pkg.reachInit w₀ hw₀, rfl⟩)
      (by rintro k ⟨s₀, _⟩ hk ⟨hs₀, rfl⟩ tq htq v hv
          rw [hWireHdl s₀] at hv; obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv
          cases mem_gsupp_pure hvEq; exact ⟨pkg.reachStep k s₀ hk hs₀ tq htq w₀ hw₀, rfl⟩),
    fun k tq s hk htq hR v hv =>
      let ⟨hm, hob⟩ := hOutDF k tq s hk htq hR v hv
      ⟨hm, (fig8DFROutBound_iff_fig8ROutBound v.1).mp hob⟩,
    hXStepEx, hXFinEx, hFitsStepFree, hFitsFinFree⟩

end NatCodecAssembly

/-! ## §5. Standalone `LayoutOK`, `outerDFDelta` Budgets, Query Bounds, & 6-Tuple `NatCodecHolesRB` (`#56` & `#59`) -/

set_option quotPrecheck false in
local notation "FsRedT" ℓV:max PtV:max CV:max DhV:max encPtV:max encTV:max lamV:max rInV:max =>
  CostedReduction (atomicFig8Ops ℓV PtV CV DhV encPtV encTV lamV)
    (withAtomicSmp (fsaeadHeaderIface ℓV PtV)) (Fig8DFG PtV ℓV) (fig8SmCodecDF ℓV PtV) rInV .unit .bool .bool
set_option quotPrecheck false in
local notation "FsExtRedT" ℓV:max PtV:max CV:max DhV:max encPtV:max encTV:max lamV:max =>
  CostedReduction (dynExtOps (atomicFig8Ops ℓV PtV CV DhV encPtV encTV lamV))
    (withAtomicSmp (fsaeadHeaderIface ℓV PtV)) (Fig8DFG PtV ℓV) (fig8SmCodecDF ℓV PtV) .unit .unit .bool .bool
set_option quotPrecheck false in
local notation "FsQC" ℓV:max wV:max nV:max qV:max PtV:max CV:max KV:max DhV:max encPtV:max encTV:max decTV:max lamV:max hw0V:max =>
  fsSessQueryCode_opCap (ℓ := ℓV) (Pt := PtV) (C := CV) (K := KV) (Dh := DhV) (encPt := encPtV)
    (encT := encTV) (decT := decTV) (lam := lamV) wV hw0V (sessOpAnsCap ℓV) (fsAnsCap ℓV qV nV) fsCapNat
set_option quotPrecheck false in
local notation "FsAns" ℓV:max wV:max nV:max qV:max PtV:max CV:max KV:max DhV:max encPtV:max encTV:max decTV:max lamV:max =>
  fsChalAnsA_opCap (ℓ := ℓV) (Pt := PtV) (C := CV) (K := KV) (Dh := DhV) (encPt := encPtV)
    (encT := encTV) (decT := decTV) (lam := lamV) wV (sessOpAnsCap ℓV) (fsAnsCap ℓV qV nV) fsCapNat
set_option quotPrecheck false in
local notation "FsReFn" ℓV:max wV:max PtV:max CV:max KV:max DhV:max encPtV:max encTV:max decTV:max lamV:max hw0V:max =>
  sessReSampFn ℓV PtV (FsG PtV ℓV) CV KV DhV encPtV encTV decTV lamV (fsaeadHeaderIface ℓV PtV) wV hw0V
set_option quotPrecheck false in
local notation "FsLRC" CV:max KV:max DhV:max encPtV:max encTV:max decTV:max lamV:max ℓV:max PtV:max hw0V:max cV:max =>
  liftReC CV KV DhV encPtV encTV decTV lamV (fsaeadHeaderIface ℓV PtV) hw0V cV

private theorem outerFs_hLay_closed {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_ext : FsExtRedT ℓ Pt C Dh encPt encT lam)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (R_def : FsRedT ℓ Pt C Dh encPt encT lam .unit)
    (hInstDef : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext = R_def)
    (hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧
      compNodes R_def.handle ≤ fig8SrcNodes ∧ compNodes R_def.finish ≤ fig8SrcNodes) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcFs := FsQC ℓ w n q Pt C K Dh encPt encT decT lam hw0
    let f := FsReFn ℓ w Pt C K Dh encPt encT decT lam hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcFs)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
  intro hw0 qcFs f E_sess EC_re R_re
  let Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f) :=
    FsAns ℓ w n q Pt C K Dh encPt encT decT lam
  have hfin : GsuppFiniteAll _ Ans :=
    fs_gsuppFiniteAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat) (capMax := outerPrimCap ℓ)
      hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n) f
  obtain ⟨_, _, _, hNI, _⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin Ans hfin qcFs defaultIdKey defaultIdKey R_ext.init hNo.1
  obtain ⟨_, _, _, hNH, _⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin Ans hfin qcFs defaultIdKey defaultIdKey R_ext.handle hNo.2.1
  obtain ⟨_, _, _, hNF, _⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin Ans hfin qcFs defaultIdKey defaultIdKey R_ext.finish hNo.2.2
  exact elimDynRed_outerHLay_gen (K := K) (decT := decT) (n := n) hWin qcFs (fsOpCap_queryR hw0 (by decide))
    R_ext R_def hInstDef hNI hNH hNF hSrcDef

private theorem handle_cost_le_of_totalCost_cap {ℓ q qep_c : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (hq1 : 1 ≤ q) (hq192 : q < 2 ^ 192) (hqep : qep_c ≤ q + 4)
    (R₀ : FsRedT ℓ Pt C Dh encPt encT lam .unit)
    (hTot : R₀.totalCost q ≤ ratchetCostBudgetN q (qep_c + 1)) : R₀.handle.cost ≤ 206381056 * (q + 2) := by
  have h5 : 5 ≤ 2 ^ 192 := Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by bound_solve))
  have hlog : Nat.log 2 (qep_c + 1) < 193 := Nat.log_lt_of_lt_pow (by bound_solve) (by rw [pow_succ]; bound_solve)
  have hb : maxForwardJumps + (Nat.log 2 (qep_c + 1) + 1) ≤ 25193 := by
    have : maxForwardJumps = 25000 := rfl; bound_solve
  have hBdg : ratchetCostBudgetN q (qep_c + 1) ≤ q * (206381056 * (q + 2)) := by
    unfold ratchetCostBudgetN; rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left (2 ^ 12)
      (Nat.mul_le_mul (by nlinarith : (q + 1) ^ 2 ≤ q * (2 * (q + 2))) hb)).trans_eq (by ring)
  have hStep : R₀.handle.cost ≤ max (withAtomicSmp (fsaeadHeaderIface ℓ Pt)).uCost
      (R₀.handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hqHdl : q * R₀.handle.cost ≤ q * (206381056 * (q + 2)) := by
    have hm := Nat.mul_le_mul_left q hStep; unfold CostedReduction.totalCost at hTot
    exact (hm.trans (by bound_solve)).trans (hTot.trans hBdg)
  exact Nat.le_of_mul_le_mul_left hqHdl (by bound_solve)

private theorem ite_red_handle_cost {S : Sig} {O : Ops S} {ιT : Type} {T : OracleSpec ιT}
    {I : Iface S T} {ιS : Type} {Src : OracleSpec ιS} {Cd : GameCodec S Src}
    {rIn aIn aOut out : Ty S} (P : Prop) [instP : Decidable P]
    (R₁ R₂ : CostedReduction O I Src Cd rIn aIn aOut out) :
    (if P then R₁ else R₂).handle.cost = if P then R₁.handle.cost else R₂.handle.cost := by
  cases instP <;> rfl

private theorem clamped_fs_handle_cost_le_gen {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hq1 : 1 ≤ q)
    (sel : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam →
      FsRedT ℓ Pt C Dh encPt encT lam .unit)
    (P : Prop) [Decidable P]
    (hLe : ∀ qep', qep' ≤ q + 4 → (qep' = qep ∨ (qep' = q + 4 ∧ P)) →
      (sel (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep' q)).totalCost q ≤
        ratchetCostBudgetN q (qep' + 1))
    (hGt : q + 4 < qep → sel (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) =
      if P then sel (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q)
      else dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)) :
    (sel (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)).handle.cost ≤
      206381056 * (q + 2) := by
  have hq192 : q < 2 ^ 192 := fig8_q_lt_of_slice hWin hW
  by_cases hqep : qep ≤ q + 4
  · exact handle_cost_le_of_totalCost_cap hq1 hq192 hqep _ (hLe qep hqep (.inl rfl))
  · rw [hGt (Nat.lt_of_not_ge hqep), ite_red_handle_cost]; split_ifs with hc
    · have hClEq : v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q =
          v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q := by
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam le_rfl]
      rw [← hClEq]
      exact handle_cost_le_of_totalCost_cap hq1 hq192 le_rfl _ (hLe (q + 4) le_rfl (.inr ⟨rfl, hc⟩))
    · change 5 ≤ 206381056 * (q + 2); bound_solve

private theorem outerFs_dyn_delta_of_id_costs {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_ext : FsExtRedT ℓ Pt C Dh encPt encT lam) (R_id : FsRedT ℓ Pt C Dh encPt encT lam .unit)
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_id)
    (hIdHCost : OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) R_id)
    (hIdHdlSrc : R_id.handle.cost ≤ 206381056 * (q + 2))
    (hcI : (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)).cost)
    (hcH : (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)).cost)
    (hcF : (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)).cost) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := FsReFn ℓ w Pt C K Dh encPt encT decT lam hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * R_re.handle.cost + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q := by
  subst hInst; intro hw0 f R_re
  let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
  have hIdHdlRe : (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT (instDynRed LiftF idA idB R_ext)))).handle.cost ≤
      20 * (206381056 * (q + 2)) := by
    have e2 := liftC_cost_le (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (stbl := ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (atomicSessionOps_cost_pos (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (postLe_sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (inlOpsC (inlOpsC (instDynRed LiftF idA idB R_ext).handle))
    simp only [inlOpsC_cost] at e2; dsimp only [reSampR]; rw [cost_reSampC]
    exact (dropSamplePtC_cost _ _).trans_le (e2.trans (Nat.mul_le_mul_left 20 hIdHdlSrc))
  obtain ⟨hBI0, _, hBF0⟩ := hIdHCost
  obtain ⟨hIdI, hIdH, hIdF⟩ :=
    reSampR_fig8DF_phases_eq_gen (I := fsaeadHeaderIface ℓ Pt) (K := K) (decT := decT) hw0
      (instDynRed LiftF idA idB R_ext)
  rw [hIdI] at hBI0; rw [hIdH] at hIdHdlRe; rw [hIdF] at hBF0
  dsimp only [instDynRed] at hBI0 hIdHdlRe hBF0
  obtain ⟨hdI, hdH, hdF⟩ :=
    elimDynRed_liftReC_cost_le_df_gen (I := fsaeadHeaderIface ℓ Pt) (K := K) (decT := decT) hw0 R_ext
  have hI_le : R_re.init.cost ≤ outerPhaseCostCap q + 32 :=
    hdI.trans (Nat.add_le_add_right (hcI.trans hBI0) 32)
  have hH_le : R_re.handle.cost ≤ outerPhaseCostCap q := by
    have hc := hdH.trans (Nat.add_le_add_right (hcH.trans hIdHdlRe) 32)
    have h1 : 20 * (206381056 * (q + 2)) + 32 ≤ (20 * 206381056 + 32) * (q + 2) := by
      rw [← Nat.mul_assoc, Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 32 (Nat.succ_pos _)) _
    exact hc.trans (h1.trans (Nat.mul_le_mul_right (q + 2) (by decide : 20 * 206381056 + 32 ≤ 2 ^ 40)))
  have hF_le : R_re.finish.cost ≤ outerPhaseCostCap q + 32 :=
    hdF.trans (Nat.add_le_add_right (hcF.trans hBF0) 32)
  exact ⟨by have hm := Nat.mul_le_mul_left 35 hI_le; dsimp only [outerDFDelta, outerDFXI, outerDFXS]; bound_solve,
    Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hH_le) _) _,
    by have hm := Nat.mul_le_mul_left 35 hF_le; dsimp only [outerDFDelta, outerDFXF, outerDFXS]; bound_solve⟩

/-! ### Lifted `wOpSamp` & Syntactic / Semantic Target-Query Bounds (`#56` & `#59`) -/

private theorem dfAdv_of_isQueryBoundP {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {A : Fig8AdvDF Pt ℓ}
    (hA : IsQueryBoundP A (fun qy => qy.isRight = true) q) : (qbClasses Pt ℓ 0 q).df A :=
  hA.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢

set_option quotPrecheck false in
local notation "FsWOpLe" ℓ:max Pt:max C:max K:max Dh:max encPt:max encT:max decT:max lam:max qep:max q:max R:max =>
  (liftRed (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
    (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
    (fig8ToSessOps K decT R)).totalQueries
      (wOpSamp (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)))
      (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1)

section FsQVars
variable {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
include idA idB

theorem dynBFs2_wOpSamp_le
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    FsWOpLe ℓ Pt C K Dh encPt encT decT lam qep q
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t) :=
  elimDynRed_wOpSamp_le_of_totalCost K decT (fsaeadHeaderIface ℓ Pt) idA idB _ _ rfl _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 2)) t)
    (by rw [← ratchetCostBudget_eq_native]
        exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          qep q).2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).1)

theorem dynBFs3_wOpSamp_le
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    FsWOpLe ℓ Pt C K Dh encPt encT decT lam qep q
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t) :=
  elimDynRed_wOpSamp_le_of_totalCost K decT (fsaeadHeaderIface ℓ Pt) idA idB _ _ rfl _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 3)) t)
    (by rw [← ratchetCostBudget_eq_native]
        exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          qep q).2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).1)

theorem dynBFsU_wOpSamp_le
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    FsWOpLe ℓ Pt C K Dh encPt encT decT lam qep q
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) :=
  elimDynRed_wOpSamp_le_of_totalCost K decT (fsaeadHeaderIface ℓ Pt) idA idB _ _ rfl _
    (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t)
    (by rw [← ratchetCostBudget_eq_native]
        exact ((((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la).1)

theorem dynBFs_totalQueries_eq (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (wQ : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (wsQ : (fsaeadHeaderIface ℓ Pt).smp.Samp → ℕ) (qRun : ℕ) :
    (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).totalQueries wQ wsQ qRun =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j tL t).totalQueries wQ wsQ qRun := by
  rw [← dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL t]
  exact elimDynRed_totalQueries_eq (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB wQ wsQ _ qRun

theorem dynBFsU_totalQueries_eq (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (wQ : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (wsQ : (fsaeadHeaderIface ℓ Pt).smp.Samp → ℕ) (qRun : ℕ) :
    (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).totalQueries wQ wsQ qRun =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t).totalQueries wQ wsQ qRun := by
  rw [← dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t]
  exact elimDynRed_totalQueries_eq (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB wQ wsQ _ qRun

end FsQVars

private def dummyMlKem : MlKem :=
  ⟨fun _ => List.Vector.replicate 2400 0#8, fun _ _ => none, fun _ _ => List.Vector.replicate 128 0#8,
   fun _ _ _ => List.Vector.replicate 32 0#8, fun _ _ => false⟩

private theorem totalQueries_and_handle_le {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {q : ℕ} (hq : 0 < q) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hTot : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q) :
    R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧ R.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 :=
  ⟨hTot, Nat.le_of_mul_le_mul_left (by unfold CostedReduction.totalQueries at hTot; bound_solve) hq⟩

section FsQLeVars
variable {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

theorem dynBFs2_totalQueries_le
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let R_dyn := dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t
    R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧ R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 :=
  totalQueries_and_handle_le (by bound_solve) _ (by
    rw [dynBFs_totalQueries_eq C dummyMlKem defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam]
    exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C dummyMlKem defaultIdKey defaultIdKey
      Dh encPt encT (fun _ => none) lam qep q).2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).2.2.1)

theorem dynBFs3_totalQueries_le
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let R_dyn := dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t
    R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧ R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 :=
  totalQueries_and_handle_le (by bound_solve) _ (by
    rw [dynBFs_totalQueries_eq C dummyMlKem defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam]
    exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C dummyMlKem defaultIdKey defaultIdKey
      Dh encPt encT (fun _ => none) lam qep q).2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).2.2.1)

theorem dynBFsU_totalQueries_le
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let R_dyn := dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t
    R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧ R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 :=
  totalQueries_and_handle_le (by bound_solve) _ (by
    rw [dynBFsU_totalQueries_eq C dummyMlKem defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam]
    exact ((((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C dummyMlKem defaultIdKey defaultIdKey
      Dh encPt encT (fun _ => none) lam qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la).2.2.1)

end FsQLeVars

set_option quotPrecheck false in
local notation "FsQPair" KV:max idAV:max idBV:max decTV:max qV:max AV:max RV:max =>
  MakesAtMostQueries (CostedReduction.eval RV (fun _ => AV) ((idAV, idBV), ())) (fsQ qV) ∧
  IsQueryBoundP (CostedReduction.eval (fig8ToSessOps KV decTV RV) (fun _ => AV) ((idAV, idBV), ()))
    (fun qy => qy.isRight = true) (fsQ qV)

section FsQPairVars
variable {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

private theorem dynBFs_eval_isQueryBoundP_of {R_dyn : FsRedT ℓ Pt C Dh encPt encT lam (dynInTy .unit)}
    {R_stat : FsRedT ℓ Pt C Dh encPt encT lam .unit} {A : Fig8AdvDF Pt ℓ}
    (hEval : R_dyn.eval (fun _ => A) ((idA, idB), ()) = R_stat.eval (fun _ => A) ())
    (h1 : MakesAtMostQueries (R_stat.eval (fun _ => A) ()) (fsQ q))
    (h2 : IsQueryBoundP ((fig8ToSessOps K decT R_stat).eval (fun _ => A) ()) (fun qy => qy.isRight = true) (fsQ q)) :
    FsQPair K idA idB decT q A R_dyn :=
  ⟨hEval ▸ h1, by rw [fig8ToSessOps_eval, hEval, ← fig8ToSessOps_eval K decT]; exact h2⟩

theorem dynBFs2_eval_isQueryBoundP_fsQ
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (A : Fig8AdvDF Pt ℓ) (hA : IsQueryBoundP A (fun qy => qy.isRight = true) q) :
    FsQPair K idA idB decT q A (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t) :=
  dynBFs_eval_isQueryBoundP_of C K idA idB Dh encPt encT decT lam
    (dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 2)) t (fun _ => A))
    (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q).2.2.2.2.2.2.2.2.2.2.2.1 t ht A (dfAdv_of_isQueryBoundP hA)).2 j hj stage la)
    ((outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q).B_fs2
      t ht j hj stage la A (dfAdv_of_isQueryBoundP hA))

theorem dynBFs3_eval_isQueryBoundP_fsQ
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (A : Fig8AdvDF Pt ℓ) (hA : IsQueryBoundP A (fun qy => qy.isRight = true) q) :
    FsQPair K idA idB decT q A (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t) :=
  dynBFs_eval_isQueryBoundP_of C K idA idB Dh encPt encT decT lam
    (dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 3)) t (fun _ => A))
    (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q).2.2.2.2.2.2.2.2.2.2.2.2.1 t ht A (dfAdv_of_isQueryBoundP hA)).2 j hj stage la)
    ((outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q).B_fs3
      t ht j hj stage la A (dfAdv_of_isQueryBoundP hA))

theorem dynBFsU_eval_isQueryBoundP_fsQ
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (A : Fig8AdvDF Pt ℓ) (hA : IsQueryBoundP A (fun qy => qy.isRight = true) q) :
    FsQPair K idA idB decT q A (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) :=
  dynBFs_eval_isQueryBoundP_of C K idA idB Dh encPt encT decT lam
    (dynBFsU_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t (fun _ => A))
    (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q).2.2.2.2.2.2.2.2.2.2.2.2.2 tL htL par t ht A (dfAdv_of_isQueryBoundP hA)).2 j hj stage la)
    ((outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q).B_fs_u
      tL htL par t ht j hj stage la A (dfAdv_of_isQueryBoundP hA))

end FsQPairVars

/-! ### Closed 6-Tuple `NatCodecHolesRB` & Agreement Theorems (`#56` `dynBFs` & `#59` `dynBFsU`) -/

set_option quotPrecheck false in
local notation "DynFsNat6" ℓ:max w:max n:max q:max Pt:max hWin:max C:max K:max idA:max idB:max Dh:max encPt:max encT:max decT:max lam:max Rd:max =>
  let hw0 := pos_of_ramWordWindow hWin
  let R_dyn := Rd
  let qcFs := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
  let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
  let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
    w hw0 (fsaeadHeaderWireBij ℓ Pt)
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcFs)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
  let Ans : AnsPred J_re := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
  ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n)
      E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
      (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
      ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
      Reach_dyn ((idA, idB), ()) q ∧
    (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
        Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
    (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
      ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
        XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
    (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
      ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
    (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle
        (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
    (∀ k s b, k ≤ q → Reach_dyn k s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)))

section FsNat6Vars
variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

include hℓ hq32 hW hLaw hPtF

omit [Inhabited Pt] hq32 in
private theorem dynBFs_natCodecHolesRB_of_pkg
    (R_ext : FsExtRedT ℓ Pt C Dh encPt encT lam)
    (R_dyn : FsRedT ℓ Pt C Dh encPt encT lam (dynInTy .unit))
    (hDynEq : R_dyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (R_id R_def : FsRedT ℓ Pt C Dh encPt encT lam .unit)
    (hInstEq : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_id)
    (hInstDef : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext = R_def)
    (hSrcNodes : compNodes R_def.init ≤ fig8SrcNodes ∧
      compNodes R_def.handle ≤ fig8SrcNodes ∧ compNodes R_def.finish ≤ fig8SrcNodes)
    (hPkg0 : DFSimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (FsAns ℓ w n q Pt C K Dh encPt encT decT lam)
      (FsQC ℓ w n q Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (outerDFQinOf Pt ℓ w n) q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF R_id)
    (hGen : let hw0 := pos_of_ramWordWindow hWin
      let qcFs := FsQC ℓ w n q Pt C K Dh encPt encT decT lam hw0
      let f := FsReFn ℓ w Pt C K Dh encPt encT decT lam hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
        (fsaeadHeaderWireBij ℓ Pt)
      let Ans : AnsPred J_re := FsAns ℓ w n q Pt C K Dh encPt encT decT lam
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC f (sessBaseExtCodeC w hw0 qcFs))
        (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))))
    (hCost : OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) R_id)
    (hHdl : R_id.handle.cost ≤ 206381056 * (q + 2)) :
    DynFsNat6 ℓ w n q Pt hWin C K idA idB Dh encPt encT decT lam R_dyn := by
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  obtain ⟨htD, htS_min, htS, hWidth, _, _, _⟩ := outerDFBudgetOK_ruled hWin hℓ hW (q := q)
  let hw0 := pos_of_ramWordWindow hWin
  let f := FsReFn ℓ w Pt C K Dh encPt encT decT lam hw0
  have hfin : GsuppFiniteAll _ _ := fs_gsuppFiniteAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat)
    (capMax := outerPrimCap ℓ) hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n) f
  rcases R_dyn with ⟨σ_d, i_d, h_d, f_d⟩
  have hσ : σ_d = Ty.prod R_ext.σ (IdsT ℓ Pt) := congrArg CostedReduction.σ hDynEq
  subst hσ
  have hmk : i_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).init ∧
      h_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).handle ∧
      f_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).finish := by
    injection hDynEq with _ h1 h2 h3; exact ⟨h1, h2, h3⟩
  let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT (CostedReduction.mk (Ty.prod R_ext.σ (IdsT ℓ Pt)) i_d h_d f_d)))
  have hPh :
      R_re.init = wrapInit (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ∧
      R_re.handle = wrapHdl (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ∧
      R_re.finish = wrapFin (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)) := by
    rcases hmk with ⟨rfl, rfl, rfl⟩
    exact elimDynRed_liftReC_phases_df_gen (K := K) (decT := decT) hw0 R_ext
  have hLay :
      let qcFs := FsQC ℓ w n q Pt C K Dh encPt encT decT lam hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcFs)
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
    rcases hmk with ⟨rfl, rfl, rfl⟩
    exact outerFs_hLay_closed (n := n) (q := q) hWin hLaw C K Dh encPt encT decT lam
      R_ext hNo R_def hInstDef hSrcNodes
  have hΔ :
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)).cost →
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)).cost →
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)).cost →
      outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q ∧
      outerDFTD ℓ n + (35 * R_re.handle.cost + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q ∧
      outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q := by
    intro hcI hcH hcF; rcases hmk with ⟨rfl, rfl, rfl⟩
    exact outerFs_dyn_delta_of_id_costs hWin C K idA idB Dh encPt encT decT lam
      R_ext R_id hInstEq hCost hHdl hcI hcH hcF
  exact elimDynRed_dfSimPkg_to_natCodecHolesRB_with_outMatch (Δ := outerDFDelta ℓ n q)
    hWin hLaw hPt (fsaeadHeaderWireBij ℓ Pt) hfin
    (FsQC ℓ w n q Pt C K Dh encPt encT decT lam hw0)
    idA idB R_ext R_re.init R_re.handle R_re.finish hPh
    hNo R_id hInstEq hPkg0 hGen outerDFQinOf_hQin (outerDF_qMaxFit hWin hℓ hW) htD htS_min htS
    hLay hWidth hΔ

omit [Inhabited Pt] in
private theorem dynBFs23_natCodecHolesRB (d t : ℕ) (ht : t ∈ Finset.Ico d (qep + 1 + 2))
    (j : ℕ) (hj : j < q) (stage la : Bool)
    (hSrc : let Rd := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).B_fs stage la j (some (t - d)) t
      compNodes Rd.init ≤ fig8SrcNodes ∧ compNodes Rd.handle ≤ fig8SrcNodes ∧ compNodes Rd.finish ≤ fig8SrcNodes)
    (hPkg : DFSimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (FsAns ℓ w n q Pt C K Dh encPt encT decT lam)
      (FsQC ℓ w n q Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (outerDFQinOf Pt ℓ w n) q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j (some (t - d)) t))
    (hCost : OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j (some (t - d)) t))
    (hBdg : ∀ qep', t ∈ Finset.Ico d (qep' + 1 + 2) →
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep' q).B_fs stage la j (some (t - d)) t).totalCost q ≤
        ratchetCostBudgetN q (qep' + 1)) :
    DynFsNat6 ℓ w n q Pt hWin C K idA idB Dh encPt encT decT lam
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t) := by
  have hNo : noLIdsC (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t).init = true ∧
      noLIdsC (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t).handle = true ∧
      noLIdsC (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t).finish = true :=
    noLIdsRed_dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t
  have hGen := dynBFs_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam stage la j (some (t - d)) t
  have hHdl := clamped_fs_handle_cost_le_gen hWin hW C K idA idB Dh encPt encT decT lam
    (by omega) (fun R => R.B_fs stage la j (some (t - d)) t) (t < (q + 4) + 1 + 2)
    (fun qep' _ h => hBdg qep' (by
      rcases h with rfl | ⟨rfl, hP⟩
      · exact ht
      · exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, by omega⟩))
    (fun hgt => by
      rw [v1SessionRedsHaltedClamped_eq,
        clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam hgt]; rfl)
  with_reducible
    exact dynBFs_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
      (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t)
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t) rfl
      hNo _ _
      (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - d)) t)
      (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j (some (t - d)) t)
      hSrc hPkg hGen hCost hHdl

theorem dynBFs2_natCodecHolesRB
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    DynFsNat6 ℓ w n q Pt hWin C K idA idB Dh encPt encT decT lam
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t) :=
  dynBFs23_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam 2 t ht j hj stage la
    (B_fs_srcNodes_of_bounds2 hWin hW
      (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
      t ht j hj stage la)
    (dfPkg_B_fs2 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (outerDFHCost_B_fs2 hWin hW C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (fun qep' ht' => by
      rw [← ratchetCostBudget_eq_native]
      exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep' q).2.2.2.2.2.2.2.2.1 t ht').2.2 j hj stage la).1)

theorem dynBFs3_natCodecHolesRB
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    DynFsNat6 ℓ w n q Pt hWin C K idA idB Dh encPt encT decT lam
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t) :=
  dynBFs23_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam 3 t ht j hj stage la
    (B_fs_srcNodes_of_bounds3 hWin hW
      (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
      t ht j hj stage la)
    (dfPkg_B_fs3 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (outerDFHCost_B_fs3 hWin hW C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (fun qep' ht' => by
      rw [← ratchetCostBudget_eq_native]
      exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep' q).2.2.2.2.2.2.2.2.2.1 t ht').2.2 j hj stage la).1)

theorem dynBFsU_natCodecHolesRB
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    DynFsNat6 ℓ w n q Pt hWin C K idA idB Dh encPt encT decT lam
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
  have hNo : noLIdsC (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).init = true ∧
      noLIdsC (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).handle = true ∧
      noLIdsC (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).finish = true :=
    noLIdsRed_dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t
  have hSrc := B_fs_u_srcNodes_of_bounds hWin hW
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
    tL htL par t ht j hj stage la
  have hPkg := dfPkg_B_fs_u hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL par t ht j hj stage la
  have hGen := dynBFsU_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam stage la j tL par t
  have hCost := outerDFHCost_B_fs_u hWin hW C K idA idB Dh encPt encT decT lam tL htL par t ht j hj stage la
  have hHdl := clamped_fs_handle_cost_le_gen hWin hW C K idA idB Dh encPt encT decT lam
    (by omega) (fun R => R.B_fs_u stage la j tL par t)
    (tL ∈ admissibleLastLeakGuesses 4 ((q + 4) + 1 + 1) ∧ t ∈ Finset.Ico (healEpoch tL) ((q + 4) + 1 + 2))
    (fun qep' _ h => by
      rw [← ratchetCostBudget_eq_native]
      rcases h with rfl | ⟨rfl, htL', ht'⟩
      · exact ((((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          qep' q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la).1
      · exact ((((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          (q + 4) q).2.2.2.2.2.2.2.2.2.2.1 tL htL' par).2 t ht').2 j hj stage la).1)
    (fun hgt => by
      rw [v1SessionRedsHaltedClamped_eq,
        clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam hgt]; rfl)
  with_reducible
    exact dynBFs_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
      (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) rfl
      hNo _ _
      (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t)
      (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL par t)
      hSrc hPkg hGen hCost hHdl

end FsNat6Vars

private theorem dynBFs_agree_and_congr_of_nat {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (R_ext : FsExtRedT ℓ Pt C Dh encPt encT 0) (rDyn : FsRedT ℓ Pt C Dh encPt encT 0 (dynInTy .unit))
    (hDynEq : rDyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) R_ext)
    (R_stat : FsRedT ℓ Pt C Dh encPt encT 0 .unit)
    (hInstEq : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) idA idB R_ext = R_stat)
    (hNatEx : let hw0 := pos_of_ramWordWindow hWin
      let qcFs := FsQC ℓ w n q Pt C K Dh encPt encT decT 0 hw0
      let f := FsReFn ℓ w Pt C K Dh encPt encT decT 0 hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0
        (fsaeadHeaderWireBij ℓ Pt)
      let Ans : AnsPred J_re := FsAns ℓ w n q Pt C K Dh encPt encT decT 0
      ∃ Reach_dyn : ℕ → rDyn.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n)
          (sessPureExtCode ℓ Pt C K Dh encPt encT decT 0 w) (reSampEC f (sessBaseExtCodeC w hw0 qcFs))
          (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt)
            (fig8ToSessOps K decT rDyn)))
          (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
          (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
          ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q)
    (hEval : ∀ Z : Fig8AdvDF Pt ℓ, rDyn.eval (fun _ => Z) ((idA, idB), ()) = R_stat.eval (fun _ => Z) ())
    (hWOp : FsWOpLe ℓ Pt C K Dh encPt encT decT 0 qep q rDyn)
    (hQOut : ∀ Z : Fig8AdvDF Pt ℓ, IsQueryBoundP Z (fun qy => qy.isRight = true) q →
      IsQueryBoundP (R_stat.eval (fun _ => Z) ()) (fun qy => qy.isRight = true) (min (2 * q) (q + 2)))
    (hFit : DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q R_stat) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let qcFs := FsQC ℓ w n q Pt C K Dh encPt encT decT 0 hw0
    let pFs := mkDynOuterDFRedParams C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0 n q qcFs rDyn
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfDF := sharedWF_df Pt ℓ w n q
    let wfFs := sharedWF_fs Pt ℓ w n q
    let runM := fun A => runAdv P_args (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) () w q (min (2 * q) (q + 2))
      (ratchetCostBudgetN q (qep + 1)) (compileFig8Adv w pFs rDyn) (fun _ => A) ((idA, idB), ())
    (∀ X, Kc.df X → AdvEqW wfFs (runM X) (R_stat.eval (fun _ => X) ())) ∧
    (∀ {X X'}, Kc.df X' → AdvEqW wfDF X X' → AdvEqW wfFs (runM X) (runM X')) := by
  subst hDynEq
  have h := dynOuterDF_congr_and_agree_of_nat (sharedWF_fs Pt ℓ w n q)
    (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) hWin hPtF C K idA idB Dh encPt encT decT
    (FsQC ℓ w n q Pt C K Dh encPt encT decT 0 (pos_of_ramWordWindow hWin))
    (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) R_ext) R_stat
    (chalA := fun g₀ x y => OuterDFChalAt.fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := 0) w 0 (fsAnsCap ℓ q n) fsCapNat (.inr (.inr g₀)) x y)
    (fun _ g₀ x' => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ le_rfl x' default
      (sharedWF_fs_default ℓ w n q _))
    (fun _ g₀ x' y hy => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ le_rfl x' y hy)
    hNatEx hEval
    (elimDynRed_echoEval (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) idA idB R_ext R_stat hInstEq)
    hWOp hQOut hFit
  exact ⟨h.2, h.1⟩

set_option quotPrecheck false in
local notation "DynFsAgree" Pt:max ℓ:max w:max n:max qep:max q:max hWin:max C:max K:max idA:max idB:max Dh:max encPt:max encT:max decT:max extraTbl:max hop2PrgParams:max hop2PrfParams:max proj:max =>
  let hw0 := pos_of_ramWordWindow hWin
  let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
    hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
  let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
  let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
  let Kc := sessionClassesAbs Pt ℓ w n q
  let wfDF := sharedWF_df Pt ℓ w n q
  let wfFs := sharedWF_fs Pt ℓ w n q
  (∀ X, Kc.df X → AdvEqW wfFs (proj M X) (proj M_cl X)) ∧
  (∀ {X X'}, Kc.df X' → AdvEqW wfDF X X' → AdvEqW wfFs (proj M X) (proj M X'))

section FsAgreeVars
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
include hℓ hq32 hW hLaw hPtF

theorem dynSessionMapsAt_B_fs2_agree_and_congr
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun idx => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0 (extractPtPrfBaseIface ℓ Pt) :=
      fun idx => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx)) :
    DynFsAgree Pt ℓ w n qep q hWin C K idA idB Dh encPt encT decT extraTbl hop2PrgParams
      hop2PrfParams (fun M X => M.B_fs stage la j (some (t - 2)) t X) := by
  intro hw0 P_args R_dyn M M_cl Kc wfDF wfFs
  obtain ⟨Rd, hNat, _, _, _, _, _⟩ :=
    dynBFs2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht j hj stage la
  exact dynBFs_agree_and_congr_of_nat hWin hPtF C K idA idB Dh encPt encT decT
    (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j (some (t - 2)) t) _ rfl _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 2)) t) ⟨Rd, hNat⟩
    (fun Z => dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 2)) t (fun _ => Z))
    (dynBFs2_wOpSamp_le C K idA idB Dh encPt encT decT 0 t ht j hj stage la)
    (fun Z hZ => by
      have h0 := (outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q).B_fs2
        t ht j hj stage la Z (dfAdv_of_isQueryBoundP hZ)
      rwa [fig8ToSessOps_eval] at h0)
    (v1SessionRedsHaltedClamped_B_fs_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 stage la j (some (t - 2)) t)

theorem dynSessionMapsAt_B_fs3_agree_and_congr
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun idx => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0 (extractPtPrfBaseIface ℓ Pt) :=
      fun idx => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx)) :
    DynFsAgree Pt ℓ w n qep q hWin C K idA idB Dh encPt encT decT extraTbl hop2PrgParams
      hop2PrfParams (fun M X => M.B_fs stage la j (some (t - 3)) t X) := by
  intro hw0 P_args R_dyn M M_cl Kc wfDF wfFs
  obtain ⟨Rd, hNat, _, _, _, _, _⟩ :=
    dynBFs3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht j hj stage la
  exact dynBFs_agree_and_congr_of_nat hWin hPtF C K idA idB Dh encPt encT decT
    (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j (some (t - 3)) t) _ rfl _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 3)) t) ⟨Rd, hNat⟩
    (fun Z => dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 3)) t (fun _ => Z))
    (dynBFs3_wOpSamp_le C K idA idB Dh encPt encT decT 0 t ht j hj stage la)
    (fun Z hZ => by
      have h0 := (outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q).B_fs3
        t ht j hj stage la Z (dfAdv_of_isQueryBoundP hZ)
      rwa [fig8ToSessOps_eval] at h0)
    (v1SessionRedsHaltedClamped_B_fs_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 stage la j (some (t - 3)) t)

theorem dynSessionMapsAt_B_fs_u_agree_and_congr
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun idx => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0 (extractPtPrfBaseIface ℓ Pt) :=
      fun idx => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx)) :
    DynFsAgree Pt ℓ w n qep q hWin C K idA idB Dh encPt encT decT extraTbl hop2PrgParams
      hop2PrfParams (fun M X => M.B_fs_u stage la j tL par t X) := by
  intro hw0 P_args R_dyn M M_cl Kc wfDF wfFs
  obtain ⟨Rd, hNat, _, _, _, _, _⟩ :=
    dynBFsU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 tL htL par t ht j hj stage la
  exact dynBFs_agree_and_congr_of_nat hWin hPtF C K idA idB Dh encPt encT decT
    (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j tL par t) _ rfl _
    (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j tL par t) ⟨Rd, hNat⟩
    (fun Z => dynBFsU_eval (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j tL par t (fun _ => Z))
    (dynBFsU_wOpSamp_le C K idA idB Dh encPt encT decT 0 tL htL par t ht j hj stage la)
    (fun Z hZ => by
      have h0 := (outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q).B_fs_u
        tL htL par t ht j hj stage la Z (dfAdv_of_isQueryBoundP hZ)
      rwa [fig8ToSessOps_eval] at h0)
    (v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 stage la j tL par t)

end FsAgreeVars

end Computational.Proofs.WordRAM.Session.OuterDFDynFsHoles
