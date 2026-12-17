/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in public SPQR parameter and DynKit definitions
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynInTy and elimDynInitOnlyRed appear in public dynamic runtime-bound transfer theorems
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK appears in public SpkLiftCtx combinators
public import Computational.Proofs.WordRAM.Session.OuterDFSimHooks  -- proof-setup: allow-public-import outerOpHooks, SnapWFProd, and ghostJoinEval appear in public GhostSnapWFW theorems
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import SpqrStateSplitInline, SessBaseRedParams, SessCoinBaseRedParams, and SimHoles appear in public reducers
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.AutoSessRestRouter
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight `1600` SPQR + `spkOpCapTight` Reducers, `GhostSnapWFW`, `SpkLiftCtx` `SessOK` Combinators, and Generic `elimDynInitOnlyRed` Transfer (`Session/SpkSessOKLib`)

**Not trusted.** Provides the shared Word-RAM runtime-bound infrastructure for `SC4` (`C5`) and
`SC1`'s `C9` dynamic-ID counterparts (`DynIdsCompile`):

1. **Tight `1600`-Multiplier `atomicSpqrStateSplitTbl` & `spkOpCapTight` (`§1`)**:
   * Instantiates `atomicSpqrStateSplitTbl ℓ Pt w` (`OpTableOKSize` at `(1600, 1600)`), tightens
     `spkOpCapTight`, generalizes `SpkFlatInputTy2048`, and proves unconditional
     `sessBaseAdvSimHoles_tight_of_runtime` and `sessCoinBaseSimHoles_tight_of_runtime`.
2. **`w ∈ [64, 192]`-Safe `GhostSnapWFW` & `1600`-Slope `sessCw1600` (`§2`)**:
   * Bounds stored snapshot epochs by `epMax` across `64 ≤ w ≤ 192` so `.ghostStateSplit` and
     `.ghostStateJoin` fit and satisfy `ioW` bounds.
3. **Generic `elimDynInitOnlyRed` Transfer & Unified `SpkLiftCtx` `SessOK` Combinators (`§3–§4`)**:
   * Proves a generic runtime-bounds transfer from static `(idA, idB)` families to
     `DynIdsCompile.dynPatchInitOnlyRed`, and packages `reSampC ∘ dropSamplePtC ∘ liftC` across
     `coinOnlyIface` and `extractPtPrfBaseIface`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (sessPrimAnsBudget)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessPrimArgs advWire coinWire gameOf
  sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow
  TransducerWireSpec)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort AtomicUnifBase B BV256 BV512 Comp
  CostedReduction Env Expr GameCodec GhostStT IdKey Iface Ops PK PtT Sig Ty U32 UniformSamplerTag
  Var atomicBaseSamplers atomicPureOps atomicSessionOps atomicSig bits coinOnlyIface
  drRecvChainT drSenderChainT e2eSessionCodec extractPtPrfBaseIface ghostJoinEval ghostPartsT
  ghostSplitEval ghostStIo liftRen)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimImpl sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl PostLe SampQTbl TEmbed WireBij guardQ liftC
  liftC_cost_le liftE postC_get qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (liftEnv1 liftEnv2)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bv8_list_len
  encode_option_len_le encode_option_none_len encode_plain_len encode_prod_len
  sessPrimImpl_shortAnsAt shortAnsAt_sessPrimSigma_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compMFOpB_covers compMFTbl
  compMFTbl_bnd compOpW compSz)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR SampR asmExtCodeC
  asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_R concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (encode_ghostState_eq
  encode_privateKey_eq_bytesToKey32)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_bnd0
  atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extR
  withInlineE_opTableOKSize_covers)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN fits_mono)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS unifSamplersR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono opCapL)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm spqrCod_adm
  symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (aFramePt layNoNatTag_sLayPt ptBitsOf
  ptBitsOf_spec sLayPt)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (SnapWFProd)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer curveOpDomSer_bits
  extractPtPrfChalSer extractPtPrfChalSer_bits flatTimeConst grpOpDomSer grpOpDomSer_bits
  layNoNatTag prefixedFlatSer_bits prefixedFlatSer_time_le ptDecDomSer ptDecDomSer_bits
  ptEncDomSer ptEncDomSer_bits regQ_ge13 sEnc_eq_aEnc samplePtDomSer samplePtDomSer_bits
  sessDomIn sessDomSer sessDomSer_bits sessDomTy sessDom_bitCodec sessDom_noTbl sessDom_tyFlat
  sessOpFlat sessOpTagBits spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer
  symOpDomSer_bits tyFlat tyFlat_noTbl valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit HioD)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv
  appendEnv_get_wkBotVar botVar dynExtOps dynInTy elimDynComp elimDynExpr elimDynExpr_eval
  instDynComp instDynExpr noLIdsE pureOpLiftSession ren2 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (elimDynInitOnlyRed mkInitOnlyDynRed
  valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessPureOpSz)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK compFitsW_renameM dynX_renameM
  envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extR)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC
  dropSamplePtC_cost isSamplePt liftSessBaseRed liftSessCoinBaseRed noSamp
  noSamplePt_sessCoinPt_liftC noSamplePt_sessPt_liftC ptStbl ptStblC reSampEC sessBaseIface
  sessBaseReSampFn sessBaseReSampWireBij sessBaseWireBij sessCoinBaseIface sessCoinBaseReSampFn
  sessCoinBaseReSampWireBij sessCoinBaseWireBij sessPtIface sessTblC withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (spqrChainAddEpochDomSer
  spqrChainAddEpochDomSer_bits spqrChainAddEpochDomSer_time_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (compileExpr_sessSpqrExtCode_ok
  pureOkOpB sessOkOpB sessSpqrExtCode sessSpqrExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length sessLeafCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseAdvSimHoles SessBaseRedParams
  SessCoinBaseRedParams SessCoinBaseSimHoles extractPtPrfBaseWireBij postLe_sessTblC)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB SerNatOKP blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  gen_of_exprGen_asmOn nativeRC preReSampAtomicSampCode reSampEC_sessBase_eq
  reSampEC_sessCoinBase_eq sessLiftOpPred sessionRAMTimeMax_fits_headroom)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode_desOK_of_fits
  flatPtCodecCode_serNatOKP nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (reSamp_liftSessCoinBaseRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (SpqrStateSplitInline
  reSamp_liftSessBaseRedPt_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le sessClass_allGameQueries
  sessClass_queryBound sessGameCodecCode smRBits smRMaxFlatConst smRSerCode_serNatOKP smR_decR)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renExpr wk1Comp
  wk1Ren)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_dropSamplePtC_eq
  compNodes_le_size compNodes_liftC_le compQFit_true compReq_reSampC gsuppFiniteAll_of_layEnc_cap
  mkCapTagEntry nativeRC_reSampR_eq queriesIn_true sessBasePtPrfCapOf sessBasePtPrfCapOf_le
  sessBasePtPrfQCOf sessBasePtPrfQCOf_ok sessBasePtPrf_adm sessBasePtPrf_himpl_of_cap
  sessCoinBaseCapOf sessCoinBaseCapOf_le sessCoinBaseQCOf sessCoinBaseQCOf_ok sessCoinBase_adm
  sessCoinBase_himpl_of_cap sessPrimImpl_encode_le_spkOpCap sessPrimOpQEntry
  sessTbl_post_exprNodes smQDesCode_desOK_sharp spkOpCap spkSessDelta spkSessDst spkSessFB
  spkSessHB spkSessRespCap spkSessTD spkSessTS spkSessXF spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)

namespace Computational.Proofs.WordRAM.Session.SpkSessOKLib

set_option quotPrecheck false in set_option hygiene false in
local notation "SOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
set_option quotPrecheck false in set_option hygiene false in
local notation "PtIface" => extractPtPrfBaseIface ℓ Pt
set_option quotPrecheck false in set_option hygiene false in
local notation "BaseIf" => sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface
set_option quotPrecheck false in set_option hygiene false in
local notation "CoinIf" => sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
set_option quotPrecheck false in set_option hygiene false in
local notation "SpqrE" => sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
set_option quotPrecheck false in set_option hygiene false in
local notation "BaseF" => sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface
set_option quotPrecheck false in set_option hygiene false in
local notation "CoinF" => sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam
set_option quotPrecheck false in set_option hygiene false in
local notation "BaseAnsT" => sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
set_option quotPrecheck false in set_option hygiene false in
local notation "CoinAnsT" => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
set_option quotPrecheck false in set_option hygiene false in
local notation "BaseQCT" => sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam
set_option quotPrecheck false in set_option hygiene false in
local notation "CoinQCT" => sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam
set_option quotPrecheck false in set_option hygiene false in
local notation "BaseDKT" => sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam
set_option quotPrecheck false in set_option hygiene false in
local notation "CoinDKT" => sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam
set_option quotPrecheck false in set_option hygiene false in
local notation "PureLift" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam

/-! ## §1. Tight `1600` SPQR Inline Table, `spkOpCapTight`, `SpkFlatInputTy2048`, & `SimHoles` Reducers -/

section TightSpqrAndCaps

/-- Unconditional `SpqrStateSplitInline` witness from `InlineSpqrStateSplit.atomicSpqrStateSplitTbl`
(`1600 ≤ 16384`, `7 ≤ 32`, `4221 ≤ 32768`, `0 ≤ W`). -/
@[expose] def spqrStateSplitInlineInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {w : ℕ}
    (hw64 : 64 ≤ w) : SpqrStateSplitInline ℓ Pt w where
  tbl := atomicSpqrStateSplitTbl ℓ Pt w
  ok := atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hw64
  covers := atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w
  bnd :=
    (atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 (Nat.le_refl w) (compSz ℓ Pt w) (fun _ => le_rfl)).mono
      (fun _ _ => Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 1600 ≤ 16384))
        (Nat.mul_le_mul_right _ (by decide : 1600 ≤ 16384)))
      (by decide : 7 ≤ 32) (by decide : 4221 ≤ 32768) (fun _ => Nat.zero_le _)

private theorem compMFTbl_orElse_spqr1600_bnd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) :
    TblBnd ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))
      (fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v)
      7 4221 w (fun o => 2 ^ 16 + 1024 * (atomicPureOps ℓ Pt).cost o) :=
  TblBnd.orElse
    ((compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) (Nat.le_refl w)).mono
      (fun _ _ => Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 1600))
        (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 1600)))
      le_rfl le_rfl (fun o => by dsimp only [compOpW]; omega))
    ((atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 (Nat.le_refl w) (compSz ℓ Pt w)
      (fun _ => le_rfl)).mono (fun _ _ => le_rfl) le_rfl le_rfl (fun _ => Nat.zero_le _))

/-- Tight `(1600, 1600, sessPureOpSz ℓ Pt w)` `OpTableOKSize` for `sessSpqrExtCode` with
`atomicSpqrStateSplitTbl ℓ Pt w` (`64 ≤ w`). -/
theorem sessSpqr1600_opTableOKSize {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) :
    OpTableOKSize (SpqrE).opX (sessLiftOpPred (fun o => pureOkOpB o = true))
      1600 1600 (sessPureOpSz ℓ Pt w) := by
  have hcov := withInlineE_opTableOKSize_covers (loopBase (atomicPureOps ℓ Pt))
    ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))
    (compMFTbl_orElse_spqr1600_bnd hw64)
  rintro ((((o₁ | _) | _) | _) | _) ho x
  · refine hcov o₁ ?_ x
    by_cases hs : o₁ = .spqrStateSplit
    · subst hs; exact InlineTbl.orElse_covers (Or.inr (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w))
    · have hMF : compMFOpB o₁ = true := by cases o₁ <;> first | exact absurd rfl hs | exact ho
      exact InlineTbl.orElse_covers (Or.inl (compMFOpB_covers ℓ Pt w hw64 o₁ hMF))
  all_goals exact ho.elim

private theorem sessSpqr1600_extR32 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) : ExtR 32 SpqrE :=
  sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR
    (withInlineE_extR _ _
      { findB := fun _ ra rb => by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
        anyB := fun _ ra rb => by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
        mapB := fun _ ra rb => by show max 5 (max ra (rb + 4)) ≤ _; omega
        foldrB := fun _ ra rb rc => by show max 5 (max rb (max (ra + 1) (rc + 4))) ≤ _; omega
        op := fun _ ra => by show ra ≤ _; omega }
      (compMFTbl_orElse_spqr1600_bnd hw64) (by decide : 7 ≤ 32)))))

/-- Tightened per-`SessOp` encoded-answer bit cap. -/
@[expose] def spkOpCapTight (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcEnc | .sym .aes256CbcDec | .sym .signalMsgEncode => 18 * ℓ + 2 ^ 20
  | .grp .ptEncBytes => 2 ^ 17
  | .spqr .spqrNegotiateInit | .spqr .spqrBraidSend | .spqr .spqrBraidRecv => 2 ^ 20
  | .spqr .spqrChainFromVn | .spqr .spqrChainAddEpoch => 2 ^ 23
  | .spqr .spqrChainNextKey => 2048
  | .spqr _ => 2 ^ 17
  | _ => 2048

theorem spkOpCapTight_le_spkOpCap (ℓ : ℕ) (o : SessOp) :
    spkOpCapTight ℓ o ≤ spkOpCap ℓ o := by
  rcases o with o | o | o | _ | _ | _ | _ <;> try cases o
  all_goals dsimp only [spkOpCapTight, spkOpCap]; omega

theorem spkOpCapTight_le_outer (ℓ : ℕ) (o : SessOp) :
    spkOpCapTight ℓ o ≤ 18 * ℓ + 2 ^ 23 := by
  rcases o with o | o | o | _ | _ | _ | _ <;> try cases o
  all_goals dsimp only [spkOpCapTight]; omega

/-- Every honest `sessPrimImpl` output encodes in `≤ spkOpCapTight ℓ q.1` bits. -/
theorem sessPrimImpl_encode_le_spkOpCapTight {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q : SessPrimQuery ℓ Pt) (a : SessOp.Cod ℓ Pt q.1)
    (ha : a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q)) :
    ((instBitCodecSessCod ℓ Pt q.1).encode a).length ≤ spkOpCapTight ℓ q.1 := by
  have hold := sessPrimImpl_encode_le_spkOpCap hPt512 C K Dh encPt encT decT lam q a ha
  have hshort := (shortAnsAt_sessPrimSigma_iff ℓ (sessPrimAnsBudget ℓ) q a).mp
    (sessPrimImpl_shortAnsAt ℓ Pt hPt512 C K Dh encPt encT decT lam q a ha)
  rcases q with ⟨o, x⟩
  rcases o with o | o | o | _ | _ | o | _
  · cases o with
    | aes256CbcEnc =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨k, iv, pt⟩ := x
        change (BitCodec.encode (SessOp.eval ℓ Pt C K Dh encPt encT decT lam
          (.sym .aes256CbcEnc) (k, iv, pt))).length ≤ 18 * ℓ + 2 ^ 20
        dsimp only [SessOp.eval, SessionPrim.symEval]; rw [encode_bv8_list_len]
        have := List.length_take_le (32 * (ℓ / 32 + 2))
          (CryptoGames.LibsignalSession.aesCbcEncrypt C.E k iv pt.toList)
        have := Nat.mul_div_le ℓ 32; omega
    | aes256CbcDec =>
        change (BitCodec.encode a).length ≤ 18 * ℓ + 2 ^ 20
        exact (encode_option_len_le a (8 * ℓ) fun p _ => (encode_plain_len ℓ p).le).trans (by omega)
    | signalMsgEncode =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨⟨msgVer, rk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩ := x
        change (BitCodec.encode (SessOp.eval ℓ Pt C K Dh encPt encT decT lam
          (.sym .signalMsgEncode) ((msgVer, rk, ctr, prevCtr), ct, pqMsg, addr?, idS, idR,
            macKey))).length ≤ 18 * ℓ + 2 ^ 20
        dsimp only [SessOp.eval, SessionPrim.symEval]; rw [encode_bv8_list_len]
        have := List.length_take_le (32 * (2 * (ℓ / 32) + 24))
          (CryptoGames.LibsignalSession.SignalMessage.new C.F
            CryptoVerification.LibsignalProtoCodec.protoSignalCodec msgVer macKey addr? rk ctr
            prevCtr ct idS idR pqMsg).serialized
        have := Nat.mul_div_le ℓ 32; omega
    | _ => exact hold
  · cases o with
    | ptEncBytes => dsimp only [sessPrimAnsBudget, spkOpCapTight] at hshort ⊢; omega
    | _ => exact hold
  · cases o with
    | spqrChainNextKey =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        change (BitCodec.encode (SessionPrim.spqrChainNextKeyEval C.F x.1 x.2)).length ≤ 2048
        dsimp only [SessionPrim.spqrChainNextKeyEval]
        rcases CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal
            (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith C.F) x.1 x.2 with
          _ | ⟨next', _, ⟨idx, mkBytes⟩⟩
        · change (BitCodec.encode
            (true, (none : Option (Bytes × BitVec 32 × BitVec 256)))).length ≤ 2048
          rw [encode_prod_len, encode_bool_length, encode_option_none_len]; decide
        · dsimp only; rw [encode_prod_len, encode_bool_length]
          refine (Nat.add_le_add_left (encode_option_len_le _ 577 fun p hp => ?_) 1).trans (by decide)
          injection hp with hp'; subst hp'
          rw [encode_prod_len, encode_prod_len, encode_bv8_list_len, encode_bitVec_length,
            encode_bitVec_length]
          dsimp only; have := List.length_take_le 32 next'; omega
    | _ => dsimp only [sessPrimAnsBudget, spkOpCapTight] at hshort ⊢; omega
  all_goals exact hold

section TightCapsImp
variable (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Tight per-tag answer cap on `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
@[expose] def sessBasePtPrfCapTight : (BaseIf).Tag → ℕ :=
  sessBasePtPrfCapOf ℓ (spkOpCapTight ℓ) (2 ^ 17)

/-- Tight per-tag answer cap on `sessCoinBaseIface`. -/
@[expose] def sessCoinBaseCapTight : (CoinIf).Tag → ℕ :=
  sessCoinBaseCapOf ℓ (spkOpCapTight ℓ)

theorem sessBasePtPrfCapTight_le (g : (BaseIf).Tag) :
    sessBasePtPrfCapTight ℓ g ≤ 64 * ℓ + 2 ^ 26 :=
  (sessBasePtPrfCapOf_le (spkOpCapTight_le_outer ℓ) (by omega) (by omega) g).trans (by omega)

theorem sessCoinBaseCapTight_le (g : (CoinIf).Tag) :
    sessCoinBaseCapTight ℓ g ≤ 64 * ℓ + 2 ^ 26 :=
  (sessCoinBaseCapOf_le (spkOpCapTight_le_outer ℓ) (by omega) g).trans (by omega)

end TightCapsImp

section TightCapsExp
variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- Tight per-tag `AnsPred` on `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
@[expose] def sessBasePtPrfAnsPredTight : AnsPred BaseIf :=
  fun g _ y =>
    (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt _ (adm_noTbl _ (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))) y).length ≤
      sessBasePtPrfCapTight ℓ g

/-- Tight per-tag `AnsPred` on `sessCoinBaseIface`. -/
@[expose] def sessCoinBaseAnsPredTight : AnsPred CoinIf :=
  fun g _ y =>
    (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt _ (adm_noTbl _ (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))) y).length ≤
      sessCoinBaseCapTight ℓ g

open scoped Computational.Proofs.WordRAM.Session.SpkSessQuery

/-- Tight all-tag `QueryCode` for `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
@[expose] def sessBasePtPrfQueryCodeTight (w : ℕ) (hw0 : 0 < w) : QueryCode BaseIf :=
  mkSessQC ℓ Pt BaseIf
    (sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface (extractPtPrfBaseWireBij ℓ Pt))
    w hw0 [false] (spkOpCapTight ℓ) ()
    (fun (B : WireBij _ BaseIf) (_ : Unit) =>
      mkCapTagEntry B w hw0 (g := Sum.inr (Sum.inr ())) (2 ^ 17)
        (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]) trivial)

/-- Tight all-tag `QueryCode` for `sessCoinBaseIface`. -/
@[expose] def sessCoinBaseQueryCodeTight (w : ℕ) (hw0 : 0 < w) : QueryCode CoinIf :=
  mkSessQC ℓ Pt CoinIf (sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam) w hw0 []
    (spkOpCapTight ℓ) g₀ (fun _ g₀ => nomatch g₀)

end TightCapsExp

section TightQCOk
variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
include hLaw hPt

theorem sessBasePtPrfQueryCodeTight_ok {w Bmul : ℕ} (hw0 : 0 < w)
    (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros) :
    let f := BaseF w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface w hw0
      (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    QueryCodeOKOn (O := SOps) (I := reSampI BaseIf f) w M (aEnc ℓ Pt) BaseAnsT Bmul (fun _ => True)
      (reSampQC f (BaseQCT w hw0)) :=
  sessBasePtPrfQCOf_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap M (spkOpCapTight ℓ)
    (2 ^ 17) (fun o => (spkOpCapTight_le_outer ℓ o).trans (by omega)) (by omega)

theorem sessCoinBaseQueryCodeTight_ok {w Bmul : ℕ} (hw0 : 0 < w)
    (hcap : Fits w (64 * ℓ + 2 ^ 26)) (M : RAMMacros) :
    let f := CoinF w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec; letI := BR.pairCodec
    QueryCodeOKOn (O := SOps) (I := reSampI CoinIf f) w M (aEnc ℓ Pt) CoinAnsT Bmul (fun _ => True)
      (reSampQC f (CoinQCT w hw0)) :=
  sessCoinBaseQCOf_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap M (spkOpCapTight ℓ)
    (fun o => (spkOpCapTight_le_outer ℓ o).trans (by omega))

end TightQCOk

section TightGsupp
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
include hLaw

theorem sessBasePtPrf_gsuppFiniteAll_tight (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (reSampI BaseIf (BaseF w hw0)) BaseAnsT :=
  gsuppFiniteAll_of_layEnc_cap (I := reSampI BaseIf (BaseF w hw0)) hLaw
    (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam) (sessBasePtPrfCapTight ℓ)

theorem sessCoinBase_gsuppFiniteAll_tight (w : ℕ) (hw0 : 0 < w) :
    GsuppFiniteAll (reSampI CoinIf (CoinF w hw0)) CoinAnsT :=
  gsuppFiniteAll_of_layEnc_cap (I := reSampI CoinIf (CoinF w hw0)) hLaw
    (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam) (sessCoinBaseCapTight ℓ)

end TightGsupp

section TightHimpl
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
include hPt512

theorem sessBasePtPrf_himpl_tight :
    let J := BaseIf
    ∀ (g' : J.Tag) (x' : (J.dom g').denote)
      (u : ((unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt)).Range (J.enc g' x'))),
      u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv (PtPrfG Pt)
          (J.enc g' x')) →
      BaseAnsT g' x' (J.dec g' x' u) :=
  sessBasePtPrf_himpl_of_cap C K Dh encPt encT decT lam (spkOpCapTight ℓ) (2 ^ 17) le_rfl
    (by decide) (sessPrimImpl_encode_le_spkOpCapTight hPt512 C K Dh encPt encT decT lam)

theorem sessCoinBase_himpl_tight :
    let J := CoinIf
    ∀ (g' : J.Tag) (x' : (J.dom g').denote)
      (u : ((unifSpec + sessPrimSpec ℓ Pt).Range (J.enc g' x'))),
      u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simCoin (J.enc g' x')) →
      CoinAnsT g' x' (J.dec g' x' u) :=
  sessCoinBase_himpl_of_cap C K Dh encPt encT decT lam (spkOpCapTight ℓ) le_rfl
    (sessPrimImpl_encode_le_spkOpCapTight hPt512 C K Dh encPt encT decT lam)

end TightHimpl

private theorem sessSpqr_tight_redGenOK1_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) (unifSpec + T)}
    (hSmp : J.smp = atomicBaseSamplers ℓ Pt) {f : SampFn J}
    (hRand : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)))
    [BitCodec (Σ g : (reSampI J f).Tag, ((reSampI J f).dom g).denote)]
    [BitCodec (Σ q' : (Σ g : (reSampI J f).Tag, ((reSampI J f).dom g).denote),
      (wireSpec (reSampI J f)).Range q')]
    {A : AnsPred (reSampI J f)} {QC : QueryCode J}
    (hQC : QueryCodeOKOn (O := SOps) (I := reSampI J f) w RAMMacros.none (aEnc ℓ Pt) A 35
      (fun _ => True) (reSampQC f QC))
    (hECeq : reSampEC f (asmExtCodeC (O := SOps) (preReSampAtomicSampCode hSmp w (by omega)) QC
        concreteCompMapCfmCode) =
      asmExtCodeC (atomicSampCodeR (I := reSampI J f) w (by omega) hRand) (reSampQC f QC)
        concreteCompMapCfmCode)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R_rs : CostedReduction SOps (reSampI J f) G Cd rIn aIn aOut out)
    (hOpsRs : RedOps (sessLiftOpPred (fun o => pureOkOpB o = true)) R_rs) :
    RedGenOK1 (O := SOps) (I := reSampI J f) 35 w RAMMacros.none (aEnc ℓ Pt) A SpqrE
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode hSmp w (by omega)) QC
        concreteCompMapCfmCode)) R_rs := by
  have hsamp : Compile.ExtAssembleC.SampCodeOK (O := SOps) (I := reSampI J f) w RAMMacros.none
      (aEnc ℓ Pt) A 35 (atomicSampCodeR (I := reSampI J f) w (by omega) hRand) := by
    rw [← sEnc_eq_aEnc ℓ Pt]; exact atomicSampCodeR_ok35' (I := reSampI J f) A hw64 hRand
  rw [hECeq]
  exact gen_of_exprGen_asmOn SpqrE (atomicSampCodeR (I := reSampI J f) w (by omega) hRand)
    (reSampQC f QC) concreteCompMapCfmCode (fun _ => True) R_rs
    (P := sessLiftOpPred (fun o => pureOkOpB o = true))
    (fun e he => compileExpr_sessSpqrExtCode_ok hw64 (by decide) (by omega)
      (atomicSpqrStateSplitTbl ℓ Pt w) (atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hw64)
      (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w) e he)
    hsamp hQC (concreteCompMapCfmCode_ok le_rfl) hOpsRs
    ⟨queriesIn_true _, queriesIn_true _, queriesIn_true _⟩ (by decide)

section TightRedGen
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
  (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w (64 * ℓ + 2 ^ 26))
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
include hLaw hPt hw64 hw192 hcap

theorem sessBasePtPrf_tight_redGenOK1
    (R : CostedReduction SOps (withAtomicSmp PtIface) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) :
    let hw0 : 0 < w := by omega
    let f := BaseF w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface w hw0
      (extractPtPrfBaseWireBij ℓ Pt)
    @RedGenOK1 _ SOps _ _ (reSampI BaseIf f) _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w
      RAMMacros.none (aEnc ℓ Pt) BaseAnsT SpqrE
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) (BaseQCT w hw0)
        concreteCompMapCfmCode))
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface R)) := by
  intro hw0 f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  exact sessSpqr_tight_redGenOK1_core hw64 hw192 rfl rfl
    (sessBasePtPrfQueryCodeTight_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    (reSampEC_sessBase_eq w hw0 _) _ (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps)

theorem sessCoinBase_tight_redGenOK1
    (R : CostedReduction SOps (coinOnlyIface ℓ Pt) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) :
    let hw0 : 0 < w := by omega
    let f := CoinF w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    @RedGenOK1 _ SOps _ _ (reSampI CoinIf f) _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w
      RAMMacros.none (aEnc ℓ Pt) CoinAnsT SpqrE
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) (CoinQCT w hw0)
        concreteCompMapCfmCode))
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)) := by
  intro hw0 f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  exact sessSpqr_tight_redGenOK1_core hw64 hw192 rfl rfl
    (sessCoinBaseQueryCodeTight_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    (reSampEC_sessCoinBase_eq w hw0 _) _ (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps)

end TightRedGen

@[expose] noncomputable def sessSpqr_tight_dynKit_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) (unifSpec + T)}
    (hSmp : J.smp = atomicBaseSamplers ℓ Pt) (f : SampFn J)
    (hRand : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)))
    (A : AnsPred (reSampI J f)) (hFin : GsuppFiniteAll (reSampI J f) A) (QC : QueryCode J)
    (hECeq : reSampEC f (asmExtCodeC (O := SOps) (preReSampAtomicSampCode hSmp w (by omega)) QC
        concreteCompMapCfmCode) =
      asmExtCodeC (atomicSampCodeR (I := reSampI J f) w (by omega) hRand) (reSampQC f QC)
        concreteCompMapCfmCode) :
    DynKit (I := reSampI J f) w RAMMacros.none (aEnc ℓ Pt) A SpqrE
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode hSmp w (by omega)) QC
        concreteCompMapCfmCode)) :=
  DynKit.ofSize (I := reSampI J f) (A := A)
    (sessSpqrExtCode_extOKOn_false (atomicSpqrStateSplitTbl ℓ Pt w) (by decide)) hFin
    (sessSpqr1600_opTableOKSize hw64) (fun _ _ => 6) (fun g x => QC.XQ g x + 6)
    (fun e _ => ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e)
    (fun e ρ he => exprCalls_of_exprOps e ρ he)
    (fun s' _ e ρ _ => by
      rw [hECeq]
      change (atomicSampCodeR (I := reSampI J f) w (by omega) hRand).XS s' (e.eval ρ) + 6 ≤ 6
      have h0 : (atomicSampCodeR (I := reSampI J f) w (by omega) hRand).XS s' (e.eval ρ) = 0 :=
        unifSampCodeR_XS (atomicBaseRand ℓ Pt w (by omega)) hRand s' (e.eval ρ)
      omega)
    (fun _ _ _ _ _ => by rw [hECeq]; exact le_rfl)

section TightDynKitDefs
variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  {w : ℕ} (hw64 : 64 ≤ w)
include hLaw

/-- Tight `(1600, 1600)` run-local `DynKit` for `sessBaseIface … (extractPtPrfBaseIface ℓ Pt)`. -/
@[expose] noncomputable def sessBasePtPrfTightDynKit :
    let hw0 : 0 < w := by omega
    let f := BaseF w hw0
    DynKit (I := reSampI BaseIf f) w RAMMacros.none (aEnc ℓ Pt)
      (BaseAnsT : AnsPred (reSampI _ f)) SpqrE
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) (BaseQCT w hw0)
        concreteCompMapCfmCode)) :=
  sessSpqr_tight_dynKit_core hw64 rfl (BaseF w (by omega)) rfl BaseAnsT
    (sessBasePtPrf_gsuppFiniteAll_tight hLaw w (by omega)) (BaseQCT w (by omega))
    (reSampEC_sessBase_eq w (by omega) _)

/-- Tight `(1600, 1600)` run-local `DynKit` for `sessCoinBaseIface`. -/
@[expose] noncomputable def sessCoinBaseTightDynKit :
    let hw0 : 0 < w := by omega
    let f := CoinF w hw0
    DynKit (I := reSampI CoinIf f) w RAMMacros.none (aEnc ℓ Pt)
      (CoinAnsT : AnsPred (reSampI _ f)) SpqrE
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) (CoinQCT w hw0)
        concreteCompMapCfmCode)) :=
  sessSpqr_tight_dynKit_core hw64 rfl (CoinF w (by omega)) rfl CoinAnsT
    (sessCoinBase_gsuppFiniteAll_tight hLaw w (by omega)) (CoinQCT w (by omega))
    (reSampEC_sessCoinBase_eq w (by omega) _)

end TightDynKitDefs

section TightParamsDefs
variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (w : ℕ) (hw0 : 0 < w) (n q : ℕ) {rIn : Ty (atomicSig ℓ Pt)}

/-- Concrete `SessBaseRedParams` at `B = 35` using `atomicSpqrStateSplitTbl` and
`sessBasePtPrfQueryCodeTight`. -/
@[expose] def mkSpkSessBaseParamsTight
    (R : CostedReduction SOps (withAtomicSmp PtIface) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :
    SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface :=
  let EC := asmExtCodeC (O := SOps) (preReSampAtomicSampCode rfl w hw0) (BaseQCT w hw0)
    concreteCompMapCfmCode
  { B := 35, E := SpqrE, EC := EC
    rc := nativeRC SpqrE EC
      (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface R)
      (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
      spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) }

/-- Concrete `SessCoinBaseRedParams` at `B = 35` using `atomicSpqrStateSplitTbl` and
`sessCoinBaseQueryCodeTight`. -/
@[expose] def mkSpkSessCoinParamsTight
    (R : CostedReduction SOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :
    SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
  let EC := asmExtCodeC (O := SOps) (preReSampAtomicSampCode rfl w hw0) (CoinQCT w hw0)
    concreteCompMapCfmCode
  { B := 35, E := SpqrE, EC := EC
    rc := nativeRC SpqrE EC (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
      (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
      spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) }

end TightParamsDefs

/-- Input-type obligations on `rIn` with `≤ 2048`-bit ceiling, covering static and `dynInTy`
inputs simultaneously. -/
structure SpkFlatInputTy2048 (ℓ w n : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (rIn : Ty (atomicSig ℓ Pt)) [BitCodec rIn.denote] : Prop where
  hadm : adm ℓ Pt rIn = true
  hno : layNoNatTag (sLayPt ℓ Pt rIn (adm_noTbl rIn hadm)) = true
  hdes_eq : ∀ hw0 o,
    (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).des rIn o =
      (SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).des rIn o
  hdesLen_eq : ∀ hw0,
    (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn =
      (SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn
  henc : ∀ x : rIn.denote,
    BitCodec.encode x = (rIn.bitCodec (adm_noTbl rIn hadm)).encode x ∧
    (BitCodec.encode x).length ≤ 2048 ∧
    4 + ndesTD (sLayPt ℓ Pt rIn (adm_noTbl rIn hadm)) w (BitCodec.encode x).length ≤ spkSessTD ℓ n

private theorem mkSpkFlatInputTy2048 {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (k : ℕ) (hk : k ≤ 2048)
    (hadm : adm ℓ Pt rIn = true) (hno : layNoNatTag (sLayPt ℓ Pt rIn (adm_noTbl rIn hadm)) = true)
    (hdes : ∀ hw0 o, (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).des rIn o =
      (SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).des rIn o)
    (hdesLen : ∀ hw0, (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn =
      (SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).desLen rIn)
    (heq : ∀ x : rIn.denote, BitCodec.encode x = (rIn.bitCodec (adm_noTbl rIn hadm)).encode x)
    (hlen : ∀ x : rIn.denote, (BitCodec.encode x).length = k)
    (hnd : 4 + ndesTD (sLayPt ℓ Pt rIn (adm_noTbl rIn hadm)) w k ≤ spkSessTD ℓ n) :
    SpkFlatInputTy2048 ℓ w n Pt rIn :=
  ⟨hadm, hno, hdes, hdesLen, fun x => ⟨heq x, by rw [hlen x]; exact hk, by rw [hlen x]; exact hnd⟩⟩

section FlatInputInsts
variable (ℓ w n : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (hw192 : w ≤ 192)
include hw192

theorem spkFlatInputTy2048_dynInTy_bv256 : SpkFlatInputTy2048 ℓ w n Pt (dynInTy BV256) :=
  mkSpkFlatInputTy2048 768 (by decide) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => by
      change ((BitCodec.encode x.1.1 ++ BitCodec.encode x.1.2) ++ BitCodec.encode x.2).length = 768
      rw [List.length_append, List.length_append, encode_identityKey_len, encode_identityKey_len, encode_bitVec_length])
    (by dsimp only [dynInTy, IdsT, ndesTD, layK, sLayPt, aFramePt, Option.getD,
          Native.LeafSpec.Frame.size, spkSessTD]; omega)

theorem spkFlatInputTy2048_dynInTy_prod_bv256 :
    SpkFlatInputTy2048 ℓ w n Pt (dynInTy (.prod BV256 BV256)) :=
  mkSpkFlatInputTy2048 1024 (by decide) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => by
      change ((BitCodec.encode x.1.1 ++ BitCodec.encode x.1.2) ++
        (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)).length = 1024
      rw [List.length_append, List.length_append, List.length_append, encode_identityKey_len,
        encode_identityKey_len, encode_bitVec_length, encode_bitVec_length])
    (by dsimp only [dynInTy, IdsT, ndesTD, layK, sLayPt, aFramePt, Option.getD,
          Native.LeafSpec.Frame.size, spkSessTD]; omega)

theorem spkFlatInputTy2048_dynInTy_hop2Chall :
    SpkFlatInputTy2048 ℓ w n Pt (dynInTy (.prod BV256 (.prod BV256 BV256))) :=
  mkSpkFlatInputTy2048 1280 (by decide) rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => by
      change ((BitCodec.encode x.1.1 ++ BitCodec.encode x.1.2) ++
        (BitCodec.encode x.2.1 ++ (BitCodec.encode x.2.2.1 ++ BitCodec.encode x.2.2.2))).length = 1280
      rw [List.length_append, List.length_append, List.length_append, List.length_append,
        encode_identityKey_len, encode_identityKey_len, encode_bitVec_length, encode_bitVec_length,
        encode_bitVec_length])
    (by dsimp only [dynInTy, IdsT, ndesTD, layK, sLayPt, aFramePt, Option.getD,
          Native.LeafSpec.Frame.size, spkSessTD]; omega)

end FlatInputInsts

private theorem preReSampAtomicSampCode_R32' {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type}
    {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (hJ : J.smp = atomicBaseSamplers ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    SampR 32 (preReSampAtomicSampCode hJ w hw0) := by
  rcases J with ⟨_, _, _, _, _, _, _, _, smp⟩; dsimp only at hJ; subst hJ
  exact ⟨fun _ => by change 1 + 2 ≤ 32; decide⟩

private theorem sessBasePtPrfQueryCodeTight_R32 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) : QueryR 32 (BaseQCT w hw0) where
  req_le
    | .inl g => by
        rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩
        · exact nomatch h
        case inr =>
          dsimp only [sessBasePtPrfQueryCodeTight]; split_ifs with ho
          · change 1 + 2 ≤ 32; decide
          · cases o <;> first | exact absurd rfl ho | (change 1 + 2 ≤ 32; decide)
        all_goals change 1 + 2 ≤ 32; decide
    | .inr (.inl ⟨s, hs⟩) => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | (change 1 + 2 ≤ 32; decide)
    | .inr (.inr ()) => by change 1 + 2 ≤ 32; decide

private theorem sessCoinBaseQueryCodeTight_R32 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) : QueryR 32 (CoinQCT w hw0) where
  req_le
    | .inl g => by
        rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩
        · exact nomatch h
        case inr =>
          dsimp only [sessCoinBaseQueryCodeTight]; split_ifs with ho
          · change 1 + 2 ≤ 32; decide
          · cases o <;> first | exact absurd rfl ho | (change 1 + 2 ≤ 32; decide)
        all_goals change 1 + 2 ≤ 32; decide
    | .inr (.inl ⟨s, hs⟩) => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | (change 1 + 2 ≤ 32; decide)
    | .inr (.inr g₀) => nomatch g₀

private theorem sessTight_compReq_le_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T') (tbl : OpQTbl SOps T')
    (hTbl : ∀ o (h : (tbl o).isSome = true), exprNodes (((tbl o).get h).post) ≤ 4)
    (stbl : SampQTbl (withAtomicSmp I₀) T')
    (QC : QueryCode (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) (hQR : QueryR 32 QC)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp SOps (withAtomicSmp I₀) Γ t)
    (hno : noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl cm) = true) :
    let hw0 : 0 < w := by omega
    compReq SpqrE (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) QC concreteCompMapCfmCode)
      (dropSamplePtC (liftC (withAtomicSmp I₀) Emb tbl stbl cm) hno) ≤ 1024 * cm.size := by
  intro hw0
  have h1 := compReq_le_nodes SpqrE
    (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) QC concreteCompMapCfmCode)
    (by decide : 4 ≤ 32) (sessSpqr1600_extR32 hw64)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide) (preReSampAtomicSampCode_R32' rfl w hw0) hQR
      (concreteCompMapCfmCode_R (by decide : 7 ≤ 32)))
    (dropSamplePtC (liftC (withAtomicSmp I₀) Emb tbl stbl cm) hno)
  rw [compNodes_dropSamplePtC_eq (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) _ hno] at h1
  have h2 := compNodes_liftC_le (withAtomicSmp I₀) Emb tbl stbl hTbl cm
  have h3 := compNodes_le_size cm
  exact h1.trans ((Nat.mul_le_mul_left 32 h2).trans (by omega))

section TightCompReq
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hw64 : 64 ≤ w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
include hw64

theorem sessBasePtPrf_tight_compReq_le (cm : Comp SOps (withAtomicSmp PtIface) Γ t) :
    let hw0 : 0 < w := by omega
    compReq SpqrE (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) (BaseQCT w hw0)
        concreteCompMapCfmCode)
      (dropSamplePtC (liftC (withAtomicSmp PtIface) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PtPrfG Pt) PtIface) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam PtIface cm)) ≤ 1024 * cm.size :=
  sessTight_compReq_le_core hw64 PtIface _ _ (sessTbl_post_exprNodes _ C K Dh encPt encT decT lam)
    _ _ (sessBasePtPrfQueryCodeTight_R32 ℓ Pt C K Dh encPt encT decT lam w (by omega)) cm _

theorem sessCoinBase_tight_compReq_le (cm : Comp SOps (coinOnlyIface ℓ Pt) Γ t) :
    let hw0 : 0 < w := by omega
    compReq SpqrE (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) (CoinQCT w hw0)
        concreteCompMapCfmCode)
      (dropSamplePtC (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)) ≤ 1024 * cm.size :=
  sessTight_compReq_le_core hw64 (coinOnlyIface ℓ Pt) _ _
    (sessTbl_post_exprNodes _ C K Dh encPt encT decT lam) _ _
    (sessCoinBaseQueryCodeTight_R32 ℓ Pt C K Dh encPt encT decT lam w (by omega)) cm _

end TightCompReq

/-- Unified tight runtime-bound bundle for `SessG ℓ` reductions over any compiled `DynKit`. -/
structure SessTightRuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {A : AnsPred I} {E : ExtCode SOps} {EC : ExtCodeC SOps I}
    (DK : DynKit w RAMMacros.none (aEnc ℓ Pt) A E EC) {rIn : Ty (atomicSig ℓ Pt)}
    (R_rs : CostedReduction SOps I (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) where
  Reach : rIn.denote → ℕ → R_rs.σ.denote → Prop
  hio : ∀ x : rIn.denote,
    HioD DK R_rs (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n)
      (Reach x) x q (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
  smR : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    ∀ v ∈ gsupp I A (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      (smRBits t v.1).length ≤ spkSessRespCap ℓ
  fitsInit : ∀ x : rIn.denote, compFitsW (I := I) w (aEnc ℓ Pt) A R_rs.init (.cons x .nil)
  fitsStep : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    compFitsW (I := I) w (aEnc ℓ Pt) A R_rs.handle
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
  fitsFin : ∀ x k s b, k ≤ q → Reach x k s →
    compFitsW (I := I) w (aEnc ℓ Pt) A R_rs.finish (.cons s (.cons b .nil))
  reachInit : ∀ x : rIn.denote,
    ∀ v ∈ gsupp I A (wireEval R_rs.init (.cons x .nil)), Reach x q v.2
  reachStep : ∀ x k s, k < q → Reach x (k + 1) s → ∀ t, (BitCodec.encode t).length ≤ n →
    ∀ v ∈ gsupp I A (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      Reach x k v.2

/-- Tight runtime-bound bundle for `SessG ℓ` reductions over `extractPtPrfBaseIface ℓ Pt`. -/
abbrev SessBaseTightRuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction SOps (withAtomicSmp PtIface) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :=
  SessTightRuntimeBounds n q (BaseDKT hWin.1)
    (reSampR (BaseF w (pos_of_ramWordWindow hWin))
      (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface R))

/-- Tight runtime-bound bundle for `SessG ℓ` reductions over `coinOnlyIface ℓ Pt`. -/
abbrev SessCoinTightRuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction SOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :=
  SessTightRuntimeBounds n q (CoinDKT hWin.1)
    (reSampR (CoinF w (pos_of_ramWordWindow hWin))
      (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))

theorem spkSess_width_fits {ℓ w n qep q : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (Hmax (spkSessHB n) (spkSessDelta ℓ q n) q + spkSessTS ℓ) := by
  have hHead := sessionRAMTimeMax_fits_headroom hW
  unfold Fits Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap
  set Q := (q + 3) ^ 2
  have hQ9 : 9 ≤ Q := by dsimp only [Q]; rw [Nat.pow_two]; nlinarith
  have hq_lin : q + 2 ≤ Q := by dsimp only [Q]; rw [Nat.pow_two]; nlinarith
  have hq_quad : (q + 2) * (q + 1) ≤ Q := by dsimp only [Q]; rw [Nat.pow_two]; nlinarith
  have h1 : (q + 2) * (1024 * n + 2 ^ 18 * ℓ + 2 ^ 41 * (q + 1)) =
      1024 * (q + 2) * n + (2 ^ 18 * ℓ) * (q + 2) + 2 ^ 41 * ((q + 2) * (q + 1)) := by ring
  have h2 : 1024 * (q + 2) * n + n ≤ 2048 * 1 * (q + 3) * (n + 1) := by nlinarith
  have h3 : 2048 * 1 * (q + 3) * (n + 1) ≤ 2048 * (w + 1) * (q + 3) * (n + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2048 (Nat.succ_pos w)))
  have hA : (2 ^ 18 * ℓ) * (q + 2) ≤ 2 ^ 38 * Q := Nat.mul_le_mul (by linarith) hq_lin
  have hB : 2 ^ 41 * ((q + 2) * (q + 1)) ≤ 2 ^ 41 * Q := Nat.mul_le_mul_left _ hq_quad
  clear_value Q; linarith

/-- Shared `NatCodecHolesRB` assembly for all `SpkSessOKLib` and `SpkHop2PtEqKit` tight reductions. -/
theorem mkSpkSessNatCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (A : AnsPred I) (E : ExtCode SOps) (EC : ExtCodeC SOps I)
    (R_rs : CostedReduction SOps I (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (ws : TransducerWireSpec (SessG ℓ) (wireSpec I) T rIn.denote Unit Bool Bool)
    (Reach : ℕ → R_rs.σ.denote → Prop) (x : rIn.denote)
    (hwsIn : ws.cIn.encode x = BitCodec.encode x) (hwsG : ws.game = gameOf (SessG ℓ))
    (hwsAIn : ∀ bs, ws.cAIn.decodeOut bs = ()) (hwsAOut : ∀ b, ws.cAOut.encode b = BitCodec.encode b)
    (hwsOut : ∀ b, ws.cOut.decodeOut (BitCodec.encode b) = b)
    (hExtOK : ExtOKOn (fun _ => False) w RAMMacros.none (aEnc ℓ Pt) 35 E)
    (hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E EC R_rs)
    (hXI : ∃ X, CompXB A E EC R_rs.init X ∧ X (.cons x .nil) ≤ spkSessXI ℓ q n)
    (hXS : ∃ X, CompXB A E EC R_rs.handle X ∧ ∀ k t snap s, k < q → (BitCodec.encode t).length ≤ n →
      InvN w (aEnc ℓ Pt) (spkSessHB n) (spkSessDelta ℓ q n) q R_rs.σ (k + 1) snap s → Reach (k + 1) s →
      X (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkSessXS ℓ q n)
    (hXF : ∃ X, CompXB A E EC R_rs.finish X ∧ ∀ k snap s b, k ≤ q →
      InvN w (aEnc ℓ Pt) (spkSessHB n) (spkSessDelta ℓ q n) q R_rs.σ k snap s → Reach k s →
      X (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n)
    (hReqI : compReq E EC R_rs.init ≤ 1024 * 2 ^ 25)
    (hReqS : compReq E EC R_rs.handle ≤ 1024 * 2 ^ 25)
    (hReqF : compReq E EC R_rs.finish ≤ 1024 * 2 ^ 25)
    (hcI : R_rs.init.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcS : R_rs.handle.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcF : R_rs.finish.cost ≤ 60 * (2 ^ 22 * (q + 1)))
    (hSmR : ∀ k t s, k < q → (BitCodec.encode t).length ≤ n → Reach (k + 1) s →
      ∀ v ∈ gsupp I A (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        (smRBits t v.1).length ≤ spkSessRespCap ℓ)
    (hFitsI : compFitsW w (aEnc ℓ Pt) A R_rs.init (.cons x .nil))
    (hFitsS : ∀ k t s, k < q → (BitCodec.encode t).length ≤ n → Reach (k + 1) s →
      compFitsW w (aEnc ℓ Pt) A R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))
    (hFitsF : ∀ k s b, k ≤ q → Reach k s →
      compFitsW w (aEnc ℓ Pt) A R_rs.finish (.cons s (.cons b .nil)))
    (hReachI : ∀ v ∈ gsupp I A (wireEval R_rs.init (.cons x .nil)), Reach q v.2)
    (hReachS : ∀ k s, k < q → Reach (k + 1) s → ∀ t, (BitCodec.encode t).length ≤ n →
      ∀ v ∈ gsupp I A (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        Reach k v.2) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    NatCodecHolesRB 35 w RAMMacros.none (aEnc ℓ Pt) A
      (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n)
      E EC R_rs (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
      spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
      (spkSessDelta ℓ q n) ws Reach x q := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hWidth := spkSess_width_fits hℓ hW
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) :=
    fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) hWidth
  have hFitN : Fits w n :=
    fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS; omega) hWidth
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  have hLay : ∀ req, req ≤ 1024 * 2 ^ 25 → Compile.Phase.LayoutOK spkSessFB (spkSessHB n) spkSessDst req :=
    fun _ _ => ⟨by unfold spkSessDst; decide, by unfold spkSessHB; linarith, by unfold spkSessFB spkSessDst spkSessHB; linarith⟩
  have hSerFlat : ∀ (t : Ty (atomicSig ℓ Pt)) [BitCodec t.denote] (hf : tyFlat t = true)
      (p : List (MainSecurity.RAMInstr Compile.Interface.numRegs)) (oS : ℕ),
      (∀ v : t.denote, (BitCodec.encode v).length ≤ 1) →
      flatTimeConst t [] ≤ 20 →
      (∀ v : t.denote, (t.bitCodec (tyFlat_noTbl t hf)).encode v = BitCodec.encode v) →
      cc.ser t oS = (SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).ser t oS →
      cc.serLen t = (SpkLeakUSim.flatPtCodecCode ℓ Pt w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)).serLen t →
      BlockAt p oS (cc.ser t oS) →
      SerNatOKP (spec := wireSpec I) w RAMMacros.none (aEnc ℓ Pt) p oS (cc.serLen t)
        (spkSessHB n) (Hmax (spkSessHB n) (spkSessDelta ℓ q n) q) (spkSessTS ℓ) t
        (fun _ => True) (fun _ => True) (fun bs v => bs = BitCodec.encode v) :=
    fun t _ hf p oS hlen hft hbc hser hserLen hblk => by
      rw [hser] at hblk; rw [hserLen]
      have h0 := flatPtCodecCode_serNatOKP (spec := wireSpec I) (tD := spkSessTD ℓ n) (tS := spkSessTS ℓ) hw0 t hf
        RAMMacros.none p oS (spkSessHB n) (Hmax (spkSessHB n) (spkSessDelta ℓ q n) q) (fun _ => True) (fun _ => True)
        (fun v _ => by rw [hbc v]; have := hlen v; unfold spkSessTS spkSessRespCap; linarith) hblk
      simpa only [hbc] using h0
  exact
    { hw0 := hw0, extOK := hExtOK, gen := fun _ _ => hGen, xInit := hXI, xStep := hXS, xFin := hXF
      layInit := hLay _ hReqI, layStep := hLay _ hReqS, layFin := hLay _ hReqF, width := hWidth
      ΔInit := by dsimp only [cc, sessGameCodecCode]; unfold spkSessTD spkSessXI spkSessDelta; linarith
      ΔStep := by dsimp only [cc, sessGameCodecCode]; unfold spkSessTD spkSessXS spkSessDelta; linarith
      ΔFin := by dsimp only [cc, sessGameCodecCode]; unfold spkSessTD spkSessXF spkSessDelta; linarith
      desInit := by
        refine ⟨fun bs v => bs = BitCodec.encode x ∧ v = x, ?_, ⟨hwsIn, rfl⟩, ?_⟩
        · have hblk := blockAt_initN_des w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst
            (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
          rw [hrIn.hdes_eq hw0 1] at hblk; rw [hrIn.hdesLen_eq hw0]
          exact flatPtCodecCode_desOK_of_fits hw0 hPtEq rIn hrIn.hadm hrIn.hno RAMMacros.none _ 1 (spkSessHB n) _
            (fun bs v ⟨hbs, hv⟩ => by
              rw [hv]; obtain ⟨he1, he2, he3⟩ := hrIn.henc x
              exact ⟨hbs.trans he1, fits_mono (hbs ▸ he2.trans (by linarith : 2048 ≤ 64 * ℓ + 2 ^ 26)) hCapFit, hbs ▸ he3⟩)
            (by unfold spkSessTD; linarith) hblk
        · rw [hwsIn]; exact inOK_of_len_le (n := 2048) hw0 (hrIn.henc x).2.1
            (fits_mono (by linarith : 2048 ≤ 64 * ℓ + 2 ^ 26) hCapFit) (by unfold spkSessHB; linarith)
      desStep := by
        refine ⟨fun bs vR => ∃ t : (SessG ℓ).Domain, (BitCodec.encode t).length ≤ n ∧
            bs = BitCodec.encode t ∧ vR = (e2eSessionCodec ℓ Pt).qenc t, ?_,
          fun t ht => by rw [hwsG]; exact ⟨⟨t, ht, rfl, rfl⟩, inOK_of_len_le hw0 ht hFitN (by unfold spkSessHB; linarith)⟩⟩
        exact smQDesCode_desOK_sharp hw0 hPtEq RAMMacros.none _ 0 (spkSessHB n) (spkSessTD ℓ n) _
          (fun bs vR ⟨t, ht, hbs, hvR⟩ => ⟨t, hbs, hvR, fits_mono (hbs ▸ ht) hFitN, by rw [hbs]; unfold spkSessTD; linarith⟩)
          (by unfold spkSessTD; linarith)
          (blockAt_stepN_des w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n))
      desFin := by
        refine ⟨fun bs b => bs = BitCodec.encode b, ?_, fun b => by
          rw [hwsAOut]; exact ⟨rfl, inOK_of_len_le (n := 1) hw0 (show (BitCodec.encode b).length ≤ 1 by rw [encode_bool_length])
            (fits_mono (by linarith : 1 ≤ 64 * ℓ + 2 ^ 26) hCapFit) (by unfold spkSessHB; linarith)⟩⟩
        exact flatPtCodecCode_desOK_of_fits (tD := spkSessTD ℓ n) (tS := spkSessTS ℓ) hw0 hPtEq .bool rfl rfl RAMMacros.none _ 0 (spkSessHB n) _
          (fun bs b hbs => by
            have hl : bs.length = 1 := by rw [hbs, encode_bool_length]
            refine ⟨hbs, fits_mono (hl ▸ (by linarith : 1 ≤ 64 * ℓ + 2 ^ 26)) hCapFit, ?_⟩
            rw [hl]; dsimp only [ndesTD, layK, sLayPt, spkSessTD]; linarith)
          (by unfold spkSessTD; linarith)
          (blockAt_finN_des w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n))
      serInit := by
        obtain ⟨XI', hXI', _⟩ := hXI
        refine ⟨fun bs u => bs = BitCodec.encode u, hSerFlat .unit rfl _ _ (fun u => by rw [encode_unit_length]; decide)
          (by dsimp only [flatTimeConst]; decide) (fun _ => rfl) rfl rfl
          (blockAt_initN_ser w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n)
            (spkSessXS ℓ q n) (spkSessXF ℓ q n) ((hGen.init hXI').1 [1] spkSessDst (1 + cc.desLen rIn + 5))),
          fun bs _ _ => hwsAIn bs⟩
      serStep := fun k t s hk ht hR => by
        obtain ⟨XS', hXS', _⟩ := hXS
        refine ⟨fun v => (smRBits t v).length ≤ spkSessRespCap ℓ, fun bs v => bs = smRBits t v,
          hSmR k t s hk ht hR, ?_, fun bs v _ hbs => by rw [hbs, hwsG]; exact smR_decR t v.1⟩
        have hsmC : smRMaxFlatConst ℓ Pt ≤ 1024 := by dsimp only [smRMaxFlatConst, flatTimeConst]; decide
        exact smRSerCode_serNatOKP hw0 spkSessFB _ (spkSessHB n) (Hmax (spkSessHB n) (spkSessDelta ℓ q n) q)
          (spkSessTS ℓ) (spkSessRespCap ℓ) (by unfold spkSessFB spkSessHB; linarith) t (by unfold spkSessTS spkSessRespCap; linarith)
          (blockAt_stepN_ser w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n)
            (spkSessXS ℓ q n) (spkSessXF ℓ q n) ((hGen.handle hXS').1 [0, 1] spkSessDst (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5)))
      serFin := fun k s b hk hR => by
        obtain ⟨XF', hXF', _⟩ := hXF
        refine ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial,
          hSerFlat .bool rfl _ _ (fun v => by rw [encode_bool_length])
            (by dsimp only [flatTimeConst]; decide) (fun _ => rfl) rfl rfl
            (blockAt_finN_ser w E EC R_rs cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n)
              (spkSessXS ℓ q n) (spkSessXF ℓ q n) ((hGen.finish hXF').1 [0, 1] spkSessDst (cc.desLen .bool + 5))),
          fun bs v _ hbs => by rw [hbs]; exact hwsOut v⟩
      fitsInit := hFitsI, fitsStep := fun k t _ s hk ht _ hR => hFitsS k t s hk ht hR
      fitsFin := fun k _ s b hk _ hR => hFitsF k s b hk hR, reachInit := hReachI, reachStep := hReachS }

private theorem sessSimHoles_entry_core {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I)
    [BitCodec (Σ g : (reSampI I f).Tag, ((reSampI I f).dom g).denote)]
    [BitCodec (Σ q' : (Σ g : (reSampI I f).Tag, ((reSampI I f).dom g).denote),
      (wireSpec (reSampI I f)).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    {A : AnsPred (reSampI I f)} {EC : ExtCodeC SOps I}
    {DK : DynKit w RAMMacros.none (aEnc ℓ Pt) A SpqrE (reSampEC f EC)}
    (R_base : CostedReduction SOps I (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (ws : TransducerWireSpec (SessG ℓ) (wireSpec (reSampI I f)) T rIn.denote Unit Bool Bool)
    (x : rIn.denote) (hwsIn : ws.cIn.encode x = BitCodec.encode x) (hwsG : ws.game = gameOf (SessG ℓ))
    (hwsAIn : ∀ bs, ws.cAIn.decodeOut bs = ()) (hwsAOut : ∀ b, ws.cAOut.encode b = BitCodec.encode b)
    (hwsOut : ∀ b, ws.cOut.decodeOut (BitCodec.encode b) = b)
    (hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A SpqrE (reSampEC f EC) (reSampR f R_base))
    (hReqI : compReq SpqrE EC R_base.init ≤ 1024 * 2 ^ 25)
    (hReqS : compReq SpqrE EC R_base.handle ≤ 1024 * 2 ^ 25)
    (hReqF : compReq SpqrE EC R_base.finish ≤ 1024 * 2 ^ 25)
    (hcI : R_base.init.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcS : R_base.handle.cost ≤ 60 * (2 ^ 29 * (q + 1)))
    (hcF : R_base.finish.cost ≤ 60 * (2 ^ 22 * (q + 1)))
    (hRun : SessTightRuntimeBounds n q DK (reSampR f R_base)) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    ∃ (Inv : ℕ → MainSecurity.RAMSnapshot Compile.Interface.numRegs → R_base.σ.denote → Prop)
      (Reach' : ℕ → R_base.σ.denote → Prop),
      Compile.CompileSim.RedHolesRB 35 w RAMMacros.none (aEnc ℓ Pt) A
        (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n) SpqrE (reSampEC f EC)
        (reSampR f R_base)
        (nativeRC SpqrE EC R_base (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
          spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n))
        ws Inv Reach' x q ∧
      Compile.CompileSim.compQFit A (fun _ _ => True) (reSampR f R_base).init (.cons x .nil) ∧
      (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → Reach' (k + 1) s →
        Compile.CompileSim.compQFit A (fun _ _ => True) (reSampR f R_base).handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ q → Reach' k s →
        Compile.CompileSim.compQFit A (fun _ _ => True) (reSampR f R_base).finish (.cons s (.cons b .nil))) := by
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨hXI, hXS, hXF⟩ := (hRun.hio x).holesX (spkSessHB n) (spkSessDelta ℓ q n)
  have hrc := (nativeRC_reSampR_eq f SpqrE EC R_base
    (sessGameCodecCode ℓ Pt spkSessFB w (pos_of_ramWordWindow hWin) (spkSessTD ℓ n) (spkSessTS ℓ))
    spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)).symm
  have hNat := mkSpkSessNatCodecHolesRB hPtFixed hWin hW hℓ hrIn A SpqrE (reSampEC f EC)
    (reSampR f R_base) ws (hRun.Reach x) x hwsIn hwsG hwsAIn hwsAOut hwsOut
    (sessSpqrExtCode_extOKOn_false (atomicSpqrStateSplitTbl ℓ Pt w) (by decide))
    hGen hXI hXS hXF (by dsimp only [reSampR]; rw [compReq_reSampC]; exact hReqI)
    (by dsimp only [reSampR]; rw [compReq_reSampC]; exact hReqS)
    (by dsimp only [reSampR]; rw [compReq_reSampC]; exact hReqF)
    (by dsimp only [reSampR]; rw [cost_reSampC]; exact hcI)
    (by dsimp only [reSampR]; rw [cost_reSampC]; exact hcS)
    (by dsimp only [reSampR]; rw [cost_reSampC]; exact hcF)
    (hRun.smR x) (hRun.fitsInit x) (hRun.fitsStep x) (hRun.fitsFin x) (hRun.reachInit x) (hRun.reachStep x)
  exact ⟨fun k snap s => InvN w (aEnc ℓ Pt) (spkSessHB n) (spkSessDelta ℓ q n) q R_base.σ k snap s,
    hRun.Reach x, hrc ▸ hNat.toRB (by decide) (by linarith), compQFit_true A _ _,
    fun _ _ _ _ _ _ => compQFit_true A _ _, fun _ _ _ _ _ => compQFit_true A _ _⟩

section TightSimHoles
variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
  (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hℓ : ℓ < 10 ^ 6)
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
include hLaw hPtFixed hWin hW hℓ

/-- **Unconditional tight reducer for `SessBaseAdvSimHoles`**. -/
theorem sessBaseAdvSimHoles_tight_of_runtime (dIn : rIn.denote) (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction SOps (withAtomicSmp PtIface) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1)) (hRun : SessBaseTightRuntimeBounds n q hLaw hWin R) :
    SessBaseAdvSimHoles (extractPtPrfBaseWireBij ℓ Pt) (gameOf (SessG ℓ)) dIn
      (pos_of_ramWordWindow hWin) q ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q R) R := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  obtain ⟨hPt512, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) :=
    fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) (spkSess_width_fits hℓ hW)
  let f := BaseF w hw0
  let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface w hw0 (extractPtPrfBaseWireBij ℓ Pt)
  let _ := BR.domCodec; let _ := BR.pairCodec
  have hPostLe : PostLe (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) := fun o h => by
    have hp : (((sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) o).get h).post.cost ≤ 1 := by
      rw [← postC_get h]; exact postC_sessTbl_le_one ℓ Pt _ C K Dh encPt encT decT lam o
    have hc := atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o; omega
  refine ⟨by dsimp only [mkSpkSessBaseParamsTight]; decide, by dsimp only [mkSpkSessBaseParamsTight]; have := hWin.2; linarith,
    aEnc ℓ Pt, BaseAnsT, (fun t => (BitCodec.encode t).length ≤ n), (fun _ _ => True), fun x => ?_,
    sessClass_queryBound, sessClass_allGameQueries,
    fun g' x' _ u hu => sessBasePtPrf_himpl_tight (fun p => (hPtEq p).trans_le hPt512) C K Dh encPt encT decT lam g' x' u hu⟩
  exact sessSimHoles_entry_core hPtFixed hWin hW hℓ f hrIn (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface R)
    ((advWire ℓ Pt (PtPrfG Pt) (gameOf (SessG ℓ)) dIn ()).withBridge (wireBridgeT (reSampI BaseIf f)))
    x rfl rfl (fun _ => rfl) (fun _ => rfl) (nativeWire_decodeOut lawfulBitCodec_bool false)
    (sessBasePtPrf_tight_redGenOK1 hLaw hPtEq hWin.1 hWin.2 hCapFit R hOps)
    ((sessBasePtPrf_tight_compReq_le hWin.1 R.init).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((sessBasePtPrf_tight_compReq_le hWin.1 R.handle).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((sessBasePtPrf_tight_compReq_le hWin.1 R.finish).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le atomicSessionOps_cost_pos hPostLe R.init).trans (by omega)))
    ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le atomicSessionOps_cost_pos hPostLe R.handle).trans (by omega)))
    ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le atomicSessionOps_cost_pos hPostLe R.finish).trans (by omega))) hRun

/-- **Unconditional tight reducer for `SessCoinBaseSimHoles`**. -/
theorem sessCoinBaseSimHoles_tight_of_runtime (dInOf : rIn.denote → rIn.denote) (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction SOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1)) (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1)) (hRun : SessCoinTightRuntimeBounds n q hLaw hWin R) :
    SessCoinBaseSimHoles (gameOf (SessG ℓ)) dInOf (pos_of_ramWordWindow hWin) q
      ((sessionClassesAbs Pt ℓ w n q).sess)
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q R) R := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  obtain ⟨hPt512, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) :=
    fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) (spkSess_width_fits hℓ hW)
  let f := CoinF w hw0
  let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
  let _ := BR.domCodec; let _ := BR.pairCodec
  refine ⟨by dsimp only [mkSpkSessCoinParamsTight]; decide, by dsimp only [mkSpkSessCoinParamsTight]; have := hWin.2; linarith,
    aEnc ℓ Pt, CoinAnsT, (fun t => (BitCodec.encode t).length ≤ n), (fun _ _ => True), fun x => ?_,
    sessClass_queryBound, sessClass_allGameQueries,
    fun g' x' _ u hu => sessCoinBase_himpl_tight (fun p => (hPtEq p).trans_le hPt512) C K Dh encPt encT decT lam g' x' u hu⟩
  exact sessSimHoles_entry_core hPtFixed hWin hW hℓ f hrIn (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ((coinWire ℓ Pt (gameOf (SessG ℓ)) (dInOf x) ()).withBridge (wireBridgeT (reSampI CoinIf f)))
    x rfl rfl (fun _ => rfl) (fun _ => rfl) (nativeWire_decodeOut lawfulBitCodec_bool false)
    (sessCoinBase_tight_redGenOK1 hLaw hPtEq hWin.1 hWin.2 hCapFit R hOps)
    ((sessCoinBase_tight_compReq_le hWin.1 R.init).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((sessCoinBase_tight_compReq_le hWin.1 R.handle).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((sessCoinBase_tight_compReq_le hWin.1 R.finish).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le atomicSessionOps_cost_pos (postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam) R.init).trans (by omega)))
    ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le atomicSessionOps_cost_pos (postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam) R.handle).trans (by omega)))
    ((dropSamplePtC_cost _ _).le.trans ((liftC_cost_le atomicSessionOps_cost_pos (postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam) R.finish).trans (by omega))) hRun

end TightSimHoles

end TightSpqrAndCaps

/-! ## §2. `SitesOK` from Static `CompOps`, `1600`-Slope `sessCw1600`, & `w ∈ [64, 192]` `GhostSnapWFW` -/

section GateAndGhostSnapWFW

private theorem sessTightRuntimeBounds_of_sessOK_props {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {A : AnsPred I}
    {E : ExtCode SOps} {EC : ExtCodeC SOps I}
    (DK : DynKit w RAMMacros.none (aEnc ℓ Pt) A E EC)
    (hSites : ∀ {Γ t} (c : Comp SOps I Γ t) (ρ : Env Γ),
      Compile.CodeSizeDepth.CompOps (sessLiftOpPred (fun o => pureOkOpB o = true)) c →
      Compile.CompXBExact.SitesOK A (fun e ρ => DK.Pe e ρ) c ρ)
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (hQFit : ∀ t : (SessG ℓ).Domain, (BitCodec.encode t).length ≤ n →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    (R_rs : CostedReduction SOps I (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOpsRs : RedOps (sessLiftOpPred (fun o => pureOkOpB o = true)) R_rs)
    (Reach : rIn.denote → ℕ → R_rs.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R_rs.σ s)
    (hInit : ∀ x, SessOK (I := I) w (aEnc ℓ Pt) A DK.W (fun ρ => ρ.get .zero = x) R_rs.init
      (fun _ v => Reach x q v.2) (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n →
      SessOK (I := I) w (aEnc ℓ Pt) A DK.W
        (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        R_rs.handle (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2)
        (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q →
      SessOK (I := I) w (aEnc ℓ Pt) A DK.W
        (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
        R_rs.finish (fun _ _ => True) (spkSessXF ℓ q n)) :
    (∀ x, HioD DK R_rs (fun t => (BitCodec.encode t).length ≤ n) (Reach x) x q
        (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) ∧
    (∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
      ∀ v ∈ gsupp I A (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        (smRBits t v.1).length ≤ spkSessRespCap ℓ) ∧
    (∀ x, compFitsW (I := I) w (aEnc ℓ Pt) A R_rs.init (.cons x .nil)) ∧
    (∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
      compFitsW (I := I) w (aEnc ℓ Pt) A R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ x k s b, k ≤ q → Reach x k s →
      compFitsW (I := I) w (aEnc ℓ Pt) A R_rs.finish (.cons s (.cons b .nil))) ∧
    (∀ x, ∀ v ∈ gsupp I A (wireEval R_rs.init (.cons x .nil)), Reach x q v.2) ∧
    (∀ x k s, k < q → Reach x (k + 1) s → ∀ t, (BitCodec.encode t).length ≤ n →
      ∀ v ∈ gsupp I A (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        Reach x k v.2) :=
  ⟨fun x =>
    { sitesInit := hSites _ _ hOpsRs.1
      dynInit := (hInit x).dyn (.cons x .nil) rfl ⟨hInFit x, trivial⟩
      sitesStep := fun _ _ _ _ _ _ => hSites _ _ hOpsRs.2.1
      dynStep := fun k t s hk ht hR =>
        (hStep x k t hk ht).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩
      sitesFin := fun _ _ _ _ _ => hSites _ _ hOpsRs.2.2
      dynFin := fun k s b hk hR =>
        (hFin x k b hk).dyn (.cons s (.cons b .nil)) ⟨hR, rfl⟩
          ⟨hReachFit x k s hk hR, trivial, trivial⟩ },
   fun x k t s hk ht hR v hv =>
    ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
      ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).1,
   fun x => (hInit x).fits (.cons x .nil) rfl ⟨hInFit x, trivial⟩,
   fun x k t s hk ht hR =>
    (hStep x k t hk ht).fits (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
      ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩,
   fun x k s b hk hR =>
    (hFin x k b hk).fits (.cons s (.cons b .nil)) ⟨hR, rfl⟩
      ⟨hReachFit x k s hk hR, trivial, trivial⟩,
   fun x v hv => (hInit x).post (.cons x .nil) rfl ⟨hInFit x, trivial⟩ v hv,
   fun x k s hk hR t ht v hv =>
    ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
      ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).2⟩

section TightOfSessOK
variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w) {rIn : Ty (atomicSig ℓ Pt)}
  (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
  (hQFit : ∀ t : (SessG ℓ).Domain, (BitCodec.encode t).length ≤ n →
    ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
include hLaw hWin hInFit hQFit

/-- Assemble `SessBaseTightRuntimeBounds` directly from `SessOK` on `init`, `handle`, and `finish`. -/
def sessBaseTightRuntimeBounds_of_sessOK
    (R : CostedReduction SOps (withAtomicSmp PtIface) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (Reach : rIn.denote → ℕ → R.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : ∀ x : rIn.denote, let f := BaseF w (pos_of_ramWordWindow hWin)
      SessOK (I := reSampI BaseIf f) w (aEnc ℓ Pt) BaseAnsT (BaseDKT hWin.1).W
        (fun ρ => ρ.get .zero = x)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface R)).init
        (fun _ v => Reach x q v.2) (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n → let f := BaseF w (pos_of_ramWordWindow hWin)
      SessOK (I := reSampI BaseIf f) w (aEnc ℓ Pt) BaseAnsT (BaseDKT hWin.1).W
        (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface R)).handle
        (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2) (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q → let f := BaseF w (pos_of_ramWordWindow hWin)
      SessOK (I := reSampI BaseIf f) w (aEnc ℓ Pt) BaseAnsT (BaseDKT hWin.1).W
        (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface R)).finish
        (fun _ _ => True) (spkSessXF ℓ q n)) :
    SessBaseTightRuntimeBounds n q hLaw hWin R :=
  let h := sessTightRuntimeBounds_of_sessOK_props (BaseDKT hWin.1) (fun _ _ hc => sitesOK_of_compOps _ _ _ hc)
    hInFit hQFit _ (reSamp_liftSessBaseRedPt_redOps_spqrSplit (BaseF w (pos_of_ramWordWindow hWin)) hOps)
    Reach hReachFit hInit hStep hFin
  ⟨Reach, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Assemble `SessCoinTightRuntimeBounds` directly from `SessOK` on `init`, `handle`, and `finish`. -/
def sessCoinTightRuntimeBounds_of_sessOK
    (R : CostedReduction SOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) (Reach : rIn.denote → ℕ → R.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : ∀ x : rIn.denote, let f := CoinF w (pos_of_ramWordWindow hWin)
      SessOK (I := reSampI CoinIf f) w (aEnc ℓ Pt) CoinAnsT (CoinDKT hWin.1).W
        (fun ρ => ρ.get .zero = x)
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).init
        (fun _ v => Reach x q v.2) (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n → let f := CoinF w (pos_of_ramWordWindow hWin)
      SessOK (I := reSampI CoinIf f) w (aEnc ℓ Pt) CoinAnsT (CoinDKT hWin.1).W
        (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).handle
        (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2) (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q → let f := CoinF w (pos_of_ramWordWindow hWin)
      SessOK (I := reSampI CoinIf f) w (aEnc ℓ Pt) CoinAnsT (CoinDKT hWin.1).W
        (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).finish
        (fun _ _ => True) (spkSessXF ℓ q n)) :
    SessCoinTightRuntimeBounds n q hLaw hWin R :=
  let h := sessTightRuntimeBounds_of_sessOK_props (CoinDKT hWin.1) (fun _ _ hc => sitesOK_of_compOps _ _ _ hc)
    hInFit hQFit _ (reSamp_liftSessCoinBaseRed_redOps_spqrSplit (CoinF w (pos_of_ramWordWindow hWin)) hOps)
    Reach hReachFit hInit hStep hFin
  ⟨Reach, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end TightOfSessOK

/-- Static `(1600, 1600)` per-operator fuel charge `1600 * (cost o + opCapL o)` on
`atomicSessionOps`. -/
@[expose] def sessCw1600 (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (L G Nb K : ℕ)
    (o : (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op) : ℕ :=
  let O := atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam
  1600 * (O.cost o + opCapL O (sessLeafCap ℓ L G) Nb K o)

/-- **`w ∈ [64, 192]`-safe `GhostState` invariant** parameterized by epoch ceiling `epMax`. -/
@[expose] def GhostSnapWFW (epMax : ℕ) (g : GhostState Bytes) : Prop :=
  SnapWFProd g ∧ g.epoch ≤ epMax ∧ (∀ ep ∈ g.chainEpochs, ep ≤ epMax) ∧
    g.chainEpochs.length ≤ 5 ∧ (BitCodec.encode g).length ≤ 2 ^ 25

/-- Concrete `ghostPartsT` shape produced by `ghostSplitEval` on any `GhostSnapWFW epMax`. -/
@[expose] def ghostSnapPartsShpW {ℓ : ℕ} {Pt : Type} (epMax : ℕ) :
    Shp (ghostPartsT (ℓ := ℓ) (Pt := Pt)) :=
  let scShp : Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) :=
    (((2, 256), (1, 256)), ((1, 256), (1, 32)))
  let rcShp : Shp (drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
    ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))
  ((), ((1, 32), ((2, 256), ((2, 256), ((1, 256), ((1, 32),
    ((), (epMax, ((5, epMax), (scShp, ((5, rcShp), (2 ^ 21, 2 ^ 25))))))))))))

theorem ghostSnapWFW_pq_enc_len_le {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt]
    {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    (aEnc ℓ Pt (.bytes 32) g.session.pqRatchetState).length ≤ 2 ^ 25 ∧
      g.session.pqRatchetState.length ≤ 2 ^ 22 := by
  have heq := congrArg List.length (encode_ghostState_eq g)
  have htot := hg.2.2.2.2
  simp only [List.length_append, List.length_cons, List.length_nil] at heq
  have hpq : (BitCodec.encode g.session.pqRatchetState).length ≤ 2 ^ 25 := by omega
  have h9 := aEnc_bytes_length ℓ Pt 32 g.session.pqRatchetState
  exact ⟨hpq, by change (BitCodec.encode g.session.pqRatchetState).length = _ at h9; omega⟩

theorem ghostSnapWFW_sat_parts {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt]
    {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSnapPartsShpW epMax)
      (ghostSplitEval g) := by
  obtain ⟨hpqEnc, hpqBytes⟩ := ghostSnapWFW_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  obtain ⟨⟨_, hrcEl⟩, hep, hcEps, hcEpsLen, _⟩ := hg
  have hbv : ∀ {m} (x : BitVec m), (BitCodec.encode x).length ≤ m := fun x => (encode_bv_length x).le
  have hik : ∀ ik : IdentityKey, (BitCodec.encode ik).length ≤ 256 := fun ik => (encode_identityKey_len ik).le
  have hpk : ∀ pk : PublicKey, (BitCodec.encode pk).length ≤ 256 := fun pk => (pk_len pk).le
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, Ty.opt, Ty.prod, Ty.list, PK, IdKey,
    BV256, U32, B, ghostSnapPartsShpW, ghostSplitEval, Sat, atomicSig, AtomicSort.blocks]
  refine ⟨trivial, ⟨⟨le_rfl, hbv _⟩, ⟨⟨le_rfl, hik _⟩, ⟨?_, ⟨⟨le_rfl, hbv _⟩, ⟨⟨le_rfl, hbv _⟩,
    ⟨trivial, ⟨hep, ⟨⟨hcEpsLen, hcEps⟩, ⟨?_, ⟨⟨by rw [List.length_map]; exact List.length_take_le 5 _, ?_⟩,
      ⟨by show (g.session.pqRatchetState.length + 32 - 1) / 32 ≤ 2 ^ 21; omega, hpqEnc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · cases g.session.remoteIdentity with | none => exact trivial | some ik => exact ⟨le_rfl, hik ik⟩
  · cases g.session.senderChain with
    | none => exact trivial
    | some sc => dsimp only [Option.map, Sat, atomicSig, AtomicSort.blocks]; exact ⟨⟨⟨le_rfl, hpk _⟩, ⟨le_rfl, hbv _⟩⟩, ⟨⟨le_rfl, hbv _⟩, ⟨le_rfl, hbv _⟩⟩⟩
  · intro rc' hmem; rw [List.mem_map] at hmem; obtain ⟨rc, hrcTake, rfl⟩ := hmem
    obtain ⟨hmkLen, _⟩ := hrcEl rc (List.mem_of_mem_take hrcTake)
    dsimp only [Sat, atomicSig, AtomicSort.blocks]
    refine ⟨⟨le_rfl, hpk _⟩, ⟨?_, ⟨by rw [List.length_map]; exact hmkLen, ?_⟩⟩⟩
    · cases rc.chainKey with
      | none => exact trivial
      | some ck => dsimp only [Option.map, Sat, atomicSig, AtomicSort.blocks]; exact ⟨⟨le_rfl, hbv _⟩, ⟨le_rfl, hbv _⟩⟩
    · intro mk' hmk; rw [List.mem_map] at hmk; obtain ⟨_, _, rfl⟩ := hmk
      dsimp only [Sat, atomicSig, AtomicSort.blocks]; exact ⟨⟨le_rfl, hbv _⟩, ⟨le_rfl, hbv _⟩⟩

theorem ghostSnapWFW_valFitsW_parts {ℓ w epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hepFit : Fits w epMax) {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    ValFitsW w (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval g) := by
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk =>
    lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)
  refine valFitsW_of_sat (enc := aEnc ℓ Pt) w _ (ghostSnapPartsShpW epMax) _ ?_
    (ghostSnapWFW_sat_parts hg)
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, PK, IdKey, BV256, U32, B,
    ghostSnapPartsShpW, Caps]
  repeat' first | exact trivial | exact hepFit | exact hf _ (by decide) | constructor

private theorem sum_map_le_mul_local {α : Type} (c : ℕ) (f : α → ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have := h a List.mem_cons_self
      have := sum_map_le_mul_local c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]; omega

private theorem length_flatMap_le_mul_local {α β : Type} (c : ℕ) (f : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ c) → (xs.flatMap f).length ≤ c * xs.length
  | [], _ => by simp
  | a :: l, h => by
      have := h a List.mem_cons_self
      have := length_flatMap_le_mul_local c f l (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem opt_io_le_local {S : Sig} {t : Ty S} {c : ℕ} (o : Option t.denote)
    (h : ∀ a, o = some a → t.io a ≤ c) : (Ty.opt t).io o ≤ 1 + c := by
  cases o with | none => exact Nat.le_add_right 1 c | some a => exact Nat.add_le_add_left (h a rfl) 1

private theorem prod_io_le_local {S : Sig} {a b : Ty S} {x : (a.prod b).denote} {ca cb : ℕ}
    (ha : a.io x.1 ≤ ca) (hb : b.io x.2 ≤ cb) : (a.prod b).io x ≤ 1 + ca + cb :=
  Nat.add_le_add (Nat.add_le_add_left ha 1) hb

private theorem list_io_le_local {S : Sig} {a : Ty S} (c m : ℕ) (xs : List a.denote)
    (hm : xs.length ≤ m) (h : ∀ x ∈ xs, a.io x ≤ c) : a.list.io xs ≤ 1 + c * m :=
  Nat.add_le_add_left ((sum_map_le_mul_local c a.io xs h).trans (Nat.mul_le_mul_left c hm)) 1

private theorem ghost_rcSum_le {g : GhostState Bytes} (hSnap : SnapWFProd g) :
    (g.session.receiverChains.map fun rc =>
      8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤ 30040 := by
  obtain ⟨hrcLen, hrcEl⟩ := hSnap
  have hm := sum_map_le_mul_local 6008
    (fun rc : CryptoGames.LibsignalSession.ReceiverChain =>
      8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum)
    g.session.receiverChains fun rc hrc => by
      obtain ⟨hmkL, hmkS⟩ := hrcEl rc hrc
      have := sum_map_le_mul_local 3
        (fun mk : CryptoGames.LibsignalSession.MessageKeyGenerator => (mk.seed.length + 31) / 32 + 2)
        rc.messageKeys fun mk hmk => by rw [hmkS mk hmk]
      omega
  omega

private theorem ghostParts_io_le {ℓ epMax : ℕ} {Pt : Type} (hep144 : epMax ≤ 2 ^ 144)
    (p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hep : p.2.2.2.2.2.2.2.1 ≤ epMax) (hcEpsLen : p.2.2.2.2.2.2.2.2.1.length ≤ 5)
    (hcEps : ∀ e ∈ p.2.2.2.2.2.2.2.2.1, e ≤ epMax)
    (hrcsLen : p.2.2.2.2.2.2.2.2.2.2.1.length ≤ 5)
    (hrcsMk : ∀ x ∈ p.2.2.2.2.2.2.2.2.2.2.1, x.2.2.length ≤ 2000)
    (hpqLen : p.2.2.2.2.2.2.2.2.2.2.2.length ≤ 2 ^ 22) :
    (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io p ≤ 2 ^ 18 := by
  rcases p with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  dsimp only at hep hcEpsLen hcEps hrcsLen hrcsMk hpqLen
  have hbits144 : bits (2 ^ 144) ≤ 146 := by decide
  have hepIo : bits ep / 256 + 1 ≤ 2 := by have := bits_mono (hep.trans hep144); omega
  have hrem := opt_io_le_local (t := IdKey (ℓ := ℓ) (Pt := Pt)) (c := 2) remId? fun _ _ => le_rfl
  have hsc := opt_io_le_local (t := drSenderChainT (ℓ := ℓ) (Pt := Pt)) (c := 8) sc? fun _ _ => le_rfl
  have hcEpsIo : ((Ty.nat (S := atomicSig ℓ Pt)).list).io cEps ≤ 1 + 2 * 5 :=
    list_io_le_local 2 5 cEps hcEpsLen fun e he => by
      show bits e / 256 + 1 ≤ 2; have := bits_mono ((hcEps e he).trans hep144); omega
  have hrcsIo : ((drRecvChainT (ℓ := ℓ) (Pt := Pt)).list).io rcs ≤ 1 + 6010 * 5 :=
    list_io_le_local 6010 5 rcs hrcsLen fun x hx =>
      (prod_io_le_local (ca := 2) le_rfl
        (prod_io_le_local (opt_io_le_local (c := 3) x.2.1 fun _ _ => le_rfl)
          (list_io_le_local 3 2000 x.2.2 (hrcsMk x hx) fun _ _ => le_rfl))).trans (by decide)
  have hpqIo : (B (ℓ := ℓ) (Pt := Pt) 32).io pqSt ≤ 2 ^ 17 + 1 := by
    show (pqSt.length + 31) / 32 + 1 ≤ 2 ^ 17 + 1; omega
  exact (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local (ca := 1) le_rfl
    (prod_io_le_local (ca := 2) le_rfl (prod_io_le_local hrem
      (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local (ca := 1) le_rfl
        (prod_io_le_local (ca := 1) le_rfl (prod_io_le_local hepIo (prod_io_le_local hcEpsIo
          (prod_io_le_local hsc (prod_io_le_local hrcsIo hpqIo))))))))))).trans (by decide)

private theorem opFitsK_mul_fits {w k : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hk : k ≤ 2 ^ 22) :
    Fits w (opFitsK * w * (k + 1)) := by
  have hlt : opFitsK * w * (k + 1) < 2 ^ 64 := by
    dsimp only [opFitsK]
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (show k + 1 ≤ 2 ^ 22 + 1 by omega)
    omega
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hw64)

theorem ghostSnapWFW_ioW_split {ℓ w epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hep144 : epMax ≤ 2 ^ 144)
    {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    (atomicPureOps ℓ Pt).ioW .ghostStateSplit g ≤ 2 ^ 22 ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateSplit g + 1)) := by
  obtain ⟨_, hpqBytes⟩ := ghostSnapWFW_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  obtain ⟨hSnap, hep, hcEps, hcEpsLen, _⟩ := hg
  have hbits144 : bits (2 ^ 144) ≤ 146 := by decide
  have hepIo : bits g.epoch / 256 + 1 ≤ 2 := by have := bits_mono (hep.trans hep144); omega
  have hcEpsSum : ((g.chainEpochs : List ℕ).map fun e => bits e / 256 + 1).sum ≤
      2 * g.chainEpochs.length :=
    sum_map_le_mul_local 2 _ g.chainEpochs fun e he => by
      have := bits_mono ((hcEps e he).trans hep144); omega
  have hrcSum := ghost_rcSum_le hSnap
  have hgio : ghostStIo g ≤ 2 ^ 18 := by unfold ghostStIo; omega
  have hpio : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 2 ^ 18 :=
    ghostParts_io_le hep144 (ghostSplitEval g) hep hcEpsLen hcEps
      (by dsimp only [ghostSplitEval]; rw [List.length_map]; exact List.length_take_le 5 _)
      (fun x hx => by
        dsimp only [ghostSplitEval] at hx; rw [List.mem_map] at hx
        obtain ⟨rc, hrc, rfl⟩ := hx; rw [List.length_map]
        exact (hSnap.2 rc (List.mem_of_mem_take hrc)).1) hpqBytes
  have hioW : (atomicPureOps ℓ Pt).ioW .ghostStateSplit g ≤ 2 ^ 22 := by
    change ghostStIo g + (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g) ≤ 2 ^ 22; omega
  exact ⟨hioW, opFitsK_mul_fits hw64 hw192 hioW⟩

/-- Shape of `ghostPartsT` fed into `.ghostStateJoin`. -/
@[expose] def ghostJoinPartsShpW {ℓ : ℕ} {Pt : Type} (epMax : ℕ) :
    Shp (ghostPartsT (ℓ := ℓ) (Pt := Pt)) :=
  let scShp : Shp (drSenderChainT (ℓ := ℓ) (Pt := Pt)) :=
    (((2, 256), (1, 256)), ((1, 256), (1, 32)))
  let rcShp : Shp (drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
    ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))
  ((), ((1, 32), ((2, 256), ((2, 256), ((1, 256), ((1, 32),
    ((), (epMax, ((5, epMax), (scShp, ((5, rcShp), (11000, 9 * 352000 + 1))))))))))))

theorem ghostJoinEval_wfW_and_fits {ℓ w epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hep144 : epMax ≤ 2 ^ 144)
    {p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote}
    (hp : Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinPartsShpW epMax) p) :
    GhostSnapWFW epMax (ghostJoinEval p) ∧
      ValFitsW w (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) (ghostJoinEval p) ∧
      (atomicPureOps ℓ Pt).ioW .ghostStateJoin p ≤ 2 ^ 20 ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .ghostStateJoin p + 1)) := by
  rcases p with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, PK, IdKey, BV256, U32, B,
    ghostJoinPartsShpW, Sat, atomicSig] at hp
  obtain ⟨-, -, -, -, -, -, -, hep, ⟨hcEpsLen, hcEps⟩, -, ⟨hrcsLen, hrcsEl⟩, _, hpqEnc⟩ := hp
  set p0 := (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))
  set g := ghostJoinEval (ℓ := ℓ) (Pt := Pt) p0
  have hSnap : SnapWFProd g := by
    refine ⟨by dsimp only [g, p0, ghostJoinEval]; rw [List.length_map]; exact List.length_take_le 5 rcs, ?_⟩
    intro rc hrc; dsimp only [g, p0, ghostJoinEval] at hrc; rw [List.mem_map] at hrc
    obtain ⟨⟨srk, ck?, mks⟩, htake, rfl⟩ := hrc
    refine ⟨by rw [List.length_map]; exact (hrcsEl _ (List.mem_of_mem_take htake)).2.2.1, ?_⟩
    intro mk hmk; rw [List.mem_map] at hmk; obtain ⟨⟨sd, ctr⟩, _, rfl⟩ := hmk
    simp [CryptoGames.HMAC.keyToBytes32]
  have hbits144 : bits (2 ^ 144) ≤ 146 := by decide
  have hencLen : (BitCodec.encode g).length ≤ 2 ^ 25 := by
    have heq := congrArg List.length (encode_ghostState_eq g)
    have hver : (BitCodec.encode g.session.sessionVersion).length = 32 := encode_bv_length _
    have hloc : (BitCodec.encode g.session.localIdentity).length = 256 := encode_identityKey_len _
    have hrem : (BitCodec.encode g.session.remoteIdentity).length ≤ 257 := by
      cases g.session.remoteIdentity with
      | none => decide
      | some ik => change (true :: BitCodec.encode ik).length ≤ 257; simp [encode_identityKey_len]
    have hrk : (BitCodec.encode g.session.rootKey).length = 256 := encode_bv_length _
    have hpc : (BitCodec.encode g.session.previousCounter).length = 32 := encode_bv_length _
    have hsc : (BitCodec.encode g.session.senderChain).length ≤ 801 := by
      cases g.session.senderChain with
      | none => decide
      | some sc =>
          rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
          change (true :: ((BitCodec.encode pub ++ BitCodec.encode priv) ++
            (BitCodec.encode ck ++ BitCodec.encode idx))).length ≤ 801
          have hpriv : (BitCodec.encode priv).length = 256 := by
            rw [← encode_privateKey_eq_bytesToKey32, encode_bv_length]
          simp only [List.length_cons, List.length_append, pk_len, hpriv, encode_bv_length]; omega
    have hdrop : ((g.session.receiverChains.drop 5).flatMap fun rc =>
        true :: BitCodec.encode rc).length = 0 := by rw [List.drop_eq_nil_of_le hSnap.1]; rfl
    have hrcsFlat : ((g.session.receiverChains.take 5).flatMap fun rc =>
        true :: BitCodec.encode rc).length ≤ 5 * 644548 := by
      have ht5 := List.length_take_le 5 g.session.receiverChains
      have hfl := length_flatMap_le_mul_local 644548 (fun rc => true :: BitCodec.encode rc)
        (g.session.receiverChains.take 5) fun rc hrc => by
          obtain ⟨hmkL, hmkS⟩ := hSnap.2 rc (List.mem_of_mem_take hrc)
          rcases rc with ⟨srk, ck?, mks⟩; dsimp only at hmkL hmkS
          have hck : (BitCodec.encode ck?).length ≤ 290 := by
            cases ck? with
            | none => decide
            | some ck =>
                rcases ck with ⟨k, i⟩
                change (true :: (BitCodec.encode k ++ BitCodec.encode i)).length ≤ 290
                simp only [List.length_cons, List.length_append, encode_bv_length]; omega
          have hmks : (BitCodec.encode mks).length ≤ 2000 * 322 + 1 := by
            rw [encodeList_eq_flatMap]; simp only [List.length_append, List.length_singleton]
            have := length_flatMap_le_mul_local 322 (fun mk => true :: BitCodec.encode mk) mks
              fun mk hmk => by
                have hs := hmkS mk hmk; rcases mk with ⟨sd, ctr⟩; dsimp only at hs
                change (true :: (BitCodec.encode sd ++ BitCodec.encode ctr)).length ≤ 322
                have hsd := aEnc_bytes_length ℓ Pt 32 sd
                simp only [List.length_cons, List.length_append, encode_bv_length]
                change (BitCodec.encode sd).length = _ at hsd; omega
            omega
          change (true :: (BitCodec.encode srk ++ (BitCodec.encode ck? ++ BitCodec.encode mks))).length ≤ 644548
          simp only [List.length_cons, List.length_append, pk_len]; omega
      omega
    have hpqB : (BitCodec.encode g.session.pqRatchetState).length ≤ 9 * 352000 + 1 := hpqEnc
    have hepB : (BitCodec.encode g.epoch).length ≤ 2 * 146 + 2 := by
      change (BitCodec.encode ep).length ≤ _; have := encode_nat_length_le ep
      have := bits_mono (hep.trans hep144); omega
    have hcEpsB : (g.chainEpochs.flatMap fun e => true :: BitCodec.encode e).length ≤ 5 * 295 := by
      have := length_flatMap_le_mul_local 295 (fun e : ℕ => true :: BitCodec.encode e)
        g.chainEpochs fun e he => by
          have := encode_nat_length_le e; have := bits_mono ((hcEps e he).trans hep144)
          simp only [List.length_cons]; omega
      have : g.chainEpochs.length = cEps.length := rfl; omega
    simp only [List.length_append, List.length_cons, List.length_nil] at heq; omega
  have hpqLen : pqSt.length ≤ 352000 := by
    have h9 := aEnc_bytes_length ℓ Pt 32 pqSt
    change (BitCodec.encode pqSt).length = _ at h9
    change (BitCodec.encode pqSt).length ≤ 9 * 352000 + 1 at hpqEnc; omega
  have hepIo : bits ep / 256 + 1 ≤ 2 := by have := bits_mono (hep.trans hep144); omega
  have hcEpsSum : ((cEps : List ℕ).map fun e => bits e / 256 + 1).sum ≤ 10 := by
    have := sum_map_le_mul_local 2 (fun e : ℕ => bits e / 256 + 1) cEps fun e he => by
      have := bits_mono ((hcEps e he).trans hep144); omega
    omega
  have hrcSum := ghost_rcSum_le hSnap
  have hgio : ghostStIo g ≤ 2 ^ 18 := by
    change 16 + ((pqSt.length + 31) / 32 + 1) +
      (g.session.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum +
      ((cEps : List ℕ).map fun e => bits e / 256 + 1).sum + (bits ep / 256 + 1) ≤ 2 ^ 18
    omega
  have hpio : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io p0 ≤ 2 ^ 18 :=
    ghostParts_io_le hep144 p0 hep hcEpsLen hcEps hrcsLen (fun x hx => (hrcsEl x hx).2.2.1)
      (by dsimp only [p0]; omega)
  have hioW : (atomicPureOps ℓ Pt).ioW .ghostStateJoin p0 ≤ 2 ^ 20 := by
    change (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io p0 + ghostStIo g ≤ 2 ^ 20; omega
  exact ⟨⟨hSnap, hep, hcEps, hcEpsLen, hencLen⟩,
    lt_of_le_of_lt hencLen (lt_of_lt_of_le (by decide : 2 ^ 25 < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw64)),
    hioW, opFitsK_mul_fits hw64 hw192 (by omega)⟩

end GateAndGhostSnapWFW

/-! ## §3. Generic `elimDynInitOnlyRed` Runtime-Bounds Transfer (`C9` Alignment) -/

section ElimDynTransfer

private theorem qFree_elimDynExpr_eq_instDynExpr {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι' : Type} {T' : OracleSpec ι'}
    (L : PureOpLift ℓ Pt O) (tbl : OpQTbl O T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t),
      noLIdsE e = true → qFree tbl (elimDynExpr L e) = qFree tbl (instDynExpr L idA idB e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => rfl
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h =>
      qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [elimDynExpr, instDynExpr, qFree,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB a h.1,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB b h.2]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [elimDynExpr, instDynExpr, qFree,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB a h.1.1,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB b h.1.2,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB c h.2]
  | _, _, .op (Sum.inl o) a, h => by
      simp only [elimDynExpr, instDynExpr, qFree,
        qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB a h]
  | _, _, .op (Sum.inr (.idKey isB)) a, h => by
      have ih := qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB a h
      dsimp only [elimDynExpr, instDynExpr]
      rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure, ← ih]; cases isB <;> simp [qFree]
  | _, _, .op (Sum.inr (.lIds66 _)) _, h => nomatch h

private theorem exprFitsW_elimDynExpr_of_inst {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) :
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps SOps) Γ t) (ρ : Env Γ),
      noLIdsE e = true → exprFitsW w (aEnc ℓ Pt) (instDynExpr L idA idB e) ρ →
      exprFitsW w (aEnc ℓ Pt) (elimDynExpr L e) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  intro L
  have hev : ∀ {Γ t} (e : Expr (dynExtOps SOps) Γ t) (ρ : Env Γ),
      (elimDynExpr L e).eval (appendEnv ρ (.cons (idA, idB) .nil)) = (instDynExpr L idA idB e).eval ρ :=
    fun e ρ => elimDynExpr_eval L idA idB e ρ
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intros; trivial
  | nat _ => intro _ _ hf; exact hf
  | mulK _ a ih => intro ρ h hf; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢; exact ⟨hf.1, ih ρ h hf.2.1, by rw [hev]; exact hf.2.2⟩
  | divK _ a ih | modK _ a ih => intro ρ h hf; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢; exact ⟨hf.1, ih ρ h hf.2⟩
  | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      intro ρ h hf; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢; exact ih ρ h hf
  | add a b iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨iha ρ h.1 hf.1, ihb ρ h.2 hf.2.1, by rw [hev, hev]; exact hf.2.2⟩
  | cons a b iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨iha ρ h.1 hf.1, ihb ρ h.2 hf.2.1, by rw [hev]; exact hf.2.2⟩
  | appendL _ a b iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨hf.1, iha ρ h.1 hf.2.1, ihb ρ h.2 hf.2.2⟩
  | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb | pair a b iha ihb
  | take a b iha ihb | tget a b iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨iha ρ h.1 hf.1, ihb ρ h.2 hf.2⟩
  | letE a b iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨iha ρ h.1 hf.1, by rw [hev]; exact ihb (.cons ((instDynExpr L idA idB a).eval ρ) ρ) h.2 hf.2⟩
  | ite c a b ihc iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      refine ⟨ihc ρ h.1.1 hf.1, ?_⟩; rw [hev c ρ]; cases hc : (instDynExpr L idA idB c).eval ρ <;> rw [hc] at hf
      · exact ihb ρ h.2 hf.2
      · exact iha ρ h.1.2 hf.2
  | tset c a b ihc iha ihb =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨ihc ρ h.1.1 hf.1, iha ρ h.1.2 hf.2.1, ihb ρ h.2 hf.2.2⟩
  | caseOpt e n s ihe ihn ihs =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      refine ⟨ihe ρ h.1.1 hf.1, ?_⟩; rw [hev e ρ]; rcases he : (instDynExpr L idA idB e).eval ρ with _ | x <;> rw [he] at hf
      · exact ihn ρ h.1.2 hf.2
      · exact ihs (.cons x ρ) h.2 hf.2
  | caseSum e l r ihe ihl ihr =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      refine ⟨ihe ρ h.1.1 hf.1, ?_⟩; rw [hev e ρ]; rcases he : (instDynExpr L idA idB e).eval ρ with x | y <;> rw [he] at hf
      · exact ihl (.cons x ρ) h.1.2 hf.2
      · exact ihr (.cons y ρ) h.2 hf.2
  | findB _ l p ihl ihp | anyB _ l p ihl ihp | mapB _ l p ihl ihp =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      exact ⟨hf.1, ihl ρ h.1 hf.2.1, fun x hx => by rw [hev] at hx; exact ihp (.cons x ρ) h.2 (hf.2.2 x hx)⟩
  | foldrB _ l z fn ihl ihz ihf =>
      intro ρ h hf; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢
      have hfev : (fun y acc => (elimDynExpr L fn).eval (.cons y (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
          (fun y acc => (instDynExpr L idA idB fn).eval (.cons y (.cons acc ρ))) :=
        funext fun y => funext fun acc => hev fn (.cons y (.cons acc ρ))
      refine ⟨hf.1, ihl ρ h.1.1 hf.2.1, ihz ρ h.1.2 hf.2.2.1, fun j x hget => ?_⟩
      rw [hev l ρ] at hget; rw [hev l ρ, hev z ρ, hfev]; exact ihf (.cons x (.cons _ ρ)) h.2 (hf.2.2.2 j x hget)
  | op o a iha =>
      rcases o with o | (isB | _)
      · intro ρ h hf; dsimp only [elimDynExpr, instDynExpr, exprFitsW] at hf ⊢; exact ⟨iha ρ h hf.1, by rw [hev]; exact hf.2⟩
      · intro ρ h hf
        let ρIds : Env [IdsT ℓ Pt] := .cons (t := IdsT ℓ Pt) (idA, idB) .nil
        change exprFitsW w (aEnc ℓ Pt) (elimDynExpr L a) (appendEnv ρ ρIds) ∧
          exprFitsW w (aEnc ℓ Pt) (if isB then .snd (.var (.succ (botVar (u := IdsT ℓ Pt) _)))
            else .fst (.var (.succ (botVar (u := IdsT ℓ Pt) _))))
            (.cons ((elimDynExpr L a).eval (appendEnv ρ ρIds)) (appendEnv ρ ρIds))
        exact ⟨iha ρ h hf.1.1, by cases isB <;> trivial⟩
      · intro _ h; exact nomatch h

private theorem exprWork_elimDynExpr_le_inst {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (wf : (o : (SOps).Op) → ((SOps).dom o).denote → ℕ) (idA idB : IdentityKey) :
    let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps SOps) Γ t) (ρ : Env Γ), noLIdsE e = true →
      exprWork wf (elimDynExpr L e) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
        exprWork wf (instDynExpr L idA idB e) ρ := by
  intro L
  have hev : ∀ {Γ t} (e : Expr (dynExtOps SOps) Γ t) (ρ : Env Γ),
      (elimDynExpr L e).eval (appendEnv ρ (.cons (idA, idB) .nil)) = (instDynExpr L idA idB e).eval ρ :=
    fun e ρ => elimDynExpr_eval L idA idB e ρ
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intros; exact le_rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih | inr a ih
  | some a ih | len a ih | tconst a ih => intro ρ h; exact ih ρ h
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; exact Nat.add_le_add (iha ρ h.1) (ihb ρ h.2)
  | ite c a b ihc iha ihb =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h
      exact Nat.add_le_add (ihc ρ h.1.1) (max_le ((iha ρ h.1.2).trans (le_max_left _ _)) ((ihb ρ h.2).trans (le_max_right _ _)))
  | tset c a b ihc iha ihb =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h
      exact Nat.add_le_add (Nat.add_le_add (ihc ρ h.1.1) (iha ρ h.1.2)) (ihb ρ h.2)
  | letE a b iha ihb =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev]
      exact Nat.add_le_add (iha ρ h.1) (ihb (.cons ((instDynExpr L idA idB a).eval ρ) ρ) h.2)
  | caseOpt e n s ihe ihn ihs =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev]
      refine Nat.add_le_add (ihe ρ h.1.1) ?_; cases (instDynExpr L idA idB e).eval ρ with | none => exact ihn ρ h.1.2 | some x => exact ihs (.cons x ρ) h.2
  | caseSum e l r ihe ihl ihr =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev]
      refine Nat.add_le_add (ihe ρ h.1.1) ?_; cases (instDynExpr L idA idB e).eval ρ with | inl x => exact ihl (.cons x ρ) h.1.2 | inr y => exact ihr (.cons y ρ) h.2
  | findB _ l p ihl ihp | anyB _ l p ihl ihp | mapB _ l p ihl ihp =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev]
      refine Nat.add_le_add (ihl ρ h.1) ?_; unfold loopX
      have hsum : ∀ (ys : List _), (ys.map fun x => exprWork wf (elimDynExpr L p) (.cons x (appendEnv ρ (.cons (idA, idB) .nil)))).sum ≤
          (ys.map fun x => exprWork wf (instDynExpr L idA idB p) (.cons x ρ)).sum := by
        intro ys; induction ys with | nil => exact le_rfl | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (ihp (.cons y ρ) h.2) ihy
      exact hsum _
  | foldrB _ l z fn ihl ihz ihf =>
      intro ρ h; simp only [noLIdsE, Bool.and_eq_true] at h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev l ρ, hev z ρ]
      have hfev : (fun y acc => (elimDynExpr L fn).eval (.cons y (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) =
          (fun y acc => (instDynExpr L idA idB fn).eval (.cons y (.cons acc ρ))) :=
        funext fun y => funext fun acc => hev fn (.cons y (.cons acc ρ))
      rw [hfev]; refine Nat.add_le_add (Nat.add_le_add (ihl ρ h.1.1) (ihz ρ h.1.2)) ?_
      have hfl : ∀ (ys : List _) z0, foldrX
          (fun y acc => (instDynExpr L idA idB fn).eval (.cons y (.cons acc ρ)))
          (fun y acc => exprWork wf (elimDynExpr L fn) (.cons y (.cons acc (appendEnv ρ (.cons (idA, idB) .nil))))) ys z0 ≤
          foldrX (fun y acc => (instDynExpr L idA idB fn).eval (.cons y (.cons acc ρ)))
          (fun y acc => exprWork wf (instDynExpr L idA idB fn) (.cons y (.cons acc ρ))) ys z0 := by
        intro ys z0; induction ys with
        | nil => exact le_rfl
        | cons y ys ihy =>
            unfold foldrX
            exact Nat.add_le_add (ihf (.cons y (.cons (ys.foldr (fun y acc => (instDynExpr L idA idB fn).eval (.cons y (.cons acc ρ))) z0) ρ)) h.2) ihy
      exact hfl _ _
  | op o a iha =>
      rcases o with o | (isB | _)
      · intro ρ h; dsimp only [elimDynExpr, instDynExpr, exprWork]; rw [hev]; exact Nat.add_le_add (iha ρ h) le_rfl
      · intro ρ h
        let ρIds : Env [IdsT ℓ Pt] := .cons (t := IdsT ℓ Pt) (idA, idB) .nil
        have hbody : exprWork wf (if isB then Expr.snd (.var (.succ (botVar (u := IdsT ℓ Pt) _)))
            else Expr.fst (.var (.succ (botVar (u := IdsT ℓ Pt) _))))
            (.cons ((elimDynExpr L a).eval (appendEnv ρ ρIds)) (appendEnv ρ ρIds)) = 0 := by cases isB <;> rfl
        change exprWork wf (elimDynExpr L a) (appendEnv ρ ρIds) + _ ≤ (exprWork wf (instDynExpr L idA idB a) ρ + _) + _
        rw [hbody, Nat.add_zero]; exact (iha ρ h).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      · intro _ h; exact nomatch h

theorem liftRen_comp {S : Sig} {Γ Δ Θ : List (Ty S)} {a : Ty S}
    {ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Θ u}
    {ξ₃ : ∀ ⦃u⦄, Var Γ u → Var Θ u} (h : ∀ ⦃u⦄ (v : Var Γ u), ξ₂ (ξ₁ v) = ξ₃ v) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), liftRen ξ₂ (liftRen ξ₁ v) = liftRen ξ₃ v
  | _, .zero => rfl
  | _, .succ v => congrArg Var.succ (h v)

theorem expr_renameM_comp {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ Θ : List (Ty S)}
      {ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Θ u}
      {ξ₃ : ∀ ⦃u⦄, Var Γ u → Var Θ u},
      (∀ ⦃u⦄ (v : Var Γ u), ξ₂ (ξ₁ v) = ξ₃ v) → (e.renameM ξ₁).renameM ξ₂ = e.renameM ξ₃ := by
  intro Γ t e
  induction e with
  | var v => intro _ _ _ _ _ h; exact congrArg Expr.var (h v)
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      intro _ _ _ _ _ h; simp only [Expr.renameM, iha h, ihb (liftRen_comp h)]
  | caseOpt _ _ _ iha ihb ihc =>
      intro _ _ _ _ _ h; simp only [Expr.renameM, iha h, ihb h, ihc (liftRen_comp h)]
  | caseSum _ _ _ iha ihb ihc =>
      intro _ _ _ _ _ h; simp only [Expr.renameM, iha h, ihb (liftRen_comp h), ihc (liftRen_comp h)]
  | foldrB _ _ _ _ ihl ihz ihf =>
      intro _ _ _ _ _ h; simp only [Expr.renameM, ihl h, ihz h, ihf (liftRen_comp (liftRen_comp h))]
  | _ => intro _ _ _ _ _ h; simp_all only [Expr.renameM]

theorem comp_renameM_comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ Θ : List (Ty S)}
      {ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Θ u}
      {ξ₃ : ∀ ⦃u⦄, Var Γ u → Var Θ u},
      (∀ ⦃u⦄ (v : Var Γ u), ξ₂ (ξ₁ v) = ξ₃ v) → (c.renameM ξ₁).renameM ξ₂ = c.renameM ξ₃ := by
  intro Γ t c
  induction c with
  | bind _ _ ihc ihk =>
      intro _ _ _ _ _ h; simp only [Comp.renameM, ihc h, ihk (liftRen_comp h)]
  | iter _ _ _ ihc | findM _ _ _ ihc | anyM _ _ _ ihc | mapM _ _ _ ihc =>
      intro _ _ _ _ _ h; simp only [Comp.renameM, expr_renameM_comp _ h, ihc (liftRen_comp h)]
  | caseOpt _ _ _ ihc ihk =>
      intro _ _ _ _ _ h; simp only [Comp.renameM, expr_renameM_comp _ h, ihc h, ihk (liftRen_comp h)]
  | caseSum _ _ _ ihc ihk =>
      intro _ _ _ _ _ h; simp only [Comp.renameM, expr_renameM_comp _ h, ihc (liftRen_comp h), ihk (liftRen_comp h)]
  | consumeFirstM _ _ _ _ ihb =>
      intro _ _ _ _ _ h; simp only [Comp.renameM, expr_renameM_comp _ h, ihb (liftRen_comp h), expr_renameM_comp _ (liftRen_comp h)]
  | foldM _ _ _ _ ihb =>
      intro _ _ _ _ _ h; simp only [Comp.renameM, expr_renameM_comp _ h, ihb (liftRen_comp (liftRen_comp h))]
  | _ => intro _ _ _ _ _ h; simp_all only [Comp.renameM, expr_renameM_comp _ h]

private theorem bridge_liftRen_eq {S : Sig} {Γ Δ : List (Ty S)} {x : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) :
    (fun ⦃u⦄ (v : Var (x :: Γ) u) =>
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen ξ v) =
    liftRen (fun ⦃_⦄ v => ξ v) := by funext _ v; cases v <;> rfl

private theorem bridge_liftRen2_eq {S : Sig} {Γ Δ : List (Ty S)} {x y : Ty S}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) :
    (fun ⦃u⦄ (v : Var (x :: y :: Γ) u) =>
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen
        (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen ξ) v) =
    liftRen (liftRen (fun ⦃_⦄ v => ξ v)) := by funext _ v; rcases v with _ | ⟨_ | _⟩ <;> rfl

theorem renExpr_eq_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t),
      renExpr ξ e = e.renameM (fun ⦃_⦄ v => ξ v) := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      dsimp only [renExpr, Expr.renameM]; rw [iha, ihb, bridge_liftRen_eq]
  | caseOpt _ _ _ iha ihb ihc =>
      dsimp only [renExpr, Expr.renameM]; rw [iha, ihb, ihc, bridge_liftRen_eq]
  | caseSum _ _ _ iha ihb ihc =>
      dsimp only [renExpr, Expr.renameM]; rw [iha, ihb, ihc, bridge_liftRen_eq, bridge_liftRen_eq]
  | foldrB _ _ _ _ ihl ihz ihf =>
      dsimp only [renExpr, Expr.renameM]; rw [ihl, ihz, ihf, bridge_liftRen2_eq]
  | _ => simp_all only [renExpr, Expr.renameM]

theorem renComp_eq_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      renComp ξ c = c.renameM (fun ⦃_⦄ v => ξ v) := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | bind _ _ ihc ihk | caseOpt _ _ _ ihc ihk =>
      dsimp only [renComp, Comp.renameM]
      try rw [renExpr_eq_renameM]
      rw [ihc, ihk, bridge_liftRen_eq]
  | caseSum _ _ _ ihc ihk =>
      dsimp only [renComp, Comp.renameM]
      rw [renExpr_eq_renameM, ihc, ihk, bridge_liftRen_eq, bridge_liftRen_eq]
  | iter _ _ _ ihb | findM _ _ _ ihb | anyM _ _ _ ihb | mapM _ _ _ ihb =>
      dsimp only [renComp, Comp.renameM]; rw [renExpr_eq_renameM, ihb, bridge_liftRen_eq]
  | consumeFirstM _ _ _ _ ihb =>
      dsimp only [renComp, Comp.renameM]; rw [renExpr_eq_renameM, ihb, renExpr_eq_renameM, bridge_liftRen_eq]
  | foldM _ _ _ _ ihb =>
      dsimp only [renComp, Comp.renameM]; rw [renExpr_eq_renameM, renExpr_eq_renameM, ihb, bridge_liftRen2_eq]
  | _ => simp_all only [renComp, Comp.renameM, renExpr_eq_renameM]

theorem noSamp_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (bad : J.smp.Samp → Bool) {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O J Γ t) :
    noSamp bad (c.renameM ξ) = noSamp bad c := by
  induction c generalizing Δ <;> simp only [Comp.renameM, noSamp, *]

private theorem noSamp_guardQ_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {ι' : Type} {T' : OracleSpec ι'} (bad : J.smp.Samp → Bool)
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O J Γ t)
    (hc : noSamp bad c = true) : noSamp bad (guardQ tbl e c) = true := by
  unfold guardQ; split_ifs <;> simp [noSamp, hc]

theorem noSamp_liftE_local {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (bad : (withOpQ I Emb tbl stbl).smp.Samp → Bool)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    noSamp (J := withOpQ I Emb tbl stbl) bad (liftE I Emb tbl stbl e) = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
      simp only [liftE]; split_ifs
      · simp only [noSamp, ih, Bool.and_self]
      · exact noSamp_guardQ_local bad tbl _ _ (by simp only [noSamp, ih, Bool.and_self])
  | _ => exact noSamp_guardQ_local bad tbl _ _ (by simp_all [noSamp, Comp.wk1, Comp.wk2, noSamp_renameM_local])

theorem noSamp_liftC_local {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (bad : (withOpQ I Emb tbl stbl).smp.Samp → Bool)
    (hbad : ∀ s : I.smp.Samp, bad s = true → (stbl s).isSome = true)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    noSamp (J := withOpQ I Emb tbl stbl) bad (liftC I Emb tbl stbl c) = true := by
  induction c with
  | ret e => exact noSamp_liftE_local I Emb tbl stbl bad e
  | sample s e =>
      dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · by_cases hq : qFree tbl e = true
        · simp only [hs, hq, ↓reduceDIte, ↓reduceIte, noSamp]
        · simp only [hs, Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, noSamp, noSamp_liftE_local, Bool.and_self]
      · have hb : bad s = false := Bool.eq_false_iff.mpr fun h => hs (hbad s h)
        by_cases hq : qFree tbl e = true
        · simp only [Bool.eq_false_iff.mpr hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, noSamp, hb, Bool.not_false]
        · simp only [Bool.eq_false_iff.mpr hs, Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, noSamp, noSamp_liftE_local, hb, Bool.not_false, Bool.and_self]
  | _ =>
      dsimp only [liftC]; try split_ifs
      all_goals simp_all [noSamp, Comp.wk1, noSamp_renameM_local, noSamp_liftE_local]

theorem wk1Comp_eq_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {a b : Ty S} {Γ : List (Ty S)} (c : Comp O I [a] b) :
    wk1Comp (Γ := Γ) c = c.renameM (fun ⦃_⦄ v => wk1Ren v) :=
  renComp_eq_renameM _ c

private theorem ite_true_eq {α : Sort _} {b : Bool} (hb : b = true) (x y : α) :
    (if b = true then x else y) = x := by subst hb; rfl

private theorem ite_false_eq {α : Sort _} {b : Bool} (hb : b = false) (x y : α) :
    (if b = true then x else y) = y := by subst hb; rfl

private theorem substComp_var_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      AutoSessRestRouter.substComp (fun ⦃_⦄ v => .var (ξ v)) c = c.renameM ξ := by
  intro Γ Δ t ξ c
  have hl1 : ∀ {Γ' Δ' : List (Ty S)} {a : Ty S} (ξ' : ∀ ⦃u⦄, Var Γ' u → Var Δ' u),
      (liftEnv1 (O := O) (a := a) (fun ⦃_⦄ v => Expr.var (O := O) (ξ' v))) =
      fun ⦃_⦄ v => Expr.var (O := O) (liftRen ξ' v) := by
    intro _ _ _ _; funext _ v; cases v <;> rfl
  have hl2 : ∀ {Γ' Δ' : List (Ty S)} {a b : Ty S} (ξ' : ∀ ⦃u⦄, Var Γ' u → Var Δ' u),
      (liftEnv2 (O := O) (a := a) (b := b) (fun ⦃_⦄ v => Expr.var (O := O) (ξ' v))) =
      fun ⦃_⦄ v => Expr.var (O := O) (liftRen (liftRen ξ') v) := by
    intro _ _ _ _ _; funext _ v; rcases v with _ | ⟨_ | v⟩ <;> rfl
  induction c generalizing Δ <;> (
    dsimp only [AutoSessRestRouter.substComp, Comp.renameM]
    repeat rw [hl1]
    repeat rw [hl2]
    repeat rw [AutoSessRestRouter.substExpr_var_renameM])
  all_goals simp_all only

theorem liftE_renameM_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      liftE I Emb tbl stbl (e.renameM ξ) = (liftE I Emb tbl stbl e).renameM ξ
  | _, _, e, _, ξ => by
    rw [← AutoSessRestRouter.substExpr_var_renameM ξ e,
      AutoSessRestRouter.liftE_substExpr_of_wire I Emb tbl stbl (fun ⦃_⦄ v => .var (ξ v)) e (fun _ _ => rfl),
      substComp_var_renameM ξ]

theorem liftC_renameM_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      liftC I Emb tbl stbl (c.renameM ξ) = (liftC I Emb tbl stbl c).renameM ξ
  | _, _, c, _, ξ => by
    rw [← substComp_var_renameM ξ c,
      AutoSessRestRouter.liftC_substComp_of_wire I Emb tbl stbl (fun ⦃_⦄ v => .var (ξ v)) c (fun _ _ => rfl),
      substComp_var_renameM ξ]

theorem noSamp_renameM_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (bad : J.smp.Samp → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u), noSamp bad (c.renameM ξ) = noSamp bad c :=
  fun c _ ξ => noSamp_renameM_local bad ξ c

theorem dropSamplePtC_renameM_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true)
      {Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ := by
  intro Γ t c; induction c with
  | ret _ | query _ _ => intros; rfl
  | sample s _ => intro h _ _ _; rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion h | rfl
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
      intro _ _ _ _; dsimp only [Comp.renameM, dropSamplePtC]; exact congrArg₂ _ (ihc _ _ _) (ihk _ _ _)
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => intro _ _ _ _; dsimp only [Comp.renameM, dropSamplePtC]; congr 1; exact ih _ _ _

theorem reSampC_renameM_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u), reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .bind c k, _, ξ | _, _, .ite _ c k, _, ξ | _, _, .caseOpt _ c k, _, ξ | _, _, .caseSum _ c k, _, ξ => by
      dsimp only [Comp.renameM, reSampC]; rw [reSampC_renameM_eq f c, reSampC_renameM_eq f k]
  | _, _, .iter _ _ b, _, ξ | _, _, .findM _ _ b, _, ξ | _, _, .anyM _ _ b, _, ξ
  | _, _, .mapM _ _ b, _, ξ | _, _, .consumeFirstM _ _ b _, _, ξ | _, _, .foldM _ _ _ b, _, ξ => by
      dsimp only [Comp.renameM, reSampC]; rw [reSampC_renameM_eq f b]

private theorem wkBotVar_cons_eq {S : Sig} {u a : Ty S} (Γ : List (Ty S)) :
    (wkBotVar (u := u) (a :: Γ) : ∀ ⦃t⦄, Var (a :: Γ) t → Var ((a :: Γ) ++ [u]) t) =
      liftRen (wkBotVar (u := u) Γ) := by funext _ v; cases v <;> rfl

theorem elimDynExpr_liftStaticE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      elimDynExpr L (DynIdBase.liftStaticE e) = e.renameM (wkBotVar Γ) := by
  intro _ _ e; induction e <;> simp_all [DynIdBase.liftStaticE, elimDynExpr, Expr.renameM, wkBotVar_cons_eq]

theorem elimDynComp_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (L : PureOpLift ℓ Pt O) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      elimDynComp L (DynIdBase.liftStaticC c) = c.renameM (wkBotVar Γ) := by
  intro _ _ c; induction c <;> simp_all [DynIdBase.liftStaticC, elimDynComp, Comp.renameM, elimDynExpr_liftStaticE, wkBotVar_cons_eq]

theorem liftE_of_qFree_local {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (hq : qFree tbl e = true) :
    liftE I Emb tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
      have ho : (tbl o).isSome = false := by simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
      dsimp only [liftE, guardQ]; simp only [ho, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
  | _ => dsimp only [liftE, guardQ]; simp only [hq, ↓reduceIte]

private theorem noLIdsE_liftStaticE_local {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      noLIdsE (DynIdBase.liftStaticE e) = true := by
  intro _ _ e; induction e <;> simp_all [DynIdBase.liftStaticE, noLIdsE]

private theorem patchIdsInExpr_ind {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (PE : ∀ {Γ t}, Expr (dynExtOps O) Γ t → Prop)
    (hStaticE : ∀ {Γ t} (e : Expr O Γ t), PE (DynIdBase.liftStaticE e))
    (hPair : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) Γ b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.pair ea eb))
    (hFst : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ (.prod a b)),
      noLIdsE ea = true → PE ea → PE (.fst ea))
    (hLet : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) (a :: Γ) b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.letE ea eb))
    (hIds : ∀ {Γ}, PE (Γ := Γ) (.pair (DynIdBase.dynIdKeyE false) (DynIdBase.dynIdKeyE true))) :
    ∀ {Γ t} (e₀ : Expr O Γ t), PE (DynIdsCompile.patchIdsInExpr e₀)
  | _, _, .pair a b =>
      hPair _ _ (DynIdsCompile.noLIdsE_patchIdsInExpr a) (DynIdsCompile.noLIdsE_patchIdsInExpr b)
        (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds a)
        (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds b)
  | _, _, .fst a =>
      hFst _ (DynIdsCompile.noLIdsE_patchIdsInExpr a)
        (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds a)
  | _, _, .letE a b => by
      dsimp only [DynIdsCompile.patchIdsInExpr]
      cases hp : DynIdsCompile.patchIdPairExpr a with
      | none =>
          exact hLet _ _ (DynIdsCompile.noLIdsE_patchIdsInExpr a)
            (DynIdsCompile.noLIdsE_patchIdsInExpr b)
            (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds a)
            (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds b)
      | some a' =>
          cases a with
          | pair p restE =>
              cases p with
              | pair k₁ k₂ =>
                  dsimp only [DynIdsCompile.patchIdPairExpr, DynIdsCompile.patchIdPairFst] at hp
                  unfold DynIdsCompile.patchIdPairBound at hp
                  split at hp
                  · cases hp
                    exact hLet _ _ (Bool.and_eq_true_iff.mpr ⟨rfl, noLIdsE_liftStaticE_local restE⟩)
                      (noLIdsE_liftStaticE_local b)
                      (hPair _ _ rfl (noLIdsE_liftStaticE_local restE) hIds (hStaticE restE))
                      (hStaticE b)
                  · cases hp
              | _ => cases hp
          | _ => cases hp
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil
  | _, _, .mulK _ _ | _, _, .divK _ _ | _, _, .modK _ _ | _, _, .not _ | _, _, .snd _
  | _, _, .inl _ | _, _, .inr _ | _, _, .some _ | _, _, .len _ | _, _, .tconst _ | _, _, .op _ _
  | _, _, .add _ _ | _, _, .sub _ _ | _, _, .lt _ _ | _, _, .eqN _ _ | _, _, .and _ _
  | _, _, .cons _ _ | _, _, .take _ _ | _, _, .appendL _ _ _ | _, _, .findB _ _ _
  | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .tget _ _ | _, _, .ite _ _ _
  | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .foldrB _ _ _ _ | _, _, .tset _ _ _ =>
      hStaticE _

private theorem patchIdsInComp_ind {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (PE : ∀ {Γ t}, Expr (dynExtOps O) Γ t → Prop)
    (PC : ∀ {Γ t}, Comp (dynExtOps O) I Γ t → Prop)
    (hStaticE : ∀ {Γ t} (e : Expr O Γ t), PE (DynIdBase.liftStaticE e))
    (hPair : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) Γ b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.pair ea eb))
    (hFst : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ (.prod a b)),
      noLIdsE ea = true → PE ea → PE (.fst ea))
    (hLet : ∀ {Γ a b} (ea : Expr (dynExtOps O) Γ a) (eb : Expr (dynExtOps O) (a :: Γ) b),
      noLIdsE ea = true → noLIdsE eb = true → PE ea → PE eb → PE (.letE ea eb))
    (hIds : ∀ {Γ}, PE (Γ := Γ) (.pair (DynIdBase.dynIdKeyE false) (DynIdBase.dynIdKeyE true)))
    (hStaticC : ∀ {Γ t} (c : Comp O I Γ t), PC (DynIdBase.liftStaticC c))
    (hRet : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t), PE e → PC (.ret e))
    (hBind : ∀ {Γ a b} (c : Comp (dynExtOps O) I Γ a) (k : Comp (dynExtOps O) I (a :: Γ) b),
      PC c → PC k → PC (.bind c k)) :
    ∀ {Γ t} (c₀ : Comp O I Γ t), PC (DynIdsCompile.patchIdsInComp c₀)
  | _, _, .ret e₀ => hRet _ (patchIdsInExpr_ind PE hStaticE hPair hFst hLet hIds e₀)
  | _, _, .bind c₁ c₂ =>
      hBind _ _
        (patchIdsInComp_ind PE PC hStaticE hPair hFst hLet hIds hStaticC hRet hBind c₁)
        (patchIdsInComp_ind PE PC hStaticE hPair hFst hLet hIds hStaticC hRet hBind c₂)
  | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .sample _ _
  | _, _, .query _ _ | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => hStaticC _

theorem elimDyn_liftC_patchIdsInComp_transfer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ι₀ ι₁ : Type}
    {T₀ : OracleSpec ι₀} {T₁ : OracleSpec ι₁}
    (I₀ : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T₁)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (tbl : OpQTbl SOps T₁)
    (hPure : ∀ p : AtomicPureOp, qFree tbl ((PureLift).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (stbl : SampQTbl (withAtomicSmp I₀) T₁)
    (hbad : ∀ s : (withAtomicSmp I₀).smp.Samp, isSamplePt s = true → (stbl s).isSome = true)
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (A : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f))
    (hFinAll : GsuppFiniteAll (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f) A)
    (W : SiteD SOps (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f))
    (idA idB : IdentityKey) :
    let L := PureLift
    let hnoC : ∀ {Δ u} (x : Comp _ (withAtomicSmp I₀) Δ u),
        noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl x) = true :=
      fun x => noSamp_liftC_local _ Emb tbl stbl isSamplePt hbad x
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c₀ : Comp SOps (withAtomicSmp I₀) Γ t) (ρ : Env Γ),
      let ce := reSampC f (dropSamplePtC
        (liftC (withAtomicSmp I₀) Emb tbl stbl (elimDynComp L (DynIdsCompile.patchIdsInComp c₀))) (hnoC _))
      let ci := reSampC f (dropSamplePtC
        (liftC (withAtomicSmp I₀) Emb tbl stbl (instDynComp L idA idB (DynIdsCompile.patchIdsInComp c₀))) (hnoC _))
      let ρ' := appendEnv ρ (.cons (idA, idB) .nil)
      wireEval ce ρ' = wireEval ci ρ ∧
        (compFitsW w (aEnc ℓ Pt) A ci ρ → compFitsW w (aEnc ℓ Pt) A ce ρ') ∧
        dynX A W ce ρ' ≤ dynX A W ci ρ := by
  intro L hnoC
  let J_pt := withOpQ (withAtomicSmp I₀) Emb tbl stbl
  let J_rs := reSampI (withBaseSmp J_pt) f
  let lReC : ∀ {Δ u}, Comp _ (withAtomicSmp I₀) Δ u → Comp _ J_rs Δ u :=
    fun c => reSampC f (dropSamplePtC (J := J_pt) (liftC (withAtomicSmp I₀) Emb tbl stbl c) (hnoC c))
  let ext : ∀ {Δ}, Env Δ → Env (Δ ++ [IdsT ℓ Pt]) := fun ρ => appendEnv ρ (.cons (idA, idB) .nil)
  let Rel : ∀ {Δ u}, Comp _ J_rs (Δ ++ [IdsT ℓ Pt]) u → Comp _ J_rs Δ u → Env Δ → Prop := fun ce ci ρ =>
    wireEval ce (ext ρ) = wireEval ci ρ ∧
      (compFitsW w (aEnc ℓ Pt) A ci ρ → compFitsW w (aEnc ℓ Pt) A ce (ext ρ)) ∧
      dynX A W ce (ext ρ) ≤ dynX A W ci ρ
  have hlReC_ren : ∀ {Δ Θ u} (c : Comp _ (withAtomicSmp I₀) Δ u) (ξ : ∀ ⦃r⦄, Var Δ r → Var Θ r),
      lReC (c.renameM ξ) = (lReC c).renameM ξ := fun c ξ => by
    dsimp only [lReC]; have h1 := liftC_renameM_eq (withAtomicSmp I₀) Emb tbl stbl c ξ
    generalize hnoC (c.renameM ξ) = p; revert p; rw [h1]; intro p
    exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J_pt) _ (hnoC c) ξ p)).trans (reSampC_renameM_eq f _ ξ)
  have hStaticC : ∀ {Γ t} (c : Comp _ (withAtomicSmp I₀) Γ t) (ρ : Env Γ),
      Rel (lReC (elimDynComp L (DynIdBase.liftStaticC c))) (lReC (instDynComp L idA idB (DynIdBase.liftStaticC c))) ρ := fun c ρ => by
    dsimp only [Rel, ext]; rw [elimDynComp_liftStaticC, DynIdBase.instDynComp_liftStaticC, hlReC_ren]
    have hξ : ∀ ⦃r⦄ (v : Var _ r), (ext ρ).get (wkBotVar _ v) = ρ.get v :=
      fun _ v => appendEnv_get_wkBotVar (u := IdsT ℓ Pt) ρ (idA, idB) v
    exact ⟨wireEval_renameM _ _ _ _ hξ, (compFitsW_renameM w (aEnc ℓ Pt) A _ _ _ _ hξ).mpr, (dynX_renameM A W _ _ _ _ hξ).le⟩
  have hQFreeBase : ∀ {Γ t} (e : Expr (dynExtOps SOps) Γ t) (ρ : Env Γ),
      noLIdsE e = true → qFree tbl (instDynExpr L idA idB e) = true →
      Rel (lReC (.ret (elimDynExpr L e))) (lReC (.ret (instDynExpr L idA idB e))) ρ := fun e ρ hNL hqf => by
    have hqfe : qFree tbl (elimDynExpr L e) = true := by
      rw [qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB e hNL]; exact hqf
    have hret : ∀ {Δ u} (e' : Expr SOps Δ u), qFree tbl e' = true → lReC (.ret e') = .ret e' := fun e' hq => by
      dsimp only [lReC]; generalize hnoC (.ret e') = p; revert p
      dsimp only [liftC]; rw [liftE_of_qFree_local (withAtomicSmp I₀) Emb tbl stbl _ hq]; intro; rfl
    dsimp only [Rel, ext]; rw [hret _ hqfe, hret _ hqf]
    exact ⟨congrArg pure (elimDynExpr_eval L idA idB e ρ),
      fun hf => exprFitsW_elimDynExpr_of_inst idA idB e ρ hNL hf, exprWork_elimDynExpr_le_inst W.f idA idB e ρ hNL⟩
  have hBind : ∀ {Γ a b} (ce₁ : Comp _ J_rs (Γ ++ [IdsT ℓ Pt]) a) (ci₁ : Comp _ J_rs Γ a)
      (ce₂ : Comp _ J_rs (a :: (Γ ++ [IdsT ℓ Pt])) b) (ci₂ : Comp _ J_rs (a :: Γ) b) (ρ : Env Γ),
      Rel ce₁ ci₁ ρ → (∀ x, Rel ce₂ ci₂ (.cons x ρ)) → Rel (.bind ce₁ ce₂) (.bind ci₁ ci₂) ρ :=
    fun ce₁ ci₁ ce₂ ci₂ ρ ⟨hw₁, hf₁, hd₁⟩ hk => by
      refine ⟨by dsimp only [wireEval]; rw [hw₁]; exact bind_congr fun x => (hk x).1,
        fun hfi => ⟨hf₁ hfi.1, fun x hx => by rw [hw₁] at hx; exact ⟨(hfi.2 x hx).1, (hk x).2.1 (hfi.2 x hx).2⟩⟩, ?_⟩
      have hbdd : BddAbove ((fun x => dynX A W ci₂ (.cons x ρ)) '' gsupp J_rs A (wireEval ci₁ ρ)) :=
        ((hFinAll (wireEval ci₁ ρ)).image _).bddAbove
      exact SessLiftSOK.dynX_bind_le A W ce₁ ce₂ _ hd₁ fun x hx => by
        rw [hw₁] at hx; exact ((hk x).2.2).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
  have hlReC_congr : ∀ {Δ u} {c : Comp _ (withAtomicSmp I₀) Δ u} {c' : Comp _ J_pt Δ u}
      (h : liftC (withAtomicSmp I₀) Emb tbl stbl c = c'),
      lReC c = reSampC f (dropSamplePtC c' (h ▸ hnoC c)) := fun h => by cases h; rfl
  let PE : ∀ {Γ t}, Expr (dynExtOps SOps) Γ t → Prop := fun e => ∀ ρ,
    Rel (lReC (.ret (elimDynExpr L e))) (lReC (.ret (instDynExpr L idA idB e))) ρ
  let PC : ∀ {Γ t}, Comp (dynExtOps SOps) (withAtomicSmp I₀) Γ t → Prop := fun c => ∀ ρ,
    Rel (lReC (elimDynComp L c)) (lReC (instDynComp L idA idB c)) ρ
  intro Γ t c₀
  exact patchIdsInComp_ind PE PC (fun e ρ => hStaticC (.ret e) ρ)
    (fun ae be hNLa hNLb iha ihb ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.pair ae be)) = true
      · exact hQFreeBase (.pair ae be) ρ (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩) hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.pair ae be)) = false := by
          rw [qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB (.pair ae be) (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩)]; exact hqf
        have hpair : ∀ {Δ a b} (x : Expr _ Δ a) (y : Expr _ Δ b), qFree tbl (.pair x y) = false →
            lReC (.ret (.pair x y)) = .bind (lReC (.ret x)) (.bind (lReC (.ret y)).wk1 (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := fun x y hq =>
          (hlReC_congr (c' := .bind (liftE _ _ _ _ x) (.bind (liftE _ _ _ _ y).wk1 (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
            (by dsimp only [liftC, liftE, guardQ]; exact ite_false_eq hq _ _)).trans (by
            dsimp only [lReC, dropSamplePtC, reSampC, Comp.wk1]; congr 1; congr 1
            exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := J_pt) _ _ _ _)).trans (reSampC_renameM_eq f _ _))
        change Rel (lReC (.ret (.pair (elimDynExpr L ae) (elimDynExpr L be))))
          (lReC (.ret (.pair (instDynExpr L idA idB ae) (instDynExpr L idA idB be)))) ρ
        rw [hpair _ _ hqfe, hpair _ _ hqf]
        refine hBind _ _ _ _ ρ (iha ρ) fun va => hBind _ _ _ _ (.cons va ρ) ?_ fun _ => ⟨rfl, fun _ => ⟨trivial, trivial⟩, le_rfl⟩
        have hξe : ∀ ⦃r⦄ (vr : Var (_ ++ [IdsT ℓ Pt]) r), (Env.cons va (ext ρ)).get (.succ vr) = (ext ρ).get vr := fun _ _ => rfl
        have hξi : ∀ ⦃r⦄ (vr : Var _ r), (Env.cons va ρ).get (.succ vr) = ρ.get vr := fun _ _ => rfl
        exact ⟨(wireEval_renameM _ _ _ _ hξe).trans ((ihb ρ).1.trans (wireEval_renameM _ _ _ _ hξi).symm),
          fun hf => (compFitsW_renameM w (aEnc ℓ Pt) A _ _ _ _ hξe).mpr ((ihb ρ).2.1 ((compFitsW_renameM w (aEnc ℓ Pt) A _ _ _ _ hξi).mp hf)),
          (dynX_renameM A W _ _ _ _ hξe).le.trans ((ihb ρ).2.2.trans (dynX_renameM A W _ _ _ _ hξi).symm.le)⟩)
    (fun ea hNLa iha ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.fst ea)) = true
      · exact hQFreeBase (.fst ea) ρ hNLa hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.fst ea)) = false := by
          rw [qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB (.fst ea) hNLa]; exact hqf
        have hfst : ∀ {Δ a b} (x : Expr _ Δ (.prod a b)), qFree tbl (.fst x) = false →
            lReC (.ret (.fst x)) = .bind (lReC (.ret x)) (.ret (.fst (.var .zero))) := fun x hq =>
          (hlReC_congr (c := .ret (.fst x)) (c' := .bind (liftE _ _ _ _ x) (.ret (.fst (.var .zero))))
            (by dsimp only [liftC, liftE, guardQ]; exact ite_false_eq hq _ _)).trans rfl
        change Rel (lReC (.ret (.fst (elimDynExpr L ea)))) (lReC (.ret (.fst (instDynExpr L idA idB ea)))) ρ
        rw [hfst _ hqfe, hfst _ hqf]
        exact hBind _ _ _ _ ρ (iha ρ) fun _ => ⟨rfl, fun _ => trivial, le_rfl⟩)
    (fun ea eb hNLa hNLb iha ihb ρ => by
      by_cases hqf : qFree tbl (instDynExpr L idA idB (.letE ea eb)) = true
      · exact hQFreeBase (.letE ea eb) ρ (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩) hqf
      · simp only [Bool.not_eq_true] at hqf
        have hqfe : qFree tbl (elimDynExpr L (.letE ea eb)) = false := by
          rw [qFree_elimDynExpr_eq_instDynExpr L tbl hPure idA idB (.letE ea eb) (Bool.and_eq_true_iff.mpr ⟨hNLa, hNLb⟩)]; exact hqf
        have hlet : ∀ {Δ a b} (x : Expr _ Δ a) (y : Expr _ (a :: Δ) b), qFree tbl (.letE x y) = false →
            lReC (.ret (.letE x y)) = .bind (lReC (.ret x)) (lReC (.ret y)) := fun x y hq =>
          (hlReC_congr (c := .ret (.letE x y)) (c' := .bind (liftE _ _ _ _ x) (liftE _ _ _ _ y))
            (by dsimp only [liftC, liftE, guardQ]; exact ite_false_eq hq _ _)).trans rfl
        change Rel (lReC (.ret (.letE (elimDynExpr L ea) (elimDynExpr L eb))))
          (lReC (.ret (.letE (instDynExpr L idA idB ea) (instDynExpr L idA idB eb)))) ρ
        rw [hlet _ _ hqfe, hlet _ _ hqf]
        exact hBind _ _ _ _ ρ (iha ρ) fun x => ihb (.cons x ρ))
    (fun {Γ₀} ρ => by
      have hIdsQ : qFree tbl (instDynExpr (Γ := Γ₀) L idA idB (.pair (DynIdBase.dynIdKeyE false) (DynIdBase.dynIdKeyE true))) = true := by
        dsimp only [instDynExpr, DynIdBase.dynIdKeyE, qFree]
        rw [L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure, L.qFree_mkPure tbl hPure]; rfl
      exact hQFreeBase _ ρ rfl hIdsQ)
    (fun c ρ => hStaticC c ρ) (fun _ h => h) (fun _ _ ihc ihk ρ => hBind _ _ _ _ ρ (ihc ρ) fun x => ihk (.cons x ρ)) c₀

set_option quotPrecheck false in set_option hygiene false in
local notation "QIf" => withBaseSmp (withOpQ (withAtomicSmp I) Emb tbl stbl)

theorem spkTight_transfer_init {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    (I : Iface (atomicSig ℓ Pt) T₁) (Emb : TEmbed T₁ T₂) (tbl : OpQTbl SOps T₂)
    (stbl : SampQTbl (withAtomicSmp I) T₂)
    (hPure : ∀ p : AtomicPureOp, qFree tbl ((PureLift).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (hbad : ∀ s, isSamplePt s = true → (stbl s).isSome = true)
    (f : SampFn QIf) (A : AnsPred (reSampI QIf f)) (hFinAll : GsuppFiniteAll (reSampI QIf f) A)
    (W : SiteD SOps (reSampI QIf f))
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction SOps (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (init₁ : Comp SOps (withAtomicSmp I) [rIn] (.prod .unit R₀.σ)) (idA idB : IdentityKey) (x : rIn.denote)
    (hInit₁ : instDynComp PureLift idA idB (DynIdsCompile.patchIdsInComp R₀.init) = init₁)
    (hno1 : noSamp isSamplePt (liftC (withAtomicSmp I) Emb tbl stbl init₁) = true)
    (hnoDyn : noSamp isSamplePt (liftC (withAtomicSmp I) Emb tbl stbl
      (DynIdsCompile.dynPatchInitOnlyRed PureLift R₀).init) = true)
    (Reach₁ : ℕ → R₀.σ.denote → Prop)
    (hFit1 : compFitsW w (aEnc ℓ Pt) A (reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl init₁) hno1)) (.cons x .nil))
    (hDyn1 : dynX A W (reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl init₁) hno1)) (.cons x .nil) ≤ spkSessXI ℓ q n)
    (hRch1 : ∀ v ∈ gsupp _ A (wireEval (reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl init₁) hno1)) (.cons x .nil)), Reach₁ q v.2) :
    let cDyn := reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl
      (DynIdsCompile.dynPatchInitOnlyRed PureLift R₀).init) hnoDyn)
    compFitsW w (aEnc ℓ Pt) A cDyn (.cons ((idA, idB), x) .nil) ∧
      dynX A W cDyn (.cons ((idA, idB), x) .nil) ≤ spkSessXI ℓ q n ∧
      (∀ v ∈ gsupp _ A (wireEval cDyn (.cons ((idA, idB), x) .nil)), Reach₁ q v.2) := by
  let L := PureLift
  have hw9 : 9 ≤ w := le_trans (by decide : 9 ≤ 64) hWin.1
  have htr := elimDyn_liftC_patchIdsInComp_transfer (w := w) I Emb tbl hPure stbl hbad f A hFinAll W idA idB R₀.init (.cons x .nil)
  rw [hInit₁] at htr
  let hno0 := noSamp_liftC_local (withAtomicSmp I) Emb tbl stbl isSamplePt hbad (elimDynComp L (DynIdsCompile.patchIdsInComp R₀.init))
  let ce := reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl (elimDynComp L (DynIdsCompile.patchIdsInComp R₀.init))) hno0)
  let ren2₀ : ∀ ⦃u⦄, Var [rIn, IdsT ℓ Pt] u → Var [rIn, IdsT ℓ Pt, .prod (IdsT ℓ Pt) rIn] u := ren2 (Γ := [.prod (IdsT ℓ Pt) rIn])
  have hren2 : ∀ {p}, reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl ((elimDynComp L (DynIdsCompile.patchIdsInComp R₀.init)).renameM ren2₀)) p) = ce.renameM ren2₀ := by
    intro p; have h1 := liftC_renameM_eq (withAtomicSmp I) Emb tbl stbl (elimDynComp L (DynIdsCompile.patchIdsInComp R₀.init)) ren2₀
    revert p; rw [h1]; intro p
    exact (congrArg (reSampC f) (dropSamplePtC_renameM_eq (J := withOpQ (withAtomicSmp I) Emb tbl stbl) _ hno0 ren2₀ p)).trans (reSampC_renameM_eq f _ ren2₀)
  have hDynInitEq : reSampC f (dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl
      (DynIdsCompile.dynPatchInitOnlyRed L R₀).init) hnoDyn) =
      .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1)) (ce.renameM ren2₀)) := by
    dsimp only [DynIdsCompile.dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, liftC]
    have hf0 : ∀ {p}, reSampC f (dropSamplePtC (liftE (withAtomicSmp I) Emb tbl stbl (Γ := [dynInTy rIn]) (.fst .v0)) p) = .ret (.fst .v0) := fun {_} => rfl
    have hs1 : ∀ {p}, reSampC f (dropSamplePtC (liftE (withAtomicSmp I) Emb tbl stbl (Γ := [IdsT ℓ Pt, dynInTy rIn]) (.snd .v1)) p) = .ret (.snd .v1) := fun {_} => rfl
    dsimp only [dropSamplePtC, reSampC]; rw [hf0, hs1, hren2]
  have hξ2 : ∀ ⦃u⦄ (v : Var [rIn, IdsT ℓ Pt] u),
      (Env.cons x (Env.cons (t := IdsT ℓ Pt) (idA, idB) (Env.cons (t := .prod (IdsT ℓ Pt) rIn) ((idA, idB), x) .nil))).get (ren2₀ v) =
        (appendEnv (.cons x .nil) (Env.cons (t := IdsT ℓ Pt) (idA, idB) .nil)).get v := by
    intro _ v; rcases v with _ | ⟨_ | w⟩ <;> first | rfl | exact nomatch w
  have hceFit := (compFitsW_renameM w (aEnc ℓ Pt) A ce ren2₀ _ _ hξ2).mpr (htr.2.1 hFit1)
  have hceWire := (wireEval_renameM ce ren2₀ _ _ hξ2).trans htr.1
  have hceDyn := (dynX_renameM A W ce ren2₀ _ _ hξ2).le.trans (htr.2.2.trans hDyn1)
  dsimp only; rw [hDynInitEq]
  refine ⟨⟨trivial, fun ids hids => by
      cases mem_gsupp_pure hids
      exact ⟨valFitsW_idsT hw9 idA idB, trivial, fun x' hx' => by cases mem_gsupp_pure hx'; exact ⟨hInFit x, hceFit⟩⟩⟩,
    (SessLiftSOK.dynX_bind_le A W _ _ _ (Bc := 0) (Bk := spkSessXI ℓ q n) le_rfl fun ids hids => by
      cases mem_gsupp_pure hids
      exact (SessLiftSOK.dynX_bind_le A W _ _ _ (Bc := 0) (Bk := spkSessXI ℓ q n) le_rfl fun x' hx' => by
        cases mem_gsupp_pure hx'; exact hceDyn).trans (by omega)).trans (by omega),
    fun v hv => by
      obtain ⟨ids, hids, hv1⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hids
      obtain ⟨x', hx', hv2⟩ := mem_gsupp_bind hv1; cases mem_gsupp_pure hx'
      exact hRch1 v (hceWire ▸ hv2)⟩

private theorem spkTight_dynPatch_core_aux {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    (I : Iface (atomicSig ℓ Pt) T₁) (Emb : TEmbed T₁ T₂) (tbl : OpQTbl SOps T₂)
    (stbl : SampQTbl (withAtomicSmp I) T₂)
    (hPure : ∀ p : AtomicPureOp, qFree tbl ((PureLift).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (hbad : ∀ s, isSamplePt s = true → (stbl s).isSome = true)
    (hno : ∀ {Γ t} (c : Comp SOps (withAtomicSmp I) Γ t), noSamp isSamplePt (liftC (withAtomicSmp I) Emb tbl stbl c) = true)
    (f : SampFn QIf) {A : AnsPred (reSampI QIf f)} (hFinAll : GsuppFiniteAll _ A)
    {E : ExtCode SOps} {EC : ExtCodeC SOps (reSampI QIf f)}
    (DK : DynKit w RAMMacros.none (aEnc ℓ Pt) A E EC)
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ R₁ : CostedReduction SOps (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (idA idB : IdentityKey) (x : rIn.denote)
    (hσ₁ : R₁.σ = R₀.σ)
    (hI₁ : instDynComp PureLift idA idB (DynIdsCompile.patchIdsInComp R₀.init) = hσ₁ ▸ R₁.init)
    (hH₁ : hσ₁ ▸ R₁.handle = R₀.handle) (hF₁ : hσ₁ ▸ R₁.finish = R₀.finish)
    (hR₁ : SessTightRuntimeBounds n q DK
      (reSampR f ⟨R₁.σ, dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl R₁.init) (hno _),
        dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl R₁.handle) (hno _),
        dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl R₁.finish) (hno _)⟩)) :
    let R_dyn := reSampR f ⟨R₀.σ,
      dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl (DynIdsCompile.dynPatchInitOnlyRed PureLift R₀).init) (hno _),
      dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl R₀.handle) (hno _),
      dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl R₀.finish) (hno _)⟩
    let Reach₁ : ℕ → R₀.σ.denote → Prop := fun k s => hR₁.Reach x k (hσ₁.symm ▸ s)
    compFitsW w (aEnc ℓ Pt) A R_dyn.init (.cons ((idA, idB), x) .nil) ∧
    dynX A DK.W R_dyn.init (.cons ((idA, idB), x) .nil) ≤ spkSessXI ℓ q n ∧
    (∀ v ∈ gsupp _ A (wireEval R_dyn.init (.cons ((idA, idB), x) .nil)), Reach₁ q v.2) ∧
    (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → Reach₁ (k + 1) s →
      dynX A DK.W R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkSessXS ℓ q n ∧
      compFitsW w (aEnc ℓ Pt) A R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
      ∀ v ∈ gsupp _ A (wireEval R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach₁ k v.2) ∧
    (∀ k s b, k ≤ q → Reach₁ k s →
      dynX A DK.W R_dyn.finish (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n ∧
      compFitsW w (aEnc ℓ Pt) A R_dyn.finish (.cons s (.cons b .nil))) := by
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩; rcases R₁ with ⟨σ₁, init₁, hdl₁, fin₁⟩
  dsimp only at hσ₁; subst hσ₁; dsimp only at hI₁ hH₁ hF₁; subst hH₁; subst hF₁
  obtain ⟨hF, hD, hR⟩ := spkTight_transfer_init n q hWin I Emb tbl stbl hPure hbad f A hFinAll
    DK.W hInFit ⟨σ₁, init₀, hdl₁, fin₁⟩ init₁ idA idB x hI₁ (hno init₁) (hno _)
    (fun k s => hR₁.Reach x k s) (hR₁.fitsInit x) (hR₁.hio x).dynInit (hR₁.reachInit x)
  exact ⟨hF, hD, hR,
    fun k t s hk ht hR => ⟨(hR₁.hio x).dynStep k t s hk ht hR, hR₁.fitsStep x k t s hk ht hR,
      fun v hv => ⟨hR₁.smR x k t s hk ht hR v hv, hR₁.reachStep x k s hk hR t ht v hv⟩⟩,
    fun k s b hk hR => ⟨(hR₁.hio x).dynFin k s b hk hR, hR₁.fitsFin x k s b hk hR⟩⟩

private noncomputable def spkTight_dynPatch_core {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    (I : Iface (atomicSig ℓ Pt) T₁) (Emb : TEmbed T₁ T₂) (tbl : OpQTbl SOps T₂)
    (stbl : SampQTbl (withAtomicSmp I) T₂)
    (hPure : ∀ p : AtomicPureOp, qFree tbl ((PureLift).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (hbad : ∀ s, isSamplePt s = true → (stbl s).isSome = true)
    (hno : ∀ {Γ t} (c : Comp SOps (withAtomicSmp I) Γ t), noSamp isSamplePt (liftC (withAtomicSmp I) Emb tbl stbl c) = true)
    (f : SampFn QIf) {A : AnsPred (reSampI QIf f)} (hFinAll : GsuppFiniteAll _ A)
    {E : ExtCode SOps} {EC : ExtCodeC SOps (reSampI QIf f)}
    (DK : DynKit w RAMMacros.none (aEnc ℓ Pt) A E EC)
    (hSites : ∀ {Γ t} (c : Comp SOps _ Γ t) (ρ : Env Γ),
      Compile.CodeSizeDepth.CompOps (sessLiftOpPred (fun o => pureOkOpB o = true)) c →
      Compile.CompXBExact.SitesOK A (fun e ρ => DK.Pe e ρ) c ρ)
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction SOps (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOpsDynRs : RedOps (sessLiftOpPred (fun o => pureOkOpB o = true))
      (reSampR f ⟨R₀.σ, dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl (DynIdsCompile.dynPatchInitOnlyRed PureLift R₀).init) (hno _),
        dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl R₀.handle) (hno _),
        dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl R₀.finish) (hno _)⟩))
    (R_id : IdentityKey → IdentityKey → CostedReduction SOps (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R₀.σ)
    (hInit : ∀ idA idB, instDynComp PureLift idA idB (DynIdsCompile.patchIdsInComp R₀.init) = hσ idA idB ▸ (R_id idA idB).init)
    (hHdl : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).handle = R₀.handle)
    (hFin : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).finish = R₀.finish)
    (hRun : ∀ idA idB, SessTightRuntimeBounds n q DK
      (reSampR f ⟨(R_id idA idB).σ, dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl (R_id idA idB).init) (hno _),
        dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl (R_id idA idB).handle) (hno _),
        dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl (R_id idA idB).finish) (hno _)⟩)) :
    SessTightRuntimeBounds n q DK
      (reSampR f ⟨R₀.σ, dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl (DynIdsCompile.dynPatchInitOnlyRed PureLift R₀).init) (hno _),
        dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl R₀.handle) (hno _),
        dropSamplePtC (liftC (withAtomicSmp I) Emb tbl stbl R₀.finish) (hno _)⟩) := by
  have hA := fun idA idB x => spkTight_dynPatch_core_aux n q hWin I Emb tbl stbl hPure hbad hno
    f hFinAll DK hInFit R₀ (R_id idA idB) idA idB x (hσ idA idB) (hInit idA idB) (hHdl idA idB)
    (hFin idA idB) (hRun idA idB)
  exact
    { Reach := fun ⟨⟨idA, idB⟩, x⟩ k s => (hRun idA idB).Reach x k ((hσ idA idB).symm ▸ s)
      hio := fun ⟨⟨idA, idB⟩, x⟩ =>
        { sitesInit := hSites _ _ hOpsDynRs.1, dynInit := (hA idA idB x).2.1
          sitesStep := fun _ _ _ _ _ _ => hSites _ _ hOpsDynRs.2.1
          dynStep := fun k t s hk ht hR => ((hA idA idB x).2.2.2.1 k t s hk ht hR).1
          sitesFin := fun _ _ _ _ _ => hSites _ _ hOpsDynRs.2.2
          dynFin := fun k s b hk hR => ((hA idA idB x).2.2.2.2 k s b hk hR).1 }
      smR := fun ⟨⟨idA, idB⟩, x⟩ k t s hk ht hR v hv => (((hA idA idB x).2.2.2.1 k t s hk ht hR).2.2 v hv).1
      fitsInit := fun ⟨⟨idA, idB⟩, x⟩ => (hA idA idB x).1
      fitsStep := fun ⟨⟨idA, idB⟩, x⟩ k t s hk ht hR => ((hA idA idB x).2.2.2.1 k t s hk ht hR).2.1
      fitsFin := fun ⟨⟨idA, idB⟩, x⟩ k s b hk hR => ((hA idA idB x).2.2.2.2 k s b hk hR).2
      reachInit := fun ⟨⟨idA, idB⟩, x⟩ => (hA idA idB x).2.2.1
      reachStep := fun ⟨⟨idA, idB⟩, x⟩ k s hk hR t ht v hv => (((hA idA idB x).2.2.2.1 k t s hk ht hR).2.2 v hv).2 }

section DynPatchTransfer
variable {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {rIn : Ty (atomicSig ℓ Pt)}
  (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
include hLaw hWin hInFit

/-- **Generic `C9` dynamic-ID runtime-bounds transfer for `SessBaseTightRuntimeBounds`**. -/
noncomputable def sessBaseTightRuntimeBounds_dynPatchInitOnlyRed
    (R₀ : CostedReduction SOps (withAtomicSmp PtIface) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps₀ : RedOps (fun o => sessOkOpB o = true) R₀)
    (R_id : IdentityKey → IdentityKey →
      CostedReduction SOps (withAtomicSmp PtIface) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R₀.σ)
    (hInit : ∀ idA idB, instDynComp PureLift idA idB (DynIdsCompile.patchIdsInComp R₀.init) = hσ idA idB ▸ (R_id idA idB).init)
    (hHdl : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).handle = R₀.handle)
    (hFin : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).finish = R₀.finish)
    (hRun : ∀ idA idB, SessBaseTightRuntimeBounds n q hLaw hWin (R_id idA idB)) :
    SessBaseTightRuntimeBounds n q hLaw hWin (DynIdsCompile.dynPatchInitOnlyRed PureLift R₀) :=
  spkTight_dynPatch_core n q hWin PtIface (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PtPrfG Pt) PtIface)
    (fun _ => rfl) (by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl)
    (fun c => noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam PtIface c)
    (BaseF w (pos_of_ramWordWindow hWin)) (sessBasePtPrf_gsuppFiniteAll_tight hLaw w (pos_of_ramWordWindow hWin))
    (BaseDKT hWin.1) (fun _ _ hc => sitesOK_of_compOps _ _ _ hc) hInFit R₀
    (reSamp_liftSessBaseRedPt_redOps_spqrSplit (BaseF w (pos_of_ramWordWindow hWin))
      (DynIdsCompile.redOps_dynPatchInitOnlyRed PureLift
        (fun _ hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀))
    R_id hσ hInit hHdl hFin hRun

/-- **Generic `C9` dynamic-ID runtime-bounds transfer for `SessCoinTightRuntimeBounds`**. -/
noncomputable def sessCoinTightRuntimeBounds_dynPatchInitOnlyRed
    (R₀ : CostedReduction SOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps₀ : RedOps (fun o => sessOkOpB o = true) R₀)
    (R_id : IdentityKey → IdentityKey →
      CostedReduction SOps (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R₀.σ)
    (hInit : ∀ idA idB, instDynComp PureLift idA idB (DynIdsCompile.patchIdsInComp R₀.init) = hσ idA idB ▸ (R_id idA idB).init)
    (hHdl : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).handle = R₀.handle)
    (hFin : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).finish = R₀.finish)
    (hRun : ∀ idA idB, SessCoinTightRuntimeBounds n q hLaw hWin (R_id idA idB)) :
    SessCoinTightRuntimeBounds n q hLaw hWin (DynIdsCompile.dynPatchInitOnlyRed PureLift R₀) :=
  spkTight_dynPatch_core n q hWin (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
    (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) (fun _ => rfl)
    (by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl)
    (fun c => noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c)
    (CoinF w (pos_of_ramWordWindow hWin)) (sessCoinBase_gsuppFiniteAll_tight hLaw w (pos_of_ramWordWindow hWin))
    (CoinDKT hWin.1) (fun _ _ hc => sitesOK_of_compOps _ _ _ hc) hInFit R₀
    (reSamp_liftSessCoinBaseRed_redOps_spqrSplit (CoinF w (pos_of_ramWordWindow hWin))
      (DynIdsCompile.redOps_dynPatchInitOnlyRed PureLift
        (fun _ hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀))
    R_id hσ hInit hHdl hFin hRun

end DynPatchTransfer

end ElimDynTransfer

/-! ## §4. Unified `SpkLiftCtx` Combinators & Concrete Coin / `PtPrf` Instantiations -/

section SpkLiftCtxSection

section SpkOpPreds
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

/-- Map any non-pure `atomicSessionOps` operator to its underlying `SessOp` (`none` on `atomicPureOps`). -/
@[expose] def spkSessOpOf : (SOps).Op → Option SessOp
  | .inl (.inl (.inl (.inl _))) => none
  | .inl (.inl (.inl (.inr (.inl .ptEncPk)))) => some .ptEnc
  | .inl (.inl (.inl (.inr (.inr o)))) => some (.sym o)
  | .inl (.inl (.inr o)) => some (.grp o)
  | .inl (.inr (.inl .ptDecPk)) => some .ptDec
  | .inl (.inr (.inr o)) => some (.curve o)
  | .inr o => some (.spqr o)

/-- `true` iff `o` is `.grp .ptEq`. -/
@[expose] def isPtEqOp : (SOps).Op → Bool
  | .inl (.inl (.inr .ptEq)) => true
  | _ => false

/-- `true` iff `e` contains no `.grp .ptEq` operator node. -/
@[expose] def noPtEqE : {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr SOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => !isPtEqOp o && noPtEqE a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noPtEqE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noPtEqE a && noPtEqE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noPtEqE a && noPtEqE b && noPtEqE c

/-- Target-independent tabled-op freedom check (`true` iff every op node is in `atomicPureOps`). -/
@[expose] def spkPureOnlyE : {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} → Expr SOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => !(spkSessOpOf o).isSome && spkPureOnlyE a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => spkPureOnlyE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => spkPureOnlyE a && spkPureOnlyE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => spkPureOnlyE a && spkPureOnlyE b && spkPureOnlyE c

theorem spkCod_adm (o : (SOps).Op) (so : SessOp) (hso : spkSessOpOf o = some so) :
    adm ℓ Pt ((SOps).cod o) = true := by
  rcases o with (((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
  · exact nomatch hso
  · rfl
  · exact symCod_adm o
  · exact grpCod_adm o
  · rfl
  · rfl
  · rfl
  · exact spqrCod_adm o

end SpkOpPreds

/-- Per-`SessOp` serializer slope (`97` on the 31 flat `SessOp`s, `4100` on `.spqrChainAddEpoch`). -/
@[expose] def spkOpDomSlope : SessOp → ℕ
  | .spqr .spqrChainAddEpoch => 4100
  | _ => 97

/-- Per-`SessOp` query-site constant fuel ceiling (deserialization + fixed serializer overhead). -/
@[expose] def spkOpQConst (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcEnc | .sym .aes256CbcDec | .sym .signalMsgEncode => 4096 * ℓ + 2 ^ 28
  | .grp .ptEncBytes => 2 ^ 26
  | .spqr .spqrNegotiateInit | .spqr .spqrBraidSend | .spqr .spqrBraidRecv => 2 ^ 33
  | .spqr .spqrChainFromVn | .spqr .spqrChainAddEpoch => 2 ^ 36
  | .spqr .spqrChainNextKey => 1350000
  | .spqr _ => 2 ^ 30
  | _ => 1350000

/-- Bound `(smRBits t v).length ≤ spkSessRespCap ℓ` across all 5 `SessG ℓ` arms. -/
theorem smRBits_length_le_spkSessRespCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (t : (SessG ℓ).Domain)
    (v : (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote)
    (hFit : ValFitsW w (aEnc ℓ Pt) (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) GhostStT) v)
    (hSend : ∀ wire, v.1 = some wire → wire.length ≤ 3 * ℓ + 2 ^ 18)
    (hCorr : ∀ g, v.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) :
    (smRBits t v).length ≤ spkSessRespCap ℓ := by
  have h2pow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hNatLen : ∀ k : ℕ, Fits w k → (BitCodec.encode k).length ≤ 388 := fun k hk => by
    have hk192 : k < 2 ^ 192 := lt_of_lt_of_le hk h2pow
    have hb : bits k ≤ 192 := by
      unfold bits; rcases Nat.eq_zero_or_pos k with rfl | hpos
      · decide
      · have := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hk192; omega
    have := encode_nat_length_le k; omega
  have hSendArm : (BitCodec.encode v.1).length ≤ spkSessRespCap ℓ := by
    dsimp only [spkSessRespCap]; rcases hv1 : v.1 with _ | wire
    · change 1 ≤ 128 * ℓ + 2 ^ 27; omega
    · change (true :: BitCodec.encode wire).length ≤ 128 * ℓ + 2 ^ 27
      rw [List.length_cons, encode_bv8_list_len wire]; have := hSend wire hv1; omega
  have hRecvArm : (BitCodec.encode v.2.1).length ≤ spkSessRespCap ℓ := by
    dsimp only [spkSessRespCap]; have hFit2 := hFit.2.1
    rcases hv2 : v.2.1 with _ | (⟨⟩ | ⟨ep, idx, m?⟩)
    · change 1 ≤ 128 * ℓ + 2 ^ 27; omega
    · change 2 ≤ 128 * ℓ + 2 ^ 27; omega
    · rw [hv2] at hFit2; obtain ⟨hep, hidx, _⟩ := hFit2
      have := hNatLen ep hep; have := hNatLen idx hidx
      rcases m? with _ | m
      · change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ [false]))).length ≤ 128 * ℓ + 2 ^ 27
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
      · change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ 128 * ℓ + 2 ^ 27
        simp only [List.length_cons, List.length_append, encode_plain_len ℓ m]; omega
  rcases t with (((_ | _) | _) | _) | _
  · exact hSendArm
  · exact hSendArm
  · exact hRecvArm
  · exact hRecvArm
  · dsimp only [smRBits, spkSessRespCap]; rcases hv3 : v.2.2 with _ | g
    · change 1 ≤ 128 * ℓ + 2 ^ 27; omega
    · change (true :: BitCodec.encode g).length ≤ 128 * ℓ + 2 ^ 27
      rw [List.length_cons]; have := hCorr g hv3; omega

/-- **Unified SPK / OuterCoin lifting context**: packages `reSampC ∘ dropSamplePtC ∘ liftC`. -/
structure SpkLiftCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  {ι₀ : Type}
  {T₀ : OracleSpec ι₀}
  {ι' : Type}
  {T' : OracleSpec ι'}
  I₀ : Iface (atomicSig ℓ Pt) T₀
  Emb : TEmbed T₀ T'
  tbl : OpQTbl SOps T'
  stbl : SampQTbl (withAtomicSmp I₀) T'
  hbad : ∀ s, isSamplePt s = true → (stbl s).isSome = true
  stbl_nonPt : ∀ s, isSamplePt s = false → (stbl s).isSome = false
  f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))
  A : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)
  W : SiteD SOps (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768
  hCapFit : Fits w (64 * ℓ + 2 ^ 26)
  tbl_isSome_nonPtEq : ∀ o, o ≠ .inl (.inl (.inr .ptEq)) → (tbl o).isSome = (spkSessOpOf o).isSome
  wf_le_nonPtEq : ∀ o, o ≠ .inl (.inl (.inr .ptEq)) → ∀ x,
    W.f o x ≤ 1600 * (SOps).cost o + 1600 * sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w o x
  ws_le : ∀ s x, W.s s x ≤ 6
  samplePt_ok : ∀ (hs : (stbl (.base .pt)).isSome = true),
    W.q (.inr (.inl ⟨.base .pt, hs⟩)) () ≤ 524288 ∧
    ∀ y, A (.inr (.inl ⟨.base .pt, hs⟩)) () y → ValFitsW w (aEnc ℓ Pt) PtT y
  op_query_ok : ∀ (o : (SOps).Op) (so : SessOp), o ≠ .inl (.inl (.inr .ptEq)) →
    (hso : spkSessOpOf o = some so) → ∀ (h : (tbl o).isSome = true),
    ∃ hraw : ((tbl o).get h).raw = (SOps).cod o,
      (∀ Γ, ((tbl o).get h).postE Γ = hraw ▸ .var .zero) ∧
      (∀ x, W.q (.inl ⟨o, h⟩) x ≤ spkOpDomSlope so * (1 + (sessOpTagBits so).length +
        ((((SOps).dom o).bitCodec (by
          rcases o with (((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
          · exact nomatch hso
          all_goals try cases o
          all_goals trivial)).encode x).length) + spkOpQConst ℓ so) ∧
      (∀ x y, A (.inl ⟨o, h⟩) x y →
        ValFitsW w (aEnc ℓ Pt) ((tbl o).get h).raw y ∧
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((SOps).cod o) (adm_noTbl _ (spkCod_adm o so hso)))
          (hraw ▸ y)).length ≤ spkOpCapTight ℓ so)

namespace SpkLiftCtx

set_option quotPrecheck false in set_option hygiene false in
local notation "J_pt" => withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)

/-- Compiled `reSampI` target interface of `ctx`. -/
@[expose, reducible] def J_rs : Iface (atomicSig ℓ Pt) ctx.T' :=
  reSampI (withBaseSmp J_pt) ctx.f

/-- Lift an expression across `ctx` (`reSampC ∘ dropSamplePtC ∘ liftE`). -/
@[expose] def liftReE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr SOps Γ t) : Comp SOps ctx.J_rs Γ t :=
  reSampC ctx.f (dropSamplePtC (liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e)
    (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt e))

/-- Lift a computation across `ctx` (`reSampC ∘ dropSamplePtC ∘ liftC`). -/
@[expose] def liftReC {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp SOps (withAtomicSmp ctx.I₀) Γ t) : Comp SOps ctx.J_rs Γ t :=
  reSampC ctx.f (dropSamplePtC (liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c)
    (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt ctx.hbad c))

/-- Unified `SessOK` predicate specialized to `ctx`. -/
abbrev OK {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop) (c : Comp SOps (withAtomicSmp ctx.I₀) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC c) Q B

theorem liftReC_ret {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr SOps Γ t) : ctx.liftReC (.ret e) = ctx.liftReE e := rfl

theorem liftReC_bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp SOps (withAtomicSmp ctx.I₀) Γ a) (k : Comp SOps (withAtomicSmp ctx.I₀) (a :: Γ) b) :
    ctx.liftReC (.bind c k) = .bind (ctx.liftReC c) (ctx.liftReC k) := rfl

theorem qFree_eq_spkPureOnlyE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr SOps Γ t) (hno : noPtEqE e = true) : qFree ctx.tbl e = spkPureOnlyE e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ iha =>
      obtain ⟨hno_o, ha⟩ := Bool.and_eq_true_iff.mp hno
      have hne : o ≠ .inl (.inl (.inr .ptEq)) := by rintro rfl; exact Bool.noConfusion hno_o
      dsimp only [qFree, spkPureOnlyE]; rw [ctx.tbl_isSome_nonPtEq o hne, iha ha]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih hno
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hno
      dsimp only [qFree, spkPureOnlyE]; rw [ih1 h1, ih2 h2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hno; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      dsimp only [qFree, spkPureOnlyE]; rw [ih1 h1, ih2 h2, ih3 h3]

theorem qFree_of_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr SOps Γ t) (hno : noPtEqE e = true) (hpure : spkPureOnlyE e = true) :
    qFree ctx.tbl e = true := (ctx.qFree_eq_spkPureOnlyE e hno).trans hpure

private theorem liftRe_congr_aux {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp SOps J_pt Γ t} (heq : c₁ = c₂)
    (h₁ : noSamp (J := J_pt) isSamplePt c₁ = true) (h₂ : noSamp (J := J_pt) isSamplePt c₂ = true) :
    reSampC ctx.f (dropSamplePtC (J := J_pt) c₁ h₁) =
    reSampC ctx.f (dropSamplePtC (J := J_pt) c₂ h₂) := by subst heq; rfl

private theorem liftReE_congr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr SOps Γ t) {c₂ : Comp SOps J_pt Γ t}
    (heq : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e = c₂) :
    ctx.liftReE e = reSampC ctx.f (dropSamplePtC (J := J_pt)
      c₂ (heq ▸ noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt e)) :=
  ctx.liftRe_congr_aux heq _ _

private theorem liftReC_congr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp SOps (withAtomicSmp ctx.I₀) Γ t) {c₂ : Comp SOps J_pt Γ t}
    (heq : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c = c₂) :
    ctx.liftReC c = reSampC ctx.f (dropSamplePtC (J := J_pt)
      c₂ (heq ▸ noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt ctx.hbad c)) :=
  ctx.liftRe_congr_aux heq _ _

theorem liftReE_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr SOps Γ t) (hq : qFree ctx.tbl e = true) : ctx.liftReE e = .ret e :=
  ctx.liftReE_congr e (liftE_of_qFree_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e hq)

theorem liftReE_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr SOps Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ctx.liftReE (e.renameM ξ) = (ctx.liftReE e).renameM ξ :=
  (ctx.liftReE_congr (e.renameM ξ) (liftE_renameM_eq (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl e ξ)).trans
    ((congrArg (reSampC ctx.f) (dropSamplePtC_renameM_eq (J := J_pt)
      _ (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt e) ξ _)).trans
      (reSampC_renameM_eq ctx.f _ ξ))

theorem liftReC_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp SOps (withAtomicSmp ctx.I₀) Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ctx.liftReC (c.renameM ξ) = (ctx.liftReC c).renameM ξ :=
  (ctx.liftReC_congr (c.renameM ξ) (liftC_renameM_eq (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c ξ)).trans
    ((congrArg (reSampC ctx.f) (dropSamplePtC_renameM_eq (J := J_pt)
      _ (noSamp_liftC_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt ctx.hbad c) ξ _)).trans
      (reSampC_renameM_eq ctx.f _ ξ))

theorem liftReC_ite_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr SOps Γ .bool) (c d : Comp SOps (withAtomicSmp ctx.I₀) Γ t)
    (hq : qFree ctx.tbl b = true) : ctx.liftReC (.ite b c d) = .ite b (ctx.liftReC c) (ctx.liftReC d) :=
  ctx.liftReC_congr (.ite b c d) (ite_true_eq hq _ _)

theorem liftReC_caseOpt_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr SOps Γ (.opt a)) (n : Comp SOps (withAtomicSmp ctx.I₀) Γ t)
    (s : Comp SOps (withAtomicSmp ctx.I₀) (a :: Γ) t) (hq : qFree ctx.tbl e = true) :
    ctx.liftReC (.caseOpt e n s) = .caseOpt e (ctx.liftReC n) (ctx.liftReC s) :=
  ctx.liftReC_congr (.caseOpt e n s) (ite_true_eq hq _ _)

theorem liftReC_caseSum_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr SOps Γ (.sum a b)) (l : Comp SOps (withAtomicSmp ctx.I₀) (a :: Γ) t)
    (r : Comp SOps (withAtomicSmp ctx.I₀) (b :: Γ) t) (hq : qFree ctx.tbl e = true) :
    ctx.liftReC (.caseSum e l r) = .caseSum e (ctx.liftReC l) (ctx.liftReC r) :=
  ctx.liftReC_congr (.caseSum e l r) (ite_true_eq hq _ _)

theorem liftReC_iter_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (N : ℕ) (e : Expr SOps Γ t) (body : Comp SOps (withAtomicSmp ctx.I₀) (t :: Γ) t)
    (hq : qFree ctx.tbl e = true) : ctx.liftReC (.iter N e body) = .iter N e (ctx.liftReC body) :=
  ctx.liftReC_congr (.iter N e body) (ite_true_eq hq _ _)

theorem liftReC_findM_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (N : ℕ) (l : Expr SOps Γ (.list a)) (body : Comp SOps (withAtomicSmp ctx.I₀) (a :: Γ) .bool)
    (hq : qFree ctx.tbl l = true) : ctx.liftReC (.findM N l body) = .findM N l (ctx.liftReC body) :=
  ctx.liftReC_congr (.findM N l body) (ite_true_eq hq _ _)

theorem liftReC_anyM_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (N : ℕ) (l : Expr SOps Γ (.list a)) (body : Comp SOps (withAtomicSmp ctx.I₀) (a :: Γ) .bool)
    (hq : qFree ctx.tbl l = true) : ctx.liftReC (.anyM N l body) = .anyM N l (ctx.liftReC body) :=
  ctx.liftReC_congr (.anyM N l body) (ite_true_eq hq _ _)

theorem liftReC_foldM_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (N : ℕ) (l : Expr SOps Γ (.list a)) (z : Expr SOps Γ u)
    (fn : Comp SOps (withAtomicSmp ctx.I₀) (a :: u :: Γ) u)
    (hql : qFree ctx.tbl l = true) (hqz : qFree ctx.tbl z = true) :
    ctx.liftReC (.foldM N l z fn) = .foldM N l z (ctx.liftReC fn) :=
  (ctx.liftReC_congr (.foldM N l z fn)
    (c₂ := .foldM N l z (liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl fn))
    (by dsimp only [liftC]; rw [hql, hqz]; rfl)).trans rfl

/-- Compositional `SessOK` for `ctx.liftReE (.letE a b)`. -/
theorem ok_letE {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr SOps Γ a) (eb : Expr SOps (a :: Γ) u)
    {Qa : Env Γ → a.denote → Prop} {Qu : Env Γ → u.denote → Prop} {Ba Bb : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba)
    (hb : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (.ret eb)
      (fun ρ' y => Qu (envTl ρ') y) Bb) :
    ctx.OK P (.ret (.letE ea eb)) Qu (Ba + Bb) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.letE ea eb)) Qu (Ba + Bb)
  by_cases hq : qFree ctx.tbl (.letE ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
    rw [ctx.liftReE_of_qFree (.letE ea eb) hq]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) Qa Ba := by
      simpa only [OK, liftReC_ret, ctx.liftReE_of_qFree ea hqa] using ha
    have hb' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
        (.ret eb) (fun ρ' y => Qu (envTl ρ') y) Bb := by
      simpa only [OK, liftReC_ret, ctx.liftReE_of_qFree eb hqb] using hb
    have hstep := fun ρ (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ) =>
      let hfa := ha'.fits ρ hp hρ
      (⟨hfa, exprFitsW_val w (aEnc ℓ Pt) ea ρ hρ hfa,
        ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp])⟩ :
        exprFitsW w (aEnc ℓ Pt) ea ρ ∧ ValFitsW w (aEnc ℓ Pt) a (ea.eval ρ) ∧ Qa ρ (ea.eval ρ))
    exact SessOK.ret ctx.A ctx.W
      (fun ρ hp hρ => let ⟨hfa, hva, hqa_v⟩ := hstep ρ hp hρ; ⟨hfa, hb'.fits (.cons (ea.eval ρ) ρ) ⟨hp, hqa_v⟩ ⟨hva, hρ⟩⟩)
      (fun ρ hp hρ => let ⟨_, hva, hqa_v⟩ := hstep ρ hp hρ; hb'.post (.cons (ea.eval ρ) ρ) ⟨hp, hqa_v⟩ ⟨hva, hρ⟩ (eb.eval (.cons (ea.eval ρ) ρ)) (by simp [wireEval, gsupp]))
      (fun ρ hp hρ => let ⟨_, hva, hqa_v⟩ := hstep ρ hp hρ; Nat.add_le_add (ha'.dyn ρ hp hρ) (hb'.dyn (.cons (ea.eval ρ) ρ) ⟨hp, hqa_v⟩ ⟨hva, hρ⟩))
  · simp only [Bool.not_eq_true] at hq
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.letE ea eb) =
        .bind (liftE _ _ _ _ ea) (liftE _ _ _ _ eb) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    have hle : ctx.liftReE (.letE ea eb) = .bind (ctx.liftReE ea) (ctx.liftReE eb) := ctx.liftReE_congr _ hl
    rw [hle]; exact SessOK.bind ha hb

/-- Compositional `SessOK` for `ctx.liftReE (.pair ea eb)`. -/
theorem ok_pairE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr SOps Γ a) (eb : Expr SOps Γ b)
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Ba Bb : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba) (hb : ctx.OK P (.ret eb) Qb Bb) :
    ctx.OK P (.ret (.pair ea eb)) (fun ρ p => Qa ρ p.1 ∧ Qb ρ p.2) (Ba + Bb) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.pair ea eb)) _ (Ba + Bb)
  by_cases hq : qFree ctx.tbl (.pair ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
    rw [ctx.liftReE_of_qFree (.pair ea eb) hq]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) Qa Ba := by
      simpa only [OK, liftReC_ret, ctx.liftReE_of_qFree ea hqa] using ha
    have hb' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret eb) Qb Bb := by
      simpa only [OK, liftReC_ret, ctx.liftReE_of_qFree eb hqb] using hb
    exact SessOK.ret ctx.A ctx.W (fun ρ hp hρ => ⟨ha'.fits ρ hp hρ, hb'.fits ρ hp hρ⟩)
      (fun ρ hp hρ => ⟨ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp]), hb'.post ρ hp hρ (eb.eval ρ) (by simp [wireEval, gsupp])⟩)
      (fun ρ hp hρ => Nat.add_le_add (ha'.dyn ρ hp hρ) (hb'.dyn ρ hp hρ))
  · simp only [Bool.not_eq_true] at hq
    let ξ_wk : ∀ ⦃u⦄, Var Γ u → Var (a :: Γ) u := fun ⦃_⦄ v => .succ v
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.pair ea eb) =
        .bind (liftE _ _ _ _ ea) (.bind ((liftE _ _ _ _ eb).renameM ξ_wk) (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl
    have hno_eb_wk : noSamp (J := J_pt) isSamplePt
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl eb).renameM ξ_wk) = true :=
      (noSamp_renameM_eq (J := J_pt) isSamplePt _ ξ_wk).trans
        (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt eb)
    have h1 : ctx.liftReE (.pair ea eb) = .bind (ctx.liftReE ea) (.bind (reSampC ctx.f
        (dropSamplePtC (J := J_pt) ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl eb).renameM ξ_wk) hno_eb_wk))
        (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := ctx.liftReE_congr (.pair ea eb) hl
    have hwk : reSampC ctx.f (dropSamplePtC (J := J_pt)
        ((liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl eb).renameM ξ_wk) hno_eb_wk) =
        (ctx.liftReE eb).renameM ξ_wk :=
      (congrArg (reSampC ctx.f) (dropSamplePtC_renameM_eq (J := J_pt)
        _ (noSamp_liftE_local (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl isSamplePt eb) ξ_wk hno_eb_wk)).trans
        (reSampC_renameM_eq ctx.f _ ξ_wk)
    rw [h1, hwk]
    refine (SessOK.bind ha (SessOK.bind
      (SessOK.renameM (Q' := fun ρ' y => Qb (envTl ρ') y) ξ_wk hb fun ρ' ⟨hp, _⟩ hρ' => by
        rcases ρ' with _ | ⟨_, ρ⟩; exact ⟨ρ, hp, hρ'.2, (fun _ _ => rfl), fun _ h => h⟩)
      (SessOK.ret ctx.A ctx.W (e := .pair (.var (.succ .zero)) (.var .zero)) (B := 0)
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ'' ⟨⟨_, hqa⟩, hqb⟩ _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hqa, hqb⟩)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Compositional `SessOK` for `ctx.liftReE (.some ea)`. -/
theorem ok_someE {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr SOps Γ a) {Qa : Env Γ → a.denote → Prop} {Ba : ℕ}
    (ha : ctx.OK P (.ret ea) Qa Ba) :
    ctx.OK P (.ret (.some ea)) (fun ρ opt => ∃ v, opt = some v ∧ Qa ρ v) Ba := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.some ea)) _ Ba
  by_cases hq : qFree ctx.tbl (.some ea) = true
  · rw [ctx.liftReE_of_qFree (.some ea) hq]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) Qa Ba := by
      simpa only [OK, liftReC_ret, ctx.liftReE_of_qFree ea hq] using ha
    exact SessOK.ret ctx.A ctx.W (fun ρ hp hρ => ha'.fits ρ hp hρ)
      (fun ρ hp hρ => ⟨ea.eval ρ, rfl, ha'.post ρ hp hρ (ea.eval ρ) (by simp [wireEval, gsupp])⟩)
      (fun ρ hp hρ => ha'.dyn ρ hp hρ)
  · simp only [Bool.not_eq_true] at hq
    have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.some ea) =
        .bind (liftE _ _ _ _ ea) (.ret (.some (.var .zero))) := by
      dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
    have hle : ctx.liftReE (.some ea) = .bind (ctx.liftReE ea) (.ret (.some (.var .zero))) := ctx.liftReE_congr _ hl
    rw [hle]
    exact (SessOK.bind ha (SessOK.ret ctx.A ctx.W (e := .some (.var .zero)) (B := 0)
      (fun _ _ _ => trivial) (fun ρ' ⟨_, hqa⟩ _ => by cases ρ'; exact ⟨_, rfl, hqa⟩)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem postE_ret_ok {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (A : AnsPred I) (W : SiteD O I) {raw cod dom : Ty S} {Γ : List (Ty S)}
    {PPrev : Env (dom :: Γ) → Prop} (Q : Env Γ → cod.denote → Prop)
    (e : Expr O (raw :: dom :: Γ) cod) (hraw : raw = cod) (he : e = hraw ▸ .var .zero) :
    SessOK w enc A W (fun ρ'' => PPrev (envTl ρ'') ∧ Q (envTl (envTl ρ'')) (hraw ▸ envHd ρ''))
      (.ret e) (fun ρ'' z => Q (envTl (envTl ρ'')) z) 0 := by
  cases hraw; subst he
  exact SessOK.ret A W (fun _ _ _ => trivial)
    (fun ρ'' ⟨_, hq⟩ _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hq) (fun _ _ _ => le_rfl)

private theorem dite_true_eq {α : Sort _} {b : Bool} (hb : b = true)
    (t : (b = true) → α) (f : ¬(b = true) → α) : (if h : b = true then t h else f h) = t hb := by
  subst hb; rfl

private theorem dite_false_eq {α : Sort _} {b : Bool} (hb : b = false)
    (t : (b = true) → α) (f : ¬(b = true) → α) :
    (if h : b = true then t h else f h) = f (by rw [hb]; exact Bool.noConfusion) := by
  subst hb; rfl

/-- Compositional `SessOK` for any tabled non-`.ptEq` operator node `ctx.liftReE (.op o ea)`. -/
theorem ok_op {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (o : (SOps).Op) (so : SessOp) (hne : o ≠ .inl (.inl (.inr .ptEq)))
    (hso : spkSessOpOf o = some so) (ea : Expr SOps Γ ((SOps).dom o))
    {Qa : Env Γ → ((SOps).dom o).denote → Prop} {Q : Env Γ → ((SOps).cod o).denote → Prop}
    {Ba Bq : ℕ} (ha : ctx.OK P (.ret ea) Qa Ba)
    (hBq : ∀ ρ x, P ρ → Qa ρ x → spkOpDomSlope so * (1 + (sessOpTagBits so).length +
      ((((SOps).dom o).bitCodec (by
        rcases o with (((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
        · exact nomatch hso
        all_goals try cases o
        all_goals trivial)).encode x).length) + spkOpQConst ℓ so ≤ Bq)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((SOps).cod o) (adm_noTbl _ (spkCod_adm o so hso))) y).length ≤
        spkOpCapTight ℓ so → Q ρ y) :
    ctx.OK P (.ret (.op o ea)) Q (Ba + Bq) := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE (.op o ea)) Q (Ba + Bq)
  have hisSome : (ctx.tbl o).isSome = true := by rw [ctx.tbl_isSome_nonPtEq o hne, hso]; rfl
  obtain ⟨hraw, hpost, hwq, hans⟩ := ctx.op_query_ok o so hne hso hisSome
  have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.op o ea) =
      .bind (liftE _ _ _ _ ea) (.bind (.query (I := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
        (Sum.inl ⟨o, hisSome⟩) (.var .zero)) (.ret (((ctx.tbl o).get hisSome).postE _))) := by
    dsimp only [liftE]; simp only [hisSome, ↓reduceDIte]
  have hle : ctx.liftReE (.op o ea) =
      .bind (ctx.liftReE ea) (.bind (.query (I := ctx.J_rs) (Sum.inl ⟨o, hisSome⟩) (.var .zero))
        (.ret (((ctx.tbl o).get hisSome).postE _))) := ctx.liftReE_congr (.op o ea) hl
  rw [hle]
  refine SessOK.bind (Bk := Bq) ha ?_
  have hq_step : SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (.query (I := ctx.J_rs) (Sum.inl ⟨o, hisSome⟩) (.var .zero))
      (fun ρ' y => Q (envTl ρ') (hraw ▸ y)) (0 + Bq) :=
    SessOK.query (w := w) (enc := aEnc ℓ Pt) (I := ctx.J_rs) (A := ctx.A) (W := ctx.W)
      (Q := fun ρ' y => Q (envTl ρ') (hraw ▸ y)) (Be := 0) (Bq := Bq)
      (Sum.inl ⟨o, hisSome⟩) (.var .zero)
      (fun ρ' ⟨hp, hqa⟩ _ => by rcases ρ' with _ | ⟨x, ρ⟩; exact ⟨trivial, le_rfl, (hwq x).trans (hBq ρ x hp hqa)⟩)
      (fun ρ' ⟨hp, hqa⟩ _ y hy => by rcases ρ' with _ | ⟨x, ρ⟩; obtain ⟨hvy, hly⟩ := hans x y hy; exact ⟨hvy, hQ ρ x (hraw ▸ y) hp hqa hly⟩)
  exact (SessOK.bind (Qb := fun ρ' z => Q (envTl ρ') z) hq_step
    (postE_ret_ok (w := w) (enc := aEnc ℓ Pt) (PPrev := fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      ctx.A ctx.W Q (((ctx.tbl o).get hisSome).postE _) hraw (hpost _))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem ok_draw_nonPt {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (s' : UniformSamplerTag AtomicBaseUnif) {t : Ty (atomicSig ℓ Pt)}
    (hdom : ctx.J_rs.smp.sDom s' = .unit) (ht : ctx.J_rs.smp.sTy s' = t)
    {c : Comp SOps (withAtomicSmp ctx.I₀) Γ t}
    (hle : ctx.liftReC c = ht ▸ .sample (I := ctx.J_rs) s' (hdom ▸ .unit))
    (hfit : ∀ y : t.denote, ValFitsW w (aEnc ℓ Pt) t y) :
    ctx.OK P c (fun _ _ => True) 6 := by
  subst ht; change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC c) (fun _ _ => True) 6; rw [hle]
  exact (SessOK.sample (w := w) (enc := aEnc ℓ Pt) (I := ctx.J_rs) (A := ctx.A) (W := ctx.W)
      (Γ := Γ) (P := P) (Q := fun _ _ => True) (Be := 0) (Bs := 6) s' (hdom ▸ .unit)
      (fun _ _ _ => ⟨by cases hdom; trivial, by cases hdom; exact le_rfl, ctx.ws_le s' _⟩)
      (fun _ _ _ y _ => ⟨hfit y, trivial⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `SessOK` for uniform `BitVec 256` draw (`atomicDraw256`, cost `≤ 6`). -/
theorem ok_draw256 {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    ctx.OK P (.sample (UniformSamplerTag.base AtomicUnifBase.bv256) .unit) (fun _ _ => True) 6 :=
  ctx.ok_draw_nonPt (.base .bv256) (t := BV256) rfl rfl
    (ctx.liftReC_congr (.sample (Γ := Γ) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit)
      (c₂ := .sample (I := J_pt) (Γ := Γ) (.base .bv256) .unit)
      (by dsimp only [liftC]; exact (dite_false_eq (ctx.stbl_nonPt (.base .bv256) rfl) _ _).trans rfl))
    fun y => by
      let y0 : BitVec 256 := y; change Fits w (BitCodec.encode y0).length; rw [encode_bitVec_length]
      exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) ctx.hw64)

/-- `SessOK` for uniform `BitVec 512` draw (`atomicDraw512`, cost `≤ 6`). -/
theorem ok_draw512 {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    ctx.OK P (.sample (UniformSamplerTag.base AtomicUnifBase.bv512) .unit) (fun _ _ => True) 6 :=
  ctx.ok_draw_nonPt (.base .bv512) (t := BV512) rfl rfl
    (ctx.liftReC_congr (.sample (Γ := Γ) (UniformSamplerTag.base AtomicUnifBase.bv512) .unit)
      (c₂ := .sample (I := J_pt) (Γ := Γ) (.base .bv512) .unit)
      (by dsimp only [liftC]; exact (dite_false_eq (ctx.stbl_nonPt (.base .bv512) rfl) _ _).trans rfl))
    fun y => by
      let y0 : BitVec 512 := y; change Fits w (BitCodec.encode y0).length; rw [encode_bitVec_length]
      exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) ctx.hw64)

/-- `SessOK` for uniform `Bool` draw (`.sample .bool .unit`, cost `≤ 6`). -/
theorem ok_drawBool {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    ctx.OK P (.sample UniformSamplerTag.bool .unit) (fun _ _ => True) 6 :=
  ctx.ok_draw_nonPt .bool rfl rfl
    (ctx.liftReC_congr (.sample (Γ := Γ) UniformSamplerTag.bool .unit)
      (c₂ := .sample (I := J_pt) (Γ := Γ) .bool .unit)
      (by dsimp only [liftC]; exact (dite_false_eq (ctx.stbl_nonPt .bool rfl) _ _).trans rfl))
    fun _ => trivial

/-- `SessOK` for uniform `Pt` draw (`.sample (.base .pt) .unit`, cost `≤ 524288`). -/
theorem ok_samplePt {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    ctx.OK P (.sample (UniformSamplerTag.base AtomicUnifBase.pt) .unit) (fun _ _ => True) 524288 := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P
    (ctx.liftReC (.sample (UniformSamplerTag.base AtomicUnifBase.pt) .unit)) (fun _ _ => True) 524288
  have hst : (ctx.stbl (UniformSamplerTag.base AtomicUnifBase.pt)).isSome = true :=
    ctx.hbad (UniformSamplerTag.base AtomicUnifBase.pt) rfl
  obtain ⟨hwq, hans⟩ := ctx.samplePt_ok hst
  have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.sample (Γ := Γ) (UniformSamplerTag.base AtomicUnifBase.pt) .unit) =
      .query (I := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) (Γ := Γ)
        (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, hst⟩)) .unit := by
    dsimp only [liftC]; exact (dite_true_eq hst _ _).trans rfl
  have hle : ctx.liftReC (.sample (UniformSamplerTag.base AtomicUnifBase.pt) .unit) =
      .query (I := ctx.J_rs) (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, hst⟩)) .unit :=
    ctx.liftReC_congr _ hl
  rw [hle]
  exact (SessOK.query (w := w) (enc := aEnc ℓ Pt) (I := ctx.J_rs) (A := ctx.A) (W := ctx.W)
      (Γ := Γ) (P := P) (Q := fun _ _ => True) (Be := 0) (Bq := 524288)
      (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, hst⟩)) .unit
      (fun _ _ _ => ⟨trivial, le_rfl, hwq⟩) (fun _ _ _ y hy => ⟨hans y hy, trivial⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Context-renaming transfer for `ctx.OK`. -/
theorem ok_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {cm : Comp SOps (withAtomicSmp ctx.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : ctx.OK P cm Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    ctx.OK P' (cm.renameM ξ) Q' B := by
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P' (ctx.liftReC (cm.renameM ξ)) Q' B
  rw [ctx.liftReC_renameM cm ξ]; exact SessOK.renameM ξ h hpull

/-- 1-argument `wk1Comp` transfer for `ctx.OK`: lifts any `ctx.OK` on `[a]` to `a :: Γ`. -/
theorem ok_wk1Comp {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : a.denote → Prop} {P' : Env (a :: Γ) → Prop} (cm : Comp SOps (withAtomicSmp ctx.I₀) [a] b)
    {Q : a.denote → b.denote → Prop} {Q' : Env (a :: Γ) → b.denote → Prop} {B : ℕ}
    (h : ctx.OK (fun ρ₀ => P (ρ₀.get .zero)) cm (fun ρ₀ y => Q (ρ₀.get .zero) y) B)
    (hP : ∀ ρ', P' ρ' → P (envHd ρ')) (hQ : ∀ ρ' y, P' ρ' → Q (envHd ρ') y → Q' ρ' y) :
    ctx.OK P' (wk1Comp (Γ := Γ) cm) Q' B := by
  rw [wk1Comp_eq_renameM]
  exact ctx.ok_renameM _ h fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hP (.cons x ρ) hp', ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => by rcases v with _ | w; rfl; exact nomatch w), fun y hy => hQ (.cons x ρ) y hp' hy⟩

end SpkLiftCtx

private theorem flatTimeConst_dom_le_512 {ℓ : ℕ} {Pt : Type} (so : SessOp)
    (hflat : spqrOpFlat (match so with | .spqr o => o | _ => .spqrChainNextKey) = true) :
    flatTimeConst (sessDomTy ℓ Pt so) [] ≤ 512 := by
  rcases so with o | o | o | _ | _ | o | _ <;> try cases o
  all_goals
    dsimp only [sessDomTy, ReductionDsl.AtomicSymOp.dom, ReductionDsl.AtomicGroupOp.dom,
      ReductionDsl.AtomicSpqrKemOp.dom, flatTimeConst]; decide

private theorem ndesTD_cod_le_spkOpQConst {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw192 : w ≤ 192) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (SOps).Op) (so : SessOp) (hso : spkSessOpOf o = some so) (ftc : ℕ) (hftc : ftc ≤ 32768) :
    20 + ftc + spkOpCapTight ℓ so + 4 +
      ndesTD (sLayPt ℓ Pt ((SOps).cod o) (adm_noTbl _ (spkCod_adm o so hso))) w (spkOpCapTight ℓ so) + 18 ≤
      spkOpQConst ℓ so := by
  rcases o with (((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
  · exact nomatch hso
  all_goals injection hso with h'; subst h'
  all_goals try cases o
  all_goals
    dsimp only [atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicFsOps,
      ReductionDsl.atomicPtEncOps, ReductionDsl.atomicSymOps, ReductionDsl.atomicGroupOps,
      ReductionDsl.atomicPtDecOps, ReductionDsl.atomicCurveCheckOps, ReductionDsl.atomicSpqrKemOps,
      Ops.sum, Sum.elim, ReductionDsl.AtomicSymOp.cod, ReductionDsl.AtomicGroupOp.cod,
      ReductionDsl.AtomicSpqrKemOp.cod, PK, PtT, ReductionDsl.BV128, BV256, B, ReductionDsl.PlainT,
      U32, ReductionDsl.U64, ReductionDsl.spqrParamsT, ReductionDsl.spqrPrevEntryT,
      ReductionDsl.spqrDirT, ReductionDsl.spqrEpochLinkT, ReductionDsl.spqrChainT,
      spkOpCapTight, spkOpQConst, ndesTD, layK, sLayPt, aFramePt, Option.getD,
      Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size]
    omega

private theorem sessDomSer_time_bits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (pre : List Bool) (so : SessOp) (ho : sessOpFlat so = true) (x : (sessDomTy ℓ Pt so).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre so ho).bits x =
      pre ++ BitCodec.encode (⟨so, sessDomIn ℓ Pt so x⟩ : SessPrimQuery ℓ Pt) ∧
    ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre so ho).bits x).length =
      pre.length + (sessOpTagBits so).length +
        (((sessDomTy ℓ Pt so).bitCodec (sessDom_noTbl so)).encode x).length ∧
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre so ho).time x ≤
      48 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre so ho).bits x).length +
        flatTimeConst (sessDomTy ℓ Pt so) [] := by
  refine ⟨sessDomSer_bits w regQ_ge13 pre so ho x, ?_,
    prefixedFlatSer_time_le regQ_ge13 (pre ++ sessOpTagBits so) (sessDomTy ℓ Pt so) (sessDom_tyFlat so ho) x⟩
  dsimp only [sessDomSer]
  rw [prefixedFlatSer_bits, List.length_append, List.length_append]

private theorem mkSpkOpQueryTime {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw192 : w ≤ 192) {I : Iface (atomicSig ℓ Pt) (unifSpec + T)} (Bw : WireBij T I)
    (o : (SOps).Op) (so : SessOp) (hso : spkSessOpOf o = some so)
    (g : I.Tag) (hcodEq : I.cod g = (SOps).cod o) (hcodNT : (I.cod g).NoTbl)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) []) (x : (I.dom g).denote) (domLen ftc : ℕ)
    (hftc : ftc ≤ 32768) (hblen : (S0.bits x).length ≤ domLen)
    (ht : 2 * S0.time x ≤ (spkOpDomSlope so - 1) * (S0.bits x).length + ftc)
    (hqlen : (BitCodec.encode (Bw.toQ g x)).length = (S0.bits x).length)
    (hslope : 1 ≤ spkOpDomSlope so) :
    (mkCapTagEntry Bw w hw0 (g := g) (spkOpCapTight ℓ so) S0 hcodNT).2.2.2 x + 6 ≤
      spkOpDomSlope so * domLen + spkOpQConst ℓ so := by
  have hc := ndesTD_cod_le_spkOpQConst (ℓ := ℓ) hw192 (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) o so hso ftc hftc
  have hcodB : ndesTD (sLayPt ℓ Pt (I.cod g) hcodNT) w (spkOpCapTight ℓ so) =
      ndesTD (sLayPt ℓ Pt ((SOps).cod o) (adm_noTbl _ (spkCod_adm o so hso))) w (spkOpCapTight ℓ so) := by
    revert hcodNT; rw [hcodEq]; intro _; rfl
  have hmul : spkOpDomSlope so * (S0.bits x).length ≤ spkOpDomSlope so * domLen := Nat.mul_le_mul_left _ hblen
  have hsplit : (spkOpDomSlope so - 1) * (S0.bits x).length + (S0.bits x).length = spkOpDomSlope so * (S0.bits x).length := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hslope]
  dsimp only [mkCapTagEntry] at ⊢; rw [hcodB]; omega

theorem samplePtDomSer_props {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (pfx : List Bool) :
    (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx).bits () =
      pfx ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt) ∧
    ((samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx).bits ()).length =
      pfx.length + (sessOpTagBits .samplePt).length ∧
    (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx).time () ≤
      48 * ((samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx).bits ()).length := by
  obtain ⟨hb, hblen, ht⟩ := sessDomSer_time_bits (ℓ := ℓ) (w := w) (Pt := Pt) pfx .samplePt rfl ()
  have hu : (BitCodec.encode ()).length = 0 := encode_unit_length ()
  refine ⟨hb, ?_, by dsimp only [samplePtDomSer]; exact ht.trans (by dsimp only [flatTimeConst, sessDomTy]; omega)⟩
  change ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx .samplePt rfl).bits ()).length = _
  rw [hblen]; change pfx.length + (sessOpTagBits .samplePt).length + (BitCodec.encode ()).length = _; omega

private theorem spkLiftCtx_samplePt_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + T)} (Bw : WireBij T I)
    (hw0 : 0 < w) (hw192 : w ≤ 192) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (pfx : List Bool) (hpfx : pfx.length ≤ 1) (g : I.Tag) (hcod : I.cod g = PtT)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) []) (x : (I.dom g).denote) {wq : ℕ} {A : Pt → Prop}
    (hW : wq = (mkCapTagEntry Bw w hw0 (g := g) 2048 S0 (by rw [hcod]; trivial)).2.2.2 x + 6)
    (hSbits : S0.bits x = pfx ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt))
    (hSblen : (S0.bits x).length = pfx.length + (sessOpTagBits .samplePt).length)
    (hStime : S0.time x ≤ 48 * (S0.bits x).length)
    (hB : BitCodec.encode (Bw.toQ g x) = pfx ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt))
    (hA : ∀ y : Pt, A y → (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt PtT trivial) y).length ≤ 2048) :
    wq ≤ 524288 ∧ ∀ y : Pt, A y → ValFitsW w (aEnc ℓ Pt) PtT y := by
  have htag : (sessOpTagBits .samplePt).length ≤ 10 := by
    change (BitCodec.encode (6 : Nat)).length ≤ 10
    have := encode_nat_length_le 6; have : bits 6 = 3 := by decide
    omega
  have hK : ∀ hNT : (I.cod g).NoTbl, layK (sLayPt ℓ Pt (I.cod g) hNT) = 147 := fun hNT => by
    clear hW; generalize I.cod g = tc at hcod hNT; subst hcod; rfl
  have hqlen := congrArg List.length (hB.trans hSbits.symm)
  refine ⟨by rw [hW]; dsimp only [mkCapTagEntry, ndesTD]; rw [hK _]; omega,
    fun y hy => valFitsW_of_layNoNatTag (sLayPt ℓ Pt PtT trivial) rfl y
      (fits_mono ((hA y hy).trans (by omega)) hCapFit)⟩

set_option quotPrecheck false in set_option hygiene false in
local notation "STbl" => sessTbl ℓ Pt emb C K Dh encPt encT decT lam
set_option quotPrecheck false in set_option hygiene false in
local notation "SIf" => withBaseSmp (withOpQ I₀ Emb STbl stbl)

private theorem spkLiftCtx_op_query_ok_all {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ι₀ ι₁ : Type} {T₀ : OracleSpec ι₀} {T₁ : OracleSpec ι₁}
    [BitCodec T₁.Domain] {I₀ : Iface (atomicSig ℓ Pt) T₀} {Emb : TEmbed T₀ (unifSpec + T₁)}
    {emb : TEmbed (sessPrimSpec ℓ Pt) (unifSpec + T₁)}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {stbl : SampQTbl I₀ (unifSpec + T₁)} (Bw : WireBij T₁ SIf)
    (hw0 : 0 < w) (hw192 : w ≤ 192) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (pfx : List Bool) (hpfx : pfx.length ≤ 1)
    {f : SampFn SIf} {A : AnsPred (reSampI SIf f)} {W : SiteD SOps (reSampI SIf f)}
    (hEmb : ∀ (q : SessPrimQuery ℓ Pt) (y : T₁.Domain), emb.emb q = .inr y → BitCodec.encode y = pfx ++ BitCodec.encode q)
    (hWQ : ∀ g x, W.q (.inl g) x = (sessPrimOpQEntry Bw w hw0 pfx (spkOpCapTight ℓ) g).2.2.2 x + 6)
    (hA : ∀ (o : (SOps).Op) (so : SessOp) (hso : spkSessOpOf o = some so)
      (h : (STbl o).isSome = true) (hraw : ((STbl o).get h).raw = (SOps).cod o) x y,
      A (.inl ⟨o, h⟩) x y →
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((SOps).cod o) (adm_noTbl _ (spkCod_adm o so hso))) (hraw ▸ y)).length ≤ spkOpCapTight ℓ so)
    (o : (SOps).Op) (so : SessOp) (hso : spkSessOpOf o = some so) (h : (STbl o).isSome = true) :
    ∃ hraw' : ((STbl o).get h).raw = (SOps).cod o,
      (∀ Γ, ((STbl o).get h).postE Γ = hraw' ▸ .var .zero) ∧
      (∀ x, W.q (.inl ⟨o, h⟩) x ≤ spkOpDomSlope so * (1 + (sessOpTagBits so).length +
        ((((SOps).dom o).bitCodec (by
          rcases o with (((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
          · exact nomatch hso
          all_goals try cases o
          all_goals trivial)).encode x).length) + spkOpQConst ℓ so) ∧
      (∀ x y, A (.inl ⟨o, h⟩) x y →
        ValFitsW w (aEnc ℓ Pt) ((STbl o).get h).raw y ∧
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((SOps).cod o) (adm_noTbl _ (spkCod_adm o so hso)))
          (hraw' ▸ y)).length ≤ spkOpCapTight ℓ so) := by
  have hcapLe : spkOpCapTight ℓ so ≤ 64 * ℓ + 2 ^ 26 := (spkOpCapTight_le_outer ℓ so).trans (by omega)
  have hFlat : ∀ (o' : (SOps).Op) (so' : SessOp) (hso' : spkSessOpOf o' = some so')
      (h' : (STbl o').isSome = true) (hf : sessOpFlat so' = true) (hdomNT : ((SOps).dom o').NoTbl)
      (hraw : ((STbl o').get h').raw = (SOps).cod o')
      (S0 : NSerI w (aEnc ℓ Pt) regQ ((SOps).dom o') []) (x : ((SOps).dom o').denote)
      (x' : (sessDomTy ℓ Pt so').denote),
      W.q (.inl ⟨o', h'⟩) x = (mkCapTagEntry Bw w hw0 (g := .inl ⟨o', h'⟩) (spkOpCapTight ℓ so') S0
        (by change ((STbl o').get h').raw.NoTbl; rw [hraw]; exact adm_noTbl _ (spkCod_adm o' so' hso'))).2.2.2 x + 6 →
      (((sessDomTy ℓ Pt so').bitCodec (sessDom_noTbl so')).encode x').length = ((((SOps).dom o').bitCodec hdomNT).encode x).length →
      (S0.bits x).length = ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx so' hf).bits x').length →
      S0.time x = (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx so' hf).time x' →
      BitCodec.encode (Bw.toQ (.inl ⟨o', h'⟩) x) = S0.bits x →
      W.q (.inl ⟨o', h'⟩) x ≤ spkOpDomSlope so' * (1 + (sessOpTagBits so').length +
        ((((SOps).dom o').bitCodec hdomNT).encode x).length) + spkOpQConst ℓ so' := by
    intro o' so' hso' h' hf hdomNT hraw S0 x x' hwx hdomEq hSbits hStime hbq
    rw [hwx]
    have hslope : spkOpDomSlope so' = 97 := by
      rcases so' with _ | _ | o'' | _ | _ | _ | _ <;> try rfl
      cases o'' <;> first | exact Bool.noConfusion hf | rfl
    obtain ⟨_, hblen, ht⟩ := sessDomSer_time_bits (ℓ := ℓ) (w := w) (Pt := Pt) pfx so' hf x'
    have hftc0 := flatTimeConst_dom_le_512 (ℓ := ℓ) (Pt := Pt) so' (by cases so' <;> exact hf)
    exact mkSpkOpQueryTime hw0 hw192 Bw o' so' hso' (.inl ⟨o', h'⟩) hraw
      (by change ((STbl o').get h').raw.NoTbl; rw [hraw]; exact adm_noTbl _ (spkCod_adm o' so' hso'))
      S0 x _ (2 * flatTimeConst (sessDomTy ℓ Pt so') []) (by omega)
      (by rw [hSbits, hblen, hdomEq]; omega) (by rw [hStime, hSbits, hslope]; omega) (congrArg List.length hbq) (by omega)
  have hAns : ∀ (o' : (SOps).Op) (so' : SessOp) (hso' : spkSessOpOf o' = some so')
      (h' : (STbl o').isSome = true) (hraw : ((STbl o').get h').raw = (SOps).cod o')
      (hno : layNoNatTag (sLayPt ℓ Pt ((SOps).cod o') (adm_noTbl _ (spkCod_adm o' so' hso'))) = true)
      (hc : spkOpCapTight ℓ so' ≤ 64 * ℓ + 2 ^ 26) x y, A (.inl ⟨o', h'⟩) x y →
      ValFitsW w (aEnc ℓ Pt) ((STbl o').get h').raw y ∧
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((SOps).cod o') (adm_noTbl _ (spkCod_adm o' so' hso')))
        (hraw ▸ y)).length ≤ spkOpCapTight ℓ so' := by
    intro o' so' hso' h' hraw hno hc x y hy
    have hly := hA o' so' hso' h' hraw x y hy
    have hv := valFitsW_of_layNoNatTag _ hno (hraw ▸ y) (fits_mono (hly.trans hc) hCapFit)
    have hvCast : ∀ {r₁ r₂ : Ty (atomicSig ℓ Pt)} (heq : r₁ = r₂) (z : r₁.denote),
        ValFitsW w (aEnc ℓ Pt) r₂ (heq ▸ z) → ValFitsW w (aEnc ℓ Pt) r₁ z := fun heq _ hz => by subst heq; exact hz
    exact ⟨hvCast hraw y hv, hly⟩
  rcases o with (((_ | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o
  · exact nomatch hso
  · injection hso with h'; subst h'
    exact ⟨rfl, fun _ => rfl, fun x => hFlat _ _ rfl h rfl trivial rfl _ x x (hWQ _ x) rfl rfl rfl
      ((hEmb _ _ (Bw.enc_eq (.inl ⟨_, h⟩) x)).trans (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx x).symm),
      hAns _ _ rfl h rfl rfl hcapLe⟩
  · injection hso with h'; subst h'
    exact ⟨rfl, fun _ => rfl, fun x => hFlat _ _ rfl h rfl (by cases o <;> trivial) rfl _ x x (hWQ _ x)
      (by cases o <;> rfl) (by cases o <;> rfl) (by cases o <;> rfl)
      ((hEmb _ _ (Bw.enc_eq (.inl ⟨_, h⟩) x)).trans (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o x).symm),
      hAns _ _ rfl h rfl ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)) hcapLe⟩
  · injection hso with h'; subst h'
    exact ⟨rfl, fun _ => rfl, fun x => hFlat _ _ rfl h rfl (by cases o <;> trivial) rfl _ x x (hWQ _ x)
      (by cases o <;> rfl) (by cases o <;> rfl) (by cases o <;> rfl)
      ((hEmb _ _ (Bw.enc_eq (.inl ⟨_, h⟩) x)).trans (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o x).symm),
      hAns _ _ rfl h rfl ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)) hcapLe⟩
  · injection hso with h'; subst h'
    exact ⟨rfl, fun _ => rfl, fun x => hFlat _ _ rfl h rfl trivial rfl _ x x (hWQ _ x) rfl rfl rfl
      ((hEmb _ _ (Bw.enc_eq (.inl ⟨_, h⟩) x)).trans (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx x).symm),
      hAns _ _ rfl h rfl rfl hcapLe⟩
  · injection hso with h'; subst h'
    exact ⟨rfl, fun _ => rfl, fun x => hFlat _ _ rfl h rfl trivial rfl _ x x (hWQ _ x) rfl rfl rfl
      ((hEmb _ _ (Bw.enc_eq (.inl ⟨_, h⟩) x)).trans (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx .decEncCheck x).symm),
      hAns _ _ rfl h rfl rfl hcapLe⟩
  · injection hso with h'; subst h'
    exact ⟨rfl, fun _ => rfl, fun x => hFlat _ _ rfl h rfl trivial rfl _ x x (hWQ _ x) rfl rfl rfl
      ((hEmb _ _ (Bw.enc_eq (.inl ⟨_, h⟩) x)).trans (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx .checkRatchetKeyOnCurve x).symm),
      hAns _ _ rfl h rfl rfl hcapLe⟩
  · injection hso with h'; subst h'
    refine ⟨rfl, fun _ => rfl, fun x => ?_, hAns _ _ rfl h rfl ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl)) hcapLe⟩
    by_cases hf : spqrOpFlat o = true
    · exact hFlat (.inr o) (.spqr o) rfl h hf (by cases o <;> trivial) rfl
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o hf) x x
        (by rw [hWQ]; dsimp only [sessPrimOpQEntry]; simp only [hf, ↓reduceDIte])
        (by cases o <;> first | exact Bool.noConfusion hf | rfl)
        (by cases o <;> first | exact Bool.noConfusion hf | rfl)
        (by cases o <;> first | exact Bool.noConfusion hf | rfl)
        ((hEmb _ _ (Bw.enc_eq (.inl ⟨_, h⟩) x)).trans (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx o hf x).symm)
    · have ho : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl hf
      subst ho
      have hwx : W.q (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x =
          (mkCapTagEntry Bw w hw0 (g := .inl ⟨.inr .spqrChainAddEpoch, h⟩)
            (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch))
            (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx) (by trivial)).2.2.2 x + 6 := by
        rw [hWQ]; dsimp only [sessPrimOpQEntry]
        simp only [show spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
      rw [hwx]
      have ht := spqrChainAddEpochDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx x
      have hb := spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pfx x
      have hbq := (hEmb _ _ (Bw.enc_eq (.inl ⟨_, h⟩) x)).trans hb.symm
      let x' : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote := x
      exact mkSpkOpQueryTime (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        hw0 hw192 Bw (.inr .spqrChainAddEpoch) (.spqr .spqrChainAddEpoch) rfl (.inl ⟨.inr .spqrChainAddEpoch, h⟩)
        rfl (by trivial) _ x _ 32768 le_rfl
        (by rw [hb, List.length_append]
            change pfx.length + (BitCodec.encode (SessOp.spqr .spqrChainAddEpoch) ++ BitCodec.encode (sessDomIn ℓ Pt (.spqr .spqrChainAddEpoch) x')).length ≤ _
            rw [List.length_append, ← sessDom_bitCodec (.spqr .spqrChainAddEpoch) (sessDom_noTbl (.spqr .spqrChainAddEpoch)) x']
            change pfx.length + ((sessOpTagBits (.spqr .spqrChainAddEpoch)).length +
              ((((SOps).dom (.inr .spqrChainAddEpoch)).bitCodec (by trivial)).encode x).length) ≤ _; omega)
        (by dsimp only [spkOpDomSlope]; omega) (congrArg List.length hbq) (by decide)

section ConcreteLiftCtx
variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- Concrete `SpkLiftCtx` for `coinOnlyIface ℓ Pt` (`epoch0Red`, `uniformStartRed`). -/
@[expose] noncomputable def spkCoinLiftCtx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam :=
  let hw0 := pos_of_ramWordWindow hWin
  let Bw := sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam
  { I₀ := coinOnlyIface ℓ Pt, Emb := coinEmb (sessPrimSpec ℓ Pt)
    tbl := sessTblC ℓ Pt C K Dh encPt encT decT lam, stbl := ptStblC ℓ Pt
    hbad := by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
    stbl_nonPt := by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
    f := CoinF w hw0, A := CoinAnsT, W := (CoinDKT hWin.1).W
    hw64 := hWin.1, hw192 := hWin.2, hPt768 := hPt768, hCapFit := hCapFit
    tbl_isSome_nonPtEq := by rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) _ <;> rfl
    wf_le_nonPtEq := fun _ _ _ => le_rfl, ws_le := fun _ _ => le_rfl
    samplePt_ok := fun hs => by
      obtain ⟨hb, hbl, ht⟩ := samplePtDomSer_props (ℓ := ℓ) (w := w) (Pt := Pt) []
      exact spkLiftCtx_samplePt_ok Bw hw0 hWin.2 hCapFit [] (by decide) (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []) () rfl hb hbl ht rfl (fun _ hy => hy)
    op_query_ok := fun o so _ hso h => by
      exact spkLiftCtx_op_query_ok_all Bw hw0 hWin.2 hCapFit [] (by decide)
        (f := CoinF w hw0) (A := CoinAnsT) (W := (CoinDKT hWin.1).W)
        (fun _ _ hq => by injection hq with h'; subst h'; rfl)
        (fun g _ => by
          rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h'⟩
          · exact nomatch h'
          all_goals first | rfl | (cases o <;> rfl))
        (fun o' so' hso' h' _ _ _ hy => by
          rcases o' with (((_ | (⟨⟩ | o')) | o') | (⟨⟩ | (_ | _))) | o'
          · exact nomatch hso'
          all_goals injection hso' with h''; subst h''; exact hy)
        o so hso h }

/-- Concrete `SpkLiftCtx` for `extractPtPrfBaseIface ℓ Pt` (`spkLeakRed`). -/
@[expose] noncomputable def spkPtPrfLiftCtx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam :=
  let hw0 := pos_of_ramWordWindow hWin
  let Bw := sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface (extractPtPrfBaseWireBij ℓ Pt)
  { I₀ := PtIface, Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)
    tbl := sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam, stbl := ptStbl ℓ Pt (PtPrfG Pt) PtIface
    hbad := by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
    stbl_nonPt := by rintro (_ | _ | (_ | _ | _ | _)) h <;> first | exact Bool.noConfusion h | rfl
    f := BaseF w hw0, A := BaseAnsT, W := (BaseDKT hWin.1).W
    hw64 := hWin.1, hw192 := hWin.2, hPt768 := hPt768, hCapFit := hCapFit
    tbl_isSome_nonPtEq := by rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) _ <;> rfl
    wf_le_nonPtEq := fun _ _ _ => le_rfl, ws_le := fun _ _ => le_rfl
    samplePt_ok := fun hs => by
      obtain ⟨hb, hbl, ht⟩ := samplePtDomSer_props (ℓ := ℓ) (w := w) (Pt := Pt) [false]
      exact spkLiftCtx_samplePt_ok Bw hw0 hWin.2 hCapFit [false] (by decide) (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) () rfl hb hbl ht rfl (fun _ hy => hy)
    op_query_ok := fun o so _ hso h => by
      exact spkLiftCtx_op_query_ok_all Bw hw0 hWin.2 hCapFit [false] (by decide)
        (f := BaseF w hw0) (A := BaseAnsT) (W := (BaseDKT hWin.1).W)
        (fun _ _ hq => by injection hq with h'; subst h'; rfl)
        (fun g _ => by
          rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h'⟩
          · exact nomatch h'
          all_goals first | rfl | (cases o <;> rfl))
        (fun o' so' hso' h' _ _ _ hy => by
          rcases o' with (((_ | (⟨⟩ | o')) | o') | (⟨⟩ | (_ | _))) | o'
          · exact nomatch hso'
          all_goals injection hso' with h''; subst h''; exact hy)
        o so hso h }

end ConcreteLiftCtx

/-- `SessOK` for the `PtPrfG Pt` challenger query `.query () ea` under `spkPtPrfLiftCtx`. -/
theorem spkPtPrfLiftCtx_ok_ptPrfQuery {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (ea : Expr SOps Γ PtT) {Ba : ℕ}
    (ha : (spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).OK
      P (.ret ea) (fun _ _ => True) Ba) :
    (spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).OK
      P (.query () ea) (fun _ _ => True) (Ba + 2 ^ 26) := by
  let ctx := spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  let hw0 := pos_of_ramWordWindow hWin
  have hw192 := hWin.2
  let Bw := sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface (extractPtPrfBaseWireBij ℓ Pt)
  have hwq : ∀ x : Pt, ctx.W.q (Sum.inr (Sum.inr ())) x ≤ 2 ^ 26 := fun x => by
    change (mkCapTagEntry Bw w hw0 (g := Sum.inr (Sum.inr ())) (2 ^ 17)
        (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]) trivial).2.2.2 x + 6 ≤ 2 ^ 26
    have ht := prefixedFlatSer_time_le (w := w) (S := atomicSig ℓ Pt) regQ_ge13 [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl x
    have hblen : ((extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).bits x).length ≤ 769 := by
      rw [extractPtPrfChalSer_bits, List.length_append, List.length_cons, List.length_nil]; have := hPt768 x; omega
    have hqlen : (BitCodec.encode (Bw.toQ (Sum.inr (Sum.inr ())) x)).length ≤ 769 := by
      change (true :: BitCodec.encode x).length ≤ 769; rw [List.length_cons]; have := hPt768 x; omega
    have hK : layK (sLayPt ℓ Pt ((sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam PtIface).cod
        (Sum.inr (Sum.inr ()))) trivial) = 147 := rfl
    have hftc : flatTimeConst (PtT (ℓ := ℓ) (Pt := Pt)) [] ≤ 512 := flatTimeConst_dom_le_512 (ℓ := ℓ) (Pt := Pt) .ptEnc rfl
    dsimp only [mkCapTagEntry, extractPtPrfChalSer, ndesTD] at ht hblen ⊢; rw [hK]; omega
  have hans : ∀ (x : Pt) (y : BitVec 256), ctx.A (Sum.inr (Sum.inr ())) x y → ValFitsW w (aEnc ℓ Pt) BV256 y :=
    fun _ y _ => by
      change Fits w (BitCodec.encode y).length; rw [encode_bitVec_length]
      exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReC (.query () ea)) (fun _ _ => True) (Ba + 2 ^ 26)
  by_cases hq : qFree ctx.tbl ea = true
  · have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.query () ea) =
        .query (I := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl) (Sum.inr (Sum.inr ())) ea :=
      ite_true_eq hq _ _
    have hle : ctx.liftReC (.query () ea) = .query (I := ctx.J_rs) (Sum.inr (Sum.inr ())) ea := ctx.liftReC_congr _ hl
    rw [hle]
    have ha' : SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (.ret ea) (fun _ _ => True) Ba := by
      simpa only [ctx, SpkLiftCtx.OK, SpkLiftCtx.liftReC_ret,
        (spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam).liftReE_of_qFree ea hq] using ha
    exact SessOK.query (I := ctx.J_rs) (Sum.inr (Sum.inr ())) ea
      (fun ρ hp hρ => ⟨ha'.fits ρ hp hρ, ha'.dyn ρ hp hρ, hwq (ea.eval ρ)⟩) (fun _ _ _ y hy => ⟨hans _ y hy, trivial⟩)
  · simp only [Bool.not_eq_true] at hq
    have hl : liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.query () ea) =
        .bind (liftE _ _ _ _ ea) (.query (I := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
          (Sum.inr (Sum.inr ())) (.var .zero)) := ite_false_eq hq _ _
    have hle : ctx.liftReC (.query () ea) =
        .bind (ctx.liftReE ea) (.query (I := ctx.J_rs) (Sum.inr (Sum.inr ())) (.var .zero)) := ctx.liftReC_congr _ hl
    rw [hle]
    exact (SessOK.bind ha
      (SessOK.query (I := ctx.J_rs) (Be := 0) (Bq := 2 ^ 26) (Sum.inr (Sum.inr ())) (.var .zero)
        (fun ρ' _ _ => by cases ρ'; exact ⟨trivial, le_rfl, hwq _⟩)
        (fun ρ' _ _ y hy => by cases ρ'; exact ⟨hans _ y hy, trivial⟩))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

end SpkLiftCtxSection

end Computational.Proofs.WordRAM.Session.SpkSessOKLib
