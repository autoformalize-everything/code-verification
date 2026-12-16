/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsIterSum  -- proof-setup: allow-public-import CompXBSum appears in public runtime projection
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import FsInstAdv1SimRW appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import fsCompileCodeInst and sessionClassesAbs appear in public theorem signatures
import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import fsLSaltRedAtomic appears in public lSalt phase signatures
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import GsuppFiniteAll appears in public saltPadA_gsuppFinite signature
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsReSamp
public import Computational.Proofs.WordRAM.Session.FsSim1Inst  -- proof-setup: allow-public-import fsDelta appears in lSalt_step_runtime
public import Computational.Proofs.WordRAM.Session.FsSimSlotBase  -- proof-setup: allow-public-import SlotRespOK appears in lSalt_step_runtime
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
public import Computational.Proofs.WordRAM.Session.FsSimBase  -- proof-setup: allow-public-import fsSaltPadA appears in public lSalt phase signatures
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimPubXStep
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
public import Computational.Proofs.WordRAM.Session.NatFieldsFit  -- proof-setup: allow-public-import natFieldsFit appears in public lSalt_step_ok signature
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Data.Nat.Log

/-!
# Concrete 1-Stage Word-RAM Simulation for `lSaltRed` (`Session/FsSimLSaltInst`, SESS-FS-3)

**Not trusted.** Proves leaf `#32` (`SESS-FS-3`) phase node/cost/runtime bounds and
`lSalt_step_runtime` under `RAMMacros.none` and `std3` axioms.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.AEAD.Costed (lctTy saltRedIface saltWireOps saltWireSig slotAdTy wireTagTy)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart dummyKey)
open CryptoGames.Ratchet.LibsignalInst.Costed (chalOptTy chalPairTy decKE encKE eqADE eqBoolE eqCE
  eqChalSomeE eqSaltE isSomeE lSaltDecC lSaltEncC lSaltFinishC lSaltInitC lSaltRedProg orE
  querySaltPrfC saltOfE saltRedStTy sampleSaltBoolC sampleSaltIdealC slotReplyTy)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes idsOf vecU8)
open CryptoVerification.E2E.RAM (SaltPrfG SessPrimArgs SlotG advDflt advWire fsQ gameOf
  sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort AtomicSymOp B BV128 BV256 Comp
  CostedReduction Env Expr IdKey Iface Ops PK PlainT PtT Sig Ty U32 U64 U8 UniformSamplerTag Var
  atomicFsOps atomicPureOps atomicSig bits derivedMsgKeysT fig8PubAdT liftRen lpubT salt32OfV
  saltPrfTargetIface signalParsedT slotAdOfV slotAdT slotAdV slotOtccaCodec wireSaltCtOfV
  wireSaltCtT wireSaltCtV wireSignalHdrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (compCostBoundUB compCostBound_le_UB
  exprCostBoundUB exprWkTop1_size lHeaderExpr_size lSaltQC lSaltQueryMacro_cost_le lSaltSC
  lSaltSampMacro_cost_le saltOfSlotAdExpr_size signalEncodeSerOnlyExpr_size swOpCU
  swOpMacro_cost_le swOpMacro_size_le)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsLSaltRedAtomic
  lSaltMacroBundle swBaseTy swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compCostBound compWkTop1 compilePureComp
  compilePureExpr compilePureRed exprCostBound mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr clampedProtoSignalCodec
  eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr
  exprWkTop1 fitPlainExpr idKeyLitExpr lHeaderExpr lIdsExpr opPtEncPk opPure opSym optBytesEqExpr
  optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleU64Comp signalEncodeSerOnlyExpr
  toLEBytes8_length)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQ OpQTbl RestQ SampQTbl TEmbed guardQ
  inlRed liftC liftC_cost_le_add liftE liftE_cost_le_add liftRed ovC ovE ovG postC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl noStbl ptEncTbl symTbl)
open Computational.Proofs.SpecLemmas.Reductions.Primitives.PRF.CostedTables (prfIface)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_some_len encode_prod_len
  encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl_bnd compSz loopBase_extR')
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC asmExtRC concreteCompMapCfmCode
  concreteCompMapCfmCode_R)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length encode_pk_length)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extR)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl saltPrfCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst prefixedFlatSer_time_le
  regQ_ge13 saltPrfChalSer saltPrfChalSer_bits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl exprFitsW_renameM exprWork_renameM)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCompileCodeInst fsDst fsFB fsHB fsOtherTD
  fsOtherTS fsOtherXMax fsSlotAnsCap fsSlotCC saltPrfQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_R fsEMF fsOpB
  lSaltRedR_ops sumInl_extR)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum NatCodecHolesRBSum
  compXBSum_sampleIdealBlocksC envRen lSaltRed_gen_sum_session sampleIdealBlocksC
  sampleIdealBlocksC_gsupp_len)
open Computational.Proofs.WordRAM.Session.FsLiftCost (cleanC liftC_compilePureComp_cost_le5 loopFreeE
  ovE_le_nine_mul_size postC_fsTbl)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn saltPrfTargetIfaceR saltPrfWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (compNodes_inlR compNodes_reSampC'
  desFin_oneStage desInit_oneStage encode_vec8_length fsCovPrimAns_dflt fsCovPrimAns_simAdv fsDelta
  gsuppFiniteAll_of_padA hmax_fs_fits liftE_of_qFree serFin_oneStage serInit_oneStage slotClass_unpack)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (bindSumBound compXBSum_bind_of_finite
  sessOK_ite_max sessOK_wk1 sessOK_wkTop1 wkTop1Ren)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
  (tightENP tightEN tightCN exprNodes_renameM' compNodes_liftC_le_tightCN tightCN_reSampC
   tightENP_renameM tightCN_renameM)
open Computational.Proofs.WordRAM.Session.FsSim2Base (compQFit_inlR_isLeft
  compXBSum_le_dynX_of_fsOpB cost_inlR_liftC_reSampC fsCovPrimCode_aes256CbcDec_le
  fsCovPrimCode_aes256CbcEnc_le fsCovPrimCode_ptEnc_le fsCovPrimCode_signalMsgEncode_le
  fsCovPrimCode_signalMsgVerifyMac_le fsSiteD)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsCovPrimAns fsEMF_extOKOn_false fsSaltPadA
  padDomCodec padPairCodec saltPrf_ans_layEnc)
open Computational.Proofs.WordRAM.Session.FsSimLWireBase (desStep_slot qFree_renameM_eq
  serStep_slot_inl serStep_slot_inr valFitsW_slotQenc)
open Computational.Proofs.WordRAM.Session.FsSimPubXStep (advDflt_congr_heq)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstAdv1SimRW)
open Computational.Proofs.WordRAM.Session.FsWireSurj (saltPrfWireBij slotAdOfV_slotAdV wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48 sessSendMaxSlot sessionClassesAbs slotQueryFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_pbytes_length dynX_bind_le)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)

namespace Computational.Proofs.WordRAM.Session.FsSimLSaltInst

/-! ## §1. `SaltPrfG` Code Tables, `tightCN` Frame Bounds, & Lifted Phase Costs -/

section SaltCodeAndCosts

abbrev saltE (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) : ExtCode (atomicFsOps ℓ Pt C encT) :=
  fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)

abbrev saltPadI (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :=
  fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)

abbrev saltEC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n : ℕ) :
    ExtCodeC (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) :=
  asmExtCodeC (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0)
    (saltPrfQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode

private abbrev saltSiteD (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n : ℕ) :
    SiteD (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) :=
  fsSiteD (w := w) (saltEC ℓ Pt C encT w hw0 n)

private abbrev saltOpX (ℓ : ℕ) (Pt : Type) (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) :
    (o : (atomicFsOps ℓ Pt C encT).Op) → ((atomicFsOps ℓ Pt C encT).dom o).denote → ℕ :=
  Computational.Proofs.WordRAM.Session.FsSim2Ops.fsSiteOpX ℓ Pt C encT w

theorem fsEMF_extR7 {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) :
    ExtR 7 (saltE ℓ Pt C encT w) := by
  have hbndParse := atomicSignalMsgParseTbl_bnd (ℓ := ℓ) (Pt := Pt) w hw64 (le_rfl : w ≤ w)
    (compSz ℓ Pt w) (fun _ => le_rfl) (fun _ => le_rfl)
  exact sumInl_extR (withInlineE_extR _ _ (loopBase_extR' ℓ Pt)
    (TblBnd.orElse (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl)
      (hbndParse.mono (fun _ _ => le_rfl) le_rfl (by norm_num) (fun _ => Nat.zero_le _))) le_rfl)

theorem saltEC_extRC7 {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    ExtRC 7 (saltEC ℓ Pt C encT w hw0 n) :=
  asmExtRC (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0) (saltPrfQC ℓ Pt C encT w hw0 n)
    concreteCompMapCfmCode (by omega) (fsAdvSampCode_R ℓ Pt C encT SaltPrfG hw0 (by omega))
    ⟨by rintro ((_ | ⟨_, hs⟩ | _) | _) <;> first | exact nomatch hs | exact (by decide : 1 + 2 ≤ 7)⟩
    (concreteCompMapCfmCode_R le_rfl)

private theorem saltPrfQC_XQ_chal_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (x : BitVec 256) :
    (saltPrfQC ℓ Pt C encT w hw0 n).XQ (.inl (.inr (.inr ()))) x ≤ 2 ^ 19 := by
  have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 [true] (BV256 (ℓ := ℓ) (Pt := Pt)) rfl x
  have hbits : ((saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).bits x).length = 257 := by
    rw [saltPrfChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] x, List.length_append, List.length_singleton]
    have hs : (BitCodec.encode ((saltPrfWireBij ℓ Pt).toQ () x : SaltPrfG.Domain)).length = 256 := encode_vec8_length _
    omega
  have hfc : flatTimeConst (BV256 (ℓ := ℓ) (Pt := Pt)) [] ≤ 256 := Nat.le_of_ble_eq_true rfl
  change 2 * (5 + (saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).time x + 5) +
      (((saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).bits x).length + 2048) + 4 + (66 * 2048 + 2 ^ 16) + 12 ≤ 2 ^ 19
  change (saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).time x ≤
    48 * ((saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).bits x).length + flatTimeConst (BV256 (ℓ := ℓ) (Pt := Pt)) [] at ht
  omega

theorem saltPadA_gsuppFinite {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (hPtL : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey) :
    GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) :=
  gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h) (fun _ => ⟨saltPrfCod_adm, 2048, fun _ _ h => h⟩) (fun _ _ _ h => h)

private theorem saltPrf_encode_range_len (y : (BitVec 256 × BitVec 128) × BitVec 256) :
    (BitCodec.encode y).length = 640 := by
  rw [encode_prod_len, encode_prod_len, encode_bitVec_length, encode_bitVec_length, encode_bitVec_length]

theorem lSalt_hChal {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    ∀ (g₀ : (saltPrfTargetIfaceR ℓ Pt w hw0).Tag) x',
      ∀ y : SaltPrfG.Range ((saltPrfWireSurjR ℓ Pt w hw0).toQ g₀ x'),
        fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x'
          ((saltPrfWireSurjR ℓ Pt w hw0).ansBack g₀ x' y) := by
  intro g₀ x' y; cases g₀
  have hlay := saltPrf_ans_layEnc (ℓ := ℓ) (Pt := Pt) () x' ((saltPrfWireBij ℓ Pt).ansBack () x' y)
  rw [(saltPrfWireBij ℓ Pt).fwd_back () x' y] at hlay; dsimp only [fsSaltPadA] at hlay ⊢; erw [hlay]
  change (BitCodec.encode y).length ≤ 2048; rw [saltPrf_encode_range_len]; decide

theorem lSalt_hdflt {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {ℓ w n : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let I_pad := saltPadI ℓ Pt C encT w hw0
    ∀ g' x', g'.isLeft = true →
      fsSaltPadA ℓ Pt C encT w hw0 n g' x'
        (I_pad.dec g' x' (advDflt ℓ Pt SaltPrfG (I_pad.enc g' x'))) := by
  intro I_pad g' x' hQ
  rcases g' with (o | ⟨_, hs⟩ | g₀) | _
  · exact fsCovPrimAns_dflt o x'
  · exact nomatch hs
  · cases g₀; let hI := saltPrfWireSurjR ℓ Pt w hw0
    rw [advDflt_congr_heq ℓ Pt SaltPrfG ((fsPadSurj ℓ Pt C encT SaltPrfG _ hI).enc_eq _ x') _ _
      ((fsPadSurj ℓ Pt C encT SaltPrfG _ hI).dec_heq _ x')]
    exact lSalt_hChal (n := n) hw0 C encT () x' default
  · exact nomatch hQ

/-! ### `tightEN` / `tightCN` `O(|c|)` node upper bounds for `layInit`, `layStep`, `layFin` -/

private theorem fsTbl_postE_nodes_salt {Pt : Type} {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey)
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : (fsTblAdv ℓ Pt C encT SaltPrfG o).isSome = true) (Γ : List (Ty (atomicSig ℓ Pt))) :
    exprNodes (((fsTblAdv ℓ Pt C encT SaltPrfG o).get h).postE Γ) ≤ 4 := by
  rcases o with _ | o | o
  · exact nomatch h
  · cases o; unfold OpQ.postE; rw [exprNodes_renameM']
    dsimp only [fsTblAdv, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, Option.map, Option.get, Expr.inlOps, Expr.inrOps, exprNodes]; omega
  · cases o <;> (unfold OpQ.postE; rw [exprNodes_renameM']; dsimp only [fsTblAdv, fsTbl, OpQTbl.sum, OpQTbl.none', symTbl, Option.map, Option.get, Expr.inlOps, Expr.inrOps, exprNodes]; omega)

private theorem tightENP_pkLit {Pt : Type} {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    tightENP (fsTblAdv ℓ Pt C encT SaltPrfG) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) = (true, 3, 5) := rfl

private theorem tightENP_idKeyLit {Pt : Type} {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    tightENP (fsTblAdv ℓ Pt C encT SaltPrfG) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) = (true, 3, 5) := rfl

theorem lSalt_init_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    compNodes (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf))).init ≤ 200 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed]; rw [compNodes_inlR]
  refine (compNodes_liftC_le_tightCN _ _ _ (fsTbl_postE_nodes_salt C encT) _).trans ?_
  dsimp only [reSampC, fsLSaltRedAtomic, compilePureRed, lSaltRedProg, lSaltInitC, sampleSaltBoolC,
    lSaltMacroBundle, compilePureComp, compilePureExpr, compWkTop1, Comp.renameM, Expr.renameM, Expr.v0, tightCN, tightEN, tightENP]
  simp only [Bool.and_self, ↓reduceIte]; omega

theorem lSalt_finish_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    compNodes (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf))).finish ≤ 200 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed]; rw [compNodes_inlR]
  refine (compNodes_liftC_le_tightCN _ _ _ (fsTbl_postE_nodes_salt C encT) _).trans ?_
  dsimp only [reSampC, fsLSaltRedAtomic, compilePureRed, lSaltRedProg, lSaltFinishC, eqBoolE,
    lSaltMacroBundle, compilePureComp, compilePureExpr, Expr.v0, Expr.v1, tightCN, tightEN, tightENP]
  simp only [Bool.and_self, ↓reduceIte]; omega

theorem lSalt_handle_nodes {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    compNodes (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf))).handle ≤ 4000 := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, reSampR, inlRed]; rw [compNodes_inlR]
  refine (compNodes_liftC_le_tightCN _ _ _ (fsTbl_postE_nodes_salt C encT) _).trans ?_; rw [tightCN_reSampC]
  have hId : tightCN (fsTblAdv ℓ Pt C encT SaltPrfG) (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)) ≤ 600 := by
    dsimp only [sampleIdealComp, sampleU64Comp, lHeaderExpr, signalEncodeSerOnlyExpr, saltOfSlotAdExpr, exprWkTop1, opPure, opPtEncPk, opSym]
    simp only [tightCN, tightEN, tightENP_renameM, tightENP_pkLit, tightENP_idKeyLit, tightENP]
    dsimp only [fsTblAdv, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, Option.map, Option.isSome, Bool.not, Bool.and]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hKE : (tightENP (fsTblAdv ℓ Pt C encT SaltPrfG) (aeadKEncExpr ℓ Pt C encT idOf)).1 = false ∧ (tightENP (fsTblAdv ℓ Pt C encT SaltPrfG) (aeadKEncExpr ℓ Pt C encT idOf)).2.2 ≤ 400 := by
    dsimp only [aeadKEncExpr, saltOfSlotAdExpr, opPure, opPtEncPk, opSym]; simp only [tightENP_pkLit, tightENP_idKeyLit, tightENP]
    dsimp only [fsTblAdv, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, Option.map, Option.isSome, Bool.not, Bool.and]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, by omega⟩
  have hKD : (tightENP (fsTblAdv ℓ Pt C encT SaltPrfG) (aeadKDecExpr ℓ Pt C encT idOf)).1 = false ∧ (tightENP (fsTblAdv ℓ Pt C encT SaltPrfG) (aeadKDecExpr ℓ Pt C encT idOf)).2.2 ≤ 500 := by
    dsimp only [aeadKDecExpr, eqWireSignalHdrExpr, lHeaderExpr, optBytesEqExpr, opPure, opPtEncPk, opSym]; simp only [tightENP_renameM, tightENP_pkLit, tightENP_idKeyLit, tightENP]
    dsimp only [fsTblAdv, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, Option.map, Option.isSome, Bool.not, Bool.and]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, by omega⟩
  have hAd : (tightENP (fsTblAdv ℓ Pt C encT SaltPrfG) (eqSlotAdExpr ℓ Pt C encT (Γ := [.prod slotAdT slotAdT]) (.fst (.var .zero)) (.snd (.var .zero)))).1 = false ∧
      (tightENP (fsTblAdv ℓ Pt C encT SaltPrfG) (eqSlotAdExpr ℓ Pt C encT (Γ := [.prod slotAdT slotAdT]) (.fst (.var .zero)) (.snd (.var .zero)))).2.2 ≤ 300 := by
    dsimp only [eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr, opPure, opPtEncPk]; simp only [tightENP_renameM, tightENP]
    dsimp only [fsTblAdv, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, Option.map, Option.isSome, Bool.not, Bool.and]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, by omega⟩
  have hCt : (tightENP (fsTblAdv ℓ Pt C encT SaltPrfG) (eqWireSaltCtExpr ℓ Pt C encT (Γ := [.prod wireSaltCtT wireSaltCtT]) (.fst (.var .zero)) (.snd (.var .zero)))).1 = true ∧
      (tightENP (fsTblAdv ℓ Pt C encT SaltPrfG) (eqWireSaltCtExpr ℓ Pt C encT (Γ := [.prod wireSaltCtT wireSaltCtT]) (.fst (.var .zero)) (.snd (.var .zero)))).2.1 ≤ 50 ∧
      (tightENP (fsTblAdv ℓ Pt C encT SaltPrfG) (eqWireSaltCtExpr ℓ Pt C encT (Γ := [.prod wireSaltCtT wireSaltCtT]) (.fst (.var .zero)) (.snd (.var .zero)))).2.2 ≤ 100 := by
    dsimp only [eqWireSaltCtExpr, opPure, tightENP, fsTblAdv, fsTbl, OpQTbl.sum, OpQTbl.none', Option.map, Option.isSome, Bool.not, Bool.and]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, by omega, by omega⟩
  let stT : Ty (atomicSig ℓ Pt) := .prod .bool (.opt (.prod slotAdT wireSaltCtT))
  let repT : Ty (atomicSig ℓ Pt) := .sum (.opt wireSaltCtT) (.opt PlainT)
  let Γ_enc : List (Ty (atomicSig ℓ Pt)) := [.prod slotAdT PlainT, stT, (slotOtccaCodec ℓ Pt).Q]
  let Γ_mk : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_enc
  let saltArgE : Expr (atomicFsOps ℓ Pt C encT) Γ_enc BV256 := .letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
  let prfQryA : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_enc derivedMsgKeysT := .bind (.ret saltArgE) (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero)))
  let idealBrA : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_mk (.prod repT stT) :=
    .bind (.bind (.ret (.fst (.var (.succ .zero)))) (compWkTop1 (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
      (.ret (.pair (.inl (.some (.var .zero))) (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero))))))
  let realCtE : Expr (atomicFsOps ℓ Pt C encT) Γ_mk wireSaltCtT := .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))) (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT idOf))
  let realBrA : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_mk (.prod repT stT) :=
    .ret (.pair (.inl (.some realCtE)) (.pair (.fst (.var (.succ (.succ .zero)))) (.some (.pair (.fst (.var (.succ .zero))) realCtE))))
  let encA : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_enc (.prod repT stT) :=
    .ite (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true)) (.ret (.pair (.inl .none) (.var (.succ .zero)))) (.bind prfQryA (.ite (.fst (.var (.succ (.succ .zero)))) idealBrA realBrA))
  let Γ_dec : List (Ty (atomicSig ℓ Pt)) := [.prod slotAdT wireSaltCtT, stT, (slotOtccaCodec ℓ Pt).Q]
  let Δ_ch : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT wireSaltCtT :: Γ_dec
  let eqChA : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool :=
    .caseOpt (.snd (.var (.succ .zero))) (.bool false)
      (.and (.letE (.pair (.fst (.var .zero)) (.fst (.var (.succ .zero)))) (Expr.wkTop1 (Γ := Δ_ch) (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
        (.letE (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero)))) (Expr.wkTop1 (Γ := Δ_ch) (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))))
  let notSaltA : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool :=
    .not (.letE (.pair (.snd (.snd (.var .zero))) (.letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))))
      (Expr.wkTop1 (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
  let guardA : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool := .ite (.ite (.fst (.var (.succ .zero))) (.bool true) eqChA) (.bool true) notSaltA
  let saltArgD : Expr (atomicFsOps ℓ Pt C encT) Γ_dec BV256 := .letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
  let Γ_dmk : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_dec
  let decKE_E : Expr (atomicFsOps ℓ Pt C encT) Γ_dmk (.opt PlainT) := .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))) (Expr.wkTop1 (aeadKDecExpr ℓ Pt C encT idOf))
  let decA : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_dec (.prod repT stT) :=
    .ite guardA (.ret (.pair (.inr .none) (.var (.succ .zero))))
      (.bind (.bind (.ret saltArgD) (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero)))) (.ret (.pair (.inr decKE_E) (.var (.succ (.succ .zero))))))
  change tightCN (fsTblAdv ℓ Pt C encT SaltPrfG) (Comp.caseSum (Γ := [stT, (slotOtccaCodec ℓ Pt).Q]) (.var (.succ .zero)) encA decA) ≤ 4000
  dsimp only [encA, decA, prfQryA, idealBrA, realBrA, realCtE, saltArgE, guardA, eqChA, notSaltA, saltArgD, decKE_E, compWkTop1, Expr.wkTop1]
  simp only [tightCN, tightEN, tightCN_renameM, tightENP_renameM, tightENP]
  rw [hKE.1, hKD.1, hAd.1, hCt.1]
  have h1 := hKE.2; have h2 := hKD.2; have h3 := hAd.2; have h4 := hCt.2.1; have h5 := hCt.2.2
  dsimp only [fsTblAdv, fsTbl] at hId h1 h2 h3 h4 h5
  dsimp only [saltOfSlotAdExpr, eqSaltExpr, opPure, tightENP, fsTblAdv, fsTbl, OpQTbl.sum, OpQTbl.none', Option.map, Option.isSome, Bool.not, Bool.and]
  simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Phase cost bounds (`RL0.init.cost`, `RL0.handle.cost`, `RL0.finish.cost`) -/

private theorem swOpMacro_ovE_salt_le4 {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (o) :
    ovE (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG) C encT)
      (swOpMacro (Pt := Pt) C ℓ encT idOf o) + 3 ≤ 4 * swOpCU o := by
  have hInl : ∀ p : AtomicPureOp, (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG) C encT (.inl p)).isSome = false := fun _ => rfl
  have hPt : (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG) C encT (.inr (.inl .ptEncPk))).isSome = true := rfl
  have hPc : postC (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG) C encT) (.inr (.inl .ptEncPk)) = 1 := rfl
  have hAd : ovE (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG) C encT) (eqSlotAdExpr ℓ Pt C encT (Γ := [.prod slotAdT slotAdT]) (.fst (.var .zero)) (.snd (.var .zero))) ≤ 80 := by
    simp [eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr, opPure, opPtEncPk, ovE, qFree, hInl, hPt, hPc]
  have hHdr : ovE (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG) C encT) (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) ≤ 40 := by
    simp [lHeaderExpr, pkLitExpr, opPure, opPtEncPk, ovE, qFree, hInl, hPt, hPc]
  have hBig : ∀ o', loopFreeE (swOpMacro (Pt := Pt) C ℓ encT idOf o') = true →
      9 * (swOpMacro (Pt := Pt) C ℓ encT idOf o').size + 3 ≤ 4 * swOpCU o' →
      ovE (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG) C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o') + 3 ≤ 4 * swOpCU o' := fun o' hlf hle => by
    have h9 := ovE_le_nine_mul_size (postC_fsTbl C encT (TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG))
      (e := swOpMacro (Pt := Pt) C ℓ encT idOf o') hlf
    omega
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact hBig (.inl .enc) rfl (by have := swOpMacro_size_le (Pt := Pt) C ℓ encT idOf (.inl .enc); dsimp only [swOpCU]; omega)
  · exact hBig (.inl .dec) rfl (by have := swOpMacro_size_le (Pt := Pt) C ℓ encT idOf (.inl .dec); dsimp only [swOpCU]; omega)
  · simp [swOpMacro, saltOfSlotAdExpr, swOpCU, ovE, qFree]
  · exact (Nat.add_le_add_right hAd 3).trans (by dsimp [swOpCU]; omega)
  · simp [swOpMacro, eqPlainExpr, opPure, swOpCU, ovE, qFree, hInl]
  · simp [swOpMacro, eqWireSaltCtExpr, opPure, swOpCU, ovE, qFree, hInl]
  · simp [swOpMacro, eqSaltExpr, opPure, swOpCU, ovE, qFree, hInl]
  · exact hBig (.inr (.inl .enc)) rfl (by have := swOpMacro_size_le (Pt := Pt) C ℓ encT idOf (.inr (.inl .enc)); dsimp only [swOpCU]; omega)
  · exact hBig (.inr (.inl .dec)) rfl (by have := swOpMacro_size_le (Pt := Pt) C ℓ encT idOf (.inr (.inl .dec)); dsimp only [swOpCU]; omega)
  · simp [swOpMacro, saltOfSlotAdExpr, swOpCU, ovE, qFree]
  · exact (Nat.add_le_add_right hAd 3).trans (by dsimp [swOpCU]; omega)
  · simp [swOpMacro, eqPlainExpr, opPure, swOpCU, ovE, qFree, hInl]
  · simp [swOpMacro, eqWireSaltCtExpr, opPure, swOpCU, ovE, qFree, hInl]
  · simp [swOpMacro, eqSaltExpr, opPure, swOpCU, ovE, qFree, hInl]
  · simp [swOpMacro, lIdsExpr, opPure, swOpCU, ovE, qFree, hInl]
  · exact (Nat.add_le_add_right hHdr 3).trans (by dsimp [swOpCU]; omega)
  · simp [swOpMacro, eqWireSignalHdrExpr, optBytesEqExpr, opPure, swOpCU, ovE, qFree, hInl]
  · simp [swOpMacro, fitPlainExpr, opPure, swOpCU, ovE, qFree, hInl]

theorem lSalt_phase_costs {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let RL0 := fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf))
    RL0.init.cost ≤ 500 ∧ RL0.handle.cost ≤ 17500000 ∧ RL0.finish.cost ≤ 250 := by
  have hOp : ∀ o, (liftE (saltPrfTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl (saltPrfTargetIface ℓ Pt))
      ((lSaltMacroBundle (Pt := Pt) C ℓ encT idOf).opMacro o)).cost + 3 ≤ 5 * swOpCU o := fun o => by
    have hc := swOpMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ o
    have hl := liftE_cost_le_add (I := saltPrfTargetIface ℓ Pt) (E := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (tbl := fsTblAdv ℓ Pt C encT SaltPrfG) (stbl := noStbl (saltPrfTargetIface ℓ Pt)) (swOpMacro (Pt := Pt) C ℓ encT idOf o)
    have hov := swOpMacro_ovE_salt_le4 C encT idOf o; dsimp only [lSaltMacroBundle, fsTblAdv] at hl ⊢; omega
  have hSmp : ∀ s, (liftC (saltPrfTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl (saltPrfTargetIface ℓ Pt))
      ((lSaltMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * lSaltSC s := fun s => by
    have hc := lSaltSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
    have hl := liftC_cost_le_add (I := saltPrfTargetIface ℓ Pt) (E := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (tbl := fsTblAdv ℓ Pt C encT SaltPrfG) (stbl := noStbl (saltPrfTargetIface ℓ Pt)) ((lSaltMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
    rcases s with (e | u) | (_ | _ | e)
    · exact nomatch e
    · cases u
      have hov : ovC (fsTblAdv ℓ Pt C encT SaltPrfG) (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)) ≤ 2500 := by
        let pe := TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG
        have hret : ovE (fsTbl ℓ Pt pe C encT)
            (let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT := .var (.succ (.succ .zero))
             let hdr := lHeaderExpr ℓ Pt C encT a
             let ser := .letE (.pair hdr (.var (.succ .zero))) (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
             .pair (.pair ser (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT a)) ≤ 2500 := by
          refine (ovE_le_nine_mul_size (postC_fsTbl C encT pe) rfl).trans ?_
          have hhdr := lHeaderExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT]) (.var (.succ (.succ .zero)))
          have hser := signalEncodeSerOnlyExpr_size C ℓ encT
          have hsalt := saltOfSlotAdExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT]) (.var (.succ (.succ .zero)))
          simp only [Expr.size] at hhdr hsalt; simp only [Expr.size, exprWkTop1_size]; omega
        dsimp only [fsTblAdv, sampleIdealComp, sampleU64Comp]; simp only [ovC, ovG, qFree, opPure, ↓reduceIte, Nat.zero_add]; exact hret
      have hl' := hl.trans (Nat.add_le_add_left hov _); dsimp only [lSaltSC] at hc ⊢; omega
    · change _ ≤ _ + 0 at hl; omega
    · change _ ≤ _ + 0 at hl; omega
    · exact nomatch e
  have hQry : ∀ g, (liftC (saltPrfTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl (saltPrfTargetIface ℓ Pt))
      ((lSaltMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)).cost + 2 ≤ 5 * lSaltQC g := fun g => by
    have hc := lSaltQueryMacro_cost_le (Pt := Pt) C ℓ encT idOf g
    have hl := liftC_cost_le_add (I := saltPrfTargetIface ℓ Pt) (E := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (tbl := fsTblAdv ℓ Pt C encT SaltPrfG) (stbl := noStbl (saltPrfTargetIface ℓ Pt)) ((lSaltMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)
    cases g; change _ ≤ _ + 0 at hl; omega
  have h5 : ∀ {Γ t} (c : Comp _ _ Γ t) (hc : cleanC c = true),
      (liftC (saltPrfTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl (saltPrfTargetIface ℓ Pt))
        (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) c)).cost ≤ 5 * compCostBound swOpCU lSaltSC lSaltQC c := fun c hc =>
    liftC_compilePureComp_cost_le5 _ _ _ _ _ _ (swOpMacro_cost_le C ℓ encT idOf hℓ) hOp hSmp hQry hc
  intro RL0
  refine ⟨?_, ?_, ?_⟩
  · refine (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le ((h5 _ rfl).trans ?_)
    dsimp only [lSaltRedProg, lSaltInitC, sampleSaltBoolC, saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps, saltRedIface, Iface.withSamp, Expr.v0, compCostBound, exprCostBound, lSaltSC]; omega
  · refine (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le ((h5 _ rfl).trans ?_)
    refine (Nat.mul_le_mul_left 5 ((compCostBound_le_UB _ _ _ _).trans ?_)).trans (by decide : 5 * 3500000 ≤ 17500000)
    dsimp only [lSaltRedProg, lSaltEncC, lSaltDecC, sampleSaltIdealC, querySaltPrfC, isSomeE, saltOfE, encKE, decKE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE,
      saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps, saltRedIface, Iface.withSamp, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, compCostBoundUB, exprCostBoundUB, swOpCU, lSaltSC, lSaltQC]; omega
  · refine (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le ((h5 _ rfl).trans ?_)
    refine (Nat.mul_le_mul_left 5 ((compCostBound_le_UB _ _ _ _).trans ?_)).trans (by decide : 5 * 50 ≤ 250)
    dsimp only [lSaltRedProg, lSaltFinishC, eqBoolE, saltWireOps, Ops.sum, CryptoGames.OTCCA.Costed.otccaOps, Expr.v0, Expr.v1, compCostBoundUB, exprCostBoundUB]; omega

end SaltCodeAndCosts

/-! ## §2. Pure Op Bounds on `saltOpX` & `saltLiftE` / `saltLiftC` `SessOK` Combinators -/

section PureOpsAndLiftComb

@[expose] def SlotAdBound {ℓ : ℕ} {Pt : Type} (cap : ℕ)
    (a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  9 * a.2.2.2.1.length + 1 ≤ cap ∧
  (∀ ad ∈ a.2.2.2.2.2, 9 * ad.length + 1 ≤ cap)

@[expose] def WireSaltCtBound {ℓ : ℕ} {Pt : Type} (cap : ℕ)
    (c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  9 * c.1.1.length + 1 ≤ cap

@[expose] def LSaltChalBound {ℓ : ℕ} {Pt : Type}
    (chal : Option ((slotAdT (ℓ := ℓ) (Pt := Pt)).denote ×
      (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)) : Prop :=
  match chal with
  | none => True
  | some (ca, ce) =>
    SlotAdBound (sessSendMaxSlot ℓ) ca ∧ WireSaltCtBound (24 * ℓ + 2 ^ 16) ce

private theorem saltPadA_gsuppFinite' {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) := by
  refine Computational.Proofs.WordRAM.Compile.GsuppFiniteA.gsupp_finite_of_ansFinite _ fun g x => ?_
  rcases g with (o | ⟨_, hs⟩ | _) | _
  · have hcoin : ∀ (o' : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt (Computational.Proofs.ReductionDsl.OpQueryPad.primEmbR (sessPrimSpec ℓ Pt)) C encT o).isSome = true })
        (x' : ((atomicFsOps ℓ Pt C encT).dom o'.1).denote),
        {y | Computational.Proofs.WordRAM.Session.FsSimBase.fsCoinPadA ℓ Pt C encT w hw0 n (.inl (.inl o')) x' y}.Finite := fun o' x' => by
      let Kc := Computational.Proofs.WordRAM.Session.FsSim2Ops.coinLiftKit ℓ Pt C encT w hw0 n
      refine (Kc.hfin (query (spec := unifSpec + Computational.Proofs.WordRAM.Compile.Interface.wireSpec Kc.padI) (.inr ⟨.inl (.inl o'), x'⟩))).subset fun y hy => ?_
      change (some y : Option _) ∈ support (OptionT.run (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.ansGuard _ _) (query (.inr ⟨.inl (.inl o'), x'⟩))))
      classical
      rw [simulateQ_HasQuery_query]
      simp only [Computational.Proofs.WordRAM.Compile.Interface.ansGuard, OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind, Option.elim_some, mem_support_bind_iff]
      refine ⟨y, by simp, ?_⟩; have hy' : Kc.A (.inl (.inl o')) x' y := hy; simp only [hy', ↓reduceIte]; simp
    rcases o with ⟨_ | ptOp | symOp, ho⟩
    · exact nomatch ho
    · cases ptOp; exact hcoin ⟨.inr (.inl .ptEncPk), rfl⟩ x
    · exact hcoin ⟨.inr (.inr symOp), rfl⟩ x
  · exact nomatch hs
  · exact (Set.finite_univ (α := (BitVec 256 × BitVec 128) × BitVec 256)).subset (Set.subset_univ _)
  · exact Set.finite_empty

private abbrev saltLiftKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    Computational.Proofs.WordRAM.Session.FsSim2Ops.Fs2LiftKit ℓ Pt C encT w hw n where
  ι := ℕ ⊕ SaltPrfG.Domain; T := unifSpec + SaltPrfG; fwdU := (saltPrfTargetIface ℓ Pt).fwdU
  Tag := Unit; dom := (saltPrfTargetIface ℓ Pt).dom; cod := (saltPrfTargetIface ℓ Pt).cod
  enc := (saltPrfTargetIface ℓ Pt).enc; dec := (saltPrfTargetIface ℓ Pt).dec; qCost := (saltPrfTargetIface ℓ Pt).qCost
  ι' := ℕ ⊕ ((sessPrimSpec ℓ Pt).Domain ⊕ SaltPrfG.Domain); T' := unifSpec + (sessPrimSpec ℓ Pt + SaltPrfG)
  Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG; pe := TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG
  Rt := padRestL ℓ Pt SaltPrfG fsCov; pre := [false]; hpre := le_rfl
  A := fsSaltPadA ℓ Pt C encT w hw n; EC := saltEC ℓ Pt C encT w hw n
  hA_prim _ _ _ h := h; hEC_prim _ _ := rfl; hEC_samp _ _ := rfl; hfin := saltPadA_gsuppFinite' hw C encT

private theorem slotAdBound_of_enc_len {Pt : Type} [BitCodec Pt] {ℓ cap : ℕ}
    (a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) (h : (BitCodec.encode (slotAdOfV a)).length ≤ cap) : SlotAdBound cap a := by
  rcases a with ⟨i, ⟨t, T?⟩, pn, pq, s, addrs⟩
  have heq : (BitCodec.encode (slotAdOfV (ℓ := ℓ) (Pt := Pt) (i, ((t, T?), (pn, pq, s, addrs))))).length =
      (BitCodec.encode i).length + ((BitCodec.encode (t, T?)).length + ((BitCodec.encode pn).length +
        ((9 * pq.length + 1) + ((BitCodec.encode (salt32OfV s)).length + (BitCodec.encode addrs).length)))) := by
    change (BitCodec.encode i ++ (BitCodec.encode (t, T?) ++ (BitCodec.encode pn ++ (BitCodec.encode pq ++ (BitCodec.encode (salt32OfV s) ++ BitCodec.encode addrs))))).length = _
    simp only [List.length_append]; rw [encode_bytes_length pq]
  refine ⟨by change 9 * pq.length + 1 ≤ cap; omega, fun ad had => ?_⟩
  cases addrs with | none => cases had | some ad' =>
    cases Option.some.inj had
    have hadL : (BitCodec.encode (some ad : Option Bytes)).length = 1 + (9 * ad.length + 1) := by
      change (true :: BitCodec.encode ad).length = _; rw [List.length_cons, encode_bytes_length]; omega
    rw [heq, hadL] at h; omega

private theorem slotQueryFit_enc_bound {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) (m : Plain ℓ) (hqf : slotQueryFit ℓ n (.inl (a, m))) :
    SlotAdBound (ℓ := ℓ) (Pt := Pt) (sessSendMaxSlot ℓ) (slotAdV (ℓ := ℓ) (Pt := Pt) a) := by
  apply slotAdBound_of_enc_len; rw [slotAdOfV_slotAdV]; dsimp only [slotQueryFit] at hqf
  have h1 := encode_sum_inl_len (β := (ℕ × Header Pt × LibsignalMsgPublicPart) × LibsignalCiphertextWithSalt32) (a, m)
  have h2 := encode_prod_len (a, m); dsimp only at h2; omega

private theorem slotQueryFit_dec_bound {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (a : ℕ × (Header Pt × LibsignalMsgPublicPart)) (c : LibsignalCiphertextWithSalt32) (hqf : slotQueryFit ℓ n (.inr (a, c))) :
    SlotAdBound (ℓ := ℓ) (Pt := Pt) (sessQueryMaxSlot ℓ n) (slotAdV (ℓ := ℓ) (Pt := Pt) a) ∧
      WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (sessQueryMaxSlot ℓ n) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c) := by
  dsimp only [slotQueryFit] at hqf
  have h1 := encode_sum_inr_len (α := (ℕ × Header Pt × LibsignalMsgPublicPart) × Plain ℓ) (a, c)
  have h2 := encode_prod_len (a, c); dsimp only at h2
  refine ⟨slotAdBound_of_enc_len _ (by rw [slotAdOfV_slotAdV]; omega), ?_⟩
  have hc := Computational.Proofs.WordRAM.Session.FsSim2Ops.encode_wireSaltCtOfV_len (ℓ := ℓ) (Pt := Pt) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
  rw [wireSaltCtOfV_wireSaltCtV] at hc; dsimp only [WireSaltCtBound]; omega

private abbrev saltLiftC {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ t :=
  (saltLiftKit ℓ Pt C encT w hw0 0).liftC c

private abbrev saltLiftE {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ t :=
  (saltLiftKit ℓ Pt C encT w hw0 0).liftE e

section SaltLiftComb
variable {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)

local notation "SSOK" => SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
local notation "sLE" => saltLiftE hw0 C encT
local notation "sLC" => saltLiftC hw0 C encT

private theorem saltLiftE_wkTop1 {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFsOps ℓ Pt C encT) [a] b) :
    sLE (Expr.wkTop1 (Γ := Γ) e) = (sLE e).renameM (wkTop1Ren (Γ := Γ) (a := a)) :=
  (saltLiftKit ℓ Pt C encT w hw0 0).liftE_renameM (wkTop1Ren (Γ := Γ) (a := a)) e

private theorem saltLiftC_compWkTop1 {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) [a] b) :
    sLC (compWkTop1 (Γ := Γ) c) = (sLC c).renameM (wkTop1Ren (Γ := Γ) (a := a)) :=
  (saltLiftKit ℓ Pt C encT w hw0 0).liftC_compWkTop1 c

private theorem saltLiftE_ret_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ} {e : Expr (atomicFsOps ℓ Pt C encT) Γ t}
    (hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) e = true)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hwork : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprWork (saltOpX ℓ Pt C encT w) e ρ ≤ B) :
    SSOK P (sLE e) Q B :=
  (saltLiftKit ℓ Pt C encT w hw0 n).liftE_ret_of_qFree hq hfit hpost hwork

private theorem saltLiftE_inl_ok {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → (a.denote ⊕ b.denote) → Prop} {B : ℕ}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ a} (hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (Expr.inl e : Expr _ Γ (.sum a b)) = false)
    (he : SSOK P (sLE e) Qa B) (hQ : ∀ ρ x, P ρ → Qa ρ x → Q ρ (.inl x)) :
    SSOK P (sLE (Expr.inl e : Expr _ Γ (.sum a b))) Q B := by
  have heq : sLE (Expr.inl e : Expr _ Γ (.sum a b)) = .bind (sLE e) (.ret (.inl (.var .zero))) := by
    dsimp only [saltLiftE, Computational.Proofs.WordRAM.Session.FsSim2Ops.Fs2LiftKit.liftE, liftE, guardQ]; rw [hq]; rfl
  rw [heq]
  exact (SessOK.bind (a := a) (b := .sum a b) he (SessOK.ret (e := .inl (.var .zero)) _ _ (fun _ _ _ => trivial)
    (fun ρ hp _ => by cases ρ with | cons x ρ' => exact hQ ρ' x hp.1 hp.2) (fun _ _ _ => le_refl 0))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem saltLiftE_inr_ok {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qb : Env Γ → b.denote → Prop} {Q : Env Γ → (a.denote ⊕ b.denote) → Prop} {B : ℕ}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ b} (hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (Expr.inr e : Expr _ Γ (.sum a b)) = false)
    (he : SSOK P (sLE e) Qb B) (hQ : ∀ ρ y, P ρ → Qb ρ y → Q ρ (.inr y)) :
    SSOK P (sLE (Expr.inr e : Expr _ Γ (.sum a b))) Q B := by
  have heq : sLE (Expr.inr e : Expr _ Γ (.sum a b)) = .bind (sLE e) (.ret (.inr (.var .zero))) := by
    dsimp only [saltLiftE, Computational.Proofs.WordRAM.Session.FsSim2Ops.Fs2LiftKit.liftE, liftE, guardQ]; rw [hq]; rfl
  rw [heq]
  exact (SessOK.bind (a := b) (b := .sum a b) he (SessOK.ret (e := .inr (.var .zero)) _ _ (fun _ _ _ => trivial)
    (fun ρ hp _ => by cases ρ with | cons y ρ' => exact hQ ρ' y hp.1 hp.2) (fun _ _ _ => le_refl 0))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem saltLiftE_some_ok {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → Option a.denote → Prop} {B : ℕ}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ a} (hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (.some e) = false)
    (he : SSOK P (sLE e) Qa B) (hQ : ∀ ρ x, P ρ → Qa ρ x → Q ρ (some x)) :
    SSOK P (sLE (.some e)) Q B := by
  have heq : sLE (.some e) = .bind (sLE e) (.ret (.some (.var .zero))) := by
    dsimp only [saltLiftE, Computational.Proofs.WordRAM.Session.FsSim2Ops.Fs2LiftKit.liftE, liftE, guardQ]; rw [hq]; rfl
  rw [heq]
  exact (SessOK.bind (a := a) (b := .opt a) he (SessOK.ret (e := .some (.var .zero)) _ _ (fun _ _ _ => trivial)
    (fun ρ hp _ => by cases ρ with | cons x ρ' => exact hQ ρ' x hp.1 hp.2) (fun _ _ _ => le_refl 0))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem saltLiftE_or_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {e₁ e₂ : Expr (atomicFsOps ℓ Pt C encT) Γ .bool} {B₁ B₂ : ℕ}
    (h₁ : SSOK P (sLE e₁) (fun _ _ => True) B₁) (h₂ : SSOK P (sLE e₂) (fun _ _ => True) B₂)
    (hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (.ite e₁ (.bool true) e₂) = false) :
    SSOK P (sLE (.ite e₁ (.bool true) e₂)) (fun _ _ => True) (B₁ + B₂) := by
  dsimp only [saltLiftE]
  rw [(saltLiftKit ℓ Pt C encT w hw0 0).liftE_ite_eq e₁ (.bool true) e₂ hq]
  exact (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True) h₁
    (sessOK_ite_max (Bb := 0) (b := .var .zero) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
      (SessOK.ret (e := .bool true) _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
      ((sessOK_wk1 h₂).conseq (fun _ h => h.1.1) (fun _ _ _ _ => trivial) le_rfl))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

private theorem saltLiftC_ite_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bt Bf : ℕ}
    {b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool} {c d : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ t}
    (hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) b = false)
    (hb : SSOK P (sLE b) (fun _ _ => True) Bb) (hc : SSOK P (sLC c) Q Bt) (hd : SSOK P (sLC d) Q Bf) :
    SSOK P (sLC (.ite b c d)) Q (Bb + max Bt Bf) := by
  have heq : sLC (.ite b c d) = .bind (sLE b) (.ite (.var .zero) (sLC c).wk1 (sLC d).wk1) := by
    dsimp only [saltLiftC, saltLiftE, Computational.Proofs.WordRAM.Session.FsSim2Ops.Fs2LiftKit.liftC,
      Computational.Proofs.WordRAM.Session.FsSim2Ops.Fs2LiftKit.liftE, liftC, reSampC]
    have hq' : qFree (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG) C encT) b = false := hq
    rw [hq']; simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR]
    congr 1; congr 1 <;> exact (Computational.Proofs.WordRAM.Session.FsSim2Ops.inlR_renameM _ _ _ _).symm
  rw [heq]
  exact (SessOK.bind (Qa := fun _ _ => True) (Qb := Q) hb
    (sessOK_ite_max (Bb := 0) (b := .var .zero) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
      ((sessOK_wk1 hc).conseq (fun _ h => h.1.1) (fun _ _ _ hx => hx) le_rfl)
      ((sessOK_wk1 hd).conseq (fun _ h => h.1.1) (fun _ _ _ hx => hx) le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem saltLiftC_querySaltPrf_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hWin : RAMWordWindow w) {P : Env Γ → Prop}
    {s : Expr (atomicFsOps ℓ Pt C encT) Γ BV256} (hqs : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) s = true)
    (hs : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) s ρ ∧ exprWork (saltOpX ℓ Pt C encT w) s ρ = 0) :
    SSOK P (sLC (.bind (.ret s) (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))) (fun _ _ => True) (2 ^ 20) := by
  have hret := saltLiftE_ret_of_qFree (n := n) hw0 C encT (P := P) (Q := fun _ _ => True) (B := 0) hqs
    (fun ρ hp hρ => (hs ρ hp hρ).1) (fun _ _ _ => trivial) (fun ρ hp hρ => (hs ρ hp hρ).2.le)
  have hqry : SSOK (fun ρ' : Env (BV256 :: Γ) => P (envTl ρ') ∧ True)
      (Comp.query (I := saltPadI ℓ Pt C encT w hw0) (.inl (.inr (.inr ()))) (.var .zero)) (fun _ _ => True) (2 ^ 20) := by
    refine (SessOK.query (O := atomicFsOps ℓ Pt C encT) (I := saltPadI ℓ Pt C encT w hw0) (w := w) (enc := aEnc ℓ Pt)
      (A := fsSaltPadA ℓ Pt C encT w hw0 n) (W := saltSiteD ℓ Pt C encT w hw0 n) (Γ := BV256 :: Γ)
      (.inl (.inr (.inr ()))) (.var .zero) (Q := fun _ _ => True) (Be := 0) (Bq := 2 ^ 20)
      (fun ρ' _ _ => ⟨trivial, le_refl 0, by cases ρ' with | cons v _ =>
        have hxq := saltPrfQC_XQ_chal_le (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) hw0 C encT v
        change (saltPrfQC ℓ Pt C encT w hw0 n).XQ (.inl (.inr (.inr ()))) v + 6 ≤ 2 ^ 20; omega⟩)
      (fun _ _ _ y _ => ⟨⟨⟨Computational.Proofs.WordRAM.Session.FsSim2Ops.valFitsW_bv256 hWin y.1.1,
        Computational.Proofs.WordRAM.Session.FsSim2Ops.valFitsW_bv128 hWin y.1.2⟩,
        Computational.Proofs.WordRAM.Session.FsSim2Ops.valFitsW_bv256 hWin y.2⟩, trivial⟩)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  change SSOK P (.bind (sLE s) _) _ _
  exact (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True) hret hqry).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end SaltLiftComb
end PureOpsAndLiftComb

/-! ## §3. Concrete Macro & Ideal Ciphertext `SessOK` + `CompXBSum` via `Fs2LiftKit` -/

section MacroAndIdealBounds

variable {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hw0 : 0 < w)
  (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey)

local notation "SSOK" => SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
local notation "sLE" => saltLiftE hw0 C encT
local notation "sLC" => saltLiftC hw0 C encT

private abbrev saltCompileE [DecidableEq Pt] (idOf : Party → IdentityKey)
    {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (e : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ t) :=
  compilePureExpr (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) e

private abbrev saltCompileC [DecidableEq Pt] (idOf : Party → IdentityKey)
    {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (c : Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) (saltRedIface C clampedProtoSignalCodec ℓ encT 1) Γ t) :=
  compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) c

include hWin hPtF hℓ hW in
private theorem saltLiftE_eqSlotAdExpr_ok (cap : ℕ) :
    SSOK (fun ρ : Env [.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (slotAdT (ℓ := ℓ) (Pt := Pt))] =>
        let p := envHd ρ
        SlotAdBound (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) p.1 ∧
        SlotAdBound (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) p.2 ∧
        min p.1.2.2.2.1.length p.2.2.2.2.1.length ≤ cap ∧
        (∀ a ∈ p.1.2.2.2.2.2, ∀ b ∈ p.2.2.2.2.2.2, min a.length b.length ≤ cap))
      (sLE (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      (fun _ _ => True) (44 * cap + 2 ^ 23) := by
  let SMax := sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  let TSlot : Ty (atomicSig ℓ Pt) := slotAdT; let TFig : Ty (atomicSig ℓ Pt) := fig8PubAdT
  let P0 : Env [.prod TSlot TSlot] → Prop := fun ρ =>
    let p := envHd ρ; SlotAdBound SMax p.1 ∧ SlotAdBound SMax p.2 ∧ min p.1.2.2.2.1.length p.2.2.2.2.1.length ≤ cap ∧
    (∀ a ∈ p.1.2.2.2.2.2, ∀ b ∈ p.2.2.2.2.2.2, min a.length b.length ≤ cap)
  let Pfig : TFig.denote × TFig.denote → Prop := fun p =>
    9 * p.1.2.2.1.length + 1 ≤ SMax ∧ 9 * p.2.2.2.1.length + 1 ≤ SMax ∧
    (∀ a ∈ p.1.2.2.2.2, 9 * a.length + 1 ≤ SMax) ∧ (∀ b ∈ p.2.2.2.2.2, 9 * b.length + 1 ≤ SMax) ∧
    min p.1.2.2.1.length p.2.2.2.1.length ≤ cap ∧ (∀ a ∈ p.1.2.2.2.2, ∀ b ∈ p.2.2.2.2.2, min a.length b.length ≤ cap)
  let P1 : Env (.prod TSlot TSlot :: [.prod TSlot TSlot]) → Prop := fun ρ => P0 (envTl ρ) ∧ Pfig ((envHd ρ).1.2, (envHd ρ).2.2)
  let P2 : Env (.prod TFig TFig :: .prod TSlot TSlot :: [.prod TSlot TSlot]) → Prop := fun ρ => P1 (envTl ρ) ∧ Pfig (envHd ρ)
  let lx : Expr (atomicFsOps ℓ Pt C encT) [.prod TFig TFig, .prod TSlot TSlot, .prod TSlot TSlot] lpubT := .snd (.fst (.var .zero))
  let ly : Expr (atomicFsOps ℓ Pt C encT) [.prod TFig TFig, .prod TSlot TSlot, .prod TSlot TSlot] lpubT := .snd (.snd (.var .zero))
  have hPair1 : SSOK P0 (sLE (.pair (.fst (.var .zero)) (.snd (.var .zero)))) (fun _ y => Pfig (y.1.2, y.2.2)) 0 :=
    saltLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by cases ρ with | cons _ _ => exact ⟨hp.1.1, hp.2.1.1, hp.1.2, hp.2.1.2, hp.2.2.1, hp.2.2.2⟩) (fun _ _ _ => le_refl 0)
  have hPair2 : SSOK P1 (sLE (.pair (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero))))) (fun _ y => Pfig y) 0 :=
    saltLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by cases ρ with | cons _ _ => exact hp.2) (fun _ _ _ => le_refl 0)
  have hEqPt := (saltLiftKit ℓ Pt C encT w hw0 n).liftE_optPtEqExpr_ok hWin hPtF hℓ hW (P := P2)
    (.snd (.fst (.fst (.var .zero)))) (.snd (.fst (.snd (.var .zero)))) rfl rfl (fun _ _ _ => ⟨trivial, le_refl 0⟩) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
  have hEqLpub : SSOK P2 (sLE (eqLpubExpr ℓ Pt C encT lx ly)) (fun _ _ => True) (44 * cap + 2 ^ 20) :=
    saltLiftE_ret_of_qFree hw0 C encT (by dsimp only [eqLpubExpr, optBytesEqExpr, opPure, qFree, lx, ly]; rw [qFree_renameM_eq]; rfl)
      (fun ρ hp _ => by cases ρ with | cons x ρ' => exact (Computational.Proofs.WordRAM.Session.FsSim2Ops.eqLpubExpr_ok hWin hℓ hW C encT lx ly (.cons x ρ') cap trivial trivial hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2).1)
      (fun _ _ _ => trivial)
      (fun ρ hp _ => by cases ρ with | cons x ρ' => exact (Computational.Proofs.WordRAM.Session.FsSim2Ops.eqLpubExpr_ok hWin hℓ hW C encT lx ly (.cons x ρ') cap trivial trivial hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2).2.trans_eq (Nat.zero_add _))
  have hFig : SSOK P1 (sLE (eqFig8PubAdExpr ℓ Pt C encT (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero))))) (fun _ _ => True) (0 + (0 + ((0 + 0 + 2 ^ 22) + (44 * cap + 2 ^ 20)))) := by
    dsimp only [eqFig8PubAdExpr, saltLiftE]; rw [(saltLiftKit ℓ Pt C encT w hw0 0).liftE_letE_eq _ _ rfl]
    refine SessOK.bind (Qb := fun _ _ => True) hPair2 ((saltLiftKit ℓ Pt C encT w hw0 n).liftE_and rfl
      (saltLiftE_ret_of_qFree hw0 C encT (e := .eqN (.fst (.fst (.fst (.var .zero)))) (.fst (.fst (.snd (.var .zero))))) rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
      ((saltLiftKit ℓ Pt C encT w hw0 n).liftE_and rfl hEqPt hEqLpub))
  dsimp only [eqSlotAdExpr, saltLiftE]; rw [(saltLiftKit ℓ Pt C encT w hw0 0).liftE_letE_eq _ _ rfl]
  exact (SessOK.bind (Qb := fun _ _ => True) hPair1 ((saltLiftKit ℓ Pt C encT w hw0 n).liftE_and rfl
    (saltLiftE_ret_of_qFree hw0 C encT (e := .eqN (.fst (.fst (.var .zero))) (.fst (.snd (.var .zero)))) rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)) hFig)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

omit [BitCodec Pt] [Zero Pt] in
private theorem qFree_compile_eqChalSomeE_salt [DecidableEq Pt] (idOf : Party → IdentityKey)
    {Γ : List (Ty (saltWireSig Pt ℓ))}
    (chal : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ (chalOptTy (Pt := Pt) ℓ))
    (a : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) (chalPairTy (Pt := Pt) ℓ :: Γ) (slotAdTy Pt ℓ))
    (e : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) (chalPairTy (Pt := Pt) ℓ :: Γ) (lctTy Pt ℓ)) :
    qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (saltCompileE C encT idOf (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 chal a e)) = false := by
  let Δ := .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  have hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (Expr.wkTop1 (Γ := Δ) (eqSlotAdExpr ℓ Pt C encT (Γ := [.prod slotAdT slotAdT]) (.fst (.var .zero)) (.snd (.var .zero)))) = false := by
    rw [show Expr.wkTop1 (Γ := Δ) (eqSlotAdExpr ℓ Pt C encT (Γ := [.prod slotAdT slotAdT]) (.fst (.var .zero)) (.snd (.var .zero))) =
      (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))).renameM _ from rfl, qFree_renameM_eq]; rfl
  let cc : Expr (atomicFsOps ℓ Pt C encT) (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) (.opt (.prod slotAdT wireSaltCtT)) := saltCompileE C encT idOf chal
  let ca : Expr (atomicFsOps ℓ Pt C encT) Δ slotAdT := saltCompileE C encT idOf a
  let ce : Expr (atomicFsOps ℓ Pt C encT) Δ wireSaltCtT := saltCompileE C encT idOf e
  change qFree (fsTblAdv ℓ Pt C encT SaltPrfG)
    (.caseOpt cc (.bool false) (.and (.letE (.pair (.fst (.var .zero)) ca) (Expr.wkTop1 (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
      (.letE (.pair (.snd (.var .zero)) ce) (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))))) = false
  dsimp only [qFree]; rw [hq]; simp

include hWin hPtF hℓ hW in
private theorem saltLiftE_compile_eqChalSomeE_ok [DecidableEq Pt] (idOf : Party → IdentityKey)
    {Γ : List (Ty (saltWireSig Pt ℓ))}
    (chal : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ (chalOptTy (Pt := Pt) ℓ))
    (a : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) (chalPairTy (Pt := Pt) ℓ :: Γ) (slotAdTy Pt ℓ))
    (e : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) (chalPairTy (Pt := Pt) ℓ :: Γ) (lctTy Pt ℓ))
    {P : Env (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    (hqc : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (saltCompileE C encT idOf chal) = true)
    (hqa : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (saltCompileE C encT idOf a) = true)
    (hqe : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (saltCompileE C encT idOf e) = true)
    (hchal : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (saltCompileE C encT idOf chal) ρ ∧ exprWork (saltOpX ℓ Pt C encT w) (saltCompileE C encT idOf chal) ρ = 0 ∧ LSaltChalBound ((saltCompileE C encT idOf chal).eval ρ))
    (hae : ∀ ρ p, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (saltCompileE C encT idOf a) (.cons p ρ) ∧ exprWork (saltOpX ℓ Pt C encT w) (saltCompileE C encT idOf a) (.cons p ρ) = 0 ∧
      SlotAdBound (sessQueryMaxSlot ℓ n) ((saltCompileE C encT idOf a).eval (.cons p ρ)) ∧
      exprFitsW w (aEnc ℓ Pt) (saltCompileE C encT idOf e) (.cons p ρ) ∧ exprWork (saltOpX ℓ Pt C encT w) (saltCompileE C encT idOf e) (.cons p ρ) = 0 ∧
      WireSaltCtBound (sessQueryMaxSlot ℓ n) ((saltCompileE C encT idOf e).eval (.cons p ρ))) :
    SSOK P (sLE (saltCompileE C encT idOf (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 chal a e))) (fun _ _ => True) (400 * ℓ + 2 ^ 26) := by
  let Δ := .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let cc : Expr (atomicFsOps ℓ Pt C encT) (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) (.opt (.prod slotAdT wireSaltCtT)) := saltCompileE C encT idOf chal
  let ca : Expr (atomicFsOps ℓ Pt C encT) Δ slotAdT := saltCompileE C encT idOf a
  let ce : Expr (atomicFsOps ℓ Pt C encT) Δ wireSaltCtT := saltCompileE C encT idOf e
  let capAd : ℕ := 4 * ℓ + 2 ^ 18; let capCt : ℕ := 3 * ℓ + 2 ^ 17
  let Qa : Env (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun _ p => SlotAdBound (sessSendMaxSlot ℓ) p.1 ∧ WireSaltCtBound (24 * ℓ + 2 ^ 16) p.2
  let P1 : Env Δ → Prop := fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')
  let PadPair : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (slotAdT (ℓ := ℓ) (Pt := Pt)).denote → Prop := fun p =>
    SlotAdBound (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) p.1 ∧ SlotAdBound (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) p.2 ∧
    min p.1.2.2.2.1.length p.2.2.2.2.1.length ≤ capAd ∧ ∀ x ∈ p.1.2.2.2.2.2, ∀ y ∈ p.2.2.2.2.2.2, min x.length y.length ≤ capAd
  have hqa' : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) ca = true := hqa
  have hqe' : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) ce = true := hqe
  have hPairAd : SSOK P1 (sLE (.pair (.fst (.var .zero)) ca)) (fun _ p => PadPair p) 0 :=
    saltLiftE_ret_of_qFree hw0 C encT (by dsimp only [qFree]; rw [hqa']; rfl)
      (fun ρ' hp hρ' => by dsimp only [Δ] at ρ'; cases ρ' with | cons p ρ => exact ⟨trivial, (hae ρ p hp.1 hρ'.2).1⟩)
      (fun ρ' hp hρ' => by
        dsimp only [Δ] at ρ'; cases ρ' with | cons p ρ =>
          have hcb := hp.2.1; have haB := (hae ρ p hp.1 hρ'.2).2.2.1
          refine ⟨Computational.Proofs.WordRAM.Session.FsSim2Ops.slotAdBound_mono (by unfold sessSendMaxSlot sessQueryMaxSlot; omega) hcb,
            Computational.Proofs.WordRAM.Session.FsSim2Ops.slotAdBound_mono (by omega) haB, ?_, ?_⟩
          · have h1 : 9 * p.1.2.2.2.1.length + 1 ≤ sessSendMaxSlot ℓ := hcb.1; unfold sessSendMaxSlot at h1
            change min p.1.2.2.2.1.length _ ≤ capAd; exact (Nat.min_le_left _ _).trans (by dsimp only [capAd]; omega)
          · intro x hx _ _; have h1 : 9 * x.length + 1 ≤ sessSendMaxSlot ℓ := hcb.2 x hx; unfold sessSendMaxSlot at h1
            exact (Nat.min_le_left _ _).trans (by dsimp only [capAd]; omega))
      (fun ρ' hp hρ' => by dsimp only [Δ] at ρ'; cases ρ' with | cons p ρ => have hw : exprWork (saltOpX ℓ Pt C encT w) ca (.cons p ρ) = 0 := (hae ρ p hp.1 hρ'.2).2.1; change 0 + exprWork (saltOpX ℓ Pt C encT w) ca (.cons p ρ) ≤ 0; omega)
  have hqPair : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (.letE (.pair (.fst (.var .zero)) ca) (Expr.wkTop1 (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) = false := by
    have hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (Expr.wkTop1 (Γ := Δ)
        (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) = false := by
      rw [show Expr.wkTop1 (Γ := Δ) (eqSlotAdExpr ℓ Pt C encT (Γ := [.prod slotAdT slotAdT]) (.fst (.var .zero)) (.snd (.var .zero))) =
        (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))).renameM _ from rfl, qFree_renameM_eq]; rfl
    dsimp only [qFree]; rw [hq]; simp
  have hEqAd : SSOK P1 (sLE (.letE (.pair (.fst (.var .zero)) ca) (Expr.wkTop1 (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))) (fun _ _ => True) (44 * capAd + 2 ^ 23) := by
    dsimp only [saltLiftE]; rw [(saltLiftKit ℓ Pt C encT w hw0 0).liftE_letE_eq _ _ hqPair,
      show (saltLiftKit ℓ Pt C encT w hw0 0).liftE (Expr.wkTop1 (Γ := Δ) (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) =
        (sLE (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))).renameM (wkTop1Ren (Γ := Δ) (a := .prod slotAdT slotAdT)) from saltLiftE_wkTop1 hw0 C encT _]
    exact (SessOK.bind (Qa := fun _ p => PadPair p) (Qb := fun _ _ => True) hPairAd
      ((sessOK_wkTop1 (a := .prod slotAdT slotAdT) (P := PadPair) (Q := fun _ _ => True)
        (Γ := Δ)
        (saltLiftE_eqSlotAdExpr_ok hWin hw0 hPtF hℓ hW C encT capAd)).conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hwkC : Expr.wkTop1 (Γ := Δ) (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))) =
      eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)) := rfl
  have hCtB : ∀ (p : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) (ρ : Env (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)),
      P1 (.cons p ρ) → EnvFitsW w (aEnc ℓ Pt) (.cons p ρ : Env Δ) →
      exprFitsW w (aEnc ℓ Pt) (eqWireSaltCtExpr ℓ Pt C encT (Γ := .prod wireSaltCtT wireSaltCtT :: Δ) (.fst (.var .zero)) (.snd (.var .zero))) (.cons (p.2, ce.eval (.cons p ρ)) (.cons p ρ)) ∧
      exprWork (saltOpX ℓ Pt C encT w) (eqWireSaltCtExpr ℓ Pt C encT (Γ := .prod wireSaltCtT wireSaltCtT :: Δ) (.fst (.var .zero)) (.snd (.var .zero))) (.cons (p.2, ce.eval (.cons p ρ)) (.cons p ρ)) ≤ 0 + 0 + (22 * capCt + 2 ^ 19) := by
    intro p ρ hp hρ'
    have haep := hae ρ p hp.1 hρ'.2; have hp2 : WireSaltCtBound (24 * ℓ + 2 ^ 16) p.2 := hp.2.2; have h2' := haep.2.2.2.2.2
    exact Computational.Proofs.WordRAM.Session.FsSim2Ops.eqWireSaltCtExpr_ok hWin hℓ hW C encT
      (Γ := .prod wireSaltCtT wireSaltCtT :: Δ) (.fst (.var .zero)) (.snd (.var .zero))
      (.cons (p.2, ce.eval (.cons p ρ)) (.cons p ρ)) capCt trivial trivial
      (by change 9 * p.2.1.1.length + 1 ≤ _; dsimp only [WireSaltCtBound] at hp2; unfold sessQueryMaxSlot; omega)
      (by change 9 * (ce.eval (.cons p ρ)).1.1.length + 1 ≤ _; have h2'' : 9 * (ce.eval (.cons p ρ)).1.1.length + 1 ≤ sessQueryMaxSlot ℓ n := h2'; omega)
      (by change min p.2.1.1.length _ ≤ _; dsimp only [WireSaltCtBound] at hp2; exact (Nat.min_le_left _ _).trans (by dsimp only [capCt]; omega))
  have hEqC : SSOK P1 (sLE (.letE (.pair (.snd (.var .zero)) ce) (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))) (fun _ _ => True) (22 * capCt + 2 ^ 19) :=
    saltLiftE_ret_of_qFree hw0 C encT (by dsimp only [qFree]; rw [hqe', hwkC]; rfl)
      (fun ρ' hp hρ' => by dsimp only [Δ] at ρ'; cases ρ' with | cons p ρ => exact ⟨⟨trivial, (hae ρ p hp.1 hρ'.2).2.2.2.1⟩, by rw [hwkC]; exact (hCtB p ρ hp hρ').1⟩)
      (fun _ _ _ => trivial)
      (fun ρ' hp hρ' => by
        dsimp only [Δ] at ρ'; cases ρ' with | cons p ρ =>
          have hce0 : exprWork (saltOpX ℓ Pt C encT w) ce (.cons p ρ) = 0 := (hae ρ p hp.1 hρ'.2).2.2.2.2.1
          have hb := (hCtB p ρ hp hρ').2
          change (0 + exprWork (saltOpX ℓ Pt C encT w) ce (.cons p ρ)) + exprWork (saltOpX ℓ Pt C encT w) (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) (.cons (p.2, ce.eval (.cons p ρ)) (.cons p ρ)) ≤ _
          rw [hwkC, hce0]; omega)
  have hqAnd : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (.and (.letE (.pair (.fst (.var .zero)) ca) (Expr.wkTop1 (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
      (.letE (.pair (.snd (.var .zero)) ce) (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))) = false := by
    change (qFree _ _ && qFree _ _) = false; rw [hqPair]; rfl
  have heqComp : saltCompileE C encT idOf (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 chal a e) =
      .caseOpt cc (.bool false) (.and (.letE (.pair (.fst (.var .zero)) ca) (Expr.wkTop1 (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
        (.letE (.pair (.snd (.var .zero)) ce) (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))) := rfl
  have hqCase : qFree (fsTblAdv ℓ Pt C encT SaltPrfG)
      (.caseOpt cc (.bool false) (.and (.letE (.pair (.fst (.var .zero)) ca) (Expr.wkTop1 (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
        (.letE (.pair (.snd (.var .zero)) ce) (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))))) = false :=
    qFree_compile_eqChalSomeE_salt C encT idOf chal a e
  rw [heqComp]
  refine (?_ : SSOK P _ (fun _ _ => True) (0 + max 0 ((44 * capAd + 2 ^ 23) + (22 * capCt + 2 ^ 19)))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [capAd, capCt]; omega)
  exact (saltLiftKit ℓ Pt C encT w hw0 n).liftE_caseOpt (Qa := Qa) (Q := fun _ _ => True) hqCase
    (saltLiftE_ret_of_qFree hw0 C encT (e := cc) hqc (fun ρ hp hρ => (hchal ρ hp hρ).1)
      (fun ρ hp hρ p hpeq => by have hcb : LSaltChalBound (cc.eval ρ) := (hchal ρ hp hρ).2.2; rw [hpeq] at hcb; exact hcb)
      (fun ρ hp hρ => (hchal ρ hp hρ).2.1.le))
    (SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
    ((saltLiftKit ℓ Pt C encT w hw0 n).liftE_and (P := P1) hqAnd hEqAd hEqC)

end MacroAndIdealBounds

/-! ## §4. `lSaltRed` Phase `SessOK` + `CompXBSum`, `NatCodecHolesRBSum`, & `lSalt_step_runtime` -/

section LSaltPhasesAndSim

private theorem saltLiftC_eq_kit {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ t) :
    saltLiftC hw0 C encT c = (saltLiftKit ℓ Pt C encT w hw0 n).liftC c := rfl

private theorem saltLiftE_eq_kit {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    saltLiftE hw0 C encT e = (saltLiftKit ℓ Pt C encT w hw0 n).liftE e := rfl

private theorem mem_gsupp_wireEval_ret {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {Γ : List (Ty S)} {t : Ty S}
    {e : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : v ∈ gsupp J A (wireEval (.ret e) ρ)) : v = e.eval ρ :=
  mem_gsupp_pure h

private theorem compXBSum_bind_exists {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Γ : List (Ty S)} {a b : Ty S} {c₁ : Comp O J Γ a} {c₂ : Comp O J (a :: Γ) b}
    {X₁ : Env Γ → Nat} {X₂ : Env (a :: Γ) → Nat}
    (hfin : GsuppFiniteAll J A)
    (hc₁ : CompXBSum A E EC c₁ X₁) (hc₂ : CompXBSum A E EC c₂ X₂)
    (P : Env Γ → Prop) (Q : Env Γ → a.denote → Prop) (B₂ : Env Γ → Nat)
    (hsupp : ∀ ρ, P ρ → ∀ x ∈ gsupp J A (wireEval c₁ ρ), Q ρ x)
    (hX₂ : ∀ ρ, P ρ → ∀ x, Q ρ x → X₂ (.cons x ρ) ≤ B₂ ρ) :
    ∃ X, CompXBSum A E EC (.bind c₁ c₂) X ∧ ∀ ρ, P ρ → X ρ = X₁ ρ + B₂ ρ := by
  have h := compXBSum_bind_of_finite hfin hc₁ hc₂ P Q B₂ hsupp hX₂
  exact ⟨_, h.1, h.2⟩

abbrev saltStAT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool (.opt (.prod slotAdT wireSaltCtT))

abbrev saltReplyAT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum (.opt wireSaltCtT) (.opt PlainT)

@[expose] def LSaltReach {Pt : Type} [BitCodec Pt] (ℓ w : ℕ) (_ : ℕ)
    (st : (saltStAT ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) st ∧ LSaltChalBound st.2

section
attribute [local irreducible] wireEval

private theorem lSalt_init_ok_of_eq {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n : ℕ} (hw0 : 0 < w) (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey)
    (c : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) [.unit] (.prod .unit (saltStAT ℓ Pt)))
    (hc : c = .bind (.bind (.ret .unit) (Comp.sample (I := saltPadI ℓ Pt C encT w hw0) UniformSamplerTag.bool .unit)) (.ret (.pair .unit (.pair (.var .zero) .none)))) :
    (∃ X, CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n) c X ∧ X (.cons () .nil) ≤ 6) ∧
    compFitsW w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) c (.cons () .nil) ∧
    (∀ k, ∀ v ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
      (wireEval c (.cons () .nil)), LSaltReach ℓ w k v.2) := by
  have hOps : CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) c := by
    rw [hc]; exact ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩
  subst hc
  have hfin : GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) :=
    saltPadA_gsuppFinite' (ℓ := ℓ) (n := n) hw0 C encT
  have hSampOK : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
      (fun _ : Env [.unit, .unit] => True ∧ True)
      (Comp.sample (I := saltPadI ℓ Pt C encT w hw0) UniformSamplerTag.bool .unit)
      (fun _ _ => True) 6 :=
    ⟨fun _ _ _ => ⟨trivial, fun _ _ => trivial⟩,
     fun _ _ _ _ _ => trivial,
     fun _ _ _ => le_refl 6⟩
  have hOK : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
      (fun _ : Env [.unit] => True)
      (.bind (.bind (.ret .unit) (Comp.sample (I := saltPadI ℓ Pt C encT w hw0) UniformSamplerTag.bool .unit)) (.ret (.pair .unit (.pair (.var .zero) .none))))
      (fun _ v => LSaltReach ℓ w 0 v.2) 6 := by
    refine (?_ : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
        (fun _ : Env [.unit] => True) _ (fun _ (v : (Ty.prod .unit (saltStAT ℓ Pt)).denote) => LSaltReach ℓ w 0 v.2) (0 + 6 + 0)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    exact SessOK.bind (a := .bool) (b := .prod .unit (saltStAT ℓ Pt)) (Qa := fun _ _ => True) (Qb := fun _ v => LSaltReach ℓ w 0 v.2)
      (SessOK.bind (a := .unit) (b := .bool) (Qa := fun _ _ => True) (Qb := fun _ _ => True)
        (SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
        hSampOK)
      (SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩) (fun _ _ _ => by dsimp only [LSaltReach, ValFitsW, Expr.eval]; exact ⟨⟨trivial, trivial⟩, trivial⟩) (fun _ _ _ => le_refl 0))
  have hSum := compXBSum_le_dynX_of_fsOpB hWin.1 (fsSaltPadA ℓ Pt C encT w hw0 n) hfin (saltEC ℓ Pt C encT w hw0 n) _ hOps
  exact ⟨⟨_, hSum, hOK.dyn (.cons () .nil) trivial ⟨trivial, trivial⟩⟩, hOK.fits (.cons () .nil) trivial ⟨trivial, trivial⟩, fun _ => hOK.post (.cons () .nil) trivial ⟨trivial, trivial⟩⟩

theorem lSalt_init_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} (hw0 : 0 < w) (hPtL : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let RL0 := fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf))
    (∃ X, CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n) RL0.init X ∧ X (.cons () .nil) ≤ 6) ∧
    compFitsW w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) RL0.init (.cons () .nil) ∧
    (∀ k, ∀ v ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
      (wireEval RL0.init (.cons () .nil)), LSaltReach ℓ w k v.2) := by
  intro RL0; let _ := hPtL
  exact lSalt_init_ok_of_eq hw0 hWin C encT RL0.init rfl

end

theorem lSalt_finish_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} (hw0 : 0 < w) (hPtL : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let RL0 := fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf))
    (∃ X, CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n) RL0.finish X ∧ ∀ ρ, X ρ ≤ 0) ∧
    ∀ s b, ValFitsW w (aEnc ℓ Pt) RL0.σ s →
      compFitsW w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) RL0.finish (.cons s (.cons b .nil)) := by
  intro RL0; let _ := hPtL
  have hFinEq : RL0.finish = .ret (.ite (.fst (.var .zero)) (.var (.succ .zero)) (.not (.var (.succ .zero)))) := rfl
  have hSum := compXBSum_le_dynX_of_fsOpB hWin.1 (fsSaltPadA ℓ Pt C encT w hw0 n) (saltPadA_gsuppFinite' (ℓ := ℓ) (n := n) hw0 C encT)
    (saltEC ℓ Pt C encT w hw0 n) RL0.finish (by rw [hFinEq]; exact ⟨trivial, trivial, trivial⟩)
  refine ⟨⟨_, hSum, fun ρ => by rw [hFinEq]; dsimp only [dynX, exprWork]; cases (envHd ρ).1 <;> rfl⟩,
    fun s _ _ => by let s' : (saltStAT ℓ Pt).denote := s; change True ∧ (if s'.1 = true then True else True); cases s'.1 <;> exact ⟨trivial, trivial⟩⟩

section
attribute [local irreducible] wireEval

private theorem lSalt_enc_real_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let Γ_enc : List (Ty (atomicSig ℓ Pt)) := [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
    let Γ_mk : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_enc
    let P_enc : Env Γ_enc → Prop := fun ρ => LSaltChalBound (envHd (envTl ρ)).2 ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1
    let P_mk : Env Γ_mk → Prop := fun ρ' => (P_enc (envTl ρ') ∧ (Expr.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_enc .bool).eval (envTl ρ') = false) ∧ True
    let P_real : Env Γ_mk → Prop := fun ρ' => P_mk ρ' ∧ (Expr.fst (.var (.succ (.succ .zero))) : Expr (atomicFsOps ℓ Pt C encT) Γ_mk .bool).eval ρ' = false
    let realCtE : Expr (atomicFsOps ℓ Pt C encT) Γ_mk wireSaltCtT := .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))) (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT idOf))
    let realBr : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_mk (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      saltLiftE hw0 C encT (.pair (.inl (.some realCtE)) (.pair (.fst (.var (.succ (.succ .zero)))) (.some (.pair (.fst (.var (.succ .zero))) realCtE))))
    let Q_enc : Env Γ_enc → ((saltReplyAT ℓ Pt).denote × (saltStAT ℓ Pt).denote) → Prop := fun _ v =>
      (∀ o, v.1 = .inl o → ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1) ∧ (∀ o, v.1 = .inr o → False) ∧ LSaltChalBound v.2.2
    SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_real realBr
      (fun ρ' v => Q_enc (envTl ρ') v) (40000 * ℓ + 2 ^ 29) := by
  intro Γ_enc Γ_mk P_enc P_mk P_real realCtE realBr Q_enc
  have hqRealCt : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) realCtE = false := by
    have hqk : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (aeadKEncExpr ℓ Pt C encT idOf) = false := rfl
    dsimp only [realCtE, Expr.wkTop1, qFree]; rw [qFree_renameM_eq, hqk, Bool.and_false]
  have hCt1 : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_real (saltLiftE hw0 C encT realCtE)
      (fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) (20000 * ℓ + 2 ^ 28) := by
    dsimp only [realCtE, saltLiftE]
    rw [(saltLiftKit ℓ Pt C encT w hw0 0).liftE_letE_eq _ _ hqRealCt,
      show (saltLiftKit ℓ Pt C encT w hw0 0).liftE (Expr.wkTop1 (Γ := Γ_mk) (aeadKEncExpr ℓ Pt C encT idOf)) =
        (saltLiftE hw0 C encT (aeadKEncExpr ℓ Pt C encT idOf)).renameM (wkTop1Ren (Γ := Γ_mk) (a := .prod derivedMsgKeysT (.prod slotAdT PlainT))) from saltLiftE_wkTop1 hw0 C encT _,
      saltLiftE_eq_kit (n := n)]
    refine (?_ : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
        P_real _ (fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) (0 + (20000 * ℓ + 2 ^ 28))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    exact SessOK.bind (a := .prod derivedMsgKeysT (.prod slotAdT PlainT)) (b := wireSaltCtT) (Qa := fun _ x => SlotAdBound (sessSendMaxSlot ℓ) x.2.1) (Qb := fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      (saltLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩)
        (fun ρ' hp _ => by dsimp only [Γ_mk, Γ_enc] at ρ'; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.1.1.2) (fun _ _ _ => le_refl 0))
      ((sessOK_wkTop1 (P := fun x : (Ty.prod derivedMsgKeysT (.prod slotAdT PlainT)).denote => SlotAdBound (sessSendMaxSlot ℓ) x.2.1)
        (Q := fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) (Γ := Γ_mk)
        (((saltLiftKit ℓ Pt C encT w hw0 n).liftE_aeadKEncExpr_ok_tight hWin hPtF hℓ hW idOf).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq
        (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)
  have hReply : SessOK (t := saltReplyAT ℓ Pt) w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_real
      (saltLiftE hw0 C encT (.inl (.some realCtE)))
      (fun _ r => (∀ o, r = .inl o → ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1) ∧ ∀ o, r = .inr o → False) (20000 * ℓ + 2 ^ 28) :=
    saltLiftE_inl_ok hw0 C encT (by dsimp only [qFree]; rw [hqRealCt])
      (saltLiftE_some_ok (Q := fun _ o => ∀ ct, o = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) hw0 C encT hqRealCt hCt1
        fun _ _ _ hct _ h => by injection h with h'; subst h'; exact hct)
      (fun _ _ _ ho => ⟨(fun _ h ct hct => by injection h with h'; subst h'; have hb : 9 * ct.1.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 := ho ct hct; have hl := Computational.Proofs.WordRAM.Session.FsSim2Ops.encode_wireSaltCtOfV_len ct; omega), (fun _ h => nomatch h)⟩)
  have hNewSt : SessOK (t := saltStAT ℓ Pt) w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_real
      (saltLiftE hw0 C encT (.pair (.fst (.var (.succ (.succ .zero)))) (.some (.pair (.fst (.var (.succ .zero))) realCtE)))) (fun _ st => LSaltChalBound st.2) (20000 * ℓ + 2 ^ 28) := by
    have hPairSt : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_real
        (saltLiftE hw0 C encT (.pair (.fst (.var (.succ .zero))) realCtE))
        (fun _ p => SlotAdBound (sessSendMaxSlot ℓ) p.1 ∧ WireSaltCtBound (24 * ℓ + 2 ^ 16) p.2) (0 + (20000 * ℓ + 2 ^ 28)) :=
      (saltLiftKit ℓ Pt C encT w hw0 n).liftE_pair (by dsimp only [qFree]; exact Bool.and_eq_false_iff.2 (Or.inr hqRealCt))
        (saltLiftE_ret_of_qFree hw0 C encT (e := .fst (.var (.succ .zero))) rfl (fun _ _ _ => trivial)
          (fun ρ' hp _ => by dsimp only [Γ_mk, Γ_enc] at ρ'; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.1.1.2) (fun _ _ _ => le_refl 0))
        hCt1
    have hSomeSt : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_real
        (saltLiftE hw0 C encT (.some (.pair (.fst (.var (.succ .zero))) realCtE)))
        (fun _ opt => LSaltChalBound opt) (0 + (20000 * ℓ + 2 ^ 28)) :=
      saltLiftE_some_ok hw0 C encT (by dsimp only [qFree]; exact Bool.and_eq_false_iff.2 (Or.inr hqRealCt)) hPairSt (fun _ _ _ h => h)
    have hBoolSt : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_real
        (saltLiftE hw0 C encT (.fst (.var (.succ (.succ .zero))))) (fun _ _ => True) 0 :=
      saltLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
    exact ((saltLiftKit ℓ Pt C encT w hw0 n).liftE_pair
      (by dsimp only [qFree]; exact Bool.and_eq_false_iff.2 (Or.inr (Bool.and_eq_false_iff.2 (Or.inr hqRealCt))))
      hBoolSt hSomeSt).conseq (fun _ h => h) (fun _ _ _ h => h.2) (by omega)
  exact ((saltLiftKit ℓ Pt C encT w hw0 n).liftE_pair (by dsimp only [qFree]; rw [hqRealCt]; rfl) hReply hNewSt).conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩) (by omega)

private theorem lSalt_enc_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let Γ_enc : List (Ty (atomicSig ℓ Pt)) := [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
    let encLifted : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_enc (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      saltLiftC hw0 C encT (saltCompileC C encT idOf (lSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])))
    let P_enc : Env Γ_enc → Prop := fun ρ => LSaltChalBound (envHd (envTl ρ)).2 ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1
    SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_enc encLifted
      (fun _ v => (∀ o, v.1 = .inl o → ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1) ∧ (∀ o, v.1 = .inr o → False) ∧ LSaltChalBound v.2.2)
      (2 ^ 20 + (2 ^ 16 + nBlocks ℓ * (90 * ℓ + 2 ^ 18) + (2 ^ 18 + (10000 * ℓ + 2 ^ 28))) + (40000 * ℓ + 2 ^ 29)) ∧
    ∃ X_enc : Env Γ_enc → Nat,
      CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) encLifted X_enc ∧
      ∀ ρ : Env Γ_enc, P_enc ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X_enc ρ ≤ 1210000 * ℓ + 2 ^ 31 := by
  intro Γ_enc encLifted P_enc; let _ := hPtL
  have hfin : GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) :=
    saltPadA_gsuppFinite' (ℓ := ℓ) (n := n) hw0 C encT
  let Γ_mk : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_enc
  let saltArgE : Expr (atomicFsOps ℓ Pt C encT) Γ_enc BV256 := .letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
  let prfQryC : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_enc derivedMsgKeysT :=
    saltLiftC hw0 C encT (.bind (.ret saltArgE) (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
  let idealArgE : Expr (atomicFsOps ℓ Pt C encT) Γ_mk slotAdT := .fst (.var (.succ .zero))
  let idealRetE : Expr (atomicFsOps ℓ Pt C encT) (wireSaltCtT :: Γ_mk) (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .pair (.inl (.some (.var .zero))) (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero))))
  let idealBr : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_mk (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .bind (.bind (.ret idealArgE) (saltLiftC hw0 C encT (compWkTop1 (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))))) (.ret idealRetE)
  let realCtE : Expr (atomicFsOps ℓ Pt C encT) Γ_mk wireSaltCtT := .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))) (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT idOf))
  let realBr : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_mk (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    saltLiftE hw0 C encT (.pair (.inl (.some realCtE)) (.pair (.fst (.var (.succ (.succ .zero)))) (.some (.pair (.fst (.var (.succ .zero))) realCtE))))
  have hEncEq : encLifted = .ite (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true)) (.ret (.pair (.inl .none) (.var (.succ .zero)))) (.bind prfQryC (.ite (.fst (.var (.succ (.succ .zero)))) idealBr realBr)) := rfl
  let Q_enc : Env Γ_enc → ((saltReplyAT ℓ Pt).denote × (saltStAT ℓ Pt).denote) → Prop := fun _ v =>
    (∀ o, v.1 = .inl o → ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1) ∧ (∀ o, v.1 = .inr o → False) ∧ LSaltChalBound v.2.2
  have hSomeBr : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env Γ_enc => P_enc ρ ∧ (Expr.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_enc .bool).eval ρ = true)
      (.ret (.pair (.inl .none) (.var (.succ .zero)))) Q_enc 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by
      dsimp only [Γ_enc] at ρ; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
      exact ⟨(fun o ho ct hct => by injection ho with ho'; subst ho'; cases hct), (fun _ ho => nomatch ho), hp.1.1⟩) (fun _ _ _ => le_refl 0)
  have hPrf := saltLiftC_querySaltPrf_ok (n := n) hw0 C encT hWin
    (P := fun ρ : Env Γ_enc => P_enc ρ ∧ (Expr.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_enc .bool).eval ρ = false)
    (s := saltArgE) rfl (fun _ _ _ => ⟨⟨trivial, trivial⟩, rfl⟩)
  let P_mk : Env Γ_mk → Prop := fun ρ' => (P_enc (envTl ρ') ∧ (Expr.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_enc .bool).eval (envTl ρ') = false) ∧ True
  have hIdealWkOK : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
      (fun ρ'' : Env (slotAdT :: Γ_mk) => ((P_mk (envTl ρ'') ∧ (Expr.fst (.var (.succ (.succ .zero))) : Expr (atomicFsOps ℓ Pt C encT) Γ_mk .bool).eval (envTl ρ'') = true) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ'')))
      (saltLiftC hw0 C encT (compWkTop1 (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
      (fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) (2 ^ 16 + nBlocks ℓ * (90 * ℓ + 2 ^ 18) + (2 ^ 18 + (10000 * ℓ + 2 ^ 28))) := by
    rw [saltLiftC_compWkTop1, saltLiftC_eq_kit (n := n)]
    exact (sessOK_wkTop1 (P := SlotAdBound (sessSendMaxSlot ℓ)) (Q := fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) (Γ := Γ_mk)
      ((saltLiftKit ℓ Pt C encT w hw0 n).liftC_sampleIdealComp_ok hWin hPtF hℓ hW)).conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl
  have hIdealOK : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env Γ_mk => P_mk ρ' ∧ (Expr.fst (.var (.succ (.succ .zero))) : Expr (atomicFsOps ℓ Pt C encT) Γ_mk .bool).eval ρ' = true)
      idealBr (fun ρ' v => Q_enc (envTl ρ') v) (0 + (2 ^ 16 + nBlocks ℓ * (90 * ℓ + 2 ^ 18) + (2 ^ 18 + (10000 * ℓ + 2 ^ 28))) + 0) :=
    SessOK.bind (a := wireSaltCtT) (b := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) (Qa := fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) (Qb := fun ρ' v => Q_enc (envTl ρ') v)
      (SessOK.bind (a := slotAdT) (b := wireSaltCtT) (Qa := fun _ a => SlotAdBound (sessSendMaxSlot ℓ) a) (Qb := fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
        (SessOK.ret _ _ (fun _ _ _ => trivial) (fun ρ' hp _ => by dsimp only [Γ_mk, Γ_enc] at ρ'; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.1.1.2) (fun _ _ _ => le_refl 0))
        hIdealWkOK)
      (SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩) (fun ρ3 hp _ => by
        dsimp only [Q_enc, idealRetE, Expr.eval]; dsimp only [Γ_mk, Γ_enc] at ρ3; rcases ρ3 with _ | ⟨ct, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
        have hctB : 9 * ct.1.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 := hp.2; have hlen := Computational.Proofs.WordRAM.Session.FsSim2Ops.encode_wireSaltCtOfV_len ct
        exact ⟨(fun o ho ct' hct' => by injection ho with ho'; subst ho'; injection hct' with hct''; subst hct''; simp only [Env.get_cons_zero]; omega), (fun _ ho => nomatch ho), ⟨hp.1.1.1.1.2, hp.2⟩⟩) (fun _ _ _ => le_refl 0))
  have hRealOK := lSalt_enc_real_ok (n := n) (qep := qep) (q := q) hWin hw0 hPtF hℓ hW C encT idOf
  have hFullEncOK : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_enc encLifted Q_enc
      (2 ^ 20 + (2 ^ 16 + nBlocks ℓ * (90 * ℓ + 2 ^ 18) + (2 ^ 18 + (10000 * ℓ + 2 ^ 28))) + (40000 * ℓ + 2 ^ 29)) := by
    rw [hEncEq]
    exact (sessOK_ite_max (Bb := 0) (b := (Expr.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_enc .bool))
      (fun ρ _ _ => by dsimp only [Γ_enc] at ρ; rcases ρ with _ | ⟨_, _ | ⟨⟨_, opt⟩, _⟩⟩; cases opt <;> exact ⟨⟨trivial, trivial⟩, le_refl 0⟩)
      hSomeBr (SessOK.bind (a := derivedMsgKeysT) (b := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) (Qa := fun _ _ => True) (Qb := Q_enc) hPrf
        (sessOK_ite_max (Bb := 0) (b := (Expr.fst (.var (.succ (.succ .zero))) : Expr (atomicFsOps ℓ Pt C encT) Γ_mk .bool)) (fun _ _ _ => ⟨trivial, le_refl 0⟩) hIdealOK hRealOK))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hAllOps := lSaltRedR_ops (Pt := Pt) (ℓ := ℓ) C encT idOf hw0 (fsQ q)
  simp only [fsCostedRedsInst, hℓ, ↓reduceIte] at hAllOps
  have hEncOps : CompOps fsOpB encLifted := hAllOps.2.1.2.1; rw [hEncEq] at hEncOps
  obtain ⟨X_wk, hWkSum, hWkLe⟩ := (saltLiftKit ℓ Pt C encT w hw0 n).compXBSum_compWkTop1_sampleIdealComp hWin hPtF hℓ hW (Γ := Γ_mk)
  rw [← saltLiftC_eq_kit (n := n)] at hWkSum
  let P_id : Env Γ_mk → Prop := fun ρ' => SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')).1 ∧ EnvFitsW w (aEnc ℓ Pt) ρ'
  obtain ⟨X_id1, hId1Sum, hId1Eq⟩ := compXBSum_bind_exists hfin (.ret idealArgE _ (fun _ => le_refl 0)) hWkSum P_id
    (fun _ a => SlotAdBound (sessSendMaxSlot ℓ) a ∧ ValFitsW w (aEnc ℓ Pt) slotAdT a) (fun _ => 1210000 * ℓ + 2 ^ 30)
    (fun ρ' hp a ha => by cases mem_gsupp_wireEval_ret ha; dsimp only [Γ_mk, Γ_enc] at ρ'; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1, hp.2.2.1.1⟩)
    (fun ρ' _ a ha => hWkLe (.cons a ρ') ha.1 ha.2)
  obtain ⟨X_id2, hId2Sum, hId2Eq⟩ := compXBSum_bind_exists hfin hId1Sum (.ret idealRetE _ (fun _ => le_refl 0)) P_id (fun _ _ => True) (fun _ => 0) (fun _ _ _ _ => trivial) (fun _ _ _ _ => le_refl 0)
  have hRealSum := compXBSum_le_dynX_of_fsOpB hWin.1 (fsSaltPadA ℓ Pt C encT w hw0 n) hfin (saltEC ℓ Pt C encT w hw0 n) realBr hEncOps.2.2.2.2.2
  let X_inner : Env Γ_mk → Nat := fun ρ' => if (Expr.fst (.var (.succ (.succ .zero))) : Expr (atomicFsOps ℓ Pt C encT) Γ_mk .bool).eval ρ' then X_id2 ρ' else dynX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) realBr ρ'
  have hInnerSum : CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) (.ite (.fst (.var (.succ (.succ .zero)))) idealBr realBr) X_inner :=
    .ite _ _ _ _ _ X_inner hId2Sum hRealSum fun ρ' => by change 0 + X_inner ρ' ≤ X_inner ρ'; rw [Nat.zero_add]
  have hPrfSum := compXBSum_le_dynX_of_fsOpB hWin.1 (fsSaltPadA ℓ Pt C encT w hw0 n) hfin (saltEC ℓ Pt C encT w hw0 n) prfQryC hEncOps.2.2.1
  let P_none : Env Γ_enc → Prop := fun ρ => (P_enc ρ ∧ (Expr.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_enc .bool).eval ρ = false) ∧ EnvFitsW w (aEnc ℓ Pt) ρ
  obtain ⟨X_none, hNoneSum, hNoneEq⟩ := compXBSum_bind_exists hfin hPrfSum hInnerSum P_none (fun _ mk => ValFitsW w (aEnc ℓ Pt) derivedMsgKeysT mk) (fun _ => 1210000 * ℓ + 2 ^ 30)
    (fun ρ hp mk hmk => hPrf.valFitsW (ρ := ρ) hp.1 hp.2 hmk)
    (fun ρ hp mk hmk => by
      dsimp only [X_inner]; cases hb : (Expr.fst (.var (.succ (.succ .zero))) : Expr (atomicFsOps ℓ Pt C encT) Γ_mk .bool).eval (.cons mk ρ)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hd : dynX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) realBr (.cons mk ρ) ≤ 40000 * ℓ + 2 ^ 29 :=
          hRealOK.dyn (.cons mk ρ) ⟨⟨hp.1, trivial⟩, hb⟩ ⟨hmk, hp.2⟩
        omega
      · simp only [↓reduceIte]; have hp_id : P_id (.cons mk ρ) := ⟨hp.1.1.2, ⟨hmk, hp.2⟩⟩
        rw [hId2Eq (.cons mk ρ) hp_id, hId1Eq (.cons mk ρ) hp_id]; omega)
  let X_enc : Env Γ_enc → Nat := fun ρ => if (Expr.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_enc .bool).eval ρ then 0 else X_none ρ
  have hEncSum : CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) encLifted X_enc := by
    rw [hEncEq]
    refine .ite _ _ _ _ _ X_enc (.ret _ _ (fun _ => le_refl 0)) hNoneSum fun ρ => ?_
    have hex0 : exprExtra (saltE ℓ Pt C encT w) (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_enc .bool) ρ = 0 := by
      dsimp only [Γ_enc] at ρ; rcases ρ with _ | ⟨_, _ | ⟨⟨_, opt⟩, _⟩⟩; cases opt <;> rfl
    rw [hex0, Nat.zero_add]
  refine ⟨hFullEncOK, X_enc, hEncSum, fun ρ hp hρ => ?_⟩
  dsimp only [X_enc]; cases hc : (Expr.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr (atomicFsOps ℓ Pt C encT) Γ_enc .bool).eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hNoneEq ρ ⟨⟨hp, hc⟩, hρ⟩]
    have hqle : dynX (fsSaltPadA ℓ Pt C encT w hw0 n) (fsSiteD (saltEC ℓ Pt C encT w hw0 n)) prfQryC ρ ≤ 2 ^ 20 := hPrf.dyn ρ ⟨hp, hc⟩ hρ; omega
  · simp only [↓reduceIte]; omega

end

private theorem lSalt_dec_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let Γ_dec : List (Ty (atomicSig ℓ Pt)) := [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
    let decLifted : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_dec (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      saltLiftC hw0 C encT (saltCompileC C encT idOf (lSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])))
    let P_dec : Env Γ_dec → Prop := fun ρ => LSaltChalBound (envHd (envTl ρ)).2 ∧ SlotAdBound (sessQueryMaxSlot ℓ n) (envHd ρ).1 ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd ρ).2
    SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_dec decLifted
      (fun _ v => (∀ o, v.1 = .inl o → False) ∧ LSaltChalBound v.2.2) (350 * sessQueryMaxSlot ℓ n + 3000 * ℓ + 2 ^ 28) ∧
    CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) decLifted
      (dynX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) decLifted) := by
  intro Γ_dec decLifted P_dec; let _ := hPtL
  let Γ_sw := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: saltRedStTy (Pt := Pt) ℓ :: [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]
  let eqChSw := eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw) (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
  let eqSaltSw := eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw) (.snd (.snd (.var .zero))) (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)))
  let guardE := saltCompileE C encT idOf (orE C clampedProtoSignalCodec ℓ encT idOf 1 (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw) (.not eqSaltSw))
  have hqEqCh := qFree_compile_eqChalSomeE_salt C encT idOf (Γ := Γ_sw) (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
  have hqOr1 : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (saltCompileE C encT idOf (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw)) = false := by
    have h1 : saltCompileE C encT idOf (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw) =
        .ite (.fst (.var (.succ .zero))) (.bool true) (saltCompileE C encT idOf eqChSw) := rfl
    rw [h1]; dsimp only [qFree]; rw [hqEqCh]; simp
  have hqGuard : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) guardE = false := by
    have h2 : guardE = .ite (saltCompileE C encT idOf (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw))
        (.bool true) (saltCompileE C encT idOf (.not eqSaltSw)) := rfl
    rw [h2]; dsimp only [qFree]; rw [hqOr1]; simp
  have hOr1OK := saltLiftE_or_sessOK (n := n) hw0 C encT (P := P_dec) (e₁ := (.fst (.var (.succ .zero)) : Expr _ Γ_dec .bool)) (e₂ := saltCompileE C encT idOf eqChSw)
    (saltLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
    (saltLiftE_compile_eqChalSomeE_ok hWin hw0 hPtF hℓ hW C encT idOf (Γ := Γ_sw) (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
      (P := P_dec) rfl rfl rfl
      (fun ρ hp _ => by dsimp only [Γ_sw, mapPureCtx, mapTy, swBaseTy, slotAdTy, lctTy, wireTagTy, saltRedStTy, chalOptTy, chalPairTy] at ρ; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨trivial, rfl, hp.1⟩)
      (fun ρ _ hp _ => by dsimp only [Γ_sw, mapPureCtx, mapTy, swBaseTy, slotAdTy, lctTy, wireTagTy, saltRedStTy, chalOptTy, chalPairTy] at ρ; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨trivial, rfl, hp.2.1, trivial, rfl, hp.2.2⟩))
    hqOr1
  let notSaltA : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool :=
    .not (.letE (.pair (.snd (.snd (.var .zero))) (.letE (.fst (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))) (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
  have hNotSaltOK : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_dec (saltLiftE hw0 C encT notSaltA) (fun _ _ => True) (2 ^ 16) :=
    saltLiftE_ret_of_qFree hw0 C encT rfl
      (fun ρ _ _ => by dsimp only [Γ_dec] at ρ; cases ρ with | cons qv _ => exact ⟨⟨trivial, trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial, (Computational.Proofs.WordRAM.Session.FsSim2Ops.bv256Eq_op_ok (Pt := Pt) hWin hℓ hW C encT qv.2.2 qv.1.2.2.2.2.1).1⟩⟩)
      (fun _ _ _ => trivial)
      (fun ρ _ _ => by
        dsimp only [Γ_dec] at ρ; cases ρ with | cons qv _ =>
          have hb := (Computational.Proofs.WordRAM.Session.FsSim2Ops.bv256Eq_op_ok (Pt := Pt) hWin hℓ hW C encT qv.2.2 qv.1.2.2.2.2.1).2
          dsimp only [notSaltA, eqSaltExpr, saltOfSlotAdExpr, opPure, exprWork, Expr.eval, saltOpX]; simp only [Env.get_cons_zero]; omega)
  let or1A : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool := .ite (.fst (.var (.succ .zero))) (.bool true) (saltCompileE C encT idOf eqChSw)
  have hGuardOK : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_dec (saltLiftE hw0 C encT guardE) (fun _ _ => True) (400 * ℓ + 2 ^ 26 + 2 ^ 16) := by
    change SessOK _ _ _ _ P_dec (saltLiftE hw0 C encT (.ite or1A (.bool true) notSaltA)) _ _
    exact (saltLiftE_or_sessOK (n := n) hw0 C encT hOr1OK hNotSaltOK hqGuard).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  let Q_dec : Env Γ_dec → ((saltReplyAT ℓ Pt).denote × (saltStAT ℓ Pt).denote) → Prop := fun _ v => (∀ o, v.1 = .inl o → False) ∧ LSaltChalBound v.2.2
  let saltArgD : Expr (atomicFsOps ℓ Pt C encT) Γ_dec BV256 := .letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
  let Γ_dmk : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_dec
  let decKE_E : Expr (atomicFsOps ℓ Pt C encT) Γ_dmk (.opt PlainT) := .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))) (Expr.wkTop1 (aeadKDecExpr ℓ Pt C encT idOf))
  have hqDecKE : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) decKE_E = false := by
    have hqKDec : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (aeadKDecExpr ℓ Pt C encT idOf) = false := by
      have h : ∀ (a b c d e f : Bool), c = false → ((a && b) && (((c && d) && e) && f)) = false := by intro _ _ c _ _ _ hc; subst hc; simp
      exact h _ _ _ _ _ _ rfl
    dsimp only [decKE_E, Expr.wkTop1, qFree]; rw [qFree_renameM_eq, hqKDec, Bool.and_false]
  have hDecKE_OK : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) (fun ρ' : Env Γ_dmk => P_dec (envTl ρ') ∧ True)
      (saltLiftE hw0 C encT decKE_E) (fun _ _ => True) (350 * sessQueryMaxSlot ℓ n + 2000 * ℓ + 2 ^ 27) := by
    dsimp only [decKE_E, saltLiftE]
    rw [(saltLiftKit ℓ Pt C encT w hw0 0).liftE_letE_eq _ _ hqDecKE,
      show (saltLiftKit ℓ Pt C encT w hw0 0).liftE (Expr.wkTop1 (Γ := Γ_dmk) (aeadKDecExpr ℓ Pt C encT idOf)) =
        (saltLiftE hw0 C encT (aeadKDecExpr ℓ Pt C encT idOf)).renameM (wkTop1Ren (Γ := Γ_dmk) (a := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT))) from saltLiftE_wkTop1 hw0 C encT _]
    refine (?_ : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
        (fun ρ' : Env Γ_dmk => P_dec (envTl ρ') ∧ True) _ (fun _ _ => True) (0 + (350 * sessQueryMaxSlot ℓ n + 2000 * ℓ + 2 ^ 27))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    exact SessOK.bind (a := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)) (b := .opt PlainT)
      (Qa := fun _ x => SlotAdBound (sessQueryMaxSlot ℓ n) x.2.1 ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) x.2.2) (Qb := fun _ _ => True)
      (saltLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩)
        (fun ρ' hp _ => by dsimp only [Γ_dmk, Γ_dec] at ρ'; rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.2) (fun _ _ _ => le_refl 0))
      ((sessOK_wkTop1 (P := fun x : (Ty.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)).denote => SlotAdBound (sessQueryMaxSlot ℓ n) x.2.1 ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) x.2.2)
        (Q := fun _ _ => True) (Γ := Γ_dmk)
        (((saltLiftKit ℓ Pt C encT w hw0 n).liftE_aeadKDecExpr_ok hWin hPtF hℓ hW idOf (sessQueryMaxSlot ℓ n) le_rfl).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq
        (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)
  have hAcceptOK : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) P_dec
      (saltLiftC hw0 C encT (.bind (.bind (.ret saltArgD) (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero)))) (.ret (.pair (.inr decKE_E) (.var (.succ (.succ .zero)))))))
      Q_dec (2 ^ 20 + (350 * sessQueryMaxSlot ℓ n + 2000 * ℓ + 2 ^ 27)) := by
    refine SessOK.bind (a := derivedMsgKeysT) (b := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) (Qa := fun _ _ => True) (Qb := Q_dec)
      (saltLiftC_querySaltPrf_ok hw0 C encT hWin rfl (fun _ _ _ => ⟨⟨trivial, trivial⟩, rfl⟩)) ?_
    have hInrDec : SessOK (t := saltReplyAT ℓ Pt) w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
        (fun ρ' : Env Γ_dmk => P_dec (envTl ρ') ∧ True) (saltLiftE hw0 C encT (.inr decKE_E))
        (fun _ r => ∀ o, r = .inl o → False) (350 * sessQueryMaxSlot ℓ n + 2000 * ℓ + 2 ^ 27) :=
      saltLiftE_inr_ok hw0 C encT hqDecKE hDecKE_OK (fun _ _ _ _ _ ho => nomatch ho)
    have hStDec : SessOK (t := saltStAT ℓ Pt) w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
        (fun ρ' : Env Γ_dmk => P_dec (envTl ρ') ∧ True) (saltLiftE hw0 C encT (.var (.succ (.succ .zero))))
        (fun _ st => LSaltChalBound st.2) 0 :=
      saltLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
        (fun ρ' hp _ => by dsimp only [Γ_dmk, Γ_dec] at ρ'; rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.1.1) (fun _ _ _ => le_refl 0)
    exact ((saltLiftKit ℓ Pt C encT w hw0 n).liftE_pair
      (by dsimp only [qFree]; exact Bool.and_eq_false_iff.2 (Or.inl hqDecKE))
      hInrDec hStDec).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hAllOps := lSaltRedR_ops (Pt := Pt) (ℓ := ℓ) C encT idOf hw0 (fsQ q); simp only [fsCostedRedsInst, hℓ, ↓reduceIte] at hAllOps
  have hDecEq : decLifted = saltLiftC hw0 C encT (.ite guardE (.ret (.pair (.inr .none) (.var (.succ .zero))))
      (.bind (.bind (.ret saltArgD) (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
        (.ret (.pair (.inr decKE_E) (.var (.succ (.succ .zero))))))) := rfl
  refine ⟨?_,
    compXBSum_le_dynX_of_fsOpB hWin.1 (fsSaltPadA ℓ Pt C encT w hw0 n) (saltPadA_gsuppFinite' (ℓ := ℓ) (n := n) hw0 C encT) (saltEC ℓ Pt C encT w hw0 n) decLifted hAllOps.2.1.2.2⟩
  rw [hDecEq]
  refine (?_ : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
      P_dec _ Q_dec ((400 * ℓ + 2 ^ 26 + 2 ^ 16) + max 0 (2 ^ 20 + (350 * sessQueryMaxSlot ℓ n + 2000 * ℓ + 2 ^ 27)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine saltLiftC_ite_sessOK hw0 C encT hqGuard hGuardOK ?_ hAcceptOK
  exact SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by dsimp only [Γ_dec] at ρ; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨(fun _ ho => nomatch ho), hp.1⟩) (fun _ _ _ => le_refl 0)

theorem serStep_lSalt_aux {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {ℓ w n q : ℕ} (hWin : RAMWordWindow w) (hPtL : LawfulBitCodec Pt)
    (C : Crypto) (encT : Pt → PublicKey) (E : ExtCode (atomicFsOps ℓ Pt C encT))
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))))
    (RL : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool)
    (hlS : ∀ offs dst o, ((Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w E EC RL.handle) offs dst o).length = compLen E EC RL.handle)
    (t : (SlotG Pt ℓ).Domain) (st : RL.σ.denote)
    (hpost : ∀ v ∈ gsupp (fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))) (fsSaltPadA ℓ Pt C encT w (pos_of_ramWordWindow hWin) n)
        (wireEval RL.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
      match t with
      | .inl _ => match v.1 with | .inl o => ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤ 48 * ℓ + 2 ^ 24 | .inr _ => False
      | .inr _ => match v.1 with | .inl _ => False | .inr _ => True) :
    let hw0 := pos_of_ramWordWindow hWin; let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) hI
    let A := fsSaltPadA ℓ Pt C encT w hw0 n; let cc := fsSlotCC ℓ Pt w hw0 n q
    let ws := (advWire ℓ Pt SaltPrfG (gameOf (SlotG Pt ℓ)) () ()).withBridge (wireBridgeT I_pad)
    ∃ (P_out : (slotOtccaCodec ℓ Pt).R.denote → Prop) (Out : List Bool → (slotOtccaCodec ℓ Pt).R.denote → Prop),
      (∀ v ∈ gsupp I_pad A (wireEval RL.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))), P_out v.1) ∧
      Computational.Proofs.WordRAM.Session.SpkExtCode.SerNatOKP (spec := Computational.Proofs.WordRAM.Compile.Interface.wireSpec I_pad)
        w RAMMacros.none (aEnc ℓ Pt)
        (Computational.Proofs.WordRAM.Compile.CompileRed.compilePhase w E EC (nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q)).step RL.handle)
        (cc.desLen (slotOtccaCodec ℓ Pt).Q + 5 + compLen E EC RL.handle + 7 + 2) (cc.serLen (slotOtccaCodec ℓ Pt).R) (fsHB ℓ n)
        (Hmax (fsHB ℓ n) (fsDelta ℓ n q) (fsQ q)) cc.tS (slotOtccaCodec ℓ Pt).R P_out
        (fun c => Computational.Proofs.WordRAM.Compile.Interface.Repr w (aEnc ℓ Pt) (fsHB ℓ n) (c.data.regs Computational.Proofs.WordRAM.Compile.Interface.regHp) c.data.mem
          (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) (c.data.mem (fsFB ℓ n + 1))) Out ∧
      ∀ bs v, v ∈ gsupp I_pad A (wireEval RL.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) → Out bs v.1 → ws.game.decR t bs = (slotOtccaCodec ℓ Pt).rdec t v.1 := by
  intro hw0 hI I_pad _ _ A cc ws
  rcases t with ⟨a, m⟩ | ⟨a, c⟩
  · obtain ⟨hSer, hDec⟩ := serStep_slot_inl hI hWin hPtL E EC RL hlS a m (Δ := fsDelta ℓ n q) (n := n) (q := q)
    exact ⟨_, _, hpost, hSer, fun bs v hv hO => hDec bs v.1 (hpost v hv) hO⟩
  · obtain ⟨hSer, hDec⟩ := serStep_slot_inr hI hWin hPtL E EC RL hlS a c (Δ := fsDelta ℓ n q) (n := n) (q := q)
    exact ⟨_, _, hpost, hSer, fun bs v hv hO => hDec bs v.1 (hpost v hv) hO⟩

private theorem lSalt_step_combine {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey)
    (ec : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)))
    (dc : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)))
    (X_enc : Env [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] → Nat)
    (hEncOK : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] => LSaltChalBound (envHd (envTl ρ)).2 ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1) ec
      (fun _ v => (∀ o, v.1 = .inl o → ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1) ∧ (∀ o, v.1 = .inr o → False) ∧ LSaltChalBound v.2.2)
      (2 ^ 20 + (2 ^ 16 + nBlocks ℓ * (90 * ℓ + 2 ^ 18) + (2 ^ 18 + (10000 * ℓ + 2 ^ 28))) + (40000 * ℓ + 2 ^ 29)))
    (hEncSum : CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) ec X_enc)
    (hEncLe : ∀ ρ : Env [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q], (LSaltChalBound (envHd (envTl ρ)).2 ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1) → EnvFitsW w (aEnc ℓ Pt) ρ → X_enc ρ ≤ 1210000 * ℓ + 2 ^ 31)
    (hDecOK : SessOK w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] => LSaltChalBound (envHd (envTl ρ)).2 ∧ SlotAdBound (sessQueryMaxSlot ℓ n) (envHd ρ).1 ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd ρ).2) dc
      (fun _ v => (∀ o, v.1 = .inl o → False) ∧ LSaltChalBound v.2.2) (350 * sessQueryMaxSlot ℓ n + 3000 * ℓ + 2 ^ 28))
    (hDecSum : CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) dc
      (dynX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) dc)) :
    let hdl : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      Comp.caseSum (Γ := [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) (.var (.succ .zero)) ec dc
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    ∃ X_handle : Env [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] → Nat,
      CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) hdl X_handle ∧
      ∀ t s, Q_in t → LSaltReach (Pt := Pt) ℓ w 0 s →
        compFitsW w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) hdl (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ∧
        X_handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q - 2 ^ 20 ∧
        ∀ v ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) (wireEval hdl (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          (match t with
           | .inl _ => match v.1 with
             | .inl o => ∀ ct, o = some ct → (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1
             | .inr _ => False
           | .inr _ => match v.1 with | .inl _ => False | .inr _ => True) ∧
          LSaltReach (Pt := Pt) ℓ w 0 v.2 := by
  intro hdl Q_in
  let X_dec := dynX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltSiteD ℓ Pt C encT w hw0 n) dc
  let X_handle : Env [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] → Nat := fun ρ =>
    match (envHd (envTl ρ)) with | .inl x => X_enc (.cons x ρ) | .inr y => X_dec (.cons y ρ)
  have hHandleSum : CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) hdl X_handle :=
    .caseSum (.var (.succ .zero)) ec dc X_enc X_dec X_handle hEncSum hDecSum fun ρ => by
      rcases ρ with _ | ⟨_, _ | ⟨qv, _⟩⟩; cases qv <;> exact Nat.le_of_eq (Nat.zero_add _)
  refine ⟨X_handle, hHandleSum, fun t s hQt ⟨hsFit, hChal⟩ => ?_⟩
  have hqFit := valFitsW_slotQenc hWin hℓ hW t hQt.1 hQt.2
  rcases t with ⟨a, m⟩ | ⟨a, c⟩
  · let ρ1 : Env (.prod slotAdT PlainT :: [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) := .cons (slotAdV a, m) (.cons s (.cons (.inl (slotAdV a, m)) .nil))
    have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 := ⟨hqFit, hsFit, hqFit, trivial⟩
    have hp1 : LSaltChalBound s.2 ∧ SlotAdBound (sessSendMaxSlot ℓ) (slotAdV a) := ⟨hChal, slotQueryFit_enc_bound a m hQt.1⟩
    refine ⟨⟨trivial, hEncOK.fits ρ1 hp1 hρ1⟩, (hEncLe ρ1 hp1 hρ1).trans (by unfold fsOtherXMax; omega), fun v hv => ?_⟩
    have hv' : v ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) (wireEval ec ρ1) := hv
    have hvFit := hEncOK.valFitsW (ρ := ρ1) hp1 hρ1 hv'; have hpv := hEncOK.post ρ1 hp1 hρ1 v hv'
    rcases v with ⟨o | o, _⟩
    · exact ⟨hpv.1 o rfl, hvFit.2, hpv.2.2⟩
    · exact (hpv.2.1 o rfl).elim
  · have hdcB := slotQueryFit_dec_bound a c hQt.1
    let ρ1 : Env (.prod slotAdT wireSaltCtT :: [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) := .cons (slotAdV a, wireSaltCtV c) (.cons s (.cons (.inr (slotAdV a, wireSaltCtV c)) .nil))
    have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 := ⟨hqFit, hsFit, hqFit, trivial⟩
    have hp1 : LSaltChalBound s.2 ∧ SlotAdBound (sessQueryMaxSlot ℓ n) (slotAdV a) ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) (wireSaltCtV c) := ⟨hChal, hdcB.1, hdcB.2⟩
    refine ⟨⟨trivial, hDecOK.fits ρ1 hp1 hρ1⟩, (hDecOK.dyn ρ1 hp1 hρ1).trans (by unfold sessQueryMaxSlot fsOtherXMax; omega), fun v hv => ?_⟩
    have hv' : v ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) (wireEval dc ρ1) := hv
    have hvFit := hDecOK.valFitsW (ρ := ρ1) hp1 hρ1 hv'; have hpv := hDecOK.post ρ1 hp1 hρ1 v hv'
    rcases v with ⟨o | o, _⟩
    · exact (hpv.1 o rfl).elim
    · exact ⟨trivial, hvFit.2, hpv.2⟩

theorem lSalt_step_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let RL0 := fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf))
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    ∃ X_handle : Env [RL0.σ, (slotOtccaCodec ℓ Pt).Q] → Nat,
      CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n) RL0.handle X_handle ∧
      ∀ t s, Q_in t → LSaltReach (Pt := Pt) ℓ w 0 s →
        compFitsW w (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n) RL0.handle
          (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ∧
        X_handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q - 2 ^ 20 ∧
        ∀ v ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
          (wireEval RL0.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          (match t with
           | .inl _ => match v.1 with
             | .inl o => ∀ ct, o = some ct →
                 (BitCodec.encode (wireSaltCtOfV (Pt := Pt) (ℓ := ℓ) ct)).length ≤ 48 * ℓ + 2 ^ 23 - 1
             | .inr _ => False
           | .inr _ => match v.1 with | .inl _ => False | .inr _ => True) ∧
          LSaltReach (Pt := Pt) ℓ w 0 v.2 := by
  intro RL0 Q_in
  obtain ⟨hEncOK, X_enc, hEncSum, hEncLe⟩ := lSalt_enc_ok (n := n) (qep := qep) (q := q) hWin hw0 hPtL hPtF hℓ hW C encT idOf
  obtain ⟨hDecOK, hDecSum⟩ := lSalt_dec_ok (n := n) (qep := qep) (q := q) hWin hw0 hPtL hPtF hℓ hW C encT idOf
  exact lSalt_step_combine (qep := qep) (q := q) hWin hw0 hℓ hW C encT _ _ X_enc hEncOK hEncSum hEncLe hDecOK hDecSum

end LSaltPhasesAndSim

section
attribute [local irreducible] wireEval

/-- **Pure runtime projection (`CompXBSum`) for `lSaltRed` (`#32`)** for `SessionTouchedLWire`. -/
public theorem lSalt_step_runtime {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let cd := fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG I_R
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let A := fsSaltPadA ℓ Pt C encT w hw0 n
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    let RL := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (reSampR (fsSampFn ℓ Pt w hw0)
        (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).lSaltRed)
    (compReq cd.lSaltRed.E cd.lSaltRed.EC RL.init ≤ 28000 ∧
      compReq cd.lSaltRed.E cd.lSaltRed.EC RL.handle ≤ 28000 ∧
      compReq cd.lSaltRed.E cd.lSaltRed.EC RL.finish ≤ 28000) ∧
    (35 * (2 * RL.init.cost + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q ∧
      35 * (2 * RL.handle.cost + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q ∧
      35 * (2 * RL.finish.cost + 100) + fsOtherTD ℓ n + fsOtherXMax ℓ n q ≤ fsDelta ℓ n q) ∧
    ∃ (Reach : ℕ → RL.σ.denote → Prop)
      (XI : Env [.unit] → ℕ) (XS : Env [RL.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ)
      (XF : Env [RL.σ, .bool] → ℕ),
      CompXBSum A cd.lSaltRed.E cd.lSaltRed.EC RL.init XI ∧
      CompXBSum A cd.lSaltRed.E cd.lSaltRed.EC RL.handle XS ∧
      CompXBSum A cd.lSaltRed.E cd.lSaltRed.EC RL.finish XF ∧
      XI (.cons () .nil) ≤ fsOtherXMax ℓ n q ∧
      (∀ rem t st, Q_in t → Reach (rem + 1) st →
        XS (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q) ∧
      (∀ rem st b, Reach rem st → XF (.cons st (.cons b .nil)) ≤ fsOtherXMax ℓ n q) ∧
      compFitsW w (aEnc ℓ Pt) A RL.init (.cons () .nil) ∧
      (∀ rem t st, Q_in t → Reach (rem + 1) st →
        compFitsW w (aEnc ℓ Pt) A RL.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ rem st b, Reach rem st →
        compFitsW w (aEnc ℓ Pt) A RL.finish (.cons st (.cons b .nil))) ∧
      (∀ v ∈ gsupp I_pad A (wireEval RL.init (.cons () .nil)), Reach (fsQ q) v.2) ∧
      (∀ rem t st, rem < fsQ q → Q_in t → Reach (rem + 1) st →
        ∀ v ∈ gsupp I_pad A (wireEval RL.handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          FsSimSlotBase.SlotRespOK ℓ t v.1 ∧
          2 * (5 + (Computational.Proofs.WordRAM.Session.FsPhaseCodec.slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          Reach rem v.2) := by
  intro hw0 cd hI I_R I_pad _ _ A Q_in RL; let idOf := idsOf idA idB
  have hRL : RL = fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (reSampR (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf)) := by
    dsimp only [RL]; simp only [fsCostedRedsInst, hℓ, ↓reduceIte]; rfl
  rw [hRL]
  have hCosts := lSalt_phase_costs hw0 hℓ C encT idOf
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hWin.1 C encT
  have hExtRC := saltEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n) hw0 C encT
  have hInit := lSalt_init_ok (ℓ := ℓ) (n := n) hw0 hPtL hWin C encT idOf
  have hFin := lSalt_finish_ok (ℓ := ℓ) (n := n) hw0 hPtL hWin C encT idOf
  obtain ⟨X_handle, hHandleSum0, hStepPost⟩ := lSalt_step_ok (n := n) (qep := qep) (q := q) hWin hw0 hPtL hPtF hℓ hW C encT idOf
  refine ⟨⟨(compReq_le_nodes _ _ (by decide : 4 ≤ 7) hExtR hExtRC _).trans ((Nat.mul_le_mul_left 7 (lSalt_init_nodes hw0 C encT idOf)).trans (by decide)),
      (compReq_le_nodes _ _ (by decide : 4 ≤ 7) hExtR hExtRC _).trans ((Nat.mul_le_mul_left 7 (lSalt_handle_nodes hw0 C encT idOf)).trans (by decide)),
      (compReq_le_nodes _ _ (by decide : 4 ≤ 7) hExtR hExtRC _).trans ((Nat.mul_le_mul_left 7 (lSalt_finish_nodes hw0 C encT idOf)).trans (by decide))⟩,
    ⟨by have hc := hCosts.1; dsimp only [I_R]; unfold fsOtherTD fsOtherXMax fsDelta; omega,
      by have hc := hCosts.2.1; dsimp only [I_R]; unfold fsOtherTD fsOtherXMax fsDelta; omega,
      by have hc := hCosts.2.2; dsimp only [I_R]; unfold fsOtherTD fsOtherXMax fsDelta; omega⟩,
    LSaltReach (Pt := Pt) ℓ w, _, X_handle, _, hInit.1.choose_spec.1, hHandleSum0, hFin.1.choose_spec.1,
    hInit.1.choose_spec.2.trans (by unfold fsOtherXMax; omega),
    fun _ t s hQt hR => ((hStepPost t s hQt hR).2.1).trans (Nat.sub_le _ _),
    fun _ s b _ => (hFin.1.choose_spec.2 _).trans (by unfold fsOtherXMax; omega),
    hInit.2.1, fun _ t s hQt hR => (hStepPost t s hQt hR).1, fun _ s b hR => hFin.2 s b hR.1,
    fun v hv => hInit.2.2 (fsQ q) v (by with_reducible exact hv),
    fun _ t st _ hQt hR v hv => by
      obtain ⟨hresp, hR'⟩ := (hStepPost t st hQt hR).2.2 v (by with_reducible exact hv)
      rcases t with te | _
      · rcases v with ⟨o | o, _⟩
        · refine ⟨?_, Computational.Proofs.WordRAM.Session.FsSimLWireBase.slotRT_inl_tS_ok (ℓ := ℓ) (q := q) w o (fun ct hct => (hresp ct hct).trans (by omega)), hR'⟩
          dsimp only [FsSimSlotBase.SlotRespOK, fsSlotAnsCap]
          cases o with
          | none => change 1 ≤ 48 * ℓ + 2 ^ 23; omega
          | some ct => change (true :: BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23; rw [List.length_cons]; have := hresp ct rfl; omega
        · exact False.elim hresp
      · rcases v with ⟨o | o, _⟩
        · exact False.elim hresp
        · exact ⟨trivial, Computational.Proofs.WordRAM.Session.FsSimLWireBase.slotRT_inr_tS_ok (ℓ := ℓ) (q := q) w o, hR'⟩⟩

end

end Computational.Proofs.WordRAM.Session.FsSimLSaltInst
