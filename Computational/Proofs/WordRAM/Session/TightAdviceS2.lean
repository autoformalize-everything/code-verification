/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem type
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem type
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import SessChainBudget / Red1StaticCap / Red2StaticCap appear in exported theorem type
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizePhase
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Session.AbstractBoundCollapse
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceQC
import Computational.Proofs.WordRAM.Session.TightAdviceWeight

/-!
# Tight Static Advice Caps for All 9 `fs` Reductions (`TightAdviceS2`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Proves `dynFsCompiledReds_tight36`: all 9 fields of `DynIdsTransducers.dynFsCompiledReds` satisfy
their `SessChainBudget.tight36` tiers:
* **XS** (`B ≤ 100M`, `L ≤ 140k`): `pubRed`, `slotSaltRed`, `lSaltRed`, `slotWireRed`, `lWireRed`.
* **S** (`B ≤ 180M`, `L ≤ 300k`): `prgRedZero`, `multiRed`, `prgRedAuth`, `multiRedAuth`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.E2E.RAM (FsPubG SaltPrfG SlotG WireG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open MainSecurity (BitCodec RAMInstr RAMWidthOK RAMWordWindow ramTime ramTimeK)
open ReductionDsl (AtomicBaseUnif AtomicPureOp B BV256 Comp CostedReduction Expr GameCodec IdKey
  Iface OTCCATag Ops PlainT PtT Sig TwoStageCostedReduction Ty U32 U64 atomicFsOps
  atomicPureOps atomicSig bits coinOnlyBaseIface fig8HdrT fig8PubAdT fsSendStT
  fsRrT fsaeadPubCodec fsaeadPubTargetIface fsaeadRatchetCodec lctT lpubT
  saltPrfTargetIface slotAdT slotOtccaCodec slotOtccaTargetIface wireOtccaTargetIface wireSaltCtT
  wireSignalHdrT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.TightAdviceS2

open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness fsPubRedAtomic
  lSaltMacroBundle lWireMacroBundle multiMacroBundle prgZeroMacroBundle pubMacroBundle
  slotSwMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle castHandlePre
  castResume compWkTop1 compilePureComp compilePureRed compilePureTwoStageRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec lPubOfExpr
  sampleIdealComp sampleMsgKeyComp)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest RestQ TEmbed liftC qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb fsCov padRestC padRestL primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompM astExprM macroLenSpec opWSpec)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW exprLitW wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps compOpW
  exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_finLoad sp_pairLoad sp_serPre
  sp_stStore)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl_bnd_K compSz loopBase_extR')
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdLoadCode finGlue preLoadCode resGlue
  splitCode store3Code)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR QueryW SampCode SampL
  SampR SampW asmExtCodeC asmExtRC asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_R
  concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extR)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono queriesIn_inlR queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode rC rI rN rSB rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (finLoadCode pairLoadCode regC regSt regT regX
  serPreCode stStoreCode)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampC reSampI reSampR
  reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSamplersR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Native.Code (blobLen wrConst_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_loopC sp_navCode sp_nwSerCode
  sp_putBit sp_rdBit sp_wrConst sp_wrConstSeq)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode_length nwSerPost nwSerPre
  wrConstSeq_length)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPtDesCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (fsaeadPubChalSer regQ_ge13
  saltPrfChalSer sessDomSer slotOtccaChalSer tyFlat)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (ratchetCostBudgetN_mono)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdOf dynExtOps dynInTy
  elimDynComp elimDynRed elimDynRed2 liftStaticC liftStaticE prependIdsRed pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedExt
  dynFsLWireRed dynFsLWireRedExt dynFsMultiRed dynFsMultiRedAuth dynFsMultiRedAuthExt
  dynFsMultiRedExt dynFsPrgRedAuth dynFsPrgRedAuthExt dynFsPrgRedZero dynFsPrgRedZeroExt
  dynFsSlotSaltRed dynFsSlotSaltRedExt dynFsSlotWireRed dynFsSlotWireRedExt
  fsLSaltRedAtomicExt fsLWireRedAtomicExt fsMultiRedAtomicExt fsMultiRedAuthAtomicExt
  fsPrgRedAuthAtomicExt fsPrgRedZeroAtomicExt fsSlotSaltRedAtomicExt fsSlotWireRedAtomicExt
  hybOpMacroExt hybOpsOf lSaltMacroBundleExt lWireMacroBundleExt liftStaticRed
  multiMacroBundleExt prgZeroMacroBundleExt slotSwMacroBundleExt swOpMacroExt swOpsOf)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst dynFsCompiledReds
  dynFsPubCC dynFsSlotCC dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (sLayPtDesCodeCap_length)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen
  flatSer_len_eq handlePCN_caps initPCN_caps nativeRC_pcCaps navCode_length navLen navStepsLen
  primW_codeQueryN sLayPtDesLen_eq sLayPtPlainLen sp_flatSer sp_phaseDesCode sp_prefixedFlatSer
  sp_sLayPtDesCode sp_sLayPtDesCodeCap)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code FsAdv2Code fsLiftRest1
  fsLiftRest2 fsPadIface fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN copyBitsFromBlob
  copyBitsFromBlob_length fin2PCN fsCoinQC fsCovPrimCode fsDst fsFB fsHB fsOtherXMax
  fsPrimAnsCap fsPubAnsCap fsPubXMax fsRatchet2StageRC fsRatchetPreBitTSer fsSlotAnsCap
  fsWireAnsCap fsaeadPubQC nativeRC2 prePCN resPCN saltPrfQC slotOtccaQC wireByte66Step
  wireByte66Step_length wireBytesVec66SerCode wireOtccaChalSerCode wireOtccaChalSerCode_length
  wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_L fsAdvSampCode_R
  fsAdvSampCode_W fsCoinSampCode fsCoinSampCode_L fsCoinSampCode_R fsCoinSampCode_W fsEMF
  fsEMF0_extR redOps_compilePureRed sumInl_extR)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI assoc6Code assocSumCode
  assocSumInlArm assocSumInlInrArm assocSumInrArm flatNSer fsCrOptTSer fsPubRTSer fsRatchetQL_adm
  fsRatchetRTSer fsRecvStTSer noWriteReg nwTSerCode nwTSerCode_length ofNSerI phaseDesAssoc6Code
  phaseDesAssoc6Len phaseDesLen singlePhaseCodecCode slotRTSer sumL6 tserList
  tserListPre tserListStep tserOpt tserPrefixed tserProd tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR fsLiftCoin2R fsSampFn
  slotOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core (compLitW_eq_ast compOpW_eq_ast
  compOps_of_opW_zero compSQWeight_eq_ast exprLitW_eq_ast exprOpW_eq_ast exprOps_of_opW_zero
  litWSpec macroCompLen_eq_ast macroExprLen_eq_ast)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap Red2StaticCap
  SessChainBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (ExtOpLen QueryLBy
  asmExtCodeC_extCodeCLBy compLen_le_tightCompLen compLitW_elimDynComp_eq' compLitW_inlR
  compLitW_liftC_le' compLitW_reSampC compLitW_renameM' compOpW_elimDynComp_le compOpW_inlR
  compOpW_liftC_le compOpW_mono compOpW_reSampC compOpW_renameM compileRed2B_tight_cap
  compileRedB_tight_cap dynOpLen dynOpW exprLitW_compilePureExpr exprOpW_compilePureExpr
  fsEMF0_extOpLen fsEMF0_extWOp_tight fsEMF_sigParse_extOpLen fsEMF_sigParse_extWOp_tight
  fsOpLenTight fsOpWTight liftCompLen liftExprLen liftExprLen_of_qFree pureOpLenTight pureOpLenTight_ge_48
  pureOpWTight tightCompLen tightCompLen_inlR tightCompLen_liftC_le tightExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compSQWeight dynOpQTbl dynTagQL
  liftCompLen_compilePureComp_le liftCompLen_elimDynComp_le liftCompLen_mono liftCompLen_renameM
  macroCompLen macroCompLen_mono macroExprLen macroExprLen_mono)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (fsCoinQC_clamp_queryLBy fsSmallAdvTag
  fsSmallCoinTag fsTbl_postLen6 fsTbl_postLitW0 fsTbl_postOpW0 fsaeadPubQC_clamp_queryLBy
  saltPrfQC_clamp_queryLBy slotOtccaQC_clamp_queryLBy wireOtccaQC_clamp_queryLBy)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (liftCompLen_le_macroCompLen
  liftExprLen_le_macroExprLen liftOpMacroL liftQueryMacroL liftSampMacroL)
open _root_.CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.FSAEAD.Costed (fsSig pubRedProg)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop)
open CryptoGames.FSAEAD.Thm5.Costed (beqBoolE hsB hsLf hsWin hybChDoneC hybFinishAuthC hybFinishC
  hybHandlePostC hybHandlePreC hybResumeC initHSE mkHS multiRedAuthProg multiRedProg orE
  otSpecialDecC otSpecialEncC prgRedAuthProg prgRedZeroProg stTy)
open CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal lPubOf)

/-! ## §1. Generic Tight Macro, `compReq`, `liftStatic`, and Clamp Helpers -/

section GenericHelpers

variable {S S₁ S₂ : Sig} {O : Ops S} {O₁ : Ops S₁} {O₂ : Ops S₂}
  {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface S T} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}

private theorem compOpW_compilePureComp_eq (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW₂ : O₂.Op → ℕ)
    {Γ t} (c : Comp O₁ I₁ Γ t) :
    compOpW opW₂ (compilePureComp M c) =
      compOpW (fun o => exprOpW opW₂ (M.opMacro o)) c +
        compSQWeight (fun s => compOpW opW₂ (M.sampMacro s))
          (fun g => compOpW opW₂ (M.queryMacro g)) c := by
  induction c <;>
    (simp only [compilePureComp, compOpW, compSQWeight, compWkTop1, compOpW_renameM,
      exprOpW_compilePureExpr, *]; try omega)

private theorem compLitW_compilePureComp_eq (M : PureMacroBundle O₁ O₂ I₁ I₂)
    {Γ t} (c : Comp O₁ I₁ Γ t) :
    compLitW (compilePureComp M c) =
      compLitW c + compOpW (fun o => exprLitW (M.opMacro o)) c +
        compSQWeight (fun s => compLitW (M.sampMacro s))
          (fun g => compLitW (M.queryMacro g)) c := by
  induction c <;>
    (simp only [compilePureComp, compLitW, compOpW, compSQWeight, compWkTop1, compLitW_renameM',
      exprLitW_compilePureExpr, *]; try omega)

private theorem compSQWeight_mono {sW₁ sW₂ : I.smp.Samp → ℕ} {qW₁ qW₂ : I.Tag → ℕ}
    (hs : ∀ s, sW₁ s ≤ sW₂ s) (hq : ∀ g, qW₁ g ≤ qW₂ g) {Γ t} (c : Comp O I Γ t) :
    compSQWeight sW₁ qW₁ c ≤ compSQWeight sW₂ qW₂ c := by
  induction c <;> simp only [compSQWeight] <;>
    first | exact le_rfl | exact hs _ | exact hq _ | omega

section LiftStatic
variable {ℓ : ℕ} {Pt : Type} {O' : Ops (atomicSig ℓ Pt)}
  {ι' : Type} {T' : OracleSpec ι'} {I' : Iface (atomicSig ℓ Pt) T'}

@[simp] private theorem macroExprLen_liftStaticE (opW : (dynExtOps O').Op → ℕ)
    {Γ t} (e : Expr O' Γ t) :
    macroExprLen opW (liftStaticE e) = macroExprLen (fun o => opW (.inl o)) e := by
  induction e <;> simp only [liftStaticE, macroExprLen, *]

@[simp] private theorem macroCompLen_liftStaticC (opW : (dynExtOps O').Op → ℕ)
    (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ) {Γ t} (c : Comp O' I' Γ t) :
    macroCompLen opW sW qW (liftStaticC c) =
      macroCompLen (fun o => opW (.inl o)) sW qW c := by
  induction c <;> simp only [liftStaticC, macroCompLen, macroExprLen_liftStaticE, *]

@[simp] private theorem exprOpW_liftStaticE (opW : (dynExtOps O').Op → ℕ)
    {Γ t} (e : Expr O' Γ t) :
    exprOpW opW (liftStaticE e) = exprOpW (fun o => opW (.inl o)) e := by
  induction e <;> simp only [liftStaticE, exprOpW, *]

@[simp] private theorem compOpW_liftStaticC (opW : (dynExtOps O').Op → ℕ)
    {Γ t} (c : Comp O' I' Γ t) :
    compOpW opW (liftStaticC c) = compOpW (fun o => opW (.inl o)) c := by
  induction c <;> simp only [liftStaticC, compOpW, exprOpW_liftStaticE, *]

@[simp] private theorem exprLitW_liftStaticE {Γ t} (e : Expr O' Γ t) :
    exprLitW (liftStaticE e) = exprLitW e := by
  induction e <;> simp only [liftStaticE, exprLitW, *]

@[simp] private theorem compLitW_liftStaticC {Γ t} (c : Comp O' I' Γ t) :
    compLitW (liftStaticC c) = compLitW c := by
  induction c <;> simp only [liftStaticC, compLitW, exprLitW_liftStaticE, *]

end LiftStatic

private theorem exprReq_le_tightExprLen {opL : O.Op → ℕ} (E : ExtCode O) (hR : ExtR 32 E)
    (hOp0 : ∀ o ra, opL o = 0 → E.opReq o ra ≤ ra) {Γ t} (e : Expr O Γ t) :
    exprReq E e ≤ 32 * tightExprLen opL e := by
  induction e with
  | op o a iha =>
    by_cases h0 : opL o = 0
    · have := hOp0 o (exprReq E a) h0; simp only [exprReq, tightExprLen, h0, Nat.add_zero]; omega
    · have := hR.op o (exprReq E a); simp only [exprReq, tightExprLen, Nat.mul_add]; omega
  | findB K a b =>
    have := hR.findB K (exprReq E a) (exprReq E b); simp only [exprReq, tightExprLen, Nat.mul_add]
    omega
  | anyB K a b =>
    have := hR.anyB K (exprReq E a) (exprReq E b); simp only [exprReq, tightExprLen, Nat.mul_add]
    omega
  | mapB K a b =>
    have := hR.mapB K (exprReq E a) (exprReq E b); simp only [exprReq, tightExprLen, Nat.mul_add]
    omega
  | foldrB K a b c =>
    have := hR.foldrB K (exprReq E a) (exprReq E b) (exprReq E c)
    simp only [exprReq, tightExprLen, Nat.mul_add]; omega
  | _ => simp only [exprReq, tightExprLen, Nat.mul_add] at *; omega

private theorem compReq_le_tightCompLen {opL : O.Op → ℕ} {sL : ℕ} {qL : I.Tag → ℕ}
    (E : ExtCode O) (EC : ExtCodeC O I) (hR : ExtR 32 E)
    (hOp0 : ∀ o ra, opL o = 0 → E.opReq o ra ≤ ra)
    (hRC : ExtRC 32 EC) (hsL : 1 ≤ sL) (hqL : ∀ g, 1 ≤ qL g) {Γ t} (cm : Comp O I Γ t) :
    compReq E EC cm ≤ 32 * tightCompLen opL sL qL cm := by
  have hx := @exprReq_le_tightExprLen S O opL E hR hOp0
  induction cm with
  | ret e => exact hx e
  | bind => dsimp only [compReq, tightCompLen]; omega
  | ite b c d => have := hx b; have := hRC.ite (exprReq E b) (compReq E EC c) (compReq E EC d); dsimp only [compReq, tightCompLen]; omega
  | caseOpt b c d => have := hx b; have := hRC.caseOpt (exprReq E b) (compReq E EC c) (compReq E EC d); dsimp only [compReq, tightCompLen]; omega
  | caseSum b c d => have := hx b; have := hRC.caseSum (exprReq E b) (compReq E EC c) (compReq E EC d); dsimp only [compReq, tightCompLen]; omega
  | sample s e => have := hx e; have := hRC.sample s (exprReq E e); dsimp only [compReq, tightCompLen]; omega
  | query g e => have := hx e; have := hRC.query g (exprReq E e); have := hqL g; dsimp only [compReq, tightCompLen]; omega
  | iter n e b => have := hx e; have := hRC.iter n (exprReq E e) (compReq E EC b); dsimp only [compReq, tightCompLen]; omega
  | findM K l p => have := hx l; have := hRC.findM K (exprReq E l) (compReq E EC p); dsimp only [compReq, tightCompLen]; omega
  | anyM K l p => have := hx l; have := hRC.anyM K (exprReq E l) (compReq E EC p); dsimp only [compReq, tightCompLen]; omega
  | mapM K l f => have := hx l; have := hRC.mapM K (exprReq E l) (compReq E EC f); dsimp only [compReq, tightCompLen]; omega
  | consumeFirstM K l p mk => have := hx l; have := hx mk; have := hRC.consumeFirstM K (exprReq E l) (compReq E EC p) (exprReq E mk); dsimp only [compReq, tightCompLen]; omega
  | foldM K l z f => have := hx l; have := hx z; have := hRC.foldM K (exprReq E l) (exprReq E z) (compReq E EC f); dsimp only [compReq, tightCompLen]; omega

private theorem compileComp_asm_clamp_eq (w : ℕ) (E : ExtCode O) (sc : SampCode I)
    (qc : QueryCode I) (U : I.Tag → Bool) :
    ∀ {Γ t} (cm : Comp O I Γ t), QueriesIn (fun g => U g = true) cm →
      compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm =
        compLen E (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode) cm ∧
      compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm =
        compileComp w E (asmExtCodeC sc (clampQueryCode U qc) concreteCompMapCfmCode) cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ => ⟨rfl, rfl⟩
  | _, _, .query g _, hU => by
      have hU' : U g = true := hU
      dsimp only [compLen, compileComp.compLen, compileComp, asmExtCodeC,
        Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.mkExtCodeC, clampQueryCode]
      simp only [hU', ↓reduceIte, and_self]
  | _, _, .bind c k, h | _, _, .ite _ c k, h
  | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_asm_clamp_eq w E sc qc U c h.1
      obtain ⟨hl2, hc2⟩ := compileComp_asm_clamp_eq w E sc qc U k h.2
      dsimp only [compLen] at hl1 hl2
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1, hl2]; try rfl,
        by dsimp only [compileComp]; rw [hl1, hl2, hc1, hc2]; try rfl⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      obtain ⟨hl1, hc1⟩ := compileComp_asm_clamp_eq w E sc qc U b h
      dsimp only [compLen] at hl1
      exact ⟨by dsimp only [compLen, compileComp.compLen]; rw [hl1]; rfl,
        by dsimp only [compileComp]; rw [hl1, hc1]; rfl⟩

end GenericHelpers

/-! ## §2. Width, Clamped Query (`QueryW` / `QueryR`), and Phase-Codec (`PCCaps`) Helpers -/

section WidthQueryCodec

private theorem fsEMF_sigParse_extR {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) :
    ExtR 7 (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) :=
  sumInl_extR (withInlineE_extR _ _ (loopBase_extR' ℓ Pt)
    (TblBnd.orElse
      ((compMFTbl_bnd_K ℓ Pt w hw64 (N := w) (by omega) le_rfl).mono
        (fun _ _ => le_rfl) le_rfl (by decide : 4221 ≤ 4225) (fun _ => le_rfl))
      ((atomicSignalMsgParseTbl_bnd ℓ Pt w hw64 le_rfl (compSz ℓ Pt w)
        (fun _ => le_rfl) (fun _ => le_rfl)).mono
        (fun _ _ => le_rfl) le_rfl (by decide : 922 ≤ 4225) (fun _ => Nat.zero_le _))) le_rfl)

private theorem sp_nwTSerCode {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} (S0 : TSerI w enc lenR t []) (src : Fin numRegs) (o : Nat)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (5 + S0.len + 5) ≤ N) (hS : SmallP N (S0.code (o + 5))) :
    SmallP N (nwTSerCode S0 src o) := by
  unfold nwTSerCode; simp only [smallP_append]
  exact ⟨by simp only [nwSerPre, SmallP, SmallF, true_and, and_true]; omega, hS,
    by simp [nwSerPost, SmallP, SmallF]⟩

private theorem sp_copyBitsFromBlob {N : Nat} (lenR : Fin numRegs) :
    ∀ (k o : Nat), o + 19 * k ≤ N → SmallP N (copyBitsFromBlob lenR k o)
  | 0, _, _ => trivial
  | k + 1, o, ho => by
      simp only [copyBitsFromBlob, smallP_append]
      exact ⟨sp_rdBit N rN rSB, sp_putBit rC lenR false (by simpa using by omega),
        sp_copyBitsFromBlob lenR k (o + 19) (by omega)⟩

private theorem sp_wireByte66Step {N : Nat} (lenR : Fin numRegs) (o : Nat)
    (ho : o + 255 ≤ N) : SmallP N (wireByte66Step lenR o) := by
  unfold wireByte66Step; simp only [smallP_append]
  refine ⟨⟨by simp [blobLen, SmallP, SmallF], by simp [SmallP, SmallF]⟩, ?_,
    by simp [SmallP, SmallF]⟩
  exact sp_iteC (lE := 96) (lT := 153) (by simp [wrConstSeq_length])
    (by simp [copyBitsFromBlob_length]) (by omega)
    (sp_wrConstSeq lenR (List.replicate 8 false) _ (by simp; omega))
    ⟨by simp [SmallF], sp_copyBitsFromBlob lenR 8 _ (by omega)⟩

private theorem sp_wireBytesVec66SerCode {N : Nat} (h66 : 66 ≤ N)
    (π : List Bool) (lenR : Fin numRegs) (o : Nat) (ho : o + ((navCode π).length + 261) ≤ N) :
    SmallP N (wireBytesVec66SerCode π lenR o) := by
  unfold wireBytesVec66SerCode; simp only [smallP_append]
  exact ⟨sp_navCode N π, ⟨trivial, trivial, Nat.zero_le N, h66, trivial⟩,
    sp_loopC (cnd := .eq rI rZ) (o := o + (navCode π).length + 4) (B := wireByte66Step lenR)
      (lB := 255) (wireByte66Step_length lenR _) (by linarith)
      (sp_wireByte66Step lenR _ (by linarith))⟩

private theorem sp_wireOtccaChalSerCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (h66 : 66 ≤ N) (hwN : w ≤ N) (g₀ : OTCCATag) (o : Nat)
    (ho : o + wireOtccaChalSerLen ℓ Pt w g₀ ≤ N) :
    SmallP N (wireOtccaChalSerCode ℓ Pt w g₀ o) := by
  have hnav : (navCode ([false] : List Bool)).length = 2 := rfl
  cases g₀ <;> (
    unfold wireOtccaChalSerCode; unfold wireOtccaChalSerLen at ho
    dsimp only [List.length_cons, List.length_nil] at ho ⊢; erw [flatSer_len_eq] at ho
    simp only [smallP_append]
    exact ⟨by simp only [nwSerPre, SmallP, SmallF, and_true, true_and]; omega,
      sp_wrConstSeq regQ _ (o + 5) (by dsimp only [List.length_cons, List.length_nil]; omega),
      sp_wireBytesVec66SerCode h66 [false] regQ _ (by rw [hnav]; omega),
      sp_flatSer regQ_ge13 _ rfl [true] _ (by erw [flatSer_len_eq]; omega),
      by simp only [nwSerPost, SmallP, SmallF, and_self]⟩)

private theorem primW_fsCovPrimCode {ℓ w n N : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hcap : ∀ sOp, fsPrimAnsCap ℓ n sOp ≤ N) (pre : List Bool)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) :
    Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.PrimW N
      (fsCovPrimCode ℓ Pt w hw0 n pre o).1 (fsCovPrimCode ℓ Pt w hw0 n pre o).2.1 1 := by
  rcases o with ⟨p | o', h⟩
  · exact nomatch h
  · rcases o' with ⟨⟩ | symOp <;> (
      dsimp only [fsCovPrimCode]
      exact primW_codeQueryN
        (fun o' ho' => ⟨nwSerCode_length _ regX o',
          sp_nwSerCode _ regX o' (by omega) hwN ho' (by
            dsimp only [sessDomSer] at ho' ⊢
            exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega))⟩)
        (fun _ ho' => sp_pqLenGuardBlk (hcap _) ho')
        (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o',
          sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩))

private theorem fs_hWidth_caps {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    fsFB ℓ n ≤ 2 ^ 192 ∧ fsHB ℓ n ≤ 2 ^ 192 ∧
    (∀ sOp, fsPrimAnsCap ℓ n sOp ≤ 2 ^ 192) ∧ (∀ g₀, fsSlotAnsCap ℓ g₀ ≤ 2 ^ 192) ∧
    (∀ g₀, fsPubAnsCap ℓ q g₀ ≤ 2 ^ 192) ∧ (∀ g₀, fsWireAnsCap ℓ n g₀ ≤ 2 ^ 192) ∧
    fsQ q < 2 ^ 192 ∧ (maxForwardJumps + 1) * fsQ q < 2 ^ 192 := by
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have h1024 : 1 ≤ 1024 * w := by have := hWin.1; omega
  have hSlot192 : sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤ 2 ^ 192 :=
    (lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h1024) h48) hw2).le
  have hTlt : 2 * sessionRAMTimeMax ℓ qep q n < 2 ^ w := lt_two_pow_of_ramWidthOK hW
  have hrcb_mono := ratchetCostBudgetN_mono (Nat.min_le_right _ _ : fsQ q ≤ q + 2)
    (Nat.zero_le (qep + 1))
  have hrcb_time : ratchetCostBudget (fsQ q) 0 ≤ sessionRAMTimeMax ℓ qep q n := by
    have hK : ramTimeK = 65536 := rfl
    change CryptoVerification.E2E.ratchetCostBudgetN (fsQ q) 0 ≤ _
    simp only [sessionRAMTimeMax, ramTime, fsQ, hK]; omega
  have hbits0 : bits 0 = 1 := rfl
  have hmfj : maxForwardJumps = 25000 := rfl
  have hpubCr_le : 2 ^ 25 * (fsQ q + 1) ≤ ratchetCostBudget (fsQ q) 0 := by
    unfold ratchetCostBudget; rw [hbits0, hmfj]
    have : fsQ q + 1 ≤ (fsQ q + 1) ^ 2 := by nlinarith
    nlinarith
  have hrcb_192 : ratchetCostBudget (fsQ q) 0 ≤ 2 ^ 192 := (lt_of_lt_of_le (by omega) hw2).le
  have hfq_lt : fsQ q < 2 ^ 192 := by omega
  have hfuel_lt : (maxForwardJumps + 1) * fsQ q < 2 ^ 192 := by
    rw [hmfj]
    have : 25001 * fsQ q < 2 ^ 25 * (fsQ q + 1) := by nlinarith
    omega
  refine ⟨by dsimp only [fsFB]; omega, by dsimp only [fsHB, fsFB]; omega,
    fun sOp => ?_, fun g₀ => by cases g₀ <;> (dsimp only [fsSlotAnsCap]; omega),
    fun g₀ => by cases g₀ <;> (dsimp only [fsPubAnsCap]; omega),
    fun g₀ => by cases g₀ <;> (dsimp only [fsWireAnsCap]; omega), hfq_lt, hfuel_lt⟩
  rcases sOp with symOp | _ | _ | _ | _ | _ | _
  · cases symOp <;> (dsimp only [fsPrimAnsCap]; omega)
  all_goals (dsimp only [fsPrimAnsCap]; omega)

private theorem fs_word_bounds {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512) :
    w ≤ 2 ^ 192 ∧ (512 : ℕ) ≤ 2 ^ 192 ∧ ptBitsOf Pt ≤ 2 ^ 192 ∧ 8 * ℓ ≤ 2 ^ 192 := by
  have h512 : (512 : ℕ) ≤ 2 ^ 192 := by norm_num
  exact ⟨hWin.2.trans (by norm_num), h512, hPt.trans h512,
    (by omega : 8 * ℓ ≤ 8 * 10 ^ 6).trans (by norm_num)⟩

private structure FsQCTightCaps {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (U : I.Tag → Bool) (qc : QueryCode I) : Prop where
  qW : QueryW (2 ^ 192) (clampQueryCode U qc)
  qL : QueryLBy (fun _ => 1100) (clampQueryCode U qc)
  qR : QueryR 32 (clampQueryCode U qc)

section QCTightCaps
variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
  (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
include hWin hℓ hW hPt

private theorem fsPadQC_tightCaps_of {ιW : Type} {W : OracleSpec ιW}
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (qc : QueryCode (fsPadIface ℓ Pt C encT W J))
    (hL : QueryLBy (fun _ => 1100) (clampQueryCode fsSmallAdvTag qc))
    (hP : ∀ o, qc.gQ (.inl (.inl o)) = (fsCovPrimCode ℓ Pt w hw0 n [false] o).1 ∧
      qc.lQ (.inl (.inl o)) = (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.1 ∧
      qc.rQ (.inl (.inl o)) = 1)
    (hChal : ∀ g₀, Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles.PrimW (2 ^ 192)
        (qc.gQ (.inl (.inr (.inr g₀)))) (qc.lQ (.inl (.inr (.inr g₀)))) 1 ∧
      qc.rQ (.inl (.inr (.inr g₀))) = 1)
    (hRest : ∀ r, qc.gQ (.inr r) = (fun _ _ _ => []) ∧ qc.lQ (.inr r) = 0 ∧
      qc.rQ (.inr r) = 1) :
    FsQCTightCaps fsSmallAdvTag qc := by
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := fs_word_bounds hWin hℓ hPt
  obtain ⟨_, _, hPrim, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine ⟨⟨fun g => ?_⟩, hL, ⟨fun g => ?_⟩⟩
  · dsimp only [clampQueryCode]; split_ifs
    · rcases g with (o | (s | g₀)) | r
      · obtain ⟨hg, hl, hr⟩ := hP o; rw [hg, hl, hr]
        exact primW_fsCovPrimCode hw0 hwN h512 hPtN hℓN hPrim [false] o
      · exact nomatch s.2
      · obtain ⟨hw', hr⟩ := hChal g₀; rw [hr]; exact hw'
      · obtain ⟨hg, hl, _⟩ := hRest r; rw [hg, hl]; exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  · rcases g with (o | (s | g₀)) | r
    · have := (hP o).2.2; dsimp only [clampQueryCode]; omega
    · exact nomatch s.2
    · have := (hChal g₀).2; dsimp only [clampQueryCode]; omega
    · have := (hRest r).2.2; dsimp only [clampQueryCode]; omega

local macro "close_fsPadQC" C:ident encT:ident hw0:ident hWin:ident hℓ:ident hW:ident hPt:ident
    "," g0:ident "," hL:term "," hSer:term "," hGuard:term "," hDes:term : tactic =>
  `(tactic|
    exact fsPadQC_tightCaps_of $C $encT $hw0 $hWin $hℓ $hW $hPt _ $hL
      (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun $g0:ident => ⟨primW_codeQueryN $hSer
        (fun _ ho' => sp_pqLenGuardBlk ($hGuard $g0:ident) ho') $hDes, rfl⟩)
      (fun _ => ⟨rfl, rfl, rfl⟩))

private theorem fsaeadPubQC_tightCaps :
    FsQCTightCaps fsSmallAdvTag (fsaeadPubQC ℓ Pt C encT w hw0 n q) := by
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := fs_word_bounds hWin hℓ hPt
  obtain ⟨_, _, _, _, hPub, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  close_fsPadQC C encT hw0 hWin hℓ hW hPt, g₀, fsaeadPubQC_clamp_queryLBy C encT hw0,
    (fun o' ho' => ⟨nwSerCode_length _ regX o', sp_nwSerCode _ regX o' (by norm_num) hwN ho'
      (by cases g₀ <;> (dsimp only [fsaeadPubChalSer] at ho' ⊢
                        exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega)))⟩),
    hPub,
    (fun o' ho' => ⟨sLayPtDesCodeCap_length w hw0 (2 ^ 58 - 1) _ _ o',
      sp_sLayPtDesCodeCap hw0 hwN h512 hPtN hℓN (by norm_num) _ _ o' ho'⟩)

private theorem slotOtccaQC_tightCaps :
    FsQCTightCaps fsSmallAdvTag (slotOtccaQC ℓ Pt C encT w hw0 n) := by
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := fs_word_bounds hWin hℓ hPt
  obtain ⟨_, _, _, hSlot, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  close_fsPadQC C encT hw0 hWin hℓ hW hPt, g₀, slotOtccaQC_clamp_queryLBy C encT hw0,
    (fun o' ho' => ⟨nwSerCode_length _ regX o', sp_nwSerCode _ regX o' (by norm_num) hwN ho'
      (by cases g₀ <;> (dsimp only [slotOtccaChalSer] at ho' ⊢
                        exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega)))⟩),
    hSlot,
    (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o', sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩)

private theorem saltPrfQC_tightCaps :
    FsQCTightCaps fsSmallAdvTag (saltPrfQC ℓ Pt C encT w hw0 n) := by
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := fs_word_bounds hWin hℓ hPt
  close_fsPadQC C encT hw0 hWin hℓ hW hPt, g₀, saltPrfQC_clamp_queryLBy C encT hw0,
    (fun o' ho' => ⟨nwSerCode_length _ regX o', sp_nwSerCode _ regX o' (by norm_num) hwN ho'
      (by dsimp only [saltPrfChalSer] at ho' ⊢
          exact sp_prefixedFlatSer regQ_ge13 _ _ _ (o' + 5) (by omega))⟩),
    (fun _ => by norm_num : _ → (2048 : ℕ) ≤ 2 ^ 192),
    (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o', sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩)

private theorem wireOtccaQC_tightCaps :
    FsQCTightCaps fsSmallAdvTag (wireOtccaQC ℓ Pt C encT w hw0 n) := by
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := fs_word_bounds hWin hℓ hPt
  obtain ⟨_, _, _, _, _, hWire, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  close_fsPadQC C encT hw0 hWin hℓ hW hPt, g₀, wireOtccaQC_clamp_queryLBy C encT hw0,
    (fun o' ho' => ⟨wireOtccaChalSerCode_length ℓ Pt w g₀ o',
      sp_wireOtccaChalSerCode (by norm_num) hwN g₀ o' ho'⟩),
    hWire,
    (fun o' ho' => ⟨sLayPtDesCode_length w hw0 _ _ o', sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ _ o' ho'⟩)

private theorem fsCoinQC_tightCaps :
    FsQCTightCaps fsSmallCoinTag (fsCoinQC ℓ Pt C encT w hw0 n) := by
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := fs_word_bounds hWin hℓ hPt
  obtain ⟨_, _, hPrim, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  refine ⟨⟨fun g => ?_⟩, fsCoinQC_clamp_queryLBy C encT hw0, ⟨fun g => ?_⟩⟩
  · dsimp only [clampQueryCode]; split_ifs
    · rcases g with (o | (s | g₀)) | _
      · exact primW_fsCovPrimCode hw0 hwN h512 hPtN hℓN hPrim [] o
      · exact nomatch s.2
      · exact nomatch g₀
      · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩
  · rcases g with (o | (s | g₀)) | _
    · show 1 + 2 ≤ 32; omega
    · exact nomatch s.2
    · exact nomatch g₀
    · show 1 + 2 ≤ 32; omega

end QCTightCaps

section TSerSmall
variable {S : Sig} {w N : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

private theorem sp_tserPrefixed {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (A : TSerI w enc lenR t π) (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tserPrefixed h13 pre A).len ≤ N) :
    SmallP N ((tserPrefixed h13 pre A).code o) := by
  simp only [tserPrefixed] at ho ⊢
  exact smallP_append.mpr ⟨sp_wrConstSeq lenR pre o (by omega), hA _ (by omega)⟩

private theorem sp_tserProd {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [false])) (B : TSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (tserProd h13 A B).len ≤ N) : SmallP N ((tserProd h13 A B).code o) := by
  simp only [tserProd] at ho ⊢; exact smallP_append.mpr ⟨hA o (by omega), hB (o + A.len) (by omega)⟩

private theorem sp_tserOpt {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSerI w enc lenR t (π ++ [false])) (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tserOpt h13 A).len ≤ N) : SmallP N ((tserOpt h13 A).code o) := by
  simp only [tserOpt] at ho ⊢
  exact smallP_append.mpr ⟨sp_navCode N π,
    sp_iteC (lE := 12 + A.len) (lT := 12) (by simp [wrConst_length, A.code_length])
      (wrConst_length _ _ _) (by omega)
      (smallP_append.mpr ⟨sp_wrConst lenR true (by omega), hA _ (by omega)⟩)
      (sp_wrConst lenR false (by omega))⟩

private theorem sp_tserList {t : Ty S} (A : NSerI w enc regQ t [false])
    (hA_noRI : ∀ o, (A.code o).all (noWriteReg rI) = true) (π : List Bool)
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (o : Nat) (ho : o + (tserList A hA_noRI π).len ≤ N) :
    SmallP N ((tserList A hA_noRI π).code o) := by
  simp only [tserList] at ho ⊢; simp only [smallP_append]
  refine ⟨sp_navCode N π, by simp [tserListPre, SmallP, SmallF], ?_, sp_wrConst regQ false (by omega)⟩
  exact sp_loopC (lB := 12 + A.len + 3) (by simp [tserListStep, wrConst_length, A.code_length]; omega)
    (by omega) (by unfold tserListStep; simp only [smallP_append]
                   exact ⟨sp_wrConst regQ true (by omega), hA _ (by omega), by simp [SmallP, SmallF]⟩)

private theorem sp_tserUntaggedSum {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : TSerI w enc lenR t (π ++ [true])) (B : TSerI w enc lenR u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : Nat) (ho : o + (tserUntaggedSum h13 A B).len ≤ N) :
    SmallP N ((tserUntaggedSum h13 A B).code o) := by
  simp only [tserUntaggedSum] at ho ⊢
  exact smallP_append.mpr ⟨sp_navCode N π, trivial,
    sp_iteC (lE := B.len) (lT := A.len) (B.code_length _) (A.code_length _) (by omega)
      (hB _ (by omega)) (hA _ (by omega))⟩

end TSerSmall

section FsPhaseSer
variable {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]

private theorem sp_flatNSer (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool)
    (o : Nat) (ho : o + (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).len ≤ N) :
    SmallP N ((flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).code o) :=
  sp_flatSer regQ_ge13 t ht π o ho

private theorem sp_fsRecvStTSer (π : List Bool) (o : Nat)
    (ho : o + (fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserProd regQ_ge13 _ _ (sp_flatNSer BV256 rfl _)
    (sp_tserProd regQ_ge13 _ _ (sp_flatNSer .nat rfl _)
      (sp_tserList _ _ _ (sp_flatNSer (.prod .nat BV256) rfl [false]))) o ho

private theorem sp_fsCrOptTSer (π : List Bool) (o : Nat)
    (ho : o + (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserOpt regQ_ge13 _
    (sp_tserProd regQ_ge13 _ _ (sp_flatNSer fsSendStT rfl _) (sp_fsRecvStTSer _)) o ho

private theorem sp_slotRTSer (o : Nat) (ho : o + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ N) :
    SmallP N ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _ (sp_flatNSer (.opt wireSaltCtT) rfl [true])
    (sp_flatNSer (.opt PlainT) rfl [true]) o ho

private theorem sp_fsPubRTSer (π : List Bool) (o : Nat)
    (ho : o + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _ (sp_flatNSer (.opt lctT) rfl _)
    (sp_tserUntaggedSum regQ_ge13 _ _ (sp_flatNSer (.opt fsSendStT) rfl _)
      (sp_tserUntaggedSum regQ_ge13 _ _ (sp_fsCrOptTSer _)
        (sp_flatNSer (.opt (fsRrT (.prod lpubT PlainT))) rfl _))) o ho

private theorem sp_fsRatchetRTSer (π : List Bool) (o : Nat)
    (ho : o + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _ (sp_flatNSer (.opt lctT) rfl _)
    (sp_tserUntaggedSum regQ_ge13 _ _ (sp_flatNSer (.opt fsSendStT) rfl _)
      (sp_tserUntaggedSum regQ_ge13 _ _ (sp_fsCrOptTSer _)
        (sp_flatNSer (.opt (fsRrT PlainT)) rfl _))) o ho

private theorem sp_fsRatchetPreBitTSer (o : Nat)
    (ho : o + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ N) :
    SmallP N ((fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).code o) :=
  sp_tserUntaggedSum regQ_ge13 _ _
    (sp_tserPrefixed regQ_ge13 [false] _ (sp_fsRatchetRTSer [true]))
    (sp_tserPrefixed regQ_ge13 [true] _
      (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [true])) o ho

private theorem sp_assocSumCode_local {o : Nat} (h1 : 1 ≤ N) (ho : o + 26 ≤ N) :
    SmallP N (assocSumCode o) := by
  unfold assocSumCode; refine smallP_append.mpr ⟨⟨h1, Nat.zero_le N, trivial, trivial⟩, ?_⟩
  refine sp_iteC (lE := 5) (lT := 16) rfl
    (by simp only [assocSumInlArm, assocSumInlInrArm, iteC, List.length_append, List.length_cons,
          List.length_nil])
    (by omega) (by simp only [assocSumInrArm, SmallP, SmallF, and_self]) ?_
  unfold assocSumInlArm
  exact smallP_append.mpr ⟨by simp only [SmallP, SmallF, and_self],
    sp_iteC (E := fun _ => assocSumInlInrArm) (T := fun _ => ([] : List (RAMInstr numRegs)))
      (lE := 11) (lT := 0) rfl rfl (by omega)
      (by simp only [assocSumInlInrArm, SmallP, SmallF, and_self]) trivial⟩

private theorem sp_phaseDesAssoc6Code [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (t0 t1 t2 t3 t4 t5 : Ty (atomicSig ℓ Pt)) (hnt : (sumL6 t0 t1 t2 t3 t4 t5).NoTbl)
    (o : Nat) (ho : o + phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 t0 t1 t2 t3 t4 t5 hnt ≤ N) :
    SmallP N (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 t0 t1 t2 t3 t4 t5 hnt o) := by
  unfold phaseDesAssoc6Code; simp only [phaseDesAssoc6Len] at ho; simp only [smallP_append, assoc6Code]
  exact ⟨by simp [desPrologue, SmallP, SmallF]; omega, by simp [SmallP, SmallF],
    sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN _ hnt (o + 4) (by omega),
    sp_assocSumCode_local (by omega) (by omega), sp_assocSumCode_local (by omega) (by omega),
    sp_assocSumCode_local (by omega) (by omega), sp_assocSumCode_local (by omega) (by omega)⟩

@[simp] private theorem flatNSer_len (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true)
    (π : List Bool) :
    (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π).len = flatSerLen t π :=
  flatSer_len_eq regQ_ge13 t ht π

private theorem fsRecvStTSer_len (π : List Bool) :
    (fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π).len =
      flatSerLen (BV256 (ℓ := ℓ) (Pt := Pt)) (π ++ [false]) +
      (flatSerLen (@Ty.nat (atomicSig ℓ Pt)) ((π ++ [true]) ++ [false]) +
        (navLen ((π ++ [true]) ++ [true]) +
          (3 + ((12 + flatSerLen (.prod .nat (BV256 (ℓ := ℓ) (Pt := Pt))) [false] + 3) + 2 + 12)))) := by
  dsimp only [fsRecvStTSer, tserProd, tserList]; simp only [navCode_length]
  erw [flatNSer_len, flatNSer_len, flatNSer_len]

private theorem fsCrOptTSer_len (π : List Bool) :
    (fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).len =
      navLen π +
        ((12 + (flatSerLen (fsSendStT (ℓ := ℓ) (Pt := Pt)) ((π ++ [false]) ++ [false]) +
          (fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w ((π ++ [false]) ++ [true])).len)) + 2 + 12) := by
  dsimp only [fsCrOptTSer, tserOpt, tserProd]; simp only [navCode_length]; erw [flatNSer_len]

private theorem fsPubRTSer_len_le : (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).len ≤ 1900 := by
  have h1 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt lctT) rfl ([] ++ [true])
  have h2 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w) (.opt fsSendStT) rfl (([] ++ [true]) ++ [true])
  have h3 := flatNSer_len (ℓ := ℓ) (Pt := Pt) (w := w)
    (.opt (fsRrT (.prod lpubT PlainT))) rfl ((([] ++ [true]) ++ [true]) ++ [true])
  dsimp only [fsPubRTSer, tserUntaggedSum, ofNSerI]
  rw [fsCrOptTSer_len, fsRecvStTSer_len, h1, h2, h3]
  simp only [navCode_length, navLen, navStepsLen, List.cons_append, List.nil_append]
  try unfold fsRrT lpubT PlainT fsSendStT BV256 B lctT wireSaltCtT wireSignalHdrT U64 U32
  simp only [flatSerLen, navLen, navStepsLen, List.cons_append, List.nil_append]; omega

private theorem slotRTSer_len_le : (slotRTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ 1900 := by
  dsimp only [slotRTSer, tserUntaggedSum, ofNSerI]
  erw [flatNSer_len, flatNSer_len]; simp only [navCode_length]
  try unfold wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
  simp only [flatSerLen, navLen, navStepsLen, List.cons_append, List.nil_append]; omega

private theorem fsRatchetRTSer_len_le (π : List Bool) (hπ : π.length ≤ 1) :
    (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).len ≤ 1900 := by
  have hGo : ∀ π' : List Bool, (π' = [] ∨ π' = [false] ∨ π' = [true]) →
      (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π').len ≤ 1900 := by
    rintro _ (rfl | rfl | rfl) <;> (
      dsimp only [fsRatchetRTSer, tserUntaggedSum, ofNSerI]
      rw [fsCrOptTSer_len, fsRecvStTSer_len]
      erw [flatNSer_len, flatNSer_len, flatNSer_len]
      simp only [navCode_length, navLen, navStepsLen, List.cons_append, List.nil_append]
      try unfold fsRrT PlainT fsSendStT BV256 B lctT wireSaltCtT wireSignalHdrT U64 U32
      simp only [flatSerLen, navLen, navStepsLen, List.cons_append, List.nil_append]; omega)
  rcases π with _ | ⟨b, _ | _⟩
  · exact hGo [] (Or.inl rfl)
  · cases b <;> exact hGo _ (by simp)
  · simp only [List.length_cons] at hπ; omega

private theorem dynOneStage_caps [Zero Pt] {tD tS : ℕ}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    {qDes : Nat → List (RAMInstr numRegs)} {qDesLen : Nat} {hqD : ∀ o, (qDes o).length = qDesLen}
    {rSer : TSerI w (aEnc ℓ Pt) regQ (slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (fsaeadPubCodec ℓ Pt).R []}
    (hqS : ∀ o, o + qDesLen ≤ N → SmallP N (qDes o)) (hqL : qDesLen ≤ 3600)
    (hrS : match rSer with
      | .inl S => (∀ o, o + S.len ≤ N → SmallP N (S.code o)) ∧ S.len ≤ 1900
      | .inr S => (∀ o, o + S.len ≤ N → SmallP N (S.code o)) ∧ S.len ≤ 1900) :
    let cc := dynOneStageGameCodecCode w hw0 qDes qDesLen hqD rSer tD tS
    CodecSmall cc N ∧ (∀ t, cc.desLen t ≤ 3600) ∧ (∀ t, cc.serLen t ≤ 2000) := by
  intro cc
  have hOther : ∀ t, t ≠ .unit → t ≠ .bool → t ≠ dynInTy .unit →
      cc.des t = qDes ∧ cc.desLen t = qDesLen := fun t h1 h2 h3 => by
    constructor <;> (
      dsimp only [cc, dynOneStageGameCodecCode]
      split <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl)
  refine ⟨⟨fun t o ho => ?_, fun t o ho => ?_⟩, fun t => ?_, fun t => ?_⟩
  · by_cases h1 : t = .unit
    · subst h1; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
    by_cases h2 : t = .bool
    · subst h2; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
    by_cases h3 : t = dynInTy .unit
    · subst h3; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
    obtain ⟨hd, hl⟩ := hOther t h1 h2 h3; rw [hd]; exact hqS o (hl ▸ ho)
  · cases t with
    | unit =>
      dsimp only [cc, dynOneStageGameCodecCode, ofNSerI] at ho ⊢
      exact sp_nwTSerCode _ regX o (by omega) hwN ho (sp_flatNSer (w := w) .unit rfl [] (o + 5) (by omega))
    | bool =>
      dsimp only [cc, dynOneStageGameCodecCode, ofNSerI] at ho ⊢
      exact sp_nwTSerCode _ regX o (by omega) hwN ho (sp_flatNSer (w := w) .bool rfl [] (o + 5) (by omega))
    | _ =>
      rcases rSer with S | S <;> (
        dsimp only [cc, dynOneStageGameCodecCode] at ho ⊢
        exact sp_nwTSerCode _ regX o (by omega) hwN ho (hrS.1 (o + 5) (by omega)))
  · by_cases h1 : t = .unit
    · subst h1; dsimp only [cc, dynOneStageGameCodecCode]; unfold phaseDesLen; erw [sLayPtDesLen_eq]
      dsimp only [sLayPtPlainLen]; omega
    by_cases h2 : t = .bool
    · subst h2; dsimp only [cc, dynOneStageGameCodecCode]; unfold phaseDesLen; erw [sLayPtDesLen_eq]
      dsimp only [sLayPtPlainLen]; omega
    by_cases h3 : t = dynInTy .unit
    · subst h3; dsimp only [cc, dynOneStageGameCodecCode]; unfold phaseDesLen; erw [sLayPtDesLen_eq]
      try unfold dynInTy IdsT IdKey
      dsimp only [sLayPtPlainLen, aSortDesLen]; omega
    rw [(hOther t h1 h2 h3).2]; exact hqL
  · cases t with
    | unit | bool =>
      dsimp only [cc, dynOneStageGameCodecCode, ofNSerI, flatNSer]; erw [flatSer_len_eq]
      dsimp only [flatSerLen, navLen, navStepsLen]; omega
    | _ => rcases rSer with S | S <;> (dsimp only [cc, dynOneStageGameCodecCode]; have := hrS.2; omega)

private theorem dynFsPubCC_caps [Zero Pt] {n q : ℕ}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFsPubCC ℓ Pt w hw0 n q) N ∧
    (∀ t, (dynFsPubCC ℓ Pt w hw0 n q).desLen t ≤ 3600) ∧
    (∀ t, (dynFsPubCC ℓ Pt w hw0 n q).serLen t ≤ 2000) := by
  dsimp only [dynFsPubCC]
  refine dynOneStage_caps hw0 hwN h512 hPtN hℓN
    (fun o ho => sp_phaseDesAssoc6Code hw0 hwN h512 hPtN hℓN _ _ _ _ _ _ _ o ho) ?_
    ⟨sp_fsPubRTSer [], fsPubRTSer_len_le⟩
  unfold phaseDesAssoc6Len; erw [sLayPtDesLen_eq]
  try unfold sumL6 fig8HdrT PtT lpubT lctT wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
  dsimp only [sLayPtPlainLen, aSortDesLen]; omega

private theorem dynFsSlotCC_caps [Zero Pt] {n q : ℕ}
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFsSlotCC ℓ Pt w hw0 n q) N ∧
    (∀ t, (dynFsSlotCC ℓ Pt w hw0 n q).desLen t ≤ 3600) ∧
    (∀ t, (dynFsSlotCC ℓ Pt w hw0 n q).serLen t ≤ 2000) := by
  dsimp only [dynFsSlotCC]
  refine dynOneStage_caps hw0 hwN h512 hPtN hℓN
    (fun o ho => sp_phaseDesCode hw0 hwN h512 hPtN hℓN (slotOtccaCodec ℓ Pt).Q _ o ho) ?_
    ⟨sp_slotRTSer, slotRTSer_len_le⟩
  unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen, aSortDesLen]; omega

end FsPhaseSer

section PCN2Stage
variable {S : Sig} {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
  {FB dst room xMax lB : Nat}

private theorem sp_store3Code (hFB : FB ≤ N) (h1 : 1 ≤ N) (rA rB rC' : Fin numRegs) :
    SmallP N (store3Code FB rA rB rC') := by
  simp only [store3Code, SmallP, SmallF, true_and, and_true]; exact ⟨hFB, h1⟩

include hN hc in
private theorem prePCN_caps {Qt Rt Ct : Ty S} (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Qt + 5 + lB + 15 + 2 + cc.serLen (.sum Rt Ct) ≤ N) :
    PCCaps N (cc.desLen Qt + cc.serLen (.sum Rt Ct) + 22) (prePCN cc FB dst room xMax lB Qt Rt Ct) := by
  have hpre : SmallP N (prePCN cc FB dst room xMax lB Qt Rt Ct).pre :=
    smallP_append.mpr ⟨hc.1 Qt 0 (by omega), sp_stStore hFB (by omega)⟩
  have hsuf : SmallP N (prePCN cc FB dst room xMax lB Qt Rt Ct).suf :=
    smallP_append.mpr ⟨by simp only [preLoadCode, SmallP, SmallF, true_and, and_true]
                          exact ⟨hdst, by omega⟩,
      smallP_append.mpr ⟨sp_serPre, hc.2 (.sum Rt Ct) _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [prePCN, List.length_append, cc.des_length, cc.ser_length, stStoreCode, preLoadCode,
      serPreCode, List.length_cons, List.length_nil]; omega
  · simp only [prePCN, List.mem_cons, List.not_mem_nil, or_false]; omega

include hN hc in
private theorem cdPCN_caps {Bt Ot : Ty S} (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Bt + 5 + lB + 4 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen Bt + cc.serLen Ot + 11) (cdPCN cc FB dst room xMax lB Bt Ot) := by
  have hpre : SmallP N (cdPCN cc FB dst room xMax lB Bt Ot).pre :=
    smallP_append.mpr ⟨hc.1 Bt 0 (by omega), sp_stStore hFB (by omega)⟩
  have hsuf : SmallP N (cdPCN cc FB dst room xMax lB Bt Ot).suf :=
    smallP_append.mpr ⟨smallP_append.mpr ⟨by simp [SmallP, SmallF], sp_finLoad hdst⟩,
      smallP_append.mpr ⟨sp_serPre, hc.2 Ot _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [cdPCN, List.length_append, cc.des_length, cc.ser_length, stStoreCode, cdLoadCode,
      finLoadCode, serPreCode, List.length_cons, List.length_nil]; omega
  · simp only [cdPCN, List.mem_cons, List.not_mem_nil, or_false]; omega

include hN hc in
private theorem resPCN_caps {Yt Rt : Ty S} (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Yt + 11 + lB + 7 + 2 + cc.serLen Rt ≤ N) :
    PCCaps N (cc.desLen Yt + cc.serLen Rt + 20) (resPCN cc FB dst room xMax lB Yt Rt) := by
  have hpre : SmallP N (resPCN cc FB dst room xMax lB Yt Rt).pre :=
    smallP_append.mpr ⟨hc.1 Yt 0 (by omega),
      smallP_append.mpr ⟨by simp only [splitCode, SmallP, SmallF, and_true]; omega,
        sp_store3Code hFB (by omega) regC regT regX⟩⟩
  have hsuf : SmallP N (resPCN cc FB dst room xMax lB Yt Rt).suf :=
    smallP_append.mpr ⟨sp_pairLoad hdst (by omega),
      smallP_append.mpr ⟨sp_serPre, hc.2 Rt _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [resPCN, List.length_append, cc.des_length, cc.ser_length, resGlue, splitCode,
      store3Code, pairLoadCode, serPreCode, List.length_cons, List.length_nil]; omega
  · simp only [resPCN, List.mem_cons, List.not_mem_nil, or_false]; omega

include hN hc in
private theorem fin2PCN_caps {Bt Yt Ot : Ty S} (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen (.prod Bt Yt) + cc.serLen Ot + 16)
      (fin2PCN cc FB dst room xMax lB Bt Yt Ot) := by
  have hpre : SmallP N (fin2PCN cc FB dst room xMax lB Bt Yt Ot).pre :=
    smallP_append.mpr ⟨hc.1 (.prod Bt Yt) 0 (by omega),
      smallP_append.mpr ⟨by simp only [splitCode, SmallP, SmallF, and_true]; omega,
        sp_store3Code hFB (by omega) regSt regT regC⟩⟩
  have hsuf : SmallP N (fin2PCN cc FB dst room xMax lB Bt Yt Ot).suf :=
    smallP_append.mpr ⟨sp_finLoad hdst, smallP_append.mpr ⟨sp_serPre, hc.2 Ot _ (by omega)⟩⟩
  refine ⟨?_, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], ?_⟩
  · simp only [fin2PCN, List.length_append, cc.des_length, cc.ser_length, finGlue, splitCode,
      store3Code, finLoadCode, serPreCode, List.length_cons, List.length_nil]; omega
  · simp only [fin2PCN, List.mem_cons, List.not_mem_nil, or_false]; omega

end PCN2Stage

private theorem fsRatchet2StageRC_pcCaps {ℓ w n q N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (hrInLen : sLayPtPlainLen rIn ≤ 3500)
    (hw0 : 0 < w) (hN15 : 15 ≤ N) (hwN : w ≤ N) (h512 : 512 ≤ N)
    (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (hFB : fsFB ℓ n ≤ N) (hHB : fsHB ℓ n ≤ N) (hdst : fsDst ≤ N)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hLI : 5700 + compLen E EC R.init ≤ N) (hLP : 5700 + compLen E EC R.handlePre ≤ N)
    (hLC : 5700 + compLen E EC R.chDone ≤ N) (hLR : 5700 + compLen E EC R.resume ≤ N)
    (hLO : 5700 + compLen E EC R.handlePost ≤ N) (hLF : 5700 + compLen E EC R.finish ≤ N) :
    let rc := fsRatchet2StageRC rIn hrIn w hw0 n q E EC R
    PCCaps N 5700 rc.init ∧ PCCaps N 5700 rc.pre ∧ PCCaps N 5700 rc.cd ∧
      PCCaps N 5700 rc.res ∧ PCCaps N 5700 rc.post ∧ PCCaps N 5700 rc.fin := by
  intro rc
  have hsUnitLen : (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit rfl [])).len = 0 := by
    dsimp only [ofNSerI, flatNSer]; erw [flatSer_len_eq]; rfl
  have hsBoolLen : (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl [])).len = 13 := by
    dsimp only [ofNSerI, flatNSer]; erw [flatSer_len_eq]; rfl
  have hsRLen0 := fsRatchetRTSer_len_le (ℓ := ℓ) (Pt := Pt) (w := w) [] (by decide)
  have hsRLen1 := fsRatchetRTSer_len_le (ℓ := ℓ) (Pt := Pt) (w := w) [true] (by decide)
  have hsPreLen : (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).len ≤ 1950 := by
    dsimp only [fsRatchetPreBitTSer, tserUntaggedSum, tserPrefixed, ofNSerI, flatNSer]
    erw [flatSer_len_eq]
    simp only [navCode_length, navLen, navStepsLen, flatSerLen, List.length_cons,
      List.length_nil]; omega
  have hDesIn : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 rIn hrIn ≤ 3600 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; omega
  have hDesQ : phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _
      (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))) ≤ 3600 := by
    unfold phaseDesAssoc6Len; erw [sLayPtDesLen_eq]
    try unfold sumL6 fig8PubAdT fig8HdrT PtT lpubT lctT wireSaltCtT wireSignalHdrT PlainT BV256 B U64 U32
    dsimp only [sLayPtPlainLen, aSortDesLen]; omega
  have hDesB : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ≤ 50 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have hDesU : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ≤ 50 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have hDesBU : phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩ ≤ 100 := by
    unfold phaseDesLen; erw [sLayPtDesLen_eq]; dsimp only [sLayPtPlainLen]; omega
  have mkCS : ∀ {dC dL hd tD tS} {sT : Ty (atomicSig ℓ Pt)} (S0 : TSerI w (aEnc ℓ Pt) regQ sT []),
      (∀ o, o + dL ≤ N → SmallP N (dC o)) → (∀ o, o + S0.len ≤ N → SmallP N (S0.code o)) →
      CodecSmall (singlePhaseCodecCode (S := atomicSig ℓ Pt) dC dL hd (nwTSerCode S0 regX)
        (5 + S0.len + 5) (nwTSerCode_length S0 regX) tD tS) N :=
    fun S0 hdS hsS => ⟨fun _ o ho => hdS o ho,
      fun _ o ho => sp_nwTSerCode S0 regX o (by omega) hwN ho
        (hsS (o + 5) (by dsimp only [singlePhaseCodecCode] at ho; omega))⟩
  dsimp only [rc, fsRatchet2StageRC, nativeRC2]
  have m := fun {k : ℕ} {pc} (hk : k ≤ 5700) (h : PCCaps N k pc) => h.mono hk
  refine ⟨m ?_ (initPCN_caps hN15 (mkCS (dL := phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 rIn hrIn) _
      (sp_phaseDesCode hw0 hwN h512 hPtN hℓN rIn hrIn)
      (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [])) hFB hHB hdst ?_),
    m ?_ (prePCN_caps hN15 (mkCS _ (sp_phaseDesAssoc6Code hw0 hwN h512 hPtN hℓN _ _ _ _ _ _ _)
      sp_fsRatchetPreBitTSer) hFB hdst ?_),
    m ?_ (cdPCN_caps hN15 (mkCS (dL := phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial) _
      (sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial)
      (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .unit rfl [])) hFB hdst ?_),
    m ?_ (resPCN_caps hN15 (mkCS (dL := phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial) _
      (sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial) (sp_fsRatchetRTSer [])) hFB hdst ?_),
    m ?_ (handlePCN_caps hN15 (mkCS _ (sp_phaseDesAssoc6Code hw0 hwN h512 hPtN hℓN _ _ _ _ _ _ _)
      (sp_fsRatchetRTSer [])) hFB hdst ?_),
    m ?_ (fin2PCN_caps hN15 (mkCS (dL := phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit)
      ⟨trivial, trivial⟩) _
      (sp_phaseDesCode hw0 hwN h512 hPtN hℓN (.prod .bool .unit) ⟨trivial, trivial⟩)
      (sp_flatNSer (ℓ := ℓ) (Pt := Pt) (w := w) .bool rfl [])) hFB hdst ?_)⟩ <;>
    (dsimp only [singlePhaseCodecCode]; omega)

end WidthQueryCodec

/-! ## §3. Exact Per-Macro `liftExprLen`, `exprOpW`, `exprLitW`, and Small-HMAC Bounds -/

section MacroBounds

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

private def fsSmallHmacOp : (atomicFsOps ℓ Pt C encT).Op → Prop
  | .inr (.inr (.hmacSha256Op w_tag)) => w_tag.1 < 2 ^ 32
  | _ => True

private def fsSmallHmacOpExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → Prop :=
  Sum.elim (fsSmallHmacOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (fun _ => True)

private def fsOpWLen : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpLenTight p + 12
  | .inr _ => 1124

private def fsOpWLenExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsOpWLen o
  | .inr (.idKey _) => 33
  | .inr (.lIds66 _) => 348

private def fsOpW (ℓ : ℕ) : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpWTight ℓ p
  | .inr _ => 0

private theorem fsOpW_eq : (fsOpW ℓ (Pt := Pt) (C := C) (encT := encT)) = fsOpWTight ℓ := by
  funext o; rcases o with _ | _ <;> rfl

private def fsOpWExt (ℓ : ℕ) : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsOpW ℓ o
  | .inr (.idKey _) => 0
  | .inr (.lIds66 _) => 332

private theorem fsOpWExt_eq :
    (fsOpWExt ℓ (Pt := Pt) (C := C) (encT := encT)) = dynOpW (fsOpWTight ℓ) := by
  funext o; rcases o with (_ | _) | (_ | _) <;> rfl

private theorem fsLiftOpW_le {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o : (atomicFsOps ℓ Pt C encT).Op) :
    liftOpMacroL (fsTbl ℓ Pt pe C encT) fsOpLenTight (fun _ => 1100) o ≤ fsOpWLen o := by
  dsimp only [liftOpMacroL]
  rcases o with _ | (⟨⟩ | s)
  · exact le_rfl
  · exact le_rfl
  · cases s <;> exact le_rfl

private theorem fsLiftOpWExt_le {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op) :
    liftOpMacroL (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenTight) (fun _ => 1100) o ≤
      fsOpWLenExt o := by
  dsimp only [liftOpMacroL]; rcases o with (_ | (⟨⟩ | s)) | (_ | _) <;> exact le_rfl

private theorem liftExprLen_fs_le_macro {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') {Γ t} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    liftExprLen (fsTbl ℓ Pt pe C encT) fsOpLenTight (fun _ => 1100) e ≤ macroExprLen fsOpWLen e :=
  (liftExprLen_le_macroExprLen _ _ _ e).trans (macroExprLen_mono (fsLiftOpW_le pe) e)

private theorem liftExprLen_fsExt_le_macro {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ t} (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenTight) (fun _ => 1100) e ≤
      macroExprLen fsOpWLenExt e :=
  (liftExprLen_le_macroExprLen _ _ _ e).trans (macroExprLen_mono (fsLiftOpWExt_le pe) e)

private theorem liftCompLen_fsExt_le_macro {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t) :
    liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl I)
        (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c ≤
      macroCompLen fsOpWLenExt (fun _ => 87) (fun _ => 1112) c :=
  (liftCompLen_le_macroCompLen I E _ _ _ _ _ c).trans
    (macroCompLen_mono (fsLiftOpWExt_le pe)
      (fun _ => by dsimp only [liftSampMacroL, noStbl]; exact le_rfl)
      (fun _ => by dsimp only [liftQueryMacroL]; exact le_rfl) c)

private theorem pureOpLiftFs_hPure {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (p : AtomicPureOp) :
    qFree (fsTbl ℓ Pt pe C encT)
      ((pureOpLiftFs ℓ Pt C encT).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true := rfl

private theorem pureOpLiftFs_hSerW {Δ}
    (e : Expr (atomicFsOps ℓ Pt C encT) Δ (AtomicPureOp.idKeySerialize.dom ℓ Pt)) :
    exprOpW (fsOpWTight ℓ) ((pureOpLiftFs ℓ Pt C encT).mkPure .idKeySerialize e) ≤
      exprOpW (fsOpWTight ℓ) e + 88 := by
  change 88 + exprOpW (fsOpWTight ℓ) e ≤ exprOpW (fsOpWTight ℓ) e + 88; omega

private theorem pureOpLiftFs_hCatW {Δ}
    (e : Expr (atomicFsOps ℓ Pt C encT) Δ ((AtomicPureOp.bytesCat 33 33).dom ℓ Pt)) :
    exprOpW (fsOpWTight ℓ) ((pureOpLiftFs ℓ Pt C encT).mkPure (.bytesCat 33 33) e) ≤
      exprOpW (fsOpWTight ℓ) e + 156 := by
  change 24 + 2 * (33 + 33) + exprOpW (fsOpWTight ℓ) e ≤ exprOpW (fsOpWTight ℓ) e + 156; omega

private def fsSmallHmacBad : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inr (.inr (.hmacSha256Op w_tag)) => if w_tag.1 < 2 ^ 32 then 0 else 1
  | _ => 0

private def fsSmallHmacBadExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsSmallHmacBad o
  | .inr _ => 0

private theorem fsSmallHmac_of_bad0 (o : (atomicFsOps ℓ Pt C encT).Op) (ho : fsSmallHmacBad o = 0) :
    fsSmallHmacOp o := by
  rcases o with _ | (⟨⟩ | s) <;> try trivial
  cases s with
  | hmacSha256Op _ => dsimp only [fsSmallHmacBad] at ho; split_ifs at ho with hlt; exact hlt
  | _ => trivial

private theorem compOps_fsSmallHmac_of_zero {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t)
    (h : astCompM (opWSpec I (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) c ≤ 0) :
    CompOps fsSmallHmacOp c :=
  compOps_of_opW_zero (I := I) fsSmallHmac_of_bad0 h

private theorem exprOps_fsSmallHmacExt_of_zero {Γ t}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t)
    (h : astExprM (opWSpec (coinOnlyBaseIface ℓ Pt)
        (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e ≤ 0) :
    ExprOps fsSmallHmacOpExt e :=
  exprOps_of_opW_zero (I := coinOnlyBaseIface ℓ Pt)
    (fun o ho => by rcases o with o | _; exact fsSmallHmac_of_bad0 o ho; trivial) h

private theorem astExprM_liftStaticE_opW (f : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ)
    ⦃Γ t⦄ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    astExprM (opWSpec (coinOnlyBaseIface ℓ Pt) f) (liftStaticE e) =
      astExprM (opWSpec (coinOnlyBaseIface ℓ Pt) (fun o => f (.inl o))) e := by
  rw [← exprOpW_eq_ast, ← exprOpW_eq_ast]; exact exprOpW_liftStaticE f e

private theorem astExprM_liftStaticE_fsL ⦃Γ t⦄ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    astExprM (macroLenSpec (coinOnlyBaseIface ℓ Pt)
        (fsOpWLenExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (fun _ => 0) Empty.elim)
        (liftStaticE e) =
      astExprM (macroLenSpec (coinOnlyBaseIface ℓ Pt)
        (fsOpWLen (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (fun _ => 0) Empty.elim) e := by
  rw [← macroExprLen_eq_ast, ← macroExprLen_eq_ast]; exact macroExprLen_liftStaticE fsOpWLenExt e

private theorem astExprM_liftStaticE_fsLit ⦃Γ t⦄ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    astExprM (litWSpec (atomicSig ℓ Pt) (dynExtOps (atomicFsOps ℓ Pt C encT))
        (coinOnlyBaseIface ℓ Pt)) (liftStaticE e) =
      astExprM (litWSpec (atomicSig ℓ Pt) (atomicFsOps ℓ Pt C encT)
        (coinOnlyBaseIface ℓ Pt)) e := by
  rw [← exprLitW_eq_ast, ← exprLitW_eq_ast]; exact exprLitW_liftStaticE e

private theorem fsMacro_lPubOf {Γ} (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hH : ExprOps fsSmallHmacOp cV) :
    macroExprLen fsOpWLen (lPubOfExpr ℓ Pt C encT cV) ≤ macroExprLen fsOpWLen cV + 2000 ∧
    exprOpW (fsOpWTight ℓ) (lPubOfExpr ℓ Pt C encT cV) ≤ exprOpW (fsOpWTight ℓ) cV + 7200 ∧
    exprLitW (lPubOfExpr ℓ Pt C encT cV) = exprLitW cV ∧
    ExprOps fsSmallHmacOp (lPubOfExpr ℓ Pt C encT cV) := by
  refine ⟨?_, ?_,
    by dsimp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, exprLitW]; omega,
    ⟨hH, ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩⟩
  · simp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, macroExprLen,
      fsOpWLen, pureOpLenTight, Computational.Proofs.WordRAM.Session.TightAdviceCore.isCompMFTbl0Op,
      Bool.false_eq_true, ↓reduceIte]; omega
  · rw [← fsOpW_eq]
    simp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, exprOpW, fsOpW,
      pureOpWTight]; omega

private theorem fsMacro_sampleIdeal (hℓ : ℓ < 10 ^ 6) {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsL : ∀ {Γ} (b : AtomicBaseUnif),
      macroCompLen fsOpWLen (fun _ => 87) (fun _ => 1112) (sampU (Γ := Γ) b) ≤ 95)
    (hsW : ∀ {Γ} (b : AtomicBaseUnif), compOpW (fsOpWTight ℓ) (sampU (Γ := Γ) b) = 0)
    (hsLit : ∀ {Γ} (b : AtomicBaseUnif), compLitW (sampU (Γ := Γ) b) = 0)
    (hsH : ∀ {Γ} (b : AtomicBaseUnif), CompOps fsSmallHmacOp (sampU (Γ := Γ) b)) :
    macroCompLen fsOpWLen (fun _ => 87) (fun _ => 1112) (sampleIdealComp ℓ Pt C encT sampU) ≤ 6550 ∧
    compOpW (fsOpWTight ℓ) (sampleIdealComp ℓ Pt C encT sampU) ≤ 34000 ∧
    compLitW (sampleIdealComp ℓ Pt C encT sampU) ≤ 120 ∧
    CompOps fsSmallHmacOp (sampleIdealComp ℓ Pt C encT sampU) := by
  have hbnb : bits (CryptoGames.CBC.nBlocks ℓ) ≤ 20 :=
    bits_le_of_lt_two_pow (by decide) (by unfold CryptoGames.CBC.nBlocks; omega)
  have hsL1 : astCompM (macroLenSpec I fsOpWLen (fun _ => 87) (fun _ => 1112))
      (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 95 := by rw [← macroCompLen_eq_ast]; exact hsL .bv128
  have hsW1 : astCompM (opWSpec I (fsOpW ℓ)) (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← compOpW_eq_ast, fsOpW_eq]; exact (hsW .bv128).le
  have hsLit1 : astCompM (litWSpec (atomicSig ℓ Pt) (atomicFsOps ℓ Pt C encT) I)
      (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← compLitW_eq_ast]; exact (hsLit .bv128).le
  have hBadOf : astCompM (opWSpec I (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
      (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← compOpW_eq_ast]
    have hE : ∀ {Δ u} (e : Expr (atomicFsOps ℓ Pt C encT) Δ u),
        ExprOps fsSmallHmacOp e → exprOpW fsSmallHmacBad e = 0 := by
      intro Δ u e; induction e with
      | op o _ ih =>
        intro ⟨ho, ha⟩; dsimp only [exprOpW]; rw [ih ha, Nat.add_zero]
        rcases o with _ | (⟨⟩ | s) <;> try rfl
        cases s with
        | hmacSha256Op _ =>
          dsimp only [fsSmallHmacBad, fsSmallHmacOp] at ho ⊢; simp only [ho, ↓reduceIte]
        | _ => rfl
      | _ => intro h; simp_all only [ExprOps, exprOpW]
    have hC : ∀ {Δ u} (c : Comp (atomicFsOps ℓ Pt C encT) I Δ u),
        CompOps fsSmallHmacOp c → compOpW fsSmallHmacBad c = 0 := by
      intro Δ u c; induction c <;> intro h <;> simp_all only [CompOps, compOpW]
    exact (hC (sampU .bv128) (hsH .bv128)).le
  exact ⟨by rw [macroCompLen_eq_ast]; auto_ast,
    by rw [← fsOpW_eq, compOpW_eq_ast]; auto_ast,
    by rw [compLitW_eq_ast]; auto_ast,
    compOps_fsSmallHmac_of_zero _ (by auto_ast)⟩

private theorem fsMacro_sampleMsgKey {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ}
    (sampU : ∀ {Δ} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Δ (.base b.sort))
    (hsL : ∀ {Δ} (b : AtomicBaseUnif),
      macroCompLen fsOpWLen (fun _ => 87) (fun _ => 1112) (sampU (Δ := Δ) b) ≤ 95)
    (hsW : ∀ {Δ} (b : AtomicBaseUnif), compOpW (fsOpWTight ℓ) (sampU (Δ := Δ) b) = 0)
    (hsLit : ∀ {Δ} (b : AtomicBaseUnif), compLitW (sampU (Δ := Δ) b) = 0)
    (hsH : ∀ {Δ} (b : AtomicBaseUnif), CompOps fsSmallHmacOp (sampU (Δ := Δ) b)) :
    macroCompLen fsOpWLen (fun _ => 87) (fun _ => 1112)
        (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) ≤ 420 ∧
    compOpW (fsOpWTight ℓ) (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) = 0 ∧
    compLitW (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) = 0 ∧
    CompOps fsSmallHmacOp (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) := by
  have h1 := hsL (Δ := Γ) .bv256
  have h2 := hsL (Δ := .base AtomicBaseUnif.bv256.sort :: Γ) .bv128
  have h3 := hsL (Δ := .base AtomicBaseUnif.bv128.sort :: .base AtomicBaseUnif.bv256.sort :: Γ) .bv256
  exact ⟨by dsimp only [sampleMsgKeyComp, macroCompLen, macroExprLen]; omega,
    by dsimp only [sampleMsgKeyComp, compOpW, exprOpW]; rw [hsW, hsW, hsW],
    by dsimp only [sampleMsgKeyComp, compLitW, exprLitW]; rw [hsLit, hsLit, hsLit],
    ⟨hsH _, hsH _, hsH _, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩

private def hybOpLBound :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 2800 | .inr .enc => 9600 | .inr .dec => 13200 | .inr .saltOf => 50
  | .inr .eqAD => 4750 | .inr .eqM => 200 | .inr .eqC => 1100 | .inr .eqSalt => 50

private def hybOpWBound :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 14000 | .inr .enc => 12500 | .inr .dec => 20000 | .inr .saltOf => 0
  | .inr .eqAD => 500 | .inr .eqM => 100 | .inr .eqC => 300 | .inr .eqSalt => 0

private def swOpLBound :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inl .enc => 7700 | .inl .dec => 10700 | .inl .saltOf => 200 | .inl .eqAD => 5100
  | .inl .eqM => 200 | .inl .eqC => 1100 | .inl .eqSalt => 200
  | .inr (.inl .enc) => 9600 | .inr (.inl .dec) => 13200 | .inr (.inl .saltOf) => 200
  | .inr (.inl .eqAD) => 5100 | .inr (.inl .eqM) => 200 | .inr (.inl .eqC) => 1100
  | .inr (.inl .eqSalt) => 200 | .inr (.inr .idsOf) => 950 | .inr (.inr .hdrOf) => 2400
  | .inr (.inr .eqHdr) => 2300 | .inr (.inr .fitPlainOp) => 200

private def swOpWBound :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inl .enc => 10500 | .inl .dec => 18000 | .inl .saltOf => 0 | .inl .eqAD => 500
  | .inl .eqM => 100 | .inl .eqC => 300 | .inl .eqSalt => 100
  | .inr (.inl .enc) => 12500 | .inr (.inl .dec) => 20000 | .inr (.inl .saltOf) => 0
  | .inr (.inl .eqAD) => 500 | .inr (.inl .eqM) => 100 | .inr (.inl .eqC) => 300
  | .inr (.inl .eqSalt) => 100 | .inr (.inr .idsOf) => 700 | .inr (.inr .hdrOf) => 9000
  | .inr (.inr .eqHdr) => 600 | .inr (.inr .fitPlainOp) => 65000

private theorem opMacroExt_caps_aux {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ t} (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) {L W : ℕ}
    (hL : macroExprLen fsOpWLenExt e + 6 ≤ L) (hW : exprOpW (dynOpW (fsOpWTight ℓ)) e ≤ W)
    (hLit : exprLitW e ≤ 80) (hH : ExprOps fsSmallHmacOpExt e) :
    liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenTight) (fun _ => 1100) e + 6 ≤ L ∧
    exprOpW (dynOpW (fsOpWTight ℓ)) e ≤ W ∧ exprLitW e ≤ 80 ∧ ExprOps fsSmallHmacOpExt e :=
  ⟨(Nat.add_le_add_right (liftExprLen_fsExt_le_macro pe e) 6).trans hL, hW, hLit, hH⟩

private theorem hybOpMacroExt_caps [DecidableEq Pt] {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o : (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op) :
    let e := hybOpMacroExt ℓ (Pt := Pt) C encT o
    liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenTight) (fun _ => 1100) e + 6 ≤
      hybOpLBound o ∧
    exprOpW (dynOpW (fsOpWTight ℓ)) e ≤ hybOpWBound o ∧ exprLitW e ≤ 80 ∧
      ExprOps fsSmallHmacOpExt e := by
  have hL := astExprM_liftStaticE_fsL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hW := astExprM_liftStaticE_opW (fsOpWExt ℓ (Pt := Pt) (C := C) (encT := encT))
  have hLit := astExprM_liftStaticE_fsLit (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hBad := astExprM_liftStaticE_opW (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
  refine opMacroExt_caps_aux pe _ ?_ ?_ ?_ (exprOps_fsSmallHmacExt_of_zero _ ?_)
  · rcases o with ⟨⟩ | o <;> try cases o
    all_goals (rw [macroExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim]; auto_ast)
  · rcases o with ⟨⟩ | o <;> try cases o
    all_goals (rw [← fsOpWExt_eq, exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with ⟨⟩ | o <;> try cases o
    all_goals (rw [exprLitW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with ⟨⟩ | o <;> try cases o
    all_goals auto_ast

private theorem swOpMacroExt_caps [DecidableEq Pt] (hℓ : ℓ < 10 ^ 6)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (o : (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op) :
    let e := swOpMacroExt ℓ (Pt := Pt) C encT o
    liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenTight) (fun _ => 1100) e + 6 ≤
      swOpLBound o ∧
    exprOpW (dynOpW (fsOpWTight ℓ)) e ≤ swOpWBound o ∧ exprLitW e ≤ 80 ∧
      ExprOps fsSmallHmacOpExt e := by
  have hL := astExprM_liftStaticE_fsL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hW := astExprM_liftStaticE_opW (fsOpWExt ℓ (Pt := Pt) (C := C) (encT := encT))
  have hLit := astExprM_liftStaticE_fsLit (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hBad := astExprM_liftStaticE_opW (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
  refine opMacroExt_caps_aux pe _ ?_ ?_ ?_ (exprOps_fsSmallHmacExt_of_zero _ ?_)
  · rcases o with o | o | o <;> cases o <;>
      (dsimp only [swOpLBound]
       rw [macroExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim]; auto_ast)
  · rcases o with o | o | o <;> cases o <;>
      (dsimp only [swOpWBound]; rw [← fsOpWExt_eq, exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]
       auto_ast)
  · rcases o with o | o | o <;> cases o <;>
      (rw [exprLitW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with o | o | o <;> cases o <;> auto_ast

end MacroBounds

/-! ## §4. Exact `macroCompLen` / `compOpW` / `compLitW` Bounds on the 9 Source Programs -/

section SourceProgramBounds

local macro "close_sw_prog_caps" R:ident : tactic =>
  `(tactic| (
    refine ⟨?_, ?_, ?_⟩
    · rw [macroCompLen_eq_ast swOpLBound _ _ (CostedReduction.init $R),
        macroCompLen_eq_ast swOpLBound _ _ (CostedReduction.handle $R),
        macroCompLen_eq_ast swOpLBound _ _ (CostedReduction.finish $R)]
      dsimp only [$R:ident]; auto_ast
    · rw [compOpW_eq_ast swOpWBound (CostedReduction.init $R),
        compOpW_eq_ast swOpWBound (CostedReduction.handle $R),
        compOpW_eq_ast swOpWBound (CostedReduction.finish $R)]
      try rw [compSQWeight_eq_ast _ _ (CostedReduction.init $R),
        compSQWeight_eq_ast _ _ (CostedReduction.handle $R),
        compSQWeight_eq_ast _ _ (CostedReduction.finish $R)]
      dsimp only [$R:ident]; auto_ast
    · rw [compLitW_eq_ast (CostedReduction.init $R),
        compLitW_eq_ast (CostedReduction.handle $R),
        compLitW_eq_ast (CostedReduction.finish $R),
        compOpW_eq_ast _ (CostedReduction.init $R),
        compOpW_eq_ast _ (CostedReduction.handle $R),
        compOpW_eq_ast _ (CostedReduction.finish $R)]
      try rw [compSQWeight_eq_ast _ _ (CostedReduction.init $R),
        compSQWeight_eq_ast _ _ (CostedReduction.handle $R),
        compSQWeight_eq_ast _ _ (CostedReduction.finish $R)]
      dsimp only [$R:ident]; auto_ast))

private theorem pubRedProg_caps {SS RS AD M C Pub : Type} (pubOf : C → Option Pub) :
    let R := pubRedProg (SS := SS) (RS := RS) (AD := AD) (M := M) pubOf 1
    macroCompLen (fun _ => 2100) (fun _ => 0) (fun _ => 1130) R.init +
      macroCompLen (fun _ => 2100) (fun _ => 0) (fun _ => 1130) R.handle +
      macroCompLen (fun _ => 2100) (fun _ => 0) (fun _ => 1130) R.finish ≤ 25000 ∧
    compOpW (fun _ => 7200) R.init + compOpW (fun _ => 7200) R.handle +
      compOpW (fun _ => 7200) R.finish ≤ 20000 ∧
    compLitW R.init + compLitW R.handle + compLitW R.finish = 0 := by
  intro R; refine ⟨?_, ?_, Nat.eq_zero_of_le_zero ?_⟩
  · rw [macroCompLen_eq_ast (fun _ => 2100) (fun _ => 0) (fun _ => 1130) R.init,
      macroCompLen_eq_ast (fun _ => 2100) (fun _ => 0) (fun _ => 1130) R.handle,
      macroCompLen_eq_ast (fun _ => 2100) (fun _ => 0) (fun _ => 1130) R.finish]
    dsimp only [R]; auto_ast
  · rw [compOpW_eq_ast _ R.init, compOpW_eq_ast _ R.handle, compOpW_eq_ast _ R.finish]
    dsimp only [R]; auto_ast
  · rw [compLitW_eq_ast R.init, compLitW_eq_ast R.handle, compLitW_eq_ast R.finish]
    dsimp only [R]; auto_ast

section SwProgCaps
variable {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)

private abbrev SwProgSpec {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (opL opW : O.Op → ℕ) (sL sW sLit : I.smp.Samp → ℕ) (L W Lit : ℕ)
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop :=
  macroCompLen opL sL (fun _ => 1130) R.init + macroCompLen opL sL (fun _ => 1130) R.handle +
      macroCompLen opL sL (fun _ => 1130) R.finish ≤ L ∧
  (compOpW opW R.init + compOpW opW R.handle + compOpW opW R.finish) +
      (compSQWeight sW (fun _ => 0) R.init + compSQWeight sW (fun _ => 0) R.handle +
        compSQWeight sW (fun _ => 0) R.finish) ≤ W ∧
  (compLitW R.init + compLitW R.handle + compLitW R.finish) +
      (compOpW (fun _ => 80) R.init + compOpW (fun _ => 80) R.handle + compOpW (fun _ => 80) R.finish) +
      (compSQWeight sLit (fun _ => 0) R.init + compSQWeight sLit (fun _ => 0) R.handle +
        compSQWeight sLit (fun _ => 0) R.finish) ≤ Lit

private def lSaltSampL :
    (CryptoGames.AEAD.Costed.saltRedIface C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl (.inr ()) => 6600 | _ => 100
private def lSaltSampW :
    (CryptoGames.AEAD.Costed.saltRedIface C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl (.inr ()) => 34000 | _ => 0
private def lSaltSampLit :
    (CryptoGames.AEAD.Costed.saltRedIface C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl (.inr ()) => 120 | _ => 0

private def slotSampLBound :
    (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 6600 | .inr (.base false) => 450 | _ => 100
private def slotSampWBound :
    (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 34000 | _ => 0
private def slotSampLitBound :
    (CryptoGames.AEAD.Costed.slotOtccaIface C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 120 | _ => 0

private theorem lSaltRedProg_caps [DecidableEq Pt] :
    let R := CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg (Pt := Pt) C
      clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
    SwProgSpec swOpLBound swOpWBound (lSaltSampL C encT) (lSaltSampW C encT) (lSaltSampLit C encT)
      50000 100000 2500 R := by
  intro R; close_sw_prog_caps R

private theorem lWireRedProg_caps [DecidableEq Pt] (qR : ℕ) (hbq : bits qR ≤ 192) :
    let R := CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg (Pt := Pt) C
      clampedProtoSignalCodec ℓ encT defaultIdOf 1 0 qR
    SwProgSpec swOpLBound swOpWBound (fun _ => 100) (fun _ => 0) (fun _ => 0)
      30000 100000 2500 R := by
  intro R; close_sw_prog_caps R

private theorem slotSaltRedProg_caps [DecidableEq Pt] (N k qR : ℕ)
    (hbN : bits N ≤ 200) (hbk : bits k ≤ 200) (hbk1 : bits (k + 1) ≤ 200) (hbq : bits qR ≤ 200) :
    let R := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltRedProg (Pt := Pt) C
      clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 N k qR
    SwProgSpec swOpLBound swOpWBound (slotSampLBound C encT) (slotSampWBound C encT)
      (slotSampLitBound C encT) 98000 180000 8000 R := by
  intro R; close_sw_prog_caps R

private theorem slotWireRedProg_caps [DecidableEq Pt] (k qR : ℕ)
    (hbk : bits k ≤ 200) (hbk1 : bits (k + 1) ≤ 200) (hbq : bits qR ≤ 200) :
    let R := CryptoGames.Ratchet.LibsignalInst.Costed.slotWireRedProg (Pt := Pt) C
      clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 k qR
    SwProgSpec swOpLBound swOpWBound (slotSampLBound C encT) (slotSampWBound C encT)
      (slotSampLitBound C encT) 98000 180000 8000 R := by
  intro R; close_sw_prog_caps R

end SwProgCaps

private abbrev HOps {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps (S := fsSig CK MK AD Unit M C)
      (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs)) (fun pw => (G pw.1).gen pw.2) 1)
    (CryptoGames.OTCCA.Costed.otccaOps (S := fsSig CK MK AD Unit M C)
      (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg) (.base .ct) ae 1 .unit
      (fun _ => ()))

end SourceProgramBounds

/-! ## §5. Generic 1-Stage & 2-Stage Tight Closers and Master `dynFsCompiledReds_tight36` -/

section TightClosers

private abbrev fsTL {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ t}
    (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t) : ℕ :=
  tightCompLen fsOpLenTight 75 (fun _ => 1100) c

private abbrev fsLiftL {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T)
    (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T') {Γ t}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t) : ℕ :=
  liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl I)
    (dynOpLen fsOpLenTight) 75 (fun _ => 1100) c

private abbrev red1Sum {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (f : ∀ {Γ t}, Comp O I Γ t → ℕ) (R : CostedReduction O I G Cd rIn aIn aOut out) : ℕ :=
  f R.init + f R.handle + f R.finish

private abbrev red2Sum {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (f : ∀ {Γ t}, Comp O I Γ t → ℕ)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : ℕ :=
  f R.init + f R.handlePre + f R.resume + f R.handlePost + f R.chDone + f R.finish

private theorem queriesIn_reSampC_top {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {U : (reSampI I f).Tag → Prop} (hU : ∀ g, U g) :
    ∀ {Γ t} (c : Comp O I Γ t), QueriesIn (I := reSampI I f) U (reSampC f c)
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query g _ => hU g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_reSampC_top f hU c, queriesIn_reSampC_top f hU k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_reSampC_top f hU b

private theorem queriesIn_fsLift_of_small {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {J : Iface (atomicSig ℓ Pt) T}
    (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T') (f : SampFn J)
    {R : RestQ (atomicSig ℓ Pt) T'}
    {U : (Iface.addRest (withOpQ (reSampI J f) E (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f))) R).Tag → Prop}
    (hPrim : ∀ o h, fsSmallHmacOp o → U (.inl (.inl ⟨o, h⟩)))
    (hTag : ∀ g, U (.inl (.inr (.inr g))))
    {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t) (hH : CompOps fsSmallHmacOp c) :
    QueriesIn U (Comp.inlR _ R (liftC (reSampI J f) E (fsTbl ℓ Pt pe C encT)
      (noStbl (reSampI J f)) (reSampC f c))) :=
  (queriesIn_inlR _ _ _).2 (queriesIn_liftC (fun _ h => nomatch h) _
    (CompOps.mono (fun o ho h => hPrim o h ho) _ ((compOps_reSampC f _ c).2 hH))
    (queriesIn_reSampC_top f hTag c))

private theorem fsSmallAdvTag_prim {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW} {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : (fsTblAdv ℓ Pt C encT W o).isSome = true)
    (ho : fsSmallHmacOp o) : fsSmallAdvTag (W := W) (I := J) (.inl (.inl ⟨o, h⟩)) = true := by
  rcases o with _ | (⟨⟩ | symOp)
  · exact nomatch h
  · rfl
  · cases symOp with
    | hmacSha256Op _ =>
      dsimp only [fsSmallHmacOp] at ho; dsimp only [fsSmallAdvTag]; exact decide_eq_true ho
    | _ => rfl

private theorem fsSmallCoinTag_prim {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : (fsTblCoin ℓ Pt C encT o).isSome = true)
    (ho : fsSmallHmacOp o) : fsSmallCoinTag (w := w) (hw0 := hw0) (.inl (.inl ⟨o, h⟩)) = true := by
  rcases o with _ | (⟨⟩ | symOp)
  · exact nomatch h
  · rfl
  · cases symOp with
    | hmacSha256Op _ =>
      dsimp only [fsSmallHmacOp] at ho; dsimp only [fsSmallCoinTag]; exact decide_eq_true ho
    | _ => rfl

private theorem fs_extR32 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {E : ExtCode (atomicFsOps ℓ Pt C encT)} (h : ExtR 7 E) : ExtR 32 E where
  findB K ra rb := (h.findB K ra rb).trans (by omega)
  anyB K ra rb := (h.anyB K ra rb).trans (by omega)
  mapB K ra rb := (h.mapB K ra rb).trans (by omega)
  foldrB K ra rb rc := (h.foldrB K ra rb rc).trans (by omega)
  op o ra := (h.op o ra).trans (by omega)

private theorem fs_sumInl_opReq0 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (E₁ : ExtCode (atomicPureOps ℓ Pt)) (o : (atomicFsOps ℓ Pt C encT).Op) (ra : ℕ)
    (h0 : fsOpLenTight o = 0) :
    (Computational.Proofs.WordRAM.Session.FsExtCode.ExtCode.sumInl _ E₁).opReq o ra ≤ ra := by
  rcases o with p | _
  · have := pureOpLenTight_ge_48 p; change pureOpLenTight p = 0 at h0; omega
  · exact Nat.zero_le ra

private theorem compileFsAdv1_tight {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    (hJ : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0))
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (hER : ExtR 7 E) (hEL : ExtOpLen fsOpLenTight E)
    (hEW : ExtWOp (2 ^ 192) (fsOpWTight ℓ) E)
    (hOp0 : ∀ o ra, fsOpLenTight o = 0 → E.opReq o ra ≤ ra)
    (qc : QueryCode (fsPadIface ℓ Pt C encT W (reSampI J f))) (hQC : FsQCTightCaps fsSmallAdvTag qc)
    (cc : CodecCode (atomicSig ℓ Pt)) (hccS : CodecSmall cc (2 ^ 192))
    (hDesLe : ∀ t, cc.desLen t ≤ 3600) (hSerLe : ∀ t, cc.serLen t ≤ 2000) (xM : ℕ)
    (R₀ : CostedReduction (atomicFsOps ℓ Pt C encT) J G Cd (dynInTy .unit) .unit .bool .bool)
    (hSmall : RedOps fsSmallHmacOp R₀) {Lbody Wtot capB capL : ℕ}
    (hLen : red1Sum fsTL (fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R₀)) ≤ Lbody)
    (hWide : red1Sum compLitW (fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R₀)) +
      red1Sum (compOpW (fsOpWTight ℓ)) (fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R₀)) ≤ Wtot)
    (hCapL : 3 * 5701 + Lbody ≤ capL) (hCapB : 3 * 402 + 434 * (3 * 5701 + Lbody) + Wtot ≤ capB)
    (hLSmall : Lbody ≤ 10 ^ 9) :
    let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R₀)
    let sc := fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xM xM xM
    Red1StaticCap capB capL (compileRedB 35 w E EC RL rc) := by
  intro RL sc EC rc
  let N : ℕ := 2 ^ 192
  have hwN : w ≤ N := hWin.2.trans (by dsimp only [N]; norm_num)
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN193 : N ≤ 2 ^ 193 := by dsimp only [N]; norm_num
  have hN512 : 512 ≤ N := by dsimp only [N]; norm_num
  have hcap : wordCap w ≤ N := by
    dsimp only [wordCap, N]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  obtain ⟨hFB, hHB, _, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  let qcC := clampQueryCode fsSmallAdvTag qc
  let EC_c : ExtCodeC (atomicFsOps ℓ Pt C encT) _ := asmExtCodeC sc qcC concreteCompMapCfmCode
  have hECW : ExtWC N EC_c := asmExtWC sc qcC concreteCompMapCfmCode hN15
    (fsAdvSampCode_W ℓ Pt C encT W hw0 (by have := hWin.1; omega) hcap hN512 hJ) hQC.qW
    (concreteCompMapCfmCode_W hN15)
  have hECL : TightAdviceCore.ExtCodeCLBy 75 (fun _ => 1100) EC_c :=
    asmExtCodeC_extCodeCLBy sc qcC (fsAdvSampCode_L ℓ Pt C encT W (by have := hWin.1; omega) le_rfl hJ)
      hQC.qL
  have hECR : ExtRC 32 EC_c := asmExtRC sc qcC concreteCompMapCfmCode (by decide)
    (fsAdvSampCode_R ℓ Pt C encT W hw0 (by decide) hJ) hQC.qR (concreteCompMapCfmCode_R (by decide))
  have hPh : ∀ {Γ t} (c0 : Comp _ J Γ t), CompOps fsSmallHmacOp c0 →
      let c := Comp.inlR _ (padRestL ℓ Pt W fsCov) (liftC (reSampI J f)
        (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl (reSampI J f))
        (reSampC f c0))
      compLen E EC c = compLen E EC_c c ∧ compileComp w E EC c = compileComp w E EC_c c ∧
      compLen E EC_c c ≤ fsTL c ∧ compReq E EC_c c ≤ 32 * fsTL c := fun c0 h => by
    obtain ⟨hl, hc⟩ := compileComp_asm_clamp_eq w E sc qc fsSmallAdvTag _
      (queriesIn_fsLift_of_small _ _ f fsSmallAdvTag_prim (fun _ => rfl) c0 h)
    exact ⟨hl, hc, compLen_le_tightCompLen hEL hECL _,
      compReq_le_tightCompLen (sL := 75) (qL := fun _ => 1100) E EC_c (fs_extR32 hER) hOp0 hECR
        (by decide) (fun _ => by decide) _⟩
  obtain ⟨hLI_eq, hCI_eq, hCL_I, hCR_I⟩ := hPh R₀.init hSmall.1
  obtain ⟨hLH_eq, hCH_eq, hCL_H, hCR_H⟩ := hPh R₀.handle hSmall.2.1
  obtain ⟨hLF_eq, hCF_eq, hCL_F, hCR_F⟩ := hPh R₀.finish hSmall.2.2
  have hTeq : compileRedB 35 w E EC RL rc = compileRedB 35 w E EC_c RL rc := by
    dsimp only [RL, fsLiftRest1, Computational.Proofs.WordRAM.Session.LiftCompileJ.liftRestRed,
      ReductionDsl.OpQuery.inlRed, ReductionDsl.OpQuery.liftRed, reSampR, compileRedB, compilePhase]
    rw [hCI_eq, hCH_eq, hCF_eq]
  rw [hTeq]
  have hLen' : fsTL RL.init + fsTL RL.handle + fsTL RL.finish ≤ Lbody := hLen
  have hBigN : 5700 + 32 * 10 ^ 9 + 10000 ≤ N := by dsimp only [N]; norm_num
  have hL_I : compLen E EC RL.init ≤ fsTL RL.init := hLI_eq.symm ▸ hCL_I
  have hL_H : compLen E EC RL.handle ≤ fsTL RL.handle := hLH_eq.symm ▸ hCL_H
  have hL_F : compLen E EC RL.finish ≤ fsTL RL.finish := hLF_eq.symm ▸ hCL_F
  have hC_I : compLen E EC_c RL.init ≤ fsTL RL.init := hCL_I
  have hC_H : compLen E EC_c RL.handle ≤ fsTL RL.handle := hCL_H
  have hC_F : compLen E EC_c RL.finish ≤ fsTL RL.finish := hCL_F
  have hR_I : compReq E EC_c RL.init ≤ 32 * fsTL RL.init := hCR_I
  have hR_H : compReq E EC_c RL.handle ≤ 32 * fsTL RL.handle := hCR_H
  have hR_F : compReq E EC_c RL.finish ≤ 32 * fsTL RL.finish := hCR_F
  have hpcCaps := nativeRC_pcCaps (cP := 5700) (dst := fsDst) (xI := xM) (xS := xM) (xF := xM)
    hN15 E EC RL cc hccS hFB hHB (by change 4 ≤ 2 ^ 192; norm_num)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; linarith)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; linarith)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; omega)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; omega)
    (by have := hDesLe .bool; have := hSerLe .bool; omega)
  exact compileRedB_tight_cap (N := N) (cP := 5700) (Lbody := Lbody) (Wtot := Wtot)
    (capB := capB) (capL := capL) (opW := fsOpWTight ℓ) E EC_c RL rc hN15 hN193 hwN hEW hECW hpcCaps
    ⟨by change 4 + compReq E EC_c RL.init ≤ N; omega,
     by change 4 + compReq E EC_c RL.handle ≤ N; omega,
     by change 4 + compReq E EC_c RL.finish ≤ N; omega⟩
    (by omega) hWide (by omega) hCapL hCapB

private theorem compileFs2Stage_tight {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (hrInLen : sLayPtPlainLen rIn ≤ 3500)
    (sc : SampCode I) (hscW : SampW (2 ^ 192) sc) (hscL : SampL 75 sc) (hscR : SampR 32 sc)
    (qc : QueryCode I) (U : I.Tag → Bool) (hQC : FsQCTightCaps U qc)
    (RL : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hQueries : RedQueriesIn2 (fun g => U g = true) RL) {Lbody Wtot capB capL : ℕ}
    (hLen : red2Sum fsTL RL ≤ Lbody)
    (hWide : red2Sum compLitW RL + red2Sum (compOpW (fsOpWTight ℓ)) RL ≤ Wtot)
    (hCapL : 6 * 5701 + Lbody ≤ capL) (hCapB : 6 * 402 + 434 * (6 * 5701 + Lbody) + Wtot ≤ capB)
    (hLSmall : Lbody ≤ 10 ^ 9) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := fsRatchet2StageRC rIn hrIn w hw0 n q E EC RL
    Red2StaticCap capB capL (compileRed2B 35 w E EC RL rc) := by
  intro E EC rc
  let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := fs_word_bounds hWin hℓ hPt
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN193 : N ≤ 2 ^ 193 := by dsimp only [N]; norm_num
  obtain ⟨hFB, hHB, _, _, _, _, _, _⟩ := fs_hWidth_caps hWin hℓ hW
  let qcC := clampQueryCode U qc
  let EC_c : ExtCodeC (atomicFsOps ℓ Pt C encT) _ := asmExtCodeC sc qcC concreteCompMapCfmCode
  have hER := fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt)
  have hEL := fsEMF_sigParse_extOpLen C encT hw64 (ℓ := ℓ) (Pt := Pt)
  have hEW := fsEMF_sigParse_extWOp_tight C encT hw64 hN15 hwN (ℓ := ℓ) (Pt := Pt)
  have hECW : ExtWC N EC_c :=
    asmExtWC sc qcC concreteCompMapCfmCode hN15 hscW hQC.qW (concreteCompMapCfmCode_W hN15)
  have hECL : TightAdviceCore.ExtCodeCLBy 75 (fun _ => 1100) EC_c :=
    asmExtCodeC_extCodeCLBy sc qcC hscL hQC.qL
  have hECR : ExtRC 32 EC_c :=
    asmExtRC sc qcC concreteCompMapCfmCode (by decide) hscR hQC.qR (concreteCompMapCfmCode_R (by decide))
  have hPh : ∀ {Γ t} (c : Comp _ I Γ t), QueriesIn (fun g => U g = true) c →
      compLen E EC c = compLen E EC_c c ∧ compileComp w E EC c = compileComp w E EC_c c ∧
      compLen E EC_c c ≤ fsTL c ∧ compReq E EC_c c ≤ 32 * fsTL c := fun c hq => by
    obtain ⟨hl, hc⟩ := compileComp_asm_clamp_eq w E sc qc U c hq
    exact ⟨hl, hc, compLen_le_tightCompLen hEL hECL c,
      compReq_le_tightCompLen (sL := 75) (qL := fun _ => 1100) E EC_c (fs_extR32 hER)
        (fs_sumInl_opReq0 _) hECR (by decide) (fun _ => by decide) c⟩
  obtain ⟨hLI_eq, hCI_eq, hCL_I, hCR_I⟩ := hPh RL.init hQueries.init
  obtain ⟨hLP_eq, hCP_eq, hCL_P, hCR_P⟩ := hPh RL.handlePre hQueries.handlePre
  obtain ⟨hLC_eq, hCC_eq, hCL_C, hCR_C⟩ := hPh RL.chDone hQueries.chDone
  obtain ⟨hLR_eq, hCR_eq, hCL_R, hCR_R⟩ := hPh RL.resume hQueries.resume
  obtain ⟨hLO_eq, hCO_eq, hCL_O, hCR_O⟩ := hPh RL.handlePost hQueries.handlePost
  obtain ⟨hLF_eq, hCF_eq, hCL_F, hCR_F⟩ := hPh RL.finish hQueries.finish
  have hTeq : compileRed2B 35 w E EC RL rc = compileRed2B 35 w E EC_c RL rc := by
    dsimp only [compileRed2B, compilePhase]; rw [hCI_eq, hCP_eq, hCC_eq, hCR_eq, hCO_eq, hCF_eq]
  rw [hTeq]
  dsimp only [red2Sum] at hLen
  have hBigN : 5700 + 32 * 10 ^ 9 + 10000 ≤ N := by dsimp only [N]; norm_num
  have hpc2 := fsRatchet2StageRC_pcCaps (q := q) rIn hrIn hrInLen hw0 hN15 hwN hN512 hPtN hℓN hFB hHB
    (by change 4 ≤ 2 ^ 192; norm_num) E EC RL
    (by rw [hLI_eq]; omega) (by rw [hLP_eq]; omega) (by rw [hLC_eq]; omega)
    (by rw [hLR_eq]; omega) (by rw [hLO_eq]; omega) (by rw [hLF_eq]; omega)
  have hpc : ∀ {pc}, PCCaps N 5700 pc →
      pc.pre.length + pc.suf.length ≤ 5700 ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N := fun h => ⟨h.1, by have := h.2.1; omega, h.2.2⟩
  have hpcAll : ∀ pc ∈ [rc.init, rc.pre, rc.cd, rc.res, rc.post, rc.fin],
      pc.pre.length + pc.suf.length ≤ 5700 ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N := by
    intro pc hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpc hpc2.1
    · exact hpc hpc2.2.1
    · exact hpc hpc2.2.2.1
    · exact hpc hpc2.2.2.2.1
    · exact hpc hpc2.2.2.2.2.1
    · exact hpc hpc2.2.2.2.2.2
  exact compileRed2B_tight_cap (N := N) (cP := 5700) (Lbody := Lbody) (Wtot := Wtot)
    (capB := capB) (capL := capL) (opW := fsOpWTight ℓ) E EC_c RL rc hN15 hN193 hwN hEW hECW hpcAll
    ⟨by change 4 + compReq E EC_c RL.init ≤ N; omega,
     by change 4 + compReq E EC_c RL.handlePre ≤ N; omega,
     by change 4 + compReq E EC_c RL.chDone ≤ N; omega,
     by change 4 + compReq E EC_c RL.resume ≤ N; omega,
     by change 4 + compReq E EC_c RL.handlePost ≤ N; omega,
     by change 4 + compReq E EC_c RL.finish ≤ N; omega⟩
    (by omega) hWide (by omega) hCapL hCapB

/-- Shared lifted-length/width transfer through `Comp.inlR ∘ liftC ∘ reSampC` for any FS interface. -/
private theorem fsLift_reSamp_step {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (J : Iface (atomicSig ℓ Pt) T)
    (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T') (f : SampFn J)
    (R : RestQ (atomicSig ℓ Pt) T') {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) J Γ t) :
    let cL := Comp.inlR _ R (liftC (reSampI J f) E (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f))
      (reSampC f c))
    fsTL cL ≤ liftCompLen J E (fsTbl ℓ Pt pe C encT) (noStbl J) fsOpLenTight 75 (fun _ => 1100) c ∧
    compOpW (fsOpWTight ℓ) cL ≤ compOpW (fsOpWTight ℓ) c ∧ compLitW cL ≤ 3 * compLitW c := by
  intro cL
  have hreL : ∀ {Γ' u} (cm : Comp (atomicFsOps ℓ Pt C encT) J Γ' u),
      liftCompLen (reSampI J f) E (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f))
        fsOpLenTight 75 (fun _ => 1100) (reSampC f cm) =
      liftCompLen J E (fsTbl ℓ Pt pe C encT) (noStbl J) fsOpLenTight 75 (fun _ => 1100) cm := by
    intro Γ' u cm
    induction cm <;>
      (simp only [reSampC, liftCompLen, noStbl, Option.isSome, Bool.false_eq_true, ↓reduceDIte, *]
       try rfl)
  exact ⟨by dsimp only [cL, fsTL]; rw [tightCompLen_inlR]
            exact (tightCompLen_liftC_le _ _ _ _ _ _ _ (fsTbl_postLen6 _ _) _).trans (le_of_eq (hreL c)),
    by dsimp only [cL]; rw [compOpW_inlR]
       exact (compOpW_liftC_le _ _ _ _ _ (fsTbl_postOpW0 _ _) _).trans (le_of_eq (compOpW_reSampC f _ c)),
    by dsimp only [cL]; rw [compLitW_inlR]
       exact (compLitW_liftC_le' _ _ _ _ (fsTbl_postLitW0 _) _).trans (le_of_eq (by rw [compLitW_reSampC]))⟩

/-- Shared `elimDynComp` transfer for `atomicFsOps`. -/
private theorem fsElimComp_step {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (J : Iface (atomicSig ℓ Pt) T)
    (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) J Γ t) :
    liftCompLen J E (fsTbl ℓ Pt pe C encT) (noStbl J) fsOpLenTight 75 (fun _ => 1100)
        (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) ≤ fsLiftL J E pe c ∧
    compOpW (fsOpWTight ℓ) (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) ≤
      compOpW (dynOpW (fsOpWTight ℓ)) c ∧
    compLitW (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) = compLitW c :=
  ⟨(liftCompLen_elimDynComp_le (pureOpLiftFs ℓ Pt C encT) J E (fsTbl ℓ Pt pe C encT) (noStbl J)
      fsOpLenTight 75 (fun _ => 1100) (pureOpLiftFs_hPure pe) (fun _ => le_rfl) (fun _ => le_rfl) c).trans
    (liftCompLen_mono J E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (noStbl J)
      (qL₁ := dynTagQL J E (fsTbl ℓ Pt pe C encT) (noStbl J) (fun _ => 1100)) (qL₂ := fun _ => 1100)
      (fun _ => le_rfl) le_rfl
      (fun g => by rcases g with ⟨_ | _, h⟩ | _; exact le_rfl; exact nomatch h; exact le_rfl) c),
    compOpW_elimDynComp_le _ _ pureOpLiftFs_hSerW pureOpLiftFs_hCatW c,
    compLitW_elimDynComp_eq' _ (fun _ => rfl) (fun _ => rfl) c⟩

private theorem fsLiftAdv_elimDynRed_bounds {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J G Cd rIn aIn .bool .bool) :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) W
    let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) R))
    red1Sum fsTL RL ≤ red1Sum (fsLiftL J (TEmbed.mid (sessPrimSpec ℓ Pt) W) pe) R + 500 ∧
    red1Sum compLitW RL + red1Sum (compOpW (fsOpWTight ℓ)) RL ≤
      3 * red1Sum compLitW R + red1Sum (compOpW (dynOpW (fsOpWTight ℓ))) R := by
  intro pe RL
  obtain ⟨hLI0, hWI0, hLitI0⟩ := fsLift_reSamp_step J (TEmbed.mid (sessPrimSpec ℓ Pt) W) pe f
    (padRestL ℓ Pt W fsCov) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).init
  obtain ⟨hLH0, hWH0, hLitH0⟩ := fsLift_reSamp_step J (TEmbed.mid (sessPrimSpec ℓ Pt) W) pe f
    (padRestL ℓ Pt W fsCov) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).handle
  obtain ⟨hLF0, hWF0, hLitF0⟩ := fsLift_reSamp_step J (TEmbed.mid (sessPrimSpec ℓ Pt) W) pe f
    (padRestL ℓ Pt W fsCov) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R).finish
  have hLI : fsTL RL.init ≤ _ := hLI0; have hLH : fsTL RL.handle ≤ _ := hLH0
  have hLF : fsTL RL.finish ≤ _ := hLF0
  have hWI : compOpW (fsOpWTight ℓ) RL.init ≤ _ := hWI0
  have hWH : compOpW (fsOpWTight ℓ) RL.handle ≤ _ := hWH0
  have hWF : compOpW (fsOpWTight ℓ) RL.finish ≤ _ := hWF0
  have hLitI : compLitW RL.init ≤ _ := hLitI0; have hLitH : compLitW RL.handle ≤ _ := hLitH0
  have hLitF : compLitW RL.finish ≤ _ := hLitF0
  obtain ⟨hEI, hEWI, hELitI⟩ := fsElimComp_step J (TEmbed.mid (sessPrimSpec ℓ Pt) W) pe R.init
  obtain ⟨hEH, hEWH, hELitH⟩ := fsElimComp_step J (TEmbed.mid (sessPrimSpec ℓ Pt) W) pe R.handle
  obtain ⟨hEF, hEWF, hELitF⟩ := fsElimComp_step J (TEmbed.mid (sessPrimSpec ℓ Pt) W) pe R.finish
  dsimp only [elimDynRed, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    tightExprLen, compOpW, exprOpW, compLitW, exprLitW] at hLI hLH hLF hWI hWH hWF hLitI hLitH hLitF
  simp only [liftCompLen_renameM, compOpW_renameM, compLitW_renameM', Bool.and_true, ↓reduceIte]
    at hLI hLH hLF hWI hWH hWF hLitI hLitH hLitF
  dsimp only [red1Sum, fsLiftL] at hEI hEH hEF ⊢; exact ⟨by omega, by omega⟩

private theorem fsLift_elimDynRed2_bounds {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (J : Iface (atomicSig ℓ Pt) T)
    (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T') (f : SampFn J)
    (Rest : RestQ (atomicSig ℓ Pt) T')
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J G Cd rIn aIn
      .bool .unit .unit .bool) :
    let RL := Computational.Proofs.WordRAM.Session.LiftCompileJ.liftRestRed2 (reSampI J f) E
      (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f)) Rest
      (reSampR2 f (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R))
    red2Sum fsTL RL ≤ red2Sum (fsLiftL J E pe) R + 1500 ∧
    red2Sum compLitW RL + red2Sum (compOpW (fsOpWTight ℓ)) RL ≤
      3 * red2Sum compLitW R + red2Sum (compOpW (dynOpW (fsOpWTight ℓ))) R := by
  intro RL
  obtain ⟨hLI0, hWI0, hLitI0⟩ := fsLift_reSamp_step J E pe f Rest (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).init
  obtain ⟨hLP0, hWP0, hLitP0⟩ := fsLift_reSamp_step J E pe f Rest (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).handlePre
  obtain ⟨hLR0, hWR0, hLitR0⟩ := fsLift_reSamp_step J E pe f Rest (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).resume
  obtain ⟨hLO0, hWO0, hLitO0⟩ := fsLift_reSamp_step J E pe f Rest (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).handlePost
  obtain ⟨hLC0, hWC0, hLitC0⟩ := fsLift_reSamp_step J E pe f Rest (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).chDone
  obtain ⟨hLF0, hWF0, hLitF0⟩ := fsLift_reSamp_step J E pe f Rest (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R).finish
  have hLI : fsTL RL.init ≤ _ := hLI0; have hLP : fsTL RL.handlePre ≤ _ := hLP0
  have hLR : fsTL RL.resume ≤ _ := hLR0; have hLO : fsTL RL.handlePost ≤ _ := hLO0
  have hLC : fsTL RL.chDone ≤ _ := hLC0; have hLF : fsTL RL.finish ≤ _ := hLF0
  have hWI : compOpW (fsOpWTight ℓ) RL.init ≤ _ := hWI0
  have hWP : compOpW (fsOpWTight ℓ) RL.handlePre ≤ _ := hWP0
  have hWR : compOpW (fsOpWTight ℓ) RL.resume ≤ _ := hWR0
  have hWO : compOpW (fsOpWTight ℓ) RL.handlePost ≤ _ := hWO0
  have hWC : compOpW (fsOpWTight ℓ) RL.chDone ≤ _ := hWC0
  have hWF : compOpW (fsOpWTight ℓ) RL.finish ≤ _ := hWF0
  have hLitI : compLitW RL.init ≤ _ := hLitI0; have hLitP : compLitW RL.handlePre ≤ _ := hLitP0
  have hLitR : compLitW RL.resume ≤ _ := hLitR0; have hLitO : compLitW RL.handlePost ≤ _ := hLitO0
  have hLitC : compLitW RL.chDone ≤ _ := hLitC0; have hLitF : compLitW RL.finish ≤ _ := hLitF0
  obtain ⟨hEI, hEWI, hELitI⟩ := fsElimComp_step J E pe R.init
  obtain ⟨hEP, hEWP, hELitP⟩ := fsElimComp_step J E pe R.handlePre
  obtain ⟨hER, hEWR, hELitR⟩ := fsElimComp_step J E pe R.resume
  obtain ⟨hEO, hEWO, hELitO⟩ := fsElimComp_step J E pe R.handlePost
  obtain ⟨hEC, hEWC, hELitC⟩ := fsElimComp_step J E pe R.chDone
  obtain ⟨hEF, hEWF, hELitF⟩ := fsElimComp_step J E pe R.finish
  dsimp only [elimDynRed2, liftCompLen, liftExprLen, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.v4, tightExprLen, compOpW, exprOpW, compLitW, exprLitW]
    at hLI hLP hLR hLO hLC hLF hWI hWP hWR hWO hWC hWF hLitI hLitP hLitR hLitO hLitC hLitF
  simp only [liftCompLen_renameM, compOpW_renameM, compLitW_renameM', Bool.and_true, ↓reduceIte]
    at hLI hLP hLR hLO hLC hLF hWI hWP hWR hWO hWC hWF hLitI hLitP hLitR hLitO hLitC hLitF
  dsimp only [red2Sum, fsLiftL] at hEI hEP hER hEO hEC hEF ⊢; exact ⟨by omega, by omega⟩

private theorem redOps_elimDynRed_small {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rIn aIn aOut out}
    (h : RedOps fsSmallHmacOpExt R) : RedOps fsSmallHmacOp (elimDynRed (pureOpLiftFs ℓ Pt C encT) R) :=
  Computational.Proofs.WordRAM.Session.DynIdBase.redOps_elimDynRed (pureOpLiftFs ℓ Pt C encT)
    (fun _ hp => by rcases hp with rfl | rfl <;> exact ⟨trivial, trivial⟩) h

private theorem red2Ops_elimDynRed2_small {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    {R : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) I G Cd rIn aIn aOut ch rIn2 out}
    (h : Red2Ops fsSmallHmacOpExt R) :
    Red2Ops fsSmallHmacOp (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R) :=
  Computational.Proofs.WordRAM.Session.DynIdBase.red2Ops_elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
    (fun _ hp => by rcases hp with rfl | rfl <;> exact ⟨trivial, trivial⟩) h

private theorem exprOps_liftStaticE_small {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {Δ u} (e : Expr (atomicFsOps ℓ Pt C encT) Δ u) (h : ExprOps fsSmallHmacOp e) :
    ExprOps fsSmallHmacOpExt (liftStaticE e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op _ _ ih => exact ⟨h.1, ih h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2 | pair _ _ i1 i2
  | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2
  | mapB _ _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3 | foldrB _ _ _ _ i1 i2 i3
  | tset _ _ _ i1 i2 i3 => exact ⟨i1 h.1, i2 h.2.1, i3 h.2.2⟩

private theorem compOps_liftStaticC_small {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {Γ t}
    {c : Comp (atomicFsOps ℓ Pt C encT) I Γ t} (h : CompOps fsSmallHmacOp c) :
    CompOps fsSmallHmacOpExt (liftStaticC c) := by
  induction c with
  | ret e | sample _ e | query _ e => exact exprOps_liftStaticE_small e h
  | bind _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 =>
    exact ⟨exprOps_liftStaticE_small b h.1, i1 h.2.1, i2 h.2.2⟩
  | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 =>
    exact ⟨exprOps_liftStaticE_small e h.1, i1 h.2⟩
  | consumeFirstM _ l _ mk i1 =>
    exact ⟨exprOps_liftStaticE_small l h.1, i1 h.2.1, exprOps_liftStaticE_small mk h.2.2⟩
  | foldM _ l z _ i1 =>
    exact ⟨exprOps_liftStaticE_small l h.1, exprOps_liftStaticE_small z h.2.1, i1 h.2.2⟩

private theorem hyb_otherPhases_caps
    {CK MK AD M C : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    [SampleableType MK] [SampleableType CK]
    {ae : CryptoGames.AEADScheme MK (ℕ × AD) M C} {G : ℕ → PRGScheme CK (CK × MK)}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (fsSig CK MK AD Unit M C) T}
    {sL sW sLit : (I₀.withSamp (ReductionDsl.unifSamplers
      CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qLit : I₀.Tag → ℕ}
    (hsBoolL : sL (.inr .bool) ≤ 100) (hsBoolW : sW (.inr .bool) = 0)
    (hsBoolLit : sLit (.inr .bool) = 0) (la : Bool) :
    let cCD := hybChDoneC (I := I₀.withSamp _) ae G 1 1
    let cPO := hybHandlePostC (I := I₀.withSamp _) ae G 1 1
    let cF1 := hybFinishC (I := I₀.withSamp _) ae G 1 1 la
    let cF2 := hybFinishAuthC (I := I₀.withSamp _) ae G 1 1
    (macroCompLen hybOpLBound sL qL cCD + macroCompLen hybOpLBound sL qL cPO +
        max (macroCompLen hybOpLBound sL qL cF1) (macroCompLen hybOpLBound sL qL cF2) ≤ 1000) ∧
    (compOpW hybOpWBound cCD + compSQWeight sW qW cCD) +
      (compOpW hybOpWBound cPO + compSQWeight sW qW cPO) +
      max (compOpW hybOpWBound cF1 + compSQWeight sW qW cF1)
          (compOpW hybOpWBound cF2 + compSQWeight sW qW cF2) = 0 ∧
    (compLitW cCD + compOpW (fun _ => 80) cCD + compSQWeight sLit qLit cCD) +
      (compLitW cPO + compOpW (fun _ => 80) cPO + compSQWeight sLit qLit cPO) +
      max (compLitW cF1 + compOpW (fun _ => 80) cF1 + compSQWeight sLit qLit cF1)
          (compLitW cF2 + compOpW (fun _ => 80) cF2 + compSQWeight sLit qLit cF2) = 0 ∧
    (∀ (k : ℕ), bits k ≤ 200 →
      let cInitPrg : Comp (HOps ae G) (I₀.withSamp (ReductionDsl.unifSamplers
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          [.prod (.base .ss) (.base .rs)] (.prod .unit stTy) :=
        .bind (.sample (Sum.inr ReductionDsl.UniformSamplerTag.bool) .unit)
          (.ret (.pair .unit (.pair (initHSE .v0) (.inr (.inr (.pair (.nat k) .v1))))))
      macroCompLen hybOpLBound sL qL cInitPrg ≤ 1500 ∧
      compOpW hybOpWBound cInitPrg + compSQWeight sW qW cInitPrg = 0 ∧
      compLitW cInitPrg + compOpW (fun _ => 80) cInitPrg + compSQWeight sLit qLit cInitPrg ≤ 500) ∧
    (let cInitMulti : Comp (HOps ae G) (I₀.withSamp (ReductionDsl.unifSamplers
        CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) [.unit] (.prod .unit stTy) :=
      .bind (.sample (Sum.inr ReductionDsl.UniformSamplerTag.bool) .unit)
        (.ret (.pair .unit (.pair (initHSE .v0) (.inl .unit))))
     macroCompLen hybOpLBound sL qL cInitMulti ≤ 1500 ∧
     compOpW hybOpWBound cInitMulti + compSQWeight sW qW cInitMulti = 0 ∧
     compLitW cInitMulti + compOpW (fun _ => 80) cInitMulti + compSQWeight sLit qLit cInitMulti ≤ 100) := by
  have hb0 : bits 0 = 1 := rfl
  refine ⟨?_, ?_, ?_, fun k hbk => ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp only [hybChDoneC, hybHandlePostC, hybFinishC, hybFinishAuthC, hsLf, hsB, hsWin, orE,
      beqBoolE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, macroCompLen, macroExprLen]; omega
  · dsimp only [hybChDoneC, hybHandlePostC, hybFinishC, hybFinishAuthC, hsLf, hsB, hsWin, orE,
      beqBoolE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compOpW, exprOpW, compSQWeight]
    simp only [Nat.add_zero, max_self]
  · dsimp only [hybChDoneC, hybHandlePostC, hybFinishC, hybFinishAuthC, hsLf, hsB, hsWin, orE,
      beqBoolE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compLitW, exprLitW, compOpW, exprOpW,
      compSQWeight]
    simp only [Nat.add_zero, max_self]
  all_goals (dsimp only [initHSE, mkHS, Expr.v0, Expr.v1, macroCompLen, macroExprLen, compOpW,
    exprOpW, compLitW, exprLitW, compSQWeight]; omega)

private theorem fs_hIdealGen {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (hℓ : ℓ < 10 ^ 6) {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (sampU : ∀ {Γ} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsL : ∀ {Γ} (b : AtomicBaseUnif),
      macroCompLen fsOpWLen (fun _ => 87) (fun _ => 1112) (sampU (Γ := Γ) b) ≤ 95 :=
      by intro _ _; dsimp only [macroCompLen, macroExprLen]; omega)
    (hsW : ∀ {Γ} (b : AtomicBaseUnif), compOpW (fsOpWTight ℓ) (sampU (Γ := Γ) b) = 0 :=
      by intro _ _; rfl)
    (hsLit : ∀ {Γ} (b : AtomicBaseUnif), compLitW (sampU (Γ := Γ) b) = 0 := by intro _ _; rfl)
    (hsH : ∀ {Γ} (b : AtomicBaseUnif), CompOps fsSmallHmacOp (sampU (Γ := Γ) b) :=
      by intro _ _; trivial) :
    let c := liftStaticC (sampleIdealComp ℓ Pt C encT sampU)
    fsLiftL I E pe c + 6 ≤ 6600 ∧ compOpW (dynOpW (fsOpWTight ℓ)) c ≤ 34000 ∧
      compLitW c ≤ 120 ∧ CompOps fsSmallHmacOpExt c := by
  intro c
  obtain ⟨hl, hw, hlit, hh⟩ :=
    fsMacro_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ sampU hsL hsW hsLit hsH
  have hL := (liftCompLen_fsExt_le_macro I E pe c).trans
    ((le_of_eq (by dsimp only [c]; rw [macroCompLen_liftStaticC]; rfl)).trans hl)
  exact ⟨by dsimp only [fsLiftL]; omega, by dsimp only [c]; rw [compOpW_liftStaticC]; exact hw,
    by dsimp only [c]; rw [compLitW_liftStaticC]; exact hlit, compOps_liftStaticC_small hh⟩

private theorem fs_hMsgKeySlot {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
    let c := liftStaticC (sampleMsgKeyComp ℓ Pt C encT (Γ := [.unit])
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt)
        (ReductionDsl.UniformSamplerTag.base b) .unit))
    fsLiftL (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) pe c + 6 ≤ 450 ∧
    compOpW (dynOpW (fsOpWTight ℓ)) c = 0 ∧ compLitW c = 0 ∧ CompOps fsSmallHmacOpExt c := by
  intro pe c
  obtain ⟨hl, hw, hlit, hh⟩ := fsMacro_sampleMsgKey (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
    (Γ := [.unit]) (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt)
      (ReductionDsl.UniformSamplerTag.base b) .unit)
    (fun _ => by dsimp only [macroCompLen, macroExprLen]; omega)
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial)
  have hL := (liftCompLen_fsExt_le_macro (slotOtccaTargetIface ℓ Pt)
    (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) pe c).trans
    ((le_of_eq (by dsimp only [c]; rw [macroCompLen_liftStaticC]; rfl)).trans hl)
  exact ⟨by dsimp only [fsLiftL]; omega, by dsimp only [c]; rw [compOpW_liftStaticC]; exact hw,
    by dsimp only [c]; rw [compLitW_liftStaticC]; exact hlit, compOps_liftStaticC_small hh⟩

private theorem fs_hAdv1Dyn {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW κ : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (f : SampFn J)
    (hJ : (reSampI J f).smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0))
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (hER : ExtR 7 E) (hEL : ExtOpLen fsOpLenTight E)
    (hEW : ExtWOp (2 ^ 192) (fsOpWTight ℓ) E)
    (hOp0 : ∀ o ra, fsOpLenTight o = 0 → E.opReq o ra ≤ ra)
    (qc : QueryCode (fsPadIface ℓ Pt C encT W (reSampI J f))) (hQC : FsQCTightCaps fsSmallAdvTag qc)
    (cc : CodecCode (atomicSig ℓ Pt)) (hccS : CodecSmall cc (2 ^ 192))
    (hDesLe : ∀ t, cc.desLen t ≤ 3600) (hSerLe : ∀ t, cc.serLen t ≤ 2000) (xM : ℕ)
    (R_ext : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J G Cd .unit .unit .bool .bool)
    (hSm : RedOps fsSmallHmacOpExt R_ext)
    (hL : red1Sum (fsLiftL J (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (TEmbed.primL (sessPrimSpec ℓ Pt) W)) R_ext ≤ 100000)
    (hW2 : 3 * red1Sum compLitW R_ext + red1Sum (compOpW (dynOpW (fsOpWTight ℓ))) R_ext ≤ 500000) :
    let RL := fsLiftRest1 ℓ Pt C encT W (reSampI J f)
      (reSampR f (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext))
    let sc := fsAdvSampCode ℓ Pt C encT W (J := reSampI J f) w hw0 hJ
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := nativeRC E EC RL cc (fsFB ℓ n) (fsHB ℓ n) fsDst xM xM xM
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (compileRedB 35 w E EC RL rc) := by
  obtain ⟨hBndL, hBndW⟩ := fsLiftAdv_elimDynRed_bounds W f R_ext
  exact compileFsAdv1_tight C encT hw0 hWin hℓ hW W f hJ E hER hEL hEW hOp0 qc hQC cc hccS
    hDesLe hSerLe xM (elimDynRed (pureOpLiftFs ℓ Pt C encT) R_ext) (redOps_elimDynRed_small hSm)
    (Lbody := 100500) (Wtot := 500000) (hBndL.trans (by omega)) (hBndW.trans hW2)
    (by dsimp only [SessChainBudget.tight36]; norm_num)
    (by dsimp only [SessChainBudget.tight36]; norm_num) (by norm_num)

/-- Unified 2-stage dynamic-ID tight closer for both `slotOtcca` (`multiRed*`) and `coinOnly` (`prgRed*`). -/
private theorem fs_h2StageDyn {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (J : Iface (atomicSig ℓ Pt) T)
    (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T') (f : SampFn J)
    (Rest : RestQ (atomicSig ℓ Pt) T')
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : (dynInTy rIn).NoTbl)
    (hInLen : sLayPtPlainLen (dynInTy rIn) ≤ 3500)
    (sc : SampCode (Iface.addRest (withOpQ (reSampI J f) E (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f))) Rest))
    (hscW : SampW (2 ^ 192) sc) (hscL : SampL 75 sc) (hscR : SampR 32 sc)
    (qc : QueryCode (Iface.addRest (withOpQ (reSampI J f) E (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f))) Rest))
    (U : (Iface.addRest (withOpQ (reSampI J f) E (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f))) Rest).Tag → Bool)
    (hQC : FsQCTightCaps U qc)
    (hPrim : ∀ o h, fsSmallHmacOp o → U (.inl (.inl ⟨o, h⟩)) = true)
    (hTag : ∀ g, U (.inl (.inr (.inr g))) = true)
    (R_ext : TwoStageCostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) J (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (hSm : Red2Ops fsSmallHmacOpExt R_ext)
    (hL : red2Sum (fsLiftL J E pe) R_ext ≤ 261700)
    (hW2 : 3 * red2Sum compLitW R_ext + red2Sum (compOpW (dynOpW (fsOpWTight ℓ))) R_ext ≤ 800000) :
    let E0 := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let RL := Computational.Proofs.WordRAM.Session.LiftCompileJ.liftRestRed2 (reSampI J f) E
      (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f)) Rest
      (reSampR2 f (elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext))
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rc := fsRatchet2StageRC (dynInTy rIn) hrIn w hw0 n q E0 EC RL
    Red2StaticCap 130000000 298000 (compileRed2B 35 w E0 EC RL rc) := by
  intro E0 RL EC rc
  let R0 := elimDynRed2 (pureOpLiftFs ℓ Pt C encT) R_ext
  have hSm' : Red2Ops fsSmallHmacOp R0 := red2Ops_elimDynRed2_small hSm
  obtain ⟨hBndL, hBndW⟩ := fsLift_elimDynRed2_bounds J E pe f Rest R_ext
  have hQ1 : ∀ {Γ t} (c : Comp _ J Γ t), CompOps fsSmallHmacOp c →
      QueriesIn (fun g => U g = true) (Comp.inlR _ Rest (liftC (reSampI J f) E
        (fsTbl ℓ Pt pe C encT) (noStbl (reSampI J f)) (reSampC f c))) :=
    fun c h => queriesIn_fsLift_of_small E pe f hPrim hTag c h
  have hQ : RedQueriesIn2 (fun g => U g = true) RL :=
    ⟨hQ1 R0.init hSm'.1, hQ1 R0.handlePre hSm'.2.1, hQ1 R0.chDone hSm'.2.2.1,
     hQ1 R0.resume hSm'.2.2.2.1, hQ1 R0.handlePost hSm'.2.2.2.2.1, hQ1 R0.finish hSm'.2.2.2.2.2⟩
  exact compileFs2Stage_tight C encT hw0 hWin hℓ hW hPt (dynInTy rIn) hrIn hInLen
    sc hscW hscL hscR qc U hQC RL hQ (Lbody := 263200) (Wtot := 800000)
    (hBndL.trans (by omega)) (hBndW.trans hW2) (by norm_num) (by norm_num) (by norm_num)

private theorem compSQWeight_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Δ u} (cm : Comp O I Δ u) : compSQWeight (fun _ => 0) (fun _ => 0) cm = 0 := by
  induction cm <;> simp only [compSQWeight, *]

private theorem compOpW_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Δ u} (cm : Comp O I Δ u) : compOpW (fun _ => 0) cm = 0 := by
  have he : ∀ {Δ' u'} (e : Expr O Δ' u'), exprOpW (fun _ => 0) e = 0 := by
    intro Δ' u' e; induction e <;> simp only [exprOpW, *]
  induction cm <;> simp only [compOpW, *]

/-- 4-conjunct macro-bundle metric bound on a compiled `Comp` targeting `dynExtOps (atomicFsOps ...)`. -/
private abbrev FsBundleCap {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {S₁ : Sig} {O₁ : Ops S₁} {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T} (E : TEmbed T T')
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (M : PureMacroBundle O₁ (dynExtOps (atomicFsOps ℓ Pt C encT)) I₁ I₂)
    (opL opW : O₁.Op → ℕ) (sL sW sLit : I₁.smp.Samp → ℕ) (qL : I₁.Tag → ℕ)
    {Γ t} (c : Comp O₁ I₁ Γ t) : Prop :=
  let cC := compilePureComp M c
  fsLiftL I₂ E pe cC ≤ macroCompLen opL sL qL c ∧
  compOpW (dynOpW (fsOpWTight ℓ)) cC ≤ compOpW opW c + compSQWeight sW (fun _ => 0) c ∧
  compLitW cC ≤ compLitW c + compOpW (fun _ => 80) c + compSQWeight sLit (fun _ => 0) c ∧
  CompOps fsSmallHmacOpExt cC

/-- Unified macro-bundle transfer for any `PureMacroBundle` targeting `dynExtOps (atomicFsOps ...)`. -/
private theorem fs_extBundle_bounds {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {S₁ : Sig} {O₁ : Ops S₁} {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T} (E : TEmbed T T')
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (M : PureMacroBundle O₁ (dynExtOps (atomicFsOps ℓ Pt C encT)) I₁ I₂)
    {opL opW : O₁.Op → ℕ} {sL sW sLit : I₁.smp.Samp → ℕ} {qL : I₁.Tag → ℕ}
    (hOp : ∀ o, liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenTight)
        (fun _ => 1100) (M.opMacro o) + 6 ≤ opL o ∧
      exprOpW (dynOpW (fsOpWTight ℓ)) (M.opMacro o) ≤ opW o ∧ exprLitW (M.opMacro o) ≤ 80 ∧
      ExprOps fsSmallHmacOpExt (M.opMacro o))
    (hSamp : ∀ s, fsLiftL I₂ E pe (M.sampMacro s) + 6 ≤ sL s ∧
      compOpW (dynOpW (fsOpWTight ℓ)) (M.sampMacro s) ≤ sW s ∧
      compLitW (M.sampMacro s) ≤ sLit s ∧ CompOps fsSmallHmacOpExt (M.sampMacro s))
    (hQ : ∀ g, fsLiftL I₂ E pe (M.queryMacro g) + 6 ≤ qL g ∧
      compOpW (dynOpW (fsOpWTight ℓ)) (M.queryMacro g) = 0 ∧ compLitW (M.queryMacro g) = 0 ∧
      CompOps fsSmallHmacOpExt (M.queryMacro g))
    {Γ t} (c : Comp O₁ I₁ Γ t) : FsBundleCap E pe M opL opW sL sW sLit qL c :=
  ⟨(liftCompLen_compilePureComp_le M E _ _ _ _ _ c).trans
    (macroCompLen_mono (fun o => (hOp o).1) (fun s => (hSamp s).1) (fun g => (hQ g).1) c),
   by rw [compOpW_compilePureComp_eq]
      exact Nat.add_le_add (compOpW_mono (fun o => (hOp o).2.1) c)
        (compSQWeight_mono (fun s => (hSamp s).2.1) (fun g => (hQ g).2.1.le) c),
   by rw [compLitW_compilePureComp_eq]
      exact Nat.add_le_add (Nat.add_le_add le_rfl (compOpW_mono (fun o => (hOp o).2.2.1) c))
        (compSQWeight_mono (fun s => (hSamp s).2.2.1) (fun g => (hQ g).2.2.1.le) c),
   Computational.Proofs.WordRAM.Session.FsExtCode.compOps_compilePureComp M
     (fun o => (hOp o).2.2.2) (fun s => (hSamp s).2.2.2) (fun g => (hQ g).2.2.2) c⟩

private def prgSampLBound {α β : Type} : (α ⊕ Unit) ⊕ β → ℕ | .inl (.inr ()) => 6600 | _ => 100
private def prgSampWBound {α β : Type} : (α ⊕ Unit) ⊕ β → ℕ | .inl (.inr ()) => 34000 | _ => 0
private def prgSampLitBound {α β : Type} : (α ⊕ Unit) ⊕ β → ℕ | .inl (.inr ()) => 120 | _ => 0
private def multiSampLBound {β : Type} : Unit ⊕ β → ℕ | .inl () => 6600 | _ => 100
private def multiSampWBound {β : Type} : Unit ⊕ β → ℕ | .inl () => 34000 | _ => 0
private def multiSampLitBound {β : Type} : Unit ⊕ β → ℕ | .inl () => 120 | _ => 0

local macro "close_fs_leaf" a:ident b:ident : tactic =>
  `(tactic| exact ⟨by
      simp only [$a:ident, $b:ident, fsLiftL, liftStaticC, liftStaticE, noStbl, Option.isSome,
        Bool.false_eq_true, liftCompLen, qFree, liftExprLen, tightExprLen, ↓reduceIte, ↓reduceDIte]
      omega, by first | rfl | exact le_rfl, by first | rfl | exact le_rfl, trivial⟩)

local macro "close_fs_leaf3" a:ident b:ident c:ident : tactic =>
  `(tactic| (dsimp only [$c:ident]; close_fs_leaf $a $b))

private theorem fs_hSwSlotBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hℓ : ℓ < 10 ^ 6) {Γ t} (c : Comp _ _ Γ t) :
    FsBundleCap (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      swOpLBound swOpWBound (slotSampLBound C encT) (slotSampWBound C encT)
      (slotSampLitBound C encT) (fun _ => 1130) c := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  obtain ⟨hIdL, hIdW, hIdLit, hIdH⟩ := fs_hIdealGen (Pt := Pt) (C := C) (encT := encT) hℓ
    (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) pe
    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (ReductionDsl.UniformSamplerTag.base b) .unit)
  obtain ⟨hMkL, hMkW, hMkLit, hMkH⟩ := fs_hMsgKeySlot (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  refine fs_extBundle_bounds _ pe (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (swOpMacroExt_caps hℓ pe) (fun s => ?_) (fun g => ?_) c
  · rcases s with ⟨⟩ | (⟨⟩ | N | b)
    · exact ⟨hIdL, hIdW, hIdLit, hIdH⟩
    · close_fs_leaf3 slotSwMacroBundleExt slotSwMacroBundle slotSampLBound
    · close_fs_leaf3 slotSwMacroBundleExt slotSwMacroBundle slotSampLBound
    · cases b
      · exact ⟨hMkL, hMkW.le, hMkLit.le, hMkH⟩
      · close_fs_leaf3 slotSwMacroBundleExt slotSwMacroBundle slotSampLBound
  · cases g <;> close_fs_leaf slotSwMacroBundleExt slotSwMacroBundle

private theorem fs_hPrgBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hℓ : ℓ < 10 ^ 6) {Γ t} (c : Comp _ _ Γ t) :
    FsBundleCap (coinEmb (sessPrimSpec ℓ Pt)) (primEmbR (sessPrimSpec ℓ Pt))
      (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) hybOpLBound hybOpWBound
      prgSampLBound prgSampWBound prgSampLitBound (fun _ => 1130) c := by
  let pe := primEmbR (sessPrimSpec ℓ Pt)
  obtain ⟨hIdL, hIdW, hIdLit, hIdH⟩ := fs_hIdealGen (Pt := Pt) (C := C) (encT := encT) hℓ
    (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) pe
    (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (ReductionDsl.UniformSamplerTag.base b) .unit)
  refine fs_extBundle_bounds _ pe (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
    (hybOpMacroExt_caps pe) (fun s => ?_) (fun g => Empty.elim g) c
  rcases s with (e | ⟨⟩) | (⟨⟩ | N | b)
  · exact nomatch e
  · exact ⟨hIdL, hIdW, hIdLit, hIdH⟩
  · close_fs_leaf3 prgZeroMacroBundleExt prgZeroMacroBundle prgSampLBound
  · close_fs_leaf3 prgZeroMacroBundleExt prgZeroMacroBundle prgSampLBound
  · cases b <;> close_fs_leaf3 prgZeroMacroBundleExt prgZeroMacroBundle prgSampLBound

private theorem fs_hMultiBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hℓ : ℓ < 10 ^ 6) {Γ t} (c : Comp _ _ Γ t) :
    FsBundleCap (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (multiMacroBundleExt (Pt := Pt) ℓ C encT)
      hybOpLBound hybOpWBound multiSampLBound multiSampWBound multiSampLitBound
      (fun _ => 1130) c := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  obtain ⟨hIdL, hIdW, hIdLit, hIdH⟩ := fs_hIdealGen (Pt := Pt) (C := C) (encT := encT) hℓ
    (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) pe
    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (ReductionDsl.UniformSamplerTag.base b) .unit)
  refine fs_extBundle_bounds _ pe (multiMacroBundleExt (Pt := Pt) ℓ C encT)
    (hybOpMacroExt_caps pe) (fun s => ?_) (fun g => ?_) c
  · rcases s with ⟨⟩ | (⟨⟩ | N | b)
    · exact ⟨hIdL, hIdW, hIdLit, hIdH⟩
    · close_fs_leaf3 multiMacroBundleExt multiMacroBundle multiSampLBound
    · close_fs_leaf3 multiMacroBundleExt multiMacroBundle multiSampLBound
    · cases b <;> close_fs_leaf3 multiMacroBundleExt multiMacroBundle multiSampLBound
  · cases g <;> close_fs_leaf multiMacroBundleExt multiMacroBundle

private theorem fs_pubRed_tight36 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).pubRed := by
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := fs_word_bounds hWin hℓ hPt
  have hN15 : 15 ≤ (2 : ℕ) ^ 192 := by norm_num
  obtain ⟨hccS, hccD, hccSer⟩ := dynFsPubCC_caps hw0 hwN hN512 hPtN hℓN (Pt := Pt) (n := n) (q := q)
  dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile]
  have hPubEq : dynFsPubRed (Pt := Pt) ℓ C encT = prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT) := by
    dsimp only [dynFsPubRed]; simp only [hℓ, ↓reduceIte]
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ)
  let pubP := pubRedProg (SS := RatchetSenderState (BitVec 256))
    (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
    (AD := CryptoGames.SM.Construction.Header Pt) (M := CryptoGames.CBC.Plain ℓ)
    (fun c : ℕ × CryptoVerification.LibsignalSession.LCt =>
      lPubOf CryptoVerification.LibsignalProtoCodec.protoSignalCodec c.2) 1
  obtain ⟨hPL, hPW, hPLit⟩ := pubRedProg_caps (SS := RatchetSenderState (BitVec 256))
    (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
    (AD := CryptoGames.SM.Construction.Header Pt) (M := CryptoGames.CBC.Plain ℓ)
    (fun c : ℕ × CryptoVerification.LibsignalSession.LCt =>
      lPubOf CryptoVerification.LibsignalProtoCodec.protoSignalCodec c.2)
  have hPubBundle : ∀ {Γ t} (c : Comp _ _ Γ t),
      liftCompLen (fsaeadPubTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
        (fsTbl ℓ Pt pe C encT) (noStbl (fsaeadPubTargetIface ℓ Pt)) fsOpLenTight 75 (fun _ => 1100)
        (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) c) ≤
          macroCompLen (fun _ => 2100) (fun _ => 0) (fun _ => 1130) c ∧
      compOpW (fsOpWTight ℓ) (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) c) ≤
        compOpW (fun _ => 7200) c ∧
      compLitW (compilePureComp (pubMacroBundle (Pt := Pt) C ℓ encT) c) = compLitW c := by
    intro Γ t c
    obtain ⟨hlp, hwp, hlitp, _⟩ := fsMacro_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
      (Γ := [.prod .nat wireSaltCtT]) (.snd (.var .zero)) trivial
    dsimp only [macroExprLen, exprOpW, exprLitW] at hlp hwp hlitp
    refine ⟨(liftCompLen_compilePureComp_le (pubMacroBundle (Pt := Pt) C ℓ encT) _ _ _ _ _ _ c).trans
      (macroCompLen_mono
        (fun o => by cases o; dsimp only [pubMacroBundle]
                     exact (Nat.add_le_add_right ((liftExprLen_fs_le_macro pe _).trans (by omega)) 6).trans
                       (by omega))
        (fun s => Empty.elim s)
        (fun g => by cases g <;> (simp only [pubMacroBundle, liftCompLen, qFree, liftExprLen,
          tightExprLen, ↓reduceIte]; omega)) c), ?_, ?_⟩
    · rw [compOpW_compilePureComp_eq,
        show (fun s => compOpW (fsOpWTight ℓ) ((pubMacroBundle (Pt := Pt) C ℓ encT).sampMacro s)) =
          (fun _ => 0) from funext fun s => Empty.elim s,
        show (fun g => compOpW (fsOpWTight ℓ) ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g)) =
          (fun _ => 0) from funext fun g => by cases g <;> rfl,
        compSQWeight_zero, Nat.add_zero]
      exact compOpW_mono (fun o => by cases o; dsimp only [pubMacroBundle]; omega) c
    · rw [compLitW_compilePureComp_eq,
        show (fun o => exprLitW ((pubMacroBundle (Pt := Pt) C ℓ encT).opMacro o)) = (fun _ => 0) from
          funext fun o => by cases o; dsimp only [pubMacroBundle]; omega,
        show (fun s => compLitW ((pubMacroBundle (Pt := Pt) C ℓ encT).sampMacro s)) = (fun _ => 0) from
          funext fun s => Empty.elim s,
        show (fun g => compLitW ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g)) = (fun _ => 0) from
          funext fun g => by cases g <;> rfl,
        compOpW_zero, compSQWeight_zero]; omega
  obtain ⟨hBI1, hBI2, hBI3⟩ := hPubBundle pubP.init
  obtain ⟨hBH1, hBH2, hBH3⟩ := hPubBundle pubP.handle
  obtain ⟨hBF1, hBF2, hBF3⟩ := hPubBundle pubP.finish
  have hS := fun {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) (fsaeadPubTargetIface ℓ Pt) Γ t) =>
    fsLift_reSamp_step (fsaeadPubTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
      pe (fsSampFn ℓ Pt w hw0) (padRestL ℓ Pt (FsPubG Pt ℓ) fsCov) c
  let R0 := prependIdsRed (fsPubRedAtomic (Pt := Pt) C ℓ encT)
  obtain ⟨h1, hW1, hL1⟩ := hS R0.init
  obtain ⟨h2, hW2, hL2⟩ := hS R0.handle
  obtain ⟨h3, hW3, hL3⟩ := hS R0.finish
  apply compileFsAdv1_tight C encT hw0 hWin hℓ hW (FsPubG Pt ℓ) (fsSampFn ℓ Pt w hw0) rfl
    _ (fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt))
    (fsEMF_sigParse_extOpLen C encT hw64 (ℓ := ℓ) (Pt := Pt))
    (fsEMF_sigParse_extWOp_tight C encT hw64 hN15 hwN (ℓ := ℓ) (Pt := Pt)) (fs_sumInl_opReq0 _)
    _ (fsaeadPubQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt)) _ hccS hccD hccSer
    (fsPubXMax ℓ n q) (dynFsPubRed (Pt := Pt) ℓ C encT)
    (by rw [hPubEq]
        exact Computational.Proofs.WordRAM.Session.DynIdBase.redOps_prependIdsRed
          (redOps_compilePureRed (fsaeadPubCodec ℓ Pt) (pubMacroBundle (Pt := Pt) C ℓ encT)
            pubP rfl rfl (fun _ => (fsMacro_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
              (Γ := [.prod .nat wireSaltCtT]) (.snd (.var .zero)) trivial).2.2.2)
            (fun s => Empty.elim s) (fun g => by cases g <;> trivial)))
    (Lbody := 26000) (Wtot := 30000)
  · rw [hPubEq]
    have h1' : liftCompLen (fsaeadPubTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
        (fsTbl ℓ Pt pe C encT) (noStbl (fsaeadPubTargetIface ℓ Pt)) fsOpLenTight 75 (fun _ => 1100)
        R0.init ≤ macroCompLen (fun _ => 2100) (fun _ => 0) (fun _ => 1130) pubP.init + 30 := by
      dsimp only [R0, prependIdsRed, fsPubRedAtomic, compilePureRed, liftCompLen]
      erw [liftCompLen_renameM, liftExprLen_of_qFree _ _ _ _ rfl]
      dsimp only [tightExprLen, Expr.v0]
      exact (Nat.add_le_add_right (Nat.add_le_add_left hBI1 _) 6).trans
        (by rw [Nat.add_right_comm, Nat.add_comm _ (macroCompLen _ _ _ _)]
            exact Nat.add_le_add_left (by decide) _)
    exact (Nat.add_le_add (Nat.add_le_add (h1.trans h1')
      (h2.trans (show _ ≤ macroCompLen (fun _ => 2100) (fun _ => 0) (fun _ => 1130) pubP.handle from hBH1)))
      (h3.trans (show _ ≤ macroCompLen (fun _ => 2100) (fun _ => 0) (fun _ => 1130) pubP.finish from hBF1))).trans
      (by dsimp only [pubP]; linarith [hPL])
  · rw [hPubEq]
    have hW1' : compOpW (fsOpWTight ℓ) R0.init ≤ compOpW (fun _ => 7200) pubP.init := by
      dsimp only [R0, prependIdsRed, fsPubRedAtomic, compilePureRed, compOpW]
      erw [compOpW_renameM]; dsimp only [exprOpW, Expr.v0]; dsimp only [pubP] at hBI2 ⊢; omega
    have hL1' : compLitW R0.init = compLitW pubP.init := by
      dsimp only [R0, prependIdsRed, fsPubRedAtomic, compilePureRed, compLitW]
      erw [compLitW_renameM']; dsimp only [exprLitW, Expr.v0]; dsimp only [pubP] at hBI3 ⊢; omega
    exact (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (hL1.trans (Nat.mul_le_mul_left 3 hL1'.le))
        (hL2.trans (Nat.mul_le_mul_left 3 (show compLitW R0.handle = compLitW pubP.handle from hBH3).le)))
        (hL3.trans (Nat.mul_le_mul_left 3 (show compLitW R0.finish = compLitW pubP.finish from hBF3).le)))
      (Nat.add_le_add (Nat.add_le_add (hW1.trans hW1')
        (hW2.trans (show _ ≤ compOpW (fun _ => 7200) pubP.handle from hBH2)))
        (hW3.trans (show _ ≤ compOpW (fun _ => 7200) pubP.finish from hBF2)))).trans
      (by have h0 : 3 * compLitW pubP.init + 3 * compLitW pubP.handle + 3 * compLitW pubP.finish = 0 := by
            dsimp only [pubP]; rw [← Nat.mul_add, ← Nat.mul_add, hPLit, Nat.mul_zero]
          exact (Nat.add_le_add h0.le hPW).trans (by decide))
  · dsimp only [SessChainBudget.tight36]; norm_num
  · dsimp only [SessChainBudget.tight36]; norm_num
  · norm_num

private theorem add6_le_of_3 {a b c d e f A B C K : ℕ}
    (h1 : a ≤ A) (h2 : b + c ≤ B) (h3 : e + d + f ≤ C) (hK : A + B + C ≤ K) :
    a + b + c + d + e + f ≤ K := by omega

private theorem add6W_le_of_3 {l1 l2 l3 l4 l5 l6 w1 w2 w3 w4 w5 w6 L1 L2 L3 W1 W2 W3 K : ℕ}
    (hl1 : l1 ≤ L1) (hl2 : l2 + l3 ≤ L2) (hl3 : l5 + l4 + l6 ≤ L3)
    (hw1 : w1 ≤ W1) (hw2 : w2 + w3 ≤ W2) (hw3 : w5 + w4 + w6 ≤ W3)
    (hK : 3 * (L1 + L2 + L3) + (W1 + W2 + W3) ≤ K) :
    3 * (l1 + l2 + l3 + l4 + l5 + l6) + (w1 + w2 + w3 + w4 + w5 + w6) ≤ K := by omega

private theorem castHandle_metrics {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T}
    (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {σ q₁ q₂ r₁ r₂ : Ty (atomicSig ℓ Pt)} (h1 : q₁ = q₂) (h2 : r₁ = r₂)
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I [σ, q₁] (.prod r₁ σ)) :
    fsLiftL I E pe (castHandle h1 h2 c) = fsLiftL I E pe c ∧
    compOpW (dynOpW (fsOpWTight ℓ)) (castHandle h1 h2 c) = compOpW (dynOpW (fsOpWTight ℓ)) c ∧
    compLitW (castHandle h1 h2 c) = compLitW c ∧
    CompOps fsSmallHmacOpExt (castHandle h1 h2 c) = CompOps fsSmallHmacOpExt c := by
  subst h1; subst h2; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Shared 6-phase bound combiner for `prgRed{Zero,Auth}` and `multiRed{,Auth}`. -/
private theorem hyb_sixPhase_bounds {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {S₁ : Sig} {O₁ : Ops S₁} {ι ι' κ : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T} {G : OracleSpec.{0, 0} κ}
    {Cd₁ : GameCodec S₁ G} (Cd₂ : GameCodec (atomicSig ℓ Pt) G) {rIn₁ : Ty S₁}
    (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (M : PureMacroBundle O₁ (dynExtOps (atomicFsOps ℓ Pt C encT)) I₁ I₂)
    (P : TwoStageCostedReduction O₁ I₁ G Cd₁ rIn₁ .unit .bool .unit .unit .bool)
    (hq : ReductionDsl.MacroLift.mapTy M.baseTy Cd₁.Q = Cd₂.Q)
    (hret : ReductionDsl.MacroLift.mapTy M.baseTy Cd₁.R = Cd₂.R)
    {opL opW : O₁.Op → ℕ} {sL sW sLit : I₁.smp.Samp → ℕ} {qL : I₁.Tag → ℕ}
    (hB : ∀ {Γ t} (c : Comp O₁ I₁ Γ t), FsBundleCap E pe M opL opW sL sW sLit qL c)
    (hL : red2Sum (macroCompLen opL sL qL) P ≤ 261700)
    (hW : 3 * red2Sum (fun c => compLitW c + compOpW (fun _ => 80) c + compSQWeight sLit (fun _ => 0) c) P +
      red2Sum (fun c => compOpW opW c + compSQWeight sW (fun _ => 0) c) P ≤ 800000) :
    let R := compilePureTwoStageRed Cd₂ M P hq hret
    Red2Ops fsSmallHmacOpExt R ∧ red2Sum (fsLiftL I₂ E pe) R ≤ 261700 ∧
    3 * red2Sum compLitW R + red2Sum (compOpW (dynOpW (fsOpWTight ℓ))) R ≤ 800000 := by
  intro R
  obtain ⟨hL1, hW1, hLit1, hS1⟩ := hB P.init
  obtain ⟨hL2, hW2, hLit2, hS2⟩ := hB P.handlePre
  obtain ⟨hL3, hW3, hLit3, hS3⟩ := hB P.resume
  obtain ⟨hL4, hW4, hLit4, hS4⟩ := hB P.handlePost
  obtain ⟨hL5, hW5, hLit5, hS5⟩ := hB P.chDone
  obtain ⟨hL6, hW6, hLit6, hS6⟩ := hB P.finish
  have hCHP : ∀ {σ π ch q₁ q₂ r₁ r₂ : Ty (atomicSig ℓ Pt)} (h1 : q₁ = q₂) (h2 : r₁ = r₂)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I₂ [σ, q₁]
        (.sum (.prod r₁ σ) (.prod ch (.prod π σ)))),
      fsLiftL I₂ E pe (castHandlePre h1 h2 c) = fsLiftL I₂ E pe c ∧
      compOpW (dynOpW (fsOpWTight ℓ)) (castHandlePre h1 h2 c) = compOpW (dynOpW (fsOpWTight ℓ)) c ∧
      compLitW (castHandlePre h1 h2 c) = compLitW c ∧
      CompOps fsSmallHmacOpExt (castHandlePre h1 h2 c) = CompOps fsSmallHmacOpExt c := by
    intro _ _ _ _ _ _ _ h1 h2 _; subst h1; subst h2; exact ⟨rfl, rfl, rfl, rfl⟩
  have hCR : ∀ {σ π rIn2 r₁ r₂ : Ty (atomicSig ℓ Pt)} (h2 : r₁ = r₂)
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I₂ [σ, π, rIn2] (.prod r₁ σ)),
      fsLiftL I₂ E pe (castResume h2 c) = fsLiftL I₂ E pe c ∧
      compOpW (dynOpW (fsOpWTight ℓ)) (castResume h2 c) = compOpW (dynOpW (fsOpWTight ℓ)) c ∧
      compLitW (castResume h2 c) = compLitW c ∧
      CompOps fsSmallHmacOpExt (castResume h2 c) = CompOps fsSmallHmacOpExt c := by
    intro _ _ _ _ _ h2 _; subst h2; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hCHP hq hret (compilePureComp M P.handlePre)
  obtain ⟨hR1, hR2, hR3, hR4⟩ := hCR hret (compilePureComp M P.resume)
  obtain ⟨hO1, hO2, hO3, hO4⟩ := castHandle_metrics E pe hq hret (compilePureComp M P.handlePost)
  dsimp only [R, compilePureTwoStageRed, red2Sum] at hL hW ⊢
  exact ⟨⟨hS1, hP4.symm ▸ hS2, hS5, hR4.symm ▸ hS3, hO4.symm ▸ hS4, hS6⟩,
    by rw [hP1, hR1, hO1]; omega, by rw [hP2, hR2, hO2, hP3, hR3, hO3]; omega⟩

private theorem fs_bits_le_200_of_lt193 {x : ℕ} (hx : x < 2 ^ 193) : bits x ≤ 200 :=
  (bits_le_of_lt_two_pow (by decide) hx).trans (by omega)

private theorem fs_hyb_bits {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    bits (fsQ q) ≤ 200 ∧ bits ((maxForwardJumps + 1) * fsQ q) ≤ 200 ∧
    bits maxForwardJumps ≤ 200 ∧ bits (maxForwardJumps + 1) ≤ 200 ∧
    bits (fsQ q + (maxForwardJumps + 1)) ≤ 200 ∧ wordCap w ≤ 2 ^ 192 := by
  obtain ⟨_, _, _, _, _, _, hfqLt, hfuelLt⟩ := fs_hWidth_caps hWin hℓ hW
  have hmfj : maxForwardJumps = 25000 := rfl
  exact ⟨fs_bits_le_200_of_lt193 (by omega), fs_bits_le_200_of_lt193 (by omega),
    fs_bits_le_200_of_lt193 (by rw [hmfj]; norm_num),
    fs_bits_le_200_of_lt193 (by rw [hmfj]; norm_num),
    fs_bits_le_200_of_lt193 (by rw [hmfj]; norm_num at *; omega),
    by dsimp only [wordCap]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega⟩

theorem fs_prgRed_raw {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2StaticCap 130000000 298000
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedZero m) ∧
    Red2StaticCap 130000000 298000
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedAuth m) := by
  obtain ⟨_, _, _, _, _, _, hfqLt, _⟩ := fs_hWidth_caps hWin hℓ hW
  obtain ⟨hbq200, hbfuel200, hbM, hbM1, _, hcap⟩ := fs_hyb_bits hWin hℓ hW
  have hbm : bits (m / 2) ≤ 200 :=
    fs_bits_le_200_of_lt193 (by have : maxForwardJumps = 25000 := rfl; norm_num at *; omega)
  have hb0 : bits 0 ≤ 200 := by decide
  have hCoinClose := fs_h2StageDyn C encT hw0 hWin hℓ hW hPt (coinOnlyBaseIface ℓ Pt)
    (coinEmb (sessPrimSpec ℓ Pt)) (primEmbR (sessPrimSpec ℓ Pt)) (fsSampFn ℓ Pt w hw0)
    (padRestC ℓ Pt fsCov) (.prod BV256 BV256) ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
    (by unfold dynInTy IdsT IdKey BV256; dsimp only [sLayPtPlainLen, aSortDesLen]; omega)
    (fsCoinSampCode ℓ Pt C encT w hw0)
    (fsCoinSampCode_W ℓ Pt C encT hw0 (by have := hWin.1; omega) hcap (by norm_num))
    (fsCoinSampCode_L ℓ Pt C encT (hw0 := hw0) (by have := hWin.1; omega) le_rfl)
    (fsCoinSampCode_R ℓ Pt C encT hw0 (C_R := 32) (by decide))
    (fsCoinQC ℓ Pt C encT w hw0 n) fsSmallCoinTag
    (fsCoinQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt)) fsSmallCoinTag_prim (fun _ => rfl)
  let I₀ := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface (fsSig (BitVec 256) (BitVec 256)
      (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
      Unit (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt))
    (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  have hPR :
      let ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
      let G := lChainPRG C.F
      let cP := hybHandlePreC (I₀ := I₀) ae G 1 1 maxForwardJumps (fsQ q) (m / 2) 0
        (isLookaheadHop m)
        (fun {_} ia => Comp.sample (I := I₀.withSamp _) (Sum.inl (Sum.inr ())) ia) none none
      let cR := hybResumeC (I₀ := I₀) ae G 1 1 maxForwardJumps (fsQ q) (isLookaheadHop m)
      macroCompLen hybOpLBound prgSampLBound (fun _ => 1130) cP +
        macroCompLen hybOpLBound prgSampLBound (fun _ => 1130) cR ≤ 259200 ∧
      (compOpW hybOpWBound cP + compSQWeight prgSampWBound (fun _ => 0) cP) +
        (compOpW hybOpWBound cR + compSQWeight prgSampWBound (fun _ => 0) cR) ≤ 550000 ∧
      (compLitW cP + compOpW (fun _ => 80) cP + compSQWeight prgSampLitBound (fun _ => 0) cP) +
        (compLitW cR + compOpW (fun _ => 80) cR + compSQWeight prgSampLitBound (fun _ => 0) cR) ≤
          30000 := by
    intro ae G cP cR; refine ⟨?_, ?_, ?_⟩
    · rw [macroCompLen_eq_ast hybOpLBound prgSampLBound _ cP,
        macroCompLen_eq_ast hybOpLBound prgSampLBound _ cR]; dsimp only [cP, cR, ae, G]; auto_ast
    · rw [compOpW_eq_ast hybOpWBound cP, compOpW_eq_ast hybOpWBound cR,
        compSQWeight_eq_ast prgSampWBound _ cP, compSQWeight_eq_ast prgSampWBound _ cR]
      dsimp only [cP, cR, ae, G]; auto_ast
    · rw [compLitW_eq_ast cP, compLitW_eq_ast cR, compOpW_eq_ast _ cP, compOpW_eq_ast _ cR,
        compSQWeight_eq_ast prgSampLitBound _ cP, compSQWeight_eq_ast prgSampLitBound _ cR]
      dsimp only [cP, cR, ae, G]; auto_ast
  have hOth := hyb_otherPhases_caps
    (ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (G := lChainPRG C.F) (I₀ := I₀)
    (sL := prgSampLBound) (sW := prgSampWBound) (sLit := prgSampLitBound)
    (qL := fun _ => 1130) (qW := fun _ => 0) (qLit := fun _ => 0) le_rfl rfl rfl (isLookaheadHop m)
  dsimp only [I₀] at hPR hOth
  have hDummy := hCoinClose
    (dummyTwoStageRed (O := dynExtOps (atomicFsOps ℓ Pt C encT)) (I := coinOnlyBaseIface ℓ Pt)
      (C := fsaeadRatchetCodec ℓ Pt) .unit (.inl .none) .unit (.bool false))
    (by dsimp only [dummyTwoStageRed, Expr.wkClosed, Expr.renameM, CompOps, ExprOps]
        exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩,
          ⟨trivial, trivial⟩, trivial⟩)
    (by simp only [red2Sum, fsLiftL, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, liftCompLen,
          liftExprLen, qFree, tightExprLen, Bool.and_self, ↓reduceIte]; omega)
    (by dsimp only [red2Sum, dummyTwoStageRed, Expr.wkClosed, Expr.renameM, compLitW, compOpW,
          exprLitW, exprOpW]; omega)
  have hInit := hOth.2.2.2.1 (m / 2) hbm
  constructor
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsCoin2CodeR.compile, dynFsPrgRedZero]
    by_cases hm' : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · rw [show dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m =
        fsPrgRedZeroAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m by
        unfold dynFsPrgRedZeroExt guardTwoStageRed; simp only [hℓ, hm', and_self, ↓reduceIte]]
      dsimp only [fsPrgRedZeroAtomicExt]
      obtain ⟨hSm, hL, hW'⟩ := hyb_sixPhase_bounds (fsaeadRatchetCodec ℓ Pt)
        (coinEmb (sessPrimSpec ℓ Pt)) (primEmbR (sessPrimSpec ℓ Pt))
        (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
        (prgRedZeroProg (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m)
        rfl rfl (fs_hPrgBundle hℓ)
        (add6_le_of_3 hInit.1 hPR.1 ((Nat.add_le_add_left (le_max_left _ _) _).trans hOth.1) (by decide))
        (add6W_le_of_3 hInit.2.2 hPR.2.2 ((Nat.add_le_add_left (le_max_left _ _) _).trans hOth.2.2.1.le)
          hInit.2.1.le hPR.2.1 ((Nat.add_le_add_left (le_max_left _ _) _).trans hOth.2.1.le) (by decide))
      exact hCoinClose _ hSm hL hW'
    · rw [show dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m =
        dummyTwoStageRed (O := dynExtOps (atomicFsOps ℓ Pt C encT)) (I := coinOnlyBaseIface ℓ Pt)
          (C := fsaeadRatchetCodec ℓ Pt) .unit (.inl .none) .unit (.bool false) by
        unfold dynFsPrgRedZeroExt guardTwoStageRed; simp only [hm', and_false, ↓reduceIte]]
      exact hDummy
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsCoin2CodeR.compile, dynFsPrgRedAuth]
    by_cases hm' : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · rw [show dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m =
        fsPrgRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m by
        unfold dynFsPrgRedAuthExt guardTwoStageRed; simp only [hℓ, hm', and_self, ↓reduceIte]]
      dsimp only [fsPrgRedAuthAtomicExt]
      obtain ⟨hSm, hL, hW'⟩ := hyb_sixPhase_bounds (fsaeadRatchetCodec ℓ Pt)
        (coinEmb (sessPrimSpec ℓ Pt)) (primEmbR (sessPrimSpec ℓ Pt))
        (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
        (prgRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m)
        rfl rfl (fs_hPrgBundle hℓ)
        (add6_le_of_3 hInit.1 hPR.1 ((Nat.add_le_add_left (le_max_right _ _) _).trans hOth.1) (by decide))
        (add6W_le_of_3 hInit.2.2 hPR.2.2 ((Nat.add_le_add_left (le_max_right _ _) _).trans hOth.2.2.1.le)
          hInit.2.1.le hPR.2.1 ((Nat.add_le_add_left (le_max_right _ _) _).trans hOth.2.1.le) (by decide))
      exact hCoinClose _ hSm hL hW'
    · rw [show dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m =
        dummyTwoStageRed (O := dynExtOps (atomicFsOps ℓ Pt C encT)) (I := coinOnlyBaseIface ℓ Pt)
          (C := fsaeadRatchetCodec ℓ Pt) .unit (.inl .none) .unit (.bool false) by
        unfold dynFsPrgRedAuthExt guardTwoStageRed; simp only [hm', and_false, ↓reduceIte]]
      exact hDummy

theorem fs_multiRed_raw {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) (la : Bool) :
    Red2StaticCap 130000000 298000
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).multiRed la) ∧
    Red2StaticCap 130000000 298000
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).multiRedAuth la) := by
  obtain ⟨hbq200, hbfuel200, hbM, hbM1, hbLa, hcap⟩ := fs_hyb_bits hWin hℓ hW
  have hbN : bits (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) ≤ 200 := by
    cases la; exact hbq200; exact hbLa
  have hAdvClose := fs_h2StageDyn C encT hw0 hWin hℓ hW hPt (slotOtccaTargetIface ℓ Pt)
    (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (fsSampFn ℓ Pt w hw0) (padRestL ℓ Pt (SlotG Pt ℓ) fsCov) .unit ⟨⟨trivial, trivial⟩, trivial⟩
    (by unfold dynInTy IdsT IdKey; dsimp only [sLayPtPlainLen, aSortDesLen]; omega)
    (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) w hw0)
    (fsAdvSampCode_W ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) hw0
      (by have := hWin.1; omega) hcap (by norm_num) rfl)
    (fsAdvSampCode_L ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0)
      (by have := hWin.1; omega) le_rfl rfl)
    (fsAdvSampCode_R ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw0) hw0
      (C_R := 32) (by decide) rfl)
    (slotOtccaQC ℓ Pt C encT w hw0 n) fsSmallAdvTag
    (slotOtccaQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt)) fsSmallAdvTag_prim (fun _ => rfl)
  let I₀ := CryptoGames.OTCCA.Costed.otccaIface
    (S := fsSig (BitVec 256) (BitVec 256)
      (CryptoGames.SM.Construction.Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
      Unit (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt)
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  have hPR :
      let ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
      let G := lChainPRG C.F
      let idl := lIdeal C clampedProtoSignalCodec ℓ encT
      let N := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
      let cP := hybHandlePreC (I₀ := I₀) ae G 1 1 maxForwardJumps (fsQ q) N N la
        (fun {_} ia => Comp.sample (I := I₀.withSamp _) (Sum.inl ()) ia)
        (some (otSpecialEncC ae G 1 1 idl 1)) (some (otSpecialDecC ae G 1 1 idl 1))
      let cR := hybResumeC (I₀ := I₀) ae G 1 1 maxForwardJumps (fsQ q) la
      macroCompLen hybOpLBound multiSampLBound (fun _ => 1130) cP +
        macroCompLen hybOpLBound multiSampLBound (fun _ => 1130) cR ≤ 259200 ∧
      (compOpW hybOpWBound cP + compSQWeight multiSampWBound (fun _ => 0) cP) +
        (compOpW hybOpWBound cR + compSQWeight multiSampWBound (fun _ => 0) cR) ≤ 550000 ∧
      (compLitW cP + compOpW (fun _ => 80) cP + compSQWeight multiSampLitBound (fun _ => 0) cP) +
        (compLitW cR + compOpW (fun _ => 80) cR + compSQWeight multiSampLitBound (fun _ => 0) cR) ≤
          30000 := by
    intro ae G idl N cP cR; refine ⟨?_, ?_, ?_⟩
    · rw [macroCompLen_eq_ast hybOpLBound multiSampLBound _ cP,
        macroCompLen_eq_ast hybOpLBound multiSampLBound _ cR]; dsimp only [cP, cR, ae, G, idl, N]; auto_ast
    · rw [compOpW_eq_ast hybOpWBound cP, compOpW_eq_ast hybOpWBound cR,
        compSQWeight_eq_ast multiSampWBound _ cP, compSQWeight_eq_ast multiSampWBound _ cR]
      dsimp only [cP, cR, ae, G, idl, N]; auto_ast
    · rw [compLitW_eq_ast cP, compLitW_eq_ast cR, compOpW_eq_ast _ cP, compOpW_eq_ast _ cR,
        compSQWeight_eq_ast multiSampLitBound _ cP, compSQWeight_eq_ast multiSampLitBound _ cR]
      dsimp only [cP, cR, ae, G, idl, N]; auto_ast
  have hOth := hyb_otherPhases_caps
    (ae := lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (G := lChainPRG C.F) (I₀ := I₀)
    (sL := multiSampLBound) (sW := multiSampWBound) (sLit := multiSampLitBound)
    (qL := fun _ => 1130) (qW := fun _ => 0) (qLit := fun _ => 0) le_rfl rfl rfl la
  dsimp only [I₀] at hPR hOth
  constructor
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv2Code.compile, dynFsMultiRed]
    rw [show dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la =
      fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la by
      unfold dynFsMultiRedExt guardTwoStageRed; simp only [hℓ, ↓reduceIte]]
    dsimp only [fsMultiRedAtomicExt]
    obtain ⟨hSm, hL, hW'⟩ := hyb_sixPhase_bounds (fsaeadRatchetCodec ℓ Pt)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (multiMacroBundleExt (Pt := Pt) ℓ C encT)
      (multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps
        (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la)
      rfl rfl (fs_hMultiBundle hℓ)
      (add6_le_of_3 hOth.2.2.2.2.1 hPR.1 ((Nat.add_le_add_left (le_max_left _ _) _).trans hOth.1) (by decide))
      (add6W_le_of_3 hOth.2.2.2.2.2.2 hPR.2.2 ((Nat.add_le_add_left (le_max_left _ _) _).trans hOth.2.2.1.le)
        hOth.2.2.2.2.2.1.le hPR.2.1 ((Nat.add_le_add_left (le_max_left _ _) _).trans hOth.2.1.le) (by decide))
    exact hAdvClose _ hSm hL hW'
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv2Code.compile, dynFsMultiRedAuth]
    rw [show dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la =
      fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la by
      unfold dynFsMultiRedAuthExt guardTwoStageRed; simp only [hℓ, ↓reduceIte]]
    dsimp only [fsMultiRedAuthAtomicExt]
    obtain ⟨hSm, hL, hW'⟩ := hyb_sixPhase_bounds (fsaeadRatchetCodec ℓ Pt)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (multiMacroBundleExt (Pt := Pt) ℓ C encT)
      (multiRedAuthProg (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps
        (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la)
      rfl rfl (fs_hMultiBundle hℓ)
      (add6_le_of_3 hOth.2.2.2.2.1 hPR.1 ((Nat.add_le_add_left (le_max_right _ _) _).trans hOth.1) (by decide))
      (add6W_le_of_3 hOth.2.2.2.2.2.2 hPR.2.2 ((Nat.add_le_add_left (le_max_right _ _) _).trans hOth.2.2.1.le)
        hOth.2.2.2.2.2.1.le hPR.2.1 ((Nat.add_le_add_left (le_max_right _ _) _).trans hOth.2.1.le) (by decide))
    exact hAdvClose _ hSm hL hW'

/-- Shared 3-phase bound combiner for 1-stage `compilePureRed` reductions (`slotSalt`, `slotWire`, `lSalt`, `lWire`). -/
private theorem adv1_threePhase_bounds {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {S₁ : Sig} {O₁ : Ops S₁} {ιW κ : Type} {W : OracleSpec.{0, 0} ιW}
    {I₁ : Iface S₁ (unifSpec + W)} {I₂ : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {G : OracleSpec.{0, 0} κ} {Cd₁ : GameCodec S₁ G} (Cd₂ : GameCodec (atomicSig ℓ Pt) G)
    (M : PureMacroBundle O₁ (dynExtOps (atomicFsOps ℓ Pt C encT)) I₁ I₂)
    (P : CostedReduction O₁ I₁ G Cd₁ .unit .unit .bool .bool)
    (hq : ReductionDsl.MacroLift.mapTy M.baseTy Cd₁.Q = Cd₂.Q)
    (hret : ReductionDsl.MacroLift.mapTy M.baseTy Cd₁.R = Cd₂.R)
    {opL opW : O₁.Op → ℕ} {sL sW sLit : I₁.smp.Samp → ℕ} {qL : I₁.Tag → ℕ}
    (hB : ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      FsBundleCap (TEmbed.mid (sessPrimSpec ℓ Pt) W) (TEmbed.primL (sessPrimSpec ℓ Pt) W) M
        opL opW sL sW sLit qL c)
    (hL : red1Sum (macroCompLen opL sL qL) P ≤ 100000)
    (hW : red1Sum (compOpW opW) P + red1Sum (compSQWeight sW (fun _ => 0)) P ≤ 180000)
    (hLit : red1Sum compLitW P + red1Sum (compOpW (fun _ => 80)) P +
      red1Sum (compSQWeight sLit (fun _ => 0)) P ≤ 8000) :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) W
    let R := compilePureRed Cd₂ M P hq hret
    RedOps fsSmallHmacOpExt R ∧ red1Sum (fsLiftL I₂ (TEmbed.mid (sessPrimSpec ℓ Pt) W) pe) R ≤ 100000 ∧
    3 * red1Sum compLitW R + red1Sum (compOpW (dynOpW (fsOpWTight ℓ))) R ≤ 500000 := by
  intro pe R
  obtain ⟨hL1, hW1, hLit1, hS1⟩ := hB P.init
  obtain ⟨hL2, hW2, hLit2, hS2⟩ := hB P.handle
  obtain ⟨hL3, hW3, hLit3, hS3⟩ := hB P.finish
  obtain ⟨hH1, hH2, hH3, hH4⟩ :=
    castHandle_metrics (TEmbed.mid (sessPrimSpec ℓ Pt) W) pe hq hret (compilePureComp M P.handle)
  dsimp only [R, compilePureRed, red1Sum, pe] at hL hW hLit ⊢
  exact ⟨⟨hS1, hH4.symm ▸ hS2, hS3⟩,
    (Nat.add_le_add (Nat.add_le_add hL1 (by rw [hH1]; exact hL2)) hL3).trans hL,
    by rw [hH2, hH3]; omega⟩

private theorem fs_slotSW_tight36 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).slotSaltRed m) ∧
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).slotWireRed m) := by
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := fs_word_bounds hWin hℓ hPt
  have hN15 : 15 ≤ (2 : ℕ) ^ 192 := by norm_num
  obtain ⟨_, _, _, _, _, _, hfqLt, _⟩ := fs_hWidth_caps hWin hℓ hW
  obtain ⟨hbq200, _, _, _, hbLa, _⟩ := fs_hyb_bits hWin hℓ hW
  have hmfj : maxForwardJumps = 25000 := rfl
  have hbk : bits (m / 2) ≤ 200 := fs_bits_le_200_of_lt193 (by rw [hmfj] at hm; norm_num at *; omega)
  have hbk1 : bits (m / 2 + 1) ≤ 200 := fs_bits_le_200_of_lt193 (by rw [hmfj] at hm; norm_num at *; omega)
  obtain ⟨hccS, hccD, hccSer⟩ := dynFsSlotCC_caps hw0 hwN hN512 hPtN hℓN (Pt := Pt) (n := n) (q := q)
  have hSlotClose := fs_hAdv1Dyn C encT hw0 hWin hℓ hW (SlotG Pt ℓ) (J := slotOtccaTargetIface ℓ Pt)
    (G := SlotG Pt ℓ) (Cd := slotOtccaCodec ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
    _ (fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt))
    (fsEMF_sigParse_extOpLen C encT hw64 (ℓ := ℓ) (Pt := Pt))
    (fsEMF_sigParse_extWOp_tight C encT hw64 hN15 hwN (ℓ := ℓ) (Pt := Pt)) (fs_sumInl_opReq0 _)
    _ (slotOtccaQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt)) _ hccS hccD hccSer
    (fsOtherXMax ℓ n q)
  have closeDummy := hSlotClose (liftStaticRed
      ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩)
    (by dsimp only [liftStaticRed, liftStaticC, liftStaticE,
          CompOps, ExprOps]; exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩)
    (by dsimp only [red1Sum, fsLiftL, liftStaticRed, liftStaticC,
          liftStaticE, liftCompLen, liftExprLen, qFree, tightExprLen]
        simp only [Bool.and_true, ↓reduceIte]; omega)
    (by dsimp only [red1Sum, liftStaticRed, liftStaticC,
          liftStaticE, compLitW, compOpW, exprLitW, exprOpW]; omega)
  constructor
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile, dynFsSlotSaltRed]
    by_cases hmS : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · rw [show dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m =
        fsSlotSaltRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m by
        dsimp only [dynFsSlotSaltRedExt]; simp only [hℓ, hmS, and_self, ↓reduceIte]]
      dsimp only [fsSlotSaltRedAtomicExt]
      obtain ⟨hSL, hSW, hSLit⟩ := slotSaltRedProg_caps (ℓ := ℓ) (Pt := Pt) C encT
        (if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q) (m / 2) (fsQ q)
        (by split_ifs; exact hbLa; exact hbq200) hbk hbk1 hbq200
      obtain ⟨hSm, hL, hW'⟩ := adv1_threePhase_bounds (slotOtccaCodec ℓ Pt)
        (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltRedProg (Pt := Pt) C
          clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
          (if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q) (m / 2) (fsQ q))
        rfl rfl (fs_hSwSlotBundle hℓ) (hSL.trans (by decide)) hSW hSLit
      exact hSlotClose _ hSm hL hW'
    · rw [show dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m = liftStaticRed
        ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩ by
        dsimp only [dynFsSlotSaltRedExt, fsCostedRedsBoundedWitness]
        simp only [hmS, and_false, ↓reduceIte]]
      exact closeDummy
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile, dynFsSlotWireRed]
    by_cases hmS : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · rw [show dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m =
        fsSlotWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m by
        dsimp only [dynFsSlotWireRedExt]; simp only [hℓ, hmS, and_self, ↓reduceIte]]
      dsimp only [fsSlotWireRedAtomicExt]
      obtain ⟨hSL, hSW, hSLit⟩ :=
        slotWireRedProg_caps (ℓ := ℓ) (Pt := Pt) C encT (m / 2) (fsQ q) hbk hbk1 hbq200
      obtain ⟨hSm, hL, hW'⟩ := adv1_threePhase_bounds (slotOtccaCodec ℓ Pt)
        (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (CryptoGames.Ratchet.LibsignalInst.Costed.slotWireRedProg (Pt := Pt) C
          clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2) (fsQ q))
        rfl rfl (fs_hSwSlotBundle hℓ) (hSL.trans (by decide)) hSW hSLit
      exact hSlotClose _ hSm hL hW'
    · rw [show dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m = liftStaticRed
        ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩ by
        dsimp only [dynFsSlotWireRedExt, fsCostedRedsBoundedWitness]
        simp only [hmS, and_false, ↓reduceIte]]
      exact closeDummy

private theorem fs_lSalt_lWire_tight36 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).lSaltRed ∧
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).lWireRed := by
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := fs_word_bounds hWin hℓ hPt
  have hN15 : 15 ≤ (2 : ℕ) ^ 192 := by norm_num
  obtain ⟨_, _, _, _, _, _, hfqLt, _⟩ := fs_hWidth_caps hWin hℓ hW
  have hbq192 : bits (fsQ q) ≤ 192 := bits_le_of_lt_two_pow (by decide) hfqLt
  obtain ⟨hccS, hccD, hccSer⟩ := dynFsSlotCC_caps hw0 hwN hN512 hPtN hℓN (Pt := Pt) (n := n) (q := q)
  constructor
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile, dynFsLSaltRed]
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG
    obtain ⟨hIdL, hIdW, hIdLit, hIdH⟩ := fs_hIdealGen (Pt := Pt) (C := C) (encT := encT) hℓ
      (saltPrfTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) pe
      (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt)
        (ReductionDsl.UniformSamplerTag.base b) .unit)
    have hB : ∀ {Γ t} (c : Comp _ _ Γ t), _ := fun c =>
      fs_extBundle_bounds (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) pe
        (lSaltMacroBundleExt (Pt := Pt) ℓ C encT) (swOpMacroExt_caps hℓ pe)
        (sL := lSaltSampL C encT) (sW := lSaltSampW C encT) (sLit := lSaltSampLit C encT)
        (qL := fun _ => 1130)
        (fun s => by
          rcases s with (e | ⟨⟩) | (⟨⟩ | N | e)
          · exact nomatch e
          · exact ⟨hIdL, hIdW, hIdLit, hIdH⟩
          · close_fs_leaf3 lSaltMacroBundleExt lSaltMacroBundle lSaltSampL
          · close_fs_leaf3 lSaltMacroBundleExt lSaltMacroBundle lSaltSampL
          · exact nomatch e)
        (fun _ => by close_fs_leaf lSaltMacroBundleExt lSaltMacroBundle) c
    obtain ⟨hLL, hLW, hLLit⟩ := lSaltRedProg_caps (ℓ := ℓ) (Pt := Pt) C encT
    rw [show dynFsLSaltRedExt (Pt := Pt) ℓ C encT = fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT by
      dsimp only [dynFsLSaltRedExt]; simp only [hℓ, ↓reduceIte]]
    dsimp only [fsLSaltRedAtomicExt]
    obtain ⟨hSm, hL, hW'⟩ := adv1_threePhase_bounds (slotOtccaCodec ℓ Pt)
      (lSaltMacroBundleExt (Pt := Pt) ℓ C encT)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lSaltRedProg (Pt := Pt) C
        clampedProtoSignalCodec ℓ encT defaultIdOf 1 1)
      rfl rfl hB (hLL.trans (by decide)) (hLW.trans (by decide)) (hLLit.trans (by decide))
    exact fs_hAdv1Dyn C encT hw0 hWin hℓ hW SaltPrfG (J := saltPrfTargetIface ℓ Pt)
      (G := SlotG Pt ℓ) (Cd := slotOtccaCodec ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      _ (fsEMF_sigParse_extR C encT hw64 (ℓ := ℓ) (Pt := Pt))
      (fsEMF_sigParse_extOpLen C encT hw64 (ℓ := ℓ) (Pt := Pt))
      (fsEMF_sigParse_extWOp_tight C encT hw64 hN15 hwN (ℓ := ℓ) (Pt := Pt)) (fs_sumInl_opReq0 _)
      _ (saltPrfQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt)) _ hccS hccD hccSer
      (fsOtherXMax ℓ n q) _ hSm hL hW'
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile, dynFsLWireRed]
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (WireG ℓ)
    have hB : ∀ {Γ t} (c : Comp _ _ Γ t), _ := fun c =>
      fs_extBundle_bounds (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) pe
        (lWireMacroBundleExt (Pt := Pt) ℓ C encT) (swOpMacroExt_caps hℓ pe)
        (sL := fun _ => 100) (sW := fun _ => 0) (sLit := fun _ => 0) (qL := fun _ => 1130)
        (fun s => by
          rcases s with e | (⟨⟩ | N | e)
          · exact nomatch e
          · close_fs_leaf lWireMacroBundleExt lWireMacroBundle
          · close_fs_leaf lWireMacroBundleExt lWireMacroBundle
          · exact nomatch e)
        (fun g => by cases g <;> close_fs_leaf lWireMacroBundleExt lWireMacroBundle) c
    obtain ⟨hLL, hLW, hLLit⟩ := lWireRedProg_caps (ℓ := ℓ) (Pt := Pt) C encT (fsQ q) hbq192
    rw [show dynFsLWireRedExt (Pt := Pt) ℓ C encT (fsQ q) = fsLWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) by
      dsimp only [dynFsLWireRedExt]; simp only [hℓ, ↓reduceIte]]
    dsimp only [fsLWireRedAtomicExt]
    obtain ⟨hSm, hL, hW'⟩ := adv1_threePhase_bounds (slotOtccaCodec ℓ Pt)
      (lWireMacroBundleExt (Pt := Pt) ℓ C encT)
      (CryptoGames.Ratchet.LibsignalInst.Costed.lWireRedProg (Pt := Pt) C
        clampedProtoSignalCodec ℓ encT defaultIdOf 1 0 (fsQ q))
      rfl rfl hB (hLL.trans (by decide)) (hLW.trans (by decide)) (hLLit.trans (by decide))
    exact fs_hAdv1Dyn C encT hw0 hWin hℓ hW (WireG ℓ) (J := wireOtccaTargetIface ℓ Pt)
      (G := SlotG Pt ℓ) (Cd := slotOtccaCodec ℓ Pt) (fsSampFn ℓ Pt w hw0) rfl
      _ (fsEMF0_extR ℓ Pt C encT w hw64) (fsEMF0_extOpLen C encT hw64 (ℓ := ℓ) (Pt := Pt))
      (fsEMF0_extWOp_tight C encT hw64 hN15 hwN (ℓ := ℓ) (Pt := Pt)) (fs_sumInl_opReq0 _)
      _ (wireOtccaQC_tightCaps C encT hw0 hWin hℓ hW hPt (Pt := Pt)) _ hccS hccD hccSer
      (fsOtherXMax ℓ n q) _ hSm hL hW'

/-- **All 9 / 9 `fs` reductions satisfy their `SessChainBudget.tight36` tiers** (`XS` for the
5 one-stage reductions, `S` for the 4 two-stage reductions). -/
theorem dynFsCompiledReds_tight36 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    let F := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    let B := SessChainBudget.tight36
    Red1StaticCap B.tierXS_B B.tierXS_L F.pubRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red2StaticCap B.tierS_B B.tierS_L (F.prgRedZero m)) ∧
    (∀ la : Bool, Red2StaticCap B.tierS_B B.tierS_L (F.multiRed la)) ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red1StaticCap B.tierXS_B B.tierXS_L (F.slotSaltRed m)) ∧
    Red1StaticCap B.tierXS_B B.tierXS_L F.lSaltRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red1StaticCap B.tierXS_B B.tierXS_L (F.slotWireRed m)) ∧
    Red1StaticCap B.tierXS_B B.tierXS_L F.lWireRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red2StaticCap B.tierS_B B.tierS_L (F.prgRedAuth m)) ∧
    (∀ la : Bool, Red2StaticCap B.tierS_B B.tierS_L (F.multiRedAuth la)) :=
  let hLS := fs_lSalt_lWire_tight36 C encT w hw0 n qep q hWin hℓ hW hPt
  ⟨fs_pubRed_tight36 C encT w hw0 n qep q hWin hℓ hW hPt,
   fun m hm => (fs_prgRed_raw C encT w hw0 n qep q hWin hℓ hW hPt m hm).1.mono (by decide) (by decide),
   fun la => (fs_multiRed_raw C encT w hw0 n qep q hWin hℓ hW hPt la).1.mono (by decide) (by decide),
   fun m hm => (fs_slotSW_tight36 C encT w hw0 n qep q hWin hℓ hW hPt m hm).1,
   hLS.1,
   fun m hm => (fs_slotSW_tight36 C encT w hw0 n qep q hWin hℓ hW hPt m hm).2,
   hLS.2,
   fun m hm => (fs_prgRed_raw C encT w hw0 n qep q hWin hℓ hW hPt m hm).2.mono (by decide) (by decide),
   fun la => (fs_multiRed_raw C encT w hw0 n qep q hWin hℓ hW hPt la).2.mono (by decide) (by decide)⟩

end TightClosers

end Computational.Proofs.WordRAM.Session.TightAdviceS2
