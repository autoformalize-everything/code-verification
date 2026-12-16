/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompMFTable  -- proof-setup: allow-public-import compEMF appears in exported NoQHM theorems
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import compileRedB appears in exported site-count theorems
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import compileRed2B appears in exported site-count theorems
public import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse  -- proof-setup: allow-public-import atomicSignalMsgParseTbl appears in exported NoQHM theorems
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in exported NoQHM theorems
public import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM  -- proof-setup: allow-public-import GenNoQHM / InlineTblNoQHM / PhaseCodeNoQHM appear in exported definitions and theorems
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import atomicSampCodeR appears in exported SampNoQHM theorems
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc  -- proof-setup: allow-public-import compQueries appears in exported site-count theorems
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynSessPhaseCodecCode / dynFig8Sm{,DF}CodecCode / dynFs{Pub,Slot}CC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessPureExtCode / sessBaseSampCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import fsaeadPubQC / slotOtccaQC / saltPrfQC / wireOtccaQC / fsCoinQC / fsRatchet2StageRC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import fsEMF0 / fsEMF / fsAdvSampCode / fsCoinSampCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps  -- proof-setup: allow-public-import sessSpqrExtCode appears in exported ExtNoQHM theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import *_opCap QueryCodes appear in exported QueryCodeQHLe theorems
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import preReSampAtomicSampCode / initPCN / handlePCN / finishPCN appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import hop2ExtCode appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkLeakUSim  -- proof-setup: allow-public-import flatPtCodecCode / spkPureRestQueryCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkSessCodec  -- proof-setup: allow-public-import sessGameCodecCode appears in exported CodecCodeNoQHM theorems
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import sessBasePtPrfQueryCodeTight / sessCoinBaseQueryCodeTight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import relocTightPolicy / red1QSites / red1HSites / red2QSites / red2HSites appear in exported site-cap helpers
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompMapM
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
import Computational.Proofs.WordRAM.Compile.InlinePartneredInner
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.FinVal
import Computational.Proofs.WordRAM.Compile.Templates.ListMap
import Computational.Proofs.WordRAM.Compile.Templates.ListSearch
import Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse
import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut
import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse
import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin
import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse
import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut
import Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.SessCapTagEntry
import Computational.Proofs.WordRAM.Session.TightAdviceCore

/-!
# Shared Query/Halt Site-Count Combinators for `D_sess = 2 ^ 33` (`TightAdviceSitesCore`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Computational/Specifications/` or `Computational/Theorems/`).
-/

public section

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesCore

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsPubG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMCond RAMInstr RAMProgram
  TwoStageRAMTransducer natToBits)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface OTCCATag Ops Sig SigCodec
  TwoStageCostedReduction Ty atomicFsOps atomicPureOps atomicSig)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)

open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (codeConsumeFirstM)
open Computational.Proofs.WordRAM.Compile.CompFoldM (codeFoldM)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompIter (codeIter)
open Computational.Proofs.WordRAM.Compile.CompLoops (codeLoopM)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compLitAllTbl compMFTbl compMFTbl0
  compMFTblX compPreKeyTbl)
open Computational.Proofs.WordRAM.Compile.CompMapM (codeMapM)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen codeBin codeCaseOpt codeCaseSum
  codeIte codeLet codeTern codeUn compileExpr exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (atomicBeConvTbl codeBeConv u32BeBytesOp)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (blobEqOp blobEqTbl inlineE)
open Computational.Proofs.WordRAM.Compile.InlineBv512Lit (atomicBv512LitTbl)
open Computational.Proofs.WordRAM.Compile.InlineBvXor (atomicBvXorTbl bvXorFin)
open Computational.Proofs.WordRAM.Compile.InlineBytesAppend (atomicBytesAppendTbl)
open Computational.Proofs.WordRAM.Compile.InlineBytesLt (atomicBytesLtTbl)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (atomicBytesTbl)
open Computational.Proofs.WordRAM.Compile.InlineCheckShortCt (atomicCheckShortCtTbl)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (atomicConvTbl codeConv convOp)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (atomicDeconvTbl)
open Computational.Proofs.WordRAM.Compile.InlineFinVal (atomicFinValTbl finValOp)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (atomicFixedLitTbl)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (emitRecvChainsCode emitScCode
  ghostStateJoinFin rcBody rcLoop scSomeCode)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (atomicGhostStateFullTbl
  cEpsBodyCode cEpsLoop ghostStateSplitFin mksBodyCode mksLoop rcBodyCode readCEpsStageCode
  readCkOptCode readEpStageCode readMksCode readPqStStageCode readRcsStageCode readRcsTake5Code
  readScStageCode scSomeBuildCode skipRcBodyCode skipRcLoop skipRcTailCode)
open Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps (atomicKeyDeserTbl)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (atomicKeySerTbl)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl litFin litOp storeWords)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineParsePreKey (atomicParsePreKeyTbl parsePreKeyFin
  parsePreKeyOut parsePreKeySome)
open Computational.Proofs.WordRAM.Compile.InlinePartneredInner (atomicPartneredInnerTbl partPrekey
  partSel partneredInnerFin)
open Computational.Proofs.WordRAM.Compile.InlinePlainOps (atomicPlainTbl btpFin)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (atomicScalarWordTbl swOp)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  isValidSignalWireFin signalMsgParseFin)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (atomicSplitWhisperTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble (atomicSpqrAssembleTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble (atomicSpqrPreambleTbl
  spqrInnerIte spqrParseNonEmpty spqrPreambleFin spqrValidTail)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin (atomicSpqrStateJoinTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  spqrStateSplitFin)
open Computational.Proofs.WordRAM.Compile.InlineVarintOps (atomicVarintTbl)
open Computational.Proofs.WordRAM.Compile.InlineWireInner (atomicWireInnerTbl wireInnerFin)
open Computational.Proofs.WordRAM.Compile.InlineWordConvExtra (atomicWordConvExtraTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl copyOp headOp)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicScalarTbl wordBlobOp)
open Computational.Proofs.WordRAM.Compile.Templates.UnaryWord (copyCode headCode wordBlobCode)
open Computational.Proofs.WordRAM.Compile.InlineWrapPreKey (atomicWrapPreKeyTbl)
open Computational.Proofs.WordRAM.Compile.InlineWrapWhisper (atomicWrapWhisperTbl)
open Computational.Proofs.WordRAM.Compile.Interface (Slots numRegs)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode navSteps rI)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Compile.Phase (regX)
open Computational.Proofs.WordRAM.Compile.Prims (storeSlot)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (GenNoQHM InlineOpNoQHM InlineTblNoQHM
  NSerNoQHM PhaseCodeNoQHM noQHM_ndes noQHM_nserBase noQHM_nserBool noQHM_nserNat noQHM_nserOpt
  noQHM_nserPrefixed noQHM_nserProd noQHM_nserSum noQHM_nserUnit noQHM_ntag noQHM_nwCode
  noQHM_nwSerCode)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (NoQHM countHalt countHalt_append
  countMacro countMacro_append countQuery countQuery_append isQHM noQHM_append noQHM_cons
  noQHM_nil noQHM_of_all)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryG (qSeg1 regD regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN qSeg3N)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (BlobEqSpec codeBlobEq)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (codeFinVal)
open Computational.Proofs.WordRAM.Compile.Templates.ListMap (codeFoldrB codeMapB)
open Computational.Proofs.WordRAM.Compile.Templates.ListSearch (codeAnyB codeFindB)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (pkBody pkBodyCore pkInBounds
  pkLoop pkParse)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut (smOut smOutSome)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (dispBlock smBody smLoop
  smParseBlock termArm)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin (addBytesLen addI32Len
  addOptDirLen addOptParamsLen addPrevLen addU32Len addU64Len chRawLen dirRawLen emitBytesField
  emitI32Field emitLinksBody emitLinksLoop emitLinksWhile emitOptDir emitOptParams emitPrevBody
  emitPrevEntries emitPrevField emitSubHdr emitU32Field emitU64Field linkRawLen linksLenBody
  linksLenLoop linksLenStepPost linksLenWhile loadU64 m64Code paramsRawLen segCh segVn
  sext32Code spqrJoinFin varLenCode vnRawLen whenNeZero)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (enterRowSub enterRowSubIte
  keyDisp keyDispIte loopCode postTopIte proPatchAll proPatchRest proSetup spqrBody spqrByteIte
  spqrLoop spqrParseBlock spqrPostCheck spqrPrologue spqrTermArm termKeyIte termMergeIte termValIte
  valDisp valDispIte valLt400 valLt400Ite)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut (buildOptChCode
  buildOptDirCode buildOptV1Code buildOptVnCode calcAuthAndUcLenCode calcChkLenCode
  calcEncDecLenCode emitCRepBody emitCRepLoop emitCRepSlices emitCSliceUncond emitEncDecPhaseBody
  emitEncDecPhaseLoop emitPhaseRepBody emitPhaseRepLoop emitPhaseScBody emitPhaseScLoop
  emitUc5BytesBody emitUc5BytesLoop emitV1EncDecCode emitV1UcCode linkSideBody linkSideLoop
  linksOuterBody linksOuterLoop prevEntryBody prevEntryLoop spqrOutSome spqrSplitOut v1NonZeroArm)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (nonEmptyPreKey segEk segIk
  segKemCt wrapPreKeyFin)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (UnifBaseRand randBaseBlk unifSampCodeR
  unifSamplersR wordsBlk)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.Code (loopC wrConst)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nwSerCode nwSerCode_length wrConstSeq)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPtDesCode sLayPtDesCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalPrefix ckaChalSer
  extractPtPrfChalSer fig8SmChalPrefix fig8SmChalSer fig8SmDFChalPrefix fig8SmDFChalSer
  fsaeadChalPrefix fsaeadHeaderChalSer fsaeadPubChalSer otccaChalPrefix prefixedFlatSer
  prngChalPrefix prngChalSer regQ_ge13 saltPrfChalSer sessDomSer sessDomTy sessOpFlat
  sessOpTagBits sessOpTagBits_eq slotOtccaChalSer tyFlat)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8SmCodecCode
  dynFig8SmDFCodecCode dynFsPubCC dynFsSlotCC dynOneStageGameCodecCode dynSessPhaseCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (NDesCap codeQueryNPost
  sLayPtCap sLayPtDesCodeCap sLayPtDesCodeCap_length)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8PureExtCode mkNativeChalQueryCode
  mkSessPrimTagCode mkSessQueryCodeOfChal sessBaseSampCode)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (TSer4 aSortDesLen fig8SmDFQDesCode
  fig8SmQDesCode fig8SmRSerCode fig8SmRTSer fig8SmSer fig8StSer fig8StTailSer flatSerLen navLen
  navStepsLen nwTSer4Code prefixedFlatSer_len_eq sLayPtCapLen sLayPtDesLenCap_eq sLayPtDesLen_eq
  sLayPtPlainLen tser4Prod tser4TblPrefixRest)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8ChalQC_tight fsChalQC_tight
  mkSessQueryCodeAll_cap mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN copyBitsFromBlob fin2PCN fsCoinQC
  fsCovPrimCode fsRatchet2StageRC fsRatchetPreBitTSer fsaeadPubQC prePCN resPCN saltPrfQC
  slotOtccaQC wireByte66Step wireBytesVec66SerCode wireOtccaChalSerCode
  wireOtccaChalSerCode_length wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl fsAdvSampCode fsCoinSampCode
  fsEMF fsEMF0)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (TSerI flatNSer fsCrOptTSer fsPubRTSer
  fsRatchetRTSer fsRecvStTSer noWriteReg nwTSerCode ofNSerI phaseDesAssoc6Code
  phaseDesAssoc6Code_length phaseDesCode_length singlePhaseCodecCode slotRTSer tserList
  tserListStep tserOpt tserPrefixed tserProd tserUntaggedSum)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalQC_at)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (boolPhaseDesCode heapSumIdx
  leftTagPhaseDesCode ndesLeftTagCode rdLeftTag sessPhaseCodecCode smQTPhaseDesCode smRTSerCode
  unitPhaseDesCode)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (KSerI kFlatSer kserListGen
  kserListInner kserListOuter kserOpt kserPrefixed kserProd listBodyK listCodeK mkSessPrimTagCodePt
  mkSessQueryCodeAll navCodeK spqrChainAddEpochDomSer spqrChainKSer spqrDirKSer spqrEpochLinkKSer
  wrConstK wrConstSeqK)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessCapTagEntry (sessDomSer_len_eq'
  spqrChainAddEpochDomSer_len_eq)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaSessQueryCode_opCap dfChalQC_tight
  dfSessQueryCodeAll_opCap dfSessQueryCode_opCap f8ChalQC_tight35 f8SessQueryCodeAll_opCap
  f8SessQueryCode_opCap fsSessQueryCode_opCap mkSessQueryCodeAll_opCap mkSessQueryCodeOfChal_opCap
  prngSessQueryCode_opCap)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN
  preReSampAtomicSampCode sLayPtPhaseDesCode sessLiftExtCode)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (hop2ExtCode)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode spkPureRestQueryCode)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (serSumStepCode sessGameCodecCode
  smQDesCode smRArm0Code smRArm1Code smRArm2Code smRBodyCode smRSerCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (sessBasePtPrfQueryCodeTight
  sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (mkCapTagEntry)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap Red2StaticCap
  red1Len red2Len)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1RelocCap Red2RelocCap)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (red1HSites red1QSites
  red1RelocCap_relocTight_of_sites red2HSites red2QSites red2RelocCap_relocTight_of_sites
  relocTightPolicy)

/-! ## §1. Site-Count Bridges, `ExtNoQHM`, `QueryCodeQHLe`, & Generic Compiler Site Bounds -/

section CoreBridges

private theorem advQuerySitesAux_length_eq_countQuery {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : RAMProgram r₀), (advQuerySitesAux pc xs).length = countQuery xs
  | _, [] => rfl
  | pc, x :: rest => by
      have ih := advQuerySitesAux_length_eq_countQuery (pc + 1) rest
      cases x <;> simp only [advQuerySitesAux, countQuery, List.length_cons, ih]

private theorem advHaltSitesAux_length_eq_countHalt {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : RAMProgram r₀), (advHaltSitesAux pc xs).length = countHalt xs
  | _, [] => rfl
  | pc, x :: rest => by
      have ih := advHaltSitesAux_length_eq_countHalt (pc + 1) rest
      cases x <;> simp only [advHaltSitesAux, countHalt, List.length_cons, ih]

private theorem red1QSites_eq_countQuery (R : OracleRAMTransducer) :
    red1QSites R = countQuery R.initP + countQuery R.handleP + countQuery R.finishP := by
  dsimp only [red1QSites]; simp only [advQuerySitesAux_length_eq_countQuery]

private theorem red1HSites_eq_countHalt (R : OracleRAMTransducer) :
    red1HSites R = countHalt R.initP + countHalt R.handleP + countHalt R.finishP := by
  dsimp only [red1HSites]; simp only [advHaltSitesAux_length_eq_countHalt]

private theorem red2QSites_eq_countQuery (R : TwoStageRAMTransducer) :
    red2QSites R =
      countQuery R.initP + countQuery R.handlePreP + countQuery R.resumeP +
        countQuery R.handlePostP + countQuery R.chDoneP + countQuery R.finishP := by
  dsimp only [red2QSites]; simp only [advQuerySitesAux_length_eq_countQuery]

private theorem red2HSites_eq_countHalt (R : TwoStageRAMTransducer) :
    red2HSites R =
      countHalt R.initP + countHalt R.handlePreP + countHalt R.resumeP +
        countHalt R.handlePostP + countHalt R.chDoneP + countHalt R.finishP := by
  dsimp only [red2HSites]; simp only [advHaltSitesAux_length_eq_countHalt]

/-- `NoQHM` preservation for an arbitrary `ExtCode`. -/
structure ExtNoQHM {S : Sig} {O : Ops S} (E : ExtCode O) : Prop where
  findB : ∀ K gl ll gq lq, GenNoQHM gl → GenNoQHM gq → GenNoQHM (E.findB K gl ll gq lq)
  anyB : ∀ K gl ll gq lq, GenNoQHM gl → GenNoQHM gq → GenNoQHM (E.anyB K gl ll gq lq)
  mapB : ∀ K gl ll gf lf, GenNoQHM gl → GenNoQHM gf → GenNoQHM (E.mapB K gl ll gf lf)
  foldrB : ∀ K gl ll gz lz gf lf,
    GenNoQHM gl → GenNoQHM gz → GenNoQHM gf → GenNoQHM (E.foldrB K gl ll gz lz gf lf)
  op : ∀ o ga la, GenNoQHM ga → GenNoQHM (E.op o ga la)

/-- `NoQHM` for every sampler of a `SampCode`. -/
@[expose] def SampNoQHM {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sc : SampCode I) : Prop :=
  ∀ s, GenNoQHM (sc.gS s)

/-- Site-density property on a `QueryCode`: every query primitive emits `≤ 1` `.query`,
`countHalt ≤ countQuery`, `0` `.macro`, and every `.query`-emitting tag has `p.length + 6 ≥ L_min`. -/
@[expose] def QueryCodeQHLe {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (L_min : ℕ) (qc : QueryCode I) : Prop :=
  ∀ g offs dst o,
    let p := qc.gQ g offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6

theorem QueryCodeQHLe.mono {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {L₁ L₂ : ℕ} {qc : QueryCode I} (hLe : L₁ ≤ L₂) (h : QueryCodeQHLe L₂ qc) :
    QueryCodeQHLe L₁ qc := fun g offs dst o => by
  obtain ⟨h1, h2, h3, h4⟩ := h g offs dst o
  exact ⟨h1, h2, h3, (Nat.mul_le_mul_right _ hLe).trans h4⟩

private theorem noQHM_nil_iff {r : ℕ} : NoQHM ([] : RAMProgram r) ↔ True :=
  ⟨fun _ => trivial, fun _ => noQHM_nil⟩

private theorem noQHM_cons_iff {r : ℕ} {i : RAMInstr r} {p : RAMProgram r} :
    NoQHM (i :: p) ↔ isQHM i = false ∧ NoQHM p := by
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨hi, hp⟩ => noQHM_cons hi hp⟩
  cases i <;> simp_all [isQHM, countQuery, countHalt, countMacro, NoQHM]

private theorem noQHM_append_iff {r : ℕ} {p q : RAMProgram r} :
    NoQHM (p ++ q) ↔ NoQHM p ∧ NoQHM q :=
  ⟨fun ⟨h1, h2, h3⟩ => by
      rw [countQuery_append] at h1; rw [countHalt_append] at h2; rw [countMacro_append] at h3
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩,
   fun ⟨hp, hq⟩ => noQHM_append hp hq⟩

private theorem noQHM_iteCode_iff {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o : Nat} :
    NoQHM (iteCode cnd e t o) ↔ NoQHM e ∧ NoQHM t := by
  simp only [iteCode, noQHM_cons_iff, noQHM_append_iff, isQHM, true_and]

private theorem noQHM_whenNeZero_iff {r z : Fin numRegs} {body : List (RAMInstr numRegs)} {o : Nat} :
    NoQHM (whenNeZero r z body o) ↔ NoQHM body := by
  simp only [whenNeZero, noQHM_iteCode_iff, noQHM_nil_iff, and_true]

private theorem noQHM_loopCode_iff {cnd : RAMCond numRegs} {body : List (RAMInstr numRegs)} {o : Nat} :
    NoQHM (loopCode cnd body o) ↔ NoQHM body := by
  simp only [loopCode, noQHM_cons_iff, noQHM_append_iff, noQHM_nil_iff, isQHM, true_and, and_true]

private theorem noQHM_iteC (cnd : RAMCond numRegs) (o : Nat)
    {E T : Nat → List (RAMInstr numRegs)}
    (hE : ∀ o', NoQHM (E o')) (hT : ∀ o', NoQHM (T o')) : NoQHM (iteC cnd o E T) :=
  noQHM_cons rfl (noQHM_append (hE _) (noQHM_cons rfl (hT _)))

private theorem noQHM_loopC (cnd : RAMCond numRegs) (o : Nat)
    {B : Nat → List (RAMInstr numRegs)} (hB : ∀ o', NoQHM (B o')) : NoQHM (loopC cnd o B) :=
  noQHM_cons rfl (noQHM_append (hB _) (noQHM_of_all rfl))

private theorem noQHM_codeUn {ga : Gen} {la : Nat}
    {fin : Slots → Nat → Nat → List (RAMInstr numRegs)}
    (ha : GenNoQHM ga) (hf : ∀ offs dst o, NoQHM (fin offs dst o)) :
    GenNoQHM (codeUn ga la fin) := fun offs dst o =>
  noQHM_append (ha offs (dst + 1) o) (hf offs dst (o + la))

private theorem noQHM_codeIte {gc ga gb : Gen} {lc la lb : Nat}
    (hc : GenNoQHM gc) (ha : GenNoQHM ga) (hb : GenNoQHM gb) :
    GenNoQHM (codeIte gc ga gb lc la lb) := fun _ _ _ => by
  unfold codeIte; repeat' apply noQHM_append
  all_goals first | exact hc _ _ _ | exact ha _ _ _ | exact hb _ _ _ | exact noQHM_of_all rfl

private theorem noQHM_codeLet {gx gb : Gen} {lx lb : Nat}
    (hx : GenNoQHM gx) (hb : GenNoQHM gb) : GenNoQHM (codeLet gx gb lx lb) := fun _ _ _ =>
  noQHM_append (noQHM_append (hx _ _ _) (hb _ _ _)) (noQHM_of_all rfl)

private theorem noQHM_codeCaseOpt {ge gn gs : Gen} {le ln ls : Nat}
    (he : GenNoQHM ge) (hn : GenNoQHM gn) (hs : GenNoQHM gs) :
    GenNoQHM (codeCaseOpt ge gn gs le ln ls) := fun _ _ _ => by
  unfold codeCaseOpt; repeat' apply noQHM_append
  all_goals first | exact he _ _ _ | exact hn _ _ _ | exact hs _ _ _ | exact noQHM_of_all rfl

private theorem noQHM_codeCaseSum {ge gl gr : Gen} {le ll lr : Nat}
    (he : GenNoQHM ge) (hl : GenNoQHM gl) (hr : GenNoQHM gr) :
    GenNoQHM (codeCaseSum ge gl gr le ll lr) := fun _ _ _ => by
  unfold codeCaseSum; repeat' apply noQHM_append
  all_goals first | exact he _ _ _ | exact hl _ _ _ | exact hr _ _ _ | exact noQHM_of_all rfl

private theorem noQHM_codeFindB (K : Nat) {gl gq : Gen} {ll lq : Nat}
    (hl : GenNoQHM gl) (hq : GenNoQHM gq) : GenNoQHM (codeFindB K gl ll gq lq) := fun _ _ _ => by
  unfold codeFindB; repeat' apply noQHM_append
  all_goals first | exact hl _ _ _ | exact hq _ _ _ | exact noQHM_of_all rfl

private theorem noQHM_codeAnyB (K : Nat) {gl gq : Gen} {ll lq : Nat}
    (hl : GenNoQHM gl) (hq : GenNoQHM gq) : GenNoQHM (codeAnyB K gl ll gq lq) := fun offs dst o =>
  noQHM_append (noQHM_codeFindB K hl hq offs dst o) (noQHM_of_all rfl)

private theorem noQHM_codeMapB (K : Nat) {gl gf : Gen} {ll lf : Nat}
    (hl : GenNoQHM gl) (hf : GenNoQHM gf) : GenNoQHM (codeMapB K gl ll gf lf) := fun _ _ _ => by
  unfold codeMapB; repeat' apply noQHM_append
  all_goals first | exact hl _ _ _ | exact hf _ _ _ | exact noQHM_of_all rfl

private theorem noQHM_codeFoldrB (K : Nat) {gl gz gf : Gen} {ll lz lf : Nat}
    (hl : GenNoQHM gl) (hz : GenNoQHM gz) (hf : GenNoQHM gf) :
    GenNoQHM (codeFoldrB K gl ll gz lz gf lf) := fun _ _ _ => by
  unfold codeFoldrB; repeat' apply noQHM_append
  all_goals first | exact hl _ _ _ | exact hz _ _ _ | exact hf _ _ _ | exact noQHM_of_all rfl

private theorem extNoQHM_loopBase {S : Sig} (O : Ops S) : ExtNoQHM (loopBase O) where
  findB K _ _ _ _ hl hq := noQHM_codeFindB K hl hq
  anyB K _ _ _ _ hl hq := noQHM_codeAnyB K hl hq
  mapB K _ _ _ _ hl hf := noQHM_codeMapB K hl hf
  foldrB K _ _ _ _ _ _ hl hz hf := noQHM_codeFoldrB K hl hz hf
  op _ _ _ ha := ha

private theorem extNoQHM_inlineE {S : Sig} {O : Ops S} {t : InlineTbl O} (ht : InlineTblNoQHM t) :
    ExtNoQHM (inlineE t) where
  findB K _ _ _ _ hl hq := noQHM_codeFindB K hl hq
  anyB K _ _ _ _ hl hq := noQHM_codeAnyB K hl hq
  mapB K _ _ _ _ hl hf := noQHM_codeMapB K hl hf
  foldrB K _ _ _ _ _ _ hl hz hf := noQHM_codeFoldrB K hl hz hf
  op o ga la ha := by
    change GenNoQHM ((withInlineE (loopBase O) t).op o ga la)
    unfold withInlineE; dsimp only
    cases hto : t o with
    | some io => exact ht o io hto ga la ha
    | none => exact ha

private theorem extNoQHM_sumInl {S : Sig} {O₁ : Ops S} (O₂ : Ops S) {E₁ : ExtCode O₁}
    (h₁ : ExtNoQHM E₁) : ExtNoQHM (ExtCode.sumInl O₂ E₁) where
  findB := h₁.findB; anyB := h₁.anyB; mapB := h₁.mapB; foldrB := h₁.foldrB
  op o ga la ha := by
    cases o with | inl o₁ => exact h₁.op o₁ ga la ha | inr _ => exact fun _ _ _ => noQHM_nil

private theorem compileExpr_noQHM {S : Sig} {O : Ops S} (w : Nat) {E : ExtCode O} (hE : ExtNoQHM E) :
    ∀ {Γ : List (Ty S)} {u : Ty S} (e : Expr O Γ u), GenNoQHM (compileExpr w E e) := by
  intro _ _ e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact fun _ _ _ => noQHM_of_all rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      exact fun _ _ _ => noQHM_append (ih _ _ _) (noQHM_of_all rfl)
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
      exact fun _ _ _ => noQHM_append (noQHM_append (iha _ _ _) (ihb _ _ _)) (noQHM_of_all rfl)
  | tset _ _ _ iha ihb ihc =>
      exact fun _ _ _ =>
        noQHM_append (noQHM_append (noQHM_append (iha _ _ _) (ihb _ _ _)) (ihc _ _ _)) (noQHM_of_all rfl)
  | ite _ _ _ ihc iha ihb => exact noQHM_codeIte ihc iha ihb
  | letE _ _ ihx ihb => exact noQHM_codeLet ihx ihb
  | caseOpt _ _ _ ihe ihn ihs => exact noQHM_codeCaseOpt ihe ihn ihs
  | caseSum _ _ _ ihe ihl ihr => exact noQHM_codeCaseSum ihe ihl ihr
  | findB K _ _ ihl ihq => exact hE.findB K _ _ _ _ ihl ihq
  | anyB K _ _ ihl ihq => exact hE.anyB K _ _ _ _ ihl ihq
  | mapB K _ _ ihl ihf => exact hE.mapB K _ _ _ _ ihl ihf
  | foldrB K _ _ _ ihl ihz ihf => exact hE.foldrB K _ _ _ _ _ _ ihl ihz ihf
  | op o _ iha => exact hE.op o _ _ iha

private def GenCountsBnd (g : Gen) (qCap L_min : ℕ) : Prop :=
  ∀ offs dst o,
    let p := g offs dst o
    countQuery p ≤ qCap ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length

private theorem genBnd_of_noQHM {g : Gen} (h : GenNoQHM g) (L_min : ℕ) :
    GenCountsBnd g 0 L_min := fun offs dst o => by
  obtain ⟨h1, h2, h3⟩ := h offs dst o
  exact ⟨by omega, by omega, h3, by rw [h1, Nat.mul_zero]; exact Nat.zero_le _⟩

private theorem genBnd_append {r : ℕ} {p₁ p₂ : RAMProgram r} {q₁ q₂ L_min : ℕ}
    (hp₁ : countQuery p₁ ≤ q₁ ∧ countHalt p₁ ≤ countQuery p₁ ∧ countMacro p₁ = 0 ∧
      L_min * countQuery p₁ ≤ p₁.length)
    (hp₂ : countQuery p₂ ≤ q₂ ∧ countHalt p₂ ≤ countQuery p₂ ∧ countMacro p₂ = 0 ∧
      L_min * countQuery p₂ ≤ p₂.length) :
    countQuery (p₁ ++ p₂) ≤ q₁ + q₂ ∧ countHalt (p₁ ++ p₂) ≤ countQuery (p₁ ++ p₂) ∧
      countMacro (p₁ ++ p₂) = 0 ∧ L_min * countQuery (p₁ ++ p₂) ≤ (p₁ ++ p₂).length := by
  rw [countQuery_append, countHalt_append, countMacro_append, List.length_append, Nat.mul_add]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem genBnd_append_noQHM_right {r : ℕ} {p₁ p₂ : RAMProgram r} {q L_min : ℕ}
    (hp₁ : countQuery p₁ ≤ q ∧ countHalt p₁ ≤ countQuery p₁ ∧ countMacro p₁ = 0 ∧
      L_min * countQuery p₁ ≤ p₁.length) (hp₂ : NoQHM p₂) :
    countQuery (p₁ ++ p₂) ≤ q ∧ countHalt (p₁ ++ p₂) ≤ countQuery (p₁ ++ p₂) ∧
      countMacro (p₁ ++ p₂) = 0 ∧ L_min * countQuery (p₁ ++ p₂) ≤ (p₁ ++ p₂).length := by
  rw [countQuery_append, countHalt_append, countMacro_append, List.length_append,
    hp₂.1, hp₂.2.1, hp₂.2.2, Nat.add_zero, Nat.add_zero, Nat.add_zero]
  exact ⟨hp₁.1, hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2.trans (Nat.le_add_right _ _)⟩

private theorem genBnd_append_noQHM_left {r : ℕ} {p₁ p₂ : RAMProgram r} {q L_min : ℕ}
    (hp₁ : NoQHM p₁)
    (hp₂ : countQuery p₂ ≤ q ∧ countHalt p₂ ≤ countQuery p₂ ∧ countMacro p₂ = 0 ∧
      L_min * countQuery p₂ ≤ p₂.length) :
    countQuery (p₁ ++ p₂) ≤ q ∧ countHalt (p₁ ++ p₂) ≤ countQuery (p₁ ++ p₂) ∧
      countMacro (p₁ ++ p₂) = 0 ∧ L_min * countQuery (p₁ ++ p₂) ≤ (p₁ ++ p₂).length := by
  rw [countQuery_append, countHalt_append, countMacro_append, List.length_append,
    hp₁.1, hp₁.2.1, hp₁.2.2, Nat.zero_add, Nat.zero_add, Nat.zero_add]
  exact ⟨hp₂.1, hp₂.2.1, hp₂.2.2.1, hp₂.2.2.2.trans (Nat.le_add_left _ _)⟩

private theorem compileComp_counts_asm_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : Nat) {E : ExtCode O} (hE : ExtNoQHM E)
    {sc : SampCode I} (hsc : SampNoQHM sc) {qc : QueryCode I} {L_min : ℕ} (hqc : QueryCodeQHLe L_min qc) :
    ∀ {Γ : List (Ty S)} {u : Ty S} (cm : Comp O I Γ u) (offs : Slots) (dst o : Nat),
      let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
      let p := compileComp w E EC cm offs dst o
      countQuery p ≤ compQueries cm ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
        L_min * countQuery p ≤ p.length := by
  intro _ _ cm
  let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
  change GenCountsBnd (compileComp w E EC cm) (compQueries cm) L_min
  induction cm with
  | ret e => exact genBnd_of_noQHM (compileExpr_noQHM w hE e) L_min
  | bind _ _ ihc ihk =>
      exact fun _ _ _ => genBnd_append_noQHM_right (genBnd_append (ihc _ _ _) (ihk _ _ _)) (noQHM_of_all rfl)
  | ite b c d ihc ihd =>
      intro _ _ _; dsimp only [compileComp, codeIte, compQueries]; rw [Nat.add_comm]
      refine genBnd_append (genBnd_append_noQHM_right (genBnd_append_noQHM_left ?_ (ihd _ _ _))
        (noQHM_of_all rfl)) (ihc _ _ _)
      exact noQHM_append (noQHM_append (compileExpr_noQHM w hE b _ _ _) (noQHM_of_all rfl)) (noQHM_of_all rfl)
  | caseOpt e _ _ ihn ihs =>
      intro _ _ _; dsimp only [compileComp, codeCaseOpt, compQueries]
      refine genBnd_append_noQHM_right (genBnd_append (genBnd_append_noQHM_right
        (genBnd_append_noQHM_right (genBnd_append_noQHM_left ?_ (ihn _ _ _)) (noQHM_of_all rfl))
        (noQHM_of_all rfl)) (ihs _ _ _)) (noQHM_of_all rfl)
      exact noQHM_append (noQHM_append (compileExpr_noQHM w hE e _ _ _) (noQHM_of_all rfl)) (noQHM_of_all rfl)
  | caseSum e _ _ ihl ihr =>
      intro _ _ _; dsimp only [compileComp, codeCaseSum, compQueries]
      refine genBnd_append_noQHM_right (genBnd_append (genBnd_append_noQHM_right
        (genBnd_append_noQHM_right (genBnd_append_noQHM_right (genBnd_append_noQHM_left ?_ (ihl _ _ _))
          (noQHM_of_all rfl)) (noQHM_of_all rfl)) (noQHM_of_all rfl)) (ihr _ _ _)) (noQHM_of_all rfl)
      repeat' apply noQHM_append
      all_goals first | exact compileExpr_noQHM w hE e _ _ _ | exact noQHM_of_all rfl
  | sample s e =>
      intro _ _ _; dsimp only [compileComp, EC, asmExtCodeC, mkExtCodeC, codePrim, compQueries]
      obtain ⟨hq, hh, hm⟩ : NoQHM ((compileExpr w E e _ _ _ ++ sc.gS s _ _ _) ++ copyFin _ _) :=
        noQHM_append (noQHM_append (compileExpr_noQHM w hE e _ _ _) (hsc s _ _ _)) (noQHM_of_all rfl)
      exact ⟨by omega, by omega, hm, by rw [hq, Nat.mul_zero]; exact Nat.zero_le _⟩
  | query g e =>
      intro offs dst o; dsimp only [compileComp, EC, asmExtCodeC, mkExtCodeC, codePrim, compQueries]
      have he := compileExpr_noQHM w hE e offs (dst + 1) o
      have hq := hqc g ((dst + 1) :: offs) (dst + 2) (o + exprLen E e)
      have hc : NoQHM (copyFin (dst + 2) dst) := noQHM_of_all rfl
      have hcl : (copyFin (dst + 2) dst).length = 6 := copyFin_length _ _
      simp only [countQuery_append, countHalt_append, countMacro_append, List.length_append,
        he.1, he.2.1, he.2.2, hc.1, hc.2.1, hc.2.2, hcl, Nat.zero_add, Nat.add_zero]
      exact ⟨by omega, by omega, by omega, by omega⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      intro _ _ _
      dsimp only [compileComp, EC, asmExtCodeC, concreteCompMapCfmCode,
        codeIter, codeLoopM, codeMapM, compQueries]
      repeat' (first
        | apply genBnd_append_noQHM_right _ (noQHM_of_all rfl)
        | (apply genBnd_append_noQHM_left _ (ih _ _ _); repeat' apply noQHM_append
           all_goals first | exact compileExpr_noQHM w hE e _ _ _ | exact noQHM_of_all rfl))
  | consumeFirstM _ l _ mk ih =>
      intro _ _ _
      dsimp only [compileComp, EC, asmExtCodeC, concreteCompMapCfmCode, codeConsumeFirstM, compQueries]
      repeat' (first
        | apply genBnd_append_noQHM_right _ (noQHM_of_all rfl)
        | apply genBnd_append_noQHM_right _ (compileExpr_noQHM w hE mk _ _ _)
        | (apply genBnd_append_noQHM_left _ (ih _ _ _); repeat' apply noQHM_append
           all_goals first | exact compileExpr_noQHM w hE l _ _ _ | exact noQHM_of_all rfl))
  | foldM _ l z _ ih =>
      intro _ _ _; dsimp only [compileComp, EC, asmExtCodeC, codeFoldM, compQueries]
      repeat' (first
        | apply genBnd_append_noQHM_right _ (noQHM_of_all rfl)
        | (apply genBnd_append_noQHM_left _ (ih _ _ _); repeat' apply noQHM_append
           all_goals first | exact compileExpr_noQHM w hE l _ _ _
                           | exact compileExpr_noQHM w hE z _ _ _ | exact noQHM_of_all rfl))

private theorem compilePhase_counts_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : Nat) {E : ExtCode O} (hE : ExtNoQHM E)
    {sc : SampCode I} (hsc : SampNoQHM sc) {qc : QueryCode I} {L_min : ℕ} (hqc : QueryCodeQHLe L_min qc)
    {pc : PhaseCode} (hpc : PhaseCodeNoQHM pc) {Γ : List (Ty S)} {u : Ty S} (cm : Comp O I Γ u) :
    let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
    let p := compilePhase w E EC pc cm
    countQuery p ≤ compQueries cm ∧ countHalt p ≤ countQuery p + 1 ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length := by
  have hb := compileComp_counts_asm_gen w hE hsc hqc cm pc.offs pc.dst pc.pre.length
  dsimp only [compilePhase, phaseProg]
  simp only [countQuery_append, countHalt_append, countMacro_append, List.length_append,
    List.length_singleton, hpc.1.1, hpc.1.2.1, hpc.1.2.2, hpc.2.1, hpc.2.2.1, hpc.2.2.2,
    countQuery, countHalt, countMacro, Nat.zero_add, Nat.add_zero]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Length-ratio site bounds for any 1-stage `compileRedB` (zero AST inspection!). -/
theorem compileRedB_sites_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (B w : ℕ) {E : ExtCode O} (hE : ExtNoQHM E)
    {sc : SampCode I} (hsc : SampNoQHM sc) {qc : QueryCode I} {L_min : ℕ} (hqc : QueryCodeQHLe L_min qc)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (hI : PhaseCodeNoQHM rc.init) (hS : PhaseCodeNoQHM rc.step) (hF : PhaseCodeNoQHM rc.fin) :
    let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
    let Tr := compileRedB B w E EC R rc
    red1QSites Tr ≤ compQueries R.init + compQueries R.handle + compQueries R.finish ∧
    red1HSites Tr ≤ red1QSites Tr + 3 ∧ L_min * red1QSites Tr ≤ red1Len Tr := by
  have cI := compilePhase_counts_gen w hE hsc hqc hI R.init
  have cS := compilePhase_counts_gen w hE hsc hqc hS R.handle
  have cF := compilePhase_counts_gen w hE hsc hqc hF R.finish
  dsimp only; rw [red1QSites_eq_countQuery, red1HSites_eq_countHalt]
  dsimp only [compileRedB, mkTransducer, red1Len]
  refine ⟨by omega, by omega, ?_⟩; rw [Nat.mul_add, Nat.mul_add]; omega

/-- Length-ratio site bounds for any 2-stage `compileRed2B` (zero AST inspection!). -/
theorem compileRed2B_sites_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (B w : ℕ) {E : ExtCode O} (hE : ExtNoQHM E)
    {sc : SampCode I} (hsc : SampNoQHM sc) {qc : QueryCode I} {L_min : ℕ} (hqc : QueryCodeQHLe L_min qc)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (hI : PhaseCodeNoQHM rc.init) (hP : PhaseCodeNoQHM rc.pre) (hC : PhaseCodeNoQHM rc.cd)
    (hR : PhaseCodeNoQHM rc.res) (hO : PhaseCodeNoQHM rc.post) (hF : PhaseCodeNoQHM rc.fin) :
    let EC : ExtCodeC O I := asmExtCodeC sc qc concreteCompMapCfmCode
    let Tr := compileRed2B B w E EC R rc
    red2QSites Tr ≤
      compQueries R.init + compQueries R.handlePre + compQueries R.resume +
        compQueries R.handlePost + compQueries R.chDone + compQueries R.finish ∧
    red2HSites Tr ≤ red2QSites Tr + 6 ∧ L_min * red2QSites Tr ≤ red2Len Tr := by
  have c1 := compilePhase_counts_gen w hE hsc hqc hI R.init
  have c2 := compilePhase_counts_gen w hE hsc hqc hP R.handlePre
  have c3 := compilePhase_counts_gen w hE hsc hqc hR R.resume
  have c4 := compilePhase_counts_gen w hE hsc hqc hO R.handlePost
  have c5 := compilePhase_counts_gen w hE hsc hqc hC R.chDone
  have c6 := compilePhase_counts_gen w hE hsc hqc hF R.finish
  dsimp only; rw [red2QSites_eq_countQuery, red2HSites_eq_countHalt]
  dsimp only [compileRed2B, mkTwoStage, red2Len]
  refine ⟨by omega, by omega, ?_⟩; simp only [Nat.mul_add]; omega

/-- 1-line `Red1RelocCap relocTightPolicy` from `Red1StaticCap` + explicit `(qS, hS)`. -/
theorem red1RelocCap_relocTight_of_static_and_sites {capB capI b l qS hS : ℕ}
    {R : OracleRAMTransducer} (hSt : Red1StaticCap b l R)
    (hq : red1QSites R ≤ qS) (hh : red1HSites R ≤ hS)
    (hbCap : b ≤ capB) (hFit : b + 443 * l + 4929 * qS + 1409 * hS + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI R :=
  red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hq hh hbCap hFit

/-- 1-line `Red1RelocCap relocTightPolicy` from `Red1StaticCap` + length-ratio `L_min`. -/
theorem red1RelocCap_relocTight_of_static_and_lenRatio {capB capI b l L_min : ℕ}
    {R : OracleRAMTransducer} (hSt : Red1StaticCap b l R)
    (hLpos : 0 < L_min) (hRatio : L_min * red1QSites R ≤ red1Len R)
    (hHalt : red1HSites R ≤ red1QSites R + 3) (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * (l / L_min) + 1409 * (l / L_min + 3) + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI R := by
  have hq : red1QSites R ≤ l / L_min := by
    rw [Nat.le_div_iff_mul_le hLpos, Nat.mul_comm]; exact hRatio.trans hSt.2
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hq (hHalt.trans (by omega)) hbCap hFit

/-- 1-line `Red2RelocCap relocTightPolicy` from `Red2StaticCap` + length-ratio `L_min`. -/
theorem red2RelocCap_relocTight_of_static_and_lenRatio {capB capI b l L_min : ℕ}
    {R : TwoStageRAMTransducer} (hSt : Red2StaticCap b l R)
    (hLpos : 0 < L_min) (hRatio : L_min * red2QSites R ≤ red2Len R)
    (hHalt : red2HSites R ≤ red2QSites R + 6) (hbCap : b ≤ capB)
    (hFit : b + 443 * l + 4929 * (l / L_min) + 1409 * (l / L_min + 6) + 245036 ≤ capI) :
    Red2RelocCap relocTightPolicy capB capI R := by
  have hq : red2QSites R ≤ l / L_min := by
    rw [Nat.le_div_iff_mul_le hLpos, Nat.mul_comm]; exact hRatio.trans hSt.2
  exact red2RelocCap_relocTight_of_sites hSt.1 hSt.2 hq (hHalt.trans (by omega)) hbCap hFit

end CoreBridges

/-! ## §2. Polymorphic `InlineTblNoQHM` & `ExtNoQHM` for All Session `ExtCode`s -/

section SessionExtNoQHM

private theorem noQHM_storeWords : ∀ (ws : List Nat) (i : Nat), NoQHM (storeWords ws i)
  | [], _ => noQHM_nil
  | _ :: xs, i => noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl))
      (noQHM_storeWords xs (i + 1))

private theorem noQHM_litOp {S : Sig} {O : Ops S} (w : Nat) (bs : List Bool) (o : O.Op) :
    InlineOpNoQHM (litOp (O := O) w bs o) := fun _ la ha => by
  dsimp only [litOp]
  exact noQHM_codeUn (la := la) ha (fun _ _ _ => by
    unfold litFin
    exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_storeWords _ 0)) (noQHM_of_all rfl))

private theorem noQHM_blobEqTbl {S : Sig} {O : Ops S} (w : Nat)
    {enc : (b : S.Base) → S.den b → List Bool} (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) :
    InlineTblNoQHM (blobEqTbl w spec?) := by
  intro o io h; unfold blobEqTbl at h
  cases hs : spec? o with
  | none => rw [hs] at h; cases h
  | some sp =>
      rw [hs] at h; cases h; intro _ la ha; dsimp only [blobEqOp, codeBlobEq]
      exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)

local macro "noqhm_tbl_un" t:ident : tactic =>
  `(tactic| (
    intro o io h
    cases o <;> simp only [$t:ident, reduceCtorEq, Option.some.injEq] at h <;> subst h
    all_goals intro _ la ha
    all_goals exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)))

local macro "noqhm_tbl_lit" t:ident : tactic =>
  `(tactic| (
    intro o io h
    cases o <;> simp only [$t:ident, reduceCtorEq] at h
    all_goals split at h; cases h; exact noQHM_litOp _ _ _; cases h))

private theorem noQHM_ghostStateJoinFin (w dst oF : Nat) : NoQHM (ghostStateJoinFin w dst oF) := by
  simp only [ghostStateJoinFin, emitScCode, scSomeCode, emitRecvChainsCode, rcLoop, rcBody,
    noQHM_append_iff, noQHM_cons_iff, noQHM_nil_iff, isQHM, true_and, and_true]; repeat' constructor

private theorem noQHM_ghostStateSplitFin (w dst oF : Nat) : NoQHM (ghostStateSplitFin w dst oF) := by
  simp only [ghostStateSplitFin, readScStageCode, scSomeBuildCode, readRcsStageCode,
    readRcsTake5Code, Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit.rcLoop,
    rcBodyCode, readCkOptCode, readMksCode, mksLoop, mksBodyCode, skipRcTailCode, skipRcLoop,
    skipRcBodyCode, readPqStStageCode, readEpStageCode, readCEpsStageCode, cEpsLoop, cEpsBodyCode,
    noQHM_append_iff, noQHM_cons_iff, noQHM_nil_iff, isQHM, true_and, and_true]; repeat' constructor

private theorem noQHM_compMFTbl0 (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (compMFTbl0 ℓ Pt w) := by
  have hW : InlineTblNoQHM (atomicWordTbl ℓ Pt w) := by
    intro o io h
    cases o <;> simp only [atomicWordTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    all_goals intro _ _ ha _ _ _; dsimp only [copyOp, headOp, copyCode, headCode]
    all_goals exact noQHM_append (ha _ _ _) (noQHM_of_all rfl)
  have hS : InlineTblNoQHM (atomicScalarTbl ℓ Pt) := by
    intro o io h
    cases o <;> simp only [atomicScalarTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    all_goals intro _ _ ha _ _ _; dsimp only [wordBlobOp, copyOp, wordBlobCode, copyCode]
    all_goals exact noQHM_append (ha _ _ _) (noQHM_of_all rfl)
  have hSW : InlineTblNoQHM (atomicScalarWordTbl ℓ Pt w) := by
    intro o io h
    cases o <;> simp only [atomicScalarWordTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    all_goals intro _ la ha; dsimp only [swOp]
    all_goals exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
  have hCS : InlineTblNoQHM (atomicCheckShortCtTbl ℓ Pt) := by
    intro o io h; cases o <;> simp only [atomicCheckShortCtTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; intro _ la ha; dsimp only [swOp]
    exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
  have hXor : InlineTblNoQHM (atomicBvXorTbl ℓ Pt w) := by
    intro o io h; cases o <;> simp only [atomicBvXorTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; intro _ la ha; dsimp only [swOp]
    exact noQHM_codeUn (la := la) ha (fun _ _ _ => by unfold bvXorFin; split_ifs <;> exact noQHM_of_all rfl)
  exact ((noQHM_blobEqTbl w _).orElse (hW.orElse (hS.orElse (noQHM_blobEqTbl w _)))).orElse
    (hSW.orElse (hCS.orElse hXor))

private theorem noQHM_compLitAllTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (compLitAllTbl ℓ Pt w) := by
  have h1 : ∀ K, InlineTblNoQHM (atomicLitTbl ℓ Pt w K) := fun _ => by noqhm_tbl_lit atomicLitTbl
  have h2 : InlineTblNoQHM (atomicFixedLitTbl ℓ Pt w) := by noqhm_tbl_lit atomicFixedLitTbl
  have h3 : InlineTblNoQHM (atomicBv512LitTbl ℓ Pt w) := by noqhm_tbl_lit atomicBv512LitTbl
  exact (h1 _).orElse (h2.orElse h3)

private theorem noQHM_pkParse (w o : Nat) : NoQHM (pkParse w o) := by
  simp only [pkParse, pkLoop, pkBody, pkBodyCore, pkInBounds,
    noQHM_append_iff, noQHM_cons_iff, noQHM_iteCode_iff, noQHM_nil_iff, isQHM, true_and, and_true]
  repeat' constructor

private def NoQHM' {r : ℕ} (p : RAMProgram r) : Prop := NoQHM p
private theorem noQHM'_of_all {r : ℕ} {p : RAMProgram r} (h : p.all (fun i => !isQHM i) = true) :
    NoQHM' p := noQHM_of_all h
private theorem noQHM'_nil_iff {r : ℕ} : NoQHM' ([] : RAMProgram r) ↔ True := noQHM_nil_iff
private theorem noQHM'_cons_iff {r : ℕ} {i : RAMInstr r} {p : RAMProgram r} :
    NoQHM' (i :: p) ↔ isQHM i = false ∧ NoQHM' p := noQHM_cons_iff
private theorem noQHM'_append_iff {r : ℕ} {p q : RAMProgram r} :
    NoQHM' (p ++ q) ↔ NoQHM' p ∧ NoQHM' q := noQHM_append_iff
private theorem noQHM'_iteCode_iff {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {o : Nat} :
    NoQHM' (iteCode cnd e t o) ↔ NoQHM' e ∧ NoQHM' t := noQHM_iteCode_iff
private theorem noQHM'_whenNeZero_iff {r z : Fin numRegs} {body : List (RAMInstr numRegs)} {o : Nat} :
    NoQHM' (whenNeZero r z body o) ↔ NoQHM' body := noQHM_whenNeZero_iff

private theorem noQHM'_m64Code : NoQHM' m64Code := noQHM'_of_all rfl
private theorem noQHM'_varLenCode (o : Nat) : NoQHM' (varLenCode o) := noQHM'_of_all rfl
private theorem noQHM'_sext32Code : NoQHM' sext32Code := noQHM'_of_all rfl
private theorem noQHM'_loadU64 : NoQHM' loadU64 := noQHM'_of_all rfl

private theorem noQHM'_emitOptDir (tag : BitVec 8) (o : Nat) : NoQHM' (emitOptDir tag o) := by
  change NoQHM (emitOptDir tag o)
  simp only [emitOptDir, emitPrevField, emitPrevBody, emitPrevEntries, noQHM_append_iff,
    noQHM_cons_iff, noQHM_whenNeZero_iff, noQHM_nil_iff, isQHM, true_and, and_true]
  repeat' constructor

local macro "noqhm'_simp" : tactic =>
  `(tactic| (
    simp only [noQHM'_append_iff, noQHM'_cons_iff, noQHM'_iteCode_iff,
      noQHM'_whenNeZero_iff, noQHM'_nil_iff, isQHM, eq_self, true_and, and_true]
    repeat' (with_reducible apply And.intro)))

private theorem noQHM'_addU32Len (o : Nat) : NoQHM' (addU32Len o) := by
  dsimp only [addU32Len]; noqhm'_simp
  all_goals first | with_reducible exact noQHM'_varLenCode _ | (apply noQHM'_of_all; rfl)

private theorem noQHM'_addI32Len (o : Nat) : NoQHM' (addI32Len o) := by
  dsimp only [addI32Len]; noqhm'_simp
  all_goals
    first
    | with_reducible exact noQHM'_sext32Code
    | with_reducible exact noQHM'_varLenCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM'_addU64Len (o : Nat) : NoQHM' (addU64Len o) := by
  dsimp only [addU64Len]; noqhm'_simp
  all_goals
    first
    | with_reducible exact noQHM'_loadU64
    | with_reducible exact noQHM'_varLenCode _

private theorem noQHM'_addBytesLen (o : Nat) : NoQHM' (addBytesLen o) := by
  dsimp only [addBytesLen]; noqhm'_simp
  all_goals
    first
    | with_reducible exact noQHM'_m64Code
    | with_reducible exact noQHM'_varLenCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM'_addOptParamsLen (o : Nat) : NoQHM' (addOptParamsLen o) := by
  dsimp only [addOptParamsLen, paramsRawLen]; noqhm'_simp
  all_goals
    first
    | with_reducible exact noQHM'_addU32Len _
    | with_reducible exact noQHM'_m64Code
    | with_reducible exact noQHM'_varLenCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM'_linkRawLen (o : Nat) : NoQHM' (linkRawLen o) := by
  dsimp only [linkRawLen, addOptDirLen, dirRawLen, addPrevLen]; noqhm'_simp
  all_goals
    first
    | with_reducible exact noQHM'_addU32Len _
    | with_reducible exact noQHM'_addBytesLen _
    | with_reducible exact noQHM'_m64Code
    | with_reducible exact noQHM'_varLenCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM'_linksLenLoop (o : Nat) : NoQHM' (linksLenLoop o) := by
  dsimp only [linksLenLoop, linksLenWhile, linksLenBody, linksLenStepPost]; noqhm'_simp
  all_goals
    first
    | with_reducible exact noQHM'_linkRawLen _
    | with_reducible exact noQHM'_m64Code
    | with_reducible exact noQHM'_varLenCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM'_chRawLen (o : Nat) : NoQHM' (chRawLen o) := by
  unfold chRawLen
  have hL : ∀ p q : RAMProgram numRegs, NoQHM' p → NoQHM' q → NoQHM' (p ++ q) := fun _ _ => noQHM_append
  repeat'
    first
    | with_reducible apply hL
    | with_reducible exact noQHM'_addI32Len _
    | with_reducible exact noQHM'_addU64Len _
    | with_reducible exact noQHM'_linksLenLoop _
    | with_reducible exact noQHM'_addBytesLen _
    | with_reducible exact noQHM'_addOptParamsLen _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM'_emitLinksLoop (o : Nat) : NoQHM' (emitLinksLoop o) := by
  dsimp only [emitLinksLoop, emitLinksWhile, emitLinksBody, emitSubHdr]; noqhm'_simp
  all_goals
    first
    | with_reducible exact noQHM'_linkRawLen _
    | with_reducible exact noQHM'_emitOptDir _ _
    | with_reducible exact noQHM'_m64Code
    | (apply noQHM'_of_all; rfl)

private theorem noQHM_spqrJoinFin (w dst o : Nat) : NoQHM (spqrJoinFin w dst o) := by
  have hVn : ∀ o', NoQHM (segVn o') := fun o' => by
    simp only [segVn, vnRawLen, emitOptParams, noQHM_append_iff, noQHM_cons_iff,
      noQHM_whenNeZero_iff, noQHM_nil_iff, isQHM, and_true]; repeat' constructor
  have hCh : ∀ o', NoQHM (segCh o') := fun o' => by
    change NoQHM' (segCh o')
    dsimp only [segCh, emitSubHdr, emitI32Field, emitU64Field, emitBytesField, emitOptParams,
      paramsRawLen, emitU32Field]; noqhm'_simp
    all_goals
      first
      | with_reducible exact noQHM'_chRawLen _
      | with_reducible exact noQHM'_emitLinksLoop _
      | with_reducible exact noQHM'_addU32Len _
      | with_reducible exact noQHM'_m64Code
      | with_reducible exact noQHM'_sext32Code
      | with_reducible exact noQHM'_loadU64
      | (apply noQHM'_of_all; rfl)
  unfold spqrJoinFin
  exact noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_of_all rfl) (hVn _)) (hCh _))
    (noQHM_of_all rfl)) (noQHM_of_all rfl)

theorem noQHM_atomicSignalMsgParseTbl (ℓ : Nat) (Pt : Type) (w : Nat) :
    InlineTblNoQHM (atomicSignalMsgParseTbl ℓ Pt w) := by
  have hP : ∀ dst o, NoQHM (smParseBlock w dst o) := fun _ _ => by
    simp only [smParseBlock, smLoop, smBody, termArm, dispBlock, noQHM_append_iff, noQHM_cons_iff,
      noQHM_iteCode_iff, noQHM_nil_iff, isQHM, true_and, and_true]; repeat' constructor
  have hO : ∀ dst o, NoQHM (smOut w dst o) := fun _ _ => by
    simp only [smOut, smOutSome, noQHM_append_iff, noQHM_cons_iff, noQHM_iteCode_iff,
      noQHM_nil_iff, isQHM, true_and, and_true]; repeat' constructor
  intro o io h
  cases o <;> simp only [atomicSignalMsgParseTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ dst o =>
      noQHM_append (hP dst o) (noQHM_of_all rfl))
  · exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ dst o =>
      noQHM_append (hP dst o) (hO dst _))

private theorem noQHM_wrapPreKeyFin (w C dst o : Nat) : NoQHM (wrapPreKeyFin w C dst o) := by
  unfold wrapPreKeyFin nonEmptyPreKey
  refine noQHM_append (noQHM_of_all rfl) (noQHM_iteCode_iff.2 ⟨?_, noQHM_of_all rfl⟩)
  refine noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_append
    (noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl))
      (noQHM_of_all rfl)) ?_) ?_) (noQHM_of_all rfl)) (noQHM_of_all rfl)) (noQHM_of_all rfl))
      (noQHM_of_all rfl)) ?_) (noQHM_of_all rfl)
  · unfold segEk; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)
  · unfold segIk; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)
  · unfold segKemCt; exact noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)

private theorem noQHM_parsePreKeyFin (w dst oF : Nat) : NoQHM (parsePreKeyFin w dst oF) := by
  unfold parsePreKeyFin parsePreKeyOut parsePreKeySome
  refine noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_pkParse w _))
    (noQHM_append (noQHM_of_all rfl) (noQHM_iteCode_iff.2 ⟨noQHM_of_all rfl, ?_⟩))
  exact noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl)
    (noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl)
      (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)))))))

private theorem noQHM_partneredInnerFin (w dst oF : Nat) : NoQHM (partneredInnerFin w dst oF) := by
  unfold partneredInnerFin partSel partPrekey
  exact noQHM_append (noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_pkParse w _))
    (noQHM_append (noQHM_of_all rfl) (noQHM_iteCode_iff.2 ⟨noQHM_of_all rfl,
      noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)⟩)))
    (noQHM_of_all rfl)

private theorem noQHM_spqrParseBlock (w dst o : Nat) : NoQHM (spqrParseBlock w dst o) := by
  simp only [spqrParseBlock, spqrPrologue, proSetup, proPatchAll, proPatchRest, spqrLoop, spqrBody,
    spqrByteIte, spqrTermArm, termMergeIte, termKeyIte, termValIte, keyDisp, keyDispIte, valDisp,
    valDispIte, valLt400, valLt400Ite, enterRowSub, enterRowSubIte, spqrPostCheck, postTopIte,
    noQHM_append_iff, noQHM_loopCode_iff, noQHM_iteCode_iff, noQHM_nil_iff, true_and, and_true]
  repeat' constructor

private theorem noQHM'_emitV1UcCode (o : Nat) : NoQHM' (emitV1UcCode o) := by
  dsimp only [emitV1UcCode, emitUc5BytesLoop, emitUc5BytesBody, emitCSliceUncond]; noqhm'_simp
  all_goals (apply noQHM'_of_all; rfl)

private theorem noQHM'_emitV1EncDecCode (o : Nat) : NoQHM' (emitV1EncDecCode o) := by
  have hCR : ∀ o', NoQHM' (emitCRepSlices o') := fun _ => by
    dsimp only [emitCRepSlices, emitCRepLoop, emitCRepBody]; noqhm'_simp
    all_goals (apply noQHM'_of_all; rfl)
  dsimp only [emitV1EncDecCode, emitEncDecPhaseLoop, emitEncDecPhaseBody, emitPhaseScLoop,
    emitPhaseScBody, emitPhaseRepLoop, emitPhaseRepBody]; noqhm'_simp
  all_goals first | with_reducible exact hCR _ | (apply noQHM'_of_all; rfl)

private theorem noQHM_buildOptV1Code (w o : Nat) : NoQHM (buildOptV1Code w o) := by
  change NoQHM' (buildOptV1Code w o)
  dsimp only [buildOptV1Code, v1NonZeroArm, calcAuthAndUcLenCode, calcEncDecLenCode, calcChkLenCode]; noqhm'_simp
  all_goals first
    | with_reducible exact noQHM'_emitV1UcCode _
    | with_reducible exact noQHM'_emitV1EncDecCode _
    | (apply noQHM'_of_all; rfl)

private theorem noQHM_compMFTbl (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w : Nat) :
    InlineTblNoQHM (compMFTbl ℓ Pt w) := by
  have hFinVal : InlineTblNoQHM (atomicFinValTbl ℓ Pt w) := by
    intro o io h; cases o <;> simp only [atomicFinValTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; intro _ la ha; dsimp only [finValOp, codeFinVal]
    exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
  have hConv : InlineTblNoQHM (atomicConvTbl ℓ Pt w) := by
    intro o io h
    cases o <;> simp only [atomicConvTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    all_goals intro _ la ha; dsimp only [convOp, codeConv]
    all_goals exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
  have hBe : InlineTblNoQHM (atomicBeConvTbl ℓ Pt w) := by
    intro o io h; cases o <;> simp only [atomicBeConvTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; intro _ la ha; dsimp only [u32BeBytesOp, codeBeConv]
    exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
  have hKS : InlineTblNoQHM (atomicKeySerTbl ℓ Pt w) := by noqhm_tbl_un atomicKeySerTbl
  have hKD : InlineTblNoQHM (atomicKeyDeserTbl ℓ Pt w) := by noqhm_tbl_un atomicKeyDeserTbl
  have hSW : InlineTblNoQHM (atomicSplitWhisperTbl ℓ Pt w) := by noqhm_tbl_un atomicSplitWhisperTbl
  have hWW : InlineTblNoQHM (atomicWrapWhisperTbl ℓ Pt w) := by noqhm_tbl_un atomicWrapWhisperTbl
  have hSA : InlineTblNoQHM (atomicSpqrAssembleTbl ℓ Pt w) := by noqhm_tbl_un atomicSpqrAssembleTbl
  have hBy : InlineTblNoQHM (atomicBytesTbl ℓ Pt w) := by noqhm_tbl_un atomicBytesTbl
  have hBL : InlineTblNoQHM (atomicBytesLtTbl ℓ Pt w) := by noqhm_tbl_un atomicBytesLtTbl
  have hDc : InlineTblNoQHM (atomicDeconvTbl ℓ Pt w) := by noqhm_tbl_un atomicDeconvTbl
  have hVr : InlineTblNoQHM (atomicVarintTbl ℓ Pt w) := by noqhm_tbl_un atomicVarintTbl
  have hBA : InlineTblNoQHM (atomicBytesAppendTbl ℓ Pt w) := by noqhm_tbl_un atomicBytesAppendTbl
  have hPl : InlineTblNoQHM (atomicPlainTbl ℓ Pt w) := by
    intro o io h
    cases o <;> simp only [atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    all_goals intro _ la ha
    all_goals exact noQHM_codeUn (la := la) ha (fun _ _ _ => by
      first | exact noQHM_of_all rfl | (unfold btpFin; split_ifs <;> exact noQHM_of_all rfl))
  have hWC : InlineTblNoQHM (atomicWordConvExtraTbl ℓ Pt w) := by
    intro o io h; cases o <;> simp only [atomicWordConvExtraTbl, reduceCtorEq] at h
    · cases h; exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
    · cases h; exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
    · split at h; cases h; exact noQHM_litOp w _ _; cases h
  have hSP : InlineTblNoQHM (atomicSpqrPreambleTbl ℓ Pt w) := by
    intro o io h; cases o <;> simp only [atomicSpqrPreambleTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ _ _ => by
      simp only [spqrPreambleFin, spqrParseNonEmpty, spqrInnerIte, spqrValidTail, noQHM_append_iff,
        noQHM_cons_iff, isQHM]; repeat' constructor)
  have hWP : InlineTblNoQHM (atomicWrapPreKeyTbl ℓ Pt w) := by
    intro o io h; cases o <;> simp only [atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_wrapPreKeyFin w _ dst o)
  have hGS : InlineTblNoQHM (atomicGhostStateFullTbl ℓ Pt w) := by
    intro o io h
    cases o <;> simp only [atomicGhostStateFullTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    · intro ga la ha
      change GenNoQHM (codeUn ga la (fun _ dst oF => ghostStateSplitFin w dst oF))
      exact noQHM_codeUn (la := la) ha (fun _ dst oF => noQHM_ghostStateSplitFin w dst oF)
    · intro ga la ha
      change GenNoQHM (codeUn ga la (fun _ dst oF => ghostStateJoinFin w dst oF))
      exact noQHM_codeUn (la := la) ha (fun _ dst oF => noQHM_ghostStateJoinFin w dst oF)
  have hWI : InlineTblNoQHM (atomicWireInnerTbl ℓ Pt w) := by
    intro o io h; cases o <;> simp only [atomicWireInnerTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ _ _ => by
      unfold wireInnerFin
      exact noQHM_append (noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_pkParse w _))
        (noQHM_of_all rfl)) (noQHM_of_all rfl))
  have hPP : InlineTblNoQHM (atomicParsePreKeyTbl ℓ Pt w) := by
    intro o io h; cases o <;> simp only [atomicParsePreKeyTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_parsePreKeyFin w dst o)
  have hPI : InlineTblNoQHM (atomicPartneredInnerTbl ℓ Pt w) := by
    intro o io h; cases o <;> simp only [atomicPartneredInnerTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_partneredInnerFin w dst o)
  have hSJ : InlineTblNoQHM (atomicSpqrStateJoinTbl ℓ Pt w) := by
    intro o io h; cases o <;> simp only [atomicSpqrStateJoinTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ dst o => noQHM_spqrJoinFin w dst o)
  have hPK : InlineTblNoQHM (compPreKeyTbl ℓ Pt w) :=
    hWI.orElse (hPP.orElse (hPI.orElse (hSJ.orElse (noQHM_atomicSignalMsgParseTbl ℓ Pt w))))
  have hX : InlineTblNoQHM (compMFTblX ℓ Pt w) :=
    (hFinVal.orElse (hConv.orElse (hBe.orElse (hKS.orElse (hKD.orElse (hSW.orElse (hPl.orElse
      (hWW.orElse (hSA.orElse (hSP.orElse (hWP.orElse (hGS.orElse hPK)))))))))))).orElse
      (hBy.orElse (hBL.orElse (hDc.orElse (hVr.orElse (hWC.orElse hBA)))))
  exact ((noQHM_compMFTbl0 ℓ Pt w).orElse (noQHM_compLitAllTbl ℓ Pt w)).orElse hX

theorem noQHM_atomicSpqrStateSplitTbl (ℓ : Nat) (Pt : Type) (w : Nat) :
    InlineTblNoQHM (atomicSpqrStateSplitTbl ℓ Pt w) := by
  have hVn : ∀ o, NoQHM (buildOptVnCode w o) := fun o => by
    change NoQHM' (buildOptVnCode w o)
    dsimp only [buildOptVnCode]; noqhm'_simp; all_goals (apply noQHM'_of_all; rfl)
  have hCh : ∀ o, NoQHM (buildOptChCode w o) := fun _ => by
    simp only [buildOptChCode, linksOuterLoop, linksOuterBody, linkSideLoop, linkSideBody,
      buildOptDirCode, prevEntryLoop, prevEntryBody, noQHM_append_iff, noQHM_cons_iff,
      noQHM_iteCode_iff, noQHM_nil_iff, isQHM, true_and, and_true]; repeat' constructor
  intro o io h; cases o <;> simp only [atomicSpqrStateSplitTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact fun _ la ha => noQHM_codeUn (la := la) ha (fun _ dst o => by
    unfold spqrStateSplitFin spqrSplitOut spqrOutSome
    exact noQHM_append (noQHM_spqrParseBlock w dst o) (noQHM_append (noQHM_of_all rfl)
      (noQHM_iteCode_iff.2 ⟨noQHM_of_all rfl,
        noQHM_append (noQHM_append (noQHM_append (noQHM_append (noQHM_of_all rfl)
          (noQHM_buildOptV1Code w _)) (hVn _)) (hCh _)) (noQHM_of_all rfl)⟩)))

theorem extNoQHM_fsEMF0 (ℓ : Nat) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : Nat) : ExtNoQHM (fsEMF0 ℓ Pt C encT w) :=
  extNoQHM_sumInl _ (extNoQHM_inlineE (noQHM_compMFTbl ℓ Pt w))

theorem extNoQHM_fsEMF (ℓ : Nat) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : Nat) {sigTbl : InlineTbl (atomicPureOps ℓ Pt)}
    (hsig : InlineTblNoQHM sigTbl) : ExtNoQHM (fsEMF ℓ Pt C encT w sigTbl) :=
  extNoQHM_sumInl _ (extNoQHM_inlineE ((noQHM_compMFTbl ℓ Pt w).orElse hsig))

theorem extNoQHM_sessPureExtCode (ℓ : Nat) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : Nat) :
    ExtNoQHM (Fig8ExtCode.sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  extNoQHM_sumInl _ (extNoQHM_sumInl _ (extNoQHM_sumInl _ (extNoQHM_fsEMF0 ℓ Pt C encT w)))

theorem extNoQHM_spkSessPureExtCode (ℓ : Nat) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : Nat) :
    ExtNoQHM (SpkExtCode.sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) :=
  extNoQHM_sumInl _ (extNoQHM_sumInl _ (extNoQHM_sumInl _ (extNoQHM_sumInl _
    (extNoQHM_inlineE (noQHM_compMFTbl ℓ Pt w)))))

theorem extNoQHM_sessSpqrExtCode (ℓ : Nat) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : Nat)
    {extraTbl : InlineTbl (atomicPureOps ℓ Pt)} (hex : InlineTblNoQHM extraTbl) :
    ExtNoQHM (sessSpqrExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w extraTbl) :=
  extNoQHM_sumInl _ (extNoQHM_sumInl _ (extNoQHM_sumInl _ (extNoQHM_sumInl _
    (extNoQHM_inlineE ((noQHM_compMFTbl ℓ Pt w).orElse hex)))))

theorem extNoQHM_hop2ExtCode (ℓ : Nat) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (w : Nat) :
    ExtNoQHM (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have h0 := extNoQHM_sessSpqrExtCode ℓ Pt C K Dh encPt encT decT lam w
    (noQHM_atomicSpqrStateSplitTbl ℓ Pt w)
  refine ⟨h0.findB, h0.anyB, h0.mapB, h0.foldrB, fun o ga la ha => ?_⟩
  dsimp only [hop2ExtCode]; split_ifs
  · dsimp only [codeBlobEq]; exact noQHM_codeUn (la := la) ha (fun _ _ _ => noQHM_of_all rfl)
  · exact h0.op o ga la ha

end SessionExtNoQHM

/-! ## §3. `SampNoQHM` & `QueryCodeQHLe` for All Session Samplers and Query Codes -/

section SessionSampAndQueryCodes

private theorem noQHM_wordsBlk : ∀ cs, NoQHM (wordsBlk cs)
  | [] => noQHM_nil
  | _ :: cs => noQHM_append (noQHM_of_all rfl) (noQHM_wordsBlk cs)

private theorem noQHM_randBaseBlk (n : Nat) (caps : List Nat) (dst : Nat) :
    NoQHM (randBaseBlk n caps dst) :=
  noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_wordsBlk caps)) (noQHM_of_all rfl)

theorem sampNoQHM_atomicSampCodeR {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (w : Nat) (hw : 0 < w)
    (hI : I.smp = unifSamplersR _ (atomicBaseRand ℓ Pt w hw)) :
    SampNoQHM (atomicSampCodeR w hw hI) := by
  cases I; dsimp only at hI; subst hI; intro s _ _ _
  cases s with
  | bool => exact noQHM_of_all rfl
  | index k => cases k <;> exact noQHM_of_all rfl
  | base _ => exact noQHM_randBaseBlk _ _ _

theorem sampNoQHM_preReSampAtomicSampCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type}
    {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (hJ : J.smp = ReductionDsl.atomicBaseSamplers ℓ Pt) (w : Nat) (hw : 0 < w) :
    SampNoQHM (preReSampAtomicSampCode (J := J) hJ w hw) := by
  cases J; dsimp only at hJ; subst hJ; intro s _ _ _
  cases s with
  | bool => exact noQHM_of_all rfl
  | index k => cases k <;> exact noQHM_of_all rfl
  | base _ => exact noQHM_randBaseBlk _ _ _

theorem sampNoQHM_sessBaseSampCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (w : Nat) (hw0 : 0 < w) :
    SampNoQHM (sessBaseSampCode (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) w hw0) :=
  fun s offs dst o => sampNoQHM_atomicSampCodeR
    (I := Computational.Proofs.WordRAM.Compile.ReSamp.reSampI (Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (Fig8Compile.sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) w hw0 rfl s offs dst o

theorem sampNoQHM_fsAdvSampCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + W)} (w : Nat) (hw : 0 < w)
    (hJ : J.smp = unifSamplersR _ (atomicBaseRand ℓ Pt w hw)) :
    SampNoQHM (fsAdvSampCode ℓ Pt C encT W (J := J) w hw hJ) := by
  unfold fsAdvSampCode
  exact sampNoQHM_atomicSampCodeR (I := FsAssembly.fsPadIface ℓ Pt C encT W J) w hw hJ

theorem sampNoQHM_fsCoinSampCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : Nat) (hw : 0 < w) :
    SampNoQHM (fsCoinSampCode ℓ Pt C encT w hw) :=
  sampNoQHM_atomicSampCodeR w hw rfl

private theorem noQHM_navCode (π : List Bool) : NoQHM (navCode π) := by
  refine noQHM_cons rfl ?_; induction π with
  | nil => exact noQHM_nil
  | cons b _ ih => simp only [navSteps, List.flatMap_cons]; exact noQHM_append (by cases b <;> exact noQHM_of_all rfl) ih

private theorem noQHM_wrConst (lenR : Fin numRegs) (b : Bool) (o : Nat) : NoQHM (wrConst lenR b o) := by
  unfold wrConst; cases b <;> exact noQHM_of_all rfl

private theorem noQHM_wrConstSeq (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), NoQHM (wrConstSeq lenR bs o)
  | [], _ => noQHM_nil
  | b :: bs, o => noQHM_append (noQHM_wrConst lenR b o) (noQHM_wrConstSeq lenR bs (o + 12))

private theorem noQHM_sLayPtDesCode {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    NoQHM (sLayPtDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o) :=
  noQHM_nwCode _ (noQHM_ndes w (aEnc ℓ Pt) hw _ _) _ _ _ o

private theorem noQHM_sLayPtCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat),
      NoQHM ((sLayPtCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h).code o)
  | .unit, _, o | .bool, _, o | .base _, _, o => by
      dsimp only [sLayPtCap, NDesCap.ofNDesI]; exact noQHM_ndes w (aEnc ℓ Pt) hw _ _ o
  | .nat, _, _ => noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl)) (noQHM_of_all rfl)
  | .prod t u, h, _ => by
      dsimp only [sLayPtCap]; repeat' apply noQHM_append
      all_goals first | exact noQHM_sLayPtCap hw t h.1 _ | exact noQHM_sLayPtCap hw u h.2 _
                      | exact noQHM_of_all rfl
  | .opt t, h, _ =>
      noQHM_append (noQHM_of_all rfl) (noQHM_iteC _ _
        (fun _ => noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_sLayPtCap hw t h _) (noQHM_of_all rfl)))
        (fun _ => noQHM_of_all rfl))
  | .sum t u, h, _ =>
      noQHM_append (noQHM_of_all rfl) (noQHM_iteC _ _
        (fun _ => noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_sLayPtCap hw u h.2 _) (noQHM_of_all rfl)))
        (fun _ => noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_sLayPtCap hw t h.1 _) (noQHM_of_all rfl))))
  | .list t, h, _ =>
      noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_cons rfl
        (noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_sLayPtCap hw t h _)
          (noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl)
            (noQHM_cons rfl (noQHM_of_all rfl))))))))
  | .tbl _, h, _ => h.elim

private theorem noQHM_sLayPtDesCodeCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    NoQHM (sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) w hw capNat t h o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_sLayPtCap hw t h _) (noQHM_of_all rfl))

private theorem noQHM_sessFlatSer {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool),
      NSerNoQHM (Native.SessQuerySer.flatSer (w := w) h13 t ht π)
  | .base b, _, π => noQHM_nserBase h13 b π
  | .unit, _, π => noQHM_nserUnit π
  | .bool, _, π => noQHM_nserBool h13 π
  | .nat, _, π => noQHM_nserNat h13 π
  | .opt t, h, _ => noQHM_nserOpt h13 (noQHM_sessFlatSer h13 t h _)
  | .prod t u, h, _ => noQHM_nserProd h13 (noQHM_sessFlatSer h13 t (Bool.and_eq_true_iff.1 h).1 _)
      (noQHM_sessFlatSer h13 u (Bool.and_eq_true_iff.1 h).2 _)
  | .sum t u, h, _ => noQHM_nserSum h13 (noQHM_sessFlatSer h13 t (Bool.and_eq_true_iff.1 h).1 _)
      (noQHM_sessFlatSer h13 u (Bool.and_eq_true_iff.1 h).2 _)
  | .list _, h, _ | .tbl _, h, _ => Bool.noConfusion h

private theorem noQHM_wireOtccaChalSerCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : Nat) (g₀ : OTCCATag)
    (o : Nat) : NoQHM (wireOtccaChalSerCode ℓ Pt w g₀ o) := by
  have hCopy : ∀ k o', NoQHM (copyBitsFromBlob regQ k o') := fun k => by
    induction k with
    | zero => exact fun _ => noQHM_nil
    | succ k ih => exact fun _ => noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (ih _))
  have hStep : ∀ o', NoQHM (wireByte66Step regQ o') := fun _ =>
    noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_of_all rfl))
      (noQHM_append (noQHM_iteC _ _ (noQHM_wrConstSeq regQ _) (fun _ => noQHM_cons rfl (hCopy 8 _)))
        (noQHM_of_all rfl))
  unfold wireOtccaChalSerCode wireBytesVec66SerCode
  simp only [noQHM_append_iff]
  exact ⟨noQHM_of_all rfl, noQHM_wrConstSeq _ _ _,
    ⟨noQHM_navCode _, noQHM_of_all rfl, noQHM_loopC _ _ hStep⟩,
    by cases g₀ <;> exact noQHM_sessFlatSer regQ_ge13 _ rfl _ _, noQHM_of_all rfl⟩

private theorem noQHM_navCodeK (π : List Bool) : NoQHM (navCodeK π) := by
  refine noQHM_cons rfl ?_; induction π with
  | nil => exact noQHM_nil
  | cons b _ ih => simp only [List.flatMap_cons]; exact noQHM_append (by cases b <;> exact noQHM_of_all rfl) ih

private theorem noQHM_wrConstK (w : Nat) (lenR : Fin numRegs) (b : Bool) (o : Nat) :
    NoQHM (wrConstK w lenR b o) := by unfold wrConstK; cases b <;> exact noQHM_of_all rfl

private theorem noQHM_wrConstSeqK (w : Nat) (lenR : Fin numRegs) :
    ∀ (pre : List Bool) (o : Nat), NoQHM (wrConstSeqK w lenR pre o)
  | [], _ => noQHM_nil
  | b :: tl, o => noQHM_append (noQHM_wrConstK w lenR b o) (noQHM_wrConstSeqK w lenR tl (o + 20))

private theorem noQHM_kFlatSer {w : Nat} {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool) (o : Nat),
      NoQHM ((kFlatSer (w := w) (enc := enc) h13 t ht π).code o)
  | .base _, _, π, _ | .bool, _, π, _ | .nat, _, π, _ =>
      noQHM_append (noQHM_navCodeK π) (noQHM_cons rfl (noQHM_of_all rfl))
  | .unit, _, _, _ => noQHM_nil
  | .opt t, h, π, _ => noQHM_append (noQHM_navCodeK π) (noQHM_cons rfl (noQHM_iteC _ _
      (fun _ => noQHM_append (noQHM_wrConstK w lenR true _) (noQHM_kFlatSer h13 t h _ _))
      (fun _ => noQHM_wrConstK w lenR false _)))
  | .prod t u, h, _, _ => noQHM_append (noQHM_kFlatSer h13 t (Bool.and_eq_true_iff.mp h).1 _ _)
      (noQHM_kFlatSer h13 u (Bool.and_eq_true_iff.mp h).2 _ _)
  | .sum t u, h, π, _ => noQHM_append (noQHM_navCodeK π) (noQHM_cons rfl
      (noQHM_append (noQHM_of_all rfl) (noQHM_iteC _ _
        (fun _ => noQHM_append (noQHM_wrConstK w lenR true _) (noQHM_kFlatSer h13 u (Bool.and_eq_true_iff.mp h).2 _ _))
        (fun _ => noQHM_append (noQHM_wrConstK w lenR false _) (noQHM_kFlatSer h13 t (Bool.and_eq_true_iff.mp h).1 _ _)))))
  | .list _, h, _, _ | .tbl _, h, _, _ => nomatch h

private theorem noQHM_kserListGen {lvlIn lvlOut w : Nat} {S : Sig}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR sR sRem : Fin numRegs}
    (hlvl : lvlIn ≤ lvlOut) (h13 : 13 ≤ lenR.val)
    (hsR_keep hsRem_keep hs_ne hsR_disj hsRem_disj hOut)
    {t : Ty S} {E : KSerI lvlIn w enc lenR t [false]} (hE : ∀ o, NoQHM (E.code o))
    (π : List Bool) (o : Nat) :
    NoQHM ((kserListGen hlvl sR sRem h13 hsR_keep hsRem_keep hs_ne hsR_disj hsRem_disj hOut E π).code o) := by
  change NoQHM (listCodeK w lenR sR sRem E π o); unfold listCodeK listBodyK
  simp only [noQHM_append_iff]
  exact ⟨noQHM_navCodeK π, noQHM_of_all rfl,
    noQHM_loopC _ _ (fun _ => noQHM_append (noQHM_wrConstK w lenR true _)
      (noQHM_append (hE _) (noQHM_of_all rfl))),
    noQHM_wrConstK w lenR false _, noQHM_of_all rfl⟩

private theorem noQHM_spqrChainAddEpochDomSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (w : Nat) (pre : List Bool) :
    NSerNoQHM (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre) := fun o => by
  dsimp only [spqrChainAddEpochDomSer, KSerI.toNSerI, KSerI.liftLvl, kserPrefixed, kserProd,
    spqrChainKSer, spqrEpochLinkKSer, spqrDirKSer, kserListOuter, kserListInner, kserOpt]
  refine noQHM_append (noQHM_append (noQHM_wrConstSeqK w regQ _ o) (noQHM_append
    (noQHM_append (noQHM_kFlatSer regQ_ge13 _ _ _ _)
      (noQHM_append (noQHM_kFlatSer regQ_ge13 _ _ _ _)
        (noQHM_append ?_ (noQHM_kFlatSer regQ_ge13 _ _ _ _))))
    (noQHM_kFlatSer regQ_ge13 _ _ _ _))) (noQHM_of_all rfl)
  refine noQHM_kserListGen _ _ _ _ _ _ _ _ (fun _ => noQHM_append ?_ ?_) _ _
  all_goals
    refine noQHM_append (noQHM_navCodeK _) (noQHM_cons rfl (noQHM_iteC _ _ (fun _ => ?_)
      (fun _ => noQHM_wrConstK _ _ false _)))
    exact noQHM_append (noQHM_wrConstK _ _ true _) (noQHM_append (noQHM_kFlatSer regQ_ge13 _ _ _ _)
      (noQHM_append (noQHM_kFlatSer regQ_ge13 _ _ _ _) (noQHM_append
        (noQHM_kserListGen _ _ _ _ _ _ _ _ (fun _ => noQHM_kFlatSer regQ_ge13 _ _ _ _) _ _)
        (noQHM_kFlatSer regQ_ge13 _ _ _ _))))

private theorem codeQueryN_counts {serC guardC desC : Nat → List (RAMInstr numRegs)} (lS lG : Nat)
    (hS : ∀ o, NoQHM (serC o))
    (hG : ∀ o, countQuery (guardC o) = 0 ∧ countHalt (guardC o) = 1 ∧ countMacro (guardC o) = 0)
    (hD : ∀ o, NoQHM (desC o)) (offs : Slots) (dst o : Nat) :
    countQuery (codeQueryN serC guardC desC lS lG offs dst o) = 1 ∧
    countHalt (codeQueryN serC guardC desC lS lG offs dst o) = 1 ∧
    countMacro (codeQueryN serC guardC desC lS lG offs dst o) = 0 ∧
    (codeQueryN serC guardC desC lS lG offs dst o).length =
      (serC (o + 4)).length + (guardC (o + 4 + lS + 1)).length +
        (desC (o + 4 + lS + 1 + lG + 4)).length + 12 := by
  have h1 : NoQHM (qSeg1 (offs.headD 0)) := noQHM_of_all rfl
  have h2 := hS (o + 4); have h3 := hG (o + 4 + lS + 1)
  have h4 : NoQHM qSeg3N := noQHM_of_all rfl
  have h5 := hD (o + 4 + lS + 1 + lG + 4)
  have h6 : NoQHM (storeSlot regX regD dst) := noQHM_of_all rfl
  unfold codeQueryN
  simp only [countQuery_append, countHalt_append, countMacro_append, List.length_append,
    List.length_singleton, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2,
    h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2, h6.1, h6.2.1, h6.2.2, countQuery, countHalt, countMacro]
  have : (qSeg1 (offs.headD 0)).length = 4 := rfl
  have : qSeg3N.length = 4 := rfl
  have : (storeSlot regX regD dst).length = 3 := rfl
  exact ⟨trivial, trivial, trivial, by omega⟩

private theorem codeQueryN_qhLe {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG L_min : Nat}
    {offs : Slots} {dst o : Nat} (hS : ∀ o, NoQHM (serC o))
    (hG : ∀ o, countQuery (guardC o) = 0 ∧ countHalt (guardC o) = 1 ∧ countMacro (guardC o) = 0)
    (hD : ∀ o, NoQHM (desC o))
    (hLen : L_min ≤ (serC (o + 4)).length + (guardC (o + 4 + lS + 1)).length +
      (desC (o + 4 + lS + 1 + lG + 4)).length + 18) :
    let p := codeQueryN serC guardC desC lS lG offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  have hc := codeQueryN_counts lS lG hS hG hD offs dst o
  exact ⟨by omega, by omega, hc.2.2.1, by rw [hc.1, Nat.mul_one, hc.2.2.2]; omega⟩

private theorem codeQueryNPost_qhLe {serC guardC desC : Nat → List (RAMInstr numRegs)}
    {postGen : Gen} {lS lG lD L_min : Nat} {offs : Slots} {dst o : Nat}
    (hS : ∀ o, NoQHM (serC o))
    (hG : ∀ o, countQuery (guardC o) = 0 ∧ countHalt (guardC o) = 1 ∧ countMacro (guardC o) = 0)
    (hD : ∀ o, NoQHM (desC o)) (hP : GenNoQHM postGen)
    (hLen : L_min ≤ (serC (o + 4)).length + (guardC (o + 4 + lS + 1)).length +
      (desC (o + 4 + lS + 1 + lG + 4)).length + 18) :
    let p := codeQueryNPost serC guardC desC postGen lS lG lD offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  have hq := codeQueryN_counts lS lG hS hG hD offs (dst + 1) o
  have hp := hP [dst + 1] (dst + 2) (o + (lS + lG + lD + 12))
  have hc : NoQHM (copyFin (dst + 2) dst) := noQHM_of_all rfl
  unfold codeQueryNPost
  simp only [countQuery_append, countHalt_append, countMacro_append, List.length_append,
    hq.1, hq.2.1, hq.2.2.1, hp.1, hp.2.1, hp.2.2, hc.1, hc.2.1, hc.2.2, Nat.add_zero, Nat.mul_one]
  have hL : (codeQueryN serC guardC desC lS lG offs (dst + 1) o).length =
      (serC (o + 4)).length + (guardC (o + 4 + lS + 1)).length +
        (desC (o + 4 + lS + 1 + lG + 4)).length + 12 := hq.2.2.2
  have hCopy : (copyFin (dst + 2) dst).length = 6 := rfl
  exact ⟨by omega, by omega, trivial, by omega⟩

private theorem pqLenGuardBlk_counts (cap o : Nat) :
    countQuery (pqLenGuardBlk cap o) = 0 ∧ countHalt (pqLenGuardBlk cap o) = 1 ∧
      countMacro (pqLenGuardBlk cap o) = 0 := ⟨rfl, rfl, rfl⟩

private theorem encode_nat_len_ge_two (n : ℕ) : 2 ≤ (BitCodec.encode n).length := by
  change 2 ≤ (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length
  rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega

private theorem encode_nat_pos_len_ge_four {n : ℕ} (hn : 0 < n) : 4 ≤ (BitCodec.encode n).length := by
  cases n with
  | zero => omega
  | succ k =>
      change 4 ≤ (((natToBits (k + 1)).flatMap fun b => [true, b]) ++ [false, false]).length
      rw [natToBits, List.flatMap_cons, List.length_append, List.length_append]
      simp only [List.length_cons, List.length_nil]; omega

private theorem sessOpTagBits_len_ge (o : SessOp) :
    (match o with
      | .sym _ | .grp _ | .ptEnc => 6
      | .spqr _ | .ptDec | .samplePt => 8
      | .curve _ => 10) ≤ (sessOpTagBits o).length := by
  have hK : ∀ k : ℕ, (BitCodec.encode k).length =
      (((natToBits k).flatMap fun b => [true, b]) ++ [false, false]).length := fun _ => rfl
  rw [sessOpTagBits_eq]
  rcases o with o | o | o | _ | _ | o | _
  · by_cases hH : ∃ w, o = .hmacSha256Op w
    · rcases hH with ⟨w, rfl⟩
      change 6 ≤ (BitCodec.encode (0 : Nat) ++ (BitCodec.encode (0 : Nat) ++ BitCodec.encode (w : Nat))).length
      rw [List.length_append, List.length_append, hK 0]
      have h0 : (((natToBits 0).flatMap fun b => [true, b]) ++ [false, false]).length = 2 := by simp [natToBits]
      have := encode_nat_len_ge_two (w : Nat); omega
    · cases o with
      | hmacSha256Op w => exact absurd ⟨w, rfl⟩ hH
      | _ =>
          change 6 ≤ (BitCodec.encode (0 : Nat) ++ BitCodec.encode (symOpList.idxOf _ + 1)).length
          rw [List.length_append, hK 0]
          have h0 : (((natToBits 0).flatMap fun b => [true, b]) ++ [false, false]).length = 2 := by simp [natToBits]
          exact Nat.le_trans (by omega) (Nat.add_le_add (le_of_eq h0.symm) (encode_nat_pos_len_ge_four (Nat.succ_pos _)))
  · change 6 ≤ (BitCodec.encode (1 : Nat) ++ BitCodec.encode (grpOpList.idxOf o)).length
    rw [List.length_append, hK 1]; have := encode_nat_len_ge_two (grpOpList.idxOf o)
    have : (((natToBits 1).flatMap fun b => [true, b]) ++ [false, false]).length = 4 := by simp [natToBits]
    omega
  · change 8 ≤ (BitCodec.encode (2 : Nat) ++ BitCodec.encode (spqrOpList.idxOf o)).length
    rw [List.length_append, hK 2]; have := encode_nat_len_ge_two (spqrOpList.idxOf o)
    have : (((natToBits 2).flatMap fun b => [true, b]) ++ [false, false]).length = 6 := by simp [natToBits]
    omega
  · change 6 ≤ (BitCodec.encode (3 : Nat)).length; rw [hK 3]; simp [natToBits]
  · change 8 ≤ (BitCodec.encode (4 : Nat)).length; rw [hK 4]; simp [natToBits]
  · change 10 ≤ (BitCodec.encode (5 : Nat) ++ BitCodec.encode (curveOpList.idxOf o)).length
    rw [List.length_append, hK 5]; have := encode_nat_len_ge_two (curveOpList.idxOf o)
    have : (((natToBits 5).flatMap fun b => [true, b]) ++ [false, false]).length = 8 := by simp [natToBits]
    omega
  · change 8 ≤ (BitCodec.encode (6 : Nat)).length; rw [hK 6]; simp [natToBits]

private theorem noQHM_sessDomSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (pre : List Bool)
    (o : SessOp) (ho : sessOpFlat o = true) :
    NSerNoQHM (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre o ho) :=
  noQHM_nserPrefixed regQ_ge13 _ (noQHM_sessFlatSer regQ_ge13 _ _ _)

private theorem fsCovPrimCode_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw0 : 0 < w) (n : ℕ) (pre : List Bool)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true })
    (offs : Slots) (dst pc0 : Nat) :
    let p := (fsCovPrimCode ℓ Pt w hw0 n pre o).1 offs dst pc0
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      (176 + 12 * pre.length) * countQuery p ≤ p.length + 6 := by
  rcases o with ⟨_ | (⟨⟩ | symOp), ho⟩
  · exact nomatch ho
  · dsimp only [fsCovPrimCode]
    refine codeQueryN_qhLe (fun o' => noQHM_nwSerCode (noQHM_sessDomSer w pre .ptEnc rfl) regX o')
      (pqLenGuardBlk_counts _) (noQHM_sLayPtDesCode hw0 _ _) ?_
    have htag := sessOpTagBits_len_ge .ptEnc; dsimp only at htag
    rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length]
    erw [sessDomSer_len_eq' w pre .ptEnc rfl, sLayPtDesLen_eq hw0]; rw [List.length_append]
    dsimp only [sessDomTy, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen]; omega
  · dsimp only [fsCovPrimCode]
    refine codeQueryN_qhLe (fun o' => noQHM_nwSerCode (noQHM_sessDomSer w pre (.sym symOp) rfl) regX o')
      (pqLenGuardBlk_counts _) (noQHM_sLayPtDesCode hw0 _ _) ?_
    have htag := sessOpTagBits_len_ge (.sym symOp); dsimp only at htag
    rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length]
    erw [sessDomSer_len_eq' w pre (.sym symOp) rfl, sLayPtDesLen_eq hw0]; rw [List.length_append]
    cases symOp <;>
      (dsimp only [sessDomTy, ReductionDsl.AtomicSymOp.dom, ReductionDsl.AtomicSymOp.cod,
        sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, ReductionDsl.BV256, ReductionDsl.BV128,
        ReductionDsl.B, ReductionDsl.U8, ReductionDsl.U32, ReductionDsl.PK, ReductionDsl.IdKey,
        ReductionDsl.PlainT, ReductionDsl.derivedMsgKeysT, ReductionDsl.signalHdrT]; omega)

private theorem prefixedFlat_codeQueryN_qhLe {ℓ w cap L_min : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw : 0 < w) {pre : List Bool} {t u : Ty (atomicSig ℓ Pt)} (ht : tyFlat t = true) (hu : u.NoTbl)
    {lS : ℕ} (hLen : L_min ≤ (5 + (12 * pre.length + flatSerLen t []) + 5) + 5 +
      (8 + sLayPtPlainLen u + 1) + 18) (offs : Slots) (dst o : Nat) :
    let S0 := prefixedFlatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pre t ht
    let p := codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCode (ℓ := ℓ) (Pt := Pt) w hw u hu) lS 5 offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  refine codeQueryN_qhLe
    (fun o' => noQHM_nwSerCode (noQHM_nserPrefixed regQ_ge13 _ (noQHM_sessFlatSer regQ_ge13 _ _ _)) regX o')
    (pqLenGuardBlk_counts cap) (noQHM_sLayPtDesCode hw u hu) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length]
  erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq hw]; exact hLen

private theorem prefixedFlat_codeQueryNCap_qhLe {ℓ w cap capNat L_min : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] (hw : 0 < w) {pre : List Bool} {t u : Ty (atomicSig ℓ Pt)} (ht : tyFlat t = true)
    (hu : u.NoTbl) {lS : ℕ}
    (hLen : L_min ≤ (5 + (12 * pre.length + flatSerLen t []) + 5) + 5 +
      (8 + sLayPtCapLen u + 1) + 18) (offs : Slots) (dst o : Nat) :
    let S0 := prefixedFlatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pre t ht
    let p := codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) w hw capNat u hu) lS 5 offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  refine codeQueryN_qhLe
    (fun o' => noQHM_nwSerCode (noQHM_nserPrefixed regQ_ge13 _ (noQHM_sessFlatSer regQ_ge13 _ _ _)) regX o')
    (pqLenGuardBlk_counts cap) (noQHM_sLayPtDesCodeCap hw u hu) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCodeCap_length]
  erw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq hw]; exact hLen

private theorem prefixedFlat_codeQueryNPostCap_qhLe {ℓ w cap capNat L_min : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hw : 0 < w) {pre : List Bool} {t u : Ty (atomicSig ℓ Pt)}
    (ht : tyFlat t = true) (hu : u.NoTbl) {O : Ops (atomicSig ℓ Pt)} {E : ExtCode O}
    (hE : ExtNoQHM E) {Γ : List (Ty (atomicSig ℓ Pt))} {v : Ty (atomicSig ℓ Pt)}
    (postE : Expr O Γ v) {lS lD : ℕ}
    (hLen : L_min ≤ (5 + (12 * pre.length + flatSerLen t []) + 5) + 5 +
      (8 + sLayPtCapLen u + 1) + 18) (offs : Slots) (dst o : Nat) :
    let S0 := prefixedFlatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 pre t ht
    let p := codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk cap)
      (sLayPtDesCodeCap (ℓ := ℓ) (Pt := Pt) w hw capNat u hu) (compileExpr w E postE)
      lS 5 lD offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  refine codeQueryNPost_qhLe
    (fun o' => noQHM_nwSerCode (noQHM_nserPrefixed regQ_ge13 _ (noQHM_sessFlatSer regQ_ge13 _ _ _)) regX o')
    (pqLenGuardBlk_counts cap) (noQHM_sLayPtDesCodeCap hw u hu) (compileExpr_noQHM w hE postE) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCodeCap_length]
  erw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq hw]; exact hLen

/-- `fsaeadPubQC` satisfies `QueryCodeQHLe 141`. -/
theorem fsaeadPubQC_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n q : ℕ) :
    QueryCodeQHLe 141 (fsaeadPubQC ℓ Pt C encT w hw n q) := by
  intro g offs dst o; rcases g with (o₁ | (s | g₀)) | _
  · have h := fsCovPrimCode_qhLe (ℓ := ℓ) (Pt := Pt) hw n [false] o₁ offs dst o
    exact ⟨h.1, h.2.1, h.2.2.1, (Nat.mul_le_mul_right _ (by decide : 141 ≤ 176 + 12 * 1)).trans h.2.2.2⟩
  · exact nomatch s.2
  · cases g₀ <;> (
      dsimp only [fsaeadPubQC, fsaeadPubChalSer]
      exact prefixedFlat_codeQueryNCap_qhLe hw _ _ (by
        dsimp only [fsaeadChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o)
  · exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [fsaeadPubQC]⟩

/-- `slotOtccaQC` satisfies `QueryCodeQHLe 171`. -/
theorem slotOtccaQC_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCodeQHLe 171 (slotOtccaQC ℓ Pt C encT w hw n) := by
  intro g offs dst o; rcases g with (o₁ | (s | g₀)) | _
  · have h := fsCovPrimCode_qhLe (ℓ := ℓ) (Pt := Pt) hw n [false] o₁ offs dst o
    exact ⟨h.1, h.2.1, h.2.2.1, (Nat.mul_le_mul_right _ (by decide : 171 ≤ 176 + 12 * 1)).trans h.2.2.2⟩
  · exact nomatch s.2
  · cases g₀ <;> (
      dsimp only [slotOtccaQC, slotOtccaChalSer]
      exact prefixedFlat_codeQueryN_qhLe hw _ _ (by
        dsimp only [otccaChalPrefix, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o)
  · exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [slotOtccaQC]⟩

/-- `saltPrfQC` satisfies `QueryCodeQHLe 148`. -/
theorem saltPrfQC_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCodeQHLe 148 (saltPrfQC ℓ Pt C encT w hw n) := by
  intro g offs dst o; rcases g with (o₁ | (s | g₀)) | _
  · have h := fsCovPrimCode_qhLe (ℓ := ℓ) (Pt := Pt) hw n [false] o₁ offs dst o
    exact ⟨h.1, h.2.1, h.2.2.1, (Nat.mul_le_mul_right _ (by decide : 148 ≤ 176 + 12 * 1)).trans h.2.2.2⟩
  · exact nomatch s.2
  · cases g₀; dsimp only [saltPrfQC, saltPrfChalSer]
    exact prefixedFlat_codeQueryN_qhLe hw _ _ (by
      dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o
  · exact ⟨Nat.zero_le _, le_rfl, rfl, by simp only [saltPrfQC, countQuery, Nat.mul_zero, Nat.zero_le]⟩

/-- `wireOtccaQC` satisfies `QueryCodeQHLe 188`. -/
theorem wireOtccaQC_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCodeQHLe 188 (wireOtccaQC ℓ Pt C encT w hw n) := by
  intro g offs dst o; rcases g with (o₁ | (s | g₀)) | _
  · have h := fsCovPrimCode_qhLe (ℓ := ℓ) (Pt := Pt) hw n [false] o₁ offs dst o
    exact ⟨h.1, h.2.1, h.2.2.1, (Nat.mul_le_mul_right _ (by decide : 188 ≤ 176 + 12 * 1)).trans h.2.2.2⟩
  · exact nomatch s.2
  · dsimp only [wireOtccaQC]
    refine codeQueryN_qhLe (noQHM_wireOtccaChalSerCode ℓ Pt w g₀) (pqLenGuardBlk_counts _)
      (noQHM_sLayPtDesCode hw _ _) ?_
    cases g₀ <;> (
      rw [wireOtccaChalSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length]
      dsimp only [wireOtccaChalSerLen]; omega)
  · exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [wireOtccaQC]⟩

/-- `fsCoinQC` satisfies `QueryCodeQHLe 176`. -/
theorem fsCoinQC_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw : 0 < w) (n : ℕ) :
    QueryCodeQHLe 176 (fsCoinQC ℓ Pt C encT w hw n) := by
  intro g offs dst o; rcases g with (o₁ | (s | g₀)) | _
  · exact fsCovPrimCode_qhLe (ℓ := ℓ) (Pt := Pt) hw n [] o₁ offs dst o
  · exact nomatch s.2
  · exact nomatch g₀
  · exact ⟨Nat.zero_le _, le_rfl, rfl, by simp only [fsCoinQC, countQuery, Nat.mul_zero, Nat.zero_le]⟩

/-- `spkPureRestQueryCode` satisfies `QueryCodeQHLe 116`. -/
theorem spkPureRestQueryCode_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (cap : ℕ) :
    QueryCodeQHLe 116 (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap) := by
  intro g offs dst o; rcases g with ((_ | _ | ⟨⟩) | _)
  · exact ⟨Nat.zero_le _, le_rfl, rfl, by simp only [spkPureRestQueryCode, countQuery, Nat.mul_zero, Nat.zero_le]⟩
  · exact ⟨Nat.zero_le _, le_rfl, rfl, by simp only [spkPureRestQueryCode, countQuery, Nat.mul_zero, Nat.zero_le]⟩
  · dsimp only [spkPureRestQueryCode, extractPtPrfChalSer]
    exact prefixedFlat_codeQueryN_qhLe hw0 _ _ (by
      dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, List.length]; omega)
      offs dst o
  · exact ⟨Nat.zero_le _, le_rfl, rfl, by simp only [spkPureRestQueryCode, countQuery, Nat.mul_zero, Nat.zero_le]⟩

private theorem mkCapTagEntry_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιT : Type} {T : OracleSpec ιT} [BitCodec T.Domain]
    {J : Iface (atomicSig ℓ Pt) (unifSpec + T)} {B : WireBij T J} (hw0 : 0 < w)
    {g : J.Tag} {cap : ℕ} {S0 : NSerI w (aEnc ℓ Pt) regQ (J.dom g) []}
    (hS0 : NSerNoQHM S0) {hcod : (J.cod g).NoTbl} {L_min : ℕ}
    (hLen : L_min ≤ (5 + S0.len + 5) + 5 + (8 + sLayPtPlainLen (J.cod g) + 1) + 12 + 6)
    (offs : Slots) (dst o : Nat) :
    let p := (mkCapTagEntry B w hw0 cap S0 hcod).1 offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  dsimp only [mkCapTagEntry]
  refine codeQueryN_qhLe (fun o' => noQHM_nwSerCode hS0 regX o') (pqLenGuardBlk_counts cap)
    (noQHM_sLayPtDesCode hw0 _ hcod) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length, sLayPtDesLen_eq hw0]; omega

private theorem sessOp_mkCap_len_ge {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (pre : List Bool) (o : SessOp) (ho : sessOpFlat o = true) (t : Ty (atomicSig ℓ Pt)) :
    114 + 12 * pre.length ≤
      (5 + (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre o ho).len + 5) + 5 +
        (8 + sLayPtPlainLen t + 1) + 12 + 6 := by
  rw [sessDomSer_len_eq' w pre o ho, List.length_append]
  have htag := sessOpTagBits_len_ge o
  rcases o with _ | _ | _ | _ | _ | _ | _ <;> dsimp only at htag <;> omega

local macro "sess_prim_qhLe_tac" fn:ident "," lem:ident "," wv:ident "," hw:ident ","
    pre:term "," hL:term "," oS:ident "," hO:ident "," g0:ident ","
    of:ident "," ds:ident "," oo:ident "," spqrAlt:tactic "," chalAlt:tactic : tactic =>
  `(tactic| (
    intro g $of:ident $ds:ident $oo:ident
    rcases g with ⟨((((_ | (⟨⟩ | oSym)) | oGrp) | (⟨⟩ | oCur)) | $oS:ident), h⟩ |
      (⟨_ | _ | (_ | _ | _ | _), h⟩ | $g0:ident)
    · exact nomatch h
    · dsimp only [$fn:ident]
      exact $lem $hw (noQHM_sessDomSer $wv $pre .ptEnc rfl) ($hL (sessOp_mkCap_len_ge $pre .ptEnc rfl _)) $of $ds $oo
    · dsimp only [$fn:ident]
      exact $lem $hw (noQHM_sessDomSer $wv $pre (.sym oSym) rfl) ($hL (sessOp_mkCap_len_ge $pre (.sym oSym) rfl _)) $of $ds $oo
    · dsimp only [$fn:ident]
      exact $lem $hw (noQHM_sessDomSer $wv $pre (.grp oGrp) rfl) ($hL (sessOp_mkCap_len_ge $pre (.grp oGrp) rfl _)) $of $ds $oo
    · dsimp only [$fn:ident]
      exact $lem $hw (noQHM_sessDomSer $wv $pre .ptDec rfl) ($hL (sessOp_mkCap_len_ge $pre .ptDec rfl _)) $of $ds $oo
    · cases oCur <;> (
        dsimp only [$fn:ident]
        exact $lem $hw (noQHM_sessDomSer $wv $pre (.curve _) rfl) ($hL (sessOp_mkCap_len_ge $pre (.curve _) rfl _)) $of $ds $oo)
    · dsimp only [$fn:ident]
      split_ifs with $hO:ident
      · exact $lem $hw (noQHM_sessDomSer $wv $pre (.spqr $oS) $hO) ($hL (sessOp_mkCap_len_ge $pre (.spqr $oS) $hO _)) $of $ds $oo
      · $spqrAlt:tactic
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · dsimp only [$fn:ident]
      exact $lem $hw (noQHM_sessDomSer $wv $pre .samplePt rfl) ($hL (sessOp_mkCap_len_ge $pre .samplePt rfl _)) $of $ds $oo
    · $chalAlt:tactic))

/-- `sessCoinBaseQueryCodeTight` satisfies `QueryCodeQHLe 114`. -/
theorem sessCoinBaseQueryCodeTight_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryCodeQHLe 114 (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) := by
  sess_prim_qhLe_tac sessCoinBaseQueryCodeTight, mkCapTagEntry_qhLe, w, hw0, [], id, oSpqr, ho, g₀, offs, dst, o,
    (cases oSpqr <;> try exact absurd rfl ho
     refine mkCapTagEntry_qhLe hw0 (noQHM_spqrChainAddEpochDomSer w []) ?_ offs dst o
     rw [spqrChainAddEpochDomSer_len_eq]; omega),
    (exact nomatch g₀)

/-- `sessBasePtPrfQueryCodeTight` satisfies `QueryCodeQHLe 116`. -/
theorem sessBasePtPrfQueryCodeTight_qhLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryCodeQHLe 116 (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) := by
  have h116 : 116 ≤ 114 + 12 * ([false] : List Bool).length := by decide
  sess_prim_qhLe_tac sessBasePtPrfQueryCodeTight, mkCapTagEntry_qhLe, w, hw0, [false], h116.trans, oSpqr, ho, g₀, offs, dst, o,
    (cases oSpqr <;> try exact absurd rfl ho
     refine mkCapTagEntry_qhLe hw0 (noQHM_spqrChainAddEpochDomSer w [false]) ?_ offs dst o
     rw [spqrChainAddEpochDomSer_len_eq]; omega),
    (cases g₀; dsimp only [sessBasePtPrfQueryCodeTight]
     refine mkCapTagEntry_qhLe hw0 (noQHM_nserPrefixed regQ_ge13 _ (noQHM_sessFlatSer regQ_ge13 _ _ _)) ?_ offs dst o
     dsimp only [extractPtPrfChalSer]; erw [prefixedFlatSer_len_eq]
     dsimp only [LiftCompileSessPt.sessPtIface, LiftCompileSessPt.sessBaseIface, withOpQ,
       ReductionDsl.extractPtPrfBaseIface, Sum.elim, sLayPtPlainLen, aSortDesLen, flatSerLen,
       navLen, navStepsLen, List.length]; omega)

private theorem mkSessPrimTagCode_qhLe {ℓ w cap L_min : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I} (hw0 : 0 < w)
    {g : (Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    {S0 : NSerI w (aEnc ℓ Pt) regQ ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) []}
    (hS0 : NSerNoQHM S0) {hcod : ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl}
    (hLen : L_min ≤ (5 + S0.len + 5) + 5 +
      (8 + sLayPtPlainLen ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) + 1) + 12 + 6)
    (offs : Slots) (dst o : Nat) :
    let p := (mkSessPrimTagCode hI w hw0 cap S0 hcod).1 offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  dsimp only [mkSessPrimTagCode]
  refine codeQueryN_qhLe (fun o' => noQHM_nwSerCode hS0 regX o') (pqLenGuardBlk_counts cap)
    (noQHM_sLayPtDesCode hw0 _ hcod) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length, sLayPtDesLen_eq hw0]; exact hLen

private theorem mkSessPrimTagCodePt_qhLe {ℓ w cap L_min : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I} (hw0 : 0 < w)
    {g : (Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    {S0 : NSerI w (aEnc ℓ Pt) regQ ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) []}
    (hS0 : NSerNoQHM S0) {hcod : ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl}
    (hLen : L_min ≤ (5 + S0.len + 5) + 5 +
      (8 + sLayPtPlainLen ((Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) + 1) + 12 + 6)
    (offs : Slots) (dst o : Nat) :
    let p := (mkSessPrimTagCodePt hI w hw0 cap S0 hcod).1 offs dst o
    countQuery p ≤ 1 ∧ countHalt p ≤ countQuery p ∧ countMacro p = 0 ∧
      L_min * countQuery p ≤ p.length + 6 := by
  dsimp only [mkSessPrimTagCodePt]
  refine codeQueryN_qhLe (fun o' => noQHM_nwSerCode hS0 regX o') (pqLenGuardBlk_counts cap)
    (noQHM_sLayPtDesCode hw0 _ hcod) ?_
  rw [nwSerCode_length, pqLenGuardBlk_length, sLayPtDesCode_length, sLayPtDesLen_eq hw0]; exact hLen

private theorem mkSessQueryCodeOfChal_opCap_qhLe {ℓ w L_min : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (hL : L_min ≤ 126) {chalQC : QueryCode I}
    (hChal : QueryCodeQHLe L_min chalQC) :
    QueryCodeQHLe L_min (mkSessQueryCodeOfChal_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capOp chalQC) := by
  dsimp only [mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap]
  sess_prim_qhLe_tac mkSessQueryCodeOfChal, mkSessPrimTagCode_qhLe, w, hw0, [false], hL.trans, oSpqr, ho, g₀, offs, dst, o,
    (exact ⟨Nat.zero_le _, le_rfl, rfl, by simp [countQuery]⟩),
    (exact hChal g₀ offs dst o)

private theorem mkSessQueryCodeAll_opCap_qhLe {ℓ w L_min : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (hL : L_min ≤ 126) {chalQC : QueryCode I}
    (hChal : QueryCodeQHLe L_min chalQC) :
    QueryCodeQHLe L_min (mkSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI w hw0 capOp chalQC) := by
  dsimp only [mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap]
  sess_prim_qhLe_tac mkSessQueryCodeAll, mkSessPrimTagCodePt_qhLe, w, hw0, [false], hL.trans, oSpqr, ho, g₀, offs, dst, o,
    (cases oSpqr <;> try exact absurd rfl ho
     refine mkSessPrimTagCodePt_qhLe hw0 (noQHM_spqrChainAddEpochDomSer w [false]) ?_ offs dst o
     rw [spqrChainAddEpochDomSer_len_eq]; omega),
    (exact hChal g₀ offs dst o)

private theorem f8ChalQC_tight35_qhLe (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : ReductionDsl.SMTag → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat) := fun g₀ offs dst o => by
  dsimp only [f8ChalQC_tight35, f8ChalQC_tight]
  cases g₀ with
  | cr =>
      dsimp only [Fig8ChallCodecs.f8ChalQC_at, fig8SmChalSer]
      exact prefixedFlat_codeQueryNPostCap_qhLe hw0 _ _ (extNoQHM_loopBase _) _ (by
        dsimp only [fig8SmChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o
  | tr | ch | dl | ij =>
      dsimp only [Fig8ChallCodecs.f8ChalQC_at, fig8SmChalSer]
      exact prefixedFlat_codeQueryNCap_qhLe hw0 _ _ (by
        dsimp only [fig8SmChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o

private theorem dfChalQC_tight_qhLe (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : ReductionDsl.SMTagDF → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat) := fun g₀ offs dst o => by
  dsimp only [dfChalQC_tight]
  cases g₀ with
  | cr =>
      dsimp only [dfChalQC_at, fig8SmDFChalSer]
      exact prefixedFlat_codeQueryNPostCap_qhLe hw0 _ _ (extNoQHM_loopBase _) _ (by
        dsimp only [fig8SmDFChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o
  | tr | ch | dl | ij | df =>
      dsimp only [dfChalQC_at, fig8SmDFChalSer]
      exact prefixedFlat_codeQueryNCap_qhLe hw0 _ _ (by
        dsimp only [fig8SmDFChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o

theorem ckaSessQueryCode_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capChal : ℕ) :
    QueryCodeQHLe 110 (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capChal) :=
  mkSessQueryCodeOfChal_opCap_qhLe _ hw0 capOp (by decide) fun g₀ offs dst o => by
    dsimp only [mkNativeChalQueryCode]; cases g₀ <;> (
      dsimp only [ckaChalSer]
      exact prefixedFlat_codeQueryN_qhLe hw0 _ _ (by
        dsimp only [ckaChalPrefix, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o)

theorem prngSessQueryCode_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capChal : ℕ) :
    QueryCodeQHLe 110 (prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capChal) :=
  mkSessQueryCodeOfChal_opCap_qhLe _ hw0 capOp (by decide) fun g₀ offs dst o => by
    dsimp only [mkNativeChalQueryCode]; cases g₀ <;> (
      dsimp only [prngChalSer]
      exact prefixedFlat_codeQueryN_qhLe hw0 _ _ (by
        dsimp only [prngChalPrefix, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o)

theorem fsSessQueryCode_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : ReductionDsl.FSAEADTag → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat) :=
  mkSessQueryCodeOfChal_opCap_qhLe _ hw0 capOp (by decide) fun g₀ offs dst o => by
    dsimp only [fsChalQC_tight, Fig8ChallCodecs.fsChalQC_at, Fig8ChallCodecs.mkNativeChalQueryCodeCap_at]
    cases g₀ <;> (
      dsimp only [fsaeadHeaderChalSer]
      exact prefixedFlat_codeQueryNCap_qhLe hw0 _ _ (by
        dsimp only [fsaeadChalPrefix, sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]; omega) offs dst o)

theorem f8SessQueryCode_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : ReductionDsl.SMTag → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (f8SessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat) :=
  mkSessQueryCodeOfChal_opCap_qhLe _ hw0 capOp (by decide) (f8ChalQC_tight35_qhLe ℓ w Pt hw0 capTag capNat)

theorem dfSessQueryCode_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : ReductionDsl.SMTagDF → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat) :=
  mkSessQueryCodeOfChal_opCap_qhLe _ hw0 capOp (by decide) (dfChalQC_tight_qhLe ℓ w Pt hw0 capTag capNat)

theorem f8SessQueryCodeAll_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : ReductionDsl.SMTag → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (f8SessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat) :=
  mkSessQueryCodeAll_opCap_qhLe _ hw0 capOp (by decide) (f8ChalQC_tight35_qhLe ℓ w Pt hw0 capTag capNat)

theorem dfSessQueryCodeAll_opCap_qhLe {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : ReductionDsl.SMTagDF → ℕ) (capNat : ℕ) :
    QueryCodeQHLe 110 (dfSessQueryCodeAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 capOp capTag capNat) :=
  mkSessQueryCodeAll_opCap_qhLe _ hw0 capOp (by decide) (dfChalQC_tight_qhLe ℓ w Pt hw0 capTag capNat)

end SessionSampAndQueryCodes

/-! ## §4. `CodecCodeNoQHM` & `PhaseCodeNoQHM` for All Session Phase Codecs -/

section SessionPhaseCodecsNoQHM

/-- Both `des` and `ser` blocks of a `CodecCode` are `NoQHM` for every type and offset. -/
@[expose] def CodecCodeNoQHM {S : Sig} (cc : CodecCode S) : Prop :=
  (∀ t o, NoQHM (cc.des t o)) ∧ (∀ t o, NoQHM (cc.ser t o))

theorem noQHM_initPCN {S : Sig} {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB HB dst room xMax lB : Nat) (Xt At : Ty S) :
    PhaseCodeNoQHM (initPCN cc FB HB dst room xMax lB Xt At) :=
  ⟨noQHM_append (noQHM_of_all rfl) (noQHM_append (hcc.1 Xt 1) (noQHM_of_all rfl)),
   noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (hcc.2 At _))⟩

theorem noQHM_handlePCN {S : Sig} {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB dst room xMax lB : Nat) (Qt Rt : Ty S) :
    PhaseCodeNoQHM (handlePCN cc FB dst room xMax lB Qt Rt) :=
  ⟨noQHM_append (hcc.1 Qt 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (hcc.2 Rt _))⟩

theorem noQHM_finishPCN {S : Sig} {cc : CodecCode S} (hcc : CodecCodeNoQHM cc)
    (FB dst room xMax lB : Nat) (Bt Ot : Ty S) :
    PhaseCodeNoQHM (finishPCN cc FB dst room xMax lB Bt Ot) :=
  ⟨noQHM_append (hcc.1 Bt 0) (noQHM_of_all rfl),
   noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (hcc.2 Ot _))⟩

theorem codecCodeNoQHM_flatPtCodecCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : ℕ) (hw0 : 0 < w) (tD tS : ℕ) :
    CodecCodeNoQHM (flatPtCodecCode ℓ Pt w hw0 tD tS) :=
  ⟨fun t o => by
    dsimp only [flatPtCodecCode]; split_ifs with h
    · exact noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_sLayPtDesCode hw0 t _ _))
    · exact noQHM_nil,
   fun t o => by
    dsimp only [flatPtCodecCode]; split_ifs with h
    · exact noQHM_nwSerCode (noQHM_sessFlatSer _ t h []) regX o
    · exact noQHM_nil⟩

theorem codecCodeNoQHM_sessGameCodecCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (FB w : ℕ) (hw0 : 0 < w) (tD tS : ℕ) :
    CodecCodeNoQHM (sessGameCodecCode ℓ Pt FB w hw0 tD tS) := by
  have hFlat := codecCodeNoQHM_flatPtCodecCode ℓ Pt w hw0 tD tS
  have hSum : ∀ {a b : Nat → List (RAMInstr numRegs)},
      (∀ o, NoQHM (a o)) → (∀ o, NoQHM (b o)) → ∀ o, NoQHM (serSumStepCode a b o) :=
    fun hA hB _ => noQHM_append (noQHM_of_all rfl)
      (noQHM_iteC _ _ (fun _ => noQHM_append (noQHM_of_all rfl) (hB _)) hA)
  refine ⟨fun t o => ?_, fun t o => ?_⟩
  · cases t with
    | sum _ _ =>
        dsimp only [sessGameCodecCode, smQDesCode]; simp only [noQHM_append_iff]
        exact ⟨noQHM_of_all rfl, noQHM_of_all rfl, noQHM_sLayPtDesCode hw0 _ _ _, noQHM_of_all rfl⟩
    | _ => dsimp only [sessGameCodecCode]; exact hFlat.1 _ o
  · cases t with
    | prod _ _ =>
        dsimp only [sessGameCodecCode, smRSerCode, smRBodyCode]
        have hA : ∀ o', NoQHM (smRArm0Code ℓ Pt w o') := fun _ =>
          noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _)
        have hB : ∀ o', NoQHM (smRArm1Code ℓ Pt w o') := fun _ =>
          noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _)
        have hC : ∀ o', NoQHM (smRArm2Code ℓ Pt w o') := fun _ =>
          noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _)
        exact noQHM_append (noQHM_of_all rfl) (hSum hA (hSum hA (hSum hB (hSum hB hC))) _)
    | _ => dsimp only [sessGameCodecCode]; exact hFlat.2 _ o

private theorem noQHM_f8PhaseDesCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    NoQHM (Fig8PhaseCodecs.phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_sLayPtDesCode hw t h _))

private theorem noQHM_rdLeftTag : ∀ (d o : ℕ), NoQHM (rdLeftTag d o)
  | 0, _ => noQHM_of_all rfl
  | d + 1, _ => noQHM_append (noQHM_of_all rfl)
      (noQHM_iteC _ _ (fun _ => noQHM_of_all rfl) (fun _ => noQHM_rdLeftTag d _))

private theorem noQHM_heapSumIdx : ∀ (K o : ℕ), NoQHM (heapSumIdx K o)
  | 0, _ => noQHM_of_all rfl
  | K + 1, _ => noQHM_cons rfl (noQHM_iteC _ _
      (fun _ => noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_heapSumIdx K _) (noQHM_of_all rfl)))
      (fun _ => noQHM_of_all rfl))

theorem codecCodeNoQHM_dynSessPhaseCodecCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (FB tD tS : Nat) :
    CodecCodeNoQHM (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw FB tD tS) := by
  have hRd := noQHM_rdLeftTag
  have hHS := noQHM_heapSumIdx
  have hBase : CodecCodeNoQHM (sessPhaseCodecCode ℓ Pt w hw FB tD tS) := by
    refine ⟨fun t o => ?_, fun t o => ?_⟩
    · cases t with
      | unit =>
          dsimp only [sessPhaseCodecCode, unitPhaseDesCode]
          exact noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_sLayPtDesCode hw .unit trivial _))
      | bool =>
          dsimp only [sessPhaseCodecCode, boolPhaseDesCode]
          exact noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_sLayPtDesCode hw .bool trivial _))
      | sum _ _ =>
          dsimp only [sessPhaseCodecCode, smQTPhaseDesCode, leftTagPhaseDesCode, ndesLeftTagCode]
          simp only [noQHM_append_iff]
          exact ⟨noQHM_of_all rfl, noQHM_of_all rfl, noQHM_of_all rfl, ⟨hRd _ _, noQHM_ntag w (aEnc ℓ Pt) hw _ _ _⟩, noQHM_of_all rfl⟩
      | _ => exact noQHM_nil
    · cases t with
      | unit => exact noQHM_nwSerCode (noQHM_sessFlatSer _ .unit rfl []) regX o
      | bool => exact noQHM_nwSerCode (noQHM_sessFlatSer _ .bool rfl []) regX o
      | prod _ _ =>
          dsimp only [sessPhaseCodecCode, smRTSerCode]
          refine noQHM_append (noQHM_append (noQHM_of_all rfl) (noQHM_append (hHS 4 _) (noQHM_of_all rfl)))
            (noQHM_iteC _ _ (fun _ => noQHM_iteC _ _
              (fun _ => noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _))
              (fun _ => noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _)))
              (fun _ => noQHM_append (noQHM_of_all rfl) (noQHM_nwSerCode (noQHM_sessFlatSer _ _ rfl []) regX _)))
      | _ => exact noQHM_nil
  refine ⟨fun t o => ?_, hBase.2⟩
  dsimp only [dynSessPhaseCodecCode]; split_ifs
  · exact noQHM_f8PhaseDesCode w hw _ _ o
  · exact hBase.1 t o

private theorem noQHM_tserOpt {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : TSerI w enc lenR t (π ++ [false])} (hA : ∀ o, NoQHM (A.code o)) (o : Nat) :
    NoQHM ((tserOpt h13 A).code o) :=
  noQHM_append (noQHM_navCode π)
    (noQHM_iteC _ _ (fun _ => noQHM_append (noQHM_wrConst lenR true _) (hA _))
      (fun _ => noQHM_wrConst lenR false _))

private theorem noQHM_tserUntaggedSum {S : Sig} {w : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {t u : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) {A : TSerI w enc lenR t (π ++ [true])} {B : TSerI w enc lenR u (π ++ [true])}
    (hA : ∀ o, NoQHM (A.code o)) (hB : ∀ o, NoQHM (B.code o)) (o : Nat) :
    NoQHM ((tserUntaggedSum h13 A B).code o) :=
  noQHM_append (noQHM_navCode π) (noQHM_cons rfl (noQHM_iteC _ _ hB hA))

private theorem noQHM_nwTSerCode {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {S0 : TSerI w enc lenR t []}
    (hS : ∀ o, NoQHM (S0.code o)) (src : Fin numRegs) (o : Nat) : NoQHM (nwTSerCode S0 src o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (hS _) (noQHM_of_all rfl))

private theorem noQHM_fsRecvStTSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool)
    (o : Nat) : NoQHM ((fsRecvStTSer (ℓ := ℓ) (Pt := Pt) w π).code o) := by
  dsimp only [fsRecvStTSer, tserProd, tserList, tserListStep]; simp only [noQHM_append_iff]
  exact ⟨noQHM_sessFlatSer regQ_ge13 _ _ _ _, noQHM_sessFlatSer regQ_ge13 _ _ _ _,
    noQHM_navCode _, noQHM_of_all rfl,
    noQHM_loopC _ _ (fun _ => noQHM_append (noQHM_wrConst regQ true _)
      (noQHM_append (noQHM_sessFlatSer regQ_ge13 _ _ _ _) (noQHM_of_all rfl))),
    noQHM_wrConst regQ false _⟩

private theorem noQHM_fsCrOptTSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool)
    (o : Nat) : NoQHM ((fsCrOptTSer (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  noQHM_tserOpt regQ_ge13 (fun _ => noQHM_append (noQHM_sessFlatSer regQ_ge13 _ _ _ _) (noQHM_fsRecvStTSer w _ _)) o

private theorem noQHM_fsPhaseDesCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : Nat) :
    NoQHM (FsPhaseCodec.phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw t h o) :=
  noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_sLayPtDesCode hw t h _))

private theorem noQHM_fsPhaseDesAssoc6Code {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (Q0 Q1 Q2 Q3 Q4 Q5 : Ty (atomicSig ℓ Pt))
    (h : (FsPhaseCodec.sumL6 Q0 Q1 Q2 Q3 Q4 Q5).NoTbl) (o : Nat) :
    NoQHM (FsPhaseCodec.phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw Q0 Q1 Q2 Q3 Q4 Q5 h o) := by
  dsimp only [FsPhaseCodec.phaseDesAssoc6Code]; simp only [noQHM_append_iff]
  exact ⟨noQHM_of_all rfl, noQHM_of_all rfl, noQHM_sLayPtDesCode hw _ h _, noQHM_of_all rfl⟩

private theorem noQHM_ofFlatNSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) (o : Nat) :
    NoQHM ((ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w t ht π)).code o) :=
  noQHM_sessFlatSer regQ_ge13 t ht π o

private theorem codecCodeNoQHM_dynOneStageGameCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) {qDes : Nat → List (RAMInstr numRegs)} {qDesLen : Nat}
    (hqD : ∀ o, (qDes o).length = qDesLen) (hNoQ : ∀ o, NoQHM (qDes o))
    (rSer : TSerI w (aEnc ℓ Pt) regQ (ReductionDsl.slotOtccaCodec ℓ Pt).R [] ⊕
      TSerI w (aEnc ℓ Pt) regQ (ReductionDsl.fsaeadPubCodec ℓ Pt).R [])
    (hrSer : match rSer with | .inl S => ∀ o, NoQHM (S.code o) | .inr S => ∀ o, NoQHM (S.code o))
    (tD tS : Nat) :
    CodecCodeNoQHM (dynOneStageGameCodecCode (ℓ := ℓ) (Pt := Pt) w hw qDes qDesLen hqD rSer tD tS) :=
  ⟨fun t o => by
    dsimp only [dynOneStageGameCodecCode]; split
    · exact noQHM_fsPhaseDesCode w hw .unit trivial o
    · exact noQHM_fsPhaseDesCode w hw .bool trivial o
    · exact noQHM_fsPhaseDesCode w hw _ _ o
    · exact hNoQ o,
   fun t o => by
    dsimp only [dynOneStageGameCodecCode]; split
    · exact noQHM_nwTSerCode (noQHM_ofFlatNSer w .unit rfl []) regX o
    · exact noQHM_nwTSerCode (noQHM_ofFlatNSer w .bool rfl []) regX o
    · rcases rSer with _ | _ <;> exact noQHM_nwTSerCode hrSer regX o⟩

theorem codecCodeNoQHM_dynFsPubCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w)
    (n q : ℕ) : CodecCodeNoQHM (dynFsPubCC ℓ Pt w hw n q) :=
  codecCodeNoQHM_dynOneStageGameCodecCode w hw (phaseDesAssoc6Code_length w hw _ _ _ _ _ _ _)
    (noQHM_fsPhaseDesAssoc6Code w hw _ _ _ _ _ _ _) (.inr (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []))
    (fun o => noQHM_tserUntaggedSum regQ_ge13 (noQHM_ofFlatNSer w _ rfl _)
      (noQHM_tserUntaggedSum regQ_ge13 (noQHM_ofFlatNSer w _ rfl _)
        (noQHM_tserUntaggedSum regQ_ge13 (noQHM_fsCrOptTSer w _) (noQHM_ofFlatNSer w _ rfl _))) o)
    _ _

theorem codecCodeNoQHM_dynFsSlotCC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w)
    (n q : ℕ) : CodecCodeNoQHM (dynFsSlotCC ℓ Pt w hw n q) :=
  codecCodeNoQHM_dynOneStageGameCodecCode w hw (phaseDesCode_length w hw _ _)
    (noQHM_fsPhaseDesCode w hw _ _) (.inl (slotRTSer (ℓ := ℓ) (Pt := Pt) w))
    (fun o => noQHM_tserUntaggedSum regQ_ge13 (noQHM_ofFlatNSer w _ rfl _)
      (noQHM_ofFlatNSer w _ rfl _) o) _ _

theorem noQHM_fsRatchet2StageRC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl) (w : ℕ) (hw : 0 < w) (n q : ℕ)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I (FsPubG Pt ℓ)
      (ReductionDsl.fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool) :
    let rc := fsRatchet2StageRC rIn hrIn w hw n q E EC R
    PhaseCodeNoQHM rc.init ∧ PhaseCodeNoQHM rc.pre ∧ PhaseCodeNoQHM rc.cd ∧
      PhaseCodeNoQHM rc.res ∧ PhaseCodeNoQHM rc.post ∧ PhaseCodeNoQHM rc.fin := by
  have hR : ∀ π o, NoQHM ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).code o) := fun π o =>
    noQHM_tserUntaggedSum regQ_ge13 (noQHM_ofFlatNSer w _ rfl _)
      (noQHM_tserUntaggedSum regQ_ge13 (noQHM_ofFlatNSer w _ rfl _)
        (noQHM_tserUntaggedSum regQ_ge13 (noQHM_fsCrOptTSer w _) (noQHM_ofFlatNSer w _ rfl _))) o
  have hPre : ∀ o, NoQHM ((fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).code o) := fun o =>
    noQHM_tserUntaggedSum regQ_ge13
      (fun _ => noQHM_append (noQHM_wrConstSeq regQ _ _) (hR _ _))
      (fun _ => noQHM_append (noQHM_wrConstSeq regQ _ _) (noQHM_ofFlatNSer w .unit rfl _ _)) o
  have hCC : ∀ {d s : Nat → List (RAMInstr numRegs)} {dL sL : Nat}
      (hd : ∀ o, (d o).length = dL) (hs : ∀ o, (s o).length = sL)
      (hD0 : ∀ o, NoQHM (d o)) (hS0 : ∀ o, NoQHM (s o)) (tD tS : Nat),
      CodecCodeNoQHM (singlePhaseCodecCode (S := atomicSig ℓ Pt) d dL hd s sL hs tD tS) :=
    fun _ _ hD0 hS0 _ _ => ⟨fun _ o => hD0 o, fun _ o => hS0 o⟩
  refine ⟨noQHM_initPCN (hCC _ _ (noQHM_fsPhaseDesCode w hw rIn hrIn)
      (noQHM_nwTSerCode (noQHM_ofFlatNSer w .unit rfl []) regX) _ _) _ _ _ _ _ _ _ _,
    ⟨noQHM_append (noQHM_fsPhaseDesAssoc6Code w hw _ _ _ _ _ _ _ 0) (noQHM_of_all rfl),
     noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_nwTSerCode hPre regX _))⟩,
    ⟨noQHM_append (noQHM_fsPhaseDesCode w hw .bool trivial 0) (noQHM_of_all rfl),
     noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl)
       (noQHM_nwTSerCode (noQHM_ofFlatNSer w .unit rfl []) regX _))⟩,
    ⟨noQHM_append (noQHM_fsPhaseDesCode w hw .unit trivial 0) (noQHM_of_all rfl),
     noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl) (noQHM_nwTSerCode (hR []) regX _))⟩,
    noQHM_handlePCN (hCC _ _ (noQHM_fsPhaseDesAssoc6Code w hw _ _ _ _ _ _ _)
      (noQHM_nwTSerCode (hR []) regX) _ _) _ _ _ _ _ _ _,
    ⟨noQHM_append (noQHM_fsPhaseDesCode w hw (.prod .bool .unit) ⟨trivial, trivial⟩ 0) (noQHM_of_all rfl),
     noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl)
       (noQHM_nwTSerCode (noQHM_ofFlatNSer w .bool rfl []) regX _))⟩⟩

private theorem noQHM_fig8SmSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    (t : Ty (atomicSig ℓ Pt)) (o : Nat) : NoQHM (fig8SmSer (ℓ := ℓ) (Pt := Pt) w t o) := by
  cases t with
  | unit => exact noQHM_nwSerCode (noQHM_sessFlatSer _ .unit rfl []) regX o
  | bool => exact noQHM_nwSerCode (noQHM_sessFlatSer _ .bool rfl []) regX o
  | _ =>
      unfold fig8SmSer fig8SmRSerCode nwTSer4Code fig8SmRTSer
      refine noQHM_append (noQHM_of_all rfl) (noQHM_append (noQHM_of_all rfl)
        (noQHM_append (noQHM_navCode _) (noQHM_cons rfl (noQHM_iteC _ _ (fun _ => ?_) (fun _ => ?_)))))
      · refine noQHM_append (noQHM_navCode _) (noQHM_cons rfl (noQHM_iteC _ _ (fun _ => ?_) (fun _ => ?_)))
        · refine noQHM_append (noQHM_navCode _)
            (noQHM_iteC _ _ (fun _ => noQHM_append (noQHM_wrConst _ true _) ?_)
              (fun _ => noQHM_wrConst _ false _))
          unfold fig8StSer fig8StTailSer tser4Prod tser4TblPrefixRest
          refine noQHM_append (noQHM_sessFlatSer regQ_ge13 _ _ _ _)
            (noQHM_append (noQHM_sessFlatSer regQ_ge13 _ _ _ _)
              (noQHM_append (noQHM_sessFlatSer regQ_ge13 _ _ _ _)
                (noQHM_append (noQHM_navCode _) (noQHM_append (noQHM_of_all rfl)
                  (noQHM_append (noQHM_loopC _ _ (fun _ =>
                    noQHM_append (noQHM_wrConst regQ true _) (noQHM_append (noQHM_of_all rfl)
                      (noQHM_append (noQHM_of_all rfl)
                        (noQHM_append (noQHM_tserOpt regQ_ge13 (noQHM_fsRecvStTSer w _) _)
                          (noQHM_of_all rfl))))))
                    (noQHM_append (noQHM_wrConst regQ false _)
                      (noQHM_append (noQHM_of_all rfl) (noQHM_sessFlatSer regQ_ge13 _ _ _ _))))))))
        · dsimp only [Fig8PhaseCodecs.ofTSerI, Fig8PhaseCodecs.ofNSerI, Fig8PhaseCodecs.flatNSer]
          exact noQHM_sessFlatSer regQ_ge13 _ _ _ _
      · dsimp only [Fig8PhaseCodecs.ofTSerI, Fig8PhaseCodecs.ofNSerI, Fig8PhaseCodecs.flatNSer]
        exact noQHM_sessFlatSer regQ_ge13 _ _ _ _

theorem codecCodeNoQHM_dynFig8SmCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (tD tS : Nat) :
    CodecCodeNoQHM (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS) :=
  ⟨fun t o => by
    dsimp only [dynFig8SmCodecCode]; split
    · exact noQHM_f8PhaseDesCode w hw .unit trivial o
    · exact noQHM_f8PhaseDesCode w hw .bool trivial o
    · exact noQHM_f8PhaseDesCode w hw _ _ o
    · dsimp only [fig8SmQDesCode, Fig8PhaseCodecs.phaseDesAssoc5Code]; simp only [noQHM_append_iff]
      exact ⟨noQHM_of_all rfl, noQHM_of_all rfl, noQHM_sLayPtDesCode hw _ _ _, noQHM_of_all rfl⟩,
   noQHM_fig8SmSer w⟩

theorem codecCodeNoQHM_dynFig8SmDFCodecCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (w : Nat) (hw : 0 < w) (tD tS : Nat) :
    CodecCodeNoQHM (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw tD tS) :=
  ⟨fun t o => by
    dsimp only [dynFig8SmDFCodecCode]; split
    · exact noQHM_f8PhaseDesCode w hw .unit trivial o
    · exact noQHM_f8PhaseDesCode w hw .bool trivial o
    · exact noQHM_f8PhaseDesCode w hw _ _ o
    · dsimp only [fig8SmDFQDesCode, Fig8PhaseCodecs.phaseDesAssoc6Code]; simp only [noQHM_append_iff]
      exact ⟨noQHM_of_all rfl, noQHM_of_all rfl, noQHM_sLayPtDesCode hw _ _ _, noQHM_of_all rfl⟩,
   noQHM_fig8SmSer w⟩

end SessionPhaseCodecsNoQHM

theorem compOpW_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compOpW opW (reSampC f c) = compOpW opW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [reSampC, compOpW]; rw [compOpW_reSampC_eq f opW c, compOpW_reSampC_eq f opW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, compOpW]; rw [compOpW_reSampC_eq f opW b]

end Computational.Proofs.WordRAM.Session.TightAdviceSitesCore
