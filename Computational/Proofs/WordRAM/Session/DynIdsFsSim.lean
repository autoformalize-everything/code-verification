/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynSpkRegimeIdsBase
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import DynIdOp/dynExtOps/elimDynRed/elimDynRed2 appear in public definitions and theorems
public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in public instantiation and evaluation theorems
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase  -- proof-setup: allow-public-import FSHdrTag/routerStTy/fig8CkaOpsShallow/compileFsMultiAtomic/compileFsMultiDFAtomic appear in public Group-4B router definitions and theorems
public import Computational.Proofs.WordRAM.Session.FsExtCode  -- proof-setup: allow-public-import fsPreOpB/fsOpB/fsOpB0/lWireAd66/RedGenOK1 appear in public FS operator and safety theorems
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import fig8UnliftedOpB/sessUnliftedOpB/sessPureOpB/sessFlatTag appear in public Group-4B/5 theorems
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fsChalAnsA/fsSessQueryCode/fig8ChalAnsA/fig8DFChalAnsA appear in public Group-4B/5 RedGenOK1 theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps  -- proof-setup: allow-public-import sessOkOpB/sessSpqrExtCode/dfSessQueryCodeAll/f8SessQueryCodeAll appear in public Group-5 theorems
import ProofLib.Solvers
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted

/-!
# Dynamic-Identity DSL Lifting for FS, MultiFS, and Outer Simulators (`DynIdsFsSim`)

**Not trusted.** Provides the `(idA, idB)`-independent `ReductionDsl` liftings (`...Ext` over
`dynExtOps O` and eliminated `dyn...` over `O` with input `dynInTy rIn = .prod (IdsT ℓ Pt) rIn`)
for all 13 reductions of `v1SessionRedsHaltedClamped` whose bodies reference `(idA, idB)` beyond
`init`:

* **§1 Shared combinators**: `liftStaticRed`, `liftStaticRed2`, structure-eta `castOpsE` /
  `castOpsC` / `castOpsR` / `castOps2R`, `PureMacroBundle` instantiation across `compilePureRed` /
  `compilePureTwoStageRed`, and reverse-instantiation `RedOps` / `Red2Ops` / `RedQueriesIn` /
  `RedQueriesIn2` transfer.
* **§2 Group 4A (8 `FsCostedReds` reductions, `1–8/13`)**: `dynFsPrgRedZero`, `dynFsMultiRed`,
  `dynFsSlotSaltRed`, `dynFsLSaltRed`, `dynFsSlotWireRed`, `dynFsLWireRed`, `dynFsPrgRedAuth`, and
  `dynFsMultiRedAuth`, plus `.signalMsgParse`-free `RedOps fsOpB0`, unconditional 66-byte
  `CompSafeAt … lWireAd66` (and `g.isLeft = true ∧ lWireAd66`), and closed `RedGenOK1 35`
  (`dynFsLWireRedR_gen` and `dynFsLWireRedR_gen_isLeft`) for `dynFsLWireRed`.
* **§3 Group 4B (3 MultiFS router reductions, `9–11/13`)**: exported `routerQueryMacroExt`,
  `compileFsMultiAtomicExt`, `compileFsMultiDFAtomicExt`, and concrete `dynFig8RedFSAuth`,
  `dynBFs`, `dynBFsU` with `.eval`, `totalCost`, lifted `totalQueries`, `RedOps`, and closed
  `RedGenOK1 35` (`RAMMacros.none`, `64 ≤ w ≤ 192`).
* **§4 Group 5 (2 outer simulators, `12–13/13`)**: `dynSimFig8` and `dynSimDeliverForge` with
  `.eval`, `totalCost`, lifted `totalQueries`, `RedOps sessOkOpB`, and
  `RedGenOK1 35` (`dynSimFig8_redGenOK1_of_extraTbl`, `dynSimDeliverForge_redGenOK1_of_extraTbl`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASort DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey currentVersion
  maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey lAeadR lChainPRG lIdeal lIds)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface healEpoch
  redFSAuthDFPaperMultiBucketModeProg redFSAuthDFPaperMultiProg)
open CryptoVerification.E2E (Bytes idsOf paramsV1 v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw v1SessionRedsHaltedRaw_eq
  v1SessionRedsHaltedRaw_fig8 v1SessionRedsPaper vecU8)
open CryptoVerification.E2E.RAM (SaltPrfG SlotG WireG)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSymOp B BV128 BV256 BV512 Comp
  CostedReduction Env Expr FSAEADTag GameCodec GhostStT IdKey Iface OTCCATag Ops PK PlainT PtT
  SMTag SMTagDF Sig TwoStageCostedReduction Ty U32 UniformSamplerTag Var atomicBaseSamplers
  atomicFig8Ops atomicFsOps atomicSessionOps atomicSig coinOnlyBaseIface derivedMsgKeysT
  e2eSessionCodec fig8CtT fig8PubAdT fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fig8StT
  fsRecvStT fsRrT fsSendStT fsaeadHeaderIface fsaeadRatchetCodec lctT liftRen lpubT
  saltPrfTargetIface signalParsedT slotAdT slotOtccaCodec slotOtccaTargetIface smQT smRT
  unifSamplers wireOtccaTargetIface wireSaltCtT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsBoundedWitness
  fsCostedRedsInst hybBaseTy hybOpMacro hybToDen lSaltMacroBundle lWireMacroBundle
  multiMacroBundle prgZeroMacroBundle slotSwMacroBundle swBaseTy swOpMacro swToDen)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compilePureComp
  compilePureExpr compilePureRed compilePureTwoStageRed mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqPlainExpr eqSaltExpr
  eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 fitPlainExpr idKeyLitExpr
  lHeaderExpr lIdsExpr lPubOfExpr opPtEncPk opPure opSym pkLitExpr saltOfSlotAdExpr
  sampleIdealComp sampleMsgKeyComp)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed guardTwoStageRed mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl
  TEmbed TEmbed.mid guardQ liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padRestL)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono exprOpsB
  exprOps_of_exprOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompGen (eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps exprOps_renameM
  queriesIn_liftC queriesIn_liftE red2Ops_inlRed2 red2Ops_liftRed2 redOps_inlRed redOps_liftRed)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.SpecG (wireEvalA_bind)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp)
open Computational.Proofs.WordRAM.RamLib.Run (mem_support_obind)
open Computational.Proofs.WordRAM.Session.DynIdBase (DynIdOp IdsT defaultIdKey defaultIdOf
  dynExtOps dynIdKeyE dynInTy dynLIds66E dynLIdsExpr dynPartyIdKeyE elimDynComp elimDynExpr
  elimDynRed elimDynRed2 elimDynRed_eval exprOps_elimDynExpr instDynComp instDynComp_liftStaticC
  instDynComp_renameM instDynExpr instDynExpr_liftStaticE instDynExpr_renameM instDynRed
  instDynRed2 liftRed_elimDynRed_totalQueries_eq liftStaticC liftStaticE pureOpLiftFig8
  pureOpLiftFs pureOpLiftSession redQueriesIn_elimDynRed ren2 ren3)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsLiftRest2 fsPadIface fsTblAdv
  fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsExtCode (BindQueryVar0 CompSafeAt
  compSafeAt_of_queriesIn exprOps_compilePureExpr_on fsOpB fsOpB0 fsPreOpB fsPreOpB0 lWireAd66
  red2Ops_compilePureTwoStageRed red2Ops_reSampR2 redOps_compilePureRed redOps_compilePureRed_on
  redOps_reSampR)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsLiftCoin2R fsSampFn slotOtccaTargetIfaceR
  wireOtccaTargetIfaceR)
open CryptoGames.SM (admissibleLastLeakGuesses isSomeE minN orE pGet pSet sendsInE)
open CryptoGames.AEAD.Costed (lctTy libsignalAeadKeyIndexedAd saltRedIface saltWireOps
  saltWireSig slotAdTy slotOtccaIface wireOps wireRedIface)
open CryptoGames.FSAEAD.Costed (FSort bt fsSig fsStateSampleSort rrTy rssTy)
open CryptoGames.FSAEAD.Thm5.Costed (challengeBody corruptSenderBody deliverBody initHSE
  injectBody multiRedAuthProg multiRedProg prgRedAuthProg prgRedZeroProg stTy transmitBody)
open CryptoGames.Ratchet.LibsignalInst.Costed (decKE decRE emptySaltSlotStE encKE encRE eqADE
  eqBoolE eqCE eqChalSomeE eqHdrE eqSaltE fitPlainE hdrOfE idsOfE isSlotChalSaltE lSaltDecC
  lSaltEncC lSaltFinishC lSaltInitC lSaltRedProg lWireDecC lWireEncC lWireFinishC lWireRedProg leE
  otImplDecC otImplEncC querySaltPrfC querySlotDecC querySlotEncC queryWireDecC queryWireEncC
  saltOfE sampleSaltBoolC sampleSaltIdealC sampleSlotIdealC sampleSlotMsgKeyC sampleSlotSeedC
  sampleWireBoolC slotKeyOfC slotRedDecC slotRedEncC slotRedHandleC slotSaltDecC slotSaltEncC
  slotSaltInitC slotSaltRedProg slotWireRedProg wireSlotE)
open Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables (OtccaOp)
open Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables (WireOp)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.PRFPRNG (FSHdrTag fsaeadHeaderAdIface prngSMCodec prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (redFSAuthMultiBucketProg)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
  (redFSAuthDFShiftedDir2PaperMultiProg redFSAuthDFShiftedPaperMultiProg)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle callAdaptR
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (compileFsDFAtomic fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters ckaToFig8Adapters
  fSortCKA fig8AdaptQ fig8AdaptQDF fig8AdaptR fig8AdaptRDF fig8SplitIn)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (emptySaltSlotAtomExpr
  ensureSessInit envSwapFst2 exprWk1 fsMultiPureAuxBundle fsMultiSampMacro fsaeadMultiAtomicIface
  hybSessStTy initHybSessStExpr initRealSessComp initRouterStExpr initSlotSessComp liftBaseSamp
  liftFsCoinComp liftFsExpr liftFsSlotComp liftNoQuerySlotComp liftSlotHybStep mapRrWithPubExpr
  realChStep realCrStep realCsStep realDlStep realIjStep realTrStep renEmpty renId1 renId2 renSwap2
  renUnit2 routerQueryMacro routerStTy runLazyPubSess saltSlotStAtomTy slotChStep slotCrStep
  slotCsStep slotDlStep slotIjStep slotOtccaImpl slotSessStTy slotTrStep substQueryComp
  substQueryRed toFsTag)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsDFShallowProg
  dummyFsStage2AtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed
  redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg redFSAuthDFShiftedDir2PaperMultiAtomicProg
  redFSAuthDFShiftedPaperMultiAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampFig8CostedReds
  clampSessionCostedReductionFamily clampSessionCostedReductions dummyFig8CostedReds
  dummyFig8SmDFRed dummyFig8SmRed)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (clamped_fig8_redFSAuth_redOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_B_fs_redOps v1SessionRedsHaltedClamped_B_fs_u_redOps
  v1SessionRedsHaltedClamped_simDeliverForge_eq v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.ReductionDsl.Fig8Atomic (ckaRecvExpr ckaSendExpr defaultEExpr fsRecvExpr
  fsSendExpr prngUpExpr)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessOkOpB
  v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit
  v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renExpr)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (keptT sentEntryT simBaseT
  simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet findChainIdxE getChainDE
  ghostRejectsE liftFig8Expr mAfterCorrFastE mCorrAllowedFastE mEpoch mIdx mInWinE mNoBobEpoch0E
  mRecordE mSafeChE mSafeInjE mWin revealSpkChainsE runFig8WithIds sOpGrp sOpPtEnc scBase scKept
  scMk scSent scSnaps ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssStopped ssUnackA toGhostE
  toGhostTailE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap (optBytesLitE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (isZeroPtOptAtomicE kDecOutT
  kDecryptAtomicE kDecryptAtomicPE knownSeedBAtomicFastC knownSeedDecryptAtomicFastC mkPubAtomicC
  orElseOptE parseRecvAtomicC toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (defaultMcAtomicE eqFig8CAtomicE
  f8Cur f8Gamma f8Id f8Mk f8Root f8Tcur f8VR f8VS fig8ReceiveAtomicE fig8SendStepAtomicE
  fsReceiveAtomicE keptEvalAtomicE keptOfStAtomicE keptRecvAtomicE keptSendAtomicE sanAtAtomicE
  sanRSAtomicE senderToFreshVrAtomicE sentEvalAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (scPostSendAtomicE simSendQueryC
  unpackSendQE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (corrBlockedE corrChainsUpdE
  corrNoneReplyE corrSomeOutE simFig8StepCorrBody simFig8StepCorrC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (evalCKInpT
  evalCKSAtomicC fwaC' fwaCi? fwaIsDel fwaPk fwaPq' fwaQ fwaSC fwaW fwdAnsInpT fwdHookInpT fwhC'
  fwhCi? fwhHonest fwhIsDel fwhPk fwhPq' fwhQ fwhSC fwhToAnsInp fwhW inTransitHonestE
  isResAcceptedE mkCE onAcceptPureAtomicC onAnswerPureAtomicC poI poLct poPk poPq' poT?
  recvSameBranchAtomicC recvSameInpT resyncInpT rsmCi rsmHonest rsmIsDel rsmParsed rsmQ rsmSC rsmW
  rsyC rsyCi? rsyPk rsyPq' rsyQ rsyR rsySC rsyW scUpdateKeptRecv semFwdAnswerAtomicC
  semFwdHookAtomicC semResyncAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (callSub1C honestLookupE
  mkCAtomicE noneOutE recvHookInpT recvHookOfBranchesC recvNewEvictedE recvNewInpT recvNewOfFwdC
  recvNewRangeBadE recvNewSCAmbE recvNewSaltEqE recvOutT recvRefuseE rejOutE wkTop1Comp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (callSub2C extractHaltedRecvOptE
  haltedSendInpT isHaltedSendOrChallE simFig8HaltedFinishC simFig8HaltedInitC
  simFig8HaltedRawStepC simFig8HaltedSendHookC simFig8HaltedStepSendC simFig8RedProgHalted
  simHaltedStepDispatchC simHaltedT stepKemFailSendFig8C)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfCorrStepC
  dfIdxPredU32E dfIsSomeE dfNatNeE dfOrE dfPostCorrStateE dfPostSendArgT dfPostSendStateE
  dfSendCorrStateT dfSmRCorrSomeE dfSmRNoneE dfSmRSendSomeE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfFwdEvictInT
  dfFwdInT dfRecvInT dfRecvNewInT dfRecvOutT dfRecvSameInT dfStepT fwdAnswerC fwdEvalCKSC
  fwdEvictC fwdEvictedE fwdHonestCE fwdHookC fwdInTE fwdMkCE fwdNewGuardRejectE fwdNoneOutE
  fwdOnAcceptC fwdOrElseOptE fwdProbeC fwdRecvDispatchC fwdRecvNewC fwdRecvSameC fwdRefuseE
  fwdRejOutE fwdResyncC fwdSaltEqE fwdScAcceptUpdateE fwdScAmbE singletonWk)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH
  dfDrawRcOptC dfDrawRqC dfHaltedT dfSendHaltedInpT dfSendStepHaltedC dfStepHaltedC
  simDeliverForgeFinishHaltedC simDeliverForgeInitHaltedC simDeliverForgeRedProgHalted
  smRRecvPackEH stepKemFailSendPolyC wkTop1CompH)

namespace Computational.Proofs.WordRAM.Session.DynIdsFsSim

open Computational.Proofs.WordRAM.Session.DynSpkRegimeIdsBase (castCkaC castCkaR
  castCkaR_coinBranchRed castCkaR_redFSAuthDFPaperMulti castCkaR_redFSAuthDFPaperMultiBucketMode
  castCkaR_redFSAuthDFShiftedGen castCkaR_redFSAuthMultiBucket castExpr1 castOps2R
  castOps2R_multiRedAuthProg_poly castOps2R_multiRedProg_poly castOps2R_prgRedAuthProg_poly
  castOps2R_prgRedZeroProg_poly castOpsC castOpsC_realChSrc_poly castOpsC_realCsSrc_poly
  castOpsC_realDlSrc_poly castOpsC_realIjSrc_poly castOpsC_realTrSrc_poly castOpsC_slotChSrc_poly
  castOpsC_slotDlSrc_poly castOpsC_slotIjSrc_poly castOpsC_slotTrSrc_poly castOpsE castOpsR
  compOps_of_instDynComp compilePureAuxComp_castCkaC hybCodEqPoly hybDomEqPoly hybOpMap hybOpsPoly
  instDynComp_substQueryComp instDynRed2_compilePureTwoStageRed instDynRed2_guardTwoStageRed
  instDynRed_compilePureRed instDynRed_liftStaticRed instDynRed_substQueryRed
  mkCostedReduction_eq red2Ops_elimDynRed2_of_inst)
/-! ## 1. Shared Combinators -/

section SharedCombinators

export DynSpkRegimeIdsBase (liftStaticRed redOps_elimDynRed_of_inst
  instDynExpr_compilePureExpr instDynComp_compilePureComp)

end SharedCombinators

/-! ## 2. Group 4A: Dynamic-Identity `FsCostedReds` (8 Reductions + `lWireRed` Safety) -/

section Group4AFs

variable (ℓ : ℕ) {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicFsOps ℓ Pt C encT
local notation "AOpsExt" => dynExtOps (atomicFsOps ℓ Pt C encT)
local notation "LFs" => pureOpLiftFs ℓ Pt C encT
local notation "cpSC" => clampedProtoSignalCodec

/-- Dynamic-identity counterpart of `FsAtomicOps.aeadKEncExpr`. -/
@[expose] def aeadKEncExprExt :
    Expr AOpsExt [.prod derivedMsgKeysT (.prod slotAdT PlainT)] wireSaltCtT :=
  let argT : Ty ASig := .prod derivedMsgKeysT (.prod slotAdT PlainT)
  let Γ₀ : List (Ty ASig) := [argT]
  let Γ₁ : List (Ty ASig) := B 32 :: Γ₀
  let vArg : Expr AOpsExt Γ₀ argT := .var .zero
  let mk := Expr.fst vArg
  let ad := Expr.fst (Expr.snd vArg)
  let hdr := Expr.fst (Expr.snd ad)
  let pub := Expr.snd (Expr.snd ad)
  let ct := liftStaticE (opSym ℓ Pt C encT .aes256CbcEnc
    (.pair (Expr.fst (Expr.fst (Expr.fst (.var .zero))))
      (.pair (Expr.snd (Expr.fst (Expr.fst (.var .zero)))) (Expr.snd (Expr.snd (.var .zero))))))
  let srk : Expr AOpsExt Γ₀ PK := liftStaticE (Expr.caseOpt (Expr.snd (Expr.fst (Expr.snd (Expr.fst (Expr.snd (.var .zero))))))
    (pkLitExpr ℓ Pt C encT dummyKey)
    (opPtEncPk ℓ Pt C encT (.var .zero)))
  let ids : Expr AOpsExt Γ₀ (.prod IdKey IdKey) :=
    Expr.ite (.eqN (.modK 2 (Expr.fst hdr)) (.nat 1))
      (.pair (dynPartyIdKeyE .A) (dynPartyIdKeyE .B))
      (.pair (dynPartyIdKeyE .B) (dynPartyIdKeyE .A))
  let pqClamp := liftStaticE (opPure ℓ Pt C encT (.bytesTake 32)
    (.pair (.nat 96) (Expr.fst (Expr.snd (Expr.snd (Expr.snd (Expr.fst (Expr.snd (.var .zero)))))))))
  let addrsClamp : Expr AOpsExt Γ₀ (.opt (B 32)) :=
    liftStaticE (Expr.caseOpt
      (Expr.snd (Expr.snd (Expr.snd (Expr.snd (Expr.snd (Expr.fst (Expr.snd (.var .zero)))))))) .none
      (.some (opPure ℓ Pt C encT (.bytesTake 32) (.pair (.nat 128) (.var .zero)))))
  let sHdr := Expr.pair (liftStaticE (opPure ℓ Pt C encT (.u8Lit currentVersion) .unit))
    (.pair srk (.pair (liftStaticE (opPure ℓ Pt C encT .u32OfNat (.sub (Expr.fst (Expr.fst (Expr.snd (.var .zero)))) (.nat 1))))
      (Expr.fst pub)))
  let raw := @Expr.op ASig AOpsExt Γ₀ (Sum.inl (Sum.inr (Sum.inr .signalMsgEncode)))
    (.pair sHdr (.pair ct (.pair pqClamp
      (.pair addrsClamp (.pair (Expr.fst ids) (.pair (Expr.snd ids) (Expr.snd mk)))))))
  .letE raw
    (liftStaticE
      (let vRaw : Expr AOps Γ₁ (B 32) := .var .zero
       let vArg1 : Expr AOps Γ₁ argT := .var (.succ .zero)
       let n := Expr.sub (opPure ℓ Pt C encT (.bytesLen 32) vRaw) (.nat 8)
       let ser := opPure ℓ Pt C encT (.bytesTake 32) (.pair n vRaw)
       let tag := opPure ℓ Pt C encT .bytesToU64Le
         (opPure ℓ Pt C encT (.bytesTakeK 32 8)
           (opPure ℓ Pt C encT (.bytesDrop 32) (.pair n vRaw)))
       .pair (.pair ser tag) (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd vArg1)))))

theorem instDynExpr_aeadKEncExprExt (idA idB : IdentityKey) :
    instDynExpr (LFs) idA idB (aeadKEncExprExt ℓ C encT) =
      aeadKEncExpr ℓ Pt C encT (idsOf idA idB) := rfl

/-- Dynamic-identity counterpart of `FsAtomicOps.aeadKDecExpr`. -/
@[expose] def aeadKDecExprExt :
    Expr AOpsExt [.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)] (.opt PlainT) :=
  let argT : Ty ASig := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)
  let Γ₀ : List (Ty ASig) := [argT]
  let Γ₁ : List (Ty ASig) := signalParsedT :: Γ₀
  .caseOpt
    (liftStaticE (opPure ℓ Pt C encT .signalMsgParse
      (opPure ℓ Pt C encT .bytesAppend8
        (.pair (Expr.fst (Expr.fst (Expr.snd (Expr.snd (.var .zero)))))
          (opPure ℓ Pt C encT (.bytesLit 8 (List.replicate 8 0#8)) .unit)))))
    .none
    (let vP : Expr AOpsExt Γ₁ signalParsedT := .var .zero
     let vArg1 : Expr AOpsExt Γ₁ argT := .var (.succ .zero)
     let mk1 := Expr.fst vArg1
     let ad1 := Expr.fst (Expr.snd vArg1)
     let hdr1 := Expr.fst (Expr.snd ad1)
     let ids : Expr AOpsExt Γ₁ (.prod IdKey IdKey) :=
       Expr.ite (.eqN (.modK 2 (Expr.fst hdr1)) (.nat 1))
         (.pair (dynPartyIdKeyE .A) (dynPartyIdKeyE .B))
         (.pair (dynPartyIdKeyE .B) (dynPartyIdKeyE .A))
     let fullWire : Expr AOpsExt Γ₁ (B 32) := liftStaticE (opPure ℓ Pt C encT .bytesAppend8
       (.pair (Expr.fst (Expr.fst (Expr.snd (Expr.snd (.var (.succ .zero))))))
         (opPure ℓ Pt C encT .u64LeBytes
           (Expr.snd (Expr.fst (Expr.snd (Expr.snd (.var (.succ .zero)))))))))
     let macOk := @Expr.op ASig AOpsExt Γ₁ (Sum.inl (Sum.inr (Sum.inr .signalMsgVerifyMac)))
       (.pair fullWire (.pair (Expr.snd (Expr.snd (Expr.snd vP)))
         (.pair (Expr.fst ids) (.pair (Expr.snd ids) (Expr.snd mk1)))))
     let hdrOk : Expr AOpsExt Γ₁ .bool := liftStaticE (eqWireSignalHdrExpr ℓ Pt C encT
       (.pair (Expr.fst (.var .zero)) (Expr.snd (Expr.snd (.var .zero))))
       (lHeaderExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var (.succ .zero))))))
     .ite (.and macOk hdrOk)
       (liftStaticE (opSym ℓ Pt C encT .aes256CbcDec
         (.pair (Expr.fst (Expr.fst (Expr.fst (.var (.succ .zero)))))
           (.pair (Expr.snd (Expr.fst (Expr.fst (.var (.succ .zero)))))
             (Expr.fst (Expr.snd (.var .zero)))))))
       .none)

theorem instDynExpr_aeadKDecExprExt (idA idB : IdentityKey) :
    instDynExpr (LFs) idA idB (aeadKDecExprExt ℓ C encT) =
      aeadKDecExpr ℓ Pt C encT (idsOf idA idB) := rfl

/-- Dynamic-identity counterpart of `FsAtomicOps.aeadREncExpr`. -/
@[expose] def aeadREncExprExt :
    Expr AOpsExt [.prod BV256 (.prod slotAdT PlainT)] wireSaltCtT :=
  let argT : Ty ASig := .prod BV256 (.prod slotAdT PlainT)
  let mksT : Ty ASig := .prod BV256 (.prod BV256 (.prod BV128 U32))
  .letE
    (liftStaticE (opSym ℓ Pt C encT .deriveMsgKeys
      (.pair (Expr.fst (.var .zero))
        (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
          (.some (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var .zero)))))))))
    (let vMks : Expr AOpsExt [mksT, argT] mksT := .var .zero
     let vArg1 : Expr AOpsExt [mksT, argT] argT := .var (.succ .zero)
     let mk := Expr.pair (.pair (Expr.fst vMks) (Expr.fst (Expr.snd (Expr.snd vMks))))
       (Expr.fst (Expr.snd vMks))
     .letE (.pair mk (Expr.snd vArg1))
       (Expr.renameM (fun ⦃_⦄ v => match v with | .zero => .zero | .succ w => nomatch w)
         (aeadKEncExprExt ℓ C encT)))

theorem instDynExpr_aeadREncExprExt (idA idB : IdentityKey) :
    instDynExpr (LFs) idA idB (aeadREncExprExt ℓ C encT) =
      aeadREncExpr ℓ Pt C encT (idsOf idA idB) := by
  dsimp only [aeadREncExprExt, aeadREncExpr, exprWkTop1, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_renameM, instDynExpr_aeadKEncExprExt]
  congr 2

/-- Dynamic-identity counterpart of `FsAtomicOps.aeadRDecExpr`. -/
@[expose] def aeadRDecExprExt :
    Expr AOpsExt [.prod BV256 (.prod slotAdT wireSaltCtT)] (.opt PlainT) :=
  let argT : Ty ASig := .prod BV256 (.prod slotAdT wireSaltCtT)
  let mksT : Ty ASig := .prod BV256 (.prod BV256 (.prod BV128 U32))
  .ite
    (liftStaticE (opPure ℓ Pt C encT .bv256Eq
      (.pair (Expr.snd (Expr.snd (Expr.snd (.var .zero))))
        (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var .zero)))))))
    (.letE
      (liftStaticE (opSym ℓ Pt C encT .deriveMsgKeys
        (.pair (Expr.fst (.var .zero))
          (.pair (opPure ℓ Pt C encT (.u32Lit 0#32) .unit)
            (.some (saltOfSlotAdExpr ℓ Pt C encT (Expr.fst (Expr.snd (.var .zero)))))))))
      (let vMks : Expr AOpsExt [mksT, argT] mksT := .var .zero
       let vArg1 : Expr AOpsExt [mksT, argT] argT := .var (.succ .zero)
       let mk := Expr.pair (.pair (Expr.fst vMks) (Expr.fst (Expr.snd (Expr.snd vMks))))
         (Expr.fst (Expr.snd vMks))
       .letE (.pair mk (Expr.snd vArg1))
         (Expr.renameM (fun ⦃_⦄ v => match v with | .zero => .zero | .succ w => nomatch w)
           (aeadKDecExprExt ℓ C encT))))
    .none

theorem instDynExpr_aeadRDecExprExt (idA idB : IdentityKey) :
    instDynExpr (LFs) idA idB (aeadRDecExprExt ℓ C encT) =
      aeadRDecExpr ℓ Pt C encT (idsOf idA idB) := by
  dsimp only [aeadRDecExprExt, aeadRDecExpr, exprWkTop1, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_renameM,
    instDynExpr_aeadKDecExprExt]
  congr 3

/-! ### Dynamic-identity `PureMacroBundle`s (`prgZero`, `multi`, `slotSw`, `lSalt`, `lWire`) -/

section MacroBundles

variable [DecidableEq Pt]

@[expose, reducible] def hybOpsGen
    (ae : CryptoGames.AEADScheme (BitVec 256)
      (ℕ × (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
      (Plain ℓ) LCt)
    (G : ℕ → PRGScheme (BitVec 256) (BitVec 256 × BitVec 256)) :=
  hybOpsPoly ae G

@[expose, reducible] def hybOpsOf (idOf : Party → IdentityKey) :=
  hybOpsGen (Pt := Pt) ℓ (lAeadR C cpSC ℓ encT idOf) (lChainPRG C.F)

@[expose, reducible] def swOpsGen (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf : Party → IdentityKey) :=
  saltWireOps C codec ℓ encT idOf 1

@[expose, reducible] def swOpsOf (idOf : Party → IdentityKey) :=
  swOpsGen (Pt := Pt) ℓ C encT cpSC idOf

@[expose, reducible] def swOpMap :
    (OtccaOp ⊕
      (OtccaOp ⊕
        WireOp)) →
    (OtccaOp ⊕
      (OtccaOp ⊕
        WireOp)) :=
  fun x => x

section CastInstProofs

attribute [local irreducible]
  CryptoGames.Ratchet.LibsignalInst.lIds
  libsignalAeadKeyIndexedAd
  CryptoGames.Ratchet.LibsignalInst.lAeadK
  CryptoGames.Ratchet.LibsignalInst.lAeadR
  Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec
  Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf

private abbrev SwOpTy :=
  OtccaOp ⊕
    (OtccaOp ⊕
      WireOp)

private abbrev swOpsPoly {Pt : Type} [DecidableEq Pt] (ℓ : ℕ) (encT : Pt → PublicKey)
    (aeK : CryptoGames.AEADScheme ((saltWireSig Pt ℓ).den .msgKey)
      (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LibsignalCiphertextWithSalt32)
    (aeR : CryptoGames.AEADScheme (BitVec 256)
      (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LibsignalCiphertextWithSalt32)
    (idOf : Party → IdentityKey) (kAEAD : ℕ) :=
  ReductionDsl.Ops.sum
    (CryptoGames.OTCCA.Costed.otccaOps (S := saltWireSig Pt ℓ)
      (.base .msgKey) (slotAdTy Pt ℓ) (slotAdTy Pt ℓ)
      (.base .plain) (lctTy Pt ℓ) aeK kAEAD (.base .salt) (fun a => a.2.2.salt))
    (ReductionDsl.Ops.sum
      (CryptoGames.OTCCA.Costed.otccaOps (S := saltWireSig Pt ℓ)
        (.base .seed) (slotAdTy Pt ℓ) (slotAdTy Pt ℓ)
        (.base .plain) (lctTy Pt ℓ) aeR kAEAD (.base .salt) (fun a => a.2.2.salt))
      (wireOps ℓ encT idOf))

private theorem hybDomEq (idOf : Party → IdentityKey) :
    ∀ o : Unit ⊕ OtccaOp,
      (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).dom o =
        (hybOpsOf (Pt := Pt) ℓ C encT idOf).dom (hybOpMap o) :=
  hybDomEqPoly (lAeadR C cpSC ℓ encT defaultIdOf)
    (lAeadR C cpSC ℓ encT idOf) (lChainPRG C.F)

private theorem hybCodEq (idOf : Party → IdentityKey) :
    ∀ o : Unit ⊕ OtccaOp,
      (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).cod o =
        (hybOpsOf (Pt := Pt) ℓ C encT idOf).cod (hybOpMap o) :=
  hybCodEqPoly (lAeadR C cpSC ℓ encT defaultIdOf)
    (lAeadR C cpSC ℓ encT idOf) (lChainPRG C.F)

private theorem swDomCodEqPoly {Pt : Type} [DecidableEq Pt] (ℓ : ℕ) (encT : Pt → PublicKey)
    (aeK₁ aeK₂ aeR₁ aeR₂) (idOf₁ idOf₂ : Party → IdentityKey) (kAEAD : ℕ) (o : SwOpTy) :
    (swOpsPoly ℓ encT aeK₁ aeR₁ idOf₁ kAEAD).dom o =
      (swOpsPoly ℓ encT aeK₂ aeR₂ idOf₂ kAEAD).dom (swOpMap o) ∧
    (swOpsPoly ℓ encT aeK₁ aeR₁ idOf₁ kAEAD).cod o =
      (swOpsPoly ℓ encT aeK₂ aeR₂ idOf₂ kAEAD).cod (swOpMap o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _)) <;>
    exact ⟨rfl, rfl⟩

private theorem swDomEqGen (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) (o : SwOpTy) :
    (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁).dom o =
      (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂).dom (swOpMap o) :=
  (swDomCodEqPoly ℓ encT _ _ _ _ idOf₁ idOf₂ 1 o).1

private theorem swCodEqGen (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (idOf₁ idOf₂ : Party → IdentityKey) (o : SwOpTy) :
    (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁).cod o =
      (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂).cod (swOpMap o) :=
  (swDomCodEqPoly ℓ encT _ _ _ _ idOf₁ idOf₂ 1 o).2

theorem swDomEq (idOf : Party → IdentityKey) :
    ∀ o : OtccaOp ⊕
        (OtccaOp ⊕
          WireOp),
      (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).dom o =
        (swOpsOf (Pt := Pt) ℓ C encT idOf).dom (swOpMap o) :=
  swDomEqGen ℓ C encT cpSC defaultIdOf idOf

theorem swCodEq (idOf : Party → IdentityKey) :
    ∀ o : OtccaOp ⊕
        (OtccaOp ⊕
          WireOp),
      (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).cod o =
        (swOpsOf (Pt := Pt) ℓ C encT idOf).cod (swOpMap o) :=
  swCodEqGen ℓ C encT cpSC defaultIdOf idOf

@[expose] def hybOpMacroExt :
    (o : (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op) →
    Expr AOpsExt
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).dom o)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).cod o))
  | .inl () => liftStaticE (chainGenExpr ℓ Pt C encT (.snd (.var .zero)))
  | .inr .enc => aeadREncExprExt ℓ C encT
  | .inr .dec => aeadRDecExprExt ℓ C encT
  | .inr .saltOf => .unit
  | .inr .eqAD => liftStaticE (eqFig8PubAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr .eqM => liftStaticE (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr .eqC => liftStaticE (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr .eqSalt => .bool true

private theorem castExpr1_via {S : Sig} {O : Ops S} {a₁ a₂ b₁ b₂ a₀ b₀ : Ty S}
    {ha : a₁ = a₂} {hb : b₁ = b₂}
    {e₁ : Expr O [a₁] b₁} {e₂ : Expr O [a₂] b₂}
    {e₁' e₂' : Expr O [a₀] b₀}
    (h : e₁' = e₂')
    (ha₁ : a₁ = a₀) (ha₂ : a₂ = a₀) (hb₁ : b₁ = b₀) (hb₂ : b₂ = b₀)
    (h₁ : castExpr1 ha₁ hb₁ e₁ = e₁') (h₂ : castExpr1 ha₂ hb₂ e₂ = e₂') :
    castExpr1 ha hb e₁ = e₂ := by
  subst ha₁ ha₂ hb₁ hb₂ h₁ h₂; exact h

private theorem instDynExpr_hybOpMacroExt_aux (idA idB : IdentityKey)
    (hd : ∀ o : Unit ⊕ OtccaOp,
      mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).dom o) =
      mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB)).dom o))
    (hc : ∀ o : Unit ⊕ OtccaOp,
      mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).cod o) =
      mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB)).cod o))
    (o : Unit ⊕ OtccaOp) :
    castExpr1 (hd o) (hc o) (instDynExpr (LFs) idA idB (hybOpMacroExt ℓ C encT o)) =
      hybOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB) o := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · exact castExpr1_via (a₀ := .prod .nat BV256) (b₀ := .prod BV256 BV256)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod BV256 (.prod slotAdT PlainT)) (b₀ := wireSaltCtT)
      (instDynExpr_aeadREncExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod BV256 (.prod slotAdT wireSaltCtT)) (b₀ := .opt PlainT)
      (instDynExpr_aeadRDecExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := slotAdT) (b₀ := .unit)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod fig8PubAdT fig8PubAdT) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod PlainT PlainT) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod wireSaltCtT wireSaltCtT) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod .unit .unit) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl

private theorem instDynExpr_hybOpMacroExt (idA idB : IdentityKey) :
    (o : (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op) →
    castExpr1
        (congrArg (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))) (hybDomEq ℓ C encT (idsOf idA idB) o))
        (congrArg (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))) (hybCodEq ℓ C encT (idsOf idA idB) o))
        (instDynExpr (LFs) idA idB (hybOpMacroExt ℓ C encT o)) =
      hybOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB) o :=
  instDynExpr_hybOpMacroExt_aux ℓ C encT idA idB
    (fun o => congrArg (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))) (hybDomEq ℓ C encT (idsOf idA idB) o))
    (fun o => congrArg (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))) (hybCodEq ℓ C encT (idsOf idA idB) o))

@[expose] def prgZeroMacroBundleExt :
    PureMacroBundle (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) AOpsExt
      (Iface.withSamp
        (Iface.withSamp
          (CryptoGames.PRG.Costed.prgIface
            (fsSig (BitVec 256) (BitVec 256)
              (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
          (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C cpSC ℓ encT) 1))
        (unifSamplers fsStateSampleSort (fun _ => 1)))
      (coinOnlyBaseIface ℓ Pt) where
  baseTy := hybBaseTy
  toDen := hybToDen
  opMacro := hybOpMacroExt ℓ C encT
  sampMacro s := liftStaticC ((prgZeroMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s)
  queryMacro g := liftStaticC ((prgZeroMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).queryMacro g)

@[expose] def multiMacroBundleExt :
    PureMacroBundle (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) AOpsExt
      (Iface.withSamp
        (CryptoGames.OTCCA.Costed.otccaIface
          (S := fsSig (BitVec 256) (BitVec 256)
            (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
          (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C cpSC ℓ encT) 1)
        (unifSamplers fsStateSampleSort (fun _ => 1)))
      (slotOtccaTargetIface ℓ Pt) where
  baseTy := hybBaseTy
  toDen := hybToDen
  opMacro := hybOpMacroExt ℓ C encT
  sampMacro s := liftStaticC ((multiMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s)
  queryMacro g := liftStaticC ((multiMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).queryMacro g)

@[expose] def swOpMacroExt :
    (o : (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op) →
    Expr AOpsExt
      [mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) ((swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).dom o)]
      (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) ((swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).cod o))
  | .inl .enc => aeadKEncExprExt ℓ C encT
  | .inl .dec => aeadKDecExprExt ℓ C encT
  | .inl .saltOf => liftStaticE (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))
  | .inl .eqAD => liftStaticE (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inl .eqM => liftStaticE (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inl .eqC => liftStaticE (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inl .eqSalt => liftStaticE (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inl .enc) => aeadREncExprExt ℓ C encT
  | .inr (.inl .dec) => aeadRDecExprExt ℓ C encT
  | .inr (.inl .saltOf) => liftStaticE (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))
  | .inr (.inl .eqAD) => liftStaticE (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inl .eqM) => liftStaticE (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inl .eqC) => liftStaticE (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inl .eqSalt) => liftStaticE (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inr .idsOf) => dynLIdsExpr (.fst (.fst (.snd (.var .zero))))
  | .inr (.inr .hdrOf) => liftStaticE (lHeaderExpr ℓ Pt C encT (.var .zero))
  | .inr (.inr .eqHdr) => liftStaticE (eqWireSignalHdrExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))
  | .inr (.inr .fitPlainOp) => liftStaticE (fitPlainExpr ℓ Pt C encT (.var .zero))

private theorem instDynExpr_swOpMacroExt_aux (idA idB : IdentityKey)
    (hd : ∀ o : SwOpTy,
      mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) ((swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).dom o) =
      mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) ((swOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB)).dom o))
    (hc : ∀ o : SwOpTy,
      mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) ((swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).cod o) =
      mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) ((swOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB)).cod o))
    (o : SwOpTy) :
    castExpr1 (hd o) (hc o) (instDynExpr (LFs) idA idB (swOpMacroExt ℓ C encT o)) =
      swOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB) o := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact castExpr1_via (a₀ := .prod derivedMsgKeysT (.prod slotAdT PlainT)) (b₀ := wireSaltCtT)
      (instDynExpr_aeadKEncExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)) (b₀ := .opt PlainT)
      (instDynExpr_aeadKDecExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := slotAdT) (b₀ := BV256)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod slotAdT slotAdT) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod PlainT PlainT) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod wireSaltCtT wireSaltCtT) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod BV256 BV256) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod BV256 (.prod slotAdT PlainT)) (b₀ := wireSaltCtT)
      (instDynExpr_aeadREncExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod BV256 (.prod slotAdT wireSaltCtT)) (b₀ := .opt PlainT)
      (instDynExpr_aeadRDecExprExt ℓ C encT idA idB) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := slotAdT) (b₀ := BV256)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod slotAdT slotAdT) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod PlainT PlainT) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod wireSaltCtT wireSaltCtT) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := .prod BV256 BV256) (b₀ := .bool)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := slotAdT) (b₀ := B 66) rfl rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := slotAdT) (b₀ := swBaseTy (Pt := Pt) (ℓ := ℓ) .sigHdr)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via
      (a₀ := .prod (swBaseTy (Pt := Pt) (ℓ := ℓ) .sigHdr) (swBaseTy (Pt := Pt) (ℓ := ℓ) .sigHdr))
      (b₀ := .bool) (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl
  · exact castExpr1_via (a₀ := B 32) (b₀ := PlainT)
      (instDynExpr_liftStaticE (LFs) idA idB _) rfl rfl rfl rfl rfl rfl

theorem instDynExpr_swOpMacroExt (idA idB : IdentityKey) :
    ∀ o : (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op,
    castExpr1
        (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ))) (swDomEq ℓ C encT (idsOf idA idB) o))
        (congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ))) (swCodEq ℓ C encT (idsOf idA idB) o))
        (instDynExpr (LFs) idA idB (swOpMacroExt ℓ C encT o)) =
      swOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB) o :=
  instDynExpr_swOpMacroExt_aux ℓ C encT idA idB
    (fun o => congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ))) (swDomEq ℓ C encT (idsOf idA idB) o))
    (fun o => congrArg (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ))) (swCodEq ℓ C encT (idsOf idA idB) o))

@[expose] def slotSwMacroBundleExt :
    PureMacroBundle (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) AOpsExt
      (slotOtccaIface C cpSC ℓ encT 1)
      (slotOtccaTargetIface ℓ Pt) where
  baseTy := swBaseTy
  toDen := swToDen
  opMacro := swOpMacroExt ℓ C encT
  sampMacro s := liftStaticC ((slotSwMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s)
  queryMacro g := liftStaticC ((slotSwMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).queryMacro g)

@[expose] def lSaltMacroBundleExt :
    PureMacroBundle (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) AOpsExt
      (saltRedIface C cpSC ℓ encT 1)
      (saltPrfTargetIface ℓ Pt) where
  baseTy := swBaseTy
  toDen := swToDen
  opMacro := swOpMacroExt ℓ C encT
  sampMacro s := liftStaticC ((lSaltMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s)
  queryMacro g := liftStaticC ((lSaltMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).queryMacro g)

@[expose] def lWireMacroBundleExt :
    PureMacroBundle (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) AOpsExt
      (wireRedIface Pt ℓ)
      (wireOtccaTargetIface ℓ Pt) where
  baseTy := swBaseTy
  toDen := swToDen
  opMacro := swOpMacroExt ℓ C encT
  sampMacro s := liftStaticC ((lWireMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s)
  queryMacro g := liftStaticC ((lWireMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).queryMacro g)

/-! ### Group 4A `...Ext` and `dyn...` Definitions (8 Reductions) -/

@[expose] def fsPrgRedZeroAtomicExt (qR j : ℕ) :
    TwoStageCostedReduction AOpsExt (coinOnlyBaseIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
  compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (prgZeroMacroBundleExt ℓ C encT)
    (prgRedZeroProg
      (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
      (lIdeal C cpSC ℓ encT) 1 qR maxForwardJumps j)

@[expose] def fsMultiRedAtomicExt (qR : ℕ) (la : Bool) :
    TwoStageCostedReduction AOpsExt (slotOtccaTargetIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
  compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (multiMacroBundleExt ℓ C encT)
    (multiRedProg
      (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
      (lIdeal C cpSC ℓ encT) 1
      qR maxForwardJumps (if la then qR + (maxForwardJumps + 1) else qR) la)

@[expose] def fsPrgRedAuthAtomicExt (qR j : ℕ) :
    TwoStageCostedReduction AOpsExt (coinOnlyBaseIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
  compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (prgZeroMacroBundleExt ℓ C encT)
    (prgRedAuthProg
      (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
      (lIdeal C cpSC ℓ encT) 1 qR maxForwardJumps j)

@[expose] def fsMultiRedAuthAtomicExt (qR : ℕ) (la : Bool) :
    TwoStageCostedReduction AOpsExt (slotOtccaTargetIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
  compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) (multiMacroBundleExt ℓ C encT)
    (multiRedAuthProg
      (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
      (lIdeal C cpSC ℓ encT) 1
      qR maxForwardJumps (if la then qR + (maxForwardJumps + 1) else qR) la)

@[expose] def fsSlotSaltRedAtomicExt (qR j : ℕ) :=
  compilePureRed (slotOtccaCodec ℓ Pt) (slotSwMacroBundleExt ℓ C encT)
    (slotSaltRedProg
      C cpSC ℓ encT defaultIdOf 1 1
      (if CryptoGames.FSAEAD.Thm5.isLookaheadHop j then qR + (maxForwardJumps + 1) else qR)
      (j / 2) qR)

@[expose] def fsLSaltRedAtomicExt :=
  compilePureRed (slotOtccaCodec ℓ Pt) (lSaltMacroBundleExt ℓ C encT)
    (lSaltRedProg
      C cpSC ℓ encT defaultIdOf 1 1)

@[expose] def fsSlotWireRedAtomicExt (qR j : ℕ) :=
  compilePureRed (slotOtccaCodec ℓ Pt) (slotSwMacroBundleExt ℓ C encT)
    (slotWireRedProg
      C cpSC ℓ encT defaultIdOf 1 1 (j / 2) qR)

@[expose] def fsLWireRedAtomicExt (qR : ℕ) :=
  compilePureRed (slotOtccaCodec ℓ Pt) (lWireMacroBundleExt ℓ C encT)
    (lWireRedProg
      C cpSC ℓ encT defaultIdOf 1 0 qR)

/-- **1. `dynFsPrgRedZeroExt` & `dynFsPrgRedZero`.** -/
@[expose] def dynFsPrgRedZeroExt (qR j : ℕ) :
    TwoStageCostedReduction AOpsExt (coinOnlyBaseIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
  guardTwoStageRed (ℓ < 10 ^ 6 ∧ j ≤ 2 * (qR + maxForwardJumps + 1))
    (fsPrgRedZeroAtomicExt (Pt := Pt) ℓ C encT qR j) .unit (.inl .none) .unit (.bool false)

@[expose, reducible] def dynFsPrgRedZero (qR j : ℕ) :=
  elimDynRed2 (LFs) (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR j)

/-- **2. `dynFsMultiRedExt` & `dynFsMultiRed`.** -/
@[expose] def dynFsMultiRedExt (qR : ℕ) (la : Bool) :
    TwoStageCostedReduction AOpsExt (slotOtccaTargetIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
  guardTwoStageRed (ℓ < 10 ^ 6)
    (fsMultiRedAtomicExt (Pt := Pt) ℓ C encT qR la) .unit (.inl .none) .unit (.bool false)

@[expose, reducible] def dynFsMultiRed (qR : ℕ) (la : Bool) :=
  elimDynRed2 (LFs) (dynFsMultiRedExt (Pt := Pt) ℓ C encT qR la)

/-- **3. `dynFsSlotSaltRedExt` & `dynFsSlotSaltRed`.** -/
@[expose] def dynFsSlotSaltRedExt (qR j : ℕ) :=
  if ℓ < 10 ^ 6 ∧ j ≤ 2 * (qR + maxForwardJumps + 1) then
    fsSlotSaltRedAtomicExt (Pt := Pt) ℓ C encT qR j
  else
    liftStaticRed ((fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).slotSaltRed j)

@[expose, reducible] def dynFsSlotSaltRed (qR j : ℕ) :=
  elimDynRed (LFs) (dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT qR j)

/-- **4. `dynFsLSaltRedExt` & `dynFsLSaltRed`.** -/
@[expose] def dynFsLSaltRedExt :=
  if ℓ < 10 ^ 6 then
    fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT
  else
    liftStaticRed (fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).lSaltRed

@[expose, reducible] def dynFsLSaltRed :=
  elimDynRed (LFs) (dynFsLSaltRedExt (Pt := Pt) ℓ C encT)

/-- **5. `dynFsSlotWireRedExt` & `dynFsSlotWireRed`.** -/
@[expose] def dynFsSlotWireRedExt (qR j : ℕ) :=
  if ℓ < 10 ^ 6 ∧ j ≤ 2 * (qR + maxForwardJumps + 1) then
    fsSlotWireRedAtomicExt (Pt := Pt) ℓ C encT qR j
  else
    liftStaticRed ((fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).slotWireRed j)

@[expose, reducible] def dynFsSlotWireRed (qR j : ℕ) :=
  elimDynRed (LFs) (dynFsSlotWireRedExt (Pt := Pt) ℓ C encT qR j)

/-- **6. `dynFsLWireRedExt` & `dynFsLWireRed`.** -/
@[expose] def dynFsLWireRedExt (qR : ℕ) :=
  if ℓ < 10 ^ 6 then
    fsLWireRedAtomicExt (Pt := Pt) ℓ C encT qR
  else
    liftStaticRed (fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).lWireRed

@[expose, reducible] def dynFsLWireRed (qR : ℕ) :=
  elimDynRed (LFs) (dynFsLWireRedExt (Pt := Pt) ℓ C encT qR)

/-- **7. `dynFsPrgRedAuthExt` & `dynFsPrgRedAuth`.** -/
@[expose] def dynFsPrgRedAuthExt (qR j : ℕ) :
    TwoStageCostedReduction AOpsExt (coinOnlyBaseIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool :=
  guardTwoStageRed (ℓ < 10 ^ 6 ∧ j ≤ 2 * (qR + maxForwardJumps + 1))
    (fsPrgRedAuthAtomicExt (Pt := Pt) ℓ C encT qR j) .unit (.inl .none) .unit (.bool false)

@[expose, reducible] def dynFsPrgRedAuth (qR j : ℕ) :=
  elimDynRed2 (LFs) (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR j)

/-- **8. `dynFsMultiRedAuthExt` & `dynFsMultiRedAuth`.** -/
@[expose] def dynFsMultiRedAuthExt (qR : ℕ) (la : Bool) :
    TwoStageCostedReduction AOpsExt (slotOtccaTargetIface ℓ Pt)
      (CryptoGames.FSAEAD.spec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt × CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) (Plain ℓ) (ℕ × LCt))
      (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
  guardTwoStageRed (ℓ < 10 ^ 6)
    (fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT qR la) .unit (.inl .none) .unit (.bool false)

@[expose, reducible] def dynFsMultiRedAuth (qR : ℕ) (la : Bool) :=
  elimDynRed2 (LFs) (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qR la)

/-! ### Shallow `castOpsR` / `castOps2R` identities and `...Ext_inst` theorems -/

private theorem castOpsE_op_via {S : Sig} (O₁ O₂ : Ops S)
    {fOp : O₁.Op → O₂.Op} {hDom : ∀ o, O₁.dom o = O₂.dom (fOp o)}
    {hCod : ∀ o, O₁.cod o = O₂.cod (fOp o)}
    {Γ : List (Ty S)} {o : O₁.Op} (a₀ b₀ : Ty S)
    {e₁ : Expr O₁ Γ a₀} {e₂ : Expr O₂ Γ a₀}
    (h : castOpsE fOp hDom hCod e₁ = e₂)
    (ha₁ : O₁.dom o = a₀) (ha₂ : O₂.dom (fOp o) = a₀)
    (hb₁ : O₁.cod o = b₀) (hb₂ : O₂.cod (fOp o) = b₀)
    {x₁ : Expr O₁ Γ b₀} {x₂ : Expr O₂ Γ b₀}
    (hx₁ : hb₁ ▸ Expr.op o (ha₁.symm ▸ e₁) = x₁)
    (hx₂ : hb₂ ▸ Expr.op (fOp o) (ha₂.symm ▸ e₂) = x₂) :
    castOpsE fOp hDom hCod x₁ = x₂ := by
  subst hx₁ hx₂ h
  have hcast : ∀ {a₁ a₂ b₁ b₂ : Ty S} (ha₁ : a₁ = a₀) (ha₂ : a₂ = a₀)
      (hb₁ : b₁ = b₀) (hb₂ : b₂ = b₀) (hd : a₁ = a₂) (hc : b₁ = b₂)
      (op₁ : Expr O₁ Γ a₁ → Expr O₁ Γ b₁) (op₂ : Expr O₂ Γ a₂ → Expr O₂ Γ b₂)
      (f : ∀ {t}, Expr O₁ Γ t → Expr O₂ Γ t)
      (hf : ∀ e, f (op₁ e) = hc.symm ▸ op₂ (hd ▸ f e)),
      f (hb₁ ▸ op₁ (ha₁.symm ▸ e₁)) = hb₂ ▸ op₂ (ha₂.symm ▸ f e₁) := by
    rintro _ _ _ _ rfl rfl rfl rfl hd hc _ _ _ hf
    cases hd; cases hc; exact hf e₁
  exact hcast ha₁ ha₂ hb₁ hb₂ (hDom o) (hCod o) (Expr.op o) (Expr.op (fOp o))
    (castOpsE fOp hDom hCod) (fun _ => rfl)

section CastSwOpsProofs

section CastSwOpsSimp
variable (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
  (idOf₁ idOf₂ : Party → IdentityKey)

private def swCastE {Γ t} (e : Expr (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) Γ t) :
    Expr (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂) Γ t :=
  castOpsE (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
    (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂) swOpMap
    (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂) e

private def swCastC {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t}
    (c : Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) I Γ t) :
    Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂) I Γ t :=
  castOpsC (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
    (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂) swOpMap
    (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂) c

local notation "cE" => swCastE ℓ C encT codec idOf₁ idOf₂
local notation "cC" => swCastC ℓ C encT codec idOf₁ idOf₂
local notation "cR" => castOpsR (O₁ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
  (O₂ := swOpsGen (Pt := Pt) ℓ C encT codec idOf₂) swOpMap
  (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂)
local notation "SW₁" => swOpsGen (Pt := Pt) ℓ C encT codec idOf₁
local notation "SW₂" => swOpsGen (Pt := Pt) ℓ C encT codec idOf₂
local notation "swAd" => CryptoGames.AEAD.Costed.slotAdTy Pt ℓ
local notation "swCt" => CryptoGames.AEAD.Costed.lctTy Pt ℓ

private theorem swCastC_intro {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T}
    {Γ t} {c₁ : Comp SW₁ I Γ t} {c₂ : Comp SW₂ I Γ t} (h : cC c₁ = c₂) :
    castOpsC (O₁ := SW₁) (O₂ := SW₂) swOpMap
      (swDomEqGen ℓ C encT codec idOf₁ idOf₂) (swCodEqGen ℓ C encT codec idOf₁ idOf₂) c₁ = c₂ := h

private theorem cE_op_sw {Γ : List _} (o : SwOpTy) (a₀ b₀) {e₁ : Expr SW₁ Γ a₀} {e₂ : Expr SW₂ Γ a₀}
    (h : cE e₁ = e₂) (ha₁ : (SW₁).dom o = a₀) (ha₂ : (SW₂).dom (swOpMap o) = a₀)
    (hb₁ : (SW₁).cod o = b₀) (hb₂ : (SW₂).cod (swOpMap o) = b₀)
    {x₁ : Expr SW₁ Γ b₀} {x₂ : Expr SW₂ Γ b₀}
    (hx₁ : hb₁ ▸ Expr.op (O := SW₁) o (ha₁.symm ▸ e₁) = x₁)
    (hx₂ : hb₂ ▸ Expr.op (O := SW₂) (swOpMap o) (ha₂.symm ▸ e₂) = x₂) :
    cE x₁ = x₂ :=
  castOpsE_op_via (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁)
    (swOpsGen (Pt := Pt) ℓ C encT codec idOf₂) a₀ b₀ h ha₁ ha₂ hb₁ hb₂ hx₁ hx₂

private theorem cE_encKE {Γ} mk a m :
    cE (encKE C codec ℓ encT idOf₁ 1 (Γ := Γ) mk a m) =
      encKE C codec ℓ encT idOf₂ 1 (cE mk) (cE a) (cE m) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inl .enc)
    (.prod (.base .msgKey) (.prod swAd (.base .plain))) swCt rfl rfl rfl rfl rfl rfl rfl
private theorem cE_decKE {Γ} mk a e :
    cE (decKE C codec ℓ encT idOf₁ 1 (Γ := Γ) mk a e) =
      decKE C codec ℓ encT idOf₂ 1 (cE mk) (cE a) (cE e) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inl .dec)
    (.prod (.base .msgKey) (.prod swAd swCt)) (.opt (.base .plain)) rfl rfl rfl rfl rfl rfl rfl
private theorem cE_encRE {Γ} s a m :
    cE (encRE C codec ℓ encT idOf₁ 1 (Γ := Γ) s a m) =
      encRE C codec ℓ encT idOf₂ 1 (cE s) (cE a) (cE m) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inr (.inl .enc))
    (.prod (.base .seed) (.prod swAd (.base .plain))) swCt rfl rfl rfl rfl rfl rfl rfl
private theorem cE_decRE {Γ} s a e :
    cE (decRE C codec ℓ encT idOf₁ 1 (Γ := Γ) s a e) =
      decRE C codec ℓ encT idOf₂ 1 (cE s) (cE a) (cE e) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inr (.inl .dec))
    (.prod (.base .seed) (.prod swAd swCt)) (.opt (.base .plain)) rfl rfl rfl rfl rfl rfl rfl
private theorem cE_saltOfE {Γ} a :
    cE (saltOfE C codec ℓ encT idOf₁ 1 (Γ := Γ) a) =
      saltOfE C codec ℓ encT idOf₂ 1 (cE a) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inl .saltOf)
    swAd (.base .salt) rfl rfl rfl rfl rfl rfl rfl
private theorem cE_eqADE {Γ} a₁ a₂ :
    cE (eqADE C codec ℓ encT idOf₁ 1 (Γ := Γ) a₁ a₂) =
      eqADE C codec ℓ encT idOf₂ 1 (cE a₁) (cE a₂) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inl .eqAD)
    (.prod swAd swAd) .bool rfl rfl rfl rfl rfl rfl rfl
private theorem cE_eqCE {Γ} e₁ e₂ :
    cE (eqCE C codec ℓ encT idOf₁ 1 (Γ := Γ) e₁ e₂) =
      eqCE C codec ℓ encT idOf₂ 1 (cE e₁) (cE e₂) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inl .eqC)
    (.prod swCt swCt) .bool rfl rfl rfl rfl rfl rfl rfl
private theorem cE_eqSaltE {Γ} s₁ s₂ :
    cE (eqSaltE C codec ℓ encT idOf₁ 1 (Γ := Γ) s₁ s₂) =
      eqSaltE C codec ℓ encT idOf₂ 1 (cE s₁) (cE s₂) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inl .eqSalt)
    (.prod (.base .salt) (.base .salt)) .bool rfl rfl rfl rfl rfl rfl rfl
private theorem cE_idsOfE {Γ} a :
    cE (idsOfE C codec ℓ encT idOf₁ 1 (Γ := Γ) a) =
      idsOfE C codec ℓ encT idOf₂ 1 (cE a) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inr (.inr .idsOf))
    swAd (.base .idKeys) rfl rfl rfl rfl rfl rfl rfl
private theorem cE_hdrOfE {Γ} a :
    cE (hdrOfE C codec ℓ encT idOf₁ 1 (Γ := Γ) a) =
      hdrOfE C codec ℓ encT idOf₂ 1 (cE a) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inr (.inr .hdrOf))
    swAd (.base .sigHdr) rfl rfl rfl rfl rfl rfl rfl
private theorem cE_eqHdrE {Γ} h₁ h₂ :
    cE (eqHdrE C codec ℓ encT idOf₁ 1 (Γ := Γ) h₁ h₂) =
      eqHdrE C codec ℓ encT idOf₂ 1 (cE h₁) (cE h₂) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inr (.inr .eqHdr))
    (.prod (.base .sigHdr) (.base .sigHdr)) .bool rfl rfl rfl rfl rfl rfl rfl
private theorem cE_fitPlainE {Γ} m :
    cE (fitPlainE C codec ℓ encT idOf₁ 1 (Γ := Γ) m) =
      fitPlainE C codec ℓ encT idOf₂ 1 (cE m) :=
  cE_op_sw ℓ C encT codec idOf₁ idOf₂ (.inr (.inr .fitPlainOp))
    (.base .rawBytes) (.base .plain) rfl rfl rfl rfl rfl rfl rfl

private theorem cE_var {Γ t} (v : Var Γ t) : cE (.var v) = .var v := rfl
private theorem cE_unit {Γ} : cE (.unit : Expr SW₁ Γ .unit) = .unit := rfl
private theorem cE_bool {Γ} (b : Bool) : cE (.bool b : Expr SW₁ Γ .bool) = .bool b := rfl
private theorem cE_nat {Γ} (n : ℕ) : cE (.nat n : Expr SW₁ Γ .nat) = .nat n := rfl
private theorem cE_add {Γ} (a b : Expr SW₁ Γ .nat) : cE (.add a b) = .add (cE a) (cE b) := rfl
private theorem cE_sub {Γ} (a b : Expr SW₁ Γ .nat) : cE (.sub a b) = .sub (cE a) (cE b) := rfl
private theorem cE_lt {Γ} (a b : Expr SW₁ Γ .nat) : cE (.lt a b) = .lt (cE a) (cE b) := rfl
private theorem cE_eqN {Γ} (a b : Expr SW₁ Γ .nat) : cE (.eqN a b) = .eqN (cE a) (cE b) := rfl
private theorem cE_not {Γ} (a : Expr SW₁ Γ .bool) : cE (.not a) = .not (cE a) := rfl
private theorem cE_and {Γ} (a b : Expr SW₁ Γ .bool) : cE (.and a b) = .and (cE a) (cE b) := rfl
private theorem cE_ite {Γ t} (c : Expr SW₁ Γ .bool) (a b : Expr SW₁ Γ t) :
    cE (.ite c a b) = .ite (cE c) (cE a) (cE b) := rfl
private theorem cE_pair {Γ t₁ t₂} (a : Expr SW₁ Γ t₁) (b : Expr SW₁ Γ t₂) :
    cE (.pair a b) = .pair (cE a) (cE b) := rfl
private theorem cE_fst {Γ t₁ t₂} (a : Expr SW₁ Γ (.prod t₁ t₂)) : cE (.fst a) = .fst (cE a) := rfl
private theorem cE_snd {Γ t₁ t₂} (a : Expr SW₁ Γ (.prod t₁ t₂)) : cE (.snd a) = .snd (cE a) := rfl
private theorem cE_inl {Γ t₁ t₂} (a : Expr SW₁ Γ t₁) :
    cE (.inl a : Expr SW₁ Γ (.sum t₁ t₂)) = .inl (cE a) := rfl
private theorem cE_inr {Γ t₁ t₂} (a : Expr SW₁ Γ t₂) :
    cE (.inr a : Expr SW₁ Γ (.sum t₁ t₂)) = .inr (cE a) := rfl
private theorem cE_none {Γ t} : cE (.none : Expr SW₁ Γ (.opt t)) = .none := rfl
private theorem cE_some {Γ t} (a : Expr SW₁ Γ t) : cE (.some a) = .some (cE a) := rfl
private theorem cE_caseOpt {Γ t u} (e : Expr SW₁ Γ (.opt t)) (n : Expr SW₁ Γ u)
    (s : Expr SW₁ (t :: Γ) u) : cE (.caseOpt e n s) = .caseOpt (cE e) (cE n) (cE s) := rfl
private theorem cE_caseSum {Γ t₁ t₂ u} (e : Expr SW₁ Γ (.sum t₁ t₂)) (l : Expr SW₁ (t₁ :: Γ) u)
    (r : Expr SW₁ (t₂ :: Γ) u) : cE (.caseSum e l r) = .caseSum (cE e) (cE l) (cE r) := rfl
private theorem cE_letE {Γ t u} (e : Expr SW₁ Γ t) (b : Expr SW₁ (t :: Γ) u) :
    cE (.letE e b) = .letE (cE e) (cE b) := rfl
private theorem cE_nil {Γ t} : cE (.nil : Expr SW₁ Γ (.list t)) = .nil := rfl
private theorem cE_cons {Γ t} (x : Expr SW₁ Γ t) (l : Expr SW₁ Γ (.list t)) :
    cE (.cons x l) = .cons (cE x) (cE l) := rfl
private theorem cE_len {Γ t} (l : Expr SW₁ Γ (.list t)) : cE (.len l) = .len (cE l) := rfl
private theorem cE_findB {Γ t} (K : ℕ) (l : Expr SW₁ Γ (.list t)) (p : Expr SW₁ (t :: Γ) .bool) :
    cE (.findB K l p) = .findB K (cE l) (cE p) := rfl
private theorem cE_tconst {Γ t} (a : Expr SW₁ Γ t) : cE (.tconst a) = .tconst (cE a) := rfl
private theorem cE_tget {Γ t} (m : Expr SW₁ Γ (.tbl t)) (i : Expr SW₁ Γ .nat) :
    cE (.tget m i) = .tget (cE m) (cE i) := rfl
private theorem cE_tset {Γ t} (m : Expr SW₁ Γ (.tbl t)) (i : Expr SW₁ Γ .nat) (a : Expr SW₁ Γ t) :
    cE (.tset m i a) = .tset (cE m) (cE i) (cE a) := rfl
private theorem cC_ret {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t}
    (e : Expr SW₁ Γ t) : cC (Comp.ret (I := I) e) = .ret (cE e) := rfl
private theorem cC_bind {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t u}
    (c : Comp SW₁ I Γ t) (k : Comp SW₁ I (t :: Γ) u) :
    cC (.bind c k) = .bind (cC c) (cC k) := rfl
private theorem cC_ite {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t}
    (b : Expr SW₁ Γ .bool) (c d : Comp SW₁ I Γ t) :
    cC (.ite b c d) = .ite (cE b) (cC c) (cC d) := rfl
private theorem cC_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t u}
    (e : Expr SW₁ Γ (.opt t)) (n : Comp SW₁ I Γ u) (s : Comp SW₁ I (t :: Γ) u) :
    cC (.caseOpt e n s) = .caseOpt (cE e) (cC n) (cC s) := rfl
private theorem cC_caseSum {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T}
    {Γ t₁ t₂ u} (e : Expr SW₁ Γ (.sum t₁ t₂)) (l : Comp SW₁ I (t₁ :: Γ) u)
    (r : Comp SW₁ I (t₂ :: Γ) u) : cC (.caseSum e l r) = .caseSum (cE e) (cC l) (cC r) := rfl
private theorem cC_sample {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ}
    (s : I.smp.Samp) (e : Expr SW₁ Γ (I.smp.sDom s)) :
    cC (Comp.sample (I := I) s e) = .sample s (cE e) := rfl
private theorem cC_query {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ}
    (g : I.Tag) (e : Expr SW₁ Γ (I.dom g)) : cC (Comp.query (I := I) g e) = .query g (cE e) := rfl
private theorem cC_iter {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t}
    (n : ℕ) (e : Expr SW₁ Γ t) (body : Comp SW₁ I (t :: Γ) t) :
    cC (Comp.iter (I := I) n e body) = .iter n (cE e) (cC body) := rfl

attribute [local irreducible] swCastE swCastC

private theorem ce_add {Γ} {a₁ b₁ : Expr SW₁ Γ .nat} {a₂ b₂ : Expr SW₂ Γ .nat}
    (ha : cE a₁ = a₂) (hb : cE b₁ = b₂) : cE (.add a₁ b₁) = .add a₂ b₂ := by rw [cE_add, ha, hb]
private theorem ce_sub {Γ} {a₁ b₁ : Expr SW₁ Γ .nat} {a₂ b₂ : Expr SW₂ Γ .nat}
    (ha : cE a₁ = a₂) (hb : cE b₁ = b₂) : cE (.sub a₁ b₁) = .sub a₂ b₂ := by rw [cE_sub, ha, hb]
private theorem ce_lt {Γ} {a₁ b₁ : Expr SW₁ Γ .nat} {a₂ b₂ : Expr SW₂ Γ .nat}
    (ha : cE a₁ = a₂) (hb : cE b₁ = b₂) : cE (.lt a₁ b₁) = .lt a₂ b₂ := by rw [cE_lt, ha, hb]
private theorem ce_eqN {Γ} {a₁ b₁ : Expr SW₁ Γ .nat} {a₂ b₂ : Expr SW₂ Γ .nat}
    (ha : cE a₁ = a₂) (hb : cE b₁ = b₂) : cE (.eqN a₁ b₁) = .eqN a₂ b₂ := by rw [cE_eqN, ha, hb]
private theorem ce_not {Γ} {a₁ : Expr SW₁ Γ .bool} {a₂ : Expr SW₂ Γ .bool}
    (ha : cE a₁ = a₂) : cE (.not a₁) = .not a₂ := by rw [cE_not, ha]
private theorem ce_and {Γ} {a₁ b₁ : Expr SW₁ Γ .bool} {a₂ b₂ : Expr SW₂ Γ .bool}
    (ha : cE a₁ = a₂) (hb : cE b₁ = b₂) : cE (.and a₁ b₁) = .and a₂ b₂ := by rw [cE_and, ha, hb]
private theorem ce_ite {Γ t} {c₁ : Expr SW₁ Γ .bool} {a₁ b₁ : Expr SW₁ Γ t}
    {c₂ : Expr SW₂ Γ .bool} {a₂ b₂ : Expr SW₂ Γ t}
    (hc : cE c₁ = c₂) (ha : cE a₁ = a₂) (hb : cE b₁ = b₂) :
    cE (.ite c₁ a₁ b₁) = .ite c₂ a₂ b₂ := by rw [cE_ite, hc, ha, hb]
private theorem ce_pair {Γ t₁ t₂} {a₁ : Expr SW₁ Γ t₁} {b₁ : Expr SW₁ Γ t₂}
    {a₂ : Expr SW₂ Γ t₁} {b₂ : Expr SW₂ Γ t₂}
    (ha : cE a₁ = a₂) (hb : cE b₁ = b₂) : cE (.pair a₁ b₁) = .pair a₂ b₂ := by rw [cE_pair, ha, hb]
private theorem ce_fst {Γ t₁ t₂} {a₁ : Expr SW₁ Γ (.prod t₁ t₂)} {a₂ : Expr SW₂ Γ (.prod t₁ t₂)}
    (ha : cE a₁ = a₂) : cE (.fst a₁) = .fst a₂ := by rw [cE_fst, ha]
private theorem ce_snd {Γ t₁ t₂} {a₁ : Expr SW₁ Γ (.prod t₁ t₂)} {a₂ : Expr SW₂ Γ (.prod t₁ t₂)}
    (ha : cE a₁ = a₂) : cE (.snd a₁) = .snd a₂ := by rw [cE_snd, ha]
private theorem ce_inl {Γ t₁ t₂} {a₁ : Expr SW₁ Γ t₁} {a₂ : Expr SW₂ Γ t₁}
    (ha : cE a₁ = a₂) : cE (.inl a₁ : Expr SW₁ Γ (.sum t₁ t₂)) = .inl a₂ := by rw [cE_inl, ha]
private theorem ce_inr {Γ t₁ t₂} {a₁ : Expr SW₁ Γ t₂} {a₂ : Expr SW₂ Γ t₂}
    (ha : cE a₁ = a₂) : cE (.inr a₁ : Expr SW₁ Γ (.sum t₁ t₂)) = .inr a₂ := by rw [cE_inr, ha]
private theorem ce_some {Γ t} {a₁ : Expr SW₁ Γ t} {a₂ : Expr SW₂ Γ t}
    (ha : cE a₁ = a₂) : cE (.some a₁) = .some a₂ := by rw [cE_some, ha]
private theorem ce_caseOpt {Γ t u} {e₁ : Expr SW₁ Γ (.opt t)} {n₁ : Expr SW₁ Γ u} {s₁ : Expr SW₁ (t :: Γ) u}
    {e₂ : Expr SW₂ Γ (.opt t)} {n₂ : Expr SW₂ Γ u} {s₂ : Expr SW₂ (t :: Γ) u}
    (he : cE e₁ = e₂) (hn : cE n₁ = n₂) (hs : cE s₁ = s₂) :
    cE (.caseOpt e₁ n₁ s₁) = .caseOpt e₂ n₂ s₂ := by rw [cE_caseOpt, he, hn, hs]
private theorem ce_caseSum {Γ t₁ t₂ u} {e₁ : Expr SW₁ Γ (.sum t₁ t₂)} {l₁ : Expr SW₁ (t₁ :: Γ) u}
    {r₁ : Expr SW₁ (t₂ :: Γ) u} {e₂ : Expr SW₂ Γ (.sum t₁ t₂)} {l₂ : Expr SW₂ (t₁ :: Γ) u}
    {r₂ : Expr SW₂ (t₂ :: Γ) u} (he : cE e₁ = e₂) (hl : cE l₁ = l₂) (hr : cE r₁ = r₂) :
    cE (.caseSum e₁ l₁ r₁) = .caseSum e₂ l₂ r₂ := by rw [cE_caseSum, he, hl, hr]
private theorem ce_letE {Γ t u} {e₁ : Expr SW₁ Γ t} {b₁ : Expr SW₁ (t :: Γ) u}
    {e₂ : Expr SW₂ Γ t} {b₂ : Expr SW₂ (t :: Γ) u} (he : cE e₁ = e₂) (hb : cE b₁ = b₂) :
    cE (.letE e₁ b₁) = .letE e₂ b₂ := by rw [cE_letE, he, hb]
private theorem ce_cons {Γ t} {x₁ : Expr SW₁ Γ t} {l₁ : Expr SW₁ Γ (.list t)}
    {x₂ : Expr SW₂ Γ t} {l₂ : Expr SW₂ Γ (.list t)} (hx : cE x₁ = x₂) (hl : cE l₁ = l₂) :
    cE (.cons x₁ l₁) = .cons x₂ l₂ := by rw [cE_cons, hx, hl]
private theorem ce_len {Γ t} {l₁ : Expr SW₁ Γ (.list t)} {l₂ : Expr SW₂ Γ (.list t)}
    (hl : cE l₁ = l₂) : cE (.len l₁) = .len l₂ := by rw [cE_len, hl]
private theorem ce_findB {Γ t} {K : ℕ} {l₁ : Expr SW₁ Γ (.list t)} {p₁ : Expr SW₁ (t :: Γ) .bool}
    {l₂ : Expr SW₂ Γ (.list t)} {p₂ : Expr SW₂ (t :: Γ) .bool} (hl : cE l₁ = l₂) (hp : cE p₁ = p₂) :
    cE (.findB K l₁ p₁) = .findB K l₂ p₂ := by rw [cE_findB, hl, hp]
private theorem ce_tconst {Γ t} {a₁ : Expr SW₁ Γ t} {a₂ : Expr SW₂ Γ t}
    (ha : cE a₁ = a₂) : cE (.tconst a₁) = .tconst a₂ := by rw [cE_tconst, ha]
private theorem ce_tget {Γ t} {m₁ : Expr SW₁ Γ (.tbl t)} {i₁ : Expr SW₁ Γ .nat}
    {m₂ : Expr SW₂ Γ (.tbl t)} {i₂ : Expr SW₂ Γ .nat} (hm : cE m₁ = m₂) (hi : cE i₁ = i₂) :
    cE (.tget m₁ i₁) = .tget m₂ i₂ := by rw [cE_tget, hm, hi]
private theorem ce_tset {Γ t} {m₁ : Expr SW₁ Γ (.tbl t)} {i₁ : Expr SW₁ Γ .nat} {a₁ : Expr SW₁ Γ t}
    {m₂ : Expr SW₂ Γ (.tbl t)} {i₂ : Expr SW₂ Γ .nat} {a₂ : Expr SW₂ Γ t}
    (hm : cE m₁ = m₂) (hi : cE i₁ = i₂) (ha : cE a₁ = a₂) :
    cE (.tset m₁ i₁ a₁) = .tset m₂ i₂ a₂ := by rw [cE_tset, hm, hi, ha]
private theorem ce_ite_prop {Γ t} {p : Prop} [Decidable p] {a₁ b₁ : Expr SW₁ Γ t}
    {a₂ b₂ : Expr SW₂ Γ t} (ha : cE a₁ = a₂) (hb : cE b₁ = b₂) :
    cE (if p then a₁ else b₁) = if p then a₂ else b₂ := by split_ifs <;> assumption
private theorem ce_encKE {Γ} {mk₁ a₁ m₁ mk₂ a₂ m₂}
    (h1 : cE mk₁ = mk₂) (h2 : cE a₁ = a₂) (h3 : cE m₁ = m₂) :
    cE (encKE C codec ℓ encT idOf₁ 1 (Γ := Γ) mk₁ a₁ m₁) =
      encKE C codec ℓ encT idOf₂ 1 mk₂ a₂ m₂ := by rw [cE_encKE, h1, h2, h3]
private theorem ce_decKE {Γ} {mk₁ a₁ e₁ mk₂ a₂ e₂}
    (h1 : cE mk₁ = mk₂) (h2 : cE a₁ = a₂) (h3 : cE e₁ = e₂) :
    cE (decKE C codec ℓ encT idOf₁ 1 (Γ := Γ) mk₁ a₁ e₁) =
      decKE C codec ℓ encT idOf₂ 1 mk₂ a₂ e₂ := by rw [cE_decKE, h1, h2, h3]
private theorem ce_encRE {Γ} {s₁ a₁ m₁ s₂ a₂ m₂}
    (h1 : cE s₁ = s₂) (h2 : cE a₁ = a₂) (h3 : cE m₁ = m₂) :
    cE (encRE C codec ℓ encT idOf₁ 1 (Γ := Γ) s₁ a₁ m₁) =
      encRE C codec ℓ encT idOf₂ 1 s₂ a₂ m₂ := by rw [cE_encRE, h1, h2, h3]
private theorem ce_decRE {Γ} {s₁ a₁ e₁ s₂ a₂ e₂}
    (h1 : cE s₁ = s₂) (h2 : cE a₁ = a₂) (h3 : cE e₁ = e₂) :
    cE (decRE C codec ℓ encT idOf₁ 1 (Γ := Γ) s₁ a₁ e₁) =
      decRE C codec ℓ encT idOf₂ 1 s₂ a₂ e₂ := by rw [cE_decRE, h1, h2, h3]
private theorem ce_saltOfE {Γ} {a₁ a₂} (h1 : cE a₁ = a₂) :
    cE (saltOfE C codec ℓ encT idOf₁ 1 (Γ := Γ) a₁) =
      saltOfE C codec ℓ encT idOf₂ 1 a₂ := by rw [cE_saltOfE, h1]
private theorem ce_eqADE {Γ} {a₁ b₁ a₂ b₂} (h1 : cE a₁ = a₂) (h2 : cE b₁ = b₂) :
    cE (eqADE C codec ℓ encT idOf₁ 1 (Γ := Γ) a₁ b₁) =
      eqADE C codec ℓ encT idOf₂ 1 a₂ b₂ := by rw [cE_eqADE, h1, h2]
private theorem ce_eqCE {Γ} {e₁ f₁ e₂ f₂} (h1 : cE e₁ = e₂) (h2 : cE f₁ = f₂) :
    cE (eqCE C codec ℓ encT idOf₁ 1 (Γ := Γ) e₁ f₁) =
      eqCE C codec ℓ encT idOf₂ 1 e₂ f₂ := by rw [cE_eqCE, h1, h2]
private theorem ce_eqSaltE {Γ} {s₁ t₁ s₂ t₂} (h1 : cE s₁ = s₂) (h2 : cE t₁ = t₂) :
    cE (eqSaltE C codec ℓ encT idOf₁ 1 (Γ := Γ) s₁ t₁) =
      eqSaltE C codec ℓ encT idOf₂ 1 s₂ t₂ := by rw [cE_eqSaltE, h1, h2]
private theorem ce_idsOfE {Γ} {a₁ a₂} (h1 : cE a₁ = a₂) :
    cE (idsOfE C codec ℓ encT idOf₁ 1 (Γ := Γ) a₁) =
      idsOfE C codec ℓ encT idOf₂ 1 a₂ := by rw [cE_idsOfE, h1]
private theorem ce_hdrOfE {Γ} {a₁ a₂} (h1 : cE a₁ = a₂) :
    cE (hdrOfE C codec ℓ encT idOf₁ 1 (Γ := Γ) a₁) =
      hdrOfE C codec ℓ encT idOf₂ 1 a₂ := by rw [cE_hdrOfE, h1]
private theorem ce_eqHdrE {Γ} {a₁ b₁ a₂ b₂} (h1 : cE a₁ = a₂) (h2 : cE b₁ = b₂) :
    cE (eqHdrE C codec ℓ encT idOf₁ 1 (Γ := Γ) a₁ b₁) =
      eqHdrE C codec ℓ encT idOf₂ 1 a₂ b₂ := by rw [cE_eqHdrE, h1, h2]
private theorem ce_fitPlainE {Γ} {m₁ m₂} (h1 : cE m₁ = m₂) :
    cE (fitPlainE C codec ℓ encT idOf₁ 1 (Γ := Γ) m₁) =
      fitPlainE C codec ℓ encT idOf₂ 1 m₂ := by rw [cE_fitPlainE, h1]
private theorem cc_ret {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t}
    {e₁ : Expr SW₁ Γ t} {e₂ : Expr SW₂ Γ t} (he : cE e₁ = e₂) :
    cC (Comp.ret (I := I) e₁) = .ret e₂ := by rw [cC_ret, he]
private theorem cc_bind {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t u}
    {c₁ : Comp SW₁ I Γ t} {k₁ : Comp SW₁ I (t :: Γ) u}
    {c₂ : Comp SW₂ I Γ t} {k₂ : Comp SW₂ I (t :: Γ) u}
    (hc : cC c₁ = c₂) (hk : cC k₁ = k₂) : cC (.bind c₁ k₁) = .bind c₂ k₂ := by rw [cC_bind, hc, hk]
private theorem cc_ite {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t}
    {b₁ : Expr SW₁ Γ .bool} {c₁ d₁ : Comp SW₁ I Γ t}
    {b₂ : Expr SW₂ Γ .bool} {c₂ d₂ : Comp SW₂ I Γ t}
    (hb : cE b₁ = b₂) (hc : cC c₁ = c₂) (hd : cC d₁ = d₂) :
    cC (.ite b₁ c₁ d₁) = .ite b₂ c₂ d₂ := by rw [cC_ite, hb, hc, hd]
private theorem cc_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t u}
    {e₁ : Expr SW₁ Γ (.opt t)} {n₁ : Comp SW₁ I Γ u} {s₁ : Comp SW₁ I (t :: Γ) u}
    {e₂ : Expr SW₂ Γ (.opt t)} {n₂ : Comp SW₂ I Γ u} {s₂ : Comp SW₂ I (t :: Γ) u}
    (he : cE e₁ = e₂) (hn : cC n₁ = n₂) (hs : cC s₁ = s₂) :
    cC (.caseOpt e₁ n₁ s₁) = .caseOpt e₂ n₂ s₂ := by rw [cC_caseOpt, he, hn, hs]
private theorem cc_caseSum {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T}
    {Γ t₁ t₂ u} {e₁ : Expr SW₁ Γ (.sum t₁ t₂)} {l₁ : Comp SW₁ I (t₁ :: Γ) u}
    {r₁ : Comp SW₁ I (t₂ :: Γ) u} {e₂ : Expr SW₂ Γ (.sum t₁ t₂)}
    {l₂ : Comp SW₂ I (t₁ :: Γ) u} {r₂ : Comp SW₂ I (t₂ :: Γ) u}
    (he : cE e₁ = e₂) (hl : cC l₁ = l₂) (hr : cC r₁ = r₂) :
    cC (.caseSum e₁ l₁ r₁) = .caseSum e₂ l₂ r₂ := by rw [cC_caseSum, he, hl, hr]
private theorem cc_sample {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ}
    {s : I.smp.Samp} {e₁ : Expr SW₁ Γ (I.smp.sDom s)} {e₂ : Expr SW₂ Γ (I.smp.sDom s)}
    (he : cE e₁ = e₂) : cC (Comp.sample (I := I) s e₁) = .sample s e₂ := by rw [cC_sample, he]
private theorem cc_query {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ}
    {g : I.Tag} {e₁ : Expr SW₁ Γ (I.dom g)} {e₂ : Expr SW₂ Γ (I.dom g)}
    (he : cE e₁ = e₂) : cC (Comp.query (I := I) g e₁) = .query g e₂ := by rw [cC_query, he]
private theorem cc_iter {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t}
    {n : ℕ} {e₁ : Expr SW₁ Γ t} {body₁ : Comp SW₁ I (t :: Γ) t}
    {e₂ : Expr SW₂ Γ t} {body₂ : Comp SW₂ I (t :: Γ) t}
    (he : cE e₁ = e₂) (hb : cC body₁ = body₂) :
    cC (Comp.iter (I := I) n e₁ body₁) = .iter n e₂ body₂ := by rw [cC_iter, he, hb]
private theorem cc_ite_prop {ι : Type} {T : OracleSpec ι} {I : Iface (saltWireSig Pt ℓ) T} {Γ t}
    {p : Prop} [Decidable p] {a₁ b₁ : Comp SW₁ I Γ t} {a₂ b₂ : Comp SW₂ I Γ t}
    (ha : cC a₁ = a₂) (hb : cC b₁ = b₂) :
    cC (if p then a₁ else b₁) = if p then a₂ else b₂ := by split_ifs <;> assumption

local syntax "sw_cast_close" : tactic
local macro_rules
  | `(tactic| sw_cast_close) =>
    `(tactic| (
      dsimp only [
        otImplEncC,
        otImplDecC,
        slotSaltEncC,
        slotSaltDecC,
        slotSaltInitC,
        slotKeyOfC,
        emptySaltSlotStE,
        lSaltRedProg,
        lSaltInitC,
        lSaltEncC,
        lSaltDecC,
        lSaltFinishC,
        lWireRedProg,
        lWireEncC,
        lWireDecC,
        lWireFinishC,
        wireSlotE,
        CryptoGames.Ratchet.LibsignalInst.Costed.orE,
        eqBoolE,
        leE,
        CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
        eqChalSomeE,
        isSlotChalSaltE,
        sampleSaltBoolC,
        sampleSaltIdealC,
        querySaltPrfC,
        sampleWireBoolC,
        queryWireEncC,
        queryWireDecC,
        sampleSlotIdealC,
        sampleSlotSeedC,
        sampleSlotMsgKeyC,
        querySlotEncC,
        querySlotDecC,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
        castOpsR, Bool.false_eq_true, ↓reduceIte]
      repeat (first
        | apply cE_var
        | apply cE_unit
        | apply cE_bool
        | apply cE_nat
        | apply cE_none
        | apply cE_nil
        | apply cc_ret
        | apply cc_bind
        | apply cc_ite
        | apply cc_caseOpt
        | apply cc_caseSum
        | apply cc_sample
        | apply cc_query
        | apply cc_iter
        | apply cc_ite_prop
        | apply ce_add
        | apply ce_sub
        | apply ce_lt
        | apply ce_eqN
        | apply ce_not
        | apply ce_and
        | apply ce_ite
        | apply ce_pair
        | apply ce_fst
        | apply ce_snd
        | apply ce_inl
        | apply ce_inr
        | apply ce_some
        | apply ce_caseOpt
        | apply ce_caseSum
        | apply ce_letE
        | apply ce_cons
        | apply ce_len
        | apply ce_findB
        | apply ce_tconst
        | apply ce_tget
        | apply ce_tset
        | apply ce_ite_prop
        | apply ce_encKE
        | apply ce_decKE
        | apply ce_encRE
        | apply ce_decRE
        | apply ce_saltOfE
        | apply ce_eqADE
        | apply ce_eqCE
        | apply ce_eqSaltE
        | apply ce_idsOfE
        | apply ce_hdrOfE
        | apply ce_eqHdrE
        | apply ce_fitPlainE)))

private theorem castOpsC_slotSaltEncC (b : Bool) (qR : ℕ) {Γ} :
    cC (slotSaltEncC (Pt := Pt) C codec ℓ encT idOf₁ 1 1 b qR (Γ := Γ)) =
      slotSaltEncC (Pt := Pt) C codec ℓ encT idOf₂ 1 1 b qR (Γ := Γ) := by
  sw_cast_close

private theorem castOpsC_slotSaltDecC (nf b : Bool) (qR : ℕ) {Γ} :
    cC (slotSaltDecC (Pt := Pt) C codec ℓ encT idOf₁ 1 1 nf b qR (Γ := Γ)) =
      slotSaltDecC (Pt := Pt) C codec ℓ encT idOf₂ 1 1 nf b qR (Γ := Γ) := by
  cases nf <;> sw_cast_close

private theorem castOpsC_slotRedHandleC {slTy srTy} (k : ℕ)
    {encL₁ : ∀ {Γ}, Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (slotOtccaIface C codec ℓ encT 1) (slTy :: .prod swAd (.base .plain) :: Γ) (.prod (.opt swCt) slTy)}
    {decL₁ : ∀ {Γ}, Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (slotOtccaIface C codec ℓ encT 1) (slTy :: .prod swAd swCt :: Γ) (.prod (.opt (.base .plain)) slTy)}
    {encR₁ : ∀ {Γ}, Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (slotOtccaIface C codec ℓ encT 1) (srTy :: .prod swAd (.base .plain) :: Γ) (.prod (.opt swCt) srTy)}
    {decR₁ : ∀ {Γ}, Comp (swOpsGen (Pt := Pt) ℓ C encT codec idOf₁) (slotOtccaIface C codec ℓ encT 1) (srTy :: .prod swAd swCt :: Γ) (.prod (.opt (.base .plain)) srTy)}
    {encL₂ decL₂ encR₂ decR₂}
    (hEncL : ∀ {Γ}, cC (encL₁ (Γ := Γ)) = encL₂ (Γ := Γ))
    (hDecL : ∀ {Γ}, cC (decL₁ (Γ := Γ)) = decL₂ (Γ := Γ))
    (hEncR : ∀ {Γ}, cC (encR₁ (Γ := Γ)) = encR₂ (Γ := Γ))
    (hDecR : ∀ {Γ}, cC (decR₁ (Γ := Γ)) = decR₂ (Γ := Γ)) :
    cC (slotRedHandleC C codec ℓ encT idOf₁ 1 1 k encL₁ decL₁ encR₁ decR₁) =
      slotRedHandleC C codec ℓ encT idOf₂ 1 1 k encL₂ decL₂ encR₂ decR₂ := by
  dsimp only [slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC, querySlotDecC, leE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  repeat (first
    | apply cE_var
    | apply cE_nat
    | apply cc_ret
    | apply cc_bind
    | apply cc_ite
    | apply cc_caseSum
    | apply cc_query
    | apply ce_lt
    | apply ce_eqN
    | apply ce_not
    | apply ce_and
    | apply ce_pair
    | apply ce_fst
    | apply ce_snd
    | apply ce_inl
    | apply ce_inr
    | apply ce_tget
    | apply ce_tset
    | exact hEncL
    | exact hDecL
    | exact hEncR
    | exact hDecR)

private theorem castOpsR_slotSaltRedProg_gen (N k qR : ℕ) :
    cR (slotSaltRedProg C codec ℓ encT idOf₁ 1 1 N k qR) =
      slotSaltRedProg C codec ℓ encT idOf₂ 1 1 N k qR :=
  mkCostedReduction_eq (by apply swCastC_intro; sw_cast_close)
    (swCastC_intro ℓ C encT codec idOf₁ idOf₂ (castOpsC_slotRedHandleC ℓ C encT codec idOf₁ idOf₂ k
      (fun {_} => by sw_cast_close) (fun {_} => by sw_cast_close)
      (castOpsC_slotSaltEncC ℓ C encT codec idOf₁ idOf₂ false qR)
      (castOpsC_slotSaltDecC ℓ C encT codec idOf₁ idOf₂ false false qR)))
    rfl

private theorem castOpsR_lSaltRedProg_gen :
    cR (lSaltRedProg (Pt := Pt) C codec ℓ encT idOf₁ 1 1) =
      lSaltRedProg (Pt := Pt) C codec ℓ encT idOf₂ 1 1 :=
  mkCostedReduction_eq (by apply swCastC_intro; sw_cast_close)
    (congrArg₂ (Comp.caseSum (.var (.succ .zero)))
      (by apply swCastC_intro; sw_cast_close) (by apply swCastC_intro; sw_cast_close))
    (by apply swCastC_intro; sw_cast_close)

private theorem castOpsR_slotWireRedProg_gen (k qR : ℕ) :
    cR (slotWireRedProg C codec ℓ encT idOf₁ 1 1 k qR) =
      slotWireRedProg C codec ℓ encT idOf₂ 1 1 k qR :=
  mkCostedReduction_eq rfl
    (swCastC_intro ℓ C encT codec idOf₁ idOf₂ (castOpsC_slotRedHandleC ℓ C encT codec idOf₁ idOf₂ k
      (castOpsC_slotSaltEncC ℓ C encT codec idOf₁ idOf₂ false qR)
      (castOpsC_slotSaltDecC ℓ C encT codec idOf₁ idOf₂ true false qR)
      (castOpsC_slotSaltEncC ℓ C encT codec idOf₁ idOf₂ true qR)
      (castOpsC_slotSaltDecC ℓ C encT codec idOf₁ idOf₂ false true qR)))
    rfl

private theorem castOpsR_lWireRedProg_gen (qR : ℕ) :
    cR (lWireRedProg (Pt := Pt) C codec ℓ encT idOf₁ 1 0 qR) =
      lWireRedProg (Pt := Pt) C codec ℓ encT idOf₂ 1 0 qR :=
  mkCostedReduction_eq (by apply swCastC_intro; sw_cast_close)
    (congrArg₂ (Comp.caseSum (.var (.succ .zero)))
      (by apply swCastC_intro; sw_cast_close) (by apply swCastC_intro; sw_cast_close))
    (by apply swCastC_intro; sw_cast_close)

end CastSwOpsSimp

end CastSwOpsProofs

private theorem instDynRed2_hyb_guard {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface _ T} {I₂ : Iface ASig T} {Cd₁ : GameCodec _ _} {rIn₁ : Ty _}
    (idA idB : IdentityKey) (cond : Prop) [Decidable cond]
    (sM : (s : I₁.smp.Samp) → Comp AOps I₂ [mapTy hybBaseTy (I₁.smp.sDom s)] (mapTy hybBaseTy (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) → Comp AOps I₂ [mapTy hybBaseTy (I₁.dom g)] (mapTy hybBaseTy (I₁.cod g)))
    (R₁ : TwoStageCostedReduction (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) I₁ _ Cd₁ rIn₁ .unit .bool .unit .unit .bool)
    (R₂ : TwoStageCostedReduction (hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB)) I₁ _ Cd₁ rIn₁ .unit .bool .unit .unit .bool)
    (hCast : castOps2R hybOpMap (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB)) R₁ = R₂)
    (hQ : mapTy hybBaseTy Cd₁.Q = (fsaeadRatchetCodec ℓ Pt).Q := by rfl)
    (hR : mapTy hybBaseTy Cd₁.R = (fsaeadRatchetCodec ℓ Pt).R := by rfl) :
    instDynRed2 (LFs) idA idB
        (guardTwoStageRed cond
          (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
            ⟨hybBaseTy, hybToDen, hybOpMacroExt ℓ C encT, fun s => liftStaticC (sM s), fun g => liftStaticC (qM g)⟩ R₁ hQ hR)
          .unit (.inl .none) .unit (.bool false)) =
      guardTwoStageRed cond
        (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          ⟨hybBaseTy, hybToDen, hybOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB), sM, qM⟩ R₂ hQ hR)
        .unit (.inl .none) .unit (.bool false) :=
  (instDynRed2_guardTwoStageRed (Cd := fsaeadRatchetCodec ℓ Pt) (LFs) cond idA idB _
      (.unit : Expr AOps [] .unit) (.inl .none : Expr AOps [] (fsaeadRatchetCodec ℓ Pt).R)
      (.unit : Expr AOps [] .unit) (.bool false : Expr AOps [] .bool)).trans
    (congrArg (fun R => guardTwoStageRed cond R .unit (.inl .none) .unit (.bool false))
      ((instDynRed2_compilePureTwoStageRed
        (O₁ := hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) (O₁' := hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
        hybOpMap (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB))
        (LFs) idA idB hybBaseTy hybToDen _ _ _ _ _ _
        (instDynExpr_hybOpMacroExt ℓ C encT idA idB) (fsaeadRatchetCodec ℓ Pt)
        (fun _ => instDynComp_liftStaticC _ _ _ _) (fun _ => instDynComp_liftStaticC _ _ _ _) R₁ hQ hR).trans
        (congrArg (fun R => compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt) _ R hQ hR) hCast)))

private theorem instDynRed_sw_ite {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface _ T} {I₂ : Iface ASig T} {Cd₁ : GameCodec _ _} {rIn₁ : Ty _}
    (idA idB : IdentityKey) (cond : Prop) [Decidable cond]
    (sM : (s : I₁.smp.Samp) → Comp AOps I₂ [mapTy swBaseTy (I₁.smp.sDom s)] (mapTy swBaseTy (I₁.smp.sTy s)))
    (qM : (g : I₁.Tag) → Comp AOps I₂ [mapTy swBaseTy (I₁.dom g)] (mapTy swBaseTy (I₁.cod g)))
    (R₁ : CostedReduction (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) I₁ _ Cd₁ rIn₁ .unit .bool .bool)
    (R₂ : CostedReduction (swOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB)) I₁ _ Cd₁ rIn₁ .unit .bool .bool)
    (Rdef : CostedReduction AOps I₂ _ (slotOtccaCodec ℓ Pt) (mapTy swBaseTy rIn₁) .unit .bool .bool)
    (hCast : castOpsR swOpMap (swDomEq ℓ C encT (idsOf idA idB)) (swCodEq ℓ C encT (idsOf idA idB)) R₁ = R₂)
    (hQ : mapTy swBaseTy Cd₁.Q = (slotOtccaCodec ℓ Pt).Q := by rfl)
    (hR : mapTy swBaseTy Cd₁.R = (slotOtccaCodec ℓ Pt).R := by rfl) :
    instDynRed (LFs) idA idB
        (if cond then compilePureRed (slotOtccaCodec ℓ Pt)
            ⟨swBaseTy, swToDen, swOpMacroExt ℓ C encT, fun s => liftStaticC (sM s), fun g => liftStaticC (qM g)⟩ R₁ hQ hR
          else liftStaticRed Rdef) =
      if cond then compilePureRed (slotOtccaCodec ℓ Pt)
          ⟨swBaseTy, swToDen, swOpMacro (Pt := Pt) C ℓ encT (idsOf idA idB), sM, qM⟩ R₂ hQ hR
        else Rdef := by
  split_ifs
  · exact (instDynRed_compilePureRed
      (O₁ := swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) (O₁' := swOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
      swOpMap (swDomEq ℓ C encT (idsOf idA idB)) (swCodEq ℓ C encT (idsOf idA idB))
      (LFs) idA idB swBaseTy swToDen _ _ _ _ _ _
      (instDynExpr_swOpMacroExt ℓ C encT idA idB) (slotOtccaCodec ℓ Pt)
      (fun _ => instDynComp_liftStaticC _ _ _ _) (fun _ => instDynComp_liftStaticC _ _ _ _) R₁ hQ hR).trans
      (congrArg (fun R => compilePureRed (slotOtccaCodec ℓ Pt) _ R hQ hR) hCast)
  · exact instDynRed_liftStaticRed _ _ _ _

theorem dynFsPrgRedZeroExt_inst_fs (idA idB : IdentityKey) (qR j : ℕ) :
    instDynRed2 (LFs) idA idB (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT qR j) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).prgRedZero j :=
  instDynRed2_hyb_guard ℓ C encT idA idB _ _ _ _ _
    (castOps2R_prgRedZeroProg_poly (lAeadR C cpSC ℓ encT defaultIdOf)
      (lAeadR C cpSC ℓ encT (idsOf idA idB)) (lChainPRG C.F)
      (lIdeal C cpSC ℓ encT) qR maxForwardJumps j)

theorem dynFsMultiRedExt_inst_fs (idA idB : IdentityKey) (qR : ℕ) (la : Bool) :
    instDynRed2 (LFs) idA idB (dynFsMultiRedExt (Pt := Pt) ℓ C encT qR la) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).multiRed la :=
  instDynRed2_hyb_guard ℓ C encT idA idB _ _ _ _ _
    (castOps2R_multiRedProg_poly (lAeadR C cpSC ℓ encT defaultIdOf)
      (lAeadR C cpSC ℓ encT (idsOf idA idB)) (lChainPRG C.F)
      (lIdeal C cpSC ℓ encT) qR maxForwardJumps _ la)

theorem dynFsPrgRedAuthExt_inst_fs (idA idB : IdentityKey) (qR j : ℕ) :
    instDynRed2 (LFs) idA idB (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT qR j) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).prgRedAuth j :=
  instDynRed2_hyb_guard ℓ C encT idA idB _ _ _ _ _
    (castOps2R_prgRedAuthProg_poly (lAeadR C cpSC ℓ encT defaultIdOf)
      (lAeadR C cpSC ℓ encT (idsOf idA idB)) (lChainPRG C.F)
      (lIdeal C cpSC ℓ encT) qR maxForwardJumps j)

theorem dynFsMultiRedAuthExt_inst_fs (idA idB : IdentityKey) (qR : ℕ) (la : Bool) :
    instDynRed2 (LFs) idA idB (dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT qR la) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).multiRedAuth la :=
  instDynRed2_hyb_guard ℓ C encT idA idB _ _ _ _ _
    (castOps2R_multiRedAuthProg_poly (lAeadR C cpSC ℓ encT defaultIdOf)
      (lAeadR C cpSC ℓ encT (idsOf idA idB)) (lChainPRG C.F)
      (lIdeal C cpSC ℓ encT) qR maxForwardJumps _ la)

theorem dynFsSlotSaltRedExt_inst_fs (idA idB : IdentityKey) (qR j : ℕ) :
    instDynRed (LFs) idA idB (dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT qR j) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).slotSaltRed j :=
  instDynRed_sw_ite ℓ C encT idA idB _ _ _ _ _ _
    (castOpsR_slotSaltRedProg_gen ℓ C encT cpSC defaultIdOf (idsOf idA idB) _ (j / 2) qR)

theorem dynFsLSaltRedExt_inst_fs (idA idB : IdentityKey) (qR : ℕ) :
    instDynRed (LFs) idA idB (dynFsLSaltRedExt (Pt := Pt) ℓ C encT) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).lSaltRed :=
  instDynRed_sw_ite ℓ C encT idA idB _ _ _ _ _ _
    (castOpsR_lSaltRedProg_gen ℓ C encT cpSC defaultIdOf (idsOf idA idB))

theorem dynFsSlotWireRedExt_inst_fs (idA idB : IdentityKey) (qR j : ℕ) :
    instDynRed (LFs) idA idB (dynFsSlotWireRedExt (Pt := Pt) ℓ C encT qR j) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).slotWireRed j :=
  instDynRed_sw_ite ℓ C encT idA idB _ _ _ _ _ _
    (castOpsR_slotWireRedProg_gen ℓ C encT cpSC defaultIdOf (idsOf idA idB) (j / 2) qR)

theorem dynFsLWireRedExt_inst_fs (idA idB : IdentityKey) (qR : ℕ) :
    instDynRed (LFs) idA idB (dynFsLWireRedExt (Pt := Pt) ℓ C encT qR) =
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB) qR).lWireRed :=
  instDynRed_sw_ite ℓ C encT idA idB _ _ _ _ _ _
    (castOpsR_lWireRedProg_gen ℓ C encT cpSC defaultIdOf (idsOf idA idB) qR)

end CastInstProofs

end MacroBundles

/-! ### Pre-lift and post-lift `RedOps` / `Red2Ops` for Group 4A (`fsPreOpB`, `fsPreOpB0`, `fsOpB`, `fsOpB0`) -/

private theorem fsPreOpB0_imp_fsPreOpB' (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : fsPreOpB0 C encT o) : fsPreOpB C encT o := by
  rcases o with o₁ | _
  · cases o₁ <;> first | rfl | exact h
  · trivial

private theorem fsPreOpB0_pureLift (p : AtomicPureOp)
    (hp : p = .idKeySerialize ∨ p = .bytesCat 33 33) :
    ExprOps (fsPreOpB0 (ℓ := ℓ) (Pt := Pt) C encT)
      ((LFs).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩

private theorem fsPreOpB_pureLift (p : AtomicPureOp)
    (hp : p = .idKeySerialize ∨ p = .bytesCat 33 33) :
    ExprOps (fsPreOpB (ℓ := ℓ) (Pt := Pt) C encT)
      ((LFs).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) :=
  ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (fsPreOpB0_pureLift ℓ C encT p hp)

private theorem tblPostOps_fsTblAdv' {ιW : Type} (W : OracleSpec ιW)
    {P : (atomicFsOps ℓ Pt C encT).Op → Prop} : TblPostOps P (fsTblAdv ℓ Pt C encT W) := by
  rintro (o | o | o) h
  · exact nomatch h
  · cases o; trivial
  · cases o <;> trivial

private theorem tblPostOps_fsTblCoin' {P : (atomicFsOps ℓ Pt C encT).Op → Prop} :
    TblPostOps P (fsTblCoin ℓ Pt C encT) := by
  rintro (o | o | o) h
  · exact nomatch h
  · cases o; trivial
  · cases o <;> trivial

private theorem fsPreOp_to_lift' {ιT : Type} {T : OracleSpec ιT} {tbl : OpQTbl AOps T}
    {P₁ P₂ : (atomicFsOps ℓ Pt C encT).Op → Prop}
    (hInl : ∀ o₁, P₁ (.inl o₁) → P₂ (.inl o₁))
    (hSome : ∀ o₂, (tbl (.inr o₂)).isSome = true)
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : P₁ o) :
    (tbl o).isSome = true ∨ P₂ o := by
  rcases o with o₁ | o₂
  · exact Or.inr (hInl o₁ h)
  · exact Or.inl (hSome o₂)

private theorem redOps_lift1Adv_gen {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {Cd : GameCodec ASig G} {rIn aIn : Ty ASig} (J : Iface ASig (unifSpec + W)) (f : SampFn J)
    (P₁ P₂ : (atomicFsOps ℓ Pt C encT).Op → Prop)
    (hInl : ∀ o₁, P₁ (.inl o₁) → P₂ (.inl o₁))
    (R : CostedReduction AOps J G Cd rIn aIn .bool .bool) (hR : RedOps P₁ R) :
    RedOps P₂ (fsLiftRest1 ℓ Pt C encT W (reSampI J f) (reSampR f R)) := by
  have h1 := redOps_reSampR f R hR
  have hM := fsPreOp_to_lift' ℓ C encT (tbl := fsTblAdv ℓ Pt C encT W) hInl
    (fun | .inl ⟨⟩ => rfl | .inr o₃ => by cases o₃ <;> rfl)
  exact redOps_inlRed _ _ _ (redOps_liftRed (tblPostOps_fsTblAdv' ℓ C encT W) _
    ⟨CompOps.mono hM _ h1.1, CompOps.mono hM _ h1.2.1, CompOps.mono hM _ h1.2.2⟩)

private theorem red2Ops_lift2Adv_dyn {ιW κ : Type} (W : OracleSpec ιW) {G : OracleSpec κ}
    {Cd : GameCodec ASig G} {rIn aIn : Ty ASig} (J : Iface ASig (unifSpec + W)) (f : SampFn J)
    (R : TwoStageCostedReduction AOps J G Cd rIn aIn .bool .unit .unit .bool)
    (hR : Red2Ops (fsPreOpB C encT) R) :
    Red2Ops fsOpB (fsLiftRest2 ℓ Pt C encT W (reSampI J f) (reSampR2 f R)) := by
  have h1 := red2Ops_reSampR2 f R hR
  have hM := fsPreOp_to_lift' ℓ C encT (tbl := fsTblAdv ℓ Pt C encT W) (P₁ := fsPreOpB C encT)
    (P₂ := fsOpB) (fun _ h => h) (fun | .inl ⟨⟩ => rfl | .inr o₃ => by cases o₃ <;> rfl)
  exact red2Ops_inlRed2 _ _ _ (red2Ops_liftRed2 (tblPostOps_fsTblAdv' ℓ C encT W) _
    ⟨CompOps.mono hM _ h1.1, CompOps.mono hM _ h1.2.1, CompOps.mono hM _ h1.2.2.1,
     CompOps.mono hM _ h1.2.2.2.1, CompOps.mono hM _ h1.2.2.2.2.1, CompOps.mono hM _ h1.2.2.2.2.2⟩)

private theorem red2Ops_lift2Coin_dyn [BitCodec Pt] {w : ℕ} (hw : 0 < w) {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec ASig G} {rIn aIn : Ty ASig}
    (R : TwoStageCostedReduction AOps (coinOnlyBaseIface ℓ Pt) G Cd rIn aIn .bool .unit .unit .bool)
    (hR : Red2Ops (fsPreOpB C encT) R) :
    Red2Ops fsOpB (fsLiftCoin2R ℓ Pt C encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) R)) := by
  have h1 := red2Ops_reSampR2 (fsSampFn ℓ Pt w hw) R hR
  have hM := fsPreOp_to_lift' ℓ C encT (tbl := fsTblCoin ℓ Pt C encT) (P₁ := fsPreOpB C encT)
    (P₂ := fsOpB) (fun _ h => h) (fun | .inl ⟨⟩ => rfl | .inr o₃ => by cases o₃ <;> rfl)
  exact red2Ops_inlRed2 _ _ _ (red2Ops_liftRed2 (tblPostOps_fsTblCoin' ℓ C encT) _
    ⟨CompOps.mono hM _ h1.1, CompOps.mono hM _ h1.2.1, CompOps.mono hM _ h1.2.2.1,
     CompOps.mono hM _ h1.2.2.2.1, CompOps.mono hM _ h1.2.2.2.2.1, CompOps.mono hM _ h1.2.2.2.2.2⟩)

private theorem exprOps_pkLit' {Γ : List (Ty ASig)} (pk : PublicKey) :
    ExprOps (fsPreOpB0 C encT) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, Computational.Proofs.WordRAM.Compile.CompMFTable.compLitK, vecU8,
    CryptoVerification.E2E.toU8, pk.bytes.toList_length]

private theorem exprOps_idKeyLit' {Γ : List (Ty ASig)} (ik : IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩
  show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, Computational.Proofs.WordRAM.Compile.CompMFTable.compLitK, vecU8,
    CryptoVerification.E2E.toU8, ik.publicKey.bytes.toList_length]

private theorem exprOps_lIds' (idOf : Party → IdentityKey) {Γ : List (Ty ASig)}
    (tE : Expr AOps Γ .nat) (ht : ExprOps (fsPreOpB0 C encT) tE) :
    ExprOps (fsPreOpB0 C encT) (lIdsExpr ℓ Pt C encT idOf tE) := by
  refine ⟨⟨ht, trivial⟩, ⟨?_, trivial⟩, ⟨?_, trivial⟩⟩ <;>
    (show compMFOpB (.bytesLit 66 _) = true
     simp [compMFOpB, Computational.Proofs.WordRAM.Compile.CompMFTable.compLitK])

private theorem exprOps_aeadKEnc' (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr, opPure, opSym, opPtEncPk, ExprOps]
  repeat' first | exact exprOps_pkLit' ℓ C encT _ | exact exprOps_idKeyLit' ℓ C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem exprOps_aeadKDec' (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB C encT) (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, opPure, opSym, ExprOps]
  repeat' first | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (exprOps_idKeyLit' ℓ C encT _) | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem exprOps_signalEncodeSerOnly' :
    ExprOps (fsPreOpB0 C encT)
      (Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr ℓ Pt C encT) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr, opPure, opSym, ExprOps]
  repeat' first | exact exprOps_idKeyLit' ℓ C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial

local syntax "fs_pre_ops" : tactic
local macro_rules
  | `(tactic| fs_pre_ops) =>
    `(tactic| (
      try dsimp only [aeadREncExpr, aeadRDecExpr, chainGenExpr, lHeaderExpr,
        eqSlotAdExpr, eqFig8PubAdExpr, eqWireSaltCtExpr, eqWireSignalHdrExpr, saltOfSlotAdExpr,
        eqPlainExpr, eqSaltExpr, fitPlainExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
        opPure, opSym, opPtEncPk]
      try dsimp only [CompOps, ExprOps]
      repeat' first
        | exact (exprOps_renameM (aeadKEncExpr _ _ _ _ _) _).2 (exprOps_aeadKEnc' _ _ _ _)
        | exact (exprOps_renameM (aeadKDecExpr _ _ _ _ _) _).2 (exprOps_aeadKDec' _ _ _ _)
        | exact exprOps_aeadKEnc' _ _ _ _
        | exact exprOps_aeadKDec' _ _ _ _
        | exact exprOps_pkLit' _ _ _ _
        | exact exprOps_idKeyLit' _ _ _ _
        | exact exprOps_lIds' _ _ _ _ _ trivial
        | (dsimp only [Expr.renameM]; try dsimp only [ExprOps]; trivial)
        | refine ⟨?_, ?_⟩
        | rfl
        | trivial))

private theorem exprOps_hybOpMacro' [DecidableEq Pt] (idOf : Party → IdentityKey) :
    ∀ o, ExprOps (fsPreOpB C encT) (hybOpMacro (Pt := Pt) C ℓ encT idOf o)
  | .inl () => by
      apply ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT)
      change ExprOps _ (chainGenExpr ℓ Pt C encT (.snd (.var .zero))); fs_pre_ops
  | .inr .enc => ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _
      (by exact (by fs_pre_ops : ExprOps (fsPreOpB0 C encT) (aeadREncExpr ℓ Pt C encT idOf)))
  | .inr .dec => by exact (by fs_pre_ops : ExprOps (fsPreOpB C encT) (aeadRDecExpr ℓ Pt C encT idOf))
  | .inr .saltOf | .inr .eqSalt => trivial
  | .inr .eqAD => by
      apply ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT)
      change ExprOps _ (eqFig8PubAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))); fs_pre_ops
  | .inr .eqM => ⟨rfl, trivial, trivial⟩
  | .inr .eqC => by
      apply ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT)
      change ExprOps _ (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))); fs_pre_ops

private theorem exprOps_swOpMacro0' [DecidableEq Pt] (idOf : Party → IdentityKey) :
    ∀ o, (match o with | .inl .dec | .inr (.inl .dec) => false | _ => true) = true →
    ExprOps (fsPreOpB0 C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o)
  | .inl .dec, ho | .inr (.inl .dec), ho => absurd ho Bool.false_ne_true
  | .inl .enc, _ => exprOps_aeadKEnc' ℓ C encT idOf
  | .inr (.inl .enc), _ => by exact (by fs_pre_ops : ExprOps (fsPreOpB0 C encT) (aeadREncExpr ℓ Pt C encT idOf))
  | .inl .saltOf, _ | .inr (.inl .saltOf), _ => trivial
  | .inl .eqAD, _ | .inr (.inl .eqAD), _ => by
      change ExprOps _ (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))); fs_pre_ops
  | .inl .eqM, _ | .inr (.inl .eqM), _ => ⟨rfl, trivial, trivial⟩
  | .inl .eqC, _ | .inr (.inl .eqC), _ => by
      change ExprOps _ (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))); fs_pre_ops
  | .inl .eqSalt, _ | .inr (.inl .eqSalt), _ => ⟨rfl, trivial, trivial⟩
  | .inr (.inr .idsOf), _ => exprOps_lIds' ℓ C encT idOf _ trivial
  | .inr (.inr .hdrOf), _ => by
      change ExprOps _ (lHeaderExpr ℓ Pt C encT (.var .zero)); fs_pre_ops
  | .inr (.inr .eqHdr), _ => by
      change ExprOps _ (eqWireSignalHdrExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))); fs_pre_ops
  | .inr (.inr .fitPlainOp), _ => by
      change ExprOps _ (fitPlainExpr ℓ Pt C encT (.var .zero)); fs_pre_ops

private theorem exprOps_swOpMacro' [DecidableEq Pt] (idOf : Party → IdentityKey) :
    ∀ o, ExprOps (fsPreOpB C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o)
  | .inl .dec => exprOps_aeadKDec' ℓ C encT idOf
  | .inr (.inl .dec) => by exact (by fs_pre_ops : ExprOps (fsPreOpB C encT) (aeadRDecExpr ℓ Pt C encT idOf))
  | .inl .enc | .inl .saltOf | .inl .eqAD | .inl .eqM | .inl .eqC | .inl .eqSalt
  | .inr (.inl .enc) | .inr (.inl .saltOf) | .inr (.inl .eqAD) | .inr (.inl .eqM)
  | .inr (.inl .eqC) | .inr (.inl .eqSalt) | .inr (.inr .idsOf) | .inr (.inr .hdrOf)
  | .inr (.inr .eqHdr) | .inr (.inr .fitPlainOp) =>
    ExprOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (exprOps_swOpMacro0' ℓ C encT idOf _ rfl)

private theorem red2Ops_guardTwoStageRed' {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {P : O.Op → Prop} (cond : Prop) [Decidable cond]
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (dAIn : Expr O [] aIn) (dR : Expr O [] Cd.R) (dCh : Expr O [] ch) (dOut : Expr O [] out)
    (hR : Red2Ops P R) (hdAIn : ExprOps P dAIn) (hdR : ExprOps P dR)
    (hdCh : ExprOps P dCh) (hdOut : ExprOps P dOut) :
    Red2Ops P (guardTwoStageRed cond R dAIn dR dCh dOut) := by
  unfold guardTwoStageRed; split_ifs
  · exact hR
  · exact ⟨⟨(exprOps_renameM dAIn _).2 hdAIn, trivial⟩, ⟨(exprOps_renameM dR _).2 hdR, trivial⟩,
      (exprOps_renameM dCh _).2 hdCh, ⟨(exprOps_renameM dR _).2 hdR, trivial⟩,
      ⟨(exprOps_renameM dR _).2 hdR, trivial⟩, (exprOps_renameM dOut _).2 hdOut⟩

section FsRedOps

variable [DecidableEq Pt]

private theorem idsOf_default_eq : idsOf defaultIdKey defaultIdKey = defaultIdOf := by
  funext p; cases p <;> rfl

omit [DecidableEq Pt] in
private theorem compOps_sampleIdeal' {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    (sampU : ∀ {Γ : List (Ty ASig)} (b : AtomicBaseUnif), Comp AOps I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty ASig)} (b : AtomicBaseUnif), CompOps (fsPreOpB0 C encT) (sampU (Γ := Γ) b)) :
    CompOps (fsPreOpB0 C encT) (sampleIdealComp ℓ Pt C encT sampU) := by
  dsimp only [sampleIdealComp, Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp,
    saltOfSlotAdExpr, lHeaderExpr, opPure, opPtEncPk, CompOps, ExprOps]
  repeat' first
    | exact hU _
    | exact exprOps_pkLit' ℓ C encT _
    | exact (exprOps_renameM (Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr ℓ Pt C encT) _).2 (exprOps_signalEncodeSerOnly' ℓ C encT)
    | refine ⟨?_, ?_⟩
    | rfl
    | trivial

private theorem prgZero_samp_ops : ∀ s, CompOps (fsPreOpB C encT) ((prgZeroMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s) := fun s => by
  rcases s with (_ | ⟨⟩) | (_ | _ | (_ | _))
  · exact nomatch ‹_›
  · dsimp only [prgZeroMacroBundle]
    exact CompOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (compOps_sampleIdeal' ℓ C encT _ fun _ => trivial)
  all_goals trivial

private theorem multi_samp_ops : ∀ s, CompOps (fsPreOpB C encT) ((multiMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s) := fun s => by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [multiMacroBundle]
    exact CompOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (compOps_sampleIdeal' ℓ C encT _ fun _ => trivial)
  all_goals trivial

private theorem slotSw_samp_ops : ∀ s, CompOps (fsPreOpB C encT) ((slotSwMacroBundle (Pt := Pt) C ℓ encT defaultIdOf).sampMacro s) := fun s => by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · dsimp only [slotSwMacroBundle]
    exact CompOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (compOps_sampleIdeal' ℓ C encT _ fun _ => trivial)
  · trivial
  · trivial
  · apply CompOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT)
    dsimp only [slotSwMacroBundle, sampleMsgKeyComp, CompOps, ExprOps]
    repeat' first | refine ⟨?_, ?_⟩ | trivial
  · trivial

omit [DecidableEq Pt] in
private theorem dynFs2_preOps {ι : Type} {T : OracleSpec ι} {I : Iface ASig T} {rIn : Ty ASig}
    {R : TwoStageCostedReduction AOpsExt I _ (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool}
    (h : Red2Ops (fsPreOpB C encT) (instDynRed2 (LFs) defaultIdKey defaultIdKey R)) :
    Red2Ops (fsPreOpB C encT) (elimDynRed2 (LFs) R) :=
  red2Ops_elimDynRed2_of_inst (LFs) (fsPreOpB_pureLift ℓ C encT)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey h

omit [DecidableEq Pt] in
private theorem dynFs1_preOps {ι : Type} {T : OracleSpec ι} {I : Iface ASig T}
    {R : CostedReduction AOpsExt I _ (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool}
    (h : RedOps (fsPreOpB C encT) (instDynRed (LFs) defaultIdKey defaultIdKey R)) :
    RedOps (fsPreOpB C encT) (elimDynRed (LFs) R) :=
  redOps_elimDynRed_of_inst (LFs) (fsPreOpB_pureLift ℓ C encT)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey h

theorem dynFsPrgRedZeroR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR j : ℕ) :
    Red2Ops fsOpB (fsLiftCoin2R ℓ Pt C encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) (dynFsPrgRedZero (Pt := Pt) ℓ C encT qR j))) := by
  refine red2Ops_lift2Coin_dyn ℓ C encT hw _ (dynFs2_preOps ℓ C encT ?_)
  rw [dynFsPrgRedZeroExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]
  exact red2Ops_guardTwoStageRed' _ _ _ _ _ _
    (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro' ℓ C encT defaultIdOf) (prgZero_samp_ops ℓ C encT) (fun g => nomatch g))
    trivial trivial trivial trivial

theorem dynFsMultiRedR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) (la : Bool) :
    Red2Ops fsOpB (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (dynFsMultiRed (Pt := Pt) ℓ C encT qR la))) := by
  refine red2Ops_lift2Adv_dyn ℓ C encT (SlotG Pt ℓ) (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw) _ (dynFs2_preOps ℓ C encT ?_)
  rw [dynFsMultiRedExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]
  exact red2Ops_guardTwoStageRed' _ _ _ _ _ _
    (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro' ℓ C encT defaultIdOf) (multi_samp_ops ℓ C encT) (fun g => by cases g <;> trivial))
    trivial trivial trivial trivial

theorem dynFsSlotSaltRedR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR j : ℕ) :
    RedOps fsOpB (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT qR j))) := by
  refine redOps_lift1Adv_gen ℓ C encT (SlotG Pt ℓ) (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)
    (fsPreOpB C encT) fsOpB (fun _ h => h) _ (dynFs1_preOps ℓ C encT ?_)
  rw [dynFsSlotSaltRedExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]; split_ifs
  · exact redOps_compilePureRed _ _ _ rfl rfl (exprOps_swOpMacro' ℓ C encT defaultIdOf) (slotSw_samp_ops ℓ C encT) (fun g => by cases g <;> trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem dynFsLSaltRedR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) :
    RedOps fsOpB (fsLiftRest1 ℓ Pt C encT SaltPrfG
      (Computational.Proofs.WordRAM.Session.FsReSamp.saltPrfTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsLSaltRed (Pt := Pt) ℓ C encT))) := by
  refine redOps_lift1Adv_gen ℓ C encT SaltPrfG (saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)
    (fsPreOpB C encT) fsOpB (fun _ h => h) _ (dynFs1_preOps ℓ C encT ?_)
  rw [dynFsLSaltRedExt_inst_fs ℓ C encT defaultIdKey defaultIdKey 0, idsOf_default_eq]; dsimp only [fsCostedRedsInst]; split_ifs
  · exact redOps_compilePureRed _ _ _ rfl rfl (exprOps_swOpMacro' ℓ C encT defaultIdOf)
      (fun s => by
        rcases s with (_ | ⟨⟩) | (_ | _ | _)
        · exact nomatch ‹_›
        · dsimp only [lSaltMacroBundle]
          exact CompOps.mono (fsPreOpB0_imp_fsPreOpB' ℓ C encT) _ (compOps_sampleIdeal' ℓ C encT _ fun _ => trivial)
        · trivial
        · trivial
        · exact nomatch ‹_›) (fun _ => trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem dynFsSlotWireRedR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR j : ℕ) :
    RedOps fsOpB (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsSlotWireRed (Pt := Pt) ℓ C encT qR j))) := by
  refine redOps_lift1Adv_gen ℓ C encT (SlotG Pt ℓ) (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)
    (fsPreOpB C encT) fsOpB (fun _ h => h) _ (dynFs1_preOps ℓ C encT ?_)
  rw [dynFsSlotWireRedExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]; split_ifs
  · exact redOps_compilePureRed _ _ _ rfl rfl (exprOps_swOpMacro' ℓ C encT defaultIdOf) (slotSw_samp_ops ℓ C encT) (fun g => by cases g <;> trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

/-- **`.signalMsgParse`-free post-lift `RedOps fsOpB0` for `dynFsLWireRed`.** -/
theorem dynFsLWireRedR_ops0 [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) :
    RedOps fsOpB0 (fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsLWireRed (Pt := Pt) ℓ C encT qR))) := by
  refine redOps_lift1Adv_gen ℓ C encT (WireG ℓ) (wireOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)
    (fsPreOpB0 C encT) fsOpB0 (fun _ h => h) _ ?_
  refine redOps_elimDynRed_of_inst (LFs) (fsPreOpB0_pureLift ℓ C encT)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynFsLWireRedExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]; split_ifs
  · refine redOps_compilePureRed_on _ _ _ rfl rfl (redOps_of_redOpsB _ _ rfl) (exprOps_swOpMacro0' ℓ C encT defaultIdOf)
      (fun s => by rcases s with e0 | (_ | _ | e0) <;> first | exact nomatch e0 | trivial) (fun g => by cases g <;> trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem dynFsPrgRedAuthR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR j : ℕ) :
    Red2Ops fsOpB (fsLiftCoin2R ℓ Pt C encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) (dynFsPrgRedAuth (Pt := Pt) ℓ C encT qR j))) := by
  refine red2Ops_lift2Coin_dyn ℓ C encT hw _ (dynFs2_preOps ℓ C encT ?_)
  rw [dynFsPrgRedAuthExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]
  exact red2Ops_guardTwoStageRed' _ _ _ _ _ _
    (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro' ℓ C encT defaultIdOf) (prgZero_samp_ops ℓ C encT) (fun g => nomatch g))
    trivial trivial trivial trivial

theorem dynFsMultiRedAuthR_ops [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ) (la : Bool) :
    Red2Ops fsOpB (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (dynFsMultiRedAuth (Pt := Pt) ℓ C encT qR la))) := by
  refine red2Ops_lift2Adv_dyn ℓ C encT (SlotG Pt ℓ) (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw) _ (dynFs2_preOps ℓ C encT ?_)
  rw [dynFsMultiRedAuthExt_inst_fs, idsOf_default_eq]; dsimp only [fsCostedRedsInst]
  exact red2Ops_guardTwoStageRed' _ _ _ _ _ _
    (red2Ops_compilePureTwoStageRed _ _ _ rfl rfl (exprOps_hybOpMacro' ℓ C encT defaultIdOf) (multi_samp_ops ℓ C encT) (fun g => by cases g <;> trivial))
    trivial trivial trivial trivial

end FsRedOps

/-! ### `dynFsLWireRed` 66-byte `lIds` retract (`lWireAd66`) and closed `RedGenOK1 35` -/

section DynLWireRetract

variable [DecidableEq Pt] [BitCodec Pt]

local notation "WPad" => padRestL ℓ Pt (WireG ℓ) fsCov
local notation "WTbl" => fsTblAdv ℓ Pt C encT (WireG ℓ)

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem liftE_eq_ret_of_qFree' {S' : Sig} {O' : Ops S'} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I' : Iface S' T₁) (Emb : TEmbed T₁ T₂)
    (tbl : OpQTbl O' T₂) (stbl : SampQTbl I' T₂)
    {Γ : List (Ty S')} {t : Ty S'} (e : Expr O' Γ t) (hq : qFree tbl e = true) :
    liftE I' Emb tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ =>
    have h1 : (tbl o).isSome = false := by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
    simp only [liftE, h1, Bool.false_eq_true, ↓reduceDIte, guardQ, hq, ↓reduceIte]
  | _ => simp only [liftE, guardQ, hq, ↓reduceIte]

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem gsupp_inlR_liftE_pair_fst' {S' : Sig} {O' : Ops S'} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} (I' : Iface S' T₁) (Emb : TEmbed T₁ T₂)
    (tbl : OpQTbl O' T₂) (stbl : SampQTbl I' T₂) (Rt : RestQ S' T₂)
    (A : AnsPred (Iface.addRest (withOpQ I' Emb tbl stbl) Rt))
    {Γ : List (Ty S')} {t₁ t₂ : Ty S'} (e₁ : Expr O' Γ t₁) (e₂ : Expr O' Γ t₂)
    (hq₁ : qFree tbl e₁ = true) (ρ : Env Γ) (x : (Ty.prod t₁ t₂).denote)
    (hx : x ∈ gsupp (Iface.addRest (withOpQ I' Emb tbl stbl) Rt) A
      (wireEval (Comp.inlR _ Rt (liftE I' Emb tbl stbl (.pair e₁ e₂))) ρ)) :
    x.1 = e₁.eval ρ := by
  have hB : ∀ {Δ : List (Ty S')} {u v : Ty S'}
      {c : Comp O' (Iface.addRest (withOpQ I' Emb tbl stbl) Rt) Δ u}
      {k : Comp O' (Iface.addRest (withOpQ I' Emb tbl stbl) Rt) (u :: Δ) v}
      {ρ' : Env Δ} {y : v.denote},
      y ∈ gsupp (Iface.addRest (withOpQ I' Emb tbl stbl) Rt) A (wireEval (.bind c k) ρ') →
      ∃ z ∈ gsupp (Iface.addRest (withOpQ I' Emb tbl stbl) Rt) A (wireEval c ρ'),
        y ∈ gsupp (Iface.addRest (withOpQ I' Emb tbl stbl) Rt) A (wireEval k (.cons z ρ')) := by
    intro _ _ _ c k ρ' y hy
    change some y ∈ support (Computational.Proofs.WordRAM.Compile.Interface.wireEvalA
      (Iface.addRest (withOpQ I' Emb tbl stbl) Rt) A (.bind c k) ρ') at hy
    rw [wireEvalA_bind] at hy; exact mem_support_obind hy
  change x ∈ gsupp _ A (wireEval (Comp.inlR _ Rt (guardQ tbl (.pair e₁ e₂) _)) ρ) at hx
  unfold guardQ at hx; split_ifs at hx
  · simpa [Expr.eval] using congrArg Prod.fst (eq_of_mem_gsupp_ret hx)
  · rw [liftE_eq_ret_of_qFree' I' Emb tbl stbl e₁ hq₁] at hx
    obtain ⟨v₁, hv₁, hx'⟩ := hB hx; obtain rfl := eq_of_mem_gsupp_ret hv₁
    obtain ⟨_, _, hx''⟩ := hB hx'; obtain rfl := eq_of_mem_gsupp_ret hx''; rfl

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem qFree_fsTblAdv_of_isInl' {ιW : Type} (W : OracleSpec ιW)
    {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t) (h : ExprOps IsInlOp e) :
    qFree (fsTblAdv ℓ Pt C encT W) e = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    rcases o with o₁ | _
    · simp only [qFree, Bool.and_eq_true, Bool.not_eq_true', ih h.2, and_true]; rfl
    · exact nomatch h.1
  | _ =>
    simp only [qFree, ExprOps, Bool.and_eq_true] at h ⊢
    repeat' constructor
    all_goals first | exact ‹_ → _› h | exact ‹_ → _› h.1 | exact ‹_ → _› h.2 | exact ‹_ → _› h.2.1 | exact ‹_ → _› h.2.2

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem queriesIn_inlR_aux' {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'}
    (I' : Iface S' T') (Rt : RestQ S' T') {U : (Iface.addRest I' Rt).Tag → Prop}
    {Γ : List (Ty S')} {t : Ty S'} (c : Comp O' I' Γ t)
    (hc : QueriesIn (fun g => U (.inl g)) c) :
    QueriesIn U (Comp.inlR I' Rt c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1 hc.1, ih2 hc.2⟩
  | _ => exact ‹_ → _› hc

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem exprOps_tbl_true' {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O' T') {P : {o : O'.Op // (tbl o).isSome = true} → Prop} (hP : ∀ x, P x)
    {Γ : List (Ty S')} {t : Ty S'} (e : Expr O' Γ t) :
    ExprOps (fun o => ∀ (h : (tbl o).isSome = true), P ⟨o, h⟩) e := by
  induction e with
  | op _ _ ih => exact ⟨fun h => hP ⟨_, h⟩, ih⟩
  | _ => simp only [ExprOps]; repeat' first | constructor | assumption

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem compOps_tbl_true' {S' : Sig} {O' : Ops S'} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I' : Iface S' T₁}
    (tbl : OpQTbl O' T₂) {P : {o : O'.Op // (tbl o).isSome = true} → Prop} (hP : ∀ x, P x)
    {Γ : List (Ty S')} {t : Ty S'} (c : Comp O' I' Γ t) :
    CompOps (fun o => ∀ (h : (tbl o).isSome = true), P ⟨o, h⟩) c := by
  induction c <;> simp only [CompOps] <;>
    repeat' first | exact exprOps_tbl_true' tbl hP _ | constructor | assumption

omit [DecidableEq Pt] in
private theorem compSafeAt_inlR_lWire' {w : ℕ} {hw : 0 < w}
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    {Γ : List (Ty ASig)} {t : Ty ASig}
    (c : Comp AOps (withOpQ (wireOtccaTargetIfaceR ℓ Pt w hw)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (WTbl)
      (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))) Γ t)
    (hq : QueriesIn (fun (g : (withOpQ (wireOtccaTargetIfaceR ℓ Pt w hw)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (WTbl)
      (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))).Tag) =>
        match g with | .inr (.inr _) => False | _ => True) c) :
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (WPad) c) :=
  compSafeAt_of_queriesIn
    (U₀ := Sum.elim (fun g => match g with | .inr (.inr _) => False | _ => True) (fun _ => True))
    (fun g _ hg => by
      rcases g with (o | ⟨_, hs⟩ | _) | r <;> [trivial; exact nomatch hs; exact hg.elim; trivial])
    _ (queriesIn_inlR_aux' _ (WPad) _ hq)

omit [DecidableEq Pt] in
private theorem compSafeAt_inlR_liftE_lWire' {w : ℕ} {hw : 0 < w}
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOps Γ t) :
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (WPad)
        (liftE (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (WTbl) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw)) e)) :=
  compSafeAt_inlR_lWire' ℓ C encT A _
    (queriesIn_liftE e (exprOps_tbl_true' (WTbl) (fun _ => trivial) e))

omit [DecidableEq Pt] in
private theorem compSafeAt_of_queriesIn_false_lWire {w : ℕ} {hw : 0 < w}
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    {Γ : List (Ty ASig)} {t : Ty ASig}
    (c : Comp AOps (wireOtccaTargetIface ℓ Pt) Γ t) (hc : QueriesIn (fun _ => False) c) :
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (WPad)
        (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (WTbl) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
          (reSampC (fsSampFn ℓ Pt w hw) c))) := by
  have hrc : QueriesIn (fun _ => False) (reSampC (fsSampFn ℓ Pt w hw) c) := by
    induction c with
    | ret _ | sample _ _ => trivial
    | query _ _ => exact hc
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 hc.1, ih2 hc.2⟩
    | _ => exact ‹_ → _› hc
  exact compSafeAt_inlR_lWire' ℓ C encT A _
    (queriesIn_liftC (fun _ hs => nomatch hs) _
      (compOps_tbl_true' (WTbl) (fun _ => trivial) _) hrc)

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem exprOps_isInl_elimDynExpr {Γ : List (Ty ASig)} {t : Ty ASig} (e : Expr AOpsExt Γ t)
    (he : ExprOps (Sum.elim IsInlOp (fun _ => True)) e) :
    ExprOps IsInlOp (elimDynExpr (LFs) e) :=
  exprOps_elimDynExpr (LFs) (by rintro _ (rfl | rfl) <;> exact ⟨rfl, trivial⟩) he

omit [BitCodec Pt] in
private def swCondOpB0 :
    (saltWireOps C cpSC ℓ encT defaultIdOf 1).Op → Bool
  | .inl .saltOf | .inl .eqSalt | .inr (.inl .saltOf) | .inr (.inl .eqSalt) => true
  | _ => false

omit [BitCodec Pt] in
private theorem exprOps_swCond_inl_ext
    (o : (saltWireOps C cpSC ℓ encT defaultIdOf 1).Op)
    (ho : swCondOpB0 ℓ C encT o = true) :
    ExprOps (Sum.elim IsInlOp (fun _ => True)) ((lWireMacroBundleExt ℓ C encT).opMacro o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  all_goals first | exact absurd ho Bool.false_ne_true | exact ⟨rfl, trivial, trivial⟩ | exact trivial

omit [BitCodec Pt] in
private theorem qFree_elimDynExpr_compilePureExpr_of_swCond
    {Γ : List (Ty (saltWireSig Pt ℓ))}
    {t : Ty (saltWireSig Pt ℓ)}
    {Δ : List (Ty ASig)} (ξ : ∀ ⦃u⦄, Var (mapPureCtx swBaseTy Γ ++ [IdsT ℓ Pt]) u → Var Δ u)
    (e : Expr (saltWireOps C cpSC ℓ encT defaultIdOf 1) Γ t)
    (he : exprOpsB (swCondOpB0 ℓ C encT) e = true) :
    qFree (WTbl)
      (Expr.renameM ξ (elimDynExpr (LFs)
        (compilePureExpr (lWireMacroBundleExt ℓ C encT) e))) = true :=
  qFree_fsTblAdv_of_isInl' ℓ C encT (WireG ℓ) _
    ((exprOps_renameM _ ξ).2 (exprOps_isInl_elimDynExpr ℓ C encT _
      (exprOps_compilePureExpr_on (lWireMacroBundleExt ℓ C encT)
        (exprOps_swCond_inl_ext ℓ C encT) e (exprOps_of_exprOpsB _ e he))))

omit [BitCodec Pt] in
private def isIdsOp0 :
    (saltWireOps C cpSC ℓ encT defaultIdOf 1).Op → Bool
  | .inr (.inr .idsOf) => true | _ => false

omit [BitCodec Pt] in
private def isIdsHeadB0 {Γ t} :
    Expr (saltWireOps C cpSC ℓ encT defaultIdOf 1) Γ t → Bool
  | .op o aE => isIdsOp0 ℓ C encT o && exprOpsB (swCondOpB0 ℓ C encT) aE | _ => false

omit [BitCodec Pt] in
private def isIdsPairB0 {Γ t} :
    Expr (saltWireOps C cpSC ℓ encT defaultIdOf 1) Γ t → Bool
  | .pair e₁ _ => isIdsHeadB0 ℓ C encT e₁ | _ => false

omit [DecidableEq Pt] [BitCodec Pt] in
private def IsCompiledDynIdsPair {Γ : List (Ty (saltWireSig Pt ℓ))} :
    (t : Ty (saltWireSig Pt ℓ)) →
    Expr AOpsExt (mapPureCtx swBaseTy Γ) (mapTy swBaseTy t) → Prop
  | .prod (.base .idKeys) t₂, e' =>
    ∃ (aE : Expr AOpsExt (mapPureCtx swBaseTy Γ) slotAdT)
      (e₂' : Expr AOpsExt (mapPureCtx swBaseTy Γ) (mapTy swBaseTy t₂)),
      ExprOps (Sum.elim IsInlOp (fun _ => True)) aE ∧
      e' = .pair (.letE aE (Expr.wkTop1 (dynLIdsExpr (.fst (.fst (.snd (.var .zero))))))) e₂'
  | _, _ => False

omit [BitCodec Pt] in
private theorem isIdsPairB0_sound {Γ t}
    (e : Expr (saltWireOps C cpSC ℓ encT defaultIdOf 1) Γ t)
    (h : isIdsPairB0 ℓ C encT e = true) :
    IsCompiledDynIdsPair ℓ C encT t (compilePureExpr (lWireMacroBundleExt ℓ C encT) e) := by
  cases e with
  | @pair _ t₁ t₂ e₁ e₂ =>
    cases e₁ with
    | op o aE =>
      simp only [isIdsPairB0, isIdsHeadB0, Bool.and_eq_true] at h
      rcases o with _ | (_ | (_ | _ | _ | _)) <;>
        first
        | exact absurd h.1 Bool.false_ne_true
        | exact ⟨compilePureExpr (lWireMacroBundleExt ℓ C encT) aE,
            compilePureExpr (lWireMacroBundleExt ℓ C encT) e₂,
            exprOps_compilePureExpr_on (lWireMacroBundleExt ℓ C encT)
              (exprOps_swCond_inl_ext ℓ C encT) aE (exprOps_of_exprOpsB _ aE h.2), rfl⟩
    | _ => exact nomatch h
  | _ => exact nomatch h

omit [DecidableEq Pt] [BitCodec Pt] in
private theorem dynLIdsExpr_elim_eval_length {Γ Δ : List (Ty ASig)}
    (ξ : ∀ ⦃u⦄, Var (Γ ++ [IdsT ℓ Pt]) u → Var Δ u)
    (tE : Expr AOpsExt Γ .nat) (ρ : Env Δ) :
    ((Expr.renameM ξ
      (elimDynExpr (LFs) (dynLIdsExpr tE))).eval ρ).length = 66 := by
  have hk (k₁ k₂ : IdentityKey) :
      ((atomicFsOps ℓ Pt C encT).eval (Sum.inl (.bytesCat 33 33))
        ((atomicFsOps ℓ Pt C encT).eval (Sum.inl .idKeySerialize) k₁,
         (atomicFsOps ℓ Pt C encT).eval (Sum.inl .idKeySerialize) k₂)).length = 66 :=
    (lIds (idsOf k₁ k₂) 1).toList_length
  have hite : ∀ (c : Prop) [Decidable c] (a b : List (BitVec 8)),
      a.length = 66 → b.length = 66 → (if c then a else b).length = 66 := by
    intro c _ a b ha hb; cond_solve!
  dsimp only [dynLIdsExpr, dynLIds66E, elimDynExpr, pureOpLiftFs, Expr.renameM, Expr.eval]
  exact hite _ _ _ (hk _ _) (hk _ _)

omit [DecidableEq Pt] in
private theorem dynLWireQuery_safeAt {w : ℕ} {hw : 0 < w}
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    (g : OTCCATag) {Γ Δ : List (Ty ASig)} (ξ : ∀ ⦃u⦄, Var (Γ ++ [IdsT ℓ Pt]) u → Var Δ u)
    (aE : Expr AOpsExt Γ slotAdT) (haE : ExprOps (Sum.elim IsInlOp (fun _ => True)) aE)
    {t₂ : Ty ASig} (ht : Ty.prod (B 66) t₂ = (wireOtccaTargetIfaceR ℓ Pt w hw).dom g)
    (e₂ : Expr AOpsExt Γ t₂) :
    let e₁ : Expr AOps Δ (B 66) :=
      Expr.renameM ξ (elimDynExpr (LFs) (.letE aE (Expr.wkTop1 (dynLIdsExpr (.fst (.fst (.snd (.var .zero))))))))
    let e₂' : Expr AOps Δ t₂ := Expr.renameM ξ (elimDynExpr (LFs) e₂)
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (WPad)
        (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (WTbl) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
          (.bind (.ret (ht ▸ Expr.pair e₁ e₂'))
            (Comp.query (I := wireOtccaTargetIfaceR ℓ Pt w hw) g (.var .zero))))) := by
  intro e₁ e₂'
  have hq₁ : qFree (WTbl) e₁ = true :=
    qFree_fsTblAdv_of_isInl' ℓ C encT (WireG ℓ) e₁
      ((exprOps_renameM _ ξ).2 (exprOps_isInl_elimDynExpr ℓ C encT _
        ⟨haE, (exprOps_renameM _ _).2 ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩))
  have hAd66 : ∀ (ρ : Env Δ) (x : (Ty.prod (B 66) t₂).denote),
      x ∈ gsupp _ A (wireEval (Comp.inlR _ (WPad)
        (liftE (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (WTbl) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
          (.pair e₁ e₂'))) ρ) → x.1.length = 66 := fun ρ x hx => by
    rw [gsupp_inlR_liftE_pair_fst' _ _ _ _ _ A e₁ e₂' hq₁ ρ x hx]
    exact dynLIdsExpr_elim_eval_length ℓ C encT (Γ := slotAdT :: Γ) (liftRen ξ) _ _
  cases g with
  | enc =>
    cases ht
    exact ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A (.pair e₁ e₂'),
      Or.inr (BindQueryVar0.mk (I := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))
        (.inl (.inr (.inr .enc))) _ hAd66)⟩
  | dec =>
    cases ht
    exact ⟨compSafeAt_inlR_liftE_lWire' ℓ C encT A (.pair e₁ e₂'),
      Or.inr (BindQueryVar0.mk (I := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))
        (.inl (.inr (.inr .dec))) _ hAd66)⟩

omit [BitCodec Pt] in
private def lWireCompSafeB0 {Γ t} :
    Comp (saltWireOps C cpSC ℓ encT defaultIdOf 1)
      (wireRedIface Pt ℓ) Γ t → Bool
  | .ret _ | .sample _ _ => true
  | .bind c k => lWireCompSafeB0 c && lWireCompSafeB0 k
  | .ite b c d | .caseOpt b c d | .caseSum b c d =>
    exprOpsB (swCondOpB0 ℓ C encT) b && (lWireCompSafeB0 c && lWireCompSafeB0 d)
  | .query _ e => isIdsPairB0 ℓ C encT e
  | _ => false

private theorem compSafeAt_dynLWireComp {w : ℕ} (hw : 0 < w)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)))
    {Γ t} (c : Comp (saltWireOps C cpSC ℓ encT defaultIdOf 1)
      (wireRedIface Pt ℓ) Γ t)
    (hc : lWireCompSafeB0 ℓ C encT c = true)
    {Δ : List (Ty ASig)} (ξ : ∀ ⦃u⦄, Var (mapPureCtx swBaseTy Γ ++ [IdsT ℓ Pt]) u → Var Δ u) :
    CompSafeAt A (lWireAd66 (C := C) (encT := encT))
      (Comp.inlR _ (WPad)
        (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
          (WTbl) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
          (reSampC (fsSampFn ℓ Pt w hw)
            (Comp.renameM ξ (elimDynComp (LFs)
              (compilePureComp (lWireMacroBundleExt ℓ C encT) c)))))) := by
  induction c generalizing Δ with
  | ret _ => exact compSafeAt_inlR_liftE_lWire' ℓ C encT A _
  | sample s _ =>
    refine compSafeAt_of_queriesIn_false_lWire ℓ C encT A _ ⟨trivial, ?_⟩
    rcases s with e0 | (_ | _ | e0) <;> first | exact nomatch e0 | trivial
  | bind _ _ ihc ihk =>
    simp only [lWireCompSafeB0, Bool.and_eq_true] at hc
    exact ⟨ihc hc.1 ξ, Or.inl (ihk hc.2 (liftRen ξ))⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    simp only [lWireCompSafeB0, Bool.and_eq_true] at hc
    have hq := qFree_elimDynExpr_compilePureExpr_of_swCond ℓ C encT ξ b hc.1
    simp only [compilePureComp, elimDynComp, Comp.renameM, reSampC, liftC, hq, ↓reduceIte, Comp.inlR]
    exact ⟨ih1 hc.2.1 _, ih2 hc.2.2 _⟩
  | query g e =>
    simp only [lWireCompSafeB0] at hc
    have hp := isIdsPairB0_sound ℓ C encT e hc
    cases g with
    | enc =>
      obtain ⟨aE, e₂', haE, heq⟩ := hp
      change CompSafeAt A (lWireAd66 (C := C) (encT := encT))
        (Comp.inlR _ (WPad)
          (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
            (WTbl) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
            (.bind (.ret (Expr.renameM ξ (elimDynExpr (LFs)
                (compilePureExpr (lWireMacroBundleExt ℓ C encT) e))))
              (Comp.query (I := wireOtccaTargetIfaceR ℓ Pt w hw) .enc (.var .zero)))))
      rw [heq]; exact dynLWireQuery_safeAt ℓ C encT A .enc ξ aE haE rfl e₂'
    | dec =>
      obtain ⟨aE, e₂', haE, heq⟩ := hp
      change CompSafeAt A (lWireAd66 (C := C) (encT := encT))
        (Comp.inlR _ (WPad)
          (liftC (wireOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
            (WTbl) (noStbl (wireOtccaTargetIfaceR ℓ Pt w hw))
            (.bind (.ret (Expr.renameM ξ (elimDynExpr (LFs)
                (compilePureExpr (lWireMacroBundleExt ℓ C encT) e))))
              (Comp.query (I := wireOtccaTargetIfaceR ℓ Pt w hw) .dec (.var .zero)))))
      rw [heq]; exact dynLWireQuery_safeAt ℓ C encT A .dec ξ aE haE rfl e₂'
  | _ => exact nomatch hc

/-- **Unconditional `CompSafeAt` on all three phases of lifted re-sampled `dynFsLWireRed`.** -/
theorem dynFsLWireRedR_safeAt {w : ℕ} (hw : 0 < w) (qR : ℕ)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))) :
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsLWireRed (Pt := Pt) ℓ C encT qR))
    CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.init ∧
      CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.handle ∧
      CompSafeAt A (lWireAd66 (C := C) (encT := encT)) R.finish := by
  intro R
  have hExt : dynFsLWireRedExt (Pt := Pt) ℓ C encT qR = fsLWireRedAtomicExt (Pt := Pt) ℓ C encT qR ∨
      dynFsLWireRedExt (Pt := Pt) ℓ C encT qR =
        liftStaticRed (fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).lWireRed := by
    dsimp only [dynFsLWireRedExt]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  dsimp only [R, dynFsLWireRed]
  rcases hExt with h | h <;> rw [h]
  · dsimp only [fsLWireRedAtomicExt]
    let R₀ := lWireRedProg
      C cpSC ℓ encT defaultIdOf 1 0 qR
    let hE := fun {Γ t} (e : Expr AOps Γ t) => compSafeAt_inlR_liftE_lWire' ℓ C encT A e
    exact ⟨⟨hE _, Or.inl ⟨hE _, Or.inl ⟨compSafeAt_dynLWireComp ℓ C encT hw A R₀.init rfl ren2, Or.inl (hE _)⟩⟩⟩,
      ⟨hE _, Or.inl ⟨hE _, Or.inl ⟨hE _, Or.inl ⟨compSafeAt_dynLWireComp ℓ C encT hw A R₀.handle rfl ren3, Or.inl (hE _)⟩⟩⟩⟩,
      ⟨hE _, Or.inl ⟨hE _, Or.inl ⟨hE _, Or.inl (compSafeAt_dynLWireComp ℓ C encT hw A R₀.finish rfl ren3)⟩⟩⟩⟩
  · have hQ : RedQueriesIn (fun _ => False) (elimDynRed (LFs) (liftStaticRed
        (fsCostedRedsBoundedWitness (Pt := Pt) C protoSignalCodec ℓ encT defaultIdOf).lWireRed)) :=
      redQueriesIn_elimDynRed (LFs) ⟨trivial, trivial, trivial⟩
    exact ⟨compSafeAt_of_queriesIn_false_lWire ℓ C encT A _ hQ.init,
      compSafeAt_of_queriesIn_false_lWire ℓ C encT A _ hQ.handle,
      compSafeAt_of_queriesIn_false_lWire ℓ C encT A _ hQ.finish⟩

end DynLWireRetract

/-! ### `isLeft ∧ lWireAd66` Companion for `dynFsLWireRed` -/

section DynLWireIsLeft

variable {Pt : Type} [DecidableEq Pt] (ℓ : ℕ) (C : Crypto) (encT : Pt → PublicKey)

theorem compSafeAt_and_queriesIn {S' : Sig} {O' : Ops S'} {ι' : Type}
    {T' : OracleSpec ι'} {I' : Iface S' T'}
    {A : AnsPred I'} {U₀ : I'.Tag → Prop} {U : (g : I'.Tag) → (I'.dom g).denote → Prop} :
    ∀ {Γ : List (Ty S')} {t : Ty S'} (c : Comp O' I' Γ t),
      CompSafeAt A U c → QueriesIn U₀ c → CompSafeAt A (fun g x => U₀ g ∧ U g x) c
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, hs, hq => fun ρ => ⟨hq, hs ρ⟩
  | _, _, .bind c k, hs, hq =>
    ⟨compSafeAt_and_queriesIn c hs.1 hq.1,
      match hs.2 with
      | Or.inl hsk => Or.inl (compSafeAt_and_queriesIn k hsk hq.2)
      | Or.inr ⟨g, c₀, hsupp⟩ => Or.inr ⟨g, c₀, fun ρ x hx => ⟨hq.2, hsupp ρ x hx⟩⟩⟩
  | _, _, .ite _ c d, hs, hq | _, _, .caseOpt _ c d, hs, hq | _, _, .caseSum _ c d, hs, hq =>
    ⟨compSafeAt_and_queriesIn c hs.1 hq.1, compSafeAt_and_queriesIn d hs.2 hq.2⟩
  | _, _, .iter _ _ b, hs, hq | _, _, .findM _ _ b, hs, hq | _, _, .anyM _ _ b, hs, hq
  | _, _, .mapM _ _ b, hs, hq | _, _, .consumeFirstM _ _ b _, hs, hq
  | _, _, .foldM _ _ _ b, hs, hq => compSafeAt_and_queriesIn b hs hq

private theorem queriesIn_inlR_isLeft {S' : Sig} {O' : Ops S'} {ι' : Type}
    {T' : OracleSpec ι'} (I' : Iface S' T') (Rt : RestQ S' T') :
    ∀ {Γ : List (Ty S')} {t : Ty S'} (c : Comp O' I' Γ t),
      QueriesIn (fun g : (Iface.addRest I' Rt).Tag => g.isLeft = true) (Comp.inlR I' Rt c)
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    ⟨queriesIn_inlR_isLeft I' Rt c, queriesIn_inlR_isLeft I' Rt k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_inlR_isLeft I' Rt b

/-- **Unconditional `g.isLeft = true ∧ lWireAd66` `CompSafeAt` on all three phases of lifted
re-sampled `dynFsLWireRed`** (directly matching `FsSimBase.wireOtccaQC_okAt`). -/
theorem dynFsLWireRedR_safeAt_isLeft [BitCodec Pt] {w : ℕ} (hw : 0 < w) (qR : ℕ)
    (A : AnsPred (fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw))) :
    let R := fsLiftRest1 ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR (fsSampFn ℓ Pt w hw) (dynFsLWireRed (Pt := Pt) ℓ C encT qR))
    CompSafeAt A (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x) R.init ∧
      CompSafeAt A (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x) R.handle ∧
      CompSafeAt A (fun g x => g.isLeft = true ∧ lWireAd66 (C := C) (encT := encT) g x) R.finish := by
  obtain ⟨hI, hH, hF⟩ := dynFsLWireRedR_safeAt (Pt := Pt) ℓ C encT hw qR A
  exact ⟨compSafeAt_and_queriesIn _ hI (queriesIn_inlR_isLeft _ _ _),
    compSafeAt_and_queriesIn _ hH (queriesIn_inlR_isLeft _ _ _),
    compSafeAt_and_queriesIn _ hF (queriesIn_inlR_isLeft _ _ _)⟩

end DynLWireIsLeft

end Group4AFs

/-! ## 3. Group 4B: MultiFS Router & 3 Stage-2 Reductions (`9–11/13`) -/

section RouterExt

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (lam : Pt)

local notation "SigA" => (atomicSig ℓ Pt)
local notation "OpsFsExt" => dynExtOps (atomicFsOps ℓ Pt C encT)
local notation "OpsF" => (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "OpsFExt" => dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "IfaceF" => (fsaeadHeaderIface ℓ Pt)
local notation "LiftF" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "LFs" => pureOpLiftFs ℓ Pt C encT
local notation "cpSC" => clampedProtoSignalCodec
local notation "eV0R" => Expr.var Var.zero
local notation "eV1R" => Expr.var (Var.succ Var.zero)
local notation "eV2R" => Expr.var (Var.succ (Var.succ Var.zero))
local notation "eV3R" => Expr.var (Var.succ (Var.succ (Var.succ Var.zero)))
local notation "eV4R" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ Var.zero))))
local notation "eV5R" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero)))))
local notation "eV7R" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero)))))))
local notation "fsSig0" =>
  fsSig (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt
local notation "I0Prg" =>
  Iface.withSamp (CryptoGames.PRG.Costed.prgIface fsSig0)
    (CryptoGames.OTCCA.Costed.idealSamplers
      (Ty.prod Ty.nat (bt FSort.ad))
      (bt FSort.ct)
      (lIdeal C cpSC ℓ encT) 1)
local notation "I0Otcca" =>
  CryptoGames.OTCCA.Costed.otccaIface (S := fsSig0)
    (Ty.prod Ty.nat (bt FSort.ad))
    (bt FSort.msg)
    (bt FSort.ct)
    (lIdeal C cpSC ℓ encT) 1

@[expose] def liftFsExprExt {Γ : List (Ty SigA)} {t : Ty SigA} :
    Expr OpsFsExt Γ t → Expr OpsFExt Γ t
  | .var v => .var v
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .add a b => .add (liftFsExprExt a) (liftFsExprExt b)
  | .sub a b => .sub (liftFsExprExt a) (liftFsExprExt b)
  | .mulK k a => .mulK k (liftFsExprExt a)
  | .divK k a => .divK k (liftFsExprExt a)
  | .modK k a => .modK k (liftFsExprExt a)
  | .lt a b => .lt (liftFsExprExt a) (liftFsExprExt b)
  | .eqN a b => .eqN (liftFsExprExt a) (liftFsExprExt b)
  | .not a => .not (liftFsExprExt a)
  | .and a b => .and (liftFsExprExt a) (liftFsExprExt b)
  | .ite c a b => .ite (liftFsExprExt c) (liftFsExprExt a) (liftFsExprExt b)
  | .pair a b => .pair (liftFsExprExt a) (liftFsExprExt b)
  | .fst a => .fst (liftFsExprExt a)
  | .snd a => .snd (liftFsExprExt a)
  | .inl a => .inl (liftFsExprExt a)
  | .inr a => .inr (liftFsExprExt a)
  | .none => .none
  | .some a => .some (liftFsExprExt a)
  | .caseOpt e n s => .caseOpt (liftFsExprExt e) (liftFsExprExt n) (liftFsExprExt s)
  | .caseSum e l r => .caseSum (liftFsExprExt e) (liftFsExprExt l) (liftFsExprExt r)
  | .letE e b => .letE (liftFsExprExt e) (liftFsExprExt b)
  | .op (Sum.inl o) a =>
    @Expr.op SigA OpsFExt _ (Sum.inl (Sum.inl o)) (liftFsExprExt a)
  | .op (Sum.inr (.idKey isB)) a =>
    @Expr.op SigA OpsFExt _ (Sum.inr (.idKey isB)) (liftFsExprExt a)
  | .op (Sum.inr (.lIds66 odd)) a =>
    @Expr.op SigA OpsFExt _ (Sum.inr (.lIds66 odd)) (liftFsExprExt a)
  | .nil => .nil
  | .cons x l => .cons (liftFsExprExt x) (liftFsExprExt l)
  | .len l => .len (liftFsExprExt l)
  | .take n l => .take (liftFsExprExt n) (liftFsExprExt l)
  | .appendL K a b => .appendL K (liftFsExprExt a) (liftFsExprExt b)
  | .findB K l p => .findB K (liftFsExprExt l) (liftFsExprExt p)
  | .anyB K l p => .anyB K (liftFsExprExt l) (liftFsExprExt p)
  | .mapB K l f => .mapB K (liftFsExprExt l) (liftFsExprExt f)
  | .foldrB K l z f => .foldrB K (liftFsExprExt l) (liftFsExprExt z) (liftFsExprExt f)
  | .tconst a => .tconst (liftFsExprExt a)
  | .tget m i => .tget (liftFsExprExt m) (liftFsExprExt i)
  | .tset m i a => .tset (liftFsExprExt m) (liftFsExprExt i) (liftFsExprExt a)

local notation "lFE" => liftFsExprExt ℓ Pt C Dh encPt encT lam

@[expose] def liftBaseSampExt {Γ : List (Ty SigA)}
    (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr OpsFExt Γ ((atomicBaseSamplers ℓ Pt).sDom s)) :
    Comp OpsFExt IfaceF Γ ((atomicBaseSamplers ℓ Pt).sTy s) :=
  match s with
  | .bool => Comp.sample (O := OpsFExt) (I := IfaceF) .bool e
  | .index N => Comp.sample (O := OpsFExt) (I := IfaceF) (.index N) e
  | .base .bv128 => Comp.sample (O := OpsFExt) (I := IfaceF) (.base .bv128) e
  | .base .bv256 => Comp.sample (O := OpsFExt) (I := IfaceF) (.base .bv256) e
  | .base .bv512 => Comp.sample (O := OpsFExt) (I := IfaceF) (.base .bv512) e

@[expose] def liftFsCoinCompExt {Γ : List (Ty SigA)} {t : Ty SigA} :
    Comp OpsFsExt (coinOnlyBaseIface ℓ Pt) Γ t → Comp OpsFExt IfaceF Γ t
  | .ret e => .ret (lFE e)
  | .bind c k => .bind (liftFsCoinCompExt c) (liftFsCoinCompExt k)
  | .ite b c d =>
    .ite (lFE b) (liftFsCoinCompExt c) (liftFsCoinCompExt d)
  | .caseOpt e n s =>
    .caseOpt (lFE e) (liftFsCoinCompExt n) (liftFsCoinCompExt s)
  | .caseSum e l r =>
    .caseSum (lFE e) (liftFsCoinCompExt l) (liftFsCoinCompExt r)
  | .sample s e =>
    liftBaseSampExt ℓ Pt C Dh encPt encT lam s (lFE e)
  | .query g _ => nomatch g
  | .iter n e body =>
    .iter n (lFE e) (liftFsCoinCompExt body)
  | .findM K l p =>
    .findM K (lFE l) (liftFsCoinCompExt p)
  | .anyM K l p =>
    .anyM K (lFE l) (liftFsCoinCompExt p)
  | .mapM K l f =>
    .mapM K (lFE l) (liftFsCoinCompExt f)
  | .consumeFirstM K l p mk =>
    .consumeFirstM K (lFE l) (liftFsCoinCompExt p)
      (lFE mk)
  | .foldM K l z f =>
    .foldM K (lFE l)
      (lFE z) (liftFsCoinCompExt f)

@[expose] def liftFsSlotCompExt {Γ : List (Ty SigA)} {t : Ty SigA} :
    Comp OpsFsExt (slotOtccaTargetIface ℓ Pt) Γ t →
      Comp OpsFExt (slotOtccaTargetIface ℓ Pt) Γ t
  | .ret e => .ret (lFE e)
  | .bind c k => .bind (liftFsSlotCompExt c) (liftFsSlotCompExt k)
  | .ite b c d =>
    .ite (lFE b) (liftFsSlotCompExt c) (liftFsSlotCompExt d)
  | .caseOpt e n s =>
    .caseOpt (lFE e) (liftFsSlotCompExt n) (liftFsSlotCompExt s)
  | .caseSum e l r =>
    .caseSum (lFE e) (liftFsSlotCompExt l) (liftFsSlotCompExt r)
  | .sample s e =>
    Comp.sample (O := OpsFExt) (I := slotOtccaTargetIface ℓ Pt) s
      (lFE e)
  | .query g e =>
    Comp.query (O := OpsFExt) (I := slotOtccaTargetIface ℓ Pt) g
      (lFE e)
  | .iter n e body =>
    .iter n (lFE e) (liftFsSlotCompExt body)
  | .findM K l p =>
    .findM K (lFE l) (liftFsSlotCompExt p)
  | .anyM K l p =>
    .anyM K (lFE l) (liftFsSlotCompExt p)
  | .mapM K l f =>
    .mapM K (lFE l) (liftFsSlotCompExt f)
  | .consumeFirstM K l p mk =>
    .consumeFirstM K (lFE l) (liftFsSlotCompExt p)
      (lFE mk)
  | .foldM K l z f =>
    .foldM K (lFE l)
      (lFE z) (liftFsSlotCompExt f)

@[expose] def liftNoQuerySlotCompExt {Γ : List (Ty SigA)} {t : Ty SigA}
    (dflt : Expr OpsFExt [] (.opt wireSaltCtT))
    (dfltM : Expr OpsFExt [] (.opt PlainT)) :
    Comp OpsFsExt (slotOtccaTargetIface ℓ Pt) Γ t → Comp OpsFExt IfaceF Γ t
  | .ret e => .ret (lFE e)
  | .bind c k => .bind (liftNoQuerySlotCompExt dflt dfltM c) (liftNoQuerySlotCompExt dflt dfltM k)
  | .ite b c d =>
    .ite (lFE b)
      (liftNoQuerySlotCompExt dflt dfltM c) (liftNoQuerySlotCompExt dflt dfltM d)
  | .caseOpt e n s =>
    .caseOpt (lFE e)
      (liftNoQuerySlotCompExt dflt dfltM n) (liftNoQuerySlotCompExt dflt dfltM s)
  | .caseSum e l r =>
    .caseSum (lFE e)
      (liftNoQuerySlotCompExt dflt dfltM l) (liftNoQuerySlotCompExt dflt dfltM r)
  | .sample s e =>
    liftBaseSampExt ℓ Pt C Dh encPt encT lam s (lFE e)
  | .query OTCCATag.enc _ => .ret (dflt.renameM renEmpty)
  | .query OTCCATag.dec _ => .ret (dfltM.renameM renEmpty)
  | .iter n e body =>
    .iter n (lFE e) (liftNoQuerySlotCompExt dflt dfltM body)
  | .findM K l p =>
    .findM K (lFE l) (liftNoQuerySlotCompExt dflt dfltM p)
  | .anyM K l p =>
    .anyM K (lFE l) (liftNoQuerySlotCompExt dflt dfltM p)
  | .mapM K l f =>
    .mapM K (lFE l) (liftNoQuerySlotCompExt dflt dfltM f)
  | .consumeFirstM K l p mk =>
    .consumeFirstM K (lFE l)
      (liftNoQuerySlotCompExt dflt dfltM p) (lFE mk)
  | .foldM K l z f =>
    .foldM K (lFE l)
      (lFE z) (liftNoQuerySlotCompExt dflt dfltM f)

omit [SampleableType Pt] in
private theorem instDynExpr_liftFsExprExt (idA idB : IdentityKey) {Γ : List (Ty SigA)} {t : Ty SigA}
    (e : Expr OpsFsExt Γ t) :
    instDynExpr (LiftF) idA idB
        (lFE e) =
      liftFsExpr (instDynExpr (LFs) idA idB e) := by
  induction e with
  | op o a ih =>
    rcases o with o | (isB | odd)
    · exact congrArg (@Expr.op SigA OpsF _ (Sum.inl o)) ih
    · exact congrArg (@Expr.op SigA OpsF _ (Sum.inl (Sum.inl .idKeyOfPbytes)))
        (congrArg (@Expr.op SigA OpsF _ (Sum.inl (Sum.inl
          (.pbytesLit 32 (CryptoVerification.E2E.vecU8 (if isB then idB else idA).publicKey.bytes)))))
          ih)
    · exact congrArg (@Expr.op SigA OpsF _ (Sum.inl (Sum.inl
        (.bytesLit 66 (CryptoGames.Ratchet.LibsignalInst.lIds (idsOf idA idB)
          (if odd then 1 else 0)).toList)))) ih
  | _ => simp only [liftFsExprExt, instDynExpr, liftFsExpr, *]

private theorem instDynComp_liftBaseSampExt (idA idB : IdentityKey) {Γ : List (Ty SigA)}
    (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr OpsFExt Γ ((atomicBaseSamplers ℓ Pt).sDom s)) :
    instDynComp (LiftF) idA idB
        (liftBaseSampExt ℓ Pt C Dh encPt encT lam s e) =
      liftBaseSamp s (instDynExpr (LiftF) idA idB e) := by
  rcases s with _ | _ | (_ | _ | _) <;> rfl

private theorem instDynComp_liftFsCoinCompExt (idA idB : IdentityKey)
    {Γ : List (Ty SigA)} {t : Ty SigA} (c : Comp OpsFsExt (coinOnlyBaseIface ℓ Pt) Γ t) :
    instDynComp (LiftF) idA idB
        (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) =
      liftFsCoinComp (instDynComp (LFs) idA idB c) := by
  induction c with
  | query g _ => exact nomatch g
  | sample s e =>
    simp only [liftFsCoinCompExt, liftFsCoinComp, instDynComp,
      instDynComp_liftBaseSampExt, instDynExpr_liftFsExprExt]
  | _ =>
    simp only [liftFsCoinCompExt, liftFsCoinComp, instDynComp, instDynExpr_liftFsExprExt, *]

private theorem instDynComp_liftFsSlotCompExt (idA idB : IdentityKey)
    {Γ : List (Ty SigA)} {t : Ty SigA} (c : Comp OpsFsExt (slotOtccaTargetIface ℓ Pt) Γ t) :
    instDynComp (LiftF) idA idB
        (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
      liftFsSlotComp (instDynComp (LFs) idA idB c) := by
  induction c <;>
    simp only [liftFsSlotCompExt, liftFsSlotComp, instDynComp, instDynExpr_liftFsExprExt, *]

private theorem instDynComp_liftNoQuerySlotCompExt (idA idB : IdentityKey)
    {Γ : List (Ty SigA)} {t : Ty SigA}
    (c : Comp OpsFsExt (slotOtccaTargetIface ℓ Pt) Γ t) :
    instDynComp (LiftF) idA idB
        (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) =
      liftNoQuerySlotComp .none .none
        (instDynComp (LFs) idA idB c) := by
  induction c with
  | query g _ =>
    cases g <;> simp only [liftNoQuerySlotCompExt, liftNoQuerySlotComp, instDynComp,
      instDynExpr_renameM, instDynExpr]
  | sample s e =>
    simp only [liftNoQuerySlotCompExt, liftNoQuerySlotComp, instDynComp,
      instDynComp_liftBaseSampExt, instDynExpr_liftFsExprExt]
  | _ =>
    simp only [liftNoQuerySlotCompExt, liftNoQuerySlotComp, instDynComp,
      instDynExpr_liftFsExprExt, *]

@[expose] def initHybSessStExprExt : Expr OpsFExt [.bool] (hybSessStTy ℓ Pt) :=
  lFE
    (compilePureExpr (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (Γ := [.bool])
      (.pair
        (initHSE
          (CK := BitVec 256) (MK := BitVec 256)
          (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt) (.var .zero))
        (.inl .unit)))

@[expose] def realTrStepExt (jPos mSlot : ℕ) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT PlainT, hybSessStTy ℓ Pt]
      (.prod (.opt lctT) (hybSessStTy ℓ Pt)) :=
  let sIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
    Comp.sample (I := (I0Prg).withSamp _) (Sum.inl (Sum.inr ())) a
  let src : Comp _ ((I0Prg).withSamp _)
      [.prod (bt .ad) (bt .msg),
       stTy]
      (.prod (.opt (.prod .nat (bt .ct)))
        stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (transmitBody
        (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
        maxForwardJumps jPos mSlot sIdeal (some (fun x => sIdeal (.fst x))))
  liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def realChStepExt (jPos mSlot : ℕ) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT (.prod PlainT PlainT), hybSessStTy ℓ Pt]
      (.prod (.opt lctT) (hybSessStTy ℓ Pt)) :=
  let sIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
    Comp.sample (I := (I0Prg).withSamp _) (Sum.inl (Sum.inr ())) a
  let src : Comp _ ((I0Prg).withSamp _)
      [.prod (bt .ad)
        (.prod (bt .msg) (bt .msg)),
       stTy]
      (.prod (.opt (.prod .nat (bt .ct)))
        stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (challengeBody
        (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
        maxForwardJumps jPos mSlot sIdeal (some (fun x => sIdeal (.fst x))))
  liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def realCsStepExt (qSim : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.unit, hybSessStTy ℓ Pt]
      (.prod (.opt fsSendStT) (hybSessStTy ℓ Pt)) :=
  let src : Comp _ ((I0Prg).withSamp _)
      [.unit, stTy]
      (.prod (.opt rssTy) stTy) :=
    .bind (.ret (.var (.succ .zero)))
      (corruptSenderBody (I₀ := I0Prg)
        (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1 qSim la)
  liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def realDlStepExt (qSim jPos mSlot : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, hybSessStTy ℓ Pt]
      (.prod (.opt (fsRrT PlainT)) (hybSessStTy ℓ Pt)) :=
  let src : Comp _ ((I0Prg).withSamp _)
      [.prod (bt .ad)
        (.prod .nat (bt .ct)),
       stTy]
      (.prod (.opt (rrTy (bt .msg)))
        stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (deliverBody (I₀ := I0Prg)
        (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
        maxForwardJumps qSim jPos mSlot la (some (fun _ => .ret .none)))
  liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def realIjStepExt (qSim jPos mSlot : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, hybSessStTy ℓ Pt]
      (.prod (.opt (fsRrT PlainT)) (hybSessStTy ℓ Pt)) :=
  let src : Comp _ ((I0Prg).withSamp _)
      [.prod (bt .ad)
        (.prod .nat (bt .ct)),
       stTy]
      (.prod (.opt (rrTy (bt .msg)))
        stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (injectBody (I₀ := I0Prg)
        (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
        maxForwardJumps qSim jPos mSlot la (some (fun _ => .ret .none)))
  liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def slotOtccaImplExt (nf : Bool) (qSim : ℕ) :
    (g : OTCCATag) →
      Comp OpsFExt IfaceF
        [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
        (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt)))
  | .enc =>
    let encStep := liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotSaltEncC (Γ := [])
          C cpSC ℓ encT defaultIdOf 1 1 false qSim))
    .bind (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero)))))
      (.bind (encStep.renameM renId2)
        (.ret (.pair (.fst (.var .zero))
          (.tset (.var (.succ (.succ (.succ .zero))))
            (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))
  | .dec =>
    let decStep := liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotSaltDecC (Γ := [])
          C cpSC ℓ encT defaultIdOf 1 1 nf false qSim))
    .bind (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero)))))
      (.bind (decStep.renameM renId2)
        (.ret (.pair (.fst (.var .zero))
          (.tset (.var (.succ (.succ (.succ .zero))))
            (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))

@[expose] def liftSlotHybStepExt {qTy rTy : Ty SigA} (nf : Bool) (qSim : ℕ)
    (c : Comp OpsFsExt (slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt))) :
    Comp OpsFExt IfaceF [qTy, slotSessStTy ℓ Pt] (.prod rTy (slotSessStTy ℓ Pt)) :=
  .bind
    (substQueryComp (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := IfaceF)
      (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim) envSwapFst2
      (.snd (.var (.succ .zero))) (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c))
    (.ret (.pair (.fst (.fst (.var .zero))) (.pair (.snd (.fst (.var .zero))) (.snd (.var .zero)))))

@[expose] def slotTrStepExt (nf : Bool) (qSim N : ℕ) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT PlainT, slotSessStTy ℓ Pt]
      (.prod (.opt lctT) (slotSessStTy ℓ Pt)) :=
  let sIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
    Comp.sample (I := (I0Otcca).withSamp _) (Sum.inl ()) a
  let sEnc : ∀ {Δ}, Expr _ Δ (.prod (.prod .nat (bt .ad))
      (bt .msg)) →
      Comp _ ((I0Otcca).withSamp _) Δ (bt .ct) := fun iam =>
    .bind (Comp.query (I := (I0Otcca).withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
      (.caseOpt (.var .zero) (sIdeal (.fst (exprWk1 iam))) (.ret (.var .zero)))
  let src : Comp _ ((I0Otcca).withSamp _)
      [.prod (bt .ad) (bt .msg),
       stTy]
      (.prod (.opt (.prod .nat (bt .ct)))
        stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (transmitBody
        (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
        maxForwardJumps N N sIdeal (some sEnc))
  liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim
    (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def slotChStepExt (nf : Bool) (qSim N : ℕ) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT (.prod PlainT PlainT), slotSessStTy ℓ Pt]
      (.prod (.opt lctT) (slotSessStTy ℓ Pt)) :=
  let sIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
    Comp.sample (I := (I0Otcca).withSamp _) (Sum.inl ()) a
  let sEnc : ∀ {Δ}, Expr _ Δ (.prod (.prod .nat (bt .ad))
      (bt .msg)) →
      Comp _ ((I0Otcca).withSamp _) Δ (bt .ct) := fun iam =>
    .bind (Comp.query (I := (I0Otcca).withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
      (.caseOpt (.var .zero) (sIdeal (.fst (exprWk1 iam))) (.ret (.var .zero)))
  let src : Comp _ ((I0Otcca).withSamp _)
      [.prod (bt .ad)
        (.prod (bt .msg) (bt .msg)),
       stTy]
      (.prod (.opt (.prod .nat (bt .ct)))
        stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (challengeBody
        (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
        maxForwardJumps N N sIdeal (some sEnc))
  liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim
    (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def slotCsStepExt (qSim : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.unit, slotSessStTy ℓ Pt]
      (.prod (.opt fsSendStT) (slotSessStTy ℓ Pt)) :=
  .bind (.ret (.fst (.var (.succ .zero))))
    (.bind ((realCsStepExt ℓ Pt C Dh encPt encT lam qSim la).renameM renSwap2)
      (.ret (.pair (.fst (.var .zero))
        (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero)))))))))

@[expose] def slotDlStepExt (nf : Bool) (qSim N : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, slotSessStTy ℓ Pt]
      (.prod (.opt (fsRrT PlainT)) (slotSessStTy ℓ Pt)) :=
  let sDec : ∀ {Δ}, Expr _ Δ (.prod (.prod .nat (bt .ad))
      (bt .ct)) →
      Comp _ ((I0Otcca).withSamp _) Δ (.opt (bt .msg)) := fun iae =>
    Comp.query (I := (I0Otcca).withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
  let src : Comp _ ((I0Otcca).withSamp _)
      [.prod (bt .ad)
        (.prod .nat (bt .ct)),
       stTy]
      (.prod (.opt (rrTy (bt .msg)))
        stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (deliverBody (I₀ := I0Otcca)
        (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
        maxForwardJumps qSim N N la (some sDec))
  liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim
    (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def slotIjStepExt (nf : Bool) (qSim N : ℕ) (la : Bool) :
    Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, slotSessStTy ℓ Pt]
      (.prod (.opt (fsRrT PlainT)) (slotSessStTy ℓ Pt)) :=
  let sDec : ∀ {Δ}, Expr _ Δ (.prod (.prod .nat (bt .ad))
      (bt .ct)) →
      Comp _ ((I0Otcca).withSamp _) Δ (.opt (bt .msg)) := fun iae =>
    Comp.query (I := (I0Otcca).withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
  let src : Comp _ ((I0Otcca).withSamp _)
      [.prod (bt .ad)
        (.prod .nat (bt .ct)),
       stTy]
      (.prod (.opt (rrTy (bt .msg)))
        stTy) :=
    .bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
      (injectBody (I₀ := I0Otcca)
        (lAeadR C cpSC ℓ encT defaultIdOf) (lChainPRG C.F) 1 1
        maxForwardJumps qSim N N la (some sDec))
  liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim
    (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)

@[expose] def ensureSessInitExt {sTy : Ty SigA} (mkInit : Comp OpsFExt IfaceF [] sTy) :
    Comp OpsFExt IfaceF [.opt sTy] sTy :=
  .caseOpt (.var .zero) (mkInit.renameM renEmpty) (.ret (.var .zero))

@[expose] def initRealSessCompExt : Comp OpsFExt IfaceF [] (hybSessStTy ℓ Pt) :=
  .bind (Comp.sample (O := OpsFExt) (I := IfaceF) UniformSamplerTag.bool .unit)
    (.ret (initHybSessStExprExt ℓ Pt C Dh encPt encT lam))

@[expose] def initSlotSessCompExt : Comp OpsFExt IfaceF [] (slotSessStTy ℓ Pt) :=
  .bind (Comp.sample (O := OpsFExt) (I := IfaceF) UniformSamplerTag.bool .unit)
    (.ret (.pair (initHybSessStExprExt ℓ Pt C Dh encPt encT lam)
      (.tconst (liftStaticE (emptySaltSlotAtomExpr ℓ Pt C Dh encPt encT lam)))))

@[expose] def runLazyPubSessExt {sTy : Ty SigA}
    (mkInit : Comp OpsFExt IfaceF [] sTy)
    (trS : Comp OpsFExt IfaceF [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy))
    (chS : Comp OpsFExt IfaceF [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy))
    (csS : Comp OpsFExt IfaceF [.unit, sTy] (.prod (.opt fsSendStT) sTy))
    (crS : Comp OpsFExt IfaceF [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy))
    (dlS : Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy))
    (ijS : Comp OpsFExt IfaceF [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy)) :
    (g : FSAEADTag) →
      Comp OpsFExt IfaceF [(IfaceF).dom g, .prod .bool (.opt sTy)]
        (.prod ((IfaceF).cod g) (.prod .bool (.opt sTy)))
  | .tr =>
    .bind (.ret (.snd eV1R))
      (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
        (.bind (.ret (.pair (.pair (.fst eV2R) (.fst (.snd eV2R))) (.snd (.snd eV2R))))
          (.bind (trS.renameM renId2) (.ret (.pair (.fst eV0R) (.pair (.fst eV5R) (.some (.snd eV0R))))))))
  | .ch =>
    .bind (.ret (.snd eV1R))
      (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
        (.bind (.ret (.pair (.pair (.fst eV2R) (.fst (.fst (.snd eV2R))))
            (.pair (.snd (.fst (.snd eV2R))) (.snd (.snd (.snd eV2R))))))
          (.bind (chS.renameM renId2) (.ret (.pair (.fst eV0R) (.pair (.fst eV5R) (.some (.snd eV0R))))))))
  | .cs =>
    .bind (.ret (.snd eV1R))
      (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
        (.bind (csS.renameM renUnit2) (.ret (.pair (.fst eV0R) (.pair (.fst eV4R) (.some (.snd eV0R)))))))
  | .cr =>
    .bind (.ret (.snd eV1R))
      (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
        (.bind (crS.renameM renUnit2)
          (.ret (.pair (.fst eV0R) (.pair (.caseOpt (.fst eV0R) (.fst eV4R) (.bool true)) (.some (.snd eV0R)))))))
  | .dl =>
    let pubOptE : Expr OpsFExt [(IfaceF).dom .dl, .prod .bool (.opt sTy)] (.opt lpubT) :=
      liftStaticE (liftFsExpr (lPubOfExpr ℓ Pt C encT (.snd (.snd eV0R))))
    .caseOpt pubOptE (.ret (.pair .none eV1R))
      (.bind (.ret (.snd eV2R))
        (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
          (.bind (.ret (.pair (.pair (.fst eV3R) eV2R) (.snd eV3R)))
            (.bind (dlS.renameM renId2) (.bind (.ret (.fst eV0R))
              (.ret (.pair (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam eV0R eV5R))
                (.pair (.fst eV7R) (.some (.snd eV1R))))))))))
  | .ij =>
    let pubOptE : Expr OpsFExt [(IfaceF).dom .ij, .prod .bool (.opt sTy)] (.opt lpubT) :=
      liftStaticE (liftFsExpr (lPubOfExpr ℓ Pt C encT (.snd (.snd eV0R))))
    .caseOpt pubOptE (.ret (.pair (.ite (.fst eV1R) .none (.some (.inl .unit))) eV1R))
      (.bind (.ret (.snd eV2R))
        (.bind ((ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInit).renameM renId1)
          (.bind (.ret (.pair (.pair (.fst eV3R) eV2R) (.snd eV3R)))
            (.bind (ijS.renameM renId2) (.bind (.ret (.fst eV0R))
              (.ret (.pair (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam eV0R eV5R))
                (.pair (.fst eV7R) (.some (.snd eV1R))))))))))

/-- **Dynamic-identity router query macro (`routerQueryMacroExt`)** over `dynExtOps OpsF`. -/
@[expose] def routerQueryMacroExt (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    Comp OpsFExt IfaceF [.prod .nat ((IfaceF).dom (toFsTag g)), routerStTy ℓ Pt]
      (.prod ((IfaceF).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
  let N := authHopCutoff maxForwardJumps qR la
  let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0
  let mSlotR := if stage then N else 0
  let realStep := runLazyPubSessExt ℓ Pt C Dh encPt encT lam
    (initRealSessCompExt ℓ Pt C Dh encPt encT lam)
    (realTrStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR)
    (realChStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR)
    (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la)
    (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam))
    (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la)
    (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la)
    (toFsTag g)
  let slotStep := runLazyPubSessExt ℓ Pt C Dh encPt encT lam
    (initSlotSessCompExt ℓ Pt C Dh encPt encT lam)
    (slotTrStepExt ℓ Pt C Dh encPt encT lam stage qSim N)
    (slotChStepExt ℓ Pt C Dh encPt encT lam stage qSim N)
    (slotCsStepExt ℓ Pt C Dh encPt encT lam qSim la)
    (liftStaticC (slotCrStep ℓ Pt C Dh encPt encT lam))
    (slotDlStepExt ℓ Pt C Dh encPt encT lam stage qSim N la)
    (slotIjStepExt ℓ Pt C Dh encPt encT lam stage qSim N la)
    (toFsTag g)
  let runRealBranch :
      Comp OpsFExt IfaceF [.prod .nat ((IfaceF).dom (toFsTag g)), routerStTy ℓ Pt]
        (.prod ((IfaceF).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
    .bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.var .zero))))
      (.bind (.ret (.snd (.var (.succ .zero))))
        (.bind
          (realStep.renameM renId2)
          (.ret (.pair (.fst (.var .zero))
            (.pair
              (.tset (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
                (.fst (.var (.succ (.succ (.succ .zero)))))
                (.snd (.var .zero)))
              (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))
  let runSlotBranch :
      Comp OpsFExt IfaceF [.prod .nat ((IfaceF).dom (toFsTag g)), routerStTy ℓ Pt]
        (.prod ((IfaceF).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
    .bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.var .zero))))
      (.bind (.ret (.snd (.var (.succ .zero))))
        (.bind
          (slotStep.renameM renId2)
          (.ret (.pair (.fst (.var .zero))
            (.pair
              (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
              (.tset (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
                (.fst (.var (.succ (.succ (.succ .zero)))))
                (.snd (.var .zero))))))))
  .ite (.eqN (.fst (.var .zero)) (.nat j))
    (.bind (Comp.query (O := OpsFExt) (I := IfaceF) (toFsTag g) (.snd (.var .zero)))
      (.ret (.pair (.var .zero) (.var (.succ (.succ .zero))))))
    (.ite (.lt (.fst (.var .zero)) (.nat j))
      (if stage then runRealBranch else runSlotBranch)
      (if stage then runSlotBranch else runRealBranch))

omit [SampleableType Pt] in
private theorem instDynExpr_initHybSessStExprExt (idA idB : IdentityKey) :
    instDynExpr (LiftF) idA idB
        (initHybSessStExprExt ℓ Pt C Dh encPt encT lam) =
      initHybSessStExpr ℓ Pt C Dh encPt encT (idsOf idA idB) lam :=
  (instDynExpr_liftFsExprExt ℓ Pt C Dh encPt encT lam idA idB _).trans
    (congrArg liftFsExpr
      (instDynExpr_compilePureExpr (O₁ := hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
        (O₁' := hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB)) hybOpMap
        (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB))
        (LFs) idA idB hybBaseTy hybToDen _ _ _ _ _ _
        (instDynExpr_hybOpMacroExt ℓ C encT idA idB) _))

private theorem instDynComp_realStep_of_cast {Γ : List (Ty fsSig0)} {t : Ty fsSig0}
    (idA idB : IdentityKey)
    (c₁ : Comp (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
      ((I0Prg).withSamp (unifSamplers fsStateSampleSort (fun _ => 1))) Γ t)
    (c₂ : Comp (hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
      ((I0Prg).withSamp (unifSamplers fsStateSampleSort (fun _ => 1))) Γ t)
    (h : castOpsC hybOpMap (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB)) c₁ = c₂) :
    instDynComp (LiftF) idA idB
        (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
          (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c₁)) =
      liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)) c₂) := by
  have hB : instDynComp (LFs) idA idB
      (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c₁) =
      compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
        (castOpsC hybOpMap (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB)) c₁) := by
    dsimp only [prgZeroMacroBundleExt, prgZeroMacroBundle]
    exact instDynComp_compilePureComp
      (O₁ := hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf) (O₁' := hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
      hybOpMap (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB))
      (LFs) idA idB hybBaseTy hybToDen _ _ _ _ _ _
      (instDynExpr_hybOpMacroExt ℓ C encT idA idB)
      (fun _ => instDynComp_liftStaticC (LFs) idA idB _)
      (fun _ => instDynComp_liftStaticC (LFs) idA idB _) c₁
  exact (instDynComp_liftFsCoinCompExt ℓ Pt C Dh encPt encT lam idA idB _).trans
    (congrArg liftFsCoinComp (hB.trans (congrArg (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))) h)))

private theorem instDynComp_slotOtccaImplExt (idA idB : IdentityKey) (nf : Bool) (qSim : ℕ)
    (g : OTCCATag) :
    instDynComp (LiftF) idA idB
        (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim g) =
      slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim g := by
  have hStep : ∀ {t₁ t₂ t : Ty (saltWireSig Pt ℓ)} {Δ : List (Ty SigA)}
      {c₁ : Comp (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
        (slotOtccaIface C cpSC ℓ encT 1) [t₁, t₂] t}
      {c₂ : Comp (swOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
        (slotOtccaIface C cpSC ℓ encT 1) [t₁, t₂] t},
      castOpsC swOpMap (swDomEq ℓ C encT (idsOf idA idB)) (swCodEq ℓ C encT (idsOf idA idB)) c₁ = c₂ →
      instDynComp (LiftF) idA idB
        ((liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
          (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c₁)).renameM (renId2 (Γ := Δ))) =
      (liftNoQuerySlotComp (Dh := Dh) (encPt := encPt) (lam := lam) .none .none
        (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)) c₂)).renameM (renId2 (Γ := Δ)) := by
    intro _ _ _ Δ c₁ c₂ h
    have hB : instDynComp LFs idA idB
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c₁) =
        compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
          (castOpsC swOpMap (swDomEq ℓ C encT (idsOf idA idB)) (swCodEq ℓ C encT (idsOf idA idB)) c₁) := by
      dsimp only [slotSwMacroBundleExt, slotSwMacroBundle]
      exact instDynComp_compilePureComp (O₁ := swOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
        (O₁' := swOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB)) swOpMap
        (swDomEq ℓ C encT (idsOf idA idB)) (swCodEq ℓ C encT (idsOf idA idB))
        LFs idA idB swBaseTy swToDen _ _ _ _ _ _
        (instDynExpr_swOpMacroExt ℓ C encT idA idB)
        (fun _ => instDynComp_liftStaticC LFs idA idB _)
        (fun _ => instDynComp_liftStaticC LFs idA idB _) c₁
    rw [instDynComp_renameM, instDynComp_liftNoQuerySlotCompExt]
    exact congrArg (fun x => (liftNoQuerySlotComp (Dh := Dh) (encPt := encPt) (lam := lam) .none .none x).renameM (renId2 (Γ := Δ)))
      (hB.trans (congrArg (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))) h))
  cases g
  · exact congrArg (fun x => Comp.bind (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero)))))
      (.bind x (.ret (.pair (.fst (.var .zero)) (.tset (.var (.succ (.succ (.succ .zero))))
        (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))
      (hStep (castOpsC_slotSaltEncC ℓ C encT cpSC defaultIdOf (idsOf idA idB) false qSim))
  · exact congrArg (fun x => Comp.bind (.ret (.tget (.var (.succ .zero)) (.fst (.fst (.var .zero)))))
      (.bind x (.ret (.pair (.fst (.var .zero)) (.tset (.var (.succ (.succ (.succ .zero))))
        (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))
      (hStep (castOpsC_slotSaltDecC ℓ C encT cpSC defaultIdOf (idsOf idA idB) nf false qSim))

private theorem instDynComp_slotStep_of_cast {qTy rTy : Ty fsSig0} (idA idB : IdentityKey) (nf : Bool) (qSim : ℕ)
    (c₁ : Comp (hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
      ((I0Otcca).withSamp (unifSamplers fsStateSampleSort (fun _ => 1)))
      [qTy, stTy] (.prod rTy stTy))
    (c₂ : Comp (hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
      ((I0Otcca).withSamp (unifSamplers fsStateSampleSort (fun _ => 1)))
      [qTy, stTy] (.prod rTy stTy))
    (h : castOpsC hybOpMap (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB)) c₁ = c₂) :
    instDynComp (LiftF) idA idB
        (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim
          (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c₁)) =
      liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)) c₂) := by
  have henv : ∀ ⦃u⦄ (v : Var [mapTy hybBaseTy qTy, hybSessStTy ℓ Pt] u),
      instDynExpr (LiftF) idA idB
        (envSwapFst2 (r := .tbl (saltSlotStAtomTy ℓ Pt)) v) = envSwapFst2 v := by
    intro _ v; rcases v with _ | _ | z; rfl; rfl; exact nomatch z
  have hB : instDynComp (LFs) idA idB
      (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c₁) =
      compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
        (castOpsC hybOpMap (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB)) c₁) := by
    dsimp only [multiMacroBundleExt, multiMacroBundle]
    exact instDynComp_compilePureComp (O₁ := hybOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
      (O₁' := hybOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB)) hybOpMap
      (hybDomEq ℓ C encT (idsOf idA idB)) (hybCodEq ℓ C encT (idsOf idA idB))
      (LFs) idA idB hybBaseTy hybToDen _ _ _ _ _ _
      (instDynExpr_hybOpMacroExt ℓ C encT idA idB)
      (fun _ => instDynComp_liftStaticC (LFs) idA idB _)
      (fun _ => instDynComp_liftStaticC (LFs) idA idB _) c₁
  exact congrArg (fun x => Comp.bind x
      (.ret (.pair (.fst (.fst (.var .zero))) (.pair (.snd (.fst (.var .zero))) (.snd (.var .zero))))))
    ((instDynComp_substQueryComp (LiftF) (fun _ _ _ => rfl) idA idB
      (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e) (fun s {_} e => liftBaseSamp s e)
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim)
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim)
      (fun s {_} e => instDynComp_liftBaseSampExt ℓ Pt C Dh encPt encT lam idA idB s e)
      (instDynComp_slotOtccaImplExt ℓ Pt C Dh encPt encT lam idA idB nf qSim) henv rfl
      (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c₁))).trans
      (congrArg (substQueryComp (fun s {_} e => liftBaseSamp s e)
          (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) nf qSim)
          envSwapFst2 (.snd (.var (.succ .zero))))
        ((instDynComp_liftFsSlotCompExt ℓ Pt C Dh encPt encT lam idA idB _).trans
          (congrArg liftFsSlotComp (hB.trans
            (congrArg (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))) h))))))

private theorem instDynComp_runLazyPubSessExt {sTy : Ty SigA} (idA idB : IdentityKey)
    (mkInitE : Comp OpsFExt IfaceF [] sTy) (mkInit : Comp OpsF IfaceF [] sTy)
    {trSE trS chSE chS csSE csS crSE crS dlSE dlS ijSE ijS}
    (hInit : instDynComp (LiftF) idA idB mkInitE = mkInit)
    (hTr : instDynComp (LiftF) idA idB trSE = trS)
    (hCh : instDynComp (LiftF) idA idB chSE = chS)
    (hCs : instDynComp (LiftF) idA idB csSE = csS)
    (hCr : instDynComp (LiftF) idA idB crSE = crS)
    (hDl : instDynComp (LiftF) idA idB dlSE = dlS)
    (hIj : instDynComp (LiftF) idA idB ijSE = ijS)
    (g : FSAEADTag) :
    instDynComp (LiftF) idA idB
        (runLazyPubSessExt ℓ Pt C Dh encPt encT lam mkInitE trSE chSE csSE crSE dlSE ijSE g) =
      runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g := by
  have hens : instDynComp (LiftF) idA idB
      (ensureSessInitExt ℓ Pt C Dh encPt encT lam mkInitE) = ensureSessInit ℓ Pt C Dh encPt encT lam mkInit := by
    simp only [ensureSessInitExt, ensureSessInit, instDynComp, instDynExpr, instDynComp_renameM, hInit]
  cases g <;>
    simp only [runLazyPubSessExt, runLazyPubSess, instDynComp, instDynExpr,
      instDynComp_renameM, instDynExpr_liftStaticE, hens, hTr, hCh, hCs, hCr, hDl, hIj]

private theorem instDynComp_routerQueryMacroExt (idA idB : IdentityKey)
    (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    instDynComp LiftF idA idB (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) =
      routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) stage la j qR g := by
  let N := authHopCutoff maxForwardJumps qR la
  let qS := 2 * qR + 4
  let id' := idsOf idA idB
  let f := lChainPRG C.F
  let idl := lIdeal C cpSC ℓ encT
  have hCs : instDynComp LiftF idA idB (realCsStepExt ℓ Pt C Dh encPt encT lam qS la) =
      realCsStep ℓ Pt C Dh encPt encT id' lam qS la :=
    instDynComp_realStep_of_cast ℓ Pt C Dh encPt encT lam idA idB _ _ (castOpsC_realCsSrc_poly _ _ f qS la)
  have hSCs : instDynComp LiftF idA idB (slotCsStepExt ℓ Pt C Dh encPt encT lam qS la) =
      slotCsStep ℓ Pt C Dh encPt encT (idOf := id') (lam := lam) qS la := by
    dsimp only [slotCsStepExt, slotCsStep, instDynComp, instDynExpr]; rw [instDynComp_renameM, hCs]
  have hReal (jP mS : ℕ) : instDynComp LiftF idA idB
      (runLazyPubSessExt ℓ Pt C Dh encPt encT lam (initRealSessCompExt ℓ Pt C Dh encPt encT lam)
        (realTrStepExt ℓ Pt C Dh encPt encT lam jP mS) (realChStepExt ℓ Pt C Dh encPt encT lam jP mS)
        (realCsStepExt ℓ Pt C Dh encPt encT lam qS la) (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam))
        (realDlStepExt ℓ Pt C Dh encPt encT lam qS jP mS la)
        (realIjStepExt ℓ Pt C Dh encPt encT lam qS jP mS la) (toFsTag g)) =
      runLazyPubSess ℓ Pt C Dh encPt encT lam (initRealSessComp ℓ Pt C Dh encPt encT (idOf := id') (lam := lam))
        (realTrStep ℓ Pt C Dh encPt encT id' lam jP mS) (realChStep ℓ Pt C Dh encPt encT id' lam jP mS)
        (realCsStep ℓ Pt C Dh encPt encT id' lam qS la) (realCrStep ℓ Pt C Dh encPt encT lam)
        (realDlStep ℓ Pt C Dh encPt encT id' lam qS jP mS la)
        (realIjStep ℓ Pt C Dh encPt encT id' lam qS jP mS la) (toFsTag g) :=
    instDynComp_runLazyPubSessExt ℓ Pt C Dh encPt encT lam idA idB
      (initRealSessCompExt ℓ Pt C Dh encPt encT lam) (initRealSessComp ℓ Pt C Dh encPt encT (idOf := id') (lam := lam))
      (by simp only [initRealSessCompExt, initRealSessComp, instDynComp, instDynExpr, instDynExpr_initHybSessStExprExt, id'])
      (instDynComp_realStep_of_cast ℓ Pt C Dh encPt encT lam idA idB _ _ (castOpsC_realTrSrc_poly _ _ f idl maxForwardJumps jP mS))
      (instDynComp_realStep_of_cast ℓ Pt C Dh encPt encT lam idA idB _ _ (castOpsC_realChSrc_poly _ _ f idl maxForwardJumps jP mS))
      hCs (instDynComp_liftStaticC LiftF idA idB (realCrStep ℓ Pt C Dh encPt encT lam))
      (instDynComp_realStep_of_cast ℓ Pt C Dh encPt encT lam idA idB _ _ (castOpsC_realDlSrc_poly _ _ f maxForwardJumps qS jP mS la))
      (instDynComp_realStep_of_cast ℓ Pt C Dh encPt encT lam idA idB _ _ (castOpsC_realIjSrc_poly _ _ f maxForwardJumps qS jP mS la))
      (toFsTag g)
  have hSlot (st : Bool) : instDynComp LiftF idA idB
      (runLazyPubSessExt ℓ Pt C Dh encPt encT lam (initSlotSessCompExt ℓ Pt C Dh encPt encT lam)
        (slotTrStepExt ℓ Pt C Dh encPt encT lam st qS N) (slotChStepExt ℓ Pt C Dh encPt encT lam st qS N)
        (slotCsStepExt ℓ Pt C Dh encPt encT lam qS la) (liftStaticC (slotCrStep ℓ Pt C Dh encPt encT lam))
        (slotDlStepExt ℓ Pt C Dh encPt encT lam st qS N la) (slotIjStepExt ℓ Pt C Dh encPt encT lam st qS N la) (toFsTag g)) =
      runLazyPubSess ℓ Pt C Dh encPt encT lam (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := id') (lam := lam))
        (slotTrStep ℓ Pt C Dh encPt encT (idOf := id') (lam := lam) st qS N)
        (slotChStep ℓ Pt C Dh encPt encT (idOf := id') (lam := lam) st qS N)
        (slotCsStep ℓ Pt C Dh encPt encT (idOf := id') (lam := lam) qS la) (slotCrStep ℓ Pt C Dh encPt encT lam)
        (slotDlStep ℓ Pt C Dh encPt encT (idOf := id') (lam := lam) st qS N la)
        (slotIjStep ℓ Pt C Dh encPt encT (idOf := id') (lam := lam) st qS N la) (toFsTag g) :=
    instDynComp_runLazyPubSessExt ℓ Pt C Dh encPt encT lam idA idB
      (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := id') (lam := lam))
      (by simp only [initSlotSessCompExt, initSlotSessComp, instDynComp, instDynExpr,
            instDynExpr_initHybSessStExprExt, instDynExpr_liftStaticE, id'])
      (instDynComp_slotStep_of_cast ℓ Pt C Dh encPt encT lam idA idB st qS _ _ (castOpsC_slotTrSrc_poly _ _ f idl maxForwardJumps _))
      (instDynComp_slotStep_of_cast ℓ Pt C Dh encPt encT lam idA idB st qS _ _ (castOpsC_slotChSrc_poly _ _ f idl maxForwardJumps _))
      hSCs (instDynComp_liftStaticC LiftF idA idB (slotCrStep ℓ Pt C Dh encPt encT lam))
      (instDynComp_slotStep_of_cast ℓ Pt C Dh encPt encT lam idA idB st qS _ _ (castOpsC_slotDlSrc_poly _ _ f idl maxForwardJumps qS _ la))
      (instDynComp_slotStep_of_cast ℓ Pt C Dh encPt encT lam idA idB st qS _ _ (castOpsC_slotIjSrc_poly _ _ f idl maxForwardJumps qS _ la))
      (toFsTag g)
  dsimp only [N, qS, id'] at hReal hSlot
  cases stage <;>
    simp only [routerQueryMacroExt, routerQueryMacro, Bool.false_eq_true, ↓reduceIte,
      instDynComp, instDynExpr, instDynComp_renameM, hReal, hSlot]

end RouterExt

/-! ## Part C: Zero-Cast `castCkaOps` & `compileFsMulti{,DF}AtomicExt` -/

section MultiFsCompilers

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (lam : Pt)

local notation "SigA" => (atomicSig ℓ Pt)
local notation "OpsF" => (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "OpsFExt" => dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "LiftF" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "SigCKA" =>
  CryptoGames.CKA.ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "IfaceMultiCKA" =>
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "IfaceSingleCKA" =>
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))


local notation "PrngSM" =>
  prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "PrngSMDF" =>
  prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "SMspec" =>
  CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
local notation "SMspecDF" =>
  CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)

private theorem compilePureAuxComp_fsMulti_castCkaC_heq (idOf : Party → IdentityKey) (qep qR B0 : ℕ)
    {Γ : List (Ty SigCKA)} {t : Ty SigCKA}
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) IfaceMultiCKA Γ t) :
    HEq (compilePureAuxComp
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c)
        (compilePureAuxComp
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
          (castCkaC c)) := by
  have h :
      compilePureAuxComp
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
          (castCkaC c) =
        compilePureAuxComp
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256)))
          c :=
    compilePureAuxComp_castCkaC (fSortCKA ℓ Pt)
      (ckaOpMacro ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0) (fun o => by cases o <;> rfl)
      (fsMultiSampMacro ℓ Pt C Dh encPt encT lam qep qR B0 ($ᵗ (BitVec 256))) _ c
  exact (heq_of_eq h).symm

@[expose] def fig8SplitInExt : Expr OpsFExt [.unit] (.prod .unit (.prod IdKey IdKey)) :=
  .pair .unit (.pair (dynPartyIdKeyE .A) (dynPartyIdKeyE .B))

@[expose, reducible] def ckaToFig8AdaptersExt :
    PureAuxAdapters (S₁ := SigCKA) (fSortCKA ℓ Pt) OpsFExt PrngSM (fig8SmCodec ℓ Pt)
      (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool where
  splitIn := fig8SplitInExt ℓ Pt C Dh encPt encT lam
  adaptAIn := .unit
  adaptQ := liftStaticE (fig8AdaptQ ℓ Pt C Dh encPt encT lam)
  adaptR := liftStaticE (fig8AdaptR ℓ Pt C Dh encPt encT lam)
  adaptAOut := .var .zero
  adaptOut := .var .zero

@[expose, reducible] def ckaDFToFig8AdaptersExt :
    PureAuxAdapters (S₁ := SigCKA) (fSortCKA ℓ Pt) OpsFExt PrngSMDF (fig8SmCodecDF ℓ Pt)
      (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool where
  splitIn := fig8SplitInExt ℓ Pt C Dh encPt encT lam
  adaptAIn := .unit
  adaptQ := liftStaticE (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)
  adaptR := liftStaticE (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)
  adaptAOut := .var .zero
  adaptOut := .var .zero

@[expose] def compilePureAuxRedLift {ι₂ κ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface SigA T₂}
    {G : OracleSpec κ} {C₁ : GameCodec SigCKA G} {C₂ : GameCodec SigA G}
    (fSort : CKASort → Ty SigA)
    (A : PureAuxAdapters (S₁ := SigCKA) fSort OpsFExt C₁ C₂ (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool) (σ₀ : Ty SigCKA)
    (cInit : Comp OpsF I₂ (mapCtx (S₁ := SigCKA) fSort (.prod IdKey IdKey) [.unit])
      (mapTy (S₁ := SigCKA) fSort (.prod .unit σ₀)))
    (cHdl : Comp OpsF I₂ (mapCtx (S₁ := SigCKA) fSort (.prod IdKey IdKey) [σ₀, C₁.Q])
      (mapTy (S₁ := SigCKA) fSort (.prod C₁.R σ₀)))
    (cFin : Comp OpsF I₂ (mapCtx (S₁ := SigCKA) fSort (.prod IdKey IdKey) [σ₀, .bool])
      (mapTy (S₁ := SigCKA) fSort .bool)) :
    CostedReduction OpsFExt I₂ G C₂ .unit .unit .bool .bool where
  σ := .prod (mapTy (S₁ := SigCKA) fSort σ₀) (.prod IdKey IdKey)
  init :=
    .bind (.ret A.splitIn) (.bind (.ret (.snd (.var .zero))) (.bind (.ret (.fst (.var (.succ .zero))))
      (.bind (Comp.wkTop2 (liftStaticC cInit))
        (.ret (.pair (.letE (.fst (.var .zero)) (Expr.wkTop1 A.adaptAIn))
          (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero)))))))))
  handle :=
    .bind (.ret (.snd (.var .zero))) (.bind (.ret (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 A.adaptQ)))
      (.bind (.ret (.fst (.var (.succ (.succ .zero))))) (.bind (Comp.wkTop3 (liftStaticC cHdl))
        (.ret (.pair (.letE (.fst (.var .zero)) (callAdaptR A.adaptR))
          (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))))))
  finish :=
    .bind (.ret (.snd (.var .zero))) (.bind (.ret (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 A.adaptAOut)))
      (.bind (.ret (.fst (.var (.succ (.succ .zero))))) (.bind (Comp.wkTop3 (liftStaticC cFin))
        (.ret (.letE (.var .zero) (Expr.wkTop1 A.adaptOut))))))

omit [SampleableType Pt] in
private theorem instDynRed_compilePureAuxRedLift {O₁' : Ops SigCKA} {ι κ : Type}
    {T : OracleSpec ι} {I₁ : Iface SigCKA T} {I₂ : Iface SigA T} {G : OracleSpec κ}
    {C₁ : GameCodec SigCKA G} {C₂ : GameCodec SigA G} (idA idB : IdentityKey)
    (M : PureAuxBundle SigCKA SigA O₁' OpsF I₁ I₂ (.prod IdKey IdKey))
    (A : PureAuxAdapters M.fSort OpsF C₁ C₂ (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool)
    (R : CostedReduction O₁' I₁ G C₁ .unit .unit .bool .bool)
    (qAd : Expr OpsF [C₂.Q] (mapTy M.fSort C₁.Q)) (rAd : Expr OpsF [mapTy M.fSort C₁.R, C₂.Q] C₂.R)
    (hA : A = { splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf idA idB) lam
                adaptAIn := .unit, adaptQ := qAd, adaptR := rAd
                adaptAOut := .var .zero, adaptOut := .var .zero })
    (cInit cHdl cFin) (hInit : cInit = compilePureAuxComp M R.init)
    (hHdl : cHdl = compilePureAuxComp M R.handle) (hFin : cFin = compilePureAuxComp M R.finish) :
    instDynRed (LiftF) idA idB
      (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam M.fSort
        { splitIn := fig8SplitInExt ℓ Pt C Dh encPt encT lam, adaptAIn := .unit
          adaptQ := liftStaticE qAd, adaptR := liftStaticE rAd
          adaptAOut := .var .zero, adaptOut := .var .zero } R.σ cInit cHdl cFin) =
      compilePureAuxRed M A R := by
  subst hA hInit hHdl hFin
  refine mkCostedReduction_eq ?_ ?_ ?_
  · simp only [compilePureAuxRedLift, instDynComp,
      instDynExpr, Expr.wkTop1, callAdaptR, Comp.wkTop2, Comp.wkTop3,
      instDynExpr_renameM, instDynComp_renameM, instDynComp_liftStaticC]
    rfl
  · simp only [compilePureAuxRedLift, instDynComp,
      instDynExpr, Expr.wkTop1, callAdaptR, Comp.wkTop2, Comp.wkTop3,
      instDynExpr_renameM, instDynComp_renameM, instDynExpr_liftStaticE, instDynComp_liftStaticC]
  · simp only [compilePureAuxRedLift, instDynComp,
      instDynExpr, Expr.wkTop1, callAdaptR, Comp.wkTop2, Comp.wkTop3,
      instDynExpr_renameM, instDynComp_renameM, instDynComp_liftStaticC]

/-- **Dynamic-identity multi-session `SM.spec` FS-AEAD compiler (`compileFsMultiAtomicExt`).** -/
@[expose] def compileFsMultiAtomicExt (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      IfaceMultiCKA SMspec PrngSM .unit .unit .bool .bool) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt) SMspec (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
  if ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0 then
    substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
      (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
      (fun s {_} e => Comp.sample (O := OpsFExt) (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
      (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam M₀.fSort
        (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
        (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish))
  else
    { σ := .unit, init := .ret (.pair .unit .unit), handle := .ret (.pair (.inl .none) .unit)
      finish := .ret (.bool false) }

/-- **Dynamic-identity multi-session `SM.specDF` FS-AEAD compiler (`compileFsMultiDFAtomicExt`).** -/
@[expose] def compileFsMultiDFAtomicExt (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      IfaceMultiCKA SMspecDF PrngSMDF .unit .unit .bool .bool) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt) SMspecDF (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
  if ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0 then
    substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
      (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
      (fun s {_} e => Comp.sample (O := OpsFExt) (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
      (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam M₀.fSort
        (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
        (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish))
  else
    { σ := .unit, init := .ret (.pair .unit .unit), handle := .ret (.pair (.inl .none) .unit)
      finish := .ret (.bool false) }

private theorem fsMultiPureAuxBundle_fSort (idOf : Party → IdentityKey) (qep qR B0 : ℕ) :
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).fSort =
      fSortCKA ℓ Pt := rfl

private theorem instDynRed_substQueryRed_compilePureAux {O₁' : Ops SigCKA} {κ : Type}
    {G : OracleSpec κ} {C₁ : GameCodec SigCKA G} {C₂ : GameCodec SigA G}
    (idA idB : IdentityKey) (qep qR B0 : ℕ) {τS : Ty SigA}
    (initE : Expr OpsF [.unit] τS)
    (qMExt : (g : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).Tag) →
      Comp OpsFExt (fsaeadHeaderIface ℓ Pt)
        [(fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g, τS]
        (.prod ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).cod g) τS))
    (qM : (g : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).Tag) →
      Comp OpsF (fsaeadHeaderIface ℓ Pt)
        [(fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g, τS]
        (.prod ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).cod g) τS))
    (hqM : ∀ g, instDynComp (LiftF) idA idB (qMExt g) = qM g)
    (M : PureAuxBundle SigCKA SigA O₁' OpsF IfaceMultiCKA
      (fsaeadMultiAtomicIface ℓ Pt qep qR B0) (.prod IdKey IdKey))
    (fSort₀ : CKASort → Ty SigA) (hfSort : M.fSort = fSort₀)
    (A : PureAuxAdapters M.fSort OpsF C₁ C₂ (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool)
    (R : CostedReduction O₁' IfaceMultiCKA G C₁ .unit .unit .bool .bool)
    (σ₀ : Ty SigCKA) (hσ : R.σ = σ₀)
    (qAd : Expr OpsF [C₂.Q] (mapTy (S₁ := SigCKA) fSort₀ C₁.Q))
    (rAd : Expr OpsF [mapTy (S₁ := SigCKA) fSort₀ C₁.R, C₂.Q] C₂.R)
    (hA : HEq A ({ splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf idA idB) lam, adaptAIn := .unit
                   adaptQ := qAd, adaptR := rAd, adaptAOut := .var .zero, adaptOut := .var .zero } :
      PureAuxAdapters (S₁ := SigCKA) fSort₀ OpsF C₁ C₂ (.prod IdKey IdKey)
        .unit .unit .bool .bool .unit .unit .bool .bool))
    (cInit : Comp OpsF (fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (mapCtx (S₁ := SigCKA) fSort₀ (.prod IdKey IdKey) [.unit]) (mapTy (S₁ := SigCKA) fSort₀ (.prod .unit σ₀)))
    (cHdl : Comp OpsF (fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (mapCtx (S₁ := SigCKA) fSort₀ (.prod IdKey IdKey) [σ₀, C₁.Q]) (mapTy (S₁ := SigCKA) fSort₀ (.prod C₁.R σ₀)))
    (cFin : Comp OpsF (fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (mapCtx (S₁ := SigCKA) fSort₀ (.prod IdKey IdKey) [σ₀, .bool]) (mapTy (S₁ := SigCKA) fSort₀ .bool))
    (hInit : HEq cInit (compilePureAuxComp M R.init))
    (hHdl : HEq cHdl (compilePureAuxComp M R.handle))
    (hFin : HEq cFin (compilePureAuxComp M R.finish)) :
    instDynRed (LiftF) idA idB
      (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (liftStaticE initE)
        (fun s {_} e => Comp.sample (O := OpsFExt) (I := fsaeadHeaderIface ℓ Pt) s e) qMExt
        (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam fSort₀
          { splitIn := fig8SplitInExt ℓ Pt C Dh encPt encT lam, adaptAIn := .unit
            adaptQ := liftStaticE qAd, adaptR := liftStaticE rAd
            adaptAOut := .var .zero, adaptOut := .var .zero } σ₀ cInit cHdl cFin)) =
      substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        initE
        (fun s {_} e => Comp.sample (O := OpsF) (I := fsaeadHeaderIface ℓ Pt) s e) qM
        (compilePureAuxRed M A R) := by
  subst hfSort hσ
  exact (instDynRed_substQueryRed (LiftF) (fun _ _ _ => rfl) idA idB _ _
    (instDynExpr_liftStaticE (LiftF) idA idB initE) _ _ _ _
    (fun _ {_} _ => rfl) hqM _).trans
    (congrArg (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := fsaeadHeaderIface ℓ Pt) initE
        (fun s {_} e => Comp.sample (O := OpsF) (I := fsaeadHeaderIface ℓ Pt) s e) qM)
      (instDynRed_compilePureAuxRedLift ℓ Pt C Dh encPt encT lam idA idB
        M A R qAd rAd (eq_of_heq hA) cInit cHdl cFin (eq_of_heq hInit) (eq_of_heq hHdl) (eq_of_heq hFin)))

private theorem castCkaR_sigma_poly
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
    {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
    {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
    {lam₀ : I} {defaultE : E}
    {fsIS₁ fsIS₂ : K → SS} {fsIR₁ fsIR₂ : K → RS}
    {fsS₁ fsS₂ : SS → CryptoGames.SM.Construction.Header T → M → SS × E}
    {fsR₁ fsR₂ : RS → CryptoGames.SM.Construction.Header T → E → Option (RS × ℕ × M)}
    {ι κ : Type} {TSpec : OracleSpec ι}
    {Ifc : Iface (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E) TSpec}
    {G : OracleSpec κ}
    {Cd : GameCodec (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E) G}
    {rIn aIn aOut out : Ty (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
    (R : CostedReduction (CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive
      prngInit prngUp fsIS₁ fsIR₁ fsS₁ fsR₁ eqT eqI eqM eqE lam₀ defaultE) Ifc G Cd rIn aIn aOut out) :
    (castCkaR (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂) R).σ = R.σ := rfl

private theorem castCkaR_fields_heq_poly
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
    {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
    {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
    {lam₀ : I} {defaultE : E}
    {fsIS₁ fsIS₂ : K → SS} {fsIR₁ fsIR₂ : K → RS}
    {fsS₁ fsS₂ : SS → CryptoGames.SM.Construction.Header T → M → SS × E}
    {fsR₁ fsR₂ : RS → CryptoGames.SM.Construction.Header T → E → Option (RS × ℕ × M)}
    {ι κ : Type} {TSpec : OracleSpec ι}
    {Ifc : Iface (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E) TSpec}
    {G : OracleSpec κ}
    {Cd : GameCodec (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E) G}
    {rIn aIn aOut out : Ty (CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
    (R : CostedReduction (CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive
      prngInit prngUp fsIS₁ fsIR₁ fsS₁ fsR₁ eqT eqI eqM eqE lam₀ defaultE) Ifc G Cd rIn aIn aOut out) :
    HEq (castCkaC (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂) R.init)
        (castCkaR (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂) R).init ∧
    HEq (castCkaC (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂) R.handle)
        (castCkaR (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂) R).handle ∧
    HEq (castCkaC (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂) R.finish)
        (castCkaR (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂) R).finish :=
  ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

omit [SampleableType Pt] in
private theorem congr_compilePureAuxComp_heq {O₁' : Ops SigCKA} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface SigCKA T} {I₂ : Iface SigA T}
    (M : PureAuxBundle SigCKA SigA O₁' OpsF I₁ I₂ (.prod IdKey IdKey))
    {Γ₁ Γ₂ : List (Ty SigCKA)} {t₁ t₂ : Ty SigCKA}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂)
    {c₁ : Comp O₁' I₁ Γ₁ t₁} {c₂ : Comp O₁' I₁ Γ₂ t₂} (hc : HEq c₁ c₂) :
    HEq (compilePureAuxComp M c₁) (compilePureAuxComp M c₂) := by
  subst hΓ ht; cases eq_of_heq hc; exact HEq.rfl

private theorem instDynRed_compileFsMulti_core {κ : Type} {G : OracleSpec κ}
    {C₁ : GameCodec SigCKA G} {C₂ : GameCodec SigA G} (idA idB : IdentityKey)
    (stage la : Bool) (j qep qR B0 : ℕ)
    (qAd : Expr OpsF [C₂.Q] (mapTy (fSortCKA ℓ Pt) C₁.Q))
    (rAd : Expr OpsF [mapTy (fSortCKA ℓ Pt) C₁.R, C₂.Q] C₂.R)
    (A : PureAuxAdapters (fSortCKA ℓ Pt) OpsF C₁ C₂ (.prod IdKey IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool)
    (hA : A = { splitIn := fig8SplitIn ℓ Pt C Dh encPt encT (idsOf idA idB) lam, adaptAIn := .unit
                adaptQ := qAd, adaptR := rAd, adaptAOut := .var .zero, adaptOut := .var .zero })
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      IfaceMultiCKA G C₁ .unit .unit .bool .bool) :
    let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    instDynRed (LiftF) idA idB
      (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
        (fun s {_} e => Comp.sample (O := OpsFExt) (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
        (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam M₀.fSort
          { splitIn := fig8SplitInExt ℓ Pt C Dh encPt encT lam, adaptAIn := .unit
            adaptQ := liftStaticE qAd, adaptR := liftStaticE rAd
            adaptAOut := .var .zero, adaptOut := .var .zero }
          R₀.σ (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle)
          (compilePureAuxComp M₀ R₀.finish))) =
      substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (fun s {_} e => Comp.sample (O := OpsF) (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) stage la j qR)
        (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam qep qR B0 ($ᵗ (BitVec 256)))
          A (castCkaR R₀)) :=
  let hSig := castCkaR_sigma_poly R₀
  let hFlds := castCkaR_fields_heq_poly R₀
  let M₁ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam qep qR B0 ($ᵗ (BitVec 256))
  instDynRed_substQueryRed_compilePureAux ℓ Pt C Dh encPt encT lam idA idB qep qR B0
    (initRouterStExpr ℓ Pt C Dh encPt encT lam)
    (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) stage la j qR)
    (instDynComp_routerQueryMacroExt ℓ Pt C Dh encPt encT lam idA idB stage la j qR)
    M₁
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).fSort
    ((fsMultiPureAuxBundle_fSort ℓ Pt C Dh encPt encT lam (idsOf idA idB) qep qR B0).trans
      (fsMultiPureAuxBundle_fSort ℓ Pt C Dh encPt encT lam defaultIdOf qep qR B0).symm)
    A (castCkaR R₀) R₀.σ hSig qAd rAd (heq_of_eq hA) _ _ _
    ((compilePureAuxComp_fsMulti_castCkaC_heq ℓ Pt C Dh encPt encT lam (idsOf idA idB) qep qR B0 R₀.init).trans
      (congr_compilePureAuxComp_heq ℓ Pt C Dh encPt encT lam M₁ rfl
        (congrArg (.prod .unit) hSig.symm) hFlds.1))
    ((compilePureAuxComp_fsMulti_castCkaC_heq ℓ Pt C Dh encPt encT lam (idsOf idA idB) qep qR B0 R₀.handle).trans
      (congr_compilePureAuxComp_heq ℓ Pt C Dh encPt encT lam M₁
        (congrArg (fun x => [x, C₁.Q]) hSig.symm) (congrArg (.prod C₁.R) hSig.symm) hFlds.2.1))
    ((compilePureAuxComp_fsMulti_castCkaC_heq ℓ Pt C Dh encPt encT lam (idsOf idA idB) qep qR B0 R₀.finish).trans
      (congr_compilePureAuxComp_heq ℓ Pt C Dh encPt encT lam M₁
        (congrArg (fun x => [x, .bool]) hSig.symm) rfl hFlds.2.2))

private theorem instDynRed_compileFsMultiAtomicExt (idA idB : IdentityKey) (stage la : Bool)
    (j qep qR B0 : ℕ) (R₀ R) (hR : castCkaR R₀ = R) :
    instDynRed (LiftF) idA idB
        (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀) =
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compileFsMultiAtomic
        ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j qep qR B0 R := by
  subst hR
  dsimp only [compileFsMultiAtomicExt, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compileFsMultiAtomic]
  split_ifs
  · exact instDynRed_compileFsMulti_core ℓ Pt C Dh encPt encT lam idA idB stage la j qep qR B0
      _ _ (ckaToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) rfl R₀
  · rfl

private theorem instDynRed_compileFsMultiDFAtomicExt (idA idB : IdentityKey) (stage la : Bool)
    (j qep qR B0 : ℕ) (R₀ R) (hR : castCkaR R₀ = R) :
    instDynRed (LiftF) idA idB
        (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀) =
      Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compileFsMultiDFAtomic
        ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j qep qR B0 R := by
  subst hR
  dsimp only [compileFsMultiDFAtomicExt, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.compileFsMultiDFAtomic]
  split_ifs
  · exact instDynRed_compileFsMulti_core ℓ Pt C Dh encPt encT lam idA idB stage la j qep qR B0
      _ _ (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam) rfl R₀
  · rfl

end MultiFsCompilers

/-! ## Part D: Group 4B Concrete Reductions (`9–11/13`: `dynFig8RedFSAuth`, `dynBFs`, `dynBFsU`) -/

section Group4BConcrete

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (ℓ : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

local notation "SigA" => (atomicSig ℓ Pt)
local notation "OpsF" => (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "OpsFExt" => dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "LiftF" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "SMspec" =>
  CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
local notation "SMspecDF" =>
  CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)

@[expose] def dummyFsStage2AtomicProgExt :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt) SMspecDF (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  guardRed (ℓ < 10 ^ 6)
    (compilePureAuxRedLift ℓ Pt C Dh encPt encT lam
      (C₁ := prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt)
      { splitIn := fig8SplitInExt ℓ Pt C Dh encPt encT lam, adaptAIn := .unit
        adaptQ := liftStaticE (Computational.Proofs.SessionCostedFig8.Bundles.fig8AdaptQDF ℓ Pt C Dh encPt encT lam)
        adaptR := liftStaticE (Computational.Proofs.SessionCostedFig8.Bundles.fig8AdaptRDF ℓ Pt C Dh encPt encT lam)
        adaptAOut := .var .zero, adaptOut := .var .zero }
      .unit (.ret (.pair .unit .unit))
      (.caseSum (.var (.succ .zero))
        (.caseSum (.var .zero) (.caseSum (.var .zero) (.caseSum (.var .zero) (.caseSum (.var .zero)
          (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) .unit))
          (.ret (.pair (.inl (.inl (.inl (.inl (.inr .none))))) .unit)))
          (.ret (.pair (.inl (.inl (.inl (.inr .none)))) .unit)))
          (.ret (.pair (.inl (.inl (.inr .none))) .unit)))
          (.ret (.pair (.inl (.inr .none)) .unit)))
        (.ret (.pair (.inr .none) .unit)))
      (.ret (.bool false)))
    .unit (.inl .none) (.bool false)

private theorem instDynRed_dummyFsStage2AtomicProgExt (idA idB : IdentityKey) :
    instDynRed LiftF idA idB (dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam) =
      dummyFsStage2AtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam := by
  dsimp only [dummyFsStage2AtomicProgExt, dummyFsStage2AtomicProg, compileFsDFAtomic, guardRed]
  split_ifs
  · exact instDynRed_compilePureAuxRedLift ℓ Pt C Dh encPt encT lam idA idB
      (Computational.Proofs.SessionCostedFig8.Bundles.fsPureAuxBundle
        ℓ Pt C Dh encPt encT (idsOf idA idB) lam 0 ($ᵗ (BitVec 256)))
      (Computational.Proofs.SessionCostedFig8.Bundles.ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
      (dummyFsDFShallowProg Dh encPt C ℓ encT (idsOf idA idB) lam) _ _ rfl _ _ _ rfl rfl rfl
  · rfl

omit [SampleableType Pt] in
private theorem fig8UnliftedOpB_mkPure_dynIds :
    ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps (fun o => fig8UnliftedOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) o = true)
        ((LiftF).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩

/-- Raw (unclamped) `fig8.redFSAuth` over `dynExtOps OpsF` at epoch parameter `qepR`. -/
@[expose] def fig8RedFSAuthRawExt (qepR q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt) SMspec (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  let _ : Inhabited Pt := ⟨0⟩
  let B0 := (q + 1) * (maxForwardJumps + 1)
  compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la
    ((q + 1) * (t - healEpoch tL) + j) qepR (min (2 * q) (q + 2)) B0
    (redFSAuthMultiBucketProg (q + 1) B0 1 qepR maxForwardJumps (decide (j = 0)) la tL
      (decide (Party.senderOf t == .A)))

private theorem instDynRed_fig8RedFSAuthRawExt (idA idB : IdentityKey)
    (qepR q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    instDynRed LiftF idA idB (fig8RedFSAuthRawExt ℓ C Dh encPt encT lam qepR q stage la j tL t) =
      (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam qepR q).redFSAuth
        stage la j tL t := by
  let _ : Inhabited Pt := ⟨0⟩
  exact instDynRed_compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam idA idB stage la _ qepR _ _ _ _
    (castCkaR_redFSAuthMultiBucket (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qepR maxForwardJumps
      (decide (j = 0)) la tL (decide (Party.senderOf t == .A)))

/-- **9. `dynFig8RedFSAuthExt` & `dynFig8RedFSAuth`** (`.fig8.redFSAuth stage la j tL t`). -/
@[expose] def dynFig8RedFSAuthExt (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt) SMspec (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  if qep ≤ q + 4 then
    fig8RedFSAuthRawExt ℓ C Dh encPt encT lam (qep + 1) q stage la j tL t
  else if tL ∈ admissibleLastLeakGuesses (2 + 1) ((q + 4 + 1) + 1) ∧
      t ∈ Finset.Ico (healEpoch tL) ((q + 4 + 1) + 2) then
    fig8RedFSAuthRawExt ℓ C Dh encPt encT lam (q + 4 + 1) q stage la j tL t
  else
    liftStaticRed (dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))

@[expose, reducible] def dynFig8RedFSAuth (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :=
  elimDynRed LiftF (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)

theorem dynFig8RedFSAuthExt_inst (K : MlKem) (idA idB : IdentityKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    instDynRed LiftF idA idB (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t := by
  rw [v1SessionRedsHaltedClamped_eq]; dsimp only [dynFig8RedFSAuthExt, clampSessionCostedReductionFamily]
  split_ifs with hqep hcl
  · rw [v1SessionRedsHaltedRaw_fig8]; exact instDynRed_fig8RedFSAuthRawExt ℓ C Dh encPt encT lam idA idB (qep + 1) q stage la j tL t
  · dsimp only [clampSessionCostedReductions, clampFig8CostedReds]; simp only [hcl, v1SessionRedsHaltedRaw_fig8]
    exact instDynRed_fig8RedFSAuthRawExt ℓ C Dh encPt encT lam idA idB (q + 4 + 1) q stage la j tL t
  · dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    simp only [hcl, ↓reduceIte, instDynRed_liftStaticRed]

theorem dynFig8RedFSAuth_eval (K : MlKem) (idA idB : IdentityKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) (A) :
    (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).eval A ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t).eval A () := by
  rw [elimDynRed_eval, dynFig8RedFSAuthExt_inst (K := K) (decT := decT)]

theorem liftRed_dynFig8RedFSAuth_totalQueries_eq (K : MlKem) (idA idB : IdentityKey)
    (decT : PublicKey → Option Pt) (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    {ι' : Type} {T' : OracleSpec ι'} (Emb : TEmbed _ T') (tbl : OpQTbl OpsF T')
    (stbl : SampQTbl (fsaeadHeaderIface ℓ Pt) T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl ((LiftF).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (wQ : _ → ℕ) (wsQ : _ → ℕ) (qRun : ℕ) :
    (liftRed (T' := T') (fsaeadHeaderIface ℓ Pt) Emb tbl stbl
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)).totalQueries wQ wsQ qRun =
    (liftRed (T' := T') (fsaeadHeaderIface ℓ Pt) Emb tbl stbl
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t)).totalQueries wQ wsQ qRun := by
  rw [← dynFig8RedFSAuthExt_inst (K := K) (idA := idA) (idB := idB) (decT := decT)]
  exact liftRed_elimDynRed_totalQueries_eq LiftF (fsaeadHeaderIface ℓ Pt) Emb tbl stbl hPure idA idB wQ wsQ _ qRun

theorem dynFig8RedFSAuth_redOps [Inhabited MlKem] (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  refine redOps_elimDynRed_of_inst LiftF (fig8UnliftedOpB_mkPure_dynIds ℓ C Dh encPt encT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynFig8RedFSAuthExt_inst (K := default) (decT := fun _ => none)]
  exact clamped_fig8_redFSAuth_redOps ℓ C default defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam qep q stage la j tL t

/-- Raw case-splitting `B_fs` over `dynExtOps OpsF` at epoch parameter `qepR`. -/
@[expose] def redFSAuthDFCasePaperMultiAtomicProgExt
    (stage la : Bool) (j qR q qepR : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt) SMspecDF (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let L := q + 1
  let B0 := (q + 1) * (maxForwardJumps + 1)
  if 2 ≤ t ∧ tL = some (t - 2) then
    if t ≤ qepR + 3 ∧ qR ≤ 2 * q + 2 then
      compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qepR qR B0
        (redFSAuthDFShiftedDir2PaperMultiProg L B0 qepR maxForwardJumps (t - 1) t la)
    else dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam
  else if 3 ≤ t ∧ tL = some (t - 3) then
    if t ≤ qepR + 3 ∧ qR ≤ 2 * q + 2 then
      compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qepR qR B0
        (redFSAuthDFShiftedPaperMultiProg L B0 1 qepR maxForwardJumps (t - 2) t la)
    else dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam
  else
    if t ≤ qepR + 3 ∧ (∀ x, tL = some x → x ≤ qepR + 3) ∧ qR ≤ 2 * q + 2 then
      compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qepR qR B0
        (redFSAuthDFPaperMultiProg L B0 1 qepR maxForwardJumps la tL t)
    else dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam

private theorem instDynRed_redFSAuthDFCasePaperMultiAtomicProgExt (idA idB : IdentityKey)
    (stage la : Bool) (j qR q qepR : ℕ) (tL : Option ℕ) (t : ℕ) :
    instDynRed LiftF idA idB
        (redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam stage la j qR q qepR tL t) =
      redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam
        stage la j qR q qepR tL t := by
  dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt, redFSAuthDFCasePaperMultiAtomicProg,
    redFSAuthDFShiftedDir2PaperMultiAtomicProg, redFSAuthDFShiftedPaperMultiAtomicProg,
    redFSAuthDFPaperMultiAtomicProg]
  split_ifs
  · exact instDynRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam idA idB stage la j qepR qR _ _ _
      (castCkaR_redFSAuthDFShiftedGen (q + 1) _ 0 qepR maxForwardJumps (t - 1) t false la)
  · exact instDynRed_dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam idA idB
  · exact instDynRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam idA idB stage la j qepR qR _ _ _
      (castCkaR_redFSAuthDFShiftedGen (q + 1) _ 1 qepR maxForwardJumps (t - 2) t true la)
  · exact instDynRed_dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam idA idB
  · exact instDynRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam idA idB stage la j qepR qR _ _ _
      (castCkaR_redFSAuthDFPaperMulti (q + 1) _ 1 qepR maxForwardJumps la tL t)
  · exact instDynRed_dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam idA idB

/-- **10. `dynBFsExt` & `dynBFs`** (`.B_fs stage la j tL t`). -/
@[expose] def dynBFsExt (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt) SMspecDF (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  if qep ≤ q + 4 then
    redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam stage la j (min (2 * q) (q + 2)) q (qep + 1) tL t
  else if t < (q + 4 + 1) + 2 then
    redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam stage la j (min (2 * q) (q + 2)) q (q + 4 + 1) tL t
  else
    liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))

@[expose, reducible] def dynBFs (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :=
  elimDynRed LiftF (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)

theorem dynBFsExt_inst (K : MlKem) (idA idB : IdentityKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    instDynRed LiftF idA idB (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j tL t := by
  rw [v1SessionRedsHaltedClamped_eq]; dsimp only [dynBFsExt, clampSessionCostedReductionFamily]
  split_ifs with hqep hlt
  · rw [v1SessionRedsHaltedRaw_eq]
    exact instDynRed_redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam idA idB stage la j _ q (qep + 1) tL t
  · dsimp only [clampSessionCostedReductions, clampDFFsRed]; simp only [hlt, ↓reduceIte, v1SessionRedsHaltedRaw_eq]
    exact instDynRed_redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam idA idB stage la j _ q (q + 4 + 1) tL t
  · dsimp only [clampSessionCostedReductions, clampDFFsRed]; simp only [hlt, ↓reduceIte, instDynRed_liftStaticRed]

theorem dynBFs_eval (K : MlKem) (idA idB : IdentityKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) (A) :
    (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).eval A ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j tL t).eval A () := by
  rw [elimDynRed_eval, dynBFsExt_inst (K := K) (decT := decT)]

theorem dynBFs_redOps [Inhabited MlKem] (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  refine redOps_elimDynRed_of_inst LiftF (fig8UnliftedOpB_mkPure_dynIds ℓ C Dh encPt encT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynBFsExt_inst (K := default) (decT := fun _ => none)]
  exact v1SessionRedsHaltedClamped_B_fs_redOps C default defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam qep q stage la j tL t

/-- Raw bucketed `B_fs_u` over `dynExtOps OpsF` at epoch parameter `qepR`. -/
@[expose] def bFsURawExt (qepR q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt) SMspecDF (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  let L := q + 1
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let qepC := min qepR (q + 11)
  let qR := min (2 * q) (q + 2)
  if healEpoch tL ≤ t ∧ t ≤ qepC + 3 ∧ j < q then
    if (∀ x, tL = some x → x ≤ qepC + 3) ∧ qR ≤ 2 * q + 2 then
      compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la (q * (t - healEpoch tL) + j) qepC qR B0
        (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT defaultIdOf lam B0
          (redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qepC maxForwardJumps true la tL par)
          (redFSAuthDFPaperMultiBucketModeProg L B0 1 4 qepC maxForwardJumps false la tL par))
    else dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam
  else dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam

private theorem instDynRed_bFsURawExt (K : MlKem) (idA idB : IdentityKey) (decT : PublicKey → Option Pt)
    (qep₀ q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    instDynRed LiftF idA idB (bFsURawExt ℓ C Dh encPt encT lam (qep₀ + 1) q stage la j tL par t) =
      (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep₀ q).B_fs_u
        stage la j tL par t := by
  rw [v1SessionRedsHaltedRaw_eq]
  dsimp only [bFsURawExt, v1SessionRedsPaper, redFSAuthDFPaperMultiBucketAtomicProg]
  split_ifs
  · exact instDynRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam idA idB stage la _ _ _ _ _ _
      ((castCkaR_coinBranchRed _ _ rfl _ _).trans (congrArg₂ (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT (idsOf idA idB) lam _)
        (castCkaR_redFSAuthDFPaperMultiBucketMode (q + 1) _ 1 4 (min (qep₀ + 1) (q + 11)) maxForwardJumps true la tL par)
        (castCkaR_redFSAuthDFPaperMultiBucketMode (q + 1) _ 1 4 (min (qep₀ + 1) (q + 11)) maxForwardJumps false la tL par)))
  · exact instDynRed_dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam idA idB
  · exact instDynRed_dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam idA idB

/-- **11. `dynBFsUExt` & `dynBFsU`** (`.B_fs_u stage la j tL par t`). -/
@[expose] def dynBFsUExt (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    CostedReduction OpsFExt (fsaeadHeaderIface ℓ Pt) SMspecDF (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
  if qep ≤ q + 4 then
    bFsURawExt ℓ C Dh encPt encT lam (qep + 1) q stage la j tL par t
  else if tL ∈ admissibleLastLeakGuesses 4 ((q + 4 + 1) + 1) ∧
      t ∈ Finset.Ico (healEpoch tL) ((q + 4 + 1) + 2) then
    bFsURawExt ℓ C Dh encPt encT lam (q + 4 + 1) q stage la j tL par t
  else
    liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt))

@[expose, reducible] def dynBFsU (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :=
  elimDynRed LiftF (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)

theorem dynBFsUExt_inst (K : MlKem) (idA idB : IdentityKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    instDynRed LiftF idA idB (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t := by
  rw [v1SessionRedsHaltedClamped_eq]; dsimp only [dynBFsUExt, clampSessionCostedReductionFamily]
  split_ifs with hqep hcl
  · exact instDynRed_bFsURawExt ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t
  · dsimp only [clampSessionCostedReductions]; simp only [hcl]
    exact instDynRed_bFsURawExt ℓ C Dh encPt encT lam K idA idB decT (q + 4) q stage la j tL par t
  · dsimp only [clampSessionCostedReductions]; simp only [hcl, ↓reduceIte, instDynRed_liftStaticRed]

theorem dynBFsU_eval (K : MlKem) (idA idB : IdentityKey) (decT : PublicKey → Option Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) (A) :
    (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).eval A ((idA, idB), ()) =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t).eval A () := by
  rw [elimDynRed_eval, dynBFsUExt_inst (K := K) (decT := decT)]

theorem dynBFsU_redOps [Inhabited MlKem] (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
  refine redOps_elimDynRed_of_inst LiftF (fig8UnliftedOpB_mkPure_dynIds ℓ C Dh encPt encT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynBFsUExt_inst (K := default) (decT := fun _ => none)]
  exact v1SessionRedsHaltedClamped_B_fs_u_redOps C default defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam qep q stage la j tL par t

end Group4BConcrete

/-! ## 4. Group 5: Outer Session Simulators (`12–13/13`) -/


@[expose] def sOpPureExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ (o.dom ℓ Pt)) :
    Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ (o.cod ℓ Pt) :=
  @Expr.op (atomicSig ℓ Pt) (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl o))))) a

@[expose] def sOpSymExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicSymOp)
    (a : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ (o.dom ℓ Pt)) :
    Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ (o.cod ℓ Pt) :=
  @Expr.op (atomicSig ℓ Pt) (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))))) a

section Group5OuterSims

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ASig" => atomicSig ℓ Pt
local notation "SOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SOpsExt" => dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
local notation "SL" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
local notation "iE" => instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
local notation "iC" => instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
local notation "FIface" => fig8SmIface ℓ Pt
local notation "DFIface" => fig8SmIfaceDF ℓ Pt
local notation "F8St" => fig8StT (ℓ := ℓ) (Pt := Pt)
local notation "F8Ct" => fig8CtT (ℓ := ℓ) (Pt := Pt)
local notation "LPub" => lpubT (ℓ := ℓ) (Pt := Pt)
local notation "PlT" => PlainT (ℓ := ℓ) (Pt := Pt)
local notation "B32" => B (ℓ := ℓ) (Pt := Pt) 32
local notation "U32T" => U32 (ℓ := ℓ) (Pt := Pt)
local notation "BV256T" => BV256 (ℓ := ℓ) (Pt := Pt)
local notation "BV512T" => BV512 (ℓ := ℓ) (Pt := Pt)
local notation "GhSt" => GhostStT (ℓ := ℓ) (Pt := Pt)
local notation "SmQ" => smQT (ℓ := ℓ) (Pt := Pt)
local notation "SmR" => smRT (ℓ := ℓ) (Pt := Pt) GhSt
local notation "eV5" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero)))))
local notation "eV6" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero))))))
local notation "eV7" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero)))))))
local notation "eV8" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero))))))))
local notation "eV9" => Expr.var (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ (Var.succ Var.zero)))))))))

/-! ### 3 Dynamic-Identity Leaf Expressions (`toGhostEExt`, `runFig8WithIdsExt`, `kDecryptAtomicEExt`) -/

/-- Dynamic-identity counterpart of `SimFig8State.toGhostE`. -/
@[expose] def toGhostEExt (B_skip : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr SOpsExt Γ (simBaseT ℓ Pt)) (qE : Expr SOpsExt Γ .bool) (stE : Expr SOpsExt Γ F8St) :
    Expr SOpsExt Γ GhostStT :=
  .letE (.pair sE (.pair qE stE))
    (let q0 : Expr SOpsExt _ .bool := .fst (.snd .v0)
     let tailE := liftStaticE (toGhostTailE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
       (encT := encT) (decT := decT) (lam := lam) B_skip (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
     sOpPureExt .ghostStateJoin
       (.pair q0 (.pair (sOpPureExt (.u32Lit (BitVec.ofNat 32 currentVersion.toNat)) .unit)
         (.pair (.ite q0 (dynIdKeyE true) (dynIdKeyE false))
           (.pair (.some (.ite q0 (dynIdKeyE false) (dynIdKeyE true)))
             (.pair (.fst (.snd (.snd (.snd .v0))))
               (.pair (pGet (.fst (.snd (.snd (.fst .v0)))) q0) tailE)))))))

omit [SampleableType Pt] in
private theorem instDynExpr_toGhostEExt (idA idB : IdentityKey) (B_skip : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr SOpsExt Γ (simBaseT ℓ Pt)) (qE : Expr SOpsExt Γ .bool) (stE : Expr SOpsExt Γ F8St) :
    iE idA idB (toGhostEExt C K Dh encPt encT decT lam B_skip sE qE stE) =
      toGhostE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB B_skip (iE idA idB sE) (iE idA idB qE) (iE idA idB stE) := by
  dsimp only [toGhostEExt, toGhostE, sOpPureExt, dynIdKeyE, instDynExpr, pureOpLiftSession]
  rw [instDynExpr_liftStaticE]; rfl

/-- Dynamic-identity counterpart of `SimFig8State.runFig8WithIds`. -/
@[expose] def runFig8WithIdsExt {Γ : List (Ty ASig)} {a b : Ty ASig}
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b)
    (arg : Expr SOpsExt Γ a) : Expr SOpsExt Γ b :=
  .letE (.pair arg (.pair (dynIdKeyE false) (dynIdKeyE true)))
    (.letE (.snd .v0) (.letE (.fst .v1)
      (liftStaticE (liftFig8Expr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam)
        (Expr.renameM (fun ⦃_⦄ v => match v with | .zero => .zero | .succ .zero => .succ .zero) f)))))

omit [SampleableType Pt] in
private theorem instDynExpr_runFig8WithIdsExt (idA idB : IdentityKey) {Γ : List (Ty ASig)} {a b : Ty ASig}
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b) (arg : Expr SOpsExt Γ a) :
    iE idA idB (runFig8WithIdsExt C K Dh encPt encT decT lam f arg) =
      runFig8WithIds (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB f (iE idA idB arg) := by
  dsimp only [runFig8WithIdsExt, runFig8WithIds, dynIdKeyE, instDynExpr, pureOpLiftSession]
  rw [instDynExpr_liftStaticE]; rfl

/-- Dynamic-identity counterpart of `SimFig8Crypto.kDecryptAtomicE`. -/
@[expose] def kDecryptAtomicEExt (B_cap : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32))
    (c'E : Expr SOpsExt Γ F8Ct) (seedE : Expr SOpsExt Γ (B 32)) :
    Expr SOpsExt Γ (.opt (kDecOutT ℓ Pt)) :=
  let P0 := paramsV1 C K defaultIdKey defaultIdKey
  .letE (.pair qBE (.pair wE (.pair c'E seedE)))
    (let lPubOptE : Expr SOpsExt _ (.opt LPub) :=
       .letE (.snd (.snd (.fst (.snd (.snd .v0)))))
         (liftStaticE (liftFig8Expr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
           (decT := decT) (lam := lam) (Computational.Proofs.ReductionDsl.Fig8Atomic.lPubOfExpr ℓ Pt C Dh encPt encT lam .v0)))
     let kDecOptE : Expr SOpsExt _ (.opt PlT) :=
       .caseOpt (sOpPureExt .signalMsgParse (.fst (.snd .v0))) .none
         (.letE (sOpSymExt .deriveMsgKeys
             (.pair (sOpPureExt .bytesToBv256 (.snd (.snd (.snd .v1))))
               (.pair (sOpPureExt (.u32Lit 0#32) .unit) (.some (.snd (.snd (.snd (.fst (.snd (.snd .v1))))))))))
           (let q2 : Expr SOpsExt _ .bool := .fst .v2
            let expAddr := Expr.ite q2
              (liftStaticE (optBytesLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) P0.addrAB))
              (liftStaticE (optBytesLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) P0.addrBA))
            .ite (.not (sOpSymExt .signalMsgVerifyMac
                (.pair (.fst (.snd .v2)) (.pair expAddr (.pair (.ite q2 (dynIdKeyE false) (dynIdKeyE true))
                  (.pair (.ite q2 (dynIdKeyE true) (dynIdKeyE false)) (.fst (.snd .v0))))))))
              .none
              (sOpSymExt .aes256CbcDec (.pair (.fst .v0) (.pair (.fst (.snd (.snd .v0))) (.fst (.snd .v1)))))))
     .letE (.pair lPubOptE kDecOptE)
       (.caseOpt (.fst .v0) .none (.caseOpt (.snd .v1) .none
         (let c'3 : Expr SOpsExt _ F8Ct := .fst (.snd (.snd .v3))
          .some (.pair (minN (.fst (.fst c'3)) (.nat B_cap))
            (.pair (minN (.fst (.snd c'3)) (.nat B_cap)) (.pair .v1 .v0)))))))

omit [SampleableType Pt] in
private theorem instDynExpr_kDecryptAtomicEExt (idA idB : IdentityKey) (B_cap : ℕ) {Γ : List (Ty ASig)}
    (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ (B 32)) (c'E : Expr SOpsExt Γ F8Ct)
    (seedE : Expr SOpsExt Γ (B 32)) :
    iE idA idB (kDecryptAtomicEExt C K Dh encPt encT decT lam B_cap qBE wE c'E seedE) =
      kDecryptAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB B_cap (iE idA idB qBE) (iE idA idB wE)
        (iE idA idB c'E) (iE idA idB seedE) := by
  dsimp only [kDecryptAtomicEExt, kDecryptAtomicE, kDecryptAtomicPE, sOpPureExt, sOpSymExt,
    minN, CryptoGames.SM.leN, dynIdKeyE, instDynExpr, pureOpLiftSession]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_liftStaticE]; rfl

/-! ### Shared `SimFig8Kept` & `SimFig8Crypto` Dynamic Wrappers -/

@[expose] def fig8SendStepAtomicEExt (B_cl : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ F8St) (mcOptE : Expr SOpsExt Γ (.opt (.prod (.prod LPub PlainT) BV256))) :
    Expr SOpsExt Γ (.prod .bool (.prod F8St F8Ct)) :=
  .letE (.pair stE (.caseOpt mcOptE
      (liftStaticE (defaultMcAtomicE (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))) .v0))
    (let st0 : Expr SOpsExt _ F8St := .fst .v0
     let sendsNext : Expr SOpsExt _ .bool := sendsInE (f8Id st0) (.add (f8Tcur st0) (.nat 1))
     let s1E : Expr SOpsExt _ F8St :=
       .ite sendsNext
         (.letE (runFig8WithIdsExt C K Dh encPt encT decT lam (ckaSendExpr ℓ Pt C Dh encPt encT lam)
             (.pair (f8Gamma st0) (.snd (.snd .v0))))
           (.letE (runFig8WithIdsExt C K Dh encPt encT decT lam (prngUpExpr ℓ Pt C Dh encPt encT lam)
               (.pair (f8Root (.fst .v1)) (.snd (.snd .v0))))
             (let stOuter : Expr SOpsExt _ F8St := .fst .v2
              f8Mk (f8Id stOuter) (.fst .v0) (.some (.pair (.snd .v0) (.nat 0)))
                (f8VR stOuter) (.fst .v1) (.some (.fst (.snd .v1))) (.add (f8Tcur stOuter) (.nat 1)))))
         st0
     .letE (.pair sendsNext (.pair s1E (.fst (.snd .v0))))
       (let s1 : Expr SOpsExt _ F8St := .fst (.snd .v0)
        .pair (.fst .v0)
          (.caseOpt (f8VS s1)
            (.pair s1 (.pair (.pair (.ite (.lt (f8Tcur s1) (.nat B_cl)) (f8Tcur s1) (.nat B_cl)) (f8Cur s1))
              (runFig8WithIdsExt C K Dh encPt encT decT lam (defaultEExpr ℓ Pt C Dh encPt encT lam) .unit)))
            (.letE (runFig8WithIdsExt C K Dh encPt encT decT lam (fsSendExpr ℓ Pt C Dh encPt encT lam)
                (.pair .v0 (.pair (.pair (f8Tcur (.fst (.snd .v1))) (f8Cur (.fst (.snd .v1)))) (.snd (.snd .v1)))))
              (let s1I : Expr SOpsExt _ F8St := .fst (.snd .v2)
               let tc := f8Tcur s1I
               .pair (f8Mk (f8Id s1I) (f8Root s1I) (.some (.fst .v0)) (f8VR s1I) (f8Gamma s1I) (f8Cur s1I) tc)
                 (.pair (.pair (.ite (.lt tc (.nat B_cl)) tc (.nat B_cl)) (f8Cur s1I)) (.snd .v0)))))))

omit [SampleableType Pt] in
private theorem instDynExpr_fig8SendStepAtomicEExt (idA idB : IdentityKey) (B_cl : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ F8St) (mcOptE : Expr SOpsExt Γ (.opt (.prod (.prod LPub PlainT) BV256))) :
    iE idA idB (fig8SendStepAtomicEExt C K Dh encPt encT decT lam B_cl stE mcOptE) =
      fig8SendStepAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB B_cl (iE idA idB stE) (iE idA idB mcOptE) := by
  dsimp only [fig8SendStepAtomicEExt, fig8SendStepAtomicE, f8Mk, f8Id, f8Root, f8VS, f8VR, f8Gamma, f8Cur, f8Tcur, sendsInE, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_runFig8WithIdsExt, instDynExpr_runFig8WithIdsExt,
    instDynExpr_runFig8WithIdsExt, instDynExpr_runFig8WithIdsExt]; rfl

@[expose] def fsReceiveAtomicEExt (B0 B_cl : ℕ) {Γ : List (Ty ASig)}
    (vE : Expr SOpsExt Γ (fsRecvStT (ℓ := ℓ) (Pt := Pt))) (cE : Expr SOpsExt Γ F8Ct) :
    Expr SOpsExt Γ (.opt (.prod (fsRecvStT (ℓ := ℓ) (Pt := Pt)) (.prod .nat (.prod LPub PlainT)))) :=
  runFig8WithIdsExt C K Dh encPt encT decT lam (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B_cl) (.pair vE cE)

omit [SampleableType Pt] in
private theorem instDynExpr_fsReceiveAtomicEExt (idA idB : IdentityKey) (B0 B_cl : ℕ) {Γ : List (Ty ASig)}
    (vE : Expr SOpsExt Γ (fsRecvStT (ℓ := ℓ) (Pt := Pt))) (cE : Expr SOpsExt Γ F8Ct) :
    iE idA idB (fsReceiveAtomicEExt C K Dh encPt encT decT lam B0 B_cl vE cE) =
      fsReceiveAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB B0 B_cl (iE idA idB vE) (iE idA idB cE) := by
  dsimp only [fsReceiveAtomicEExt, fsReceiveAtomicE]; rw [instDynExpr_runFig8WithIdsExt]; rfl

@[expose] def fig8ReceiveAtomicEExt (B0 B_cl : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ F8St) (cE : Expr SOpsExt Γ F8Ct) :
    Expr SOpsExt Γ (.opt (.prod F8St (.prod .nat (.prod .nat (.prod LPub PlainT))))) :=
  .letE (.pair stE cE)
    (let st0 : Expr SOpsExt _ F8St := .fst .v0
     let t0 : Expr SOpsExt _ .nat := .fst (.fst (.snd .v0))
     .ite (orE (sendsInE (f8Id st0) t0) (.lt (.add (f8Tcur st0) (.nat 1)) t0)) .none
       (let s1Opt : Expr SOpsExt _ (.opt F8St) :=
          .ite (.eqN t0 (.add (f8Tcur st0) (.nat 1)))
            (.caseOpt (.snd (.fst (.snd .v0))) .none
              (.letE (runFig8WithIdsExt C K Dh encPt encT decT lam (ckaRecvExpr ℓ Pt C Dh encPt encT lam)
                  (.pair (f8Gamma (.fst .v1)) .v0))
                (.letE (runFig8WithIdsExt C K Dh encPt encT decT lam (prngUpExpr ℓ Pt C Dh encPt encT lam)
                    (.pair (f8Root (.fst .v2)) (.snd .v0)))
                  (let stO : Expr SOpsExt _ F8St := .fst .v3
                   let tO : Expr SOpsExt _ .nat := .fst (.fst (.snd .v3))
                   .some (f8Mk (f8Id stO) (.fst .v0) (f8VS stO)
                     (.tset (f8VR stO) tO (.some (.pair (.snd .v0) (.pair (.nat 0) .nil))))
                     (.fst .v1) (f8Cur stO) tO)))))
            (.some st0)
        .caseOpt s1Opt .none
          (.caseOpt (.tget (f8VR .v0) (.fst (.fst (.snd .v1)))) .none
            (.caseOpt (fsReceiveAtomicEExt C K Dh encPt encT decT lam B0 B_cl .v0 (.snd .v2)) .none
              (let s1I : Expr SOpsExt _ F8St := .v2
               let tI : Expr SOpsExt _ .nat := .fst (.fst (.snd .v3))
               .some (.pair (f8Mk (f8Id s1I) (f8Root s1I) (f8VS s1I)
                   (.tset (f8VR s1I) tI (.some (.fst .v0))) (f8Gamma s1I) (f8Cur s1I) (f8Tcur s1I))
                 (.pair (.ite (.lt tI (.nat B_cl)) tI (.nat B_cl)) (.snd .v0))))))))

omit [SampleableType Pt] in
private theorem instDynExpr_fig8ReceiveAtomicEExt (idA idB : IdentityKey) (B0 B_cl : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ F8St) (cE : Expr SOpsExt Γ F8Ct) :
    iE idA idB (fig8ReceiveAtomicEExt C K Dh encPt encT decT lam B0 B_cl stE cE) =
      fig8ReceiveAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB B0 B_cl (iE idA idB stE) (iE idA idB cE) := by
  dsimp only [fig8ReceiveAtomicEExt, fig8ReceiveAtomicE, f8Mk, f8Id, f8Root, f8VS, f8VR, f8Gamma, f8Cur, f8Tcur, orE, sendsInE, instDynExpr]
  rw [instDynExpr_runFig8WithIdsExt, instDynExpr_runFig8WithIdsExt, instDynExpr_fsReceiveAtomicEExt]; rfl

@[expose] def keptSendAtomicEExt {Γ : List (Ty ASig)} (kE : Expr SOpsExt Γ (keptT ℓ Pt)) :
    Expr SOpsExt Γ (keptT ℓ Pt) :=
  .letE kE (.caseOpt (.fst .v0) .v0
    (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))) (.pair .none (f8VR .v0))
      (.pair (.some (.fst (.snd (fig8SendStepAtomicEExt C K Dh encPt encT decT lam 0 .v0 .none)))) (.snd .v1))))

omit [SampleableType Pt] in
private theorem instDynExpr_keptSendAtomicEExt (idA idB : IdentityKey) {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt)) :
    iE idA idB (keptSendAtomicEExt C K Dh encPt encT decT lam kE) =
      keptSendAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB (iE idA idB kE) := by
  dsimp only [keptSendAtomicEExt, keptSendAtomicE, f8Id, f8Tcur, f8VR, sendsInE, instDynExpr]
  rw [instDynExpr_fig8SendStepAtomicEExt]; rfl

@[expose] def keptRecvAtomicEExt (T : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt)) (cE : Expr SOpsExt Γ F8Ct) : Expr SOpsExt Γ (keptT ℓ Pt) :=
  .letE (.pair kE cE)
    (.caseOpt (.fst (.fst .v0))
      (let t0 : Expr SOpsExt _ .nat := .fst (.fst (.snd .v0))
       .pair .none (.tset (.snd (.fst .v0)) t0
         (.caseOpt (.tget (.snd (.fst .v0)) t0) .none
           (.caseOpt (fsReceiveAtomicEExt C K Dh encPt encT decT lam T 0 (sanRSAtomicE T .v0) (.snd .v1))
             .none (.some (.fst .v0))))))
      (.caseOpt (fig8ReceiveAtomicEExt C K Dh encPt encT decT lam T 0
          (liftStaticE (sanAtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) T (.fst (.fst (.snd .v1))) .v0)) (.snd .v1))
        (.pair .none (f8VR .v0)) (.pair (.some (.fst .v0)) (.snd (.fst .v2)))))

omit [SampleableType Pt] in
private theorem instDynExpr_keptRecvAtomicEExt (idA idB : IdentityKey) (T : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt)) (cE : Expr SOpsExt Γ F8Ct) :
    iE idA idB (keptRecvAtomicEExt C K Dh encPt encT decT lam T kE cE) =
      keptRecvAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB T (iE idA idB kE) (iE idA idB cE) := by
  dsimp only [keptRecvAtomicEExt, keptRecvAtomicE, sanRSAtomicE, f8VR, instDynExpr]
  rw [instDynExpr_fsReceiveAtomicEExt, instDynExpr_fig8ReceiveAtomicEExt, instDynExpr_liftStaticE]; rfl

@[expose] def keptEvalAtomicEExt (T B_cl : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt)) (cE : Expr SOpsExt Γ F8Ct) :
    Expr SOpsExt Γ (.opt (.opt (.prod .nat (.prod .nat (.prod LPub PlainT))))) :=
  .letE (.pair kE cE)
    (.caseOpt (.fst (.fst .v0))
      (.caseOpt (.tget (.snd (.fst .v0)) (.fst (.fst (.snd .v0)))) .none
        (.some (.caseOpt (fsReceiveAtomicEExt C K Dh encPt encT decT lam T B_cl (sanRSAtomicE T .v0) (.snd .v1))
          .none (.some (.pair (.fst (.fst (.snd .v2))) (.snd .v0))))))
      (.some (.caseOpt (fig8ReceiveAtomicEExt C K Dh encPt encT decT lam T B_cl
          (liftStaticE (sanAtAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) T (.fst (.fst (.snd .v1))) .v0)) (.snd .v1))
        .none (.some (.snd .v0)))))

omit [SampleableType Pt] in
private theorem instDynExpr_keptEvalAtomicEExt (idA idB : IdentityKey) (T B_cl : ℕ) {Γ : List (Ty ASig)}
    (kE : Expr SOpsExt Γ (keptT ℓ Pt)) (cE : Expr SOpsExt Γ F8Ct) :
    iE idA idB (keptEvalAtomicEExt C K Dh encPt encT decT lam T B_cl kE cE) =
      keptEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB T B_cl (iE idA idB kE) (iE idA idB cE) := by
  dsimp only [keptEvalAtomicEExt, keptEvalAtomicE, sanRSAtomicE, instDynExpr]
  rw [instDynExpr_fsReceiveAtomicEExt, instDynExpr_fig8ReceiveAtomicEExt, instDynExpr_liftStaticE]; rfl

@[expose] def sentEvalAtomicEExt (L B_cl : ℕ) {Γ : List (Ty ASig)}
    (sentE : Expr SOpsExt Γ (.list (sentEntryT ℓ Pt))) (cE c'E : Expr SOpsExt Γ F8Ct) :
    Expr SOpsExt Γ (.opt (.opt (.prod .nat (.prod .nat (.prod LPub PlainT))))) :=
  .letE (.pair sentE (.pair cE c'E))
    (.caseOpt (.findB L (.fst .v0)
        (liftStaticE (eqFig8CAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (.fst .v0) (.fst (.snd .v1)))))
      .none
      (.some (.caseOpt (fsReceiveAtomicEExt C K Dh encPt encT decT lam 0 B_cl
          (senderToFreshVrAtomicE (.snd .v0)) (.snd (.snd .v1)))
        .none (.some (.pair (.fst (.fst (.snd (.snd .v2)))) (.snd .v0))))))

omit [SampleableType Pt] in
private theorem instDynExpr_sentEvalAtomicEExt (idA idB : IdentityKey) (L B_cl : ℕ) {Γ : List (Ty ASig)}
    (sentE : Expr SOpsExt Γ (.list (sentEntryT ℓ Pt))) (cE c'E : Expr SOpsExt Γ F8Ct) :
    iE idA idB (sentEvalAtomicEExt C K Dh encPt encT decT lam L B_cl sentE cE c'E) =
      sentEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB L B_cl (iE idA idB sentE) (iE idA idB cE) (iE idA idB c'E) := by
  dsimp only [sentEvalAtomicEExt, sentEvalAtomicE, senderToFreshVrAtomicE, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_fsReceiveAtomicEExt]; rfl

@[expose] def knownSeedDecryptAtomicFastCExt (L Kc B_cap : ℕ) {ι : Type} {T : OracleSpec ι}
    (I' : Iface ASig T) {Γ : List (Ty ASig)} (snapsE : Expr SOpsExt Γ (.list (snapT ℓ Pt)))
    (qBE : Expr SOpsExt Γ .bool) (tE : Expr SOpsExt Γ .nat) (wE : Expr SOpsExt Γ (B 32))
    (c'E : Expr SOpsExt Γ F8Ct) : Comp SOpsExt I' Γ (.opt (.opt (kDecOutT ℓ Pt))) :=
  .bind (.ret (.pair snapsE (.pair qBE (.pair tE (.pair wE c'E)))))
    (.bind (liftStaticC (knownSeedBAtomicFastC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) I' L Kc
        (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))))
      (.ret (.caseOpt .v0 .none (.some (kDecryptAtomicEExt C K Dh encPt encT decT lam B_cap
        (.fst (.snd .v2)) (.fst (.snd (.snd (.snd .v2)))) (.snd (.snd (.snd (.snd .v2)))) .v0)))))

omit [SampleableType Pt] in
private theorem instDynComp_knownSeedDecryptAtomicFastCExt (idA idB : IdentityKey) (L Kc B_cap : ℕ)
    {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T) {Γ : List (Ty ASig)}
    (snapsE : Expr SOpsExt Γ (.list (snapT ℓ Pt))) (qBE : Expr SOpsExt Γ .bool)
    (tE : Expr SOpsExt Γ .nat) (wE : Expr SOpsExt Γ (B 32)) (c'E : Expr SOpsExt Γ F8Ct) :
    iC idA idB (knownSeedDecryptAtomicFastCExt C K Dh encPt encT decT lam L Kc B_cap I' snapsE qBE tE wE c'E) =
      knownSeedDecryptAtomicFastC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB L Kc B_cap I' (iE idA idB snapsE) (iE idA idB qBE)
        (iE idA idB tE) (iE idA idB wE) (iE idA idB c'E) := by
  dsimp only [knownSeedDecryptAtomicFastCExt, knownSeedDecryptAtomicFastC, instDynComp, instDynExpr]
  rw [instDynComp_liftStaticC, instDynExpr_kDecryptAtomicEExt]; rfl

/-! ### 12/13: `dynSimFig8` (Tracker-Halted Figure 8 Outer Simulator) -/

@[expose] def scPostSendAtomicEExt {Γ : List (Ty ASig)}
    (sCE : Expr SOpsExt Γ (simFullT ℓ Pt)) (s1E : Expr SOpsExt Γ (simMirT ℓ Pt))
    (qBE : Expr SOpsExt Γ .bool) (m0E : Expr SOpsExt Γ PlainT) (chBE : Expr SOpsExt Γ .bool)
    (pq'E : Expr SOpsExt Γ (B 32)) (pnE : Expr SOpsExt Γ U32) (cVE : Expr SOpsExt Γ F8Ct) :
    Expr SOpsExt Γ (.prod (B 32) (simFullT ℓ Pt)) :=
  .letE (.pair sCE (.pair s1E (.pair qBE (.pair m0E (.pair chBE (.pair pq'E (.pair pnE cVE)))))))
    (.letE (liftStaticE (toWireAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))))
      (.letE (keptSendAtomicEExt C K Dh encPt encT decT lam (pGet (scKept (.fst .v1)) (.fst (.snd (.snd .v1)))))
        (let sC2 : Expr SOpsExt _ (simFullT ℓ Pt) := .fst .v2
         let s12 : Expr SOpsExt _ (simMirT ℓ Pt) := .fst (.snd .v2)
         let q2 : Expr SOpsExt _ .bool := .fst (.snd (.snd .v2))
         let b2 := scBase sC2
         let recE : Expr SOpsExt _ (simRecT ℓ Pt) :=
           .pair (.pair q2 (.pair (pGet (mEpoch s12) q2) (.add (pGet (mIdx s12) q2) (.nat 1))))
             (.pair (.fst (.snd (.snd (.snd .v2)))) .v1)
         let base'E := ssMk (mRecordE s12 q2 recE (.fst (.snd (.snd (.snd (.snd .v2))))))
           (pSet (ssPq b2) q2 (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))
           (pSet (ssPn b2) q2 (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))))
           (ssUnackA b2) (.cons (.pair .v1 (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) (ssHonest b2))
           (ssChains b2) (ssAmb b2) (ssStopped b2)
         let sent'E : Expr SOpsExt _ (.list (sentEntryT ℓ Pt)) :=
           .caseOpt (.fst (pGet (scKept sC2) q2)) (scSent sC2)
             (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))) (scSent (.fst .v3))
               (.caseOpt (f8VS .v0) (scSent (.fst .v3))
                 (.cons (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4))))))) .v0) (scSent (.fst .v4)))))
         .pair .v1 (scMk base'E (pSet (scKept sC2) q2 .v0) sent'E (scSnaps sC2)))))

omit [SampleableType Pt] in
private theorem instDynExpr_scPostSendAtomicEExt (idA idB : IdentityKey) {Γ : List (Ty ASig)}
    (sCE : Expr SOpsExt Γ (simFullT ℓ Pt)) (s1E : Expr SOpsExt Γ (simMirT ℓ Pt))
    (qBE : Expr SOpsExt Γ .bool) (m0E : Expr SOpsExt Γ PlainT) (chBE : Expr SOpsExt Γ .bool)
    (pq'E : Expr SOpsExt Γ (B 32)) (pnE : Expr SOpsExt Γ U32) (cVE : Expr SOpsExt Γ F8Ct) :
    iE idA idB (scPostSendAtomicEExt C K Dh encPt encT decT lam sCE s1E qBE m0E chBE pq'E pnE cVE) =
      scPostSendAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        idA idB (iE idA idB sCE) (iE idA idB s1E) (iE idA idB qBE)
        (iE idA idB m0E) (iE idA idB chBE) (iE idA idB pq'E)
        (iE idA idB pnE) (iE idA idB cVE) := by
  dsimp only [scPostSendAtomicEExt, scPostSendAtomicE, pGet, pSet, scBase, scKept, scSent,
    scSnaps, scMk, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, ssMk, mEpoch,
    mIdx, mRecordE, f8Id, f8Tcur, f8VS, sendsInE, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_keptSendAtomicEExt]; rfl

@[expose] def simFig8HaltedSendHookCExt (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (simHaltedT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool)
    (m0E : Expr SOpsExt Γ PlainT) (chalE : Expr SOpsExt Γ (.opt PlainT))
    (rE : Expr SOpsExt Γ (.opt BV512)) : Comp SOpsExt FIface Γ (.prod (.opt (B 32)) (simHaltedT ℓ Pt)) :=
  .bind (.ret (.pair stE (.pair qBE (.pair m0E (.pair chalE rE)))))
    (let st0 : Expr SOpsExt _ (simHaltedT ℓ Pt) := .fst .v0
     let b0 := scBase (.fst st0)
     let mir0 := ssMir b0
     let q0 : Expr SOpsExt _ .bool := .fst (.snd .v0)
     .ite (orE (orE (ssStopped b0) (mWin mir0)) (.not (mNoBobEpoch0E mir0 q0))) (.ret (.pair .none st0))
       (.caseOpt (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mEpMgmtE
           qep mir0 q0 (isSomeE (.snd (.snd (.snd (.snd .v0))))))
         (.ret (.pair .none st0))
         (.ite (.and (isSomeE (.fst (.snd (.snd (.snd .v1))))) (.not (mSafeChE .v0 (.fst (.snd .v1)))))
           (.ret (.pair .none (.fst .v1)))
           (.bind (.caseOpt (.snd (.snd (.snd (.snd .v1))))
               (Comp.sample (I := FIface) (UniformSamplerTag.base .bv512) .unit) (.ret .v0))
             (.bind (liftStaticC (stepKemFailSendFig8C (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                 (encT := encT) (decT := decT) (lam := lam) q (.snd (.fst .v2)) (.fst (.snd .v2)) .v0))
               (.ite (isSomeE (trE_cand (.fst .v0)))
                 (.ret (.pair .none (.pair (.fst (.fst .v3)) (.snd .v0))))
                 (.bind (.caseOpt (.snd (.snd (.snd (.snd .v3)))) (.ret .none)
                     (.bind (Comp.sample (I := FIface) (UniformSamplerTag.base .bv256) .unit) (.ret (.some .v0))))
                   (.bind (.ret (let b4 := scBase (.fst (.fst .v4)); let mir4 := ssMir b4; let q4 := Expr.fst (.snd .v4)
                       Expr.ite (.not (.eqN (pGet (mEpoch .v3) q4) (pGet (mEpoch mir4) q4)))
                         (sOpPureExt .u32OfNat (.sub (pGet (mIdx mir4) q4) (.nat 1))) (pGet (ssPn b4) q4)))
                     (.bind (liftStaticC (mkPubAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                         (encT := encT) (decT := decT) (lam := lam) FIface defaultIdKey defaultIdKey
                         (scBase (.fst (.fst (eV5 : Expr SOps _ (haltedSendInpT ℓ Pt)))))
                         (.fst (.snd (eV5 : Expr SOps _ (haltedSendInpT ℓ Pt)))) .v3 .v0))
                       (.caseOpt .v0 (.ret (.pair .none (.pair (.fst (.fst eV6)) (.snd .v3))))
                         (.bind (liftStaticC (simSendQueryC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                             (encT := encT) (decT := decT) (lam := lam)
                             (.fst (.snd (eV7 : Expr SOps _ (haltedSendInpT ℓ Pt)))) (.snd .v0)
                             (.fst (.snd (.snd (eV7 : Expr SOps _ (haltedSendInpT ℓ Pt)))))
                             (.fst (.snd (.snd (.snd (eV7 : Expr SOps _ (haltedSendInpT ℓ Pt)))))) .v3))
                           (.caseOpt .v0 (.ret (.pair .none (.pair (.fst (.fst eV8)) (.snd eV5))))
                             (.ret (.letE (scPostSendAtomicEExt C K Dh encPt encT decT lam
                                 (.fst (.fst eV9)) eV8 (.fst (.snd eV9)) (.fst (.snd (.snd eV9)))
                                 (isSomeE (.fst (.snd (.snd (.snd eV9))))) (.fst .v2) .v4 .v0)
                               (.pair (.some (.fst .v0)) (.pair (.snd .v0) (.fst eV7)))))))))))))))))

@[expose] def simFig8HaltedStepSendCExt (qep q : ℕ) :
    Comp SOpsExt FIface [simHaltedT ℓ Pt, SmQ] (.prod SmR (simHaltedT ℓ Pt)) :=
  .caseOpt (unpackSendQE .v1) (.ret (.pair (.pair .none (.pair .none .none)) .v0))
    (.bind (simFig8HaltedSendHookCExt C K Dh encPt encT decT lam qep q
        .v1 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))
      (.ret (.pair (.pair (.fst .v0) (.pair .none .none)) (.snd .v0))))

omit [SampleableType Pt] in
private theorem mkPubAtomicC_id_indep {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    (idA idB : IdentityKey) {Γ : List (Ty ASig)} (sBaseE : Expr SOps Γ (simBaseT ℓ Pt))
    (qBE : Expr SOps Γ .bool) (rqE : Expr SOps Γ BV512) (pnE : Expr SOps Γ U32) :
    mkPubAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) I' defaultIdKey defaultIdKey sBaseE qBE rqE pnE =
    mkPubAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) I' idA idB sBaseE qBE rqE pnE := by
  dsimp only [mkPubAtomicC]; rfl

omit [SampleableType Pt] in
private theorem parseRecvAtomicC_id_indep {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    (idA idB : IdentityKey) (Bc : ℕ) {Γ : List (Ty ASig)} (qBE : Expr SOps Γ .bool)
    (pqE wE : Expr SOps Γ (B 32)) :
    parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) I' defaultIdKey defaultIdKey Bc qBE pqE wE =
    parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) I' idA idB Bc qBE pqE wE := by
  dsimp only [parseRecvAtomicC, Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto.parseRecvRawAtomicC]; rfl

private theorem instDynComp_simFig8HaltedStepSendCExt (idA idB : IdentityKey) (qep q : ℕ) :
    iC idA idB (simFig8HaltedStepSendCExt C K Dh encPt encT decT lam qep q) =
      simFig8HaltedStepSendC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB qep q := by
  dsimp only [simFig8HaltedStepSendCExt, simFig8HaltedStepSendC, simFig8HaltedSendHookCExt,
    simFig8HaltedSendHookC, unpackSendQE, orE, isSomeE, pGet, pSet, scBase, ssMir, ssPn, ssStopped,
    mWin, mNoBobEpoch0E, Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mEpMgmtE,
    mSafeChE, mEpoch, mIdx, trE_cand, sOpPureExt, instDynComp]
  rw [instDynComp_liftStaticC, instDynComp_liftStaticC, instDynComp_liftStaticC]
  rw (config := { transparency := .default }) [mkPubAtomicC_id_indep (idA := idA) (idB := idB)]
  dsimp only [instDynExpr]; rw [instDynExpr_scPostSendAtomicEExt]; rfl

@[expose] def corrSomeOutEExt (q : ℕ) {Γ : List (Ty ASig)}
    (sE : Expr SOpsExt Γ (simFullT ℓ Pt)) (qE : Expr SOpsExt Γ .bool) (stE : Expr SOpsExt Γ F8St) :
    Expr SOpsExt Γ (.prod SmR (simFullT ℓ Pt)) :=
  .letE (.pair sE (.pair qE stE))
    (.letE (liftStaticE (corrChainsUpdE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))))
      (let b1 := scBase (.fst .v1)
       let baseForGhost := ssMk (ssMir b1) (ssPq b1) (ssPn b1) (ssUnackA b1) .nil .v0 (ssAmb b1) (ssStopped b1)
       .letE (toGhostEExt C K Dh encPt encT decT lam (25000 * q) baseForGhost (.fst (.snd .v1)) (.snd (.snd .v1)))
         (let s2 : Expr SOpsExt _ (simFullT ℓ Pt) := .fst .v2
          let q2 : Expr SOpsExt _ .bool := .fst (.snd .v2)
          let b2 := scBase s2; let mir2 := ssMir b2
          let keptSt := keptOfStAtomicE (.snd (.snd .v2))
          .pair (.pair .none (.pair .none (.some .v0)))
            (scMk (ssMk (mAfterCorrFastE q mir2 q2) (ssPq b2) (ssPn b2) (ssUnackA b2) (ssHonest b2) .v1 (ssAmb b2) (ssStopped b2))
              (.ite q2 (.pair (.fst (scKept s2)) keptSt) (.pair keptSt (.snd (scKept s2))))
              (scSent s2) (.cons (.pair q2 (.pair (.ite q2 (.snd (mEpoch mir2)) (.fst (mEpoch mir2))) .v0)) (scSnaps s2))))))

@[expose] def simFig8StepCorrCExt (q : ℕ) :
    Comp SOpsExt FIface [simFullT ℓ Pt, SmQ] (.prod SmR (simFullT ℓ Pt)) :=
  let noop {Γ} (sVar : Var Γ (simFullT ℓ Pt)) : Comp SOpsExt FIface Γ (.prod SmR (simFullT ℓ Pt)) :=
    .ret (.pair corrNoneReplyE (.var sVar))
  let body {Γ} (sE : Expr SOpsExt Γ (simFullT ℓ Pt)) (qE : Expr SOpsExt Γ .bool) :
      Comp SOpsExt FIface Γ (.prod SmR (simFullT ℓ Pt)) :=
    .bind (.ret (.pair sE qE))
      (.ite (liftStaticE (corrBlockedE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) q (.fst (.var .zero)) (.snd (.var .zero))))
        (.ret (.pair corrNoneReplyE (.fst (.var .zero))))
        (.bind (.query (I := FIface) SMTag.cr (.snd (.var .zero)))
          (.caseOpt (.var .zero) (.ret (.pair corrNoneReplyE (.fst (.var (.succ .zero)))))
            (.ret (corrSomeOutEExt C K Dh encPt encT decT lam q
              (.fst (.var (.succ (.succ .zero)))) (.snd (.var (.succ (.succ .zero)))) (.var .zero))))))
  .caseSum (.var (.succ .zero)) (noop (.succ .zero))
    (.caseSum (.var .zero) (noop (.succ (.succ .zero)))
      (.caseSum (.var .zero) (noop (.succ (.succ (.succ .zero))))
        (.caseSum (.var .zero) (noop (.succ (.succ (.succ (.succ .zero)))))
          (body (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)))))

private theorem instDynComp_simFig8StepCorrCExt (idA idB : IdentityKey) (q : ℕ) :
    iC idA idB (simFig8StepCorrCExt C K Dh encPt encT decT lam q) =
      simFig8StepCorrC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB q := by
  dsimp only [simFig8StepCorrCExt, simFig8StepCorrC, simFig8StepCorrBody, corrSomeOutEExt,
    corrSomeOutE, corrNoneReplyE, scBase, scKept, scSent, scSnaps, scMk, ssMir, ssPq, ssPn,
    ssUnackA, ssHonest, ssAmb, ssStopped, ssMk, mEpoch, mAfterCorrFastE, keptOfStAtomicE,
    instDynComp, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_toGhostEExt]; rfl

@[expose] def evalCKSAtomicCExt (L B_cap T Kc : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr SOpsExt Γ (evalCKInpT ℓ Pt)) : Comp SOpsExt FIface Γ (.opt (.opt (kDecOutT ℓ Pt))) :=
  .bind (.ret inpE)
    (let sC0 : Expr SOpsExt _ (simFullT ℓ Pt) := .fst .v0
     let q0 : Expr SOpsExt _ .bool := .fst (.snd .v0)
     let c0 : Expr SOpsExt _ F8Ct := .fst (.snd (.snd (.snd .v0)))
     let c'0 : Expr SOpsExt _ F8Ct := .snd (.snd (.snd (.snd .v0)))
     .caseOpt (orElseOptE (keptEvalAtomicEExt C K Dh encPt encT decT lam T B_cap (pGet (scKept sC0) q0) c'0)
         (sentEvalAtomicEExt C K Dh encPt encT decT lam L B_cap (scSent sC0) c0 c'0))
       (knownSeedDecryptAtomicFastCExt C K Dh encPt encT decT lam L Kc B_cap FIface
         (scSnaps sC0) q0 (.fst (.fst c0)) (.fst (.snd (.snd .v0))) c'0)
       (.ret (.some .v0)))

@[expose] def scUpdateKeptRecvExt (T : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr SOpsExt Γ (simFullT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (cE : Expr SOpsExt Γ F8Ct) :
    Expr SOpsExt Γ (.prod (keptT ℓ Pt) (keptT ℓ Pt)) :=
  pSet (scKept sCE) qBE (keptRecvAtomicEExt C K Dh encPt encT decT lam T (pGet (scKept sCE) qBE) cE)

@[expose] def semResyncAtomicCExt (L qep T : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr SOpsExt Γ (resyncInpT ℓ Pt)) : Comp SOpsExt FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (.caseOpt (rsyR .v0) (.ret (.pair (.some (.inl .unit)) (rsySC .v0)))
      (.bind (.query SMTag.dl (.pair (rsyQ .v1) (rsyC .v1)))
        (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (rsySC .v2)))
          (.caseSum .v0 (.ret (.pair (.some (.inl .unit)) (rsySC .v4)))
            (.bind (liftStaticC (onAcceptPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam) L qep
                (.pair (scBase (rsySC .v4)) (.pair (rsyQ .v4) (.pair (rsyW .v4) (.pair (.bool true)
                  (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.snd (.snd (.snd .v3)))
                    (.pair (rsyCi? .v4) (.pair (rsyPk .v4) (rsyPq' .v4))))))))))))
              (.ret (.pair (.fst .v0) (scMk (.snd .v0)
                (scUpdateKeptRecvExt C K Dh encPt encT decT lam T (rsySC .v5) (rsyQ .v5) (rsyC .v5))
                (scSent (rsySC .v5)) (scSnaps (rsySC .v5))))))))))

@[expose] def semFwdAnswerAtomicCExt (L qep T : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr SOpsExt Γ (fwdAnsInpT ℓ Pt)) : Comp SOpsExt FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (.bind (Comp.ite (liftStaticE (inTransitHonestE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) L (fwaSC .v0) (fwaQ .v0) (fwaC' .v0)))
        (Comp.query (I := FIface) SMTag.dl (.pair (fwaQ .v0) (fwaC' .v0)))
        (Comp.query (I := FIface) SMTag.ij (.pair (fwaQ .v0) (fwaC' .v0))))
      (.bind (liftStaticC (onAnswerPureAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) L qep
          (.pair (scBase (fwaSC .v1)) (.pair (fwaQ .v1) (.pair (fwaW .v1) (.pair (fwaIsDel .v1)
            (.pair (fwaCi? .v1) (.pair (fwaPk .v1) (.pair (fwaPq' .v1) .v0)))))))))
        (.ret (let sC2 := fwaSC .v2
          .pair (.fst .v0) (scMk (.snd .v0)
            (.ite (isResAcceptedE .v1) (scUpdateKeptRecvExt C K Dh encPt encT decT lam T sC2 (fwaQ .v2) (fwaC' .v2)) (scKept sC2))
            (scSent sC2) (scSnaps sC2))))))

@[expose] def semFwdHookAtomicCExt (L qep B_cap T Kc : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr SOpsExt Γ (fwdHookInpT ℓ Pt)) : Comp SOpsExt FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (.caseOpt (fwhHonest .v0)
      (semFwdAnswerAtomicCExt C K Dh encPt encT decT lam L qep T (fwhToAnsInp .v0))
      (.ite (.and (.not (liftStaticE (eqFig8CAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) .v0 (fwhC' .v1))))
          (.and (fwhIsDel .v1) (.not (mSafeInjE (ssMir (scBase (fwhSC .v1)))))))
        (.bind (evalCKSAtomicCExt C K Dh encPt encT decT lam L B_cap T Kc
            (.pair (fwhSC .v1) (.pair (fwhQ .v1) (.pair (fwhW .v1) (.pair .v0 (fwhC' .v1))))))
          (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (fwhSC .v2)))
            (semResyncAtomicCExt C K Dh encPt encT decT lam L qep T
              (.pair (fwhSC .v3) (.pair (fwhQ .v3) (.pair (fwhW .v3) (.pair (fwhCi? .v3)
                (.pair (fwhPk .v3) (.pair (fwhPq' .v3) (.pair .v2 .v0))))))))))
        (semFwdAnswerAtomicCExt C K Dh encPt encT decT lam L qep T (fwhToAnsInp .v1))))

private theorem instDynComp_semFwdHookAtomicCExt (idA idB : IdentityKey) (L qep B_cap T Kc : ℕ)
    {Γ : List (Ty ASig)} (inpE : Expr SOpsExt Γ (fwdHookInpT ℓ Pt)) :
    iC idA idB (semFwdHookAtomicCExt C K Dh encPt encT decT lam L qep B_cap T Kc inpE) =
      semFwdHookAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB L qep B_cap T Kc (iE idA idB inpE) := by
  dsimp only [semFwdHookAtomicCExt, semFwdHookAtomicC, semFwdAnswerAtomicCExt, semFwdAnswerAtomicC,
    semResyncAtomicCExt, semResyncAtomicC, evalCKSAtomicCExt, evalCKSAtomicC, scUpdateKeptRecvExt,
    scUpdateKeptRecv, orElseOptE, isResAcceptedE, mSafeInjE, fwhHonest, fwhToAnsInp, fwhC',
    fwhIsDel, fwhSC, fwhQ, fwhW, fwhCi?, fwhPk, fwhPq', fwaSC, fwaQ, fwaW, fwaIsDel, fwaCi?,
    fwaPk, fwaPq', fwaC', rsySC, rsyQ, rsyW, rsyCi?, rsyPk, rsyPq', rsyC, rsyR, pGet, pSet,
    scBase, scKept, scSent, scSnaps, scMk, ssMir, instDynComp]
  rw [instDynComp_liftStaticC, instDynComp_liftStaticC, instDynComp_liftStaticC, instDynComp_knownSeedDecryptAtomicFastCExt]
  dsimp only [instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_liftStaticE,
    instDynExpr_keptRecvAtomicEExt, instDynExpr_keptRecvAtomicEExt, instDynExpr_keptRecvAtomicEExt,
    instDynExpr_keptEvalAtomicEExt, instDynExpr_sentEvalAtomicEExt]; rfl

@[expose] def recvSameBranchAtomicCExt (L qep B_cap T Kc : ℕ) {Γ : List (Ty ASig)}
    (inpE : Expr SOpsExt Γ (recvSameInpT ℓ Pt)) : Comp SOpsExt FIface Γ (recvOutT ℓ Pt) :=
  .bind (.ret inpE)
    (let gE := getChainDE (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)) (rsmCi .v0)
     let p0 := rsmParsed .v0
     .ite (ghostRejectsE gE (poI p0)) (.ret (.pair (.some (.inl .unit)) (rsmSC .v0)))
       (semFwdHookAtomicCExt C K Dh encPt encT decT lam L qep B_cap T Kc
         (.pair (rsmSC .v0) (.pair (rsmQ .v0) (.pair (rsmW .v0) (.pair (rsmIsDel .v0)
           (.pair (.some (rsmCi .v0)) (.pair (poPk p0) (.pair (poPq' p0) (.pair (rsmHonest .v0)
             (liftStaticE (mkCE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
               (decT := decT) (lam := lam) (rsmHonest .v0)
               (.fst (.snd (getChainDE (pGet (ssChains (scBase (rsmSC .v0))) (rsmQ .v0)) (rsmCi .v0))))
               (poT? (rsmParsed .v0)) (poLct (rsmParsed .v0))))))))))))))

@[expose] def recvNewOfFwdCExt (fwdHookC : Comp SOpsExt FIface [fwdHookInpT ℓ Pt] (recvOutT ℓ Pt)) :
    Comp SOpsExt FIface [recvNewInpT ℓ Pt] (recvOutT ℓ Pt) :=
  let earlyRej0 := liftStaticE (let i0 : Expr SOps [recvNewInpT ℓ Pt] (recvNewInpT ℓ Pt) := .v0
    let p0 := Expr.fst (.snd (.snd (.snd (.snd i0)))); let hc0 := Expr.snd (.snd (.snd (.snd (.snd i0))))
    orE (.and (recvNewEvictedE hc0 (.add (pGet (mEpoch (ssMir (scBase (.fst i0)))) (.fst (.snd i0))) (.nat 1)))
        (recvNewSaltEqE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hc0 (.snd (.snd (.snd (.snd p0))))))
      (isZeroPtOptAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.fst (.snd (.snd (.snd p0))))))
  .ite earlyRej0 (.ret (rejOutE (.fst .v0)))
    (.bind (.ret (recvNewSCAmbE (.fst .v0) (.fst (.snd .v0))))
      (let parsed1 := Expr.fst (.snd (.snd (.snd (.snd (.v1 : Expr SOpsExt [simFullT ℓ Pt, recvNewInpT ℓ Pt] (recvNewInpT ℓ Pt))))))
       .ite (recvNewRangeBadE (.fst .v1) (.fst (.snd .v1)) (.fst (.snd parsed1))) (.ret (rejOutE .v0))
         (.caseOpt (.fst (.snd (.snd (.snd parsed1)))) (.ret (rejOutE .v0))
           (let inp2 : Expr SOpsExt [PtT, simFullT ℓ Pt, recvNewInpT ℓ Pt] (recvNewInpT ℓ Pt) := .v2
            let parsed2 := Expr.fst (.snd (.snd (.snd (.snd inp2))))
            let honestC2 := Expr.snd (.snd (.snd (.snd (.snd inp2))))
            let ep1_2 := Expr.add (pGet (mEpoch (ssMir (scBase (.fst inp2)))) (.fst (.snd inp2))) (.nat 1)
            let evicted2 := recvNewEvictedE honestC2 ep1_2
            .ite (.and evicted2 (.and (.fst (.snd (.snd (.snd inp2)))) (.not (mSafeInjE (ssMir (scBase .v1))))))
              (.ret (rejOutE .v1))
              (callSub1C fwdHookC (.pair .v1 (.pair (.fst (.snd inp2)) (.pair (.fst (.snd (.snd inp2)))
                (.pair (.fst (.snd (.snd (.snd inp2)))) (.pair .none (.pair (.fst (.snd (.snd parsed2)))
                  (.pair (.fst parsed2) (.pair (.ite evicted2 .none honestC2)
                    (.ite evicted2 (.pair (.pair ep1_2 (.some .v0)) (.snd (.snd (.snd (.snd parsed2)))))
                      (liftStaticE (mkCAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                        (decT := decT) (lam := lam) (.snd (.snd (.snd (.snd (.snd .v2)))))
                        (.add (pGet (mEpoch (ssMir (scBase (.fst .v2)))) (.fst (.snd .v2))) (.nat 1))
                        (.some .v0) (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v2)))))))))))))))))))))))))

@[expose] def recvHookOfBranchesCExt (Lq : ℕ)
    (sameBranchC : Comp SOpsExt FIface [recvSameInpT ℓ Pt] (recvOutT ℓ Pt))
    (newBranchC : Comp SOpsExt FIface [recvNewInpT ℓ Pt] (recvOutT ℓ Pt)) :
    Comp SOpsExt FIface [recvHookInpT ℓ Pt] (recvOutT ℓ Pt) :=
  .ite (liftStaticE (recvRefuseE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) Lq (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))))
    (.ret (noneOutE (.fst .v0)))
    (.bind (liftStaticC (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) FIface defaultIdKey defaultIdKey (2 ^ 32)
        (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst .v0))) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))))
      (.caseOpt .v0 (.ret (rejOutE (.fst .v1)))
        (.bind (.ret (liftStaticE (honestLookupE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) Lq (.fst .v2) (.fst (.snd .v2)) (.fst (.snd (.snd .v2))))))
          (.caseOpt (liftStaticE (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (pGet (ssChains (scBase (.fst .v3))) (.fst (.snd .v3))) (.fst (.snd (.snd .v1)))))
            (callSub1C newBranchC (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3)))
              (.pair (.snd (.snd (.snd .v3))) (.pair .v1 .v0))))))
            (callSub1C sameBranchC (.pair (.fst .v4) (.pair (.fst (.snd .v4)) (.pair (.fst (.snd (.snd .v4)))
              (.pair (.snd (.snd (.snd .v4))) (.pair .v2 (.pair .v1 .v0)))))))))))

@[expose] def simFig8HaltedRawStepCExt (qep q : ℕ) :
    Comp SOpsExt FIface [simHaltedT ℓ Pt, SmQ] (.prod SmR (simHaltedT ℓ Pt)) :=
  let fwdC := semFwdHookAtomicCExt C K Dh encPt encT decT lam q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0
  let sameC := recvSameBranchAtomicCExt C K Dh encPt encT decT lam q qep (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0
  let cRecv := recvHookOfBranchesCExt C K Dh encPt encT decT lam q sameC (recvNewOfFwdCExt C K Dh encPt encT decT lam fwdC)
  .caseOpt (extractHaltedRecvOptE (ℓ := ℓ) (Pt := Pt))
    (.ite (isHaltedSendOrChallE (ℓ := ℓ) (Pt := Pt)) (simFig8HaltedStepSendCExt C K Dh encPt encT decT lam qep q)
      (.bind (callSub2C (simFig8StepCorrCExt C K Dh encPt encT decT lam q) (.fst .v0) .v1)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))))
    (.bind (.ret (.ite (.snd (.snd .v0))
        (liftStaticE (findRevHonestIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) q (ssHonest (scBase (.fst .v1))) (.fst .v0) (.fst (.snd .v0)))) .none))
      (.bind (callSub1C cRecv (.pair (.fst .v2) .v1))
        (.ret (.pair (.pair .none (.pair (.fst .v0) .none))
          (.pair (.snd .v0) (liftStaticE (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (.fst .v2) .v1 (.fst .v0) (.snd .v3))))))))

private theorem instDynComp_simFig8HaltedRawStepCExt (idA idB : IdentityKey) (qep q : ℕ) :
    iC idA idB (simFig8HaltedRawStepCExt C K Dh encPt encT decT lam qep q) =
      simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q := by
  dsimp only [simFig8HaltedRawStepCExt, simFig8HaltedRawStepC, simHaltedStepDispatchC,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8FwdHookSpec,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame.simFig8RecvSameSpec,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew.simFig8RecvNewSpec_of_fwd,
    recvHookOfBranchesCExt, recvHookOfBranchesC, recvSameBranchAtomicCExt, recvSameBranchAtomicC,
    recvNewOfFwdCExt, recvNewOfFwdC, callSub1C, callSub2C, wkTop1Comp, Comp.wkTop2,
    extractHaltedRecvOptE, isHaltedSendOrChallE, noneOutE, rejOutE, ghostRejectsE, getChainDE,
    recvNewSCAmbE, recvNewRangeBadE, recvNewEvictedE, mSafeInjE, pGet, scBase, ssMir, ssChains,
    mEpoch, rsmSC, rsmQ, rsmW, rsmIsDel, rsmParsed, rsmHonest, rsmCi, poPq', poI, poPk, poT?, poLct,
    instDynComp]
  rw [instDynComp_simFig8HaltedStepSendCExt, instDynComp_renameM, instDynComp_simFig8StepCorrCExt,
    instDynComp_renameM]
  dsimp only [instDynComp]
  rw [instDynComp_liftStaticC, parseRecvAtomicC_id_indep (idA := idA) (idB := idB),
    instDynComp_renameM]
  dsimp only [instDynComp]
  rw [instDynComp_renameM, instDynComp_semFwdHookAtomicCExt, instDynComp_renameM]
  dsimp only [instDynComp]
  rw [instDynComp_semFwdHookAtomicCExt]
  dsimp only [instDynExpr]
  repeat rw [instDynExpr_liftStaticE]
  rfl

/-- **`dynSimFig8Ext`**: `DynIdOp`-extended tracker-halted `simFig8` reduction. -/
@[expose] def dynSimFig8Ext (qep q : ℕ) :
    CostedReduction SOpsExt FIface
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool :=
  if ℓ < 10 ^ 6 then
    { σ := simHaltedT ℓ Pt
      init := liftStaticC (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)
      handle := simFig8HaltedRawStepCExt C K Dh encPt encT decT lam (min qep (q + 4)) q
      finish := liftStaticC (simFig8HaltedFinishC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) }
  else
    liftStaticRed (dummyBoolSessionRed FIface .unit)

/-- **`dynSimFig8`**: `(idA, idB)`-independent `simFig8` reduction over `atomicSessionOps` with
input `dynInTy .unit = .prod (IdsT ℓ Pt) .unit`. -/
@[expose] def dynSimFig8 (qep q : ℕ) :
    CostedReduction SOps FIface
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
  elimDynRed SL (dynSimFig8Ext C K Dh encPt encT decT lam qep q)

theorem dynSimFig8_inst (idA idB : IdentityKey) (qep q : ℕ) :
    instDynRed SL idA idB (dynSimFig8Ext (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8 := by
  rw [v1SessionRedsHaltedClamped_simFig8_eq]
  dsimp only [dynSimFig8Ext, simFig8RedProgHalted,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHaltedReal]
  split_ifs
  · dsimp only [instDynRed]
    rw [instDynComp_liftStaticC, instDynComp_simFig8HaltedRawStepCExt, instDynComp_liftStaticC]
  · simp only [liftStaticRed, dummyBoolSessionRed, instDynRed, instDynComp_liftStaticC]

theorem dynSimFig8_eval (idA idB : IdentityKey) (qep q : ℕ)
    (adv : Unit → OracleComp
      (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool) :
    (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q).eval
        adv ((idA, idB), ()) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simFig8.eval adv () := by
  rw [dynSimFig8, elimDynRed_eval, dynSimFig8_inst]


theorem liftRed_dynSimFig8_totalQueries_eq (idA idB : IdentityKey) (qep q : ℕ)
    {ι' : Type} {T' : OracleSpec ι'} (Emb : TEmbed _ T')
    (tbl : OpQTbl SOps T') (stbl : SampQTbl FIface T')
    (hPure : ∀ p : AtomicPureOp,
      qFree tbl ((SL).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (wQ : _ → ℕ) (wsQ : _ → ℕ) (qAdv : ℕ) :
    (liftRed FIface Emb tbl stbl
      (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)).totalQueries
        wQ wsQ qAdv =
    (liftRed FIface Emb tbl stbl
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simFig8).totalQueries wQ wsQ qAdv := by
  rw [← dynSimFig8_inst (idA := idA) (idB := idB)]
  exact liftRed_elimDynRed_totalQueries_eq SL FIface Emb tbl stbl hPure idA idB wQ wsQ
    (dynSimFig8Ext C K Dh encPt encT decT lam qep q) qAdv

omit [SampleableType Pt] in
private theorem sessOkOpB_mkPure_dynIds :
    ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps (fun o => sessOkOpB (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o = true)
        ((SL).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) := by
  rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩

theorem dynSimFig8_redOps (qep q : ℕ) :
    RedOps (fun o => sessOkOpB o = true)
      (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) := by
  refine redOps_elimDynRed_of_inst SL
    (sessOkOpB_mkPure_dynIds C K Dh encPt encT decT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynSimFig8_inst]
  exact v1SessionRedsHaltedClamped_simFig8_redOps_spqrSplit
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q


/-! ### 13/13: `dynSimDeliverForge` (Tracker-Halted `DeliverForge` Outer Simulator) -/

@[expose] def dfPostSendStateEExt {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfSendCorrStateT ℓ Pt)) (s1E : Expr SOpsExt Γ (simMirT ℓ Pt))
    (qE : Expr SOpsExt Γ .bool) (m0E : Expr SOpsExt Γ PlT) (isChallE : Expr SOpsExt Γ .bool)
    (pq'E : Expr SOpsExt Γ B32) (pnE : Expr SOpsExt Γ U32T) (cE : Expr SOpsExt Γ F8Ct) :
    Expr SOpsExt Γ (.prod SmR (dfSendCorrStateT ℓ Pt)) :=
  let argT := dfPostSendArgT ℓ Pt
  let Γ2 := B32 :: argT :: Γ
  let sC1 : Expr SOpsExt Γ2 (simFullT ℓ Pt) := .fst (.fst .v1)
  let b1 := scBase sC1
  let s1' : Expr SOpsExt Γ2 (simMirT ℓ Pt) := .fst (.snd .v1)
  let q1 : Expr SOpsExt Γ2 .bool := .fst (.snd (.snd .v1))
  let m1 : Expr SOpsExt Γ2 PlT := .fst (.snd (.snd (.snd .v1)))
  let isCh1 : Expr SOpsExt Γ2 .bool := .fst (.snd (.snd (.snd (.snd .v1))))
  let pq'1 : Expr SOpsExt Γ2 B32 := .fst (.snd (.snd (.snd (.snd (.snd .v1)))))
  let pn1 : Expr SOpsExt Γ2 U32T := .fst (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))
  let c1 : Expr SOpsExt Γ2 F8Ct := .snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))
  let posE := Expr.pair q1 (.pair (pGet (mEpoch s1') q1) (.add (pGet (mIdx s1') q1) (.nat 1)))
  let base' := ssMk (mRecordE s1' q1 (.pair posE (.pair m1 .v0)) isCh1)
    (pSet (ssPq b1) q1 pq'1) (pSet (ssPn b1) q1 pn1) (ssUnackA b1)
    (.cons (.pair .v0 c1) (ssHonest b1)) (ssChains b1) (ssAmb b1) (ssStopped b1)
  let keptQ : Expr SOpsExt Γ2 (keptT ℓ Pt) := pGet (scKept sC1) q1
  let sent' : Expr SOpsExt Γ2 (.list (sentEntryT ℓ Pt)) :=
    .caseOpt (.fst keptQ) (scSent sC1)
      (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))) (scSent (.fst (.fst .v2)))
        (.caseOpt (f8VS .v0) (scSent (.fst (.fst .v2)))
          (.cons (.pair (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v3))))))) .v0)
            (scSent (.fst (.fst .v3))))))
  let sC' := scMk base' (pSet (scKept sC1) q1 (keptSendAtomicEExt C K Dh encPt encT decT lam keptQ))
    sent' (scSnaps sC1)
  .letE (.pair stE (.pair s1E (.pair qE (.pair m0E (.pair isChallE (.pair pq'E (.pair pnE cE)))))))
    (.letE (liftStaticE (toWireAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.v0 : Expr SOps _ argT))))))))))
      (.pair (dfSmRSendSomeE .v0) (.pair sC' (.cons c1 (.snd (.fst .v1))))))

@[expose] def dfSendStepHaltedCExt (qep q : ℕ) {Γ : List (Ty ASig)}
    (stHaltedE : Expr SOpsExt Γ (dfHaltedT ℓ Pt)) (qE : Expr SOpsExt Γ .bool)
    (m0E : Expr SOpsExt Γ PlT) (chalE : Expr SOpsExt Γ (.opt PlT))
    (rE : Expr SOpsExt Γ (.opt BV512T)) : Comp SOpsExt DFIface Γ (.prod SmR (dfHaltedT ℓ Pt)) :=
  let inpT := dfSendHaltedInpT ℓ Pt
  let base0 := scBase (.fst (.fst (.fst (.v0 : Expr SOpsExt (inpT :: Γ) inpT))))
  let mir0 := ssMir base0
  let q0 : Expr SOpsExt (inpT :: Γ) .bool := .fst (.snd .v0)
  let pn4 : Expr SOpsExt _ U32T :=
    liftStaticE (let inp4 : Expr SOps _ inpT := .v4; let q4 := Expr.fst (.snd inp4)
      let base4 := scBase (.fst (.fst (.fst inp4))); let mir4 := ssMir base4
      .ite (dfNatNeE (pGet (mEpoch .v3) q4) (pGet (mEpoch mir4) q4))
        (dfIdxPredU32E (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (pGet (mIdx mir4) q4)) (pGet (ssPn base4) q4))
  .bind (.ret (.pair stHaltedE (.pair qE (.pair m0E (.pair chalE rE)))))
    (.ite (dfOrE (ssStopped base0) (dfOrE (mWin mir0) (.not (mNoBobEpoch0E mir0 q0))))
      (.ret (.pair dfSmRNoneE (.fst .v0)))
      (.caseOpt (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mEpMgmtE
          qep mir0 q0 (dfIsSomeE (.snd (.snd (.snd (.snd .v0))))))
        (.ret (.pair dfSmRNoneE (.fst .v0)))
        (.ite (.and (dfIsSomeE (.fst (.snd (.snd (.snd .v1))))) (.not (mSafeChE .v0 (.fst (.snd .v1)))))
          (.ret (.pair dfSmRNoneE (.fst .v1)))
          (.bind (liftStaticC (dfDrawRqC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) (.snd (.snd (.snd (.snd .v1))))))
            (.bind (liftStaticC (stepKemFailSendPolyC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                (encT := encT) (decT := decT) (lam := lam) q (I := DFIface)
                (.snd (.fst .v2)) (.fst (.snd .v2)) .v0))
              (.ite (dfIsSomeE (trE_cand (.fst .v0)))
                (.ret (.pair dfSmRNoneE (.pair (.fst (.fst .v3)) (.snd .v0))))
                (.bind (liftStaticC (dfDrawRcOptC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
                    (encT := encT) (decT := decT) (lam := lam) (.snd (.snd (.snd (.snd .v3))))))
                  (.bind (.ret pn4)
                    (.bind (liftStaticC (let inp5 : Expr SOps _ inpT := eV5
                        let q5 := Expr.fst (.snd inp5); let b5 := scBase (.fst (.fst (.fst inp5)))
                        let a5 := Expr.ite (.and (.not q5) (ssUnackA b5))
                          (optBytesLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                            (decT := decT) (lam := lam) (paramsV1 C K defaultIdKey defaultIdKey).addrAB) .none
                        Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.mkPubAtomicC
                          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
                          (decT := decT) (lam := lam) DFIface
                          (.pair (pGet (ssPq b5) q5) (.pair .v3 (.pair .v0 a5)))))
                      (.caseOpt .v0 (.ret (.pair dfSmRNoneE (.pair (.fst (.fst eV6)) (.snd .v3))))
                        (.bind (.caseOpt (.fst (.snd (.snd (.snd eV7))))
                            (.query (I := DFIface) (g := SMTagDF.tr)
                              (.pair (.fst (.snd eV7)) (.pair (.pair (.snd .v0) (.fst (.snd (.snd eV7)))) .v3)))
                            (.query (I := DFIface) (g := SMTagDF.ch)
                              (.pair (.fst (.snd eV8))
                                (.pair (.pair (.snd .v1) (.fst (.snd (.snd eV8))))
                                  (.pair (.pair (.snd .v1) .v0) .v4)))))
                          (.caseOpt .v0 (.ret (.pair dfSmRNoneE (.pair (.fst (.fst eV8)) (.snd eV5))))
                            (.ret (.letE (dfPostSendStateEExt C K Dh encPt encT decT lam
                                (.fst (.fst eV9)) eV8 (.fst (.snd eV9)) (.fst (.snd (.snd eV9)))
                                (dfIsSomeE (.fst (.snd (.snd (.snd eV9))))) (.fst .v2) .v4 .v0)
                              (.pair (.fst .v0) (.pair (.snd .v0) (.fst eV7)))))))))))))))))

private theorem instDynComp_dfSendStepHaltedCExt (idA idB : IdentityKey) (qep q : ℕ) {Γ : List (Ty ASig)}
    (stHaltedE : Expr SOpsExt Γ (dfHaltedT ℓ Pt)) (qE : Expr SOpsExt Γ .bool)
    (m0E : Expr SOpsExt Γ PlT) (chalE : Expr SOpsExt Γ (.opt PlT))
    (rE : Expr SOpsExt Γ (.opt BV512T)) :
    iC idA idB (dfSendStepHaltedCExt C K Dh encPt encT decT lam qep q stHaltedE qE m0E chalE rE) =
      dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) idA idB qep q (iE idA idB stHaltedE) (iE idA idB qE)
        (iE idA idB m0E) (iE idA idB chalE) (iE idA idB rE) := by
  dsimp only [dfSendStepHaltedCExt, dfSendStepHaltedC, dfPostSendStateEExt, dfPostSendStateE,
    dfOrE, dfIsSomeE, dfSmRNoneE, dfSmRSendSomeE, pGet, pSet, scBase, scKept, scSent, scSnaps,
    scMk, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, ssMk, mWin,
    mNoBobEpoch0E, Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mEpMgmtE, mSafeChE,
    mEpoch, mIdx, mRecordE, trE_cand, f8Id, f8Tcur, f8VS, sendsInE, instDynComp]
  rw [instDynComp_liftStaticC, instDynComp_liftStaticC, instDynComp_liftStaticC, instDynComp_liftStaticC]
  dsimp only [instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_keptSendAtomicEExt]; rfl

@[expose] def dfCorrStepCExt (q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr SOpsExt Γ .bool) :
    Comp SOpsExt DFIface Γ (.prod SmR (dfSendCorrStateT ℓ Pt)) :=
  .bind (.ret (.pair stE qE))
    (.ite (liftStaticE (let mir0 := ssMir (scBase (.fst (.fst (.v0 : Expr SOps _ (.prod (dfSendCorrStateT ℓ Pt) .bool)))))
        let q0 := Expr.snd (.v0 : Expr SOps _ (.prod (dfSendCorrStateT ℓ Pt) .bool))
        dfOrE (ssStopped (scBase (.fst (.fst .v0)))) (dfOrE (mWin mir0)
          (dfOrE (.not (mCorrAllowedFastE q mir0 q0)) (dfOrE (mInWinE mir0 q0)
            (.not (Computational.Proofs.Game.PromotedCostedReds.SimFig8State.mNoSpkCorrE mir0 q0)))))))
      (.ret (.pair dfSmRNoneE (.fst .v0)))
      (.bind (.query (I := DFIface) (g := SMTagDF.cr) (.snd .v0))
        (.caseOpt .v0 (.ret (.pair dfSmRNoneE (.fst .v1)))
          (.ret (.letE (.pair (.fst .v2) (.pair (.snd .v2) .v0))
            (.letE (liftStaticE (let b0 := scBase (.fst (.fst (.v0 : Expr SOps _ _)))
                let q0 : Expr SOps _ .bool := .fst (.snd .v0)
                Expr.ite (.and q0 (.lt (.snd (mEpoch (ssMir b0))) (.nat 1)))
                  (.caseSum (f8Gamma (.snd (.snd .v0))) (ssChains (scBase (.fst (.fst .v1))))
                    (.pair (revealSpkChainsE (.fst (ssChains (scBase (.fst (.fst .v1)))))
                        (sOpPtEnc (C := C) (K := K) (Dh := Dh)
                          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) .ptEncPk
                          (sOpGrp (C := C) (K := K) (Dh := Dh)
                            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) .ptDh
                            (.pair .v0 (sOpGrp (C := C) (K := K)
                              (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) .ptBase .unit)))))
                      (.snd (ssChains (scBase (.fst (.fst .v1))))))) (ssChains b0)))
              (let b1 := scBase (.fst (.fst .v1))
               .letE (toGhostEExt C K Dh encPt encT decT lam (25000 * q)
                   (ssMk (ssMir b1) (ssPq b1) (ssPn b1) (ssUnackA b1) .nil .v0 (ssAmb b1) (ssStopped b1))
                   (.fst (.snd .v1)) (.snd (.snd .v1)))
                 (let sC2 : Expr SOpsExt _ (simFullT ℓ Pt) := .fst (.fst .v2)
                  let b2 := scBase sC2; let q2 : Expr SOpsExt _ .bool := .fst (.snd .v2)
                  let base' := ssMk (mAfterCorrFastE q (ssMir b2) q2) (ssPq b2) (ssPn b2)
                    (ssUnackA b2) (ssHonest b2) .v1 (ssAmb b2) (ssStopped b2)
                  .pair (dfSmRCorrSomeE .v0)
                    (.pair (scMk base' (pSet (scKept sC2) q2 (keptOfStAtomicE (.snd (.snd .v2))))
                      (scSent sC2) (.cons (.pair q2 (.pair (pGet (mEpoch (ssMir b2)) q2) .v0)) (scSnaps sC2)))
                      (.snd (.fst .v2)))))))))))

private theorem instDynComp_dfCorrStepCExt (idA idB : IdentityKey) (q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr SOpsExt Γ .bool) :
    iC idA idB (dfCorrStepCExt C K Dh encPt encT decT lam q stE qE) =
      dfCorrStepC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) idA idB q (iE idA idB stE) (iE idA idB qE) := by
  dsimp only [dfCorrStepCExt, dfCorrStepC, dfPostCorrStateE, dfSmRNoneE, dfSmRCorrSomeE, pGet,
    pSet, scBase, scKept, scSent, scSnaps, scMk, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssAmb,
    ssStopped, ssMk, mEpoch, mAfterCorrFastE, keptOfStAtomicE, instDynComp, instDynExpr]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_toGhostEExt]; rfl

@[expose] def fwdScAcceptUpdateEExt (T : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr SOpsExt Γ (simFullT ℓ Pt)) (base'E : Expr SOpsExt Γ (simBaseT ℓ Pt))
    (qBE : Expr SOpsExt Γ .bool) (cE : Expr SOpsExt Γ F8Ct) : Expr SOpsExt Γ (simFullT ℓ Pt) :=
  .letE (.pair sCE (.pair base'E (.pair qBE cE)))
    (let sC0 : Expr SOpsExt _ (simFullT ℓ Pt) := .fst .v0; let q0 : Expr SOpsExt _ .bool := .fst (.snd (.snd .v0))
     scMk (.fst (.snd .v0))
       (pSet (scKept sC0) q0 (keptRecvAtomicEExt C K Dh encPt encT decT lam T (pGet (scKept sC0) q0) (.snd (.snd (.snd .v0)))))
       (scSent sC0) (scSnaps sC0))

@[expose] def fwdEvalCKSCExt (Lq T Kc B_cap : ℕ) {Γ : List (Ty ASig)}
    (sCE : Expr SOpsExt Γ (simFullT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ B32)
    (cE c'E : Expr SOpsExt Γ F8Ct) : Comp SOpsExt DFIface Γ (.opt (.opt (kDecOutT ℓ Pt))) :=
  .bind (.ret (.pair sCE (.pair qBE (.pair wE (.pair cE c'E)))))
    (let sC0 := Expr.fst .v0; let q0 := Expr.fst (.snd .v0)
     let c0 := Expr.fst (.snd (.snd (.snd .v0))); let c'0 := Expr.snd (.snd (.snd (.snd .v0)))
     .caseOpt (.letE (.pair (keptEvalAtomicEExt C K Dh encPt encT decT lam T B_cap (pGet (scKept sC0) q0) c'0)
         (sentEvalAtomicEExt C K Dh encPt encT decT lam Lq B_cap (scSent sC0) c0 c'0))
       (.caseOpt (.fst .v0) (.snd .v0) (.some .v0)))
       (knownSeedDecryptAtomicFastCExt C K Dh encPt encT decT lam Lq Kc B_cap DFIface
         (scSnaps sC0) q0 (.fst (.fst c0)) (.fst (.snd (.snd .v0))) c'0)
       (.ret (.some .v0)))

@[expose] def fwdResyncCExt (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ B32)
    (ci?E : Expr SOpsExt Γ (.opt .nat)) (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ B32)
    (cE : Expr SOpsExt Γ F8Ct) (rE : Expr SOpsExt Γ (.opt (kDecOutT ℓ Pt))) :
    Comp SOpsExt DFIface Γ (dfRecvOutT ℓ Pt) :=
  .bind (.ret (.pair stE (.pair qBE (.pair wE (.pair ci?E (.pair pkE (.pair pq'E (.pair cE rE))))))))
    (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))
      (.ret (.pair (.some (.inl .unit)) (.fst .v0)))
      (.bind (Comp.query (I := DFIface) SMTagDF.dl (.pair (.fst (.snd .v1)) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))
        (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (.fst .v2)))
          (.caseSum .v0 (.ret (.pair (.some (.inl .unit)) (.fst .v4)))
            (.bind (liftStaticC (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq (scBase (.fst (.fst .v4)))
                (.fst (.snd (.snd (.snd .v4)))) (.fst (.snd (.snd (.snd (.snd .v4)))))
                (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.bool true)
                (.fst .v3) (.fst (.snd .v3)) (.snd (.snd (.snd .v3)))
                (.fst (.snd (.snd (.snd (.snd (.snd .v4))))))))
              (.ret (.pair (.fst .v0) (.pair (fwdScAcceptUpdateEExt C K Dh encPt encT decT lam T
                  (.fst (.fst .v5)) (.snd .v0) (.fst (.snd .v5))
                  (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v5)))))))) (.snd (.fst .v5))))))))))

@[expose] def fwdAnswerCExt (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ B32)
    (isDelE : Expr SOpsExt Γ .bool) (ci?E : Expr SOpsExt Γ (.opt .nat)) (pkE : Expr SOpsExt Γ PK)
    (pq'E : Expr SOpsExt Γ B32) (c'E : Expr SOpsExt Γ F8Ct) : Comp SOpsExt DFIface Γ (dfRecvOutT ℓ Pt) :=
  .bind (.ret (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E (.pair pkE (.pair pq'E c'E))))))))
    (.bind (.ite (liftStaticE (fwdInTE C K Dh encPt encT decT lam Lq (scBase (.fst (.fst .v0)))
            (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))))
        (Comp.query (I := DFIface) SMTagDF.dl (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))))
        (Comp.query (I := DFIface) SMTagDF.ij (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))))
      (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (.fst .v1)))
        (.caseSum .v0 (.ret (.pair (.some (.inl .unit)) (.fst .v3)))
          (.bind (liftStaticC (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq (scBase (.fst (.fst .v3)))
              (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))
              (.fst (.snd .v3)) (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd .v3))))
              (.fst .v0) (.fst (.snd .v0))
              (.caseOpt (.snd (.snd .v0)) (.snd (.fst (defaultMcAtomicE (C := C) (K := K) (Dh := Dh)
                (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))) (.snd .v0))
              (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3)))))))))
            (.ret (.pair (.fst .v0) (.pair (fwdScAcceptUpdateEExt C K Dh encPt encT decT lam T
                (.fst (.fst .v4)) (.snd .v0) (.fst (.snd .v4))
                (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4)))))))) (.snd (.fst .v4)))))))))

private theorem instDynComp_fwdResyncCExt (idA idB : IdentityKey) (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ B32)
    (ci?E : Expr SOpsExt Γ (.opt .nat)) (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ B32)
    (cE : Expr SOpsExt Γ F8Ct) (rE : Expr SOpsExt Γ (.opt (kDecOutT ℓ Pt))) :
    iC idA idB (fwdResyncCExt C K Dh encPt encT decT lam qep Lq T stE qBE wE ci?E pkE pq'E cE rE) =
      fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T
        (iE idA idB stE) (iE idA idB qBE) (iE idA idB wE)
        (iE idA idB ci?E) (iE idA idB pkE) (iE idA idB pq'E)
        (iE idA idB cE) (iE idA idB rE) := by
  dsimp only [fwdResyncCExt, fwdResyncC, fwdScAcceptUpdateEExt, fwdScAcceptUpdateE, fwdRejOutE,
    eLet, pGet, pSet, scBase, scKept,
    scSent, scSnaps, scMk, instDynComp]
  rw [instDynComp_liftStaticC]; dsimp only [instDynExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  rw [instDynExpr_keptRecvAtomicEExt]; dsimp only [instDynExpr]

private theorem instDynComp_fwdAnswerCExt (idA idB : IdentityKey) (qep Lq T : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ B32)
    (isDelE : Expr SOpsExt Γ .bool) (ci?E : Expr SOpsExt Γ (.opt .nat)) (pkE : Expr SOpsExt Γ PK)
    (pq'E : Expr SOpsExt Γ B32) (c'E : Expr SOpsExt Γ F8Ct) :
    iC idA idB (fwdAnswerCExt C K Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E) =
      fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T
        (iE idA idB stE) (iE idA idB qBE) (iE idA idB wE)
        (iE idA idB isDelE) (iE idA idB ci?E) (iE idA idB pkE)
        (iE idA idB pq'E) (iE idA idB c'E) := by
  dsimp only [fwdAnswerCExt, fwdAnswerC, fwdScAcceptUpdateEExt, fwdScAcceptUpdateE, fwdRejOutE,
    eLet, pGet, pSet, scBase, scKept,
    scSent, scSnaps, scMk, instDynComp]
  rw [instDynComp_liftStaticC]; dsimp only [instDynExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]
  rw [instDynExpr_liftStaticE, instDynExpr_keptRecvAtomicEExt]; dsimp only [instDynExpr]

@[expose] def fwdEvictCExt (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ B32)
    (isDelE : Expr SOpsExt Γ .bool) (pkE : Expr SOpsExt Γ PK) (pq'E : Expr SOpsExt Γ B32)
    (c'E : Expr SOpsExt Γ F8Ct) : Comp SOpsExt DFIface Γ (dfRecvOutT ℓ Pt) :=
  .bind (.ret (t := dfFwdEvictInT ℓ Pt)
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair pkE (.pair pq'E c'E)))))))
    (.ite (.and (.fst (.snd (.snd (.snd .v0)))) (.not (mSafeInjE (ssMir (scBase (.fst (.fst .v0)))))))
      (.bind (liftStaticC (fwdProbeC C K Dh encPt encT decT lam q
          (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))) (.snd (.fst .v0))))
        (.ret (.pair (.some (.inl .unit)) (.pair (.fst (.fst .v1)) .v0))))
      (fwdAnswerCExt C K Dh encPt encT decT lam qep q (50000 * q) (.fst .v0) (.fst (.snd .v0))
        (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))) .none
        (.fst (.snd (.snd (.snd (.snd .v0))))) (.fst (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))

@[expose] def fwdHookCExt (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ B32)
    (isDelE : Expr SOpsExt Γ .bool) (ci?E : Expr SOpsExt Γ (.opt .nat)) (pkE : Expr SOpsExt Γ PK)
    (pq'E : Expr SOpsExt Γ B32) (honestCE : Expr SOpsExt Γ (.opt F8Ct))
    (c'E : Expr SOpsExt Γ F8Ct) : Comp SOpsExt DFIface Γ (dfRecvOutT ℓ Pt) :=
  let ans {Δ} (x : Expr SOpsExt Δ (dfFwdInT ℓ Pt)) :=
    fwdAnswerCExt C K Dh encPt encT decT lam qep q (50000 * q) (.fst x) (.fst (.snd x))
      (.fst (.snd (.snd x))) (.fst (.snd (.snd (.snd x)))) (.fst (.snd (.snd (.snd (.snd x)))))
      (.fst (.snd (.snd (.snd (.snd (.snd x)))))) (.fst (.snd (.snd (.snd (.snd (.snd (.snd x)))))))
      (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))))
  .bind (.ret (t := dfFwdInT ℓ Pt)
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E (.pair pkE (.pair pq'E (.pair honestCE c'E)))))))))
    (.caseOpt (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))) (ans .v0)
      (.ite (.and (.not (liftStaticE (eqFig8CAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) .v0 (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))))
          (.and (.fst (.snd (.snd (.snd .v1)))) (.not (mSafeInjE (ssMir (scBase (.fst (.fst .v1))))))))
        (.bind (fwdEvalCKSCExt C K Dh encPt encT decT lam q (50000 * q) (25001 * q + 25000) (2 ^ 32)
            (.fst (.fst .v1)) (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) .v0
            (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))
          (.caseOpt .v0
            (.bind (liftStaticC (fwdProbeC C K Dh encPt encT decT lam q (.fst (.snd .v2))
                (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) (.snd (.fst .v2))))
              (.ret (.pair (.some (.inl .unit)) (.pair (.fst (.fst .v3)) .v0))))
            (fwdResyncCExt C K Dh encPt encT decT lam qep q (50000 * q) (.fst .v3) (.fst (.snd .v3))
              (.fst (.snd (.snd .v3))) (.fst (.snd (.snd (.snd (.snd .v3)))))
              (.fst (.snd (.snd (.snd (.snd (.snd .v3)))))) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3))))))) .v2 .v0)))
        (ans .v1)))

private theorem instDynComp_fwdHookCExt (idA idB : IdentityKey) (qep q : ℕ) {Γ : List (Ty ASig)}
    (stE : Expr SOpsExt Γ (dfStepT ℓ Pt)) (qBE : Expr SOpsExt Γ .bool) (wE : Expr SOpsExt Γ B32)
    (isDelE : Expr SOpsExt Γ .bool) (ci?E : Expr SOpsExt Γ (.opt .nat)) (pkE : Expr SOpsExt Γ PK)
    (pq'E : Expr SOpsExt Γ B32) (honestCE : Expr SOpsExt Γ (.opt F8Ct)) (c'E : Expr SOpsExt Γ F8Ct) :
    iC idA idB
      (fwdHookCExt C K Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E honestCE c'E) =
      fwdHookC C K idA idB Dh encPt encT decT lam qep q
        (iE idA idB stE) (iE idA idB qBE) (iE idA idB wE)
        (iE idA idB isDelE) (iE idA idB ci?E) (iE idA idB pkE)
        (iE idA idB pq'E) (iE idA idB honestCE) (iE idA idB c'E) := by
  dsimp only [fwdHookCExt, fwdHookC, fwdEvalCKSCExt, fwdEvalCKSC, fwdOrElseOptE, fwdRejOutE,
    eLet,
    mSafeInjE, pGet, scBase, scKept, scSent, scSnaps, ssMir, instDynComp]
  rw [instDynComp_fwdAnswerCExt, instDynComp_knownSeedDecryptAtomicFastCExt,
    instDynComp_liftStaticC, instDynComp_fwdResyncCExt, instDynComp_fwdAnswerCExt]
  dsimp only [instDynExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  rw [instDynExpr_liftStaticE, instDynExpr_keptEvalAtomicEExt, instDynExpr_sentEvalAtomicEExt]; rfl

@[expose] def fwdRecvNewCExt (qep q : ℕ) : Comp SOpsExt DFIface [dfRecvNewInT ℓ Pt] (dfRecvOutT ℓ Pt) :=
  let stAmb0 : Expr SOpsExt [dfRecvNewInT ℓ Pt] (dfStepT ℓ Pt) :=
    .pair (liftStaticE (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst .v0)) (.fst (.snd .v0)))) (.snd (.fst .v0))
  let stAmb1 : Expr SOpsExt [PtT, dfRecvNewInT ℓ Pt] (dfStepT ℓ Pt) :=
    .pair (liftStaticE (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst .v1)) (.fst (.snd .v1)))) (.snd (.fst .v1))
  let p0 {Δ} (x : Expr SOpsExt Δ (dfRecvNewInT ℓ Pt)) := Expr.fst (.snd (.snd (.snd (.snd x))))
  .ite (liftStaticE (Expr.and (fwdEvictedE C K Dh encPt encT decT lam (.snd (.snd (.snd (.snd (.snd .v0)))))
        (scBase (.fst (.fst .v0))) (.fst (.snd .v0)))
      (fwdSaltEqE C K Dh encPt encT decT lam (.snd (.snd (.snd (.snd (.snd .v0)))))
        (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))))))
    (.ret (.pair (.some (.inl .unit)) (.fst .v0)))
    (.ite (liftStaticE (isZeroPtOptAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))))))
      (.ret (.pair (.some (.inl .unit)) (.fst .v0)))
      (.ite (liftStaticE (fwdNewGuardRejectE C K Dh encPt encT decT lam (scBase (.fst (.fst .v0)))
          (.fst (.snd .v0)) (.fst (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))))
        (.ret (.pair (.some (.inl .unit)) stAmb0))
        (.caseOpt (.fst (.snd (.snd (.snd (p0 .v0))))) (.ret (.pair (.some (.inl .unit)) stAmb0))
          (.ite (liftStaticE (fwdEvictedE C K Dh encPt encT decT lam (.snd (.snd (.snd (.snd (.snd .v1)))))
              (scBase (.fst (.fst .v1))) (.fst (.snd .v1))))
            (fwdEvictCExt C K Dh encPt encT decT lam qep q stAmb1 (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))
              (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd (p0 .v1)))) (.fst (p0 .v1))
              (.pair (.pair (.add (pGet (mEpoch (ssMir (scBase (.fst (.fst .v1))))) (.fst (.snd .v1))) (.nat 1))
                (.some .v0)) (.snd (.snd (.snd (.snd (p0 .v1)))))))
            (fwdHookCExt C K Dh encPt encT decT lam qep q stAmb1 (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))
              (.fst (.snd (.snd (.snd .v1)))) .none (.fst (.snd (.snd (p0 .v1)))) (.fst (p0 .v1))
              (.snd (.snd (.snd (.snd (.snd .v1)))))
              (liftStaticE (fwdMkCE C K Dh encPt encT decT lam (.snd (.snd (.snd (.snd (.snd .v1)))))
                (.add (pGet (mEpoch (ssMir (scBase (.fst (.fst .v1))))) (.fst (.snd .v1))) (.nat 1))
                (.some .v0) (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))))))))))

@[expose] def fwdRecvSameCExt (qep q : ℕ) : Comp SOpsExt DFIface [dfRecvSameInT ℓ Pt] (dfRecvOutT ℓ Pt) :=
  let p0 : Expr SOpsExt [dfRecvSameInT ℓ Pt] _ := .fst (.snd (.snd (.snd (.snd .v0))))
  let ci0 : Expr SOpsExt [dfRecvSameInT ℓ Pt] .nat := .snd (.snd (.snd (.snd (.snd (.snd .v0)))))
  let g0 := getChainDE (pGet (ssChains (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) ci0
  .ite (ghostRejectsE g0 (.fst (.snd p0))) (.ret (.pair (.some (.inl .unit)) (.fst .v0)))
    (fwdHookCExt C K Dh encPt encT decT lam qep q (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
      (.fst (.snd (.snd (.snd .v0)))) (.some ci0) (.fst (.snd (.snd p0))) (.fst p0)
      (.fst (.snd (.snd (.snd (.snd (.snd .v0))))))
      (liftStaticE (let p0s : Expr SOps [dfRecvSameInT ℓ Pt] _ := .fst (.snd (.snd (.snd (.snd .v0))))
        let g0s := getChainDE (pGet (ssChains (scBase (.fst (.fst .v0)))) (.fst (.snd .v0)))
          (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
        fwdMkCE C K Dh encPt encT decT lam (.fst (.snd (.snd (.snd (.snd (.snd .v0))))))
          (.fst (.snd g0s)) (.fst (.snd (.snd (.snd p0s)))) (.snd (.snd (.snd (.snd p0s)))))))

@[expose] def dfRecvHookCExt (qep q : ℕ) : Comp SOpsExt DFIface [dfRecvInT ℓ Pt] (dfRecvOutT ℓ Pt) :=
  .ite (liftStaticE (fwdRefuseE C K Dh encPt encT decT lam q (scBase (.fst (.fst .v0)))
      (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))))
    (.ret (.pair .none (.fst .v0)))
    (.bind (liftStaticC (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) DFIface defaultIdKey defaultIdKey (2 ^ 32)
        (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))))
      (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (.fst .v1)))
        (.caseOpt (liftStaticE (findChainIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (pGet (ssChains (scBase (.fst (.fst .v2)))) (.fst (.snd .v2)))
            (.fst (.snd (.snd .v0)))))
          (.bind (.ret (t := dfRecvNewInT ℓ Pt)
              (.pair (.fst .v2) (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.pair (.snd (.snd (.snd .v2)))
                (.pair .v0 (liftStaticE (fwdHonestCE C K Dh encPt encT decT lam q
                  (scBase (.fst (.fst .v2))) (.fst (.snd .v2)) (.fst (.snd (.snd .v2)))))))))))
            (Comp.renameM (fun ⦃_⦄ v => singletonWk v) (fwdRecvNewCExt C K Dh encPt encT decT lam qep q)))
          (.bind (.ret (t := dfRecvSameInT ℓ Pt)
              (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3))) (.pair (.snd (.snd (.snd .v3)))
                (.pair .v1 (.pair (liftStaticE (fwdHonestCE C K Dh encPt encT decT lam q
                  (scBase (.fst (.fst .v3))) (.fst (.snd .v3)) (.fst (.snd (.snd .v3))))) .v0)))))))
            (Comp.renameM (fun ⦃_⦄ v => singletonWk v) (fwdRecvSameCExt C K Dh encPt encT decT lam qep q))))))

private theorem liftRen_eq_varLift {S0 : Sig} {Γ₁ Γ₂ : List (Ty S0)} {u : Ty S0}
    (f : ∀ {w}, Var Γ₁ w → Var Γ₂ w) :
    (fun ⦃_⦄ (v : Var (u :: Γ₁) _) => Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
      ReductionDsl.liftRen (fun ⦃_⦄ v => f v) := by
  funext _ v; cases v <;> rfl

private theorem renExpr_eq_renameM {S0 : Sig} {O0 : Ops S0} {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O0 Γ₁ t) :
    renExpr f e = Expr.renameM (fun ⦃_⦄ v => f v) e := by
  induction e generalizing Γ₂ <;> simp only [renExpr, Expr.renameM, liftRen_eq_varLift, *]

private theorem renComp_eq_renameM {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec ι}
    {I0 : Iface S0 T} {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O0 I0 Γ₁ t) :
    renComp f c = Comp.renameM (fun ⦃_⦄ v => f v) c := by
  induction c generalizing Γ₂ <;>
    simp only [renComp, Comp.renameM, renExpr_eq_renameM, liftRen_eq_varLift, *]

private theorem instDynComp_dfRecvHookCExt (idA idB : IdentityKey) (qep q : ℕ) :
    iC idA idB (dfRecvHookCExt C K Dh encPt encT decT lam qep q) =
      dfRecvHookC C K idA idB Dh encPt encT decT lam qep q := by
  have hNew : iC idA idB (fwdRecvNewCExt C K Dh encPt encT decT lam qep q) =
      fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q := by
    dsimp only [fwdRecvNewCExt, fwdRecvNewC, fwdEvictCExt, fwdEvictC, fwdRejOutE, mSafeInjE, pGet,
      scBase, ssMir, mEpoch, instDynComp]
    rw [instDynComp_liftStaticC, instDynComp_fwdAnswerCExt, instDynComp_fwdHookCExt]
    dsimp only [instDynExpr]; repeat rw [instDynExpr_liftStaticE]
    rfl
  have hSame : iC idA idB (fwdRecvSameCExt C K Dh encPt encT decT lam qep q) =
      fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q := by
    dsimp only [fwdRecvSameCExt, fwdRecvSameC, fwdRejOutE, ghostRejectsE, getChainDE, pGet, scBase,
      ssChains, instDynComp]
    rw [instDynComp_fwdHookCExt]; dsimp only [instDynExpr]; rw [instDynExpr_liftStaticE]; rfl
  dsimp only [dfRecvHookCExt, dfRecvHookC, fwdRecvDispatchC, fwdNoneOutE, fwdRejOutE, instDynComp]
  rw [renComp_eq_renameM, renComp_eq_renameM, instDynComp_liftStaticC,
    parseRecvAtomicC_id_indep (idA := idA) (idB := idB),
    instDynComp_renameM, hNew, instDynComp_renameM, hSame]
  dsimp only [instDynExpr, scBase]
  rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_liftStaticE, instDynExpr_liftStaticE]; rfl

@[expose] def dfStepHaltedCExt (qep q : ℕ) :
    Comp SOpsExt DFIface [dfHaltedT ℓ Pt, SmQ] (.prod SmR (dfHaltedT ℓ Pt)) :=
  .caseSum (classifySmQEH .v1)
    (dfSendStepHaltedCExt C K Dh encPt encT decT lam qep q .v1 (.fst .v0) (.fst (.snd .v0))
      (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))
    (.caseSum .v0
      (.bind (.ret (liftStaticE (findRevHonestIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) q
          (ssHonest (scBase (.fst (.fst .v2)))) (.fst .v0) (.fst (.snd .v0)))))
        (.bind (.bind (.ret (.pair (.fst .v3) .v1)) (wkTop1CompH (dfRecvHookCExt C K Dh encPt encT decT lam qep q)))
          (.ret (.pair (smRRecvPackEH (.fst .v0)) (.pair (.snd .v0)
            (.ite (.snd (.snd .v2)) (liftStaticE (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh)
              (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q
              (.fst .v2) .v1 (.fst .v0) (.snd .v4))) (.snd .v4)))))))
      (.bind (dfCorrStepCExt C K Dh encPt encT decT lam q (.fst .v2) .v0)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v3))))))

private theorem instDynComp_dfStepHaltedCExt (idA idB : IdentityKey) (qep q : ℕ) :
    iC idA idB (dfStepHaltedCExt C K Dh encPt encT decT lam qep q) =
      dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q := by
  dsimp only [dfStepHaltedCExt, dfStepHaltedC,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr.simDeliverForgeSendCorrSpec,
    classifySmQEH, smRRecvPackEH, wkTop1CompH, instDynComp]
  rw [instDynComp_dfSendStepHaltedCExt, instDynComp_renameM, instDynComp_dfRecvHookCExt, instDynComp_dfCorrStepCExt]
  dsimp only [instDynExpr]; rw [instDynExpr_liftStaticE, instDynExpr_liftStaticE]; rfl

/-- **`dynSimDeliverForgeExt`**: `DynIdOp`-extended tracker-halted `simDeliverForge` reduction. -/
@[expose] def dynSimDeliverForgeExt (qep q : ℕ) :
    CostedReduction SOpsExt DFIface (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool :=
  if ℓ < 10 ^ 6 then
    { σ := dfHaltedT ℓ Pt
      init := liftStaticC (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)
      handle := dfStepHaltedCExt C K Dh encPt encT decT lam (min qep (q + 4)) q
      finish := liftStaticC (simDeliverForgeFinishHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) }
  else liftStaticRed (dummyBoolSessionRed DFIface .unit)

/-- **`dynSimDeliverForge`**: `(idA, idB)`-independent `simDeliverForge` reduction over
`atomicSessionOps` with input `dynInTy .unit = .prod (IdsT ℓ Pt) .unit`. -/
@[expose] def dynSimDeliverForge (qep q : ℕ) :
    CostedReduction SOps DFIface (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
  elimDynRed SL (dynSimDeliverForgeExt C K Dh encPt encT decT lam qep q)

theorem dynSimDeliverForge_inst (idA idB : IdentityKey) (qep q : ℕ) :
    instDynRed SL idA idB (dynSimDeliverForgeExt (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simDeliverForge := by
  rw [v1SessionRedsHaltedClamped_simDeliverForge_eq]
  dsimp only [dynSimDeliverForgeExt,
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted,
    simDeliverForgeRedProgHalted]
  split_ifs
  · dsimp only [instDynRed]; rw [instDynComp_liftStaticC, instDynComp_dfStepHaltedCExt, instDynComp_liftStaticC]
  · simp only [liftStaticRed, dummyBoolSessionRed, instDynRed, instDynComp_liftStaticC]

theorem dynSimDeliverForge_eval (idA idB : IdentityKey) (qep q : ℕ)
    (adv : Unit → OracleComp (unifSpec + CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) Bool) :
    (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q).eval adv ((idA, idB), ()) =
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simDeliverForge.eval adv () := by
  rw [dynSimDeliverForge, elimDynRed_eval, dynSimDeliverForge_inst]

theorem liftRed_dynSimDeliverForge_totalQueries_eq (idA idB : IdentityKey) (qep q : ℕ)
    {ι' : Type} {T' : OracleSpec ι'} (Emb : TEmbed _ T') (tbl : OpQTbl SOps T')
    (stbl : SampQTbl DFIface T')
    (hPure : ∀ p : AtomicPureOp, qFree tbl ((SL).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (wQ : _ → ℕ) (wsQ : _ → ℕ) (qAdv : ℕ) :
    (liftRed DFIface Emb tbl stbl
      (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)).totalQueries wQ wsQ qAdv =
    (liftRed DFIface Emb tbl stbl
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simDeliverForge).totalQueries
        wQ wsQ qAdv := by
  rw [← dynSimDeliverForge_inst (idA := idA) (idB := idB)]
  exact liftRed_elimDynRed_totalQueries_eq SL DFIface Emb tbl stbl hPure idA idB wQ wsQ
    (dynSimDeliverForgeExt C K Dh encPt encT decT lam qep q) qAdv

theorem dynSimDeliverForge_redOps (qep q : ℕ) :
    RedOps (fun o => sessOkOpB o = true)
      (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q) := by
  refine redOps_elimDynRed_of_inst SL (sessOkOpB_mkPure_dynIds C K Dh encPt encT decT lam)
    (fun _ _ h => h.2) defaultIdKey defaultIdKey ?_
  rw [dynSimDeliverForge_inst]
  exact v1SessionRedsHaltedClamped_simDeliverForge_redOps_spqrSplit
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q

end Group5OuterSims

end Computational.Proofs.WordRAM.Session.DynIdsFsSim
