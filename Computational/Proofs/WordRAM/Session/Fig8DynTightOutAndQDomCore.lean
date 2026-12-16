/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs  -- proof-setup: allow-public-import DynFig8TightExtra, sessFig8QPred, and dynFig8* reductions appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import fig8CertAns, ckaCertAns, prngCertAns, admissibleLastLeakGuesses, and healEpoch appear in exported signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.SM.RedCKA
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase
import Computational.Proofs.WordRAM.Session.ChallSimAdapters
import Computational.Proofs.WordRAM.Session.ChallSimHandlers
import Computational.Proofs.WordRAM.Session.ChallSimPosts
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.Fig8RegimeSimPrng
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.KitLiftRe
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.RedFSAuthInst
import Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# Dynamic `Fig8` Tight Output & Query-Domain Proofs for `#40–#46` (`Session/Fig8DynTightOutAndQDomCore`)

Proves `DynFig8TightExtra` for the 7 non-FS Figure 8 dynamic reductions (`#40–#46`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaHdrCtTy ckaIface ckaOps ckaSMCodec ckaSMQ ckaSMR
  ckaSchemeOps ckaSig)
open CryptoGames.CKA.DDH (State)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.PRFPRNG (prngIface prngSMCodec)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (SMSamp SMOp admissibleLastLeakGuesses boolEq challSimProg isSomeE leN mAcceptE
  mAfterCorrE mB mChallContainsE mEpMgmtE mEpoch mIdx mInTransitE mMk mRecordE mSafeChE maxN
  mirrorTy orE otherE pGet pSet partyEnc posEpoch posIdx posTy privRedBProg recPos sendsInE smCodec
  smIface validGuessE)
open CryptoGames.SM.Construction (Header Mode abortedPartiesE bucketAuthCfgEC ckaBucketEsTy
  ckaCommitC ckaEsTy ckaFsRecvC ckaFsSendC ckaHsTy ckaRevealC ckaStartRecvAnsE
  ckaStartRecvBucketAnsE ckaStartRecvC ckaStartRecvUAnsE ckaUEsTy ckaUHsTy ckaVpTy healEpoch
  hooksCKABucketC hooksCKAC hooksCKAUC hooksPRNGC initCKAEStateC redCKAAuthBucketProg redCKAPrivProg
  redCKAPrivUProg redPRNGPrivProg)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cAcceptE cAfterCorrE cAuthOKE cChallContainsE
  cCompDeleteE cCompInsertE cCorrAllowedE cDeleteE cEpMgmtE cGsB cGsChall cGsComp cGsCorrs cGsEpoch
  cGsIdx cGsInitE cGsLeaks cGsMaxAcc cGsMk cGsSetStP cGsSetWin cGsSt cGsTL cGsTrans cGsTy cGsWin
  cInTransitE cLeakE cMustBeCorrectE cRecMsg cRecPos cRecTy cRecordE cSafeChE cSafeInjE cTrivialE
  challEC commitEC corrDoomE corrEC deliverEC esAbort esG esH esMk esSetAbort esSetG esSetH esTy
  implEC injectEC leakDoomE mkPartiesE modeCfgEC optNatLit privOutC realPartyE transmitEC vRecvC
  vRecvStep1C vSendC vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpSetΓ vpTblTy vpTcur vpTcurNat
  vpTy vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (CkaG Fig8G PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp AtomicSymOp B BV128 BV256 CKATag Comp CostedReduction Env Expr
  GameCodec IdKey Iface Ops PRNGTag PlainT PtT SMTag Sig Ty U32 Var anyML atomicFig8Ops
  atomicPureOps atomicSessionOps atomicSig boolToParty ckaStOfV ckaStT ckaTargetIface
  consumeFirstML fig8CtOfV fig8CtT fig8CtV fig8HdrT fig8SmCodec fig8SmIface fig8StOfV fig8StT
  findML foldML fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT iterM lctOfV lctT lctV liftRen lpubOfV
  lpubT lpubV mapML partyToBool prngTargetIface smRrDec smRrT wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomCore

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (
  hooksPRNGBucketAuthC hooksPRNGBucketAuthForgedHdrC hooksPRNGBucketAuthMainC
  initPRNGBucketAuthEStateC isHonestHdrPRNGBucketE lookupPRNGBucketAuthFC pbaHsCache
  pbaHsCorrRoot pbaHsEmptyE pbaHsSetCache pbaHsSetCorrRoot
  postLeakBucketE prngBucketAuthCommitC prngBucketAuthEsTy prngBucketAuthForgedHdrRevealC
  prngBucketAuthFsRecvC prngBucketAuthFsSendC prngBucketAuthHsTy prngBucketAuthMainStartRecvC
  prngBucketAuthRevealC prngBucketAuthStage2RedEsTy
  prngBucketAuthStartRecvC prngBucketAuthStartSendC redPRNGAuthBucketHybridProg resolveCorrRootE
  rootPRNGBucketAuthHybridC)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux
  boolToParty_partyToBool chainGenExpr ckaInitAExpr ckaInitBExpr ckaRecvExpr ckaSendExpr
  defaultEExpr eqEExpr eqMExpr eqPtExpr fig8CtOfV_fig8CtV fsInitRecvExpr fsInitSendExpr fsRecvExpr
  fsSendExpr lPubOfExpr lPubOfExpr_eval lamIExpr lctOfV_lctV lpubOfV_lpubV opPtEncPk opPure
  opPure_eval opSym partyToBool_eq_partyEnc pkLitExpr prngInitExpr prngUpExpr smBlankExpr
  unitsPowExpr)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux dummyRed guardRed mapCtx
  mapTy mapVarAux toVal)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle callAdaptR
  callAdaptR_eval callPureMacroAux compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro ckaPureAuxBundle ckaToFig8Adapters
  compileCkaAtomic compilePrngAtomic compileSmAtomic fSortCKA fSortSM fig8AdaptQ fig8AdaptR
  fig8CkaOpsShallow fig8RedsInst fig8SmOpsShallow fig8SplitIn fig8SrcQT fig8SrcRT prngPureAuxBundle
  smOpMacro smPureAuxBundle smSampMacro smToFig8Adapters toDenSM)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8AdaptQ_eval_sm)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_option_none_len
  encode_option_some_len encode_plain_len encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff wireQDom_mono
  wireQDom_true)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_liftE)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le encode_fsRecvStOfV_len_le encode_fsSendStOfV_len_eq encode_lctOfV_len_eq encode_nat_len_le_of_lt_pow encode_optRecv_list_len_eq encode_opt_pt_len_le fig8SmRTSer_bits_arm2_some_eq)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase (GPost GPostFlip
  envGet_succ envGet_succ_eq_tl envGet_zero envGet_zero_eq_hd envHd_cons envTl_cons
  expr_eval_ite expr_eval_letE ptLen_of_hPtF sub_succ_add_one_eq_sub sub_succ_lt_self)
open Computational.Proofs.WordRAM.Session.ChallSimAdapters (smSrcRed)
open Computational.Proofs.WordRAM.Session.ChallSimHandlers (SmSQ SmSR SmSrcIface)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8ChallSim dynFig8PrivRedB
  dynFig8RedCKAAuth dynFig8RedCKAPriv dynFig8RedCKAPrivU dynFig8RedPRNGAuth dynFig8RedPRNGPriv)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (dynSinglePair_challSim
  dynSinglePair_privRedB)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal adaptRVal ckaCompilePureAuxRed_handle_sessOK ckaCompilePureAuxRed_init_sessOK fig8AdaptQ_eval_eq fig8AdaptR_eval_eq)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (CPS CRR CSMR EsInv vrCostSum
  vrCostSum_step_none vrCostSum_tset_le vrCostSum_tset_succ_zero vrCostSum_zero_none
  vrCostSum_zero_tset0)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (Fig8CkaSig compilePureAuxExpr_hasNoOps
  exprHasNoOps fits_small_of_hw64 liftQFree_of_hasNoOps)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs (DynFig8TightExtra GsuppQDom
  IdFig8TightExtra dynSinglePair_redCKAAuth dynSinglePair_redCKAPriv dynSinglePair_redCKAPrivU
  dynSinglePair_redPRNGAuth dynSinglePair_redPRNGPriv fig8AnsCap_of_match_arm2
  fig8SmRTSer_inl_none_le_ansCap fig8SmRTSer_inr_inl_none_le_ansCap
  fig8SmRTSer_inr_inr_none_le_ansCap fig8TightArm0_of_valFitsW fig8TightArm1_of_valFitsW
  fig8TightArm2_of_valFitsW sessChalQDomWhere sessFig8QPred sessFig8QPred_cr
  wireQDom_anyML wireQDom_cka_uncond wireQDom_consumeFirstML wireQDom_findML wireQDom_mapML
  wireQDom_prng_uncond wireQDom_query wireQDom_sample)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_caseOpt_of_qFree
  liftReC_caseSum_of_qFree liftReC_ite_of_qFree liftReC_query_of_qFree liftReC_ret_of_qFree
  liftReC_sample_bool_of_qFree liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmRTSer
  fig8SmRTSer_bits_arm0 fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (clamped_fig8_cases)
open Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK (liftReC_eq_kitLiftC liftReE_eq_kitLiftE)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (ckaCertAns prngCertAns)
open Computational.Proofs.WordRAM.Session.Fig8RegimeSimPrng (fig8QinOf_valFitsW
  fig8SplitIn_sessOK_prngQC fits_prngBmax_head healEpoch_le_of_admissible opt_tL_le_of_admissible
  prngBmax prngBmax_eq prngCtOK prngHandleOutOK prngHsOK prngMB prngMCap prngMOutCap prngPsOK
  prngRawCap prngRrMsgOK prngRsvCost prngRsvOK prngSsvOK prng_adaptR_match_and_outBound
  q_le_prngBmax redPRNGPriv_coreHandle_sessOK redPRNGPriv_coreInit_sessOK sessOK_withValFitsW)
open Computational.Proofs.WordRAM.Session.Fig8SimResidualInst (fig8CertAns)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8OfQ fig8SmWireBij fig8ToQ
  prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReC_renameM liftReE
  liftReE_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8EqualPubChall fig8QueryFit
  sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (PrimAnsOk)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primAnsOk_cka_opCap
  primAnsOk_prng_opCap sessOpByteCap sessOpByteCap_eq)
open Computational.Proofs.WordRAM.Session.RedFSAuthInst (redFSAuth_regimeA_maxℓ_hW)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst (redFSAuth_regimeA_hW
  redFSAuth_regimeB_hW)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap sessOpAnsCap)

attribute [local irreducible] sessReSampFn

local macro "GPostRe " a:term:arg p:term:arg cm:term:arg post:term:arg : term =>
  `(GPostFlip $cm $a $p $post)

local macro "peel " r:ident n:num : tactic => do
  let e ← `(Lean.Parser.Tactic.elimTarget| $r:ident)
  match n.getNat with
  | 1 => `(tactic| rcases $e with _ | ⟨_, _⟩)
  | 2 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _⟩⟩)
  | 3 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩)
  | 4 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩)
  | 5 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩)
  | 6 => `(tactic| rcases $e with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩)
  | _ => `(tactic| rcases $e with _ | ⟨_, _⟩)

/-! ## §1. Core-Specific `GPost` / `Csmr` Bridges & Tight Arm Helpers -/

section Helpers

private abbrev QBase_ite :=
  @Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase.IdFig8TightExtra.ite

private abbrev CkaSMCodec' (ℓ : ℕ) (Pt : Type) :=
  ckaSMCodec (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev CkaIface' (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  ckaIface (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private abbrev PrngIface' (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  prngIface (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private abbrev CkaOpM (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (O₁ : Ops (Fig8CkaSig ℓ Pt))
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :=
  (o : O₁.Op) → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey]
    (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (O₁.cod o))

private abbrev CkaSampM (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :=
  (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
    (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sTy s))

private abbrev CkaQryM (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :=
  (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
    (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.cod g))

private abbrev ReAns (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) :=
  AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))

private abbrev ckaGenBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {O₁ : Ops (Fig8CkaSig ℓ Pt)} {ιW : Type} {W : OracleSpec ιW} {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (opMacro : CkaOpM ℓ Pt O₁ C Dh encPt encT lam) (sampMacro : CkaSampM ℓ Pt I₁ C Dh encPt encT lam I)
    (queryMacro : CkaQryM ℓ Pt I₁ C Dh encPt encT lam I) :
    PureAuxBundle (Fig8CkaSig ℓ Pt) (atomicSig ℓ Pt) O₁
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) (.prod IdKey IdKey) :=
  ⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩

section CompilePureAuxRedCka

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {O₁ : Ops (Fig8CkaSig ℓ Pt)} {ιW : Type} {W : OracleSpec ιW} {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

private theorem GPost.compilePureAuxRed_init_cka (idOf : Party → IdentityKey)
    (opMacro : CkaOpM ℓ Pt O₁ C Dh encPt encT lam) (sampMacro : CkaSampM ℓ Pt I₁ C Dh encPt encT lam I)
    (queryMacro : CkaQryM ℓ Pt I₁ C Dh encPt encT lam I)
    (R : CostedReduction O₁ I₁ (Fig8G Pt ℓ) (CkaSMCodec' ℓ Pt) .unit .unit .bool .bool)
    {Qc : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote → Prop}
    (hcore : GPostRe A (fun _ => True) (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (I := I) opMacro sampMacro queryMacro) R.init))
      (fun _ (y : Unit × (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote) => Qc y.2)) :
    let MB := ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (I := I) opMacro sampMacro queryMacro
    let R₀ := compilePureAuxRed MB (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    GPostRe A (fun _ => True) (liftReC C K Dh encPt encT decT lam I hw0 R₀.init)
      (fun _ (v : (Ty.unit.prod R₀.σ).denote) => Qc v.2.1) := by
  intro MB R₀; dsimp only [R₀, MB, compilePureAuxRed, ckaGenBundle, ckaToFig8Adapters, Comp.wkTop2]
  refine GPost.liftReC_bind GPost.trivial (GPost.liftReC_bind GPost.trivial
    (GPost.liftReC_bind GPost.trivial (GPost.liftReC_bind
      (Qa := fun _ (y : (Ty.unit.prod (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ)).denote) => Qc y.2)
      ?_ (GPost.liftReC_ret_qFree rfl fun ρ' h => by peel ρ' 3; exact h.2))))
  rw [liftReC_renameM C K Dh encPt encT decT lam I hw0 _ (compilePureAuxComp MB R.init)]
  exact GPost.renameM _ (fun ρ' => .cons (envHd ρ') (.cons (envHd (envTl ρ')) .nil))
    (fun ρ' _ v => by peel ρ' 4; rcases v with _ | (_ | v) <;> first | rfl | nomatch v)
    hcore (fun _ _ => trivial) (fun _ _ _ h => h)

private theorem GPost.compilePureAuxRed_handle_cka (idOf : Party → IdentityKey)
    (opMacro : CkaOpM ℓ Pt O₁ C Dh encPt encT lam) (sampMacro : CkaSampM ℓ Pt I₁ C Dh encPt encT lam I)
    (queryMacro : CkaQryM ℓ Pt I₁ C Dh encPt encT lam I)
    (R : CostedReduction O₁ I₁ (Fig8G Pt ℓ) (CkaSMCodec' ℓ Pt) .unit .unit .bool .bool)
    {Pst : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote → Prop}
    (qenc : ((fig8SmCodec ℓ Pt).Q).denote)
    {Qc : (fig8SrcRT ℓ Pt).denote → (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote → Prop}
    {Qout : (((fig8SmCodec ℓ Pt).R).prod
      ((compilePureAuxRed (ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (I := I) opMacro sampMacro queryMacro)
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)).denote → Prop}
    (hcore : GPostRe A (fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQVal qenc)
      (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp (ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (I := I) opMacro sampMacro queryMacro) R.handle))
      (fun _ (y : ((fig8SrcRT ℓ Pt).prod (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ)).denote) => Qc y.1 y.2))
    (hpost : ∀ r s' aux, Qc r s' → Qout (adaptRVal r qenc, (s', aux))) :
    let MB := ckaGenBundle (O₁ := O₁) (W := W) (I₁ := I₁) (I := I) opMacro sampMacro queryMacro
    let R₀ := compilePureAuxRed MB (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    GPostRe A (fun ρ : Env [R₀.σ, (fig8SmCodec ℓ Pt).Q] => Pst (envHd ρ).1 ∧ envHd (envTl ρ) = qenc)
      (liftReC C K Dh encPt encT decT lam I hw0 R₀.handle) (fun _ v => Qout v) := by
  intro MB R₀; dsimp only [R₀, MB, compilePureAuxRed, ckaGenBundle, ckaToFig8Adapters, Comp.wkTop3] at Qout hpost ⊢
  refine GPost.liftReC_bind GPost.trivial
    (GPost.liftReC_bind (Qa := fun _ q1 => q1 = adaptQVal qenc)
      (GPost.liftReC_ret_qFree rfl fun ρ' hp' => by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨qv, _⟩⟩⟩; have hqv : qv = qenc := hp'.1.2
        change (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons qv .nil) = adaptQVal qenc
        rw [hqv]; exact fig8AdaptQ_eval_eq C Dh encPt encT lam qenc)
      (GPost.liftReC_bind
        (GPost.liftReC_ret_qFree (e := .fst (.var (.succ (.succ .zero)))) rfl
          (Post := fun (ρ'' : Env [_, _, .prod (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey), _]) s0 =>
            s0 = (envHd (envTl (envTl ρ''))).1)
          fun ρ'' _ => by peel ρ'' 3; rfl)
        (GPost.liftReC_bind
          (Qa := fun _ (y : ((fig8SrcRT ℓ Pt).prod (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ)).denote) => Qc y.1 y.2)
          ?_ (GPost.liftReC_ret_qFree rfl fun ρ4 h => ?_))))
  · rw [liftReC_renameM C K Dh encPt encT decT lam I hw0 _ (compilePureAuxComp MB R.handle)]
    exact GPost.renameM _ (fun ρ3 => .cons (envHd ρ3) (.cons (envHd (envTl ρ3)) (.cons (envHd (envTl (envTl ρ3))) .nil)))
      (fun ρ3 _ v => by peel ρ3 5; rcases v with _ | (_ | (_ | v)) <;> first | rfl | nomatch v)
      hcore (fun ρ3 h => by peel ρ3 5; rcases h with ⟨⟨⟨⟨hpst, _⟩, _⟩, hq1⟩, hs0⟩; exact ⟨hs0 ▸ hpst, hq1⟩) (fun _ _ _ h => h)
  · rcases ρ4 with _ | ⟨⟨r, s'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨aux, _ | ⟨_, _ | ⟨qv, _ | _⟩⟩⟩⟩⟩⟩
    rcases h with ⟨⟨⟨⟨⟨_, hqv⟩, _⟩, _⟩, _⟩, hqc⟩; have hqv' : qv = qenc := hqv
    dsimp only [Expr.eval, envGet_zero, envGet_succ]; rw [callAdaptR_eval, hqv', fig8AdaptR_eval_eq]; exact hpost r s' aux hqc

end CompilePureAuxRedCka

private theorem fig8SmRTSer_arm1_rejected_le_ansCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (w q n : ℕ) (t : (Fig8G Pt ℓ).Domain) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inl ()))))).length ≤
      fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8SmRTSer_bits_arm1]
  have hrej : (BitCodec.encode (Option.map (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
      fun (pv, m) => (lpubOfV pv, m)) (some (.inl ())))).length = 2 := rfl
  have := Fig8DynTightOutAndQDomDefs.fig8AnsCap_ge_pow25 ℓ q n (fig8OfQ ℓ Pt t).1; rw [hrej]; omega

private theorem fig8SmRTSer_arm1_mask_le_opt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w t' i' : ℕ) (c : Bool)
    (m : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × (PlainT (ℓ := ℓ) (Pt := Pt)).denote)) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr (t', i', if c then none else m)))))).length ≤
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr (t', i', m)))))).length := by
  cases c; · exact le_rfl
  · simp only [↓reduceIte]; cases m with
    | none => exact le_rfl
    | some mp =>
        rw [fig8SmRTSer_bits_arm1, fig8SmRTSer_bits_arm1]
        change (true :: true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ [false]))).length ≤
          (true :: true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ (true :: BitCodec.encode (lpubOfV mp.1, mp.2))))).length
        simp only [List.length_cons, List.length_append, List.length_nil]; omega

private theorem fig8TightArm2_of_vrCostSum_50k {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {t : (Fig8G Pt ℓ).Domain} {st : CPS ℓ Pt}
    (hm : Fig8RMatch t (.inr (.inr (some st))))
    (hvf : ValFitsW w (aEnc ℓ Pt) (.prod .bool (.prod (.base .bv256) (.prod (.opt (fsSendStT (ℓ := ℓ) (Pt := Pt)))
        (.prod (.tbl (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt)))) (.prod (ckaStT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt (.base .pt)) .nat)))))) st)
    (htc : st.2.2.2.2.2.2 ≤ q)
    (hsk : vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) st.2.2.2.2.2.2 st.2.2.2.1 ≤ (q + 2) * 50000) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr (some st)))).length ≤ fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rw [fig8AnsCap_of_match_arm2 hm]
  change Bool × BitVec 256 × Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
    (ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) × (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ at st
  rcases st with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩; dsimp only [ValFitsW] at hvf
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have htcFit : Fits w tc := hvf.2.2.2.2.2.2
  have htcBits := encode_nat_len_le_of_lt_pow (lt_of_lt_of_le htcFit hpow)
  have hvsLen : (BitCodec.encode (vs?.map fsSendStOfV)).length ≤ 645 := by
    cases vs? with
    | none => rw [Option.map_none, encode_option_none_len]; omega
    | some ss =>
        rcases ss with ⟨ck, idx⟩
        have := encode_nat_len_le_of_lt_pow (m := idx) (lt_of_lt_of_le hvf.2.2.1.2 hpow)
        rw [Option.map_some, encode_option_some_len, encode_fsSendStOfV_len_eq]; omega
  have hvrLen : (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map (Option.map fsRecvStOfV))).length ≤
      1 + 647 * (tc + 1) + 645 * vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) tc vrTbl := by
    rw [encode_optRecv_list_len_eq]
    have haux : ∀ ks : List ℕ, (∀ j ∈ ks, j ≤ tc) →
        (((ks.map vrTbl).map (Option.map fsRecvStOfV)).map fun o => 1 + (BitCodec.encode o).length).sum ≤
          647 * ks.length + 645 * (ks.map fun e => match vrTbl e with | none => 0 | some r => r.2.2.length).sum := by
      intro ks hks; induction ks with
      | nil => simp
      | cons j tl ih =>
          have htl := ih fun x hx => hks x (List.mem_cons_of_mem _ hx)
          have hjVf : ValFitsW w (aEnc ℓ Pt) (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) (vrTbl j) :=
            hvf.2.2.2.1 j (lt_of_le_of_lt (hks j List.mem_cons_self) htcFit)
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          cases hget : vrTbl j with
          | none => simp only [Option.map_none]; rw [encode_option_none_len]; omega
          | some rs =>
              rcases rs with ⟨rck, ri, sk⟩; rw [hget] at hjVf
              have := encode_fsRecvStOfV_len_le (ℓ := ℓ) (Pt := Pt) rck ri sk
                (lt_of_lt_of_le hjVf.2.1 hpow) (fun e he => lt_of_lt_of_le (hjVf.2.2.2 e he).1 hpow)
              simp only [Option.map_some]; rw [encode_option_some_len]; omega
    have h := haux (List.range (tc + 1)) fun j hj => by rw [List.mem_range] at hj; omega
    have hvceq : ((List.range (tc + 1)).map fun e => match vrTbl e with | none => 0 | some r => r.2.2.length).sum =
        vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) tc vrTbl := by
      unfold vrCostSum; congr 1; refine List.map_congr_left fun e _ => ?_; cases vrTbl e <;> rfl
    rw [List.length_range, hvceq] at h; omega
  have hcka := (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by norm_num : _ ≤ 513)
  have hcur := encode_opt_pt_len_le hPt cur?
  rw [fig8SmRTSer_bits_arm2_some_eq]; dsimp only at htc hsk
  have h1 := Nat.mul_le_mul_left 647 (Nat.add_le_add_right htc 1); have h2 := Nat.mul_le_mul_left 645 hsk
  have h28 : (2 ^ 28 : ℕ) = 268435456 := rfl; omega

private theorem fig8Tight_of_csmr_gen {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (t : (Fig8G Pt ℓ).Domain) (r : CSMR ℓ Pt)
    (hTr : ∀ hc, r = .inl (.inl (.inl (.inl (some hc)))) → hc.2.2.1.1.length ≤ sessOpByteCap ℓ)
    (hCh : ∀ hc, r = .inl (.inl (.inl (.inr (some hc)))) → hc.2.2.1.1.length ≤ sessOpByteCap ℓ)
    (hDl : ∀ rr ep idx mo m', r = .inl (.inl (.inr (some rr))) → rr = .inr (ep, idx, mo) → mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8)
    (hIj : ∀ rr ep idx mo m', r = .inl (.inr (some rr)) → rr = .inr (ep, idx, mo) → mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8)
    (hCr : ∀ st, r = .inr (some st) → st.2.2.2.2.2.2 ≤ q ∧ vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) st.2.2.2.2.2.2 st.2.2.2.1 ≤ (q + 2) * 50000)
    (hm : Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)))
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))).length ≤ fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 := by
  rcases t with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;> dsimp only [fig8SmCodec, adaptRVal] at hm hvf ⊢
  · rcases r with (((((_ | hc) | _) | _) | _) | _); rotate_left 1
    · exact fig8TightArm0_of_valFitsW hw192 hPt hm hvf (hTr hc rfl)
    all_goals exact fig8SmRTSer_inl_none_le_ansCap w q n _
  · rcases r with ((((_ | (_ | hc)) | _) | _) | _); rotate_left 2
    · exact fig8TightArm0_of_valFitsW hw192 hPt hm hvf (hCh hc rfl)
    all_goals exact fig8SmRTSer_inl_none_le_ansCap w q n _
  · rcases r with (((_ | (_ | rr)) | _) | _); rotate_left 2
    · exact fig8TightArm1_of_valFitsW hw192 hm hvf fun ep idx mo m' hrr hmo => hDl rr ep idx mo m' rfl hrr hmo
    all_goals exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
  · rcases r with ((_ | (_ | rr)) | _); rotate_left 2
    · exact fig8TightArm1_of_valFitsW hw192 hm hvf fun ep idx mo m' hrr hmo => hIj rr ep idx mo m' rfl hrr hmo
    all_goals exact fig8SmRTSer_inr_inl_none_le_ansCap w q n _
  · rcases r with (_ | (_ | st)); rotate_left 2
    · have hst := hCr st rfl; exact fig8TightArm2_of_vrCostSum_50k hw192 hPt hm hvf hst.1 hst.2
    all_goals exact fig8SmRTSer_inr_inr_none_le_ansCap w q n _

private theorem fig8Tight_of_prngHandleOutOK {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (t : (Fig8G Pt ℓ).Domain) (r : CSMR ℓ Pt)
    (hOut : prngHandleOutOK q n r) (hm : Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)))
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))).length ≤ fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 :=
  fig8Tight_of_csmr_gen hw192 hPt t r (fun hc h => (hOut.1 hc h).2.2) (fun hc h => (hOut.2.1 hc h).2.2)
    (fun rr ep idx mo m' h hrr hmo => ((hOut.2.2.1 rr ep idx mo h hrr).2.2 m' hmo).2)
    (fun rr ep idx mo m' h hrr hmo => ((hOut.2.2.2.1 rr ep idx mo h hrr).2.2 m' hmo).2)
    (fun st h => let hps := hOut.2.2.2.2 st h; ⟨hps.1, hps.2.2⟩) hm hvf

end Helpers
attribute [local irreducible] GsuppQDom WireQDom gsupp

/-! ## §2. Leaf `#46`: `dynRedPRNGPriv_tightExtra` -/

private abbrev PrngShallowRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (PrngIface' ℓ Pt) (Fig8G Pt ℓ) (CkaSMCodec' ℓ Pt) .unit .unit .bool .bool

section Leaf46PrngPriv

private theorem active_redPRNGPriv_idTightExtra {ℓ w n qep q qep' i : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {tL : Option ℕ} (hqep' : qep' ≤ q + 5) (hi : i < qep' + 1) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam) (fun _ => True) 1024 (fun _ => True)
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redPRNGPriv tL i) := by
  have hw0 := pos_of_ramWordWindow hWin; let mo : Mode := ⟨false, tL, i⟩
  let R : PrngShallowRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q) := redPRNGPrivProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL i
  let M := prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)
  let R₀ := compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
  have hB := fits_prngBmax_head hWin hW; have hB_eq := prngBmax_eq q; have hq_le_B := q_le_prngBmax q; have hmfj : maxForwardJumps = 25000 := rfl
  have hi_le : i ≤ qep' + 2 := by omega
  have htL_lt := opt_tL_le_of_admissible (by decide) htL
  have htL_le : ∀ l, tL = some l → l ≤ qep' + 2 := fun l hl => by have := htL_lt l hl; omega
  have htH_le : healEpoch tL ≤ i + 3 := healEpoch_le_of_admissible htL
  have htStarFit : Fits w mo.tStar := lt_of_le_of_lt (show i ≤ prngBmax q + 2 * maxForwardJumps + 100 by omega) hB
  have htHFit : Fits w mo.tH := lt_of_le_of_lt (show healEpoch tL ≤ prngBmax q + 2 * maxForwardJumps + 100 by omega) hB
  have hRedEq : (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redPRNGPriv tL i =
      guardRed (ℓ < 10 ^ 6) R₀ .unit (.inl .none) (.bool false) := rfl
  rw [hRedEq]
  refine IdFig8TightExtra.guardRed (ℓ < 10 ^ 6) false fun _ => ?_
  let EsP (k : ℕ) (es : (mapTy (fSortCKA ℓ Pt) R.σ).denote) : Prop :=
    EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK 0 maxForwardJumps qep' k (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) es
  let Reach : ℕ → R₀.σ.denote → Prop := fun m s => EsP (q - m) s.1 ∧ s.2 = (idOf .A, idOf .B)
  refine ⟨⟨Reach, wireQDom_prng_uncond hw0 hPt _ _, ?_, ?_, fun _ _ _ _ _ _ => wireQDom_prng_uncond hw0 hPt _ _⟩⟩
  · intro v hv; rw [liftReC_eq_kitLiftC] at hv
    have hInit := ckaCompilePureAuxRed_init_sessOK (W := PrngG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := hw0) idOf M.opMacro M.sampMacro M.queryMacro R (Pin := fun _ => True)
      (Qc := fun y => EsP 0 y.2) (Qout := fun y => EsP 0 y.2.1 ∧ y.2.2 = (idOf .A, idOf .B))
      (by rw [← liftReE_eq_kitLiftE]; exact fig8SplitIn_sessOK_prngQC hWin hLaw C K Dh encPt encT decT idOf lam)
      (redPRNGPriv_coreInit_sessOK hWin hLaw hPt C K idOf Dh encPt encT decT lam htStarFit htHFit) (fun _ hs => ⟨hs, rfl⟩)
    dsimp only [Reach]; rw [Nat.sub_self]; exact hInit.post (.cons () .nil) trivial ⟨trivial, trivial⟩ v hv
  · intro k hk t ht_qin _ s hs_vf hsR
    refine ⟨wireQDom_prng_uncond hw0 hPt _ _, fun v hv hv_vf _ _ => ?_⟩; rw [liftReC_eq_kitLiftC] at hv
    have hAd := ckaCompilePureAuxRed_handle_sessOK (W := PrngG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := prngTargetIface ℓ Pt) (hw0 := hw0) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun es => EsP (q - (k + 1)) es) (q := (fig8SmCodec ℓ Pt).qenc t)
      (Qc := fun _ y => EsP (q - k) y.2 ∧ prngHandleOutOK q n y.1 ∧ ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) y.1)
      (Qout := fun v => (EsP (q - k) v.2.1 ∧ v.2.2 = (idOf .A, idOf .B)) ∧
        (∃ r : CSMR ℓ Pt, v.1 = adaptRVal r ((fig8SmCodec ℓ Pt).qenc t) ∧ prngHandleOutOK q n r ∧ Fig8RMatch t v.1))
      (redPRNGPriv_coreHandle_sessOK hWin hℓ hW hLaw hPt C K idOf Dh encPt encT decT lam hqep' hi_le htL_le htStarFit htHFit hk t ht_qin)
      (fun _ r _ _ ⟨hes', hOut, hValR⟩ => let ⟨hmR, _⟩ := prng_adaptR_match_and_outBound hWin.2 hPt t r hOut hValR; ⟨⟨hes', rfl⟩, ⟨r, rfl, hOut, hmR⟩⟩)
    obtain ⟨hReach', r, hrEq, hOut, hmR⟩ := hAd.post (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ⟨hsR.1, hsR.2, rfl⟩ ⟨hs_vf, fig8QinOf_valFitsW hWin hℓ hW t ht_qin, trivial⟩ v hv
    have hv1_vf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R v.1 := hv_vf.1
    rw [hrEq] at hv1_vf hmR ⊢; exact ⟨hReach', fig8Tight_of_prngHandleOutOK hWin.2 hPt t r hOut hmR hv1_vf⟩

theorem dynRedPRNGPriv_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam)
      (sessFig8QPred ℓ n) 1024 (fun _ => True)
      (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) := by
  have hPt := ptLen_of_hPtF hPtF
  refine (Fig8DynTightOutAndQDomDefs.DynSinglePair.to_dynFig8TightExtra
    (dynSinglePair_redPRNGPriv C K idA idB Dh encPt encT decT lam qep q tL i) ?_).mono_in
    fun _ _ => trivial
  exact clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun F => IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam)
      (fun _ => True) 1024 (fun _ => True) (F.redPRNGPriv tL i))
    (fun hlo => active_redPRNGPriv_idTightExtra hWin hℓ hW hLaw hPt
      C K (idsOf idA idB) Dh encPt encT decT lam (by omega) hi htL)
    (fun _ => by
      dsimp only [clampFig8CostedReds]
      exact QBase_ite (i < q + 4 + 1 + 1)
        (fun hc => active_redPRNGPriv_idTightExtra hWin hℓ hW hLaw hPt
          C K (idsOf idA idB) Dh encPt encT decT lam (by omega) hc htL)
        (fun _ => IdFig8TightExtra.of_dummyFig8SmRed hWin C K Dh encPt encT decT lam
          (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam)
          (fun _ => True) 1024 (fun _ => True)))

end Leaf46PrngPriv

/-! ## §3. Leaves `#40` (`dynChallSim_tightExtra`) & `#41` (`dynPrivRedB_tightExtra`) -/

section Leaves40And41ChallSim

private theorem encode_msg_eq_of_eq_pub {ℓ : ℕ} {m₁ m₂ : LibsignalMsgPublicPart × Plain ℓ}
    (hpub : m₁.1 = m₂.1) : (BitCodec.encode m₁).length = (BitCodec.encode m₂).length := by
  rcases m₁ with ⟨p₁, pl₁⟩; rcases m₂ with ⟨p₂, pl₂⟩; dsimp only at hpub; subst hpub
  rw [encode_prod_len, encode_prod_len, encode_plain_len, encode_plain_len]

private theorem encode_fig8_tr_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (p : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256)) :
    (BitCodec.encode (α := (Fig8G Pt ℓ).Domain) (.inl (.inl (.inl (.inl (p, m, r)))))).length =
      4 + (BitCodec.encode p).length + (BitCodec.encode m).length + (BitCodec.encode r).length := by
  change (false :: false :: false :: false :: (BitCodec.encode p ++ (BitCodec.encode m ++ BitCodec.encode r))).length = _
  simp only [List.length_cons, List.length_append]; omega

private theorem encode_fig8_ch_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (p : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r : Option (BitVec 256)) :
    (BitCodec.encode (α := (Fig8G Pt ℓ).Domain) (.inl (.inl (.inl (.inr (p, m₀, m₁, r)))))).length =
      4 + (BitCodec.encode p).length + (BitCodec.encode m₀).length +
        (BitCodec.encode m₁).length + (BitCodec.encode r).length := by
  change (false :: false :: false :: true ::
    (BitCodec.encode p ++ (BitCodec.encode m₀ ++ (BitCodec.encode m₁ ++ BitCodec.encode r)))).length = _
  simp only [List.length_cons, List.length_append]; omega

private theorem bool_and_true {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem liftQFree_pair {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ea : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a}
    {eb : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ b}
    (ha : LiftQFree (W := W) C K Dh encPt encT decT lam ea)
    (hb : LiftQFree (W := W) C K Dh encPt encT decT lam eb) :
    LiftQFree (W := W) C K Dh encPt encT decT lam (.pair ea eb) := bool_and_true ha hb

private theorem liftQFree_letE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ea : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a}
    {eb : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) b}
    (ha : LiftQFree (W := W) C K Dh encPt encT decT lam ea)
    (hb : LiftQFree (W := W) C K Dh encPt encT decT lam eb) :
    LiftQFree (W := W) C K Dh encPt encT decT lam (.letE ea eb) := bool_and_true ha hb

private abbrev smQTagToSMTag {ℓ : ℕ} {Pt : Type} : (SmSrcIface ℓ Pt).Tag → SMTag
  | .tr => .tr | .ch => .ch | .dl => .dl | .ij => .ij | .cr => .cr

private abbrev smDomToFig8 {ℓ : ℕ} {Pt : Type} [SampleableType Pt] :
    (g : (SmSrcIface ℓ Pt).Tag) →
    (mapTy (fSortSM ℓ Pt) ((SmSrcIface ℓ Pt).dom g)).denote →
    ((fig8SmIface ℓ Pt).dom (smQTagToSMTag g)).denote
  | .tr, x | .ch, x | .dl, x | .ij, x | .cr, x => x

private abbrev fig8CodToSm {ℓ : ℕ} {Pt : Type} [SampleableType Pt] :
    (g : (SmSrcIface ℓ Pt).Tag) →
    ((fig8SmIface ℓ Pt).cod (smQTagToSMTag g)).denote →
    (mapTy (fSortSM ℓ Pt) ((SmSrcIface ℓ Pt).cod g)).denote
  | .tr, y | .ch, y | .dl, y | .ij, y | .cr, y => y

section SmGsupp

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}

local notation "SmM" => smPureAuxBundle ℓ Pt C Dh encPt encT lam
local notation "SmW" => fig8SmWireBij ℓ Pt
local syntax:max "SmQF " term:arg : term
local macro_rules | `(SmQF $e) => `(LiftQFree (W := Fig8G Pt ℓ) C K Dh encPt encT decT lam (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) $e))
local syntax:max "SmEv " term:arg term:arg : term
local macro_rules | `(SmEv $e $r) => `(Expr.eval (compilePureAuxExpr (smPureAuxBundle ℓ Pt C Dh encPt encT lam) $e) $r)
local syntax:max "SqVal " term:arg : term
local macro_rules | `(SqVal $t) => `(toVal (fSortSM ℓ Pt) (toDenSM ℓ Pt) (SmSQ ℓ Pt) (GameCodec.qenc (smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)) $t))
local syntax:max "SmQDom " term:arg term:arg term:arg : term
local macro_rules | `(SmQDom $p $c $q) => `(GsuppQDom (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) (fig8CertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q) (sessChalQDomWhere (fig8SmWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n)) $p (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 $c) $q)
open AutoSessFig8FsDynQDomBase.GsuppQDom renaming
  liftReC_bind → smBind, liftReC_ret_qFree → smRet, liftReC_caseOpt_qFree → smOpt,
  liftReC_caseSum_qFree → smSum, liftReC_ite_qFree → smIte, liftReE_trivial → smTriv

omit [BitCodec Pt] [Inhabited Pt] in
private theorem liftQFree_sm_of_hasNoOps {Γ : List (Ty _)} {t : Ty _}
    (e : Expr (fig8SmOpsShallow ℓ Pt) Γ t) (h : exprHasNoOps e = true) : SmQF e :=
  liftQFree_of_hasNoOps C K Dh encPt encT decT lam _ (compilePureAuxExpr_hasNoOps SmM e h)

private theorem smQueryMacro_gsuppQDom (g : (SmSrcIface ℓ Pt).Tag) {Γ : List (Ty _)}
    (e : Expr (fig8SmOpsShallow ℓ Pt) Γ ((SmSrcIface ℓ Pt).dom g)) (hqFree : SmQF e)
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Post : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → (mapTy (fSortSM ℓ Pt) ((SmSrcIface ℓ Pt).cod g)).denote → Prop}
    (hq : ∀ ρ, P ρ → let x := smDomToFig8 g (SmEv e ρ)
      (BitCodec.encode (fig8ToQ ℓ Pt (smQTagToSMTag g) x)).length ≤ sessQueryMaxF8 ℓ n ∧ sessFig8QPred ℓ n (fig8ToQ ℓ Pt (smQTagToSMTag g) x))
    (ha : ∀ ρ y, P ρ → fig8CertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q
        (Sum.inr (Sum.inr (smQTagToSMTag g)) : (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)).Tag)
        (smDomToFig8 g (SmEv e ρ)) y → Post ρ (fig8CodToSm g y)) :
    SmQDom P (compilePureAuxComp SmM (.query g e)) Post := by
  dsimp only [compilePureAuxComp]
  refine smBind SmW (Qa := fun ρ xv => xv = SmEv e ρ) (smRet SmW hqFree fun _ _ => rfl) ?_
  cases g with
  | tr => exact AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_query_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Ans := fig8CertAns C K Dh encPt encT decT lam w n q) (P := fun ρ' => P (envTl ρ') ∧ envHd ρ' = SmEv e (envTl ρ')) SmW .tr (.var .zero) rfl (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' ⊢; rcases hp' with ⟨hp, rfl⟩; exact hq ρ hp) (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' hy ⊢; rcases hp' with ⟨hp, rfl⟩; exact ha ρ y hp hy)
  | ch => exact AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_query_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Ans := fig8CertAns C K Dh encPt encT decT lam w n q) (P := fun ρ' => P (envTl ρ') ∧ envHd ρ' = SmEv e (envTl ρ')) SmW .ch (.var .zero) rfl (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' ⊢; rcases hp' with ⟨hp, rfl⟩; exact hq ρ hp) (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' hy ⊢; rcases hp' with ⟨hp, rfl⟩; exact ha ρ y hp hy)
  | dl => exact AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_query_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Ans := fig8CertAns C K Dh encPt encT decT lam w n q) (P := fun ρ' => P (envTl ρ') ∧ envHd ρ' = SmEv e (envTl ρ')) SmW .dl (.var .zero) rfl (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' ⊢; rcases hp' with ⟨hp, rfl⟩; exact hq ρ hp) (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' hy ⊢; rcases hp' with ⟨hp, rfl⟩; exact ha ρ y hp hy)
  | ij => exact AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_query_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Ans := fig8CertAns C K Dh encPt encT decT lam w n q) (P := fun ρ' => P (envTl ρ') ∧ envHd ρ' = SmEv e (envTl ρ')) SmW .ij (.var .zero) rfl (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' ⊢; rcases hp' with ⟨hp, rfl⟩; exact hq ρ hp) (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' hy ⊢; rcases hp' with ⟨hp, rfl⟩; exact ha ρ y hp hy)
  | cr => exact AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_query_qFree (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Ans := fig8CertAns C K Dh encPt encT decT lam w n q) (P := fun ρ' => P (envTl ρ') ∧ envHd ρ' = SmEv e (envTl ρ')) SmW .cr (.var .zero) rfl (fun ρ' hp' => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' ⊢; rcases hp' with ⟨hp, rfl⟩; exact hq ρ hp) (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; dsimp only [Expr.eval, envGet_zero, envHd_cons, envTl_cons] at hp' hy ⊢; rcases hp' with ⟨hp, rfl⟩; exact ha ρ y hp hy)

private theorem smSendC_gsuppQDom (realEpoch : Option ℕ) {Γ : List (Ty _)}
    {pE : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool} {epE : Expr (fig8SmOpsShallow ℓ Pt) Γ .nat}
    {mbE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.base .msg)} {rE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.opt (.base .coins))}
    (hpF : SmQF pE) (hepF : SmQF epE) (hmbF : SmQF mbE) (hrF : SmQF rE)
    (p₀ : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256)) (hPubEq : m₀.1 = m₁.1)
    (hChFit : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain) (.inl (.inl (.inl (.inr (p₀, m₀, m₁, r₀)))))).length ≤ sessSendMaxF8 ℓ)
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hVals : ∀ ρ, P ρ → SmEv pE ρ = partyEnc p₀ ∧ lpubOfV (SmEv mbE ρ).1 = m₀.1 ∧ SmEv rE ρ = r₀) :
    SmQDom P (compilePureAuxComp SmM (CryptoGames.SM.simSendC realEpoch pE epE mbE rE))
      (fun _ cOpt => (BitCodec.encode (Option.map fig8CtOfV cOpt)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
  let blankMbE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.base .msg) := Expr.op (O := fig8SmOpsShallow ℓ Pt) SMOp.blank mbE
  have hBlankQF : SmQF blankMbE := bool_and_true hmbF rfl
  have hSendLeQ : sessSendMaxF8 ℓ ≤ sessQueryMaxF8 ℓ n := by dsimp only [sessSendMaxF8, sessQueryMaxF8]; omega
  have hTrArm : ∀ (mE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.base .msg)) (hmQF : SmQF mE)
      (P' : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop)
      (hP' : ∀ ρ, P' ρ → SmEv pE ρ = partyEnc p₀ ∧ lpubOfV (SmEv mE ρ).1 = m₀.1 ∧ SmEv rE ρ = r₀),
      SmQDom P' (compilePureAuxComp SmM (.query (I := SmSrcIface ℓ Pt) .tr (.pair pE (.pair mE rE))))
        (fun _ cOpt => (BitCodec.encode (Option.map fig8CtOfV cOpt)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) := fun mE hmQF P' hP' =>
    smQueryMacro_gsuppQDom .tr (.pair pE (.pair mE rE)) (liftQFree_pair hpF (liftQFree_pair hmQF hrF))
      (fun ρ hp => by
        obtain ⟨hpv, hmv, hrv⟩ := hP' ρ hp; dsimp only [smDomToFig8, smQTagToSMTag, compilePureAuxExpr, Expr.eval]; rw [hpv, hrv]
        rcases hme : SmEv mE ρ with ⟨pv, m⟩; rw [hme] at hmv; simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool]
        have hlen := encode_msg_eq_of_eq_pub (m₁ := (lpubOfV pv, m)) hmv
        have h1 : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain) (.inl (.inl (.inl (.inl (p₀, (lpubOfV pv, m), r₀)))))).length ≤ sessSendMaxF8 ℓ := by
          rw [encode_fig8_tr_len]; rw [encode_fig8_ch_len] at hChFit; omega
        exact ⟨h1.trans hSendLeQ, h1, trivial, trivial⟩) (fun _ _ _ hy => hy.1)
  cases realEpoch with
  | none => exact hTrArm mbE hmbF P hVals
  | some i =>
      dsimp only [CryptoGames.SM.simSendC]
      refine smIte SmW (bool_and_true hepF rfl) ?_ ?_
      · refine smQueryMacro_gsuppQDom .ch (.pair pE (.pair blankMbE (.pair mbE rE)))
          (liftQFree_pair hpF (liftQFree_pair hBlankQF (liftQFree_pair hmbF hrF))) (fun ρ ⟨hp, _⟩ => ?_) (fun _ _ _ hy => hy.1)
        obtain ⟨hpv, hmbv, hrv⟩ := hVals ρ hp; dsimp only [smDomToFig8, smQTagToSMTag, compilePureAuxExpr, Expr.eval]; rw [hpv, hrv]
        rcases h0 : SmEv blankMbE ρ with ⟨pv0, m0⟩; rcases h1 : SmEv mbE ρ with ⟨pv1, m1⟩
        have h0eq : (lpubOfV pv0, m0).1 = m₀.1 := by have hb : (SmEv blankMbE ρ).1 = (SmEv mbE ρ).1 := rfl; rw [h0, h1] at hb; dsimp only at hb; rw [hb, ← hmbv, h1]
        rw [h1] at hmbv; simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool]
        have hl0 := encode_msg_eq_of_eq_pub h0eq; have hl1 := encode_msg_eq_of_eq_pub (m₁ := (lpubOfV pv1, m1)) (hmbv.trans hPubEq)
        have hfit : (BitCodec.encode (α := (Fig8G Pt ℓ).Domain) (.inl (.inl (.inl (.inr (p₀, (lpubOfV pv0, m0), (lpubOfV pv1, m1), r₀)))))).length ≤ sessSendMaxF8 ℓ := by
          rw [encode_fig8_ch_len]; rw [encode_fig8_ch_len] at hChFit; omega
        exact ⟨hfit.trans hSendLeQ, hfit, h0eq.trans hmbv.symm, trivial⟩
      · refine hTrArm (.ite (.lt epE (.nat i)) blankMbE mbE)
          (by dsimp only [compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hepF hBlankQF hmbF ⊢; rw [hepF, hBlankQF, hmbF]; rfl) _ fun ρ ⟨hp, _⟩ => ?_
        obtain ⟨hpv, hmbv, hrv⟩ := hVals ρ hp
        exact ⟨hpv, by change lpubOfV (if decide (SmEv epE ρ < i) = true then SmEv blankMbE ρ else SmEv mbE ρ).1 = m₀.1; split_ifs <;> exact hmbv, hrv⟩

private theorem simDlIj_gsuppQDom (isIj : Bool) (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t)
    {Γ : List (Ty _)} (sE : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (argE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.prod .bool (.base .ct))) (hsQF : SmQF sE) (hargQF : SmQF argE)
    {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hArg : ∀ ρ, P ρ → ∃ x0, SqVal t = (if isIj then .inl (.inr x0) else .inl (.inl (.inr x0))) ∧ SmEv argE ρ = x0) :
    SmQDom P (compilePureAuxComp SmM (if isIj then (CryptoGames.SM.simInjectC q sE argE : Comp _ (SmSrcIface ℓ Pt) _ _)
        else (CryptoGames.SM.simDeliverC q sE argE : Comp _ (SmSrcIface ℓ Pt) _ _)))
      (fun _ (res : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote × (mapTy (fSortSM ℓ Pt) mirrorTy).denote) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl res.1))).length ≤ fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  cases isIj
  · rcases t with (((⟨_, _, (_ | _)⟩ | ⟨_, _, _, (_ | _)⟩) | ⟨p₀, c₀⟩) | ⟨_, _⟩) | _ <;>
      try (refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_; obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [SmSQ, smCodec, toVal, toDenSM] at hsq; cases hsq; done)
    dsimp only [Bool.false_eq_true, ↓reduceIte, CryptoGames.SM.simDeliverC, compilePureAuxComp]
    refine smBind SmW (Qa := fun _ (pair : (mapTy (fSortSM ℓ Pt) mirrorTy).denote × _) => ∃ x0, SqVal (.inl (.inl (.inr (p₀, c₀)))) = .inl (.inl (.inr x0)) ∧ pair.2 = x0)
      (smRet SmW (liftQFree_pair hsQF hargQF) hArg)
      (smBind SmW (Qa := fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y))).length ≤ fig8AnsCap ℓ q n .dl)
        (smQueryMacro_gsuppQDom .dl (.snd (.var .zero)) rfl (fun ρ'' hp'' => by
          obtain ⟨_, hsq, hpair⟩ := hp''.2; dsimp only [smCodec, toVal, toDenSM] at hsq; injection hsq with hsq; injection hsq with hsq; injection hsq with hsq
          have hqEq : SmEv (.snd (.var .zero)) ρ'' = (partyEnc p₀, fig8CtV c₀) := by peel ρ'' 1; exact hpair.trans hsq.symm
          dsimp only [smDomToFig8, smQTagToSMTag]; rw [hqEq]; simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool, fig8CtOfV_fig8CtV]; exact ⟨htPred.1, htPred⟩)
          (fun _ y _ hy => by dsimp only [fig8CodToSm, smQTagToSMTag] at y hy ⊢; erw [fig8SmRTSer_bits_arm1]; exact hy.1))
        (smOpt SmW rfl (Qa := fun _ rr => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤ fig8AnsCap ℓ q n .dl)
          (fun ρ3 rr hp3 hrr => by peel ρ3 1; change _ = some rr at hrr; subst hrr; exact hp3.2)
          (smRet SmW rfl fun _ _ => fig8SmRTSer_inr_inl_none_le_ansCap w q n _)
          (smSum SmW rfl (Qa := fun _ _ => True) (Qb := fun _ tim => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr tim))))).length ≤ fig8AnsCap ℓ q n .dl)
            (fun _ _ _ _ => trivial) (fun ρ4 tim hp4 htim => by peel ρ4 1; change _ = Sum.inr tim at htim; subst htim; exact hp4.2)
            (smRet SmW rfl fun _ _ => fig8SmRTSer_arm1_rejected_le_ansCap w q n _)
            (AutoSessFig8FsDynQDomBase.GsuppQDom.liftReC_caseOpt_any_triv SmW _
              (smRet SmW rfl fun ρ5 hp5 => by peel ρ5 1; exact hp5.2)
              (smRet SmW (liftQFree_sm_of_hasNoOps _ rfl) fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _ | ⟨⟨t', i', m⟩, _⟩⟩; exact (fig8SmRTSer_arm1_mask_le_opt w t' i' _ m).trans hp6.2)))))
  · rcases t with (((⟨_, _, (_ | _)⟩ | ⟨_, _, _, (_ | _)⟩) | ⟨_, _⟩) | ⟨p₀, c₀⟩) | _ <;>
      try (refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_; obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [SmSQ, smCodec, toVal, toDenSM] at hsq; cases hsq; done)
    dsimp only [↓reduceIte, CryptoGames.SM.simInjectC, compilePureAuxComp]
    refine smBind SmW (Qa := fun _ (pair : (mapTy (fSortSM ℓ Pt) mirrorTy).denote × _) => ∃ x0, SqVal (.inl (.inr (p₀, c₀))) = .inl (.inr x0) ∧ pair.2 = x0)
      (smRet SmW (liftQFree_pair hsQF hargQF) hArg)
      (smBind SmW (Qa := fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl y))).length ≤ fig8AnsCap ℓ q n .ij)
        (smQueryMacro_gsuppQDom .ij (.snd (.var .zero)) rfl (fun ρ'' hp'' => by
          obtain ⟨_, hsq, hpair⟩ := hp''.2; dsimp only [smCodec, toVal, toDenSM] at hsq; injection hsq with hsq; injection hsq with hsq
          have hqEq : SmEv (.snd (.var .zero)) ρ'' = (partyEnc p₀, fig8CtV c₀) := by peel ρ'' 1; exact hpair.trans hsq.symm
          dsimp only [smDomToFig8, smQTagToSMTag]; rw [hqEq]; simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool, fig8CtOfV_fig8CtV]; exact ⟨htPred.1, htPred⟩)
          (fun _ y _ hy => by dsimp only [fig8CodToSm, smQTagToSMTag] at y hy ⊢; erw [fig8SmRTSer_bits_arm1]; exact hy.1))
        (smOpt SmW rfl (Qa := fun _ rr => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some rr)))).length ≤ fig8AnsCap ℓ q n .ij)
          (fun ρ3 rr hp3 hrr => by peel ρ3 1; change _ = some rr at hrr; subst hrr; exact hp3.2)
          (smRet SmW rfl fun _ _ => fig8SmRTSer_inr_inl_none_le_ansCap w q n _)
          (smSum SmW rfl (Qa := fun _ _ => True) (Qb := fun _ tim => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inr tim))))).length ≤ fig8AnsCap ℓ q n .ij)
            (fun _ _ _ _ => trivial) (fun ρ4 tim hp4 htim => by peel ρ4 1; change _ = Sum.inr tim at htim; subst htim; exact hp4.2)
            (smRet SmW rfl fun _ _ => fig8SmRTSer_arm1_rejected_le_ansCap w q n _)
            (smRet SmW (liftQFree_sm_of_hasNoOps _ rfl) fun ρ5 hp5 => by peel ρ5 1; exact hp5.2))))

private theorem simCorrC_gsuppQDom (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t)
    {Γ : List (Ty _)} (sE : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy) (pE : Expr (fig8SmOpsShallow ℓ Pt) Γ .bool)
    (hsQF : SmQF sE) (hpQF : SmQF pE) {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hArg : ∀ ρ, P ρ → ∃ p1, SqVal t = .inr p1 ∧ SmEv pE ρ = p1) :
    SmQDom P (compilePureAuxComp SmM (CryptoGames.SM.simCorrC q sE pE : Comp _ (SmSrcIface ℓ Pt) _ _))
      (fun _ (res : Option (fig8StT (ℓ := ℓ) (Pt := Pt)).denote × (mapTy (fSortSM ℓ Pt) mirrorTy).denote) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr res.1))).length ≤ fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  rcases t with (((⟨_, _, (_ | _)⟩ | ⟨_, _, _, (_ | _)⟩) | ⟨_, _⟩) | ⟨_, _⟩) | p₀ <;>
    try (refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_; obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [SmSQ, smCodec, toVal, toDenSM] at hsq; cases hsq; done)
  dsimp only [CryptoGames.SM.simCorrC, compilePureAuxComp]
  refine smBind SmW (Qa := fun _ (pair : (mapTy (fSortSM ℓ Pt) mirrorTy).denote × _) => ∃ p1, SqVal (.inr p₀) = .inr p1 ∧ pair.2 = p1)
    (smRet SmW (liftQFree_pair hsQF hpQF) hArg)
    (smBind SmW (Qa := fun _ y => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr y))).length ≤ fig8AnsCap ℓ q n .cr)
      (smQueryMacro_gsuppQDom .cr (.snd (.var .zero)) rfl (fun ρ'' hp'' => by
        obtain ⟨_, hsq, hpair⟩ := hp''.2; dsimp only [smCodec, toVal, toDenSM] at hsq; injection hsq with hsq
        have hqEq : SmEv (.snd (.var .zero)) ρ'' = partyEnc p₀ := by peel ρ'' 1; exact hpair.trans hsq.symm
        dsimp only [smDomToFig8, smQTagToSMTag]; rw [hqEq]; simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool]; exact ⟨htPred.1, htPred⟩)
        (fun _ y _ hy => by dsimp only [fig8CodToSm, smQTagToSMTag] at y hy ⊢; erw [fig8SmRTSer_bits_arm2]; exact hy.1))
      (smIte SmW (liftQFree_sm_of_hasNoOps _ rfl) (smRet SmW (liftQFree_sm_of_hasNoOps _ rfl) fun ρ3 hp3 => by peel ρ3 1; exact hp3.1.2)
        (smRet SmW rfl fun ρ3 hp3 => by peel ρ3 1; exact hp3.1.2)))

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem smCodec_toVal_tr (p₀ : Party) (m₀ : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256)) :
    SqVal (.inl (.inl (.inl (.inl (p₀, m₀, r₀))))) = .inl (.inl (.inl (.inl (partyEnc p₀, (ReductionDsl.lpubV m₀.1, m₀.2), r₀)))) := by cases r₀ <;> rfl

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem smCodec_toVal_ch (p₀ : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256)) :
    SqVal (.inl (.inl (.inl (.inr (p₀, m₀, m₁, r₀))))) = .inl (.inl (.inl (.inr (partyEnc p₀, (ReductionDsl.lpubV m₀.1, m₀.2), (ReductionDsl.lpubV m₁.1, m₁.2), r₀)))) := by cases r₀ <;> rfl

private theorem simTransmitC_gsuppQDom {qep' : ℕ} (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t)
    {Γ : List (Ty _)} (sE : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (qE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.prod .bool (.prod (.base .msg) (.opt (.base .coins)))))
    (hsQF : SmQF sE) (hqQF : SmQF qE) {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hArg : ∀ ρ, P ρ → ∃ x0, SqVal t = .inl (.inl (.inl (.inl x0))) ∧ SmEv qE ρ = x0) :
    SmQDom P (compilePureAuxComp SmM (CryptoGames.SM.simTransmitC (2 + 1) qep' sE qE : Comp _ (SmSrcIface ℓ Pt) _ _))
      (fun _ (res : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote × (mapTy (fSortSM ℓ Pt) mirrorTy).denote) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl res.1)).length ≤ fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  let sqVal : (mapTy (fSortSM ℓ Pt) (SmSQ ℓ Pt)).denote := SqVal t
  rcases t with (((⟨p₀, m₀, r₀⟩ | _) | _) | _) | _
  · dsimp only [CryptoGames.SM.simTransmitC, compilePureAuxComp]
    refine smBind SmW (Qa := fun _ (pair : (mapTy (fSortSM ℓ Pt) mirrorTy).denote × _) => ∃ x0, sqVal = .inl (.inl (.inl (.inl x0))) ∧ pair.2 = x0)
      (smRet SmW (liftQFree_pair hsQF hqQF) hArg)
      (smBind SmW (Qa := fun _ y => (BitCodec.encode (Option.map fig8CtOfV y)).length ≤ fig8AnsCap ℓ q n .tr)
        (smQueryMacro_gsuppQDom (Post := fun _ y => (BitCodec.encode (Option.map fig8CtOfV y)).length ≤ fig8AnsCap ℓ q n .tr)
          .tr (.snd (.var .zero)) rfl (fun ρ'' hp'' => by
            obtain ⟨_, hsq, hpair⟩ := hp''.2; change SqVal (.inl (.inl (.inl (.inl (p₀, m₀, r₀))))) = _ at hsq; rw [smCodec_toVal_tr] at hsq
            have hsq' := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj hsq)))
            have hqEq : SmEv (.snd (.var .zero)) ρ'' = (partyEnc p₀, (ReductionDsl.lpubV m₀.1, m₀.2), r₀) := by peel ρ'' 1; exact hpair.trans hsq'.symm
            dsimp only [smDomToFig8, smQTagToSMTag]; rw [hqEq]; simp only [fig8ToQ, ← partyToBool_eq_partyEnc, boolToParty_partyToBool, lpubOfV_lpubV]
            exact ⟨htPred.1.trans (by dsimp only [sessSendMaxF8, sessQueryMaxF8]; omega), htPred⟩)
          (fun _ y _ hy => by dsimp only [fig8CodToSm, smQTagToSMTag] at y hy ⊢; exact hy.1))
        (smOpt SmW rfl (Qa := fun _ c => (BitCodec.encode (some (fig8CtOfV c))).length ≤ fig8AnsCap ℓ q n .tr)
          (fun ρ'' c hp'' hc => by peel ρ'' 1; change _ = some c at hc; subst hc; exact hp''.2)
          (smRet SmW rfl fun _ _ => fig8SmRTSer_inl_none_le_ansCap w q n _)
          (smOpt SmW (liftQFree_sm_of_hasNoOps _ rfl) (fun _ _ _ _ => trivial)
            (smRet SmW rfl fun ρ3 hp3 => by peel ρ3 1; change ((fig8SmRTSer w).bits (.inl (some _))).length ≤ _; rw [fig8SmRTSer_bits_arm0]; exact hp3.1.2)
            (smRet SmW (liftQFree_sm_of_hasNoOps _ rfl) fun ρ4 hp4 => by peel ρ4 2; change ((fig8SmRTSer w).bits (.inl (some _))).length ≤ _; rw [fig8SmRTSer_bits_arm0]; exact hp4.1.2))))
  all_goals exact AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => by obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [SmSQ, smCodec, toVal, toDenSM] at hsq; cases hsq

private theorem simChallC_gsuppQDom {qep' : ℕ} (realEpoch : Option ℕ) (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t)
    {Γ : List (Ty _)} (sE : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
    (qE : Expr (fig8SmOpsShallow ℓ Pt) Γ (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins))))))
    (hsQF : SmQF sE) (hqQF : SmQF qE) {P : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hArg : ∀ ρ, P ρ → ∃ x0, SqVal t = .inl (.inl (.inl (.inr x0))) ∧ SmEv qE ρ = x0) :
    SmQDom P (compilePureAuxComp SmM (CryptoGames.SM.simChallC (2 + 1) qep' realEpoch sE qE : Comp _ (SmSrcIface ℓ Pt) _ _))
      (fun _ (res : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote × (mapTy (fSortSM ℓ Pt) mirrorTy).denote) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl res.1)).length ≤ fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  rcases t with (((⟨_, _, (_ | _)⟩ | ⟨p₀, m₀, m₁, r₀⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;>
    try (refine AutoSessFig8FsDynQDomBase.GsuppQDom.of_false fun ρ hp => ?_; obtain ⟨_, hsq, _⟩ := hArg ρ hp; dsimp only [SmSQ, smCodec, toVal, toDenSM] at hsq; cases hsq; done)
  dsimp only [CryptoGames.SM.simChallC, compilePureAuxComp]
  refine smBind SmW (Qa := fun _ (pair : (mapTy (fSortSM ℓ Pt) mirrorTy).denote × _) => ∃ x0, SqVal (.inl (.inl (.inl (.inr (p₀, m₀, m₁, r₀))))) = .inl (.inl (.inl (.inr x0))) ∧ pair.2 = x0)
    (smRet SmW (liftQFree_pair hsQF hqQF) hArg)
    (smOpt SmW (liftQFree_sm_of_hasNoOps _ rfl) (fun _ _ _ _ => trivial) (smRet SmW rfl fun _ _ => fig8SmRTSer_inl_none_le_ansCap w q n _)
      (smIte SmW (liftQFree_sm_of_hasNoOps _ rfl) (smRet SmW rfl fun _ _ => fig8SmRTSer_inl_none_le_ansCap w q n _)
        (smBind SmW (Qa := fun _ cOpt => (BitCodec.encode (Option.map fig8CtOfV cOpt)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
          (smSendC_gsuppQDom (pE := Expr.v1.snd.fst) (epE := pGet (mEpoch Expr.v0) Expr.v1.snd.fst)
            (mbE := (mB Expr.v1.fst).ite Expr.v1.snd.snd.snd.fst Expr.v1.snd.snd.fst) (rE := Expr.v1.snd.snd.snd.snd)
            realEpoch rfl (liftQFree_sm_of_hasNoOps _ rfl) (liftQFree_sm_of_hasNoOps _ rfl) rfl
            p₀ m₀ m₁ r₀ htPred.2.1 htPred.1 fun ρ''' hp''' => by
              rcases ρ''' with _ | ⟨_, _ | ⟨⟨_, qv⟩, _⟩⟩; obtain ⟨_, hsq, hpair⟩ := hp'''.1.1.2
              rw [smCodec_toVal_ch] at hsq; injection hsq with hsq; injection hsq with hsq; injection hsq with hsq; injection hsq with hsq
              have hqv : qv = (partyEnc p₀, (ReductionDsl.lpubV m₀.1, m₀.2), (ReductionDsl.lpubV m₁.1, m₁.2), r₀) := hpair.trans hsq.symm
              subst hqv; refine ⟨rfl, ?_, rfl⟩
              dsimp only [Expr.v0, Expr.v1, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ]
              split_ifs <;> simp only [lpubOfV_lpubV]
              exact htPred.2.1.symm)
          (smOpt SmW rfl (Qa := fun _ c => (BitCodec.encode (some (fig8CtOfV c))).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
            (fun ρ4 c hp4 hc => by peel ρ4 1; change _ = some c at hc; subst hc; exact hp4.2)
            (smRet SmW rfl fun _ _ => fig8SmRTSer_inl_none_le_ansCap w q n _)
            (smRet SmW (liftQFree_sm_of_hasNoOps _ rfl) fun ρ5 hp5 => by
              peel ρ5 1; change ((fig8SmRTSer w).bits (.inl (some _))).length ≤ _; rw [fig8SmRTSer_bits_arm0]; exact hp5.2)))))

private theorem simHandleC_gsuppQDom {qep' : ℕ} (realEpoch : Option ℕ) (t : (Fig8G Pt ℓ).Domain) (htPred : sessFig8QPred ℓ n t) :
    SmQDom (fun ρc : Env (mapCtx (fSortSM ℓ Pt) (.prod IdKey IdKey) [mirrorTy, SmSQ ℓ Pt]) => envHd (envTl ρc) = SqVal t)
      (compilePureAuxComp SmM (CryptoGames.SM.simHandleC q (2 + 1) qep' realEpoch))
      (fun _ (y : (mapTy (fSortSM ℓ Pt) (SmSR ℓ Pt)).denote × (mapTy (fSortSM ℓ Pt) mirrorTy).denote) =>
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons y.1 (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))).length ≤
          fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
  dsimp only [CryptoGames.SM.simHandleC, compilePureAuxComp]
  refine smSum SmW rfl (Qa := fun _ x => SqVal t = .inl x) (Qb := fun _ p => SqVal t = .inr p)
    (fun ρc _ hp hx => by peel ρc 2; exact hp.symm.trans hx) (fun ρc _ hp hx => by peel ρc 2; exact hp.symm.trans hx) ?_ ?_
  · refine smSum SmW rfl (Qa := fun _ x => SqVal t = .inl (.inl x)) (Qb := fun _ qIj => SqVal t = .inl (.inr qIj))
      (fun ρ' _ hp hx => by peel ρ' 1; exact hp.2.trans (congrArg Sum.inl hx)) (fun ρ' _ hp hx => by peel ρ' 1; exact hp.2.trans (congrArg Sum.inl hx)) ?_ ?_
    · refine smSum SmW rfl (Qa := fun _ x => SqVal t = .inl (.inl (.inl x))) (Qb := fun _ qDl => SqVal t = .inl (.inl (.inr qDl)))
        (fun ρ' _ hp hx => by peel ρ' 1; exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl z)) hx))
        (fun ρ' _ hp hx => by peel ρ' 1; exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl z)) hx)) ?_ ?_
      · refine smSum SmW rfl (Qa := fun _ qTr => SqVal t = .inl (.inl (.inl (.inl qTr)))) (Qb := fun _ qCh => SqVal t = .inl (.inl (.inl (.inr qCh))))
          (fun ρ' _ hp hx => by peel ρ' 1; exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl (Sum.inl z))) hx))
          (fun ρ' _ hp hx => by peel ρ' 1; exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl (Sum.inl z))) hx)) ?_ ?_
        · exact smBind SmW (simTransmitC_gsuppQDom (qep' := qep') t htPred Expr.v4 Expr.v0 rfl rfl fun ρ hp => by peel ρ 1; exact ⟨_, hp.2, rfl⟩)
            (smRet SmW (liftQFree_sm_of_hasNoOps _ rfl) fun ρ'' hp'' => by peel ρ'' 1; rw [fig8AdaptR_eval_eq]; have h := hp''.1.2; rcases t with (((_ | _) | _) | _) | _ <;> first | exact hp''.2 | (dsimp only [smCodec, toVal] at h; nomatch h))
        · exact smBind SmW (simChallC_gsuppQDom (qep' := qep') realEpoch t htPred Expr.v4 Expr.v0 rfl rfl fun ρ hp => by peel ρ 1; exact ⟨_, hp.2, rfl⟩)
            (smRet SmW (liftQFree_sm_of_hasNoOps _ rfl) fun ρ'' hp'' => by peel ρ'' 1; rw [fig8AdaptR_eval_eq]; have h := hp''.1.2; rcases t with (((_ | _) | _) | _) | _ <;> first | exact hp''.2 | (dsimp only [smCodec, toVal] at h; nomatch h))
      · exact smBind SmW (simDlIj_gsuppQDom false t htPred Expr.v3 Expr.v0 rfl rfl fun ρ hp => by peel ρ 1; exact ⟨_, hp.2, rfl⟩)
          (smRet SmW (liftQFree_sm_of_hasNoOps _ rfl) fun ρ'' hp'' => by peel ρ'' 1; rw [fig8AdaptR_eval_eq]; have h := hp''.1.2; rcases t with (((_ | _) | _) | _) | _ <;> first | exact hp''.2 | (dsimp only [smCodec, toVal] at h; nomatch h))
    · exact smBind SmW (simDlIj_gsuppQDom true t htPred Expr.v2 Expr.v0 rfl rfl fun ρ hp => by peel ρ 1; exact ⟨_, hp.2, rfl⟩)
        (smRet SmW (liftQFree_sm_of_hasNoOps _ rfl) fun ρ'' hp'' => by peel ρ'' 1; rw [fig8AdaptR_eval_eq]; have h := hp''.1.2; rcases t with (((_ | _) | _) | _) | _ <;> first | exact hp''.2 | (dsimp only [smCodec, toVal] at h; nomatch h))
  · exact smBind SmW (simCorrC_gsuppQDom t htPred Expr.v1 Expr.v0 rfl rfl fun ρ hp => by peel ρ 1; exact ⟨_, hp.2, rfl⟩)
      (smRet SmW (liftQFree_sm_of_hasNoOps _ rfl) fun ρ'' hp'' => by peel ρ'' 1; rw [fig8AdaptR_eval_eq]; have h := hp''.1.2; rcases t with (((_ | _) | _) | _) | _ <;> first | exact hp''.2 | (dsimp only [smCodec, toVal] at h; nomatch h))

private def smCoreSrcRed (qep' : ℕ) (realEpoch : Option ℕ) :
    CostedReduction (fig8SmOpsShallow ℓ Pt) (SmSrcIface ℓ Pt)
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)) .unit .unit .bool .bool where
  σ := mirrorTy; init := CryptoGames.SM.simInitC; handle := CryptoGames.SM.simHandleC q (2 + 1) qep' realEpoch
  finish := match realEpoch with | none => .ret (.var (.succ .zero)) | some _ => .ret (boolEq (mB (.var .zero)) (.var (.succ .zero)))

set_option maxHeartbeats 400000 in
omit hw0 in
private theorem smSrcRed_idTightExtra {qep' : ℕ} (hWin : RAMWordWindow w) (idOf : Party → IdentityKey) (realEpoch : Option ℕ) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      SmW (fig8CertAns C K Dh encPt encT decT lam w n q) (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n)
      (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam (smSrcRed ℓ Pt q qep' realEpoch)) := by
  let hw0' := pos_of_ramWordWindow hWin
  have hREq : smSrcRed ℓ Pt q qep' realEpoch = smCoreSrcRed (q := q) (Pt := Pt) (ℓ := ℓ) qep' realEpoch := by cases realEpoch <;> rfl
  rw [hREq]; let R := smCoreSrcRed (q := q) (Pt := Pt) (ℓ := ℓ) qep' realEpoch
  let R₀ := compilePureAuxRed SmM (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
  have hGeq : compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R = guardRed (ℓ < 10 ^ 6) R₀ .unit (.inl .none) (.bool false) := rfl
  rw [hGeq]; refine IdFig8TightExtra.guardRed (ℓ < 10 ^ 6) false fun _ => ?_
  have hInitGQ : GsuppQDom (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0'))
      (fig8CertAns C K Dh encPt encT decT lam w n q) (sessChalQDomWhere SmW (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n)) (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0' R₀.init) (fun _ _ => True) := by
    dsimp only [R₀, compilePureAuxRed, smToFig8Adapters, Comp.wkTop2]
    refine smBind SmW (smTriv SmW _) (smBind SmW (smTriv SmW _) (smBind SmW (smTriv SmW _) (smBind SmW (Qa := fun _ _ => True) ?_ (smTriv SmW _))))
    rw [liftReC_renameM C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0' _ (compilePureAuxComp SmM R.init)]
    refine GsuppQDom.renameM (P := fun _ => True) (Post := fun _ _ => True) _
      (fun ρ' => .cons (envHd ρ') (.cons (envHd (envTl ρ')) .nil)) (fun ρ' _ v => by peel ρ' 2; rcases v with _ | (_ | v) <;> first | rfl | nomatch v)
      ?_ (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    dsimp only [R, smCoreSrcRed, CryptoGames.SM.simInitC, compilePureAuxComp]
    refine smBind SmW (Qa := fun _ _ => True) (smBind SmW (Qa := fun _ _ => True) (smTriv SmW _) ?_) (smTriv SmW _)
    rw [show callMacroAux (SmM).fSort (.prod IdKey IdKey) [.unit] ((SmM).sampMacro .bit) = Comp.sample (I := withAtomicSmp (fig8SmIface ℓ Pt)) ReductionDsl.UniformSamplerTag.bool .unit from rfl,
      liftReC_sample_bool_of_qFree C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0' .unit rfl]
    exact GsuppQDom.sample (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0')) ReductionDsl.UniformSamplerTag.bool _ fun _ _ _ _ => trivial
  have hFinGQ : GsuppQDom (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0'))
      (fig8CertAns C K Dh encPt encT decT lam w n q) (sessChalQDomWhere SmW (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n)) (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0' R₀.finish) (fun _ _ => True) := by
    dsimp only [R₀, compilePureAuxRed, smToFig8Adapters, Comp.wkTop3]
    refine smBind SmW (smTriv SmW _) (smBind SmW (smTriv SmW _) (smBind SmW (smTriv SmW _) (smBind SmW (Qa := fun _ _ => True) ?_ (smTriv SmW _))))
    rw [liftReC_renameM C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0' _ (compilePureAuxComp SmM R.finish)]
    refine GsuppQDom.renameM (P := fun _ => True) (Post := fun _ _ => True) _
      (fun ρ' => .cons (envHd ρ') (.cons (envHd (envTl ρ')) (.cons (envHd (envTl (envTl ρ'))) .nil)))
      (fun ρ' _ v => by peel ρ' 3; rcases v with _ | (_ | (_ | v)) <;> first | rfl | nomatch v)
      ?_ (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    cases realEpoch <;> exact smTriv SmW _
  refine ⟨⟨fun _ _ => True, (AutoSessFig8FsDynQDomBase.GsuppQDom.run hInitGQ (.cons () .nil) trivial).1, fun _ _ => trivial,
    ?_, fun _ _ s _ _ b => (AutoSessFig8FsDynQDomBase.GsuppQDom.run hFinGQ (.cons s (.cons b .nil)) trivial).1⟩⟩
  intro _ _ t _ htPred s _ _
  have hHdl : GsuppQDom (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0'))
      (fig8CertAns C K Dh encPt encT decT lam w n q) (sessChalQDomWhere SmW (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n))
      (fun ρ : Env [R₀.σ, (fig8SmCodec ℓ Pt).Q] => envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc t) (liftReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0' R₀.handle)
      (fun _ v => ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1) := by
    dsimp only [R₀, compilePureAuxRed, smToFig8Adapters, Comp.wkTop3]
    refine smBind SmW (smTriv SmW _) (smBind SmW (Qa := fun _ q1 => q1 = SqVal t)
      (smRet SmW rfl fun ρ' hp' => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨qv, _⟩⟩⟩; have hqv : qv = (fig8SmCodec ℓ Pt).qenc t := hp'.1; change (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons qv .nil) = _; rw [hqv]; exact fig8AdaptQ_eval_sm ℓ Pt C Dh encPt encT lam t)
      (smBind SmW (smTriv SmW _) (smBind SmW (Qa := fun _ (y : (mapTy (fSortSM ℓ Pt) (SmSR ℓ Pt)).denote × (mapTy (fSortSM ℓ Pt) R.σ).denote) =>
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons y.1 (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))).length ≤ fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1)
        ?_ (smRet SmW rfl fun ρ4 h => by rcases ρ4 with _ | ⟨⟨r, s'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨qv, _ | _⟩⟩⟩⟩⟩⟩; have hqv : qv = (fig8SmCodec ℓ Pt).qenc t := h.1.1.1.1; dsimp only [Expr.eval, envGet_zero]; rw [callAdaptR_eval, hqv]; exact h.2))))
    rw [liftReC_renameM C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0' _ (compilePureAuxComp SmM R.handle)]
    exact GsuppQDom.renameM _ (fun ρ3 => .cons (envHd ρ3) (.cons (envHd (envTl ρ3)) (.cons (envHd (envTl (envTl ρ3))) .nil)))
      (fun ρ3 _ v => by peel ρ3 3; rcases v with _ | (_ | (_ | v)) <;> first | rfl | nomatch v)
      (simHandleC_gsuppQDom (hw0 := hw0') (qep' := qep') realEpoch t htPred) (fun _ h => h.1.2) (fun _ _ _ h => h)
  obtain ⟨hwq, hpost⟩ := AutoSessFig8FsDynQDomBase.GsuppQDom.run hHdl (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) rfl
  exact ⟨hwq, fun v hv _ _ _ => ⟨trivial, hpost v hv⟩⟩

end SmGsupp

theorem dynChallSim_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (fig8SmWireBij ℓ Pt) (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n)
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up hPtF)
  refine Fig8DynTightOutAndQDomDefs.DynSinglePair.to_dynFig8TightExtra
    (dynSinglePair_challSim C K idA idB Dh encPt encT decT lam qep q) ?_
  exact clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun F => IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fig8SmWireBij ℓ Pt) (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n) F.challSim)
    (fun _ => smSrcRed_idTightExtra hWin (idsOf idA idB) none)
    (fun _ => smSrcRed_idTightExtra hWin (idsOf idA idB) none)

theorem dynPrivRedB_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (fig8SmWireBij ℓ Pt) (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n)
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up hPtF, PLift.up hi)
  refine Fig8DynTightOutAndQDomDefs.DynSinglePair.to_dynFig8TightExtra
    (dynSinglePair_privRedB C K idA idB Dh encPt encT decT lam qep q i) ?_
  exact clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun F => IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam
      (fig8SmWireBij ℓ Pt) (fig8CertAns C K Dh encPt encT decT lam w n q)
      (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n) (F.privRedB i))
    (fun _ => smSrcRed_idTightExtra hWin (idsOf idA idB) (some i))
    (fun _ => by
      dsimp only [clampFig8CostedReds]
      exact QBase_ite (i < q + 4 + 1 + 1)
        (fun _ => smSrcRed_idTightExtra hWin (idsOf idA idB) (some i))
        (fun _ => IdFig8TightExtra.of_dummyFig8SmRed hWin C K Dh encPt encT decT lam
          (fig8SmWireBij ℓ Pt) (fig8CertAns C K Dh encPt encT decT lam w n q)
          (sessFig8QPred ℓ n) (sessQueryMaxF8 ℓ n) (sessFig8QPred ℓ n)))

end Leaves40And41ChallSim

/-! ## §4. Leaves `#42–#45` (`redCKAAuth`, `redCKAPriv`, `redCKAPrivU`, `redPRNGAuth`) via `GPost` -/

section Leaves42To45EngineGPost

open AutoSessFig8FsDynQDomBase.GPost renaming
  liftReC_bind → gpB, liftReC_ret_qFree → gpR, liftReC_ite_triv → gpI,
  liftReC_caseOpt_qFree → gpO, liftReC_caseOpt_triv → gpOt, liftReC_caseOpt2_v0 → gpO2,
  liftReC_caseSum_qFree → gpS, liftReE_pair → gpEp, liftReE_some → gpEs,
  liftReE_qFree → gpEq, trivial → gpT

section PrimGPost

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

private theorem fsInitRecvExpr_gpost :
    GPostRe A (fun _ => True) (liftReE C K Dh encPt encT decT lam I hw0 (fsInitRecvExpr ℓ Pt C Dh encPt encT lam)) (fun _ rs => rs.2.2 = []) :=
  gpEq _ rfl fun _ _ => rfl

private theorem defaultEExpr_gpost :
    GPostRe A (fun _ => True) (liftReE C K Dh encPt encT decT lam I hw0 (defaultEExpr ℓ Pt C Dh encPt encT lam)) (fun _ ct => ct.2.1.1.length ≤ sessOpByteCap ℓ) :=
  gpEq _ rfl fun _ _ => Nat.zero_le _

private theorem aeadEncExpr_gpost (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ)) :
    GPostRe A (fun _ => True) (liftReE C K Dh encPt encT decT lam I hw0 (aeadEncExpr ℓ Pt C Dh encPt encT lam)) (fun _ wsc => wsc.1.1.length ≤ sessOpByteCap ℓ) := by
  dsimp only [aeadEncExpr]
  refine GPost.liftReE_letE gpT (GPost.liftReE_letE (GPost.liftReE_op_sym .signalMsgEncode _ fun _ x y _ hy => hans.sigEnc_len x y hy) (gpEq _ rfl fun ρ'' hp'' => ?_))
  rcases ρ'' with _ | ⟨raw, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; have hraw : raw.length ≤ sessOpByteCap ℓ := hp''.2
  simp only [Expr.eval, Env.get, opPure_eval, AtomicPureOp.eval]; exact (List.length_take_le _ _).trans ((Nat.sub_le _ _).trans hraw)

private theorem fsSendExpr_gpost (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ)) :
    GPostRe A (fun _ => True) (liftReE C K Dh encPt encT decT lam I hw0 (fsSendExpr ℓ Pt C Dh encPt encT lam)) (fun _ out => out.2.2.1.1.length ≤ sessOpByteCap ℓ) := by
  dsimp only [fsSendExpr, appAux]
  refine GPost.liftReE_letE gpT ((gpEp (Qa := fun _ _ => True) (Qb := fun _ (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ct.2.1.1.length ≤ sessOpByteCap ℓ) gpT
    ((gpEp (Qa := fun _ _ => True) (Qb := fun _ (wsc : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) => wsc.1.1.length ≤ sessOpByteCap ℓ) gpT ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h.2))).conseq (fun _ h => h) (fun _ _ _ h => h.2))
  refine GPost.liftReE_letE gpT ?_; rw [liftReE_renameM C K Dh encPt encT decT lam I hw0 _ (aeadEncExpr ℓ Pt C Dh encPt encT lam)]
  exact GPost.renameM _ (fun ρ'' => .cons (envHd ρ'') (.cons (envHd (envTl (envTl (envTl ρ'')))) .nil))
    (fun ρ'' _ v => by peel ρ'' 4; rcases v with _ | (_ | v) <;> first | rfl | nomatch v) (aeadEncExpr_gpost hans) (fun _ _ => trivial) (fun _ _ _ h => h)

private theorem foldr_filter_len_le {α : Type} (pred : α → Bool) :
    ∀ xs : List α, (xs.foldr (fun x acc => if pred x then acc else x :: acc) []).length ≤ xs.length
  | [] => le_rfl
  | x :: xs => by have := foldr_filter_len_le pred xs; simp only [List.foldr_cons, List.length_cons]; split_ifs <;> (try simp only [List.length_cons]) <;> omega

private abbrev FsRecvCtx0 (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  [.prod (fsRecvStT (ℓ := ℓ) (Pt := Pt)) (.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt))), .prod IdKey IdKey]

private theorem fsRecvExpr_gpost {B0 B : ℕ} :
    GPostRe A (fun _ => True) (liftReE C K Dh encPt encT decT lam I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ res => ∀ rs' idx' mOut, res = some (rs', idx', mOut) →
        rs'.2.2.length ≤ (envHd ρ).1.2.2.length + maxForwardJumps ∧ mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8) := by
  dsimp only [fsRecvExpr]
  refine GPost.liftReE_caseOpt (a := lpubT (ℓ := ℓ) (Pt := Pt))
    (Qe := fun (ρ : Env (FsRecvCtx0 ℓ Pt)) pub? => ∀ pub, pub? = some pub → pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
    (Qa := fun ρ pub => pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
    (gpEq _ rfl fun ρ _ pub hpub => by
      rcases ρ with _ | ⟨⟨rs0, hdr0, idx0, ⟨ser0, tag0⟩, salt0⟩, _ | ⟨aux0, _⟩⟩
      simp only [lPubOfExpr, Expr.eval, Env.get, envHd, opPure_eval] at hpub ⊢
      set rawIn := AtomicPureOp.eval ℓ Pt .bytesAppend8 (ser0, AtomicPureOp.eval ℓ Pt (.bytesLit 8 (List.replicate 8 0#8)) ())
      cases hp : AtomicPureOp.eval ℓ Pt .signalMsgParse rawIn with
      | none => simp only [hp] at hpub; cases hpub
      | some parsed =>
          rcases parsed with ⟨shdr, ct, pq, ad?⟩; simp only [hp] at hpub; injection hpub with hpub; subst hpub
          have hsum := signalMsgParse_eval_sum_le ℓ Pt rawIn hp
          have htk : rawIn.length ≤ ser0.length + 8 := by change (ser0 ++ List.replicate 8 0#8).length ≤ _; rw [List.length_append, List.length_replicate]
          dsimp only at hsum ⊢; omega)
    (fun _ pub _ h => h pub rfl) (gpEq _ rfl fun _ _ _ _ _ h => by cases h) ?_
  refine GPost.liftReE_caseOpt (a := .prod (BV256 (ℓ := ℓ) (Pt := Pt)) (fsRecvStT (ℓ := ℓ) (Pt := Pt)))
    (Qe := fun (ρ₁ : Env (lpubT (ℓ := ℓ) (Pt := Pt) :: FsRecvCtx0 ℓ Pt)) kr? => ∀ kr, kr? = some kr → kr.2.2.2.length ≤ (envHd (envTl ρ₁)).1.2.2.length + maxForwardJumps)
    (Qa := fun ρ₁ kr => kr.2.2.2.length ≤ (envHd (envTl ρ₁)).1.2.2.length + maxForwardJumps)
    ?_ (fun _ kr _ h => h kr rfl) (gpEq _ rfl fun _ _ _ _ _ h => by cases h) ?_
  · refine GPost.liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True) gpT (fun _ _ _ _ => trivial) ?_ ?_
    · refine GPost.liftReE_ite gpT ?_ (gpEq _ rfl fun _ _ _ h => by cases h)
      refine GPost.liftReE_letE (a := fsRecvStT (ℓ := ℓ) (Pt := Pt))
        (Qa := fun (ρ₁ : Env (lpubT (ℓ := ℓ) (Pt := Pt) :: FsRecvCtx0 ℓ Pt)) st => st.2.2.length ≤ (envHd (envTl ρ₁)).1.2.2.length + maxForwardJumps)
        ((GPost.liftReE_foldrB (u := fsRecvStT (ℓ := ℓ) (Pt := Pt)) maxForwardJumps (fun (ρ₁ : Env (lpubT (ℓ := ℓ) (Pt := Pt) :: FsRecvCtx0 ℓ Pt)) j acc => acc.2.2.length ≤ (envHd (envTl ρ₁)).1.2.2.length + j)
          (gpEq _ rfl fun ρ₁ _ => by rcases ρ₁ with _ | ⟨_, _ | ⟨⟨⟨_, _, sk0⟩, _⟩, _⟩⟩; simp only [Expr.eval, Env.get, envHd, envTl, List.length_take]; omega)
          (fun j _ => GPost.liftReE_letE gpT (gpEq _ rfl fun ρs hps => by peel ρs 5; have hacc := hps.1.2; simp only [Expr.eval, Env.get, List.length_cons, envHd, envTl] at hacc ⊢; omega))).conseq
          (fun _ h => h) (fun _ _ _ ⟨m, hm, hinv⟩ => hinv.trans (by omega)))
        (GPost.liftReE_letE gpT (gpEq _ rfl fun ρc hpc kr hkr => by peel ρc 2; simp only [Expr.eval, Env.get] at hkr; injection hkr with hkr; subst hkr; exact hpc.1.2))
    · exact gpEq _ rfl fun ρf _ kr hkr => by
        rcases ρf with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, sk0⟩, _⟩, _⟩⟩⟩; simp only [Expr.eval, Env.get, envHd, envTl] at hkr ⊢; injection hkr with hkr; subst hkr
        exact (foldr_filter_len_le _ (sk0.take B0)).trans (by simp only [List.length_take]; omega)
  · exact GPost.liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True) gpT (fun _ _ _ _ => trivial) (gpEq _ rfl fun _ _ _ _ _ h => by cases h)
      (gpEq _ rfl fun ρ₃ hp₃ rs' idx' mOut hres => by rcases ρ₃ with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; simp only [Expr.eval, Env.get] at hres; injection hres with hres; rcases hres with ⟨rfl, rfl, rfl⟩; exact ⟨hp₃.1.2, hp₃.1.1.2⟩)

end PrimGPost

/-! ### Universal 2-Conjunct State Invariant (`VpCap`, `GsCap`) & Tight `CSMR` Postcondition -/

private abbrev CkaVpTblTy (ℓ : ℕ) (Pt : Type) (γvT svT : Ty (Fig8CkaSig ℓ Pt)) : Ty (Fig8CkaSig ℓ Pt) :=
  @vpTblTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32) γvT svT (.base .ss) (.base .rs)
private abbrev PbaEsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @prngBucketAuthEsTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
private abbrev PbaStage2RedEsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @prngBucketAuthStage2RedEsTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
private abbrev CkaHdrCtTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @ckaHdrCtTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
private abbrev CkaRecTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @cRecTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
private abbrev CkaPosTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := @posTy (Fig8CkaSig ℓ Pt)
private abbrev CkaPsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  CryptoGames.CKA.ckaPsTy (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
private abbrev CkaSMQTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  ckaSMQ (BitVec 256) (State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev ckaAuxBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (sampMacro : CkaSampM ℓ Pt I₁ C Dh encPt encT lam I) (queryMacro : CkaQryM ℓ Pt I₁ C Dh encPt encT lam I) :
    PureAuxBundle (Fig8CkaSig ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) (.prod IdKey IdKey) :=
  ⟨fSortCKA ℓ Pt, ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0, sampMacro, queryMacro⟩

private def VpCap {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} (k : ℕ) (vp : (mapTy (fSortCKA ℓ Pt) (CkaVpTblTy ℓ Pt γvT svT)).denote) : Prop :=
  vp.2.2.2.2.2.2 ≤ k ∧ (∀ j, vp.2.2.2.2.2.2 < j → vp.2.2.2.1 j = none) ∧
  vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) vp.2.2.2.2.2.2 vp.2.2.2.1 ≤ k * maxForwardJumps

private theorem VpCap.mono {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} {k₁ k₂ : ℕ}
    {vp : (mapTy (fSortCKA ℓ Pt) (CkaVpTblTy ℓ Pt γvT svT)).denote} (hk : k₁ ≤ k₂) (h : VpCap k₁ vp) : VpCap k₂ vp :=
  ⟨h.1.trans hk, h.2.1, h.2.2.trans (Nat.mul_le_mul_right maxForwardJumps hk)⟩

private def GsCap {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} (k : ℕ) (g : (mapTy (fSortCKA ℓ Pt) (cGsTy (CkaVpTblTy ℓ Pt γvT svT))).denote) : Prop :=
  VpCap (γvT := γvT) (svT := svT) k g.1.1 ∧ VpCap (γvT := γvT) (svT := svT) k g.1.2

private theorem GsCap.mono {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} {k₁ k₂ : ℕ}
    {g : (mapTy (fSortCKA ℓ Pt) (cGsTy (CkaVpTblTy ℓ Pt γvT svT))).denote} (hk : k₁ ≤ k₂) (h : GsCap k₁ g) : GsCap k₂ g := ⟨h.1.mono hk, h.2.mono hk⟩

private theorem GsCap.pGet_vpCap {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} {k : ℕ}
    {g : (mapTy (fSortCKA ℓ Pt) (cGsTy (CkaVpTblTy ℓ Pt γvT svT))).denote} (hg : GsCap k g) (p : Bool) :
    VpCap (γvT := γvT) (svT := svT) k (if p then g.1.2 else g.1.1) := by cases p; exact hg.1; exact hg.2

private theorem vpCap_zero_of_tconst {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} (idB : Bool)
    (sv : (mapTy (fSortCKA ℓ Pt) svT).denote) (vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) (γv : (mapTy (fSortCKA ℓ Pt) γvT).denote) :
    VpCap (ℓ := ℓ) (Pt := Pt) (γvT := γvT) (svT := svT) 0 (idB, (sv, (vs?, ((fun _ => none), (γv, (none, 0)))))) :=
  ⟨le_rfl, fun _ _ => rfl, by rw [vrCostSum_zero_none]; exact Nat.zero_le _⟩

private theorem vpCap_zero_of_tset0 {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} (idB : Bool)
    (sv : (mapTy (fSortCKA ℓ Pt) svT).denote) (vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote)
    (rs0 : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) (hrs0 : rs0.2.2 = []) (γv : (mapTy (fSortCKA ℓ Pt) γvT).denote) :
    VpCap (ℓ := ℓ) (Pt := Pt) (γvT := γvT) (svT := svT) 0 (idB, (sv, (vs?, ((fun j => if j = 0 then some rs0 else none), (γv, (none, 0)))))) :=
  ⟨le_rfl, fun j hj => by simp [Nat.ne_of_gt hj], by rw [vrCostSum_zero_tset0 _ rs0, hrs0]; exact Nat.zero_le _⟩

private def CsmrTightOK {ℓ : ℕ} {Pt : Type} (q n : ℕ) (r : CSMR ℓ Pt) : Prop :=
  (∀ hc, r = .inl (.inl (.inl (.inl (some hc)))) → hc.2.2.1.1.length ≤ sessOpByteCap ℓ) ∧
  (∀ hc, r = .inl (.inl (.inl (.inr (some hc)))) → hc.2.2.1.1.length ≤ sessOpByteCap ℓ) ∧
  (∀ rr ep idx mo m', r = .inl (.inl (.inr (some rr))) → rr = .inr (ep, idx, mo) → mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8) ∧
  (∀ rr ep idx mo m', r = .inl (.inr (some rr)) → rr = .inr (ep, idx, mo) → mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8) ∧
  (∀ st, r = .inr (some st) → st.2.2.2.2.2.2 ≤ q ∧ vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) st.2.2.2.2.2.2 st.2.2.2.1 ≤ q * maxForwardJumps)

private theorem CsmrTightOK.of_tr {ℓ q n : ℕ} {Pt : Type} {o} (h : ∀ hc, o = some hc → hc.2.2.1.1.length ≤ sessOpByteCap ℓ) :
    CsmrTightOK (ℓ := ℓ) (Pt := Pt) q n (.inl (.inl (.inl (.inl o)))) :=
  ⟨fun hc he => h hc (by cases he; rfl), (fun _ he => by nomatch he), (fun _ _ _ _ _ he => by nomatch he), (fun _ _ _ _ _ he => by nomatch he), (fun _ he => by nomatch he)⟩
private theorem CsmrTightOK.of_ch {ℓ q n : ℕ} {Pt : Type} {o} (h : ∀ hc, o = some hc → hc.2.2.1.1.length ≤ sessOpByteCap ℓ) :
    CsmrTightOK (ℓ := ℓ) (Pt := Pt) q n (.inl (.inl (.inl (.inr o)))) :=
  ⟨(fun _ he => by nomatch he), fun hc he => h hc (by cases he; rfl), (fun _ _ _ _ _ he => by nomatch he), (fun _ _ _ _ _ he => by nomatch he), (fun _ he => by nomatch he)⟩
private theorem CsmrTightOK.of_dl {ℓ q n : ℕ} {Pt : Type} {o}
    (h : ∀ rr ep idx mo m', o = some rr → rr = .inr (ep, idx, mo) → mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8) :
    CsmrTightOK (ℓ := ℓ) (Pt := Pt) q n (.inl (.inl (.inr o))) :=
  ⟨(fun _ he => by nomatch he), (fun _ he => by nomatch he), fun rr ep idx mo m' he => h rr ep idx mo m' (by cases he; rfl), (fun _ _ _ _ _ he => by nomatch he), (fun _ he => by nomatch he)⟩
private theorem CsmrTightOK.of_ij {ℓ q n : ℕ} {Pt : Type} {o}
    (h : ∀ rr ep idx mo m', o = some rr → rr = .inr (ep, idx, mo) → mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8) :
    CsmrTightOK (ℓ := ℓ) (Pt := Pt) q n (.inl (.inr o)) :=
  ⟨(fun _ he => by nomatch he), (fun _ he => by nomatch he), (fun _ _ _ _ _ he => by nomatch he), fun rr ep idx mo m' he => h rr ep idx mo m' (by cases he; rfl), (fun _ he => by nomatch he)⟩
private theorem CsmrTightOK.of_cr {ℓ q n : ℕ} {Pt : Type} {o}
    (h : ∀ st, o = some st → st.2.2.2.2.2.2 ≤ q ∧ vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) st.2.2.2.2.2.2 st.2.2.2.1 ≤ q * maxForwardJumps) :
    CsmrTightOK (ℓ := ℓ) (Pt := Pt) q n (.inr o) :=
  ⟨(fun _ he => by nomatch he), (fun _ he => by nomatch he), (fun _ _ _ _ _ he => by nomatch he), (fun _ _ _ _ _ he => by nomatch he), fun st he => h st (by cases he; rfl)⟩

private theorem fig8Tight_of_csmrTightOK {ℓ w q n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (t : (Fig8G Pt ℓ).Domain) (r : CSMR ℓ Pt)
    (hOut : CsmrTightOK q n r) (hm : Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)))
    (hvf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t))).length ≤ fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 :=
  fig8Tight_of_csmr_gen hw192 hPt t r hOut.1 hOut.2.1 hOut.2.2.1 hOut.2.2.2.1
    (fun st h => let hst := hOut.2.2.2.2 st h; ⟨hst.1, hst.2.trans ((Nat.mul_le_mul_left q (by decide : maxForwardJumps ≤ 50000)).trans (Nat.mul_le_mul_right 50000 (by omega)))⟩) hm hvf

private theorem qenc_dl_ij_ct_bytes_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    (∀ x, adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inr x)) → x.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) ∧
    (∀ x, adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inr x) → x.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) := by
  have hfit := (fig8QinOf_hQin t ht).2
  have hctBound : ∀ c : Fig8C Pt, (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n → (fig8CtV (ℓ := ℓ) c).2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9 := by
    rintro ⟨hdr, lc⟩ hc; rcases hlc : lctV (ℓ := ℓ) (Pt := Pt) lc with ⟨idx, ⟨ser, tag⟩, saltV⟩
    have hlen : (BitCodec.encode lc).length = (BitCodec.encode idx).length + (9 * ser.length + 1) + 320 := by
      conv_lhs => rw [← lctOfV_lctV (ℓ := ℓ) (Pt := Pt) lc, hlc]; exact encode_lctOfV_len_eq (ℓ := ℓ) (Pt := Pt) idx ser tag saltV
    rw [encode_prod_len, hlen] at hc; dsimp only [fig8CtV]; rw [hlc]; dsimp only; omega
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases t with (((_ | _) | ⟨p, c⟩) | _) | _ <;> dsimp only [fig8SmCodec, adaptQVal] at hx <;> try (cases hx; done)
    injection hx with hx; injection hx with hx; injection hx with hx; subst hx
    exact hctBound c (by change (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ _ at hfit; simp only [List.length_cons, List.length_append] at hfit; omega)
  · rcases t with (((_ | _) | _) | ⟨p, c⟩) | _ <;> dsimp only [fig8SmCodec, adaptQVal] at hx <;> try (cases hx; done)
    injection hx with hx; injection hx with hx; subst hx
    exact hctBound c (by change (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ _ at hfit; simp only [List.length_cons, List.length_append] at hfit; omega)

private theorem gsCap_ite_of_both {ℓ : ℕ} {Pt : Type} {γvT svT : Ty (Fig8CkaSig ℓ Pt)} {k : ℕ} (b : Bool)
    {x y : (mapTy (fSortCKA ℓ Pt) (cGsTy (CkaVpTblTy ℓ Pt γvT svT))).denote} (hx : GsCap (γvT := γvT) (svT := svT) k x) (hy : GsCap (γvT := γvT) (svT := svT) k y) :
    GsCap (γvT := γvT) (svT := svT) k (if b = true then x else y) := by cases b; exact hy; exact hx

/-! ### Parametric Engine `GPost` Lemmas (`ckaAuxBundle` over `fSortCKA ℓ Pt`) -/

section EngineParametric

variable {ℓ w B0 : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {C : Crypto} {K : MlKem} {idOf : Party → IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  (sampMacro : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
    (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
  (queryMacro : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
    (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.cod g)))
  {γvT svT hsT : Ty (Fig8CkaSig ℓ Pt)}
  (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I₁ γvT svT (.base .ss) (.base .rs) hsT)

local notation "CkaO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "CkaB" => ckaAuxBundle (W := W) (idOf := idOf) (B0 := B0) (I := I) sampMacro queryMacro
local syntax:max "QFr " term:arg : term
local macro_rules | `(QFr $e) => `(LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr (ckaAuxBundle (W := W) (idOf := idOf) (B0 := B0) (I := I) sampMacro queryMacro) $e))
local syntax:max "Ev " term:arg term:arg : term
local macro_rules | `(Ev $e $r) => `(Expr.eval (compilePureAuxExpr (ckaAuxBundle (W := W) (idOf := idOf) (B0 := B0) (I := I) sampMacro queryMacro) $e) $r)
local syntax:max "GP " term:arg term:arg term:arg : term
local macro_rules | `(GP $p $c $q) => `(GPostRe A $p (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp (ckaAuxBundle (W := W) (idOf := idOf) (B0 := B0) (I := I) sampMacro queryMacro) $c)) $q)
local notation "VpT" => CkaVpTblTy ℓ Pt γvT svT
local notation "VpC" => VpCap (γvT := γvT) (svT := svT)
local notation "GsC" => GsCap (γvT := γvT) (svT := svT)
local notation "VrSum" => vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => List.length (Prod.snd (Prod.snd rs)))

omit [BitCodec Pt] in
private theorem liftQFree_cka_of_hasNoOps {Γ' : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} (e : Expr CkaO Γ' t) (h : exprHasNoOps e = true) : QFr e :=
  liftQFree_of_hasNoOps C K Dh encPt encT decT lam _ (compilePureAuxExpr_hasNoOps CkaB e h)
omit [BitCodec Pt] in
private theorem liftQFree_cka_pair {Γ' : List (Ty (Fig8CkaSig ℓ Pt))} {a b : Ty (Fig8CkaSig ℓ Pt)} {ea : Expr CkaO Γ' a} {eb : Expr CkaO Γ' b} (ha : QFr ea) (hb : QFr eb) : QFr (.pair ea eb) :=
  liftQFree_pair ha hb
omit [BitCodec Pt] in
private theorem liftQFree_cka_letE {Γ' : List (Ty (Fig8CkaSig ℓ Pt))} {a b : Ty (Fig8CkaSig ℓ Pt)} {ea : Expr CkaO Γ' a} {eb : Expr CkaO (a :: Γ') b} (ha : QFr ea) (hb : QFr eb) : QFr (.letE ea eb) :=
  liftQFree_letE ha hb

private def HooksTightOK (wCap : ℕ) : Prop :=
  (∀ {Γ'} (hE : Expr CkaO Γ' hsT) (ctxE : Expr CkaO Γ' (cGsTy VpT)) (pE : Expr CkaO Γ' .bool) (tE : Expr CkaO Γ' .nat) (γvE : Expr CkaO Γ' γvT) (σE : Expr CkaO Γ' svT) (tnE : Expr CkaO Γ' (.base .t)) {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
    GP P (hk.startRecv hE ctxE pE tE γvE σE tnE) (fun _ y => ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) → rs.2.2 = [])) ∧
  (∀ {Γ'} (hE : Expr CkaO Γ' hsT) (ctxE : Expr CkaO Γ' (cGsTy VpT)) (pE : Expr CkaO Γ' .bool) (tE : Expr CkaO Γ' .nat) (ssE : Expr CkaO Γ' (.base .ss)) (hdrE : Expr CkaO Γ' (.prod .nat (.opt (.base .t)))) (mE : Expr CkaO Γ' (.base .msg)) (pairE : Expr CkaO Γ' (.opt (.prod (.base .msg) (.base .msg)))) {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
    GP P (hk.fsSend hE ctxE pE tE ssE hdrE mE pairE) (fun _ y => ∀ ss' ct, y.1 = some (ss', ct) → ct.2.1.1.length ≤ sessOpByteCap ℓ)) ∧
  (∀ {Γ'} (hE : Expr CkaO Γ' hsT) (ctxE : Expr CkaO Γ' (cGsTy VpT)) (pE : Expr CkaO Γ' .bool) (tE : Expr CkaO Γ' .nat) (rsE : Expr CkaO Γ' (.base .rs)) (hdrE : Expr CkaO Γ' (.prod .nat (.opt (.base .t)))) (eE : Expr CkaO Γ' (.base .ct)) (recE : Expr CkaO Γ' (.opt (CkaRecTy ℓ Pt))) (_hrsQF : QFr rsE) (_heQF : QFr eE) (P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop),
    (∀ ρ, P ρ → (Ev eE ρ).2.1.1.length ≤ wCap) →
    GP P (hk.fsRecv hE ctxE pE tE rsE hdrE eE recE) (fun ρ y => ∀ rs' idx mOut, y.1 = some (some (rs', idx, mOut)) → rs'.2.2.length ≤ (Ev rsE ρ).2.2.length + maxForwardJumps ∧ mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)) ∧
  (∀ (k : ℕ) {Γ'} (hE : Expr CkaO Γ' hsT) (ctxE : Expr CkaO Γ' (cGsTy VpT)) (pE : Expr CkaO Γ' .bool) (oldE newE : Expr CkaO Γ' VpT) (_hnewQF : QFr newE) (P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop),
    (∀ ρ, P ρ → VpC k (Ev newE ρ)) → GP P (hk.commit hE ctxE pE oldE newE) (fun _ y => ∀ new', y.1 = some new' → VpC k new')) ∧
  (∀ (k : ℕ) {Γ'} (hE : Expr CkaO Γ' hsT) (ctxE : Expr CkaO Γ' (cGsTy VpT)) (pE : Expr CkaO Γ' .bool) (vpE : Expr CkaO Γ' VpT) (_hvpQF : QFr vpE) (P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop),
    (∀ ρ, P ρ → VpC k (Ev vpE ρ)) → GP P (hk.reveal hE ctxE pE vpE) (fun _ y => ∀ st, y.1 = some st → st.2.2.2.2.2.2 ≤ k ∧ VrSum st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps))

private theorem vSendStep1C_gpost {wCap k : ℕ} (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    {Γ'} (hE : Expr CkaO Γ' hsT) (ctxE : Expr CkaO Γ' (cGsTy VpT)) (pE : Expr CkaO Γ' .bool) (sE : Expr CkaO Γ' VpT) (rE : Expr CkaO Γ' (.opt (.base .ccoins)))
    (hsQF : QFr sE) (hhQF : QFr hE) (hctxQF : QFr ctxE) (hpQF : QFr pE) (hrQF : QFr rE)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} (hsCap : ∀ ρ, P ρ → VpC k (Ev sE ρ)) :
    GP P (vSendStep1C hk hE ctxE pE sE rE) (fun _ y => ∀ s1, y.1 = some s1 → VpC (k + 1) s1) := by
  let _ := hHk; dsimp only [vSendStep1C, compilePureAuxComp]
  refine gpB (gpR (liftQFree_pair hhQF (liftQFree_pair hctxQF (liftQFree_pair hpQF (liftQFree_pair hsQF hrQF)))) (Post := fun _ tup => VpC k tup.2.2.2.1) hsCap)
    (gpI (gpB gpT (gpOt (gpR rfl fun _ _ _ h => by cases h) (gpR rfl fun ρ3 hp3 s1 hs1 => by
        rcases ρ3 with _ | ⟨⟨γ', T', σ', ss⟩, _ | ⟨_, _ | ⟨⟨h0, ctx0, p0, s0, r0⟩, _⟩⟩⟩
        dsimp only [ckaAuxBundle, vpMk, vpId, vpVR, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hs1 hp3
        injection hs1 with hs1; subst hs1; have h0cap : VpC k s0 := hp3.1.2
        refine ⟨Nat.add_le_add_right h0cap.1 1, fun j hj => h0cap.2.1 j (Nat.lt_of_succ_lt hj), ?_⟩
        dsimp only; rw [vrCostSum_step_none _ s0.2.2.2.2.2.2 s0.2.2.2.1 (h0cap.2.1 _ (Nat.lt_succ_self _))]
        exact h0cap.2.2.trans (Nat.mul_le_mul_right maxForwardJumps (Nat.le_succ k)))))
      (gpR rfl fun ρ1 hp1 s1 hs1 => by peel ρ1 1; injection hs1 with hs1; subst hs1; exact hp1.2.mono (Nat.le_succ k)))

private theorem vSendC_gpost {wCap k : ℕ} (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    {Γ'} (hE : Expr CkaO Γ' hsT) (ctxE : Expr CkaO Γ' (cGsTy VpT)) (pE : Expr CkaO Γ' .bool) (sE : Expr CkaO Γ' VpT) (mE : Expr CkaO Γ' (.base .msg))
    (pairE : Expr CkaO Γ' (.opt (.prod (.base .msg) (.base .msg)))) (rE : Expr CkaO Γ' (.opt (.base .ccoins)))
    (hhQF : QFr hE) (hctxQF : QFr ctxE) (hpQF : QFr pE) (hsQF : QFr sE) (hmQF : QFr mE) (hpairQF : QFr pairE) (hrQF : QFr rE)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} (hsCap : ∀ ρ, P ρ → VpC k (Ev sE ρ)) :
    GP P (vSendC hk hE ctxE pE sE mE pairE rE) (fun _ y => ∀ st' ct, y.1 = some (st', ct) → VpC (k + 1) st' ∧ ct.2.2.1.1.length ≤ sessOpByteCap ℓ) := by
  let _ := hans; dsimp only [vSendC, compilePureAuxComp]
  refine gpB (gpR (liftQFree_pair hhQF (liftQFree_pair hctxQF (liftQFree_pair hpQF (liftQFree_pair hsQF (liftQFree_pair hmQF (liftQFree_pair hpairQF hrQF)))))) (Post := fun _ tup => VpC k tup.2.2.2.1) hsCap)
    (gpB (vSendStep1C_gpost sampMacro queryMacro hk hHk _ _ _ _ _ rfl rfl rfl rfl rfl fun ρ1 hp1 => by peel ρ1 1; exact hp1.2)
      (gpO (Qa := fun _ s1 => VpC (k + 1) s1) rfl (fun ρ2 s1 hp2 hs1 => by peel ρ2 1; exact hp2.2 s1 hs1) (gpR rfl fun _ _ _ _ h => by cases h) (gpOt ?_ ?_)))
  · refine GPost.conseq (gpEp (gpEs (gpEp (gpEq _ rfl (Post := fun _ s1 => VpC (k + 1) s1) fun ρ3 hp3 => by peel ρ3 2; exact hp3.2)
      (gpEp gpT (GPost.liftReE_compilePureAuxExpr_op (Qa := fun _ _ => True) (OpPre := fun _ _ => True)
        (OpPost := fun _ _ (e : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => e.2.1.1.length ≤ sessOpByteCap ℓ) (Post := fun _ e => e.2.1.1.length ≤ sessOpByteCap ℓ)
        CkaB CKAOp.defaultE .unit gpT defaultEExpr_gpost (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h))))) gpT) (fun _ h => h)
      (fun _ _ _ ⟨⟨_, hx, hs1, _, hct⟩, _⟩ _ _ heq => by rw [hx] at heq; injection heq with heq; subst heq; exact ⟨hs1, hct⟩)
  · refine gpB (hHk.2.1 _ _ _ _ _ _ _ _) (gpO (a := .prod (fsSendStT (ℓ := ℓ) (Pt := Pt)) (lctT (ℓ := ℓ) (Pt := Pt)))
      (Qa := fun _ vc => vc.2.2.1.1.length ≤ sessOpByteCap ℓ) rfl (fun ρ5 vc hp5 hvc => by peel ρ5 1; exact hp5.2 vc.1 vc.2 hvc)
      (gpR rfl fun _ _ _ _ h => by cases h) (gpR (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) fun ρ6 hp6 st' ct heq => by
        peel ρ6 4; dsimp only [ckaAuxBundle, vpSetVS, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons] at heq hp6
        injection heq with heq; rcases heq with ⟨rfl, rfl⟩; exact ⟨hp6.1.1.2, hp6.2⟩))

private theorem vRecvStep1C_gpost {wCap k : ℕ} (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    {Γ'} (hE : Expr CkaO Γ' hsT) (ctxE : Expr CkaO Γ' (cGsTy VpT)) (pE : Expr CkaO Γ' .bool) (sE : Expr CkaO Γ' VpT) (cE : Expr CkaO Γ' (CkaHdrCtTy ℓ Pt))
    (hhQF : QFr hE) (hctxQF : QFr ctxE) (hpQF : QFr pE) (hsQF : QFr sE) (hcQF : QFr cE)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} (hsCap : ∀ ρ, P ρ → VpC k (Ev sE ρ) ∧ (Ev cE ρ).1.1 ≤ (Ev sE ρ).2.2.2.2.2.2 + 1) :
    GP P (vRecvStep1C hk hE ctxE pE sE cE)
      (fun ρ y => ∀ s1, y.1 = some (some s1) → VpC (k + 1) s1 ∧ (Ev cE ρ).1.1 ≤ s1.2.2.2.2.2.2 ∧ VrSum s1.2.2.2.2.2.2 s1.2.2.2.1 ≤ k * maxForwardJumps) := by
  dsimp only [vRecvStep1C, compilePureAuxComp]
  refine gpB (gpR (liftQFree_pair hhQF (liftQFree_pair hctxQF (liftQFree_pair hpQF (liftQFree_pair hsQF hcQF))))
    (Post := fun ρ tup => tup.2.2.2.2 = Ev cE ρ ∧ VpC k tup.2.2.2.1 ∧ tup.2.2.2.2.1.1 ≤ tup.2.2.2.1.2.2.2.2.2.2 + 1) fun ρ hp => ⟨rfl, hsCap ρ hp⟩)
    (GPost.liftReC_ite_qFree rfl ?_ ?_)
  · refine gpOt (gpR rfl fun _ _ _ h => by cases h) (gpB (hHk.1 _ _ _ _ _ _ _)
      (gpO2 (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod γvT (.prod svT (.base .rs)))) (Qa := fun _ triple => triple.2.2.2.2 = []) rfl
        (fun ρ4 triple hp4 htr => by peel ρ4 1; exact hp4.2 triple.1 triple.2.1 triple.2.2 htr)
        (gpR rfl fun _ _ _ h => by cases h) (gpR rfl fun _ _ _ h => by cases h)
        (gpR (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) fun ρ6 hp6 s1 hs1 => by
          rcases ρ6 with _ | ⟨⟨γ', σ', rs⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, ctx0, p0, s0, c0⟩, ρ⟩⟩⟩⟩⟩
          dsimp only [ckaAuxBundle, vpMk, vpId, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hs1 hp6 ⊢
          injection hs1 with hs1; injection hs1 with hs1; subst hs1; obtain ⟨hcEq, hs0Cap, _⟩ := hp6.1.1.1.2
          have ht0 : c0.1.1 = s0.2.2.2.2.2.2 + 1 := Nat.eq_of_beq_eq_true hp6.1.1.2
          have hsumLe : VrSum c0.1.1 (fun j => if j = c0.1.1 then some rs else s0.2.2.2.1 j) ≤ k * maxForwardJumps := by
            rw [ht0, vrCostSum_tset_succ_zero _ s0.2.2.2.2.2.2 s0.2.2.2.1 rs (by rw [hp6.2]; rfl)]; exact hs0Cap.2.2
          refine ⟨⟨ht0.le.trans (Nat.add_le_add_right hs0Cap.1 1), fun j hj => ?_, hsumLe.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩, by dsimp only; rw [← hcEq], hsumLe⟩
          dsimp only at hj ⊢; simp only [Nat.ne_of_gt hj, ↓reduceIte]; exact hs0Cap.2.1 j (lt_of_le_of_lt (Nat.le_of_lt (by rw [ht0]; exact Nat.lt_succ_self _)) hj))))
  · exact gpR rfl fun ρ1 hp1 s1 hs1 => by
      rcases ρ1 with _ | ⟨⟨h0, ctx0, p0, s0, c0⟩, ρ⟩
      dsimp only [ckaAuxBundle, vpTcurNat, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hs1 hp1 ⊢
      injection hs1 with hs1; injection hs1 with hs1; subst hs1; obtain ⟨⟨_, hcEq, hs0Cap, ht0Le⟩, ht0Ne⟩ := hp1
      exact ⟨hs0Cap.mono (Nat.le_succ k), by rw [← hcEq]; exact Nat.le_of_lt_succ (lt_of_le_of_ne ht0Le (Nat.ne_of_beq_eq_false ht0Ne)), hs0Cap.2.2⟩

private theorem vRecvC_gpost {wCap k : ℕ} (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    {Γ'} (hE : Expr CkaO Γ' hsT) (ctxE : Expr CkaO Γ' (cGsTy VpT)) (pE : Expr CkaO Γ' .bool)
    (sE : Expr CkaO Γ' VpT) (cE : Expr CkaO Γ' (CkaHdrCtTy ℓ Pt)) (recE : Expr CkaO Γ' (.opt (CkaRecTy ℓ Pt)))
    (hhQF : QFr hE) (hctxQF : QFr ctxE) (hpQF : QFr pE) (hsQF : QFr sE) (hcQF : QFr cE) (hrecQF : QFr recE)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} (hsCap : ∀ ρ, P ρ → VpC k (Ev sE ρ) ∧ (Ev cE ρ).2.2.1.1.length ≤ wCap) :
    GP P (vRecvC hk hE ctxE pE sE cE recE)
      (fun _ y => ∀ s2 t0 idx mOut, y.1 = some (some (s2, t0, idx, mOut)) → VpC (k + 1) s2 ∧ mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8) := by
  let Ttup : Ty (Fig8CkaSig ℓ Pt) := .prod hsT (.prod (cGsTy VpT) (.prod .bool (.prod VpT (.prod (CkaHdrCtTy ℓ Pt) (.opt (CkaRecTy ℓ Pt))))))
  dsimp only [vRecvC, compilePureAuxComp]
  refine gpB (gpR (liftQFree_pair hhQF (liftQFree_pair hctxQF (liftQFree_pair hpQF (liftQFree_pair hsQF (liftQFree_pair hcQF hrecQF)))))
    (Post := fun _ tup => VpC k tup.2.2.2.1 ∧ tup.2.2.2.2.1.2.2.1.1.length ≤ wCap) hsCap) ?_
  refine GPost.liftReC_ite (gpEq _ (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl)
      (Post := fun (ρ1 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (Ttup :: Γ'))) b => b = false → (envHd ρ1).2.2.2.2.1.1.1 ≤ (envHd ρ1).2.2.2.1.2.2.2.2.2.2 + 1)
      fun ρ1 _ hb => by peel ρ1 1; dsimp only [ckaAuxBundle, orE, vpTcurNat, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envHd_cons] at hb ⊢; split at hb <;> first | cases hb | exact Nat.le_of_not_lt (of_decide_eq_false hb))
    (gpR rfl fun _ _ _ _ _ _ h => by cases h) ?_
  refine gpB (vRecvStep1C_gpost (Γ' := Ttup :: Γ') sampMacro queryMacro hk hHk _ _ _ _ _ rfl rfl rfl rfl rfl fun ρ1 hp1 => by peel ρ1 1; exact ⟨hp1.1.2.1, hp1.2 rfl⟩) ?_
  let Γ0a := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'
  refine gpO2 (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) VpT)
    (Qa := fun (ρ2 : Env (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt (.opt VpT)) hsT) :: mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) Ttup :: Γ0a)) s1 =>
      VpC (k + 1) s1 ∧ (envHd (envTl ρ2)).2.2.2.2.1.1.1 ≤ s1.2.2.2.2.2.2 ∧ VrSum s1.2.2.2.2.2.2 s1.2.2.2.1 ≤ k * maxForwardJumps) rfl
    (fun ρ2 s1 hp2 hs1 => by peel ρ2 2; exact hp2.2 s1 hs1) (gpR rfl fun _ _ _ _ _ _ h => by cases h) (gpR rfl fun _ _ _ _ _ _ h => by cases h) ?_
  refine GPost.liftReC_caseOpt (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.base .rs))
    (Qa := fun (ρ4 : Env (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) VpT :: mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.opt VpT) ::
      mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt (.opt VpT)) hsT) :: mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) Ttup :: Γ0a)) v =>
      (envHd ρ4).2.2.2.1 (envHd (envTl (envTl (envTl ρ4)))).2.2.2.2.1.1.1 = some v)
    (gpEq _ rfl fun _ _ => rfl) (fun ρ4 _ _ hv => by peel ρ4 4; dsimp only [ckaAuxBundle, vpVR, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hv ⊢; exact hv)
    (gpR rfl fun _ _ _ _ _ _ h => by cases h) ?_
  refine gpB (hHk.2.2.1 _ _ _ _ _ _ _ _ rfl rfl _ fun ρ5 hp5 => by peel ρ5 5; exact hp5.1.1.1.1.2.2)
    (gpO2 (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (.base .rs) (.prod .nat (.base .msg))))
      (Qa := fun ρ6 vim => vim.1.2.2.length ≤ (envHd (envTl ρ6) : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote).2.2.length + maxForwardJumps ∧ vim.2.2.1.2.1.length + optBytesLen vim.2.2.1.2.2.2 ≤ wCap + 8) rfl
      (fun ρ6 vim hp6 hvim => by peel ρ6 2; exact hp6.2 vim.1 vim.2.1 vim.2.2 hvim)
      (gpR rfl fun _ _ _ _ _ _ h => by cases h) (gpR rfl fun _ _ _ _ _ _ h => by cases h)
      (gpR (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) fun ρ8 hp8 s2 t0' idx' mOut' heq => by
        rcases ρ8 with _ | ⟨⟨v', idx0, mOut0⟩, _ | ⟨_, _ | ⟨_, _ | ⟨v0, _ | ⟨s1, _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, ctx0, p0, s0, c0, rec0⟩, _⟩⟩⟩⟩⟩⟩⟩⟩
        dsimp only [ckaAuxBundle, vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v7, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons] at heq hp8 ⊢
        injection heq with heq; injection heq with heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hs1Cap, ht0Le, hvrSum⟩ := hp8.1.1.1.2; obtain ⟨hv'Len, hmLen⟩ := hp8.2
        refine ⟨⟨hs1Cap.1, fun j hj => by change (if j = c0.1.1 then some v' else s1.2.2.2.1 j) = none; simp only [Nat.ne_of_gt (lt_of_le_of_lt ht0Le hj), ↓reduceIte]; exact hs1Cap.2.1 j hj, ?_⟩, hmLen⟩
        dsimp only [Expr.eval, envGet_zero, envGet_succ]
        exact (vrCostSum_tset_le (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) s1.2.2.2.2.2.2 c0.1.1 s1.2.2.2.1 v0 v' maxForwardJumps hp8.1.1.2 hv'Len).trans ((Nat.add_le_add_right hvrSum _).trans (Nat.le_of_eq (by ring)))))

private theorem commitEC_gpost {wCap k : ℕ} (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap) (L : ℕ)
    {Γ'} (esE : Expr CkaO Γ' (esTy VpT hsT)) (sE : Expr CkaO Γ' (cGsTy VpT)) (pE : Expr CkaO Γ' .bool) (oldE newE : Expr CkaO Γ' VpT) (posE : Expr CkaO Γ' (CkaPosTy ℓ Pt))
    (hesQF : QFr esE) (hsQF : QFr sE) (hpQF : QFr pE) (holdQF : QFr oldE) (hnewQF : QFr newE) (hposQF : QFr posE)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} (hPre : ∀ ρ, P ρ → GsC k (Ev (esG esE) ρ) ∧ GsC k (Ev sE ρ) ∧ VpC (k + 1) (Ev newE ρ)) :
    GP P (commitEC hk L esE sE pE oldE newE posE) (fun _ y => GsC (k + 1) y.2.1 ∧ ∀ s_acc, y.1 = some s_acc → GsC (k + 1) s_acc) := by
  dsimp only [commitEC, compilePureAuxComp]
  have haccQF : QFr (cAcceptE L sE pE newE posE) := by
    dsimp only [cAcceptE, cDeleteE, cCompDeleteE, CryptoGames.SM.Engine.cCompSetE, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, CryptoGames.SM.maxAccGet, CryptoGames.SM.maxAccSet, maxN, leN, cRecPos, CryptoGames.SM.posEq, CryptoGames.SM.posSender, posEpoch, posIdx, boolEq, pGet, pSet, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hsQF hpQF hnewQF hposQF ⊢
    simp only [hsQF, hpQF, hnewQF, hposQF, Bool.and_self]
  refine gpB (gpR (liftQFree_pair hesQF (liftQFree_pair haccQF (liftQFree_pair hpQF (liftQFree_pair holdQF hnewQF))))
      (Post := fun _ tup => GsC k tup.1.1 ∧ GsC (k + 1) tup.2.1 ∧ VpC (k + 1) tup.2.2.2.2) fun ρ hp => by
        obtain ⟨hesC, hsC, hnewC⟩ := hPre ρ hp; have hsC' := hsC.mono (Nat.le_succ k)
        refine ⟨hesC, ?_, hnewC⟩; dsimp only [cAcceptE, cDeleteE, cGsMk, cGsSt, pSet, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ]
        cases Ev pE ρ; exact ⟨hnewC, hsC'.2⟩; exact ⟨hsC'.1, hnewC⟩)
    (gpB (hHk.2.2.2.1 (k + 1) _ _ _ _ _ rfl _ fun ρ1 hp1 => by peel ρ1 1; exact hp1.2.2.2)
      (gpO (Qa := fun _ new' => VpC (k + 1) new') rfl (fun ρ2 new' hp2 hnew' => by peel ρ2 1; exact hp2.2 new' hnew')
        (gpR rfl fun ρ2 hp2 => by peel ρ2 2; exact ⟨hp2.1.1.2.1.mono (Nat.le_succ k), fun _ h => by cases h⟩)
        (gpR (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) fun ρ3 hp3 => by
          rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨es0, s1, p0, old0, new0⟩, _⟩⟩⟩
          dsimp only [ckaAuxBundle, cGsSetStP, cGsMk, cGsSt, pSet, esMk, esG, esAbort, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hp3 ⊢
          refine ⟨hp3.1.1.2.1.mono (Nat.le_succ k), fun s_acc hs => ?_⟩
          injection hs with hs; subst hs; cases p0; exact ⟨hp3.2, hp3.1.1.2.2.1.2⟩; exact ⟨hp3.1.1.2.2.1.1, hp3.2⟩)))

omit [BitCodec Pt] in
private theorem gsCap_of_cEpMgmtE_eq_some {k' : ℕ} {Γ'} (Δ qep : ℕ) (sE : Expr CkaO Γ' (cGsTy VpT)) (pE badE : Expr CkaO Γ' .bool)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')) {s1 : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (cGsTy VpT)).denote}
    (hs1 : Ev (cEpMgmtE Δ qep sE pE badE) ρ = some s1) (hCap : GsC k' (Ev sE ρ)) : GsC k' s1 := by
  have hfst : s1.1 = (Ev sE ρ).1 := by
    unfold cEpMgmtE at hs1; dsimp only [compilePureAuxExpr] at hs1; rw [expr_eval_letE, expr_eval_ite] at hs1; split_ifs at hs1
    · rw [expr_eval_ite] at hs1; split_ifs at hs1
      · cases hs1
      · rw [expr_eval_letE, expr_eval_ite] at hs1; split_ifs at hs1 <;> (injection hs1 with hs1; subst hs1; rfl)
    · rw [expr_eval_ite] at hs1; split_ifs at hs1
      · cases hs1
      · injection hs1 with hs1; subst hs1; rfl
  dsimp only [GsCap] at hCap ⊢; rwa [hfst]

private theorem transmitEC_gpost {wCap k : ℕ} (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap) (L Δ qep : ℕ) (π : Policy)
    {Γ'} (esE : Expr CkaO Γ' (esTy VpT hsT)) (argE : Expr CkaO Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    (hesQF : QFr esE) (hargQF : QFr argE) {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} (hPre : ∀ ρ, P ρ → GsC k (Ev (esG esE) ρ)) :
    GP P (transmitEC hk L Δ qep π esE argE) (fun _ y => GsC (k + 1) y.2.1 ∧ ∀ hc, y.1 = some hc → hc.2.2.1.1.length ≤ sessOpByteCap ℓ) := by
  dsimp only [transmitEC, compilePureAuxComp]
  refine gpB (gpR (liftQFree_pair hesQF hargQF) (Post := fun _ tup => GsC k tup.1.1) hPre)
    (gpI (gpR rfl fun ρ1 hp1 => by peel ρ1 1; exact ⟨hp1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
      (gpO (Qa := fun _ s1 => GsC k s1) (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl)
        (fun ρ1 s1 hp1 hs1 => gsCap_of_cEpMgmtE_eq_some (Γ' := _ :: Γ') sampMacro queryMacro Δ qep (esG (.fst (.var .zero))) (.fst (.snd (.var .zero))) (isSomeE (.snd (.snd (.snd (.var .zero))))) ρ1 hs1 (by peel ρ1 1; exact hp1.2))
        (gpR rfl fun ρ1 hp1 => by peel ρ1 1; exact ⟨hp1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
        (gpI (gpR rfl fun ρ2 hp2 => by peel ρ2 2; exact ⟨hp2.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
          (gpB (vSendC_gpost sampMacro queryMacro hk hans hHk _ _ _ _ _ _ _ rfl rfl rfl (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) rfl rfl rfl fun ρ2 hp2 => by peel ρ2 2; exact hp2.2.pGet_vpCap _)
            (gpO (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod VpT (CkaHdrCtTy ℓ Pt)))
              (Qa := fun _ sc => VpC (k + 1) sc.1 ∧ sc.2.2.2.1.1.length ≤ sessOpByteCap ℓ) rfl (fun ρ3 sc hp3 hsc => by peel ρ3 1; exact hp3.2 sc.1 sc.2 hsc)
              (gpR rfl fun ρ3 hp3 => by peel ρ3 3; exact ⟨hp3.1.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
              (gpR (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) fun ρ4 hp4 => by
                rcases ρ4 with _ | ⟨sc0, _ | ⟨_, _ | ⟨s1, _ | ⟨tup0, _⟩⟩⟩⟩; have hsCap : GsC (k + 1) s1 := hp4.1.1.2.mono (Nat.le_succ k)
                refine ⟨?_, fun hc hhc => by injection hhc with hhc; subst hhc; exact hp4.2.2⟩
                dsimp only [ckaAuxBundle, esMk, cRecordE, cGsMk, cGsSt, pSet, Expr.v0, Expr.v2, Expr.v3, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, GsCap]
                cases tup0.2.1; exact ⟨hp4.2.1, hsCap.2⟩; exact ⟨hsCap.1, hp4.2.1⟩))))))

private theorem challEC_gpost {wCap k : ℕ} (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap) (L Δ qep : ℕ) (cfg : ConfigEC CkaO) (π : Policy)
    (hcfgMsg : ∀ {Γ'} (tE : Expr CkaO Γ' .nat) (bE : Expr CkaO Γ' .bool) (m0E m1E : Expr CkaO Γ' (.base .msg)), QFr tE → QFr bE → QFr m0E → QFr m1E → QFr (cfg.challMsgE tE bE m0E m1E))
    {Γ'} (esE : Expr CkaO Γ' (esTy VpT hsT)) (argE : Expr CkaO Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (hesQF : QFr esE) (hargQF : QFr argE) {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} (hPre : ∀ ρ, P ρ → GsC k (Ev (esG esE) ρ)) :
    GP P (challEC hk L Δ qep cfg π esE argE) (fun _ y => GsC (k + 1) y.2.1 ∧ ∀ hc, y.1 = some hc → hc.2.2.1.1.length ≤ sessOpByteCap ℓ) := by
  dsimp only [challEC, compilePureAuxComp]
  refine gpB (gpR (liftQFree_pair hesQF hargQF) (Post := fun _ tup => GsC k tup.1.1) hPre)
    (gpI (gpR rfl fun ρ1 hp1 => by peel ρ1 1; exact ⟨hp1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
      (gpO (Qa := fun _ s1 => GsC k s1) (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl)
        (fun ρ1 s1 hp1 hs1 => gsCap_of_cEpMgmtE_eq_some (Γ' := _ :: Γ') sampMacro queryMacro Δ qep (esG (.fst (.var .zero))) (.fst (.snd (.var .zero))) (isSomeE (.snd (.snd (.snd (.snd (.var .zero)))))) ρ1 hs1 (by peel ρ1 1; exact hp1.2))
        (gpR rfl fun ρ1 hp1 => by peel ρ1 1; exact ⟨hp1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
        (gpI (gpR rfl fun ρ2 hp2 => by peel ρ2 2; exact ⟨hp2.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
          (gpI (gpR rfl fun ρ3 hp3 => by peel ρ3 2; exact ⟨hp3.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
            (gpB (vSendC_gpost sampMacro queryMacro hk hans hHk _ _ _ _ _ _ _ rfl rfl rfl (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) (hcfgMsg _ _ _ _ (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) rfl rfl rfl) rfl rfl fun ρ3 hp3 => by peel ρ3 2; exact hp3.2.pGet_vpCap _)
              (gpO (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod VpT (CkaHdrCtTy ℓ Pt)))
                (Qa := fun _ sc => VpC (k + 1) sc.1 ∧ sc.2.2.2.1.1.length ≤ sessOpByteCap ℓ) rfl (fun ρ4 sc hp4 hsc => by peel ρ4 1; exact hp4.2 sc.1 sc.2 hsc)
                (gpR rfl fun ρ4 hp4 => by peel ρ4 3; exact ⟨hp4.1.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
                (gpR (by unfold esMk cRecordE; exact liftQFree_cka_pair _ _ rfl (liftQFree_cka_pair _ _ (liftQFree_cka_letE _ _ (liftQFree_cka_pair _ _ rfl (liftQFree_cka_pair _ _ rfl (liftQFree_cka_pair _ _ rfl (liftQFree_cka_pair _ _ (liftQFree_cka_pair _ _ (liftQFree_cka_of_hasNoOps _ _ _ rfl) (liftQFree_cka_pair _ _ (hcfgMsg _ _ _ _ (liftQFree_cka_of_hasNoOps _ _ _ rfl) rfl rfl rfl) rfl)) rfl)))) (liftQFree_cka_of_hasNoOps _ _ _ rfl)) rfl))
                  fun ρ5 hp5 => by
                    rcases ρ5 with _ | ⟨sc0, _ | ⟨_, _ | ⟨s1, _ | ⟨tup0, _⟩⟩⟩⟩; have hsCap : GsC (k + 1) s1 := hp5.1.1.2.mono (Nat.le_succ k)
                    refine ⟨?_, fun hc hhc => by injection hhc with hhc; subst hhc; exact hp5.2.2⟩
                    dsimp only [ckaAuxBundle, esMk, cRecordE, cGsMk, cGsSt, pSet, Expr.v0, Expr.v2, Expr.v3, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, GsCap]
                    cases tup0.2.1; exact ⟨hp5.2.1, hsCap.2⟩; exact ⟨hsCap.1, hp5.2.1⟩)))))))

private theorem deliverEC_gpost {wCap k : ℕ} (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    (L maxSkip : ℕ) (cfg : ConfigEC CkaO) {Γ'} (esE : Expr CkaO Γ' (esTy VpT hsT)) (argE : Expr CkaO Γ' (.prod .bool (CkaHdrCtTy ℓ Pt)))
    (hesQF : QFr esE) (hargQF : QFr argE) {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ → GsC k (Ev (esG esE) ρ) ∧ (Ev argE ρ).2.2.2.1.1.length ≤ wCap) :
    GP P (deliverEC hk L maxSkip cfg esE argE)
      (fun _ y => GsC (k + 1) y.2.1 ∧ ∀ rr ep idx mo m', y.1 = some rr → rr = .inr (ep, idx, mo) → mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ wCap + 8) := by
  dsimp only [deliverEC, compilePureAuxComp]
  refine gpB (gpR (liftQFree_pair hesQF hargQF) (Post := fun _ tup => GsC k tup.1.1 ∧ tup.2.2.2.2.1.1.length ≤ wCap) hPre)
    (gpI (gpR rfl fun ρ1 hp1 => by peel ρ1 1; exact ⟨hp1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h => by cases h⟩)
      (gpOt (gpR rfl fun ρ1 hp1 => by peel ρ1 1; exact ⟨hp1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h => by cases h⟩)
        (gpB (vRecvC_gpost sampMacro queryMacro hk hHk _ _ _ _ _ _ rfl rfl rfl (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) rfl rfl fun ρ2 hp2 => by peel ρ2 2; exact ⟨hp2.2.1.pGet_vpCap _, hp2.2.2⟩)
          (gpO2 (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod VpT (.prod .nat (.prod .nat (.base .msg)))))
            (Qa := fun _ stim => VpC (k + 1) stim.1 ∧ stim.2.2.2.1.2.1.length + optBytesLen stim.2.2.2.1.2.2.2 ≤ wCap + 8) rfl
            (fun ρ3 stim hp3 hstim => by peel ρ3 1; exact hp3.2 stim.1 stim.2.1 stim.2.2.1 stim.2.2.2 hstim)
            (gpR rfl fun ρ3 hp3 => by peel ρ3 3; exact ⟨hp3.1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h => by cases h⟩)
            (gpR rfl fun ρ4 hp4 => by
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩⟩; have hs0 : GsC (k + 1) tup0.1.1 := hp4.1.2.1.mono (Nat.le_succ k)
              refine ⟨?_, fun _ _ _ _ _ h hr => by injection h with h; subst h; cases hr⟩
              dsimp only [ckaAuxBundle, esMk, esG, cGsSetWin, cGsMk, cGsSt, Expr.v0, Expr.v3, Expr.v4, compilePureAuxExpr, mapVarAux, expr_eval_ite, Expr.eval, envGet_zero, envGet_succ]; exact gsCap_ite_of_both _ hs0 hs0) ?_))))
  exact gpB (commitEC_gpost sampMacro queryMacro hk hHk L _ _ _ _ _ _ rfl rfl rfl (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) rfl rfl fun ρ5 hp5 => by
        peel ρ5 5; dsimp only [ckaAuxBundle, esSetH, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hp5 ⊢; exact ⟨hp5.1.1.2.1, hp5.1.1.2.1, hp5.2.1⟩)
    (GPost.liftReC_caseOpt (Qa := fun _ s_acc => GsC (k + 1) s_acc) (gpEq _ rfl fun _ _ => rfl) (fun ρ6 s_acc hp6 hs => by peel ρ6 1; exact hp6.2.2 s_acc hs)
      (gpR rfl fun ρ6 hp6 => by peel ρ6 1; exact ⟨hp6.1.2.1, fun _ _ _ _ _ h => by cases h⟩)
      (GPost.conseq (gpEp
        (Qa := fun _ (opt : Option (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) =>
          ∃ x, opt = some x ∧ ∀ ep idx mo mOut, x = .inr (ep, idx, mo) → mo = some mOut → mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)
        (Qb := fun _ (esOut : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (esTy VpT hsT)).denote) => GsC (k + 1) esOut.1)
        (gpEs (gpEq _ (by exact liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl)
          (Post := fun _ (rr : (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) => ∀ ep idx mo mOut, rr = .inr (ep, idx, mo) → mo = some mOut → mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)
          fun ρ7 hp7 ep idx mo mOut hrr hmo => by
            dsimp only [ckaAuxBundle, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v5, Expr.v6, compilePureAuxExpr, mapVarAux, expr_eval_ite, Expr.eval] at hrr
            simp only [envGet_succ_eq_tl, envGet_zero_eq_hd] at hrr; injection hrr with hrr; rw [← (Prod.mk.inj (Prod.mk.inj hrr).2).2] at hmo
            revert hmo; split
            · intro hmo; nomatch hmo
            · intro hmo; injection hmo with hmo; subst hmo; exact hp7.1.1.2.2))
        (GPost.liftReE_letE (Qa := fun _ (eg : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (esTy VpT hsT) (cGsTy VpT))).denote) => True ∧ GsC (k + 1) eg.2)
          (gpEp (Qa := fun _ _ => True) (Qb := fun _ g0 => GsC (k + 1) g0) gpT
            (GPost.liftReE_ite gpT (gpEq _ (by exact liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) fun ρ7 hp7 => by
                rcases ρ7 with _ | ⟨s_acc, _⟩; have hsAcc : GsC (k + 1) s_acc := hp7.1.2
                dsimp only [ckaAuxBundle, cGsSetWin, cGsMk, cGsSt, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, GsCap] at hsAcc ⊢; exact hsAcc)
              (gpEq _ rfl fun ρ7 hp7 => by peel ρ7 1; exact hp7.1.2)))
          (gpEq _ rfl (Post := fun _ (esOut : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (esTy VpT hsT)).denote) => GsC (k + 1) esOut.1) fun ρ8 hp8 => by peel ρ8 1; exact hp8.2.2)))
        (fun _ h => h) (fun _ _ _ ⟨⟨_, hx, hmsg⟩, hg⟩ => ⟨hg, fun rr ep idx mo m' h1 h2 h3 => by rw [hx] at h1; injection h1 with h1; subst h1; exact hmsg ep idx mo m' h2 h3⟩)))

private theorem injectEC_gpost {wCap k : ℕ} (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap)
    (L Δ qep : ℕ) (cfg : ConfigEC CkaO) (hcfgInj : ∀ {Γ'} (tE : Expr CkaO Γ' .nat), QFr tE → QFr (cfg.injectFullE tE))
    {Γ'} (esE : Expr CkaO Γ' (esTy VpT hsT)) (argE : Expr CkaO Γ' (.prod .bool (CkaHdrCtTy ℓ Pt)))
    (hesQF : QFr esE) (hargQF : QFr argE) {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hPre : ∀ ρ, P ρ → GsC k (Ev (esG esE) ρ) ∧ (Ev argE ρ).2.2.2.1.1.length ≤ wCap) :
    GP P (injectEC hk L Δ qep cfg esE argE)
      (fun _ y => GsC (k + 1) y.2.1 ∧ ∀ rr ep idx mo m', y.1 = some rr → rr = .inr (ep, idx, mo) → mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ wCap + 8) := by
  dsimp only [injectEC, compilePureAuxComp]
  refine gpB (gpR (liftQFree_pair hesQF hargQF) (Post := fun _ tup => GsC k tup.1.1 ∧ tup.2.2.2.2.1.1.length ≤ wCap) hPre)
    (gpI (gpR rfl fun ρ1 hp1 => by peel ρ1 1; exact ⟨hp1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h => by cases h⟩)
      (gpB (vRecvC_gpost sampMacro queryMacro hk hHk _ _ _ _ _ _ rfl rfl rfl (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) rfl rfl fun ρ1 hp1 => by peel ρ1 1; exact ⟨hp1.2.1.pGet_vpCap _, hp1.2.2⟩)
        (gpO2 (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod VpT (.prod .nat (.prod .nat (.base .msg)))))
          (Qa := fun _ stim => VpC (k + 1) stim.1 ∧ stim.2.2.2.1.2.1.length + optBytesLen stim.2.2.2.1.2.2.2 ≤ wCap + 8) rfl
          (fun ρ2 stim hp2 hstim => by peel ρ2 1; exact hp2.2 stim.1 stim.2.1 stim.2.2.1 stim.2.2.2 hstim)
          (gpR rfl fun ρ2 hp2 => by peel ρ2 2; exact ⟨hp2.1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h => by cases h⟩)
          (gpR rfl fun ρ3 hp3 => by peel ρ3 3; exact ⟨hp3.1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h hr => by injection h with h; subst h; cases hr⟩)
          (gpI (gpR rfl fun ρ4 hp4 => by peel ρ4 4; exact ⟨hp4.1.1.2.1.mono (Nat.le_succ k), fun _ _ _ _ _ h hr => by injection h with h; subst h; cases hr⟩)
            (gpI (gpB (commitEC_gpost sampMacro queryMacro hk hHk L _ _ _ _ _ _ rfl rfl rfl (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) rfl (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) fun ρ4 hp5 => by peel ρ4 4; exact ⟨hp5.1.1.2.1, hp5.1.1.2.1, hp5.2.1⟩)
                (gpO (Qa := fun _ s_acc => GsC (k + 1) s_acc) rfl (fun ρ6 s_acc hp6 hs => by peel ρ6 1; exact hp6.2.2 s_acc hs)
                  (gpR rfl fun ρ6 hp6 => by peel ρ6 1; exact ⟨hp6.1.2.1, fun _ _ _ _ _ h => by cases h⟩)
                  (gpR rfl fun ρ7 hp7 => by rcases ρ7 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩; refine ⟨hp7.2, fun rr ep idx mo mOut h1 h2 h3 => ?_⟩; injection h1 with h1; subst h1; injection h2 with h2; rcases h2 with ⟨rfl, rfl, rfl⟩; injection h3 with h3; subst h3; exact hp7.1.1.2.2)))
              (gpR (by
                  have hinj := hcfgInj (Γ' := .prod VpT (.prod .nat (.prod .nat (.base .msg))) :: .opt (.prod VpT (.prod .nat (.prod .nat (.base .msg)))) :: .prod (.opt (.opt (.prod VpT (.prod .nat (.prod .nat (.base .msg)))))) hsT :: .prod (esTy VpT hsT) (.prod .bool (CkaHdrCtTy ℓ Pt)) :: Γ') (.fst (.snd (.var .zero))) rfl
                  dsimp only [LiftQFree, Fig8CkaSig, esSetG, esSetH, esMk, esG, esH, esAbort, cGsSetWin, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compilePureAuxExpr, liftReX, inlOpsE, qFree] at hinj ⊢
                  simp only [hinj, Bool.and_self])
                (fun ρ5 hp5 => by
                  rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨tup0, _⟩⟩⟩⟩; have hs0 := hp5.1.1.2.1.mono (Nat.le_succ k)
                  refine ⟨?_, fun _ _ _ _ _ h hr => by injection h with h; subst h; cases hr⟩
                  dsimp only [ckaAuxBundle, esSetG, esMk, esG, cGsSetWin, cGsMk, cGsSt, Expr.v0, Expr.v3, Expr.v4, compilePureAuxExpr, mapVarAux, expr_eval_letE, expr_eval_ite, Expr.eval, envGet_zero, envGet_succ, GsCap]
                  split_ifs <;> exact hs0)))))))

omit [BitCodec Pt] in
private theorem gsCap_cAfterCorrE {k' : ℕ} {Γ'} (L : ℕ) (s : Expr CkaO Γ' (cGsTy VpT)) (p : Expr CkaO Γ' .bool)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ')) (h : GsC k' (Ev s ρ)) : GsC k' (Ev (cAfterCorrE L s p) ρ) := by
  have hfst : (Ev (cAfterCorrE L s p) ρ).1 = (Ev s ρ).1 := by dsimp only [ckaAuxBundle, cAfterCorrE, cLeakE, cGsMk, cGsSt, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero]
  dsimp only [GsCap] at h ⊢; rwa [hfst]

private theorem corrEC_gpost {wCap k : ℕ} (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk wCap) (L : ℕ) (π : Policy)
    {Γ'} (esE : Expr CkaO Γ' (esTy VpT hsT)) (pE : Expr CkaO Γ' .bool) (hesQF : QFr esE) (hpQF : QFr pE)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} (hPre : ∀ ρ, P ρ → GsC k (Ev (esG esE) ρ)) :
    GP P (corrEC hk L π esE pE) (fun _ y => GsC (k + 1) y.2.1 ∧ ∀ st, y.1 = some st → st.2.2.2.2.2.2 ≤ k ∧ VrSum st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps) := by
  dsimp only [corrEC, compilePureAuxComp]
  refine gpB (gpR (liftQFree_pair hesQF hpQF) (Post := fun _ tup => GsC k tup.1.1) hPre)
    (gpI (gpR rfl fun ρ1 hp1 => by peel ρ1 1; exact ⟨hp1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
      (gpI (gpR rfl fun ρ2 hp2 => by peel ρ2 1; exact ⟨hp2.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
        (gpB (hHk.2.2.2.2 k _ _ _ _ (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) _ fun ρ2 hp2 => by peel ρ2 1; exact hp2.2.pGet_vpCap _)
          (gpO (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (CkaPsTy ℓ Pt))
            (Qa := fun _ st => st.2.2.2.2.2.2 ≤ k ∧ VrSum st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps) rfl
            (fun ρ3 st hp3 hst => by peel ρ3 1; exact hp3.2 st hst)
            (gpR rfl fun ρ3 hp3 => by peel ρ3 2; exact ⟨hp3.1.1.2.mono (Nat.le_succ k), fun _ h => by cases h⟩)
            (gpR (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) fun ρ4 hp4 => by
              dsimp only [esMk, compilePureAuxExpr, Expr.eval]
              exact ⟨gsCap_cAfterCorrE sampMacro queryMacro L _ _ ρ4 (by peel ρ4 3; exact hp4.1.1.2.mono (Nat.le_succ k)),
                fun st0 hst0 => by peel ρ4 1; injection hst0 with hst0; subst hst0; exact hp4.2⟩)))))

private theorem implEC_gpost {q n k : ℕ} (hkLt : k < q) (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    (hHk : HooksTightOK (idOf := idOf) (B0 := B0) (A := A) sampMacro queryMacro hk (sessQueryMaxF8 ℓ n / 9))
    (L Δ qep maxSkip : ℕ) (cfg : ConfigEC CkaO) (π : Policy)
    (hcfgMsg : ∀ {Γ'} (tE : Expr CkaO Γ' .nat) (bE : Expr CkaO Γ' .bool) (m0E m1E : Expr CkaO Γ' (.base .msg)), QFr tE → QFr bE → QFr m0E → QFr m1E → QFr (cfg.challMsgE tE bE m0E m1E))
    (hcfgInj : ∀ {Γ'} (tE : Expr CkaO Γ' .nat), QFr tE → QFr (cfg.injectFullE tE)) (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    let esT := esTy VpT hsT
    GP (fun ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [esT, CkaSMQTy ℓ Pt]) => GsC k (envHd ρ).1 ∧ envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t))
      (implEC hk L Δ qep maxSkip cfg π (.var .zero) (.var (.succ .zero))) (fun _ y => GsC (k + 1) y.2.1 ∧ CsmrTightOK q n y.1) := by
  intro esT; have hDlIj := qenc_dl_ij_ct_bytes_le t ht; dsimp only [implEC, compilePureAuxComp]
  refine gpB (gpR (rfl : QFr (.pair (.var .zero) (.var (.succ .zero)) : Expr CkaO [esT, CkaSMQTy ℓ Pt] (.prod esT (CkaSMQTy ℓ Pt))))
      (Post := fun _ tup => GsC k tup.1.1 ∧ tup.2 = adaptQVal ((fig8SmCodec ℓ Pt).qenc t)) fun ρ hp => by peel ρ 2; exact hp)
    (gpS rfl (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl x) (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inr x)
      (fun ρ _ hp hx => by peel ρ 1; exact hp.2.2.symm.trans hx) (fun ρ _ hp hx => by peel ρ 1; exact hp.2.2.symm.trans hx)
      (gpS rfl (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl x)) (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inr x))
        (fun ρ _ hp hx => by peel ρ 1; exact hp.2.trans (congrArg Sum.inl hx)) (fun ρ _ hp hx => by peel ρ 1; exact hp.2.trans (congrArg Sum.inl hx))
        (gpS rfl (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inl x))) (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inr x)))
          (fun ρ _ hp hx => by peel ρ 1; exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl z)) hx)) (fun ρ _ hp hx => by peel ρ 1; exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl z)) hx))
          (GPost.liftReC_caseSum (Qa := fun _ _ => True) (Qb := fun _ _ => True) gpT (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
            (gpB (transmitEC_gpost sampMacro queryMacro hk hans hHk L Δ qep π _ _ rfl rfl fun ρ5 hp5 => by peel ρ5 5; exact hp5.1.1.1.1.2.1) (gpR rfl fun ρ6 hp6 => by peel ρ6 1; exact ⟨hp6.2.1, CsmrTightOK.of_tr hp6.2.2⟩))
            (gpB (challEC_gpost sampMacro queryMacro hk hans hHk L Δ qep cfg π hcfgMsg _ _ rfl rfl fun ρ5 hp5 => by peel ρ5 5; exact hp5.1.1.1.1.2.1) (gpR rfl fun ρ6 hp6 => by peel ρ6 1; exact ⟨hp6.2.1, CsmrTightOK.of_ch hp6.2.2⟩)))
          (gpB (deliverEC_gpost sampMacro queryMacro hk hHk L maxSkip cfg _ _ rfl rfl fun ρ4 hp4 => by peel ρ4 4; exact ⟨hp4.1.1.1.2.1, hDlIj.1 _ hp4.2⟩) (gpR rfl fun ρ5 hp5 => by peel ρ5 1; exact ⟨hp5.2.1, CsmrTightOK.of_dl hp5.2.2⟩)))
        (gpB (injectEC_gpost sampMacro queryMacro hk hHk L Δ qep cfg hcfgInj _ _ rfl rfl fun ρ3 hp3 => by peel ρ3 3; exact ⟨hp3.1.1.2.1, hDlIj.2 _ hp3.2⟩) (gpR rfl fun ρ4 hp4 => by peel ρ4 1; exact ⟨hp4.2.1, CsmrTightOK.of_ij hp4.2.2⟩)))
      (gpB (corrEC_gpost sampMacro queryMacro hk hHk L π _ _ rfl rfl fun ρ2 hp2 => by peel ρ2 2; exact hp2.1.2.1)
        (gpR rfl fun ρ3 hp3 => by peel ρ3 1; exact ⟨hp3.2.1, CsmrTightOK.of_cr fun st h => let hst := hp3.2.2 st h; ⟨hst.1.trans (Nat.le_of_lt hkLt), hst.2.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hkLt))⟩⟩)))

end EngineParametric

/-! ### Initializers & Shared Hook Helpers for `#42–#45` -/

section SharedInitAndHooks

variable {ℓ w B0 : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {C : Crypto} {K : MlKem} {idOf : Party → IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  (sampMacro : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
    (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
  (queryMacro : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
    (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.cod g)))

local notation "CkaO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "CkaB" => ckaAuxBundle (W := W) (idOf := idOf) (B0 := B0) (I := I) sampMacro queryMacro

private theorem cGsInitE_of_parties {γvT svT : Ty (Fig8CkaSig ℓ Pt)} {Γ'}
    (parties : Expr CkaO Γ' (.prod (CkaVpTblTy ℓ Pt γvT svT) (CkaVpTblTy ℓ Pt γvT svT))) (bE : Expr CkaO Γ' .bool)
    (hp : GPostRe A (fun _ => True) (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr CkaB parties))
      (fun _ pq => VpCap (γvT := γvT) (svT := svT) 0 pq.1 ∧ VpCap (γvT := γvT) (svT := svT) 0 pq.2)) :
    GPostRe A (fun _ => True) (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr CkaB (cGsInitE (.fst parties) (.snd parties) bE)))
      (fun _ g0 => GsCap (γvT := γvT) (svT := svT) 0 g0) := by
  dsimp only [cGsInitE, cGsMk, compilePureAuxExpr]
  exact GPost.conseq (gpEp (gpEp (GPost.liftReE_fst (hp.conseq (fun _ h => h) (fun _ _ _ h => h.1)))
    (GPost.liftReE_snd (hp.conseq (fun _ h => h) (fun _ _ _ h => h.2)))) gpT) (fun _ h => h) (fun _ _ _ h => h.1)

private theorem initParties_gsCap {γvT svT : Ty (Fig8CkaSig ℓ Pt)} {Γ'}
    (γAE γBE : Expr CkaO Γ' γvT) (σE : Expr CkaO Γ' svT) (ssBE : Expr CkaO Γ' (.base .ss)) (kE : Expr CkaO Γ' (.base .k)) (bE : Expr CkaO Γ' .bool) :
    let parties := mkPartiesE γAE γBE σE ssBE (Expr.op (O := CkaO) CKAOp.fsInitReceiver kE)
    GPostRe A (fun _ => True) (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr CkaB (cGsInitE (.fst parties) (.snd parties) bE)))
      (fun _ g0 => GsCap (γvT := γvT) (svT := svT) 0 g0) :=
  cGsInitE_of_parties sampMacro queryMacro _ bE (GPost.liftReE_letE (gpEp gpT (gpEp gpT (gpEp gpT (gpEp gpT
      (GPost.liftReE_compilePureAuxExpr_op (Qa := fun _ _ => True) (OpPre := fun _ _ => True)
        (OpPost := fun _ _ (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rs.2.2 = []) (Post := fun _ rs => rs.2.2 = [])
        CkaB CKAOp.fsInitReceiver kE gpT fsInitRecvExpr_gpost (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h))))))
    (gpEq _ (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) fun ρ' hp' => by rcases ρ' with _ | ⟨⟨_, _, _, _, _⟩, _⟩; exact ⟨vpCap_zero_of_tset0 _ _ _ _ hp'.2.2.2.2.2 _, vpCap_zero_of_tconst _ _ _ _⟩))

private theorem abortedParties_gsCap {Γ'} (γAE γBE : Expr CkaO Γ' (.base .γ)) (bE : Expr CkaO Γ' .bool) :
    let parties := abortedPartiesE γAE γBE
    GPostRe A (fun _ => True) (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr CkaB (cGsInitE (.fst parties) (.snd parties) bE)))
      (fun _ g0 => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) 0 g0) := by
  have hvp0 : ∀ {Γ''} (idE : Expr CkaO Γ'' .bool) (γE : Expr CkaO Γ'' (.base .γ)),
      GPostRe A (fun _ => True) (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr CkaB
        (vpMk idE (.none : Expr _ Γ'' (.opt (.base .sig))) (.none : Expr _ Γ'' (.opt (.base .ss))) (.tconst (.none : Expr _ Γ'' (.opt (.base .rs)))) γE (.none : Expr _ Γ'' (.opt (.base .t))) (.nat 0))))
        (fun _ vp => VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) 0 vp) := fun idE γE => by
    dsimp only [vpMk, compilePureAuxExpr]
    refine GPost.conseq (gpEp gpT (gpEp gpT (gpEp gpT (gpEp (gpEq _ rfl fun _ _ => rfl) (gpEp gpT (gpEp (gpEq _ rfl fun _ _ => rfl) (gpEq _ rfl fun _ _ => rfl))))))) (fun _ h => h)
      fun _ ⟨idB, sv, vs?, vr, γv, cur?, tc⟩ _ ⟨_, _, _, hvr, _, hcur, htc⟩ => by dsimp only at hvr hcur htc; subst hvr hcur htc; exact vpCap_zero_of_tconst idB sv vs? γv
  exact cGsInitE_of_parties sampMacro queryMacro _ bE (gpEp (hvp0 _ γAE) (hvp0 _ γBE))

private theorem some_some_callFsInitRecv_gpost {γT σT : Ty (atomicSig ℓ Pt)} {Γ'' : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') → Prop}
    (γA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') γT)
    (σA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') σT)
    (kArg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') BV256) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.some (.some (.pair γA (.pair σA (.letE kArg (callPureMacroAux (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'' (fsInitRecvExpr ℓ Pt C Dh encPt encT lam))))))))
      (fun _ ans => ∀ γ' σ' (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), ans = some (some (γ', σ', rs)) → rs.2.2 = []) := by
  have hop : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.letE kArg (callPureMacroAux (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'' (fsInitRecvExpr ℓ Pt C Dh encPt encT lam))))
      (fun _ (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rs.2.2 = []) := by
    dsimp only [callPureMacroAux]; refine GPost.liftReE_letE gpT ?_; rw [liftReE_renameM C K Dh encPt encT decT lam I hw0 _ (fsInitRecvExpr ℓ Pt C Dh encPt encT lam)]
    exact GPost.renameM _ (fun ρ' => .cons (envHd ρ') (.cons ((envTl ρ').get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'')) .nil))
      (fun ρ' _ v => by peel ρ' 1; rcases v with _ | (_ | v) <;> first | rfl | nomatch v) fsInitRecvExpr_gpost (fun _ _ => trivial) (fun _ _ _ h => h)
  exact GPost.conseq (gpEs (gpEs (gpEp gpT (gpEp gpT hop)))) (fun _ h => h) fun _ _ _ ⟨_, hx1, _, hx2, _, _, hrs⟩ _ _ _ heq => by
    rw [hx1] at heq; injection heq with heq; rw [hx2] at heq; injection heq with heq; rcases heq with ⟨rfl, rfl, rfl⟩; exact hrs

private theorem ret_some_some_callFsInitRecv_gpost {γT σT hT : Ty (atomicSig ℓ Pt)} {Γ'' : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') → Prop}
    (γA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') γT)
    (σA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') σT)
    (kArg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') BV256)
    (hOutA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'') hT) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.ret (.pair (.some (.some (.pair γA (.pair σA (.letE kArg (callPureMacroAux (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ'' (fsInitRecvExpr ℓ Pt C Dh encPt encT lam))))))) hOutA)))
      (fun _ y => ∀ γ' σ' (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), y.1 = some (some (γ', σ', rs)) → rs.2.2 = []) :=
  GPost.conseq (gpEp (Qa := fun _ ans => ∀ γ' σ' (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), ans = some (some (γ', σ', rs)) → rs.2.2 = []) (Qb := fun _ _ => True)
    (some_some_callFsInitRecv_gpost (I := I) γA σA kArg) gpT) (fun _ h => h) (fun _ _ _ h => h.1)

private theorem ret_empty_callStartRecv_gpost {γT σT hT : Ty (atomicSig ℓ Pt)} {Γ' : List (Ty (atomicSig ℓ Pt))} {P : Env Γ' → Prop}
    (eOpt : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ' (.opt (.opt (.prod γT (.prod σT (fsRecvStT (ℓ := ℓ) (Pt := Pt)))))))
    (heQF : LiftQFree (W := W) C K Dh encPt encT decT lam eOpt) (heEmpty : ∀ ρ x, eOpt.eval ρ ≠ some (some x))
    (hOutA : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ' hT) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.ret (.pair eOpt hOutA))) (fun _ y => ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) → rs.2.2 = []) :=
  GPost.conseq (gpEp (Qa := fun _ x => ∀ v, x ≠ some (some v)) (Qb := fun _ _ => True) (gpEq eOpt heQF fun ρ _ => heEmpty ρ) gpT)
    (fun _ _ => trivial) (fun _ _ _ ⟨hx, _⟩ _ _ _ h => nomatch hx _ h)

private theorem shared_fsSend_gpost (hans : PrimAnsOk C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    {hsT : Ty (Fig8CkaSig ℓ Pt)} {Γ'} (hE : Expr CkaO Γ' hsT) (ssE : Expr CkaO Γ' (.base .ss))
    (hdrE : Expr CkaO Γ' (.prod .nat (.opt (.base .t)))) (mE : Expr CkaO Γ' (.base .msg))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp CkaB (.ret (.pair (.some (Expr.op (O := CkaO) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))) hE))))
      (fun _ y => ∀ ss' ct, y.1 = some (ss', ct) → ct.2.1.1.length ≤ sessOpByteCap ℓ) :=
  GPost.conseq (gpEp (gpEs (GPost.liftReE_compilePureAuxExpr_op (Qa := fun _ _ => True) (OpPre := fun _ _ => True)
    (OpPost := fun _ _ (sc : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) => sc.2.2.1.1.length ≤ sessOpByteCap ℓ)
    (Post := fun _ (sc : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) => sc.2.2.1.1.length ≤ sessOpByteCap ℓ)
    CkaB CKAOp.fsSend (.pair ssE (.pair hdrE mE)) gpT (fsSendExpr_gpost hans) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h))) gpT) (fun _ _ => trivial)
    (fun _ _ _ ⟨⟨_, hx, hlen⟩, _⟩ _ _ heq => by rw [hx] at heq; injection heq with heq; subst heq; exact hlen)

private theorem shared_fsRecv_gpost {B wCap : ℕ} {hsT : Ty (Fig8CkaSig ℓ Pt)} {Γ'} (hE : Expr CkaO Γ' hsT)
    (rsE : Expr CkaO Γ' (.base .rs)) (hdrE : Expr CkaO Γ' (.prod .nat (.opt (.base .t)))) (eE : Expr CkaO Γ' (.base .ct))
    (hrsQF : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr CkaB rsE))
    (heQF : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr CkaB eE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} (hP : ∀ ρ, P ρ → ((compilePureAuxExpr CkaB eE).eval ρ).2.1.1.length ≤ wCap) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp CkaB (.ret (.pair (.some (Expr.op (O := CkaO) (CKAOp.fsReceive B) (.pair rsE (.pair hdrE eE)))) hE))))
      (fun ρ y => ∀ rs' idx mOut, y.1 = some (some (rs', idx, mOut)) → rs'.2.2.length ≤ ((compilePureAuxExpr CkaB rsE).eval ρ).2.2.length + maxForwardJumps ∧ mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8) :=
  GPost.conseq (gpEp (gpEs (GPost.liftReE_compilePureAuxExpr_op
    (Post := fun ρ res => ∀ rs' idx' mOut, res = some (rs', idx', mOut) → rs'.2.2.length ≤ ((compilePureAuxExpr CkaB rsE).eval ρ).2.2.length + maxForwardJumps ∧ mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)
    CkaB (CKAOp.fsReceive B) (.pair rsE (.pair hdrE eE)) (Qa := fun ρ inp => inp.1 = (compilePureAuxExpr CkaB rsE).eval ρ ∧ inp.2.2.2.1.1.length ≤ wCap)
    (OpPre := fun inp _ => inp.2.2.2.1.1.length ≤ wCap)
    (OpPost := fun inp _ res => ∀ rs' idx' mOut, res = some (rs', idx', mOut) → rs'.2.2.length ≤ inp.1.2.2.length + maxForwardJumps ∧ mOut.1.2.1.length + optBytesLen mOut.1.2.2.2 ≤ wCap + 8)
    (GPost.conseq (gpEp (gpEq _ hrsQF (Post := fun ρ x => x = (compilePureAuxExpr CkaB rsE).eval ρ) fun _ _ => rfl) (gpEp gpT (gpEq _ heQF (Post := fun _ (x : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => x.2.1.1.length ≤ wCap) hP))) (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩))
    (GPost.conseq fsRecvExpr_gpost (fun _ _ => trivial) (fun _ _ hpre hres rs' idx' mOut heq => let ⟨h1, h2⟩ := hres rs' idx' mOut heq; ⟨h1, h2.trans (Nat.add_le_add_right hpre 8)⟩))
    (fun _ _ _ hx => hx.2) (fun _ _ _ _ hx hres rs' idx' mOut heq => by rw [← hx.1]; exact hres rs' idx' mOut heq))) gpT)
    (fun _ h => h) (fun _ _ _ ⟨⟨_, hx, hpost⟩, _⟩ rs' idx mOut heq => by rw [hx] at heq; injection heq with heq; exact hpost rs' idx mOut heq)

end SharedInitAndHooks

/-! ### CKA & PRNG Initializers and `HooksTightOK` Instances (`#42–#45`) -/

section InitAndHooksInst

variable {ℓ w B0 : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {idOf : Party → IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}

local notation "CkaO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "CkaM" => ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "PrngM" => prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))

private theorem initCKAEStateC_gpost {A : ReAns ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0}
    (mo : Mode) {Γ'} (bE : Expr CkaO Γ' .bool) {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} :
    GPostRe A P (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp CkaM (initCKAEStateC mo bE)))
      (fun _ es => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) 0 es.1) := by
  let M := CkaM
  change GPostRe A P (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp (ckaAuxBundle (W := CkaG Pt) (idOf := idOf) (B0 := B0) (I := ckaTargetIface ℓ Pt) M.sampMacro M.queryMacro) (initCKAEStateC mo bE))) _
  dsimp only [initCKAEStateC, compilePureAuxComp]
  refine gpB gpT (gpB gpT (gpB gpT ?_))
  change GPostRe A _ (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 _) _
  let outE : Expr CkaO (.prod (.opt (.base .γ)) (.opt (.base .γ)) :: .base .kr :: .bool :: Γ') (.prod (.base .sig) (.base .k)) :=
    Expr.op (O := CkaO) CKAOp.prngUp (.pair (Expr.op (O := CkaO) CKAOp.prngInit Expr.v1) (Expr.op (O := CkaO) CKAOp.lamI .unit))
  exact GPost.conseq (gpEp (initParties_gsCap (idOf := idOf) (B0 := B0) (I := ckaTargetIface ℓ Pt) M.sampMacro M.queryMacro (.fst Expr.v0) (.snd Expr.v0) (.fst outE) (Expr.op (O := CkaO) CKAOp.fsInitSender (.snd outE)) (.snd outE) Expr.v2) gpT) (fun _ _ => trivial) (fun _ _ _ h => h.1)

private theorem cka_commit_gpost {k : ℕ} (Δcka : ℕ) (mo : Mode) {hsT : Ty (Fig8CkaSig ℓ Pt)} {Γ'} (hE : Expr CkaO Γ' hsT) (pE : Expr CkaO Γ' .bool)
    (oldE newE : Expr CkaO Γ' (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)))
    (hnewQF : LiftQFree (W := CkaG Pt) C K Dh encPt encT decT lam (compilePureAuxExpr CkaM newE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hP : ∀ ρ, P ρ → VpCap (γvT := .opt (.base .γ)) (svT := .base .sig) k ((compilePureAuxExpr CkaM newE).eval ρ)) :
    GPostRe (ckaCertAns C K Dh encPt encT decT lam) P (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxComp CkaM (Comp.bind (.ret (.pair hE (.pair pE (.pair oldE newE))))
          (.ite (.and (.lt (vpTcurNat (.fst (.snd (.snd (.var .zero))))) (vpTcurNat (.snd (.snd (.snd (.var .zero)))))) (.not (isSomeE (vpΓ (.fst (.snd (.snd (.var .zero))))))))
            (.bind (Comp.query (I := CkaIface' ℓ Pt) .receive (.fst (.snd (.var .zero))))
              (.caseOpt (.var .zero) (.ret (.pair .none (.fst (.var (.succ .zero)))))
                (.ite (leN (.nat (mo.tH + Δcka)) (vpTcurNat (.snd (.snd (.snd (.var (.succ (.succ .zero))))))))
                  (.bind (Comp.query (I := CkaIface' ℓ Pt) .corr (.fst (.snd (.var (.succ (.succ .zero))))))
                    (.caseOpt (.var .zero) (.ret (.pair .none (.fst (.var (.succ (.succ (.succ .zero)))))))
                      (.ret (.pair (.some (vpSetΓ (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))) (.some (.var .zero)))) (.fst (.var (.succ (.succ (.succ (.succ .zero))))))))))
                  (.ret (.pair (.some (.snd (.snd (.snd (.var (.succ (.succ .zero))))))) (.fst (.var (.succ (.succ .zero)))))))))
            (.ret (.pair (.some (.snd (.snd (.snd (.var .zero))))) (.fst (.var .zero))))))))
      (fun _ y => ∀ new', y.1 = some new' → VpCap (γvT := .opt (.base .γ)) (svT := .base .sig) k new') := by
  dsimp only [compilePureAuxComp]
  refine gpB (gpEp gpT (gpEp gpT (gpEp gpT (gpEq _ hnewQF (Post := fun _ x => VpCap (γvT := .opt (.base .γ)) (svT := .base .sig) k x) hP))))
    (gpI (gpB gpT (gpOt (gpR rfl fun _ _ _ h => by cases h)
        (gpI (gpB gpT (gpOt (gpR rfl fun _ _ _ h => by cases h)
            (gpR (by dsimp only [vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
              fun ρ5 hp5 new' hnew' => by peel ρ5 5; dsimp only [vpSetΓ, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ] at hnew'; injection hnew' with hnew'; subst hnew'; exact hp5.1.1.2.2.2.2)))
          (gpR rfl fun ρ3 hp3 new' hnew' => by peel ρ3 3; dsimp only [Expr.v0, Expr.v1, Expr.v2, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ] at hnew'; injection hnew' with hnew'; subst hnew'; exact hp3.1.2.2.2.2))))
      (gpR rfl fun ρ1 hp1 new' hnew' => by peel ρ1 1; dsimp only [Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero] at hnew'; injection hnew' with hnew'; subst hnew'; exact hp1.2.2.2.2))

private theorem cka_reveal_gpost {k : ℕ} {hsT : Ty (Fig8CkaSig ℓ Pt)} {Γ'} (hE : Expr CkaO Γ' hsT) (pE : Expr CkaO Γ' .bool)
    (vpE : Expr CkaO Γ' (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)))
    (hvpQF : LiftQFree (W := CkaG Pt) C K Dh encPt encT decT lam (compilePureAuxExpr CkaM vpE))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
    (hP : ∀ ρ, P ρ → VpCap (γvT := .opt (.base .γ)) (svT := .base .sig) k ((compilePureAuxExpr CkaM vpE).eval ρ)) :
    GPostRe (ckaCertAns C K Dh encPt encT decT lam) P (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxComp CkaM (Comp.bind (.ret (.pair hE (.pair pE vpE)))
          (.caseOpt (vpΓ (.snd (.snd (.var .zero))))
            (.bind (Comp.query (I := CkaIface' ℓ Pt) .corr (.fst (.snd (.var .zero))))
              (.caseOpt (.var .zero) (.ret (.pair .none (.fst (.var (.succ .zero)))))
                (.ret (.pair (.some (realPartyE (.snd (.snd (.var (.succ (.succ .zero))))) (.var .zero) (vpRoot (.snd (.snd (.var (.succ (.succ .zero)))))) (vpVS (.snd (.snd (.var (.succ (.succ .zero)))))) (vpVR (.snd (.snd (.var (.succ (.succ .zero)))))))) (.fst (.var (.succ (.succ .zero))))))))
            (.ret (.pair (.some (realPartyE (.snd (.snd (.var (.succ .zero)))) (.var .zero) (vpRoot (.snd (.snd (.var (.succ .zero))))) (vpVS (.snd (.snd (.var (.succ .zero))))) (vpVR (.snd (.snd (.var (.succ .zero))))))) (.fst (.var (.succ .zero)))))))))
      (fun _ y => ∀ st, y.1 = some st → st.2.2.2.2.2.2 ≤ k ∧ vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps) := by
  dsimp only [compilePureAuxComp]
  refine gpB (gpEp gpT (gpEp gpT (gpEq _ hvpQF (Post := fun _ x => VpCap (γvT := .opt (.base .γ)) (svT := .base .sig) k x) hP)))
    (gpOt (gpB gpT (gpOt (gpR rfl fun _ _ _ h => by cases h)
        (gpR (by dsimp only [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
          fun ρ3 hp3 st hst => by peel ρ3 3; dsimp only [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ] at hst; injection hst with hst; subst hst; exact ⟨hp3.1.2.2.2.1, hp3.1.2.2.2.2.2⟩)))
      (gpR (by dsimp only [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
        fun ρ2 hp2 st hst => by peel ρ2 2; dsimp only [realPartyE, vpMk, vpId, vpRoot, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ] at hst; injection hst with hst; subst hst; exact ⟨hp2.2.2.2.1, hp2.2.2.2.2.2⟩))

set_option maxHeartbeats 600000 in
private theorem hooksCKAAll_tightOK {n : ℕ} (mo : Mode) :
    let M := CkaM
    HooksTightOK (W := CkaG Pt) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (B0 := B0) (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := ckaCertAns C K Dh encPt encT decT lam) M.sampMacro M.queryMacro (hooksCKAC B0 1 mo) (sessQueryMaxF8 ℓ n / 9) ∧
    HooksTightOK (W := CkaG Pt) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (B0 := B0) (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := ckaCertAns C K Dh encPt encT decT lam) M.sampMacro M.queryMacro (hooksCKABucketC B0 1 mo.tL) (sessQueryMaxF8 ℓ n / 9) ∧
    HooksTightOK (W := CkaG Pt) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (B0 := B0) (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := ckaCertAns C K Dh encPt encT decT lam) M.sampMacro M.queryMacro (hooksCKAUC B0 1 mo) (sessQueryMaxF8 ℓ n / 9) := by
  intro M; have hans := primAnsOk_cka_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro Γ' hE _ _ tE γvE σE tnE P
      dsimp only [hooksCKAC, hooksCKABucketC, hooksCKAUC, ckaStartRecvC, ckaStartRecvAnsE, ckaStartRecvBucketAnsE, ckaStartRecvUAnsE, compilePureAuxComp, compilePureAuxExpr, ckaAuxBundle, ckaOpMacro]
      exact GPost.conseq (gpEp (Qa := fun _ ans => ∀ (γ' : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.opt (.base .γ))).denote) (σ' : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.base .sig)).denote) (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), ans = some (some (γ', σ', rs)) → rs.2.2 = []) (Qb := fun _ _ => True)
        (GPost.liftReE_letE gpT (GPost.liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True) gpT (fun _ _ _ _ => trivial)
          (GPost.liftReE_ite gpT (GPost.liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True) gpT (fun _ _ _ _ => trivial) (gpEq _ rfl fun _ _ _ _ _ h => by nomatch h) (some_some_callFsInitRecv_gpost (I := ckaTargetIface ℓ Pt) _ _ _)) (gpEq _ rfl fun _ _ _ _ _ h => by nomatch h))
          (some_some_callFsInitRecv_gpost (I := ckaTargetIface ℓ Pt) _ _ _))) gpT) (fun _ _ => trivial) (fun _ _ _ h => h.1)
    · intro _ hE _ _ _ ssE hdrE mE _ _; exact shared_fsSend_gpost (idOf := idOf) (B0 := B0) (I := ckaTargetIface ℓ Pt) M.sampMacro M.queryMacro hans hE ssE hdrE mE
    · intro _ hE _ _ _ rsE hdrE eE _ hrsQF heQF _ hP; exact shared_fsRecv_gpost (idOf := idOf) (B0 := B0) (I := ckaTargetIface ℓ Pt) M.sampMacro M.queryMacro hE rsE hdrE eE hrsQF heQF hP
    · intro _ _ hE _ pE oldE newE hnewQF _ hP; exact cka_commit_gpost (idOf := idOf) (B0 := B0) 1 _ hE pE oldE newE hnewQF hP
    · intro _ _ hE _ pE vpE hvpQF _ hP; exact cka_reveal_gpost (idOf := idOf) (B0 := B0) hE pE vpE hvpQF hP

private theorem initPRNGBucketAuthEStateC_gpost {L : ℕ} {A : ReAns ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0}
    (tL : Option ℕ) (t : ℕ) {Γ'} (bE : Expr CkaO Γ' .bool) {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop} :
    GPostRe A P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp PrngM (initPRNGBucketAuthEStateC L tL t bE)))
      (fun _ (es : (mapTy (fSortCKA ℓ Pt) (PbaEsTy ℓ Pt)).denote) => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) 0 es.1) := by
  let M := PrngM
  change GPostRe A P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp (ckaAuxBundle (W := PrngG Pt) (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt) M.sampMacro M.queryMacro) (initPRNGBucketAuthEStateC L tL t bE))) _
  dsimp only [initPRNGBucketAuthEStateC, compilePureAuxComp]
  refine gpB gpT (gpB gpT (gpB gpT (gpOt ?_ ?_)))
  · change GPostRe A _ (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 _) _
    exact GPost.conseq (gpEp (abortedParties_gsCap (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt) M.sampMacro M.queryMacro (Expr.op (O := CkaO) CKAOp.ckaInitA Expr.v1) (Expr.op (O := CkaO) CKAOp.ckaInitB Expr.v1) Expr.v2) gpT) (fun _ _ => trivial) (fun _ _ _ h => h.1)
  · change GPostRe A _ (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 _) _
    exact GPost.conseq (gpEp (initParties_gsCap (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt) M.sampMacro M.queryMacro (Expr.op (O := CkaO) CKAOp.ckaInitA Expr.v2) (Expr.op (O := CkaO) CKAOp.ckaInitB Expr.v2) (.fst Expr.v0) (Expr.op (O := CkaO) CKAOp.fsInitSender (.snd Expr.v0)) (.snd Expr.v0) Expr.v3) gpT) (fun _ _ => trivial) (fun _ _ _ h => h.1)

set_option maxHeartbeats 600000 in
private theorem hooksPRNGBucketAuthAll_tightOK {L qep n : ℕ} (tL : Option ℕ) (t : ℕ) :
    let M := PrngM
    let H := HooksTightOK (W := PrngG Pt) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (B0 := B0) (I := prngTargetIface ℓ Pt) (hw0 := hw0) (A := prngCertAns C K Dh encPt encT decT lam) M.sampMacro M.queryMacro
    H (hooksPRNGBucketAuthMainC L B0 1 qep tL t) (sessQueryMaxF8 ℓ n / 9) ∧ H (hooksPRNGBucketAuthForgedHdrC L B0 1 qep tL t) (sessQueryMaxF8 ℓ n / 9) := by
  intro M H; have hans := primAnsOk_prng_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  have hCommit : ∀ (k : ℕ) {Γ' hT} (hE : Expr CkaO Γ' hT) (newE : Expr CkaO Γ' (CkaVpTblTy ℓ Pt (.base .γ) (.opt (.base .sig))))
      (hnewQF : LiftQFree (W := PrngG Pt) C K Dh encPt encT decT lam (compilePureAuxExpr PrngM newE))
      {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
      (hP : ∀ ρ, P ρ → VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) k ((compilePureAuxExpr PrngM newE).eval ρ)),
      GPostRe (prngCertAns C K Dh encPt encT decT lam) P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp PrngM (.ret (.pair (.some newE) hE))))
        (fun _ y => ∀ new', y.1 = some new' → VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) k new') := fun k _ _ hE newE hnewQF _ hP => by
    change GPostRe (prngCertAns C K Dh encPt encT decT lam) _ (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (.pair (.some (compilePureAuxExpr PrngM newE)) (compilePureAuxExpr PrngM hE))) _
    exact GPost.conseq (gpEp (gpEs (gpEq _ hnewQF (Post := fun _ x => VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) k x) hP)) gpT) (fun _ h => h) (fun _ _ _ ⟨⟨_, hx, hcap⟩, _⟩ _ heq => by rw [hx] at heq; injection heq with heq; subst heq; exact hcap)
  have hRetEmpty : ∀ {Γ' hT} {P : Env Γ' → Prop} (eOpt : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ' (.opt (.opt (.prod (ckaStT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt (BV256 (ℓ := ℓ) (Pt := Pt))) (fsRecvStT (ℓ := ℓ) (Pt := Pt)))))))
      (heQF : LiftQFree (W := PrngG Pt) C K Dh encPt encT decT lam eOpt) (heE : ∀ ρ x, eOpt.eval ρ ≠ some (some x)) (hOut : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ' hT),
      GPostRe (prngCertAns C K Dh encPt encT decT lam) P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (.ret (.pair eOpt hOut))) (fun _ y => ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) → rs.2.2 = []) :=
    fun eOpt heQF heE hOut => ret_empty_callStartRecv_gpost (I := prngTargetIface ℓ Pt) eOpt heQF heE hOut
  refine ⟨⟨?_, fun hE _ _ _ ssE hdrE mE _ => shared_fsSend_gpost (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt) M.sampMacro M.queryMacro hans hE ssE hdrE mE,
      fun hE _ _ _ rsE hdrE eE _ hrsQF heQF _ hP => shared_fsRecv_gpost (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt) M.sampMacro M.queryMacro hE rsE hdrE eE hrsQF heQF hP,
      fun k _ hE _ _ _ newE hnewQF _ hP => hCommit k hE newE hnewQF hP, ?_⟩,
    ⟨?_, fun hE _ _ _ ssE hdrE mE _ => shared_fsSend_gpost (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt) M.sampMacro M.queryMacro hans hE ssE hdrE mE,
      fun hE _ _ _ rsE hdrE eE _ hrsQF heQF _ hP => shared_fsRecv_gpost (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt) M.sampMacro M.queryMacro hE rsE hdrE eE hrsQF heQF hP,
      fun k _ hE _ _ _ newE hnewQF _ hP => hCommit k hE newE hnewQF hP, ?_⟩⟩
  · intro Γ' hE _ _ tE γE _ tnE P; dsimp only [hooksPRNGBucketAuthMainC, prngBucketAuthMainStartRecvC, compilePureAuxComp]
    exact gpB gpT (gpOt (gpI (by dsimp only [compilePureAuxExpr]; exact hRetEmpty .none rfl (fun _ _ h => by cases h) _) (by dsimp only [compilePureAuxExpr]; exact hRetEmpty (.some .none) rfl (fun _ _ h => by cases h) _))
      (by dsimp only [compilePureAuxExpr, ckaAuxBundle, ckaOpMacro]; exact ret_some_some_callFsInitRecv_gpost (I := prngTargetIface ℓ Pt) _ _ _ _))
  · intro k Γ' hE ctxE _ vpE hvpQF P hP; dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC, prngBucketAuthRevealC, compilePureAuxComp]
    refine gpB (gpEp gpT (gpEp gpT (gpEq _ hvpQF (Post := fun _ x => VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) k x) hP)))
      (gpOt (gpI (gpB gpT (gpOt (gpR rfl fun _ _ _ h => by cases h)
          (GPost.conseq (gpEp (gpEs (gpEq _ (by dsimp only [realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
            (Post := fun _ (st : (mapTy (fSortCKA ℓ Pt) (CkaPsTy ℓ Pt)).denote) => st.2.2.2.2.2.2 ≤ k ∧ vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps)
            fun ρ3 hp3 => by peel ρ3 3; dsimp only [ckaAuxBundle, realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hp3 ⊢; exact ⟨hp3.1.2.2.2.1, hp3.1.2.2.2.2.2⟩)) gpT) (fun _ h => h)
            (fun _ _ _ ⟨⟨_, hx, hcap⟩, _⟩ _ heq => by rw [hx] at heq; injection heq with heq; subst heq; exact hcap)))) (gpR rfl fun _ _ _ h => by cases h))
        (GPost.conseq (gpEp (gpEs (gpEq _ (by dsimp only [realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
          (Post := fun _ (st : (mapTy (fSortCKA ℓ Pt) (CkaPsTy ℓ Pt)).denote) => st.2.2.2.2.2.2 ≤ k ∧ vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) st.2.2.2.2.2.2 st.2.2.2.1 ≤ k * maxForwardJumps)
          fun ρ2 hp2 => by peel ρ2 2; dsimp only [ckaAuxBundle, realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hp2 ⊢; exact ⟨hp2.2.2.2.1, hp2.2.2.2.2.2⟩)) gpT) (fun _ h => h)
          (fun _ _ _ ⟨⟨_, hx, hcap⟩, _⟩ _ heq => by rw [hx] at heq; injection heq with heq; subst heq; exact hcap)))
  · intro Γ' hE ctxE pE tE γE σvE tnE P; dsimp only [hooksPRNGBucketAuthForgedHdrC, prngBucketAuthStartRecvC, compilePureAuxComp]
    refine gpB gpT (gpOt (gpI (gpI (by dsimp only [compilePureAuxExpr]; exact hRetEmpty .none rfl (fun _ _ h => by cases h) _)
      (gpI (gpOt (by dsimp only [compilePureAuxExpr]; exact hRetEmpty .none rfl (fun _ _ h => by cases h) _) (by dsimp only [compilePureAuxExpr, ckaAuxBundle, ckaOpMacro]; exact ret_some_some_callFsInitRecv_gpost (I := prngTargetIface ℓ Pt) _ _ _ _))
        (gpI (gpB gpT (gpOt (by dsimp only [compilePureAuxExpr]; exact hRetEmpty .none rfl (fun _ _ h => by cases h) _) (by dsimp only [compilePureAuxExpr, ckaAuxBundle, ckaOpMacro]; exact ret_some_some_callFsInitRecv_gpost (I := prngTargetIface ℓ Pt) _ _ _ _)))
          (gpI (gpB gpT (by dsimp only [compilePureAuxExpr, ckaAuxBundle, ckaOpMacro]; exact ret_some_some_callFsInitRecv_gpost (I := prngTargetIface ℓ Pt) _ _ _ _)) (by dsimp only [compilePureAuxExpr]; exact hRetEmpty (.some .none) rfl (fun _ _ h => by cases h) _)))))
      (by dsimp only [compilePureAuxExpr]; exact hRetEmpty (.some .none) rfl (fun _ _ h => by cases h) _))
      (by dsimp only [compilePureAuxExpr, ckaAuxBundle, ckaOpMacro]; exact ret_some_some_callFsInitRecv_gpost (I := prngTargetIface ℓ Pt) _ _ _ _))
  · intro k Γ' hE ctxE _ vpE hvpQF P hP; dsimp only [hooksPRNGBucketAuthForgedHdrC, prngBucketAuthForgedHdrRevealC, compilePureAuxComp]
    exact gpB (gpEp gpT (gpEp gpT (gpEq _ hvpQF (Post := fun _ x => VpCap (γvT := .base .γ) (svT := .opt (.base .sig)) k x) hP)))
      (gpI (gpR rfl fun _ _ _ h => by cases h) (gpOt (gpR rfl fun _ _ _ h => by cases h)
        (gpR (by dsimp only [realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree]; rfl)
          fun ρ2 hp2 st hst => by peel ρ2 2; dsimp only [ckaAuxBundle, realPartyE, vpMk, vpId, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat, Expr.v0, Expr.v1, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons] at hp2 hst; injection hst with hst; subst hst; exact ⟨hp2.2.2.2.1, hp2.2.2.2.2.2⟩)))

end InitAndHooksInst

/-! ### Active `IdFig8TightExtra` & Exported `DynFig8TightExtra` Theorems (`#42–#45`) -/

private theorem active_ckaOrPrng_idTightExtra {ℓ w n q B0 n_out : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hI : WireBij W I) (Ans : ReAns ℓ w Pt W C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin))
    (hQDom : ∀ {Γ t} (cm : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) (ρ : Env Γ), WireQDom _ Ans (sessChalQDomWhere hI n_out (fun _ => True)) (wireEval (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) cm) ρ))
    (opMacro : CkaOpM ℓ Pt (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) C Dh encPt encT lam)
    (sampMacro : CkaSampM ℓ Pt I₁ C Dh encPt encT lam I) (queryMacro : CkaQryM ℓ Pt I₁ C Dh encPt encT lam I)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I₁ (Fig8G Pt ℓ) (CkaSMCodec' ℓ Pt) .unit .unit .bool .bool)
    {γvT svT : Ty (Fig8CkaSig ℓ Pt)} (projG : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote → (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (cGsTy (CkaVpTblTy ℓ Pt γvT svT))).denote)
    (hInit : GPostRe Ans (fun _ => True) (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (compilePureAuxComp (ckaGenBundle (O₁ := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (W := W) (I₁ := I₁) (I := I) opMacro sampMacro queryMacro) R.init))
      (fun _ (y : Unit × (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote) => GsCap (γvT := γvT) (svT := svT) 0 (projG y.2)))
    (hHdl : ∀ (kDone : ℕ), kDone < q → ∀ (t : (Fig8G Pt ℓ).Domain), fig8QinOf Pt ℓ w n t →
      GPostRe Ans (fun ρ => GsCap (γvT := γvT) (svT := svT) kDone (projG (envHd ρ)) ∧ envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t))
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
          (compilePureAuxComp (ckaGenBundle (O₁ := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (W := W) (I₁ := I₁) (I := I) opMacro sampMacro queryMacro) R.handle))
        (fun _ (y : (fig8SrcRT ℓ Pt).denote × (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) R.σ).denote) => GsCap (γvT := γvT) (svT := svT) (kDone + 1) (projG y.2) ∧ CsmrTightOK q n y.1)) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans (fun _ => True) n_out (fun _ => True)
      (guardRed (ℓ < 10 ^ 6) (compilePureAuxRed (ckaGenBundle (O₁ := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (W := W) (I₁ := I₁) (I := I) opMacro sampMacro queryMacro) (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R) .unit (.inl .none) (.bool false)) := by
  refine IdFig8TightExtra.guardRed (ℓ < 10 ^ 6) false fun _ => ⟨⟨fun m s => GsCap (γvT := γvT) (svT := svT) (q - m) (projG s.1), hQDom _ _, ?_, ?_, fun _ _ _ _ _ _ => hQDom _ _⟩⟩
  · intro v hv; rw [Nat.sub_self]
    exact (GPost.compilePureAuxRed_init_cka (K := K) (decT := decT) (I := I) (hw0 := pos_of_ramWordWindow hWin) (A := Ans) (Qc := fun s => GsCap (γvT := γvT) (svT := svT) 0 (projG s)) idOf opMacro sampMacro queryMacro R hInit).run (.cons () .nil) trivial hv
  · intro k hkLt t ht_qin _ s _ hsR; refine ⟨hQDom _ _, fun v hv hv_vf hm _ => ?_⟩
    obtain ⟨hg', r, hrEq, hOut⟩ := (GPost.compilePureAuxRed_handle_cka (K := K) (decT := decT) (I := I) (hw0 := pos_of_ramWordWindow hWin) (A := Ans)
      (Pst := fun s => GsCap (γvT := γvT) (svT := svT) (q - (k + 1)) (projG s)) (Qc := fun r s' => GsCap (γvT := γvT) (svT := svT) (q - (k + 1) + 1) (projG s') ∧ CsmrTightOK q n r)
      (Qout := fun v => GsCap (γvT := γvT) (svT := svT) (q - (k + 1) + 1) (projG v.2.1) ∧ ∃ r : CSMR ℓ Pt, v.1 = adaptRVal r ((fig8SmCodec ℓ Pt).qenc t) ∧ CsmrTightOK q n r)
      idOf opMacro sampMacro queryMacro R ((fig8SmCodec ℓ Pt).qenc t) (hHdl _ (sub_succ_lt_self hkLt) t ht_qin) (fun r s' _ ⟨hg, hOut⟩ => ⟨hg, r, rfl, hOut⟩)).run (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ⟨hsR, rfl⟩ hv
    have hv1_vf : ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).R v.1 := hv_vf.1; rw [hrEq] at hv1_vf hm ⊢
    exact ⟨by dsimp only; rw [← sub_succ_add_one_eq_sub hkLt]; exact hg', fig8Tight_of_csmrTightOK hWin.2 hPt t r hOut hm hv1_vf⟩

private theorem active_redCKAPrivGen_idTightExtra {ℓ w n q qep' i : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (tL : Option ℕ) (isU : Bool) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam) (fun _ => True) 516 (fun _ => True)
      (if isU then (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redCKAPrivU tL i else (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redCKAPriv tL i) := by
  have hw0 := pos_of_ramWordWindow hWin; let B0 := (q + 1) * (maxForwardJumps + 1); let mo : Mode := ⟨false, tL, i⟩
  let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hans := primAnsOk_cka_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  have hHkAll := hooksCKAAll_tightOK (ℓ := ℓ) (B0 := B0) (n := n) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) mo
  cases isU <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    refine active_ckaOrPrng_idTightExtra hWin hPt C K idOf Dh encPt encT decT lam (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam)
      (fun _ _ => wireQDom_cka_uncond hw0 _ _) (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0) M.sampMacro M.queryMacro _ Prod.fst ?_ ?_
    · dsimp only [redCKAPrivProg, redCKAPrivUProg, compilePureAuxComp]; exact gpB gpT (gpB (initCKAEStateC_gpost (idOf := idOf) mo _) (gpR rfl fun ρ hp => by peel ρ 1; exact hp.2))
    · intro kDone hkDone t ht_qin
      exact implEC_gpost M.sampMacro M.queryMacro _ hkDone hans (by first | exact hHkAll.1 | exact hHkAll.2.2) (q + 1) (2 + 1) qep' maxForwardJumps (modeCfgEC _ mo) mo.policy
        (fun _ bE m0E m1E _ hbQF hm0QF hm1QF => by dsimp only [modeCfgEC, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at hbQF hm0QF hm1QF ⊢; rw [hbQF, hm1QF, hm0QF]; rfl) (fun _ _ => rfl) t ht_qin

private abbrev CkaAuthHdlTupTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := .prod (esTy (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)) ckaHsTy) (.prod (.opt .nat) (CkaSMQTy ℓ Pt))
private abbrev PbaHdlTupTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := .prod (PbaEsTy ℓ Pt) (.prod (.opt .nat) (.prod .bool (CkaSMQTy ℓ Pt)))

section BucketAuthGPost

variable {ℓ w B0 q n kDone : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {C : Crypto} {K : MlKem} {idOf : Party → IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {sampMacro : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
    (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
  {queryMacro : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
    (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (I₁.cod g))}
  {γvT svT hsT restT stT : Ty (Fig8CkaSig ℓ Pt)}

local notation "CkaO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "CkaB" => ckaAuxBundle (W := W) (idOf := idOf) (B0 := B0) (I := I) sampMacro queryMacro
local notation "VpT" => CkaVpTblTy ℓ Pt γvT svT
local notation "GsC" => GsCap (γvT := γvT) (svT := svT)

set_option maxHeartbeats 800000 in
private theorem bucketAuthArmMatch_gpost {qep' : ℕ} (hkDone : kDone < q) (tL : Option ℕ) (hk : HooksC CkaO I₁ γvT svT (.base .ss) (.base .rs) hsT)
    (hans : PrimAnsOk (W := W) C K Dh encPt encT decT lam I hw0 A (sessOpByteCap ℓ) (sessOpByteCap ℓ))
    (hHk : HooksTightOK (W := W) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (B0 := B0) (I := I) (hw0 := hw0) (A := A) sampMacro queryMacro hk (sessQueryMaxF8 ℓ n / 9))
    (projEs : (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) stT).denote → (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (esTy VpT hsT)).denote)
    (mkSt : ∀ {Γ'}, Expr CkaO Γ' (esTy VpT hsT) → Var Γ' (.prod (esTy VpT hsT) restT) → Expr CkaO Γ' stT)
    (hmkSt_qf : ∀ {Γ'} (e : Expr CkaO Γ' (esTy VpT hsT)) (v : Var Γ' _), LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr CkaB e) → LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr CkaB (mkSt e v)))
    (hmkSt_eval : ∀ {Γ'} (e : Expr CkaO Γ' (esTy VpT hsT)) (v : Var Γ' _) ρ, projEs ((compilePureAuxExpr CkaB (mkSt e v)).eval ρ) = (compilePureAuxExpr CkaB e).eval ρ)
    (t : (Fig8G Pt ℓ).Domain) (ht_qin : fig8QinOf Pt ℓ w n t) {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    (q0E : Expr CkaO (.prod (esTy VpT hsT) restT :: Γ0) (CkaSMQTy ℓ Pt))
    (hq0E_qf : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr CkaB q0E))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.prod (esTy VpT hsT) restT :: Γ0)) → Prop}
    (hPre : ∀ ρ, P ρ → GsC kDone (envHd ρ).1.1 ∧ (compilePureAuxExpr CkaB q0E).eval ρ = adaptQVal ((fig8SmCodec ℓ Pt).qenc t))
    {ijStAtom : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (.prod (.opt (ReductionDsl.Ty.sum .unit (.prod .nat (.prod .nat (.opt (.base CryptoGames.CKA.CKASort.msg)))))) (esTy VpT hsT) :: .prod .bool (CkaHdrCtTy ℓ Pt) ::
          .sum (.sum (.sum (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))) (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))) (.prod .bool (CkaHdrCtTy ℓ Pt))) (.prod .bool (CkaHdrCtTy ℓ Pt)) ::
          .prod (esTy VpT hsT) restT :: Γ0)) (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) stT)}
    (hijSt : GPostRe A (fun ρ => GsC (kDone + 1) (envHd ρ).2.1) (liftReE C K Dh encPt encT decT lam I hw0 ijStAtom) (fun _ st => GsC (kDone + 1) (projEs st).1)) :
    let tupT := Ty.prod (esTy VpT hsT) restT
    let v1 : ∀ {a}, Var (a :: tupT :: Γ0) tupT := .succ .zero; let v2 : ∀ {a b}, Var (a :: b :: tupT :: Γ0) tupT := .succ v1
    let v3 : ∀ {a b c}, Var (a :: b :: c :: tupT :: Γ0) tupT := .succ v2; let v4 : ∀ {a b c d}, Var (a :: b :: c :: d :: tupT :: Γ0) tupT := .succ v3
    let v5 : ∀ {a b c d e}, Var (a :: b :: c :: d :: e :: tupT :: Γ0) tupT := .succ v4; let v6 : ∀ {a b c d e f}, Var (a :: b :: c :: d :: e :: f :: tupT :: Γ0) tupT := .succ v5
    let v7 : ∀ {a b c d e f g}, Var (a :: b :: c :: d :: e :: f :: g :: tupT :: Γ0) tupT := .succ v6; let v8 : ∀ {a b c d e f g h}, Var (a :: b :: c :: d :: e :: f :: g :: h :: tupT :: Γ0) tupT := .succ v7
    GPostRe A P (liftReC (W := W) C K Dh encPt encT decT lam I hw0
        (Comp.caseSum (compilePureAuxExpr CkaB q0E) (.caseSum (.var .zero) (.caseSum (.var .zero) (.caseSum (.var .zero)
          (compilePureAuxComp CkaB (.bind (.ret (.var .zero)) (.ite (orE (esAbort (.fst (.var v5))) (cGsWin (esG (.fst (.var v5)))))
            (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (mkSt (.fst (.var v5)) v5)))
            (.caseOpt (cEpMgmtE (2 + 1) qep' (esG (.fst (.var v5))) (.fst (.var .zero)) (isSomeE (.snd (.snd (.var .zero)))))
              (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (mkSt (.fst (.var v5)) v5)))
              (.bind (vSendC hk (esH (.fst (.var v6))) (.var .zero) (.fst (.var (.succ .zero))) (pGet (cGsSt (.var .zero)) (.fst (.var (.succ .zero)))) (.fst (.snd (.var (.succ .zero)))) .none (.snd (.snd (.var (.succ .zero)))))
                (.caseOpt (.fst (.var .zero)) (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (mkSt (esMk (esG (.fst (.var v7))) (.snd (.var .zero)) (.bool true)) v7)))
                  (.ret (.pair (.inl (.inl (.inl (.inl (.some (.snd (.var .zero)))))))
                    (mkSt (esMk (cRecordE (q + 1) (2 + 1) (.var (.succ (.succ .zero))) (.fst (.var (.succ (.succ (.succ .zero))))) (.fst (.var .zero))
                      (.pair (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.pair (pGet (cGsEpoch (.var (.succ (.succ .zero)))) (.fst (.var (.succ (.succ (.succ .zero)))))) (.add (pGet (cGsIdx (.var (.succ (.succ .zero)))) (.fst (.var (.succ (.succ (.succ .zero)))))) (.nat 1))))
                        (.pair (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) (.snd (.var .zero)))) (.bool false)) (.snd (.var (.succ .zero))) (esAbort (.fst (.var v8)))) v8)))))))))
          (compilePureAuxComp CkaB (.ret (.pair (.inl (.inl (.inl (.inr .none)))) (mkSt (.fst (.var v4)) v4)))))
          (compilePureAuxComp CkaB (.bind (deliverEC hk (q + 1) maxForwardJumps (bucketAuthCfgEC 1 tL) (.fst (.var v3)) (.var .zero)) (.ret (.pair (.inl (.inl (.inr (.fst (.var .zero))))) (mkSt (.snd (.var .zero)) v4))))))
          (.bind (compilePureAuxComp CkaB (injectEC hk (q + 1) (2 + 1) qep' (bucketAuthCfgEC 1 tL) (.fst (.var v2)) (.var .zero))) (.ret (.pair (.inl (.inr (.fst (.var .zero)))) ijStAtom))))
          (compilePureAuxComp CkaB (.ite (orE (esAbort (.fst (.var v1))) (orE (cGsWin (esG (.fst (.var v1)))) (.not (cCorrAllowedE (q + 1) (esG (.fst (.var v1))) (.var .zero)))))
            (.ret (.pair (.inr .none) (mkSt (.fst (.var v1)) v1)))
            (.bind (hk.reveal (esH (.fst (.var v1))) (esG (.fst (.var v1))) (.var .zero) (pGet (cGsSt (esG (.fst (.var v1)))) (.var .zero)))
              (.caseOpt (.fst (.var .zero)) (.ret (.pair (.inr .none) (mkSt (esMk (esG (.fst (.var v2))) (.snd (.var .zero)) (.bool true)) v2)))
                (.ret (.pair (.inr (.some (.var .zero))) (mkSt (esMk (cAfterCorrE (q + 1) (esG (.fst (.var v3))) (.var (.succ (.succ .zero)))) (.snd (.var (.succ .zero))) (esAbort (.fst (.var v3)))) v3)))))))))
      (fun _ (y : CSMR ℓ Pt × (mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) stT).denote) => GsC (kDone + 1) (projEs y.2).1 ∧ CsmrTightOK q n y.1) := by
  intro tupT v1 v2 v3 v4 v5 v6 v7 v8; have hDlIj := qenc_dl_ij_ct_bytes_le t ht_qin
  have hcfgInj : ∀ {Γ'} (tE : Expr CkaO Γ' .nat), LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr CkaB tE) → LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr CkaB ((bucketAuthCfgEC 1 tL).injectFullE tE)) := by
    intro _ tE htQF; cases tL <;> (dsimp only [bucketAuthCfgEC, validGuessE, CryptoGames.SM.healedByE, optNatLit, leN, Expr.v0, Expr.v1, compilePureAuxExpr, LiftQFree, liftReX, inlOpsE, qFree] at htQF ⊢; rw [htQF]; rfl)
  refine gpS hq0E_qf (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl x) (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inr x)
    (fun ρ _ hp hx => (hPre ρ hp).2.symm.trans hx) (fun ρ _ hp hx => (hPre ρ hp).2.symm.trans hx) ?_ ?_
  · refine gpS rfl (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl x)) (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inr x))
      (fun ρ _ hp hx => by peel ρ 1; exact hp.2.trans (congrArg Sum.inl hx)) (fun ρ _ hp hx => by peel ρ 1; exact hp.2.trans (congrArg Sum.inl hx)) ?_ ?_
    · refine gpS rfl (Qa := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inl x))) (Qb := fun _ x => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inr x)))
        (fun ρ _ hp hx => by peel ρ 1; exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl z)) hx)) (fun ρ _ hp hx => by peel ρ 1; exact hp.2.trans (congrArg (fun z => Sum.inl (Sum.inl z)) hx)) ?_ ?_
      · refine GPost.liftReC_caseSum (Qa := fun _ _ => True) (Qb := fun _ _ => True) gpT (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ?_ ?_
        · dsimp only [compilePureAuxComp]
          refine gpB gpT (gpI (gpR (liftQFree_pair rfl (hmkSt_qf _ _ rfl)) fun ρ6 hp6 => by
              refine ⟨?_, CsmrTightOK.of_tr fun _ h => by cases h⟩; dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
              dsimp only [ckaAuxBundle, v5, v4, v3, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval]; simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp6.1.1.1.1.1).1.mono (Nat.le_succ kDone))
            (gpO (Qa := fun _ s1 => GsC kDone s1) (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl)
              (fun ρ6 s1 hp6 hs1 => by
                let trA : Ty (Fig8CkaSig ℓ Pt) := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
                let chA : Ty (Fig8CkaSig ℓ Pt) := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
                let dlA : Ty (Fig8CkaSig ℓ Pt) := .prod .bool (CkaHdrCtTy ℓ Pt)
                refine gsCap_of_cEpMgmtE_eq_some (W := W) (I := I) (Γ' := trA :: trA :: .sum trA chA :: .sum (.sum trA chA) dlA :: .sum (.sum (.sum trA chA) dlA) dlA :: tupT :: Γ0)
                  sampMacro queryMacro (2 + 1) qep' (esG (.fst (.var v5))) (.fst (.var .zero)) (isSomeE (.snd (.snd (.var .zero)))) ρ6 hs1 ?_
                peel ρ6 6; dsimp only [ckaAuxBundle, esG, v5, v4, v3, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, envGet_succ, envHd_cons, envTl_cons]; exact (hPre _ hp6.1.1.1.1.1).1)
              (gpR (liftQFree_pair rfl (hmkSt_qf _ _ rfl)) fun ρ6 hp6 => by
                refine ⟨?_, CsmrTightOK.of_tr fun _ h => by cases h⟩; dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
                dsimp only [ckaAuxBundle, v5, v4, v3, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval]; simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp6.1.1.1.1.1.1).1.mono (Nat.le_succ kDone))
              (gpB (vSendC_gpost sampMacro queryMacro hk hans hHk _ _ _ _ _ _ _ rfl rfl rfl (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) rfl rfl rfl fun ρ7 hp7 => by peel ρ7 2; exact hp7.2.pGet_vpCap _)
                (gpO (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod VpT (CkaHdrCtTy ℓ Pt)))
                  (Qa := fun _ sc => VpCap (γvT := γvT) (svT := svT) (kDone + 1) sc.1 ∧ sc.2.2.2.1.1.length ≤ sessOpByteCap ℓ) rfl (fun ρ8 sc hp8 hsc => by peel ρ8 1; exact hp8.2 sc.1 sc.2 hsc)
                  (gpR (liftQFree_pair rfl (hmkSt_qf _ _ rfl)) fun ρ8 hp8 => by
                    refine ⟨?_, CsmrTightOK.of_tr fun _ h => by cases h⟩; dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
                    dsimp only [ckaAuxBundle, esMk, esG, v7, v6, v5, v4, v3, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval]; simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp8.1.1.1.1.1.1.1.1).1.mono (Nat.le_succ kDone))
                  (gpR (liftQFree_pair rfl (hmkSt_qf _ _ (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl))) fun ρ9 hp9 => by
                    have hsCap : GsC (kDone + 1) (envHd (envTl (envTl ρ9))) := hp9.1.1.2.mono (Nat.le_succ kDone)
                    refine ⟨?_, CsmrTightOK.of_tr fun hc h => by dsimp only [ckaAuxBundle, compilePureAuxExpr, mapVarAux, Expr.eval] at h; simp only [envGet_zero_eq_hd] at h; injection h with h; subst h; exact hp9.2.2⟩
                    dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
                    dsimp only [ckaAuxBundle, esMk, cRecordE, cGsMk, cGsSt, pSet, Expr.v0, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_zero, GsCap]; simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]
                    cases (envHd (envTl (envTl (envTl ρ9)))).1; exact ⟨hp9.2.1, hsCap.2⟩; exact ⟨hsCap.1, hp9.2.1⟩)))))
        · dsimp only [compilePureAuxComp]
          exact gpR (liftQFree_pair rfl (hmkSt_qf _ _ rfl)) fun ρ5 hp5 => by
            refine ⟨?_, CsmrTightOK.of_ch fun _ h => by cases h⟩; dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
            dsimp only [ckaAuxBundle, v4, v3, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval]; simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp5.1.1.1.1).1.mono (Nat.le_succ kDone)
      · dsimp only [compilePureAuxComp]
        exact gpB (deliverEC_gpost sampMacro queryMacro hk hHk (q + 1) maxForwardJumps (bucketAuthCfgEC 1 tL) _ _ rfl rfl fun ρ4 hp4 => by
            rcases ρ4 with _ | ⟨x, _⟩; refine ⟨?_, hDlIj.1 x hp4.2⟩; dsimp only [ckaAuxBundle, esG, v3, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_succ]; simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp4.1.1.1).1)
          (gpR (liftQFree_pair rfl (hmkSt_qf _ _ rfl)) fun ρ5 hp5 => by
            refine ⟨?_, CsmrTightOK.of_dl fun rr ep idx mo m' h => by dsimp only [ckaAuxBundle, compilePureAuxExpr, mapVarAux, Expr.eval] at h; simp only [envGet_zero_eq_hd] at h; exact hp5.2.2 rr ep idx mo m' h⟩
            dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]; dsimp only [ckaAuxBundle, compilePureAuxExpr, mapVarAux, Expr.eval]; simp only [envGet_zero_eq_hd]; exact hp5.2.1)
    · exact gpB (injectEC_gpost sampMacro queryMacro hk hHk (q + 1) (2 + 1) qep' (bucketAuthCfgEC 1 tL) hcfgInj _ _ rfl rfl fun ρ3 hp3 => by
          rcases ρ3 with _ | ⟨x, _⟩; refine ⟨?_, hDlIj.2 x hp3.2⟩; dsimp only [ckaAuxBundle, esG, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval, envGet_succ]; simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp3.1.1).1)
        (GPost.mapPost (gpEp (GPost.liftReE_inl (GPost.liftReE_inr (gpEq _ rfl
          (Post := fun _ out0 => ∀ rr ep idx mo m', out0 = some rr → rr = .inr (ep, idx, mo) → mo = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8)
          fun ρ4 hp4 => by peel ρ4 1; exact hp4.2.2))) (hijSt.conseq (fun ρ4 hp4 => by peel ρ4 1; exact hp4.2.1) (fun _ _ _ h => h)))
          fun _ _ _ ⟨⟨_, hx1, _, hx2, hrrOut⟩, hg⟩ => ⟨hg, by rw [hx1, hx2]; exact CsmrTightOK.of_ij hrrOut⟩)
  · dsimp only [compilePureAuxComp]
    exact gpI (gpR (liftQFree_pair rfl (hmkSt_qf _ _ rfl)) fun ρ2 hp2 => by
        refine ⟨?_, CsmrTightOK.of_cr fun _ h => by cases h⟩; dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
        dsimp only [ckaAuxBundle, v1, compilePureAuxExpr, mapVarAux, Expr.eval]; simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp2.1).1.mono (Nat.le_succ kDone))
      (gpB (hHk.2.2.2.2 kDone _ _ _ _ (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl) _ fun ρ2 hp2 => by
          dsimp only [ckaAuxBundle, pGet, cGsSt, esG, v1, Expr.v0, Expr.v1, compilePureAuxExpr, mapVarAux, Expr.eval]; simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp2.1).1.pGet_vpCap _)
        (gpO (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (CkaPsTy ℓ Pt))
          (Qa := fun _ st => st.2.2.2.2.2.2 ≤ kDone ∧ vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) st.2.2.2.2.2.2 st.2.2.2.1 ≤ kDone * maxForwardJumps) rfl
          (fun ρ3 st hp3 hst => by peel ρ3 1; exact hp3.2 st hst)
          (gpR (liftQFree_pair rfl (hmkSt_qf _ _ rfl)) fun ρ3 hp3 => by
            refine ⟨?_, CsmrTightOK.of_cr fun _ h => by cases h⟩; dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]
            dsimp only [ckaAuxBundle, esMk, esG, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval]; simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp3.1.1.1).1.mono (Nat.le_succ kDone))
          (gpR (liftQFree_pair rfl (hmkSt_qf _ _ (liftQFree_cka_of_hasNoOps sampMacro queryMacro _ rfl))) fun ρ4 hp4 => by
            dsimp only [compilePureAuxExpr, Expr.eval]; rw [hmkSt_eval]; dsimp only [esMk, compilePureAuxExpr, Expr.eval]
            exact ⟨gsCap_cAfterCorrE sampMacro queryMacro (q + 1) _ _ ρ4 (by dsimp only [ckaAuxBundle, esG, v3, v2, v1, compilePureAuxExpr, mapVarAux, Expr.eval]; simp only [envGet_succ_eq_tl, envGet_zero_eq_hd]; exact (hPre _ hp4.1.1.1).1.mono (Nat.le_succ kDone)),
              CsmrTightOK.of_cr fun st h => by dsimp only [ckaAuxBundle, compilePureAuxExpr, mapVarAux, Expr.eval] at h; simp only [envGet_zero_eq_hd] at h; injection h with h; subst h; exact ⟨hp4.2.1.trans (Nat.le_of_lt hkDone), hp4.2.2.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hkDone))⟩⟩)))

end BucketAuthGPost

private theorem active_redCKAAuth_idTightExtra {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (tL : Option ℕ) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam) (fun _ => True) 516 (fun _ => True)
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redCKAAuth tL) := by
  have hw0 := pos_of_ramWordWindow hWin; let B0 := (q + 1) * (maxForwardJumps + 1); let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hans := primAnsOk_cka_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  have hHk := (hooksCKAAll_tightOK (ℓ := ℓ) (B0 := B0) (n := n) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) ⟨true, tL, 0⟩).2.1
  refine active_ckaOrPrng_idTightExtra hWin hPt C K idOf Dh encPt encT decT lam (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam)
    (fun _ _ => wireQDom_cka_uncond hw0 _ _) (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0) M.sampMacro M.queryMacro (redCKAAuthBucketProg (q + 1) B0 1 qep' maxForwardJumps tL) (fun s => s.1.1) ?_ ?_
  · dsimp only [redCKAAuthBucketProg, compilePureAuxComp]; exact gpB (initCKAEStateC_gpost (idOf := idOf) ⟨true, tL, 0⟩ _) (gpR rfl fun ρ hp => by peel ρ 1; exact hp.2)
  · intro kDone hkDone t ht_qin
    change GPostRe _ _ (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp (ckaAuxBundle (W := CkaG Pt) (idOf := idOf) (B0 := B0) (I := ckaTargetIface ℓ Pt) M.sampMacro M.queryMacro) _)) _
    dsimp only [redCKAAuthBucketProg]
    exact gpB (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (CkaAuthHdlTupTy ℓ Pt))
      (Qa := fun _ tup => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) kDone tup.1.1 ∧ tup.2.2 = adaptQVal ((fig8SmCodec ℓ Pt).qenc t)) (gpR rfl fun ρ hp => by peel ρ 2; exact ⟨hp.1, hp.2⟩)
      (bucketAuthArmMatch_gpost hkDone tL (hooksCKABucketC B0 1 tL) hans hHk (stT := .prod (esTy (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)) ckaHsTy) (.opt .nat))
        Prod.fst (fun e v => .pair e (.fst (.snd (.var v)))) (fun _ _ h => by dsimp only [compilePureAuxExpr]; exact liftQFree_pair h rfl) (fun _ _ _ => rfl)
        t ht_qin (.snd (.snd (.var .zero))) rfl (fun ρ hp => by peel ρ 1; exact hp.2)
        (GPost.conseq (gpEp (gpEq _ (t := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (esTy (CkaVpTblTy ℓ Pt (.opt (.base .γ)) (.base .sig)) ckaHsTy))
          (Post := fun _ es => GsCap (γvT := .opt (.base .γ)) (svT := .base .sig) (kDone + 1) es.1) rfl fun ρ hp => by peel ρ 1; exact hp) gpT) (fun _ h => h) (fun _ _ _ h => h.1)))

set_option maxHeartbeats 600000 in
private theorem active_redPRNGAuth_idTightExtra {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (tL : Option ℕ) (t0 : ℕ) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam) (fun _ => True) 1024 (fun _ => True)
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redPRNGAuth tL t0) := by
  have hw0 := pos_of_ramWordWindow hWin; let B0 := (q + 1) * (maxForwardJumps + 1); let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  have hans := primAnsOk_prng_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  obtain ⟨hHkMain, hHkForged⟩ := hooksPRNGBucketAuthAll_tightOK (ℓ := ℓ) (B0 := B0) (L := q + 1) (qep := qep') (n := n) (C := C) (K := K) (idOf := idOf) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) tL t0
  refine active_ckaOrPrng_idTightExtra hWin hPt C K idOf Dh encPt encT decT lam (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam)
    (fun _ _ => wireQDom_prng_uncond hw0 hPt _ _) (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0) M.sampMacro M.queryMacro (redPRNGAuthBucketHybridProg (q + 1) B0 1 qep' maxForwardJumps tL t0) (fun s => s.1.1.1) ?_ ?_
  · dsimp only [redPRNGAuthBucketHybridProg, compilePureAuxComp]; exact gpB gpT (gpB (initPRNGBucketAuthEStateC_gpost (L := q + 1) (idOf := idOf) tL t0 _) (gpR rfl fun ρ hp => by peel ρ 2; exact hp.2))
  · intro kDone hkDone t ht_qin
    change GPostRe _ _ (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0 (compilePureAuxComp (ckaAuxBundle (W := PrngG Pt) (idOf := idOf) (B0 := B0) (I := prngTargetIface ℓ Pt) M.sampMacro M.queryMacro) _)) _
    dsimp only [redPRNGAuthBucketHybridProg]
    refine gpB (a := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (PbaHdlTupTy ℓ Pt))
      (Qa := fun _ tup => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) kDone tup.1.1 ∧ tup.2.2.2 = adaptQVal ((fig8SmCodec ℓ Pt).qenc t)) (gpR rfl fun ρ hp => by peel ρ 2; exact ⟨hp.1, hp.2⟩)
      (GPost.liftReC_ite gpT
        (bucketAuthArmMatch_gpost hkDone tL (hooksPRNGBucketAuthForgedHdrC (q + 1) B0 1 qep' tL t0) hans hHkForged
          (stT := PbaStage2RedEsTy ℓ Pt) (fun y => y.1.1) (fun e v => .pair (.pair e (.fst (.snd (.var v)))) (.fst (.snd (.snd (.var v)))))
          (fun _ _ h => by dsimp only [compilePureAuxExpr]; exact liftQFree_pair (liftQFree_pair h rfl) rfl) (fun _ _ _ => rfl)
          t ht_qin (.snd (.snd (.snd (.var .zero)))) rfl (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.1.2)
          (GPost.conseq (gpEp (gpEp (gpEq _ (t := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (PbaEsTy ℓ Pt))
            (Post := fun _ es => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) (kDone + 1) es.1) rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) gpT) gpT) (fun _ h => h) (fun _ _ _ h => h.1.1)))
        (bucketAuthArmMatch_gpost hkDone tL (hooksPRNGBucketAuthMainC (q + 1) B0 1 qep' tL t0) hans hHkMain
          (stT := PbaStage2RedEsTy ℓ Pt) (fun y => y.1.1) (fun e v => .pair (.pair e (.fst (.snd (.var v)))) (.fst (.snd (.snd (.var v)))))
          (fun _ _ h => by dsimp only [compilePureAuxExpr]; exact liftQFree_pair (liftQFree_pair h rfl) rfl) (fun _ _ _ => rfl)
          t ht_qin (.snd (.snd (.snd (.var .zero)))) rfl (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.1.2)
          (GPost.conseq (gpEp (gpEp (gpEq _ (t := mapTy (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (PbaEsTy ℓ Pt))
            (Post := fun _ es => GsCap (γvT := .base .γ) (svT := .opt (.base .sig)) (kDone + 1) es.1) rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp) gpT) gpT) (fun _ h => h) (fun _ _ _ h => h.1.1))))

private theorem dynTightExtra_of_clamped {ℓ w n qep q n_out : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (Ans : ReAns ℓ w Pt W C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin))
    (proj : CryptoVerification.LibsignalSession.Fig8CostedReds Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam → CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    {R_def : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hPair : Computational.Proofs.WordRAM.Session.DynSessionSlices.DynSinglePair idA idB R_def (proj (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8))
    (hAct : ∀ qep', IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans (fun _ => True) n_out (fun _ => True) (proj (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam qep' q)))
    (P : Prop) [Decidable P]
    (hClamp : proj (clampFig8CostedReds (q + 4 + 1) (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q) (dummyFig8CostedReds Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam)) =
      if P then proj (fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (q + 4 + 1) q) else dummyFig8SmRed ℓ C Dh encPt encT lam (withAtomicSmp I)) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam hI Ans (sessFig8QPred ℓ n) n_out (fun _ => True) (Computational.Proofs.WordRAM.Session.DynIdsCompile.dynFig8SingleRed R_def) :=
  (Fig8DynTightOutAndQDomDefs.DynSinglePair.to_dynFig8TightExtra hPair (clamped_fig8_cases ℓ C K idA idB Dh encPt encT decT lam qep q
    (fun F => IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans (fun _ => True) n_out (fun _ => True) (proj F))
    (fun _ => hAct _) (fun _ => hClamp ▸ QBase_ite P (fun _ => hAct _) (fun _ => IdFig8TightExtra.of_dummyFig8SmRed hWin C K Dh encPt encT decT lam hI Ans _ _ _)))).mono_in fun _ _ => trivial

/-- `#42` (`sessFig8QPred` input): `DynFig8TightExtra` for `dynFig8RedCKAAuth`. -/
theorem dynRedCKAAuth_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1)) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam)
      (sessFig8QPred ℓ n) 516 (fun _ => True)
      (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up htL)
  exact dynTightExtra_of_clamped hWin C K idA idB Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    (ckaCertAns C K Dh encPt encT decT lam) (fun F => F.redCKAAuth tL)
    (dynSinglePair_redCKAAuth C K idA idB Dh encPt encT decT lam qep q tL)
    (fun _ => active_redCKAAuth_idTightExtra hWin (ptLen_of_hPtF hPtF) C K (idsOf idA idB) Dh encPt encT decT lam tL)
    _ rfl

/-- `#43` (`sessFig8QPred` input): `DynFig8TightExtra` for `dynRedCKAPriv`. -/
theorem dynRedCKAPriv_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam)
      (sessFig8QPred ℓ n) 516 (fun _ => True)
      (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up hi, PLift.up htL)
  exact dynTightExtra_of_clamped hWin C K idA idB Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    (ckaCertAns C K Dh encPt encT decT lam) (fun F => F.redCKAPriv tL i)
    (dynSinglePair_redCKAPriv C K idA idB Dh encPt encT decT lam qep q tL i)
    (fun _ => active_redCKAPrivGen_idTightExtra hWin (ptLen_of_hPtF hPtF) C K (idsOf idA idB) Dh encPt encT decT lam tL false)
    _ rfl

/-- `#44` (`sessFig8QPred` input): `DynFig8TightExtra` for `dynFig8RedCKAPrivU`. -/
theorem dynRedCKAPrivU_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (ckaWireBij ℓ Pt) (ckaCertAns C K Dh encPt encT decT lam)
      (sessFig8QPred ℓ n) 516 (fun _ => True)
      (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up hi, PLift.up htL)
  exact dynTightExtra_of_clamped hWin C K idA idB Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    (ckaCertAns C K Dh encPt encT decT lam) (fun F => F.redCKAPrivU tL i)
    (dynSinglePair_redCKAPrivU C K idA idB Dh encPt encT decT lam qep q tL i)
    (fun _ => active_redCKAPrivGen_idTightExtra hWin (ptLen_of_hPtF hPtF) C K (idsOf idA idB) Dh encPt encT decT lam tL true)
    _ rfl

/-- `#45` (`sessFig8QPred` input): `DynFig8TightExtra` for `dynFig8RedPRNGAuth`. -/
theorem dynRedPRNGAuth_tightExtra {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    DynFig8TightExtra (n := n) (q := q) hWin C K idA idB Dh encPt encT decT lam
      (prngWireBij ℓ Pt) (prngCertAns C K Dh encPt encT decT lam)
      (sessFig8QPred ℓ n) 1024 (fun _ => True)
      (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) := by
  let _ := (PLift.up hℓ, PLift.up hW, PLift.up hLaw, PLift.up htL, PLift.up ht)
  exact dynTightExtra_of_clamped hWin C K idA idB Dh encPt encT decT lam (prngWireBij ℓ Pt)
    (prngCertAns C K Dh encPt encT decT lam) (fun F => F.redPRNGAuth tL t)
    (dynSinglePair_redPRNGAuth C K idA idB Dh encPt encT decT lam qep q tL t)
    (fun _ => active_redPRNGAuth_idTightExtra hWin (ptLen_of_hPtF hPtF) C K (idsOf idA idB) Dh encPt encT decT lam tL t)
    _ rfl

end Leaves42To45EngineGPost

end Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomCore
