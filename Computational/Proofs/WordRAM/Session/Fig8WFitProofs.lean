/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import fig8RedsInst appears in exported theorems
public import Computational.Proofs.SessionCostedHalt  -- proof-setup: allow-public-import clampFig8CostedReds and dummyFig8SmRed appear in exported theorems
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8WFitBase  -- proof-setup: allow-public-import fig8QIn and AllWFPaths appear in exported theorems
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sharedWF_f8, sharedWF_fs, sessionClassesAbs, and Fig8Slice types appear in exported theorems
public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import DslRedWFit and compileFig8Adv_congrW_at appear in exported theorems
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.RedCKA
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.BucketCKAEval
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeShallow
import ProofLib.Solvers
import Computational.Proofs.SessionCostedFig8.BucketFSAuthEvalHooks
import Computational.Proofs.SessionCostedFig8.BucketFSAuthEvalHooksB
import Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval
import Computational.Proofs.SessionCostedFig8.QuerySubsumes
import Computational.Proofs.SessionCostedFig8.RedCKAPrivUBridge
import Computational.Proofs.SessionCostedFig8.RedFSUniEval
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# Semantic `DslRedWFit` and `Fig8CongrW` Proofs for All 10 Figure 8 Reductions

Proves `OuterDFCongrW.DslRedWFit` at `fig8QIn` across all 10 Figure 8 reductions of
`(v1SessionRedsHaltedClamped ... 0 qep q).fig8` via one unified `GenHooksCWFit` engine
parameterized over `AllWFPathsB` (`AllWFPaths` / `AllWFPathsQ` / `AllWFPathsG`), together
with pure-DSL (`dslMaps`) and compiled (`compileFig8Reds.toMaps`) `Fig8CongrW`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow OracleRangeCodec)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun CKASamp ckaSig ckaOps ckaSchemeOps ckaIface
  ckaHdrTy ckaHdrCtTy ckaPsTy ckaPsDec ckaSMR ckaSMCodec)
open CryptoGames.PRFPRNG (FSHdrTag fsHdrRrEnc prngIface prngSMCodec fsaeadHeaderAdIface)
open CryptoGames.FSAEAD (fromAEADPRG skipKeys RatchetSenderState RatchetReceiverState ReceiveResult)
open CryptoGames.SM (isSomeE letE_eval pair_eval ite_eval not_eval some_eval orE pGet pSet
  maxN leN RecvResult partyEnc smRrDec)
open CryptoGames.SM.Engine (RSReach vpTy vpTblTy vpId vpRoot vpVS vpVR vpΓ vpTcur vpTcurNat
  vpMk vpSetVS vpSetVR vpSetΓ cRecPos cRecMsg cGsTy cGsSt cGsB cGsWin cGsEpoch cGsIdx cGsTL cGsTrans
  cGsChall cGsComp cGsMaxAcc cGsLeaks cGsCorrs cGsMk cGsSetWin cGsSetStP cGsInitE
  esTy esG esH esAbort esMk esSetG esSetH esSetAbort mkPartiesE realPartyE
  HooksC ConfigEC Policy modeCfgEC vSendStep1C vSendC vRecvStep1C vRecvC commitEC
  transmitEC challEC deliverEC injectEC corrEC implEC cEpMgmtE cRecordE cInTransitE
  cDeleteE cAcceptE cAfterCorrE cCorrAllowedE eval_bind eval_bind_ret)
open CryptoGames.SM.Construction (Mode Header ckaHsTy ckaBucketEsTy
  ckaStartSendC ckaStartRecvC ckaStartRecvAnsE ckaCommitC ckaRevealC hooksCKAC
  ckaStartSendUC ckaStartRecvUAnsE hooksCKAUC ckaStartRecvBucketAnsE hooksCKABucketC
  bucketAuthCfgEC initCKAEStateC redCKAPrivProg redCKAPrivUProg redCKAAuthBucketProg
  prngStartSendC prngStartRecvC prngCommitC prngRevealC hooksPRNGC abortedPartiesE
  initPRNGEStateC redPRNGPrivProg fsHsTy fsHsCache fsHsExt fsHsMk fsHsSetCache
  fsHsSetTrans fsHsSetSCorr fsHsSetExt fsHsEmptyE
  lookupFC extOfE rootFSC fsStartSendC fsStartRecvC fsFsSendC fsFsRecvC rangeListC
  unliftEntryE unliftVRE fsRevealC hooksFSC initFSEStateC implUniEC
  redFSPrivUniProg redFSPrivUniCoinProg fsClamp fsaeadMultiHeaderAdIface)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (
  prngBucketAuthHsTy prngBucketAuthStartSendC prngBucketAuthStartRecvC
  prngBucketAuthMainStartRecvC prngBucketAuthCommitC prngBucketAuthRevealC
  prngBucketAuthForgedHdrRevealC hooksPRNGBucketAuthC hooksPRNGBucketAuthMainC
  hooksPRNGBucketAuthForgedHdrC initPRNGBucketAuthEStateC redPRNGAuthBucketHybridProg
  prngBucketAuthStage2RedEsTy fsMultiBucketHsTy fsMultiBucketRedEsTy
  lookupMultiBucketFC rootFSMultiBucketAuthC fsMultiBucketAuthStartSendC
  fsMultiBucketAuthStartRecvC fsMultiBucketAuthFsSendC fsMultiBucketAuthFsRecvC
  rangeListBucketC unliftMultiBucketEntryE unliftMultiBucketVRE
  fsMultiBucketAuthRevealC hooksFSMultiBucketAuthC initFSMultiBucketAuthEStateC
  redFSAuthMultiBucketProg)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadAtomic aeadAtomicEnc fsAtomic fsAtomicB)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (lpubOfV_lpubV lpubV_lpubOfV
  lctOfV_lctV lctV_lctOfV fsSendStOfV_fsSendStV fsSendStV_fsSendStOfV
  fsRecvStOfV_fsRecvStV fsRecvStV_fsRecvStOfV)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow fig8RedsInst
  compileCkaAtomic compilePrngAtomic compileFsAtomic ckaPureAuxBundle prngPureAuxBundle
  fsPureAuxBundle ckaToFig8Adapters fSortCKA toDenCKA fig8SplitIn_eval ckaOpMacro_eval
  fig8AdaptQ_eval_cka fig8AdaptR_eval_cka ckaPureAuxBundle_query_eval
  prngPureAuxBundle_query_eval fsPureAuxBundle_samp_querySubsumes fsPureAuxBundle_query_eval
  querySubsumes_liftP_of_support_subset)
open Computational.Proofs.SessionCostedFig8.BundlesEval (fsAtomicB_receive_rsReach)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (substQueryComp
  substQueryRed substQueryComp_eval hybSessStTy routerStTy initRouterStExpr ensureSessInit
  initRealSessComp initSlotSessComp runLazyPubSess toFsTag routerQueryMacro
  fsaeadMultiAtomicIface fsMultiPureAuxBundle compileFsMultiAtomic realTrStep realChStep
  realCsStep realCrStep realDlStep realIjStep slotTrStep slotChStep slotCsStep slotCrStep
  slotDlStep slotIjStep slotOtccaImpl liftSlotHybStep liftFsCoinComp liftFsCoinComp_queries
  liftFsSlotComp liftNoQuerySlotComp_queries substQueryComp_queries_le evalEnvMap envId1
  envFst2 envSwapFst2 renId2 liftBaseSamp liftBaseSamp_queries stateT_run_lift
  comp_renameM_queries)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval (dslRouterImpl)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey SignalMessageProtoCodec
  maxForwardJumps)
open CryptoGames.LibsignalSM (Fig8Adv)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lPubOf lChainPRG)
open CryptoGames.Ratchet.LibsignalSim (Fig8C)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (Fig8CostedReds)
open CryptoVerification.LibsignalSpqrV1 (MlKem Bytes)
open CryptoVerification.E2E (idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedRaw_eq
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (SessPrimArgs CkaG PrngG FsG Fig8G sessionRAMTimeMax
  sessionWireMin fsQ)
open ReductionDsl (Sig Ty Expr Comp Env Ops Iface GameCodec CostedReduction handlerImpl
  lpubT lpubV lctV fsRrEnc fsRrDec PlainT ckaTargetIface prngTargetIface fsaeadHeaderIface
  fig8SmIface fig8SmCodec)
open Computational.Proofs.ReductionDsl.MacroLift (toVal)
open Computational.Proofs.SessionCostedFig8.QuerySubsumes (QuerySubsumes)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductions
  clampSessionCostedReductionFamily dummyFig8CostedReds)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_prod_len encode_bv8_list_len encode_bitvec_len
  encode_plain_len encode_salt32_len)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp Fig8RedParams
  SessRedParams fig8ToSessOps compileFig8Reds)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (fig8QOutBounds_clamped)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (Fig8UnliftSimHoles
  SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij ckaWireBij prngWireBij
  fsaeadHeaderWireBij fsHdrOfQ fsHdrToQ fsHdrAnsBack ckaTarget_fwdU prngTarget_fwdU
  fsaeadHeader_fwdU fig8Sm_fwdU)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8 sessionClassesAbs
  fsAnsCap fig8AnsCap NatLeavesLt sharedWF_fs sharedWF_f8 sharedWF_f8_dflt)
open Computational.Proofs.WordRAM.Session.MapsCongr (WFits Fig8CongrW advEqW_true_iff)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit dsl_congrW
  compileFig8Adv_congrW_at)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter (RouterStInv RouterRawAns
  routerQueryMacro_eval_same routerQueryMacro_step_raw)
open Computational.Proofs.WordRAM.Session.Fig8WFitBase (fig8QIn
  sessionClassesAbs_f8_allGameQueries sessionClassesAbs_f8_isQueryBoundP
  encode_nat_len_le_124_of_lt_two_pow_60 lPubOf_protoSignalCodec_encode_le
  fig8QIn_dl_bounds fig8QIn_ij_bounds fig8QIn_tr_msg_len fig8QIn_ch_msg_len
  encode_skippedKeys_len_lower vrSkippedSum vrSkippedSum_succ_of_none sharedWF_f8_default
  sharedWF_f8_tr_some sharedWF_f8_ch_some sharedWF_f8_dl_rejected sharedWF_f8_ij_rejected
  sharedWF_f8_dl_accepted sharedWF_f8_ij_accepted sharedWF_f8_cr_of_skSum
  encode_hdr_ct_short_le short_ct_le_fig8AnsCap_tr short_ct_le_fig8AnsCap_ch
  AllWFPathsB AllWFPaths AllWFPathsQ AllWFPathsG allWFPathsB_ret allWFPathsB_ite
  allWFPathsB_caseOpt allWFPathsB_caseSum allWFPathsB_handlerImpl_inr allWFPathsG_bind
  allWFPathsQ_noQuery_true allWFPathsQ_sample_true compilePureAuxRed_allWFPathsB
  dslRedWFit_guardRed_pos dslRedWFit_dummyFig8SmRed dslRedWFit_compilePureAuxRed
  DslRedWFit.of_allWFPaths fig8RedsInst_challSim_dslRedWFit fig8RedsInst_privRedB_dslRedWFit)

namespace Computational.Proofs.WordRAM.Session.Fig8WFitProofs

local macro "ewf " e:term : tactic => `(tactic| (
  dsimp only [esMk, esG, esH, esSetG, esSetH, esSetAbort, cGsSt, cRecPos,
    vpMk, vpId, vpRoot, vpVR, vpTcurNat, vpTcur, fsHsSetSCorr, fsHsSetExt, fsHsMk,
    fsHsCache, fsHsExt, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    Env.get_cons_zero, Env.get_cons_succ];
  exact $e))

local syntax "dsimp_ev" (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| dsimp_ev) =>
    `(tactic| dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      Expr.v6, Expr.v7, Env.get_cons_zero, Env.get_cons_succ])
  | `(tactic| dsimp_ev $loc:location) =>
    `(tactic| dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      Expr.v6, Expr.v7, Env.get_cons_zero, Env.get_cons_succ] $loc)

/-! ## 1. Shared CKA/FS Abbreviations, Atomic FS Fit, and `sharedWF_fs` Extractors -/

abbrev PtFixed (Pt : Type) [BitCodec Pt] : Prop :=
  ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k

structure F8Bnd (Pt : Type) [BitCodec Pt] (ℓ w n qep q : ℕ) : Prop where
  ptFixed : PtFixed Pt
  win : RAMWordWindow w
  hℓ : ℓ < 10 ^ 6
  hq32 : 2 * (q + 1) + 25002 < 2 ^ 32
  hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n

abbrev BV := BitVec 256
abbrev CkaDDH (Pt : Type) := CryptoGames.CKA.DDH.State BV Pt
abbrev SsT := RatchetSenderState BV
abbrev RsT := RatchetReceiverState BV BV
abbrev skippedLen (o : Option RsT) : ℕ :=
  match o with | none => 0 | some rs => rs.skippedKeys.length
abbrev MsgT (ℓ : ℕ) := LibsignalMsgPublicPart × Plain ℓ
abbrev CtT := ℕ × LibsignalCiphertextWithSalt32

abbrev CkaSig (ℓ : ℕ) (Pt : Type) : Sig :=
  ckaSig BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
abbrev CkaHdrT (ℓ : ℕ) (Pt : Type) :=
  ckaHdrTy BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
abbrev CkaHdrCtT (ℓ : ℕ) (Pt : Type) :=
  ckaHdrCtTy BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
abbrev CkaPsT (ℓ : ℕ) (Pt : Type) :=
  ckaPsTy BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
abbrev CkaSmRT (ℓ : ℕ) (Pt : Type) :=
  ckaSMR BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
abbrev CkaSmCd (ℓ : ℕ) (Pt : Type) :=
  ckaSMCodec BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
abbrev PrngSmCd (ℓ : ℕ) (Pt : Type) :=
  prngSMCodec BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
abbrev CkaIf (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  ckaIface BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
    ($ᵗ BV) ($ᵗ BV) ($ᵗ BV) ($ᵗ Pt) ($ᵗ BV)
abbrev PrngIf (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  prngIface BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
    ($ᵗ BV) ($ᵗ BV) ($ᵗ BV) ($ᵗ Pt) ($ᵗ BV)
abbrev FsHdrIf (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  fsaeadHeaderAdIface BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
    ($ᵗ BV) ($ᵗ BV) ($ᵗ BV) ($ᵗ Pt) ($ᵗ BV)
abbrev FsMultiHdrIf (ℓ : ℕ) (Pt : Type) [SampleableType Pt]
    (sampBV : ProbComp BV := $ᵗ BV) :=
  fsaeadMultiHeaderAdIface BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
    sampBV sampBV sampBV ($ᵗ Pt) sampBV
abbrev GenVpT (ℓ : ℕ) (Pt : Type) (γvT svT ssvT rsvT : Ty (CkaSig ℓ Pt)) :
    Ty (CkaSig ℓ Pt) :=
  @vpTblTy BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT γvT svT ssvT rsvT
abbrev GenGsT (ℓ : ℕ) (Pt : Type) (γvT svT ssvT rsvT : Ty (CkaSig ℓ Pt)) :
    Ty (CkaSig ℓ Pt) :=
  cGsTy (GenVpT ℓ Pt γvT svT ssvT rsvT)
abbrev VpTblT (ℓ : ℕ) (Pt : Type) (γvT svT : Ty (CkaSig ℓ Pt)) : Ty (CkaSig ℓ Pt) :=
  GenVpT ℓ Pt γvT svT (.base .ss) (.base .rs)
abbrev CkaVpT (ℓ : ℕ) (Pt : Type) := VpTblT ℓ Pt (.opt (.base .γ)) (.base .sig)
abbrev PrngVpT (ℓ : ℕ) (Pt : Type) := VpTblT ℓ Pt (.base .γ) (.opt (.base .sig))
abbrev FsVpT (ℓ : ℕ) (Pt : Type) :=
  GenVpT ℓ Pt (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs))
abbrev MbSsvT (ℓ : ℕ) (Pt : Type) : Ty (CkaSig ℓ Pt) := .sum (.base .ss) .nat
abbrev MbRsvT (ℓ : ℕ) (Pt : Type) : Ty (CkaSig ℓ Pt) := .sum (.base .rs) .nat
abbrev MbVpT (ℓ : ℕ) (Pt : Type) :=
  GenVpT ℓ Pt (.base .γ) (.base .sig) (MbSsvT ℓ Pt) (MbRsvT ℓ Pt)
abbrev CkaHsT (ℓ : ℕ) (Pt : Type) : Ty (CkaSig ℓ Pt) :=
  @ckaHsTy BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
abbrev PbaHsT (ℓ : ℕ) (Pt : Type) : Ty (CkaSig ℓ Pt) :=
  @prngBucketAuthHsTy BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
abbrev FsHsT (ℓ : ℕ) (Pt : Type) : Ty (CkaSig ℓ Pt) :=
  @fsHsTy BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT
abbrev MbHsT (ℓ : ℕ) (Pt : Type) : Ty (CkaSig ℓ Pt) :=
  @fsMultiBucketHsTy BV (CkaDDH Pt) BV Pt Pt BV BV BV SsT RsT (MsgT ℓ) CtT

section SmallHelpers

theorem opt_none_ne_some {α : Type} {x : α} (h : (none : Option α) = some x) : False := by
  cases h

theorem opt_some_ne_none {α : Type} {x : α} (h : (some x : Option α) = none) : False := by
  cases h

theorem opt_some_none_ne_some_some {α : Type} {x : α}
    (h : (some none : Option (Option α)) = some (some x)) : False := by
  cases h

theorem eq_of_ite_some_none {α : Type} {c : Bool} {x y : α}
    (h : (if c = true then some x else none) = some y) : x = y := by
  cases c; cases h; injection h

theorem ite_none_some_eq_some {α : Type} {P : Prop} {inst : Decidable P} {x y : α}
    (h : @ite (Option α) P inst none (some x) = some y) : ¬ P ∧ x = y := by
  cases inst with
  | isFalse hP => injection h with h; exact ⟨hP, h⟩
  | isTrue _ => cases h

theorem ite_none_some_eq_none {α : Type} {P : Prop} {inst : Decidable P} {x : α}
    (h : @ite (Option α) P inst none (some x) = none) : P := by
  cases inst with
  | isFalse _ => cases h
  | isTrue hP => exact hP

theorem eq_some_some_of_ite_true {α : Type} {b : Bool} {t : Option (Option α)} {x : α}
    (h : (if b = true then t else some none) = some (some x)) : t = some (some x) := by
  cases b; cases h; exact h

theorem ite_eq_function_update {α : Type} (f : ℕ → α) (i : ℕ) (v : α) :
    (fun j => if j = i then v else f j) = Function.update f i v := by
  funext j; by_cases hj : j = i <;> simp [Function.update, hj]

theorem ite_eq_function_update_inst {α : Type} {idx : ℕ} {acc : ℕ → α} {v1 v2 : α}
    {inst : ∀ j, Decidable (j = idx)} (hv : v1 = v2) :
    (fun j => @ite α (j = idx) (inst j) v1 (acc j)) = Function.update acc idx v2 := by
  subst hv; funext j
  cases inst j with
  | isFalse hne => exact (Function.update_of_ne hne v1 acc).symm
  | isTrue heq => subst heq; exact (Function.update_self j v1 acc).symm

theorem foldr_sublist {α : Type} (step : α → List α → List α)
    (hstep : ∀ a acc x, x ∈ step a acc → x = a ∨ x ∈ acc) :
    ∀ (l : List α) {x : α}, x ∈ l.foldr step [] → x ∈ l
  | [], _, hx => by cases hx
  | a :: rest, x, hx => by
      dsimp only [List.foldr] at hx
      rcases hstep a (rest.foldr step []) x hx with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (foldr_sublist step hstep rest hrest)

theorem mem_if_cons_or {α : Type} {P : Prop} [Decidable P] {a x : α} {acc : List α}
    (hx : x ∈ if P then a :: acc else acc) : x = a ∨ x ∈ acc := by
  by_cases h : P <;> simp only [h, ↓reduceIte] at hx
  · exact List.mem_cons.mp hx
  · exact Or.inr hx

theorem foldr_update_none_or_apply {α : Type} (f : ℕ → Option α) :
    ∀ (xs : List ℕ) (ep : ℕ),
      (xs.foldr (fun idx acc => Function.update acc idx (f idx)) (fun _ => none)) ep = none ∨
        (xs.foldr (fun idx acc => Function.update acc idx (f idx)) (fun _ => none)) ep = f ep
  | [], _ => Or.inl rfl
  | idx :: rest, ep => by
      dsimp only [List.foldr]
      by_cases h : ep = idx
      · subst h; rw [Function.update_self]; exact Or.inr rfl
      · rw [Function.update_of_ne h]; exact foldr_update_none_or_apply f rest ep

theorem sum_map_le_sum_map {α : Type} {f g : α → ℕ} :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => le_rfl
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons]
      have hx := h x List.mem_cons_self
      have hxs := sum_map_le_sum_map xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      omega

theorem pSet_eval {S' : Sig} {O' : Ops S'} {Γ' τ}
    (mE : Expr O' Γ' (.prod τ τ)) (pE : Expr O' Γ' .bool) (vE : Expr O' Γ' τ) (ρ : Env Γ') :
    (pSet mE pE vE).eval ρ =
      if pE.eval ρ then ((mE.eval ρ).1, vE.eval ρ) else (vE.eval ρ, (mE.eval ρ).2) := by
  unfold pSet; rw [letE_eval, pair_eval, pair_eval, ite_eval]
  dsimp_ev
  cases pE.eval ρ <;> rfl

theorem pGet_eval_ite {S' : Sig} {O' : Ops S'} {Γ t}
    (m : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) (ρ : Env Γ) :
    (pGet m p).eval ρ = if p.eval ρ then (m.eval ρ).2 else (m.eval ρ).1 := by
  unfold pGet; rw [letE_eval, pair_eval, ite_eval]; cases (p.eval ρ : Bool) <;> rfl

theorem orE_eval_eq_false {S' : Sig} {O' : Ops S'} {Γ}
    {a b : Expr O' Γ .bool} {ρ : Env Γ}
    (h : (orE a b).eval ρ = false) : a.eval ρ = false ∧ b.eval ρ = false := by
  dsimp only [orE, Expr.eval] at h; cases ha : a.eval ρ <;> simp_all

theorem maxN_eval_le {S' : Sig} {O' : Ops S'} {Γ'}
    (aE bE : Expr O' Γ' .nat) (ρ : Env Γ') {M : ℕ}
    (ha : aE.eval ρ ≤ M) (hb : bE.eval ρ ≤ M) : (maxN aE bE).eval ρ ≤ M := by
  unfold maxN leN; rw [letE_eval, pair_eval, ite_eval, not_eval]
  dsimp only [Ty.denote] at ha hb ⊢; dsimp_ev at ha hb ⊢
  by_cases h : bE.eval ρ < aE.eval ρ <;> simp [h] <;> omega

theorem eval_caseSum_gb {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} {Γ' : List (Ty S')} {a b c : Ty S'}
    (e : Expr O' Γ' (.sum a b)) (l : Comp O' I' (a :: Γ') c) (r : Comp O' I' (b :: Γ') c)
    (ρ : Env Γ') :
    (Comp.caseSum e l r).eval ρ =
      match e.eval ρ with | .inl x => l.eval (.cons x ρ) | .inr y => r.eval (.cons y ρ) := rfl

theorem le_qk_lt_two_pow_60 {x q k : ℕ} (hx : x ≤ q - k)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) : x < 2 ^ 60 := lt_of_le_of_lt hx (by omega)

theorem le_m1_lt_two_pow_60 {x m q : ℕ} (hx : x ≤ m + 1) (hm : m < q)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) : x < 2 ^ 60 := lt_of_le_of_lt hx (by omega)

theorem q1_jumps_lt_two_pow_60 {q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    (q + 1) * (maxForwardJumps + 1) < 2 ^ 60 := by
  unfold maxForwardJumps
  have hq : q + 1 < 2 ^ 32 := by omega
  have h25k : 25001 < 2 ^ 28 := by decide
  have hmul : (q + 1) * 25001 < 2 ^ 32 * 2 ^ 28 := Nat.mul_lt_mul'' hq h25k
  omega

theorem min_rawIdx_B0_lt60 {rawIdx B0 q : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hB0 : B0 ≤ (q + 1) * (maxForwardJumps + 1)) :
    min rawIdx B0 < 2 ^ 60 :=
  lt_of_le_of_lt ((Nat.min_le_right _ _).trans hB0) (q1_jumps_lt_two_pow_60 hq32)

theorem liftP_congr {ι : Type} {T : OracleSpec.{0, 0} ι} {S₁' S₂' : Sig}
    (I₂ : Iface S₂' T) (I₁ : Iface S₁' T) (hFwdU : ∀ n, I₂.fwdU n = I₁.fwdU n)
    {α : Type} (p : ProbComp α) : I₂.liftP p = I₁.liftP p := by
  unfold Iface.liftP; rw [funext hFwdU]

theorem aeadAtomicEnc_ser_len_le {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (seed : BV)
    (a : (ℕ × Header Pt) × LibsignalMsgPublicPart) (m : Plain ℓ) :
    ((aeadAtomicEnc C ℓ encT idOf seed a m).1.1).length ≤ 2 * ℓ + 768 := by
  unfold aeadAtomicEnc; dsimp only
  refine (List.length_take_le' _ _).trans ((List.length_take_le _ _).trans ?_)
  omega

theorem fsAtomicB_send_step {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B0 : ℕ) (ss : SsT)
    (hdr : Header Pt) (pm : MsgT ℓ) :
    ((fsAtomicB C ℓ encT idOf B0).send ss hdr pm).1.lastIndex = ss.lastIndex + 1 ∧
      ((fsAtomicB C ℓ encT idOf B0).send ss hdr pm).2.1 = ss.lastIndex + 1 ∧
      ((fsAtomicB C ℓ encT idOf B0).send ss hdr pm).2.2.1.1.length ≤ 2 * ℓ + 768 := by
  dsimp only [fsAtomicB, fsAtomic, fromAEADPRG, CryptoGames.AEADScheme.movePubPartToAD]
  exact ⟨rfl, rfl, aeadAtomicEnc_ser_len_le C ℓ encT idOf _ _ _⟩

theorem fsAtomicB_send_wfit {Pt : Type} [BitCodec Pt] {ℓ q n : ℕ}
    (hPtFixed : PtFixed Pt)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (B0 : ℕ)
    (ss : SsT) (hdr : Header Pt)
    (pm : MsgT ℓ)
    (hhdr60 : hdr.1 < 2 ^ 60) (hnext60 : ss.lastIndex + 1 < 2 ^ 60) :
    let out := (fsAtomicB C ℓ encT idOf B0).send ss hdr pm
    out.1.lastIndex = ss.lastIndex + 1 ∧
      out.2.1 < 2 ^ 60 ∧
      (BitCodec.encode (some (hdr, out.2))).length ≤ fig8AnsCap ℓ q n .tr ∧
      (BitCodec.encode (some (hdr, out.2))).length ≤ fig8AnsCap ℓ q n .ch := by
  have hSend := fsAtomicB_send_step C ℓ encT idOf B0 ss hdr pm
  have hidx60 : ((fsAtomicB C ℓ encT idOf B0).send ss hdr pm).2.1 < 2 ^ 60 := by
    rw [hSend.2.1]; exact hnext60
  rcases hpair : ((fsAtomicB C ℓ encT idOf B0).send ss hdr pm).2 with ⟨cIdx, wsc⟩
  rw [hpair] at hidx60
  have hwsc : wsc.1.1.length ≤ 2 * ℓ + 768 := by have := hSend.2.2; rwa [hpair] at this
  have hshort := encode_hdr_ct_short_le hPtFixed hhdr60 hidx60 hwsc
  exact ⟨hSend.1, by rw [hpair]; exact hidx60,
    by rw [hpair]; exact hshort.trans short_ct_le_fig8AnsCap_tr,
    by rw [hpair]; exact hshort.trans short_ct_le_fig8AnsCap_ch⟩

theorem fsAtomicB_initSender_lastIndex {Pt : Type} (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (B0 : ℕ) (kVal : BV) :
    ((fsAtomicB C ℓ encT idOf B0).initSender kVal).lastIndex = 0 := rfl

theorem fsAtomicB_initReceiver_skippedKeys {Pt : Type} (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (B0 : ℕ) (kVal : BV) :
    ((fsAtomicB C ℓ encT idOf B0).initReceiver kVal).skippedKeys.length = 0 := rfl

theorem fsAtomicB_initReceiver_rsReach {Pt : Type} (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (B0 : ℕ) (kVal : BV) :
    RSReach maxForwardJumps 0 ((fsAtomicB C ℓ encT idOf B0).initReceiver kVal) :=
  RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps kVal

theorem skipKeys_index_bound {G : ℕ → PRGScheme BV (BV × BV)} :
    ∀ (cnt : ℕ) (ck : BV) (idx : ℕ) (acc : List (ℕ × BV)) {B : ℕ},
      idx + cnt < B → (∀ kv ∈ acc, kv.1 < B) →
      ∀ kv ∈ (skipKeys G cnt ck idx acc).2, kv.1 < B
  | 0, _, _, acc, _, _, hacc, kv, hkv => hacc kv hkv
  | cnt + 1, ck, idx, acc, B, hB, hacc, kv, hkv => by
      dsimp only [skipKeys] at hkv
      refine skipKeys_index_bound cnt _ (idx + 1) _ (by omega) (fun kv' hkv' => ?_) kv hkv
      rcases List.mem_cons.mp hkv' with rfl | hmem
      · dsimp only; omega
      · exact hacc kv' hmem

/-- Unified `fsAtomicB.receive` step lemma: derives skipped-key growth, plaintext encoding bound,
and (for any bound `B`) upper-bound propagation on `lastIndex` and `skippedKeys`. -/
theorem fsAtomicB_receive_core {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B0 : ℕ)
    {v v' : RsT}
    {hdr : Header Pt} {cIdx : ℕ} {wsc : LibsignalCiphertextWithSalt32}
    {rawIdx : ℕ} {pm : MsgT ℓ}
    (hrec : (fsAtomicB C ℓ encT idOf B0).receive v hdr (cIdx, wsc) = some (v', rawIdx, pm)) :
    v'.skippedKeys.length ≤ v.skippedKeys.length + maxForwardJumps ∧
      (BitCodec.encode pm).length ≤ 9 * wsc.1.1.length + 8 * ℓ + 291 ∧
      ∀ B, v.lastIndex < B → (∀ kv ∈ v.skippedKeys, kv.1 < B) →
        v'.lastIndex < B + (maxForwardJumps + 1) ∧
          ∀ kv ∈ v'.skippedKeys, kv.1 < B + (maxForwardJumps + 1) := by
  have htake_len : (v.skippedKeys.take B0).length ≤ v.skippedKeys.length :=
    List.length_take_le' _ _
  have hmsg : (BitCodec.encode pm).length ≤ 9 * wsc.1.1.length + 8 * ℓ + 291 := by
    have hpub : lPubOf protoSignalCodec wsc = some pm.1 := by
      dsimp only [fsAtomicB, fsAtomic, fromAEADPRG, CryptoGames.AEADScheme.movePubPartToAD] at hrec
      rcases hlk : (v.skippedKeys.take B0).lookup cIdx with _ | key <;>
        (rw [hlk] at hrec; dsimp only at hrec; try split_ifs at hrec) <;>
        (rcases hlp : lPubOf protoSignalCodec wsc with _ | pub <;> rw [hlp] at hrec <;> dsimp only at hrec
         · cases hrec
         · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hrec
           obtain ⟨_, ⟨_, _, rfl⟩, _, _, rfl⟩ := hrec; rfl)
    have h1 := lPubOf_protoSignalCodec_encode_le hpub
    rw [encode_prod_len (p := pm), encode_plain_len]; omega
  dsimp only [fsAtomicB, fsAtomic, fromAEADPRG] at hrec
  rcases hlk : (v.skippedKeys.take B0).lookup cIdx with _ | key
  · rw [hlk] at hrec; split_ifs at hrec with hbad
    have hnot := not_or.mp hbad
    rcases hdec : ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)).dec
        ((lChainPRG C.F (cIdx - 1)).gen
          (skipKeys (lChainPRG C.F) (cIdx - v.lastIndex - 1) v.chainKey v.lastIndex
            (v.skippedKeys.take B0)).1).2 (cIdx, hdr) wsc with _ | m'
    · rw [hdec] at hrec; cases hrec
    · rw [hdec] at hrec; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
      obtain ⟨rfl, -, -⟩ := hrec; dsimp only
      refine ⟨by rw [Computational.Proofs.ReductionDsl.Fig8Atomic.skipKeys_length]; omega, hmsg,
        fun B hlast hsk => ⟨by omega, fun kv hkv =>
          skipKeys_index_bound (cIdx - v.lastIndex - 1) v.chainKey v.lastIndex
            (v.skippedKeys.take B0) (by omega)
            (fun kv' hkv' => lt_trans (hsk kv' (List.mem_of_mem_take hkv')) (by omega)) kv hkv⟩⟩
  · rw [hlk] at hrec; dsimp only at hrec
    rcases hdec : ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec)).dec
        key (cIdx, hdr) wsc with _ | m'
    · rw [hdec] at hrec; cases hrec
    · rw [hdec] at hrec; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
      obtain ⟨rfl, -, -⟩ := hrec; dsimp only
      exact ⟨((List.length_filter_le _ _).trans htake_len).trans (Nat.le_add_right _ _), hmsg,
        fun B hlast hsk => ⟨by omega, fun kv hkv =>
          lt_trans (hsk kv (List.mem_of_mem_take (List.mem_of_mem_filter hkv))) (by omega)⟩⟩

theorem fsAtomicB_receive_wfit {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B0 m : ℕ)
    {v v' : RsT}
    {hdr : Header Pt} {cIdx : ℕ} {wsc : LibsignalCiphertextWithSalt32}
    {rawIdx : ℕ} {pm : MsgT ℓ}
    (hv : RSReach maxForwardJumps m v)
    (hrec : (fsAtomicB C ℓ encT idOf B0).receive v hdr (cIdx, wsc) = some (v', rawIdx, pm)) :
    rawIdx ≤ (m + 1) * (maxForwardJumps + 1) ∧ RSReach maxForwardJumps (m + 1) v' ∧
      v'.skippedKeys.length ≤ v.skippedKeys.length + maxForwardJumps ∧
      (BitCodec.encode pm).length ≤ 9 * wsc.1.1.length + 8 * ℓ + 291 := by
  obtain ⟨hraw, hrs'⟩ := fsAtomicB_receive_rsReach C ℓ encT idOf B0 m hv hrec
  obtain ⟨hsk, hpm, _⟩ := fsAtomicB_receive_core C ℓ encT idOf B0 hrec
  exact ⟨hraw, hrs', hsk, hpm⟩

theorem fsAtomicB_receive_ext_wfit {Pt : Type} (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (B0 B : ℕ)
    {v v' : RsT}
    {hdr : Header Pt} {cIdx : ℕ} {wsc : LibsignalCiphertextWithSalt32}
    {rawIdx : ℕ} {pm : MsgT ℓ}
    (hlast : v.lastIndex < B) (hsk : ∀ kv ∈ v.skippedKeys, kv.1 < B)
    (hrec : (fsAtomicB C ℓ encT idOf B0).receive v hdr (cIdx, wsc) = some (v', rawIdx, pm)) :
    v'.lastIndex < B + (maxForwardJumps + 1) ∧
      (∀ kv ∈ v'.skippedKeys, kv.1 < B + (maxForwardJumps + 1)) ∧
      v'.skippedKeys.length ≤ v.skippedKeys.length + maxForwardJumps ∧
      (BitCodec.encode pm).length ≤ 9 * wsc.1.1.length + 8 * ℓ + 291 := by
  obtain ⟨hsk', hpm, hB⟩ := fsAtomicB_receive_core C ℓ encT idOf B0 hrec
  obtain ⟨hl', hskB⟩ := hB B hlast hsk
  exact ⟨hl', hskB, hsk', hpm⟩

theorem fsRange_eqRec_eq {Pt : Type} [SampleableType Pt] {ℓ : ℕ}
    {t₁ t₂ : (FsG Pt ℓ).Domain} (h : t₁ = t₂) (y : (FsG Pt ℓ).Range t₁) :
    HEq (Eq.rec (motive := fun q _ => (FsG Pt ℓ).Range q) y h) y := by
  cases h; exact HEq.rfl

theorem sharedWF_fs_cs_some {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {ss : SsT}
    (h : sharedWF_fs Pt ℓ w n q (.inl (.inl (.inl (.inr ())))) (some ss)) :
    ss.lastIndex < 2 ^ 58 := by
  have hnl := h.2.2 .cs () rfl
  dsimp only [fsaeadHeaderIface, fsHdrAnsBack, Option.map, ReductionDsl.fsSendStV,
    NatLeavesLt] at hnl
  exact hnl.2

theorem sharedWF_fs_cr_some {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {ss : SsT}
    {rs : RsT}
    (h : sharedWF_fs Pt ℓ w n q (.inl (.inl (.inr ()))) (some (ss, rs))) :
    ss.lastIndex < 2 ^ 58 ∧ rs.lastIndex < 2 ^ 58 ∧
      (∀ kv ∈ rs.skippedKeys, kv.1 < 2 ^ 58) ∧
      rs.skippedKeys.length ≤ 260112 * (q + 2) := by
  have hnl := h.2.2 .cr () rfl
  dsimp only [fsaeadHeaderIface, fsHdrAnsBack, Option.map, ReductionDsl.fsSendStV,
    ReductionDsl.fsRecvStV, NatLeavesLt] at hnl
  have hlen := h.2.1
  dsimp only [fsHdrOfQ, fsAnsCap, OracleRangeCodec.codec] at hlen
  change (BitCodec.encode (some (ss, rs))).length ≤ 2 ^ 25 * (fsQ q + 1) at hlen
  rw [encode_option_some_len, encode_prod_len (p := (ss, rs))] at hlen
  have hrs0 : BitCodec.encode rs = BitCodec.encode (rs.chainKey, rs.lastIndex, rs.skippedKeys) := rfl
  rw [hrs0, encode_prod_len, encode_prod_len] at hlen; dsimp only at hlen
  have hlow := encode_skippedKeys_len_lower rs.skippedKeys
  have hfsQ : fsQ q + 1 ≤ 2 * (q + 2) := by
    unfold fsQ; have := Nat.min_le_right (2 * q) (q + 2); omega
  have hcap : 2 ^ 25 * (fsQ q + 1) ≤ 67108864 * (q + 2) := by clear * - hfsQ; bound_solve
  exact ⟨hnl.1.2, hnl.2.2.1, fun kv hkv => (hnl.2.2.2 kv hkv).1, by nlinarith⟩

theorem sharedWF_fs_tr_some {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {hdr : Header Pt} {pm : MsgT ℓ} {ct : CtT}
    (h : sharedWF_fs Pt ℓ w n q (.inl (.inl (.inl (.inl (.inl (hdr, pm)))))) (some ct)) :
    ct.1 < 2 ^ 58 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  let x := (hdr, (lpubV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2))
  have hxEq : (.inl (.inl (.inl (.inl (.inl (hdr, pm))))) : (FsG Pt ℓ).Domain) = fsHdrToQ ℓ Pt .tr x := by
    dsimp only [fsHdrToQ, x]; rw [lpubOfV_lpubV]
  have hnl := h.2.2 .tr x hxEq
  rw [show fsHdrAnsBack ℓ Pt .tr x (hxEq ▸ some ct) = Option.map lctV (some ct) from
    congrArg (Option.map lctV) (eq_of_heq (fsRange_eqRec_eq hxEq (some ct)))] at hnl
  exact ⟨hnl.1, h.2.1⟩

theorem sharedWF_fs_ch_some {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {hdr : Header Pt} {pms : MsgT ℓ × MsgT ℓ} {ct : CtT}
    (h : sharedWF_fs Pt ℓ w n q (.inl (.inl (.inl (.inl (.inr (hdr, pms)))))) (some ct)) :
    ct.1 < 2 ^ 58 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  let x := (hdr, ((lpubV (ℓ := ℓ) (Pt := Pt) pms.1.1, pms.1.2), (lpubV (ℓ := ℓ) (Pt := Pt) pms.2.1, pms.2.2)))
  have hxEq : (.inl (.inl (.inl (.inl (.inr (hdr, pms))))) : (FsG Pt ℓ).Domain) = fsHdrToQ ℓ Pt .ch x := by
    dsimp only [fsHdrToQ, x]; rw [lpubOfV_lpubV, lpubOfV_lpubV]
  have hnl := h.2.2 .ch x hxEq
  rw [show fsHdrAnsBack ℓ Pt .ch x (hxEq ▸ some ct) = Option.map lctV (some ct) from
    congrArg (Option.map lctV) (eq_of_heq (fsRange_eqRec_eq hxEq (some ct)))] at hnl
  exact ⟨hnl.1, h.2.1⟩

theorem sharedWF_fs_recv_accepted_len {ℓ n msgIdx : ℕ} {mo' : Option (MsgT ℓ)}
    (hlen : (BitCodec.encode (some (ReceiveResult.accepted msgIdx mo'))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25) :
    ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  intro pm hpm; subst hpm; rw [encode_option_some_len] at hlen
  have hrr : BitCodec.encode (ReceiveResult.accepted msgIdx (some pm)) =
      BitCodec.encode (some (msgIdx, some pm)) := rfl
  rw [hrr, encode_option_some_len, encode_prod_len, encode_option_some_len] at hlen
  dsimp only at hlen; omega

theorem sharedWF_fs_recv_accepted {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {hdr : Header Pt} {c : CtT} {msgIdx : ℕ} {mo' : Option (MsgT ℓ)} (isIj : Bool)
    (h : match isIj with
      | false => sharedWF_fs Pt ℓ w n q (.inl (.inr (hdr, c))) (some (ReceiveResult.accepted msgIdx mo'))
      | true => sharedWF_fs Pt ℓ w n q (.inr (hdr, c)) (some (ReceiveResult.accepted msgIdx mo'))) :
    msgIdx < 2 ^ 58 ∧
      ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  cases isIj with
  | false =>
    have hxEq : (.inl (.inr (hdr, c)) : (FsG Pt ℓ).Domain) =
        fsHdrToQ ℓ Pt .dl (hdr, lctV (ℓ := ℓ) (Pt := Pt) c) := by
      dsimp only [fsHdrToQ]; rw [lctOfV_lctV]
    have hnl := h.2.2 .dl (hdr, lctV c) hxEq
    rw [show fsHdrAnsBack ℓ Pt .dl (hdr, lctV c)
          (hxEq ▸ (some (ReceiveResult.accepted msgIdx mo') : (FsG Pt ℓ).Range (.inl (.inr (hdr, c))))) =
        Option.map (fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
          fun (pub, m) => (lpubV (ℓ := ℓ) (Pt := Pt) pub, m))
          (some (ReceiveResult.accepted msgIdx mo')) from
      congrArg _ (eq_of_heq (fsRange_eqRec_eq hxEq _))] at hnl
    exact ⟨hnl.1, sharedWF_fs_recv_accepted_len h.2.1⟩
  | true =>
    have hxEq : (.inr (hdr, c) : (FsG Pt ℓ).Domain) =
        fsHdrToQ ℓ Pt .ij (hdr, lctV (ℓ := ℓ) (Pt := Pt) c) := by
      dsimp only [fsHdrToQ]; rw [lctOfV_lctV]
    have hnl := h.2.2 .ij (hdr, lctV c) hxEq
    rw [show fsHdrAnsBack ℓ Pt .ij (hdr, lctV c)
          (hxEq ▸ (some (ReceiveResult.accepted msgIdx mo') : (FsG Pt ℓ).Range (.inr (hdr, c)))) =
        Option.map (fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
          fun (pub, m) => (lpubV (ℓ := ℓ) (Pt := Pt) pub, m))
          (some (ReceiveResult.accepted msgIdx mo')) from
      congrArg _ (eq_of_heq (fsRange_eqRec_eq hxEq _))] at hnl
    exact ⟨hnl.1, sharedWF_fs_recv_accepted_len h.2.1⟩

abbrev sharedWF_fs_dl_accepted {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {hdr : Header Pt} {c : CtT} {msgIdx : ℕ} {mo' : Option (MsgT ℓ)}
    (h : sharedWF_fs Pt ℓ w n q (.inl (.inr (hdr, c))) (some (ReceiveResult.accepted msgIdx mo'))) :=
  sharedWF_fs_recv_accepted false h

abbrev sharedWF_fs_ij_accepted {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {hdr : Header Pt} {c : CtT} {msgIdx : ℕ} {mo' : Option (MsgT ℓ)}
    (h : sharedWF_fs Pt ℓ w n q (.inr (hdr, c)) (some (ReceiveResult.accepted msgIdx mo'))) :=
  sharedWF_fs_recv_accepted true h

theorem encode_hdr_fsCt_le_fig8AnsCap {Pt : Type} [BitCodec Pt] {ℓ q n : ℕ}
    (hPtFixed : PtFixed Pt)
    {hdr : Header Pt} {ct : CtT}
    (hhdr : hdr.1 < 2 ^ 60) (hct : (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25) :
    (BitCodec.encode (some (hdr, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
      (BitCodec.encode (some (hdr, ct))).length ≤ fig8AnsCap ℓ q n .ch := by
  obtain ⟨kPt, hkPt512, hkPt⟩ := hPtFixed
  have hhdr_len : (BitCodec.encode hdr).length ≤ 637 := by
    rcases hdr with ⟨ep, T?⟩; dsimp only at hhdr
    have hep : (BitCodec.encode ep).length ≤ 124 := encode_nat_len_le_124_of_lt_two_pow_60 hhdr
    rw [encode_prod_len]; dsimp only
    rcases T? with _ | pt
    · rw [encode_option_none_len]; omega
    · rw [encode_option_some_len, hkPt pt]; omega
  rw [encode_option_some_len] at hct
  rw [encode_option_some_len, encode_prod_len]; dsimp only [fig8AnsCap] at hhdr_len hct ⊢
  exact ⟨by omega, by omega⟩

theorem encode_accepted_fsMsg_le_fig8AnsCap {ℓ q n t' i' : ℕ}
    {m? : Option (MsgT ℓ)}
    (ht' : t' < 2 ^ 60) (hi' : i' < 2 ^ 60)
    (hm : ∀ pm, m? = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    (BitCodec.encode (some (RecvResult.accepted t' i' m?))).length ≤ fig8AnsCap ℓ q n .dl ∧
      (BitCodec.encode (some (RecvResult.accepted t' i' m?))).length ≤ fig8AnsCap ℓ q n .ij := by
  have ht_len := encode_nat_len_le_124_of_lt_two_pow_60 ht'
  have hi_len := encode_nat_len_le_124_of_lt_two_pow_60 hi'
  have hm_len : (BitCodec.encode m?).length ≤ 1 + (2 * n + 48 * ℓ + 2 ^ 25) := by
    rcases hm_opt : m? with _ | pm
    · rw [encode_option_none_len]; omega
    · rw [encode_option_some_len]; have := hm pm hm_opt; omega
  have hrr : BitCodec.encode (RecvResult.accepted t' i' m?) = BitCodec.encode (some (t', i', m?)) := rfl
  rw [encode_option_some_len, hrr, encode_option_some_len, encode_prod_len, encode_prod_len]
  dsimp only [fig8AnsCap] at hm_len ⊢; exact ⟨by omega, by omega⟩

section CompileAtomicWFit
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n q qF B0 : ℕ} (hℓ : ℓ < 10 ^ 6)
  (C : Crypto) (Dh : DHFun BV Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
  {Q_in : (Fig8G Pt ℓ).Domain → Prop}
include hℓ

theorem dslRedWFit_compileCkaAtomic {WF_W : ∀ t : (CkaG Pt).Domain, (CkaG Pt).Range t → Prop}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (CkaIf ℓ Pt)
      (Fig8G Pt ℓ) (CkaSmCd ℓ Pt) .unit .unit .bool .bool) (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPaths WF_W (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k < qF, ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPaths WF_W (fun p => sharedWF_f8 Pt ℓ w n q t p.1 ∧ InvR k p.2) ((R.impl (.inr t)).run s₁)) :
    DslRedWFit WF_W (sharedWF_f8 Pt ℓ w n q) Q_in qF (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  dslRedWFit_guardRed_pos hℓ (dslRedWFit_compilePureAuxRed
    (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ BV))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam) (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (fun (s : CKASamp) _ => by
      cases s with
      | bit | i => exact .of_eq ((liftP_congr (ckaTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm)
      | kr | kc | ccoins | k =>
          exact querySubsumes_liftP_of_support_subset (ckaTargetIface ℓ Pt) (CkaIf ℓ Pt)
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp))
    (fun g z => .of_eq (ckaPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (sharedWF_f8_default ℓ w n q) InvR hInit hStep)

theorem dslRedWFit_compilePrngAtomic {WF_W : ∀ t : (PrngG Pt).Domain, (PrngG Pt).Range t → Prop}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (PrngIf ℓ Pt)
      (Fig8G Pt ℓ) (PrngSmCd ℓ Pt) .unit .unit .bool .bool) (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPaths WF_W (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k < qF, ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPaths WF_W (fun p => sharedWF_f8 Pt ℓ w n q t p.1 ∧ InvR k p.2) ((R.impl (.inr t)).run s₁)) :
    DslRedWFit WF_W (sharedWF_f8 Pt ℓ w n q) Q_in qF (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  dslRedWFit_guardRed_pos hℓ (dslRedWFit_compilePureAuxRed
    (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ BV))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam) (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (fun (s : CKASamp) _ => by
      cases s with
      | bit | i => exact .of_eq ((liftP_congr (prngTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm)
      | kr | kc | ccoins | k =>
          exact querySubsumes_liftP_of_support_subset (prngTargetIface ℓ Pt) (PrngIf ℓ Pt)
            (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp))
    (fun g z => .of_eq (prngPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (sharedWF_f8_default ℓ w n q) InvR hInit hStep)

theorem dslRedWFit_compileFsAtomic {WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (FsHdrIf ℓ Pt)
      (Fig8G Pt ℓ) (PrngSmCd ℓ Pt) .unit .unit .bool .bool) (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPaths WF_W (fun p => InvR qF p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k < qF, ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPaths WF_W (fun p => sharedWF_f8 Pt ℓ w n q t p.1 ∧ InvR k p.2) ((R.impl (.inr t)).run s₁)) :
    DslRedWFit WF_W (sharedWF_f8 Pt ℓ w n q) Q_in qF (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  dslRedWFit_guardRed_pos hℓ (dslRedWFit_compilePureAuxRed
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ BV))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt) (idOf .A, idOf .B)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam) (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (fsPureAuxBundle_samp_querySubsumes ℓ Pt C Dh encPt encT idOf lam B0)
    (fun g z => .of_eq (fsPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (sharedWF_f8_default ℓ w n q) InvR hInit hStep)

end CompileAtomicWFit
end SmallHelpers

/-! ## 2. Unified Generic Group-B/C Engine (`GenVpWFit`, `GenGsWFit`, `GenHooksCWFit`) -/

section GenPureDefs

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} {γvT svT ssvT rsvT : Ty (CkaSig ℓ Pt)}
  (locSS : ssvT.denote → Option (SsT))
  (locRS : rsvT.denote → Option (RsT))
  (VpExtra : (GenVpT ℓ Pt γvT svT ssvT rsvT).denote → Prop)

def GenVpWFit (m : ℕ) (vp : (GenVpT ℓ Pt γvT svT ssvT rsvT).denote) : Prop :=
  vp.2.2.2.2.2.2 ≤ m ∧
    (∀ ssv, vp.2.2.1 = some ssv → ∀ ss, locSS ssv = some ss → ss.lastIndex ≤ m) ∧
    (∀ ep > vp.2.2.2.2.2.2, vp.2.2.2.1 ep = none) ∧
    (∀ ep rsv, vp.2.2.2.1 ep = some rsv → ∀ rs, locRS rsv = some rs →
      RSReach maxForwardJumps m rs) ∧
    vrSkippedSum vp.2.2.2.2.2.2 (fun ep => (vp.2.2.2.1 ep).bind locRS) ≤ m * maxForwardJumps ∧
    VpExtra vp

theorem GenVpWFit.mono {locSS locRS VpExtra} {m m' : ℕ} (hm : m ≤ m')
    {vp : (GenVpT ℓ Pt γvT svT ssvT rsvT).denote} (h : GenVpWFit locSS locRS VpExtra m vp) :
    GenVpWFit locSS locRS VpExtra m' vp := by
  obtain ⟨htc, hvs, hnone, hvr, hsk, hex⟩ := h
  exact ⟨le_trans htc hm, fun ssv hv ss hss => le_trans (hvs ssv hv ss hss) hm, hnone,
    fun ep rsv hv rs hrs => (hvr ep rsv hv rs hrs).mono hm,
    le_trans hsk (Nat.mul_le_mul_right _ hm), hex⟩

def GenGsWFit [BitCodec Pt] (n q k : ℕ)
    (g : (GenGsT ℓ Pt γvT svT ssvT rsvT).denote) : Prop :=
  GenVpWFit locSS locRS VpExtra (q - k) g.1.1 ∧
    GenVpWFit locSS locRS VpExtra (q - k) g.1.2 ∧
    g.2.2.2.1.1 ≤ q - k ∧ g.2.2.2.1.2 ≤ q - k ∧
    g.2.2.2.2.1.1 ≤ q - k ∧ g.2.2.2.2.1.2 ≤ q - k ∧
    ∀ r ∈ g.2.2.2.2.2.2.1,
      r.1.2.1 ≤ q - k ∧ r.1.2.2 ≤ q - k ∧ (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n

theorem GenGsWFit.mono [BitCodec Pt] {locSS locRS VpExtra} {n q k k' : ℕ} (hk : k' ≤ k)
    {g : (GenGsT ℓ Pt γvT svT ssvT rsvT).denote}
    (h : GenGsWFit locSS locRS VpExtra n q k g) :
    GenGsWFit locSS locRS VpExtra n q k' g := by
  have hm : q - k ≤ q - k' := by omega
  obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htr⟩ := h
  exact ⟨hA.mono hm, hB.mono hm, le_trans hepA hm, le_trans hepB hm,
    le_trans hidxA hm, le_trans hidxB hm,
    fun r hr => ⟨le_trans (htr r hr).1 hm, le_trans (htr r hr).2.1 hm, (htr r hr).2.2⟩⟩

theorem GenGsWFit.of_fields_eq [BitCodec Pt] {locSS locRS VpExtra} {n q k : ℕ}
    {g g' : (GenGsT ℓ Pt γvT svT ssvT rsvT).denote}
    (h1 : g'.1 = g.1) (hEp : g'.2.2.2.1 = g.2.2.2.1) (hIdx : g'.2.2.2.2.1 = g.2.2.2.2.1)
    (hTr : ∀ r ∈ g'.2.2.2.2.2.2.1, r ∈ g.2.2.2.2.2.2.1)
    (hg : GenGsWFit locSS locRS VpExtra n q k g) :
    GenGsWFit locSS locRS VpExtra n q k g' := by
  obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htr⟩ := hg
  exact ⟨h1 ▸ hA, h1 ▸ hB, hEp ▸ hepA, hEp ▸ hepB, hIdx ▸ hidxA, hIdx ▸ hidxB,
    fun r hr => htr r (hTr r hr)⟩

theorem genGsWFit_pGet_st [BitCodec Pt] {locSS locRS VpExtra} {n q k : ℕ}
    {g : (GenGsT ℓ Pt γvT svT ssvT rsvT).denote}
    (hg : GenGsWFit locSS locRS VpExtra n q k g) (p : Bool) :
    GenVpWFit locSS locRS VpExtra (q - k) (if p then g.1.2 else g.1.1) := by
  cases p; exact hg.1; exact hg.2.1

variable {O' : Ops (CkaSig ℓ Pt)} {locSS locRS VpExtra}

theorem gen_cGsSetWin_wfit [BitCodec Pt] {n q k : ℕ} {Γ'}
    (sE : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT)) (wE : Expr O' Γ' .bool) (ρ : Env Γ')
    (hs : GenGsWFit locSS locRS VpExtra n q k (sE.eval ρ)) :
    GenGsWFit locSS locRS VpExtra n q k ((cGsSetWin sE wE).eval ρ) :=
  GenGsWFit.of_fields_eq rfl rfl rfl (fun _ hr => hr) hs

theorem gen_cGs_ite_setWin_wfit [BitCodec Pt] {n q k : ℕ} {Γ'}
    (condE : Expr O' Γ' .bool) (gE : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT))
    (ρ : Env Γ') (hg : GenGsWFit locSS locRS VpExtra n q k (gE.eval ρ)) :
    GenGsWFit locSS locRS VpExtra n q k ((Expr.ite condE (cGsSetWin gE (.bool true)) gE).eval ρ) := by
  rw [ite_eval]; cases condE.eval ρ
  · exact hg
  · exact gen_cGsSetWin_wfit _ _ _ hg

private theorem cGsMk_eval_1 {Γ'} (ρ : Env Γ')
    (stE : Expr O' Γ' (.prod (GenVpT ℓ Pt γvT svT ssvT rsvT) (GenVpT ℓ Pt γvT svT ssvT rsvT)))
    (bE wE epE idxE tlE trE chE compE maE lkE crE) :
    ((cGsMk stE bE wE epE idxE tlE trE chE compE maE lkE crE).eval ρ).1 = stE.eval ρ := rfl

private theorem cGsMk_eval_ep {Γ'} (ρ : Env Γ')
    (stE : Expr O' Γ' (.prod (GenVpT ℓ Pt γvT svT ssvT rsvT) (GenVpT ℓ Pt γvT svT ssvT rsvT)))
    (bE wE epE idxE tlE trE chE compE maE lkE crE) :
    ((cGsMk stE bE wE epE idxE tlE trE chE compE maE lkE crE).eval ρ).2.2.2.1 = epE.eval ρ := rfl

private theorem cGsMk_eval_idx {Γ'} (ρ : Env Γ')
    (stE : Expr O' Γ' (.prod (GenVpT ℓ Pt γvT svT ssvT rsvT) (GenVpT ℓ Pt γvT svT ssvT rsvT)))
    (bE wE epE idxE tlE trE chE compE maE lkE crE) :
    ((cGsMk stE bE wE epE idxE tlE trE chE compE maE lkE crE).eval ρ).2.2.2.2.1 = idxE.eval ρ := rfl

private theorem cGsMk_eval_tr {Γ'} (ρ : Env Γ')
    (stE : Expr O' Γ' (.prod (GenVpT ℓ Pt γvT svT ssvT rsvT) (GenVpT ℓ Pt γvT svT ssvT rsvT)))
    (bE wE epE idxE tlE trE chE compE maE lkE crE) :
    ((cGsMk stE bE wE epE idxE tlE trE chE compE maE lkE crE).eval ρ).2.2.2.2.2.2.1 = trE.eval ρ := rfl

theorem gen_cGsSetStP_wfit [BitCodec Pt] {n q k : ℕ} {Γ'}
    (sE : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT)) (pE : Expr O' Γ' .bool)
    (stE : Expr O' Γ' (GenVpT ℓ Pt γvT svT ssvT rsvT)) (ρ : Env Γ')
    (hs : GenGsWFit locSS locRS VpExtra n q k (sE.eval ρ))
    (hst : GenVpWFit locSS locRS VpExtra (q - k) (stE.eval ρ)) :
    GenGsWFit locSS locRS VpExtra n q k ((cGsSetStP sE pE stE).eval ρ) := by
  obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htr⟩ := hs
  unfold cGsSetStP GenGsWFit
  rw [letE_eval, pair_eval, pair_eval, cGsMk_eval_1, cGsMk_eval_ep, cGsMk_eval_idx, cGsMk_eval_tr, pSet_eval]
  cases hp : pE.eval ρ
  · exact ⟨hst, hB, hepA, hepB, hidxA, hidxB, htr⟩
  · exact ⟨hA, hst, hepA, hepB, hidxA, hidxB, htr⟩

theorem gen_cLeakE_fields {Γ'}
    (sE : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT)) (lE : Expr O' Γ' .nat) (ρ : Env Γ') :
    ((CryptoGames.SM.Engine.cLeakE sE lE).eval ρ).1 = (sE.eval ρ).1 ∧
      ((CryptoGames.SM.Engine.cLeakE sE lE).eval ρ).2.2.2.1 = (sE.eval ρ).2.2.2.1 ∧
      ((CryptoGames.SM.Engine.cLeakE sE lE).eval ρ).2.2.2.2.1 = (sE.eval ρ).2.2.2.2.1 ∧
      ((CryptoGames.SM.Engine.cLeakE sE lE).eval ρ).2.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.2.1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem gen_cDeleteE_fields (L : ℕ) {Γ'}
    (sE : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT))
    (posE : Expr O' Γ' (.prod .bool (.prod .nat .nat))) (ρ : Env Γ') :
    ((cDeleteE L sE posE).eval ρ).1 = (sE.eval ρ).1 ∧
      ((cDeleteE L sE posE).eval ρ).2.2.2.1 = (sE.eval ρ).2.2.2.1 ∧
      ((cDeleteE L sE posE).eval ρ).2.2.2.2.1 = (sE.eval ρ).2.2.2.2.1 ∧
      (∀ r ∈ ((cDeleteE L sE posE).eval ρ).2.2.2.2.2.2.1, r ∈ (sE.eval ρ).2.2.2.2.2.2.1) := by
  refine ⟨rfl, rfl, rfl, fun r hr => ?_⟩
  dsimp only [cDeleteE, cGsMk, cGsTrans] at hr; dsimp_ev at hr
  refine List.mem_of_mem_take (foldr_sublist _ (fun a acc x hx => mem_if_cons_or hx) _ hr)

private theorem cGsSt_eval {Γ'} (e : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT)) (ρ : Env Γ') :
    (cGsSt e).eval ρ = (e.eval ρ).1 := rfl
private theorem cGsEpoch_eval {Γ'} (e : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT)) (ρ : Env Γ') :
    (cGsEpoch e).eval ρ = (e.eval ρ).2.2.2.1 := rfl
private theorem cGsIdx_eval {Γ'} (e : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT)) (ρ : Env Γ') :
    (cGsIdx e).eval ρ = (e.eval ρ).2.2.2.2.1 := rfl
private theorem cGsTrans_eval {Γ'} (e : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT)) (ρ : Env Γ') :
    (cGsTrans e).eval ρ = (e.eval ρ).2.2.2.2.2.2.1 := rfl

theorem gen_cAcceptE_wfit [BitCodec Pt] {L n q k : ℕ} {Γ'}
    (sE : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT)) (pE : Expr O' Γ' .bool)
    (newE : Expr O' Γ' (GenVpT ℓ Pt γvT svT ssvT rsvT))
    (posE : Expr O' Γ' (.prod .bool (.prod .nat .nat))) (ρ : Env Γ')
    (hs : GenGsWFit locSS locRS VpExtra n q k (sE.eval ρ))
    (hnew : GenVpWFit locSS locRS VpExtra (q - k) (newE.eval ρ))
    (hpos_ep : (posE.eval ρ).2.1 ≤ q - k) :
    GenGsWFit locSS locRS VpExtra n q k ((cAcceptE L sE pE newE posE).eval ρ) := by
  obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htr⟩ := hs
  unfold cAcceptE; rw [letE_eval, pair_eval, pair_eval, pair_eval]
  generalize hdel : (cDeleteE L sE posE).eval ρ = del
  have ⟨hd_st, hd_ep, hd_idx, hd_tr⟩ := hdel ▸ gen_cDeleteE_fields L sE posE ρ
  unfold GenGsWFit
  rw [cGsMk_eval_1, cGsMk_eval_ep, cGsMk_eval_idx, cGsMk_eval_tr, pSet_eval, pSet_eval]
  let Tacc : Ty (CkaSig ℓ Pt) := .prod (GenGsT ℓ Pt γvT svT ssvT rsvT)
    (.prod .bool (.prod (GenVpT ℓ Pt γvT svT ssvT rsvT) (.prod .bool (.prod .nat .nat))))
  set ρ₁ : Env (Tacc :: Γ') := .cons (del, pE.eval ρ, newE.eval ρ, posE.eval ρ) ρ
  have hst0 : (cGsSt (O' := O') (.fst .v0)).eval ρ₁ = del.1 := rfl
  have hep0 : (cGsEpoch (O' := O') (.fst .v0)).eval ρ₁ = del.2.2.2.1 := rfl
  have hidx0 : (cGsIdx (O' := O') (.fst .v0)).eval ρ₁ = del.2.2.2.2.1 := rfl
  have htr0 : (cGsTrans (O' := O') (.fst .v0)).eval ρ₁ = del.2.2.2.2.2.2.1 := rfl
  have hp0 : (Expr.fst (.snd .v0) : Expr O' (Tacc :: Γ') .bool).eval ρ₁ = pE.eval ρ := rfl
  have hnew0 : (Expr.fst (.snd (.snd .v0)) : Expr O' (Tacc :: Γ') (GenVpT ℓ Pt γvT svT ssvT rsvT)).eval ρ₁ = newE.eval ρ := rfl
  have hget : (pGet (cGsEpoch (O' := O') (.fst .v0)) (.fst (.snd .v0))).eval ρ₁ =
      if pE.eval ρ then del.2.2.2.1.2 else del.2.2.2.1.1 := by
    rw [pGet_eval_ite, hep0, hp0]
  rw [hst0, hep0, hidx0, htr0, hp0, hnew0, hd_st, hd_ep, hd_idx]
  cases hp : pE.eval ρ
  · refine ⟨hnew, hB, maxN_eval_le _ _ _ ?_ hpos_ep, hepB, hidxA, hidxB, fun r hr => htr r (hd_tr r hr)⟩
    rw [hget, hd_ep, hp]; exact hepA
  · refine ⟨hA, hnew, hepA, maxN_eval_le _ _ _ ?_ hpos_ep, hidxA, hidxB, fun r hr => htr r (hd_tr r hr)⟩
    rw [hget, hd_ep, hp]; exact hepB

theorem gen_cAfterCorrE_wfit [BitCodec Pt] {L n q k : ℕ} {Γ'}
    (sE : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT)) (pE : Expr O' Γ' .bool) (ρ : Env Γ')
    (hs : GenGsWFit locSS locRS VpExtra n q k (sE.eval ρ)) :
    GenGsWFit locSS locRS VpExtra n q k ((cAfterCorrE L sE pE).eval ρ) := by
  unfold cAfterCorrE; rw [letE_eval, pair_eval]
  refine GenGsWFit.of_fields_eq ?_ ?_ ?_ (fun _ hr => ?_) hs
  · rw [cGsMk_eval_1, cGsSt_eval]; exact (gen_cLeakE_fields _ _ _).1.trans (cGsMk_eval_1 _ _ _ _ _ _ _ _ _ _ _ _ _)
  · rw [cGsMk_eval_ep, cGsEpoch_eval]; exact (gen_cLeakE_fields _ _ _).2.1.trans (cGsMk_eval_ep _ _ _ _ _ _ _ _ _ _ _ _ _)
  · rw [cGsMk_eval_idx, cGsIdx_eval]; exact (gen_cLeakE_fields _ _ _).2.2.1.trans (cGsMk_eval_idx _ _ _ _ _ _ _ _ _ _ _ _ _)
  · rw [cGsMk_eval_tr, cGsTrans_eval, (gen_cLeakE_fields _ _ _).2.2.2, cGsMk_eval_tr] at hr
    exact hr

theorem gen_cEpMgmtE_step [BitCodec Pt] {Γ'} (Δ qep n q k : ℕ) (hk : k < q)
    (sE : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT)) (pE uE : Expr O' Γ' .bool)
    (ρ : Env Γ') (hs : GenGsWFit locSS locRS VpExtra n q (k + 1) (sE.eval ρ))
    {s1 : (GenGsT ℓ Pt γvT svT ssvT rsvT).denote}
    (heq : (cEpMgmtE Δ qep sE pE uE).eval ρ = some s1) :
    s1.1 = (sE.eval ρ).1 ∧ s1.2.2.2.1.1 ≤ q - k ∧ s1.2.2.2.1.2 ≤ q - k ∧
      (if pE.eval ρ then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) ≤ q - (k + 1) ∧
      (if pE.eval ρ then s1.2.2.2.2.1.1 else s1.2.2.2.2.1.2) ≤ q - k ∧
      s1.2.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.2.1 := by
  obtain ⟨_, _, hepA, hepB, hidxA, hidxB, _⟩ := hs
  dsimp only [cGsTy, Ty.denote] at hepA hepB hidxA hidxB
  unfold cEpMgmtE at heq; rw [letE_eval, pair_eval, pair_eval, ite_eval] at heq
  split_ifs at heq with h1
  · rw [ite_eval] at heq; split_ifs at heq with h2
    · cases heq
    · rw [letE_eval, ite_eval, some_eval, Option.some.injEq] at heq
      set ρ₁ := Env.cons (t := .prod (GenGsT ℓ Pt γvT svT ssvT rsvT) (.prod .bool .bool))
        (sE.eval ρ, pE.eval ρ, uE.eval ρ) ρ
      have hmid : ∀ (m : (GenGsT ℓ Pt γvT svT ssvT rsvT).denote),
          m.1 = (sE.eval ρ).1 → m.2.2.2.1 = (sE.eval ρ).2.2.2.1 →
          m.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.1 → m.2.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.2.1 →
          (cGsMk (O' := O') (cGsSt .v0) (cGsB .v0) (cGsWin .v0)
            (pSet (cGsEpoch .v0) (.fst (.snd .v1)) (.add (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
            (pSet (cGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
            (cGsTL .v0) (cGsTrans .v0) (cGsChall .v0) (cGsComp .v0)
            (cGsMaxAcc .v0) (cGsLeaks .v0) (cGsCorrs .v0)).eval (.cons m ρ₁) = s1 →
          s1.1 = (sE.eval ρ).1 ∧ s1.2.2.2.1.1 ≤ q - k ∧ s1.2.2.2.1.2 ≤ q - k ∧
            (if pE.eval ρ then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) ≤ q - (k + 1) ∧
            (if pE.eval ρ then s1.2.2.2.2.1.1 else s1.2.2.2.2.1.2) ≤ q - k ∧
            s1.2.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.2.1 := by
        intro m hm1 hmEp hmIdx hmTr hm_eq; subst hm_eq
        dsimp only [ρ₁, cGsMk, cGsSt, cGsEpoch, cGsIdx, cGsTrans, pSet, pGet, cGsTy, Ty.denote]; dsimp_ev
        rw [hm1, hmEp, hmIdx, hmTr]
        refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩ <;>
          (cases pE.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
      split_ifs at heq
      · obtain ⟨hl1, hlEp, hlIdx, hlTr⟩ := gen_cLeakE_fields (O' := O') (.fst .v0)
          (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)) ρ₁
        exact hmid _ hl1 hlEp hlIdx hlTr heq
      · exact hmid _ rfl rfl rfl rfl heq
  · rw [ite_eval] at heq; split_ifs at heq with h2
    · cases heq
    · simp only [Option.some.injEq, Expr.eval, Expr.v0, Env.get_cons_zero] at heq; subst heq
      dsimp only [cGsTy, Ty.denote]
      cases pE.eval ρ
      · exact ⟨rfl, by omega, by omega,
          by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
          by simp only [Bool.false_eq_true, ↓reduceIte]; omega, rfl⟩
      · exact ⟨rfl, by omega, by omega,
          by simp only [↓reduceIte]; omega,
          by simp only [↓reduceIte]; omega, rfl⟩

theorem gen_cRecordE_wfit [BitCodec Pt] (L Δ n q k : ℕ) {Γ'}
    (sE : Expr O' Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT)) (pE : Expr O' Γ' .bool)
    (stE : Expr O' Γ' (GenVpT ℓ Pt γvT svT ssvT rsvT))
    (recE : Expr O' Γ' (.prod (.prod .bool (.prod .nat .nat)) (.prod (.base .msg) (CkaHdrCtT ℓ Pt))))
    (isChE : Expr O' Γ' .bool) (ρ : Env Γ')
    (hOther : GenVpWFit locSS locRS VpExtra (q - k)
      (if pE.eval ρ then (sE.eval ρ).1.1 else (sE.eval ρ).1.2))
    (hst : GenVpWFit locSS locRS VpExtra (q - k) (stE.eval ρ))
    (hep : (sE.eval ρ).2.2.2.1.1 ≤ q - k ∧ (sE.eval ρ).2.2.2.1.2 ≤ q - k)
    (hidx_other : (if pE.eval ρ then (sE.eval ρ).2.2.2.2.1.1 else (sE.eval ρ).2.2.2.2.1.2) ≤ q - k)
    (hrec : (recE.eval ρ).1.2.1 ≤ q - k ∧ (recE.eval ρ).1.2.2 ≤ q - k ∧
      (BitCodec.encode (recE.eval ρ).2.1).length ≤ sessQueryMaxF8 ℓ n)
    (htr : ∀ r ∈ (sE.eval ρ).2.2.2.2.2.2.1,
      r.1.2.1 ≤ q - k ∧ r.1.2.2 ≤ q - k ∧ (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n) :
    GenGsWFit locSS locRS VpExtra n q k ((cRecordE L Δ sE pE stE recE isChE).eval ρ) := by
  have hSt : ((cRecordE L Δ sE pE stE recE isChE).eval ρ).1 =
      if pE.eval ρ then ((sE.eval ρ).1.1, stE.eval ρ) else (stE.eval ρ, (sE.eval ρ).1.2) := by
    dsimp only [cRecordE, cGsMk]; dsimp_ev; rw [pSet_eval]; rfl
  have hIdx : ((cRecordE L Δ sE pE stE recE isChE).eval ρ).2.2.2.2.1 =
      if pE.eval ρ then ((sE.eval ρ).2.2.2.2.1.1, (recE.eval ρ).1.2.2)
      else ((recE.eval ρ).1.2.2, (sE.eval ρ).2.2.2.2.1.2) := by
    dsimp only [cRecordE, cGsMk]; dsimp_ev; rw [pSet_eval]; rfl
  unfold GenGsWFit; rw [hSt, hIdx]
  cases hp : pE.eval ρ <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at hOther hidx_other ⊢
  · exact ⟨hst, hOther, hep.1, hep.2, hrec.2.1, hidx_other, fun r hr =>
      (List.mem_cons.mp hr).elim (fun h => h ▸ hrec) (htr r)⟩
  · exact ⟨hOther, hst, hep.1, hep.2, hidx_other, hrec.2.1, fun r hr =>
      (List.mem_cons.mp hr).elim (fun h => h ▸ hrec) (htr r)⟩

end GenPureDefs

attribute [local irreducible] cAcceptE cAfterCorrE cRecordE cEpMgmtE cCorrAllowedE cDeleteE

section GenEngineSteps

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
  {C : Crypto} {Dh : DHFun BV Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}

local notation "OO_gc" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0

/-- Generic Group-B/C `HooksC` contract under `AllWFPathsG WF_W useQ`. -/
structure GenHooksCWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT ssvT rsvT hsT : Ty (CkaSig ℓ Pt)} (useQ : Bool)
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (w n q : ℕ)
    (locSS : ssvT.denote → Option (SsT))
    (locRS : rsvT.denote → Option (RsT))
    (VpExtra : (GenVpT ℓ Pt γvT svT ssvT rsvT).denote → Prop)
    (HsInv : ℕ → hsT.denote → Prop)
    (hk : HooksC OO_gc I' γvT svT ssvT rsvT hsT) : Prop where
  hs_mono : ∀ {m m'}, m ≤ m' → ∀ {h}, HsInv m h → HsInv m' h
  vpExtra_setVS : ∀ {vp : (GenVpT ℓ Pt γvT svT ssvT rsvT).denote}
    {σ' : svT.denote} {ssv : ssvT.denote} {γ' : γvT.denote} {tMsg : Option Pt} {tc' : ℕ},
    VpExtra vp → VpExtra (vp.1, σ', some ssv, vp.2.2.2.1, γ', tMsg, tc')
  vpExtra_setVR_same : ∀ {vp : (GenVpT ℓ Pt γvT svT ssvT rsvT).denote}
    {t0 : ℕ} {rsv rsv' : rsvT.denote},
    VpExtra vp → vp.2.2.2.1 t0 = some rsv → (locRS rsv' = none → locRS rsv = none) →
    VpExtra (vp.1, vp.2.1, vp.2.2.1, Function.update vp.2.2.2.1 t0 (some rsv'),
      vp.2.2.2.2.1, vp.2.2.2.2.2.1, vp.2.2.2.2.2.2)
  startSend_wf : ∀ {m : ℕ} {Γ'} (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT))
    (pE : Expr OO_gc Γ' .bool) (tE : Expr OO_gc Γ' .nat) (γE : Expr OO_gc Γ' γvT)
    (σE : Expr OO_gc Γ' svT) (rE : Expr OO_gc Γ' (.opt (.base .ccoins))) (ρ : Env Γ'),
    HsInv m (hE.eval ρ) →
    AllWFPathsG WF_W useQ 0
      (fun res => HsInv m res.2 ∧ ∀ x, res.1 = some x → ∀ ss, locSS x.2.2.2 = some ss → ss.lastIndex = 0)
      ((hk.startSend hE ctxE pE tE γE σE rE).eval ρ)
  startRecv_wf : ∀ {m : ℕ} {Γ'} (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT))
    (pE : Expr OO_gc Γ' .bool) (tE : Expr OO_gc Γ' .nat) (γE : Expr OO_gc Γ' γvT)
    (σE : Expr OO_gc Γ' svT) (tnE : Expr OO_gc Γ' (.base .t)) (ρ : Env Γ')
    (vp : (GenVpT ℓ Pt γvT svT ssvT rsvT).denote),
    HsInv m (hE.eval ρ) → VpExtra vp → tE.eval ρ = vp.2.2.2.2.2.2 + 1 →
    AllWFPathsG WF_W useQ 0
      (fun res => HsInv m res.2 ∧ ∀ x, res.1 = some (some x) →
        (∀ rs, locRS x.2.2 = some rs → RSReach maxForwardJumps 0 rs ∧ rs.skippedKeys.length = 0) ∧
        VpExtra (vp.1, x.2.1, vp.2.2.1, Function.update vp.2.2.2.1 (tE.eval ρ) (some x.2.2),
          x.1, vp.2.2.2.2.2.1, tE.eval ρ))
      ((hk.startRecv hE ctxE pE tE γE σE tnE).eval ρ)
  fsSend_wf : ∀ {m : ℕ}, m < q → ∀ {Γ'} (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT))
    (pE : Expr OO_gc Γ' .bool) (tE : Expr OO_gc Γ' .nat) (ssvE : Expr OO_gc Γ' ssvT)
    (hdrE : Expr OO_gc Γ' (CkaHdrT ℓ Pt)) (mE : Expr OO_gc Γ' (.base .msg))
    (pairE : Expr OO_gc Γ' (.opt (.prod (.base .msg) (.base .msg)))) (ρ : Env Γ'),
    HsInv m (hE.eval ρ) → (∀ ss, locSS (ssvE.eval ρ) = some ss → ss.lastIndex ≤ m) →
    (hdrE.eval ρ).1 < 2 ^ 60 →
    AllWFPathsG WF_W useQ 2
      (fun res => HsInv (m + 1) res.2 ∧ ∀ ssv' ct, res.1 = some (ssv', ct) →
        (∀ ss', locSS ssv' = some ss' → ss'.lastIndex ≤ m + 1) ∧ ct.1 < 2 ^ 60 ∧
        (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
        (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .ch)
      ((hk.fsSend hE ctxE pE tE ssvE hdrE mE pairE).eval ρ)
  fsRecv_wf : ∀ {m : ℕ}, m < q → ∀ {Γ'} (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT))
    (pE : Expr OO_gc Γ' .bool) (tE : Expr OO_gc Γ' .nat) (rsvE : Expr OO_gc Γ' rsvT)
    (hdrE : Expr OO_gc Γ' (CkaHdrT ℓ Pt)) (eE : Expr OO_gc Γ' (.base .ct))
    (recE : Expr OO_gc Γ' (.opt (.prod (.prod .bool (.prod .nat .nat))
      (.prod (.base .msg) (CkaHdrCtT ℓ Pt))))) (ρ : Env Γ'),
    HsInv m (hE.eval ρ) → (∀ rs, locRS (rsvE.eval ρ) = some rs → RSReach maxForwardJumps m rs) →
    (hdrE.eval ρ).1 < 2 ^ 60 → (eE.eval ρ).1 < 2 ^ 60 →
    9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n →
    (∀ r, recE.eval ρ = some r → (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n) →
    AllWFPathsG WF_W useQ 2
      (fun res => HsInv (m + 1) res.2 ∧ ∀ rsv' msgIdx pm, res.1 = some (some (rsv', msgIdx, pm)) →
        (∀ rs', locRS rsv' = some rs' → RSReach maxForwardJumps (m + 1) rs') ∧
        (locRS rsv' = none → locRS (rsvE.eval ρ) = none) ∧
        skippedLen (locRS rsv') ≤ skippedLen (locRS (rsvE.eval ρ)) + maxForwardJumps ∧
        msgIdx < 2 ^ 60 ∧ (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
      ((hk.fsRecv hE ctxE pE tE rsvE hdrE eE recE).eval ρ)
  commit_wf : ∀ {m : ℕ} {Γ'} (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT))
    (pE : Expr OO_gc Γ' .bool) (oldE newE : Expr OO_gc Γ' (GenVpT ℓ Pt γvT svT ssvT rsvT))
    (ρ : Env Γ'), HsInv m (hE.eval ρ) → GenVpWFit locSS locRS VpExtra m (newE.eval ρ) →
    AllWFPathsG WF_W useQ 0
      (fun res => HsInv m res.2 ∧ ∀ vp', res.1 = some vp' → GenVpWFit locSS locRS VpExtra m vp')
      ((hk.commit hE ctxE pE oldE newE).eval ρ)
  reveal_wf : ∀ {m : ℕ}, m < q → ∀ {Γ'} (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (GenGsT ℓ Pt γvT svT ssvT rsvT))
    (pE : Expr OO_gc Γ' .bool) (vpE : Expr OO_gc Γ' (GenVpT ℓ Pt γvT svT ssvT rsvT))
    (ρ : Env Γ') (P : Party), HsInv m (hE.eval ρ) → GenVpWFit locSS locRS VpExtra m (vpE.eval ρ) →
    AllWFPathsG WF_W useQ 2
      (fun res => HsInv (m + 1) res.2 ∧
        ∀ ps, res.1 = some ps → sharedWF_f8 Pt ℓ w n q (.inr P) (some (ckaPsDec ps)))
      ((hk.reveal hE ctxE pE vpE).eval ρ)

theorem vrSkippedSum_bind_update_le {tc t0 : ℕ} {α : Type} {vr : ℕ → Option α}
    {locRS : α → Option (RsT)} {rsv rsv' : α}
    (hv : vr t0 = some rsv)
    (hgrow : skippedLen (locRS rsv') ≤ skippedLen (locRS rsv) + maxForwardJumps) :
    vrSkippedSum tc (fun ep => (Function.update vr t0 (some rsv') ep).bind locRS) ≤
      vrSkippedSum tc (fun ep => (vr ep).bind locRS) + maxForwardJumps := by
  unfold vrSkippedSum
  suffices ∀ (xs : List ℕ), xs.Nodup →
      (xs.map fun ep => match (Function.update vr t0 (some rsv') ep).bind locRS with
        | none => 0 | some rs => rs.skippedKeys.length).sum ≤
      (xs.map fun ep => match (vr ep).bind locRS with
        | none => 0 | some rs => rs.skippedKeys.length).sum + maxForwardJumps from
    this (List.range (tc + 1)) List.nodup_range
  intro xs hnd; induction xs with
  | nil => simp
  | cons ep rest ih =>
      obtain ⟨hnm, hnd_r⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases he : ep = t0
      · subst he; rw [Function.update_self, hv]
        have hr : (rest.map fun e => match (Function.update vr ep (some rsv') e).bind locRS with
              | none => 0 | some rs => rs.skippedKeys.length) =
            (rest.map fun e => match (vr e).bind locRS with
              | none => 0 | some rs => rs.skippedKeys.length) :=
          List.map_congr_left fun e he_m => by
            rw [Function.update_of_ne (fun h => hnm (by subst h; exact he_m))]
        rw [hr]; dsimp only [Option.bind, skippedLen] at hgrow ⊢; omega
      · rw [Function.update_of_ne he]; have := ih hnd_r; omega

theorem vrSkippedSum_bind_function_update_succ {α : Type} (vr : ℕ → Option α)
    (locRS : α → Option (RsT))
    (tc : ℕ) (rsv0 : α) (hrsv0 : ∀ rs, locRS rsv0 = some rs → rs.skippedKeys.length = 0) :
    vrSkippedSum (tc + 1) (fun ep => (Function.update vr (tc + 1) (some rsv0) ep).bind locRS) =
      vrSkippedSum tc (fun ep => (vr ep).bind locRS) := by
  unfold vrSkippedSum
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  dsimp only; rw [Function.update_self]
  have hL : (List.map (fun ep => match (Function.update vr (tc + 1) (some rsv0) ep).bind locRS with
        | none => 0 | some rs => rs.skippedKeys.length) (List.range (tc + 1))) =
      List.map (fun ep => match (vr ep).bind locRS with | none => 0 | some rs => rs.skippedKeys.length)
        (List.range (tc + 1)) :=
    List.map_congr_left fun ep hep => by
      have := List.mem_range.mp hep; rw [Function.update_of_ne (by omega)]
  erw [hL]; refine Nat.add_eq_left.mpr ?_
  dsimp only [Option.bind]; rcases h : locRS rsv0 with _ | rs; rfl; exact hrsv0 rs h

section EngineBody
variable [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {I' : Iface (CkaSig ℓ Pt) (unifSpec + W)}
  {γvT svT ssvT rsvT hsT : Ty (CkaSig ℓ Pt)} {useQ : Bool}
  {WF_W : ∀ t : W.Domain, W.Range t → Prop} {w n q : ℕ}
  {locSS : ssvT.denote → Option (SsT)}
  {locRS : rsvT.denote → Option (RsT)}
  {VpExtra : (GenVpT ℓ Pt γvT svT ssvT rsvT).denote → Prop}
  {HsInv : ℕ → hsT.denote → Prop}
  {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I' γvT svT ssvT rsvT hsT}

local notation "VpT_g" => GenVpT ℓ Pt γvT svT ssvT rsvT
local notation "GsT_g" => GenGsT ℓ Pt γvT svT ssvT rsvT
local macro "retDflt " hh:term ", " hInv:term : tactic =>
  `(tactic| exact allWFPathsB_ret ⟨sharedWF_f8_dflt _ _ _ _ _, by ewf $hh, by ewf $hInv⟩)

theorem gen_vSendStep1C_wfit
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    {m : ℕ} {Γ'} (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (GsT_g)) (pE : Expr OO_gc Γ' .bool)
    (sE : Expr OO_gc Γ' (VpT_g)) (rE : Expr OO_gc Γ' (.opt (.base .ccoins)))
    (ρ : Env Γ') (hh : HsInv m (hE.eval ρ)) (hs : GenVpWFit locSS locRS VpExtra m (sE.eval ρ)) :
    AllWFPathsG WF_W useQ 0
      (fun step => HsInv m step.2 ∧ ∀ s1, step.1 = some s1 →
        GenVpWFit locSS locRS VpExtra (m + 1) s1 ∧
        ∀ ssv, s1.2.2.1 = some ssv → ∀ ss, locSS ssv = some ss → ss.lastIndex ≤ m)
      ((vSendStep1C hk hE ctxE pE sE rE).eval ρ) := by
  have ⟨htc, hvs, hnone, hvr, hsk, hex⟩ := hs
  dsimp only [GenVpT, vpTblTy, vpTy, Ty.denote] at htc hvs hnone hvr hsk
  unfold vSendStep1C; rw [eval_bind_ret]
  refine allWFPathsB_ite (fun _ => ?_) (fun _ => ?_)
  · rw [eval_bind]
    refine allWFPathsG_bind (c₁ := 0) (c₂ := 0) (hHk.startSend_wf (m := m) _ _ _ _ _ _ _ _ (by ewf hh))
      fun ⟨ssOpt, h1⟩ ⟨hh1, hss⟩ => allWFPathsB_caseOpt
        (fun _ => allWFPathsB_ret ⟨by ewf hh1, fun _ h => (opt_none_ne_some h).elim⟩)
        (fun ⟨γ', tMsg, σ', ssv0⟩ hss_eq => ?_)
    dsimp_ev at hss_eq
    have hss0 := hss (γ', tMsg, σ', ssv0) hss_eq
    refine allWFPathsB_ret ⟨by ewf hh1, fun s1 hs1 => ?_⟩
    dsimp only [vpMk, vpId, vpRoot, vpVR, vpTcurNat, vpTcur] at hs1; dsimp_ev at hs1
    injection hs1 with hs1; subst hs1
    have hex' := hHk.vpExtra_setVS (ssv := ssv0) (γ' := γ') (tMsg := some tMsg) (σ' := σ')
      (tc' := (sE.eval ρ).2.2.2.2.2.2 + 1) hex
    dsimp only [GenVpWFit, GenVpT, vpTblTy, vpTy, Ty.denote] at htc ⊢
    refine ⟨⟨by omega, fun ssv' hssv' ss' hss' => by
        injection hssv' with hssv'; subst hssv'; have := hss0 ss' hss'; omega,
      fun ep hep => hnone ep (by omega),
      fun ep rsv hrsv rs hrs => (hvr ep rsv hrsv rs hrs).mono (Nat.le_succ m), ?_, hex'⟩,
      fun ssv' hssv' ss' hss' => by
        injection hssv' with hssv'; subst hssv'; have := hss0 ss' hss'; omega⟩
    have hnone1 : ((sE.eval ρ).2.2.2.1 ((sE.eval ρ).2.2.2.2.2.2 + 1)).bind locRS = none := by
      rw [hnone _ (by omega)]; rfl
    rw [vrSkippedSum_succ_of_none hnone1]
    exact le_trans hsk (Nat.mul_le_mul_right _ (Nat.le_succ m))
  · refine allWFPathsB_ret ⟨by ewf hh, fun s1 hs1 => ?_⟩
    dsimp_ev at hs1
    injection hs1 with hs1; subst hs1; exact ⟨GenVpWFit.mono (Nat.le_succ m) hs, hvs⟩

theorem gen_vSendC_wfit (hPtFixed : PtFixed Pt)
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {m : ℕ} (hm : m < q) {Γ'} (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (GsT_g)) (pE : Expr OO_gc Γ' .bool)
    (sE : Expr OO_gc Γ' (VpT_g)) (mE : Expr OO_gc Γ' (.base .msg))
    (pairE : Expr OO_gc Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (rE : Expr OO_gc Γ' (.opt (.base .ccoins))) (ρ : Env Γ')
    (hh : HsInv m (hE.eval ρ)) (hs : GenVpWFit locSS locRS VpExtra m (sE.eval ρ)) :
    AllWFPathsG WF_W useQ 2
      (fun res => HsInv (m + 1) res.2 ∧ ∀ st' hdr ct, res.1 = some (st', hdr, ct) →
        GenVpWFit locSS locRS VpExtra (m + 1) st' ∧ hdr.1 ≤ m + 1 ∧ ct.1 < 2 ^ 60 ∧
        (BitCodec.encode (some (hdr, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
        (BitCodec.encode (some (hdr, ct))).length ≤ fig8AnsCap ℓ q n .ch)
      ((vSendC hk hE ctxE pE sE mE pairE rE).eval ρ) := by
  unfold vSendC; rw [eval_bind_ret, eval_bind]
  refine allWFPathsG_bind (c₁ := 0) (c₂ := 2)
    (gen_vSendStep1C_wfit (m := m) hHk _ _ _ _ _ _ (by ewf hh) (by ewf hs))
    fun ⟨stepOpt, h1⟩ ⟨hh1, hstep⟩ => allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret ⟨hHk.hs_mono (Nat.le_succ m) hh1, fun _ _ _ h => (opt_none_ne_some h).elim⟩)
      (fun s1 hs1_eq => ?_)
  dsimp_ev at hs1_eq
  obtain ⟨hs1, hvs1⟩ := hstep s1 hs1_eq
  have htc_le : s1.2.2.2.2.2.2 ≤ m + 1 := hs1.1
  have htc60 : s1.2.2.2.2.2.2 < 2 ^ 60 := le_m1_lt_two_pow_60 htc_le hm hq32
  refine allWFPathsB_caseOpt (fun _ => ?_) (fun ssv hv => ?_)
  · refine allWFPathsB_ret ⟨hHk.hs_mono (Nat.le_succ m) hh1, fun st' hdr ct hEq => ?_⟩
    dsimp only [vpTcurNat, vpTcur, fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Ty.denote] at hEq; dsimp_ev at hEq
    injection hEq with hEq; rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
    rcases Prod.mk.inj hEq2 with ⟨rfl, hct⟩
    have hdflt_eq : (default : CtT) = (0, default) := rfl
    have hdflt2 : (default : LibsignalCiphertextWithSalt32).1.1.length = 0 := rfl
    rw [← hct, hdflt_eq]
    have hshort := encode_hdr_ct_short_le (ℓ := ℓ) (hdr := (s1.2.2.2.2.2.2, s1.2.2.2.2.2.1))
      (idx := 0) (ct := default) hPtFixed htc60 (by decide) (by rw [hdflt2]; omega)
    exact ⟨hs1, htc_le, by decide,
      hshort.trans short_ct_le_fig8AnsCap_tr, hshort.trans short_ct_le_fig8AnsCap_ch⟩
  · dsimp only [vpVS] at hv; dsimp_ev at hv; rw [eval_bind]
    refine allWFPathsG_bind (c₁ := 2) (c₂ := 0)
      (hHk.fsSend_wf hm _ _ _ _ _ _ _ _ _ (by ewf hh1) (by ewf hvs1 ssv hv)
        (by dsimp only [vpTcurNat, vpTcur, Ty.denote]; dsimp_ev; exact htc60))
      fun ⟨sendOpt, h2⟩ ⟨hh2, hsend⟩ => allWFPathsB_caseOpt
        (fun _ => allWFPathsB_ret ⟨by ewf hh2, fun _ _ _ h => (opt_none_ne_some h).elim⟩)
        (fun ⟨ssv', ct⟩ hS => ?_)
    dsimp_ev at hS
    obtain ⟨hssv', hct60, hcap_tr, hcap_ch⟩ := hsend ssv' ct hS
    refine allWFPathsB_ret ⟨by ewf hh2, fun st' hdr ct' hEq => ?_⟩
    dsimp only [vpSetVS, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur, vpTcurNat] at hEq hcap_tr hcap_ch; dsimp_ev at hEq hcap_tr hcap_ch
    injection hEq with hEq; rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
    rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
    obtain ⟨htc1, _, hnone1, hvr1, hsk1, hex1⟩ := hs1
    refine ⟨⟨htc1, fun ssv'' hssv'' ss' hss' => by
        injection hssv'' with hssv''; subst hssv''; exact hssv' ss' hss',
      hnone1, hvr1, hsk1, hHk.vpExtra_setVS hex1⟩, htc_le, hct60, hcap_tr, hcap_ch⟩

theorem gen_vRecvStep1C_wfit
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    {m : ℕ} {Γ'} (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (GsT_g)) (pE : Expr OO_gc Γ' .bool)
    (sE : Expr OO_gc Γ' (VpT_g)) (cE : Expr OO_gc Γ' (CkaHdrCtT ℓ Pt))
    (ρ : Env Γ') (hh : HsInv m (hE.eval ρ)) (hs : GenVpWFit locSS locRS VpExtra m (sE.eval ρ))
    (ht0_le : (cE.eval ρ).1.1 ≤ (sE.eval ρ).2.2.2.2.2.2 + 1) :
    AllWFPathsG WF_W useQ 0
      (fun step => HsInv m step.2 ∧ ∀ s1, step.1 = some (some s1) →
        (cE.eval ρ).1.1 ≤ s1.2.2.2.2.2.2 ∧ s1.2.2.2.2.2.2 ≤ m + 1 ∧
        (∀ ssv, s1.2.2.1 = some ssv → ∀ ss, locSS ssv = some ss → ss.lastIndex ≤ m) ∧
        (∀ ep > s1.2.2.2.2.2.2, s1.2.2.2.1 ep = none) ∧
        (∀ ep rsv, s1.2.2.2.1 ep = some rsv → ∀ rs, locRS rsv = some rs → RSReach maxForwardJumps m rs) ∧
        vrSkippedSum s1.2.2.2.2.2.2 (fun ep => (s1.2.2.2.1 ep).bind locRS) ≤ m * maxForwardJumps ∧
        VpExtra s1)
      ((vRecvStep1C hk hE ctxE pE sE cE).eval ρ) := by
  obtain ⟨htc, hvs, hnone, hvr, hsk, hex⟩ := hs
  set tc : ℕ := (sE.eval ρ).2.2.2.2.2.2; set t0 : ℕ := (cE.eval ρ).1.1
  change tc ≤ m at htc; change t0 ≤ tc + 1 at ht0_le
  unfold vRecvStep1C; rw [eval_bind_ret]
  refine allWFPathsB_ite (fun hteq_b => ?_) (fun htne_b => ?_)
  · dsimp only [vpTcurNat, vpTcur, Ty.denote] at hteq_b; dsimp_ev at hteq_b
    have hteq : t0 = tc + 1 := of_decide_eq_true hteq_b
    refine allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret ⟨by ewf hh, fun _ h => (opt_some_none_ne_some_some h).elim⟩)
      (fun Tn _ => ?_)
    rw [eval_bind]
    refine allWFPathsG_bind (c₁ := 0) (c₂ := 0)
      (hHk.startRecv_wf (m := m) _ _ _ _ _ _ _ _ (sE.eval ρ) (by ewf hh) hex (by ewf hteq))
      fun ⟨srOpt, h1⟩ ⟨hh1, hsr⟩ => allWFPathsB_caseOpt
        (fun _ => allWFPathsB_ret ⟨by ewf hh1, fun _ h => (opt_none_ne_some h).elim⟩)
        (fun inner hinner => allWFPathsB_caseOpt
          (fun _ => allWFPathsB_ret ⟨by ewf hh1, fun _ h => (opt_some_none_ne_some_some h).elim⟩)
          (fun ⟨γ', σ', rsv0⟩ hrs_eq => ?_))
    dsimp_ev at hinner hrs_eq
    obtain ⟨hrsv0, hex0⟩ := hsr (γ', σ', rsv0) (hinner.trans (congrArg some hrs_eq))
    refine allWFPathsB_ret ⟨by ewf hh1, fun s1 hs1 => ?_⟩
    dsimp only [vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, Ty.denote] at hs1 hex0; dsimp_ev at hs1 hex0
    erw [ite_eq_function_update] at hs1
    injection hs1 with hs1; injection hs1 with hs1; rcases hs1.symm with rfl
    have ht0_def : (cE.eval ρ).1.1 = t0 := rfl
    dsimp only [Ty.denote] at hnone ⊢; rw [ht0_def]
    refine ⟨by omega, by omega, hvs,
      fun ep hep => by rw [Function.update_of_ne (by omega)]; exact hnone ep (by omega),
      fun ep rsv hrsv rs hrs => ?_,
      by rw [hteq, vrSkippedSum_bind_function_update_succ _ locRS tc rsv0 fun rs hrs => (hrsv0 rs hrs).2]; exact hsk,
      hex0⟩
    by_cases he : ep = t0
    · subst he; rw [Function.update_self, Option.some.injEq] at hrsv; subst hrsv
      exact (hrsv0 rs hrs).1.mono (Nat.zero_le m)
    · rw [Function.update_of_ne he] at hrsv; exact hvr ep rsv hrsv rs hrs
  · dsimp only [vpTcurNat, vpTcur, Ty.denote] at htne_b; dsimp_ev at htne_b
    have htne : t0 ≠ tc + 1 := of_decide_eq_false htne_b
    refine allWFPathsB_ret ⟨by ewf hh, fun s1 hs1 => ?_⟩
    dsimp only [Ty.denote] at hs1; dsimp_ev at hs1
    injection hs1 with hs1; injection hs1 with hs1; rcases hs1.symm with rfl
    have htc_def : (sE.eval ρ).2.2.2.2.2.2 = tc := rfl
    dsimp only [Ty.denote] at hnone ⊢; rw [htc_def]
    exact ⟨by omega, by omega, hvs, hnone, hvr, hsk, hex⟩

theorem gen_vRecvC_wfit
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    {m : ℕ} (hm : m < q) {Γ'} (hE : Expr OO_gc Γ' hsT)
    (ctxE : Expr OO_gc Γ' (GsT_g)) (pE : Expr OO_gc Γ' .bool)
    (sE : Expr OO_gc Γ' (VpT_g)) (cE : Expr OO_gc Γ' (CkaHdrCtT ℓ Pt))
    (recE : Expr OO_gc Γ' (.opt (.prod (.prod .bool (.prod .nat .nat))
      (.prod (.base .msg) (CkaHdrCtT ℓ Pt))))) (ρ : Env Γ')
    (hh : HsInv m (hE.eval ρ)) (hs : GenVpWFit locSS locRS VpExtra m (sE.eval ρ))
    (hc1_60 : (cE.eval ρ).1.1 < 2 ^ 60) (hc2_60 : (cE.eval ρ).2.1 < 2 ^ 60)
    (hser_in : 9 * (cE.eval ρ).2.2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec_len : ∀ r, recE.eval ρ = some r → (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n) :
    AllWFPathsG WF_W useQ 2
      (fun res => HsInv (m + 1) res.2 ∧ ∀ st' t' i' m', res.1 = some (some (st', t', i', m')) →
        GenVpWFit locSS locRS VpExtra (m + 1) st' ∧ t' ≤ m + 1 ∧ i' < 2 ^ 60 ∧
        (BitCodec.encode m').length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
      ((vRecvC hk hE ctxE pE sE cE recE).eval ρ) := by
  unfold vRecvC; rw [eval_bind_ret]
  refine allWFPathsB_ite
    (fun _ => allWFPathsB_ret ⟨hHk.hs_mono (Nat.le_succ m) (by ewf hh),
      fun _ _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
    (fun hcond => ?_)
  have ht0_le :
      ((Expr.fst (.snd (.snd (.snd (.snd (Expr.var (O := OO_gc) .zero)))))).eval
        (.cons ((Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE))))).eval ρ) ρ)).1.1 ≤
      ((Expr.fst (.snd (.snd (.snd (Expr.var (O := OO_gc) .zero))))).eval
        (.cons ((Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE))))).eval ρ) ρ)).2.2.2.2.2.2 + 1 := by
    have hlt := (orE_eval_eq_false hcond).2
    dsimp only [vpTcurNat, vpTcur, Expr.eval, Expr.v0, Env.get_cons_zero, Ty.denote] at hlt ⊢
    have := of_decide_eq_false hlt; omega
  rw [eval_bind]
  refine allWFPathsG_bind (c₁ := 0) (c₂ := 2)
    (gen_vRecvStep1C_wfit (m := m) hHk _ _ _ _ _ _ (by ewf hh) (by ewf hs) ht0_le)
    fun ⟨stepOpt, h1⟩ ⟨hh1, hstep⟩ => allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret ⟨hHk.hs_mono (Nat.le_succ m) hh1, fun _ _ _ _ h => (opt_none_ne_some h).elim⟩)
      (fun stepInner hInner => allWFPathsB_caseOpt
        (fun _ => allWFPathsB_ret ⟨hHk.hs_mono (Nat.le_succ m) hh1, fun _ _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
        (fun s1 hs1_eq => ?_))
  dsimp_ev at hInner hs1_eq
  obtain ⟨ht0_s1, hs1_tc, hs1_vs, hs1_none, hs1_vr, hs1_sk, hs1_ex⟩ :=
    hstep s1 (hInner.trans (congrArg some hs1_eq))
  dsimp_ev at ht0_s1
  refine allWFPathsB_caseOpt
    (fun _ => allWFPathsB_ret ⟨hHk.hs_mono (Nat.le_succ m) hh1, fun _ _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
    (fun rsv hv => ?_)
  dsimp only [vpVR] at hv; dsimp_ev at hv; rw [eval_bind]
  refine allWFPathsG_bind (c₁ := 2) (c₂ := 0)
    (hHk.fsRecv_wf hm _ _ _ _ _ _ _ _ _ (by ewf hh1) (by ewf hs1_vr (cE.eval ρ).1.1 rsv hv)
      (by ewf hc1_60) (by ewf hc2_60) (by ewf hser_in) (by ewf hrec_len))
    fun ⟨recvOpt, h2⟩ ⟨hh2, hrecv⟩ => allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret ⟨by ewf hh2, fun _ _ _ _ h => (opt_none_ne_some h).elim⟩)
      (fun resInner hResInner => allWFPathsB_caseOpt
        (fun _ => allWFPathsB_ret ⟨by ewf hh2, fun _ _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
        (fun ⟨rsv', idxOut, mOut⟩ hSome => ?_))
  dsimp_ev at hResInner hSome
  obtain ⟨hrsv', hloc_none, hsk_grow, hidx60, hm_len⟩ :=
    hrecv rsv' idxOut mOut (hResInner.trans (congrArg some hSome))
  dsimp_ev at hloc_none hsk_grow
  refine allWFPathsB_ret ⟨by ewf hh2, fun st' t' i' m' hEq => ?_⟩
  dsimp only [vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, Ty.denote] at hEq; dsimp_ev at hEq
  erw [ite_eq_function_update] at hEq
  injection hEq with hEq; injection hEq with hEq
  rcases Prod.mk.inj hEq with ⟨hst', hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨ht', hEq3⟩
  rcases Prod.mk.inj hEq3 with ⟨rfl, rfl⟩
  have ht'_eq : t' = (cE.eval ρ).1.1 := ht'.symm; subst ht'_eq; rw [← hst']
  dsimp only [GenVpWFit, GenVpT, vpTblTy, vpTy, ckaHdrCtTy, ckaHdrTy, Ty.denote] at ht0_s1 hs1_tc hs1_vs hs1_none hs1_vr hs1_sk hs1_ex ⊢
  refine ⟨⟨hs1_tc, fun ssv hssv ss hss => le_trans (hs1_vs ssv hssv ss hss) (Nat.le_succ m),
    fun ep hep => by rw [Function.update_of_ne (by omega)]; exact hs1_none ep hep,
    fun ep rsv_e hrsv_e rs hrs => ?_, ?_, hHk.vpExtra_setVR_same hs1_ex hv hloc_none⟩,
    by omega, hidx60, hm_len⟩
  · by_cases he : ep = (cE.eval ρ).1.1
    · subst he; rw [Function.update_self, Option.some.injEq] at hrsv_e; subst hrsv_e; exact hrsv' rs hrs
    · rw [Function.update_of_ne he] at hrsv_e; exact (hs1_vr ep rsv_e hrsv_e rs hrs).mono (Nat.le_succ m)
  · have hupd := vrSkippedSum_bind_update_le (tc := s1.2.2.2.2.2.2) hv hsk_grow
    have hmul : (m + 1) * maxForwardJumps = m * maxForwardJumps + maxForwardJumps := Nat.succ_mul _ _
    omega

theorem gen_commitEC_wfit
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk) {L k : ℕ} {Γ'}
    (esE : Expr OO_gc Γ' (esTy (VpT_g) hsT))
    (sE : Expr OO_gc Γ' (GsT_g)) (pE : Expr OO_gc Γ' .bool)
    (oldE newE : Expr OO_gc Γ' (VpT_g))
    (posE : Expr OO_gc Γ' (.prod .bool (.prod .nat .nat))) (ρ : Env Γ')
    (hh : HsInv (q - k) (esE.eval ρ).2.1) (hes : GenGsWFit locSS locRS VpExtra n q k (esE.eval ρ).1)
    (hs : GenGsWFit locSS locRS VpExtra n q k (sE.eval ρ))
    (hnew : GenVpWFit locSS locRS VpExtra (q - k) (newE.eval ρ))
    (hpos_ep : (posE.eval ρ).2.1 ≤ q - k) :
    AllWFPathsG WF_W useQ 0
      (fun res => HsInv (q - k) res.2.2.1 ∧ GenGsWFit locSS locRS VpExtra n q k res.2.1 ∧
        ∀ s_acc, res.1 = some s_acc → GenGsWFit locSS locRS VpExtra n q k s_acc)
      ((commitEC hk L esE sE pE oldE newE posE).eval ρ) := by
  unfold commitEC; rw [eval_bind_ret, eval_bind]
  refine allWFPathsG_bind (c₁ := 0) (c₂ := 0) (hHk.commit_wf _ _ _ _ _ _ hh hnew)
    fun ⟨cmOpt, h'⟩ ⟨hh', hcm⟩ => allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret ⟨by ewf hh', by ewf hes, fun _ h => (opt_none_ne_some h).elim⟩)
      (fun new' hnew_eq => ?_)
  dsimp_ev at hnew_eq
  have hs1 := gen_cAcceptE_wfit (L := L) sE pE newE posE ρ hs hnew hpos_ep
  refine allWFPathsB_ret ⟨by ewf hh', by ewf hes, fun s_acc hs_acc => ?_⟩
  rw [pair_eval, some_eval] at hs_acc
  injection hs_acc with hs_acc; rw [← hs_acc]
  exact gen_cGsSetStP_wfit _ _ _ _ (by ewf hs1) (by ewf hcm new' hnew_eq)

theorem gen_epMgmt_record_wfit [Zero Pt] {L Δ k : ℕ} {P : Party} {pm : MsgT ℓ}
    (hpm_len : (BitCodec.encode pm).length ≤ sessQueryMaxF8 ℓ n)
    {g0 s1 : (GsT_g).denote}
    {st' : (VpT_g).denote}
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) g0)
    (hs1_ep : s1.2.2.2.1.1 ≤ q - k ∧ s1.2.2.2.1.2 ≤ q - k) (hs1_st : s1.1 = g0.1)
    (hs1_idxO : (if partyEnc P then s1.2.2.2.2.1.1 else s1.2.2.2.2.1.2) ≤ q - k)
    (hs1_idxP : (if partyEnc P then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) + 1 ≤ q - k)
    (hs1_tr : s1.2.2.2.2.2.2.1 = g0.2.2.2.2.2.2.1)
    (hst' : GenVpWFit locSS locRS VpExtra (q - k) st') {Γ'} {ρ : Env Γ'}
    {s1E : Expr OO_gc Γ' (GsT_g)} {pE : Expr OO_gc Γ' .bool}
    {st'E : Expr OO_gc Γ' (VpT_g)} {mE : Expr OO_gc Γ' (.base .msg)}
    {ctE : Expr OO_gc Γ' (CkaHdrCtT ℓ Pt)} {isChE : Expr OO_gc Γ' .bool}
    (hs1E : s1E.eval ρ = s1) (hpE : pE.eval ρ = partyEnc P)
    (hst'E : st'E.eval ρ = st') (hmE : mE.eval ρ = pm) :
    GenGsWFit locSS locRS VpExtra n q k
      ((cRecordE L Δ s1E pE st'E
        (.pair (.pair pE (.pair (pGet (cGsEpoch s1E) pE) (.add (pGet (cGsIdx s1E) pE) (.nat 1))))
          (.pair mE ctE)) isChE).eval ρ) := by
  have hInv0 := GenGsWFit.mono (Nat.le_succ k) hInv
  refine gen_cRecordE_wfit L Δ n q k s1E pE st'E _ isChE ρ ?_ (hst'E ▸ hst')
    (hs1E ▸ hs1_ep) (by rw [hs1E, hpE]; exact hs1_idxO) ?_ ?_
  · rw [hs1E, hpE, hs1_st]; cases partyEnc P; exact hInv0.2.1; exact hInv0.1
  · dsimp_ev; rw [pGet_eval_ite, pGet_eval_ite, hpE, hmE]
    dsimp only [cGsEpoch, cGsIdx, Expr.eval]; rw [hs1E]
    cases hp : partyEnc P <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at hs1_idxP ⊢
    · exact ⟨hs1_ep.1, hs1_idxP, hpm_len⟩
    · exact ⟨hs1_ep.2, hs1_idxP, hpm_len⟩
  · intro r0 hr0; rw [hs1E, hs1_tr] at hr0; exact hInv0.2.2.2.2.2.2 r0 hr0

theorem gen_deliverEC_wfit [Zero Pt] {qep : ℕ} (hb : F8Bnd Pt ℓ w n qep q)
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L : ℕ) (cfg : ConfigEC OO_gc) {k : ℕ} (hk_lt : k < q) {P : Party} {c : Fig8C Pt}
    (hqIn : fig8QIn Pt ℓ w n (.inl (.inl (.inr (P, c))))) {Γ'}
    (esE : Expr OO_gc Γ' (esTy VpT_g hsT)) (argE : Expr OO_gc Γ' (.prod .bool (CkaHdrCtT ℓ Pt)))
    (ρ : Env Γ') (harg : argE.eval ρ = (partyEnc P, c))
    (hh : HsInv (q - (k + 1)) (esE.eval ρ).2.1) (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (esE.eval ρ).1) :
    AllWFPathsG WF_W useQ 2
      (fun res => sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inr (P, c)))) (res.1.map smRrDec) ∧
        HsInv (q - k) res.2.2.1 ∧ GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((deliverEC hk L maxForwardJumps cfg esE argE).eval ρ) := by
  have hInv0 := hInv.mono (Nat.le_succ k)
  have hh0 := hHk.hs_mono (by omega : q - (k + 1) ≤ q - k) hh
  obtain ⟨hc1_60, hc2_60, hser_in⟩ := fig8QIn_dl_bounds hqIn
  unfold deliverEC; rw [eval_bind_ret]
  refine allWFPathsB_ite (fun _ => by retDflt hh0, hInv0)
    (fun _ => allWFPathsB_caseOpt (fun _ => by retDflt hh0, hInv0) (fun r1 hfind => ?_))
  have hr1_mem : r1 ∈ (esE.eval ρ).1.2.2.2.2.2.2.1 := by
    dsimp only [cInTransitE, cGsTrans, esG] at hfind; dsimp_ev at hfind
    exact List.mem_of_mem_take (List.mem_of_find?_eq_some hfind)
  have hr1_ep : r1.1.2.1 ≤ q - k := by
    have h1 := (hInv.2.2.2.2.2.2 r1 hr1_mem).1; dsimp only [Ty.denote] at h1 ⊢; omega
  have hr1_len := (hInv.2.2.2.2.2.2 r1 hr1_mem).2.2
  rw [eval_bind]
  have hvp_p : GenVpWFit locSS locRS VpExtra (q - (k + 1))
      ((pGet (O' := OO_gc) (cGsSt (esG (.fst (.var (.succ .zero))))) (.fst (.snd (.var (.succ .zero))))).eval
        (.cons r1 (.cons ((Expr.pair esE argE).eval ρ) ρ))) := by
    rw [pGet_eval_ite]; simp only [cGsSt, esG, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, harg]
    exact genGsWFit_pGet_st hInv (partyEnc P)
  refine allWFPathsG_bind (c₁ := 2) (c₂ := 0)
    (gen_vRecvC_wfit (m := q - (k + 1)) hHk (by omega) _ _ _ _ _ _ _ (by ewf hh) hvp_p
      (by dsimp_ev; rw [harg]; exact hc1_60) (by dsimp_ev; rw [harg]; exact hc2_60)
      (by dsimp_ev; rw [harg]; exact hser_in)
      (fun r hr => by dsimp_ev at hr; injection hr with hr; subst hr; exact hr1_len))
    fun ⟨vrOpt, h'⟩ ⟨hh', hvr⟩ => ?_
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  rw [hm1] at hh'
  refine allWFPathsB_caseOpt (fun _ => by retDflt hh', hInv0)
    (fun vrInner hInner => allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret ⟨sharedWF_f8_dl_rejected (qep := qep) hb.ptFixed hb.win hb.hℓ hb.hW P c,
        by ewf hh', by rw [pair_eval]; exact gen_cGs_ite_setWin_wfit _ _ _ (by ewf hInv0)⟩)
      (fun ⟨st', t', i', m'⟩ hSome => ?_))
  dsimp_ev at hInner hSome
  obtain ⟨hst', ht', hi60, hm'⟩ := hvr st' t' i' m' (hInner.trans (congrArg some hSome))
  rw [hm1] at hst' ht'; rw [eval_bind]
  refine allWFPathsG_bind (c₁ := 0) (c₂ := 0)
    (gen_commitEC_wfit (k := k) hHk _ _ _ _ _ _ _ (by ewf hh') (by ewf hInv0) (by ewf hInv0)
      (by ewf hst') (by ewf hr1_ep))
    fun ⟨accOpt, es_acc⟩ ⟨hh_acc, hes_acc, hacc⟩ => allWFPathsB_caseOpt
      (fun _ => by retDflt hh_acc, hes_acc) (fun s_acc hs_acc_eq => ?_)
  dsimp_ev at hs_acc_eq; have hs_acc := hacc s_acc hs_acc_eq
  have ht60 : t' < 2 ^ 60 := le_qk_lt_two_pow_60 ht' hb.hq32
  refine allWFPathsB_ret ⟨?_, by rw [pair_eval]; ewf hh_acc,
    by rw [pair_eval]; exact gen_cGs_ite_setWin_wfit _ _ _ (by ewf hs_acc)⟩
  dsimp only [Option.map, smRrDec]; dsimp_ev
  refine sharedWF_f8_dl_accepted (qep := qep) hb.ptFixed hb.win hb.hℓ hb.hW ht60 hi60
    ((encode_accepted_fsMsg_le_fig8AnsCap ht60 hi60 fun pm hpm => ?_).1)
  split at hpm; exact (opt_none_ne_some hpm).elim; injection hpm with hpm; subst hpm; exact hm'

theorem gen_injectEC_wfit [Zero Pt] {qep : ℕ} (hb : F8Bnd Pt ℓ w n qep q)
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L Δ qep_c : ℕ) (cfg : ConfigEC OO_gc) {k : ℕ} (hk_lt : k < q) {P : Party} {c : Fig8C Pt}
    (hqIn : fig8QIn Pt ℓ w n (.inl (.inr (P, c)))) {Γ'}
    (esE : Expr OO_gc Γ' (esTy VpT_g hsT)) (argE : Expr OO_gc Γ' (.prod .bool (CkaHdrCtT ℓ Pt)))
    (ρ : Env Γ') (harg : argE.eval ρ = (partyEnc P, c))
    (hh : HsInv (q - (k + 1)) (esE.eval ρ).2.1) (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (esE.eval ρ).1) :
    AllWFPathsG WF_W useQ 2
      (fun res => sharedWF_f8 Pt ℓ w n q (.inl (.inr (P, c))) (res.1.map smRrDec) ∧
        HsInv (q - k) res.2.2.1 ∧ GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((injectEC hk L Δ qep_c cfg esE argE).eval ρ) := by
  have hInv0 := hInv.mono (Nat.le_succ k)
  have hh0 := hHk.hs_mono (by omega : q - (k + 1) ≤ q - k) hh
  obtain ⟨hc1_60, hc2_60, hser_in⟩ := fig8QIn_ij_bounds hqIn
  unfold injectEC; rw [eval_bind_ret]
  refine allWFPathsB_ite (fun _ => by retDflt hh0, hInv0) (fun _ => ?_)
  rw [eval_bind]
  have hvp_p : GenVpWFit locSS locRS VpExtra (q - (k + 1))
      ((pGet (O' := OO_gc) (cGsSt (esG (.fst (.var .zero)))) (.fst (.snd (.var .zero)))).eval
        (.cons ((Expr.pair esE argE).eval ρ) ρ)) := by
    rw [pGet_eval_ite]; simp only [cGsSt, esG, Expr.eval, Env.get_cons_zero, harg]
    exact genGsWFit_pGet_st hInv (partyEnc P)
  refine allWFPathsG_bind (c₁ := 2) (c₂ := 0)
    (gen_vRecvC_wfit (m := q - (k + 1)) hHk (by omega) _ _ _ _ _ _ _ (by ewf hh) hvp_p
      (by dsimp_ev; rw [harg]; exact hc1_60) (by dsimp_ev; rw [harg]; exact hc2_60)
      (by dsimp_ev; rw [harg]; exact hser_in)
      (fun _ hr => by dsimp_ev at hr; exact (opt_none_ne_some hr).elim))
    fun ⟨vrOpt, h'⟩ ⟨hh', hvr⟩ => ?_
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  rw [hm1] at hh'
  have hRej := sharedWF_f8_ij_rejected (qep := qep) hb.ptFixed hb.win hb.hℓ hb.hW P c
  refine allWFPathsB_caseOpt (fun _ => by retDflt hh', hInv0)
    (fun vrInner hInner => allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret ⟨hRej, by ewf hh', by ewf hInv0⟩)
      (fun ⟨st', t', i', m'⟩ hSome => ?_))
  dsimp_ev at hInner hSome
  obtain ⟨hst', ht', hi60, hm'⟩ := hvr st' t' i' m' (hInner.trans (congrArg some hSome))
  rw [hm1] at hst' ht'
  refine allWFPathsB_ite (fun _ => allWFPathsB_ret ⟨hRej, by ewf hh', by ewf hInv0⟩)
    (fun _ => allWFPathsB_ite (fun _ => ?_)
      (fun _ => allWFPathsB_ret ⟨hRej, by rw [pair_eval]; ewf hh',
        by rw [pair_eval]; exact gen_cGs_ite_setWin_wfit _ _ _ (by ewf hInv0)⟩))
  rw [eval_bind]
  refine allWFPathsG_bind (c₁ := 0) (c₂ := 0)
    (gen_commitEC_wfit (k := k) hHk _ _ _ _ _ _ _ (by ewf hh') (by ewf hInv0) (by ewf hInv0)
      (by ewf hst') (by ewf ht'))
    fun ⟨accOpt, es_acc⟩ ⟨hh_acc, hes_acc, hacc⟩ => allWFPathsB_caseOpt
      (fun _ => by retDflt hh_acc, hes_acc) (fun s_acc hs_acc_eq => ?_)
  dsimp_ev at hs_acc_eq; have hs_acc := hacc s_acc hs_acc_eq
  have ht60 : t' < 2 ^ 60 := le_qk_lt_two_pow_60 ht' hb.hq32
  refine allWFPathsB_ret ⟨?_, by rw [pair_eval]; ewf hh_acc, by rw [pair_eval]; ewf hs_acc⟩
  dsimp only [Option.map, smRrDec]; dsimp_ev
  exact sharedWF_f8_ij_accepted (qep := qep) hb.ptFixed hb.win hb.hℓ hb.hW ht60 hi60
    ((encode_accepted_fsMsg_le_fig8AnsCap ht60 hi60 fun pm hpm => by
      injection hpm with hpm; subst hpm; exact hm').2)

theorem gen_transmitEC_wfit [Zero Pt] {qep : ℕ} (hb : F8Bnd Pt ℓ w n qep q)
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L Δ qep_c : ℕ) (π : Policy) {k : ℕ} (hk_lt : k < q)
    {P : Party} {pm : MsgT ℓ} {r : Option BV}
    (hqIn : fig8QIn Pt ℓ w n (.inl (.inl (.inl (.inl (P, pm, r)))))) {Γ'}
    (esE : Expr OO_gc Γ' (esTy VpT_g hsT))
    (argE : Expr OO_gc Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))) (ρ : Env Γ')
    (harg : argE.eval ρ = (partyEnc P, pm, r))
    (hh : HsInv (q - (k + 1)) (esE.eval ρ).2.1) (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (esE.eval ρ).1) :
    AllWFPathsG WF_W useQ 2
      (fun res => sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inl (P, pm, r))))) res.1 ∧
        HsInv (q - k) res.2.2.1 ∧ GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((transmitEC hk L Δ qep_c π esE argE).eval ρ) := by
  have hInv0 := hInv.mono (Nat.le_succ k)
  have hh0 := hHk.hs_mono (by omega : q - (k + 1) ≤ q - k) hh
  have hp_arg : (argE.eval ρ).1 = partyEnc P := congrArg Prod.fst harg
  have hm_arg : (argE.eval ρ).2.1 = pm := congrArg (fun x => x.2.1) harg
  unfold transmitEC; rw [eval_bind_ret]
  refine allWFPathsB_ite (fun _ => by retDflt hh0, hInv0)
    (fun _ => allWFPathsB_caseOpt (fun _ => by retDflt hh0, hInv0) (fun s1 hep => ?_))
  obtain ⟨hs1_st, hs1_epA, hs1_epB, hs1_idxP, hs1_idxO, hs1_tr⟩ :=
    gen_cEpMgmtE_step Δ qep_c n q k hk_lt (esG (O' := OO_gc) (.fst (.var .zero)))
      (.fst (.snd (.var .zero))) (isSomeE (.snd (.snd (.snd (.var .zero)))))
      (.cons ((Expr.pair esE argE).eval ρ) ρ) (by ewf hInv) hep
  refine allWFPathsB_ite (fun _ => by retDflt hh0, hInv0) (fun _ => ?_)
  rw [eval_bind]
  have hvp_s1 : GenVpWFit locSS locRS VpExtra (q - (k + 1))
      ((pGet (O' := OO_gc) (cGsSt (.var .zero)) (.fst (.snd (.var (.succ .zero))))).eval
        (.cons s1 (.cons ((Expr.pair esE argE).eval ρ) ρ))) := by
    rw [pGet_eval_ite]; dsimp only [cGsSt, esG] at hs1_st ⊢; dsimp_ev at hs1_st ⊢
    simp only [hs1_st, hp_arg]; exact genGsWFit_pGet_st hInv (partyEnc P)
  refine allWFPathsG_bind (c₁ := 2) (c₂ := 0)
    (gen_vSendC_wfit hb.ptFixed hHk hb.hq32 (by omega) _ _ _ _ _ _ _ _ (by ewf hh) hvp_s1)
    fun ⟨vsOpt, h'⟩ ⟨hh', hvs⟩ => ?_
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  rw [hm1] at hh'
  refine allWFPathsB_caseOpt (fun _ => by retDflt hh', hInv0) (fun ⟨st', hdr, ct⟩ hvs_eq => ?_)
  dsimp_ev at hvs_eq; obtain ⟨hst', hhdr, hct60, hcap_tr, _⟩ := hvs st' hdr ct hvs_eq
  rw [hm1] at hst' hhdr
  refine allWFPathsB_ret
    ⟨sharedWF_f8_tr_some (qep := qep) hb.ptFixed hb.win hb.hℓ hb.hW (le_qk_lt_two_pow_60 hhdr hb.hq32) hct60 hcap_tr,
      by ewf hh', ?_⟩
  rw [pair_eval]; dsimp only; rw [esMk, pair_eval]; dsimp only
  dsimp only [esG] at hs1_st hs1_tr; dsimp_ev at hs1_st hs1_idxO hs1_idxP hs1_tr
  simp only [hp_arg] at hs1_idxO hs1_idxP
  exact gen_epMgmt_record_wfit (fig8QIn_tr_msg_len hqIn) hInv ⟨hs1_epA, hs1_epB⟩ hs1_st hs1_idxO
    (hm1 ▸ Nat.add_le_add_right hs1_idxP 1) hs1_tr hst' rfl (by dsimp_ev; exact hp_arg) rfl (by dsimp_ev; exact hm_arg)

theorem gen_challEC_wfit [Zero Pt] {qep : ℕ} (hb : F8Bnd Pt ℓ w n qep q)
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L Δ qep_c : ℕ) (cfg : ConfigEC OO_gc)
    (hcfg_msg : ∀ {Γ₁} (eE : Expr OO_gc Γ₁ .nat) (bE : Expr OO_gc Γ₁ .bool)
      (xE yE : Expr OO_gc Γ₁ (.base .msg)) (ρ₁ : Env Γ₁),
      (cfg.challMsgE eE bE xE yE).eval ρ₁ = xE.eval ρ₁ ∨
        (cfg.challMsgE eE bE xE yE).eval ρ₁ = yE.eval ρ₁)
    (π : Policy) {k : ℕ} (hk_lt : k < q)
    {P : Party} {m₀ m₁ : MsgT ℓ} {r : Option BV}
    (hqIn : fig8QIn Pt ℓ w n (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) {Γ'}
    (esE : Expr OO_gc Γ' (esTy VpT_g hsT))
    (argE : Expr OO_gc Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    (ρ : Env Γ') (harg : argE.eval ρ = (partyEnc P, m₀, m₁, r))
    (hh : HsInv (q - (k + 1)) (esE.eval ρ).2.1) (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (esE.eval ρ).1) :
    AllWFPathsG WF_W useQ 2
      (fun res => sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))) res.1 ∧
        HsInv (q - k) res.2.2.1 ∧ GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((challEC hk L Δ qep_c cfg π esE argE).eval ρ) := by
  have hInv0 := hInv.mono (Nat.le_succ k)
  have hh0 := hHk.hs_mono (by omega : q - (k + 1) ≤ q - k) hh
  obtain ⟨hm0_len, hm1_len, _⟩ := fig8QIn_ch_msg_len hqIn
  have hp_arg : (argE.eval ρ).1 = partyEnc P := congrArg Prod.fst harg
  have hm0_arg : (argE.eval ρ).2.1 = m₀ := congrArg (fun x => x.2.1) harg
  have hm1_arg : (argE.eval ρ).2.2.1 = m₁ := congrArg (fun x => x.2.2.1) harg
  unfold challEC; rw [eval_bind_ret]
  refine allWFPathsB_ite (fun _ => by retDflt hh0, hInv0)
    (fun _ => allWFPathsB_caseOpt (fun _ => by retDflt hh0, hInv0) (fun s1 hep => ?_))
  obtain ⟨hs1_st, hs1_epA, hs1_epB, hs1_idxP, hs1_idxO, hs1_tr⟩ :=
    gen_cEpMgmtE_step Δ qep_c n q k hk_lt (esG (O' := OO_gc) (.fst (.var .zero)))
      (.fst (.snd (.var .zero))) (isSomeE (.snd (.snd (.snd (.snd (.var .zero))))))
      (.cons ((Expr.pair esE argE).eval ρ) ρ) (by ewf hInv) hep
  refine allWFPathsB_ite (fun _ => by retDflt hh0, hInv0)
    (fun _ => allWFPathsB_ite (fun _ => by retDflt hh0, hInv0) (fun _ => ?_))
  rw [eval_bind]
  have hvp_s1 : GenVpWFit locSS locRS VpExtra (q - (k + 1))
      ((pGet (O' := OO_gc) (cGsSt (.var .zero)) (.fst (.snd (.var (.succ .zero))))).eval
        (.cons s1 (.cons ((Expr.pair esE argE).eval ρ) ρ))) := by
    rw [pGet_eval_ite]; dsimp only [cGsSt, esG] at hs1_st ⊢; dsimp_ev at hs1_st ⊢
    simp only [hs1_st, hp_arg]; exact genGsWFit_pGet_st hInv (partyEnc P)
  refine allWFPathsG_bind (c₁ := 2) (c₂ := 0)
    (gen_vSendC_wfit hb.ptFixed hHk hb.hq32 (by omega) _ _ _ _ _ _ _ _ (by ewf hh) hvp_s1)
    fun ⟨vsOpt, h'⟩ ⟨hh', hvs⟩ => ?_
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  rw [hm1] at hh'
  refine allWFPathsB_caseOpt (fun _ => by retDflt hh', hInv0) (fun ⟨st', hdr, ct⟩ hvs_eq => ?_)
  dsimp_ev at hvs_eq; obtain ⟨hst', hhdr, hct60, _, hcap_ch⟩ := hvs st' hdr ct hvs_eq
  rw [hm1] at hst' hhdr
  refine allWFPathsB_ret
    ⟨sharedWF_f8_ch_some (qep := qep) hb.ptFixed hb.win hb.hℓ hb.hW (le_qk_lt_two_pow_60 hhdr hb.hq32) hct60 hcap_ch,
      by ewf hh', ?_⟩
  rw [pair_eval]; dsimp only; rw [esMk, pair_eval]; dsimp only
  dsimp only [esG] at hs1_st hs1_tr; dsimp_ev at hs1_st hs1_idxO hs1_idxP hs1_tr
  simp only [hp_arg] at hs1_idxO hs1_idxP
  refine gen_epMgmt_record_wfit ?_ hInv ⟨hs1_epA, hs1_epB⟩ hs1_st hs1_idxO
    (hm1 ▸ Nat.add_le_add_right hs1_idxP 1) hs1_tr hst' rfl (by dsimp_ev; exact hp_arg) rfl rfl
  rcases hcfg_msg _ _ _ _ _ with h0 | h1
  · rw [h0]; dsimp_ev; rw [hm0_arg]; exact hm0_len
  · rw [h1]; dsimp_ev; rw [hm1_arg]; exact hm1_len

theorem gen_corrEC_wfit
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L : ℕ) (π : Policy) {k : ℕ} (hk_lt : k < q) {P : Party} {Γ'}
    (esE : Expr OO_gc Γ' (esTy (VpT_g) hsT)) (pE : Expr OO_gc Γ' .bool)
    (ρ : Env Γ') (hp : pE.eval ρ = partyEnc P)
    (hh : HsInv (q - (k + 1)) (esE.eval ρ).2.1)
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (esE.eval ρ).1) :
    AllWFPathsG WF_W useQ 2
      (fun res => sharedWF_f8 Pt ℓ w n q (.inr P) (res.1.map ckaPsDec) ∧
        HsInv (q - k) res.2.2.1 ∧ GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((corrEC hk L π esE pE).eval ρ) := by
  have hInv0 := hInv.mono (Nat.le_succ k)
  have hh0 := hHk.hs_mono (by omega : q - (k + 1) ≤ q - k) hh
  unfold corrEC; rw [eval_bind_ret]
  refine allWFPathsB_ite
    (fun _ => allWFPathsB_ret ⟨sharedWF_f8_dflt ℓ w n q _, by ewf hh0, by ewf hInv0⟩)
    (fun _ => allWFPathsB_ite
      (fun _ => allWFPathsB_ret ⟨sharedWF_f8_dflt ℓ w n q _, by ewf hh0, by ewf hInv0⟩)
      (fun _ => ?_))
  rw [eval_bind]
  have hvp_p : GenVpWFit locSS locRS VpExtra (q - (k + 1))
      ((pGet (O' := OO_gc) (cGsSt (esG (.fst (.var .zero)))) (.snd (.var .zero))).eval
        (.cons ((Expr.pair esE pE).eval ρ) ρ)) := by
    rw [pGet_eval_ite]; simp only [cGsSt, esG, Expr.eval, Env.get_cons_zero, hp]
    exact genGsWFit_pGet_st hInv (partyEnc P)
  refine allWFPathsG_bind (c₁ := 2) (c₂ := 0) (hHk.reveal_wf (by omega) _ _ _ _ _ P (by ewf hh) hvp_p)
    fun ⟨revOpt, h'⟩ ⟨hh', hrev⟩ => ?_
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  rw [hm1] at hh'
  refine allWFPathsB_caseOpt
    (fun _ => allWFPathsB_ret ⟨sharedWF_f8_dflt ℓ w n q _, by ewf hh', by ewf hInv0⟩)
    (fun ps hps => ?_)
  dsimp_ev at hps
  refine allWFPathsB_ret ⟨by dsimp only [Option.map]; dsimp_ev; exact hrev ps hps,
    by ewf hh', by rw [pair_eval]; dsimp only; rw [esMk, pair_eval]; exact gen_cAfterCorrE_wfit _ _ _ (by ewf hInv0)⟩

theorem gen_implEC_wfit [Zero Pt] {qep : ℕ} (hb : F8Bnd Pt ℓ w n qep q)
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra HsInv hk)
    (L Δ qep_c : ℕ) (cfg : ConfigEC OO_gc)
    (hcfg_msg : ∀ {Γ₁} (eE : Expr OO_gc Γ₁ .nat) (bE : Expr OO_gc Γ₁ .bool)
      (xE yE : Expr OO_gc Γ₁ (.base .msg)) (ρ₁ : Env Γ₁),
      (cfg.challMsgE eE bE xE yE).eval ρ₁ = xE.eval ρ₁ ∨
        (cfg.challMsgE eE bE xE yE).eval ρ₁ = yE.eval ρ₁)
    (π : Policy) {k : ℕ} (hk_lt : k < q) {t : (Fig8G Pt ℓ).Domain} (hqIn : fig8QIn Pt ℓ w n t)
    {es : (esTy (VpT_g) hsT).denote}
    (hh : HsInv (q - (k + 1)) es.2.1) (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) es.1) :
    AllWFPathsG WF_W useQ 2
      (fun res => sharedWF_f8 Pt ℓ w n q t ((CkaSmCd ℓ Pt).rdec t res.1) ∧
        HsInv (q - k) res.2.2.1 ∧ GenGsWFit locSS locRS VpExtra n q k res.2.1)
      ((implEC hk L Δ qep_c maxForwardJumps cfg π (.var .zero) (.var (.succ .zero))).eval
        (.cons es (.cons ((CkaSmCd ℓ Pt).qenc t) .nil))) := by
  let Cd := CkaSmCd ℓ Pt; unfold implEC; rw [eval_bind_ret]
  have h0 : (Expr.pair (O := OO_gc) (.var .zero) (.var (.succ .zero))).eval
      (.cons es (.cons (Cd.qenc t) .nil)) = (es, Cd.qenc t) := rfl
  rw [h0]; clear h0
  rcases t with (((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P <;>
    dsimp only [Cd, ckaSMCodec, eval_caseSum_gb, eval_bind]
  · exact allWFPathsG_bind (c₁ := 2) (c₂ := 0)
      (gen_transmitEC_wfit hb hHk L Δ qep_c π hk_lt hqIn _ _ _ rfl (by ewf hh) (by ewf hInv))
      fun ⟨_, _⟩ h => allWFPathsB_ret h
  · exact allWFPathsG_bind (c₁ := 2) (c₂ := 0)
      (gen_challEC_wfit hb hHk L Δ qep_c cfg hcfg_msg π hk_lt hqIn _ _ _ rfl (by ewf hh) (by ewf hInv))
      fun ⟨_, _⟩ h => allWFPathsB_ret h
  · exact allWFPathsG_bind (c₁ := 2) (c₂ := 0)
      (gen_deliverEC_wfit hb hHk L cfg hk_lt hqIn _ _ _ rfl (by ewf hh) (by ewf hInv))
      fun ⟨_, _⟩ h => allWFPathsB_ret h
  · exact allWFPathsG_bind (c₁ := 2) (c₂ := 0)
      (gen_injectEC_wfit hb hHk L Δ qep_c cfg hk_lt hqIn _ _ _ rfl (by ewf hh) (by ewf hInv))
      fun ⟨_, _⟩ h => allWFPathsB_ret h
  · exact allWFPathsG_bind (c₁ := 2) (c₂ := 0)
      (gen_corrEC_wfit (P := P) hHk L π hk_lt _ _ _ rfl (by ewf hh) (by ewf hInv))
      fun ⟨_, _⟩ h => allWFPathsB_ret h

attribute [local irreducible] vSendC deliverEC injectEC

theorem gen_bucketAuth_tr_wfit [Zero Pt] {qep : ℕ} {stT : Ty (CkaSig ℓ Pt)}
    (hb : F8Bnd Pt ℓ w n qep q)
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra (fun _ _ => True) hk)
    (qep_c : ℕ) {k : ℕ} (hk_lt : k < q) {P : Party} {pm : MsgT ℓ} {r : Option BV}
    {Γ'} {ρ : Env Γ'} (proj : stT.denote → (esTy (VpT_g) hsT).denote)
    {es0E : Expr OO_gc Γ' (esTy (VpT_g) hsT)}
    {pE : Expr OO_gc Γ' .bool} {rE : Expr OO_gc Γ' (.opt (.base .ccoins))}
    {condE : Expr OO_gc Γ' .bool} {ret0E retNoneE : Expr OO_gc Γ' (.prod (CkaSmRT ℓ Pt) stT)}
    {vSendComp : Comp OO_gc I' (GsT_g :: Γ')
      (.prod (.opt (.prod (VpT_g) (CkaHdrCtT ℓ Pt))) hsT)}
    {retFailE : Expr OO_gc ((.prod (.opt (.prod (VpT_g) (CkaHdrCtT ℓ Pt))) hsT) ::
      GsT_g :: Γ') (.prod (CkaSmRT ℓ Pt) stT)}
    {retSuccE : Expr OO_gc ((.prod (VpT_g) (CkaHdrCtT ℓ Pt)) ::
      (.prod (.opt (.prod (VpT_g) (CkaHdrCtT ℓ Pt))) hsT) ::
      GsT_g :: Γ') (.prod (CkaSmRT ℓ Pt) stT)}
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (es0E.eval ρ).1)
    (hret0 : (ret0E.eval ρ).1 = .inl (.inl (.inl (.inl none))) ∧ (proj (ret0E.eval ρ).2).1 = (es0E.eval ρ).1)
    (hretNone : (retNoneE.eval ρ).1 = .inl (.inl (.inl (.inl none))) ∧ (proj (retNoneE.eval ρ).2).1 = (es0E.eval ρ).1)
    (hvSend : ∀ s1, ∃ hE1 pE1 mE1 rE1, vSendComp.eval (.cons s1 ρ) =
      (vSendC hk hE1 (.var .zero) pE1 (pGet (cGsSt (.var .zero)) pE1) mE1 (Expr.none (O := OO_gc)) rE1).eval (.cons s1 ρ))
    (hretFail : ∀ s1 vh, (retFailE.eval (.cons vh (.cons s1 ρ))).1 = .inl (.inl (.inl (.inl none))) ∧
      (proj (retFailE.eval (.cons vh (.cons s1 ρ))).2).1 = (es0E.eval ρ).1)
    (hretSucc : ∀ s1 vh st' ct,
      (retSuccE.eval (.cons (st', ct) (.cons vh (.cons s1 ρ)))).1 = .inl (.inl (.inl (.inl (some ct)))) ∧
      ((s1.2.2.2.1.1 ≤ q - k ∧ s1.2.2.2.1.2 ≤ q - k) → s1.1 = (es0E.eval ρ).1.1 →
        (if pE.eval ρ then s1.2.2.2.2.1.1 else s1.2.2.2.2.1.2) ≤ q - k →
        (if pE.eval ρ then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) + 1 ≤ q - k →
        s1.2.2.2.2.2.2.1 = (es0E.eval ρ).1.2.2.2.2.2.2.1 → GenVpWFit locSS locRS VpExtra (q - k) st' →
        GenGsWFit locSS locRS VpExtra n q k (proj (retSuccE.eval (.cons (st', ct) (.cons vh (.cons s1 ρ)))).2).1)) :
    AllWFPathsG WF_W useQ 2
      (fun res => sharedWF_f8 Pt ℓ w n q (.inl (.inl (.inl (.inl (P, pm, r)))))
          ((CkaSmCd ℓ Pt).rdec (.inl (.inl (.inl (.inl (P, pm, r))))) res.1) ∧
        GenGsWFit locSS locRS VpExtra n q k (proj res.2).1)
      ((Comp.ite condE (Comp.ret ret0E) (Comp.caseOpt (cEpMgmtE 3 qep_c (esG es0E) pE (isSomeE rE))
        (Comp.ret retNoneE) (Comp.bind vSendComp (Comp.caseOpt (.fst (.var .zero))
          (Comp.ret retFailE) (Comp.ret retSuccE))))).eval ρ) := by
  have hInv0 := GenGsWFit.mono (Nat.le_succ k) hInv
  refine allWFPathsB_ite
    (fun _ => allWFPathsB_ret (by rw [hret0.1, hret0.2]; exact ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩))
    (fun _ => allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret (by rw [hretNone.1, hretNone.2]; exact ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩))
      (fun s1 hep => ?_))
  obtain ⟨hs1_st, hs1_epA, hs1_epB, hs1_idxP, hs1_idxO, hs1_tr⟩ :=
    gen_cEpMgmtE_step (O' := OO_gc) (locSS := locSS) (locRS := locRS) (VpExtra := VpExtra)
      3 qep_c n q k hk_lt (esG es0E) pE (isSomeE rE) ρ hInv hep
  obtain ⟨hE1, pE1, mE1, rE1, hvSend_eq⟩ := hvSend s1
  rw [eval_bind, hvSend_eq]
  refine allWFPathsG_bind (c₁ := 2) (c₂ := 0)
    (gen_vSendC_wfit (m := q - (k + 1)) hb.ptFixed hHk hb.hq32 (by omega)
      hE1 (.var .zero) pE1 (pGet (cGsSt (.var .zero)) pE1) mE1 (Expr.none (O := OO_gc)) rE1
      (.cons s1 ρ) trivial (by rw [pGet_eval_ite]; dsimp only [cGsSt]; dsimp_ev; rw [hs1_st]; exact genGsWFit_pGet_st hInv _))
    fun ⟨vsOpt, h'⟩ ⟨_, hvs⟩ => allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret (by rw [(hretFail s1 (vsOpt, h')).1, (hretFail s1 (vsOpt, h')).2]; exact ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩))
      (fun ⟨st', hdr, ct⟩ hvs_eq => ?_)
  have hm1 : q - (k + 1) + 1 = q - k := by omega
  dsimp_ev at hvs_eq; obtain ⟨hst', hhdr, hct60, hcap_tr, _⟩ := hvs st' hdr ct hvs_eq
  rw [hm1] at hst' hhdr
  obtain ⟨hsucc1, hsucc2⟩ := hretSucc s1 (vsOpt, h') st' (hdr, ct)
  refine allWFPathsB_ret ⟨?_,
    hsucc2 ⟨hs1_epA, hs1_epB⟩ hs1_st hs1_idxO (hm1 ▸ Nat.add_le_add_right hs1_idxP 1) hs1_tr hst'⟩
  rw [hsucc1]
  exact sharedWF_f8_tr_some (qep := qep) hb.ptFixed hb.win hb.hℓ hb.hW (le_qk_lt_two_pow_60 hhdr hb.hq32) hct60 hcap_tr

theorem gen_bucketAuth_cr_wfit {stT : Ty (CkaSig ℓ Pt)}
    (hHk : GenHooksCWFit useQ WF_W w n q locSS locRS VpExtra (fun _ _ => True) hk)
    {k : ℕ} (hk_lt : k < q) (P : Party) {Γ'} {ρ : Env Γ'}
    (proj : stT.denote → (esTy (VpT_g) hsT).denote)
    {es0E : Expr OO_gc Γ' (esTy (VpT_g) hsT)}
    {pE : Expr OO_gc Γ' .bool} {ret0E : Expr OO_gc Γ' (.prod (CkaSmRT ℓ Pt) stT)}
    {revComp : Comp OO_gc I' Γ' (.prod (.opt (CkaPsT ℓ Pt)) hsT)}
    {retFailE : Expr OO_gc ((.prod (.opt (CkaPsT ℓ Pt)) hsT) :: Γ') (.prod (CkaSmRT ℓ Pt) stT)}
    {retSuccE : Expr OO_gc ((CkaPsT ℓ Pt) :: (.prod (.opt (CkaPsT ℓ Pt)) hsT) :: Γ')
      (.prod (CkaSmRT ℓ Pt) stT)}
    (hInv : GenGsWFit locSS locRS VpExtra n q (k + 1) (es0E.eval ρ).1)
    (hret0 : (ret0E.eval ρ).1 = .inr none ∧ (proj (ret0E.eval ρ).2).1 = (es0E.eval ρ).1)
    (hrev : revComp.eval ρ = (hk.reveal (esH es0E) (esG es0E) pE (pGet (cGsSt (esG es0E)) pE)).eval ρ)
    (hretFail : ∀ rh, (retFailE.eval (.cons rh ρ)).1 = .inr none ∧
      (proj (retFailE.eval (.cons rh ρ)).2).1 = (es0E.eval ρ).1)
    (hretSucc : ∀ rh stOut, (retSuccE.eval (.cons stOut (.cons rh ρ))).1 = .inr (some stOut) ∧
      ∃ sE' pE', (proj (retSuccE.eval (.cons stOut (.cons rh ρ))).2).1 =
          (cAfterCorrE (O' := OO_gc) (q + 1) sE' pE').eval (.cons stOut (.cons rh ρ)) ∧
        sE'.eval (.cons stOut (.cons rh ρ)) = (esG es0E).eval ρ) :
    AllWFPathsG WF_W useQ 2
      (fun res => sharedWF_f8 Pt ℓ w n q (.inr P) ((CkaSmCd ℓ Pt).rdec (.inr P) res.1) ∧
        GenGsWFit locSS locRS VpExtra n q k (proj res.2).1)
      ((Comp.ite (orE (esAbort es0E) (orE (cGsWin (esG es0E)) (.not (cCorrAllowedE (q + 1) (esG es0E) pE))))
        (Comp.ret ret0E) (Comp.bind revComp (Comp.caseOpt (.fst (.var .zero))
          (Comp.ret retFailE) (Comp.ret retSuccE)))).eval ρ) := by
  have hInv0 := GenGsWFit.mono (Nat.le_succ k) hInv
  refine allWFPathsB_ite
    (fun _ => allWFPathsB_ret (by rw [hret0.1, hret0.2]; exact ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩))
    (fun _ => ?_)
  rw [eval_bind, hrev]
  refine allWFPathsG_bind (c₁ := 2) (c₂ := 0)
    (hHk.reveal_wf (m := q - (k + 1)) (by omega) _ _ _ _ _ P trivial (by rw [pGet_eval_ite]; exact genGsWFit_pGet_st hInv _))
    fun ⟨revOpt, h'⟩ ⟨_, hrev_ok⟩ => allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret (by rw [(hretFail (revOpt, h')).1, (hretFail (revOpt, h')).2]; exact ⟨sharedWF_f8_dflt ℓ w n q _, hInv0⟩))
      (fun stOut hstOut => ?_)
  dsimp_ev at hstOut
  obtain ⟨h1, sE', pE', heq, hsEq⟩ := hretSucc (revOpt, h') stOut
  exact allWFPathsB_ret ⟨by rw [h1]; exact hrev_ok stOut hstOut,
    by rw [heq]; exact gen_cAfterCorrE_wfit _ _ _ (hsEq.symm ▸ hInv0)⟩

/-- Unified party initialization `GenGsWFit` lemma covering Group B (`mkParties`), `redFSPriv`,
and `redFSAuth`. -/
theorem genGsWFit_init_mkParties_gen
    (ss0 : ssvT.denote) (rs0 : rsvT.denote)
    (γA γB : γvT.denote) (σ : svT.denote) (b : Bool)
    (hss : ∀ ss, locSS ss0 = some ss → ss.lastIndex = 0)
    (hrs : ∀ rs, locRS rs0 = some rs → RSReach maxForwardJumps 0 rs ∧ rs.skippedKeys.length = 0)
    (hexA : VpExtra (false, σ, none, fun ep => if ep = 0 then some rs0 else none, γA, none, 0))
    (hexB : VpExtra (true, σ, some ss0, fun _ => none, γB, none, 0)) :
    GenGsWFit locSS locRS VpExtra n q q
      (((false, σ, none, fun ep => if ep = 0 then some rs0 else none, γA, none, 0),
        (true, σ, some ss0, fun _ => none, γB, none, 0)),
        b, false, (0, 0), (0, 0), none, [], [],
        ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []) := by
  dsimp only [GenGsWFit, GenVpWFit]; rw [Nat.sub_self]
  refine ⟨⟨le_rfl, fun _ h => (opt_none_ne_some h).elim,
      fun ep hep => by simp [show ep ≠ 0 by intro h; subst h; exact Nat.lt_irrefl 0 hep], ?_, ?_, hexA⟩,
    ⟨le_rfl, fun ssv hssv ss hs => by injection hssv with hssv; subst hssv; rw [hss ss hs],
      fun _ _ => rfl, fun _ _ h => (opt_none_ne_some h).elim, by simp [vrSkippedSum], hexB⟩,
    le_rfl, le_rfl, le_rfl, le_rfl, fun _ hr => by cases hr⟩
  · intro ep rsv hrsv rs hrs'
    by_cases he0 : ep = 0
    · simp only [he0, ↓reduceIte, Option.some.injEq] at hrsv; subst hrsv; exact (hrs rs hrs').1
    · simp only [he0, ↓reduceIte] at hrsv; exact (opt_none_ne_some hrsv).elim
  · unfold vrSkippedSum
    have hr1 : List.range (0 + 1) = [0] := rfl
    rw [hr1, List.map_singleton, List.sum_singleton]; simp only [↓reduceIte, Option.bind]
    cases h : locRS rs0 with
    | none => exact Nat.zero_le _
    | some rs => dsimp only; rw [(hrs rs h).2]; exact Nat.zero_le _

end EngineBody
end GenEngineSteps

/-! ## 3. Shared FS Reveal-Unlift & Remote-Recv Helpers -/

section SharedFsHelpers

theorem list_sum_map_le_of_eq_except (i : ℕ) (f1 f2 : ℕ → ℕ) (c0 : ℕ)
    (hi : f1 i = f2 i ∨ f1 i = c0) (hne : ∀ ep, ep ≠ i → f1 ep = f2 ep) :
    ∀ (xs : List ℕ), xs.Nodup → (xs.map f1).sum ≤ (xs.map f2).sum + if i ∈ xs then c0 else 0
  | [], _ => by simp
  | ep :: rest, hnd => by
      obtain ⟨hnm, hnd_r⟩ := List.nodup_cons.mp hnd
      have ih := list_sum_map_le_of_eq_except i f1 f2 c0 hi hne rest hnd_r
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases hei : i = ep
      · subst hei; simp only [true_or, ↓reduceIte, hnm] at ih ⊢
        rcases hi with h1 | h2 <;> [rw [h1]; rw [h2]] <;> omega
      · simp only [hei, false_or, hne ep (Ne.symm hei)]; omega

theorem fsReveal_foldr_eq {xs : List ℕ} {g : ℕ → (ℕ → Option RsT) → ℕ → Option RsT}
    {f : ℕ → Option RsT} (hstep : ∀ idx acc, g idx acc = Function.update acc idx (f idx)) :
    ∀ ep, (xs.foldr g (fun _ => none)) ep =
      (xs.foldr (fun idx acc => Function.update acc idx (f idx)) (fun _ => none)) ep := fun ep =>
  congrFun (congrArg (fun F => xs.foldr F (fun _ => none)) (funext fun idx => funext (hstep idx))) ep
theorem fsReveal_unlift_wfit {Pt : Type} [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {ℓ w n qep q m : ℕ} {α : Type} (hb : F8Bnd Pt ℓ w n qep q)
    (hm : m < q) {P : Party} {ps : (CkaPsT ℓ Pt).denote}
    {locRS : α → Option RsT} {vpVR_fn : ℕ → Option α} {tc : ℕ} {rng : List ℕ}
    {f_unlift : ℕ → Option RsT} {rsExt : Option RsT} (i : ℕ)
    (htc_le : tc ≤ m) (htcur_eq : (ckaPsDec ps).tcur = tc)
    (hvs_bound : ∀ ss, (ckaPsDec ps).vS = some ss → ss.lastIndex < 2 ^ 60)
    (hvR_eq : (ckaPsDec ps).vR =
      (rng.take (q + 1)).foldr (fun idx acc => Function.update acc idx (f_unlift idx)) (fun _ => none))
    (hnone_vp : ∀ ep > tc, vpVR_fn ep = none)
    (hvr_vp : ∀ ep rsv, vpVR_fn ep = some rsv → ∀ rs, locRS rsv = some rs → RSReach maxForwardJumps m rs)
    (hsk_vp : vrSkippedSum tc (fun ep => (vpVR_fn ep).bind locRS) ≤ m * maxForwardJumps)
    (hf_none : ∀ ep, vpVR_fn ep = none → f_unlift ep = none)
    (hf_some : ∀ ep rsv, vpVR_fn ep = some rsv →
      (f_unlift ep = locRS rsv) ∨ (ep = i ∧ f_unlift ep = rsExt))
    (hrsExt : ∀ rs, rsExt = some rs →
      rs.lastIndex < 2 ^ 60 ∧ (∀ kv ∈ rs.skippedKeys, kv.1 < 2 ^ 60) ∧
      rs.skippedKeys.length ≤ 260112 * (q + 2) + m * maxForwardJumps) :
    sharedWF_f8 Pt ℓ w n q (.inr P) (some (ckaPsDec ps)) := by
  let vR_out := (rng.take (q + 1)).foldr (fun idx acc => Function.update acc idx (f_unlift idx)) (fun _ => none)
  have hq32 := hb.hq32
  have hm_reach60 : m * (maxForwardJumps + 1) < 2 ^ 60 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : m ≤ q + 1)) (q1_jumps_lt_two_pow_60 hq32)
  refine sharedWF_f8_cr_of_skSum (qep := qep) hb.ptFixed hb.win hb.hℓ hb.hW
    (by rw [htcur_eq]; omega)
    (by rw [htcur_eq]; have : (2 ^ 32 : ℕ) < 2 ^ 60 := (by decide); omega)
    hvs_bound ?_ ?_ ?_
  · intro ep hep; rw [htcur_eq] at hep; rw [hvR_eq]
    rcases foldr_update_none_or_apply f_unlift (rng.take (q + 1)) ep with h0 | hf
    · exact h0
    · rw [hf]; exact hf_none ep (hnone_vp ep hep)
  · intro ep rs hrs; rw [hvR_eq] at hrs
    rcases foldr_update_none_or_apply f_unlift (rng.take (q + 1)) ep with h0 | hf
    · rw [h0] at hrs; exact (opt_none_ne_some hrs).elim
    · rw [hf] at hrs
      rcases hvp : vpVR_fn ep with _ | rsv
      · rw [hf_none ep hvp] at hrs; exact (opt_none_ne_some hrs).elim
      · rcases hf_some ep rsv hvp with heq | ⟨_, heq⟩
        · rw [heq] at hrs; obtain ⟨hlast, hsk⟩ := hvr_vp ep rsv hvp rs hrs
          exact ⟨lt_of_le_of_lt hlast hm_reach60, fun kv hkv => lt_of_le_of_lt (le_trans (hsk kv hkv) hlast) hm_reach60⟩
        · rw [heq] at hrs; obtain ⟨hl, hsk, _⟩ := hrsExt rs hrs; exact ⟨hl, hsk⟩
  · rw [hvR_eq, htcur_eq]
    have hle_f : vrSkippedSum tc vR_out ≤ vrSkippedSum tc f_unlift := by
      unfold vrSkippedSum; refine sum_map_le_sum_map _ fun ep _ => ?_
      dsimp only [vR_out]
      rcases foldr_update_none_or_apply f_unlift (rng.take (q + 1)) ep with h0 | hf
      · rw [h0]; exact Nat.zero_le _
      · rw [hf]
    let c0 := match rsExt with | none => 0 | some rs => rs.skippedKeys.length
    have hf_split : vrSkippedSum tc f_unlift ≤
        vrSkippedSum tc (fun ep => (vpVR_fn ep).bind locRS) + c0 := by
      unfold vrSkippedSum
      have h := list_sum_map_le_of_eq_except i
        (fun ep => match f_unlift ep with | none => 0 | some rs => rs.skippedKeys.length)
        (fun ep => match (vpVR_fn ep).bind locRS with | none => 0 | some rs => rs.skippedKeys.length)
        c0 ?_ ?_ (List.range (tc + 1)) List.nodup_range
      · by_cases hi_mem : i ∈ List.range (tc + 1)
        · simp only [hi_mem, ↓reduceIte] at h; exact h
        · simp only [hi_mem, ↓reduceIte, Nat.add_zero] at h; exact le_trans h (Nat.le_add_right _ _)
      · rcases hvp : vpVR_fn i with _ | rsv
        · rw [hf_none i hvp]; exact Or.inl rfl
        · rcases hf_some i rsv hvp with heq | ⟨_, heq⟩ <;> [exact Or.inl (by rw [heq]; rfl); exact Or.inr (by rw [heq])]
      · intro ep hne
        rcases hvp : vpVR_fn ep with _ | rsv
        · rw [hf_none ep hvp]; rfl
        · rcases hf_some ep rsv hvp with heq | ⟨heq, _⟩
          · rw [heq]; rfl
          · exact (hne heq).elim
    have hc0 : c0 ≤ 260112 * (q + 2) + m * maxForwardJumps := by
      dsimp only [c0]; rcases h : rsExt with _ | rs
      · exact Nat.zero_le _
      · exact (hrsExt rs h).2.2
    have hq_sk : m * maxForwardJumps ≤ q * 25000 := by unfold maxForwardJumps; nlinarith
    have hvp_sk : vrSkippedSum tc (fun ep => (vpVR_fn ep).bind locRS) ≤ q * 25000 := by
      unfold maxForwardJumps at hsk_vp; nlinarith
    exact le_trans hle_f (le_trans hf_split (by omega))

/-- Shared local-FS receive postcondition closer for `fsFsRecvC_genWFit` and `mbFsRecvC_genWFit`. -/
theorem fsRecv_local_post_wfit {Pt : Type} {α : Type} {ℓ n q B0 m : ℕ}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hB0 : B0 ≤ (q + 1) * (maxForwardJumps + 1))
    {locRS : α → Option RsT} {rsv0 rsv' : α} {rs rs' : RsT} {hdr : Header Pt} {e : CtT}
    {idxMsg : ℕ × MsgT ℓ} (hrsv0 : locRS rsv0 = some rs) (hrsv' : locRS rsv' = some rs')
    (hrs : RSReach maxForwardJumps m rs) (hser_in : 9 * e.2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec_some : ((fsAtomicB C ℓ encT idOf B0).receive rs hdr e).map
      (fun (rs₁, rawIdx, m₁) => (rs₁, min rawIdx B0, m₁)) = some (rs', idxMsg)) :
    (∀ rs'', locRS rsv' = some rs'' → RSReach maxForwardJumps (m + 1) rs'') ∧
      (locRS rsv' = none → locRS rsv0 = none) ∧
      skippedLen (locRS rsv') ≤ skippedLen (locRS rsv0) + maxForwardJumps ∧
      idxMsg.1 < 2 ^ 60 ∧ (BitCodec.encode idxMsg.2).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  obtain ⟨⟨rs_raw, rawIdx, m_raw⟩, hrec, hpair⟩ := Option.map_eq_some_iff.mp hrec_some
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  rcases e with ⟨cIdx, wsc⟩; dsimp only at hser_in
  obtain ⟨_, hrs', hsk_grow, hm_len⟩ := fsAtomicB_receive_wfit C ℓ encT idOf B0 m hrs hrec
  rw [hrsv', hrsv0]; dsimp only [skippedLen]; unfold sessQueryMaxF8 at hser_in
  exact ⟨fun _ h => Option.some.inj h ▸ hrs', fun h => (opt_some_ne_none h).elim, hsk_grow,
    min_rawIdx_B0_lt60 hq32 hB0, by omega⟩

/-- Shared remote-FS receive postcondition closer for `fsFsRecvC_genWFit` and `mbFsRecvC_genWFit`. -/
theorem fsRecv_remote_post_wfit {Pt : Type} {α : Type} {ℓ n m msgIdx idx' : ℕ}
    {locRS : α → Option RsT} {rsv0 rsv_none rsv' : α} (mo' : Option (MsgT ℓ))
    (recVal : Option ((Bool × ℕ × ℕ) × MsgT ℓ × Header Pt × CtT)) {pm' : MsgT ℓ}
    (hrsv0 : locRS rsv0 = none) (hrsv_none : locRS rsv_none = none) (hidx60 : msgIdx < 2 ^ 60)
    (hOut : (match mo' with
      | none => match recVal with | none => none | some r0 => some (some (rsv_none, msgIdx, r0.2.1))
      | some msg => some (some (rsv_none, msgIdx, msg))) = some (some (rsv', idx', pm')))
    (hmo_len : ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
    (hrec_len : ∀ r, recVal = some r → (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n) :
    (∀ rs', locRS rsv' = some rs' → RSReach maxForwardJumps (m + 1) rs') ∧
      (locRS rsv' = none → locRS rsv0 = none) ∧
      skippedLen (locRS rsv') ≤ skippedLen (locRS rsv0) + maxForwardJumps ∧
      idx' < 2 ^ 60 ∧ (BitCodec.encode pm').length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  cases mo' with
  | none =>
    cases recVal with
    | none => exact (opt_none_ne_some hOut).elim
    | some r0 =>
      injection hOut with hOut; injection hOut with hOut
      rcases Prod.mk.inj hOut with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      rw [hrsv_none]; have hr0_len := hrec_len r0 rfl; unfold sessQueryMaxF8 at hr0_len
      exact ⟨fun _ h => (opt_none_ne_some h).elim, fun _ => hrsv0, Nat.zero_le _, hidx60, by omega⟩
  | some msg =>
    injection hOut with hOut; injection hOut with hOut
    rcases Prod.mk.inj hOut with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    rw [hrsv_none]
    exact ⟨fun _ h => (opt_none_ne_some h).elim, fun _ => hrsv0, Nat.zero_le _, hidx60, hmo_len msg rfl⟩

end SharedFsHelpers

/-! ## 4. Group B: Local-FS `HooksC` Bridge and 5 CKA/PRNG Reductions -/

section GroupB

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
  {C : Crypto} {Dh : DHFun BV Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}

local notation "OO_gb" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0

theorem gen_reveal_cr_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ} (hb : F8Bnd Pt ℓ w n qep q)
    {γvT svT : Ty (CkaSig ℓ Pt)} {m : ℕ} (hm_q : m ≤ q)
    {vp : (VpTblT ℓ Pt γvT svT).denote} (hvp : GenVpWFit some some (fun _ => True) m vp) (P : Party)
    {ps : (CkaPsT ℓ Pt).denote} (hvs_eq : (ckaPsDec ps).vS = vp.2.2.1)
    (hvr_eq : (ckaPsDec ps).vR = vp.2.2.2.1) (htc_eq : (ckaPsDec ps).tcur = vp.2.2.2.2.2.2) :
    sharedWF_f8 Pt ℓ w n q (.inr P) (some (ckaPsDec ps)) := by
  obtain ⟨htc, hvs, hnone, hvr, hsk, _⟩ := hvp
  have hq32 := hb.hq32
  dsimp only [VpTblT, GenVpT, vpTblTy, vpTy, Ty.denote] at htc
  have hm25k_lt : m * (maxForwardJumps + 1) < 2 ^ 60 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : m ≤ q + 1)) (q1_jumps_lt_two_pow_60 hq32)
  refine sharedWF_f8_cr_of_skSum (qep := qep) hb.ptFixed hb.win hb.hℓ hb.hW (by rw [htc_eq]; omega)
    (by rw [htc_eq]; have : (2 ^ 32 : ℕ) < 2 ^ 60 := (by decide); omega)
    (fun ss hss => by rw [hvs_eq] at hss; have := hvs ss hss ss rfl; omega)
    (fun ep hep => by rw [hvr_eq]; exact hnone ep (htc_eq ▸ hep))
    (fun ep rs hrs => by
      rw [hvr_eq] at hrs; obtain ⟨hlast, hkv_le⟩ := hvr ep rs hrs rs rfl
      exact ⟨by omega, fun kv hkv => by have := hkv_le kv hkv; omega⟩)
    (by
      have hbind : (fun ep => (vp.2.2.2.1 ep).bind some) = vp.2.2.2.1 := by
        funext ep; cases vp.2.2.2.1 ep <;> rfl
      rw [hbind] at hsk; rw [htc_eq, hvr_eq]; unfold maxForwardJumps at hsk; nlinarith)

structure LocalHooksCWFit {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface (CkaSig ℓ Pt) (unifSpec + W)} {γvT svT hsT : Ty (CkaSig ℓ Pt)}
    (hk : HooksC OO_gb I' γvT svT (.base .ss) (.base .rs) hsT) : Prop where
  startSend_wf : ∀ {Γ'} (hE : Expr OO_gb Γ' hsT)
    (ctxE : Expr OO_gb Γ' (cGsTy (VpTblT ℓ Pt γvT svT))) (pE : Expr OO_gb Γ' .bool)
    (tE : Expr OO_gb Γ' .nat) (γE : Expr OO_gb Γ' γvT) (σE : Expr OO_gb Γ' svT)
    (rE : Expr OO_gb Γ' (.opt (.base .ccoins))) (ρ : Env Γ'),
    AllWFPaths (fun _ _ => True) (fun res => ∀ x, res.1 = some x → x.2.2.2.lastIndex = 0)
      ((hk.startSend hE ctxE pE tE γE σE rE).eval ρ)
  startRecv_wf : ∀ {Γ'} (hE : Expr OO_gb Γ' hsT)
    (ctxE : Expr OO_gb Γ' (cGsTy (VpTblT ℓ Pt γvT svT))) (pE : Expr OO_gb Γ' .bool)
    (tE : Expr OO_gb Γ' .nat) (γE : Expr OO_gb Γ' γvT) (σE : Expr OO_gb Γ' svT)
    (tnE : Expr OO_gb Γ' (.base .t)) (ρ : Env Γ'),
    AllWFPaths (fun _ _ => True)
      (fun res => ∀ x, res.1 = some (some x) → RSReach maxForwardJumps 0 x.2.2 ∧ x.2.2.skippedKeys.length = 0)
      ((hk.startRecv hE ctxE pE tE γE σE tnE).eval ρ)
  fsSend_eq : ∀ {Γ'} (hE : Expr OO_gb Γ' hsT)
    (ctxE : Expr OO_gb Γ' (cGsTy (VpTblT ℓ Pt γvT svT))) (pE : Expr OO_gb Γ' .bool)
    (tE : Expr OO_gb Γ' .nat) (ssE : Expr OO_gb Γ' (.base .ss))
    (hdrE : Expr OO_gb Γ' (CkaHdrT ℓ Pt)) (mE : Expr OO_gb Γ' (.base .msg))
    (pairE : Expr OO_gb Γ' (.opt (.prod (.base .msg) (.base .msg)))) (ρ : Env Γ'),
    (hk.fsSend hE ctxE pE tE ssE hdrE mE pairE).eval ρ =
      pure (some ((fsAtomicB C ℓ encT idOf B0).send (ssE.eval ρ) (hdrE.eval ρ) (mE.eval ρ)), hE.eval ρ)
  fsRecv_eq : ∀ {Γ'} (hE : Expr OO_gb Γ' hsT)
    (ctxE : Expr OO_gb Γ' (cGsTy (VpTblT ℓ Pt γvT svT))) (pE : Expr OO_gb Γ' .bool)
    (tE : Expr OO_gb Γ' .nat) (rsE : Expr OO_gb Γ' (.base .rs))
    (hdrE : Expr OO_gb Γ' (CkaHdrT ℓ Pt)) (eE : Expr OO_gb Γ' (.base .ct))
    (recE : Expr OO_gb Γ' (.opt (.prod (.prod .bool (.prod .nat .nat))
      (.prod (.base .msg) (CkaHdrCtT ℓ Pt))))) (ρ : Env Γ'),
    (hk.fsRecv hE ctxE pE tE rsE hdrE eE recE).eval ρ =
      pure (some (((fsAtomicB C ℓ encT idOf B0).receive (rsE.eval ρ) (hdrE.eval ρ) (eE.eval ρ)).map
        fun (rs', idx, m) => (rs', min idx B0, m)), hE.eval ρ)
  commit_wf : ∀ {Γ'} (hE : Expr OO_gb Γ' hsT)
    (ctxE : Expr OO_gb Γ' (cGsTy (VpTblT ℓ Pt γvT svT))) (pE : Expr OO_gb Γ' .bool)
    (oldE newE : Expr OO_gb Γ' (VpTblT ℓ Pt γvT svT)) (ρ : Env Γ'),
    AllWFPaths (fun _ _ => True)
      (fun res => ∀ vp', res.1 = some vp' → vp'.2.2.1 = (newE.eval ρ).2.2.1 ∧
        vp'.2.2.2.1 = (newE.eval ρ).2.2.2.1 ∧ vp'.2.2.2.2.2.2 = (newE.eval ρ).2.2.2.2.2.2)
      ((hk.commit hE ctxE pE oldE newE).eval ρ)
  reveal_wf : ∀ {Γ'} (hE : Expr OO_gb Γ' hsT)
    (ctxE : Expr OO_gb Γ' (cGsTy (VpTblT ℓ Pt γvT svT))) (pE : Expr OO_gb Γ' .bool)
    (vpE : Expr OO_gb Γ' (VpTblT ℓ Pt γvT svT)) (ρ : Env Γ'),
    AllWFPaths (fun _ _ => True)
      (fun res => ∀ ps, res.1 = some ps → (ckaPsDec ps).vS = (vpE.eval ρ).2.2.1 ∧
        (ckaPsDec ps).vR = (vpE.eval ρ).2.2.2.1 ∧ (ckaPsDec ps).tcur = (vpE.eval ρ).2.2.2.2.2.2)
      ((hk.reveal hE ctxE pE vpE).eval ρ)

theorem LocalHooksCWFit.toGenHooksCWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ} (hb : F8Bnd Pt ℓ w n qep q)
    {ιW : Type} {W : OracleSpec ιW} {I' : Iface (CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT hsT : Ty (CkaSig ℓ Pt)} {hk : HooksC OO_gb I' γvT svT (.base .ss) (.base .rs) hsT}
    (hHk : LocalHooksCWFit hk) :
    GenHooksCWFit false (fun _ _ => True) w n q some some (fun _ => True) (fun _ _ => True) hk where
  hs_mono _ _ _ := trivial
  vpExtra_setVS _ := trivial
  vpExtra_setVR_same _ _ _ := trivial
  startSend_wf _ _ _ _ _ _ _ ρ _ :=
    (hHk.startSend_wf _ _ _ _ _ _ _ ρ).mono (k₁ := none) (k₂ := none) (fun _ h =>
      ⟨trivial, fun x hx ss hss => Option.some.inj hss ▸ h x hx⟩) trivial
  startRecv_wf _ _ _ _ _ _ _ ρ _ _ _ _ :=
    (hHk.startRecv_wf _ _ _ _ _ _ _ ρ).mono (k₁ := none) (k₂ := none) (fun _ h =>
      ⟨trivial, fun x hx => ⟨fun rs hrs => Option.some.inj hrs ▸ h x hx, trivial⟩⟩) trivial
  fsSend_wf := fun {m} hm {_} _ _ _ _ ssE hdrE mE _ ρ _ hss hhdr60 => by
    change AllWFPaths _ _ _; rw [hHk.fsSend_eq]; refine AllWFPathsB.pure ⟨trivial, fun ss' ct h => ?_⟩
    have h := Option.some.inj h; have hss_le := hss (ssE.eval ρ) rfl
    obtain ⟨hlast, hct60, htr, hch⟩ := fsAtomicB_send_wfit (q := q) (n := n) hb.ptFixed C encT idOf B0
      (ssE.eval ρ) (hdrE.eval ρ) (mE.eval ρ) hhdr60 (le_m1_lt_two_pow_60 (by omega) hm hb.hq32)
    have hss_eq : ((fsAtomicB C ℓ encT idOf B0).send (ssE.eval ρ) (hdrE.eval ρ) (mE.eval ρ)).1 = ss' := congrArg Prod.fst h
    have hct_eq : ((fsAtomicB C ℓ encT idOf B0).send (ssE.eval ρ) (hdrE.eval ρ) (mE.eval ρ)).2 = ct := congrArg Prod.snd h
    exact ⟨fun s1 hs1 => by rw [← Option.some.inj hs1, ← hss_eq, hlast]; omega,
      hct_eq ▸ hct60, hct_eq ▸ htr, hct_eq ▸ hch⟩
  fsRecv_wf := fun {m} hm {_} _ _ _ _ rsE hdrE eE _ ρ _ hrsv _ _ hser _ => by
    change AllWFPaths _ _ _; rw [hHk.fsRecv_eq]; refine AllWFPathsB.pure ⟨trivial, fun rs' msgIdx pm h => ?_⟩
    obtain ⟨⟨rs0, rawIdx, pm0⟩, hrec, heq⟩ := Option.map_eq_some_iff.mp (Option.some.inj h)
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hraw, hrs', hsk, hpm⟩ := fsAtomicB_receive_wfit C ℓ encT idOf B0 m (hrsv (rsE.eval ρ) rfl) hrec
    have hidx60 : min rawIdx B0 < 2 ^ 60 :=
      (Nat.min_le_left _ _).trans_lt (lt_of_le_of_lt (hraw.trans (Nat.mul_le_mul_right _ (by omega : m + 1 ≤ q + 1)))
        (q1_jumps_lt_two_pow_60 hb.hq32))
    unfold sessQueryMaxF8 at hser
    exact ⟨fun rs1 h1 => Option.some.inj h1 ▸ hrs', (fun h => by cases h), hsk, hidx60, by omega⟩
  commit_wf := fun {_ _} _ _ _ _ newE ρ _ hnew =>
    (hHk.commit_wf _ _ _ _ newE ρ).mono (k₁ := none) (k₂ := none) (fun _ h => ⟨trivial, fun vp' hvp' => by
      obtain ⟨hvs, hvr, htc⟩ := h vp' hvp'; dsimp only [GenVpWFit] at hnew ⊢; rw [hvs, hvr, htc]; exact hnew⟩) trivial
  reveal_wf := fun {m} hm {_} _ _ _ vpE ρ P _ hvp =>
    (hHk.reveal_wf _ _ _ vpE ρ).mono (k₁ := none) (k₂ := none) (fun _ h => ⟨trivial, fun ps hps => by
      obtain ⟨hvs, hvr, htc⟩ := h ps hps
      exact gen_reveal_cr_wfit hb (by omega) hvp P hvs hvr htc⟩) trivial

local macro "wf_local_leaf" : tactic => `(tactic| (
  intro _ h
  dsimp only [realPartyE, vpSetΓ, vpMk, vpId, vpRoot, vpΓ, vpVS, vpVR, vpTcur, vpTcurNat,
    ckaPsDec, fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    Env.get_cons_zero, Env.get_cons_succ, Ty.denote] at h
  first
  | exact (opt_none_ne_some h).elim
  | exact (opt_some_none_ne_some_some h).elim
  | (injection h with h; subst h; first | rfl | exact fsAtomicB_initSender_lastIndex _ _ _ _ _ _ | exact ⟨rfl, rfl, rfl⟩)
  | (injection h with h; injection h with h; subst h; exact ⟨fsAtomicB_initReceiver_rsReach (Pt := Pt) C ℓ encT idOf B0 _, rfl⟩)))

local syntax "wf_walk" : tactic
local macro_rules
  | `(tactic| wf_walk) => `(tactic| (
    try dsimp only
    (first
     | rw [eval_bind_ret]
     | (rw [eval_bind]; refine (AllWFPathsB.true_trivial _).bind (k₂ := none) fun _ _ => ?_)
     | with_reducible refine allWFPathsB_ite (fun _ => ?_) (fun _ => ?_)
     | with_reducible refine allWFPathsB_caseOpt (fun _ => ?_) (fun _ _ => ?_)
     | (with_reducible refine allWFPathsB_ret ?_; wf_local_leaf)) <;> wf_walk))

local syntax "cka_startRecv_branch" : tactic
local macro_rules
  | `(tactic| cka_startRecv_branch) => `(tactic| (
    intro h
    try replace h := eq_some_some_of_ite_true h
    (first
     | split at h
     | exact (opt_none_ne_some h).elim
     | exact (opt_some_none_ne_some_some h).elim
     | (injection h with h; injection h with h; subst h
        exact ⟨fsAtomicB_initReceiver_rsReach (Pt := Pt) C ℓ encT idOf B0 _, rfl⟩)) <;> (revert h; cka_startRecv_branch)))

local macro "cka_startRecv_split" : tactic => `(tactic| (
  refine allWFPathsB_ret fun x hx => ?_
  dsimp only [ckaStartRecvAnsE, ckaStartRecvBucketAnsE, ckaStartRecvUAnsE,
    fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hx
  revert hx; cka_startRecv_branch))

theorem genGsWFit_init_mkParties [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {γvT svT : Ty (CkaSig ℓ Pt)} (n q : ℕ) {Γ'}
    (γAE γBE : Expr OO_gb Γ' γvT) (σE : Expr OO_gb Γ' svT) (kE : Expr OO_gb Γ' (.base .k))
    (bE : Expr OO_gb Γ' .bool) (ρ : Env Γ') :
    let parties := mkPartiesE γAE γBE σE
      (Expr.op (O := OO_gb) CryptoGames.CKA.CKAOp.fsInitSender kE)
      (Expr.op (O := OO_gb) CryptoGames.CKA.CKAOp.fsInitReceiver kE)
    GenGsWFit some some (fun _ => True) n q q
      ((cGsInitE (vpT := VpTblT ℓ Pt γvT svT) (.fst parties) (.snd parties) bE).eval ρ) :=
  genGsWFit_init_mkParties_gen _ _ _ _ _ _
    (fun _ h => Option.some.inj h ▸ fsAtomicB_initSender_lastIndex C ℓ encT idOf B0 _)
    (fun _ h => Option.some.inj h ▸ ⟨fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 _,
      fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 _⟩)
    trivial trivial

theorem genGsWFit_init_abortedParties [BitCodec Pt] (n q : ℕ) {Γ'}
    (γAE γBE : Expr OO_gb Γ' (.base .γ)) (bE : Expr OO_gb Γ' .bool) (ρ : Env Γ') :
    let parties := abortedPartiesE γAE γBE
    GenGsWFit (γvT := .base .γ) (svT := .opt (.base .sig)) some some (fun _ => True) n q q
      ((cGsInitE (vpT := VpTblT ℓ Pt (.base .γ) (.opt (.base .sig))) (.fst parties) (.snd parties) bE).eval ρ) := by
  dsimp only [GenGsWFit, GenVpWFit, cGsInitE, cGsMk, abortedPartiesE, vpMk, Ty.denote]; dsimp_ev
  rw [Nat.sub_self]
  refine ⟨⟨le_rfl, fun _ h => (opt_none_ne_some h).elim, fun _ _ => rfl,
      fun _ _ h => (opt_none_ne_some h).elim, by simp [vrSkippedSum], trivial⟩,
    ⟨le_rfl, fun _ h => (opt_none_ne_some h).elim, fun _ _ => rfl,
      fun _ _ h => (opt_none_ne_some h).elim, by simp [vrSkippedSum], trivial⟩,
    le_rfl, le_rfl, le_rfl, le_rfl, fun _ hr => by cases hr⟩

theorem initCKAEStateC_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] (n q : ℕ) (mo : Mode) {Γ'}
    (bE : Expr OO_gb Γ' .bool) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun es => GenGsWFit some some (fun _ => True) n q q es.1)
      ((initCKAEStateC mo bE : Comp OO_gb (CkaIf ℓ Pt) Γ' (esTy (CkaVpT ℓ Pt) (CkaHsT ℓ Pt))).eval ρ) := by
  unfold initCKAEStateC; rw [eval_bind_ret, eval_bind]
  refine (AllWFPathsB.true_trivial _).bind (k₂ := none) fun _ _ => ?_; rw [eval_bind]
  exact (AllWFPathsB.true_trivial _).bind (k₂ := none) fun _ _ =>
    allWFPathsB_ret (by rw [esMk, pair_eval]; exact genGsWFit_init_mkParties n q _ _ _ _ _ _)

theorem initPRNGEStateC_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] (n q : ℕ) (mo : Mode) {Γ'}
    (bE : Expr OO_gb Γ' .bool) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun es => GenGsWFit some some (fun _ => True) n q q es.1)
      ((initPRNGEStateC mo bE : Comp OO_gb (PrngIf ℓ Pt) Γ' (esTy (PrngVpT ℓ Pt) _)).eval ρ) := by
  unfold initPRNGEStateC; rw [eval_bind_ret, eval_bind]
  refine (AllWFPathsB.true_trivial _).bind (k₂ := none) fun _ _ => ?_; rw [eval_bind]
  exact (AllWFPathsB.true_trivial _).bind (k₂ := none) fun _ _ => allWFPathsB_caseOpt
    (fun _ => allWFPathsB_ret (by rw [esMk, pair_eval]; exact genGsWFit_init_abortedParties n q _ _ _ _))
    (fun _ _ => allWFPathsB_ret (by rw [esMk, pair_eval]; exact genGsWFit_init_mkParties n q _ _ _ _ _ _))

theorem initPRNGBucketAuthEStateC_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    (n q L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'} (bE : Expr OO_gb Γ' .bool) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun es => GenGsWFit some some (fun _ => True) n q q es.1)
      ((initPRNGBucketAuthEStateC L tL t bE : Comp OO_gb (PrngIf ℓ Pt) Γ' (esTy (PrngVpT ℓ Pt) (PbaHsT ℓ Pt))).eval ρ) := by
  unfold initPRNGBucketAuthEStateC; rw [eval_bind_ret, eval_bind]
  refine (AllWFPathsB.true_trivial _).bind (k₂ := none) fun _ _ => ?_; rw [eval_bind]
  exact (AllWFPathsB.true_trivial _).bind (k₂ := none) fun _ _ => allWFPathsB_caseOpt
    (fun _ => allWFPathsB_ret (by rw [esMk, pair_eval]; exact genGsWFit_init_abortedParties n q _ _ _ _))
    (fun _ _ => allWFPathsB_ret (by rw [esMk, pair_eval]; exact genGsWFit_init_mkParties n q _ _ _ _ _ _))

theorem hooksCKAC_localWFit [SampleableType Pt] (Δcka : ℕ) (mo : Mode) :
    LocalHooksCWFit (hooksCKAC B0 Δcka mo : HooksC OO_gb (CkaIf ℓ Pt) _ _ _ _ (CkaHsT ℓ Pt)) where
  startSend_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAC, ckaStartSendC]; wf_walk
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAC, ckaStartRecvC]; cka_startRecv_split
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf _ _ _ _ _ _ := by dsimp only [hooksCKAC, ckaCommitC]; wf_walk
  reveal_wf _ _ _ _ _ := by dsimp only [hooksCKAC, ckaRevealC]; wf_walk

theorem hooksCKABucketC_localWFit [SampleableType Pt] (Δcka : ℕ) (tL : Option ℕ) :
    LocalHooksCWFit (hooksCKABucketC B0 Δcka tL : HooksC OO_gb (CkaIf ℓ Pt) _ _ _ _ (CkaHsT ℓ Pt)) where
  startSend_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksCKABucketC, ckaStartSendC]; wf_walk
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksCKABucketC]; cka_startRecv_split
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf _ _ _ _ _ _ := by dsimp only [hooksCKABucketC, ckaCommitC]; wf_walk
  reveal_wf _ _ _ _ _ := by dsimp only [hooksCKABucketC, ckaRevealC]; wf_walk

theorem hooksCKAUC_localWFit [SampleableType Pt] (Δcka : ℕ) (mo : Mode) :
    LocalHooksCWFit (hooksCKAUC B0 Δcka mo : HooksC OO_gb (CkaIf ℓ Pt) _ _ _ _ _) where
  startSend_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC, ckaStartSendUC]; wf_walk
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; cka_startRecv_split
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; wf_walk
  reveal_wf _ _ _ _ _ := by dsimp only [hooksCKAUC]; wf_walk

theorem hooksPRNGC_localWFit [SampleableType Pt] (mo : Mode) :
    LocalHooksCWFit (hooksPRNGC B0 mo : HooksC OO_gb (PrngIf ℓ Pt) _ _ _ _ _) where
  startSend_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGC, prngStartSendC]; wf_walk
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGC, prngStartRecvC]; wf_walk
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf _ _ _ _ _ _ := by dsimp only [hooksPRNGC, prngCommitC]; wf_walk
  reveal_wf _ _ _ _ _ := by dsimp only [hooksPRNGC, prngRevealC]; wf_walk

theorem prngBucketAuthStartSendC_wf [SampleableType Pt] (L : ℕ) (tL : Option ℕ) (t : ℕ) {Γ'}
    (hE : Expr OO_gb Γ' (PbaHsT ℓ Pt)) (ctxE : Expr OO_gb Γ' (cGsTy (PrngVpT ℓ Pt)))
    (pE : Expr OO_gb Γ' .bool) (tE : Expr OO_gb Γ' .nat) (γE : Expr OO_gb Γ' (.base .γ))
    (σvE : Expr OO_gb Γ' (.opt (.base .sig))) (rE : Expr OO_gb Γ' (.opt (.base .ccoins))) (ρ : Env Γ') :
    AllWFPaths (fun _ _ => True) (fun res => ∀ x, res.1 = some x → x.2.2.2.lastIndex = 0)
      ((prngBucketAuthStartSendC L tL t hE ctxE pE tE γE σvE rE : Comp OO_gb (PrngIf ℓ Pt) Γ' _).eval ρ) := by
  unfold prngBucketAuthStartSendC; wf_walk

theorem hooksPRNGBucketAuthForgedHdrC_localWFit [SampleableType Pt] (L Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    LocalHooksCWFit (hooksPRNGBucketAuthForgedHdrC L B0 Δcka qep tL t : HooksC OO_gb (PrngIf ℓ Pt) _ _ _ _ (PbaHsT ℓ Pt)) where
  startSend_wf := prngBucketAuthStartSendC_wf L tL t
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC, prngBucketAuthStartRecvC]; wf_walk
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthForgedHdrC, hooksPRNGBucketAuthC, prngBucketAuthCommitC]; wf_walk
  reveal_wf _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthForgedHdrC, prngBucketAuthForgedHdrRevealC]; wf_walk

theorem hooksPRNGBucketAuthMainC_localWFit [SampleableType Pt] (L Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) :
    LocalHooksCWFit (hooksPRNGBucketAuthMainC L B0 Δcka qep tL t : HooksC OO_gb (PrngIf ℓ Pt) _ _ _ _ (PbaHsT ℓ Pt)) where
  startSend_wf := prngBucketAuthStartSendC_wf L tL t
  startRecv_wf _ _ _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthMainC, prngBucketAuthMainStartRecvC]; wf_walk
  fsSend_eq _ _ _ _ _ _ _ _ _ := rfl
  fsRecv_eq _ _ _ _ _ _ _ _ _ := rfl
  commit_wf _ _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC, prngBucketAuthCommitC]; wf_walk
  reveal_wf _ _ _ _ _ := by dsimp only [hooksPRNGBucketAuthMainC, hooksPRNGBucketAuthC, prngBucketAuthRevealC]; wf_walk

end GroupB

/-! ## 5. Group C Single-Session FS (`redFSPriv`, `redFSPrivCoin`) -/

section GroupCSingleFS

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
  {C : Crypto} {Dh : DHFun BV Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}

local notation "OO_fs" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0

def VpExtraFS (i : ℕ) (vp : (FsVpT ℓ Pt).denote) : Prop :=
  ∀ ep, ep ≠ i → vp.2.2.2.1 ep ≠ some none

def FsHsWFit (q i m : ℕ) (h : (FsHsT ℓ Pt).denote) : Prop :=
  (∀ ep entry, h.1 ep = some entry → entry.2.2.2 = true → ep = i) ∧
    (∀ ss_e rs_e, h.2.2.2.2.2.2 = some (ss_e, rs_e) →
      ss_e.lastIndex < 2 ^ 58 + m ∧
      rs_e.lastIndex < 2 ^ 58 + m * (maxForwardJumps + 1) ∧
      (∀ kv ∈ rs_e.skippedKeys, kv.1 < 2 ^ 58 + m * (maxForwardJumps + 1)) ∧
      rs_e.skippedKeys.length ≤ 260112 * (q + 2) + m * maxForwardJumps)

theorem FsHsWFit.mono {q i m m' : ℕ} (hm : m ≤ m') {h : (FsHsT ℓ Pt).denote}
    (hh : FsHsWFit (ℓ := ℓ) (Pt := Pt) q i m h) : FsHsWFit (ℓ := ℓ) (Pt := Pt) q i m' h := by
  obtain ⟨hca, hext⟩ := hh
  refine ⟨hca, fun ss_e rs_e hex => ?_⟩
  obtain ⟨hss, hrs, hsk, hlen⟩ := hext ss_e rs_e hex
  have h1 : m * (maxForwardJumps + 1) ≤ m' * (maxForwardJumps + 1) := by clear * - hm; bound_solve
  have h2 : m * maxForwardJumps ≤ m' * maxForwardJumps := by clear * - hm; bound_solve
  exact ⟨by clear * - hss hm; bound_solve, by omega,
    fun kv hkv => lt_of_lt_of_le (hsk kv hkv) (by omega), by omega⟩

theorem lookupFC_preserves_cache_ext [SampleableType Pt]
    (WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop) (L : ℕ) {Γ'}
    (hE : Expr OO_fs Γ' (FsHsT ℓ Pt)) (ikE : Expr OO_fs Γ' (.base .i)) (ρ : Env Γ') :
    AllWFPathsQ WF_W 0 (fun res => res.2.1 = (hE.eval ρ).1 ∧ res.2.2.2.2.2.2.2 = (hE.eval ρ).2.2.2.2.2.2)
      ((lookupFC L hE ikE : Comp OO_fs (FsHdrIf ℓ Pt) Γ' _).eval ρ) := by
  unfold lookupFC; rw [eval_bind_ret]
  refine allWFPathsB_caseOpt (fun _ => ?_) (fun _ _ => allWFPathsB_ret ⟨rfl, rfl⟩)
  rw [eval_bind]
  exact (allWFPathsQ_sample_true (fun _ => rfl) WF_W _ _ _).bind (k₂ := some 0) fun _ _ =>
    allWFPathsB_ret ⟨rfl, rfl⟩

theorem rootFSC_priv_wf [SampleableType Pt]
    (WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop) (L i : ℕ) {Γ'}
    (hE : Expr OO_fs Γ' (FsHsT ℓ Pt)) (tE : Expr OO_fs Γ' .nat)
    (ikE : Expr OO_fs Γ' (.base .i)) (σE : Expr OO_fs Γ' (.base .sig)) (ρ : Env Γ') :
    AllWFPathsQ WF_W 0
      (fun res => res.2.1 = (hE.eval ρ).1 ∧ res.2.2.2.2.2.2.2 = (hE.eval ρ).2.2.2.2.2.2 ∧
        ∀ ik, res.1.2.2 = some ik → tE.eval ρ = i)
      ((rootFSC L ⟨false, none, i⟩ hE tE ikE σE : Comp OO_fs (FsHdrIf ℓ Pt) Γ' _).eval ρ) := by
  unfold rootFSC; rw [eval_bind_ret]
  refine allWFPathsB_ite (fun _ => allWFPathsB_ret ⟨rfl, rfl, fun _ h => (opt_none_ne_some h).elim⟩)
    (fun _ => allWFPathsB_ite (fun hteq_b => ?_)
      (fun _ => allWFPathsB_ite (fun hc => by simp [Expr.eval] at hc)
        (fun _ => allWFPathsB_ret ⟨rfl, rfl, fun _ h => (opt_none_ne_some h).elim⟩)))
  dsimp only [Ty.denote] at hteq_b; dsimp_ev at hteq_b
  have hteq : tE.eval ρ = i := of_decide_eq_true hteq_b
  refine allWFPathsB_ite (fun hc => by simp [Expr.eval] at hc) (fun _ => ?_)
  rw [eval_bind]
  exact (lookupFC_preserves_cache_ext WF_W L _ _ _).bind (k₂ := some 0)
    fun ⟨_, h1⟩ ⟨hca, hext⟩ => allWFPathsB_ret ⟨by ewf hca, by ewf hext, fun _ _ => hteq⟩

theorem extOfE_preserves_cache_ext (L j : ℕ) {Γ'}
    (hE : Expr OO_fs Γ' (FsHsT ℓ Pt)) (sidE : Expr OO_fs Γ' (.opt (.base .i))) (ρ : Env Γ') :
    ((extOfE L j hE sidE).eval ρ).2.1 = (hE.eval ρ).1 ∧
      ((extOfE L j hE sidE).eval ρ).2.2.2.2.2.2.2 = (hE.eval ρ).2.2.2.2.2.2 ∧
      (((extOfE L j hE sidE).eval ρ).1 = true → ∃ ik, sidE.eval ρ = some ik) := by
  unfold extOfE; rw [letE_eval, pair_eval]; dsimp_ev
  cases hsid : sidE.eval ρ with
  | none => exact ⟨rfl, rfl, fun h => by cases h⟩
  | some ik =>
      dsimp only [CryptoGames.SM.Construction.isExtE]; rw [letE_eval, pair_eval, ite_eval]
      split_ifs <;> exact ⟨rfl, rfl, fun _ => ⟨ik, rfl⟩⟩

theorem fsQuery_eval_inr [SampleableType Pt]
    (WF_W : ∀ t : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t → Prop) {Γ'} (g : FSHdrTag)
    (argE : Expr OO_fs Γ' ((FsHdrIf ℓ Pt).dom g)) (ρ : Env Γ') :
    let x := argE.eval ρ
    let q_fs : (FsG Pt ℓ).Domain := match g, x with
      | .tr, a => .inl (.inl (.inl (.inl (.inl a)))) | .ch, a => .inl (.inl (.inl (.inl (.inr a))))
      | .cs, a => .inl (.inl (.inl (.inr a))) | .cr, a => .inl (.inl (.inr a))
      | .dl, a => .inl (.inr a) | .ij, a => .inr a
    AllWFPathsQ WF_W 1
      (fun out => ∃ y : (FsG Pt ℓ).Range q_fs, WF_W q_fs y ∧
        out = (FsHdrIf ℓ Pt).dec g x (by cases g <;> exact y))
      ((Comp.query (O := OO_fs) (I := FsHdrIf ℓ Pt) g argE).eval ρ) := by
  intro x q_fs; dsimp only [Comp.eval]
  cases g <;> exact (AllWFPathsB.query_inr WF_W _).map fun y hy => ⟨y, hy, rfl⟩

attribute [local irreducible] fsAtomic aeadAtomic

theorem fsStartSendC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n q : ℕ} (i : ℕ) {m : ℕ} {Γ'} (hE : Expr OO_fs Γ' (FsHsT ℓ Pt))
    (ctxE : Expr OO_fs Γ' (cGsTy (FsVpT ℓ Pt))) (pE : Expr OO_fs Γ' .bool)
    (tE : Expr OO_fs Γ' .nat) (γE : Expr OO_fs Γ' (.base .γ)) (σE : Expr OO_fs Γ' (.base .sig))
    (rE : Expr OO_fs Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (hh : FsHsWFit q i m (hE.eval ρ)) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 0
      (fun res => FsHsWFit q i m res.2 ∧ ∀ x, res.1 = some x → ∀ ss, id x.2.2.2 = some ss → ss.lastIndex = 0)
      (((hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0 : HooksC OO_fs (FsHdrIf ℓ Pt) _ _ _ _ (FsHsT ℓ Pt)).startSend
        hE ctxE pE tE γE σE rE).eval ρ) := by
  dsimp only [hooksFSC, fsStartSendC]; rw [eval_bind_ret, eval_bind]
  refine (allWFPathsB_caseOpt
      (fun _ => allWFPathsQ_sample_true (fun _ => rfl) (sharedWF_fs Pt ℓ w n q) _ _ _)
      (fun _ _ => allWFPathsB_ret trivial)).bind (k₂ := some 0) fun coins _ => ?_
  rw [eval_bind]
  refine (rootFSC_priv_wf (sharedWF_fs Pt ℓ w n q) (q + 1) i _ _ _ _ _).bind (k₂ := some 0)
    fun ⟨⟨σ', kVal, sid⟩, h1⟩ ⟨hca1, hext1, hsid_i⟩ => ?_
  dsimp_ev at hca1 hext1 hsid_i
  have hextP := extOfE_preserves_cache_ext (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) (q + 1) 0 (.snd .v0) (.snd (.snd (.fst .v0)))
    (.cons ((σ', kVal, sid), h1) (.cons coins (.cons ((Expr.pair hE (.pair tE (.pair γE (.pair σE rE)))).eval ρ) ρ)))
  dsimp_ev at hextP
  refine allWFPathsB_ret ⟨⟨fun ep entry hentry hext_t => ?_, fun ss_e rs_e hex => ?_⟩, fun x hx => ?_⟩
  · dsimp only [fsHsSetCache, fsHsMk, fsHsCache] at hentry; dsimp_ev at hentry
    by_cases hep : ep = tE.eval ρ
    · simp only [hep, ↓reduceIte, Option.some.injEq] at hentry; subst hentry
      obtain ⟨ik, hik⟩ := hextP.2.2 hext_t; exact hep.trans (hsid_i ik hik)
    · simp only [hep, ↓reduceIte] at hentry; erw [hextP.1] at hentry; rw [hca1] at hentry
      exact hh.1 ep entry hentry hext_t
  · dsimp only [fsHsSetCache, fsHsMk, fsHsExt] at hex; dsimp_ev at hex
    erw [hextP.2.1] at hex; rw [hext1] at hex; exact hh.2 ss_e rs_e hex
  · dsimp only [ite_eval, fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Ty.denote] at hx; dsimp_ev at hx
    injection hx with hx; rcases Prod.mk.inj hx with ⟨_, hx2⟩; rcases Prod.mk.inj hx2 with ⟨_, hx3⟩
    rcases Prod.mk.inj hx3 with ⟨_, hssv⟩; rw [← hssv]; intro ss hss
    obtain ⟨_, rfl⟩ := ite_none_some_eq_some hss; exact fsAtomicB_initSender_lastIndex C ℓ encT idOf B0 kVal

theorem fsStartRecvC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n q : ℕ} (i : ℕ) {m : ℕ} {Γ'} (hE : Expr OO_fs Γ' (FsHsT ℓ Pt))
    (ctxE : Expr OO_fs Γ' (cGsTy (FsVpT ℓ Pt))) (pE : Expr OO_fs Γ' .bool)
    (tE : Expr OO_fs Γ' .nat) (γE : Expr OO_fs Γ' (.base .γ)) (σE : Expr OO_fs Γ' (.base .sig))
    (tnE : Expr OO_fs Γ' (.base .t)) (ρ : Env Γ') (vp : (FsVpT ℓ Pt).denote)
    (hh : FsHsWFit q i m (hE.eval ρ)) (hex : VpExtraFS i vp) (_ht_eq : tE.eval ρ = vp.2.2.2.2.2.2 + 1) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 0
      (fun res => FsHsWFit q i m res.2 ∧ ∀ x, res.1 = some (some x) →
        (∀ rs, id x.2.2 = some rs → RSReach maxForwardJumps 0 rs ∧ rs.skippedKeys.length = 0) ∧
        VpExtraFS i (vp.1, x.2.1, vp.2.2.1, Function.update vp.2.2.2.1 (tE.eval ρ) (some x.2.2),
          x.1, vp.2.2.2.2.2.1, tE.eval ρ))
      (((hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0 : HooksC OO_fs (FsHdrIf ℓ Pt) _ _ _ _ (FsHsT ℓ Pt)).startRecv
        hE ctxE pE tE γE σE tnE).eval ρ) := by
  dsimp only [hooksFSC, fsStartRecvC]; rw [eval_bind_ret]
  refine allWFPathsB_caseOpt
    (fun _ => allWFPathsB_ite (fun hc => by simp [Expr.eval] at hc)
      (fun _ => allWFPathsB_ret ⟨by ewf hh, fun _ h => (opt_some_none_ne_some_some h).elim⟩))
    (fun ⟨σc, kVal, ext⟩ hhon => ?_)
  have hext_i : (ext : Bool) = true → tE.eval ρ = i := by
    dsimp only [fsHsCache, ite_eval] at hhon; dsimp_ev at hhon
    rcases hca : (hE.eval ρ).1 (tE.eval ρ) with _ | ⟨tCached, entry⟩
    · rw [hca] at hhon; exact (opt_none_ne_some hhon).elim
    · rw [hca] at hhon; dsimp only at hhon; have heq := eq_of_ite_some_none hhon; subst heq
      exact fun he => hh.1 (tE.eval ρ) (tCached, σc, kVal, ext) hca he
  refine allWFPathsB_ret ⟨by ewf hh, fun x hx => ?_⟩
  dsimp only [ite_eval, fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Ty.denote] at hx; dsimp_ev at hx
  injection hx with hx; injection hx with hx; subst hx
  refine ⟨fun rs hrs => ?_, fun ep hne => ?_⟩
  · dsimp only [id] at hrs; rcases hext_b : (ext : Bool) with _ | _ <;> rw [hext_b] at hrs
    · injection hrs with hrs; subst hrs
      exact ⟨fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 kVal, fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 kVal⟩
    · exact (opt_none_ne_some hrs).elim
  · dsimp only [VpExtraFS]; by_cases hep : ep = tE.eval ρ
    · subst hep; rw [Function.update_self]; intro hbad; injection hbad with hbad
      rcases hext_b : (ext : Bool) with _ | _ <;> rw [hext_b] at hbad
      · exact opt_some_ne_none hbad
      · exact hne (hext_i hext_b)
    · rw [Function.update_of_ne hep]; exact hex ep hne

theorem fsFsSendC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n q : ℕ} (hPtFixed : PtFixed Pt)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (i : ℕ) {m : ℕ} (hm : m < q) {Γ'}
    (hE : Expr OO_fs Γ' (FsHsT ℓ Pt)) (ctxE : Expr OO_fs Γ' (cGsTy (FsVpT ℓ Pt)))
    (pE : Expr OO_fs Γ' .bool) (tE : Expr OO_fs Γ' .nat) (ssvE : Expr OO_fs Γ' (.opt (.base .ss)))
    (hdrE : Expr OO_fs Γ' (CkaHdrT ℓ Pt)) (mE : Expr OO_fs Γ' (.base .msg))
    (pairE : Expr OO_fs Γ' (.opt (.prod (.base .msg) (.base .msg)))) (ρ : Env Γ')
    (hh : FsHsWFit q i m (hE.eval ρ)) (hssv : ∀ ss, id (ssvE.eval ρ) = some ss → ss.lastIndex ≤ m)
    (hhdr60 : (hdrE.eval ρ).1 < 2 ^ 60) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 2
      (fun res => FsHsWFit q i (m + 1) res.2 ∧ ∀ ssv' ct, res.1 = some (ssv', ct) →
        (∀ ss', id ssv' = some ss' → ss'.lastIndex ≤ m + 1) ∧ ct.1 < 2 ^ 60 ∧
        (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
        (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .ch)
      (((hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0 : HooksC OO_fs (FsHdrIf ℓ Pt) _ _ _ _ (FsHsT ℓ Pt)).fsSend
        hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) := by
  dsimp only [hooksFSC, fsFsSendC]; rw [eval_bind_ret]
  refine allWFPathsB_caseOpt (fun _ => allWFPathsB_caseOpt (fun _ => ?_) (fun ⟨ss_e, rs_e⟩ hext_some => ?_))
    (fun ss hssv_some => ?_)
  · rw [eval_bind]
    refine AllWFPathsB.bind (k₁ := some 1) (k₂ := some 1) (P := fun p : Bool × (FsHsT ℓ Pt).denote => FsHsWFit q i m p.2)
      (allWFPathsB_ite (fun _ => by
          rw [eval_bind]
          exact (fsQuery_eval_inr (sharedWF_fs Pt ℓ w n q) .cs _ _).bind (k₂ := some 0) fun _ _ =>
            allWFPathsB_caseOpt (fun _ => allWFPathsB_ret (by ewf hh)) (fun _ _ => allWFPathsB_ret (by ewf hh)))
        (fun _ => allWFPathsB_ret (by ewf hh)))
      fun ⟨ok, h1⟩ hh1 => allWFPathsB_ite
        (fun _ => allWFPathsB_ret ⟨by ewf hh1.mono (Nat.le_succ m), fun _ _ h => (opt_none_ne_some h).elim⟩)
        (fun _ => by
          rw [eval_bind]
          refine AllWFPathsB.bind (k₁ := some 1) (k₂ := some 0)
            (P := fun ctOpt : Option (CtT) => ∀ ct, ctOpt = some ct →
              ct.1 < 2 ^ 60 ∧ (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
              (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .ch)
            (allWFPathsB_caseOpt
              (fun _ => (AllWFPathsB.query_inr (sharedWF_fs Pt ℓ w n q) _).mono (fun _ hy ct hct => by
                subst hct; obtain ⟨h58, hl⟩ := sharedWF_fs_tr_some hy
                have hc := encode_hdr_fsCt_le_fig8AnsCap (q := q) (n := n) hPtFixed hhdr60 hl
                exact ⟨by omega, hc.1, hc.2⟩) le_rfl)
              (fun _ _ => (AllWFPathsB.query_inr (sharedWF_fs Pt ℓ w n q) _).mono (fun _ hy ct hct => by
                subst hct; obtain ⟨h58, hl⟩ := sharedWF_fs_ch_some hy
                have hc := encode_hdr_fsCt_le_fig8AnsCap (q := q) (n := n) hPtFixed hhdr60 hl
                exact ⟨by omega, hc.1, hc.2⟩) le_rfl))
            fun ctOpt hctOpt => allWFPathsB_caseOpt
              (fun _ => allWFPathsB_ret ⟨by ewf hh1.mono (Nat.le_succ m), fun _ _ h => (opt_none_ne_some h).elim⟩)
              (fun ct hct_eq => ?_)
          dsimp_ev at hct_eq
          obtain ⟨hct60, htr, hch⟩ := hctOpt ct hct_eq
          refine allWFPathsB_ret ⟨by rw [pair_eval]; exact hh1.mono (Nat.le_succ m), fun ssv' ct' hEq => ?_⟩
          rw [pair_eval] at hEq; dsimp only [some_eval, pair_eval] at hEq; dsimp_ev at hEq
          injection hEq with hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨fun _ h => (opt_none_ne_some h).elim, hct60, htr, hch⟩)
  · dsimp only [fsHsExt] at hext_some; dsimp_ev at hext_some
    obtain ⟨hss_e, hrs_e, hsk_e, hlen_e⟩ := hh.2 ss_e rs_e hext_some
    have hnext60 : ss_e.lastIndex + 1 < 2 ^ 60 := by
      have : (2 ^ 58 : ℕ) + 2 ^ 32 < 2 ^ 60 := (by decide); omega
    obtain ⟨hlast, hct60, htr, hch⟩ := fsAtomicB_send_wfit (q := q) (n := n) hPtFixed C encT idOf B0
      ss_e (hdrE.eval ρ) (mE.eval ρ) hhdr60 hnext60
    refine allWFPathsB_ret ⟨⟨hh.1, fun ss' rs' hex' => ?_⟩, fun ssv' ct' hEq => ?_⟩
    · dsimp only [fsHsSetExt, fsHsMk, fsHsExt, fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Ty.denote] at hex'; dsimp_ev at hex'
      injection hex' with hex'; obtain ⟨hss_eq, hrs_eq⟩ := Prod.mk.inj hex'
      rw [← hss_eq, ← hrs_eq, hlast]
      have h1 : m * (maxForwardJumps + 1) ≤ (m + 1) * (maxForwardJumps + 1) := by
        clear * -; bound_solve
      exact ⟨by clear * - hss_e; bound_solve, by clear * - hrs_e; bound_solve,
        fun kv hkv => lt_of_lt_of_le (hsk_e kv hkv) (by omega),
        by clear * - hlen_e; bound_solve⟩
    · dsimp only [Ty.denote] at hEq; dsimp_ev at hEq
      injection hEq with hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨fun _ h => (opt_none_ne_some h).elim, hct60, htr, hch⟩
  · dsimp_ev at hssv_some
    have hss_le := hssv ss hssv_some
    obtain ⟨hlast, hct60, htr, hch⟩ := fsAtomicB_send_wfit (q := q) (n := n) hPtFixed C encT idOf B0
      ss (hdrE.eval ρ) (mE.eval ρ) hhdr60 (le_m1_lt_two_pow_60 (by omega) hm hq32)
    refine allWFPathsB_ret ⟨by ewf hh.mono (Nat.le_succ m), fun ssv' ct' hEq => ?_⟩
    dsimp only [Ty.denote] at hEq; dsimp_ev at hEq
    injection hEq with hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨fun ss' hss' => by injection hss' with hss'; rw [← hss', hlast]; omega, hct60, htr, hch⟩

theorem fsFsRecvC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hB0 : B0 ≤ (q + 1) * (maxForwardJumps + 1)) (i : ℕ) {m : ℕ} (_hm : m < q) {Γ'}
    (hE : Expr OO_fs Γ' (FsHsT ℓ Pt)) (ctxE : Expr OO_fs Γ' (cGsTy (FsVpT ℓ Pt)))
    (pE : Expr OO_fs Γ' .bool) (tE : Expr OO_fs Γ' .nat) (rsvE : Expr OO_fs Γ' (.opt (.base .rs)))
    (hdrE : Expr OO_fs Γ' (CkaHdrT ℓ Pt)) (eE : Expr OO_fs Γ' (.base .ct))
    (recE : Expr OO_fs Γ' (.opt (.prod (.prod .bool (.prod .nat .nat))
      (.prod (.base .msg) (CkaHdrCtT ℓ Pt))))) (ρ : Env Γ') (hh : FsHsWFit q i m (hE.eval ρ))
    (hrsv : ∀ rs, id (rsvE.eval ρ) = some rs → RSReach maxForwardJumps m rs)
    (_hhdr60 : (hdrE.eval ρ).1 < 2 ^ 60) (_he60 : (eE.eval ρ).1 < 2 ^ 60)
    (hser_in : 9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec_len : ∀ r, recE.eval ρ = some r → (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 2
      (fun res => FsHsWFit q i (m + 1) res.2 ∧ ∀ rsv' msgIdx pm, res.1 = some (some (rsv', msgIdx, pm)) →
        (∀ rs', id rsv' = some rs' → RSReach maxForwardJumps (m + 1) rs') ∧
        (id rsv' = none → id (rsvE.eval ρ) = none) ∧
        skippedLen (id rsv') ≤ skippedLen (id (rsvE.eval ρ)) + maxForwardJumps ∧
        msgIdx < 2 ^ 60 ∧ (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
      (((hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0 : HooksC OO_fs (FsHdrIf ℓ Pt) _ _ _ _ (FsHsT ℓ Pt)).fsRecv
        hE ctxE pE tE rsvE hdrE eE recE).eval ρ) := by
  dsimp only [hooksFSC, fsFsRecvC]; rw [eval_bind_ret]
  refine allWFPathsB_caseOpt (fun hrsv_none => ?_) (fun rs hrsv_some => ?_)
  · dsimp_ev at hrsv_none
    refine allWFPathsB_caseOpt (fun _ => ?_) (fun ⟨ss_e, rs_e⟩ hext_some => ?_)
    · rw [eval_bind]
      have hQBr : ∀ (isIj : Bool) {Γ₁} (argE : Expr OO_fs Γ₁ ((FsHdrIf ℓ Pt).dom (if isIj then .ij else .dl))) (ρ₁ : Env Γ₁),
          AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 1
            (fun resOpt => ∀ msgIdx mo',
              (match isIj, resOpt with | false, y => y | true, y => y : Option (Unit ⊕ ℕ × Option (MsgT ℓ))) =
                some (.inr (msgIdx, mo')) →
              msgIdx < 2 ^ 60 ∧ ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
            ((Comp.query (O := OO_fs) (I := FsHdrIf ℓ Pt) (if isIj then .ij else .dl) argE).eval ρ₁) := by
        intro isIj _ argE ρ₁
        cases isIj <;>
          refine (fsQuery_eval_inr (sharedWF_fs Pt ℓ w n q) _ argE ρ₁).mono (fun _ ⟨y, hy, hy_eq⟩ msgIdx mo' hres => ?_) le_rfl <;>
          (rw [hy_eq] at hres; rcases y with _ | (_ | ⟨idx, m?⟩)
           · exact (opt_none_ne_some hres).elim
           · dsimp only [Option.map, fsHdrRrEnc] at hres; injection hres with hres; cases hres
           · dsimp only [Option.map, fsHdrRrEnc] at hres; injection hres with hres; injection hres with hres
             obtain ⟨rfl, rfl⟩ := Prod.mk.inj hres
             first
             | (obtain ⟨h58, hpm⟩ := sharedWF_fs_ij_accepted hy; exact ⟨by omega, hpm⟩)
             | (obtain ⟨h58, hpm⟩ := sharedWF_fs_dl_accepted hy; exact ⟨by omega, hpm⟩))
      refine AllWFPathsB.bind (k₁ := some 2) (k₂ := some 0)
        ((allWFPathsB_caseOpt (fun _ => hQBr true _ _) (fun _ _ => hQBr false _ _)).mono
          (k₁ := some 1) (k₂ := some 2) (fun _ hx => hx) (Nat.le_succ 1))
        fun resOpt hresOpt => allWFPathsB_caseOpt
          (fun _ => allWFPathsB_ret ⟨by ewf hh.mono (Nat.le_succ m), fun _ _ _ h => (opt_none_ne_some h).elim⟩)
          (fun resSum hSome => allWFPathsB_caseSum
            (fun _ _ => allWFPathsB_ret ⟨by ewf hh.mono (Nat.le_succ m), fun _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
            (fun ⟨msgIdx, mo'⟩ hInr => ?_))
      dsimp_ev at hSome hInr
      obtain ⟨hidx60, hmo_len⟩ := hresOpt msgIdx mo' (hSome.trans (congrArg some hInr))
      refine allWFPathsB_ret ⟨by dsimp only [fsHsSetTrans, fsHsMk, fsHsCache, fsHsExt]; dsimp_ev; exact hh.mono (Nat.le_succ m),
        fun rsv' idx' pm' hOut => ?_⟩
      dsimp only [cRecMsg, Ty.denote] at hOut; dsimp_ev at hOut
      exact fsRecv_remote_post_wfit (locRS := id) mo' (recE.eval ρ) hrsv_none rfl hidx60
        (by cases mo' <;> cases h : recE.eval ρ <;> rw [h] at hOut <;> exact hOut) hmo_len hrec_len
    · dsimp only [fsHsExt] at hext_some; dsimp_ev at hext_some
      obtain ⟨hss_e, hrs_e, hsk_e, hlen_e⟩ := hh.2 ss_e rs_e hext_some
      refine allWFPathsB_caseOpt
        (fun _ => allWFPathsB_ret ⟨by ewf hh.mono (Nat.le_succ m), fun _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
        (fun ⟨rs', idxMsg⟩ hrec_some => ?_)
      dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps, fsClamp, Ty.denote] at hrec_some; dsimp_ev at hrec_some
      obtain ⟨⟨rs_raw, rawIdx, m_raw⟩, hrec, hpair⟩ := Option.map_eq_some_iff.mp hrec_some
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      rcases he_val : eE.eval ρ with ⟨cIdx, wsc⟩; rw [he_val] at hrec hser_in; dsimp only at hser_in
      obtain ⟨hrs'_last, hrs'_sk, hrs'_len, hm_len⟩ :=
        fsAtomicB_receive_ext_wfit C ℓ encT idOf B0 (2 ^ 58 + m * (maxForwardJumps + 1)) hrs_e hsk_e hrec
      refine allWFPathsB_ret ⟨⟨hh.1, fun ss'' rs'' hex' => ?_⟩, fun rsv' idx' pm' hOut => ?_⟩
      · dsimp only [fsHsSetExt, fsHsMk, fsHsExt] at hex'; dsimp_ev at hex'
        injection hex' with hex'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hex'
        have hmul1 : (m + 1) * (maxForwardJumps + 1) = m * (maxForwardJumps + 1) + (maxForwardJumps + 1) := Nat.add_mul m 1 _
        have hmul2 : (m + 1) * maxForwardJumps = m * maxForwardJumps + maxForwardJumps := Nat.add_mul m 1 _
        exact ⟨by omega, by omega, fun kv hkv => by have := hrs'_sk kv hkv; omega, by omega⟩
      · dsimp only [id, Ty.denote] at hOut hrsv_none ⊢; dsimp_ev at hOut
        injection hOut with hOut; injection hOut with hOut
        rcases Prod.mk.inj hOut with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        unfold sessQueryMaxF8 at hser_in
        exact ⟨fun _ h => (opt_none_ne_some h).elim, fun _ => hrsv_none, Nat.zero_le _,
          min_rawIdx_B0_lt60 hq32 hB0, by omega⟩
  · dsimp_ev at hrsv_some
    refine allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret ⟨by ewf hh.mono (Nat.le_succ m), fun _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
      (fun ⟨rs', idxMsg⟩ hrec_some => ?_)
    dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps, fsClamp, Ty.denote] at hrec_some; dsimp_ev at hrec_some
    refine allWFPathsB_ret ⟨by ewf hh.mono (Nat.le_succ m), fun rsv' idx' pm' hOut => ?_⟩
    dsimp_ev at hOut; injection hOut with hOut; injection hOut with hOut
    rcases Prod.mk.inj hOut with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact fsRecv_local_post_wfit C encT idOf hq32 hB0 hrsv_some rfl (hrsv rs hrsv_some) hser_in hrec_some

theorem fsRevealC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ} (hb : F8Bnd Pt ℓ w n qep q) (i : ℕ) {m : ℕ} (hm : m < q) {Γ'}
    (hE : Expr OO_fs Γ' (FsHsT ℓ Pt)) (ctxE : Expr OO_fs Γ' (cGsTy (FsVpT ℓ Pt)))
    (pE : Expr OO_fs Γ' .bool) (vpE : Expr OO_fs Γ' (FsVpT ℓ Pt)) (ρ : Env Γ') (P : Party)
    (hh : FsHsWFit q i m (hE.eval ρ)) (hvp : GenVpWFit id id (VpExtraFS i) m (vpE.eval ρ)) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 2
      (fun res => FsHsWFit q i (m + 1) res.2 ∧
        ∀ ps, res.1 = some ps → sharedWF_f8 Pt ℓ w n q (.inr P) (some (ckaPsDec ps)))
      (((hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0 : HooksC OO_fs (FsHdrIf ℓ Pt) _ _ _ _ (FsHsT ℓ Pt)).reveal
        hE ctxE pE vpE).eval ρ) := by
  obtain ⟨htc_vp, hvs_vp, hnone_vp, hvr_vp, hsk_vp, hex_vp⟩ := hvp
  have hq32 := hb.hq32
  dsimp only [hooksFSC, fsRevealC]; rw [eval_bind_ret, eval_bind]
  refine AllWFPathsB.bind (k₁ := some 1) (k₂ := some 1)
    (P := fun p : Option (Option SsT) × (FsHsT ℓ Pt).denote =>
      FsHsWFit q i m p.2 ∧ ∀ ssReal, p.1 = some ssReal → ∀ ss, ssReal = some ss → ss.lastIndex < 2 ^ 60) ?_
    fun ⟨ssOptOpt, h1⟩ ⟨hh1, hssReal⟩ => ?_
  · refine allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret ⟨by ewf hh, fun _ h _ hss => by injection h with h; subst h; exact (opt_none_ne_some hss).elim⟩)
      (fun ssv hssv_eq => ?_)
    dsimp only [vpVS] at hssv_eq; dsimp_ev at hssv_eq
    have hRetSS : ∀ (ss : SsT), ss.lastIndex < 2 ^ 60 →
        ∀ ssReal, some (some ss) = some ssReal → ∀ ss', ssReal = some ss' → ss'.lastIndex < 2 ^ 60 :=
      fun ss h _ hR ss' hs' => by injection hR with hR; rw [← hR] at hs'; injection hs' with hs'; subst hs'; exact h
    refine allWFPathsB_caseOpt (fun _ => allWFPathsB_caseOpt (fun _ => ?_) (fun ⟨ss_e, rs_e⟩ hext_some => ?_))
      (fun ss hssv_some => ?_)
    · rw [eval_bind]
      refine (fsQuery_eval_inr (sharedWF_fs Pt ℓ w n q) .cs _ _).bind (k₂ := some 0)
        fun csOpt ⟨y, hy, hy_eq⟩ => ?_; subst hy_eq
      refine allWFPathsB_caseOpt (fun _ => allWFPathsB_ret ⟨by ewf hh, fun _ h => (opt_none_ne_some h).elim⟩)
        (fun ss hcs_some => ?_)
      dsimp_ev at hcs_some; subst hcs_some; have hss58 := sharedWF_fs_cs_some hy
      exact allWFPathsB_ret ⟨by ewf hh, hRetSS ss (by omega)⟩
    · dsimp only [fsHsExt] at hext_some; dsimp_ev at hext_some
      have hss_e := (hh.2 ss_e rs_e hext_some).1; have : (2 ^ 58 : ℕ) + 2 ^ 32 < 2 ^ 60 := by decide
      exact allWFPathsB_ret ⟨by ewf hh, hRetSS ss_e (by omega)⟩
    · dsimp_ev at hssv_some; have hss_le := hvs_vp ssv hssv_eq ss hssv_some
      have : (2 ^ 32 : ℕ) < 2 ^ 60 := by decide
      exact allWFPathsB_ret ⟨by ewf hh, hRetSS ss (by omega)⟩
  refine allWFPathsB_caseOpt
    (fun _ => allWFPathsB_ret ⟨by ewf hh1.mono (Nat.le_succ m), fun _ h => (opt_none_ne_some h).elim⟩)
    (fun ssReal hssReal_eq => ?_)
  dsimp_ev at hssReal_eq; have hss_bound := hssReal ssReal hssReal_eq; rw [eval_bind]
  refine AllWFPathsB.bind (k₁ := some 1) (k₂ := some 0)
    (P := fun p : Option (Option RsT) × (FsHsT ℓ Pt).denote =>
      FsHsWFit q i (m + 1) p.2 ∧ ∀ rsExt, p.1 = some rsExt → ∀ rs, rsExt = some rs →
        rs.lastIndex < 2 ^ 60 ∧ (∀ kv ∈ rs.skippedKeys, kv.1 < 2 ^ 60) ∧
        rs.skippedKeys.length ≤ 260112 * (q + 2) + m * maxForwardJumps) ?_
    fun ⟨rsExtOpt, h2⟩ ⟨hh2, hrsExt⟩ => ?_
  · refine allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret ⟨by ewf hh1.mono (Nat.le_succ m), fun _ h _ hrs => by injection h with h; subst h; exact (opt_none_ne_some hrs).elim⟩)
      (fun rsv _ => allWFPathsB_caseOpt (fun _ => allWFPathsB_caseOpt (fun _ => ?_) (fun ⟨ss_e, rs_e⟩ hext_some => ?_))
        (fun _ _ => allWFPathsB_ret ⟨by ewf hh1.mono (Nat.le_succ m), fun _ h _ hrs => by injection h with h; subst h; exact (opt_none_ne_some hrs).elim⟩))
    · refine allWFPathsB_ite (fun hc => by simp [Expr.eval] at hc) (fun _ => ?_)
      rw [eval_bind]
      refine (fsQuery_eval_inr (sharedWF_fs Pt ℓ w n q) .cr _ _).bind (k₂ := some 0)
        fun crOpt ⟨y, hy, hy_eq⟩ => ?_; subst hy_eq
      refine allWFPathsB_caseOpt
        (fun _ => allWFPathsB_ret ⟨by ewf hh1.mono (Nat.le_succ m), fun _ h => (opt_none_ne_some h).elim⟩)
        (fun ⟨ss_cr, rs_cr⟩ hcr_some => ?_)
      dsimp_ev at hcr_some; subst hcr_some
      obtain ⟨hss58, hrs58, hsk58, hlen_cr⟩ := sharedWF_fs_cr_some hy
      refine allWFPathsB_ret ⟨⟨hh1.1, fun ss' rs' hex' => ?_⟩, fun rsExt hExt rs' hrs' => ?_⟩
      · dsimp only [fsHsSetExt, fsHsMk, fsHsExt] at hex'; dsimp_ev at hex'
        injection hex' with hex'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hex'
        exact ⟨lt_of_lt_of_le hss58 (Nat.le_add_right _ _), lt_of_lt_of_le hrs58 (Nat.le_add_right _ _),
          fun kv hkv => lt_of_lt_of_le (hsk58 kv hkv) (Nat.le_add_right _ _), le_trans hlen_cr (Nat.le_add_right _ _)⟩
      · dsimp_ev at hExt; injection hExt with hExt; rw [← hExt] at hrs'; injection hrs' with hrs'; subst hrs'
        have h58_60 : (2 ^ 58 : ℕ) < 2 ^ 60 := by decide
        exact ⟨lt_trans hrs58 h58_60, fun kv hkv => lt_trans (hsk58 kv hkv) h58_60, le_trans hlen_cr (Nat.le_add_right _ _)⟩
    · dsimp only [fsHsExt] at hext_some; dsimp_ev at hext_some
      obtain ⟨_, hrs_e, hsk_e, hlen_e⟩ := hh1.2 ss_e rs_e hext_some
      have hm_60 : 2 ^ 58 + m * (maxForwardJumps + 1) < 2 ^ 60 := by
        have h1 : m * (maxForwardJumps + 1) ≤ (q + 1) * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ (by omega)
        have : (q + 1) * (maxForwardJumps + 1) < 2 ^ 58 := by
          unfold maxForwardJumps; have hq : q + 1 < 2 ^ 32 := by omega
          have h25k : 25001 < 2 ^ 26 := (by decide)
          have := Nat.mul_lt_mul'' hq h25k; omega
        omega
      exact allWFPathsB_ret ⟨by ewf hh1.mono (Nat.le_succ m), fun rsExt hExt rs' hrs' => by
        dsimp_ev at hExt; injection hExt with hExt; rw [← hExt] at hrs'; injection hrs' with hrs'; subst hrs'
        exact ⟨by omega, fun kv hkv => lt_trans (hsk_e kv hkv) hm_60, hlen_e⟩⟩
  refine allWFPathsB_caseOpt
    (fun _ => allWFPathsB_ret ⟨by ewf hh2, fun _ h => (opt_none_ne_some h).elim⟩)
    (fun rsExt hrsExt_eq => ?_)
  dsimp_ev at hrsExt_eq; have hrs_bound := hrsExt rsExt hrsExt_eq
  dsimp only [GenVpT, vpTblTy, vpTy, Ty.denote] at htc_vp hvs_vp hnone_vp hvr_vp hsk_vp hex_vp rsExt hrs_bound
  rw [eval_bind]
  refine (allWFPathsQ_noQuery_true (I' := FsHdrIf ℓ Pt) (fun _ => rfl) (sharedWF_fs Pt ℓ w n q) _
      (by simp [rangeListC, Comp.queries]) _).bind (k₂ := some 0) fun rng _ =>
    allWFPathsB_ret ⟨by ewf hh2, fun ps hps => ?_⟩
  dsimp only [realPartyE, vpMk, vpId, vpRoot, vpΓ, vpTcur, vpTcurNat, vpVR, unliftVRE, unliftEntryE,
    letE_eval, pair_eval] at hps; dsimp_ev at hps; injection hps with hps
  let f_unlift : ℕ → Option RsT := fun idx =>
    match (vpE.eval ρ).2.2.2.1 idx with | none => none | some none => rsExt | some (some rs) => some rs
  refine fsReveal_unlift_wfit (f_unlift := f_unlift) (rsExt := rsExt) (rng := rng)
    hb hm i htc_vp (by rw [← hps]; rfl) (fun ss hss => hss_bound ss (by rwa [← hps] at hss))
    (by
      rw [← hps]; funext ep; dsimp only [ckaPsDec, f_unlift]
      refine fsReveal_foldr_eq (fun idx acc => ite_eq_function_update_inst ?_) ep
      cases (vpE.eval ρ).2.2.2.1 idx with | none => rfl | some o => cases o <;> rfl)
    hnone_vp hvr_vp hsk_vp (fun ep h => by dsimp only [f_unlift]; rw [h])
    (fun ep rsv h => by
      rcases rsv with _ | rs
      · right; refine ⟨?_, by dsimp only [f_unlift]; rw [h]⟩; by_contra hne; exact hex_vp ep hne h
      · left; dsimp only [f_unlift]; rw [h]; rfl)
    hrs_bound

theorem hooksFSC_genWFit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w n qep q : ℕ} (hb : F8Bnd Pt ℓ w n qep q)
    (hB0 : B0 ≤ (q + 1) * (maxForwardJumps + 1)) (i : ℕ) :
    GenHooksCWFit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam)
      (B0 := B0) (I' := FsHdrIf ℓ Pt) true (sharedWF_fs Pt ℓ w n q) w n q id id
      (VpExtraFS i) (FsHsWFit q i) (hooksFSC (q + 1) B0 1 ⟨false, none, i⟩ 0) where
  hs_mono hm _ hh := hh.mono hm
  vpExtra_setVS hex ep hne := hex ep hne
  vpExtra_setVR_same {vp t0 rsv rsv'} hex hv hloc ep hne := by
    dsimp only [VpExtraFS]; by_cases he : ep = t0
    · subst he; rw [Function.update_self]; intro hbad; injection hbad with hbad
      have := hloc hbad; subst this; exact hex ep hne hv
    · rw [Function.update_of_ne he]; exact hex ep hne
  startSend_wf := fsStartSendC_genWFit i
  startRecv_wf := fsStartRecvC_genWFit i
  fsSend_wf hm := fsFsSendC_genWFit hb.ptFixed hb.hq32 i hm
  fsRecv_wf hm := fsFsRecvC_genWFit hb.hq32 hB0 i hm
  commit_wf _ _ _ _ _ _ hh hnew := allWFPathsB_ret ⟨hh, fun _ h => by injection h with h; exact h ▸ hnew⟩
  reveal_wf hm := fsRevealC_genWFit hb i hm

theorem initFSEStateC_wfit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt]
    {w : ℕ} (n q i : ℕ) {Γ'} (bE : Expr OO_fs Γ' .bool) (ρ : Env Γ') :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 0
      (fun es => FsHsWFit q i 0 es.2.1 ∧
        GenGsWFit (id : Option (SsT) → _)
          (id : Option (RsT) → _) (VpExtraFS i) n q q es.1)
      ((initFSEStateC (q + 1) ⟨false, none, i⟩ 0 bE : Comp OO_fs (FsHdrIf ℓ Pt) Γ' _).eval ρ) := by
  unfold initFSEStateC; rw [eval_bind_ret, eval_bind]
  refine (allWFPathsQ_sample_true (fun _ => rfl) (sharedWF_fs Pt ℓ w n q) _ _ _).bind (k₂ := some 0) fun kr _ => ?_
  rw [eval_bind]
  refine (allWFPathsQ_sample_true (fun _ => rfl) (sharedWF_fs Pt ℓ w n q) _ _ _).bind (k₂ := some 0) fun kc _ => ?_
  rw [eval_bind]
  refine (rootFSC_priv_wf (sharedWF_fs Pt ℓ w n q) (q + 1) i _ _ _ _ _).bind (k₂ := some 0)
    fun ⟨⟨σ, kVal, sid⟩, h1⟩ ⟨hca1, hext1, hsid_i⟩ => ?_
  dsimp only [fsHsEmptyE, fsHsMk] at hca1 hext1 hsid_i; dsimp_ev at hca1 hext1 hsid_i
  have hextP := extOfE_preserves_cache_ext (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) (q + 1) 0 (.snd .v0) (.snd (.snd (.fst .v0)))
    (.cons ((σ, kVal, sid), h1) (.cons kc (.cons kr (.cons (bE.eval ρ) ρ))))
  dsimp_ev at hextP
  refine allWFPathsB_ret ⟨⟨fun ep entry hentry _ => by
      dsimp only [esMk] at hentry; dsimp_ev at hentry
      erw [hextP.1] at hentry; rw [hca1] at hentry; exact (opt_none_ne_some hentry).elim,
    fun ss_e rs_e hex => by
      dsimp only [esMk] at hex; dsimp_ev at hex
      erw [hextP.2.1] at hex; rw [hext1] at hex; exact (opt_none_ne_some hex).elim⟩, ?_⟩
  dsimp only [esMk, cGsInitE, cGsMk, mkPartiesE, vpMk, ite_eval, fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Ty.denote]; dsimp_ev
  refine genGsWFit_init_mkParties_gen _ _ _ _ _ _
    (fun ss h => by obtain ⟨_, rfl⟩ := ite_none_some_eq_some h; exact fsAtomicB_initSender_lastIndex C ℓ encT idOf B0 kVal)
    (fun rs h => by obtain ⟨_, rfl⟩ := ite_none_some_eq_some h; exact ⟨fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 kVal, fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 kVal⟩)
    (fun ep hne => by
      by_cases he0 : ep = 0
      · subst he0; simp only [↓reduceIte]; intro hbad; injection hbad with hbad
        obtain ⟨ik, hik⟩ := hextP.2.2 (ite_none_some_eq_none hbad); exact hne (hsid_i ik hik)
      · simp only [he0, ↓reduceIte]; exact opt_none_ne_some)
    (fun _ _ h => opt_none_ne_some h)

end GroupCSingleFS

attribute [local irreducible]
  ckaStartSendC ckaStartRecvBucketAnsE ckaCommitC ckaRevealC
  prngBucketAuthStartSendC prngBucketAuthStartRecvC prngBucketAuthMainStartRecvC
  prngBucketAuthCommitC prngBucketAuthForgedHdrRevealC prngBucketAuthRevealC
  initCKAEStateC initPRNGEStateC initPRNGBucketAuthEStateC
  initFSEStateC fsStartSendC fsStartRecvC fsFsSendC fsFsRecvC fsRevealC

/-! ## 6. Multi-Session Router (`compileFsMultiAtomic`) and `redFSAuth` -/

section MultiSessionFSAuth

/-- Multi-session FS-AEAD challenger well-formedness predicate produced by `dslRouterImpl`. -/
def wfMultiFsSend (ℓ : ℕ) (y : Option CtT) : Prop :=
  ∀ ct, y = some ct → ct.1 < 2 ^ 60 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25

def wfMultiFsRecv (ℓ n : ℕ) (c : CtT) (y : Option (ReceiveResult (MsgT ℓ))) : Prop :=
  ∀ msgIdx mo', y = some (ReceiveResult.accepted msgIdx mo') →
    (c.1 < 2 ^ 60 → msgIdx < 2 ^ 60) ∧
    (9 * c.2.1.1.length ≤ sessQueryMaxF8 ℓ n →
      ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)

def wfMultiFs (Pt : Type) [BitCodec Pt] (ℓ n : ℕ) :
    ∀ t : (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Domain,
      (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Range t → Prop
  | ⟨_, .inl (.inl (.inl (.inl (.inl _))))⟩, y => wfMultiFsSend ℓ y
  | ⟨_, .inl (.inl (.inl (.inl (.inr _))))⟩, y => wfMultiFsSend ℓ y
  | ⟨_, .inl (.inl (.inl (.inr ())))⟩, y => ∀ ss, y = some ss → ss.lastIndex < 2 ^ 60
  | ⟨_, .inl (.inl (.inr ()))⟩, _ => True
  | ⟨_, .inl (.inr (_, c))⟩, y => wfMultiFsRecv ℓ n c y
  | ⟨_, .inr (_, c)⟩, y => wfMultiFsRecv ℓ n c y

theorem sharedWF_fs_to_wfMultiFs {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} (sIdx : ℕ) (qy : (FsG Pt ℓ).Domain) (y : (FsG Pt ℓ).Range qy)
    (hy : sharedWF_fs Pt ℓ w n q qy y) : wfMultiFs Pt ℓ n ⟨sIdx, qy⟩ y := by
  rcases qy with (((((⟨hdr, pm⟩ | ⟨hdr, pm0, pm1⟩) | ⟨⟩) | ⟨⟩) | ⟨hdr, c⟩) | ⟨hdr, c⟩)
  · intro ct hct; subst hct; obtain ⟨h58, hl⟩ := sharedWF_fs_tr_some hy; exact ⟨by omega, hl⟩
  · intro ct hct; subst hct; obtain ⟨h58, hl⟩ := sharedWF_fs_ch_some hy; exact ⟨by omega, hl⟩
  · intro ss hss; subst hss; have := sharedWF_fs_cs_some hy; omega
  · trivial
  · intro msgIdx mo' hacc; subst hacc; obtain ⟨h58, hpm⟩ := sharedWF_fs_dl_accepted hy
    exact ⟨fun _ => by omega, fun _ => hpm⟩
  · intro msgIdx mo' hacc; subst hacc; obtain ⟨h58, hpm⟩ := sharedWF_fs_ij_accepted hy
    exact ⟨fun _ => by omega, fun _ => hpm⟩

theorem encode_some_lct_short_le {ℓ : ℕ} {idx : ℕ} {wsc : LibsignalCiphertextWithSalt32}
    (hidx60 : idx < 2 ^ 60) (hser : wsc.1.1.length ≤ 2 * ℓ + 768) :
    (BitCodec.encode (some (idx, wsc))).length ≤ 48 * ℓ + 2 ^ 25 := by
  have := encode_nat_len_le_124_of_lt_two_pow_60 hidx60
  simp only [encode_option_some_len, encode_prod_len, encode_bv8_list_len,
    encode_bitvec_len, encode_salt32_len]; omega

theorem comp_queries_zero_weights {S' : Sig} {O' : Ops S'} {ι : Type} {T : OracleSpec ι}
    {I' : Iface S' T} {Γ' : List (Ty S')} {τ : Ty S'} (c : Comp O' I' Γ' τ) :
    c.queries (fun _ => 0) (fun _ => 0) = 0 := by induction c <;> simp [Comp.queries, *]

theorem allWFPathsQ_noQuery_support {S' : Sig} {O' : Ops S'} {ιW : Type} {W : OracleSpec ιW}
    {I' : Iface S' (unifSpec + W)}
    (hIU : ∀ n, I'.fwdU n = (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (Fin (n + 1))))
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) {Γ' : List (Ty S')} {τ : Ty S'} (c : Comp O' I' Γ' τ)
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) (ρ : Env Γ') :
    AllWFPathsQ WF_W 0 (fun y => y ∈ support (c.eval ρ)) (c.eval ρ) :=
  (allWFPathsQ_noQuery_true hIU WF_W c hq ρ).support_of_zero

section RouterProofs
set_option linter.unusedSectionVars false
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun BV Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {idOf : Party → IdentityKey} {lam : Pt}

local notation "A_ops" => ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam

theorem slotOtccaImpl_queries_zero (nf : Bool) (qSim : ℕ) (g : ReductionDsl.OTCCATag) :
    (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim g).queries
      (fun _ => 1) (fun _ => 0) ≤ (fun _ => 0) g := by
  cases g <;> (dsimp only [slotOtccaImpl, Comp.queries]; erw [comp_renameM_queries]; erw [liftNoQuerySlotComp_queries])

theorem liftSlotHybStep_queries_zero {qTy rTy : Ty (ReductionDsl.atomicSig ℓ Pt)} (nf : Bool) (qSim : ℕ)
    (c : Comp (ReductionDsl.atomicFsOps ℓ Pt C encT) (ReductionDsl.slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt))) :
    (liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim c).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
  dsimp only [liftSlotHybStep, Comp.queries]; rw [Nat.add_zero]
  exact Nat.eq_zero_of_le_zero ((substQueryComp_queries_le
    (I₁ := ReductionDsl.slotOtccaTargetIface ℓ Pt) (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => liftBaseSamp s e) (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
    (fun _ => 0) (fun _ => 1) (fun s _ e => liftBaseSamp_queries s e _)
    (slotOtccaImpl_queries_zero nf qSim)
    envSwapFst2 (.snd (.var (.succ .zero))) (liftFsSlotComp c)).trans (le_of_eq (comp_queries_zero_weights _)))

theorem runLazyPubSess_queries_zero {sTy : Ty (ReductionDsl.atomicSig ℓ Pt)}
    (mkInit : Comp A_ops (fsaeadHeaderIface ℓ Pt) [] sTy)
    (trS : Comp A_ops (fsaeadHeaderIface ℓ Pt) [.prod ReductionDsl.fig8PubAdT PlainT, sTy] (.prod (.opt ReductionDsl.lctT) sTy))
    (chS : Comp A_ops (fsaeadHeaderIface ℓ Pt) [.prod ReductionDsl.fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt ReductionDsl.lctT) sTy))
    (csS : Comp A_ops (fsaeadHeaderIface ℓ Pt) [.unit, sTy] (.prod (.opt ReductionDsl.fsSendStT) sTy))
    (crS : Comp A_ops (fsaeadHeaderIface ℓ Pt) [.unit, sTy] (.prod (.opt (.prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT)) sTy))
    (dlS ijS : Comp A_ops (fsaeadHeaderIface ℓ Pt) [.prod ReductionDsl.fig8PubAdT ReductionDsl.lctT, sTy] (.prod (.opt (ReductionDsl.fsRrT PlainT)) sTy))
    (hInit : mkInit.queries (fun _ => 1) (fun _ => 0) = 0) (hTr : trS.queries (fun _ => 1) (fun _ => 0) = 0)
    (hCh : chS.queries (fun _ => 1) (fun _ => 0) = 0) (hCs : csS.queries (fun _ => 1) (fun _ => 0) = 0)
    (hCr : crS.queries (fun _ => 1) (fun _ => 0) = 0) (hDl : dlS.queries (fun _ => 1) (fun _ => 0) = 0)
    (hIj : ijS.queries (fun _ => 1) (fun _ => 0) = 0) (g : ReductionDsl.FSAEADTag) :
    (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g).queries
      (fun _ => 1) (fun _ => 0) = 0 := by
  cases g <;> (
    dsimp only [runLazyPubSess, ensureSessInit, Comp.queries]
    repeat rw [comp_renameM_queries]
    simp [Comp.queries, hInit, hTr, hCh, hCs, hCr, hDl, hIj])

attribute [local irreducible] liftSlotHybStep liftFsCoinComp

theorem routerQueryMacro_ne_allWFPathsQ [BitCodec Pt] {w n q m : ℕ}
    (stage la : Bool) (j qR sIdx : ℕ) (hNe : sIdx ≠ j)
    (g : FSHdrTag) (payload : ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote)
    {rSt : (routerStTy ℓ Pt).denote} (hr : RouterStInv ℓ Pt m rSt) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 1
      (fun y => RouterStInv ℓ Pt (m + 1) y.2 ∧ RouterRawAns ℓ Pt m (toFsTag g) payload y.1)
      ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons (sIdx, payload) (.cons rSt .nil))) := by
  let N := Computational.Proofs.E2E.SessionAuthBridge.authHopCutoff maxForwardJumps qR la
  let qSim := 2 * qR + 4; let jPosR := if stage then N else 0; let mSlotR := if stage then N else 0
  let realStepOf := runLazyPubSess ℓ Pt C Dh encPt encT lam
    (initRealSessComp ℓ Pt C Dh encPt encT idOf lam) (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
    (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR) (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la)
    (realCrStep ℓ Pt C Dh encPt encT lam) (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la)
    (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la)
  let slotStepOf := runLazyPubSess ℓ Pt C Dh encPt encT lam
    (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
    (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
    (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
    (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la) (slotCrStep ℓ Pt C Dh encPt encT lam)
    (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
    (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
  have hRealStepQ : ∀ g0, (realStepOf g0).queries (fun _ => 1) (fun _ => 0) = 0 := fun g0 =>
    runLazyPubSess_queries_zero _ _ _ _ _ _ _
      (by simp [initRealSessComp, Comp.queries]) (by unfold realTrStep; exact liftFsCoinComp_queries _ _)
      (by unfold realChStep; exact liftFsCoinComp_queries _ _) (by unfold realCsStep; exact liftFsCoinComp_queries _ _)
      (by simp [realCrStep, Comp.queries]) (by unfold realDlStep; exact liftFsCoinComp_queries _ _)
      (by unfold realIjStep; exact liftFsCoinComp_queries _ _) g0
  have hSlotStepQ : ∀ g0, (slotStepOf g0).queries (fun _ => 1) (fun _ => 0) = 0 := fun g0 =>
    runLazyPubSess_queries_zero _ _ _ _ _ _ _
      (by simp [initSlotSessComp, Comp.queries])
      (by unfold slotTrStep; exact liftSlotHybStep_queries_zero stage qSim _)
      (by unfold slotChStep; exact liftSlotHybStep_queries_zero stage qSim _)
      (by unfold slotCsStep; simp only [Comp.queries]; erw [comp_renameM_queries]
          unfold realCsStep; simpa using liftFsCoinComp_queries _ _)
      (by simp [slotCrStep, Comp.queries])
      (by unfold slotDlStep; exact liftSlotHybStep_queries_zero stage qSim _)
      (by unfold slotIjStep; exact liftSlotHybStep_queries_zero stage qSim _) g0
  let runRealBranch : Comp A_ops (fsaeadHeaderIface ℓ Pt)
      [.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)), routerStTy ℓ Pt]
      (.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
    .bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.var .zero))))
      (.bind (.ret (.snd (.var (.succ .zero)))) (.bind ((realStepOf (toFsTag g)).renameM renId2)
        (.ret (.pair (.fst (.var .zero)) (.pair
          (.tset (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)))
          (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))
  let runSlotBranch : Comp A_ops (fsaeadHeaderIface ℓ Pt)
      [.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)), routerStTy ℓ Pt]
      (.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) (routerStTy ℓ Pt)) :=
    .bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.var .zero))))
      (.bind (.ret (.snd (.var (.succ .zero)))) (.bind ((slotStepOf (toFsTag g)).renameM renId2)
        (.ret (.pair (.fst (.var .zero)) (.pair
          (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
          (.tset (.snd (.var (.succ (.succ (.succ (.succ .zero)))))) (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero))))))))
  let elseBr := Comp.ite (.lt (.fst (.var .zero)) (.nat j))
    (if stage then runRealBranch else runSlotBranch) (if stage then runSlotBranch else runRealBranch)
  have hEvalEq : (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
      (.cons (sIdx, payload) (.cons rSt .nil)) = elseBr.eval (.cons (sIdx, payload) (.cons rSt .nil)) := by
    dsimp only [routerQueryMacro, elseBr, runRealBranch, runSlotBranch, realStepOf, slotStepOf, N, qSim, jPosR, mSlotR]
    change (if decide (sIdx = j) = true then _ else _) = _
    rw [decide_eq_false hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hElseQ : elseBr.queries (fun _ => 1) (fun _ => 0) = 0 := by
    dsimp only [elseBr, runRealBranch, runSlotBranch]
    cases stage <;> (
      simp only [↓reduceIte, Bool.false_eq_true, Comp.queries]
      repeat erw [comp_renameM_queries]
      simp only [hRealStepQ (toFsTag g), hSlotStepQ (toFsTag g), Nat.add_zero, max_self])
  rw [hEvalEq]
  refine (allWFPathsQ_noQuery_support (fsaeadHeader_fwdU ℓ Pt) (sharedWF_fs Pt ℓ w n q) elseBr hElseQ _).mono
    (k₁ := some 0) (k₂ := some 1) (fun y hy => ?_) (Nat.zero_le 1)
  rw [← hEvalEq] at hy
  exact routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx m hNe g payload hr hy

theorem dslRouterImpl_inr_wfit [BitCodec Pt] {w n q m : ℕ} (hm32 : m + 1 < 2 ^ 32)
    (stage la : Bool) (j qR sIdx : ℕ) (qy : (FsG Pt ℓ).Domain)
    (rSt : (routerStTy ℓ Pt).denote) (hr : RouterStInv ℓ Pt m rSt) :
    AllWFPathsQ (sharedWF_fs Pt ℓ w n q) 1
      (fun res => wfMultiFs Pt ℓ n ⟨sIdx, qy⟩ res.1 ∧ RouterStInv ℓ Pt (m + 1) res.2)
      ((dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inr ⟨sIdx, qy⟩)).run rSt) := by
  have hm60 : m + 1 < 2 ^ 60 := by have : (2 ^ 32 : ℕ) < 2 ^ 60 := (by decide); omega
  have hm_jumps60 : (m + 1) * (maxForwardJumps + 1) < 2 ^ 60 := by
    have h25k : maxForwardJumps + 1 < 2 ^ 28 := by unfold maxForwardJumps; decide
    have := Nat.mul_lt_mul'' hm32 h25k; omega
  have hdecLct : ∀ y : Option CtT, Option.map (ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt)) (Option.map lctV y) = y := fun y => by
    cases y <;> simp [lctOfV_lctV]
  have hdecRr : ∀ y : Option (ReceiveResult (MsgT ℓ)),
      Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) fun pm => (ReductionDsl.lpubOfV pm.1, pm.2))
        (Option.map (fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) fun (pub, m0) => (lpubV pub, m0)) y) = y := fun y => by
    rcases y with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩) <;> simp [fsRrEnc, fsRrDec, lpubOfV_lpubV]
  by_cases hEq : sIdx = j
  · subst hEq
    rcases qy with (((((⟨hdr, pub, msg⟩ | ⟨hdr, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨hdr, c⟩) | ⟨hdr, c⟩) <;>
      (dsimp only [dslRouterImpl, StateT.run_mk]
       erw [routerQueryMacro_eval_same C Dh encPt encT idOf lam stage la sIdx qR]
       dsimp only [toFsTag, fsaeadHeaderIface]
       try rw [lpubOfV_lpubV]; try rw [lpubOfV_lpubV]
       simp only [map_bind, bind_map_left, map_pure]
       refine (AllWFPathsB.query_inr (W := FsG Pt ℓ) (sharedWF_fs Pt ℓ w n q) _).bind (k₂ := some 0) fun y hy =>
         AllWFPathsB.pure ?_
       dsimp only [Prod.map, id]
       first
       | rw [hdecLct]
       | rw [hdecRr]
       | rw [show Option.map (ReductionDsl.fsSendStOfV (ℓ := ℓ) (Pt := Pt)) (Option.map ReductionDsl.fsSendStV y) = y from by
           cases y <;> simp [fsSendStOfV_fsSendStV]]
       | rw [show Option.map (Prod.map (ReductionDsl.fsSendStOfV (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.fsRecvStOfV (ℓ := ℓ) (Pt := Pt)))
           (Option.map (fun x => (ReductionDsl.fsSendStV x.1, ReductionDsl.fsRecvStV x.2)) y) = y from by
           rcases y with _ | ⟨_, _⟩ <;> simp [Prod.map, fsSendStOfV_fsSendStV, fsRecvStOfV_fsRecvStV]]
       exact ⟨sharedWF_fs_to_wfMultiFs sIdx _ y hy, hr.mono (Nat.le_succ m)⟩)
  · have hCtBr : ∀ (ans : Option (ReductionDsl.lctT (ℓ := ℓ) (Pt := Pt)).denote),
        (∀ cv, ans = some cv → (ReductionDsl.lctOfV cv).1 ≤ m + 1 ∧
          (ReductionDsl.lctOfV cv).2.1.1.length ≤ 32 * (2 * (ℓ / 32) + 24)) →
        wfMultiFsSend ℓ (Option.map (ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt)) ans) := fun ans hRaw ct hct => by
      rcases ans with _ | cv
      · exact (opt_none_ne_some hct).elim
      · injection hct with hct; subst hct; obtain ⟨hidx, hser⟩ := hRaw cv rfl
        have hidx60 : (ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) cv).1 < 2 ^ 60 := lt_of_le_of_lt hidx hm60
        rcases hcv : ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) cv with ⟨cIdx, wsc⟩
        rw [hcv] at hidx60 hser; dsimp only at hser
        exact ⟨hidx60, encode_some_lct_short_le hidx60 (by omega)⟩
    have hRrBr : ∀ (c : CtT)
        (ans : Option (ReductionDsl.fsRrT (ℓ := ℓ) (Pt := Pt) (.prod lpubT PlainT)).denote),
        (∀ msgIdx mo', Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
            fun pm => (ReductionDsl.lpubOfV pm.1, pm.2)) ans = some (ReceiveResult.accepted msgIdx mo') →
          msgIdx ≤ (m + 1) * (maxForwardJumps + 1) ∧
          ∀ pm, mo' = some pm → lPubOf protoSignalCodec (ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c)).2 = some pm.1) →
        wfMultiFsRecv ℓ n c (Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
            fun pm => (ReductionDsl.lpubOfV pm.1, pm.2)) ans) :=
      fun c ans hRaw msgIdx mo' hacc => by
        obtain ⟨hidx_le, hpub_fn⟩ := hRaw msgIdx mo' hacc
        refine ⟨fun _ => lt_of_le_of_lt hidx_le hm_jumps60, fun hser_in pm hpm => ?_⟩
        have hpub := hpub_fn pm hpm; rw [lctOfV_lctV] at hpub
        have := lPubOf_protoSignalCodec_encode_le hpub
        rw [encode_prod_len (p := pm), encode_plain_len]; unfold sessQueryMaxF8 at hser_in; omega
    rcases qy with (((((⟨hdr, pub, msg⟩ | ⟨hdr, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨hdr, c⟩) | ⟨hdr, c⟩)
    · exact (routerQueryMacro_ne_allWFPathsQ stage la j qR sIdx hEq .tr
        (hdr, (lpubV pub, msg)) hr).map fun ⟨ans, rSt'⟩ ⟨hr', hRaw⟩ => ⟨hCtBr ans hRaw, hr'⟩
    · exact (routerQueryMacro_ne_allWFPathsQ stage la j qR sIdx hEq .ch
        (hdr, ((lpubV pub0, m0), (lpubV pub1, m1))) hr).map fun ⟨ans, rSt'⟩ ⟨hr', hRaw⟩ => ⟨hCtBr ans hRaw, hr'⟩
    · exact (routerQueryMacro_ne_allWFPathsQ stage la j qR sIdx hEq .cs () hr).map
        fun ⟨ans, rSt'⟩ ⟨hr', hRaw⟩ => ⟨fun ss hss => by
          rcases ans with _ | sv; exact (opt_none_ne_some hss).elim
          injection hss with hss; subst hss; have := hRaw sv rfl; omega, hr'⟩
    · exact (routerQueryMacro_ne_allWFPathsQ stage la j qR sIdx hEq .cr () hr).map
        fun ⟨_, rSt'⟩ ⟨hr', _⟩ => ⟨trivial, hr'⟩
    · exact (routerQueryMacro_ne_allWFPathsQ stage la j qR sIdx hEq .dl
        (hdr, lctV c) hr).map fun ⟨ans, rSt'⟩ ⟨hr', hRaw⟩ => ⟨hRrBr c ans hRaw, hr'⟩
    · exact (routerQueryMacro_ne_allWFPathsQ stage la j qR sIdx hEq .ij
        (hdr, lctV c) hr).map fun ⟨ans, rSt'⟩ ⟨hr', hRaw⟩ => ⟨hRrBr c ans hRaw, hr'⟩

theorem simulateQ_dslRouterImpl_allWFPathsQ [BitCodec Pt] {w n q c m : ℕ} {α : Type}
    (stage la : Bool) (j qR : ℕ) {Post : α → Prop}
    {oa : OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)) α}
    (hoa : AllWFPathsQ (wfMultiFs Pt ℓ n) c Post oa) {rSt : (routerStTy ℓ Pt).denote}
    (hr : RouterStInv ℓ Pt m rSt) (hmc : m + c < 2 ^ 32) :
    AllWFPaths (sharedWF_fs Pt ℓ w n q) (fun ar => Post ar.1 ∧ RouterStInv ℓ Pt (m + c) ar.2)
      ((simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR) oa).run rSt) := by
  induction oa using OracleComp.inductionOn generalizing c m rSt with
  | pure a =>
      simp only [AllWFPathsQ, AllWFPathsB, construct_pure] at hoa
      simp only [simulateQ_pure, StateT.run_pure]
      exact AllWFPathsB.pure ⟨hoa, hr.mono (Nat.le_add_right m c)⟩
  | query_bind qy mx ih =>
      rcases qy with u | ⟨sIdx, fsQ⟩
      · simp only [AllWFPathsQ, AllWFPathsB, construct_query_bind] at hoa
        rw [run_simulateQ_query_bind]
        have hInl : (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inl u)).run rSt =
            ((fsaeadHeaderIface ℓ Pt).fwdU u >>= fun v => pure (v, rSt)) := stateT_run_lift _ _
        rw [hInl, fsaeadHeader_fwdU ℓ Pt u, bind_assoc]
        change AllWFPaths _ _ (liftM (OracleSpec.query (spec := unifSpec + FsG Pt ℓ) (.inl u)) >>= _)
        rw [AllWFPaths, AllWFPathsB, construct_query_bind]
        intro v; simpa only [pure_bind, AllWFPaths, AllWFPathsB] using ih v (hoa v) hr hmc
      · cases c with
        | zero => simp only [AllWFPathsQ, AllWFPathsB, construct_query_bind] at hoa
        | succ c' =>
            simp only [AllWFPathsQ, AllWFPathsB, construct_query_bind] at hoa
            rw [run_simulateQ_query_bind]
            refine ((dslRouterImpl_inr_wfit (w := w) (n := n) (q := q) (by omega)
              stage la j qR sIdx fsQ rSt hr).to_allWFPaths).bind (k₂ := none) fun ⟨y, rSt₁⟩ ⟨hy, hr₁⟩ => ?_
            have hEqAdd : (m + 1) + c' = m + (c' + 1) := by omega
            rw [← hEqAdd]; exact ih y (hoa y hy) hr₁ (by omega)

theorem fsMultiPureAuxBundle_samp_querySubsumes (qep qR B0 : ℕ) (s : CKASamp)
    (z : ((FsMultiHdrIf ℓ Pt).smp.sDom s).denote) :
    QuerySubsumes
      (((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ BV)).sampMacro s).eval
        (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)))
      (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) ((FsMultiHdrIf ℓ Pt).smp.sTy s) <$>
        (FsMultiHdrIf ℓ Pt).liftP ((FsMultiHdrIf ℓ Pt).smp.samp s z)) := by
  apply QuerySubsumes.of_eq; cases s <;> cases z <;> symm <;> exact id_map _

theorem comp_query_var_zero_eval_multi {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface S T} {Γ : List (Ty S)} (g : I.Tag) (x : (I.dom g).denote) (ρ : Env Γ) :
    (Comp.query (O := O) (I := I) g (.var .zero)).eval (.cons x ρ) =
      I.dec g x <$> liftM (OracleSpec.query (I.enc g x)) := rfl

theorem fsMultiPureAuxBundle_query_eval_local (qep qR B0 : ℕ) (sampBV : ProbComp BV)
    (g : (FsMultiHdrIf ℓ Pt sampBV).Tag) (z : ((FsMultiHdrIf ℓ Pt sampBV).dom g).denote) :
    ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 sampBV).queryMacro g).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ <$> ((FsMultiHdrIf ℓ Pt sampBV).dec g z <$>
        (liftM (OracleSpec.query (spec := unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ))
          ((FsMultiHdrIf ℓ Pt sampBV).enc g z)) :
          OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)) _)) := by
  cases g with
  | tr =>
      rcases z with ⟨sIdx, ⟨ep, _ | T⟩, pub, m⟩ <;>
        (dsimp only [fsMultiPureAuxBundle]; erw [comp_query_var_zero_eval_multi]
         dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface,
           fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
         rw [lpubOfV_lpubV]; erw [Functor.map_map])
  | ch =>
      rcases z with ⟨sIdx, ⟨ep, _ | T⟩, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩ <;>
        (dsimp only [fsMultiPureAuxBundle]; erw [comp_query_var_zero_eval_multi]
         dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface,
           fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
         rw [lpubOfV_lpubV pub0, lpubOfV_lpubV pub1]; erw [Functor.map_map])
  | cs | cr =>
      rcases z with ⟨sIdx, ⟨⟩⟩
      dsimp only [fsMultiPureAuxBundle]; erw [comp_query_var_zero_eval_multi]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface,
        fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]; erw [Functor.map_map]
  | dl | ij =>
      rcases z with ⟨sIdx, ⟨ep, _ | T⟩, c⟩ <;>
        (dsimp only [fsMultiPureAuxBundle]; erw [comp_query_var_zero_eval_multi]
         dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface,
           fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
         rw [lctOfV_lctV, Functor.map_map]; congr 1; funext r; rcases r with _ | (_ | ⟨idx, _ | ⟨pub, m⟩⟩) <;> rfl)

theorem simulateQ_dslRouterImpl_liftP_local (stage la : Bool) (j qep qR B0 : ℕ)
    {α : Type} (p : ProbComp α) (r : (routerStTy ℓ Pt).denote) :
    (simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
      ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).liftP p)).run r =
      ((fsaeadHeaderIface ℓ Pt).liftP p >>= fun x => pure (x, r)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp only [ReductionDsl.Iface.liftP, simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind n k ih =>
      dsimp only [ReductionDsl.Iface.liftP]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      have hstep : (simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).fwdU n)).run r =
          ((fsaeadHeaderIface ℓ Pt).fwdU n >>= fun u => pure (u, r)) := by
        dsimp only [fsaeadMultiAtomicIface]; erw [simulateQ_query]
        exact stateT_run_lift ((fsaeadHeaderIface ℓ Pt).fwdU n) r
      rw [hstep]; simp only [bind_assoc, pure_bind]; exact bind_congr fun u => ih u

theorem fsRrEnc_fsRrDec_lpub_local (r : (ReductionDsl.fsRrT (ℓ := ℓ) (Pt := Pt) (.prod lpubT PlainT)).denote) :
    fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
      (fun pm : MsgT ℓ => (lpubV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2))
      (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
        (fun pm : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ =>
          (ReductionDsl.lpubOfV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2)) r) = r := by
  rcases r with ⟨⟩ | ⟨st, _ | ⟨pv, m⟩⟩
  · rfl
  · rfl
  · dsimp only [fsRrDec, fsRrEnc, Option.map]; rw [lpubV_lpubOfV]

theorem dslRouterImpl_hQuery_local (stage la : Bool) (j qep qR B0 : ℕ)
    (g : FSHdrTag) (sx : ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g).denote)
    (r : (routerStTy ℓ Pt).denote) :
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
      (.cons sx (.cons r .nil)) =
      ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dec g sx <$>
        dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).enc g sx)).run r := by
  rcases sx with ⟨sIdx, x⟩
  cases g with
  | tr =>
      rcases x with ⟨hdr, pv, m⟩
      conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR .tr).eval _)]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map, lpubV_lpubOfV]
      congr 1; funext ⟨optC, r'⟩; cases optC <;> simp [Prod.map, lctV_lctOfV]
  | ch =>
      rcases x with ⟨hdr, ⟨pv0, m0⟩, ⟨pv1, m1⟩⟩
      conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR .ch).eval _)]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map, lpubV_lpubOfV]
      congr 1; funext ⟨optC, r'⟩; cases optC <;> simp [Prod.map, lctV_lctOfV]
  | cs =>
      rcases x with ⟨⟩
      conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR .cs).eval _)]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map]
      congr 1; funext ⟨optS, r'⟩; cases optS <;> simp [Prod.map, fsSendStV_fsSendStOfV]
  | cr =>
      rcases x with ⟨⟩
      conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR .cr).eval _)]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map]
      congr 1; funext ⟨optSR, r'⟩; rcases optSR with _ | ⟨ss, rs⟩ <;>
        simp [Prod.map, fsSendStV_fsSendStOfV, fsRecvStV_fsRecvStOfV]
  | dl | ij =>
      rcases x with ⟨hdr, cv⟩
      conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR _).eval _)]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map, lctV_lctOfV]
      congr 1; funext ⟨optR, r'⟩; cases optR <;> simp [Prod.map, fsRrEnc_fsRrDec_lpub_local]

attribute [local irreducible] routerQueryMacro dslRouterImpl

theorem dslRedWFit_substQueryRed_router [BitCodec Pt] [Inhabited Pt]
    {w n q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (stage la : Bool) (j_idx qep_c qR B0 : ℕ)
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} (C₂ : GameCodec (ReductionDsl.atomicSig ℓ Pt) (Fig8G Pt ℓ))
    (R_mid : CostedReduction A_ops
      (fsaeadMultiAtomicIface ℓ Pt qep_c qR B0) (Fig8G Pt ℓ) C₂ .unit .unit .bool .bool)
    (InvMid : ℕ → R_mid.σ.denote → Prop)
    (hMidInit : AllWFPathsQ (wfMultiFs Pt ℓ n) 0 (fun p => InvMid q p.2) (R_mid.init.eval (.cons () .nil)))
    (hMidStep : ∀ k, k < q → ∀ t, Q_in t → ∀ sMid, InvMid (k + 1) sMid →
      AllWFPathsQ (wfMultiFs Pt ℓ n) 2 (fun p => sharedWF_f8 Pt ℓ w n q t (C₂.rdec t p.1) ∧ InvMid k p.2)
        (R_mid.handle.eval (.cons sMid (.cons (C₂.qenc t) .nil)))) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) Q_in q
      (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep_c qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (fun s {_} e => Comp.sample (O := A_ops) (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j_idx qR) R_mid) := by
  have hSubst := fun {Γ₁ Γ₂ : List (Ty (ReductionDsl.atomicSig ℓ Pt))} {τ : Ty (ReductionDsl.atomicSig ℓ Pt)}
      (envMap : ⦃u : Ty (ReductionDsl.atomicSig ℓ Pt)⦄ → ReductionDsl.Var Γ₁ u → Expr A_ops Γ₂ u)
      (rE : Expr A_ops Γ₂ (routerStTy ℓ Pt))
      (c : Comp A_ops (fsaeadMultiAtomicIface ℓ Pt qep_c qR B0) Γ₁ τ) (ρ : Env Γ₂) =>
    substQueryComp_eval (I₁ := fsaeadMultiAtomicIface ℓ Pt qep_c qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
      (fun s {_} e => Comp.sample (O := A_ops) (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j_idx qR)
      (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j_idx qR)
      (fun s _ e ρ r => (simulateQ_dslRouterImpl_liftP_local stage la j_idx qep_c qR B0
        ((ReductionDsl.atomicSamplers ℓ Pt).samp s (e.eval ρ)) r).symm)
      (dslRouterImpl_hQuery_local stage la j_idx qep_c qR B0)
      envMap rE c ρ
  refine DslRedWFit.of_allWFPaths (sharedWF_f8_default ℓ w n q)
    (fun k sr => InvMid k sr.1 ∧ RouterStInv ℓ Pt (2 * (q - k)) sr.2) ?_ ?_
  · dsimp only [substQueryRed, Comp.eval]; dsimp_ev
    erw [hSubst envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam) R_mid.init (.cons () .nil)]
    dsimp only [evalEnvMap, envId1]
    refine (simulateQ_dslRouterImpl_allWFPathsQ (w := w) (q := q) stage la j_idx qR
      hMidInit (RouterStInv.init ℓ Pt C Dh encPt encT lam) (by decide : 0 + 0 < 2 ^ 32)).bind (k₂ := none)
      fun ⟨⟨_, sMid⟩, rSt'⟩ ⟨hsMid, hr'⟩ => AllWFPathsB.pure (by rw [Nat.sub_self]; exact ⟨hsMid, hr'⟩)
  · intro k hk t ht ⟨sMid, rSt⟩ ⟨hsMid, hrSt⟩
    dsimp only [CostedReduction.impl, handlerImpl, StateT.run_mk, substQueryRed, Comp.eval]; dsimp_ev
    rw [bind_assoc]
    erw [hSubst envFst2 (.snd (.var .zero)) R_mid.handle (.cons (sMid, rSt) (.cons (C₂.qenc t) .nil))]
    dsimp only [evalEnvMap, envFst2]; dsimp_ev
    refine (simulateQ_dslRouterImpl_allWFPathsQ (w := w) (q := q) stage la j_idx qR
      (hMidStep k hk t ht sMid hsMid) hrSt (by omega)).bind (k₂ := none)
      fun ⟨⟨rOut, sMid'⟩, rSt'⟩ ⟨⟨hwf, hsMid'⟩, hrSt'⟩ => by
        simp only [pure_bind]
        have hEqM : 2 * (q - (k + 1)) + 2 = 2 * (q - k) := by omega
        exact AllWFPathsB.pure ⟨hwf, hsMid', hEqM ▸ hrSt'⟩

attribute [local irreducible] Computational.Proofs.ReductionDsl.PureAuxMacroLift.compilePureAuxRed
  substQueryRed

/-- `DslRedWFit` wrapper for `compileFsMultiAtomic`. -/
theorem dslRedWFit_compileFsMultiAtomic [BitCodec Pt] [Inhabited Pt]
    {w n q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (stage la : Bool) (j_idx qep_c qR B0 : ℕ)
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (FsMultiHdrIf ℓ Pt) (Fig8G Pt ℓ) (PrngSmCd ℓ Pt) .unit .unit .bool .bool)
    (InvR : ℕ → R.σ.denote → Prop)
    (hInit : AllWFPathsQ (wfMultiFs Pt ℓ n) 0 (fun p => InvR q p.2) (R.init.eval (.cons () .nil)))
    (hStep : ∀ k, k < q → ∀ t, Q_in t → ∀ s₁, InvR (k + 1) s₁ →
      AllWFPathsQ (wfMultiFs Pt ℓ n) 2 (fun p => sharedWF_f8 Pt ℓ w n q t ((PrngSmCd ℓ Pt).rdec t p.1) ∧ InvR k p.2)
        (R.handle.eval (.cons s₁ (.cons ((PrngSmCd ℓ Pt).qenc t) .nil)))) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) Q_in q
      (compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j_idx qep_c qR B0 R) := by
  unfold compileFsMultiAtomic; split_ifs with hcond
  · obtain ⟨InvMid, hMidInit, hMidStep⟩ := compilePureAuxRed_allWFPathsB (kInit := some 0) (kStep := some 2)
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep_c qR B0 ($ᵗ BV))
      (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (toDenCKA ℓ Pt)
      ((idOf .A, idOf .B) : (Ty.prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt))).denote)
      (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam) (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
      (fsMultiPureAuxBundle_samp_querySubsumes qep_c qR B0)
      (fun g z => .of_eq (fsMultiPureAuxBundle_query_eval_local qep_c qR B0 _ g z))
      (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
      InvR hInit hStep
    exact dslRedWFit_substQueryRed_router hq32 stage la j_idx qep_c qR B0
      (fig8SmCodec ℓ Pt) _ InvMid hMidInit hMidStep
  · refine DslRedWFit.of_allWFPaths (sharedWF_f8_default ℓ w n q) (fun _ _ => True)
      (AllWFPathsB.pure trivial) fun _ _ t _ _ _ => by
      dsimp only [CostedReduction.impl, handlerImpl, StateT.run_mk, Comp.eval, Expr.eval]
      rcases t with (((_ | _) | _) | _) | _ <;> exact AllWFPathsB.pure ⟨sharedWF_f8_dflt ℓ w n q _, trivial⟩

end RouterProofs

section MultiBucketFSAuthProg

set_option linter.unusedSectionVars false

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ : ℕ} {C : Crypto} {Dh : DHFun BV Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}

local notation "OO_mb" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "IIM_mb" => FsMultiHdrIf ℓ Pt

abbrev locSS_mb : SsT ⊕ ℕ → Option SsT | .inl ss => some ss | .inr _ => none

abbrev locRS_mb : RsT ⊕ ℕ → Option RsT | .inl rs => some rs | .inr _ => none

theorem iim_fwdU (u : ℕ) : (IIM_mb).fwdU u =
    (liftM ((unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).query (.inl u)) :
      OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)) (Fin (u + 1))) := rfl

theorem multiFsQuery_send [BitCodec Pt] {n : ℕ} {Γ'} (isCh : Bool)
    (e : Expr OO_mb Γ' ((IIM_mb).dom (if isCh then .ch else .tr))) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 1
      (fun ctOpt => wfMultiFsSend ℓ (match isCh, ctOpt with | false, y => y | true, y => y))
      ((Comp.query (O := OO_mb) (I := IIM_mb) (if isCh then .ch else .tr) e).eval ρ) := by
  cases isCh <;> (
    dsimp only [Comp.eval, fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface]
    rcases e.eval ρ with ⟨sIdx, ⟨ep, _ | T⟩, _⟩ <;> exact (AllWFPathsB.query_inr (wfMultiFs Pt ℓ n) _).map fun _ hy => hy)

theorem multiFsQuery_cs [BitCodec Pt] {n : ℕ} {Γ'} (e : Expr OO_mb Γ' ((IIM_mb).dom .cs)) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 1 (fun csOpt => ∀ ss, csOpt = some ss → ss.lastIndex < 2 ^ 60)
      ((Comp.query (O := OO_mb) (I := IIM_mb) .cs e).eval ρ) := by
  dsimp only [Comp.eval, fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface]
  rcases e.eval ρ with ⟨sIdx, ⟨⟩⟩; exact (AllWFPathsB.query_inr (wfMultiFs Pt ℓ n) _).map fun _ hy => hy

theorem multiFsQuery_recv [BitCodec Pt] {n : ℕ} {Γ'} (isIj : Bool)
    (e : Expr OO_mb Γ' ((IIM_mb).dom (if isIj then .ij else .dl))) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 1
      (fun resOpt => ∀ msgIdx mo',
        (match isIj, resOpt with | false, y => y | true, y => y : Option (Unit ⊕ ℕ × Option (MsgT ℓ))) =
          some (.inr (msgIdx, mo')) →
        ((match isIj, e.eval ρ with | false, x => x.2.2 | true, x => x.2.2 : CtT).1 < 2 ^ 60 → msgIdx < 2 ^ 60) ∧
        (9 * (match isIj, e.eval ρ with | false, x => x.2.2 | true, x => x.2.2 : CtT).2.1.1.length ≤
            sessQueryMaxF8 ℓ n →
          ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25))
      ((Comp.query (O := OO_mb) (I := IIM_mb) (if isIj then .ij else .dl) e).eval ρ) := by
  cases isIj <;> (
    dsimp only [Comp.eval, fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface]
    rcases h : e.eval ρ with ⟨sIdx, ⟨ep, _ | T⟩, c⟩ <;>
      (refine (AllWFPathsB.query_inr (wfMultiFs Pt ℓ n) _).map fun y hy msgIdx mo' hAcc => ?_
       rcases y with _ | (_ | ⟨idxY, moY⟩) <;> dsimp only [Option.map, fsHdrRrEnc] at hAcc
       · exact (opt_none_ne_some hAcc).elim
       · injection hAcc with hAcc; cases hAcc
       · injection hAcc with hAcc; injection hAcc with hAcc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hAcc; exact hy idxY moY rfl))

theorem lookupMultiBucketFC_noQuery [BitCodec Pt] (L n : ℕ) {Γ'}
    (hE : Expr OO_mb Γ' (MbHsT ℓ Pt)) (tE : Expr OO_mb Γ' .nat) (xE : Expr OO_mb Γ' (.base .i)) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 0 (fun _ => True)
      ((lookupMultiBucketFC L hE tE xE : Comp OO_mb IIM_mb Γ' _).eval ρ) :=
  allWFPathsQ_noQuery_true iim_fwdU (wfMultiFs Pt ℓ n) _ (by dsimp only [lookupMultiBucketFC, Comp.queries]; rfl) ρ

theorem rootFSMultiBucketAuthC_noQuery [BitCodec Pt]
    (L Δcka qep n : ℕ) (tL : Option ℕ) (par : Bool) {Γ'} (hE : Expr OO_mb Γ' (MbHsT ℓ Pt))
    (tE : Expr OO_mb Γ' .nat) (postLeakE : Expr OO_mb Γ' .bool) (iE : Expr OO_mb Γ' (.base .i))
    (σE : Expr OO_mb Γ' (.base .sig)) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 0 (fun _ => True)
      ((rootFSMultiBucketAuthC L Δcka qep tL par hE tE postLeakE iE σE : Comp OO_mb IIM_mb Γ' _).eval ρ) :=
  allWFPathsQ_noQuery_true iim_fwdU (wfMultiFs Pt ℓ n) _
    (by dsimp only [rootFSMultiBucketAuthC, lookupMultiBucketFC, Comp.queries]; rfl) ρ

attribute [local irreducible] fsAtomic aeadAtomic

theorem mbStartSendC_genWFit [BitCodec Pt] [Inhabited Pt]
    {n q : ℕ} (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) {Γ'}
    (hE : Expr OO_mb Γ' (MbHsT ℓ Pt)) (ctxE : Expr OO_mb Γ' (cGsTy (MbVpT ℓ Pt)))
    (pE : Expr OO_mb Γ' .bool) (tE : Expr OO_mb Γ' .nat) (γE : Expr OO_mb Γ' (.base .γ))
    (σE : Expr OO_mb Γ' (.base .sig)) (rE : Expr OO_mb Γ' (.opt (.base .ccoins))) (ρ : Env Γ') (_hh : True) :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 0
      (fun res => True ∧ ∀ x, res.1 = some x → ∀ ss, locSS_mb x.2.2.2 = some ss → ss.lastIndex = 0)
      (((hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la :
        HooksC OO_mb IIM_mb _ _ (MbSsvT ℓ Pt) (MbRsvT ℓ Pt) (MbHsT ℓ Pt)).startSend
        hE ctxE pE tE γE σE rE).eval ρ) := by
  dsimp only [hooksFSMultiBucketAuthC, fsMultiBucketAuthStartSendC]; rw [eval_bind_ret, eval_bind]
  refine (allWFPathsB_caseOpt (fun _ => allWFPathsQ_sample_true iim_fwdU (wfMultiFs Pt ℓ n) _ _ _)
      (fun _ _ => allWFPathsB_ret trivial)).bind (k₂ := some 0) fun _ _ => ?_
  rw [eval_bind]
  refine (rootFSMultiBucketAuthC_noQuery (q + 1) 1 qep_c n tL par _ _ _ _ _ _).bind (k₂ := some 0)
    fun _ _ => allWFPathsB_ret ⟨trivial, fun res hres ss hss => ?_⟩
  dsimp_ev at hres; injection hres with hres; rw [← hres] at hss
  dsimp only [locSS_mb, fig8CkaOpsShallow, ckaSchemeOps, ckaOps] at hss
  split at hss; swap; · cases hss
  injection hss with hss_eq; subst hss_eq; rename_i heq; split at heq <;> cases heq
  exact fsAtomicB_initSender_lastIndex C ℓ encT idOf B0 _

theorem mbStartRecvC_genWFit [BitCodec Pt] [Inhabited Pt]
    {n q : ℕ} (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) {Γ'}
    (hE : Expr OO_mb Γ' (MbHsT ℓ Pt)) (ctxE : Expr OO_mb Γ' (cGsTy (MbVpT ℓ Pt)))
    (pE : Expr OO_mb Γ' .bool) (tE : Expr OO_mb Γ' .nat) (γE : Expr OO_mb Γ' (.base .γ))
    (σE : Expr OO_mb Γ' (.base .sig)) (tnE : Expr OO_mb Γ' (.base .t)) (ρ : Env Γ')
    (vp : (MbVpT ℓ Pt).denote) (_hh : True) (_hex : True) (_ht_eq : tE.eval ρ = vp.2.2.2.2.2.2 + 1) :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 0
      (fun res => True ∧ ∀ x, res.1 = some (some x) →
        (∀ rs, locRS_mb x.2.2 = some rs → RSReach maxForwardJumps 0 rs ∧ rs.skippedKeys.length = 0) ∧ True)
      (((hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la :
        HooksC OO_mb IIM_mb _ _ (MbSsvT ℓ Pt) (MbRsvT ℓ Pt) (MbHsT ℓ Pt)).startRecv
        hE ctxE pE tE γE σE tnE).eval ρ) := by
  have hInitRs : ∀ (k : BV) (rs : RsT), locRS_mb (.inl ((fsAtomicB C ℓ encT idOf B0).initReceiver k)) = some rs →
      RSReach maxForwardJumps 0 rs ∧ rs.skippedKeys.length = 0 := fun k rs hrs => by
    injection hrs with hrs; subst hrs
    exact ⟨fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 k, fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 k⟩
  dsimp only [hooksFSMultiBucketAuthC, fsMultiBucketAuthStartRecvC]; rw [eval_bind_ret]
  refine allWFPathsB_caseOpt (fun _ => allWFPathsB_ite
    (fun _ => allWFPathsB_ite
      (fun _ => allWFPathsB_ret ⟨trivial, fun _ h => (opt_none_ne_some h).elim⟩)
      (fun _ => allWFPathsB_ret ⟨trivial, fun _ h => (opt_some_none_ne_some_some h).elim⟩))
    (fun _ => allWFPathsB_ite
      (fun _ => allWFPathsB_ite
        (fun _ => allWFPathsB_ret ⟨trivial, fun _ h => (opt_none_ne_some h).elim⟩)
        (fun _ => allWFPathsB_ite
          (fun _ => allWFPathsB_ret ⟨trivial, fun x hx => by
            dsimp_ev at hx; injection hx with hx; injection hx with hx; subst hx
            exact ⟨hInitRs _, trivial⟩⟩)
          (fun _ => allWFPathsB_ite
            (fun _ => by
              rw [eval_bind]
              exact (lookupMultiBucketFC_noQuery (q + 1) n _ _ _ _).bind (k₂ := some 0) fun _ _ =>
                allWFPathsB_ret ⟨trivial, fun x hx => by
                  dsimp_ev at hx; injection hx with hx; injection hx with hx; subst hx
                  exact ⟨fun _ hrs => (opt_none_ne_some hrs).elim, trivial⟩⟩)
            (fun _ => allWFPathsB_ite
              (fun _ => by
                rw [eval_bind]
                exact (lookupMultiBucketFC_noQuery (q + 1) n _ _ _ _).bind (k₂ := some 0) fun _ _ =>
                  allWFPathsB_ret ⟨trivial, fun x hx => by
                    dsimp_ev at hx; injection hx with hx; injection hx with hx; subst hx
                    exact ⟨hInitRs _, trivial⟩⟩)
              (fun _ => allWFPathsB_ret ⟨trivial, fun _ h => (opt_some_none_ne_some_some h).elim⟩)))))
      (fun _ => allWFPathsB_ret ⟨trivial, fun _ h => (opt_some_none_ne_some_some h).elim⟩)))
    (fun _ _ => allWFPathsB_ret ⟨trivial, fun x hx => by
      dsimp_ev at hx; injection hx with hx; injection hx with hx; subst hx
      refine ⟨fun rs hrs => ?_, trivial⟩
      dsimp only [locRS_mb, fig8CkaOpsShallow, ckaSchemeOps, ckaOps] at hrs
      split at hrs; swap; · cases hrs
      injection hrs with hrs_eq; subst hrs_eq; rename_i heq; split at heq <;> cases heq
      exact ⟨fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 _, fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 _⟩⟩)

theorem mbFsSendC_genWFit [BitCodec Pt] [Inhabited Pt]
    {n q : ℕ} (hPtFixed : PtFixed Pt) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    {m : ℕ} (hm : m < q) {Γ'} (hE : Expr OO_mb Γ' (MbHsT ℓ Pt))
    (ctxE : Expr OO_mb Γ' (cGsTy (MbVpT ℓ Pt))) (pE : Expr OO_mb Γ' .bool)
    (tE : Expr OO_mb Γ' .nat) (ssvE : Expr OO_mb Γ' (MbSsvT ℓ Pt))
    (hdrE : Expr OO_mb Γ' (CkaHdrT ℓ Pt)) (mE : Expr OO_mb Γ' (.base .msg))
    (pairE : Expr OO_mb Γ' (.opt (.prod (.base .msg) (.base .msg)))) (ρ : Env Γ') (_hh : True)
    (hss : ∀ ss, locSS_mb (ssvE.eval ρ) = some ss → ss.lastIndex ≤ m)
    (hhdr60 : (hdrE.eval ρ).1 < 2 ^ 60) :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 2
      (fun res => True ∧ ∀ ssv' ct, res.1 = some (ssv', ct) →
        (∀ ss', locSS_mb ssv' = some ss' → ss'.lastIndex ≤ m + 1) ∧ ct.1 < 2 ^ 60 ∧
        (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .tr ∧
        (BitCodec.encode (some (hdrE.eval ρ, ct))).length ≤ fig8AnsCap ℓ q n .ch)
      (((hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la :
        HooksC OO_mb IIM_mb _ _ (MbSsvT ℓ Pt) (MbRsvT ℓ Pt) (MbHsT ℓ Pt)).fsSend
        hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) := by
  dsimp only [hooksFSMultiBucketAuthC, fsMultiBucketAuthFsSendC]; rw [eval_bind_ret]
  refine allWFPathsB_caseSum (fun ss hss_inl => ?_) (fun sIdx _ => ?_)
  · refine allWFPathsB_ret ⟨trivial, fun ssv' ct hEq => ?_⟩
    dsimp_ev at hss_inl hEq; injection hEq with hEq; obtain ⟨hss', hct⟩ := Prod.mk.inj hEq
    have hss_le : ss.lastIndex ≤ m := hss ss (by rw [hss_inl])
    dsimp only [Ty.denote] at hss' hct hhdr60
    obtain ⟨hlast, hct60, htr, hch⟩ := fsAtomicB_send_wfit (q := q) (n := n) hPtFixed C encT idOf B0
      ss (hdrE.eval ρ) (mE.eval ρ) hhdr60 (le_m1_lt_two_pow_60 (by omega) hm hq32)
    rw [← hct]
    exact ⟨fun ss'' hss'' => by rw [← hss'] at hss''; injection hss'' with hss''; rw [← hss'', hlast]; omega,
      hct60, htr, hch⟩
  · rw [eval_bind]
    refine AllWFPathsB.bind (k₁ := some 1) (k₂ := some 1) (P := fun _ => True)
      (allWFPathsB_ite (fun _ => by
          rw [eval_bind]
          exact (multiFsQuery_cs _ _).bind (k₂ := some 0) fun _ _ =>
            allWFPathsB_caseOpt (fun _ => allWFPathsB_ret trivial) (fun _ _ => allWFPathsB_ret trivial))
        (fun _ => allWFPathsB_ret trivial))
      fun ⟨ok, h1⟩ _ => allWFPathsB_ite
        (fun _ => allWFPathsB_ret ⟨trivial, fun _ _ h => (opt_none_ne_some h).elim⟩)
        (fun _ => by
          rw [eval_bind]
          refine AllWFPathsB.bind (k₁ := some 1) (k₂ := some 0) (P := wfMultiFsSend ℓ)
            (allWFPathsB_caseOpt (fun _ => multiFsQuery_send false _ _)
              (fun _ _ => multiFsQuery_send true _ _))
            fun ctOpt hctOpt => allWFPathsB_caseOpt
              (fun _ => allWFPathsB_ret ⟨trivial, fun _ _ h => (opt_none_ne_some h).elim⟩)
              (fun ct hct_eq => allWFPathsB_ret ⟨trivial, fun ssv' ctOut hEq => ?_⟩)
          dsimp_ev at hct_eq hEq; obtain ⟨hidx60, hct_len⟩ := hctOpt ct hct_eq
          injection hEq with hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          have hc := encode_hdr_fsCt_le_fig8AnsCap (q := q) (n := n) hPtFixed hhdr60 hct_len
          exact ⟨fun _ h => (opt_none_ne_some h).elim, hidx60, hc.1, hc.2⟩)

theorem mbFsRecvC_genWFit [BitCodec Pt] [Inhabited Pt]
    {n q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hB0 : B0 ≤ (q + 1) * (maxForwardJumps + 1)) (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    {m : ℕ} (_hm : m < q) {Γ'} (hE : Expr OO_mb Γ' (MbHsT ℓ Pt))
    (ctxE : Expr OO_mb Γ' (cGsTy (MbVpT ℓ Pt))) (pE : Expr OO_mb Γ' .bool)
    (tE : Expr OO_mb Γ' .nat) (rsvE : Expr OO_mb Γ' (MbRsvT ℓ Pt))
    (hdrE : Expr OO_mb Γ' (CkaHdrT ℓ Pt)) (eE : Expr OO_mb Γ' (.base .ct))
    (recE : Expr OO_mb Γ' (.opt (.prod (.prod .bool (.prod .nat .nat))
      (.prod (.base .msg) (CkaHdrCtT ℓ Pt))))) (ρ : Env Γ') (_hh : True)
    (hrs : ∀ rs, locRS_mb (rsvE.eval ρ) = some rs → RSReach maxForwardJumps m rs)
    (_hhdr60 : (hdrE.eval ρ).1 < 2 ^ 60) (he60 : (eE.eval ρ).1 < 2 ^ 60)
    (hser_in : 9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec_len : ∀ r, recE.eval ρ = some r → (BitCodec.encode r.2.1).length ≤ sessQueryMaxF8 ℓ n) :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 2
      (fun res => True ∧ ∀ rsv' msgIdx pm, res.1 = some (some (rsv', msgIdx, pm)) →
        (∀ rs', locRS_mb rsv' = some rs' → RSReach maxForwardJumps (m + 1) rs') ∧
        (locRS_mb rsv' = none → locRS_mb (rsvE.eval ρ) = none) ∧
        skippedLen (locRS_mb rsv') ≤ skippedLen (locRS_mb (rsvE.eval ρ)) + maxForwardJumps ∧
        msgIdx < 2 ^ 60 ∧ (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
      (((hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la :
        HooksC OO_mb IIM_mb _ _ (MbSsvT ℓ Pt) (MbRsvT ℓ Pt) (MbHsT ℓ Pt)).fsRecv
        hE ctxE pE tE rsvE hdrE eE recE).eval ρ) := by
  dsimp only [hooksFSMultiBucketAuthC, fsMultiBucketAuthFsRecvC]; rw [eval_bind_ret]
  refine allWFPathsB_caseSum (fun rs hrs_inl => ?_) (fun sIdx hsIdx_inr => ?_)
  · dsimp_ev at hrs_inl
    refine allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret ⟨trivial, fun _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
      (fun ⟨rs', idxMsg⟩ hrec_some => ?_)
    dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps, fsClamp, Ty.denote] at hrec_some; dsimp_ev at hrec_some
    refine allWFPathsB_ret ⟨trivial, fun rsv' idx' pm' hOut => ?_⟩
    dsimp_ev at hOut; injection hOut with hOut; injection hOut with hOut
    rcases Prod.mk.inj hOut with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact fsRecv_local_post_wfit C encT idOf hq32 hB0 (by rw [hrs_inl] : locRS_mb (rsvE.eval ρ) = some rs)
      rfl (hrs rs (by rw [hrs_inl])) hser_in hrec_some
  · dsimp_ev at hsIdx_inr
    have hrsv_none : locRS_mb (rsvE.eval ρ) = none := by rw [hsIdx_inr]
    rw [eval_bind]
    refine AllWFPathsB.bind (k₁ := some 1) (k₂ := some 1) (P := fun _ => True)
      (allWFPathsB_caseOpt (fun _ => allWFPathsB_ite (fun _ => by
          rw [eval_bind]
          exact (multiFsQuery_cs _ _).bind (k₂ := some 0) fun _ _ =>
            allWFPathsB_caseOpt (fun _ => allWFPathsB_ret trivial) (fun _ _ => allWFPathsB_ret trivial))
        (fun _ => allWFPathsB_ret trivial)) (fun _ _ => allWFPathsB_ret trivial))
      fun ⟨ok, h1⟩ _ => allWFPathsB_ite
        (fun _ => allWFPathsB_ret ⟨trivial, fun _ _ _ h => (opt_none_ne_some h).elim⟩)
        (fun _ => by
          rw [eval_bind]
          refine AllWFPathsB.bind (k₁ := some 1) (k₂ := some 0)
            (P := fun resOpt : Option (Unit ⊕ ℕ × Option (MsgT ℓ)) =>
              ∀ msgIdx mo', resOpt = some (.inr (msgIdx, mo')) →
                msgIdx < 2 ^ 60 ∧ ∀ pm, mo' = some pm → (BitCodec.encode pm).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
            (allWFPathsB_caseOpt
              (fun _ => (multiFsQuery_recv true _ _).mono (fun _ hy msgIdx mo' hAcc => by
                have h1 := hy msgIdx mo' hAcc; dsimp_ev at h1; exact ⟨h1.1 he60, h1.2 hser_in⟩) le_rfl)
              (fun _ _ => (multiFsQuery_recv false _ _).mono (fun _ hy msgIdx mo' hAcc => by
                have h1 := hy msgIdx mo' hAcc; dsimp_ev at h1; exact ⟨h1.1 he60, h1.2 hser_in⟩) le_rfl))
            fun resOpt hresOpt => allWFPathsB_caseOpt
              (fun _ => allWFPathsB_ret ⟨trivial, fun _ _ _ h => (opt_none_ne_some h).elim⟩)
              (fun resSum hres_eq => allWFPathsB_caseSum
                (fun _ _ => allWFPathsB_ret ⟨trivial, fun _ _ _ h => (opt_some_none_ne_some_some h).elim⟩)
                (fun ⟨msgIdx, mo'⟩ hInr => ?_))
          dsimp_ev at hres_eq hInr
          obtain ⟨hidx60, hmo_len⟩ := hresOpt msgIdx mo' (hres_eq.trans (congrArg some hInr))
          refine allWFPathsB_ite
            (fun _ => allWFPathsB_ret ⟨trivial, fun _ _ _ h => (opt_none_ne_some h).elim⟩)
            (fun _ => allWFPathsB_ret ⟨trivial, fun rsv' idx' pm' hOut => ?_⟩)
          dsimp only [cRecMsg, Ty.denote] at hOut; dsimp_ev at hOut
          exact fsRecv_remote_post_wfit (locRS := locRS_mb) (rsv_none := .inr sIdx) mo' (recE.eval ρ) hrsv_none rfl hidx60
            (by cases mo' <;> cases h : recE.eval ρ <;> rw [h] at hOut <;> exact hOut) hmo_len hrec_len)

theorem mbRevealC_genWFit [BitCodec Pt] [Inhabited Pt]
    {w n qep q : ℕ} (hb : F8Bnd Pt ℓ w n qep q)
    (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) {m : ℕ} (hm : m < q) {Γ'}
    (hE : Expr OO_mb Γ' (MbHsT ℓ Pt)) (ctxE : Expr OO_mb Γ' (cGsTy (MbVpT ℓ Pt)))
    (pE : Expr OO_mb Γ' .bool) (vpE : Expr OO_mb Γ' (MbVpT ℓ Pt)) (ρ : Env Γ') (P : Party)
    (_hh : True) (hvp : GenVpWFit locSS_mb locRS_mb (fun _ => True) m (vpE.eval ρ)) :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 2
      (fun res => True ∧ ∀ ps, res.1 = some ps → sharedWF_f8 Pt ℓ w n q (.inr P) (some (ckaPsDec ps)))
      (((hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la :
        HooksC OO_mb IIM_mb _ _ (MbSsvT ℓ Pt) (MbRsvT ℓ Pt) (MbHsT ℓ Pt)).reveal
        hE ctxE pE vpE).eval ρ) := by
  obtain ⟨htc_vp, hvs_vp, hnone_vp, hvr_vp, hsk_vp, _⟩ := hvp
  have hq32 := hb.hq32
  dsimp only [hooksFSMultiBucketAuthC, fsMultiBucketAuthRevealC]; rw [eval_bind_ret]
  refine allWFPathsB_ite (fun _ => allWFPathsB_ret ⟨trivial, fun _ h => (opt_none_ne_some h).elim⟩) (fun _ => ?_)
  rw [eval_bind]
  refine AllWFPathsB.bind (k₁ := some 2) (k₂ := some 0)
    (P := fun p : Option (Option SsT) × _ =>
      ∀ ssReal, p.1 = some ssReal → ∀ ss, ssReal = some ss → ss.lastIndex < 2 ^ 60) ?_
    fun ⟨ssOptOpt, h1⟩ hssReal => ?_
  · refine allWFPathsB_caseOpt
      (fun _ => allWFPathsB_ret fun _ h _ hss => by injection h with h; subst h; exact (opt_none_ne_some hss).elim)
      (fun ssv hssv => ?_)
    dsimp only [vpVS] at hssv; dsimp_ev at hssv
    refine allWFPathsB_caseSum
      (fun ss hss_inl => allWFPathsB_ret fun _ h ss' hss' => by
        dsimp_ev at hss_inl h; injection h with h; rw [← h] at hss'; injection hss' with hss'; subst hss'
        have := hvs_vp ssv hssv ss (by rw [hss_inl]); have : (2 ^ 32 : ℕ) < 2 ^ 60 := (by decide); omega)
      (fun sIdx _ => by
        rw [eval_bind]
        exact ((multiFsQuery_cs _ _).bind (k₂ := some 0) fun csOpt hy => allWFPathsB_caseOpt
          (fun _ => allWFPathsB_ret fun _ h => (opt_none_ne_some h).elim)
          (fun ss hss_eq => allWFPathsB_ret fun _ h ss' hss' => by
            dsimp_ev at hss_eq h; injection h with h; rw [← h] at hss'; injection hss' with hss'; subst hss'
            exact hy ss hss_eq)).mono (k₁ := some 1) (k₂ := some 2) (fun _ hx => hx) (Nat.le_succ 1))
  refine allWFPathsB_caseOpt (fun _ => allWFPathsB_ret ⟨trivial, fun _ h => (opt_none_ne_some h).elim⟩)
    (fun ssReal hssReal_eq => ?_)
  dsimp_ev at hssReal_eq; have hss_bound := hssReal ssReal hssReal_eq
  dsimp only [GenVpT, vpTblTy, vpTy, MbSsvT, MbRsvT, Ty.denote] at htc_vp hvs_vp hnone_vp hvr_vp hsk_vp ssReal hss_bound
  rw [eval_bind]
  refine (allWFPathsQ_noQuery_true iim_fwdU (wfMultiFs Pt ℓ n) _ (by simp [rangeListBucketC, Comp.queries]) _).bind
    (k₂ := some 0) fun rng _ => allWFPathsB_ite
      (fun _ => allWFPathsB_ret ⟨trivial, fun _ h => (opt_none_ne_some h).elim⟩)
      (fun _ => allWFPathsB_ret ⟨trivial, fun ps hps => ?_⟩)
  dsimp only [realPartyE, vpMk, vpId, vpRoot, vpΓ, vpTcur, vpTcurNat, vpVR, unliftMultiBucketVRE,
    unliftMultiBucketEntryE, letE_eval, pair_eval] at hps; dsimp_ev at hps; injection hps with hps
  let f_unlift : ℕ → Option RsT := fun idx =>
    match (vpE.eval ρ).2.2.2.1 idx with | none => none | some (.inl rs) => some rs | some (.inr _) => none
  refine fsReveal_unlift_wfit (f_unlift := f_unlift) (rsExt := none) (rng := rng)
    hb hm 0 htc_vp (by rw [← hps]; rfl) (fun ss hss => hss_bound ss (by rwa [← hps] at hss))
    (by
      rw [← hps]; funext ep; dsimp only [ckaPsDec, f_unlift]
      refine fsReveal_foldr_eq (fun idx acc => ite_eq_function_update_inst ?_) ep
      cases (vpE.eval ρ).2.2.2.1 idx with | none => rfl | some s => cases s <;> rfl)
    hnone_vp hvr_vp hsk_vp (fun ep h => by dsimp only [f_unlift]; rw [h])
    (fun ep rsv h => Or.inl (by dsimp only [f_unlift]; rw [h]; cases rsv <;> rfl))
    (fun _ h => (opt_none_ne_some h).elim)

theorem hooksFSMultiBucketAuthC_genWFit [BitCodec Pt] [Inhabited Pt]
    {w n qep q : ℕ} (hb : F8Bnd Pt ℓ w n qep q)
    (hB0 : B0 ≤ (q + 1) * (maxForwardJumps + 1))
    (qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) :
    GenHooksCWFit (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := B0) (I' := IIM_mb) true (wfMultiFs Pt ℓ n) w n q
      locSS_mb locRS_mb (fun _ => True) (fun _ _ => True)
      (hooksFSMultiBucketAuthC (q + 1) B0 1 qep_c gMain tL par la) where
  hs_mono _ _ _ := trivial
  vpExtra_setVS _ := trivial
  vpExtra_setVR_same _ _ _ := trivial
  startSend_wf := mbStartSendC_genWFit qep_c gMain tL par la
  startRecv_wf := mbStartRecvC_genWFit qep_c gMain tL par la
  fsSend_wf hm := mbFsSendC_genWFit hb.ptFixed hb.hq32 qep_c gMain tL par la hm
  fsRecv_wf hm := mbFsRecvC_genWFit hb.hq32 hB0 qep_c gMain tL par la hm
  commit_wf _ _ _ _ _ _ hh hnew := allWFPathsB_ret ⟨hh, fun _ h => by injection h with h; exact h ▸ hnew⟩
  reveal_wf hm := mbRevealC_genWFit hb qep_c gMain tL par la hm

theorem initFSMultiBucketAuthEStateC_wfit [BitCodec Pt] [Inhabited Pt]
    (n q qep_c : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool) {Γ'}
    (bE : Expr OO_mb Γ' .bool) (ρ : Env Γ') :
    AllWFPathsQ (wfMultiFs Pt ℓ n) 0 (fun es => GenGsWFit locSS_mb locRS_mb (fun _ => True) n q q es.1)
      ((initFSMultiBucketAuthEStateC (q + 1) 1 qep_c gMain tL par bE :
        Comp OO_mb IIM_mb Γ' (esTy (MbVpT ℓ Pt) (MbHsT ℓ Pt))).eval ρ) := by
  unfold initFSMultiBucketAuthEStateC; rw [eval_bind_ret, eval_bind]
  refine (allWFPathsQ_sample_true iim_fwdU (wfMultiFs Pt ℓ n) _ _ _).bind (k₂ := some 0) fun _ _ => ?_
  rw [eval_bind]
  refine (allWFPathsQ_sample_true iim_fwdU (wfMultiFs Pt ℓ n) _ _ _).bind (k₂ := some 0) fun _ _ => ?_
  rw [eval_bind]
  refine (rootFSMultiBucketAuthC_noQuery (q + 1) 1 qep_c n tL par _ _ _ _ _ _).bind (k₂ := some 0)
    fun ⟨⟨σ, kVal, sid⟩, h1⟩ _ => allWFPathsB_ret ?_
  dsimp only [esMk, cGsInitE, cGsMk, mkPartiesE, vpMk, ite_eval, fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Ty.denote]; dsimp_ev
  refine genGsWFit_init_mkParties_gen _ _ _ _ _ _
    (fun ss hss => by
      dsimp only [locSS_mb] at hss; split at hss; swap; · cases hss
      injection hss with hss; subst hss; rename_i heq; split at heq <;> cases heq
      exact fsAtomicB_initSender_lastIndex C ℓ encT idOf B0 _)
    (fun rs hrs => by
      dsimp only [locRS_mb] at hrs; split at hrs; swap; · cases hrs
      injection hrs with hrs; subst hrs; rename_i heq; split at heq <;> cases heq
      exact ⟨fsAtomicB_initReceiver_rsReach C ℓ encT idOf B0 _, fsAtomicB_initReceiver_skippedKeys C ℓ encT idOf B0 _⟩)
    trivial trivial

attribute [local irreducible]
  vSendC deliverEC injectEC
  fsMultiBucketAuthStartSendC fsMultiBucketAuthStartRecvC
  fsMultiBucketAuthFsSendC fsMultiBucketAuthFsRecvC fsMultiBucketAuthRevealC
  initFSMultiBucketAuthEStateC

end MultiBucketFSAuthProg
end MultiSessionFSAuth

/-! ## 7. Per-Reduction `DslRedWFit`, Full `Fig8DslFitAt`, and `Fig8CongrW` Closers -/

section ExportedFig8WFit

theorem modeCfgEC_msg_choice {Pt : Type} [DecidableEq Pt] {ℓ B0 : ℕ}
    {Dh : DHFun BV Pt} {encPt : Pt → Bytes} {C : Crypto}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ₁ : List (Ty (CkaSig ℓ Pt))} {mo : Mode}
    (eE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ .nat)
    (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ .bool)
    (xE yE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ₁ (.base .msg)) (ρ₁ : Env Γ₁) :
    ((modeCfgEC _ mo).challMsgE eE bE xE yE).eval ρ₁ = xE.eval ρ₁ ∨
      ((modeCfgEC _ mo).challMsgE eE bE xE yE).eval ρ₁ = yE.eval ρ₁ := by
  dsimp only [modeCfgEC]; rw [ite_eval]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem eval_bind_ret_eq {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} {Γ' : List (Ty S')} {a b : Ty S'}
    (e : Expr O' Γ' a) (k : Comp O' I' (a :: Γ') b) (ρ : Env Γ') {v : a.denote}
    (he : e.eval ρ = v) :
    (Comp.bind (.ret e) k).eval ρ = k.eval (.cons v ρ) := by
  rw [eval_bind_ret, he]

private theorem eval_caseSum_inl {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} {Γ' : List (Ty S')} {a b c : Ty S'}
    (e : Expr O' Γ' (.sum a b)) (l : Comp O' I' (a :: Γ') c) (r : Comp O' I' (b :: Γ') c)
    (ρ : Env Γ') {x : a.denote} (he : e.eval ρ = .inl x) :
    (Comp.caseSum e l r).eval ρ = l.eval (.cons x ρ) := by
  change (match e.eval ρ with | .inl v => l.eval (.cons v ρ) | .inr v => r.eval (.cons v ρ)) = _
  rw [he]

private theorem eval_caseSum_inr {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} {Γ' : List (Ty S')} {a b c : Ty S'}
    (e : Expr O' Γ' (.sum a b)) (l : Comp O' I' (a :: Γ') c) (r : Comp O' I' (b :: Γ') c)
    (ρ : Env Γ') {y : b.denote} (he : e.eval ρ = .inr y) :
    (Comp.caseSum e l r).eval ρ = r.eval (.cons y ρ) := by
  change (match e.eval ρ with | .inl v => l.eval (.cons v ρ) | .inr v => r.eval (.cons v ρ)) = _
  rw [he]

/-- Shared bucket-auth 5-case handle step macro used by `redCKAAuth`, `redPRNGAuth` (main & forged),
and `redFSAuth`. -/
local macro "bucketAuth_dispatch " useQ:term ", " q:term ", " hb:term ", " hHk:term ", " qep_c:term ", "
    hk:term ", " hqIn:term ", " hInv:term ", " hInv0:term ", " tL:term ", " stT:term ", " proj:term : tactic =>
  `(tactic| (
    · rw [eval_caseSum_inl _ _ _ _ rfl, eval_caseSum_inl _ _ _ _ rfl,
          eval_caseSum_inl _ _ _ _ rfl, eval_caseSum_inl _ _ _ _ rfl, eval_bind_ret]
      refine gen_bucketAuth_tr_wfit $hb $hHk $qep_c $hk (stT := $stT) $proj ?_ ?_ ?_ ?_ ?_ ?_
      · exact $hInv
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact fun _ => ⟨_, _, _, _, rfl⟩
      · exact fun _ _ => ⟨rfl, rfl⟩
      · refine fun _ _ _ _ => ⟨rfl, fun h1 h2 h3 h4 h5 h6 => ?_⟩
        refine gen_epMgmt_record_wfit (fig8QIn_tr_msg_len $hqIn) $hInv h1 h2 h3 h4 h5 h6 ?_ ?_ ?_ ?_ <;> rfl
    · rw [eval_caseSum_inl _ _ _ _ rfl, eval_caseSum_inl _ _ _ _ rfl,
          eval_caseSum_inl _ _ _ _ rfl, eval_caseSum_inr _ _ _ _ rfl]
      exact allWFPathsB_ret ⟨sharedWF_f8_dflt _ _ _ _ _, $hInv0⟩
    · rw [eval_caseSum_inl _ _ _ _ rfl, eval_caseSum_inl _ _ _ _ rfl,
          eval_caseSum_inr _ _ _ _ rfl, eval_bind]
      apply allWFPathsG_bind (useQ := $useQ) (c₁ := 2) (c₂ := 0)
      · refine gen_deliverEC_wfit $hb $hHk ($q + 1) (bucketAuthCfgEC 1 $tL) $hk $hqIn _ _ _ ?_ trivial ?_
        · rfl
        · exact $hInv
      · rintro ⟨_, _⟩ ⟨hout, _, hes'⟩; exact allWFPathsB_ret ⟨hout, hes'⟩
    · rw [eval_caseSum_inl _ _ _ _ rfl, eval_caseSum_inr _ _ _ _ rfl, eval_bind]
      apply allWFPathsG_bind (useQ := $useQ) (c₁ := 2) (c₂ := 0)
      · refine gen_injectEC_wfit $hb $hHk ($q + 1) 3 $qep_c (bucketAuthCfgEC 1 $tL) $hk $hqIn _ _ _ ?_ trivial ?_
        · rfl
        · exact $hInv
      · rintro ⟨_, _⟩ ⟨hout, _, hes'⟩; exact allWFPathsB_ret ⟨hout, hes'⟩
    · rw [eval_caseSum_inr _ _ _ _ rfl]
      refine gen_bucketAuth_cr_wfit $hHk $hk _ (stT := $stT) $proj ?_ ?_ ?_ ?_ ?_
      · exact $hInv
      · exact ⟨rfl, rfl⟩
      · rfl
      · exact fun _ => ⟨rfl, rfl⟩
      · exact fun _ _ => ⟨rfl, _, _, rfl, rfl⟩))

section PerRedWFit
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ} (hb : F8Bnd Pt ℓ w n qep q)
  (Dh : DHFun BV Pt) (encPt : Pt → Bytes) (C : Crypto)
  (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (lam : Pt) (qep_c : ℕ)
include hb

local notation "B0q" => (q + 1) * (maxForwardJumps + 1)

theorem redFSPriv_dslRedWFit_gen (i : ℕ) (isCoin : Bool) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      (if isCoin then (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redFSPrivCoin i
       else (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redFSPriv i) := by
  cases isCoin <;> (
    dsimp only [fig8RedsInst]
    refine dslRedWFit_compileFsAtomic hb.hℓ C Dh encPt encT idOf lam _
      (fun k es => FsHsWFit (ℓ := ℓ) (Pt := Pt) q i (q - k) es.2.1 ∧
        GenGsWFit (id : Option SsT → _) (id : Option RsT → _) (VpExtraFS i) n q k es.1) ?_ ?_
    · dsimp only [redFSPrivUniProg, redFSPrivUniCoinProg]; rw [eval_bind]
      exact ((initFSEStateC_wfit (w := w) (B0 := B0q) n q i _ _).to_allWFPaths).bind
        (k₂ := none) fun _ ⟨hh, hes⟩ => allWFPathsB_ret (by dsimp_ev; rw [Nat.sub_self]; exact ⟨hh, hes⟩)
    · intro k hk t hqIn es ⟨hh, hInv⟩
      dsimp only [CostedReduction.impl, redFSPrivUniProg, redFSPrivUniCoinProg, implUniEC]
      exact (allWFPathsB_handlerImpl_inr _ _ (gen_implEC_wfit hb (hooksFSC_genWFit hb le_rfl i)
        (q + 1) 3 qep_c _ modeCfgEC_msg_choice _ hk hqIn hh hInv)).to_allWFPaths)

theorem localPrivProg_init_step {ιW : Type} {W : OracleSpec ιW} {I' : Iface (CkaSig ℓ Pt) (unifSpec + W)}
    {γvT svT hsT : Ty (CkaSig ℓ Pt)} {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0q) I' γvT svT (.base .ss) (.base .rs) hsT}
    (hHk : LocalHooksCWFit hk) (mo : Mode) (π : Policy) {k : ℕ} (hk_lt : k < q) {t : (Fig8G Pt ℓ).Domain}
    (hqIn : fig8QIn Pt ℓ w n t) {es : (esTy (VpTblT ℓ Pt γvT svT) hsT).denote}
    (hInv : GenGsWFit some some (fun _ => True) n q (k + 1) es.1) :
    AllWFPaths (fun _ _ => True) (fun p => sharedWF_f8 Pt ℓ w n q t ((CkaSmCd ℓ Pt).rdec t p.1) ∧
        GenGsWFit some some (fun _ => True) n q k p.2.1)
      ((implEC hk (q + 1) 3 qep_c maxForwardJumps (modeCfgEC _ mo) π (.var .zero) (.var (.succ .zero))).eval
        (.cons es (.cons ((CkaSmCd ℓ Pt).qenc t) .nil))) :=
  (gen_implEC_wfit hb (hHk.toGenHooksCWFit hb) (q + 1) 3 qep_c _ modeCfgEC_msg_choice π hk_lt hqIn trivial hInv).mono
    (k₁ := none) (k₂ := none) (fun _ ⟨h1, _, h2⟩ => ⟨h1, h2⟩) trivial

theorem fig8RedsInst_redCKAPriv_gen (tL : Option ℕ) (i : ℕ) (isU : Bool) :
    DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      (if isU then (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redCKAPrivU tL i
       else (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redCKAPriv tL i) := by
  cases isU <;> (
    dsimp only [fig8RedsInst]
    refine dslRedWFit_compileCkaAtomic hb.hℓ C Dh encPt encT idOf lam _
      (fun k es => GenGsWFit some some (fun _ => True) n q k es.1) ?_ ?_
    · dsimp only [redCKAPrivProg, redCKAPrivUProg]; rw [eval_bind]
      refine (AllWFPathsB.true_trivial _).bind (k₂ := none) fun _ _ => ?_; rw [eval_bind]
      exact (initCKAEStateC_wfit (B0 := B0q) n q ⟨false, tL, i⟩ _ _).bind
        (k₂ := none) fun _ hes => allWFPathsB_ret (by ewf hes)
    · intro k hk t hqIn es hInv; dsimp only [CostedReduction.impl, redCKAPrivProg, redCKAPrivUProg]
      refine allWFPathsB_handlerImpl_inr _ _ (localPrivProg_init_step hb Dh encPt C encT idOf lam qep_c ?_ _ _ hk hqIn hInv)
      first | exact hooksCKAC_localWFit 1 ⟨false, tL, i⟩ | exact hooksCKAUC_localWFit 1 ⟨false, tL, i⟩)

theorem fig8RedsInst_redPRNGPriv_dslRedWFit (tL : Option ℕ) (i : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redPRNGPriv tL i) := by
  dsimp only [fig8RedsInst]
  refine dslRedWFit_compilePrngAtomic hb.hℓ C Dh encPt encT idOf lam _
    (fun k es => GenGsWFit some some (fun _ => True) n q k es.1) ?_ ?_
  · dsimp only [redPRNGPrivProg]; rw [eval_bind]
    refine (AllWFPathsB.true_trivial _).bind (k₂ := none) fun _ _ => ?_; rw [eval_bind]
    exact (initPRNGEStateC_wfit (B0 := B0q) n q ⟨false, tL, i⟩ _ _).bind
      (k₂ := none) fun _ hes => allWFPathsB_ret (by ewf hes)
  · intro k hk t hqIn es hInv; dsimp only [CostedReduction.impl, redPRNGPrivProg]
    exact allWFPathsB_handlerImpl_inr _ _ (localPrivProg_init_step hb Dh encPt C encT idOf lam qep_c
      (hooksPRNGC_localWFit ⟨false, tL, i⟩) _ _ hk hqIn hInv)

theorem fig8RedsInst_redCKAAuth_dslRedWFit (tL : Option ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redCKAAuth tL) := by
  dsimp only [fig8RedsInst]
  refine dslRedWFit_compileCkaAtomic hb.hℓ C Dh encPt encT idOf lam _
    (fun k st => GenGsWFit some some (fun _ => True) n q k st.1.1) ?_ ?_
  · dsimp only [redCKAAuthBucketProg]; rw [eval_bind]
    exact (initCKAEStateC_wfit (B0 := B0q) n q ⟨true, tL, 0⟩ _ _).bind
      (k₂ := none) fun _ hes => allWFPathsB_ret (by ewf hes)
  · intro k hk t hqIn ⟨es0, winEp0⟩ hInv
    have hInv0 := GenGsWFit.mono (Nat.le_succ k) hInv
    have hHk := (hooksCKABucketC_localWFit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := B0q) 1 tL).toGenHooksCWFit hb
    dsimp only [CostedReduction.impl]; refine allWFPathsB_handlerImpl_inr _ _ ?_
    dsimp only [redCKAAuthBucketProg]
    rw [eval_bind_ret_eq (v := (es0, winEp0, (CkaSmCd ℓ Pt).qenc t)) _ _ _ rfl]
    rcases t with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _
    bucketAuth_dispatch false, q, hb, hHk, qep_c, hk, hqIn, hInv, hInv0, tL, ckaBucketEsTy, Prod.fst

theorem fig8RedsInst_redPRNGAuth_dslRedWFit (tL : Option ℕ) (t_hyb : ℕ) :
    DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redPRNGAuth tL t_hyb) := by
  dsimp only [fig8RedsInst]
  refine dslRedWFit_compilePrngAtomic hb.hℓ C Dh encPt encT idOf lam _
    (fun k st => GenGsWFit some some (fun _ => True) n q k st.1.1.1) ?_ ?_
  · dsimp only [redPRNGAuthBucketHybridProg]; rw [eval_bind]
    refine (AllWFPathsB.true_trivial _).bind (k₂ := none) fun _ _ => ?_; rw [eval_bind]
    exact (initPRNGBucketAuthEStateC_wfit (B0 := B0q) n q (q + 1) tL t_hyb _ _).bind
      (k₂ := none) fun _ hes => allWFPathsB_ret (by ewf hes)
  · intro k hk t hqIn ⟨⟨es0, winEp0⟩, fm⟩ hInv
    have hInv0 := GenGsWFit.mono (Nat.le_succ k) hInv
    dsimp only [CostedReduction.impl]; refine allWFPathsB_handlerImpl_inr _ _ ?_
    dsimp only [redPRNGAuthBucketHybridProg]
    rw [eval_bind_ret_eq (v := (es0, winEp0, fm, (PrngSmCd ℓ Pt).qenc t)) _ _ _ rfl]
    cases fm
    · have hHk := (hooksPRNGBucketAuthMainC_localWFit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (lam := lam) (B0 := B0q) (q + 1) 1 qep_c tL t_hyb).toGenHooksCWFit hb
      refine allWFPathsB_ite (fun h => Bool.noConfusion h) (fun _ => ?_)
      rcases t with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _
      bucketAuth_dispatch false, q, hb, hHk, qep_c, hk, hqIn, hInv, hInv0, tL, prngBucketAuthStage2RedEsTy, (fun s => s.1.1)
    · have hHk := (hooksPRNGBucketAuthForgedHdrC_localWFit (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (lam := lam) (B0 := B0q) (q + 1) 1 qep_c tL t_hyb).toGenHooksCWFit hb
      refine allWFPathsB_ite (fun _ => ?_) (fun h => Bool.noConfusion h)
      rcases t with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _
      bucketAuth_dispatch false, q, hb, hHk, qep_c, hk, hqIn, hInv, hInv0, tL, prngBucketAuthStage2RedEsTy, (fun s => s.1.1)

theorem fig8RedsInst_redFSAuth_dslRedWFit (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q
      ((fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q).redFSAuth stage la j tL t) := by
  let gMain := decide (j = 0)
  let par := decide (CryptoGames.Party.senderOf t == .A)
  let j_idx := (q + 1) * (t - CryptoGames.SM.Construction.healEpoch tL) + j
  let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0q)
      (FsMultiHdrIf ℓ Pt) (Fig8G Pt ℓ) (PrngSmCd ℓ Pt) .unit .unit .bool .bool :=
    redFSAuthMultiBucketProg (q + 1) B0q 1 qep_c maxForwardJumps gMain la tL par
  change DslRedWFit _ _ _ _ (compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j_idx qep_c (min (2 * q) (q + 2)) B0q R)
  have hHk := hooksFSMultiBucketAuthC_genWFit (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (idOf := idOf) (lam := lam) (B0 := B0q) hb le_rfl qep_c gMain tL par la
  refine dslRedWFit_compileFsMultiAtomic hb.hq32
    stage la j_idx qep_c (min (2 * q) (q + 2)) B0q R
    (fun k st => GenGsWFit locSS_mb locRS_mb (fun _ => True) n q k st.1.1) ?_ ?_
  · dsimp only [R, redFSAuthMultiBucketProg]; rw [eval_bind]
    exact (initFSMultiBucketAuthEStateC_wfit (B0 := B0q) n q qep_c gMain tL par _ _).bind
      (k₂ := some 0) fun _ hes => allWFPathsB_ret (by dsimp_ev; exact hes)
  · intro k hk tQ hqIn st hInv
    dsimp only [R, redFSAuthMultiBucketProg] at st hInv ⊢
    have hInv0 := GenGsWFit.mono (Nat.le_succ k) hInv
    rw [eval_bind_ret_eq (v := (st.1, st.2, (PrngSmCd ℓ Pt).qenc tQ)) _ _ _ rfl]
    rcases tQ with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _
    bucketAuth_dispatch true, q, hb, hHk, qep_c, hk, hqIn, hInv, hInv0, tL, fsMultiBucketRedEsTy, Prod.fst

end PerRedWFit

theorem dslRedWFit_ite {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)} {C : GameCodec S G}
    {WF_W WF_G Q_in q} {P : Prop} [Decidable P]
    {R₁ R₂ : CostedReduction O I G C .unit .unit .bool .bool}
    (h₁ : DslRedWFit WF_W WF_G Q_in q R₁) (h₂ : DslRedWFit WF_W WF_G Q_in q R₂) :
    DslRedWFit WF_W WF_G Q_in q (if P then R₁ else R₂) := by
  by_cases h : P <;> simp [h, h₁, h₂]

public section

/-- Semantic `DslRedWFit` across all 10 reductions of a `Fig8CostedReds` bundle at `fig8QIn Pt ℓ w n`. -/
structure Fig8DslFitAt {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {lam : Pt} (w n q : ℕ) (R : Fig8CostedReds Dh encPt C codec ℓ encT idOf lam) : Prop where
  challSim : DslRedWFit (sharedWF_f8 Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q R.challSim
  privRedB : ∀ i, DslRedWFit (sharedWF_f8 Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q (R.privRedB i)
  redCKAAuth : ∀ tL, DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q (R.redCKAAuth tL)
  redPRNGAuth : ∀ tL t, DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q (R.redPRNGAuth tL t)
  redFSAuth : ∀ stage la j tL t,
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q (R.redFSAuth stage la j tL t)
  redCKAPriv : ∀ tL i, DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q (R.redCKAPriv tL i)
  redCKAPrivU : ∀ tL i, DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q (R.redCKAPrivU tL i)
  redPRNGPriv : ∀ tL i, DslRedWFit (fun _ _ => True) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q (R.redPRNGPriv tL i)
  redFSPriv : ∀ i, DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q (R.redFSPriv i)
  redFSPrivCoin : ∀ i, DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q (R.redFSPrivCoin i)

/-- Every field of `dummyFig8CostedReds` satisfies `DslRedWFit` unconditionally. -/
theorem dummyFig8CostedReds_dslFitAt {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ w n q : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
    (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) :
    Fig8DslFitAt w n q (dummyFig8CostedReds Dh encPt C codec ℓ encT idOf lam) :=
  { challSim := dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
    privRedB := fun _ => dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
    redCKAAuth := fun _ => dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
    redPRNGAuth := fun _ _ => dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
    redFSAuth := fun _ _ _ _ _ => dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
    redCKAPriv := fun _ _ => dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
    redCKAPrivU := fun _ _ => dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
    redPRNGPriv := fun _ _ => dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
    redFSPriv := fun _ => dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _
    redFSPrivCoin := fun _ => dslRedWFit_dummyFig8SmRed ℓ w n q q C Dh encPt encT lam _ _ _ }

/-- Clamping preserves `Fig8DslFitAt`. -/
theorem clampFig8CostedReds_dslFitAt {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
    {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} (qep_c : ℕ)
    {base dummy : Fig8CostedReds Dh encPt C codec ℓ encT idOf lam}
    (hb : Fig8DslFitAt w n q base) (hd : Fig8DslFitAt w n q dummy) :
    Fig8DslFitAt w n q (clampFig8CostedReds qep_c base dummy) := by
  dsimp only [clampFig8CostedReds]
  exact
    { challSim := hb.challSim
      privRedB := fun i => dslRedWFit_ite (hb.privRedB i) (hd.privRedB i)
      redCKAAuth := fun tL => dslRedWFit_ite (hb.redCKAAuth tL) (hd.redCKAAuth tL)
      redPRNGAuth := fun tL t => dslRedWFit_ite (hb.redPRNGAuth tL t) (hd.redPRNGAuth tL t)
      redFSAuth := fun stage la j tL t =>
        dslRedWFit_ite (hb.redFSAuth stage la j tL t) (hd.redFSAuth stage la j tL t)
      redCKAPriv := fun tL i => dslRedWFit_ite (hb.redCKAPriv tL i) (hd.redCKAPriv tL i)
      redCKAPrivU := fun tL i => dslRedWFit_ite (hb.redCKAPrivU tL i) (hd.redCKAPrivU tL i)
      redPRNGPriv := fun tL i => dslRedWFit_ite (hb.redPRNGPriv tL i) (hd.redPRNGPriv tL i)
      redFSPriv := fun i => dslRedWFit_ite (hb.redFSPriv i) (hd.redFSPriv i)
      redFSPrivCoin := fun i => dslRedWFit_ite (hb.redFSPrivCoin i) (hd.redFSPrivCoin i) }

/-- Semantic `Fig8DslFitAt` across all 10 reductions of `fig8RedsInst` (at any epoch cap `qep_c`). -/
theorem fig8RedsInst_dslFitAt {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ} (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (C : Crypto)
    (codec : SignalMessageProtoCodec) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (qep_c : ℕ) :
    Fig8DslFitAt w n q (fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep_c q) :=
  let hb : F8Bnd Pt ℓ w n qep q := ⟨hPtFixed, hWin, hℓ, hq32, hW⟩
  { challSim := fig8RedsInst_challSim_dslRedWFit hPtFixed hWin hℓ hW Dh encPt C codec encT idOf lam qep_c
    privRedB := fig8RedsInst_privRedB_dslRedWFit hPtFixed hWin hℓ hW Dh encPt C codec encT idOf lam qep_c
    redCKAAuth := fig8RedsInst_redCKAAuth_dslRedWFit hb Dh encPt C codec encT idOf lam qep_c
    redPRNGAuth := fig8RedsInst_redPRNGAuth_dslRedWFit hb Dh encPt C codec encT idOf lam qep_c
    redFSAuth := fig8RedsInst_redFSAuth_dslRedWFit hb Dh encPt C codec encT idOf lam qep_c
    redCKAPriv := fun tL i => fig8RedsInst_redCKAPriv_gen hb Dh encPt C codec encT idOf lam qep_c tL i false
    redCKAPrivU := fun tL i => fig8RedsInst_redCKAPriv_gen hb Dh encPt C codec encT idOf lam qep_c tL i true
    redPRNGPriv := fig8RedsInst_redPRNGPriv_dslRedWFit hb Dh encPt C codec encT idOf lam qep_c
    redFSPriv := fun i => redFSPriv_dslRedWFit_gen hb Dh encPt C codec encT idOf lam qep_c i false
    redFSPrivCoin := fun i => redFSPriv_dslRedWFit_gen hb Dh encPt C codec encT idOf lam qep_c i true }

/-- All 10 `Fig8` reductions of `(v1SessionRedsHaltedClamped ... lam qep q).fig8` satisfy `DslRedWFit`. -/
theorem v1SessionRedsHaltedClamped_fig8_dslFitAt {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ w n qep q : ℕ} (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8DslFitAt w n q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8 := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily; split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact fig8RedsInst_dslFitAt hPtFixed hWin hℓ hq32 hW Dh encPt C protoSignalCodec encT (idsOf idA idB) lam (qep + 1)
  · rw [v1SessionRedsHaltedRaw_eq]; dsimp only [clampSessionCostedReductions]
    exact clampFig8CostedReds_dslFitAt _
      (fig8RedsInst_dslFitAt hPtFixed hWin hℓ hq32 hW Dh encPt C protoSignalCodec encT (idsOf idA idB) lam _)
      (dummyFig8CostedReds_dslFitAt ℓ w n q Dh encPt C protoSignalCodec encT (idsOf idA idB) lam)

/-- Pure-DSL `Fig8CongrW` on `(dslMaps q R).fig8`. -/
theorem fig8_dslCongrW_clamped {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hWin : RAMWordWindow w)
    (wf : Crypto → ℕ → ℕ → WFits Pt ℓ)
    (hwf : ∀ C qep q, (wf C qep q).f8 = sharedWF_f8 Pt ℓ w n q ∧ (wf C qep q).fs = sharedWF_fs Pt ℓ w n q)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    Fig8CongrW (wf C qep q) (sessionClassesAbs Pt ℓ w n q) (qep + 1) q (dslMaps q R).fig8 := by
  intro R; obtain ⟨hf8, hfs⟩ := hwf C qep q
  have hFit := v1SessionRedsHaltedClamped_fig8_dslFitAt hPtFixed hWin hℓ hq32 hW C K idA idB Dh encPt encT decT 0
  have hQB := sessionClassesAbs_f8_isQueryBoundP (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (q := q)
  have hAG := sessionClassesAbs_f8_allGameQueries (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (q := q)
  have hDsl := fun {ιW : Type} {W : OracleSpec ιW} {I : Iface (ReductionDsl.atomicSig ℓ Pt) (unifSpec + W)}
      (hU : ∀ m, I.fwdU m = liftM ((unifSpec + W).query (.inl m)))
      {WF_W : ∀ t : W.Domain, W.Range t → Prop}
      {red : CostedReduction (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT 0) (withAtomicSmp I)
        (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
      (hR : DslRedWFit WF_W (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q red)
      {X X' : Fig8Adv Pt ℓ} (hX' : (sessionClassesAbs Pt ℓ w n q).f8 X')
      (hXX' : Computational.Proofs.WordRAM.Session.MapsCongr.AdvEqW (sharedWF_f8 Pt ℓ w n q) X X') =>
    dsl_congrW (I := withAtomicSmp I) hU hR (hQB X' hX') (hAG X' hX') hXX'
  exact
    { challSim := fun {_ X'} hX' hXX' => by rw [hf8] at hXX' ⊢; exact hDsl (fig8Sm_fwdU ℓ Pt) hFit.challSim hX' hXX'
      privRedB := fun i _ {_ X'} hX' hXX' => by rw [hf8] at hXX' ⊢; exact hDsl (fig8Sm_fwdU ℓ Pt) (hFit.privRedB i) hX' hXX'
      redCKAAuth := fun tL _ {_ X'} hX' hXX' => advEqW_true_iff.mp <| by rw [hf8] at hXX'; exact hDsl (ckaTarget_fwdU ℓ Pt) (hFit.redCKAAuth tL) hX' hXX'
      redPRNGAuth := fun tL _ t _ {_ X'} hX' hXX' => advEqW_true_iff.mp <| by rw [hf8] at hXX'; exact hDsl (prngTarget_fwdU ℓ Pt) (hFit.redPRNGAuth tL t) hX' hXX'
      redFSAuth := fun tL _ t _ j _ stage la {_ X'} hX' hXX' => by rw [hf8] at hXX'; rw [hfs]; exact hDsl (fsaeadHeader_fwdU ℓ Pt) (hFit.redFSAuth stage la j tL t) hX' hXX'
      redCKAPriv := fun i _ tL _ {_ X'} hX' hXX' => advEqW_true_iff.mp <| by rw [hf8] at hXX'; exact hDsl (ckaTarget_fwdU ℓ Pt) (hFit.redCKAPriv tL i) hX' hXX'
      redCKAPrivU := fun i _ tL _ {_ X'} hX' hXX' => advEqW_true_iff.mp <| by rw [hf8] at hXX'; exact hDsl (ckaTarget_fwdU ℓ Pt) (hFit.redCKAPrivU tL i) hX' hXX'
      redPRNGPriv := fun i _ tL _ {_ X'} hX' hXX' => advEqW_true_iff.mp <| by rw [hf8] at hXX'; exact hDsl (prngTarget_fwdU ℓ Pt) (hFit.redPRNGPriv tL i) hX' hXX'
      redFSPriv := fun i _ {_ X'} hX' hXX' => by rw [hf8] at hXX'; rw [hfs]; exact hDsl (fsaeadHeader_fwdU ℓ Pt) (hFit.redFSPriv i) hX' hXX'
      redFSPrivCoin := fun i _ {_ X'} hX' hXX' => by rw [hf8] at hXX'; rw [hfs]; exact hDsl (fsaeadHeader_fwdU ℓ Pt) (hFit.redFSPrivCoin i) hX' hXX' }

end

end ExportedFig8WFit

end Computational.Proofs.WordRAM.Session.Fig8WFitProofs
