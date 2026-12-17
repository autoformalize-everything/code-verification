/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedPRNG  -- proof-setup: allow-public-import RedPRNG hooks and redPRNGPrivProg appear in exported SessOK signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK  -- proof-setup: allow-public-import adaptQVal and adaptRVal appear in exported coreHandle and adaptR signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers  -- proof-setup: allow-public-import EsInv, CPS, CSMR, and vrCostSum appear in exported PRNG signatures
public import Computational.Proofs.WordRAM.Session.Fig8RegimeQueryCerts  -- proof-setup: allow-public-import prngReI and prngCertAns_gsuppFiniteAll appear in prngReAns/prngSiteD
public import Computational.Proofs.WordRAM.Session.Fig8RegimeSimCommon  -- proof-setup: allow-public-import Shared Fig8 caps, invariants, and bridges appear in exported PRNG aliases
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8SimPkg and Fig8ROutBound appear in exported package and bridge signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka  -- proof-setup: allow-public-import prngCertAns appears in exported Fig8SimPkg and SessOK signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.Notation
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps
import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# Unified PRNG Figure-8 Regime Simulation Certificates (`Session/Fig8RegimeSimPrng`)

**Not trusted.** Instantiates `Fig8RegimeSimCommon` (`mkFig8ActiveSimPkg`, `mkFig8ClampedSimPkg`,
`bucketDispatch_sessOK`, `bucketTransmitArm_sessOK`, `bucketCorrArm_sessOK`),
`Fig8CkaEngineHandlers`, `Fig8PrngHooksSOK`, and `AutoSessFig8FsDynFsOps` at
`Bmax = prngBmax q = (q + 1) * (maxForwardJumps + 1)` across all `64 ≤ w ≤ 192` to close
leaves `#45` (`redPRNGAuth`) and `#46` (`redPRNGPriv`).
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaSMQ ckaSMR)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (PRNGTag prngIface)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (admissibleLastLeakGuesses pGet)
open CryptoGames.SM.Engine (HooksC Policy cAuthOKE cGsB cGsSt cGsTy cGsWin cRecTy challEC corrEC
  deliverEC esAbort esG esH implEC injectEC modeCfgEC optNatLit privOutC transmitEC vpTcurNat)
open CryptoGames.SM.Construction (Mode bucketAuthCfgEC healEpoch hooksPRNGC initPRNGEStateC
  prngCommitC prngEsTy prngFsRecvC prngFsSendC prngHsTy prngRevealC prngStartRecvC prngStartSendC
  prngVpTy redPRNGPrivProg)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr IdKey Sig Ty atomicFig8Ops atomicSessionOps
  fig8SmCodec fsRecvStT fsSendStT lctT prngTargetIface)
open scoped Computational.Proofs.ReductionDsl.Notation
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (hooksPRNGBucketAuthForgedHdrC hooksPRNGBucketAuthMainC initPRNGBucketAuthEStateC
   isHonestHdrPRNGBucketE prngBucketAuthCommitC prngBucketAuthEsTy
   prngBucketAuthForgedHdrRevealC prngBucketAuthFsRecvC prngBucketAuthFsSendC
   prngBucketAuthHsTy prngBucketAuthMainStartRecvC prngBucketAuthRevealC
   prngBucketAuthStage2RedEsTy prngBucketAuthStartRecvC prngBucketAuthStartSendC
   redPRNGAuthBucketHybridProg)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb fsAtomicB)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (fSortCKA fig8CkaOpsShallow fig8RedsInst
  fig8SplitIn fig8SrcRT prngPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps (fsRecvExpr_fits_of_head
  fsSendExpr_fits_of_head)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (redOps_compilePrngAtomic sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal adaptRVal)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (CPS CRR CSMQ CSMR CVP CommitSpec
  EsInv FsRecvSpec FsSendSpec ImplOutP InvMono RevealSpec StartRecvSpec StartSendSpec VpInv
  challEC_sessOK corrEC_sessOK cpaMB_and₀ cpaMB_bind₀ cpaMB_caseOpt₀ cpaMB_iteE_u₀ cpaMB_ite_u₀
  cpaMB_let₀ cpaMB_noOp₀ cpaMB_not₀ cpaMB_pair₀ cpaMB_ret₀ deliverEC_hsMid_sessOK exposeGoalP
  implEC_sessOK injectEC_hsMid_sessOK modeCfgEC_challMsgE_sessOK modeCfgEC_challOKE_sessOK
  modeCfgEC_injectFullE_sessOK sessOK_le₀ transmitEC_sessOK validGuessE_optNatLit_sessOK vrCostSum
  vrCostSum_zero_none vrCostSum_zero_tset0)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (CGs CHdrCt CM CgsInv EngineFits
  Fig8CkaSig cAuthOKE_sessOK cpaC cpaE exprFitsW_pGet_eval fits_small_of_hw64 mkCkaBundle
  privOutC_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReC_compilePureAuxComp_sample
  liftReE_fst liftReE_snd liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (optPtBitsLe)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch)
open Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK (initPRNGBucketAuthEStateC_sessOK
  initPRNGEStateC_sessOK isHonestHdrPRNGBucketE_sessOK liftReC_eq_kitLiftC liftReE_eq_kitLiftE
  pbaRootBudget pbaStartRecvBranchBudget prngBucketAuthCommitC_sessOK
  prngBucketAuthForgedHdrRevealC_sessOK prngBucketAuthFsRecvC_sessOK prngBucketAuthFsSendC_sessOK
  prngBucketAuthMainStartRecvC_sessOK prngBucketAuthRevealC_sessOK prngBucketAuthStartRecvC_sessOK
  prngBucketAuthStartSendC_sessOK prngCommitC_sessOK prngFsRecvC_sessOK prngFsSendC_sessOK
  prngRevealC_sessOK prngStartRecvC_sessOK prngStartSendC_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8XF fig8XI fig8XS prngQC)
open Computational.Proofs.WordRAM.Session.Fig8RegimeQueryCerts (prngCertAns_gsuppFiniteAll
  prngChalXQBound prngQueryMacro_sessOK_prngQC_opCap prngReI prngSampMacro_sessOK_prngQC_opCap
  toTargetPRNGTag)
open Computational.Proofs.WordRAM.Session.Fig8RegimeSimCommon (BktDlT BktS1T BktS2T BktS3T BktTrT
  BucketDispatchArms adaptQVal_qenc_bounds bucketCorrArm_sessOK bucketDispatch_sessOK
  bucketTransmitArm_sessOK bytesEq_msg_le_of_primQB bytesEq_ser_le_of_primQB
  ckaNonFsOps_ok_of_primQB engineFits_of_ramWidthOK fig8Bmax fig8Bmax_eq fig8CtOK fig8FsRecvPost
  fig8FsRecvPost_to fig8FsRecvPre fig8FsRecvPre_of fig8FsSendPost fig8FsSendPost_to fig8FsSendPre
  fig8FsSendPre_of fig8HandleOutOK fig8HandleOutOK_of_lt fig8MCap fig8MOutCap fig8MsgOK fig8PsOK
  fig8RawCap fig8RawCap_eq fig8RrMsgOK fig8RrMsgOK_split fig8RsvCost fig8RsvOK fig8SsvOK fig8WLen
  fig8_adaptR_match_and_outBound fits_fig8Bmax_head fits_fig8_io_bundle mkFig8ActiveSimPkg
  mkFig8ClampedSimPkg pureOp_lit_bounds_of_primQB q_le_fig8Bmax)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (prngCertAns)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (fig8SplitIn_sessOK_sessDynKit)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (PrimQueryBnd ckaInitBExpr_ok
  fsInitRecvExpr_ok fsInitSendExpr_ok fsRecv_n_slope_exact)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primAnsOk_prng_opCap
  primQueryBnd_of_sessDynKit_opCap primQueryBnd_prng_opCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap sessOpAnsCap)

namespace Computational.Proofs.WordRAM.Session.Fig8RegimeSimPrng

local macro "PrngTyApp" fn:ident ℓ:ident Pt:ident : term =>
  `(@$fn (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) $Pt) (BitVec 256) $Pt $Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain $ℓ) (ℕ × LibsignalCiphertextWithSalt32))

/-! ## §0. Public Caps, State Invariants, & Re-Exports -/

public section

export Computational.Proofs.WordRAM.Session.Fig8RegimeSimCommon
  (sessOK_withValFitsW fig8QinOf_valFitsW healEpoch_le_of_admissible opt_tL_le_of_admissible)

abbrev prngBmax := fig8Bmax
abbrev prngRawCap := fig8RawCap
abbrev prngMCap := fig8MCap
abbrev prngWLen := fig8WLen
abbrev prngMOutCap := fig8MOutCap
abbrev prngRsvCost {ℓ : ℕ} {Pt : Type} := @fig8RsvCost ℓ Pt
abbrev prngSsvOK {ℓ : ℕ} {Pt : Type} := @fig8SsvOK ℓ Pt
abbrev prngRsvOK {ℓ : ℕ} {Pt : Type} := @fig8RsvOK ℓ Pt
abbrev prngRrMsgOK {Pt : Type} := @fig8RrMsgOK Pt
abbrev prngCtOK {ℓ : ℕ} {Pt : Type} := @fig8CtOK ℓ Pt
abbrev prngPsOK {ℓ : ℕ} {Pt : Type} := @fig8PsOK ℓ Pt
abbrev prngHandleOutOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] := @fig8HandleOutOK ℓ Pt _

theorem prngBmax_eq (q : ℕ) : prngBmax q = (q + 1) * 25001 := fig8Bmax_eq q
theorem q_le_prngBmax (q : ℕ) : q ≤ prngBmax q := q_le_fig8Bmax q

theorem fits_prngBmax_head {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (prngBmax q + 2 * maxForwardJumps + 100) :=
  fits_fig8Bmax_head hWin hW

theorem prng_adaptR_match_and_outBound {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8G Pt ℓ).Domain) (r : CSMR ℓ Pt)
    (hOut : prngHandleOutOK q n r) (hVal : ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) r) :
    Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) :=
  fig8_adaptR_match_and_outBound hw192 hPt t r hOut hVal

abbrev prngReAns {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)) :=
  prngCertAns (ℓ := ℓ) C K Dh encPt encT decT lam

@[expose] noncomputable def prngSiteD {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)) :=
  (sessDynKit hWin.1 hWin.2 RAMMacros.none
    (prngCertAns_gsuppFiniteAll hLawfulPt
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin)))
    (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))).W

theorem fig8SplitIn_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) {P : Env [.unit] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam))
      (fun _ y => y = ((), (idOf .A, idOf .B))) 560000 := by
  rw [liftReE_eq_kitLiftE]
  exact (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
    hWin.1 hWin.2 RAMMacros.none idOf (prngCertAns_gsuppFiniteAll hLawfulPt _)
    (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))).conseq
    (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl

noncomputable abbrev prngMB (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :=
  prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))

noncomputable abbrev PrngShallowIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

abbrev PrngHsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := PrngTyApp prngHsTy ℓ Pt
abbrev PrngEsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := PrngTyApp prngEsTy ℓ Pt
abbrev PrngVpTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := PrngTyApp prngVpTy ℓ Pt
abbrev PrngSMQ (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := PrngTyApp ckaSMQ ℓ Pt
abbrev PrngSMR (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := PrngTyApp ckaSMR ℓ Pt

noncomputable abbrev PrngCostedRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (PrngShallowIface ℓ Pt)
    (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (PrngTyApp CryptoGames.PRFPRNG.prngSMCodec ℓ Pt) .unit .unit .bool .bool

@[expose] def prngHsOK {ℓ : ℕ} {Pt : Type} (_k : ℕ)
    (_h : (mapTy (fSortCKA ℓ Pt) (PrngHsTy ℓ Pt)).denote) : Prop := True

end

/-! ## §1. Compact Primitive Certs, Shared Invariants, & Direct Hook Callbacks -/

private def prngFsSendBudget (ℓ : ℕ) : ℕ := 130000 * ℓ + 350000000
private def prngFsRecvBudget (ℓ n : ℕ) : ℕ := 500 * n + 80000 * ℓ + 200000000000

private abbrev PbaHsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := PrngTyApp prngBucketAuthHsTy ℓ Pt
private abbrev PbaEsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := PrngTyApp prngBucketAuthEsTy ℓ Pt
private abbrev PrngHdrTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := PrngTyApp ckaHdrTy ℓ Pt
private abbrev PrngHdrCtTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) := PrngTyApp ckaHdrCtTy ℓ Pt
private abbrev PbaStage2EsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  PrngTyApp prngBucketAuthStage2RedEsTy ℓ Pt
private abbrev PbaOutTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  .prod (PrngSMR ℓ Pt) (PbaStage2EsTy ℓ Pt)
private abbrev PbaRestT (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  .prod (.opt .nat) (.prod .bool (PrngSMQ ℓ Pt))

private def pbaHsOK {ℓ : ℕ} {Pt : Type} (k : ℕ)
    (h : (mapTy (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote) : Prop :=
  ∀ j, (h.2.1 j).length ≤ k + 1

private abbrev prngVpInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (m : ℕ) :=
  VpInv (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss)
    (rsvT := .base .rs) (fun _ _ => True) (fun _ _ => True) fig8SsvOK fig8RsvOK fig8RsvCost
    0 maxForwardJumps 512 m

private abbrev prngCgsInv (ℓ qep' q : ℕ) (Pt : Type) [BitCodec Pt] (m1 m2 : ℕ) :=
  CgsInv (ℓ := ℓ) (Pt := Pt) (prngVpInv ℓ Pt m1) qep' m2 (fig8RawCap ℓ) (fig8MCap ℓ) 512 (fig8Bmax q)

private abbrev prngEsInv (ℓ qep' q : ℕ) (Pt : Type) [BitCodec Pt] (m : ℕ) :=
  EsInv (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss)
    (rsvT := .base .rs) (hsT := PrngHsTy ℓ Pt) (fun _ _ => True) (fun _ _ => True) fig8SsvOK
    fig8RsvOK fig8RsvCost prngHsOK 0 maxForwardJumps qep' m (fig8RawCap ℓ) (fig8MCap ℓ) 512 (fig8Bmax q)

private abbrev pbaEsInv (ℓ qep' q : ℕ) (Pt : Type) [BitCodec Pt] (m : ℕ) :=
  EsInv (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss)
    (rsvT := .base .rs) (hsT := PbaHsTy ℓ Pt) (fun _ _ => True) (fun _ _ => True) fig8SsvOK
    fig8RsvOK fig8RsvCost pbaHsOK 0 maxForwardJumps qep' m (fig8RawCap ℓ) (fig8MCap ℓ) 512 (fig8Bmax q)

private theorem prngInvMono {ℓ : ℕ} {Pt : Type} :
    InvMono (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .opt (.base .sig))
      (ssvT := .base .ss) (rsvT := .base .rs) (hsT := PrngHsTy ℓ Pt)
      (fun _ _ => True) (fun _ _ => True) fig8SsvOK fig8RsvOK prngHsOK where
  γ_mono _ _ _ := trivial; sv_mono _ _ _ := trivial; hs_mono _ _ _ := trivial
  ssv_mono hk _ h := h.trans hk; rsv_mono hk _ h := h.trans (Nat.mul_le_mul_right _ hk)

private theorem pbaInvMono {ℓ : ℕ} {Pt : Type} :
    InvMono (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .opt (.base .sig))
      (ssvT := .base .ss) (rsvT := .base .rs) (hsT := PbaHsTy ℓ Pt)
      (fun _ _ => True) (fun _ _ => True) fig8SsvOK fig8RsvOK pbaHsOK where
  γ_mono _ _ _ := trivial; sv_mono _ _ _ := trivial
  ssv_mono hk _ h := h.trans hk; rsv_mono hk _ h := h.trans (Nat.mul_le_mul_right _ hk)
  hs_mono hk _ h j := (h j).trans (Nat.add_le_add_right hk 1)

private theorem psOK_of_vpInv {ℓ q k : ℕ} {Pt : Type} [BitCodec Pt] (hk : k ≤ q)
    {vp : CVP ℓ Pt (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)}
    (hvp : prngVpInv ℓ Pt k vp) {σ : BitVec 256} :
    fig8PsOK q (vp.1, σ, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2.1, vp.2.2.2.2.2.1, vp.2.2.2.2.2.2) := by
  obtain ⟨htc, _, hvrNone, _, _, _, _, hvrSum⟩ := hvp
  refine ⟨htc.trans hk, hvrNone, ?_⟩
  have h1 : k * maxForwardJumps ≤ (q + 2) * 50000 := by dsimp only [maxForwardJumps]; nlinarith
  dsimp only; omega

private theorem initCgsInv_of_or {ℓ qep' q : ℕ} {Pt : Type} [BitCodec Pt]
    {g : CGs ℓ Pt (CVP ℓ Pt (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs))}
    (hor :
      (∃ b γA γB,
        g = (((CryptoGames.SM.partyEnc .A, none, none, (fun _ => none), γA, none, 0),
              (CryptoGames.SM.partyEnc .B, none, none, (fun _ => none), γB, none, 0)),
             b, false, (0, 0), (0, 0), none, [], [],
             ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], [])) ∨
      (∃ b γA γB σv, ∃ (_ : BitVec 256), ∃ ssB rsA,
        ssB.2 = 0 ∧ (rsA.2.1 = 0 ∧ rsA.2.2 = []) ∧
        g = (((CryptoGames.SM.partyEnc .A, σv, none, (fun j => if j = 0 then some rsA else none), γA, none, 0),
              (CryptoGames.SM.partyEnc .B, σv, some ssB, (fun _ => none), γB, none, 0)),
             b, false, (0, 0), (0, 0), none, [], [],
             ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []))) :
    prngCgsInv ℓ qep' q Pt 0 0 g := by
  rcases hor with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, ssB, rsA, hss0, hrs0, rfl⟩
  · refine ⟨⟨le_rfl, trivial, (fun _ _ => rfl), trivial, trivial, (fun _ h => by cases h),
      (fun _ _ _ h => by cases h), by rw [vrCostSum_zero_none]; exact Nat.zero_le _⟩,
      ⟨le_rfl, trivial, (fun _ _ => rfl), trivial, trivial, (fun _ h => by cases h),
        (fun _ _ _ h => by cases h), by rw [vrCostSum_zero_none]; exact Nat.zero_le _⟩,
      Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, (fun _ h => by cases h), le_rfl,
      (fun _ h => by cases h), le_rfl, (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩),
      le_rfl, (fun _ h => by cases h), le_rfl, (fun _ h => by cases h)⟩
  · refine ⟨⟨le_rfl, trivial, (fun j hj => by simp [Nat.ne_of_gt hj]), trivial, trivial,
      (fun _ h => by cases h), (fun j hj rs hrs => by
        have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; simp at hrs; subst hrs
        dsimp only [fig8RsvOK]; rw [hrs0.1]; exact Nat.zero_le _),
      by rw [vrCostSum_zero_tset0]; dsimp only [fig8RsvCost]; rw [hrs0.2]; exact Nat.zero_le _⟩,
      ⟨le_rfl, trivial, (fun _ _ => rfl), trivial, trivial,
        (fun ss hss => by injection hss with hss; subst hss; dsimp only [fig8SsvOK]; rw [hss0]),
        (fun _ _ _ h => by cases h), by rw [vrCostSum_zero_none]; exact Nat.zero_le _⟩,
      Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, (fun _ h => by cases h), le_rfl,
      (fun _ h => by cases h), le_rfl, (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩),
      le_rfl, (fun _ h => by cases h), le_rfl, (fun _ h => by cases h)⟩

private theorem prng_step_budget_le {ℓ n q k : ℕ} (hℓ : ℓ < 10 ^ 6) (hk : k ≤ q) :
    let stepCap := 500 * n + 200000 * ℓ + 2 ^ 38 * (q + 2)
    stepCap ≤ fig8XS ℓ n q ∧
    max (52000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ))
      (max (52000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ))
        (max (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 11000000 + prngFsRecvBudget ℓ n +
            (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000)))
          (max (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 11000000 + prngFsRecvBudget ℓ n) 0))) ≤
      stepCap ∧
    max (3250000 * (q + 1) + 55000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ))
      (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 3250000 * (q + 1) + 33250000 +
        prngFsRecvBudget ℓ n +
        (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000))) ≤
      stepCap := by
  have hkB : k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) ≤ q * 48000000 :=
    Nat.mul_le_mul hk (by omega)
  dsimp only [fig8XS, prngFsSendBudget, prngFsRecvBudget]; omega

private noncomputable def prngQB {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    PrimQueryBnd C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) :=
  primQueryBnd_prng_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) hWin.1 hWin.2
    (A := prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngCertAns_gsuppFiniteAll hLawfulPt _) (fun p => (hPt p).trans (by decide))

private theorem prngQB_eqs {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    let qb := prngQB (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT lam hPt
    (qb.qPtBase = 3089048 + w ∧ qb.qPtLam = 3089048 + w ∧ qb.qPtDh = 3189048 + w ∧
      qb.qExtractPrf = 3189048 + w ∧ qb.qRootExpand = 3114048 + w ∧ qb.qPtEq = 3239048 + w) ∧
    (qb.qPtEnc = 3164048 + w ∧ qb.qHmac1 = 3114048 + w ∧ qb.qDerive = 3144048 + w ∧
      qb.qAesEnc = 54812 * ℓ + 49234768 + w ∧ qb.qSigEncBase = 54036 * ℓ + 49314768 + w ∧
      qb.qSigEncSlope = 873 ∧ qb.qMacBase = 3164048 + w ∧ qb.qMacSlope = 873 ∧
      qb.qAesDecBase = 54036 * ℓ + 49234768 + w ∧ qb.qAesDecSlope = 873) := by
  dsimp only [prngQB, primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, rfl⟩⟩ <;> omega

private abbrev prngFsSendPre2 (ℓ w : ℕ) {Pt : Type} [BitCodec Pt]
    (x : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × CM ℓ Pt)
    (_ : IdentityKey × IdentityKey) : Prop := fig8FsSendPre ℓ w x

private abbrev prngFsSendPost2 (ℓ : ℕ) {Pt : Type}
    (x : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × CM ℓ Pt)
    (_ : IdentityKey × IdentityKey)
    (y : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  fig8FsSendPost ℓ x y

private theorem prngFsSendOp_ok {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ => prngFsSendPre2 ℓ w (envHd ρ) (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngMB ℓ Pt C Dh encPt encT idOf lam B0).opMacro .fsSend))
      (fun ρ y => prngFsSendPost2 ℓ (envHd ρ) (envHd (envTl ρ)) y) (prngFsSendBudget ℓ) := by
  have hw0 := pos_of_ramWordWindow hWin; have hw192 := hWin.2
  have hio := fits_fig8_io_bundle (qep := qep) hWin hℓ hW
  have heq := (prngQB_eqs (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT lam hPt).2
  exact (fsSendExpr_fits_of_head hWin.1 hWin.2 (fig8RawCap ℓ) (fig8MCap ℓ) (fig8MCap ℓ)
    (prngFsSendBudget ℓ)
    (primAnsOk_prng_opCap (ℓ := ℓ) (w := w) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0)
    (prngQB hWin hLawfulPt C K Dh encPt encT decT lam hPt) hio.2.2.1 (by
      rcases heq with ⟨hpt, hhmac, hder, haenc, hsbase, hsslope, _⟩
      rw [hpt, hhmac, hder, haenc, hsbase, hsslope, fig8RawCap_eq]
      have hmcap : fig8MCap ℓ ≤ 4 * ℓ + 116509 := by dsimp only [fig8MCap, sessSendMaxF8]; omega
      dsimp only [prngFsSendBudget]; omega)).conseq
    (fun ρ => by rcases envHd ρ with ⟨_, _, _, _⟩; exact id) (fun _ _ _ h => h) le_rfl

private theorem prngFsRecvOp_ok {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ => fig8FsRecvPre ℓ w n q (envHd ρ))
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).opMacro (.fsReceive (fig8Bmax q))))
      (fun ρ y => fig8FsRecvPost ℓ q (envHd ρ) y) (prngFsRecvBudget ℓ n) := by
  have hw192 := hWin.2; have hio := fits_fig8_io_bundle (qep := qep) hWin hℓ hW
  have heq := (prngQB_eqs (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT lam hPt).2
  exact (fsRecvExpr_fits_of_head hWin.1 hWin.2 hℓ (fig8Bmax q) (fig8Bmax q) (fig8WLen ℓ n)
    (prngFsRecvBudget ℓ n) (prngQB hWin hLawfulPt C K Dh encPt encT decT lam hPt)
    hio.2.1 hio.1 hio.2.2.2.1 (by
      rcases heq with ⟨hpt, hhmac, hder, _, _, _, hmacB, hmacS, hadecB, hadecS⟩
      rw [hpt, hhmac, hder, hmacB, hmacS, hadecB, hadecS]
      have hSlope := fsRecv_n_slope_exact (serB := fig8WLen ℓ n) (n := n + 18 * ℓ + 2 ^ 21)
        hWin.1 (by dsimp only [fig8WLen, sessQueryMaxF8]; omega)
      have hmaxPt : max 155000 (3164048 + w) = 3164048 + w := Nat.max_eq_right (by omega)
      rw [hmaxPt]; dsimp only [prngFsRecvBudget]; omega)).conseq
    (fun ρ => by rcases envHd ρ with ⟨_, _, _, _⟩; exact id) (fun _ _ _ h => h) le_rfl

private theorem prngSiteD_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    prngSiteD (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT lam =
      (sessDynKit hWin.1 hWin.2 RAMMacros.none
        (prngCertAns_gsuppFiniteAll (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hLawfulPt
          (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))).W := rfl

attribute [local irreducible] prngSiteD prngQB

private noncomputable abbrev prngMkBnd (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :=
  mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) (I := prngTargetIface ℓ Pt) (I₁ := PrngShallowIface ℓ Pt)
    (prngMB ℓ Pt C Dh encPt encT idOf lam B0).sampMacro
    (prngMB ℓ Pt C Dh encPt encT idOf lam B0).queryMacro

section PrngRegimeCore

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
  (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

include hWin hLawfulPt C K idOf Dh encPt encT decT lam

local notation "OO_q" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)
local notation "EnvP" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation "PSOK" =>
  SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
local notation "MB_p" => prngMkBnd ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)
local notation "peE" =>
  cpaE (W := PrngG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin) MB_p
local notation "peC" =>
  cpaC (W := PrngG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin) MB_p

local macro "callPHook " fn:ident : term =>
  `($fn (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt)
    (hw0 := pos_of_ramWordWindow hWin) (ckaInitA := (dhSchemeFb Dh).initA)
    (ckaInitB := (dhSchemeFb Dh).initB) (ckaSend := (dhSchemeFb Dh).send)
    (ckaReceive := (dhSchemeFb Dh).receive) (prngInit := (rootPRNG C.F encPt).init)
    (prngUp := (rootPRNG C.F encPt).up)
    (fsInitSender := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).initSender)
    (fsInitReceiver := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).initReceiver)
    (fsSend := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).send)
    (fsReceive := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).receive)
    (eqT := @BEq.beq _ instBEqOfDecidableEq) (eqI := @BEq.beq _ instBEqOfDecidableEq)
    (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
    (lamSrc := lam) (defaultE := default) (sampKR := $ᵗ (BitVec 256)) (sampKC := $ᵗ (BitVec 256))
    (sampCCoins := $ᵗ (BitVec 256)) (sampI := $ᵗ Pt) (sampK := $ᵗ (BitVec 256))
    (prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)))

local macro "callPEng " fn:ident : term =>
  `($fn (ℓ := ℓ) (w := w) (Pt := Pt) (W := PrngG Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fig8Bmax q)
    (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    (A := prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (Wd := prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
    (I₁ := PrngShallowIface ℓ Pt) (sMac := (MB_p).sampMacro) (qMac := (MB_p).queryMacro))

local macro "pHk " f:ident hsOK:term : term =>
  `($f (ℓ := ℓ) (w := w) (Pt := Pt) (W := PrngG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fig8Bmax q)
    (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    (A := prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (Wd := prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
    (I₁ := PrngShallowIface ℓ Pt) (sMac := (MB_p).sampMacro) (qMac := (MB_p).queryMacro)
    (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss) (rsvT := .base .rs)
    (γOK := fun _ _ => True) (svOK := fun _ _ => True) (ssvOK := fig8SsvOK) (rsvOK := fig8RsvOK)
    (rsvCost := fig8RsvCost) (hsOK := $hsOK) (rsvInit := 0) (rsvStep := maxForwardJumps))

private theorem prngSamp_ok (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (s : CKASamp)
    {P : Env [mapTy (fSortCKA ℓ Pt) ((PrngShallowIface ℓ Pt).smp.sDom s), .prod IdKey IdKey] → Prop} :
    PSOK P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      ((prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).sampMacro s))
      (fun _ _ => True) (match s with | .i => 154800 | _ => 6) := by
  rw [prngSiteD, liftReC_eq_kitLiftC]; have hw192 := hWin.2
  exact (prngSampMacro_sessOK_prngQC_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin.1 hWin.2 RAMMacros.none
    hLawfulPt hPt idOf (fig8Bmax q) ($ᵗ (BitVec 256)) (K_b := 512) (N_b := 0) le_rfl s).conseq
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (by cases s <;> dsimp only <;> omega)

private theorem prngQry_ok (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (g : PRNGTag)
    {P : Env [mapTy (fSortCKA ℓ Pt) ((PrngShallowIface ℓ Pt).dom g), .prod IdKey IdKey] → Prop} :
    PSOK P (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      ((prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).queryMacro g))
      (fun _ _ => True) 800000 := by
  rw [prngSiteD, liftReC_eq_kitLiftC]; have hw192 := hWin.2
  exact (prngQueryMacro_sessOK_prngQC_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin.1 hWin.2 RAMMacros.none
    hLawfulPt hPt idOf (fig8Bmax q) ($ᵗ (BitVec 256)) (K_b := 256) (N_b := 0) le_rfl g).conseq
    (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (by cases g <;> dsimp only [toTargetPRNGTag, prngChalXQBound, ckaPrngAnsCap] <;> omega)

private theorem prngSampBit_ok (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : EnvP Γx → Prop} :
    PSOK Px (peC (.sample CKASamp.bit .unit)) (fun _ _ => True) 250 :=
  (liftReC_compilePureAuxComp_sample (W := PrngG Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt)
    (hw0 := pos_of_ramWordWindow hWin) (SPre := fun _ _ => True) (SPost := fun _ _ _ => True)
    (Q := fun _ _ => True) MB_p CKASamp.bit (.unit : Expr _ Γx .unit)
    (liftReE_unit (W := PrngG Pt) (K := K) (decT := decT) (hw0 := pos_of_ramWordWindow hWin) Px)
    (prngSamp_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .bit)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by dsimp only; omega)

private theorem prngNonFsOps (q : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    (∀ P, PSOK P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      ((prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).opMacro .ckaInitA)) (fun _ _ => True) 6360000) ∧
    (∀ P, PSOK P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      ((prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).opMacro .ckaSend)) (fun _ _ => True) 9500000) ∧
    (∀ P, PSOK P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      ((prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).opMacro .ckaReceive)) (fun _ _ => True) 3200000) ∧
    (∀ P, PSOK P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      ((prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).opMacro .prngUp)) (fun _ _ => True) 6350000) ∧
    (∀ P, PSOK P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      ((prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).opMacro .lamI)) (fun _ _ => True) 3100000) ∧
    (∀ P, PSOK P (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      ((prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).opMacro .eqT)) (fun _ _ => True) 3250000) ∧
    (∀ p1 p2 : Pt, (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam).q
      (Computational.Proofs.WordRAM.Session.Fig8CkaOpLift.grpTag C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) .ptEq) (p1, p2) ≤ 3250000) :=
  ckaNonFsOps_ok_of_primQB (A := prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    hWin.1 hWin.2 hPt (prngQB hWin hLawfulPt C K Dh encPt encT decT lam hPt)
    (prngQB_eqs hWin hLawfulPt C K Dh encPt encT decT lam hPt).1 idOf (fig8Bmax q)

private theorem prng_startSend_cb (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ}
    (mo : Mode) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH) :
    (pHk StartSendSpec prngHsOK) (hooksPRNGC (fig8Bmax q) mo) qep' k (fig8RawCap ℓ) (fig8MCap ℓ)
      512 (fig8Bmax q) 52000000 (prngHsOK (k + 1)) (fun _ => True) := by
  have hOps := prngNonFsOps (ℓ := ℓ) hWin hLawfulPt C K idOf Dh encPt encT decT lam q hPt
  intro Γh Ph hE ctxE pE tE γE σE rE hh _ _ ht0 hγ hσ hr; dsimp only [hooksPRNGC]
  exact ((callPHook prngStartSendC_sessOK) mo htStar htH (FsInitSPost := fun _ _ s => s.2 = 0)
    hh (ht0.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hγ hσ hr
    (prngSamp_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .ccoins)
    (hOps.2.1 _) (fsInitSendExpr_ok hWin.1 _) (hOps.2.2.2.1 _)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .process)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .challPrng)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .challPrf)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .corr)).conseq (fun _ h => h)
    (fun _ _ _ hss => ⟨trivial, fun _ T' _ _ hsome => by
      obtain ⟨_, hss0⟩ := hss _ _ _ _ hsome
      exact ⟨hPt T', trivial, trivial, by dsimp only [fig8SsvOK]; rw [hss0]; exact Nat.zero_le k⟩⟩)
    (by dsimp only; omega)

private theorem prng_fsSend_cb (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ} (mo : Mode) (hk : k ≤ q) :
    (pHk FsSendSpec prngHsOK) (hooksPRNGC (fig8Bmax q) mo) qep' k (fig8RawCap ℓ) (fig8MCap ℓ)
      512 (fig8Bmax q) (prngFsSendBudget ℓ) (prngHsOK (k + 1)) fig8MsgOK (fun _ => True) fig8CtOK := by
  intro Γh Ph hE ctxE pE tE ssE hdrE mE pairE hh _ _ _ hss hhdr hm0 _; dsimp only [hooksPRNGC]
  exact ((callPHook prngFsSendC_sessOK)
    hh hss hhdr hm0
    (prngFsSendOp_ok hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT idOf lam (fig8Bmax q))
    (fun _ _ _ _ _ hss' hhdr' hm' => fig8FsSendPre_of hWin hW hk hss' hhdr' hm')).conseq (fun _ h => h)
    (fun _ y _ ⟨_, _, _, _, _, hss', _, _, _, hpost, hyEq⟩ => by
      subst hyEq; exact ⟨trivial, fun v' ct hEq => by injection hEq with hEq; subst hEq; exact fig8FsSendPost_to hss' hpost⟩)
    (by omega)

private theorem prng_startRecv_cb (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ}
    (mo : Mode) (htStar : Fits w mo.tStar) :
    (pHk StartRecvSpec prngHsOK) (hooksPRNGC (fig8Bmax q) mo) qep' k (fig8RawCap ℓ) (fig8MCap ℓ)
      512 512 (fig8Bmax q) 11000000 (prngHsOK k) := by
  have hOps := prngNonFsOps (ℓ := ℓ) hWin hLawfulPt C K idOf Dh encPt encT decT lam q hPt
  intro Γh Ph hE ctxE pE tE γE σE tnE hh _ _ ht0 hγ _ htn; dsimp only [hooksPRNGC]
  exact ((callPHook prngStartRecvC_sessOK) mo htStar (FsInitRPost := fun _ _ s => s.2.1 = 0 ∧ s.2.2 = [])
    hh (ht0.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hγ
    (htn.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (hOps.2.2.2.2.2.1 _) (hOps.2.2.1 _) (fsInitRecvExpr_ok hWin.1 _)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .challPrf)).conseq (fun _ h => h)
    (fun _ _ _ hrs => ⟨trivial, fun _ _ _ _ h1 h2 => by
      obtain ⟨_, hrs0⟩ := hrs _ _ _ (h2 ▸ h1)
      exact ⟨trivial, trivial, by dsimp only [fig8RsvOK]; rw [hrs0.1]; exact Nat.zero_le _,
        by dsimp only [fig8RsvCost]; rw [hrs0.2]; rfl⟩⟩) (by omega)

private theorem prng_fsRecv_cb (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ} (mo : Mode) (hk : k ≤ q) :
    (pHk FsRecvSpec prngHsOK) (hooksPRNGC (fig8Bmax q) mo) qep' k (fig8RawCap ℓ) (fig8MCap ℓ)
      512 512 (fig8WLen ℓ n) (fig8Bmax q) (prngFsRecvBudget ℓ n) (prngHsOK k) (fig8RrMsgOK q ℓ n)
      (fun rsE ρ rsv => fig8RsvOK k rsv ∧ rsv = (compilePureAuxExpr MB_p rsE).eval ρ) := by
  intro Γh Ph hE ctxE pE tE rsE hdrE eE recE hh _ _ _ hrs hhdr he _; dsimp only [hooksPRNGC]
  exact ((callPHook prngFsRecvC_sessOK) (fig8Bmax q)
    (OpPre := fun x _ => fig8FsRecvPre ℓ w n q x) (OpPost := fun x _ y => fig8FsRecvPost ℓ q x y)
    hh hrs hhdr he
    (prngFsRecvOp_ok hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT idOf lam)
    (fun _ _ _ _ _ ⟨hrs1, _⟩ hhdr' he' => fig8FsRecvPre_of hWin hW hk hrs1 hhdr' he')).conseq (fun _ h => h)
    (fun _ y _ ⟨_, _, _, _, _, ⟨hrs1, hrsEq⟩, _, he', _, hpost, hyEq⟩ => by
      subst hyEq; exact ⟨trivial, fun _ _ _ _ h1 h2 => by
        injection h1 with h1; subst h1; rw [← hrsEq]; exact fig8FsRecvPost_to hrs1 he' hpost h2⟩)
    (by omega)

private theorem prng_commit_cb {qep' k : ℕ} (mo : Mode) :
    (pHk CommitSpec prngHsOK) (hooksPRNGC (fig8Bmax q) mo) qep' k (fig8RawCap ℓ) (fig8MCap ℓ)
      512 (fig8Bmax q) 0 := by
  intro Γh Ph hE ctxE pE oldE newE hh _ _ _ hnew; dsimp only [hooksPRNGC]
  exact ((callPHook prngCommitC_sessOK) hh hnew).conseq (fun _ h => h)
    (fun _ y _ ⟨_, _, hvp, _, hyEq⟩ => by
      subst hyEq; exact ⟨trivial, fun _ hEq => by injection hEq with hEq; exact hEq ▸ hvp⟩) (by omega)

private theorem prng_reveal_cb {qep' k : ℕ} (mo : Mode) (hk : k ≤ q) :
    (pHk RevealSpec prngHsOK) (hooksPRNGC (fig8Bmax q) mo) qep' k (fig8RawCap ℓ) (fig8MCap ℓ)
      512 (fig8Bmax q) 0 (fig8PsOK q) := by
  intro Γh Ph hE ctxE pE vpE hh _ _ hvp; dsimp only [hooksPRNGC]
  exact ((callPHook prngRevealC_sessOK) hh hvp).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, _, _, hvp', _, hst⟩ =>
      ⟨trivial, fun _ h1 => by obtain ⟨_, rfl⟩ := hst _ h1; exact psOK_of_vpInv hk hvp'⟩) (by omega)

private theorem pba_startSend_cb (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ} (hk : k ≤ q)
    (tL : Option ℕ) (t : ℕ) (htL : ∀ l, tL = some l → Fits w l) (ht0 : Fits w t)
    (htH : Fits w (healEpoch tL))
    (hkHooks : HooksC OO_q (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hStartEq : ∀ {Γ'}, hkHooks.startSend (Γ' := Γ') = prngBucketAuthStartSendC (q + 1) tL t) :
    (pHk StartSendSpec pbaHsOK) hkHooks qep' k (fig8RawCap ℓ) (fig8MCap ℓ) 512 (fig8Bmax q)
      (3250000 * (q + 1) + 55000000) (pbaHsOK (k + 1)) (fun _ => True) := by
  have hOps := prngNonFsOps (ℓ := ℓ) hWin hLawfulPt C K idOf Dh encPt encT decT lam q hPt
  have hB := fits_fig8Bmax_head hWin hW; have hB_eq := fig8Bmax_eq q
  have hL : Fits w (q + 1) := lt_of_le_of_lt (by omega) hB
  have hL1 : Fits w (q + 1 + 1) := lt_of_le_of_lt (by omega) hB
  intro Γh Ph hE ctxE pE tE γE σE rE hh hctx _ ht_arg hγ hσ hr; rw [hStartEq]
  exact ((callPHook prngBucketAuthStartSendC_sessOK) (q + 1) tL t htL ht0 htH hL hL1
    (FsInitSPost := fun _ _ s => s.2 = 0) hh (hctx.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    ht_arg hγ hσ hr (prngSamp_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .ccoins)
    (hOps.2.1 _) (fsInitSendExpr_ok hWin.1 _) (hOps.2.2.2.1 _)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .process)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .challPrng)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .challPrf)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .corr)
    (hOps.2.2.2.2.2.1 _) (prngSamp_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .k)
    (fun _ h t0 _ hh' _ => lt_of_le_of_lt (by have := hh' t0; omega) hB)).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, hh', hlen, hss⟩ =>
      ⟨fun j => (hlen j).trans (Nat.add_le_add_right (hh' j) 1), fun _ T' _ _ hsome => by
        obtain ⟨_, hss0⟩ := hss _ _ _ _ hsome
        exact ⟨hPt T', trivial, trivial, by dsimp only [fig8SsvOK]; rw [hss0]; exact Nat.zero_le k⟩⟩)
    (by dsimp only [pbaRootBudget]; omega)

private theorem pba_fsSend_cb (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ} (hk : k ≤ q)
    (hkHooks : HooksC OO_q (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hFsSendEq : ∀ {Γ'}, hkHooks.fsSend (Γ' := Γ') = prngBucketAuthFsSendC) :
    (pHk FsSendSpec pbaHsOK) hkHooks qep' k (fig8RawCap ℓ) (fig8MCap ℓ) 512 (fig8Bmax q)
      (prngFsSendBudget ℓ) (pbaHsOK (k + 1)) fig8MsgOK (fun _ => True) fig8CtOK := by
  intro Γh Ph hE ctxE pE tE ssE hdrE mE pairE hh _ _ _ hss hhdr hm0 _; rw [hFsSendEq]
  exact ((callPHook prngBucketAuthFsSendC_sessOK)
    hh hss hhdr hm0
    (prngFsSendOp_ok hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT idOf lam (fig8Bmax q))
    (fun _ _ _ _ _ hss' hhdr' hm' => fig8FsSendPre_of hWin hW hk hss' hhdr' hm')).conseq (fun _ h => h)
    (fun _ y _ ⟨_, _, _, _, _, hss', _, _, hh', hpost, hyEq⟩ => by
      subst hyEq; exact ⟨hh', fun v' ct hEq => by injection hEq with hEq; subst hEq; exact fig8FsSendPost_to hss' hpost⟩)
    (by omega)

private structure PbaRecvHooks (qep' k Bsr : ℕ)
    (hsMid : (mapTy (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote → Prop)
    (hkHooks : HooksC OO_q (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt)) :
    Prop where
  hMid0 : ∀ hv, pbaHsOK k hv → hsMid hv
  hMid1 : ∀ hv, hsMid hv → pbaHsOK (k + 1) hv
  hStartRecv : (pHk StartRecvSpec pbaHsOK) hkHooks qep' k (fig8RawCap ℓ) (fig8MCap ℓ) 512 512 (fig8Bmax q) Bsr hsMid
  hFsRecv : (pHk FsRecvSpec pbaHsOK) hkHooks qep' k (fig8RawCap ℓ) (fig8MCap ℓ) 512 512 (fig8WLen ℓ n)
    (fig8Bmax q) (prngFsRecvBudget ℓ n) hsMid (fig8RrMsgOK q ℓ n)
    (fun rsE ρ rsv => fig8RsvOK k rsv ∧ rsv = (compilePureAuxExpr MB_p rsE).eval ρ)
  hCommit : (pHk CommitSpec pbaHsOK) hkHooks qep' k (fig8RawCap ℓ) (fig8MCap ℓ) 512 (fig8Bmax q) 0

private theorem pba_fsRecv_cb (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ} (hk : k ≤ q)
    (hkHooks : HooksC OO_q (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hEq : ∀ {Γ'}, hkHooks.fsRecv (Γ' := Γ') = prngBucketAuthFsRecvC (fig8Bmax q))
    {hsMid : (mapTy (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote → Prop}
    (hHsOut : ∀ hv, hsMid hv → pbaHsOK (k + 1) hv) :
    (pHk FsRecvSpec pbaHsOK) hkHooks qep' k (fig8RawCap ℓ) (fig8MCap ℓ) 512 512 (fig8WLen ℓ n)
      (fig8Bmax q) (prngFsRecvBudget ℓ n) hsMid (fig8RrMsgOK q ℓ n)
      (fun rsE ρ rsv => fig8RsvOK k rsv ∧ rsv = (compilePureAuxExpr MB_p rsE).eval ρ) := by
  intro Γh Ph hE ctxE pE tE rsE hdrE eE recE hh _ _ _ hrs hhdr he _; rw [hEq]
  exact ((callPHook prngBucketAuthFsRecvC_sessOK) (fig8Bmax q)
    (OpPre := fun x _ => fig8FsRecvPre ℓ w n q x) (OpPost := fun x _ y => fig8FsRecvPost ℓ q x y)
    hh hrs hhdr he
    (prngFsRecvOp_ok hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT idOf lam)
    (fun _ _ _ _ _ ⟨hrs1, _⟩ hhdr' he' => fig8FsRecvPre_of hWin hW hk hrs1 hhdr' he')).conseq (fun _ h => h)
    (fun _ y _ ⟨_, _, _, _, _, ⟨hrs1, hrsEq⟩, _, he', hh', hpost, hyEq⟩ => by
      subst hyEq; exact ⟨hHsOut _ hh', fun _ _ _ _ h1 h2 => by
        injection h1 with h1; subst h1; rw [← hrsEq]; exact fig8FsRecvPost_to hrs1 he' hpost h2⟩)
    (by omega)

private theorem pba_commit_cb {qep' k : ℕ}
    (hkHooks : HooksC OO_q (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hEq : ∀ {Γ'}, hkHooks.commit (Γ' := Γ') = prngBucketAuthCommitC) :
    (pHk CommitSpec pbaHsOK) hkHooks qep' k (fig8RawCap ℓ) (fig8MCap ℓ) 512 (fig8Bmax q) 0 := by
  intro Γh Ph hE ctxE pE oldE newE hh _ _ _ hnew; rw [hEq]
  exact ((callPHook prngBucketAuthCommitC_sessOK) hh hnew).conseq (fun _ h => h)
    (fun _ y _ ⟨_, _, hvp, hh', hyEq⟩ => by
      subst hyEq; exact ⟨hh', fun _ hEq => by injection hEq with hEq; exact hEq ▸ hvp⟩) (by omega)

private theorem pba_forgedRH (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ} (hk : k ≤ q)
    (tL : Option ℕ) (t : ℕ) (hqep1 : Fits w (qep' + 1))
    (htL3 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 3)) (ht0 : Fits w t)
    (htH : Fits w (healEpoch tL)) :
    PbaRecvHooks (ℓ := ℓ) (n := n) (q := q) hWin hLawfulPt C K idOf Dh encPt encT decT lam qep' k
      (3250000 * (q + 1) + 30000000) (pbaHsOK (k + 1))
      (hooksPRNGBucketAuthForgedHdrC (q + 1) (fig8Bmax q) 1 qep' tL t) := by
  have hOps := prngNonFsOps (ℓ := ℓ) hWin hLawfulPt C K idOf Dh encPt encT decT lam q hPt
  have hB := fits_fig8Bmax_head hWin hW; have hB_eq := fig8Bmax_eq q
  have hL : Fits w (q + 1) := lt_of_le_of_lt (by omega) hB
  have hL1 : Fits w (q + 1 + 1) := lt_of_le_of_lt (by omega) hB
  have hΔ : Fits w (2 + 1) := fits_small_of_hw64 hWin.1 (by decide)
  refine ⟨fun _ hv => pbaInvMono.hs_mono (Nat.le_succ k) hv, fun _ hv => hv, ?_,
    pba_fsRecv_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt hk _ (fun {_} => rfl) (fun _ hv => hv),
    pba_commit_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam _ fun {_} => rfl⟩
  intro Γh Ph hE ctxE pE tE γE σE tnE hh hctx _ ht_arg hγ hσ htn; dsimp only [hooksPRNGBucketAuthForgedHdrC]
  exact ((callPHook prngBucketAuthStartRecvC_sessOK) (q + 1) 1 qep' tL t hqep1 hΔ htL3 ht0 htH hL hL1
    (pE := pE) (FsInitRPost := fun _ _ s => s.2.1 = 0 ∧ s.2.2 = []) hh
    (hctx.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) ht_arg hγ hσ
    (htn.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (hOps.2.2.2.2.2.1 _) (hOps.2.2.1 _) (hOps.2.2.2.1 _)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .challPrf)
    (hOps.2.2.2.2.2.1 _) (prngSamp_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .k)
    (fsInitRecvExpr_ok hWin.1 _)
    (fun _ h t0 _ hh' _ => lt_of_le_of_lt (by have := hh' t0; omega) hB)).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, hh', hlen, hrs⟩ =>
      ⟨fun j => (hlen j).trans (Nat.add_le_add_right (hh' j) 1), fun _ _ _ _ h1 h2 => by
        obtain ⟨_, hrs0⟩ := hrs _ _ _ (h2 ▸ h1)
        exact ⟨trivial, trivial, by dsimp only [fig8RsvOK]; rw [hrs0.1]; exact Nat.zero_le _,
          by dsimp only [fig8RsvCost]; rw [hrs0.2]; rfl⟩⟩)
    (by dsimp only [pbaStartRecvBranchBudget]; omega)

private theorem pba_mainRH (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ} (hk : k ≤ q)
    (tL : Option ℕ) (t : ℕ) (hqep1 : Fits w (qep' + 1))
    (htL3 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 3)) (htH : Fits w (healEpoch tL)) :
    PbaRecvHooks (ℓ := ℓ) (n := n) (q := q) hWin hLawfulPt C K idOf Dh encPt encT decT lam qep' k 7000000
      (pbaHsOK k) (hooksPRNGBucketAuthMainC (q + 1) (fig8Bmax q) 1 qep' tL t) := by
  have hOps := prngNonFsOps (ℓ := ℓ) hWin hLawfulPt C K idOf Dh encPt encT decT lam q hPt
  have hΔ : Fits w (2 + 1) := fits_small_of_hw64 hWin.1 (by decide)
  refine ⟨fun _ hv => hv, fun _ hv => pbaInvMono.hs_mono (Nat.le_succ k) hv, ?_,
    pba_fsRecv_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt hk _ (fun {_} => rfl)
      (fun _ hv => pbaInvMono.hs_mono (Nat.le_succ k) hv),
    pba_commit_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam _ fun {_} => rfl⟩
  intro Γh Ph hE ctxE pE tE γE σE tnE hh _ _ ht_arg hγ _ htn; dsimp only [hooksPRNGBucketAuthMainC]
  exact ((callPHook prngBucketAuthMainStartRecvC_sessOK) 1 qep' tL hqep1 hΔ htL3 htH
    (FsInitRPost := fun _ _ s => s.2.1 = 0 ∧ s.2.2 = []) hh
    (ht_arg.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hγ
    (htn.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (hOps.2.2.2.2.2.1 _) (hOps.2.2.1 _) (fsInitRecvExpr_ok hWin.1 _)).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, hh', hy2, hrs⟩ => ⟨by rw [hy2]; exact hh', fun _ _ _ _ h1 h2 => by
      obtain ⟨_, hrs0⟩ := hrs _ _ _ (h2 ▸ h1)
      exact ⟨trivial, trivial, by dsimp only [fig8RsvOK]; rw [hrs0.1]; exact Nat.zero_le _,
        by dsimp only [fig8RsvCost]; rw [hrs0.2]; rfl⟩⟩) (by omega)

/-! ## §2. `#46 redPRNGPriv` Core Init / Handle / Finish Certificates -/

private theorem redPRNGPriv_coreFin_ok (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {qep' i : ℕ} {tL : Option ℕ} (hL : Fits w (q + 1)) (hΔ : Fits w (2 + 1))
    (htStar : Fits w (⟨false, tL, i⟩ : Mode).tStar)
    (htLΔ : ∀ l, (⟨false, tL, i⟩ : Mode).policy.tL = some l → Fits w (l + (2 + 1))) :
    PSOK (fun ρ : EnvP [PrngEsTy ℓ Pt, (.bool : Ty (Fig8CkaSig ℓ Pt))] =>
        True ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (peC (redPRNGPrivProg (q + 1) (fig8Bmax q) 1 qep' maxForwardJumps tL i :
        PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).finish)
      (fun _ _ => True) fig8XF := by
  dsimp only [redPRNGPrivProg]
  exact ((callPEng privOutC_sessOK)
    (q + 1) (2 + 1) (⟨false, tL, i⟩ : Mode).policy
    (fun {_} => Comp.sample (O := OO_q) (I := PrngShallowIface ℓ Pt) CKASamp.bit .unit)
    hL hΔ htStar htLΔ (Γ := [PrngEsTy ℓ Pt, (.bool : Ty (Fig8CkaSig ℓ Pt))])
    (Bb := 0) (Bb' := 0) (Bes := 0) (Bdraw := 250)
    (cpaMB_noOp₀ (cGsB (esG (.var .zero))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (cpaMB_noOp₀ (.var (.succ .zero)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (cpaMB_noOp₀ (.var .zero) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (prngSampBit_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [fig8XF]; omega)

/-! ## §3. `#45 redPRNGAuth` Bucket-Auth Core Certificates via `Fig8RegimeSimCommon` -/

private theorem pbaInjectCall_ok (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k Bsr : ℕ} (hk : k ≤ q)
    (hqep' : qep' ≤ q + 5) (tL : Option ℕ) (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    (htLΔ : ∀ l, tL = some l → Fits w (l + (2 + 1)))
    {hsMid : (mapTy (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote → Prop}
    (hkHooks : HooksC OO_q (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hRH : PbaRecvHooks (n := n) hWin hLawfulPt C K idOf Dh encPt encT decT lam qep' k Bsr hsMid hkHooks)
    {s1T : Ty (Fig8CkaSig ℓ Pt)} {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    {Pij : EnvP (BktDlT ℓ Pt :: s1T :: .prod (PbaEsTy ℓ Pt) (PbaRestT ℓ Pt) :: Γ0) → Prop}
    (hPij : ∀ ρ, Pij ρ → pbaEsInv ℓ qep' q Pt k (envHd (envTl (envTl ρ))).1 ∧
      (let av : Bool × CHdrCt ℓ Pt := envHd ρ; optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ fig8WLen ℓ n)) :
    PSOK Pij (peC (injectEC hkHooks (q + 1) (2 + 1) qep' (bucketAuthCfgEC 1 tL)
        (.fst (.var (.succ (.succ .zero)))) (.var .zero)))
      (fun _ out => pbaEsInv ℓ qep' q Pt (k + 1) out.2 ∧
        ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ fig8Bmax q ∧ (∀ m', mo' = some m' → fig8RrMsgOK q ℓ n (i', m')))
      (k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + Bsr + prngFsRecvBudget ℓ n) := by
  have hf := engineFits_of_ramWidthOK (ℓ := ℓ) (n := n) (qep := qep) (π := { auth := true, tL := tL, tStar := 0 })
    hWin hW hqep' hk (Nat.zero_le _) htL_le
  have hio := fits_fig8_io_bundle (qep := qep) hWin hℓ hW
  have qb := prngQB (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT lam hPt
  have hLit := pureOp_lit_bounds_of_primQB qb
  have hOps := prngNonFsOps (ℓ := ℓ) hWin hLawfulPt C K idOf Dh encPt encT decT lam q hPt
  exact ((callPEng injectEC_hsMid_sessOK) pbaInvMono hkHooks (bucketAuthCfgEC 1 tL) hf
    (hsMid := hsMid) hRH.hMid0 hRH.hMid1 hio.2.2.2.2.1 (fun p1 p2 _ _ => hOps.2.2.2.2.2.2 p1 p2)
    (fun x y hx' _ => bytesEq_ser_le_of_primQB hWin.1 qb x y hx')
    hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 (rrMsgOK := fig8RrMsgOK q ℓ n) fig8RrMsgOK_split
    (fun _ he => (callPEng validGuessE_optNatLit_sessOK) 3 tL (fits_small_of_hw64 hWin.1 (by decide)) htLΔ he)
    hRH.hStartRecv hRH.hFsRecv hRH.hCommit
    (cpaMB_noOp₀ (.fst (.var (.succ (.succ .zero)))) rfl
      (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun ρ h _ => by
        have he := (hPij ρ h).1; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact he))
    (cpaMB_noOp₀ (.var .zero) rfl
      (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun ρ h _ => by
        have ha := (hPij ρ h).2; rcases ρ with _ | ⟨_, _⟩; exact ha))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem pbaModeBranch_ok (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k Bsr Brev : ℕ} (hk : k ≤ q)
    (hqep' : qep' ≤ q + 5) (tL : Option ℕ) (t : ℕ) (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    (htLFit : ∀ l, tL = some l → Fits w l) (ht0 : Fits w t) (htH : Fits w (healEpoch tL))
    {hsMid : (mapTy (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote → Prop}
    (hkHooks : HooksC OO_q (PrngShallowIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) (PbaHsTy ℓ Pt))
    (hStartEq : ∀ {Γ'}, hkHooks.startSend (Γ' := Γ') = prngBucketAuthStartSendC (q + 1) tL t)
    (hFsSendEq : ∀ {Γ'}, hkHooks.fsSend (Γ' := Γ') = prngBucketAuthFsSendC)
    (hRH : PbaRecvHooks (n := n) hWin hLawfulPt C K idOf Dh encPt encT decT lam qep' k Bsr hsMid hkHooks)
    (Btop : ℕ)
    (hBtr : 3250000 * (q + 1) + 55000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ) ≤ Btop)
    (hBdl : k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + Bsr + prngFsRecvBudget ℓ n +
      (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000)) ≤ Btop)
    (hBrev : Brev ≤ Btop)
    (revealFn : ∀ {Γ'}, Expr OO_q Γ' (PbaHsTy ℓ Pt) → Expr OO_q Γ' (cGsTy (PrngVpTy ℓ Pt)) →
      Expr OO_q Γ' .bool → Expr OO_q Γ' (PrngVpTy ℓ Pt) →
      Comp OO_q (PrngShallowIface ℓ Pt) Γ' (.prod (.opt (PrngTyApp ckaPsTy ℓ Pt)) (PbaHsTy ℓ Pt)))
    (hRev : ∀ {Γh} {Ph : EnvP Γh → Prop} (hE : Expr OO_q Γh (PbaHsTy ℓ Pt))
        (ctxE : Expr OO_q Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_q Γh .bool)
        (vpE : Expr OO_q Γh (PrngVpTy ℓ Pt)),
      PSOK Ph (peE hE) (fun _ hv => pbaHsOK k hv) 0 →
      PSOK Ph (peE ctxE) (fun _ gv => prngCgsInv ℓ qep' q Pt k k gv) 0 →
      PSOK Ph (peE pE) (fun _ _ => True) 0 → PSOK Ph (peE vpE) (fun _ v => prngVpInv ℓ Pt k v) 0 →
      PSOK Ph (peC (revealFn hE ctxE pE vpE))
        (fun _ (y : Option (CPS ℓ Pt) × (mapTy (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote) =>
          pbaHsOK (k + 1) y.2 ∧ ∀ st, y.1 = some st → fig8PsOK q st) Brev)
    {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))} {Ptop : EnvP (.prod (PbaEsTy ℓ Pt) (PbaRestT ℓ Pt) :: Γ0) → Prop}
    (hEs : ∀ ρ, Ptop ρ → pbaEsInv ℓ qep' q Pt k (envHd ρ).1)
    (hQ : PSOK Ptop (peE (.snd (.snd (.snd (.var .zero)))))
      (fun _ (qv : CSMQ ℓ Pt) => match qv with
        | .inl (.inl (.inl (.inl x))) => fig8MsgOK x.2.1 | .inl (.inl (.inl (.inr _))) => True
        | .inl (.inl (.inr (x : Bool × CHdrCt ℓ Pt))) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fig8WLen ℓ n
        | .inl (.inr (x : Bool × CHdrCt ℓ Pt)) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fig8WLen ℓ n
        | .inr _ => True) 0)
    (ijComp : Comp OO_q (PrngShallowIface ℓ Pt)
      (BktDlT ℓ Pt :: BktS1T ℓ Pt :: .prod (PbaEsTy ℓ Pt) (PbaRestT ℓ Pt) :: Γ0) (PbaOutTy ℓ Pt))
    (hIj : ∀ {Pij : EnvP (BktDlT ℓ Pt :: BktS1T ℓ Pt :: .prod (PbaEsTy ℓ Pt) (PbaRestT ℓ Pt) :: Γ0) → Prop},
      (∀ ρ, Pij ρ → pbaEsInv ℓ qep' q Pt k (envHd (envTl (envTl ρ))).1 ∧
        (let av : Bool × CHdrCt ℓ Pt := envHd ρ; optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ fig8WLen ℓ n)) →
      PSOK Pij (peC ijComp) (fun _ out => ImplOutP (fun st => pbaEsInv ℓ qep' q Pt (k + 1) st.1.1)
        k 512 (fig8Bmax q) fig8CtOK (fig8RrMsgOK q ℓ n) (fig8PsOK q) out) Btop) :
    let tupT := Ty.prod (PbaEsTy ℓ Pt) (PbaRestT ℓ Pt)
    let wrapSt : ∀ {Γ'}, ReductionDsl.Var Γ' tupT → Expr OO_q Γ' (PbaEsTy ℓ Pt) → Expr OO_q Γ' (PbaStage2EsTy ℓ Pt) :=
      fun v esE => .pair (.pair esE (.fst (.snd (.var v)))) (.fst (.snd (.snd (.var v))))
    let trComp : Comp OO_q (PrngShallowIface ℓ Pt) (BktTrT ℓ Pt :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt :: tupT :: Γ0) (PbaOutTy ℓ Pt) :=
      rdsl [x, _s3, _s2, _s1, (es0, winEp0, fm, _q0)] do
        (p0, m0, r0) ← return x
        if CryptoGames.SM.orE (esAbort es0) (cGsWin (esG es0)) then
          return (.inl (.inl (.inl (.inl none))), ((es0, winEp0), fm))
        else match CryptoGames.SM.Engine.cEpMgmtE (raw (2 + 1)) (raw qep') (esG es0) p0 (CryptoGames.SM.isSomeE r0) with
          | none => return (.inl (.inl (.inl (.inl none))), ((es0, winEp0), fm))
          | some s1 =>
            (res, h') ← CryptoGames.SM.Engine.vSendC (raw hkHooks) (esH es0) s1 p0 (pGet (cGsSt s1) p0) m0 none r0
            match res with
            | none => return (.inl (.inl (.inl (.inl none))), ((CryptoGames.SM.Engine.esMk (esG es0) h' true, winEp0), fm))
            | some (st', ct) =>
              let recE := ((p0, pGet (CryptoGames.SM.Engine.cGsEpoch s1) p0, pGet (CryptoGames.SM.Engine.cGsIdx s1) p0 + 1), m0, ct)
              let g' := CryptoGames.SM.Engine.cRecordE (raw (q + 1)) (raw (2 + 1)) s1 p0 st' recE false
              return (.inl (.inl (.inl (.inl (some ct)))), ((CryptoGames.SM.Engine.esMk g' h' (esAbort es0), winEp0), fm))
    let chComp : Comp OO_q (PrngShallowIface ℓ Pt) (_ :: BktS3T ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt :: tupT :: Γ0) (PbaOutTy ℓ Pt) :=
      .ret (.pair (.inl (.inl (.inl (.inr .none))))
        (wrapSt (.succ (.succ (.succ (.succ .zero)))) (.fst (.var (.succ (.succ (.succ (.succ .zero))))))))
    let dlComp : Comp OO_q (PrngShallowIface ℓ Pt) (BktDlT ℓ Pt :: BktS2T ℓ Pt :: BktS1T ℓ Pt :: tupT :: Γ0) (PbaOutTy ℓ Pt) :=
      .bind (deliverEC hkHooks (q + 1) maxForwardJumps (bucketAuthCfgEC 1 tL) (.fst (.var (.succ (.succ (.succ .zero))))) (.var .zero))
        (.ret (.pair (.inl (.inl (.inr (.fst (.var .zero))))) (wrapSt (.succ (.succ (.succ (.succ .zero)))) (.snd (.var .zero)))))
    let crComp : Comp OO_q (PrngShallowIface ℓ Pt) (.bool :: tupT :: Γ0) (PbaOutTy ℓ Pt) :=
      rdsl [p0, (es0, winEp0, fm, _q0)] do
        let s0 := esG es0
        if CryptoGames.SM.orE (esAbort es0) (CryptoGames.SM.orE (cGsWin s0) (!(CryptoGames.SM.Engine.cCorrAllowedE (raw (q + 1)) s0 p0))) then
          return (.inr none, ((es0, winEp0), fm))
        else
          let s1 := CryptoGames.SM.Engine.cAfterCorrE (raw (q + 1)) s0 p0
          (res, h') ← revealFn (esH es0) s0 p0 (pGet (cGsSt s0) p0)
          match res with
          | none => return (.inr none, ((CryptoGames.SM.Engine.esMk s0 h' true, winEp0), fm))
          | some stOut => return (.inr (some stOut), ((CryptoGames.SM.Engine.esMk s1 h' (esAbort es0), winEp0), fm))
    PSOK Ptop (peC (.caseSum (.snd (.snd (.snd (.var .zero))))
        (.caseSum (.var .zero) (.caseSum (.var .zero) (.caseSum (.var .zero) trComp chComp) dlComp) ijComp) crComp))
      (fun _ out => ImplOutP (fun st => pbaEsInv ℓ qep' q Pt (k + 1) st.1.1)
        k 512 (fig8Bmax q) fig8CtOK (fig8RrMsgOK q ℓ n) (fig8PsOK q) out) Btop := by
  intro tupT wrapSt trComp chComp dlComp crComp
  have hf := engineFits_of_ramWidthOK (ℓ := ℓ) (n := n) (qep := qep) (π := { auth := true, tL := tL, tStar := 0 })
    hWin hW hqep' hk (Nat.zero_le _) htL_le
  have hio := fits_fig8_io_bundle (qep := qep) hWin hℓ hW
  have qb := prngQB (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT lam hPt
  have hLit := pureOp_lit_bounds_of_primQB qb
  have hOps := prngNonFsOps (ℓ := ℓ) hWin hLawfulPt C K idOf Dh encPt encT decT lam q hPt
  have hWrap : ∀ {Γ'} {P' : EnvP Γ' → Prop} (v : ReductionDsl.Var Γ' tupT)
      {esE : Expr OO_q Γ' (PbaEsTy ℓ Pt)}
      {Qes : EnvP Γ' → (mapTy (fSortCKA ℓ Pt) (PbaEsTy ℓ Pt)).denote → Prop},
      PSOK P' (peE esE) Qes 0 →
      PSOK P' (peE (wrapSt v esE))
        (fun ρ (st : (mapTy (fSortCKA ℓ Pt) (PbaStage2EsTy ℓ Pt)).denote) => Qes ρ st.1.1) 0 := by
    intro _ _ _ _ _ hes
    exact (cpaMB_pair₀ (cpaMB_pair₀ hes
      ((liftReE_fst (liftReE_snd (liftReE_var (I := prngTargetIface ℓ Pt) _ _))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
      ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var (I := prngTargetIface ℓ Pt) _ _)))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h.1.1) (by omega)
  exact (pHk bucketDispatch_sessOK pbaHsOK) pbaInvMono (restT := PbaRestT ℓ Pt) (stT := PbaStage2EsTy ℓ Pt)
    (fun s => s.1.1) wrapSt hWrap (.snd (.snd (.snd (.var .zero)))) hEs hQ
    ⟨fun hPtr => ((pHk bucketTransmitArm_sessOK pbaHsOK) pbaInvMono hkHooks hf
        (hsMid := pbaHsOK (k + 1)) (fun _ hv => pbaInvMono.hs_mono (Nat.le_succ k) hv) (fun _ hv => hv)
        hLit.1 hLit.2.1 hLit.2.2.1 (by dsimp only [fig8CtOK]; simp) (fun _ hm => hm) (fun _ hc => hc)
        (pba_startSend_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hW hPt hk tL t htLFit ht0 htH hkHooks hStartEq)
        (pba_fsSend_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt hk hkHooks hFsSendEq)
        (stT := PbaStage2EsTy ℓ Pt) (fun s => s.1.1) wrapSt hWrap hPtr).conseq (fun _ h => h) (fun _ _ _ h => h) hBtr,
     fun hPdlEs hPdlArg => ((callPEng deliverEC_hsMid_sessOK) pbaInvMono hkHooks (bucketAuthCfgEC 1 tL) hf
        (hk.trans (q_le_fig8Bmax q)) (hsMid := hsMid) hRH.hMid0 hRH.hMid1 hio.2.2.2.2.1 hio.2.2.2.2.2.1
        hio.2.2.2.2.2.2 (fun p1 p2 _ _ => hOps.2.2.2.2.2.2 p1 p2)
        (fun x y hx' _ => bytesEq_ser_le_of_primQB hWin.1 qb x y hx')
        hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 hLit.2.2.2.1
        (fun x y _ hy' => bytesEq_msg_le_of_primQB hWin.1 qb x y hy') hLit.2.2.2.2.2.1
        (fun x y _ hy' => bytesEq_msg_le_of_primQB hWin.1 qb x y hy') hLit.2.2.2.2.2.2
        (rrMsgOK := fig8RrMsgOK q ℓ n) fig8RrMsgOK_split hRH.hStartRecv hRH.hFsRecv hRH.hCommit
        (cpaMB_noOp₀ _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun ρ h _ => by
          have he := hPdlEs ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact he))
        (cpaMB_noOp₀ _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun ρ h _ => by
          have ha := hPdlArg ρ h; rcases ρ with _ | ⟨_, _⟩; exact ha))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (le_trans (by clear * -; omega) hBdl),
     hIj,
     fun hPcr => ((pHk bucketCorrArm_sessOK pbaHsOK) pbaInvMono hf revealFn hRev
        (stT := PbaStage2EsTy ℓ Pt) (fun s => s.1.1) wrapSt hWrap hPcr).conseq (fun _ h => h) (fun _ _ _ h => h) hBrev⟩

private theorem pba_mainReveal_cb (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' k : ℕ}
    (hk : k ≤ q) (tL : Option ℕ) (htLFit : ∀ l, tL = some l → Fits w l) (htH : Fits w (healEpoch tL))
    {Γh} {Ph : EnvP Γh → Prop} (hE : Expr OO_q Γh (PbaHsTy ℓ Pt))
    (ctxE : Expr OO_q Γh (cGsTy (PrngVpTy ℓ Pt))) (pE : Expr OO_q Γh .bool)
    (vpE : Expr OO_q Γh (PrngVpTy ℓ Pt))
    (hh : PSOK Ph (peE hE) (fun _ hv => pbaHsOK k hv) 0)
    (hctx : PSOK Ph (peE ctxE) (fun _ gv => prngCgsInv ℓ qep' q Pt k k gv) 0)
    (hvp : PSOK Ph (peE vpE) (fun _ v => prngVpInv ℓ Pt k v) 0) :
    PSOK Ph (peC (prngBucketAuthRevealC tL hE ctxE pE vpE))
      (fun _ (y : Option (CPS ℓ Pt) × (mapTy (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote) =>
        pbaHsOK (k + 1) y.2 ∧ ∀ st, y.1 = some st → fig8PsOK q st) 800000 :=
  ((callPHook prngBucketAuthRevealC_sessOK) tL htLFit htH hh
    (hctx.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hvp
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .corr)).conseq (fun _ h => h)
    (fun _ _ _ hres => by
      rcases hres with ⟨_, _, hh', hvp', hy21, hst⟩
      exact ⟨fun j => by dsimp only [pbaHsOK] at hh' ⊢; rw [hy21]; exact (hh' j).trans (Nat.le_succ _),
        fun _ h1 => by obtain ⟨_, rfl⟩ := hst _ h1; exact psOK_of_vpInv hk hvp'⟩) (by omega)

private abbrev PbaRrT (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [SampleableType Pt] : Ty (Fig8CkaSig ℓ Pt) :=
  .sum .unit (.prod .nat (.prod .nat (.opt (.base .msg))))

private theorem pbaIjRet_ok {qep' k Bwin : ℕ} {Γ0 : List (Ty (Fig8CkaSig ℓ Pt))}
    {Pij2 : EnvP (.prod (.opt (PbaRrT ℓ Pt)) (PbaEsTy ℓ Pt) ::
      BktDlT ℓ Pt :: BktS1T ℓ Pt :: .prod (PbaEsTy ℓ Pt) (PbaRestT ℓ Pt) :: Γ0) → Prop}
    {winE : Expr OO_q (.prod (.opt (PbaRrT ℓ Pt)) (PbaEsTy ℓ Pt) ::
      BktDlT ℓ Pt :: BktS1T ℓ Pt :: .prod (PbaEsTy ℓ Pt) (PbaRestT ℓ Pt) :: Γ0) (.opt .nat)}
    (hP : ∀ ρ, Pij2 ρ → pbaEsInv ℓ qep' q Pt (k + 1) (envHd ρ).2 ∧
      ∀ rr, (envHd ρ).1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
        t' ≤ k + 1 ∧ i' ≤ fig8Bmax q ∧ (∀ m', mo' = some m' → fig8RrMsgOK q ℓ n (i', m')))
    (hWinE : PSOK Pij2 (peE winE) (fun _ _ => True) Bwin) :
    PSOK Pij2 (peC (.ret (.pair (.inl (.inr (.fst (.var .zero))))
        (.pair (.pair (.snd (.var .zero)) winE) (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))))))
      (fun _ out => ImplOutP (fun st => pbaEsInv ℓ qep' q Pt (k + 1) st.1.1)
        k 512 (fig8Bmax q) fig8CtOK (fig8RrMsgOK q ℓ n) (fig8PsOK q) out) Bwin :=
  (cpaMB_ret₀ (cpaMB_pair₀
    (cpaMB_noOp₀
      (Q := fun _ (v : (mapTy (fSortCKA ℓ Pt) (PrngSMR ℓ Pt)).denote) =>
        ∃ out, v = .inl (.inr out) ∧ ∀ rr, out = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
          t' ≤ k + 1 ∧ i' ≤ fig8Bmax q ∧ (∀ m', mo' = some m' → fig8RrMsgOK q ℓ n (i', m')))
      (.inl (.inr (.fst (.var .zero)))) rfl
      (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])
      (fun ρ3 h _ => by have hp := hP ρ3 h; rcases ρ3 with _ | ⟨⟨out, _⟩, _⟩; exact ⟨out, rfl, hp.2⟩))
    (cpaMB_pair₀ (cpaMB_pair₀
      (cpaMB_noOp₀ (Q := fun _ st => pbaEsInv ℓ qep' q Pt (k + 1) st)
        (.snd (.var .zero)) rfl
        (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])
        (fun ρ3 h _ => by have hp := hP ρ3 h; rcases ρ3 with _ | ⟨⟨_, _⟩, _⟩; exact hp.1)) hWinE)
      (cpaMB_noOp₀ (Q := fun _ _ => True)
        (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) rfl
        (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))))).conseq
    (fun _ h => h) (fun _ ⟨_, _, _⟩ _ ⟨⟨_, hEq, hout⟩, ⟨hes', _⟩, _⟩ => by
      subst hEq; exact ⟨hes', by simp, by simp, by simp,
        fun rr t' i' mo' h1 h2 => by cases h1; exact hout rr rfl t' i' mo' h2, by simp⟩) (by omega)

private theorem pbaWinEpCond_ok {Γ' : List (Ty (Fig8CkaSig ℓ Pt))} {P' : EnvP Γ' → Prop}
    (es0E es1E : Expr OO_q Γ' (PbaEsTy ℓ Pt))
    (hno : Fig8CkaEngineSOK.exprHasNoOps (.and (.not (cGsWin (esG es0E))) (cGsWin (esG es1E))) = true)
    (hfit : ∀ ρ, exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr MB_p (.and (.not (cGsWin (esG es0E))) (cGsWin (esG es1E)))) ρ) :
    PSOK P' (peE (.and (.not (cGsWin (esG es0E))) (cGsWin (esG es1E)))) (fun _ _ => True) 0 :=
  cpaMB_noOp₀ _ hno (fun ρ _ _ => hfit ρ) (fun _ _ _ => trivial)

private theorem redPRNGAuth_coreHandle_ok (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' t m : ℕ} {tL : Option ℕ}
    (hqep' : qep' ≤ q + 5) (hqep1 : Fits w (qep' + 1)) (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    (htLFit : ∀ l, tL = some l → Fits w l) (htL3 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 3))
    (ht0 : Fits w t) (htH : Fits w (healEpoch tL)) (hm : m < q)
    (tq : (Fig8G Pt ℓ).Domain) (htq : fig8QinOf Pt ℓ w n tq) :
    PSOK (fun ρ : EnvP [PbaStage2EsTy ℓ Pt, PrngSMQ ℓ Pt] =>
        pbaEsInv ℓ qep' q Pt (q - (m + 1)) (envHd ρ).1.1 ∧
        envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc tq) ∧
        envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (peC (redPRNGAuthBucketHybridProg (q + 1) (fig8Bmax q) 1 qep' maxForwardJumps tL t :
        PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).handle)
      (fun _ y => pbaEsInv ℓ qep' q Pt (q - m) y.2.1.1 ∧ fig8HandleOutOK q n y.1 ∧
        ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) y.1) (fig8XS ℓ n q) := by
  let k := q - (m + 1); have hk : k < q := by omega
  have hk_le : k ≤ q := Nat.le_of_lt hk; have hk_sub : q - m = k + 1 := by omega
  have h1 : Fits w 1 := fits_small_of_hw64 hWin.1 (by decide)
  have hf := engineFits_of_ramWidthOK (ℓ := ℓ) (n := n) (qep := qep) (π := { auth := true, tL := tL, tStar := 0 })
    hWin hW hqep' hk_le (Nat.zero_le _) htL_le
  let Btr := 3250000 * (q + 1) + 55000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ)
  let Brc := k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 3250000 * (q + 1) + 33250000 +
    prngFsRecvBudget ℓ n + (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000))
  let Btop := max Btr Brc
  have hRHF := pba_forgedRH hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt hk_le tL t hqep1 htL3 ht0 htH
  have hRHM := pba_mainRH hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt hk_le tL t hqep1 htL3 htH
  have hOps := prngNonFsOps (ℓ := ℓ) hWin hLawfulPt C K idOf Dh encPt encT decT lam q hPt
  have hBody : PSOK (fun ρ : EnvP [PbaStage2EsTy ℓ Pt, PrngSMQ ℓ Pt] =>
        pbaEsInv ℓ qep' q Pt k (envHd ρ).1.1 ∧ envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc tq) ∧
        envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (peC (redPRNGAuthBucketHybridProg (q + 1) (fig8Bmax q) 1 qep' maxForwardJumps tL t :
        PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).handle)
      (fun _ out => ImplOutP (fun st => pbaEsInv ℓ qep' q Pt (k + 1) st.1.1)
        k 512 (fig8Bmax q) fig8CtOK (fig8RrMsgOK q ℓ n) (fig8PsOK q) out) Btop := by
    dsimp only [redPRNGAuthBucketHybridProg]
    refine sessOK_le₀ (Nat.zero_add Btop).le (cpaMB_let₀ (a := .prod (PbaEsTy ℓ Pt) (PbaRestT ℓ Pt)) Btop
      (Qa := fun _ z => pbaEsInv ℓ qep' q Pt k z.1 ∧ z.2.2.2 = adaptQVal ((fig8SmCodec ℓ Pt).qenc tq))
      (cpaMB_noOp₀ _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
        (fun ρ h _ => by rcases ρ with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨_, _⟩⟩; exact ⟨h.1, h.2.1⟩)) ?_)
    refine exposeGoalP ?_; intro Ptop
    have hQ : PSOK Ptop (peE (.snd (.snd (.snd (.var .zero)))))
        (fun _ (qv : CSMQ ℓ Pt) => match qv with
          | .inl (.inl (.inl (.inl x))) => fig8MsgOK x.2.1 | .inl (.inl (.inl (.inr _))) => True
          | .inl (.inl (.inr (x : Bool × CHdrCt ℓ Pt))) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fig8WLen ℓ n
          | .inl (.inr (x : Bool × CHdrCt ℓ Pt)) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fig8WLen ℓ n
          | .inr _ => True) 0 :=
      cpaMB_noOp₀ _ rfl (fun _ _ _ => trivial) (fun ρ h _ => by
        rcases ρ with _ | ⟨⟨_, _, _, qv⟩, _⟩; have hq : qv = adaptQVal ((fig8SmCodec ℓ Pt).qenc tq) := h.2.2
        subst hq; have hB := adaptQVal_qenc_bounds hPt tq htq
        rcases hqv : adaptQVal ((fig8SmCodec ℓ Pt).qenc tq) with (((_ | _) | _) | _) | _ <;>
          simp only [hqv] at hB
        · exact hB.1
        · exact trivial
        · exact hB
        · exact hB
        · exact trivial)
    refine sessOK_le₀ (Nat.zero_add Btop).le (cpaMB_ite_u₀ Btop
      (cpaMB_noOp₀ _ rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) ?_ ?_)
    · refine pbaModeBranch_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt hk_le hqep' tL t
        htL_le htLFit ht0 htH (hooksPRNGBucketAuthForgedHdrC (q + 1) (fig8Bmax q) 1 qep' tL t)
        (fun {_} => rfl) (fun {_} => rfl) hRHF Btop (le_max_left _ _)
        (le_trans (by dsimp only [Brc]; omega) (le_max_right _ _)) (Nat.zero_le _)
        (prngBucketAuthForgedHdrRevealC tL)
        (fun hE ctxE pE vpE hh hctx _ hvp =>
          ((callPHook prngBucketAuthForgedHdrRevealC_sessOK) tL htH hh
            (hctx.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hvp).conseq (fun _ h => h)
            (fun _ _ _ ⟨_, _, hh', hvp', hy2, hst⟩ =>
              ⟨by rw [hy2]; exact pbaInvMono.hs_mono (Nat.le_succ k) hh',
               fun _ h1 => by obtain ⟨_, rfl⟩ := hst _ h1; exact psOK_of_vpInv hk_le hvp'⟩) (by omega))
        (fun _ h => h.2.1) hQ _ fun hPij => by
          have hIj := pbaInjectCall_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt hk_le
            hqep' tL htL_le (fun l hl => (htL3 l hl).2) _ hRHF hPij
          refine sessOK_le₀ (le_trans (by dsimp only [Brc]; omega) (le_max_right Btr Brc))
            (cpaMB_bind₀ 3250000 hIj ?_)
          refine exposeGoalP ?_; intro Pij2
          have hEqEp : PSOK Pij2 (peE (.eqN (.fst (.fst (.snd (.var (.succ .zero)))))
              (.add (vpTcurNat (pGet (cGsSt (esG (.fst (.var (.succ (.succ (.succ .zero))))))) (.fst (.var (.succ .zero))))) (.nat 1))))
              (fun _ _ => True) 0 :=
            cpaMB_noOp₀ _ rfl (fun ρ3 hp3 _ => by
              have hes0 := (hPij _ hp3.1).1.1
              rcases ρ3 with _ | ⟨_, _ | ⟨⟨pb, _⟩, _ | ⟨_, _ | ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩⟩⟩⟩; change Bool at pb
              refine ⟨trivial, exprFitsW_pGet_eval _ _ _ trivial trivial, h1, ?_⟩
              cases pb <;> exact lt_of_le_of_lt (Nat.add_le_add_right (by first | exact hes0.1.1 | exact hes0.2.1.1) 1) hf.hk)
              (fun _ _ _ => trivial)
          have hNotHon : PSOK Pij2 (peE (.not (isHonestHdrPRNGBucketE (esH (.fst (.var (.succ (.succ (.succ .zero))))))
              (.fst (.snd (.var (.succ .zero))))))) (fun _ _ => True) 3250000 :=
            (cpaMB_not₀ (((callPHook isHonestHdrPRNGBucketE_sessOK)
              (cpaMB_noOp₀ _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW, esH]) (fun _ _ _ => trivial))
              (cpaMB_noOp₀ _ rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
              (hOps.2.2.2.2.2.1 _)).conseq
              (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          have hWinEp :=
            (cpaMB_iteE_u₀ (cpaMB_and₀
                (pbaWinEpCond_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam
                  (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)) rfl
                  (fun _ => by simp only [compilePureAuxExpr, exprFitsW, cGsWin, esG]; exact ⟨trivial, trivial⟩))
                (cpaMB_and₀ hEqEp hNotHon))
              (cpaMB_noOp₀ (Q := fun _ _ => True) (.some (.fst (.fst (.snd (.var (.succ .zero)))))) rfl
                (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
              (cpaMB_noOp₀ (Q := fun _ _ => True) (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) rfl
                (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))).conseq
              (fun _ h => h) (fun _ _ _ _ => trivial) (by omega : 0 + (0 + 3250000) + max 0 0 ≤ 3250000)
          exact pbaIjRet_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam (fun _ h => h.2) hWinEp
    · refine pbaModeBranch_ok (Brev := 800000) hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt
        hk_le hqep' tL t htL_le htLFit ht0 htH (hooksPRNGBucketAuthMainC (q + 1) (fig8Bmax q) 1 qep' tL t)
        (fun {_} => rfl) (fun {_} => rfl) hRHM Btop (le_max_left _ _)
        (le_trans (by dsimp only [Brc]; omega) (le_max_right _ _))
        (le_trans (by dsimp only [Btr, prngFsSendBudget]; omega) (le_max_left _ _))
        (prngBucketAuthRevealC tL)
        (fun hE ctxE pE vpE hh hctx _ hvp =>
          pba_mainReveal_cb hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt hk_le tL htLFit htH
            hE ctxE pE vpE hh hctx hvp)
        (fun _ h => h.2.1) hQ _ fun hPij => by
          have hIj := (pbaInjectCall_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt hk_le
            hqep' tL htL_le (fun l hl => (htL3 l hl).2) _ hRHM hPij).conseq
            (fun _ h => h) (fun _ _ _ h => h) (le_trans (by dsimp only [Brc]; omega) (le_max_right Btr Brc))
          refine sessOK_le₀ (Nat.add_zero Btop).le (cpaMB_bind₀ 0 hIj ?_)
          refine exposeGoalP ?_; intro Pij2
          refine pbaIjRet_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam (fun _ h => h.2)
            ((cpaMB_iteE_u₀ (P := Pij2)
              (pbaWinEpCond_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam
                (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)) rfl
                (fun _ => by simp only [compilePureAuxExpr, exprFitsW, cGsWin, esG]; exact ⟨trivial, trivial⟩))
              (cpaMB_noOp₀ (Q := fun _ _ => True) (.some (.fst (.fst (.snd (.var (.succ .zero)))))) rfl
                (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
              (cpaMB_noOp₀ (Q := fun _ _ => True) (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) rfl
                (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))).conseq
              (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))
  have hBnd := prng_step_budget_le (n := n) hℓ hk_le
  exact (sessOK_withValFitsW hBody).conseq (fun _ h => h)
    (fun _ y _ ⟨⟨hes', h1, h2, h3, h4, h5⟩, hvf⟩ =>
      ⟨by rw [hk_sub]; exact hes', fig8HandleOutOK_of_lt hk h1 h2 h3 h4 h5, hvf.1⟩)
    (le_trans hBnd.2.2 hBnd.1)

private theorem redPRNGAuth_coreFin_ok {qep' t : ℕ} {tL : Option ℕ}
    (hL : Fits w (q + 1)) (hΔ : Fits w (2 + 1))
    (htLFit : ∀ l, tL = some l → Fits w l) (htLΔ : ∀ l, tL = some l → Fits w (l + (2 + 1))) :
    PSOK (fun ρ : EnvP [PbaStage2EsTy ℓ Pt, (.bool : Ty (Fig8CkaSig ℓ Pt))] =>
        True ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (peC (redPRNGAuthBucketHybridProg (q + 1) (fig8Bmax q) 1 qep' maxForwardJumps tL t :
        PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).finish)
      (fun _ _ => True) fig8XF := by
  dsimp only [redPRNGAuthBucketHybridProg]
  refine sessOK_le₀ (by dsimp only [fig8XF]; omega) (cpaMB_let₀ 0
    (Qa := fun _ (_ : _ × Option ℕ) => True)
    (cpaMB_noOp₀ _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)) ?_)
  refine sessOK_le₀ (Nat.zero_add 0).le (cpaMB_caseOpt₀ 0 (fun _ (_ : ℕ) => True)
    (cpaMB_noOp₀ (Q := fun _ _ => True) (.snd (.var .zero)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (fun _ _ _ _ => trivial)
    (cpaMB_ret₀ (cpaMB_noOp₀ (.bool false) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))) ?_)
  refine exposeGoalP ?_; intro Pfin2
  have htLo : PSOK Pfin2 (peE (optNatLit tL)) (fun _ o => ∀ l, o = some l → Fits w (l + (2 + 1))) 0 :=
    cpaMB_noOp₀ (optNatLit tL) (by cases tL <;> rfl)
      (fun _ _ _ => by cases tL with | none => exact trivial | some l => exact htLFit l rfl)
      (fun _ _ _ => by cases tL with | none => intro _ h; cases h | some l0 => intro l hl; injection hl with hl; subst hl; exact htLΔ l0 rfl)
  exact cpaMB_ret₀ ((cpaMB_and₀
    (cpaMB_noOp₀ (.and (.not (esAbort (.fst (.var (.succ .zero))))) (cGsWin (esG (.fst (.var (.succ .zero))))))
      rfl (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, esAbort, cGsWin, esG]) (fun _ _ _ => trivial))
    ((callPEng cAuthOKE_sessOK) (q + 1) (2 + 1) hWin.1 hL hΔ htLo
      (cpaMB_noOp₀ (.var .zero) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (cpaMB_noOp₀ (esG (.fst (.var (.succ .zero)))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))

end PrngRegimeCore

/-! ## §4. Public Core Certs & Clamped `Fig8SimPkg` Witnesses (`#45`, `#46`) -/

public theorem redPRNGPriv_coreInit_sessOK {ℓ w qep' q i : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {tL : Option ℕ} (htStarFit : Fits w (⟨false, tL, i⟩ : Mode).tStar)
    (htHFit : Fits w (⟨false, tL, i⟩ : Mode).tH) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) ([.unit] : List (Ty (Fig8CkaSig ℓ Pt)))) =>
        envHd (envTl ρ) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (compilePureAuxComp
          ⟨fSortCKA ℓ Pt, (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).opMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro⟩
          (redPRNGPrivProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL i :
            PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).init))
      (fun _ (y : (mapTy (fSortCKA ℓ Pt) (.prod .unit (PrngEsTy ℓ Pt))).denote) =>
        EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK
          0 maxForwardJumps qep' 0 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2) 30000250 := by
  dsimp only [kitLiftC, redPRNGPrivProg]
  have hOps := prngNonFsOps (ℓ := ℓ) hWin hLawfulPt C K idOf Dh encPt encT decT lam q hPt
  let Pinit : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) ([.bool, .unit] : List (Ty (Fig8CkaSig ℓ Pt)))) → Prop :=
    fun ρ => envHd (envTl (envTl ρ)) = (idOf .A, idOf .B) ∧ True
  have hInit := (initPRNGEStateC_sessOK (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt)
    (hw0 := pos_of_ramWordWindow hWin) (ckaInitA := (dhSchemeFb Dh).initA)
    (ckaInitB := (dhSchemeFb Dh).initB) (ckaSend := (dhSchemeFb Dh).send)
    (ckaReceive := (dhSchemeFb Dh).receive) (prngInit := (rootPRNG C.F encPt).init)
    (prngUp := (rootPRNG C.F encPt).up)
    (fsInitSender := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).initSender)
    (fsInitReceiver := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).initReceiver)
    (fsSend := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).send)
    (fsReceive := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).receive)
    (eqT := @BEq.beq _ instBEqOfDecidableEq) (eqI := @BEq.beq _ instBEqOfDecidableEq)
    (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
    (lamSrc := lam) (defaultE := default) (sampKR := $ᵗ (BitVec 256)) (sampKC := $ᵗ (BitVec 256))
    (sampCCoins := $ᵗ (BitVec 256)) (sampI := $ᵗ Pt) (sampK := $ᵗ (BitVec 256))
    (prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)) ⟨false, tL, i⟩ htStarFit htHFit
    (FsInitSPost := fun _ _ s => s.2 = 0) (FsInitRPost := fun _ _ s => s.2.1 = 0 ∧ s.2.2 = [])
    (P := Pinit)
    (cpaMB_noOp₀ (I := prngTargetIface ℓ Pt) (I₁ := PrngShallowIface ℓ Pt)
      (sMac := (prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).sampMacro)
      (qMac := (prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).queryMacro)
      (P := Pinit)
      (.var .zero : Expr _ ([.bool, .unit] : List (Ty (Fig8CkaSig ℓ Pt))) .bool) rfl
      (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
    (prngSamp_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .kc)
    (hOps.2.2.2.2.1 _) (hOps.1 _) (ckaInitBExpr_ok _)
    (fsInitSendExpr_ok hWin.1 _) (fsInitRecvExpr_ok hWin.1 _) (hOps.2.2.2.1 _)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .process)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .challPrng)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .challPrf)
    (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .corr)).conseq
    (Q' := fun _ (y : (mapTy (fSortCKA ℓ Pt) (PrngEsTy ℓ Pt)).denote) => prngEsInv ℓ qep' q Pt 0 y)
    (B' := 30000000)
    (fun _ h => h) (fun _ _ _ hor => ⟨initCgsInv_of_or (qep' := qep') (q := q) hor, trivial⟩)
    (by dsimp only; omega)
  exact sessOK_le₀ (by omega)
    (cpaMB_bind₀ (I := prngTargetIface ℓ Pt) (I₁ := PrngShallowIface ℓ Pt)
      (sMac := (prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).sampMacro)
      (qMac := (prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)).queryMacro) (30000000 + 0)
      (prngSampBit_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt)
          (cpaMB_bind₀ 0 hInit
            (cpaMB_ret₀ (cpaMB_noOp₀ (.pair .unit (.var .zero)) rfl
              (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW])
              (fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP.2)))))

public theorem redPRNGPriv_coreHandle_sessOK {ℓ w n qep q qep' i m : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {tL : Option ℕ} (hqep' : qep' ≤ q + 5) (hi_le : i ≤ qep' + 2)
    (htL_le : ∀ l, tL = some l → l ≤ qep' + 2)
    (htStarFit : Fits w (⟨false, tL, i⟩ : Mode).tStar)
    (htHFit : Fits w (⟨false, tL, i⟩ : Mode).tH)
    (hm : m < q) (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [PrngEsTy ℓ Pt, PrngSMQ ℓ Pt]) =>
        EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK
          0 maxForwardJumps qep' (q - (m + 1)) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) (envHd ρ) ∧
        envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) ∧
        envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (compilePureAuxComp
          ⟨fSortCKA ℓ Pt, (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).opMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).sampMacro,
            (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).queryMacro⟩
          (redPRNGPrivProg (q + 1) (prngBmax q) 1 qep' maxForwardJumps tL i :
            PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).handle))
      (fun _ (y : (mapTy (fSortCKA ℓ Pt) (.prod (PrngSMR ℓ Pt) (PrngEsTy ℓ Pt))).denote) =>
        EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost prngHsOK
          0 maxForwardJumps qep' (q - m) (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) y.2 ∧
        prngHandleOutOK q n y.1 ∧ ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) y.1) (fig8XS ℓ n q) := by
  dsimp only [kitLiftC, redPRNGPrivProg]
  let mo : Mode := ⟨false, tL, i⟩; let k := q - (m + 1)
  have hk : k < q := by omega
  have hk_le : k ≤ q := Nat.le_of_lt hk; have hk_sub : q - m = k + 1 := by omega
  have hf := engineFits_of_ramWidthOK (ℓ := ℓ) (n := n) (qep := qep) (π := mo.policy) hWin hW hqep' hk_le hi_le htL_le
  have hio := fits_fig8_io_bundle (qep := qep) hWin hℓ hW
  have qb := prngQB (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT lam hPt
  have hLit := pureOp_lit_bounds_of_primQB qb
  have hOps := prngNonFsOps (ℓ := ℓ) hWin hLawfulPt C K idOf Dh encPt encT decT lam q hPt
  let MB := prngMkBnd ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)
  let P0 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) [PrngEsTy ℓ Pt, PrngSMQ ℓ Pt]) → Prop :=
    fun ρ => prngEsInv ℓ qep' q Pt k (envHd ρ) ∧
      envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) ∧
      envHd (envTl (envTl ρ)) = (idOf .A, idOf .B)
  have h0 := implEC_sessOK (I := prngTargetIface ℓ Pt) (I₁ := PrngShallowIface ℓ Pt)
    (hw0 := pos_of_ramWordWindow hWin) (A := prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (Wd := prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
    (sMac := MB.sampMacro) (qMac := MB.queryMacro)
    (γOK := fun _ _ => True) (svOK := fun _ _ => True) (ssvOK := fig8SsvOK) (rsvOK := fig8RsvOK)
    (rsvCost := fig8RsvCost) (hsOK := prngHsOK) (rsvInit := 0) (rsvStep := maxForwardJumps)
    (hooksPRNGC (fig8Bmax q) mo) (q + 1) (2 + 1) qep' maxForwardJumps (modeCfgEC _ mo) mo.policy
    (k := k) (rawCap := fig8RawCap ℓ) (mCap := fig8MCap ℓ) (ptCap := 512) (wPtCap := 512)
    (wLen := fig8WLen ℓ n) (Bmax := fig8Bmax q)
    (Btr := 52000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ))
    (Bch := 52000000 + max (50000 + 10000 + 10000) (prngFsSendBudget ℓ))
    (Bdl := k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 11000000 + prngFsRecvBudget ℓ n +
      (10000 + (87 * ℓ + 2600000) + 10000 + (87 * ℓ + 2600000) + (130 * ℓ + 10000)))
    (Bij := k * (3250000 + (44 * ℓ + 130000) + 10000 + 10000) + 11000000 + prngFsRecvBudget ℓ n)
    (Bcr := 0)
    (rOK := fun _ => True) (mOK := fig8MsgOK) (ctOK := fig8CtOK) (rrMsgOK := fig8RrMsgOK q ℓ n) (psOK := fig8PsOK q)
    (fun _ _ hes hx => (transmitEC_sessOK prngInvMono (hooksPRNGC (fig8Bmax q) mo) hf
      (hsMid := prngHsOK (k + 1)) (fun _ _ => trivial) (fun _ _ => trivial) hLit.1 hLit.2.1 hLit.2.2.1
      (pairOK := fun _ => True) trivial (Nat.zero_le _) (fun _ hm => hm)
      (fun _ hc => hc)
      (prng_startSend_cb (ℓ := ℓ) (q := q) (qep' := qep') (k := k) hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt mo htStarFit htHFit)
      (prng_fsSend_cb (ℓ := ℓ) (q := q) (qep' := qep') (k := k) hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le)
      hes hx).conseq (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega))
    (fun _ _ hes hx => (challEC_sessOK prngInvMono (hooksPRNGC (fig8Bmax q) mo) (modeCfgEC _ mo) hf
      (hsMid := prngHsOK (k + 1)) (fun _ _ => trivial) (fun _ _ => trivial) hLit.1 hLit.2.1 hLit.2.2.1
      (pairOK := fun _ => True) (fun _ _ _ _ => trivial) (Nat.zero_le _) (fun _ hm => hm) (fun _ hc => hc)
      (fun _ he => modeCfgEC_challOKE_sessOK mo htStarFit he)
      (fun _ _ _ _ hb hm0 hm1 => modeCfgEC_challMsgE_sessOK mo hb hm0 hm1)
      (prng_startSend_cb (ℓ := ℓ) (q := q) (qep' := qep') (k := k) hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt mo htStarFit htHFit)
      (prng_fsSend_cb (ℓ := ℓ) (q := q) (qep' := qep') (k := k) hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le)
      hes hx).conseq (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega))
    (fun _ _ hes hx => (deliverEC_hsMid_sessOK prngInvMono (hooksPRNGC (fig8Bmax q) mo) (modeCfgEC _ mo) hf
      (hk_le.trans (q_le_fig8Bmax q)) (hsMid := prngHsOK k) (fun _ _ => trivial) (fun _ _ => trivial)
      hio.2.2.2.2.1 hio.2.2.2.2.2.1 hio.2.2.2.2.2.2 (fun p1 p2 _ _ => hOps.2.2.2.2.2.2 p1 p2)
      (fun x y hx' _ => bytesEq_ser_le_of_primQB hWin.1 qb x y hx')
      hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 hLit.2.2.2.1
      (fun x y _ hy' => bytesEq_msg_le_of_primQB hWin.1 qb x y hy') hLit.2.2.2.2.2.1
      (fun x y _ hy' => bytesEq_msg_le_of_primQB hWin.1 qb x y hy') hLit.2.2.2.2.2.2
      fig8RrMsgOK_split
      (prng_startRecv_cb (ℓ := ℓ) (q := q) (qep' := qep') (k := k) hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt mo htStarFit)
      (prng_fsRecv_cb (ℓ := ℓ) (q := q) (qep' := qep') (k := k) hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le)
      (prng_commit_cb (ℓ := ℓ) (q := q) (qep' := qep') (k := k) hWin hLawfulPt C K idOf Dh encPt encT decT lam mo)
      hes hx).conseq (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega))
    (fun _ _ hes hx => (injectEC_hsMid_sessOK prngInvMono (hooksPRNGC (fig8Bmax q) mo) (modeCfgEC _ mo) hf
      (hsMid := prngHsOK k) (fun _ _ => trivial) (fun _ _ => trivial) hio.2.2.2.2.1
      (fun p1 p2 _ _ => hOps.2.2.2.2.2.2 p1 p2) (fun x y hx' _ => bytesEq_ser_le_of_primQB hWin.1 qb x y hx')
      hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 fig8RrMsgOK_split
      (fun _ he => modeCfgEC_injectFullE_sessOK mo htStarFit he)
      (prng_startRecv_cb (ℓ := ℓ) (q := q) (qep' := qep') (k := k) hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt mo htStarFit)
      (prng_fsRecv_cb (ℓ := ℓ) (q := q) (qep' := qep') (k := k) hWin hLawfulPt C K idOf Dh encPt encT decT lam hℓ hW hPt mo hk_le)
      (prng_commit_cb (ℓ := ℓ) (q := q) (qep' := qep') (k := k) hWin hLawfulPt C K idOf Dh encPt encT decT lam mo)
      hes hx).conseq (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega))
    (fun _ _ hes hx => (corrEC_sessOK prngInvMono (hooksPRNGC (fig8Bmax q) mo) hf
      (prng_reveal_cb (ℓ := ℓ) (q := q) (qep' := qep') (k := k) hWin hLawfulPt C K idOf Dh encPt encT decT lam mo hk_le)
      hes hx).conseq (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega))
    (P := P0) (es := .var .zero) (q := .var (.succ .zero))
    (cpaMB_noOp₀ (P := P0) (.var .zero) rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])
      (fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP.1))
    (cpaMB_noOp₀ (P := P0) (.var (.succ .zero)) rfl (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW])
      (fun ρ hP _ => by
        rcases ρ with _ | ⟨_, _ | ⟨qv, _⟩⟩; have hq : qv = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) := hP.2.1
        subst hq; exact adaptQVal_qenc_bounds hPt t ht))
  have hBnd := prng_step_budget_le (n := n) hℓ hk_le
  exact (sessOK_withValFitsW h0).conseq (fun _ h => h)
    (fun _ y _ ⟨⟨hes', h1, h2, h3, h4, h5⟩, hvf⟩ =>
      ⟨by rw [hk_sub]; exact hes', fig8HandleOutOK_of_lt hk h1 h2 h3 h4 h5, hvf.1⟩)
    ((Nat.zero_add _).le.trans (le_trans hBnd.2.1 hBnd.1))

private noncomputable def active_redPRNGPriv_pkg {ℓ w n qep q qep' i : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {tL : Option ℕ} (hqep' : qep' ≤ q + 5) (hi : i < qep' + 1)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (prngCertAns C K Dh encPt encT decT lam) (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redPRNGPriv tL i) := by
  have hB := fits_fig8Bmax_head hWin hW; have hB_eq := fig8Bmax_eq q
  have htL_lt := opt_tL_le_of_admissible (by decide) htL
  have htL_le : ∀ l, tL = some l → l ≤ qep' + 2 := fun l hl => by have := htL_lt l hl; omega
  have htH_le : healEpoch tL ≤ i + 3 := healEpoch_le_of_admissible htL
  have htStar : Fits w (⟨false, tL, i⟩ : Mode).tStar := lt_of_le_of_lt (show i ≤ _ by omega) hB
  have htH : Fits w (⟨false, tL, i⟩ : Mode).tH := lt_of_le_of_lt (show healEpoch tL ≤ _ by omega) hB
  have hL : Fits w (q + 1) :=
    Fig8RegimeSimCommon.fits_of_le_pow50_q hWin.1 hW (by have h1 : 1 ≤ 2 ^ 50 := (by decide); omega)
  have htL3 : ∀ l, tL = some l → Fits w (l + 3) := fun l hl =>
    Fig8RegimeSimCommon.fits_of_le_pow50_q hWin.1 hW (by have := htL_lt l hl; have h10 : 10 ≤ 2 ^ 50 := (by decide); omega)
  let R : PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q) :=
    redPRNGPrivProg (q + 1) (fig8Bmax q) 1 qep' maxForwardJumps tL i
  let M := prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)
  have hfin : GsuppFiniteAll _ _ := prngCertAns_gsuppFiniteAll (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hLawfulPt
    (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin))
  exact mkFig8ActiveSimPkg hWin hℓ hW C K Dh encPt encT decT lam hfin
    (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) hPt idOf
    M.opMacro M.sampMacro M.queryMacro R
    (by have h := redOps_compilePrngAtomic idOf (fig8Bmax q) R; dsimp only [Computational.Proofs.SessionCostedFig8.Bundles.compilePrngAtomic, Computational.Proofs.ReductionDsl.MacroLift.guardRed] at h; simp only [hℓ, ↓reduceIte] at h; exact h)
    (prngEsInv ℓ qep' q Pt) 30000250 (by dsimp only [fig8XI]; omega)
    (by
      rw [liftReC_eq_kitLiftC, ← prngSiteD_eq hWin hLawfulPt C K Dh encPt encT decT lam]
      exact redPRNGPriv_coreInit_sessOK (ℓ := ℓ) (qep' := qep') (q := q) hWin hLawfulPt hPt C K idOf Dh encPt encT decT lam htStar htH)
    (fun m hm t ht => by
      rw [liftReC_eq_kitLiftC, ← prngSiteD_eq hWin hLawfulPt C K Dh encPt encT decT lam]
      exact redPRNGPriv_coreHandle_sessOK hWin hℓ hW hLawfulPt hPt C K idOf Dh encPt encT decT lam hqep' (by omega) htL_le htStar htH hm t ht)
    (by
      rw [← prngSiteD_eq hWin hLawfulPt C K Dh encPt encT decT lam]
      exact redPRNGPriv_coreFin_ok (ℓ := ℓ) (qep' := qep') (q := q) (i := i) hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt
        hL (fits_small_of_hw64 hWin.1 (by decide)) htStar htL3)

private noncomputable def active_redPRNGAuth_pkg {ℓ w n qep q qep' t : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {tL : Option ℕ} (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) :
    Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (prngCertAns C K Dh encPt encT decT lam) (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT idOf lam qep' q).redPRNGAuth tL t) := by
  have hB := fits_fig8Bmax_head hWin hW; have hB_eq := fig8Bmax_eq q
  have htL_lt := opt_tL_le_of_admissible (by decide) htL
  have htL_le : ∀ l, tL = some l → l ≤ qep' + 2 := fun l hl => by have := htL_lt l hl; omega
  have htH_le : healEpoch tL ≤ qep' + 1 + 3 := healEpoch_le_of_admissible htL
  have ht_lt : t < qep' + 2 := (Finset.mem_Ico.mp ht).2
  have hL : Fits w (q + 1) := lt_of_le_of_lt (by omega) hB
  have hL1 : Fits w (q + 1 + 1) := lt_of_le_of_lt (by omega) hB
  have hqep1 : Fits w (qep' + 1) := lt_of_le_of_lt (by omega) hB
  have ht0 : Fits w t := lt_of_le_of_lt (by omega) hB
  have htH : Fits w (healEpoch tL) := lt_of_le_of_lt (by omega) hB
  have htLFit : ∀ l, tL = some l → Fits w l := fun l hl => lt_of_le_of_lt (by have := htL_lt l hl; omega) hB
  have htL3 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 3) :=
    fun l hl => ⟨htLFit l hl, lt_of_le_of_lt (by have := htL_lt l hl; omega) hB⟩
  let R : PrngCostedRed ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q) :=
    redPRNGAuthBucketHybridProg (q + 1) (fig8Bmax q) 1 qep' maxForwardJumps tL t
  let M := prngMB ℓ Pt C Dh encPt encT idOf lam (fig8Bmax q)
  have hfin : GsuppFiniteAll _ _ := prngCertAns_gsuppFiniteAll (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hLawfulPt
    (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin))
  have hOps := prngNonFsOps (ℓ := ℓ) hWin hLawfulPt C K idOf Dh encPt encT decT lam q hPt
  exact mkFig8ActiveSimPkg hWin hℓ hW C K Dh encPt encT decT lam hfin
    (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) hPt idOf
    M.opMacro M.sampMacro M.queryMacro R
    (by have h := redOps_compilePrngAtomic idOf (fig8Bmax q) R; dsimp only [Computational.Proofs.SessionCostedFig8.Bundles.compilePrngAtomic, Computational.Proofs.ReductionDsl.MacroLift.guardRed] at h; simp only [hℓ, ↓reduceIte] at h; exact h)
    (fun k s => pbaEsInv ℓ qep' q Pt k s.1.1) (3250000 * (q + 1) + 35000250) (by dsimp only [fig8XI]; omega)
    (by
      rw [← prngSiteD_eq hWin hLawfulPt C K Dh encPt encT decT lam]
      dsimp only [R, redPRNGAuthBucketHybridProg]
      let Pinit : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) ([.bool, .unit] : List (Ty (Fig8CkaSig ℓ Pt)))) → Prop :=
        fun ρ => envHd (envTl (envTl ρ)) = (idOf .A, idOf .B) ∧ True
      have hInit := (initPRNGBucketAuthEStateC_sessOK (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K)
        (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
        (ckaInitA := (dhSchemeFb Dh).initA) (ckaInitB := (dhSchemeFb Dh).initB)
        (ckaSend := (dhSchemeFb Dh).send) (ckaReceive := (dhSchemeFb Dh).receive)
        (prngInit := (rootPRNG C.F encPt).init) (prngUp := (rootPRNG C.F encPt).up)
        (fsInitSender := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).initSender)
        (fsInitReceiver := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).initReceiver)
        (fsSend := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).send)
        (fsReceive := (fsAtomicB C ℓ encT idOf (fig8Bmax q)).receive)
        (eqT := @BEq.beq _ instBEqOfDecidableEq) (eqI := @BEq.beq _ instBEqOfDecidableEq)
        (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
        (lamSrc := lam) (defaultE := default) (sampKR := $ᵗ (BitVec 256)) (sampKC := $ᵗ (BitVec 256))
        (sampCCoins := $ᵗ (BitVec 256)) (sampI := $ᵗ Pt) (sampK := $ᵗ (BitVec 256)) M
        (q + 1) tL t ht0 htH hL hL1 (FsInitSPost := fun _ _ s => s.2 = 0)
        (FsInitRPost := fun _ _ s => s.2.1 = 0 ∧ s.2.2 = []) (P := Pinit)
        (cpaMB_noOp₀ (I := prngTargetIface ℓ Pt) (I₁ := PrngShallowIface ℓ Pt)
          (sMac := M.sampMacro) (qMac := M.queryMacro) (P := Pinit)
          (.bool false : Expr _ ([.bool, .unit] : List (Ty (Fig8CkaSig ℓ Pt))) .bool) rfl
          (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
        (prngSamp_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .kc)
        (hOps.2.2.2.2.1 _) (hOps.1 _) (ckaInitBExpr_ok _)
        (fsInitSendExpr_ok hWin.1 _) (fsInitRecvExpr_ok hWin.1 _) (hOps.2.2.2.1 _)
        (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .process)
        (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .challPrng)
        (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .challPrf)
        (prngQry_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .corr)
        (hOps.2.2.2.2.2.1 _) (prngSamp_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt .k)).conseq
        (Q' := fun _ (y : (mapTy (fSortCKA ℓ Pt) (PbaEsTy ℓ Pt)).denote) => pbaEsInv ℓ qep' q Pt 0 y)
        (B' := 3250000 * (q + 1) + 35000000)
        (fun _ h => h) (fun _ _ _ ⟨hlen, hor⟩ => ⟨initCgsInv_of_or (qep' := qep') (q := q) hor, hlen⟩)
        (by dsimp only [pbaRootBudget]; omega)
      exact sessOK_le₀ (by clear * -; omega)
        (cpaMB_bind₀ (I := prngTargetIface ℓ Pt) (I₁ := PrngShallowIface ℓ Pt)
          (sMac := M.sampMacro) (qMac := M.queryMacro) (3250000 * (q + 1) + 35000000 + 0)
          (prngSampBit_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam hPt)
          (cpaMB_bind₀ 0 hInit (cpaMB_ret₀ (cpaMB_noOp₀ (.pair .unit (.pair (.pair (.var .zero) .none) (.var (.succ .zero)))) rfl
            (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]; exact ⟨trivial, ⟨trivial, trivial⟩, trivial⟩)
            (fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2))))))
    (fun m hm tq htq => by
      rw [← prngSiteD_eq hWin hLawfulPt C K Dh encPt encT decT lam]
      exact redPRNGAuth_coreHandle_ok hWin hLawfulPt C K idOf Dh encPt encT decT lam
        hℓ hW hPt hqep' hqep1 htL_le htLFit htL3 ht0 htH hm tq htq)
    (by
      rw [← prngSiteD_eq hWin hLawfulPt C K Dh encPt encT decT lam]
      exact redPRNGAuth_coreFin_ok (qep' := qep') (t := t) hWin hLawfulPt C K idOf Dh encPt encT decT lam hL
        (fits_small_of_hw64 hWin.1 (by decide)) htLFit (fun l hl => (htL3 l hl).2))

public section

/-- **Leaf #46 (`redPRNGPriv`) clamped `Fig8SimPkg`** at `Bmax = prngBmax q`. -/
noncomputable def clamped_redPRNGPriv_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i) :=
  mkFig8ClampedSimPkg hWin hℓ hW C K Dh encPt encT decT lam
    (prngCertAns_gsuppFiniteAll (ℓ := ℓ) hLawfulPt
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin)))
    (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) idA idB
    (fun F => F.redPRNGPriv tL i) (i < q + 4 + 1 + 1)
    (fun hlo => active_redPRNGPriv_pkg hWin hℓ hW hLawfulPt hPt C K (idsOf idA idB) Dh encPt encT decT lam (by omega) hi htL)
    rfl
    (fun hc => active_redPRNGPriv_pkg hWin hℓ hW hLawfulPt hPt C K (idsOf idA idB) Dh encPt encT decT lam (by omega) hc htL)

/-- **Leaf #45 (`redPRNGAuth`) clamped `Fig8SimPkg`** at `Bmax = prngBmax q`. -/
noncomputable def clamped_redPRNGAuth_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    Fig8SimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (prngCertAns C K Dh encPt encT decT lam)
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redPRNGAuth tL t) :=
  mkFig8ClampedSimPkg hWin hℓ hW C K Dh encPt encT decT lam
    (prngCertAns_gsuppFiniteAll (ℓ := ℓ) hLawfulPt
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin)))
    (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) idA idB
    (fun F => F.redPRNGAuth tL t)
    (tL ∈ admissibleLastLeakGuesses (2 + 1) (q + 4 + 1 + 1) ∧ t ∈ Finset.Ico (healEpoch tL) (q + 4 + 1 + 2))
    (fun hlo => active_redPRNGAuth_pkg hWin hℓ hW hLawfulPt hPt C K (idsOf idA idB) Dh encPt encT decT lam (by omega) htL ht)
    rfl
    (fun hc => active_redPRNGAuth_pkg hWin hℓ hW hLawfulPt hPt C K (idsOf idA idB) Dh encPt encT decT lam (by omega) hc.1 hc.2)

end

end Computational.Proofs.WordRAM.Session.Fig8RegimeSimPrng
