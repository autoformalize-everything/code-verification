/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFReachWFFs  -- proof-setup: allow-public-import re-exports OuterDFMultiFsCoreFit, DslRedWFit, and OuterDFDslFitHoles
import Computational.Proofs.WordRAM.ProofLibBridge
import Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter
import Computational.Proofs.WordRAM.Session.OuterDFReachWFSem
import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.OuterDFCongrW
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusSim
import Computational.Proofs.ReductionDsl.SM.DeliverForgeShifted
import Computational.Proofs.ReductionDsl.SM.DeliverForge
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesAdapters

/-!
# Unconditional Stage-2 Multi-Session FS-AEAD `DslRedWFit` & `OuterDFDslFitHoles` (`OuterDFReachWFFsCore`)

**Not trusted.** Discharges `OuterDFMultiFsCoreFit` (`b1_fit`, `b2_fit`, `unshifted_fit`,
`bucket_fit`) unconditionally under the standard WordRAM Session hypotheses (`RAMWordWindow`,
`hq32`, `RAMWidthOK`, `hPt`), yielding unconditional `v1SessionRedsHaltedClamped_B_fs_dslRedWFit`,
`v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit`, and `v1SessionRedsHaltedClamped_outerDFDslFitHoles`:

* **§1 Guarded multi-session router challenger & `compileFsMultiDFAtomic` combinator**: connects
  `OuterDFReachWFRouter.routerQueryMacro_step_raw` and `sharedWF_fs` to `MultiFsAnsWF` via
  `routerGuardedImpl`, reducing `DslRedWFit` on `compileFsMultiDFAtomic` to challenger-free
  `MemWFRed` on shallow multi-session programs.
* **§2 Challenger-free `MemWFRun` step invariant for costed multi-session SM engine & hooks**:
  unifies `MultiHooksOk` across `hooksFSMultiC` and `hooksFSMultiDFBucketPaperModeC` and steps
  `MultiGsInv` across all three Stage-2 shallow programs.
* **§3 Unconditional `outerDFMultiFsCoreFit` & `v1SessionRedsHaltedClamped_outerDFDslFitHoles`**.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction handlerImpl
  FSAEADTag atomicFig8Ops atomicSamplers fsaeadHeaderIface fig8SmCodecDF
  lpubV lpubOfV lctV lctOfV fsSendStV fsSendStOfV fsRrEnc fsRrDec)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun CKASort CKAOp CKASamp ckaSig ckaOps ckaSchemeOps ckaPsDec ckaSMCodec
  ckaSMCodecDF)
open CryptoGames.PRFPRNG (prngSig prngOps prngSMCodecDF FSHdrTag fsaeadHeaderAdIface)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult)
open CryptoGames.SM (RecvResult smRrDec partyDec pGet pSet posEpoch posIdx)
open CryptoGames.SM.Engine (Policy ConfigEC HooksC vpMk vpId vpRoot vpVS vpVR vpΓ vpTcur
  vpTcurNat vpSetVS vpSetVR cRecPos cRecMsg cRecCt cGsTy cGsMk cGsSt cGsB cGsWin cGsEpoch cGsIdx
  cGsTL cGsTrans cGsChall cGsComp cGsMaxAcc cGsLeaks cGsCorrs cGsSetWin cGsSetStP cGsInitE esTy
  esG esH esAbort esMk esSetG esSetH esSetAbort mkPartiesE realPartyE modeCfgEC cSafeChE cLeakE
  cEpMgmtE cRecordE cInTransitE cDeleteE cAcceptE cAfterCorrE vSendStep1C vSendC vRecvStep1C vRecvC
  commitEC transmitEC challEC deliverEC injectEC corrECPaper implECPaper implECDFPaper
  deliverForgeEC cAfterCorrShiftedE injectECB1 deliverForgeECB1 injectECGen deliverForgeECGen
  corrECShiftedPaper implECShiftedPaperGen implECDFShiftedPaperGen)
open CryptoGames.SM.Construction (Header Mode bucketParPaperAuthCfgEC fsaeadMultiHeaderAdIface
  fsMultiVpTy fsMultiHsTy fsMultiEsTy fsMultiDFBucketHsTy fsMultiDFBucketEsTy
  fsMultiDFBucketRedEsTy rangeListC rangeListC_eval foldr_update_apply unliftMultiEntryE
  unliftMultiVRE fsMultiStartSendC fsMultiStartRecvC fsMultiFsSendC fsMultiFsRecvC fsMultiCommitC
  fsMultiRevealC hooksFSMultiC initFSMultiEStateC redFSAuthDFPaperMultiProg unliftMultiDFEntryE
  unliftMultiDFVRE fsMultiDFBucketFsSendC fsMultiDFBucketCommitC fsMultiDFBucketRevealC
  fsMultiDFBucketPaperStartSendC fsMultiDFBucketPaperStartRecvC fsMultiDFBucketPaperMainStartRecvC
  fsMultiDFBucketPaperModeStartRecvC fsMultiDFBucketPaperFsRecvC fsMultiDFBucketForgedHdrRevealC
  fsMultiDFBucketModeRevealC hooksFSMultiDFBucketPaperModeC initFSMultiDFBucketPaperEStateC
  bucketModeHandleDFPaperC redFSAuthDFPaperMultiBucketModeProg
  redFSAuthDFPaperMultiBucketModeProgGen)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32 lPubOf)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (FsG Fig8DFG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore

open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxRed
  compilePureAuxComp_queries_le)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb fsAtomicB RSReachB)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (lpubOfV_lpubV lpubV_lpubOfV lctOfV_lctV
  lctV_lctOfV fsSendStOfV_fsSendStV fsSendStV_fsSendStOfV fsRecvStOfV_fsRecvStV
  fsRecvStV_fsRecvStOfV fsRrDec_fsRrEnc)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedPaperMultiGenProg redFSAuthDFShiftedPaperMultiProg
  redFSAuthDFShiftedDir2PaperMultiProg)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envId1 envFst2 evalEnvMap
  substQueryComp_eval substQueryRed stateT_run_lift comp_renameM_queries routerStTy
  initRouterStExpr routerQueryMacro toFsTag fsaeadMultiAtomicIface fsMultiPureAuxBundle
  compileFsMultiDFAtomic)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval (dslRouterImpl)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrOfQ fsHdrAnsBack)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fsAnsCap sharedWF_fs sharedWF_df
  sharedWF_df_dflt sessQueryMaxF8 sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (ImplWFit WFits)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit OuterDFDslFitHoles)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (dfQueryFit optRsSkipCount
  sharedWF_df_default sharedWF_df_tr_of_len sharedWF_df_ch_of_fs_len
  sharedWF_df_dl_some sharedWF_df_ij_some sharedWF_df_df_some sharedWF_df_cr_some)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFSem (support_simulateQ_implWFit
  dfQueryFit_dl_ser_le dfQueryFit_ij_ser_le dfQueryFit_df_ser_le
  encode_some_msg_len_of_lPubOf encode_some_lct_len_of_ser_le encode_some_default_lct_le
  fsAtomicB_send_wf_bounds fsAtomicB_receive_wf_bounds)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter (RouterStInv RouterRawAns
  routerQueryMacro_eval_same routerQueryMacro_step_raw)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFFs (OuterDFMultiFsCoreFit
  dslRedWFit_ckaCoinBranchDFRed dslRedWFit_compilePureAuxRed_fsMulti
  dslRedWFit_compileFsMultiDFAtomic_of_subst
  v1SessionRedsHaltedClamped_B_fs_dslRedWFit_of_core
  v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit_of_core
  v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core)

private abbrev mOps (ℓ B0 : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) :=
  fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0

private abbrev mIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private abbrev mCodec (ℓ : ℕ) (Pt : Type) :=
  prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev mVpTy (ℓ : ℕ) (Pt : Type) :=
  fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev mVpDen (ℓ : ℕ) (Pt : Type) : Type := (mVpTy ℓ Pt).denote

private abbrev mGsDen (ℓ : ℕ) (Pt : Type) : Type := (cGsTy (mVpTy ℓ Pt)).denote

private abbrev mRecTy (ℓ : ℕ) (Pt : Type) :=
  @CryptoGames.SM.Engine.cRecTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev mHooks (ℓ B0 : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (hsT : Ty _) :=
  HooksC (mOps ℓ B0 Pt C Dh encPt encT idOf lam) (mIface ℓ Pt)
    (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT

/-! ## 1. Guarded Multi-Session Router Challenger & `compileFsMultiDFAtomic` Combinator -/

section RouterBridge

private abbrev CtAnsOk (ℓ : ℕ) (ans : Option (ℕ × LibsignalCiphertextWithSalt32)) : Prop :=
  ∀ e, ans = some e → e.1 < 2 ^ 60 ∧ (BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25

private abbrev RecvAnsOk (ℓ n : ℕ) (eIn : ℕ × LibsignalCiphertextWithSalt32)
    (ans : Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ))) : Prop :=
  9 * eIn.2.1.1.length ≤ sessQueryMaxF8 ℓ n →
  ∀ i optPm, ans = some (.accepted i optPm) →
    i < 2 ^ 60 ∧ ∀ pm, optPm = some pm →
      (BitCodec.encode (some pm)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25

/-- Multi-session FS-AEAD answer predicate guaranteed by `dslRouterImpl` + `sharedWF_fs`. -/
private def MultiFsAnsWF {Pt : Type} (ℓ n : ℕ) :
    (fq : (FsG Pt ℓ).Domain) → (FsG Pt ℓ).Range fq → Prop
  | .inl (.inl (.inl (.inl (.inl _)))), ans => CtAnsOk ℓ ans
  | .inl (.inl (.inl (.inl (.inr _)))), ans => CtAnsOk ℓ ans
  | .inl (.inl (.inl (.inr ()))), ans => ∀ ss, ans = some ss → ss.lastIndex < 2 ^ 60
  | .inl (.inl (.inr ())), _ => True
  | .inl (.inr (_, eIn)), ans => RecvAnsOk ℓ n eIn ans
  | .inr (_, eIn), ans => RecvAnsOk ℓ n eIn ans

private abbrev WF_M (ℓ n : ℕ) {Pt : Type} :
    (t : (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Domain) →
      (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Range t → Prop :=
  fun ⟨_, fq⟩ ans => MultiFsAnsWF ℓ n fq ans

private def fsRangeDefault {Pt : Type} {ℓ : ℕ} :
    (fq : (FsG Pt ℓ).Domain) → (FsG Pt ℓ).Range fq
  | .inl (.inl (.inl (.inl (.inl _)))) => none
  | .inl (.inl (.inl (.inl (.inr _)))) => none
  | .inl (.inl (.inl (.inr ()))) => none
  | .inl (.inl (.inr ())) => none
  | .inl (.inr _) => none
  | .inr _ => none

private theorem multiFsAnsWF_default {Pt : Type} (ℓ n : ℕ) (fq : (FsG Pt ℓ).Domain) :
    MultiFsAnsWF ℓ n fq (fsRangeDefault fq) := by
  rcases fq with (((((_ | _) | ⟨⟩) | ⟨⟩) | _) | _) <;>
    simp [MultiFsAnsWF, fsRangeDefault, CtAnsOk, RecvAnsOk]

/-- Any external `sharedWF_fs` answer on session `sIdx = j` satisfies `MultiFsAnsWF`. -/
private theorem sharedWF_fs_imp_multiFsAnsWF {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {fq : (FsG Pt ℓ).Domain} {ans : (FsG Pt ℓ).Range fq}
    (hFs : sharedWF_fs Pt ℓ w n q fq ans) :
    MultiFsAnsWF ℓ n fq ans := by
  have h58_60 : (2 : ℕ) ^ 58 < 2 ^ 60 := by bound_solve
  rcases fq with (((((⟨hdr, pub, m⟩ | ⟨hdr, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩) | ⟨⟩) | ⟨⟩) |
    ⟨hdr, eIn⟩) | ⟨hdr, eIn⟩)
  · intro e he; subst he
    have hLen := hFs.2.1; dsimp only [fsHdrOfQ, fsAnsCap] at hLen
    have hFs' := hFs
    rw [show (pub, m) = (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pub), m) from by simp] at hFs'
    have hNat := hFs'.2.2 .tr (hdr, (lpubV pub, m)) rfl
    dsimp only [fsHdrAnsBack, Option.map, lctV, NatLeavesLt] at hNat
    exact ⟨lt_trans hNat.1 h58_60, hLen⟩
  · intro e he; subst he
    have hLen := hFs.2.1; dsimp only [fsHdrOfQ, fsAnsCap] at hLen
    have hFs' := hFs
    rw [show ((pub0, m0), (pub1, m1)) = ((lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pub0), m0),
        (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pub1), m1)) from by simp] at hFs'
    have hNat := hFs'.2.2 .ch (hdr, ((lpubV pub0, m0), (lpubV pub1, m1))) rfl
    dsimp only [fsHdrAnsBack, Option.map, lctV, NatLeavesLt] at hNat
    exact ⟨lt_trans hNat.1 h58_60, hLen⟩
  · intro ss hss; subst hss
    have hNat := hFs.2.2 .cs () rfl
    dsimp only [fsHdrAnsBack, Option.map, fsSendStV, NatLeavesLt] at hNat
    exact lt_trans hNat.2 h58_60
  · exact trivial
  all_goals
    intro _ i optPm hacc; subst hacc
    have hLen := hFs.2.1; dsimp only [fsHdrOfQ, fsAnsCap] at hLen
    have hFs' := hFs
    rw [show eIn = lctOfV (ℓ := ℓ) (Pt := Pt) (lctV eIn) from by simp] at hFs'
    first
    | have hNat := hFs'.2.2 .dl (hdr, lctV eIn) rfl
    | have hNat := hFs'.2.2 .ij (hdr, lctV eIn) rfl
    dsimp only [fsHdrAnsBack, Option.map, fsRrEnc, NatLeavesLt] at hNat
    refine ⟨lt_trans hNat.1 h58_60, fun pm hpm => ?_⟩
    subst hpm
    change (true :: (true :: (BitCodec.encode i ++ BitCodec.encode (some pm)))).length ≤ _ at hLen
    bound_solve

section RouterParams

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
  (stage la : Bool) (j qR : ℕ)

/-- One query to `dslRouterImpl` simulated against an `ImplWFit (sharedWF_fs Pt ℓ w n q)` challenger
produces a `MultiFsAnsWF` answer and advances `RouterStInv` from `u` to `u + 1`. -/
private theorem dslRouterImpl_step_wfit [BitCodec Pt] {w n q : ℕ}
    (sIdx : ℕ) (fq : (FsG Pt ℓ).Domain)
    {σ : Type} {impl : QueryImpl (unifSpec + FsG Pt ℓ) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit (sharedWF_fs Pt ℓ w n q) impl Inv)
    {u : ℕ} (hu60 : (u + 1) * (maxForwardJumps + 1) < 2 ^ 60)
    {rSt : (routerStTy ℓ Pt).denote} (hrSt : RouterStInv ℓ Pt u rSt) {s : σ} (hs : Inv s)
    {out : ((FsG Pt ℓ).Range fq × (routerStTy ℓ Pt).denote) × σ}
    (hout : out ∈ support ((simulateQ impl
      ((dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inr ⟨sIdx, fq⟩)).run rSt)).run s)) :
    MultiFsAnsWF ℓ n fq out.1.1 ∧ RouterStInv ℓ Pt (u + 1) out.1.2 ∧ Inv out.2 := by
  have hu1_60 : u + 1 < 2 ^ 60 := by bound_solve [maxForwardJumps]
  by_cases hEq : sIdx = j
  · subst sIdx
    have hSame : ∀ (fq0 : (FsG Pt ℓ).Domain),
        (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inr ⟨j, fq0⟩)).run rSt =
          (query (spec := unifSpec + FsG Pt ℓ) (.inr fq0) >>= fun res => pure (res, rSt)) := by
      intro fq0
      rcases fq0 with (((((⟨hdr, pub, m⟩ | ⟨hdr, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩) | ⟨⟩) | ⟨⟩) |
        ⟨hdr, c⟩) | ⟨hdr, c⟩) <;>
      · dsimp only [dslRouterImpl, FsG, StateT.run_mk]
        erw [routerQueryMacro_eval_same]
        dsimp only [toFsTag, fsaeadHeaderIface]
        try rw [lpubOfV_lpubV]
        try rw [lpubOfV_lpubV]
        try rw [lctOfV_lctV]
        simp only [map_bind, bind_map_left, map_pure]
        refine bind_congr fun res => ?_
        cases res <;> simp [Prod.map, lctOfV_lctV]
    erw [hSame fq, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
    obtain ⟨⟨ans, s'⟩, hans, hPure⟩ := hout
    erw [simulateQ_query] at hans
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map] at hans
    erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hPure
    subst hPure
    obtain ⟨hFs, hs'⟩ := hFit.chal_fit fq s hs (ans, s') hans
    exact ⟨sharedWF_fs_imp_multiFsAnsWF hFs, hrSt.mono (Nat.le_succ u), hs'⟩
  · obtain ⟨hout1, hs'⟩ := support_simulateQ_implWFit hFit _ s hs out hout
    suffices ∀ (fq0 : (FsG Pt ℓ).Domain) (o0 : (FsG Pt ℓ).Range fq0 × (routerStTy ℓ Pt).denote),
        o0 ∈ support ((dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR
          (.inr ⟨sIdx, fq0⟩)).run rSt) →
        MultiFsAnsWF ℓ n fq0 o0.1 ∧ RouterStInv ℓ Pt (u + 1) o0.2 from
      ⟨(this fq out.1 hout1).1, (this fq out.1 hout1).2, hs'⟩
    intro fq0 o0 ho0
    have hCt : ∀ {optCv : Option (ReductionDsl.lctT (ℓ := ℓ) (Pt := Pt)).denote} {rSt'},
        RouterStInv ℓ Pt (u + 1) rSt' →
        (∀ cv, optCv = some cv →
          (lctOfV (ℓ := ℓ) (Pt := Pt) cv).1 ≤ u + 1 ∧
          (lctOfV (ℓ := ℓ) (Pt := Pt) cv).2.1.1.length ≤ 32 * (2 * (ℓ / 32) + 24)) →
        CtAnsOk ℓ (optCv.map (lctOfV (ℓ := ℓ) (Pt := Pt))) ∧ RouterStInv ℓ Pt (u + 1) rSt' :=
      fun {optCv _} hR' hRaw => ⟨fun e he => by
        rcases optCv with _ | cv
        · cases he
        · dsimp only [Option.map] at he; injection he with he; subst he
          obtain ⟨hIdx, hSer⟩ := hRaw cv rfl
          exact ⟨lt_of_le_of_lt hIdx hu1_60,
            encode_some_lct_len_of_ser_le (lt_of_le_of_lt hIdx hu1_60) hSer⟩, hR'⟩
    have hRecv : ∀ {c : ℕ × LibsignalCiphertextWithSalt32}
        {opt : Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ))} {rSt'},
        RouterStInv ℓ Pt (u + 1) rSt' →
        (∀ i optPm, opt = some (.accepted i optPm) →
          i ≤ (u + 1) * (maxForwardJumps + 1) ∧
          ∀ pm, optPm = some pm →
            lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) (lctV c)).2 = some pm.1) →
        RecvAnsOk ℓ n c opt ∧ RouterStInv ℓ Pt (u + 1) rSt' :=
      fun {c _ _} hR' hRaw => ⟨fun hser i optPm hacc => by
        obtain ⟨hi, hPub⟩ := hRaw i optPm hacc
        refine ⟨lt_of_le_of_lt hi hu60, fun ⟨pub, m⟩ hpm => ?_⟩
        have hp := hPub (pub, m) hpm; rw [lctOfV_lctV] at hp
        exact encode_some_msg_len_of_lPubOf m hp hser, hR'⟩
    rcases fq0 with (((((⟨hdr, pub, m⟩ | ⟨hdr, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩) | ⟨⟩) | ⟨⟩) |
      ⟨hdr, c⟩) | ⟨hdr, c⟩) <;>
    ( dsimp only [dslRouterImpl, FsG, StateT.run_mk] at ho0
      erw [support_map, Set.mem_image] at ho0
      obtain ⟨⟨opt, rSt'⟩, hy, rfl⟩ := ho0 )
    · obtain ⟨hR', hRaw⟩ := routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u
        hEq .tr (hdr, (lpubV pub, m)) hrSt hy
      exact hCt hR' hRaw
    · obtain ⟨hR', hRaw⟩ := routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u
        hEq .ch (hdr, ((lpubV pub0, m0), (lpubV pub1, m1))) hrSt hy
      exact hCt hR' hRaw
    · obtain ⟨hR', hRaw⟩ := routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u
        hEq .cs () hrSt hy
      exact ⟨fun ss hss => by
        rcases opt with _ | sv; · cases hss
        injection hss with hss; subst hss; have := hRaw sv rfl; omega, hR'⟩
    · exact ⟨trivial, (routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u
        hEq .cr () hrSt hy).1⟩
    · obtain ⟨hR', hRaw⟩ := routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u
        hEq .dl (hdr, lctV c) hrSt hy
      exact hRecv hR' hRaw
    · obtain ⟨hR', hRaw⟩ := routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u
        hEq .ij (hdr, lctV c) hrSt hy
      exact hRecv hR' hRaw

/-- Guarded stateful multi-session challenger composing `dslRouterImpl` with `impl` up to `2 * q`
queries (returning `none` past `2 * q`), satisfying `ImplWFit MultiFsAnsWF`. -/
private noncomputable def routerGuardedImpl (q : ℕ) {σ : Type}
    (impl : QueryImpl (unifSpec + FsG Pt ℓ) (StateT σ ProbComp)) :
    QueryImpl (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ))
      (StateT (((routerStTy ℓ Pt).denote × ℕ) × σ) ProbComp)
  | .inl u => StateT.mk fun ⟨ru, s⟩ =>
      (fun p => (p.1, (ru, p.2))) <$> (impl (.inl u)).run s
  | .inr ⟨sIdx, fq⟩ => StateT.mk fun ⟨⟨rSt, u⟩, s⟩ =>
      if u < 2 * q then
        (fun p => (p.1.1, ((p.1.2, u + 1), p.2))) <$>
          (simulateQ impl ((dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR
              (.inr ⟨sIdx, fq⟩)).run rSt)).run s
      else
        pure (fsRangeDefault fq, ((rSt, u), s))

private theorem routerGuardedImpl_wfit [BitCodec Pt] {w n q : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {σ : Type}
    {impl : QueryImpl (unifSpec + FsG Pt ℓ) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit (sharedWF_fs Pt ℓ w n q) impl Inv) :
    ImplWFit (WF_M ℓ n (Pt := Pt))
      (routerGuardedImpl C Dh encPt encT idOf lam stage la j qR q impl)
      (fun ⟨⟨rSt, u⟩, s⟩ => u ≤ 2 * q ∧ RouterStInv ℓ Pt u rSt ∧ Inv s) where
  coin_inv u := fun ⟨⟨rSt, cnt⟩, s⟩ ⟨hcnt, hrSt, hs⟩ p hp => by
    supp_norm [routerGuardedImpl]
    exact ⟨hcnt, hrSt, hFit.coin_inv u s hs _ ‹_›⟩
  chal_fit := fun ⟨sIdx, fq⟩ ⟨⟨rSt, cnt⟩, s⟩ ⟨hcnt, hrSt, hs⟩ p hp => by
    dsimp only [routerGuardedImpl, StateT.run_mk] at hp
    split_ifs at hp with hlt
    · supp_norm
      have hu60 : (cnt + 1) * (maxForwardJumps + 1) < 2 ^ 60 := by bound_solve [maxForwardJumps]
      obtain ⟨hM, hR', hs'⟩ := dslRouterImpl_step_wfit C Dh encPt encT idOf lam
        stage la j qR sIdx fq hFit hu60 hrSt hs ‹_›
      exact ⟨hM, ⟨by omega, hR', hs'⟩⟩
    · supp_norm
      exact ⟨multiFsAnsWF_default ℓ n fq, ⟨hcnt, hrSt, hs⟩⟩

/-- Below the `2 * q` query ceiling, `routerGuardedImpl` agrees with `simulateQ impl ∘ dslRouterImpl`
and increments `u` by at most `b`. -/
private theorem support_simulateQ_routerGuardedImpl (q : ℕ) {σ α : Type}
    (impl : QueryImpl (unifSpec + FsG Pt ℓ) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)) α) :
    ∀ {b u : ℕ}, oa.IsQueryBoundP (fun qy => qy.isRight = true) b → u + b ≤ 2 * q →
      ∀ (rSt : (routerStTy ℓ Pt).denote) (s : σ)
      {out : (α × (routerStTy ℓ Pt).denote) × σ},
      out ∈ support ((simulateQ impl
        ((simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR) oa).run rSt)).run s) →
      ∃ u', u' ≤ u + b ∧
        (out.1.1, ((out.1.2, u'), out.2)) ∈ support
          ((simulateQ (routerGuardedImpl C Dh encPt encT idOf lam stage la j qR q impl) oa).run
            ((rSt, u), s)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro b u _ _ rSt s out hout
    supp_norm; exact Nat.le_add_right u b
  | query_bind qy k ih =>
    intro b u hb hub rSt s out hout
    rw [isQueryBoundP_query_bind_iff] at hb
    rcases qy with n | ⟨sIdx, fq⟩
    · have hkB : ∀ v, (k v).IsQueryBoundP (fun qy => qy.isRight = true) b :=
        fun v => by simpa using hb.2 v
      have hInl : (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inl n)).run rSt =
          ((fsaeadHeaderIface ℓ Pt).fwdU n >>= fun v => pure (v, rSt)) := StateT.run_lift _ _
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, hInl, bind_assoc, pure_bind] at hout
      erw [mem_support_bind_iff] at hout; obtain ⟨⟨v, s1⟩, hv, hout⟩ := hout
      erw [simulateQ_query] at hv
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map] at hv
      obtain ⟨u', hu', hmem⟩ := ih v (hkB v) hub rSt s1 hout
      refine ⟨u', hu', ?_⟩
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, routerGuardedImpl, StateT.run_mk, bind_map_left,
        mem_support_bind_iff]
      exact ⟨(v, s1), hv, hmem⟩
    · have hbPos : 0 < b := hb.1.resolve_left (by simp)
      have hkB : ∀ v, (k v).IsQueryBoundP (fun qy => qy.isRight = true) (b - 1) :=
        fun v => by simpa using hb.2 v
      have huLt : u < 2 * q := by omega
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, mem_support_bind_iff] at hout
      obtain ⟨⟨⟨ans, rSt1⟩, s1⟩, hstep, hout⟩ := hout
      have hub' : (u + 1) + (b - 1) ≤ 2 * q := by omega
      obtain ⟨u', hu', hmem⟩ := ih ans (hkB ans) hub' rSt1 s1 hout
      refine ⟨u', by omega, ?_⟩
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, routerGuardedImpl, StateT.run_mk, huLt, ↓reduceIte,
        bind_map_left, mem_support_bind_iff]
      exact ⟨((ans, rSt1), s1), hstep, hmem⟩

end RouterParams

/-- Challenger-free well-formed execution trace predicate on `OracleComp (unifSpec + W) α`. -/
private def MemWFRun {ιW : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) {α : Type}
    (oa : OracleComp (unifSpec + W) α) (x : α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun a => x = a)
    (fun q _ r => match q with
      | .inl _ => ∃ u, r u
      | .inr t => ∃ y, WF_W t y ∧ r y) oa

@[simp] private theorem memWFRun_pure {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} (a x : α) : MemWFRun WF_W (pure a) x ↔ x = a := by
  simp [MemWFRun]

@[simp] private theorem memWFRun_coin_bind {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} (u : ℕ)
    (k : unifSpec.Range u → OracleComp (unifSpec + W) α) (x : α) :
    MemWFRun WF_W (liftM ((unifSpec + W).query (.inl u)) >>= k) x ↔
      ∃ v, MemWFRun WF_W (k v) x := by
  simp [MemWFRun, construct_query_bind]

@[simp] private theorem memWFRun_chal_bind {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} (t : W.Domain)
    (k : W.Range t → OracleComp (unifSpec + W) α) (x : α) :
    MemWFRun WF_W (liftM ((unifSpec + W).query (.inr t)) >>= k) x ↔
      ∃ y, WF_W t y ∧ MemWFRun WF_W (k y) x := by
  simp [MemWFRun, construct_query_bind]

private theorem memWFRun_bind {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    (oa : OracleComp (unifSpec + W) α) (k : α → OracleComp (unifSpec + W) β) (z : β) :
    MemWFRun WF_W (oa >>= k) z ↔ ∃ x, MemWFRun WF_W oa x ∧ MemWFRun WF_W (k x) z := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind, memWFRun_pure]
    exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | query_bind q r ih =>
    rw [bind_assoc]
    rcases q with u | t <;> simp only [MemWFRun, construct_query_bind] at ih ⊢ <;> simp only [ih]
    · exact ⟨fun ⟨v, x, h1, h2⟩ => ⟨x, ⟨v, h1⟩, h2⟩, fun ⟨x, ⟨v, h1⟩, h2⟩ => ⟨v, x, h1, h2⟩⟩
    · exact ⟨fun ⟨y, hy, x, h1, h2⟩ => ⟨x, ⟨y, hy, h1⟩, h2⟩,
        fun ⟨x, ⟨y, hy, h1⟩, h2⟩ => ⟨y, hy, x, h1, h2⟩⟩

private theorem memWFRun_map {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    (f : α → β) (oa : OracleComp (unifSpec + W) α) (y : β) :
    MemWFRun WF_W (f <$> oa) y ↔ ∃ x, MemWFRun WF_W oa x ∧ f x = y := by
  rw [map_eq_bind_pure_comp, memWFRun_bind]
  exact exists_congr fun x => and_congr_right fun _ =>
    by simp only [Function.comp_apply, memWFRun_pure, eq_comm]

private theorem memWFRun_chal_query {ιW : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} (t : W.Domain) (y : W.Range t) :
    MemWFRun WF_W (liftM (OracleSpec.query (spec := unifSpec + W) (.inr t))) y ↔ WF_W t y := by
  have h := memWFRun_chal_bind (WF_W := WF_W) t pure y
  rw [bind_pure] at h; simp only [h, memWFRun_pure, exists_eq_right']

private theorem memWFRun_ite_elim {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {p : Prop} [inst : Decidable p]
    {a b : OracleComp (unifSpec + W) α} {x : α} {R : Prop}
    (h : MemWFRun WF_W (@ite _ p inst a b) x) (ht : p → MemWFRun WF_W a x → R)
    (hf : ¬ p → MemWFRun WF_W b x → R) : R := by
  cases inst with | isTrue hp => exact ht hp h | isFalse hp => exact hf hp h

private theorem eq_ite_elim {α : Type} {p : Prop} [inst : Decidable p] {a b x : α} {R : Prop}
    (h : @ite α p inst a b = x) (ht : p → a = x → R) (hf : ¬ p → b = x → R) : R := by
  cases inst with | isTrue hp => exact ht hp h | isFalse hp => exact hf hp h

private theorem memWFRun_decide_ite_elim {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {p : Prop} [inst : Decidable p]
    {a b : OracleComp (unifSpec + W) α} {x : α} {R : Prop}
    (h : MemWFRun WF_W (if (@decide p inst) = true then a else b) x)
    (ht : p → MemWFRun WF_W a x → R) (hf : ¬ p → MemWFRun WF_W b x → R) : R := by
  cases inst with | isTrue hp => exact ht hp h | isFalse hp => exact hf hp h

private theorem ite_true_eq_true {α : Type} (a b : α) : (if true = true then a else b) = a := rfl
private theorem ite_false_eq_true {α : Type} (a b : α) : (if false = true then a else b) = b := rfl

private theorem ite_eq_update_of_iff {α : Type} {p : Prop} [inst : Decidable p]
    (f : ℕ → α) (a : ℕ) (v : α) (i : ℕ) (hp : p ↔ i = a) :
    @ite α p inst v (f i) = Function.update f a v i := by
  cases inst with
  | isTrue h => change v = Function.update f a v i; rw [hp.mp h, Function.update_self]
  | isFalse h => exact (Function.update_of_ne (fun hia => h (hp.mpr hia)) v f).symm

private theorem encode_ite_le {α : Type} [BitCodec α] {p : Prop} [inst : Decidable p]
    {a b : α} {K : ℕ} (ha : (BitCodec.encode a).length ≤ K) (hb : (BitCodec.encode b).length ≤ K) :
    (BitCodec.encode (@ite α p inst a b)).length ≤ K := by
  cases inst <;> assumption

private theorem memWFRun_of_simulateQ_implWFit {ιW σ α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WF_W impl Inv) (oa : OracleComp (unifSpec + W) α) :
    ∀ (s : σ), Inv s → ∀ p ∈ support ((simulateQ impl oa).run s),
      MemWFRun WF_W oa p.1 ∧ Inv p.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs p hp
    supp_norm; exact ⟨by simp [MemWFRun], hs⟩
  | query_bind q k ih =>
    intro s hs p hp
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, mem_support_bind_iff] at hp
    obtain ⟨z, hz, hpk⟩ := hp
    rw [MemWFRun, construct_query_bind]
    rcases q with u | t
    · obtain ⟨hM, hs'⟩ := ih z.1 z.2 (hFit.coin_inv u s hs z hz) p hpk
      exact ⟨⟨z.1, hM⟩, hs'⟩
    · obtain ⟨hWF, hs1⟩ := hFit.chal_fit t s hs z hz
      obtain ⟨hM, hs'⟩ := ih z.1 z.2 hs1 p hpk
      exact ⟨⟨z.1, hWF, hM⟩, hs'⟩

/-- Challenger-free `DslRedWFit` witness via `MemWFRun`. -/
private structure MemWFRed {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I : Iface S (unifSpec + W)} {Cd : GameCodec S G} (WF_W : ∀ t : W.Domain, W.Range t → Prop)
    (WF_G : ∀ t : G.Domain, G.Range t → Prop) (Q_in : G.Domain → Prop) (qF : ℕ)
    (R : CostedReduction O I G Cd .unit .unit .bool .bool) : Prop where
  default_fit : ∀ t : G.Domain, WF_G t default
  step_fit : ∃ InvR : ℕ → R.σ.denote → Prop,
    (∀ p, MemWFRun WF_W (R.init.eval (.cons () .nil)) p → InvR qF p.2) ∧
    (∀ k, k < qF → ∀ t, Q_in t → ∀ sR, InvR (k + 1) sR →
      ∀ p, MemWFRun WF_W ((R.impl (.inr t)).run sR) p → WF_G t p.1 ∧ InvR k p.2)

private theorem MemWFRed.toDslRedWFit {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I : Iface S (unifSpec + W)} {Cd : GameCodec S G} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop} {qF : ℕ}
    {R : CostedReduction O I G Cd .unit .unit .bool .bool} (h : MemWFRed WF_W WF_G Q_in qF R) :
    DslRedWFit WF_W WF_G Q_in qF R := by
  obtain ⟨InvR, hInit, hStep⟩ := h.step_fit
  refine DslRedWFit.of_stateInv h.default_fit InvR ?_ ?_
  · intro _ _ _ hFit s₀ hs₀ q hq
    obtain ⟨hM, hs'⟩ := memWFRun_of_simulateQ_implWFit hFit _ s₀ hs₀ q hq
    exact ⟨hInit q.1 hM, hs'⟩
  · intro _ _ _ hFit k hk t ht sR s hsR hs q hq
    obtain ⟨hM, hs'⟩ := memWFRun_of_simulateQ_implWFit hFit _ s hs q hq
    obtain ⟨hWF, hInv'⟩ := hStep k hk t ht sR hsR q.1 hM
    exact ⟨hWF, hInv', hs'⟩

section RouterCompile

variable {ℓ w n q : ℕ} {Pt : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
  (stage la : Bool) (j qep qR B0 : ℕ)

include hq32

private theorem dslRedWFit_substQueryRed_router {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (R_mid : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hMidInitQ : R_mid.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hMidHandleQ : R_mid.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2)
    (hFitMid : DslRedWFit (WF_M ℓ n (Pt := Pt)) (sharedWF_df Pt ℓ w n q) Q_in q R_mid) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) Q_in q
      (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        R_mid) := by
  let I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0
  let I₂ := fsaeadHeaderIface ℓ Pt
  let rImpl := dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR
  let mac := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
  let samp : ∀ (s : I₁.smp.Samp) {Δ}, Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₁.smp.sDom s) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂ Δ (I₁.smp.sTy s) :=
    fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := I₂) s e
  have hLiftSample : ∀ {α : Type} (p : ProbComp α) (r : (routerStTy ℓ Pt).denote),
      (simulateQ rImpl (I₁.liftP p)).run r = (I₂.liftP p >>= fun x => pure (x, r)) := by
    intro α p r
    induction p using OracleComp.inductionOn with
    | pure a => simp only [Iface.liftP, simulateQ_pure, StateT.run_pure, pure_bind]
    | query_bind n k ih =>
      dsimp only [Iface.liftP]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      have hstep : (simulateQ rImpl (I₁.fwdU n)).run r = (I₂.fwdU n >>= fun u => pure (u, r)) := by
        dsimp only [I₁, fsaeadMultiAtomicIface]; erw [simulateQ_query]
        exact stateT_run_lift (I₂.fwdU n) r
      rw [hstep]; simp only [bind_assoc, pure_bind]; exact bind_congr fun u => ih u
  have hSampSubst : ∀ (s : I₁.smp.Samp) {Δ} (e : Expr _ Δ _) (ρ : Env Δ) r,
      ((samp s e).eval ρ >>= fun x => pure (x, r)) =
        (simulateQ rImpl (I₁.liftP ((atomicSamplers ℓ Pt).samp s (e.eval ρ)))).run r :=
    fun s {_} e ρ r => (hLiftSample ((atomicSamplers ℓ Pt).samp s (e.eval ρ)) r).symm
  have hQuerySubst : ∀ (g : FSHdrTag) (sx : (I₁.dom g).denote) (r : (routerStTy ℓ Pt).denote),
      (mac g).eval (.cons sx (.cons r .nil)) = (I₁.dec g sx <$> rImpl (I₁.enc g sx)).run r := by
    intro g ⟨sIdx, x⟩ r
    cases g
    on_goal 1 => rcases x with ⟨_, _, _⟩
    on_goal 2 => rcases x with ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩
    on_goal 3 => rcases x with ⟨⟩
    on_goal 4 => rcases x with ⟨⟩
    on_goal 5 => rcases x with ⟨_, _⟩
    on_goal 6 => rcases x with ⟨_, _⟩
    all_goals
      conv_lhs => rw [← id_map ((mac _).eval _)]
      dsimp only [I₁, I₂, rImpl, mac, fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface,
        dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map]
      try simp only [lpubV_lpubOfV]
      try simp only [lctV_lctOfV]
      congr 1; funext ⟨opt, r'⟩
      first
      | (cases opt <;> (simp [Prod.map, lctV_lctOfV]; done))
      | (cases opt <;> (simp [Prod.map]; done))
      | (rcases opt with _ | ⟨_, _⟩ <;> (simp [Prod.map]; done))
      | (rcases opt with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩) <;>
          simp [Prod.map, fsRrEnc, fsRrDec, lpubV_lpubOfV])
  have hQBound : ∀ {Δ τ} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ Δ τ) (ρ : Env Δ),
      (c.eval ρ).IsQueryBoundP (fun qy => qy.isRight = true) (c.queries (fun _ => 1) (fun _ => 0)) :=
    fun c ρ => Comp.queryBound_eval (I := I₁) (fun qy => qy.isRight = true) (fun _ => 1) (fun _ => 0)
      (fun g ⟨_, x⟩ h => by cases g <;> simp [I₁, fsaeadMultiAtomicIface, fsaeadHeaderIface] at h ⊢)
      (fun _ => by dsimp only [I₁, fsaeadMultiAtomicIface]; simp) c ρ
  refine ⟨sharedWF_df_default ℓ w n q, fun {σ} impl Inv hFit => ?_⟩
  obtain ⟨InvM, hCoinM, hInitM, hStepM⟩ :=
    hFitMid.step_fit (routerGuardedImpl_wfit C Dh encPt encT idOf lam stage la j qR hq32 hFit)
  refine ⟨fun k sr s => ∃ u, u ≤ 2 * (q - k) ∧ RouterStInv ℓ Pt u sr.2 ∧
    InvM k sr.1 ((sr.2, u), s), ?_, ?_, ?_⟩
  · intro k uCoin ⟨sM, rSt⟩ s ⟨vCoin, s'⟩ ⟨u, hu, hrSt, hInvM⟩ hs hmem
    refine ⟨u, hu, hrSt, hCoinM k uCoin sM ((rSt, u), s) (vCoin, ((rSt, u), s')) hInvM
      ⟨by omega, hrSt, hs⟩ ?_⟩
    simp only [simulateQ_spec_query] at hmem ⊢
    dsimp only [routerGuardedImpl, StateT.run_mk]
    rw [support_map, Set.mem_image]; exact ⟨(vCoin, s'), hmem, rfl⟩
  · intro s₀ hs₀ ⟨⟨⟨⟩, sM, rSt⟩, s'⟩ hp
    have hInitEq : (substQueryRed (I₁ := I₁) (I₂ := I₂)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam) samp mac R_mid).init.eval (.cons () .nil) =
        ((simulateQ rImpl (R_mid.init.eval (.cons () .nil))).run
          ((initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])).eval (.cons () .nil)) >>=
          fun p => pure (p.1.1, p.1.2, p.2)) := by
      dsimp only [substQueryRed, Comp.eval, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      rw [substQueryComp_eval (I₁ := I₁) (I₂ := I₂) samp mac rImpl hSampSubst hQuerySubst
        envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam) R_mid.init (.cons () .nil)]
      simp only [evalEnvMap, envId1, Expr.eval, Env.get_cons_zero]
    have hp' := Eq.mp (congrArg (fun m =>
      (((), sM, rSt), s') ∈ support ((simulateQ impl m).run s₀)) hInitEq) hp
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp'
    obtain ⟨⟨⟨⟨⟨⟩, sM0⟩, rSt0⟩, s1⟩, hrun, hEq⟩ := hp'
    injection hEq with hp1 hs1; injection hp1 with _ hp2; injection hp2 with hM1 hR1
    subst hM1 hR1 hs1
    have hqbInit : (R_mid.init.eval (.cons () .nil)).IsQueryBoundP (fun qy => qy.isRight = true) 0 := by
      rw [← hMidInitQ]; exact hQBound R_mid.init (.cons () .nil)
    obtain ⟨u', hu', hguard⟩ := support_simulateQ_routerGuardedImpl C Dh encPt encT idOf lam
      stage la j qR q impl _ (u := 0) hqbInit (by omega) _ s₀ hrun
    obtain ⟨hInvM', ⟨_, hrSt', hs'⟩⟩ := hInitM ((_, 0), s₀)
      ⟨by omega, RouterStInv.init ℓ Pt C Dh encPt encT lam, hs₀⟩ (((), sM), ((rSt, u'), s')) hguard
    exact ⟨⟨u', by omega, hrSt', hInvM'⟩, hs'⟩
  · intro k hk t ht ⟨sM, rSt⟩ s ⟨u, hu, hrSt, hInvM⟩ hs ⟨⟨ans, sM', rSt'⟩, s'⟩ hq
    have hStepEq : ((substQueryRed (I₁ := I₁) (I₂ := I₂)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam) samp mac R_mid).impl (.inr t)).run (sM, rSt) =
        ((simulateQ rImpl ((R_mid.impl (.inr t)).run sM)).run rSt >>=
          fun vr => pure (vr.1.1, vr.1.2, vr.2)) := by
      dsimp only [CostedReduction.impl, substQueryRed, handlerImpl, StateT.run_mk,
        Comp.eval, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      rw [bind_assoc, substQueryComp_eval (I₁ := I₁) (I₂ := I₂) samp mac rImpl
        hSampSubst hQuerySubst envFst2 (.snd (.var .zero)) R_mid.handle
        (.cons (sM, rSt) (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))]
      simp only [evalEnvMap, envFst2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ,
        simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
    have hq' := Eq.mp (congrArg (fun m =>
      ((ans, sM', rSt'), s') ∈ support ((simulateQ impl m).run s)) hStepEq) hq
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq'
    obtain ⟨⟨⟨⟨ans0, sM0⟩, rSt0⟩, s1⟩, hrun, hEq⟩ := hq'
    injection hEq with hp1 hs1; injection hp1 with ha1 hp2; injection hp2 with hM1 hR1
    subst ha1 hM1 hR1 hs1
    have hqbStep : ((R_mid.impl (.inr t)).run sM).IsQueryBoundP (fun qy => qy.isRight = true) 2 := by
      dsimp only [CostedReduction.impl, handlerImpl, StateT.run_mk]
      refine IsQueryBoundP.mono ?_ hMidHandleQ
      rw [← Nat.add_zero (R_mid.handle.queries (fun _ => 1) (fun _ => 0))]
      exact isQueryBoundP_bind
        (hQBound R_mid.handle (.cons sM (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil)))
        (fun _ _ => by simp)
    obtain ⟨u', hu', hguard⟩ := support_simulateQ_routerGuardedImpl C Dh encPt encT idOf lam
      stage la j qR q impl _ (u := u) hqbStep (by omega) rSt s hrun
    obtain ⟨hWF, hInvM', ⟨_, hrSt', hs'⟩⟩ := hStepM k hk t ht sM ((rSt, u), s) hInvM
      ⟨by omega, hrSt, hs⟩ ((ans, sM'), ((rSt', u'), s')) hguard
    exact ⟨hWF, ⟨u', by omega, hrSt', hInvM'⟩, hs'⟩

/-- Full `DslRedWFit` compiler theorem for `compileFsMultiDFAtomic` from shallow `DslRedWFit`. -/
private theorem dslRedWFit_compileFsMultiDFAtomic {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (R : CostedReduction (mOps ℓ B0 Pt C Dh encPt encT idOf lam) (mIface ℓ Pt)
      (Fig8DFG Pt ℓ) (mCodec ℓ Pt) .unit .unit .bool .bool)
    (hInitQ : R.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hHandleQ : R.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2)
    (hFitShallow : ℓ < 10 ^ 6 → DslRedWFit (WF_M ℓ n (Pt := Pt)) (sharedWF_df Pt ℓ w n q) Q_in q R) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) Q_in q
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) := by
  refine dslRedWFit_compileFsMultiDFAtomic_of_subst C Dh encPt encT idOf lam stage la j qep qR B0 R
    fun hGuard => ?_
  let B := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
  let R_mid := compilePureAuxRed B (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
  have hQLe : ∀ {Δ τ} (c : Comp _ _ Δ τ),
      (compilePureAuxComp B c).queries (fun _ => 1) (fun _ => 0) ≤ c.queries (fun _ => 1) (fun _ => 0) :=
    fun c => compilePureAuxComp_queries_le B (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl) c
  have hMidInitQ : R_mid.init.queries (fun _ => 1) (fun _ => 0) = 0 := by
    have hle := hQLe R.init
    dsimp only [R_mid, compilePureAuxRed, Comp.queries]
    rw [comp_renameM_queries]; rw [hInitQ] at hle; omega
  have hMidHandleQ : R_mid.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
    have hle := le_trans (hQLe R.handle) hHandleQ
    dsimp only [R_mid, compilePureAuxRed, Comp.queries]
    rw [comp_renameM_queries]; omega
  exact dslRedWFit_substQueryRed_router hq32 C Dh encPt encT idOf lam stage la j qep qR B0 R_mid
    hMidInitQ hMidHandleQ
    (dslRedWFit_compilePureAuxRed_fsMulti C Dh encPt encT idOf lam qep qR B0 R (hFitShallow hGuard.1))

end RouterCompile

end RouterBridge

/-! ## 2. Challenger-Free `MemWFRun` Step Invariant for Costed Multi-Session Engine & Hooks -/

section MultiShallowEngine

attribute [local supp_simp] memWFRun_pure memWFRun_bind memWFRun_map
  memWFRun_coin_bind memWFRun_chal_bind memWFRun_chal_query
  ite_true_eq_true ite_false_eq_true

local macro "m_dsimp" "at" h:ident "⊢" : tactic =>
  `(tactic| dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at $h:ident ⊢)

local macro "m_dsimp" "at" h:ident : tactic =>
  `(tactic| dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at $h:ident)

local macro "m_dsimp" : tactic =>
  `(tactic| dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
    Expr.eval, Env.get_cons_zero, Env.get_cons_succ])

local macro "m_pure" h:ident : tactic =>
  `(tactic| (rw [memWFRun_pure] at $h:ident; subst $h:ident))

local macro "m_fail" h:ident hout:ident : tactic =>
  `(tactic| (rw [memWFRun_pure] at $h:ident; rw [$h:ident] at $hout:ident; cases $hout:ident))

private theorem expr_eval_letE_m {S : Sig} {O : Ops S} {Γ t u} (e : Expr O Γ t)
    (b : Expr O (t :: Γ) u) (ρ : Env Γ) :
    (Expr.letE e b).eval ρ = b.eval (.cons (e.eval ρ) ρ) := rfl

private theorem comp_eval_bind_ret_m {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ t u} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    (Comp.bind (.ret e) k).eval ρ = k.eval (.cons (e.eval ρ) ρ) :=
  pure_bind _ _

private theorem comp_eval_bind_m {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ t u} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    (Comp.bind c k).eval ρ = c.eval ρ >>= fun x => k.eval (.cons x ρ) := rfl

private theorem comp_eval_caseSum_inl_m {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ t₁ t₂ u} (e : Expr O Γ (.sum t₁ t₂))
    (l : Comp O I (t₁ :: Γ) u) (r : Comp O I (t₂ :: Γ) u) (ρ : Env Γ)
    {x : t₁.denote} (he : e.eval ρ = .inl x) :
    (Comp.caseSum e l r).eval ρ = l.eval (.cons x ρ) := by
  dsimp only [Comp.eval]; rw [he]

private theorem comp_eval_caseSum_inr_m {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ t₁ t₂ u} (e : Expr O Γ (.sum t₁ t₂))
    (l : Comp O I (t₁ :: Γ) u) (r : Comp O I (t₂ :: Γ) u) (ρ : Env Γ)
    {y : t₂.denote} (he : e.eval ρ = .inr y) :
    (Comp.caseSum e l r).eval ρ = r.eval (.cons y ρ) := by
  dsimp only [Comp.eval]; rw [he]

private def unliftRsEntry :
    Option (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) →
      Option (RatchetReceiverState (BitVec 256) (BitVec 256))
  | some (.inl rs) => some rs
  | _ => none

/-- Encoded multi-session virtual-party invariant after at most `m` SM steps. -/
private structure MultiVPInv {ℓ : ℕ} {Pt : Type} (m : ℕ) (vp : mVpDen ℓ Pt) : Prop where
  tcur_le : (vp.2.2.2.2.2.2 : ℕ) ≤ m
  vr_gt_none : ∀ ep : ℕ, (vp.2.2.2.2.2.2 : ℕ) < ep → vp.2.2.2.1 ep = none
  vs_le : ∀ ss, vp.2.2.1 = some (.inl ss) → ss.lastIndex ≤ m
  vr_reach : ∀ ep rs, vp.2.2.2.1 ep = some (.inl rs) → RSReachB maxForwardJumps m rs
  sk_sum_le :
    (((List.range (vp.2.2.2.2.2.2 + 1)).map (fun ep => unliftRsEntry (vp.2.2.2.1 ep))).map
      optRsSkipCount).sum ≤ m * maxForwardJumps

private theorem MultiVPInv.mono {ℓ : ℕ} {Pt : Type} {m₁ m₂ : ℕ} {vp : mVpDen ℓ Pt}
    (hm : m₁ ≤ m₂) (h : MultiVPInv m₁ vp) : MultiVPInv m₂ vp where
  tcur_le := le_trans h.tcur_le hm
  vr_gt_none := h.vr_gt_none
  vs_le ss hss := le_trans (h.vs_le ss hss) hm
  vr_reach ep rs hrs := (h.vr_reach ep rs hrs).mono hm
  sk_sum_le := le_trans h.sk_sum_le (Nat.mul_le_mul_right maxForwardJumps hm)

/-- Encoded multi-session game-state invariant (`MultiVPInv` on both parties + transit msg cap). -/
private structure MultiGsInv (ℓ n m : ℕ) {Pt : Type} (g : mGsDen ℓ Pt) : Prop where
  stA : MultiVPInv m g.1.1
  stB : MultiVPInv m g.1.2
  trans_ok : ∀ r ∈ g.2.2.2.2.2.2.1, (BitCodec.encode (some r.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25

private theorem MultiGsInv.mono {ℓ n m₁ m₂ : ℕ} {Pt : Type} {g : mGsDen ℓ Pt}
    (hm : m₁ ≤ m₂) (h : MultiGsInv ℓ n m₁ g) : MultiGsInv ℓ n m₂ g :=
  ⟨h.stA.mono hm, h.stB.mono hm, h.trans_ok⟩

private theorem pSet_vpInv {ℓ m : ℕ} {Pt : Type} {st : mVpDen ℓ Pt × mVpDen ℓ Pt}
    {b : Bool} {v : mVpDen ℓ Pt} (hA : MultiVPInv m st.1) (hB : MultiVPInv m st.2)
    (hv : MultiVPInv m v) :
    MultiVPInv m (if b = true then (st.1, v) else (v, st.2)).1 ∧
    MultiVPInv m (if b = true then (st.1, v) else (v, st.2)).2 := by
  cases b
  · exact ⟨hv, hB⟩
  · exact ⟨hA, hv⟩

private theorem dfQueryFit_tr_msg_len_le {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ n : ℕ}
    {P : Party} {pm : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    (h : dfQueryFit Pt ℓ n (.inl (.inl (.inl (.inl (.inl (P, pm, r))))))) :
    (BitCodec.encode (some pm)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  have h1 := h.1; bound_solve [sessQueryMaxF8]

private theorem dfQueryFit_ch_msg_len_le {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ n : ℕ}
    {P : Party} {m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    (h : dfQueryFit Pt ℓ n (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) :
    (BitCodec.encode (some m₀)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 ∧
    (BitCodec.encode (some m₁)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  have h1 := h.1; exact ⟨by bound_solve [sessQueryMaxF8], by bound_solve [sessQueryMaxF8]⟩

private theorem list_sum_map_update_le {α : Type} [DecidableEq α] {β : Type}
    (g : β → ℕ) (f : α → β) (t : α) (val' : β) (K : ℕ) (hK : g val' ≤ g (f t) + K) :
    ∀ {l : List α}, l.Nodup →
      ((l.map (Function.update f t val')).map g).sum ≤ ((l.map f).map g).sum + K
  | [], _ => by simp
  | a :: tl, hnd => by
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hat : a = t
      · subst hat
        have hEq : tl.map (Function.update f a val') = tl.map f :=
          List.map_congr_left fun x hx => Function.update_of_ne (by rintro rfl; exact ha hx) val' f
        rw [Function.update_self, hEq]; omega
      · rw [Function.update_of_ne hat]
        have ih := list_sum_map_update_le g f t val' K hK htl; omega

private theorem foldr_filter_mem {α : Type} (P : α → List α → Bool) : ∀ (xs : List α) {x : α},
      x ∈ xs.foldr (fun r0 acc => if P r0 acc then r0 :: acc else acc) [] → x ∈ xs
  | [], _, hx => nomatch hx
  | r0 :: tl, x, hx => by
      simp only [List.foldr_cons] at hx
      split_ifs at hx with hP
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact List.Mem.head _
        · exact List.Mem.tail _ (foldr_filter_mem P tl htl)
      · exact List.Mem.tail _ (foldr_filter_mem P tl hx)

section ShallowOps

variable {ℓ B0 : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}

private theorem pGet_st_inv {n m : ℕ} {Γ}
    {sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) : MultiVPInv m ((pGet (cGsSt sE) pE).eval ρ) := by
  dsimp only [pGet, cGsSt]; m_dsimp
  by_cases hp : pE.eval ρ = true <;> simp only [hp, ↓reduceIte]
  · exact hg.stB
  · exact hg.stA

private theorem ite_cLeakE_st_trans {p : Prop} [inst : Decidable p] {Γ}
    (sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt)))
    (lE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .nat) (ρ' : Env Γ)
    {s0 : mGsDen ℓ Pt} (hs : sE.eval ρ' = s0) :
    (@ite _ p inst ((cLeakE sE lE).eval ρ') s0).1 = s0.1 ∧
    (@ite _ p inst ((cLeakE sE lE).eval ρ') s0).2.2.2.2.2.2.1 = s0.2.2.2.2.2.2.1 := by
  cases inst
  · exact ⟨rfl, rfl⟩
  · rw [← hs]; dsimp only [cLeakE, cGsMk, cGsSt, cGsTrans]; m_dsimp; exact ⟨rfl, rfl⟩

private theorem cEpMgmtE_preserves {n m Δ qepE : ℕ} {Γ}
    {sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE badE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool} {ρ : Env Γ}
    {g1 : mGsDen ℓ Pt} (heq : (cEpMgmtE Δ qepE sE pE badE).eval ρ = some g1)
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) : MultiGsInv ℓ n m g1 := by
  have hSame : g1.1 = (sE.eval ρ).1 ∧ g1.2.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.2.1 := by
    dsimp only [cEpMgmtE, cGsMk, cGsSt, cGsTrans] at heq; m_dsimp at heq
    refine eq_ite_elim heq (fun _ heq => ?_) (fun _ heq => ?_)
    · refine eq_ite_elim heq (fun _ heq => by cases heq) (fun _ heq => ?_)
      injection heq with heq; subst heq; exact ite_cLeakE_st_trans _ _ _ rfl
    · refine eq_ite_elim heq (fun _ heq => by cases heq) (fun _ heq => ?_)
      injection heq with heq; subst heq; exact ⟨rfl, rfl⟩
  exact ⟨hSame.1 ▸ hg.stA, hSame.1 ▸ hg.stB, hSame.2 ▸ hg.trans_ok⟩

attribute [local irreducible] cEpMgmtE

private theorem cRecordE_preserves {n m L Δ : ℕ} {Γ}
    {sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool}
    {stE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (mVpTy ℓ Pt)}
    {rE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (mRecTy ℓ Pt)}
    {chE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) (hst : MultiVPInv m (stE.eval ρ))
    (hr : (BitCodec.encode (some (rE.eval ρ).2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    MultiGsInv ℓ n m ((cRecordE L Δ sE pE stE rE chE).eval ρ) := by
  dsimp only [cRecordE, cGsMk, cGsSt, cGsTrans, pSet]; m_dsimp
  have hvp := pSet_vpInv (b := pE.eval ρ) hg.stA hg.stB hst
  exact ⟨hvp.1, hvp.2, fun r hmem => by
    rcases List.mem_cons.mp hmem with rfl | htl; exact hr; exact hg.trans_ok r htl⟩

attribute [local irreducible] cRecordE

private theorem cInTransitE_msg_len {n m L : ℕ} {Γ}
    {sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt))}
    {qE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool}
    {cE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ _} {ρ : Env Γ} {r1}
    (hfind : (cInTransitE L sE qE cE).eval ρ = some r1) (hg : MultiGsInv ℓ n m (sE.eval ρ)) :
    (BitCodec.encode (some r1.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  dsimp only [cInTransitE, cGsTrans] at hfind; m_dsimp at hfind
  exact hg.trans_ok r1 (List.mem_of_mem_take (List.mem_of_find?_eq_some hfind))

attribute [local irreducible] cInTransitE

private theorem cDeleteE_preserves {n m : ℕ} (L : ℕ) {Γ}
    (sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt)))
    (posE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ _) (ρ : Env Γ)
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) : MultiGsInv ℓ n m ((cDeleteE L sE posE).eval ρ) := by
  dsimp only [cDeleteE, cGsMk, cGsSt, cGsTrans]; m_dsimp
  exact ⟨hg.stA, hg.stB, fun r hmem =>
    hg.trans_ok r (List.mem_of_mem_take (foldr_filter_mem _ _ hmem))⟩

attribute [local irreducible] cDeleteE

private theorem cAcceptE_preserves {n m : ℕ} (L : ℕ) {Γ}
    (sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt)))
    (pE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool)
    (stE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (mVpTy ℓ Pt))
    (posE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ _) (ρ : Env Γ)
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) (hst : MultiVPInv m (stE.eval ρ)) :
    MultiGsInv ℓ n m ((cAcceptE L sE pE stE posE).eval ρ) := by
  have hd := cDeleteE_preserves L sE posE ρ hg
  dsimp only [cAcceptE]
  rw [expr_eval_letE_m]
  dsimp only [Expr.eval]
  generalize (cDeleteE L sE posE).eval ρ = d at hd ⊢
  generalize pE.eval ρ = pb
  generalize stE.eval ρ = stv at hst ⊢
  generalize posE.eval ρ = posv
  dsimp only [cGsMk, cGsSt, cGsTrans, pSet]; m_dsimp
  have hvp := pSet_vpInv (b := pb) hd.stA hd.stB hst
  exact ⟨hvp.1, hvp.2, hd.trans_ok⟩

attribute [local irreducible] cAcceptE

private theorem cGsSetStP_preserves {n m : ℕ} {Γ}
    {sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool}
    {stE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (mVpTy ℓ Pt)} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) (hst : MultiVPInv m (stE.eval ρ)) :
    MultiGsInv ℓ n m ((cGsSetStP sE pE stE).eval ρ) := by
  dsimp only [cGsSetStP, cGsMk, cGsSt, cGsTrans, pSet]; m_dsimp
  have hvp := pSet_vpInv (b := pE.eval ρ) hg.stA hg.stB hst
  exact ⟨hvp.1, hvp.2, hg.trans_ok⟩

attribute [local irreducible] cGsSetStP

private theorem cGsSetWin_preserves {n m : ℕ} {Γ}
    {sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt))}
    {wE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) : MultiGsInv ℓ n m ((cGsSetWin sE wE).eval ρ) := by
  dsimp only [cGsSetWin, cGsMk, cGsSt, cGsTrans]; m_dsimp; exact ⟨hg.stA, hg.stB, hg.trans_ok⟩

attribute [local irreducible] cGsSetWin

private theorem ite_cGsSetWin_preserves {p : Prop} [inst : Decidable p] {n m : ℕ} {Γ}
    {sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt))}
    {wE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool} {ρ' : Env Γ}
    {s0 : mGsDen ℓ Pt} (hs : sE.eval ρ' = s0) (hg : MultiGsInv ℓ n m s0) :
    MultiGsInv ℓ n m (@ite _ p inst ((cGsSetWin sE wE).eval ρ') s0) := by
  cases inst
  · exact hg
  · exact cGsSetWin_preserves (hs ▸ hg)

private theorem cAfterCorrE_preserves {n m L : ℕ} {Γ}
    {sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) : MultiGsInv ℓ n m ((cAfterCorrE L sE pE).eval ρ) := by
  dsimp only [cAfterCorrE, cLeakE, cGsMk, cGsSt, cGsTrans]; m_dsimp
  exact ⟨hg.stA, hg.stB, hg.trans_ok⟩

private theorem cAfterCorrShiftedE_preserves {n m L l : ℕ} {Γ}
    {sE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) :
    MultiGsInv ℓ n m ((cAfterCorrShiftedE L l sE pE).eval ρ) := by
  dsimp only [cAfterCorrShiftedE, cLeakE, cGsMk, cGsSt, cGsTrans]; m_dsimp
  exact ⟨hg.stA, hg.stB, hg.trans_ok⟩

attribute [local irreducible] cLeakE cAfterCorrE cAfterCorrShiftedE

private theorem cGsInitE_mkParties_inv {n : ℕ} {Γ}
    (γAE γBE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (.base .γ))
    (σE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (.base .sig))
    (ssBE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (.sum (.base .ss) .nat))
    (rsAE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ (.sum (.base .rs) .nat))
    (bE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool) (ρ : Env Γ)
    (hssB : ∀ ss, ssBE.eval ρ = .inl ss → ss.lastIndex = 0)
    (hrsA : ∀ rs, rsAE.eval ρ = .inl rs → RSReachB maxForwardJumps 0 rs ∧ rs.skippedKeys = []) :
    MultiGsInv ℓ n 0 ((cGsInitE (.fst (mkPartiesE γAE γBE σE ssBE rsAE))
      (.snd (mkPartiesE γAE γBE σE ssBE rsAE)) bE).eval ρ) := by
  dsimp only [cGsInitE, cGsMk, mkPartiesE, vpMk]; m_dsimp
  refine ⟨⟨le_rfl, (fun ep hep => by simp [Nat.ne_of_gt hep]), (fun _ h => nomatch h),
      fun ep rs hrs => ?_, ?_⟩,
    ⟨le_rfl, (fun _ _ => rfl), (fun ss hss => by injection hss with hss; rw [hssB ss hss]),
      (fun _ _ h => nomatch h), le_rfl⟩, fun _ h => nomatch h⟩
  · by_cases hep0 : ep = 0
    · subst hep0; simp only [↓reduceIte] at hrs; injection hrs with hrs; exact (hrsA rs hrs).1
    · simp [hep0] at hrs
  · rcases hr0 : rsAE.eval ρ with rs | _
    · simp [unliftRsEntry, optRsSkipCount, (hrsA rs hr0).2]
    · rfl

private theorem foldr_unliftRsEntry_eq {m : ℕ} (q : ℕ) (hmq : m < q)
    {vp : mVpDen ℓ Pt} (hvp : MultiVPInv m vp) :
    List.foldr (fun x acc => Function.update acc x (unliftRsEntry (vp.2.2.2.1 x)))
      (fun _ => none) (List.range (q + 1)).reverse = fun ep => unliftRsEntry (vp.2.2.2.1 ep) := by
  funext ep; rw [foldr_update_apply]; simp only [List.mem_reverse, List.mem_range]
  by_cases hlt : ep < q + 1
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    rw [hvp.vr_gt_none ep (Nat.lt_of_le_of_lt hvp.tcur_le (by omega))]; rfl

local macro "close_unliftVRE" hvR:ident hRng:ident q:ident hmq:ident hvp:ident vp:ident : tactic =>
  `(tactic| (
    m_dsimp; rw [$hvR:term, $hRng:term, List.take_of_length_le (by simp)]
    refine Eq.trans ?_ (foldr_unliftRsEntry_eq $q:term $hmq:term $hvp:term)
    congr 1; funext x acc j
    by_cases hjx : j = x
    · subst hjx; rcases ($vp:term).2.2.2.1 j with _ | (_ | _) <;> simp [Function.update, unliftRsEntry]
    · simp [Function.update, hjx]))

private theorem unliftMultiVRE_eq_of_vpInv {m : ℕ} (q : ℕ) (hmq : m < q) {Γ}
    {vRE rngE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ _} {ρ : Env Γ}
    {vp : mVpDen ℓ Pt} (hvp : MultiVPInv m vp) (hvR : vRE.eval ρ = vp.2.2.2.1)
    (hRng : rngE.eval ρ = (List.range (q + 1)).reverse) :
    (unliftMultiVRE (q + 1) vRE rngE).eval ρ = fun ep => unliftRsEntry (vp.2.2.2.1 ep) := by
  dsimp only [unliftMultiVRE, unliftMultiEntryE]; close_unliftVRE hvR hRng q hmq hvp vp

private theorem unliftMultiDFVRE_eq_of_vpInv {m : ℕ} (q : ℕ) (hmq : m < q) {Γ}
    {vRE rngE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ _} {ρ : Env Γ}
    {vp : mVpDen ℓ Pt} (hvp : MultiVPInv m vp) (hvR : vRE.eval ρ = vp.2.2.2.1)
    (hRng : rngE.eval ρ = (List.range (q + 1)).reverse) :
    (unliftMultiDFVRE (q + 1) vRE rngE).eval ρ = fun ep => unliftRsEntry (vp.2.2.2.1 ep) := by
  dsimp only [unliftMultiDFVRE, unliftMultiDFEntryE]; close_unliftVRE hvR hRng q hmq hvp vp

end ShallowOps

/-- Structural `MemWFRun` contract satisfied by both `hooksFSMultiC` and
`hooksFSMultiDFBucketPaperModeC`. -/
private structure MultiHooksOk {ℓ B0 : ℕ} (w n q : ℕ) {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    (hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT) : Prop where
  startSend_ok : ∀ {Γ'} {hE ctxE pE tE γE σE rE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.startSend hE ctxE pE tE γE σE rE).eval ρ) out →
    ∀ γ' T' σ' ssv, out.1 = some (γ', T', σ', ssv) → ∀ ss, ssv = .inl ss → ss.lastIndex = 0
  startRecv_ok : ∀ {Γ'} {hE ctxE pE tE γE σE tnE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.startRecv hE ctxE pE tE γE σE tnE).eval ρ) out →
    ∀ γ' σ' rsv, out.1 = some (some (γ', σ', rsv)) →
      ∀ rs, rsv = .inl rs → RSReachB maxForwardJumps 0 rs ∧ rs.skippedKeys = []
  fsSend_ok : ∀ {m : ℕ}, m + 1 ≤ q →
    ∀ {Γ'} {hE ctxE pE tE ssvE hdrE mE pairE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.fsSend hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) out →
    (∀ ss, ssvE.eval ρ = .inl ss → ss.lastIndex ≤ m) → ∀ ssv' ct, out.1 = some (ssv', ct) →
      (∀ ss', ssv' = .inl ss' → ss'.lastIndex ≤ m + 1) ∧
      ct.1 < 2 ^ 60 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25
  fsRecv_ok : ∀ {m : ℕ}, m + 1 ≤ q →
    ∀ {Γ'} {hE ctxE pE tE rsvE hdrE eE recE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.fsRecv hE ctxE pE tE rsvE hdrE eE recE).eval ρ) out →
    (∀ rs, rsvE.eval ρ = .inl rs → RSReachB maxForwardJumps m rs) →
    9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n →
    (∀ r, recE.eval ρ = some r → (BitCodec.encode (some r.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) →
    ∀ rsv' idx mOut, out.1 = some (some (rsv', idx, mOut)) →
      (∀ rs', rsv' = .inl rs' → RSReachB maxForwardJumps (m + 1) rs' ∧
        ∃ rs, rsvE.eval ρ = .inl rs ∧
          rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxForwardJumps) ∧
      idx < 2 ^ 60 ∧ (BitCodec.encode (some mOut)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25
  commit_ok : ∀ {Γ'} {hE ctxE pE oldE newE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.commit hE ctxE pE oldE newE).eval ρ) out →
    ∀ new', out.1 = some new' → new' = newE.eval ρ
  reveal_ok : ∀ {m : ℕ}, m < q →
    ∀ {Γ'} {hE ctxE pE vpE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.reveal hE ctxE pE vpE).eval ρ) out →
    MultiVPInv m (vpE.eval ρ) →
    ∀ ps P, out.1 = some ps → sharedWF_df Pt ℓ w n q (.inl (.inr P)) (some (ckaPsDec ps))

section EngineSteps

variable {ℓ w n qep q B0 m : ℕ} {Pt : Type}
  [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}

private theorem vSendStep1C_wf {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT}
    (hOk : MultiHooksOk w n q hk) {Γ'} {hE ctxE pE sE rE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((vSendStep1C hk hE ctxE pE sE rE).eval ρ) out)
    {s1} (hEq : out.1 = some s1) (hs0 : MultiVPInv m (sE.eval ρ)) :
    (s1.2.2.2.2.2.2 : ℕ) ≤ m + 1 ∧
    (∀ ep : ℕ, (s1.2.2.2.2.2.2 : ℕ) < ep → s1.2.2.2.1 ep = none) ∧
    (∀ ss, s1.2.2.1 = some (.inl ss) → ss.lastIndex ≤ m) ∧
    (∀ ep rs, s1.2.2.2.1 ep = some (.inl rs) → RSReachB maxForwardJumps m rs) ∧
    (((List.range (s1.2.2.2.2.2.2 + 1)).map (fun ep => unliftRsEntry (s1.2.2.2.1 ep))).map
      optRsSkipCount).sum ≤ m * maxForwardJumps := by
  dsimp only [vSendStep1C] at hmem; m_dsimp at hmem
  rw [pure_bind] at hmem
  split_ifs at hmem
  · rw [memWFRun_bind] at hmem; obtain ⟨step, hStart, hmem⟩ := hmem
    rcases hst1 : step.1 with _ | ⟨γ', T', σ', ssv⟩
    · rw [hst1] at hmem; dsimp only [Comp.eval] at hmem; supp_solve
    · have hss0 := hOk.startSend_ok hStart γ' T' σ' ssv hst1
      rw [hst1] at hmem
      dsimp only [vpMk, vpId, vpVR, vpTcurNat] at hmem; m_dsimp at hmem; supp_norm
      refine ⟨Nat.add_le_add_right hs0.tcur_le 1,
        fun ep hep => hs0.vr_gt_none ep (Nat.lt_of_succ_lt hep),
        fun ss hss => by rw [hss0 ss hss]; exact Nat.zero_le m, hs0.vr_reach, ?_⟩
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
      have hNone := hs0.vr_gt_none ((sE.eval ρ).2.2.2.2.2.2 + 1) (Nat.lt_succ_self _)
      simp only [List.map_cons, List.map_nil, hNone, unliftRsEntry, optRsSkipCount,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      exact hs0.sk_sum_le
  · supp_norm
    exact ⟨le_trans hs0.tcur_le (Nat.le_succ m), hs0.vr_gt_none, hs0.vs_le, hs0.vr_reach,
      hs0.sk_sum_le⟩

attribute [local irreducible] vSendStep1C

private theorem vSendC_wf (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hmq : m + 1 ≤ q)
    {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT} (hOk : MultiHooksOk w n q hk)
    {Γ'} {hE ctxE pE sE mE pairE rE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((vSendC hk hE ctxE pE sE mE pairE rE).eval ρ) out)
    {st' hdr ct} (hEq : out.1 = some (st', hdr, ct)) (hs0 : MultiVPInv m (sE.eval ρ)) :
    MultiVPInv (m + 1) st' ∧ hdr.1 < 2 ^ 60 ∧ ct.1 < 2 ^ 60 ∧
    (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  dsimp only [vSendC] at hmem; m_dsimp at hmem
  rw [pure_bind, memWFRun_bind] at hmem; obtain ⟨step1, hStep1, hmem⟩ := hmem
  rcases hs1Eq : step1.1 with _ | s1
  · rw [hs1Eq] at hmem; dsimp only [Comp.eval] at hmem; supp_solve
  · obtain ⟨htcur, hvrNone, hvsLe, hvrReach, hskSum⟩ := vSendStep1C_wf hOk hStep1 hs1Eq hs0
    have hhdr60 : (s1.2.2.2.2.2.2 : ℕ) < 2 ^ 60 :=
      Nat.lt_of_le_of_lt htcur (lt_of_le_of_lt hmq (lt_trans (by omega : q < 2 ^ 32) (by bound_solve)))
    rw [hs1Eq] at hmem; dsimp only [vpVS] at hmem; m_dsimp at hmem
    rcases hvs1 : s1.2.2.1 with _ | v
    · rw [hvs1] at hmem; dsimp only [vpTcur, vpTcurNat] at hmem; m_dsimp at hmem; supp_norm
      exact ⟨⟨htcur, hvrNone, (fun _ hss => by rw [hvs1] at hss; cases hss),
        fun ep rs hrs => (hvrReach ep rs hrs).mono (Nat.le_succ m), by bound_solve⟩,
        hhdr60, by show (0 : ℕ) < 2 ^ 60; bound_solve, encode_some_default_lct_le ℓ n⟩
    · rw [hvs1] at hmem; m_dsimp at hmem
      rw [memWFRun_bind] at hmem; obtain ⟨fsOut, hFsSend, hmem⟩ := hmem
      rcases hfsEq : fsOut.1 with _ | ⟨v', ctOut⟩
      · rw [hfsEq] at hmem; dsimp only [Comp.eval] at hmem; supp_solve
      · obtain ⟨hvs', hct60, hctLen⟩ := hOk.fsSend_ok hmq hFsSend
          (fun ss hss => hvsLe ss (hvs1.trans (congrArg some hss))) v' ctOut hfsEq
        rw [hfsEq] at hmem
        dsimp only [vpSetVS, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur, vpTcurNat] at hmem
        m_dsimp at hmem; supp_norm
        exact ⟨⟨htcur, hvrNone, (fun ss' hss' => by cases hss'; exact hvs' ss' rfl),
          fun ep rs hrs => (hvrReach ep rs hrs).mono (Nat.le_succ m), by bound_solve⟩,
          hhdr60, hct60, hctLen⟩

attribute [local irreducible] vSendC

private theorem vRecvStep1C_wf {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT}
    (hOk : MultiHooksOk w n q hk) {Γ'} {hE ctxE pE sE cE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((vRecvStep1C hk hE ctxE pE sE cE).eval ρ) out)
    {s1} (hEq : out.1 = some (some s1)) (hs0 : MultiVPInv m (sE.eval ρ))
    (ht0Le : ((cE.eval ρ).1.1 : ℕ) ≤ ((sE.eval ρ).2.2.2.2.2.2 : ℕ) + 1) :
    ((cE.eval ρ).1.1 : ℕ) ≤ (s1.2.2.2.2.2.2 : ℕ) ∧ (s1.2.2.2.2.2.2 : ℕ) ≤ m + 1 ∧
    (∀ ep : ℕ, (s1.2.2.2.2.2.2 : ℕ) < ep → s1.2.2.2.1 ep = none) ∧
    (∀ ss, s1.2.2.1 = some (.inl ss) → ss.lastIndex ≤ m) ∧
    (∀ ep rs, s1.2.2.2.1 ep = some (.inl rs) → RSReachB maxForwardJumps m rs) ∧
    (((List.range (s1.2.2.2.2.2.2 + 1)).map (fun ep => unliftRsEntry (s1.2.2.2.1 ep))).map
      optRsSkipCount).sum ≤ m * maxForwardJumps := by
  dsimp only [vRecvStep1C, vpTcurNat] at hmem; m_dsimp at hmem
  rw [pure_bind] at hmem
  refine memWFRun_decide_ite_elim hmem (fun htEq hmem => ?_) (fun htEq hmem => ?_)
  · rcases hTn : (cE.eval ρ).1.2 with _ | Tn
    · rw [hTn] at hmem; dsimp only [Comp.eval] at hmem; supp_solve
    · rw [hTn] at hmem; m_dsimp at hmem
      rw [memWFRun_bind] at hmem; obtain ⟨srOut, hStartR, hmem⟩ := hmem
      rcases hsr1 : srOut.1 with _ | (_ | ⟨γ', σ', rsv⟩)
      · rw [hsr1] at hmem; dsimp only [Comp.eval] at hmem; supp_solve
      · rw [hsr1] at hmem; dsimp only [Comp.eval] at hmem; supp_solve
      · have hsrOk := hOk.startRecv_ok hStartR γ' σ' rsv hsr1
        rw [hsr1] at hmem; dsimp only [vpMk, vpId, vpVS, vpVR, vpTcur] at hmem
        m_dsimp at hmem; supp_norm
        refine ⟨le_rfl, htEq ▸ Nat.add_le_add_right hs0.tcur_le 1, fun ep hep => ?_,
          hs0.vs_le, fun ep rs hrs => ?_, ?_⟩
        · erw [ite_eq_update_of_iff (sE.eval ρ).2.2.2.1 (cE.eval ρ).1.1 (some rsv) ep Iff.rfl]
          rw [Function.update_of_ne (ne_of_gt hep)]
          have hep' : (sE.eval ρ).2.2.2.2.2.2 + 1 < ep := htEq ▸ hep
          exact hs0.vr_gt_none ep (Nat.lt_of_succ_lt hep')
        · erw [ite_eq_update_of_iff (sE.eval ρ).2.2.2.1 (cE.eval ρ).1.1 (some rsv) ep Iff.rfl] at hrs
          by_cases hep : ep = (cE.eval ρ).1.1
          · subst hep; rw [Function.update_self] at hrs; cases hrs
            exact (hsrOk rs rfl).1.mono (Nat.zero_le m)
          · rw [Function.update_of_ne hep] at hrs; exact hs0.vr_reach ep rs hrs
        · have hMap : (List.range ((cE.eval ρ).1.1 + 1)).map
              (fun ep => unliftRsEntry (if ep = (cE.eval ρ).1.1 then some rsv
                else (sE.eval ρ).2.2.2.1 ep)) =
              (List.range ((cE.eval ρ).1.1 + 1)).map
                (fun ep => unliftRsEntry
                  (Function.update (sE.eval ρ).2.2.2.1 (cE.eval ρ).1.1 (some rsv) ep)) :=
            List.map_congr_left fun ep _ =>
              congrArg unliftRsEntry
                (ite_eq_update_of_iff (sE.eval ρ).2.2.2.1 (cE.eval ρ).1.1 (some rsv) ep Iff.rfl)
          erw [hMap]
          rw [htEq, List.range_succ, List.map_append, List.map_append, List.sum_append]
          have hPre : (List.range ((sE.eval ρ).2.2.2.2.2.2 + 1)).map (fun ep => unliftRsEntry
                (Function.update (sE.eval ρ).2.2.2.1 ((sE.eval ρ).2.2.2.2.2.2 + 1) (some rsv) ep)) =
              (List.range ((sE.eval ρ).2.2.2.2.2.2 + 1)).map
                (fun ep => unliftRsEntry ((sE.eval ρ).2.2.2.1 ep)) :=
            List.map_congr_left fun ep hep => by
              rw [List.mem_range] at hep; rw [Function.update_of_ne (Nat.ne_of_lt hep)]
          have hZero : optRsSkipCount (unliftRsEntry (some rsv)) = 0 := by
            rcases rsv with rs | _
            · simp [unliftRsEntry, optRsSkipCount, (hsrOk rs rfl).2]
            · rfl
          simp only [hPre, List.map_cons, List.map_nil, Function.update_self, hZero,
            List.sum_cons, List.sum_nil, Nat.add_zero]
          exact hs0.sk_sum_le
  · supp_norm
    exact ⟨Nat.le_of_lt_succ (lt_of_le_of_ne ht0Le htEq), le_trans hs0.tcur_le (Nat.le_succ m),
      hs0.vr_gt_none, hs0.vs_le, hs0.vr_reach, hs0.sk_sum_le⟩

attribute [local irreducible] vRecvStep1C

private theorem vRecvC_wf (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hmq : m + 1 ≤ q)
    {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT} (hOk : MultiHooksOk w n q hk)
    {Γ'} {hE ctxE pE sE cE recE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((vRecvC hk hE ctxE pE sE cE recE).eval ρ) out)
    {st' t' idx mOut} (hEq : out.1 = some (some (st', t', idx, mOut)))
    (hs0 : MultiVPInv m (sE.eval ρ))
    (hser : 9 * (cE.eval ρ).2.2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec : ∀ r, recE.eval ρ = some r → (BitCodec.encode (some r.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    MultiVPInv (m + 1) st' ∧ t' < 2 ^ 60 ∧ idx < 2 ^ 60 ∧
    (BitCodec.encode (some mOut)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  dsimp only [vRecvC] at hmem; m_dsimp at hmem
  rw [pure_bind] at hmem
  split_ifs at hmem with hbad
  · supp_solve
  · have ht0Le : ((cE.eval ρ).1.1 : ℕ) ≤ ((sE.eval ρ).2.2.2.2.2.2 : ℕ) + 1 := by
      by_contra hgt
      have hlt : decide (((sE.eval ρ).2.2.2.2.2.2 : ℕ) + 1 < ((cE.eval ρ).1.1 : ℕ)) = true :=
        decide_eq_true (Nat.lt_of_not_ge hgt)
      apply hbad; dsimp only [CryptoGames.SM.orE, vpId, vpTcurNat]; m_dsimp
      erw [hlt]; split_ifs <;> rfl
    rw [memWFRun_bind] at hmem; obtain ⟨step1, hStep1, hmem⟩ := hmem
    rcases hs1Eq : step1.1 with _ | (_ | s1)
    · rw [hs1Eq] at hmem; dsimp only [Comp.eval] at hmem; supp_solve
    · rw [hs1Eq] at hmem; dsimp only [Comp.eval] at hmem; supp_solve
    · obtain ⟨ht0S1, htcurS1, hvrNoneS1, hvsLeS1, hvrReachS1, hskSumS1⟩ :=
        vRecvStep1C_wf hOk hStep1 hs1Eq hs0 ht0Le
      m_dsimp at ht0S1
      rw [hs1Eq] at hmem; dsimp only [vpVR] at hmem; m_dsimp at hmem
      rcases hv1 : s1.2.2.2.1 (cE.eval ρ).1.1 with _ | v
      · rw [hv1] at hmem; dsimp only [Comp.eval] at hmem; supp_solve
      · rw [hv1] at hmem; m_dsimp at hmem
        rw [memWFRun_bind] at hmem; obtain ⟨frOut, hFsRecv, hmem⟩ := hmem
        rcases hfrEq : frOut.1 with _ | (_ | ⟨v', idx0, m0⟩)
        · rw [hfrEq] at hmem; dsimp only [Comp.eval] at hmem; supp_solve
        · rw [hfrEq] at hmem; dsimp only [Comp.eval] at hmem; supp_solve
        · obtain ⟨hvr', hidx60, hmLen⟩ := hOk.fsRecv_ok hmq hFsRecv
            (fun rs hrs => hvrReachS1 (cE.eval ρ).1.1 rs (hv1.trans (congrArg some hrs)))
            hser hrec v' idx0 m0 hfrEq
          rw [hfrEq] at hmem
          dsimp only [vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat] at hmem
          m_dsimp at hmem; supp_norm
          have htset : (fun i => if i = (cE.eval ρ).1.1 then some v' else s1.2.2.2.1 i) =
              Function.update s1.2.2.2.1 (cE.eval ρ).1.1 (some v') :=
            funext fun i => ite_eq_update_of_iff _ _ _ i Iff.rfl
          erw [htset]
          have ht0_60 : ((cE.eval ρ).1.1 : ℕ) < 2 ^ 60 :=
            Nat.lt_of_le_of_lt ht0S1 (Nat.lt_of_le_of_lt htcurS1
              (lt_of_le_of_lt hmq (lt_trans (by omega : q < 2 ^ 32) (by bound_solve))))
          refine ⟨⟨htcurS1, fun ep hep => by
              dsimp only at hep ⊢
              rw [Function.update_of_ne (ne_of_gt (lt_of_le_of_lt ht0S1 hep))]
              exact hvrNoneS1 ep hep,
            fun ss hss => le_trans (hvsLeS1 ss hss) (Nat.le_succ m),
            fun ep rs' hrs' => ?_, ?_⟩, ht0_60, hidx60, hmLen⟩
          · dsimp only at hrs'
            by_cases hep : ep = (cE.eval ρ).1.1
            · subst hep; rw [Function.update_self] at hrs'; cases hrs'; exact (hvr' rs' rfl).1
            · rw [Function.update_of_ne hep] at hrs'; exact (hvrReachS1 ep rs' hrs').mono (Nat.le_succ m)
          · dsimp only
            have hUpd : (List.range (s1.2.2.2.2.2.2 + 1)).map
                (fun ep => unliftRsEntry (Function.update s1.2.2.2.1 (cE.eval ρ).1.1 (some v') ep)) =
                (List.range (s1.2.2.2.2.2.2 + 1)).map
                  (Function.update (fun ep => unliftRsEntry (s1.2.2.2.1 ep))
                    (cE.eval ρ).1.1 (unliftRsEntry (some v'))) :=
              List.map_congr_left fun ep _ => by
                by_cases hep : ep = (cE.eval ρ).1.1
                · subst hep; rw [Function.update_self, Function.update_self]
                · rw [Function.update_of_ne hep, Function.update_of_ne hep]
            rw [hUpd]
            have hK : optRsSkipCount (unliftRsEntry (some v')) ≤
                optRsSkipCount (unliftRsEntry (s1.2.2.2.1 (cE.eval ρ).1.1)) + maxForwardJumps := by
              rcases v' with rs' | _
              · obtain ⟨_, rs, hvEq, hskLe⟩ := hvr' rs' rfl
                have hvEq' : v = .inl rs := hvEq
                rw [hv1, hvEq']; exact hskLe
              · exact Nat.zero_le _
            have hSum := list_sum_map_update_le optRsSkipCount
              (fun ep => unliftRsEntry (s1.2.2.2.1 ep)) (cE.eval ρ).1.1
              (unliftRsEntry (some v')) maxForwardJumps hK
              (l := List.range (s1.2.2.2.2.2.2 + 1)) List.nodup_range
            bound_solve [maxForwardJumps]

attribute [local irreducible] vRecvC

private theorem commitEC_wf {L : ℕ} {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT}
    (hOk : MultiHooksOk w n q hk) {Γ'} {esE sE pE oldE newE posE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((commitEC hk L esE sE pE oldE newE posE).eval ρ) out)
    (hg : MultiGsInv ℓ n (m + 1) (sE.eval ρ)) (hnew : MultiVPInv (m + 1) (newE.eval ρ))
    (hesG : MultiGsInv ℓ n (m + 1) (esE.eval ρ).1) :
    MultiGsInv ℓ n (m + 1) out.2.1 ∧ ∀ s_acc, out.1 = some s_acc → MultiGsInv ℓ n (m + 1) s_acc := by
  dsimp only [commitEC] at hmem; m_dsimp at hmem
  rw [pure_bind, memWFRun_bind] at hmem; obtain ⟨cRes, hcMem, hmem⟩ := hmem
  rcases hcEq : cRes.1 with _ | new'
  · rw [hcEq] at hmem; dsimp only [esMk, esG] at hmem; m_dsimp at hmem; supp_norm
    exact ⟨hesG, fun _ => trivial⟩
  · have hnewEq := hOk.commit_ok hcMem new' hcEq
    rw [hcEq] at hmem; dsimp only [esMk, esG, esAbort] at hmem; m_dsimp at hmem; m_pure hmem
    refine ⟨hesG, fun s_acc hs => ?_⟩
    cases hs
    exact cGsSetStP_preserves (cAcceptE_preserves L sE pE newE posE ρ hg hnew) (hnewEq ▸ hnew)

attribute [local irreducible] commitEC

private theorem ite_bool_eq_true {α : Type} (b : Bool) (x y : α) :
    (if b = true then x else y) = cond b x y := by cases b <;> rfl

private theorem memWFRun_bind_pure_elim {ιW α β : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {c : OracleComp (unifSpec + W) α}
    {f : α → β} {x : β} (h : MemWFRun WF_W (c >>= fun a => pure (f a)) x) :
    ∃ a, MemWFRun WF_W c a ∧ x = f a := by
  rw [memWFRun_bind] at h; obtain ⟨a, ha, hx⟩ := h; rw [memWFRun_pure] at hx; exact ⟨a, ha, hx⟩

private theorem memWFRun_bind2_pure_elim {ιW α β γ δ : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {a0 : δ}
    {c : δ → OracleComp (unifSpec + W) α} {f : α → β} {g : β → γ} {x : γ}
    (h : MemWFRun WF_W ((pure a0 >>= fun d => c d >>= fun a => pure (f a)) >>=
      fun b => pure (g b)) x) :
    ∃ a, MemWFRun WF_W (c a0) a ∧ x = g (f a) := by
  rw [pure_bind] at h
  obtain ⟨b, hb, hx⟩ := memWFRun_bind_pure_elim h
  obtain ⟨a, ha, rfl⟩ := memWFRun_bind_pure_elim hb
  exact ⟨a, ha, hx⟩

private theorem memWFRun_query_id {sIdx : ℕ} {fq : (FsG Pt ℓ).Domain} {y}
    (h : MemWFRun (WF_M ℓ n (Pt := Pt))
      ((fun x => x) <$> liftM (OracleSpec.query
        (spec := unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)) (.inr ⟨sIdx, fq⟩))) y) :
    MultiFsAnsWF ℓ n fq y := by
  erw [memWFRun_map] at h; obtain ⟨ans, hQ, rfl⟩ := h
  exact (memWFRun_chal_query (WF_W := WF_M ℓ n (Pt := Pt)) ⟨sIdx, fq⟩ ans).mp hQ

private theorem recvAnsOk_of_map {eIn : ℕ × LibsignalCiphertextWithSalt32}
    {ans : Option (ReceiveResult (LibsignalMsgPublicPart × Plain ℓ))} {y}
    (hser : 9 * eIn.2.1.1.length ≤ sessQueryMaxF8 ℓ n) (hQ : RecvAnsOk ℓ n eIn ans)
    (hDec : Option.map CryptoGames.PRFPRNG.fsHdrRrEnc ans = y) :
    ∀ msgIdx mo', y = some (.inr (msgIdx, mo')) → msgIdx < 2 ^ 60 ∧
      ∀ m, mo' = some m → (BitCodec.encode (some m)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  intro msgIdx mo' hy; rw [← hDec] at hy
  rcases ans with _ | (_ | ⟨i0, optPm⟩)
  · cases hy
  · simp [CryptoGames.PRFPRNG.fsHdrRrEnc] at hy
  · simp only [Option.map, CryptoGames.PRFPRNG.fsHdrRrEnc, Option.some.injEq,
      Sum.inr.injEq, Prod.mk.injEq] at hy
    rcases hy with ⟨rfl, rfl⟩; exact hQ hser i0 optPm rfl

private theorem fsAtomicB_initReceiver_ok (k : BitVec 256) :
    RSReachB maxForwardJumps 0 ((fsAtomicB C ℓ encT idOf B0).initReceiver k) ∧
    ((fsAtomicB C ℓ encT idOf B0).initReceiver k).skippedKeys = [] :=
  ⟨⟨⟨Nat.zero_le _, fun _ hp => nomatch hp⟩, Nat.zero_le _⟩, rfl⟩

section EngineCore

variable (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)

include hWin hℓ hq32 hW hPt

private theorem transmitEC_wf {L Δ qepE : ℕ} (hmq : m + 1 ≤ q)
    {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT} (hOk : MultiHooksOk w n q hk)
    (π : Policy) {Γ'} {esE argE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((transmitEC hk L Δ qepE π esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1)
    {q_tr : Party × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256)}
    (hq_tr : (argE.eval ρ).2.1 = q_tr.2.1)
    (hmSent : (BitCodec.encode (some q_tr.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inl q_tr))))) out.1 ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hesNext := hes.mono (Nat.le_succ m)
  have hDflt : sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inl q_tr))))) default ∧
      MultiGsInv ℓ n (m + 1) (esE.eval ρ).1 := ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
  dsimp only [transmitEC] at hmem; m_dsimp at hmem
  rw [pure_bind] at hmem
  split_ifs at hmem
  · supp_norm; exact hDflt
  · rcases hep : (cEpMgmtE Δ qepE (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
        (CryptoGames.SM.isSomeE (.snd (.snd (.snd (.var .zero)))))).eval
        (Env.cons (esE.eval ρ, argE.eval ρ) ρ) with _ | s1
    · rw [hep] at hmem; dsimp only [Comp.eval] at hmem; supp_norm; exact hDflt
    · have hs1 := cEpMgmtE_preserves hep (by dsimp only [esG]; m_dsimp; exact hes)
      rw [hep] at hmem; m_dsimp at hmem
      split_ifs at hmem
      · dsimp only [esSetAbort, esMk, esG] at hmem; m_dsimp at hmem; m_pure hmem; exact hDflt
      · rw [memWFRun_bind] at hmem; obtain ⟨vsOut, hVs, hmem⟩ := hmem
        rcases hvsEq : vsOut.1 with _ | ⟨st', hdr, ct⟩
        · rw [hvsEq] at hmem; dsimp only [esMk, esG] at hmem; m_dsimp at hmem
          m_pure hmem; exact hDflt
        · obtain ⟨hst', hhdr60, hct60, hctLen⟩ := vSendC_wf hq32 hmq hOk hVs hvsEq (pGet_st_inv hs1)
          rw [hvsEq] at hmem; dsimp only [esMk] at hmem; m_dsimp at hmem; m_pure hmem
          exact ⟨sharedWF_df_tr_of_len hWin hℓ hq32 hW hPt q_tr hdr hhdr60 ct hct60 hctLen,
            cRecordE_preserves (by m_dsimp; exact hs1.mono (Nat.le_succ m)) (by m_dsimp; exact hst')
              (by m_dsimp; erw [hq_tr]; exact hmSent)⟩

attribute [local irreducible] transmitEC

private theorem challEC_wf {L Δ qepE : ℕ} (hmq : m + 1 ≤ q)
    {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT} (hOk : MultiHooksOk w n q hk)
    (cfg : ConfigEC (mOps ℓ B0 Pt C Dh encPt encT idOf lam))
    (hCfgMsg : ∀ {Γ''} (eE : Expr _ Γ'' .nat) (bE : Expr _ Γ'' .bool)
      (m0E m1E : Expr _ Γ'' (.base CKASort.msg)) (ρ' : Env Γ''),
      (cfg.challMsgE eE bE m0E m1E).eval ρ' = m0E.eval ρ' ∨
      (cfg.challMsgE eE bE m0E m1E).eval ρ' = m1E.eval ρ')
    (π : Policy) {Γ'} {esE argE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((challEC hk L Δ qepE cfg π esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1)
    {q_ch : Party × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256)}
    (hq0 : (argE.eval ρ).2.1 = q_ch.2.1) (hq1 : (argE.eval ρ).2.2.1 = q_ch.2.2.1)
    (hm0 : (BitCodec.encode (some q_ch.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
    (hm1 : (BitCodec.encode (some q_ch.2.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inr q_ch))))) out.1 ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hesNext := hes.mono (Nat.le_succ m)
  have hDflt : sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inr q_ch))))) default ∧
      MultiGsInv ℓ n (m + 1) (esE.eval ρ).1 := ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
  dsimp only [challEC] at hmem; m_dsimp at hmem
  rw [pure_bind] at hmem
  split_ifs at hmem
  · supp_norm; exact hDflt
  · rcases hep : (cEpMgmtE Δ qepE (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
        (CryptoGames.SM.isSomeE (.snd (.snd (.snd (.snd (.var .zero))))))).eval
        (Env.cons (esE.eval ρ, argE.eval ρ) ρ) with _ | s1
    · rw [hep] at hmem; dsimp only [Comp.eval] at hmem; supp_norm; exact hDflt
    · have hs1 := cEpMgmtE_preserves hep (by dsimp only [esG]; m_dsimp; exact hes)
      rw [hep] at hmem; m_dsimp at hmem
      split_ifs at hmem <;> (try (
        try (dsimp only [esSetAbort, esMk, esG] at hmem; m_dsimp at hmem)
        m_pure hmem; exact hDflt))
      rw [memWFRun_bind] at hmem; obtain ⟨vsOut, hVs, hmem⟩ := hmem
      rcases hvsEq : vsOut.1 with _ | ⟨st', hdr, ct⟩
      · rw [hvsEq] at hmem; dsimp only [esMk, esG] at hmem; m_dsimp at hmem
        m_pure hmem; exact hDflt
      · obtain ⟨hst', hhdr60, hct60, hctLen⟩ := vSendC_wf hq32 hmq hOk hVs hvsEq (pGet_st_inv hs1)
        rw [hvsEq] at hmem; dsimp only [esMk] at hmem; m_dsimp at hmem; m_pure hmem
        refine ⟨sharedWF_df_ch_of_fs_len hWin hℓ hq32 hW hPt q_ch hdr hhdr60 ct hct60 hctLen,
          cRecordE_preserves (by m_dsimp; exact hs1.mono (Nat.le_succ m)) (by m_dsimp; exact hst') ?_⟩
        m_dsimp
        rcases hCfgMsg _ _ _ _ _ with hEqM | hEqM <;> rw [hEqM] <;> m_dsimp
        · erw [hq0]; exact hm0
        · erw [hq1]; exact hm1

attribute [local irreducible] challEC

private theorem deliverEC_wf {L : ℕ} (maxSkip : ℕ) (hmq : m + 1 ≤ q)
    {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT} (hOk : MultiHooksOk w n q hk)
    (cfg : ConfigEC (mOps ℓ B0 Pt C Dh encPt encT idOf lam))
    {Γ'} {esE argE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((deliverEC hk L maxSkip cfg esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) {q_dl : Party × Fig8C Pt}
    (hser : 9 * (argE.eval ρ).2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inr q_dl)))) (out.1.map smRrDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hesNext := hes.mono (Nat.le_succ m)
  have hDflt : sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inr q_dl)))) default ∧
      MultiGsInv ℓ n (m + 1) (esE.eval ρ).1 := ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
  dsimp only [deliverEC] at hmem; m_dsimp at hmem
  rw [pure_bind] at hmem
  split_ifs at hmem
  · supp_norm; exact hDflt
  · rcases hit : (cInTransitE L (esG (.fst (.var .zero)))
        (CryptoGames.SM.otherE (.fst (.snd (.var .zero)))) (.snd (.snd (.var .zero)))).eval
        (Env.cons (esE.eval ρ, argE.eval ρ) ρ) with _ | r1
    · rw [hit] at hmem; dsimp only [Comp.eval] at hmem; supp_norm; exact hDflt
    · have hr1Len := cInTransitE_msg_len hit (by dsimp only [esG]; m_dsimp; exact hes)
      rw [hit] at hmem; m_dsimp at hmem
      rw [memWFRun_bind] at hmem; obtain ⟨vrOut, hVr, hmem⟩ := hmem
      rcases hvrEq : vrOut.1 with _ | (_ | ⟨st', t', i', m'⟩)
      · rw [hvrEq] at hmem; dsimp only [esMk, esG] at hmem; m_dsimp at hmem
        m_pure hmem; exact hDflt
      · rw [hvrEq] at hmem; dsimp only [esMk, esG] at hmem; m_dsimp at hmem; m_pure hmem
        exact ⟨sharedWF_df_dl_some hWin hℓ hq32 hW hPt q_dl .rejected trivial,
          ite_cGsSetWin_preserves rfl hesNext⟩
      · obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecvC_wf hq32 hmq hOk hVr hvrEq
          (pGet_st_inv (by dsimp only [esG]; m_dsimp; exact hes))
          hser (fun r hr => by injection hr with hr; subst hr; exact hr1Len)
        rw [hvrEq] at hmem; m_dsimp at hmem
        rw [memWFRun_bind] at hmem; obtain ⟨accOut, hCommit, hmem⟩ := hmem
        have ⟨hesAcc, hsAccFn⟩ := commitEC_wf hOk hCommit
          (by dsimp only [esG]; m_dsimp; exact hesNext) hst' hesNext
        rcases haccEq : accOut.1 with _ | s_acc
        · rw [haccEq] at hmem; m_pure hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesAcc⟩
        · have hsAcc := hsAccFn s_acc haccEq
          rw [haccEq] at hmem; dsimp only [esSetG, esMk] at hmem; m_dsimp at hmem; m_pure hmem
          exact ⟨sharedWF_df_dl_some hWin hℓ hq32 hW hPt q_dl _
            ⟨ht60, hi60, encode_ite_le (Nat.le_of_lt (by change 1 < _; omega)) hmLen⟩,
            ite_cGsSetWin_preserves rfl hsAcc⟩

attribute [local irreducible] deliverEC

private theorem injectECGen_wf {L Δ qepE tStar : ℕ} (hmq : m + 1 ≤ q) (b1 : Bool)
    {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT} (hOk : MultiHooksOk w n q hk)
    (cfg : ConfigEC (mOps ℓ B0 Pt C Dh encPt encT idOf lam))
    {Γ'} {esE argE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((injectECGen b1 hk L Δ qepE tStar cfg esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) {q_ij : Party × Fig8C Pt}
    (hser : 9 * (argE.eval ρ).2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inr q_ij))) (out.1.map smRrDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hesNext := hes.mono (Nat.le_succ m)
  have hDflt : sharedWF_df Pt ℓ w n q (.inl (.inl (.inr q_ij))) default ∧
      MultiGsInv ℓ n (m + 1) (esE.eval ρ).1 := ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
  have hRej : sharedWF_df Pt ℓ w n q (.inl (.inl (.inr q_ij))) (some .rejected) ∧
      MultiGsInv ℓ n (m + 1) (esE.eval ρ).1 :=
    ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt q_ij .rejected trivial, hesNext⟩
  dsimp only [injectECGen] at hmem; rw [ite_bool_eq_true] at hmem
  cases b1 <;> (
    dsimp only [cond, injectEC, injectECB1] at hmem; m_dsimp at hmem
    rw [pure_bind] at hmem
    refine memWFRun_ite_elim hmem (fun _ hmem => by supp_norm; exact hDflt) (fun _ hmem => ?_)
    rw [memWFRun_bind] at hmem; obtain ⟨vrOut, hVr, hmem⟩ := hmem
    rcases hvrEq : vrOut.1 with _ | (_ | ⟨st', t', i', m'⟩)
    · rw [hvrEq] at hmem; dsimp only [esMk, esG] at hmem; m_dsimp at hmem; m_pure hmem; exact hDflt
    · rw [hvrEq] at hmem; dsimp only [esSetH, esMk, esG] at hmem; m_dsimp at hmem
      m_pure hmem; exact hRej
    · obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecvC_wf hq32 hmq hOk hVr hvrEq
        (pGet_st_inv (by dsimp only [esG]; m_dsimp; exact hes)) hser (fun _ h => by cases h)
      rw [hvrEq] at hmem; m_dsimp at hmem
      refine memWFRun_ite_elim hmem
        (fun _ hmem => by
          dsimp only [esSetH, esMk, esG] at hmem; m_dsimp at hmem; m_pure hmem; exact hRej)
        (fun _ hmem => ?_)
      refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
      · rw [memWFRun_bind] at hmem; obtain ⟨accOut, hCommit, hmem⟩ := hmem
        have ⟨hesAcc, hsAccFn⟩ := commitEC_wf hOk hCommit
          (by dsimp only [esG]; m_dsimp; exact hesNext) hst' hesNext
        rcases haccEq : accOut.1 with _ | s_acc
        · rw [haccEq] at hmem; m_pure hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesAcc⟩
        · have hsAcc := hsAccFn s_acc haccEq
          rw [haccEq] at hmem; dsimp only [esSetG, esMk] at hmem; m_dsimp at hmem; m_pure hmem
          exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt q_ij _ ⟨ht60, hi60, hmLen⟩, hsAcc⟩
      · dsimp only [esSetG, esSetH, esMk, esG] at hmem; m_dsimp at hmem; m_pure hmem
        exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt q_ij .rejected trivial,
          ite_cGsSetWin_preserves rfl hesNext⟩)

attribute [local irreducible] injectEC injectECB1

local macro "close_deliverForge" hmem:ident hes:ident hWin:ident hℓ:ident hq32:ident
    hW:ident hPt:ident hmq:ident hOk:ident hser:ident q_df:ident ℓ:ident w:ident n:ident q:ident : tactic =>
  `(tactic| (
    have hesNext := ($hes:term).mono (Nat.le_succ _)
    have hDflt : sharedWF_df _ $ℓ:term $w:term $n:term $q:term (.inr $q_df:term) default ∧
        MultiGsInv $ℓ:term $n:term (_ + 1) _ := ⟨sharedWF_df_dflt $ℓ:term $w:term $n:term $q:term _, hesNext⟩
    have hRej : sharedWF_df _ $ℓ:term $w:term $n:term $q:term (.inr $q_df:term) (some .rejected) ∧
        MultiGsInv $ℓ:term $n:term (_ + 1) _ :=
      ⟨sharedWF_df_df_some $hWin:term $hℓ:term $hq32:term $hW:term $hPt:term $q_df:term
        .rejected trivial, hesNext⟩
    m_dsimp at $hmem:ident; rw [pure_bind] at $hmem:ident
    refine memWFRun_ite_elim $hmem:term (fun _ hmem => by m_pure hmem; exact hDflt) (fun _ hmem => ?_)
    rcases hit : (cInTransitE _ (esG (.fst (.var .zero)))
        (CryptoGames.SM.otherE (.fst (.snd (.var .zero))))
        (.fst (.snd (.snd (.var .zero))))).eval _ with _ | r1
    · rw [hit] at hmem; dsimp only [Comp.eval] at hmem; m_pure hmem; exact hDflt
    · rw [hit] at hmem; m_dsimp at hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => by m_pure hmem; exact hDflt) (fun _ hmem => ?_)
      rw [memWFRun_bind] at hmem; obtain ⟨vrOut, hVr, hmem⟩ := hmem
      rcases hvrEq : vrOut.1 with _ | (_ | ⟨st', t', i', m'⟩)
      · rw [hvrEq] at hmem; dsimp only [esMk, esG] at hmem; m_dsimp at hmem; m_pure hmem; exact hDflt
      · rw [hvrEq] at hmem; dsimp only [esSetH, esMk, esG] at hmem; m_dsimp at hmem
        m_pure hmem; exact hRej
      · obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecvC_wf $hq32:term $hmq:term $hOk:term hVr hvrEq
          (pGet_st_inv (by dsimp only [esG]; m_dsimp; exact $hes:term)) $hser:term (fun _ h => by cases h)
        rw [hvrEq] at hmem; m_dsimp at hmem
        refine memWFRun_ite_elim hmem
          (fun _ hmem => by
            dsimp only [esSetH, esMk, esG] at hmem; m_dsimp at hmem; m_pure hmem; exact hRej)
          (fun _ hmem => ?_)
        refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
        · rw [memWFRun_bind] at hmem; obtain ⟨accOut, hCommit, hmem⟩ := hmem
          have ⟨hesAcc, hsAccFn⟩ := commitEC_wf $hOk:term hCommit
            (by dsimp only [esG]; m_dsimp; exact hesNext) hst' hesNext
          rcases haccEq : accOut.1 with _ | s_acc
          · rw [haccEq] at hmem; m_pure hmem
            exact ⟨sharedWF_df_dflt $ℓ:term $w:term $n:term $q:term _, hesAcc⟩
          · have hsAcc := hsAccFn s_acc haccEq
            rw [haccEq] at hmem; dsimp only [esSetG, esMk] at hmem; m_dsimp at hmem; m_pure hmem
            exact ⟨sharedWF_df_df_some $hWin:term $hℓ:term $hq32:term $hW:term $hPt:term $q_df:term
              _ ⟨ht60, hi60, hmLen⟩, hsAcc⟩
        · dsimp only [esSetG, esSetH, esMk, esG] at hmem; m_dsimp at hmem; m_pure hmem
          exact ⟨sharedWF_df_df_some $hWin:term $hℓ:term $hq32:term $hW:term $hPt:term $q_df:term
            .rejected trivial, ite_cGsSetWin_preserves rfl hesNext⟩))

private theorem deliverForgeEC_wf {L Δ qepE : ℕ} (hmq : m + 1 ≤ q)
    {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT} (hOk : MultiHooksOk w n q hk)
    (cfg : ConfigEC (mOps ℓ B0 Pt C Dh encPt encT idOf lam))
    {Γ'} {esE argE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((deliverForgeEC hk L Δ qepE cfg esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) {q_df : Party × Fig8C Pt × Fig8C Pt}
    (hser : 9 * (argE.eval ρ).2.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    sharedWF_df Pt ℓ w n q (.inr q_df) (out.1.map smRrDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  dsimp only [deliverForgeEC] at hmem
  close_deliverForge hmem hes hWin hℓ hq32 hW hPt hmq hOk hser q_df ℓ w n q

private theorem deliverForgeECB1_wf {L qepE tStar : ℕ} (hmq : m + 1 ≤ q)
    {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT} (hOk : MultiHooksOk w n q hk)
    (cfg : ConfigEC (mOps ℓ B0 Pt C Dh encPt encT idOf lam))
    {Γ'} {esE argE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((deliverForgeECB1 hk L qepE tStar cfg esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) {q_df : Party × Fig8C Pt × Fig8C Pt}
    (hser : 9 * (argE.eval ρ).2.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    sharedWF_df Pt ℓ w n q (.inr q_df) (out.1.map smRrDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  dsimp only [deliverForgeECB1] at hmem
  close_deliverForge hmem hes hWin hℓ hq32 hW hPt hmq hOk hser q_df ℓ w n q

private theorem deliverForgeECGen_wf {L Δ qepE tStar : ℕ} (hmq : m + 1 ≤ q) (b1 : Bool)
    {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT} (hOk : MultiHooksOk w n q hk)
    (cfg : ConfigEC (mOps ℓ B0 Pt C Dh encPt encT idOf lam))
    {Γ'} {esE argE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((deliverForgeECGen b1 hk L Δ qepE tStar cfg esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) {q_df : Party × Fig8C Pt × Fig8C Pt}
    (hser : 9 * (argE.eval ρ).2.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    sharedWF_df Pt ℓ w n q (.inr q_df) (out.1.map smRrDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  dsimp only [deliverForgeECGen] at hmem
  cases b1
  · exact deliverForgeEC_wf hWin hℓ hq32 hW hPt hmq hOk cfg hmem hes hser
  · exact deliverForgeECB1_wf hWin hℓ hq32 hW hPt hmq hOk cfg hmem hes hser

attribute [local irreducible] deliverForgeEC deliverForgeECB1

omit hWin hℓ hq32 hW hPt in
private theorem corrECBoth_wf {L l : ℕ} (hmq : m < q) (shifted : Bool)
    {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT} (hOk : MultiHooksOk w n q hk)
    (π : Policy) {Γ'} {esE pE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n)
      (((if shifted then corrECShiftedPaper hk L l π esE pE else corrECPaper hk L π esE pE)).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) (P : Party) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) (out.1.map ckaPsDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hesNext := hes.mono (Nat.le_succ m)
  have hDflt : sharedWF_df Pt ℓ w n q (.inl (.inr P)) default ∧
      MultiGsInv ℓ n (m + 1) (esE.eval ρ).1 := ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
  rw [ite_bool_eq_true] at hmem
  cases shifted <;> (
    dsimp only [cond, corrECPaper, corrECShiftedPaper] at hmem; m_dsimp at hmem
    rw [pure_bind] at hmem
    split_ifs at hmem <;> (try (
      try (dsimp only [esSetAbort, esMk, esG] at hmem; m_dsimp at hmem)
      m_pure hmem; exact hDflt))
    rw [memWFRun_bind] at hmem; obtain ⟨revOut, hRev, hmem⟩ := hmem
    rcases hrevEq : revOut.1 with _ | ps
    · rw [hrevEq] at hmem; dsimp only [esMk, esG] at hmem; m_dsimp at hmem; m_pure hmem; exact hDflt
    · have hCr := hOk.reveal_ok hmq hRev
        (pGet_st_inv (by dsimp only [esG]; m_dsimp; exact hes)) ps P hrevEq
      rw [hrevEq] at hmem; dsimp only [esMk] at hmem; m_dsimp at hmem; m_pure hmem
      exact ⟨hCr, by first
        | exact cAfterCorrE_preserves (by dsimp only [esG]; m_dsimp; exact hesNext)
        | exact cAfterCorrShiftedE_preserves (by dsimp only [esG]; m_dsimp; exact hesNext)⟩)

attribute [local irreducible] corrECPaper corrECShiftedPaper

/-- Unified `MemWFRun` step lemma for both `implECDFPaper` (`shifted = false`) and
`implECDFShiftedPaperGen` (`shifted = true`). -/
private theorem implECDFBoth_wf {L l Δ qepE tStar : ℕ} (shifted b1 : Bool) (maxSkip : ℕ)
    (hmq : m + 1 ≤ q) {hk : mHooks ℓ B0 Pt C Dh encPt encT idOf lam hsT}
    (hOk : MultiHooksOk w n q hk) (mo : Mode) (t : (Fig8DFG Pt ℓ).Domain)
    (ht : dfQueryFit Pt ℓ n t) (es0 : (esTy (mVpTy ℓ Pt) hsT).denote)
    (hes : MultiGsInv ℓ n m es0.1) {out}
    (hmem : MemWFRun (WF_M ℓ n)
      (((if shifted then
          implECDFShiftedPaperGen b1 hk L l Δ qepE maxSkip tStar
            (modeCfgEC (mOps ℓ B0 Pt C Dh encPt encT idOf lam) mo) mo.policy
            (.var .zero) (.var (.succ .zero))
        else
          implECDFPaper hk L Δ qepE maxSkip
            (modeCfgEC (mOps ℓ B0 Pt C Dh encPt encT idOf lam) mo) mo.policy
            (.var .zero) (.var (.succ .zero)))).eval
        (.cons es0 (.cons ((mCodec ℓ Pt).qenc t) .nil))) out) :
    sharedWF_df Pt ℓ w n q t ((mCodec ℓ Pt).rdec t out.1) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hCfgMsg : ∀ {Γ''} (eE : Expr _ Γ'' .nat) (bE : Expr _ Γ'' .bool)
      (m0E m1E : Expr _ Γ'' (.base CKASort.msg)) (ρ' : Env Γ''),
      ((modeCfgEC (mOps ℓ B0 Pt C Dh encPt encT idOf lam) mo).challMsgE eE bE m0E m1E).eval ρ' =
        m0E.eval ρ' ∨
      ((modeCfgEC (mOps ℓ B0 Pt C Dh encPt encT idOf lam) mo).challMsgE eE bE m0E m1E).eval ρ' =
        m1E.eval ρ' := fun _ bE _ _ ρ' => by
    dsimp only [modeCfgEC]; m_dsimp; by_cases hb : bE.eval ρ' = true <;> simp [hb]
  rw [ite_bool_eq_true] at hmem
  cases shifted <;> (
    rcases t with (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩) <;>
    ( dsimp only [cond, implECDFPaper, implECDFShiftedPaperGen,
        mCodec, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec] at hmem ⊢
      rw [comp_eval_bind_ret_m] at hmem )
    · rw [comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_bind_m, memWFRun_bind] at hmem
      obtain ⟨p0, hp0, hret⟩ := hmem
      m_dsimp at hret; m_pure hret; dsimp only [implECPaper, implECShiftedPaperGen] at hp0
      rw [comp_eval_bind_ret_m,
        comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
        comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
        comp_eval_bind_m, memWFRun_bind] at hp0
      obtain ⟨p1, hp1, hret1⟩ := hp0
      m_dsimp at hret1; m_pure hret1; dsimp only at ⊢
      exact transmitEC_wf hWin hℓ hq32 hW hPt hmq hOk mo.policy hp1 hes rfl (dfQueryFit_tr_msg_len_le ht)
    · rw [comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_bind_m, memWFRun_bind] at hmem
      obtain ⟨p0, hp0, hret⟩ := hmem
      m_dsimp at hret; m_pure hret; dsimp only [implECPaper, implECShiftedPaperGen] at hp0
      rw [comp_eval_bind_ret_m,
        comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
        comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inr_m _ _ _ _ (by m_dsimp),
        comp_eval_bind_m, memWFRun_bind] at hp0
      obtain ⟨p1, hp1, hret1⟩ := hp0
      m_dsimp at hret1; m_pure hret1; dsimp only at ⊢
      obtain ⟨hm0, hm1⟩ := dfQueryFit_ch_msg_len_le ht
      exact challEC_wf hWin hℓ hq32 hW hPt hmq hOk _ hCfgMsg mo.policy hp1 hes rfl rfl hm0 hm1
    · rw [comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_bind_m, memWFRun_bind] at hmem
      obtain ⟨p0, hp0, hret⟩ := hmem
      m_dsimp at hret; m_pure hret; dsimp only [implECPaper, implECShiftedPaperGen] at hp0
      rw [comp_eval_bind_ret_m,
        comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
        comp_eval_caseSum_inr_m _ _ _ _ (by m_dsimp), comp_eval_bind_m, memWFRun_bind] at hp0
      obtain ⟨p1, hp1, hret1⟩ := hp0
      m_dsimp at hret1; m_pure hret1; dsimp only at ⊢
      exact deliverEC_wf hWin hℓ hq32 hW hPt maxSkip hmq hOk _ hp1 hes (dfQueryFit_dl_ser_le ht)
    · rw [comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_bind_m, memWFRun_bind] at hmem
      obtain ⟨p0, hp0, hret⟩ := hmem
      m_dsimp at hret; m_pure hret; dsimp only [implECPaper, implECShiftedPaperGen] at hp0
      rw [comp_eval_bind_ret_m,
        comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inr_m _ _ _ _ (by m_dsimp),
        comp_eval_bind_m, memWFRun_bind] at hp0
      obtain ⟨p1, hp1, hret1⟩ := hp0
      m_dsimp at hret1; m_pure hret1; dsimp only at ⊢
      first
      | exact injectECGen_wf hWin hℓ hq32 hW hPt hmq false (tStar := 0) hOk _ hp1 hes
          (dfQueryFit_ij_ser_le ht)
      | exact injectECGen_wf hWin hℓ hq32 hW hPt hmq b1 hOk _ hp1 hes (dfQueryFit_ij_ser_le ht)
    · rw [comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_bind_m, memWFRun_bind] at hmem
      obtain ⟨p0, hp0, hret⟩ := hmem
      m_dsimp at hret; m_pure hret; dsimp only [implECPaper, implECShiftedPaperGen] at hp0
      rw [comp_eval_bind_ret_m, comp_eval_caseSum_inr_m _ _ _ _ (by m_dsimp),
        comp_eval_bind_m, memWFRun_bind] at hp0
      obtain ⟨p1, hp1, hret1⟩ := hp0
      m_dsimp at hret1; m_pure hret1; dsimp only at ⊢
      first
      | exact corrECBoth_wf (Nat.lt_of_succ_le hmq) false (l := 0) hOk mo.policy hp1 hes P
      | exact corrECBoth_wf (Nat.lt_of_succ_le hmq) true hOk mo.policy hp1 hes P
    · rw [comp_eval_caseSum_inr_m _ _ _ _ (by m_dsimp), comp_eval_bind_m, memWFRun_bind] at hmem
      obtain ⟨p0, hp0, hret⟩ := hmem
      m_dsimp at hret; m_pure hret; dsimp only at ⊢
      first
      | exact deliverForgeECGen_wf hWin hℓ hq32 hW hPt hmq false (tStar := 0) hOk _ hp0 hes
          (dfQueryFit_df_ser_le ht)
      | exact deliverForgeECGen_wf hWin hℓ hq32 hW hPt hmq b1 hOk _ hp0 hes (dfQueryFit_df_ser_le ht))

/-! ### `MemWFRun` Hook Instances (`hooksFSMultiC`, `hooksFSMultiDFBucketPaperModeC`) -/

private theorem realParty_sharedWF_df_cr (hmq : m < q) {Γ}
    {vpE ssE vR'E : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ _} {ρ : Env Γ}
    {vp : mVpDen ℓ Pt} (hvp : MultiVPInv m vp) (hvpEq : vpE.eval ρ = vp)
    (hss60 : ∀ ss, ssE.eval ρ = some ss → ss.lastIndex < 2 ^ 60)
    (hvR' : vR'E.eval ρ = fun ep => unliftRsEntry (vp.2.2.2.1 ep)) (P : Party) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P))
      (some (ckaPsDec ((realPartyE vpE (vpΓ vpE) (vpRoot vpE) ssE vR'E).eval ρ))) := by
  dsimp only [realPartyE, vpMk, vpId, vpRoot, vpΓ, vpTcur, vpTcurNat, ckaPsDec]; m_dsimp
  rw [hvpEq, hvR']
  refine sharedWF_df_cr_some hWin hℓ hq32 hW hPt P _ (Nat.le_trans hvp.tcur_le (by omega))
    (fun ep hep => by dsimp only; rw [hvp.vr_gt_none ep hep]; rfl) hss60
    (fun ep rs hrs => by
      dsimp only at hrs
      rcases hv0 : vp.2.2.2.1 ep with _ | (rs0 | _)
      · rw [hv0] at hrs; cases hrs
      · rw [hv0] at hrs; injection hrs with hrs; subst hrs
        have hR := hvp.vr_reach ep rs0 hv0; have hLast := hR.1.1
        exact ⟨by bound_solve [maxForwardJumps],
          fun p hp => by have hp0 := hR.1.2 p hp; bound_solve [maxForwardJumps]⟩
      · rw [hv0] at hrs; cases hrs)
    (by dsimp only; have h1 := hvp.sk_sum_le; bound_solve [maxForwardJumps])

attribute [local irreducible]
  CryptoGames.SM.Construction.fsTransFindE
  CryptoGames.SM.Construction.fsTransFilterE
  CryptoGames.SM.Construction.fsMultiHsGetBookAt
  CryptoGames.SM.Construction.fsMultiHsSetBookAt
  CryptoGames.SM.Construction.fsMultiHsSetLfWin
  CryptoGames.SM.Construction.regSessMultiE
  CryptoGames.SM.Construction.regSessOptMultiE
  CryptoGames.SM.Construction.fsMultiDFBucketHsGetBookAt
  CryptoGames.SM.Construction.fsMultiDFBucketHsSetBookAt
  CryptoGames.SM.Construction.fsMultiDFBucketHsSetLfWin
  CryptoGames.SM.Construction.regSessMultiDFBucketE
  CryptoGames.SM.Construction.regSessOptMultiDFBucketE
  CryptoGames.SM.Construction.anyExtMultiDFVRE
  CryptoGames.SM.Construction.validGuessBucketParPaperE
  CryptoGames.SM.Construction.postLeakDFBucketE

omit hWin hℓ hW hPt in
private theorem fsSend_inl_ok (hmq : m + 1 ≤ q) {ss : RatchetSenderState (BitVec 256)}
    {hdr : Header Pt} {msg : LibsignalMsgPublicPart × Plain ℓ} (hLe : ss.lastIndex ≤ m) :
    let res := (fsAtomicB C ℓ encT idOf B0).send ss hdr msg
    (∀ ss', (Sum.inl res.1 : RatchetSenderState (BitVec 256) ⊕ ℕ) = .inl ss' →
      ss'.lastIndex ≤ m + 1) ∧
    res.2.1 < 2 ^ 60 ∧ (BitCodec.encode (some res.2)).length ≤ 48 * ℓ + 2 ^ 25 := by
  have hB := fsAtomicB_send_wf_bounds C ℓ 0 B0 encT idOf ss hdr msg (by omega)
  exact ⟨fun ss' hss' => by cases hss'; rw [hB.1]; omega, by rw [hB.2.1]; omega, hB.2.2⟩

local macro "close_fsMultiSend" hmem:ident ssvE:ident pairE:ident ρ:ident hOut:ident
    hq32:ident hmq:ident hssLe:ident ℓ:ident : tactic =>
  `(tactic| (
    try m_dsimp at $hmem:ident
    rw [pure_bind] at $hmem:ident; dsimp only at $hmem:ident
    generalize hssv : ($ssvE:term).eval $ρ:term = ssv0 at $hmem:ident
    rcases ssv0 with ss | sIdx
    · try m_dsimp at $hmem:ident
      m_pure $hmem:ident
      dsimp only [mOps, fig8CkaOpsShallow, ckaSchemeOps, ckaOps] at $hOut:ident; try m_dsimp at $hOut:ident
      injection $hOut:term with hP; rcases Prod.mk.inj hP with ⟨hp1, hp2⟩; subst hp1 hp2
      exact fsSend_inl_ok $hq32:term $hmq:term ($hssLe:term ss hssv)
    · try m_dsimp at $hmem:ident
      try (rw [memWFRun_bind] at $hmem:ident; obtain ⟨_, _, $hmem:ident⟩ := $hmem:term)
      refine memWFRun_ite_elim $hmem:term (fun _ hmem => by m_fail hmem $hOut:ident) (fun _ hmem => ?_)
      rw [memWFRun_bind] at hmem; obtain ⟨ctOpt, hQ, hmem⟩ := hmem
      have hCtOk : CtAnsOk $ℓ:term ctOpt := by
        generalize hp : ($pairE:term).eval $ρ:term = pair0 at hQ
        rcases pair0 with _ | mp <;> (
          dsimp only [mIface, fsaeadMultiHeaderAdIface] at hQ; try m_dsimp at hQ
          exact memWFRun_query_id hQ)
      rcases ctOpt with _ | ct0
      · try m_dsimp at hmem
        m_fail hmem $hOut:ident
      · try m_dsimp at hmem
        m_pure hmem
        injection $hOut:term with hP; rcases Prod.mk.inj hP with ⟨hp1, hp2⟩; subst hp1 hp2
        obtain ⟨h60, hLen⟩ := hCtOk ct0 rfl
        exact ⟨(fun _ h => nomatch h), h60, hLen⟩))

omit hWin hℓ hW hPt in
private theorem fsMultiFsSendC_wf {Δcka : ℕ} (la : Bool) (hmq : m + 1 ≤ q)
    {Γ'} (hE ctxE pE tE ssvE hdrE mE pairE) (ρ : Env Γ') {out}
    (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE :
        Comp (mOps ℓ B0 Pt C Dh encPt encT idOf lam) (mIface ℓ Pt) _ _).eval ρ) out)
    (hssLe : ∀ ss, ssvE.eval ρ = .inl ss → ss.lastIndex ≤ m)
    (ssv' : _) (ct : _) (hOut : out.1 = some (ssv', ct)) :
    (∀ ss', ssv' = .inl ss' → ss'.lastIndex ≤ m + 1) ∧ ct.1 < 2 ^ 60 ∧
    (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  cases la <;> (
    dsimp only [fsMultiFsSendC, ite_true_eq_true, ite_false_eq_true] at hmem
    close_fsMultiSend hmem ssvE pairE ρ hOut hq32 hmq hssLe ℓ)

omit hWin hℓ hW hPt in
private theorem fsMultiDFBucketFsSendC_wf {Δcka : ℕ} (la : Bool) (hmq : m + 1 ≤ q)
    {Γ'} (hE ctxE pE tE ssvE hdrE mE pairE) (ρ : Env Γ') {out}
    (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiDFBucketFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE :
        Comp (mOps ℓ B0 Pt C Dh encPt encT idOf lam) (mIface ℓ Pt) _ _).eval ρ) out)
    (hssLe : ∀ ss, ssvE.eval ρ = .inl ss → ss.lastIndex ≤ m)
    (ssv' : _) (ct : _) (hOut : out.1 = some (ssv', ct)) :
    (∀ ss', ssv' = .inl ss' → ss'.lastIndex ≤ m + 1) ∧ ct.1 < 2 ^ 60 ∧
    (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  dsimp only [fsMultiDFBucketFsSendC] at hmem
  close_fsMultiSend hmem ssvE pairE ρ hOut hq32 hmq hssLe ℓ

local macro "close_fsMultiRecv" hmem:ident rsvE:ident hdrE:ident eE:ident recE:ident ρ:ident
    hOut:ident q:ident m:ident C:ident ℓ:ident n:ident encT:ident idOf:ident
    hrsReach:ident hser:ident hrec:ident hmq:ident hq32:ident : tactic =>
  `(tactic| (
    let B0' := ($q:term + 1) * (maxForwardJumps + 1)
    have hmB0 : ($m:term + 1) * (maxForwardJumps + 1) ≤ B0' :=
      Nat.mul_le_mul_right (maxForwardJumps + 1) (Nat.le_succ_of_le $hmq:term)
    have hm60 : ($m:term + 1) * (maxForwardJumps + 1) < 2 ^ 60 := by
      dsimp only [maxForwardJumps]; clear * - $hmq:ident $hq32:ident; omega
    rw [comp_eval_bind_ret_m] at $hmem:ident
    rcases hrsv : ($rsvE:term).eval $ρ:term with rs | sIdx
    · rw [comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp; exact hrsv)] at $hmem:ident
      dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6,
        Expr.eval, Env.get_cons_zero, Env.get_cons_succ, mOps, fig8CkaOpsShallow,
        ckaSchemeOps, ckaOps, prngOps] at $hmem:ident
      rcases hfr : (fsAtomicB $C:term $ℓ:term $encT:term $idOf:term B0').receive rs
          (($hdrE:term).eval $ρ:term) (($eE:term).eval $ρ:term) with
        _ | ⟨rs1, i1, pm1⟩
      · rw [hfr] at $hmem:ident; dsimp only [Option.map] at $hmem:ident
        m_pure $hmem:ident; cases $hOut:ident
      · obtain ⟨hi, hrs1, hsk, hmLen⟩ := fsAtomicB_receive_wf_bounds $C:term $ℓ:term $n:term B0'
          $m:term $encT:term $idOf:term ($hrsReach:term rs hrsv) hmB0 $hser:term hfr
        rw [hfr] at $hmem:ident; dsimp only [Option.map] at $hmem:ident; m_pure $hmem:ident
        injection $hOut:term with h1; injection h1 with h2
        rcases Prod.mk.inj h2 with ⟨ha, h3⟩; rcases Prod.mk.inj h3 with ⟨hb, hc⟩; subst ha hb hc
        exact ⟨fun rs' hrs' => by cases hrs'; exact ⟨hrs1, rs, rfl, hsk⟩,
          lt_of_le_of_lt (le_trans (Nat.min_le_left _ _) hi) hm60, hmLen⟩
    · rw [comp_eval_caseSum_inr_m _ _ _ _ (by m_dsimp; exact hrsv)] at $hmem:ident
      m_dsimp at $hmem:ident
      try (rw [memWFRun_bind] at $hmem:ident; obtain ⟨_, _, $hmem:ident⟩ := $hmem:term)
      refine memWFRun_ite_elim $hmem:term (fun _ hmem => by m_fail hmem $hOut:ident) (fun _ hmem => ?_)
      rw [memWFRun_bind] at hmem; obtain ⟨resOpt, hQ, hmem⟩ := hmem
      have hResOk : ∀ msgIdx mo', resOpt = some (.inr (msgIdx, mo')) → msgIdx < 2 ^ 60 ∧
          ∀ m0, mo' = some m0 → (BitCodec.encode (some m0)).length ≤ 2 * $n:term + 48 * $ℓ:term + 2 ^ 25 := by
        split at hQ <;> (
          erw [memWFRun_map] at hQ; obtain ⟨ans, hQ, hDec⟩ := hQ
          erw [memWFRun_chal_query] at hQ
          exact recvAnsOk_of_map $hser:term hQ hDec)
      rcases resOpt with _ | (_ | ⟨msgIdx, mo'⟩)
      · m_dsimp at hmem; m_fail hmem $hOut:ident
      · m_dsimp at hmem; m_fail hmem $hOut:ident
      · obtain ⟨hi60, hmOk⟩ := hResOk msgIdx mo' rfl
        m_dsimp at hmem
        try refine memWFRun_ite_elim hmem (fun _ hmem => by m_fail hmem $hOut:ident) (fun _ hmem => ?_)
        rcases mo' with _ | m0
        · m_dsimp at hmem
          generalize hrec0 : ($recE:term).eval $ρ:term = rec0 at hmem
          rcases rec0 with _ | r0
          · m_dsimp at hmem; m_fail hmem $hOut:ident
          · dsimp only [cRecMsg] at hmem; m_dsimp at hmem; m_pure hmem
            injection $hOut:term with h1; injection h1 with h2
            rcases Prod.mk.inj h2 with ⟨ha, h3⟩; rcases Prod.mk.inj h3 with ⟨hb, hc⟩; subst ha hb hc
            exact ⟨(fun _ h => nomatch h), hi60, $hrec:term r0 hrec0⟩
        · m_dsimp at hmem; m_pure hmem
          injection $hOut:term with h1; injection h1 with h2
          rcases Prod.mk.inj h2 with ⟨ha, h3⟩; rcases Prod.mk.inj h3 with ⟨hb, hc⟩; subst ha hb hc
          exact ⟨(fun _ h => nomatch h), hi60, hmOk m0 rfl⟩))

omit hWin hℓ hW hPt in
private theorem fsMultiFsRecvC_wf {Δcka : ℕ} (la : Bool) (hmq : m + 1 ≤ q)
    {Γ'} (hE ctxE pE tE rsvE hdrE eE recE) (ρ : Env Γ') {out}
    (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiFsRecvC (q + 1) ((q + 1) * (maxForwardJumps + 1)) la Δcka
        hE ctxE pE tE rsvE hdrE eE recE :
        Comp (mOps ℓ ((q + 1) * (maxForwardJumps + 1)) Pt C Dh encPt encT idOf lam)
          (mIface ℓ Pt) _ _).eval ρ) out)
    (hrsReach : ∀ rs, rsvE.eval ρ = .inl rs → RSReachB maxForwardJumps m rs)
    (hser : 9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec : ∀ r, recE.eval ρ = some r → (BitCodec.encode (some r.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
    (rsv' : _) (idx : _) (mOut : _) (hOut : out.1 = some (some (rsv', idx, mOut))) :
    (∀ rs', rsv' = .inl rs' → RSReachB maxForwardJumps (m + 1) rs' ∧
      ∃ rs, rsvE.eval ρ = .inl rs ∧ rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxForwardJumps) ∧
    idx < 2 ^ 60 ∧ (BitCodec.encode (some mOut)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  cases la <;> (
    dsimp only [fsMultiFsRecvC, ite_true_eq_true, ite_false_eq_true] at hmem
    close_fsMultiRecv hmem rsvE hdrE eE recE ρ hOut q m C ℓ n encT idOf hrsReach hser hrec hmq hq32)

omit hWin hℓ hW hPt in
private theorem fsMultiDFBucketPaperFsRecvC_wf {Δcka : ℕ} (la : Bool) (hmq : m + 1 ≤ q)
    {Γ'} (hE ctxE pE tE rsvE hdrE eE recE) (ρ : Env Γ') {out}
    (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiDFBucketPaperFsRecvC (q + 1) ((q + 1) * (maxForwardJumps + 1)) la Δcka
        hE ctxE pE tE rsvE hdrE eE recE :
        Comp (mOps ℓ ((q + 1) * (maxForwardJumps + 1)) Pt C Dh encPt encT idOf lam)
          (mIface ℓ Pt) _ _).eval ρ) out)
    (hrsReach : ∀ rs, rsvE.eval ρ = .inl rs → RSReachB maxForwardJumps m rs)
    (hser : 9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec : ∀ r, recE.eval ρ = some r → (BitCodec.encode (some r.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
    (rsv' : _) (idx : _) (mOut : _) (hOut : out.1 = some (some (rsv', idx, mOut))) :
    (∀ rs', rsv' = .inl rs' → RSReachB maxForwardJumps (m + 1) rs' ∧
      ∃ rs, rsvE.eval ρ = .inl rs ∧ rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxForwardJumps) ∧
    idx < 2 ^ 60 ∧ (BitCodec.encode (some mOut)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  dsimp only [fsMultiDFBucketPaperFsRecvC] at hmem
  close_fsMultiRecv hmem rsvE hdrE eE recE ρ hOut q m C ℓ n encT idOf hrsReach hser hrec hmq hq32

local macro "close_reveal_ssH" hSs:ident vpE:ident ρ:ident hvp:ident : tactic =>
  `(tactic| (
    dsimp only [vpVS, mIface, fsaeadMultiHeaderAdIface] at $hSs:ident; try m_dsimp at $hSs:ident
    generalize hvs : (($vpE:term).eval $ρ:term).2.2.1 = vs0 at $hSs:ident
    rcases vs0 with _ | (ss0 | sIdx)
    · try m_dsimp at $hSs:ident
      supp_solve
    · try m_dsimp at $hSs:ident
      supp_norm; intro _ ss h1 h2; cases h1; cases h2; have := ($hvp:term).vs_le ss0 hvs; omega
    · try m_dsimp at $hSs:ident
      rw [memWFRun_bind] at $hSs:ident; obtain ⟨csOpt, hQ, $hSs:ident⟩ := $hSs:term
      have hCs := memWFRun_query_id hQ
      rcases csOpt with _ | ss1
      · try m_dsimp at $hSs:ident
        supp_solve
      · try m_dsimp at $hSs:ident
        supp_norm; intro _ ss h1 h2; cases h1; cases h2; exact hCs ss1 rfl))

private theorem fsMultiRevealC_wf (mo : Mode) (la : Bool) (hmq : m < q)
    {Γ'} (hE ctxE pE vpE) (ρ : Env Γ') {out}
    (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiRevealC (q + 1) mo la hE ctxE pE vpE :
        Comp (mOps ℓ B0 Pt C Dh encPt encT idOf lam) (mIface ℓ Pt) _ _).eval ρ) out)
    (hvp : MultiVPInv m (vpE.eval ρ)) (ps : _) (P : Party) (hOut : out.1 = some ps) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) (some (ckaPsDec ps)) := by
  cases la with
  | true =>
    dsimp only [fsMultiRevealC, ite_true_eq_true, vpVS] at hmem; m_dsimp at hmem
    rw [pure_bind] at hmem
    generalize hvs : (vpE.eval ρ).2.2.1 = vs0 at hmem
    rcases vs0 with _ | (ss0 | sIdx)
    · m_dsimp at hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => by m_fail hmem hOut) (fun _ hmem => ?_)
      rw [rangeListC_eval, pure_bind] at hmem; m_pure hmem; injection hOut with hps; subst hps
      refine realParty_sharedWF_df_cr hWin hℓ hq32 hW hPt hmq hvp ?_ ?_ ?_ P
      · rfl
      · intro _ h; cases h
      · refine unliftMultiVRE_eq_of_vpInv q hmq hvp ?_ ?_ <;> rfl
    · m_dsimp at hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => by m_fail hmem hOut) (fun _ hmem => ?_)
      rw [rangeListC_eval, pure_bind] at hmem; m_pure hmem; injection hOut with hps; subst hps
      refine realParty_sharedWF_df_cr hWin hℓ hq32 hW hPt hmq hvp ?_ ?_ ?_ P
      · rfl
      · intro ss hss; cases hss; have := hvp.vs_le ss0 hvs; omega
      · refine unliftMultiVRE_eq_of_vpInv q hmq hvp ?_ ?_ <;> rfl
    · dsimp only [Comp.eval] at hmem; m_fail hmem hOut
  | false =>
    dsimp only [fsMultiRevealC, ite_false_eq_true] at hmem; m_dsimp at hmem
    rw [pure_bind, memWFRun_bind] at hmem; obtain ⟨ssH, hSs, hmem⟩ := hmem
    have hSsOk : ∀ ssReal ss, ssH.1 = some ssReal → ssReal = some ss → ss.lastIndex < 2 ^ 60 := by
      close_reveal_ssH hSs vpE ρ hvp
    rcases hssEq : ssH.1 with _ | ssReal
    · rw [hssEq] at hmem; m_fail hmem hOut
    · rw [hssEq] at hmem; m_dsimp at hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => by m_fail hmem hOut) (fun _ hmem => ?_)
      rw [rangeListC_eval, pure_bind] at hmem; m_pure hmem; injection hOut with hps; subst hps
      refine realParty_sharedWF_df_cr hWin hℓ hq32 hW hPt hmq hvp ?_ ?_ ?_ P
      · rfl
      · intro ss hss; exact hSsOk ssReal ss hssEq hss
      · refine unliftMultiVRE_eq_of_vpInv q hmq hvp ?_ ?_ <;> rfl

private theorem fsMultiDFBucketRevealC_wf (la : Bool) (hmq : m < q)
    {Γ'} (hE ctxE pE vpE) (ρ : Env Γ') {out}
    (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiDFBucketRevealC (q + 1) la hE ctxE pE vpE :
        Comp (mOps ℓ B0 Pt C Dh encPt encT idOf lam) (mIface ℓ Pt) _ _).eval ρ) out)
    (hvp : MultiVPInv m (vpE.eval ρ)) (ps : _) (P : Party) (hOut : out.1 = some ps) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) (some (ckaPsDec ps)) := by
  dsimp only [fsMultiDFBucketRevealC] at hmem; m_dsimp at hmem
  rw [pure_bind, memWFRun_bind] at hmem; obtain ⟨ssH, hSs, hmem⟩ := hmem
  have hSsOk : ∀ ssReal ss, ssH.1 = some ssReal → ssReal = some ss → ss.lastIndex < 2 ^ 60 := by
    close_reveal_ssH hSs vpE ρ hvp
  rcases hssEq : ssH.1 with _ | ssReal
  · rw [hssEq] at hmem; m_fail hmem hOut
  · rw [hssEq] at hmem; m_dsimp at hmem
    rw [rangeListC_eval, pure_bind] at hmem
    refine memWFRun_ite_elim hmem (fun _ hmem => by m_fail hmem hOut) (fun _ hmem => ?_)
    m_pure hmem; injection hOut with hps; subst hps
    refine realParty_sharedWF_df_cr hWin hℓ hq32 hW hPt hmq hvp ?_ ?_ ?_ P
    · rfl
    · intro ss hss; exact hSsOk ssReal ss hssEq hss
    · refine unliftMultiDFVRE_eq_of_vpInv q hmq hvp ?_ ?_ <;> rfl

omit hWin hℓ hq32 hW hPt in
private theorem fsMultiDFBucketPaperModeStartRecvC_wf {Δbucket qepE : ℕ}
    (gMain : Bool) (tL : Option ℕ) (par : Bool)
    {Γ'} (hE ctxE pE tE γE σE tnE) (ρ : Env Γ') {out}
    (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiDFBucketPaperModeStartRecvC (q + 1) Δbucket qepE gMain tL par
        hE ctxE pE tE γE σE tnE :
        Comp (mOps ℓ B0 Pt C Dh encPt encT idOf lam) (mIface ℓ Pt) _ _).eval ρ) out)
    (γ' : _) (σ' : _) (rsv : _) (hOut : out.1 = some (some (γ', σ', rsv)))
    (rs : _) (hrs : rsv = .inl rs) :
    RSReachB maxForwardJumps 0 rs ∧ rs.skippedKeys = [] := by
  cases gMain with
  | true =>
    dsimp only [fsMultiDFBucketPaperModeStartRecvC, fsMultiDFBucketPaperMainStartRecvC,
      ite_true_eq_true] at hmem; m_dsimp at hmem; rw [pure_bind] at hmem; split at hmem
    · exact memWFRun_ite_elim hmem (fun _ _ => by supp_solve) (fun _ _ => by supp_solve)
    · revert rs hrs; supp_norm; intro _ hrs
      split at hrs <;> [ (cases hrs; exact fsAtomicB_initReceiver_ok _); cases hrs ]
  | false =>
    dsimp only [fsMultiDFBucketPaperModeStartRecvC, fsMultiDFBucketPaperStartRecvC,
      ite_false_eq_true] at hmem; m_dsimp at hmem; rw [pure_bind] at hmem; split at hmem
    · refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ _ => by supp_solve)
      refine memWFRun_ite_elim hmem (fun _ _ => by supp_solve) (fun _ hmem => ?_)
      refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ _ => by supp_solve)
      supp_norm; exact fsAtomicB_initReceiver_ok _
    · revert rs hrs; supp_norm; intro _ hrs
      split at hrs <;> [ (cases hrs; exact fsAtomicB_initReceiver_ok _); cases hrs ]

private theorem multiHooksOk_hooksFSMultiC (Δcka : ℕ) (mo : Mode) (gMain la : Bool) :
    let B0' := (q + 1) * (maxForwardJumps + 1)
    MultiHooksOk w n q
      (hooksFSMultiC (q + 1) B0' Δcka mo gMain la :
        mHooks ℓ B0' Pt C Dh encPt encT idOf lam _) := by
  intro B0'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ hmem _ _ _ _ hOut
    dsimp only [hooksFSMultiC, fsMultiStartSendC] at hmem; m_dsimp at hmem
    rw [pure_bind, memWFRun_bind] at hmem; obtain ⟨_, _, hmem⟩ := hmem
    rw [memWFRun_bind] at hmem; obtain ⟨_, _, hmem⟩ := hmem
    m_dsimp at hmem; supp_norm; intro _ hss; split at hss <;> [ (cases hss; rfl); cases hss ]
  · intro _ _ _ _ _ _ _ _ _ _ hmem _ _ _ hOut
    dsimp only [hooksFSMultiC, fsMultiStartRecvC] at hmem; m_dsimp at hmem
    rw [pure_bind] at hmem; split at hmem
    · refine memWFRun_ite_elim hmem (fun _ hmem => by m_fail hmem hOut) (fun _ hmem => ?_)
      refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => by m_fail hmem hOut)
      refine memWFRun_ite_elim hmem (fun _ hmem => by m_fail hmem hOut) (fun _ hmem => ?_)
      rw [memWFRun_bind] at hmem; obtain ⟨_, _, hmem⟩ := hmem; m_pure hmem
      injection hOut with h1; injection h1 with h2
      rcases Prod.mk.inj (Prod.mk.inj h2).2 with ⟨_, hrsv⟩
      intro _ hrs; rw [← hrsv] at hrs; cases hrs
    · supp_norm; intro _ hrs
      split at hrs <;> [ (cases hrs; exact fsAtomicB_initReceiver_ok _); cases hrs ]
  · intro m' hmq _ hE ctxE pE tE ssvE hdrE mE pairE ρ _ hmem hssLe _ _ hOut
    exact fsMultiFsSendC_wf hq32 la hmq hE ctxE pE tE ssvE hdrE mE pairE ρ hmem hssLe _ _ hOut
  · intro m' hmq _ hE ctxE pE tE rsvE hdrE eE recE ρ _ hmem hrsReach hser hrec _ _ _ hOut
    exact fsMultiFsRecvC_wf hq32 la hmq hE ctxE pE tE rsvE hdrE eE recE ρ
      hmem hrsReach hser hrec _ _ _ hOut
  · intro _ _ _ _ _ _ _ _ hmem _ hOut
    dsimp only [hooksFSMultiC, fsMultiCommitC] at hmem; m_dsimp at hmem; supp_solve
  · intro m' hmq _ hE ctxE pE vpE ρ _ hmem hvp _ _ hOut
    exact fsMultiRevealC_wf hWin hℓ hq32 hW hPt mo la hmq hE ctxE pE vpE ρ hmem hvp _ _ hOut

private theorem multiHooksOk_hooksFSMultiDFBucketPaperModeC
    (Δcka Δbucket qepE : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) :
    let B0' := (q + 1) * (maxForwardJumps + 1)
    MultiHooksOk w n q
      (hooksFSMultiDFBucketPaperModeC (q + 1) B0' Δcka Δbucket qepE gMain tL par la :
        mHooks ℓ B0' Pt C Dh encPt encT idOf lam _) := by
  intro B0'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ hmem _ _ _ _ hOut
    dsimp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketPaperStartSendC] at hmem
    m_dsimp at hmem
    rw [pure_bind, memWFRun_bind] at hmem; obtain ⟨_, _, hmem⟩ := hmem
    rw [memWFRun_bind] at hmem; obtain ⟨_, _, hmem⟩ := hmem
    m_dsimp at hmem; supp_norm; intro _ hss; split at hss <;> [ (cases hss; rfl); cases hss ]
  · intro _ _ _ _ _ _ _ _ _ _ hmem _ _ _ hOut _ hrs
    exact fsMultiDFBucketPaperModeStartRecvC_wf gMain tL par _ _ _ _ _ _ _ _ hmem _ _ _ hOut _ hrs
  · intro m' hmq _ hE ctxE pE tE ssvE hdrE mE pairE ρ _ hmem hssLe _ _ hOut
    exact fsMultiDFBucketFsSendC_wf hq32 la hmq hE ctxE pE tE ssvE hdrE mE pairE ρ hmem hssLe _ _ hOut
  · intro m' hmq _ hE ctxE pE tE rsvE hdrE eE recE ρ _ hmem hrsReach hser hrec _ _ _ hOut
    exact fsMultiDFBucketPaperFsRecvC_wf hq32 la hmq hE ctxE pE tE rsvE hdrE eE recE ρ
      hmem hrsReach hser hrec _ _ _ hOut
  · intro _ _ _ _ _ _ _ _ hmem _ hOut
    dsimp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketCommitC] at hmem
    m_dsimp at hmem; supp_solve
  · intro m' hmq _ hE ctxE pE vpE ρ _ hmem hvp _ _ hOut
    cases gMain with
    | true =>
      exact fsMultiDFBucketRevealC_wf hWin hℓ hq32 hW hPt la hmq hE ctxE pE vpE ρ hmem hvp _ _ hOut
    | false =>
      dsimp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketModeRevealC,
        fsMultiDFBucketForgedHdrRevealC, ite_false_eq_true] at hmem
      m_dsimp at hmem; rw [pure_bind] at hmem
      refine memWFRun_ite_elim hmem (fun _ _ => by supp_solve) (fun _ hmem => ?_)
      exact fsMultiDFBucketRevealC_wf hWin hℓ hq32 hW hPt la hmq _ _ _ _ _ hmem hvp _ _ hOut

local macro "close_initFSMulti" hmem:ident : tactic =>
  `(tactic| (
    m_dsimp at $hmem:ident
    rw [pure_bind, memWFRun_bind] at $hmem:ident; obtain ⟨_, _, $hmem:ident⟩ := $hmem:term
    rw [memWFRun_bind] at $hmem:ident; obtain ⟨_, _, $hmem:ident⟩ := $hmem:term
    rw [memWFRun_bind] at $hmem:ident; obtain ⟨_, _, $hmem:ident⟩ := $hmem:term
    dsimp only [esMk] at $hmem:ident; m_dsimp at $hmem:ident; m_pure $hmem:ident
    exact cGsInitE_mkParties_inv _ _ _ _ _ _ _
      (fun ss hss => by
        dsimp only [mOps, fig8CkaOpsShallow, ckaSchemeOps, ckaOps] at hss; m_dsimp at hss
        split at hss <;> [ (cases hss; rfl); cases hss ])
      (fun rs hrs => by
        dsimp only [mOps, fig8CkaOpsShallow, ckaSchemeOps, ckaOps] at hrs; m_dsimp at hrs
        split at hrs <;> [ (cases hrs; exact fsAtomicB_initReceiver_ok _); cases hrs ])))

omit hWin hℓ hq32 hW hPt in
private theorem initFSMultiEStateC_wf {L : ℕ} {mo : Mode} {Γ}
    {bE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool} {ρ : Env Γ} {es}
    (hmem : MemWFRun (WF_M ℓ n) ((initFSMultiEStateC L mo bE :
        Comp (mOps ℓ B0 Pt C Dh encPt encT idOf lam) (mIface ℓ Pt) _ _).eval ρ) es) :
    MultiGsInv ℓ n 0 es.1 := by
  dsimp only [initFSMultiEStateC] at hmem; close_initFSMulti hmem

omit hWin hℓ hq32 hW hPt in
private theorem initFSMultiDFBucketPaperEStateC_wf {L Δbucket qepE : ℕ} {tL : Option ℕ}
    {par : Bool} {Γ} {bE : Expr (mOps ℓ B0 Pt C Dh encPt encT idOf lam) Γ .bool} {ρ : Env Γ} {es}
    (hmem : MemWFRun (WF_M ℓ n) ((initFSMultiDFBucketPaperEStateC L Δbucket qepE tL par bE :
        Comp (mOps ℓ B0 Pt C Dh encPt encT idOf lam) (mIface ℓ Pt) _ _).eval ρ) es) :
    MultiGsInv ℓ n 0 es.1 := by
  dsimp only [initFSMultiDFBucketPaperEStateC] at hmem; close_initFSMulti hmem

private theorem bucketModeHandleDFPaperC_wf {Δcka Δbucket qepE : ℕ} (maxSkip : ℕ)
    (hmq : m + 1 ≤ q) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (t : (Fig8DFG Pt ℓ).Domain) (ht : dfQueryFit Pt ℓ n t)
    (st0 : (fsMultiDFBucketRedEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).denote)
    (hes : MultiGsInv ℓ n m st0.1.1) {out}
    (hmem : MemWFRun (WF_M ℓ n)
      ((bucketModeHandleDFPaperC (q + 1) ((q + 1) * (maxForwardJumps + 1)) Δcka Δbucket qepE
        maxSkip gMain la tL par (.var .zero) (.var (.succ .zero)) :
        Comp (mOps ℓ ((q + 1) * (maxForwardJumps + 1)) Pt C Dh encPt encT idOf lam)
          (mIface ℓ Pt) _ _).eval
        (.cons st0 (.cons ((mCodec ℓ Pt).qenc t) .nil))) out) :
    sharedWF_df Pt ℓ w n q t ((mCodec ℓ Pt).rdec t out.1) ∧
    MultiGsInv ℓ n (m + 1) out.2.1.1 := by
  have hOk := multiHooksOk_hooksFSMultiDFBucketPaperModeC (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (idOf := idOf) (lam := lam) hWin hℓ hq32 hW hPt Δcka Δbucket qepE gMain tL par la
  have hesNext := hes.mono (Nat.le_succ m)
  have hDflt : sharedWF_df Pt ℓ w n q t default ∧ MultiGsInv ℓ n (m + 1) st0.1.1 :=
    ⟨sharedWF_df_default ℓ w n q t, hesNext⟩
  rcases t with (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩) <;>
    ( dsimp only [bucketModeHandleDFPaperC, mCodec, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec] at hmem ⊢
      rw [comp_eval_bind_ret_m] at hmem )
  · have hmSent := dfQueryFit_tr_msg_len_le ht
    rw [comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
      comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
      comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
      comp_eval_bind_ret_m] at hmem
    m_dsimp at hmem ⊢
    refine memWFRun_ite_elim hmem (fun _ hmem => by m_pure hmem; exact hDflt) (fun _ hmem => ?_)
    split at hmem
    · m_pure hmem; exact hDflt
    · have hs1 := cEpMgmtE_preserves ‹(cEpMgmtE _ _ _ _ _).eval _ = some _›
        (by dsimp only [esG]; m_dsimp; exact hes)
      rw [memWFRun_bind] at hmem; obtain ⟨vsOut, hVs, hmem⟩ := hmem
      rcases hvsEq : vsOut.1 with _ | ⟨st', hdr, ct⟩
      · rw [hvsEq] at hmem; dsimp only [esMk, esG] at hmem; m_dsimp at hmem; m_pure hmem; exact hDflt
      · obtain ⟨hst', hhdr60, hct60, hctLen⟩ := vSendC_wf hq32 hmq hOk hVs hvsEq (pGet_st_inv hs1)
        rw [hvsEq] at hmem; dsimp only [esMk] at hmem; m_dsimp at hmem; m_pure hmem
        exact ⟨sharedWF_df_tr_of_len hWin hℓ hq32 hW hPt (P, pm, r) hdr hhdr60 ct hct60 hctLen,
          cRecordE_preserves (by m_dsimp; exact hs1.mono (Nat.le_succ m)) (by m_dsimp; exact hst')
            (by m_dsimp; exact hmSent)⟩
  · rw [comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
      comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
      comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inr_m _ _ _ _ (by m_dsimp)] at hmem
    m_dsimp at hmem ⊢; m_pure hmem; exact hDflt
  · rw [comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
      comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
      comp_eval_caseSum_inr_m _ _ _ _ (by m_dsimp), comp_eval_bind_m, memWFRun_bind] at hmem
    obtain ⟨p0, hp0, hret⟩ := hmem; m_dsimp at hret; m_pure hret; dsimp only at ⊢
    exact deliverEC_wf hWin hℓ hq32 hW hPt maxSkip hmq hOk _ hp0 hes (dfQueryFit_dl_ser_le ht)
  · rw [comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
      comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp), comp_eval_caseSum_inr_m _ _ _ _ (by m_dsimp),
      comp_eval_bind_m, memWFRun_bind] at hmem
    obtain ⟨p0, hp0, hret⟩ := hmem; m_dsimp at hret; m_pure hret; dsimp only at ⊢
    exact injectECGen_wf hWin hℓ hq32 hW hPt hmq false (tStar := 0) hOk _ hp0 hes
      (dfQueryFit_ij_ser_le ht)
  · rw [comp_eval_caseSum_inl_m _ _ _ _ (by m_dsimp),
      comp_eval_caseSum_inr_m _ _ _ _ (by m_dsimp)] at hmem
    m_dsimp at hmem ⊢
    refine memWFRun_ite_elim hmem (fun _ hmem => by m_pure hmem; exact hDflt) (fun _ hmem => ?_)
    rw [memWFRun_bind] at hmem; obtain ⟨revOut, hRev, hmem⟩ := hmem
    rcases hrevEq : revOut.1 with _ | ps
    · rw [hrevEq] at hmem; dsimp only [esMk, esG] at hmem; m_dsimp at hmem; m_pure hmem; exact hDflt
    · have hCr := hOk.reveal_ok (Nat.lt_of_succ_le hmq) hRev (pGet_st_inv hes) ps P hrevEq
      rw [hrevEq] at hmem; dsimp only [esMk] at hmem; m_dsimp at hmem; m_pure hmem
      exact ⟨hCr, cAfterCorrE_preserves hesNext⟩
  · rw [comp_eval_caseSum_inr_m _ _ _ _ (by m_dsimp), comp_eval_bind_m, memWFRun_bind] at hmem
    obtain ⟨p0, hp0, hret⟩ := hmem; m_dsimp at hret; m_pure hret; dsimp only at ⊢
    exact deliverForgeECGen_wf hWin hℓ hq32 hW hPt hmq false (tStar := 0) hOk _ hp0 hes
      (dfQueryFit_df_ser_le ht)

private theorem memWFRed_redFSAuthDFShiftedPaperMultiGenProg
    {Δcka qepE l tStar : ℕ} (authH la : Bool) :
    let B0' := (q + 1) * (maxForwardJumps + 1)
    MemWFRed (WF_M ℓ n) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redFSAuthDFShiftedPaperMultiGenProg (q + 1) B0' Δcka qepE maxForwardJumps l tStar authH la :
        CostedReduction (mOps ℓ B0' Pt C Dh encPt encT idOf lam) (mIface ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) where
  default_fit := sharedWF_df_default ℓ w n q
  step_fit := by
    have hOk := multiHooksOk_hooksFSMultiC (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) hWin hℓ hq32 hW hPt Δcka ⟨authH, some (l - 1), tStar⟩ false la
    refine ⟨fun k es => MultiGsInv ℓ n (q - k) es.1, ?_, ?_⟩
    · intro ⟨⟨⟩, sR0⟩ hp
      dsimp only [redFSAuthDFShiftedPaperMultiGenProg, Comp.eval, Expr.eval, Env.get_cons_zero] at hp
      rw [memWFRun_bind] at hp; obtain ⟨_, hes, hp⟩ := hp
      dsimp only [Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero] at hp
      rw [memWFRun_pure] at hp; cases hp
      simpa only [Nat.sub_self] using initFSMultiEStateC_wf hes
    · intro k hkLt t ht sR hsR ⟨ans, sR'⟩ hp
      dsimp only [CostedReduction.impl, redFSAuthDFShiftedPaperMultiGenProg, handlerImpl,
        StateT.run_mk] at hp
      erw [memWFRun_bind] at hp; obtain ⟨r0, h1, h2⟩ := hp; rw [memWFRun_pure] at h2; cases h2
      obtain ⟨hWF, hGs'⟩ := implECDFBoth_wf hWin hℓ hq32 hW hPt true (!authH) maxForwardJumps
        (m := q - (k + 1)) (by omega) hOk ⟨true, some (l - 1), tStar⟩ t ht sR hsR h1
      rw [show q - (k + 1) + 1 = q - k by omega] at hGs'; exact ⟨hWF, hGs'⟩

private theorem memWFRed_redFSAuthDFPaperMultiProg
    {Δcka qepE : ℕ} (la : Bool) (tL : Option ℕ) (tStar : ℕ) :
    let B0' := (q + 1) * (maxForwardJumps + 1)
    MemWFRed (WF_M ℓ n) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redFSAuthDFPaperMultiProg (q + 1) B0' Δcka qepE maxForwardJumps la tL tStar :
        CostedReduction (mOps ℓ B0' Pt C Dh encPt encT idOf lam) (mIface ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) where
  default_fit := sharedWF_df_default ℓ w n q
  step_fit := by
    have hOk := multiHooksOk_hooksFSMultiC (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) hWin hℓ hq32 hW hPt Δcka ⟨true, tL, tStar⟩ false la
    refine ⟨fun k es => MultiGsInv ℓ n (q - k) es.1, ?_, ?_⟩
    · intro ⟨⟨⟩, sR0⟩ hp
      dsimp only [redFSAuthDFPaperMultiProg, Comp.eval, Expr.eval, Env.get_cons_zero] at hp
      rw [memWFRun_bind] at hp; obtain ⟨_, hes, hp⟩ := hp
      dsimp only [Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero] at hp
      rw [memWFRun_pure] at hp; cases hp
      simpa only [Nat.sub_self] using initFSMultiEStateC_wf hes
    · intro k hkLt t ht sR hsR ⟨ans, sR'⟩ hp
      dsimp only [CostedReduction.impl, redFSAuthDFPaperMultiProg, handlerImpl, StateT.run_mk] at hp
      erw [memWFRun_bind] at hp; obtain ⟨r0, h1, h2⟩ := hp; rw [memWFRun_pure] at h2; cases h2
      obtain ⟨hWF, hGs'⟩ := implECDFBoth_wf hWin hℓ hq32 hW hPt (l := 0) (tStar := 0) false false
        maxForwardJumps (m := q - (k + 1)) (by omega) hOk ⟨true, tL, tStar⟩ t ht sR hsR h1
      rw [show q - (k + 1) + 1 = q - k by omega] at hGs'; exact ⟨hWF, hGs'⟩

private theorem memWFRed_redFSAuthDFPaperMultiBucketModeProg
    {Δcka Δbucket qepE : ℕ} (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    let B0' := (q + 1) * (maxForwardJumps + 1)
    MemWFRed (WF_M ℓ n) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0' Δcka Δbucket qepE maxForwardJumps
        gMain la tL par :
        CostedReduction (mOps ℓ B0' Pt C Dh encPt encT idOf lam) (mIface ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) where
  default_fit := sharedWF_df_default ℓ w n q
  step_fit := by
    refine ⟨fun k st => MultiGsInv ℓ n (q - k) st.1.1, ?_, ?_⟩
    · intro ⟨⟨⟩, sR0⟩ hp
      dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
        Comp.eval, Expr.eval, Env.get_cons_zero] at hp
      rw [memWFRun_bind] at hp; obtain ⟨_, hes, hp⟩ := hp
      dsimp only [Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero] at hp
      rw [memWFRun_pure] at hp; cases hp
      simpa only [Nat.sub_self] using initFSMultiDFBucketPaperEStateC_wf hes
    · intro k hkLt t ht sR hsR ⟨ans, sR'⟩ hp
      dsimp only [CostedReduction.impl, redFSAuthDFPaperMultiBucketModeProg,
        redFSAuthDFPaperMultiBucketModeProgGen, handlerImpl, StateT.run_mk] at hp
      erw [memWFRun_bind] at hp; obtain ⟨r0, h1, h2⟩ := hp; rw [memWFRun_pure] at h2; cases h2
      obtain ⟨hWF, hGs'⟩ := bucketModeHandleDFPaperC_wf hWin hℓ hq32 hW hPt maxForwardJumps
        (m := q - (k + 1)) (by omega) gMain la tL par t ht sR hsR h1
      rw [show q - (k + 1) + 1 = q - k by omega] at hGs'; exact ⟨hWF, hGs'⟩

end EngineCore

end EngineSteps

end MultiShallowEngine

/-! ## 3. Unconditional `outerDFMultiFsCoreFit` & `v1SessionRedsHaltedClamped_outerDFDslFitHoles` -/

section CoreFitAssembly

private theorem handle_queries_le_two_of_total {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (la : Bool)
    (h : R.totalQueries (fun _ => 1) (fun _ => 0) 1 = 1 * (if la then 1 else 2)) :
    R.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  dsimp only [CostedReduction.totalQueries] at h
  cases la <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> omega

/-- **Unconditional `OuterDFMultiFsCoreFit`** closing all 4 Stage-2 multi-session FS-AEAD
obligations (`b1_fit`, `b2_fit`, `unshifted_fit`, `bucket_fit`) under the standard WordRAM
Session hypotheses. -/
theorem outerDFMultiFsCoreFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) :
    OuterDFMultiFsCoreFit Pt ℓ w n q C Dh encPt encT idOf lam where
  b1_fit stage la j qR qep0 t _ _ :=
    dslRedWFit_compileFsMultiDFAtomic hq32 C Dh encPt encT idOf lam stage la j qep0 qR
      ((q + 1) * (maxForwardJumps + 1)) _
      (by simp [redFSAuthDFShiftedDir2PaperMultiProg, redFSAuthDFShiftedPaperMultiGenProg,
            initFSMultiEStateC, CryptoGames.SM.Construction.rootFSMultiC,
            CryptoGames.SM.Construction.lookupMultiFC, Comp.queries])
      (handle_queries_le_two_of_total _ la (by
        have h : (redFSAuthDFShiftedPaperMultiGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 0
            qep0 maxForwardJumps (t - 1) t false la :
            CostedReduction (mOps ℓ ((q + 1) * (maxForwardJumps + 1)) Pt C Dh encPt encT idOf lam)
              (mIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool).totalQueries
            (fun _ => 1) (fun _ => 0) 1 = 1 * (if la then 1 else 2) := by simp
        exact h))
      fun hℓ => (memWFRed_redFSAuthDFShiftedPaperMultiGenProg (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (idOf := idOf) (lam := lam) hWin hℓ hq32 hW hPt false la).toDslRedWFit
  b2_fit stage la j qR qep0 t _ _ :=
    dslRedWFit_compileFsMultiDFAtomic hq32 C Dh encPt encT idOf lam stage la j qep0 qR
      ((q + 1) * (maxForwardJumps + 1)) _
      (by simp [redFSAuthDFShiftedPaperMultiProg, redFSAuthDFShiftedPaperMultiGenProg,
            initFSMultiEStateC, CryptoGames.SM.Construction.rootFSMultiC,
            CryptoGames.SM.Construction.lookupMultiFC, Comp.queries])
      (handle_queries_le_two_of_total _ la (by
        have h : (redFSAuthDFShiftedPaperMultiGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1
            qep0 maxForwardJumps (t - 2) t true la :
            CostedReduction (mOps ℓ ((q + 1) * (maxForwardJumps + 1)) Pt C Dh encPt encT idOf lam)
              (mIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool).totalQueries
            (fun _ => 1) (fun _ => 0) 1 = 1 * (if la then 1 else 2) := by simp
        exact h))
      fun hℓ => (memWFRed_redFSAuthDFShiftedPaperMultiGenProg (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (idOf := idOf) (lam := lam) hWin hℓ hq32 hW hPt true la).toDslRedWFit
  unshifted_fit stage la j qR qep0 tL t _ _ _ :=
    dslRedWFit_compileFsMultiDFAtomic hq32 C Dh encPt encT idOf lam stage la j qep0 qR
      ((q + 1) * (maxForwardJumps + 1)) _
      (by simp [redFSAuthDFPaperMultiProg, initFSMultiEStateC,
            CryptoGames.SM.Construction.rootFSMultiC,
            CryptoGames.SM.Construction.lookupMultiFC, Comp.queries])
      (handle_queries_le_two_of_total _ la (by
        have h : (redFSAuthDFPaperMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1
            qep0 maxForwardJumps la tL t :
            CostedReduction (mOps ℓ ((q + 1) * (maxForwardJumps + 1)) Pt C Dh encPt encT idOf lam)
              (mIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool).totalQueries
            (fun _ => 1) (fun _ => 0) 1 = 1 * (if la then 1 else 2) := by simp
        exact h))
      fun hℓ => (memWFRed_redFSAuthDFPaperMultiProg (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (idOf := idOf) (lam := lam) hWin hℓ hq32 hW hPt la tL t).toDslRedWFit
  bucket_fit stage la j qR qep0 tL par _ _ :=
    dslRedWFit_compileFsMultiDFAtomic hq32 C Dh encPt encT idOf lam stage la j qep0 qR
      ((q + 1) * (maxForwardJumps + 1)) _
      (by dsimp only [ckaCoinBranchDFRed,
            Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.coinBranchRed, Comp.queries]
          rw [comp_renameM_queries, comp_renameM_queries]
          simp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
            CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC_queries,
            Comp.queries, Nat.add_zero, max_self])
      (by let hQ (g : Bool) := CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen_totalQueries
            (ckaInitA := (dhSchemeFb Dh).initA) (ckaInitB := (dhSchemeFb Dh).initB)
            (ckaSend := (dhSchemeFb Dh).send) (ckaReceive := (dhSchemeFb Dh).receive)
            (prngInit := (rootPRNG C.F encPt).init) (prngUp := (rootPRNG C.F encPt).up)
            (fsInitSender := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).initSender)
            (fsInitReceiver := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).initReceiver)
            (fsSend := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).send)
            (fsReceive := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).receive)
            (eqT := (· == ·)) (eqI := (· == ·))
            (eqM := @BEq.beq (LibsignalMsgPublicPart × Plain ℓ) instBEqOfDecidableEq)
            (eqE := @BEq.beq (ℕ × LibsignalCiphertextWithSalt32) instBEqOfDecidableEq)
            (lam := lam) (defaultE := (0, default))
            (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
            (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
            (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 qep0 maxForwardJumps g la tL par 1
          have hT := hQ true; have hF := hQ false
          dsimp only [CostedReduction.totalQueries] at hT hF
          dsimp only [ckaCoinBranchDFRed,
            Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.coinBranchRed, Comp.queries]
          rw [comp_renameM_queries, comp_renameM_queries]
          dsimp only [redFSAuthDFPaperMultiBucketModeProg]; omega)
      fun hℓ => dslRedWFit_ckaCoinBranchDFRed C Dh encPt encT idOf lam
        ((q + 1) * (maxForwardJumps + 1)) _ _
        (memWFRed_redFSAuthDFPaperMultiBucketModeProg (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (idOf := idOf) (lam := lam) hWin hℓ hq32 hW hPt true la tL par).toDslRedWFit
        (memWFRed_redFSAuthDFPaperMultiBucketModeProg (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (idOf := idOf) (lam := lam) hWin hℓ hq32 hW hPt false la tL par).toDslRedWFit

/-- **Unconditional `DslRedWFit` for `R.B_fs` on `v1SessionRedsHaltedClamped`** (all `stage, la,
j, tL, t`, covering both `B_fs2` and `B_fs3`). -/
theorem v1SessionRedsHaltedClamped_B_fs_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j tL t) :=
  v1SessionRedsHaltedClamped_B_fs_dslRedWFit_of_core C K idA idB Dh encPt encT decT lam
    (outerDFMultiFsCoreFit hWin hq32 hW hPt C Dh encPt encT (idsOf idA idB) lam) stage la j tL t

/-- **Unconditional `DslRedWFit` for `R.B_fs_u` on `v1SessionRedsHaltedClamped`** (all `stage, la,
j, tL, par, t`). -/
theorem v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t) :=
  v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit_of_core C K idA idB Dh encPt encT decT lam
    (outerDFMultiFsCoreFit hWin hq32 hW hPt C Dh encPt encT (idsOf idA idB) lam)
    stage la j tL par t

/-- **Unconditional 10-field `OuterDFDslFitHoles` bundle on `v1SessionRedsHaltedClamped`** for any
`WF` with `WF.df = sharedWF_df Pt ℓ w n q` and `WF.fs = sharedWF_fs Pt ℓ w n q`. -/
theorem v1SessionRedsHaltedClamped_outerDFDslFitHoles {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (WF : WFits Pt ℓ)
    (hWFdf : WF.df = sharedWF_df Pt ℓ w n q) (hWFfs : WF.fs = sharedWF_fs Pt ℓ w n q)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OuterDFDslFitHoles WF qep q ((sessionClassesAbs Pt ℓ w n q).df)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) :=
  v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core hWin hq32 hW hPt WF hWFdf hWFfs
    C K idA idB Dh encPt encT decT lam
    (outerDFMultiFsCoreFit hWin hq32 hW hPt C Dh encPt encT (idsOf idA idB) lam)

end CoreFitAssembly

end Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore
