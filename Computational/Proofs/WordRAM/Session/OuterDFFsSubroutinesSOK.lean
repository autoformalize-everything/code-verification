/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK  -- proof-setup: allow-public-import FsVpInv, FsRecOK, FsSendMsgOK, FsSendCtOK, FsRecvMsgOK, FsMultiOpCerts, and SubstSrcOK appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusSim  -- proof-setup: allow-public-import injectECB1 and deliverForgeECB1 appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.ProofLibBridge
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK
import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.RedFSAuthBody

/-!
# Multi-Session Outer `DeliverForge` FS-AEAD Engine Subroutines (`OuterDFFsSubroutinesSOK`)

**Not trusted.** Proves `SubstSrcOK` certificates for the shared multi-session engine subroutines
(`vSendStep1C`, `vSendC`, `vRecvStep1C`, `vRecvC`, `commitEC`, `transmitEC`, `challEC` on
no-challenge configs, `deliverEC`, `injectEC`, `injectECB1`, `injectECGen`, `deliverForgeEC`,
`deliverForgeECB1`, `deliverForgeECGen`, and `corrECShiftedPaper`) over a shared hook certificate
interface `FsHooksSubstSOK`, feeding both `#56` (`SESS-ODF-6`) and `#59` (`SESS-ODF-9`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaRrTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (isSomeE orE otherE pGet pSet posEpoch posIdx posTy sendsInE)
open CryptoGames.SM.Construction (fsMultiVpTy unliftMultiDFVRE)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cAcceptE cAfterCorrE cAfterCorrShiftedE
  cChallContainsE cCompContainsE cCorrAllowedPaperE cDeleteE cEpMgmtE cGsB cGsChall cGsComp
  cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSetStP cGsSetWin cGsSt cGsTL cGsTrans
  cGsTy cGsWin cInTransitE cMustBeCorrectE cRecMsg cRecPos cRecTy cRecordE cSafeChE cSafeInjE
  cTrivialB1E cTrivialE challEC commitEC corrDoomE corrECShiftedPaper deliverEC deliverForgeEC
  deliverForgeECB1 deliverForgeECGen esAbort esG esH esMk esSetAbort esSetG esSetH esTy hdrEqE
  injectEC injectECB1 injectECGen leakDoomE realPartyE transmitEC vRecvC vRecvStep1C vSendC
  vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpTblTy vpTcur vpTcurNat vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr IdKey Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps
  atomicSig ckaStT fsRecvStT fsSendStOfV fsSendStT fsaeadHeaderIface lctT lpubT)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst evalEnvMap_wk1 exprWk1 exprWk1_eval fsMultiPureAuxBundle liftEnv1 liftEnvFst
  routerQueryMacro routerStTy)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (fig8DFROutBound_arm1_rejected
  sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound
  fig8DFROutBound_inl_none fig8DFROutBound_inr_inl_none fig8DFROutBound_inr_inr_none)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK cInTransitE_sessOK
  exprFitsW_cAcceptE exprFitsW_cAfterCorrShiftedE exprFitsW_cChallContainsE
  exprFitsW_cCompContainsE exprFitsW_cCorrAllowedPaperE exprFitsW_cEpMgmtE exprFitsW_cMustBeCorrectE
  exprFitsW_cRecordE exprFitsW_cTrivialB1E exprFitsW_cTrivialE exprFitsW_corrDoomE
  exprFitsW_healedByE exprFitsW_isSomeE exprFitsW_leakDoomE exprFitsW_orE exprFitsW_otherE
  exprFitsW_pGet exprFitsW_pSet exprFitsW_sendsInE exprOps_false_cAcceptE
  exprOps_false_cAfterCorrShiftedE exprOps_false_cChallContainsE exprOps_false_cCompContainsE
  exprOps_false_cCorrAllowedPaperE exprOps_false_cEpMgmtE exprOps_false_cMustBeCorrectE
  exprOps_false_cRecordE exprOps_false_cTrivialB1E exprOps_false_cTrivialE exprOps_false_corrDoomE
  exprOps_false_leakDoomE gsOK_cAcceptE hdrEqE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (exprFitsW_cGsSetWin
  exprFitsW_cSafeInjE exprOps_false_cGsSetWin exprOps_false_cSafeInjE gsOK_cGsSetWin)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (exprFitsW_cAfterCorrE
  exprOps_false_cAfterCorrE gsOK_cAfterCorrE gsOK_cAfterCorrShiftedE gsOK_cEpMgmtE gsOK_cRecordE)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiOpCerts SubstSrcOK.ret_noOp
  prngSigAt)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsRecOK FsRecvMsgOK FsSendCtOK
  FsSendMsgOK FsVpInv SubstSrcOK.caseOpt_fsPure SubstSrcOK.caseOpt_noOp_fs SubstSrcOK.ite_fsPure
  SubstSrcOK.ite_noOp_fs SubstSrcOK.of_false SubstSrcOK.pointwise SubstSrcOK.ret_fsPure
  compilePureAuxExpr_fsMulti_eq_fsPure fig8DFROutBound_arm0_of_fsSendCtOK
  fig8DFROutBound_arm1_of_fsRecvMsgOK fig8DFROutBound_arm2_fs fsRecvByteCap fsRecvMsgOK_bytes_le
  fsSendByteCap unliftMultiDFVRE_eval_props)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool liftReE_caseOpt
  liftReE_ite liftReE_not liftReE_pair liftReE_some liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps pureAux_op)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_succ env_get_zero
  exprFitsW_of_isWireOnly isWireOnly isWireOnly_liftEnv1 isWireOnly_liftEnvFst isWireOnly_renameM
  noOpExpr)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (trans_msg_bytes_le)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)

local notation:max "fsMultiIfAt" ℓ:arg Pt:arg =>
  CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
    (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
    ($ᵗ Pt) ($ᵗ (BitVec 256))

local notation:max "mVpAt" ℓ:arg Pt:arg =>
  fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation:max "ckaHdrAt" ℓ:arg Pt:arg =>
  ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation:max "ckaHdrCtAt" ℓ:arg Pt:arg =>
  ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation:max "vpDenAt" ℓ:arg Pt:arg =>
  Bool × BitVec 256 ×
    Option (Sum (Ty.denote (fsSendStT (ℓ := ℓ) (Pt := Pt))) ℕ) ×
    (ℕ → Option (Sum (Ty.denote (fsRecvStT (ℓ := ℓ) (Pt := Pt))) ℕ)) ×
    Ty.denote (ckaStT (ℓ := ℓ) (Pt := Pt)) × Option Pt × ℕ

/-! ## §1. Re-Exports, `fsPureLite`, `SubstSrcOK` Rules, and `FsVpInv` Updates -/

export OuterDFFsEngineSOK (noOpExpr_of_exprOps_false exprOps_false_of_noOpExpr auxVar_fs1
  auxVar_fsFst)

namespace SubstSrcOK
export OuterDFFsEngineSOK.SubstSrcOK (ret_noOp_fs_mp bind_fs)
export OuterDFFsAdapters.SubstSrcOK (le_work)
end SubstSrcOK

section PureAndVpUpdates

private theorem eop {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    (h : noOpExpr e = true := by
      simp [esG, esH, esAbort, otherE, isSomeE, pGet, cGsEpoch, cGsIdx, cGsSt, cGsWin,
        vpTcurNat, vpTcur, cRecPos, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, noOpExpr]) :
    ExprOps (fun _ => False) e :=
  exprOps_false_of_noOpExpr e h

abbrev fsHdrAdIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
    (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ)
    (ℕ × LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
    ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

def fsOpMacroHide (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :
    (o : (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).Op) →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        [mapTy (fSortCKA ℓ Pt) ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o),
          .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).cod o)) :=
  (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro

def fsSampMacroHide (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) : (s : (fsHdrAdIface ℓ Pt).smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
        [mapTy (fSortCKA ℓ Pt) ((fsHdrAdIface ℓ Pt).smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) ((fsHdrAdIface ℓ Pt).smp.sTy s)) :=
  (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro

def fsQueryMacroHide (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) : (g : (fsHdrAdIface ℓ Pt).Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
        [mapTy (fSortCKA ℓ Pt) ((fsHdrAdIface ℓ Pt).dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) ((fsHdrAdIface ℓ Pt).cod g)) :=
  (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).queryMacro

/-- Lightweight alias of `fsPureAuxBundle` with locally irreducible macro fields so `whnf` on
`compilePureAuxExpr` over op-free ASTs projects `.fSort` in O(1) without constructing `ckaOpMacro`. -/
@[expose, reducible] def fsPureLite (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :
    PureAuxBundle (prngSigAt ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (fsHdrAdIface ℓ Pt) (fsaeadHeaderIface ℓ Pt) (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := fsOpMacroHide ℓ Pt C Dh encPt encT idOf lam B0
  sampMacro := fsSampMacroHide ℓ Pt C Dh encPt encT idOf lam B0
  queryMacro := fsQueryMacroHide ℓ Pt C Dh encPt encT idOf lam B0

theorem compilePureAuxExpr_fsLite_eq_fsPure {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t) :
    compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) e =
      compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e := by
  unfold fsPureLite fsOpMacroHide fsSampMacroHide fsQueryMacroHide; rfl

attribute [local irreducible] fsOpMacroHide fsSampMacroHide fsQueryMacroHide

section FsSubstRules

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {stage la : Bool} {sIdx qep' qR B0 : ℕ}

local notation "aFig8Ops1" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "rStT1" => routerStTy ℓ Pt
local notation "fsIf1" => fsMultiIfAt ℓ Pt
local notation:max "mCtx1" Γ:arg =>
  mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation "fOps1" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "fsPL1" => fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "FSOK1" envMap:arg rExpr:arg P:arg c:arg Q:arg B:arg =>
  SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
    envMap rExpr P c Q B
local notation:max "FSOK1g" Γx:arg envMap:arg rExpr:arg P:arg c:arg Q:arg B:arg =>
  SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
    (Γ := Γx) envMap rExpr P c Q B

/-- `0`-work `SubstSrcOK.ret` on `fsMultiPureAuxBundle` evaluated over `fsPureLite`. -/
theorem SubstSrcOK.ret_noOp_fs {Γ : List (Ty (prngSigAt ℓ Pt))}
    {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mCtx1 Γ) u → Expr aFig8Ops1 Δ u} {rExpr : Expr aFig8Ops1 Δ rStT1}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx1 Γ) u), isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P : Env Δ → Prop} (e : Expr fOps1 Γ t)
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) rStT1).denote → Prop}
    (hNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr fsPL1 e) (evalEnvMap envMap ρ))
    (hPost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q ρ ((compilePureAuxExpr fsPL1 e).eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    FSOK1 envMap rExpr P (.ret e) Q 0 :=
  SubstSrcOK.ret_noOp_fs_mp hwEnv hwR e hNo
    (fun ρ hp hρ => by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact hFit ρ hp hρ)
    (fun ρ hp hρ => by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact hPost ρ hp hρ)

/-- `0`-work `SubstSrcOK.ite` on `fsMultiPureAuxBundle` evaluated over `fsPureLite`. -/
theorem SubstSrcOK.ite_noOp_fs' {Γ : List (Ty (prngSigAt ℓ Pt))}
    {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mCtx1 Γ) u → Expr aFig8Ops1 Δ u} {rExpr : Expr aFig8Ops1 Δ rStT1}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx1 Γ) u), isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (b : Expr fOps1 Γ .bool) {c' d' : Comp fOps1 fsIf1 Γ t}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) rStT1).denote → Prop} {Bc Bd : ℕ}
    (hbNo : noOpExpr b = true)
    (hbFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr fsPL1 b) (evalEnvMap envMap ρ))
    (hc : FSOK1 envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr fsPL1 b).eval (evalEnvMap envMap ρ) = true) c' Q Bc)
    (hd : FSOK1 envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr fsPL1 b).eval (evalEnvMap envMap ρ) = false) d' Q Bd) :
    FSOK1 envMap rExpr P (.ite b c' d') Q (max Bc Bd) :=
  SubstSrcOK.ite_noOp_fs hwEnv b hbNo
    (fun ρ hp hρ => by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact hbFit ρ hp hρ)
    (hc.conseq (fun ρ h => by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact h)
      (fun _ _ _ h => h) le_rfl)
    (hd.conseq (fun ρ h => by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact h)
      (fun _ _ _ h => h) le_rfl)

/-- `SubstSrcOK.caseOpt_noOp_fs` with `liftEnv1`'s head type pinned to `mapTy (fSortCKA ℓ Pt) a`. -/
theorem SubstSrcOK.caseOpt_noOp_fs' {Γ : List (Ty (prngSigAt ℓ Pt))}
    {Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (mCtx1 Γ) u → Expr aFig8Ops1 Δ u} {rExpr : Expr aFig8Ops1 Δ rStT1}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx1 Γ) u), isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (e : Expr fOps1 Γ (.opt a))
    {n : Comp fOps1 fsIf1 Γ t} {s : Comp fOps1 fsIf1 (a :: Γ) t}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) rStT1).denote → Prop} {Bn Bs : ℕ}
    (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr fsPL1 e) (evalEnvMap envMap ρ))
    (hn : FSOK1 envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr fsPL1 e).eval (evalEnvMap envMap ρ) = none) n Q Bn)
    (hs : FSOK1g (a :: Γ)
      (liftEnv1 (Γ := mCtx1 Γ) (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a) envMap)
      (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a :: Δ) =>
        P (envTl ρ') ∧ (compilePureAuxExpr fsPL1 e).eval (evalEnvMap envMap (envTl ρ')) = some (envHd ρ'))
      s (fun ρ' y => Q (envTl ρ') y) Bs) :
    FSOK1 envMap rExpr P (.caseOpt e n s) Q (max Bn Bs) :=
  SubstSrcOK.caseOpt_noOp_fs hwEnv e heNo
    (fun ρ hp hρ => by rw [← compilePureAuxExpr_fsLite_eq_fsPure]; exact heFit ρ hp hρ)
    (hn.conseq (fun ρ h => by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact h)
      (fun _ _ _ h => h) le_rfl)
    (hs.conseq (fun ρ' h => by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact h)
      (fun _ _ _ h => h) le_rfl)

end FsSubstRules

private theorem ite_of_both {p : Prop} [Decidable p] {a b : Prop} (ha : a) (hb : b) :
    if p then a else b := by split_ifs <;> assumption

private theorem nodup_map_sum_update_le : ∀ (xs : List ℕ), xs.Nodup → ∀ (f g : ℕ → ℕ) (t0 d : ℕ),
      (∀ x, x ≠ t0 → g x = f x) → g t0 ≤ f t0 + d → (xs.map g).sum ≤ (xs.map f).sum + d
  | [], _, _, _, _, _, _, _ => Nat.zero_le _
  | a :: l, hnd, f, g, t0, d, hEq, hAt => by
    obtain ⟨hnotmem, hndl⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    by_cases hat : a = t0
    · subst hat
      rw [List.map_congr_left fun y hy => hEq y (fun h => hnotmem (h ▸ hy))]; bound_solve
    · rw [hEq a hat]; have ih := nodup_map_sum_update_le l hndl f g t0 d hEq hAt; bound_solve

private theorem fsVpInv_startSend {ℓ : ℕ} {Pt : Type} {tc1 tc2 sc1 sc2 sk1 sk2 : ℕ} {s0 : vpDenAt ℓ Pt}
    {γ' : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {T' : Pt} {σ' : BitVec 256}
    {ss : Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ}
    (hv : FsVpInv (ℓ := ℓ) (Pt := Pt) tc1 sc1 sk1 s0)
    (htc : s0.2.2.2.2.2.2 + 1 ≤ tc2) (hsk : sk1 ≤ sk2) (hss : ∀ x, ss = .inl x → x.2 ≤ sc2) :
    FsVpInv (ℓ := ℓ) (Pt := Pt) tc2 sc2 sk2
      (s0.1, (σ', (some ss, (s0.2.2.2.1, (γ', (some T', s0.2.2.2.2.2.2 + 1)))))) := by
  refine ⟨htc, fun x hx => hss x (Option.some.inj hx), hv.2.2.1,
    fun e he => hv.2.2.2.1 e (by dsimp only at he; bound_solve), ?_⟩
  dsimp only
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    hv.2.2.2.1 (s0.2.2.2.2.2.2 + 1) (Nat.lt_succ_self _)]
  exact (Nat.add_zero _).le.trans (hv.2.2.2.2.trans hsk)

private theorem fsVpInv_fsSend {ℓ : ℕ} {Pt : Type} {tc sc1 sc2 sk1 sk2 : ℕ} {s1 : vpDenAt ℓ Pt}
    {v' : Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ}
    (hv : FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc1 sk1 s1)
    (hsk : sk1 ≤ sk2) (hv' : ∀ x, v' = .inl x → x.2 ≤ sc2) : FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc2 sk2
      (s1.1, (s1.2.1, (some v', (s1.2.2.2.1, (s1.2.2.2.2.1, (s1.2.2.2.2.2.1, s1.2.2.2.2.2.2)))))) :=
  ⟨hv.1, fun x hx => hv' x (Option.some.inj hx), hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.trans hsk⟩

private theorem fsVpInv_startRecv {ℓ : ℕ} {Pt : Type} {tc1 tc2 sc1 sc2 sk1 sk2 t0 : ℕ} {s0 : vpDenAt ℓ Pt}
    {γ' : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {σ' : BitVec 256}
    {rs : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ}
    (hv : FsVpInv (ℓ := ℓ) (Pt := Pt) tc1 sc1 sk1 s0)
    (ht0Eq : t0 = s0.2.2.2.2.2.2 + 1) (ht0Le : t0 ≤ tc2) (hsc : sc1 ≤ sc2) (hsk : sk1 ≤ sk2)
    (hrs : ∀ x, rs = .inl x → x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0) :
    FsVpInv (ℓ := ℓ) (Pt := Pt) tc2 sc2 sk2
      (s0.1, (σ', (s0.2.2.1, ((fun e => if e = t0 then some rs else s0.2.2.2.1 e),
          (γ', (s0.2.2.2.2.2.1, t0)))))) := by
  refine ⟨ht0Le, fun ss hss => (hv.2.1 ss hss).trans hsc, ?_, ?_, ?_⟩
  · intro e x hx; dsimp only at hx; split_ifs at hx with het
    · have ⟨h1, h2, _⟩ := hrs x (Option.some.inj hx); exact ⟨h1, h2⟩
    · exact hv.2.2.1 e x hx
  · intro e he; dsimp only at he ⊢; simp only [show e ≠ t0 by bound_solve, ↓reduceIte]
    exact hv.2.2.2.1 e (by bound_solve)
  · dsimp only; subst ht0Eq; refine le_trans ?_ (hv.2.2.2.2.trans hsk)
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    refine le_trans (Nat.add_le_add ?_ ?_) (Nat.add_zero _).le
    · exact le_of_eq (congrArg List.sum (List.map_congr_left fun e he => by
        have hlt := List.mem_range.mp he; simp only [show e ≠ s0.2.2.2.2.2.2 + 1 by omega, ↓reduceIte]))
    · simp only [↓reduceIte]; cases rs with | inl r => exact (hrs r rfl).2.2.le | inr _ => exact le_rfl

private theorem fsVpInv_fsRecv {ℓ : ℕ} {Pt : Type} {tc sc1 sc2 sk1 sk2 t0 : ℕ} {s1 : vpDenAt ℓ Pt}
    {v v' : Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ}
    (hv'Len : (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
      (match v with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps)
    (hv : FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc1 sk1 s1)
    (ht0Le : t0 ≤ s1.2.2.2.2.2.2) (hv0 : s1.2.2.2.1 t0 = some v)
    (hsc : sc1 ≤ sc2) (hsk : sk1 + maxForwardJumps ≤ sk2)
    (hv'Nat : ∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) :
    FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc2 sk2
      (s1.1, (s1.2.1, (s1.2.2.1, ((fun e => if e = t0 then some v' else s1.2.2.2.1 e),
          (s1.2.2.2.2.1, (s1.2.2.2.2.2.1, s1.2.2.2.2.2.2)))))) := by
  refine ⟨hv.1, fun ss hss => (hv.2.1 ss hss).trans hsc, ?_, ?_, ?_⟩
  · intro e x hx; dsimp only at hx; split_ifs at hx with het
    · exact hv'Nat x (Option.some.inj hx)
    · exact hv.2.2.1 e x hx
  · intro e he; dsimp only at he ⊢; simp only [show e ≠ t0 by bound_solve, ↓reduceIte]
    exact hv.2.2.2.1 e he
  · dsimp only
    have hUpd := nodup_map_sum_update_le (List.range (s1.2.2.2.2.2.2 + 1)) List.nodup_range
      (fun e => match s1.2.2.2.1 e with | some (.inl r) => r.2.2.length | _ => 0)
      (fun e => match (if e = t0 then some v' else s1.2.2.2.1 e) with
        | some (.inl r) => r.2.2.length | _ => 0)
      t0 maxForwardJumps (fun x hx => by cond_solve)
      (by simp only [↓reduceIte, hv0]; cases v <;> cases v' <;> exact hv'Len)
    exact hUpd.trans ((Nat.add_le_add_right hv.2.2.2.2 maxForwardJumps).trans hsk)

end PureAndVpUpdates

/-! ## §2. `.op`-Containing Engine Expression `SessOK` Helpers -/

section EngineOpExprs

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "lREf" => liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation:max "fOps" B0:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "fsPB" B0:arg =>
  fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation:max "mCtx" Γ:arg =>
  mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "mTy" t:arg => Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) t)
local notation:max "auxV" Γ:arg =>
  auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "SOK" P:arg e:arg Q:arg B:arg => SessOK w (aEnc ℓ Pt) Ans Wd P e Q B
local notation:max "cP" B0:arg e:arg =>
  compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e

private theorem fsNoOp0 {B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {P : Env (mCtx Γ) → Prop} {Q : Env (mCtx Γ) → mTy t → Prop} (e : Expr (fOps B0) Γ t)
    (hOp : ExprOps (fun _ => False) e)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (cP B0 e) ρ)
    (hPost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((cP B0 e).eval ρ)) :
    SOK P (lREf (cP B0 e)) Q 0 :=
  pureAux_of_noOps (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (fsPB B0) e hOp hFit hPost

private theorem fsNoOpT {B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
    {P : Env (mCtx Γ) → Prop} (e : Expr (fOps B0) Γ t) (hNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (cP B0 e) ρ) :
    SOK P (lREf (cP B0 e)) (fun _ _ => True) 0 :=
  fsNoOp0 e (exprOps_false_of_noOpExpr e hNo) hFit (fun _ _ _ => trivial)

private theorem fsIsSomeT {B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {a : Ty (prngSigAt ℓ Pt)}
    {P : Env (mCtx Γ) → Prop} {e : Expr (fOps B0) Γ (.opt a)}
    {Q : Env (mCtx Γ) → Option (mTy a) → Prop} {B : ℕ}
    (he : SOK P (lREf (cP B0 e)) Q B) : SOK P (lREf (cP B0 (isSomeE e))) (fun _ _ => True) B :=
  (liftReE_caseOpt he (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
    ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le

private theorem fsOrT {B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mCtx Γ) → Prop}
    {a b : Expr (fOps B0) Γ .bool} {Ba Bb : ℕ}
    (ha : SOK P (lREf (cP B0 a)) (fun _ _ => True) Ba)
    (hb : SOK P (lREf (cP B0 b)) (fun _ _ => True) Bb) :
    SOK P (lREf (cP B0 (orE a b))) (fun _ _ => True) (Ba + Bb) :=
  (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) ha
    ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _))
    hb).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

private theorem vSendDefaultRet_sessOK {q n B0 pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {vpT hsT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mCtx Γ) → Prop}
    {Qs1 : Env (mCtx Γ) → mTy vpT → Prop} {Qhdr : Env (mCtx Γ) → (ℕ × Option Pt) → Prop}
    {Qh1 : Env (mCtx Γ) → mTy hsT → Prop}
    (s1E : Expr (fOps B0) Γ vpT) (hdrE : Expr (fOps B0) Γ (ckaHdrAt ℓ Pt)) (h1E : Expr (fOps B0) Γ hsT)
    (hAux : ∀ ρ, P ρ → ρ.get (auxV Γ) = (idOf .A, idOf .B))
    (hs1 : SOK P (lREf (cP B0 s1E)) Qs1 0) (hhdr : SOK P (lREf (cP B0 hdrE)) Qhdr 0)
    (hh1 : SOK P (lREf (cP B0 h1E)) Qh1 0) :
    SOK P (lREf (cP B0 (.pair (.some (.pair s1E (.pair hdrE
        (Expr.op (O := fOps B0) CKAOp.defaultE .unit)))) h1E)))
      (fun ρ (y : Option (mTy vpT × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) × mTy hsT) =>
        Qh1 ρ y.2 ∧ ∃ s1 hdr ct, y.1 = some (s1, hdr, ct) ∧ Qs1 ρ s1 ∧ Qhdr ρ hdr ∧
          FsSendCtOK ℓ q n Pt ct) 65000 := by
  have hOp := pureAux_op (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (fsPB B0) CKAOp.defaultE (P := P)
    (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    (Qop := fun _ (e : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => e.1 = 0 ∧ e.2.1.1 = [])
    (a := (.unit : Expr (fOps B0) Γ .unit)) (liftReE_unit P) (fun ρ _ hp _ => hAux ρ hp) hOps.defaultE
  exact (liftReE_pair (liftReE_some (liftReE_pair hs1 (liftReE_pair hhdr hOp))) hh1).conseq
    (fun _ h => h)
    (fun _ _ _ ⟨⟨⟨s1, hdr, ct⟩, ⟨hs1Q, hhdrQ, _, _, hct0, hctNil⟩, hy1⟩, hy2⟩ =>
      ⟨hy2, s1, hdr, ct, hy1, hs1Q, hhdrQ, ⟨by rw [hctNil]; exact Nat.zero_le _,
        Or.inl ⟨by rw [hct0]; norm_num, by rw [hctNil]; exact Nat.zero_le _⟩⟩⟩)
    (by bound_solve)

/-- `cInTransitE` specialized to `fsPureAuxBundle`, `FsRecOK`, and `fsRecvByteCap ℓ n`
(`used * 375000000` work, **`0 * n` wire slope!**). -/
theorem cInTransitE_fs_sessOK {q n B0 L epCap idxCap maxAccCap used pqB addrB : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {vpT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {VpOK : mTy vpT → Prop}
    {P : Env (mCtx Γ) → Prop} (sE : Expr (fOps B0) Γ (cGsTy vpT)) (qpE : Expr (fOps B0) Γ .bool)
    (cE : Expr (fOps B0) Γ (ckaHdrCtAt ℓ Pt))
    (hAux : ∀ ρ, P ρ → ρ.get (auxV Γ) = (idOf .A, idOf .B))
    (hs : SOK P (lREf (cP B0 sE))
      (fun _ st => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK (FsRecOK ℓ q n Pt) st) 0)
    (hqp : SOK P (lREf (cP B0 qpE)) (fun _ _ => True) 0)
    (hc : SOK P (lREf (cP B0 cE))
      (fun _ (cval : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        cval.2.2.1.1.length ≤ fsRecvByteCap ℓ n) 0) :
    SOK P (lREf (cP B0 (cInTransitE L sE qpE cE)))
      (fun _ y => ∀ r, y = some r → r.1.2.1 ≤ epCap ∧ r.1.2.2 ≤ maxAccCap ∧ FsRecOK ℓ q n Pt r)
      (used * 375000000) := by
  have hInTr := cInTransitE_sessOK (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (fsPB B0)
    (Γ := Γ) (P := P) L hL (s := sE) (qp := qpE) (c := cE) (epCap := epCap) (idxCap := idxCap)
    (maxAccCap := maxAccCap) (used := used) (VpOK := VpOK) (RecOK := FsRecOK ℓ q n Pt)
    (Qc := fun _ (cval : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
      cval.2.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (EqTPre := fun _ _ aux => aux = (idOf .A, idOf .B))
    (EqEPre := fun (ct1 ct2 : (lctT (ℓ := ℓ) (Pt := Pt)).denote) _ =>
      min ct1.2.1.1.length ct2.2.1.1.length ≤ 2 ^ 24 ∧
      ct1.2.1.1.length ≤ fsRecvByteCap ℓ n + 2 ^ 24 ∧
      ct2.2.1.1.length ≤ fsRecvByteCap ℓ n + 2 ^ 24)
    hs hqp hc (fun ρ _ _ _ _ hp _ _ _ _ => hAux ρ hp) (fun _ r _ _ hr _ => by
      have ha := hr.2.1
      have ha24 : r.2.2.2.2.1.1.length ≤ 2 ^ 24 := by bound_solve
      exact ⟨(Nat.min_le_left _ _).trans ha24, by bound_solve, by bound_solve⟩) hOps.eqT hOps.eqE
  refine hInTr.conseq (fun _ h => h) (fun _ _ _ h => h) ?_
  have hd : (2 : ℕ) ^ 24 / w ≤ 2 ^ 24 / 64 := Nat.div_le_div_left hw64 (by decide)
  have hmul := Nat.mul_le_mul_left used
    (show 3250000 + (1377 * (2 ^ 24 / w) + 120000) ≤ 375000000 by bound_solve)
  bound_solve

private theorem injectRefuse_fs_sessOK {q n B0 L Δ epCap idxCap maxAccCap used pqB addrB : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L) (hEpD : Fits w (epCap + Δ))
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {vpT hsT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {VpOK : mTy vpT → Prop}
    {P : Env (mCtx (.prod (esTy vpT hsT) (.prod .bool (ckaHdrCtAt ℓ Pt)) :: Γ)) → Prop}
    (hAux : ∀ ρ, P ρ → ρ.get (auxV _) = (idOf .A, idOf .B))
    (hGs : ∀ ρ, P ρ → GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK (FsRecOK ℓ q n Pt) (envHd ρ).1.1)
    (hcLen : ∀ ρ, P ρ → (envHd ρ).2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n) :
    SOK P (lREf (cP B0 (orE (esAbort (.fst .v0)) (orE (cGsWin (esG (.fst .v0)))
        (orE (isSomeE (cInTransitE L (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
          (.not (cSafeInjE Δ (esG (.fst .v0))))))))) (fun _ _ => True) (used * 375000000) := by
  have hInTr := cInTransitE_fs_sessOK hw64 hℓ hL hOps (esG (.fst .v0)) (otherE (.fst (.snd .v0)))
    (.snd (.snd .v0)) hAux
    (fsNoOp0 (esG (.fst .v0)) eop (fun _ _ _ => trivial)
      (fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hGs _ hp))
    (fsNoOpT (otherE (.fst (.snd .v0))) rfl (fun _ _ _ => exprFitsW_otherE trivial))
    (fsNoOp0 (.snd (.snd .v0)) eop (fun _ _ _ => trivial)
      (fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hcLen _ hp))
  exact (fsOrT (fsNoOpT (esAbort (.fst .v0)) rfl (fun _ _ _ => by dsimp only [esAbort, compilePureAuxExpr, exprFitsW, Expr.v0]))
    (fsOrT (fsNoOpT (cGsWin (esG (.fst .v0))) rfl (fun _ _ _ => by dsimp only [cGsWin, esG, compilePureAuxExpr, exprFitsW, Expr.v0])) (fsOrT (fsIsSomeT hInTr)
    (fsNoOp0 (.not (cSafeInjE Δ (esG (.fst .v0)))) (exprOps_false_cSafeInjE Δ eop)
      (fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact exprFitsW_cSafeInjE (fsPB B0) Δ hEpD (esG (.fst .v0)) _ (hGs _ hp) trivial)
      (fun _ _ _ => trivial))))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

private theorem dfBad1_fs_sessOK {q n B0 L epCap idxCap maxAccCap used pqB addrB : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {vpT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))} {VpOK : mTy vpT → Prop}
    {P : Env (mCtx Γ) → Prop} (sE : Expr (fOps B0) Γ (cGsTy vpT)) (pE : Expr (fOps B0) Γ .bool)
    (c0E c'0E : Expr (fOps B0) Γ (ckaHdrCtAt ℓ Pt)) (r1E : Expr (fOps B0) Γ cRecTy)
    (hNo : noOpExpr sE = true ∧ noOpExpr pE = true ∧ noOpExpr c0E = true ∧
      noOpExpr c'0E = true ∧ noOpExpr r1E = true)
    (hAux : ∀ ρ, P ρ → ρ.get (auxV Γ) = (idOf .A, idOf .B))
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (cP B0 sE) ρ ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 pE) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 c0E) ρ ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 c'0E) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 r1E) ρ)
    (hGs : ∀ ρ, P ρ → GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK (FsRecOK ℓ q n Pt) ((cP B0 sE).eval ρ))
    (hc'0Len : ∀ ρ, P ρ → ((cP B0 c'0E).eval ρ).2.2.1.1.length ≤ fsRecvByteCap ℓ n) :
    SOK P (lREf (cP B0 (orE (isSomeE (cInTransitE L sE (otherE pE) c'0E))
        (orE (cCompContainsE L sE (cRecPos r1E)) (.not (hdrEqE c0E c'0E))))))
      (fun _ _ => True) (used * 375000000 + 3250000) := by
  obtain ⟨hsN, hpN, hc0N, hc'0N, hr1N⟩ := hNo
  have hsO := exprOps_false_of_noOpExpr sE hsN; have hc'0O := exprOps_false_of_noOpExpr c'0E hc'0N
  have hInTr := cInTransitE_fs_sessOK hw64 hℓ hL hOps sE (otherE pE) c'0E hAux
    (fsNoOp0 sE hsO (fun ρ hp hρ => (hFit ρ hp hρ).1) (fun ρ hp _ => hGs ρ hp))
    (fsNoOp0 (otherE pE) (exprOps_false_of_noOpExpr pE hpN)
      (fun ρ hp hρ => (hFit ρ hp hρ).2.1) (fun _ _ _ => trivial))
    (fsNoOp0 c'0E hc'0O (fun ρ hp hρ => (hFit ρ hp hρ).2.2.2.1) (fun ρ hp _ => hc'0Len ρ hp))
  have hComp : SOK P (lREf (cP B0 (cCompContainsE L sE (cRecPos r1E)))) (fun _ _ => True) 0 :=
    fsNoOp0 (cCompContainsE L sE (cRecPos r1E))
      (exprOps_false_cCompContainsE L hsO (exprOps_false_of_noOpExpr r1E hr1N))
      (fun ρ hp hρ => exprFitsW_cCompContainsE (fsPB B0) L sE (cRecPos r1E) ρ
        (hFit ρ hp hρ).1 (hFit ρ hp hρ).2.2.2.2)
      (fun _ _ _ => trivial)
  have hHdrEq : SOK P (lREf (cP B0 (.not (hdrEqE c0E c'0E)))) (fun _ _ => True) 3250000 :=
    (liftReE_not (hdrEqE_sessOK (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (fsPB B0) (P := P)
      (Q₁ := fun _ _ => True) (Q₂ := fun _ _ => True) (EqTPre := fun _ _ aux => aux = (idOf .A, idOf .B))
      (fsNoOp0 c0E (exprOps_false_of_noOpExpr c0E hc0N) (fun ρ hp hρ => (hFit ρ hp hρ).2.2.1) (fun _ _ _ => trivial))
      (fsNoOp0 c'0E hc'0O (fun ρ hp hρ => (hFit ρ hp hρ).2.2.2.1) (fun _ _ _ => trivial))
      (fun ρ _ _ _ _ hp _ _ _ _ => hAux ρ hp) hOps.eqT)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  exact (fsOrT (fsIsSomeT hInTr) (fsOrT hComp hHdrEq)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

private theorem deliverAcceptRet_fs_sessOK {q n B0 L maxSkip epCap idxCap maxAccCap used : ℕ}
    (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
      (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    (deliverWin : Bool) (hLFit : Fits w L) (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    {vpT hsT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {VpPre VpPost : mTy vpT → Prop} {HsOK : mTy hsT → Prop} {P : Env (mCtx Γ) → Prop}
    (s0E : Expr (fOps B0) Γ (cGsTy vpT)) (p0E : Expr (fOps B0) Γ .bool)
    (r1E : Expr (fOps B0) Γ cRecTy) (t'E i'E : Expr (fOps B0) Γ .nat)
    (m'E : Expr (fOps B0) Γ (.base .msg)) (sAccE : Expr (fOps B0) Γ (cGsTy vpT))
    (esAccE : Expr (fOps B0) Γ (esTy vpT hsT))
    (hNo : noOpExpr s0E = true ∧ noOpExpr p0E = true ∧ noOpExpr r1E = true ∧
      noOpExpr t'E = true ∧ noOpExpr i'E = true ∧ noOpExpr m'E = true ∧
      noOpExpr sAccE = true ∧ noOpExpr esAccE = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (cP B0 s0E) ρ ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 p0E) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 r1E) ρ ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 t'E) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 i'E) ρ ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 m'E) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (cP B0 sAccE) ρ ∧ exprFitsW w (aEnc ℓ Pt) (cP B0 esAccE) ρ)
    (hPre : ∀ ρ, P ρ →
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPre (FsRecOK ℓ q n Pt)
        ((cP B0 s0E).eval ρ) ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPost (FsRecOK ℓ q n Pt)
        ((cP B0 sAccE).eval ρ) ∧
      HsOK ((cP B0 esAccE).eval ρ).2.1 ∧ (cP B0 t'E).eval ρ < 2 ^ 60 ∧
      (cP B0 i'E).eval ρ < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt ((cP B0 m'E).eval ρ) ∧
      FsSendMsgOK ℓ Pt ((cP B0 r1E).eval ρ).2.1) :
    SOK P (lREf (cP B0 (.pair
        (.some (.inr (t := .unit) (.pair t'E (.pair i'E
          (.ite (cChallContainsE L s0E (cRecPos r1E)) .none (.some m'E))))))
        (esSetG esAccE (.ite (.and (.and (.bool deliverWin) (cMustBeCorrectE L maxSkip s0E p0E r1E))
              (.not (.and (.eqN t'E (posEpoch (cRecPos r1E))) (.and (.eqN i'E (posIdx (cRecPos r1E)))
                  (Expr.op (O := fOps B0) CKAOp.eqM (.pair m'E (cRecMsg r1E)))))))
            (cGsSetWin sAccE (.bool true)) sAccE)))))
      (fun _ (y : Option (Sum Unit (ℕ × ℕ × Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))) ×
          mTy (esTy vpT hsT)) =>
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPost (FsRecOK ℓ q n Pt) y.2.1 ∧
        HsOK y.2.2.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y.1)))
      (400 * ℓ + 12000000) := by
  obtain ⟨hs0N, hp0N, hr1N, ht'N, hi'N, hm'N, hsAccN, hesAccN⟩ := hNo
  have hs0O := exprOps_false_of_noOpExpr s0E hs0N
  have hp0O := exprOps_false_of_noOpExpr p0E hp0N
  have hr1O := exprOps_false_of_noOpExpr r1E hr1N
  have ht'O := exprOps_false_of_noOpExpr t'E ht'N
  have hi'O := exprOps_false_of_noOpExpr i'E hi'N
  have hm'O := exprOps_false_of_noOpExpr m'E hm'N
  have hsAccO := exprOps_false_of_noOpExpr sAccE hsAccN
  have hesAccO := exprOps_false_of_noOpExpr esAccE hesAccN
  have hlhs : SOK P (lREf (cP B0 (.some (.inr (t := .unit) (.pair t'E (.pair i'E
      (.ite (cChallContainsE L s0E (cRecPos r1E)) .none (.some m'E))))))))
      (fun _ y => Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl y))) 0 :=
    fsNoOp0 _ ⟨ht'O, hi'O, exprOps_false_cChallContainsE L hs0O hr1O, trivial, hm'O⟩
      (fun ρ hp hρ => let ⟨f1, _, f3, f4, f5, f6, _, _⟩ := hFit ρ hp hρ
        ⟨f4, f5, exprFitsW_cChallContainsE (fsPB B0) L hLFit s0E (cRecPos r1E) ρ f1 f3,
          ite_of_both trivial f6⟩)
      (fun ρ hp _ => by
        obtain ⟨_, _, _, ht60, hi192, hmOK, _⟩ := hPre ρ hp
        exact fig8DFROutBound_arm1_of_fsRecvMsgOK ht60 hi192 fun m hm => by
          dsimp only [compilePureAuxExpr, Expr.eval] at hm
          split_ifs at hm; exact Option.some.inj hm ▸ hmOK)
  have hEqM : SOK P (lREf (cP B0 (Expr.op (O := fOps B0) CKAOp.eqM (.pair m'E (cRecMsg r1E)))))
      (fun _ _ => True) (400 * ℓ + 12000000) := by
    have hEq := (pureAux_op (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (fsPB B0) CKAOp.eqM (P := P)
      (Pop := fun ρ =>
        min (envHd ρ).1.1.2.1.length (envHd ρ).2.1.2.1.length +
          min (optBytesLen (envHd ρ).1.1.2.2.2) (optBytesLen (envHd ρ).2.1.2.2.2) ≤
            2 * fsSendByteCap ℓ + 16 ∧
        (envHd ρ).1.1.2.1.length ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 ∧
        (envHd ρ).2.1.2.1.length ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 ∧
        optBytesLen (envHd ρ).1.1.2.2.2 ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 ∧
        optBytesLen (envHd ρ).2.1.2.2.2 ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23)
      (Qop := fun _ _ => True) (a := .pair m'E (cRecMsg r1E))
      (fsNoOp0 (.pair m'E (cRecMsg r1E)) ⟨hm'O, hr1O⟩
        (fun ρ hp hρ => let ⟨_, _, f3, _, _, f6, _, _⟩ := hFit ρ hp hρ; ⟨f6, f3⟩)
        (fun _ _ _ => rfl))
      (fun ρ p hp hpEq => by
        subst hpEq; obtain ⟨_, _, _, _, _, hmOut, hmSend⟩ := hPre ρ hp
        obtain ⟨ha1, ha2⟩ := fsRecvMsgOK_bytes_le hmOut
        obtain ⟨hb1, hb2⟩ := trans_msg_bytes_le hmSend
        have hcap : fsSendByteCap ℓ ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 := by
          dsimp only [fsSendByteCap, fsRecvByteCap]; bound_solve
        have hb1s : ((cP B0 r1E).eval ρ).2.1.1.2.1.length ≤ fsSendByteCap ℓ :=
          hb1.trans (by dsimp only [fsSendByteCap]; bound_solve)
        have hb2s : optBytesLen ((cP B0 r1E).eval ρ).2.1.1.2.2.2 ≤ fsSendByteCap ℓ :=
          hb2.trans (by dsimp only [fsSendByteCap]; bound_solve)
        have hm1 := Nat.min_le_right ((cP B0 m'E).eval ρ).1.2.1.length
          ((cP B0 r1E).eval ρ).2.1.1.2.1.length
        have hm2 := Nat.min_le_right (optBytesLen ((cP B0 m'E).eval ρ).1.2.2.2)
          (optBytesLen ((cP B0 r1E).eval ρ).2.1.1.2.2.2)
        dsimp only [envHd_cons, cRecMsg, compilePureAuxExpr, Expr.eval]
        exact ⟨by bound_solve, ha1, hb1s.trans hcap, ha2, hb2s.trans hcap⟩)
      hOps.eqM).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
    refine hEq.conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
    have hdiv : (2 * fsSendByteCap ℓ + 16) / w ≤ (2 * fsSendByteCap ℓ + 16) / 64 :=
      Nat.div_le_div_left hw64 (by decide)
    dsimp only [fsSendByteCap] at hdiv ⊢; bound_solve
  have hMust : SOK P (lREf (cP B0 (.and (.bool deliverWin) (cMustBeCorrectE L maxSkip s0E p0E r1E))))
      (fun _ _ => True) 0 :=
    fsNoOp0 _ ⟨trivial, exprOps_false_cMustBeCorrectE L maxSkip hs0O hp0O hr1O⟩
      (fun ρ hp hρ => let ⟨f1, f2, f3, _⟩ := hFit ρ hp hρ
        ⟨trivial, exprFitsW_cMustBeCorrectE (fsPB B0) L maxSkip s0E p0E r1E ρ hSkipFit
          (hPre ρ hp).1 f1 f2 f3⟩)
      (fun _ _ _ => trivial)
  have hEqT : SOK P (lREf (cP B0 (.eqN t'E (posEpoch (cRecPos r1E))))) (fun _ _ => True) 0 :=
    fsNoOp0 _ ⟨ht'O, hr1O⟩ (fun ρ hp hρ => let ⟨_, _, f3, f4, _⟩ := hFit ρ hp hρ; ⟨f4, f3⟩)
      (fun _ _ _ => trivial)
  have hEqI : SOK P (lREf (cP B0 (.eqN i'E (posIdx (cRecPos r1E))))) (fun _ _ => True) 0 :=
    fsNoOp0 _ ⟨hi'O, hr1O⟩ (fun ρ hp hρ => let ⟨_, _, f3, _, f5, _⟩ := hFit ρ hp hρ; ⟨f5, f3⟩)
      (fun _ _ _ => trivial)
  have hBad : SOK P (lREf (cP B0 (.and (.and (.bool deliverWin) (cMustBeCorrectE L maxSkip s0E p0E r1E))
      (.not (.and (.eqN t'E (posEpoch (cRecPos r1E))) (.and (.eqN i'E (posIdx (cRecPos r1E)))
        (Expr.op (O := fOps B0) CKAOp.eqM (.pair m'E (cRecMsg r1E)))))))))
      (fun _ _ => True) (400 * ℓ + 12000000) :=
    (liftReE_and hMust (liftReE_not (liftReE_and hEqT (liftReE_and hEqI hEqM)))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by bound_solve)
  have hgFinal : SOK P (lREf (cP B0 (.ite
      (.and (.and (.bool deliverWin) (cMustBeCorrectE L maxSkip s0E p0E r1E))
        (.not (.and (.eqN t'E (posEpoch (cRecPos r1E))) (.and (.eqN i'E (posIdx (cRecPos r1E)))
          (Expr.op (O := fOps B0) CKAOp.eqM (.pair m'E (cRecMsg r1E)))))))
      (cGsSetWin sAccE (.bool true)) sAccE)))
      (fun _ g => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPost (FsRecOK ℓ q n Pt) g)
      (400 * ℓ + 12000000) :=
    (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) hBad
      (fsNoOp0 (cGsSetWin sAccE (.bool true)) (exprOps_false_cGsSetWin hsAccO trivial)
        (fun ρ hp hρ => exprFitsW_cGsSetWin (fsPB B0) (hFit ρ hp hρ).2.2.2.2.2.2.1 trivial)
        (fun ρ hp _ => gsOK_cGsSetWin (fsPB B0) sAccE (.bool true) ρ (hPre ρ hp).2.1))
      (fsNoOp0 sAccE hsAccO (fun ρ hp hρ => (hFit ρ hp hρ).2.2.2.2.2.2.1)
        (fun ρ hp _ => (hPre ρ hp).2.1))).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
  have hesAcc : SOK P (lREf (cP B0 esAccE)) (fun _ esv => HsOK esv.2.1) 0 :=
    fsNoOp0 esAccE hesAccO (fun ρ hp hρ => (hFit ρ hp hρ).2.2.2.2.2.2.2) (fun ρ hp _ => (hPre ρ hp).2.2.1)
  have hSetBody : SOK (fun ρ' : Env (mCtx (.prod (esTy vpT hsT) (cGsTy vpT) :: Γ)) =>
      P (envTl ρ') ∧ HsOK (envHd ρ').1.2.1 ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPost (FsRecOK ℓ q n Pt) (envHd ρ').2)
      (lREf (cP B0 (esMk (.snd .v0) (esH (.fst .v0)) (esAbort (.fst .v0)) :
        Expr (fOps B0) (.prod (esTy vpT hsT) (cGsTy vpT) :: Γ) (esTy vpT hsT))))
      (fun _ es' => GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPost (FsRecOK ℓ q n Pt) es'.1 ∧
        HsOK es'.2.1) 0 :=
    fsNoOp0 _ (by dsimp [esMk, esH, esAbort, ExprOps]; repeat constructor)
      (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
      (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hp'.2.2, hp'.2.1⟩)
  have hrhs := OuterDFPrngLiftE.liftReE_letE
    (Qb := fun _ (es' : mTy (esTy vpT hsT)) =>
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpPost (FsRecOK ℓ q n Pt) es'.1 ∧ HsOK es'.2.1)
    (liftReE_pair hesAcc hgFinal) hSetBody
  exact (liftReE_pair hlhs hrhs).conseq (fun _ h => h)
    (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩) (by bound_solve)

end EngineOpExprs

/-! ## §3. Shared Multi-Session Hook `SubstSrcOK` Bundle (`FsHooksSubstSOK`) -/

section HooksBundle

local notation "aFig8OpsH" ℓ:arg Pt:arg C:arg Dh:arg encPt:arg encT:arg lam:arg =>
  atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation:max "fOpsH" ℓ:arg Pt:arg C:arg Dh:arg encPt:arg encT:arg idOf:arg lam:arg B0:arg =>
  fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "mCtxH" ℓ:arg Pt:arg Γ:arg =>
  mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "auxVH" ℓ:arg Pt:arg Γ:arg =>
  auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "FSOKH" K:arg decT:arg hw0:arg ℓ:arg Pt:arg Ans:arg Wd:arg C:arg Dh:arg encPt:arg encT:arg idOf:arg lam:arg qep':arg qR:arg B0:arg stage:arg la:arg sIdx:arg =>
  SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
set_option quotPrecheck false in
local notation:max "EMapH" ℓ:arg Pt:arg C:arg Dh:arg encPt:arg encT:arg lam:arg Γ:arg Δ:arg =>
  ∀ ⦃u⦄, Var (mCtxH ℓ Pt Γ) u → Expr (aFig8OpsH ℓ Pt C Dh encPt encT lam) Δ u
set_option quotPrecheck false in
local notation:max "WEnvH" ℓ:arg Pt:arg Γ:arg envMap:arg =>
  ∀ ⦃u⦄ (v : Var (mCtxH ℓ Pt Γ) u), isWireOnly (envMap v) = true
local notation:max "fExH" ℓ:arg Pt:arg C:arg Dh:arg encPt:arg encT:arg idOf:arg lam:arg B0:arg Γ:arg t:arg =>
  Expr (fOpsH ℓ Pt C Dh encPt encT idOf lam B0) Γ t
local notation:max "eFitH" w:arg ℓ:arg Pt:arg MP:arg e:arg ρM:arg =>
  exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MP e) ρM
local notation:max "GsFsH" ℓ:arg Pt:arg n:arg q:arg ep:arg idx:arg ma:arg u:arg tc:arg sc:arg sk:arg =>
  GsOK (fSortCKA ℓ Pt) ep idx ma u (FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc sk) (FsRecOK ℓ q n Pt)

/-- Shared multi-session `HooksC` `SubstSrcOK` contract for `#56` (`hooksFSMultiC`) and
`#59` (`hooksFSMultiDFBucketPaperModeC`) across a single outer query step (`HR0 → HR1 → HR2`). -/
structure FsHooksSubstSOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} (hw0 : 0 < w)
    (Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0))
    (n q stage_unused : ℕ) (stage la : Bool) (sIdx qep' qR B0 : ℕ) {hsT : Ty (prngSigAt ℓ Pt)}
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiIfAt ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT)
    (epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ)
    (HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop)
    (B_ss B_fs B_sr B_fr B_rv : ℕ) : Prop where
  hr01 : ∀ h r, HR0 h r → HR1 h r
  hr12 : ∀ h r, HR1 h r → HR2 h r
  tc_step : tcPre + 1 ≤ tcPost
  tc_le_ep : tcPost ≤ epCap
  sc_step : scPre + 1 ≤ scPost
  sc_lt60 : scPost < 2 ^ 60
  sk_step : skPre + maxForwardJumps ≤ skPost
  commit_eq : ∀ {Γ'} hE ctxE pE oldE newE,
    hk.commit (Γ' := Γ') hE ctxE pE oldE newE = .ret (.pair (.some newE) hE)
  startSend_ok :
    ∀ {Γ Δ} (envMap : EMapH ℓ Pt C Dh encPt encT lam Γ Δ)
      (rExpr : Expr (aFig8OpsH ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
      (hE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ hsT)
      (ctxE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (cGsTy (mVpAt ℓ Pt)))
      (pE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ .bool)
      (tE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ .nat)
      (γE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.base .γ))
      (σE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.base .sig))
      (ccoinsE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.opt (.base .ccoins))) {P : Env Δ → Prop},
      WEnvH ℓ Pt Γ envMap → isWireOnly rExpr = true →
      noOpExpr hE = true → noOpExpr ctxE = true → noOpExpr pE = true → noOpExpr tE = true →
      noOpExpr γE = true → noOpExpr σE = true → noOpExpr ccoinsE = true →
      (∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVH ℓ Pt Γ) = (idOf .A, idOf .B)) →
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0; let ρM := evalEnvMap envMap ρ
        eFitH w ℓ Pt MP hE ρM ∧ eFitH w ℓ Pt MP ctxE ρM ∧ eFitH w ℓ Pt MP pE ρM ∧
        eFitH w ℓ Pt MP tE ρM ∧ eFitH w ℓ Pt MP γE ρM ∧ eFitH w ℓ Pt MP σE ρM ∧
        eFitH w ℓ Pt MP ccoinsE ρM ∧ HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ)) →
      FSOKH K decT hw0 ℓ Pt Ans Wd C Dh encPt encT idOf lam qep' qR B0 stage la sIdx
        envMap rExpr P (hk.startSend hE ctxE pE tE γE σE ccoinsE)
        (fun _ yr => HR1 yr.1.2 yr.2 ∧
          ∀ γ' T' σ' ss, yr.1.1 = some (γ', T', σ', ss) → ∀ x, ss = .inl x → x.2 = 0) B_ss
  fsSend_ok :
    ∀ {Γ Δ} (envMap : EMapH ℓ Pt C Dh encPt encT lam Γ Δ)
      (rExpr : Expr (aFig8OpsH ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
      (hE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ hsT)
      (ctxE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (cGsTy (mVpAt ℓ Pt)))
      (pE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ .bool)
      (tE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ .nat)
      (vE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.sum (.base .ss) .nat))
      (hdrE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (ckaHdrAt ℓ Pt))
      (mE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.base .msg))
      (pairE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.opt (.prod (.base .msg) (.base .msg))))
      {P : Env Δ → Prop}, WEnvH ℓ Pt Γ envMap → isWireOnly rExpr = true →
      noOpExpr hE = true → noOpExpr ctxE = true → noOpExpr pE = true → noOpExpr tE = true →
      noOpExpr vE = true → noOpExpr hdrE = true → noOpExpr mE = true → noOpExpr pairE = true →
      (∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVH ℓ Pt Γ) = (idOf .A, idOf .B)) →
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0; let ρM := evalEnvMap envMap ρ
        eFitH w ℓ Pt MP hE ρM ∧ eFitH w ℓ Pt MP ctxE ρM ∧ eFitH w ℓ Pt MP pE ρM ∧
        eFitH w ℓ Pt MP tE ρM ∧ eFitH w ℓ Pt MP vE ρM ∧ eFitH w ℓ Pt MP hdrE ρM ∧
        eFitH w ℓ Pt MP mE ρM ∧ eFitH w ℓ Pt MP pairE ρM ∧
        HR1 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
        GsFsH ℓ Pt n q epCap idxCap maxAccCap (used + 1) tcPre scPre skPre
          ((compilePureAuxExpr MP ctxE).eval ρM) ∧
        (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2 ≤ scPre) ∧
        FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
        (compilePureAuxExpr MP pairE).eval ρM = none) →
      FSOKH K decT hw0 ℓ Pt Ans Wd C Dh encPt encT idOf lam qep' qR B0 stage la sIdx
        envMap rExpr P (hk.fsSend hE ctxE pE tE vE hdrE mE pairE)
        (fun _ yr => HR2 yr.1.2 yr.2 ∧ ∀ v' ct, yr.1.1 = some (v', ct) →
          (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct) B_fs
  startRecv_ok :
    ∀ {Γ Δ} (envMap : EMapH ℓ Pt C Dh encPt encT lam Γ Δ)
      (rExpr : Expr (aFig8OpsH ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
      (hE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ hsT)
      (ctxE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (cGsTy (mVpAt ℓ Pt)))
      (pE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ .bool)
      (tE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ .nat)
      (γE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.base .γ))
      (σE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.base .sig))
      (tnE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.base .t)) {P : Env Δ → Prop},
      WEnvH ℓ Pt Γ envMap → isWireOnly rExpr = true →
      noOpExpr hE = true → noOpExpr ctxE = true → noOpExpr pE = true → noOpExpr tE = true →
      noOpExpr γE = true → noOpExpr σE = true → noOpExpr tnE = true →
      (∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVH ℓ Pt Γ) = (idOf .A, idOf .B)) →
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0; let ρM := evalEnvMap envMap ρ
        eFitH w ℓ Pt MP hE ρM ∧ eFitH w ℓ Pt MP ctxE ρM ∧ eFitH w ℓ Pt MP pE ρM ∧
        eFitH w ℓ Pt MP tE ρM ∧ eFitH w ℓ Pt MP γE ρM ∧ eFitH w ℓ Pt MP σE ρM ∧
        eFitH w ℓ Pt MP tnE ρM ∧ HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
        GsFsH ℓ Pt n q epCap idxCap maxAccCap used tcPre scPre skPre
          ((compilePureAuxExpr MP ctxE).eval ρM)) →
      FSOKH K decT hw0 ℓ Pt Ans Wd C Dh encPt encT idOf lam qep' qR B0 stage la sIdx
        envMap rExpr P (hk.startRecv hE ctxE pE tE γE σE tnE)
        (fun _ yr => HR1 yr.1.2 yr.2 ∧ ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) →
          ∀ x, rs = .inl x → x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0) B_sr
  fsRecv_ok :
    ∀ {Γ Δ} (envMap : EMapH ℓ Pt C Dh encPt encT lam Γ Δ)
      (rExpr : Expr (aFig8OpsH ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
      (hE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ hsT)
      (ctxE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (cGsTy (mVpAt ℓ Pt)))
      (pE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ .bool)
      (tE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ .nat)
      (vE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.sum (.base .rs) .nat))
      (hdrE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (ckaHdrAt ℓ Pt))
      (ctE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.base .ct))
      (recE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (.opt cRecTy)) {P : Env Δ → Prop},
      WEnvH ℓ Pt Γ envMap → isWireOnly rExpr = true →
      noOpExpr hE = true → noOpExpr ctxE = true → noOpExpr pE = true → noOpExpr tE = true →
      noOpExpr vE = true → noOpExpr hdrE = true → noOpExpr ctE = true → noOpExpr recE = true →
      (∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVH ℓ Pt Γ) = (idOf .A, idOf .B)) →
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0; let ρM := evalEnvMap envMap ρ
        let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM
        let ctVal := (compilePureAuxExpr MP ctE).eval ρM
        eFitH w ℓ Pt MP hE ρM ∧ eFitH w ℓ Pt MP ctxE ρM ∧ eFitH w ℓ Pt MP pE ρM ∧
        eFitH w ℓ Pt MP tE ρM ∧ eFitH w ℓ Pt MP vE ρM ∧ eFitH w ℓ Pt MP hdrE ρM ∧
        eFitH w ℓ Pt MP ctE ρM ∧ eFitH w ℓ Pt MP recE ρM ∧
        HR1 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
        GsFsH ℓ Pt n q epCap idxCap maxAccCap used tcPre scPre skPre
          ((compilePureAuxExpr MP ctxE).eval ρM) ∧
        (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x →
          x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
        ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ ctVal.1 < 2 ^ 60 ∧
        RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
          (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w) .dl (hdrVal, ctVal) ∧
        (∀ r, (compilePureAuxExpr MP recE).eval ρM = some r → FsRecOK ℓ q n Pt r)) →
      FSOKH K decT hw0 ℓ Pt Ans Wd C Dh encPt encT idOf lam qep' qR B0 stage la sIdx
        envMap rExpr P (hk.fsRecv hE ctxE pE tE vE hdrE ctE recE)
        (fun ρ yr =>
          let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
          let v0 := (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ)
          HR2 yr.1.2 yr.2 ∧ ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
            idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
            (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
            (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
              (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps) B_fr
  reveal_ok :
    ∀ {Γ Δ} (envMap : EMapH ℓ Pt C Dh encPt encT lam Γ Δ)
      (rExpr : Expr (aFig8OpsH ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt))
      (hE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ hsT)
      (ctxE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (cGsTy (mVpAt ℓ Pt)))
      (pE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ .bool)
      (vpE : fExH ℓ Pt C Dh encPt encT idOf lam B0 Γ (mVpAt ℓ Pt)) {P : Env Δ → Prop},
      WEnvH ℓ Pt Γ envMap → isWireOnly rExpr = true →
      noOpExpr hE = true → noOpExpr ctxE = true → noOpExpr pE = true → noOpExpr vpE = true →
      (∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxVH ℓ Pt Γ) = (idOf .A, idOf .B)) →
      (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        let MP := fsPureLite ℓ Pt C Dh encPt encT idOf lam B0; let ρM := evalEnvMap envMap ρ
        eFitH w ℓ Pt MP hE ρM ∧ eFitH w ℓ Pt MP ctxE ρM ∧ eFitH w ℓ Pt MP pE ρM ∧
        eFitH w ℓ Pt MP vpE ρM ∧ HR0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
        GsFsH ℓ Pt n q epCap idxCap maxAccCap used tcPre scPre skPre
          ((compilePureAuxExpr MP ctxE).eval ρM) ∧
        FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)) →
      FSOKH K decT hw0 ℓ Pt Ans Wd C Dh encPt encT idOf lam qep' qR B0 stage la sIdx
        envMap rExpr P (hk.reveal hE ctxE pE vpE)
        (fun _ yr => HR2 yr.1.2 yr.2 ∧
          Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1))) B_rv
end HooksBundle

/-! ## §4. Engine Subroutines (`vSendStep1C`..`corrECShiftedPaper`) -/

local macro "sub_unlift" : tactic =>
  `(tactic| (try dsimp only [envTl_cons, envHd_cons]
             simp (config := { failIfUnchanged := false }) only
               [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval]))

local macro "sub_unlift" " at " h:ident : tactic =>
  `(tactic| (try dsimp only [envTl_cons, envHd_cons] at $h:ident
             simp (config := { failIfUnchanged := false }) only
               [evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst, exprWk1_eval] at $h:ident))

local macro "fs_aux" : tactic =>
  `(tactic| repeat first | refine (auxVar_fs1 _ _).trans ?_ | refine (auxVar_fsFst _ _).trans ?_)

section EngineSubroutines

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt
local notation "rStT" => routerStTy ℓ Pt
local notation "mVpT" => mVpAt ℓ Pt
local notation "mRecvInT" => Ty.prod mVpT (Ty.prod Ty.nat (Ty.prod Ty.nat (Ty.base CKASort.msg)))
local notation "ckaHdrT" => ckaHdrAt ℓ Pt
local notation "ckaHdrCtT" => ckaHdrCtAt ℓ Pt
local notation:max "fOps" B0:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "fsPB" B0:arg => fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation:max "fsPL" B0:arg => fsPureLite ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "mCtx" Γ:arg => mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "mTy" t:arg => Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) t)
local notation:max "auxV" Γ:arg => auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "cL" B0:arg e:arg => compilePureAuxExpr (fsPureLite ℓ Pt C Dh encPt encT idOf lam B0) e
local notation:max "cP" B0:arg e:arg =>
  compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e
local notation:max "fsHkT" B0:arg hsT:arg =>
  HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiIfAt ℓ Pt)
    (Ty.base CKASort.γ) (Ty.base CKASort.sig) (Ty.sum (Ty.base CKASort.ss) Ty.nat) (Ty.sum (Ty.base CKASort.rs) Ty.nat) hsT
local notation:max "FSOK" stage:arg la:arg sIdx:arg qep':arg qR:arg B0:arg envMap:arg rExpr:arg P:arg c:arg Q:arg B:arg =>
  SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
    envMap rExpr P c Q B
local notation:max "FSOKg" stage:arg la:arg sIdx:arg qep':arg qR:arg B0:arg Γx:arg envMap:arg rExpr:arg P:arg c:arg Q:arg B:arg =>
  SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
    (Γ := Γx) envMap rExpr P c Q B
local notation:max "FsDecOps" n:arg B0:arg =>
  FsMultiOpCerts hw0 Ans Wd idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ)
    (fsRecvByteCap ℓ n) (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24)
    (2 * fsSendByteCap ℓ + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23)
local notation:max "GsFs" n:arg q:arg ep:arg idx:arg ma:arg u:arg tc:arg sc:arg sk:arg =>
  GsOK (fSortCKA ℓ Pt) (vpT := mVpT) ep idx ma u (FsVpInv (ℓ := ℓ) (Pt := Pt) tc sc sk) (FsRecOK ℓ q n Pt)
local notation:max "LocIn" n:arg =>
  RedFSAuthReach.LocalRouterIn (ℓ := ℓ) (Pt := Pt) (RedFSAuthReach.fsAuthCapK ℓ)
    (RedFSAuthReach.fsAuthCapIn ℓ n) (RouterMacroCerts.maxWNat w)

local notation "wL1" => isWireOnly_liftEnv1
local notation "wLF" => isWireOnly_liftEnvFst
local notation "retF" => SubstSrcOK.ret_noOp_fs
local notation "iteF" => SubstSrcOK.ite_noOp_fs'
local notation "optF" => SubstSrcOK.caseOpt_noOp_fs'
local notation "bindF" => SubstSrcOK.bind_fs
local notation "VpInv" => FsVpInv (ℓ := ℓ) (Pt := Pt)
local notation "DFROut" => Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w
local notation "HkOK" => FsHooksSubstSOK hw0 Ans Wd

/-- `SubstSrcOK` for `challEC` on any no-challenge config (`0` work, state unchanged). -/
theorem challEC_noChall_substSrcOK {n q : ℕ} {stage la : Bool} {sIdx qep' qR B0 L Δ qep : ℕ}
    {hsT : Ty (prngSigAt ℓ Pt)} (hk : fsHkT B0 hsT) (cfg : ConfigEC (fOps B0)) (π : Policy)
    (hNoChall : ∀ {Γ'} (e : Expr (fOps B0) Γ' .nat), cfg.challOKE e = .bool false)
    {epCap idxCap maxAccCap used tcPre scPre skPre : ℕ} {HR : mTy hsT → (rStT).denote → Prop}
    (h2Fit : Fits w 2) (hQepFit : Fits w qep) (hEp1Fit : Fits w (epCap + 1)) (hEpDFit : Fits w (epCap + Δ))
    (hU1Fit : Fits w (used + 1)) (hQepCap : qep ≤ epCap) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δctx u) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (fOps B0) Γ (esTy mVpT hsT))
    (argE : Expr (fOps B0) Γ (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w sEnc (cL B0 esE) ρM ∧ exprFitsW w sEnc (cL B0 argE) ρM ∧
      HR ((cL B0 esE).eval ρM).2.1 (rExpr.eval ρ) ∧ GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre ((cL B0 esE).eval ρM).1) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (challEC hk L Δ qep cfg π esE argE)
      (fun _ yr => HR yr.1.2.2.1 yr.2 ∧ GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre yr.1.2.1 ∧
        DFROut n q (.inl yr.1.1)) 0 := by
  have hΔFit : Fits w Δ := fits_mono (by omega) hEpDFit
  dsimp only [challEC]; simp only [hNoChall]
  refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 (max 0 0))) (by omega) ?_
  refine bindF (Qa := fun _ tup => HR tup.1.1.2.1 tup.2 ∧ GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre tup.1.1.1)
    (retF hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩) (fun ρ hp hρ => (hPre ρ hp hρ).2.2)) ?_
  refine iteF (wLF hwEnv) _ rfl (fun _ _ _ => exprFitsW_orE trivial trivial) ?_ ?_
  · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hp1.1.2.1, hp1.1.2.2, fig8DFROutBound_inl_none w n q⟩)
  · refine optF (wLF hwEnv) _ (noOpExpr_of_exprOps_false _ (exprOps_false_cEpMgmtE Δ qep eop eop eop))
      (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact exprFitsW_cEpMgmtE _ Δ qep _ _ _ _ trivial trivial (exprFitsW_isSomeE trivial) hp1.1.2.2 h2Fit hQepFit hEp1Fit hEpDFit hU1Fit) ?_ ?_
    · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hp1.1.1.2.1, hp1.1.1.2.2, fig8DFROutBound_inl_none w n q⟩)
    · refine iteF (wL1 (wLF hwEnv)) _ rfl
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨s1, _ | ⟨⟨_, _⟩, _⟩⟩
          have hs1Spec := gsOK_cEpMgmtE (fsPL B0) Δ qep hQepCap _ _ _ _ hp2.1.1.2.2 s1 hp2.2
          exact exprFitsW_orE ⟨⟨trivial, trivial⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
            fun x hx => ⟨hΔFit, fits_mono (Nat.add_le_add_right (hs1Spec.1.tL_le x hx) Δ) hEpDFit⟩⟩ trivial) ?_ ?_
      · exact retF (wL1 (wLF hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hp2.1.1.1.2.1, hp2.1.1.1.2.2, fig8DFROutBound_inl_none w n q⟩)
      · exact SubstSrcOK.of_false _ fun _ hp2 => by
          have hb : (_ : Bool) = false := hp2.2; revert hb; dsimp only [orE, compilePureAuxExpr, Expr.eval]; split_ifs <;> intro hb <;> simp at hb

section WithHookParams

variable {n q stage_u : ℕ} {stage la : Bool} {sIdx qep' qR B0 : ℕ}
  {hsT : Ty (prngSigAt ℓ Pt)}
  {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (fsMultiIfAt ℓ Pt)
    (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
  {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
  {HR0 HR1 HR2 : (mapTy (fSortCKA ℓ Pt) hsT).denote → (routerStTy ℓ Pt).denote → Prop}
  {B_ss B_fs B_sr B_fr B_rv : ℕ}

local notation "HkT" => HkOK n q stage_u stage la sIdx qep' qR B0 hk
  epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost HR0 HR1 HR2 B_ss B_fs B_sr B_fr B_rv
set_option quotPrecheck false in
local notation:max "EMap" Γ:arg Δ:arg => ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u
set_option quotPrecheck false in
local notation:max "WEnv" Γ:arg envMap:arg => ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true
set_option quotPrecheck false in
local notation:max "InjNoCfg" cfg:arg =>
  ∀ {Γ'} (e : Expr (fOps B0) Γ' .nat), noOpExpr e = true → noOpExpr (ConfigEC.injectFullE cfg e) = true
set_option quotPrecheck false in
local notation:max "InjFitCfg" cfg:arg =>
  ∀ {Γ'} (e : Expr (fOps B0) Γ' .nat) (ρM : Env (mCtx Γ')),
    exprFitsW w sEnc (cP B0 e) ρM → exprFitsW w sEnc (cP B0 (ConfigEC.injectFullE cfg e)) ρM
set_option quotPrecheck false in
local notation "Arm1Out" =>
  fun _ yr => HR2 yr.1.2.2.1 yr.2 ∧ GsFs n q epCap idxCap maxAccCap used tcPost scPost skPost yr.1.2.1 ∧
    DFROut n q (.inr (.inl yr.1.1))
set_option quotPrecheck false in
local notation:max "InjPre" envMap:arg rExpr:arg esE:arg argE:arg ρ:arg =>
  let ρM := evalEnvMap envMap ρ; let cVal := ((cL B0 argE).eval ρM).2
  exprFitsW w sEnc (cL B0 esE) ρM ∧ exprFitsW w sEnc (cL B0 argE) ρM ∧
  HR0 ((cL B0 esE).eval ρM).2.1 (Expr.eval rExpr ρ) ∧
  GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre ((cL B0 esE).eval ρM).1 ∧
  cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧ LocIn n .dl cVal
set_option quotPrecheck false in
local notation:max "DfPre" envMap:arg rExpr:arg esE:arg argE:arg ρ:arg =>
  let ρM := evalEnvMap envMap ρ
  let c0Val := ((cL B0 argE).eval ρM).2.1; let c'0Val := ((cL B0 argE).eval ρM).2.2
  exprFitsW w sEnc (cL B0 esE) ρM ∧ exprFitsW w sEnc (cL B0 argE) ρM ∧
  HR0 ((cL B0 esE).eval ρM).2.1 (Expr.eval rExpr ρ) ∧
  GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre ((cL B0 esE).eval ρM).1 ∧
  c0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ c'0Val.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
  c'0Val.2.1 < 2 ^ 60 ∧ c'0Val.1.1 < 2 ^ 60 ∧ LocIn n .dl c'0Val

private theorem trivE_noOp_fit {L Δ tStar : ℕ} (b1 : Bool)
    (hLFit : Fits w L) (hEpBFit : Fits w (epCap + if b1 then 2 else Δ))
    (htStarFit : b1 = true → Fits w tStar) {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (sE : Expr (fOps B0) Γ' (cGsTy mVpT)) (pE : Expr (fOps B0) Γ' .bool)
    (eE iE : Expr (fOps B0) Γ' .nat)
    (hsO : ExprOps (fun _ => False) sE) (hpO : ExprOps (fun _ => False) pE)
    (heO : ExprOps (fun _ => False) eE) (hiO : ExprOps (fun _ => False) iE) :
    let posE := Expr.pair (otherE pE) (Expr.pair eE iE)
    let trivE := if b1 then cTrivialB1E L tStar sE posE else cTrivialE L Δ sE posE
    noOpExpr trivE = true ∧
    ∀ ρM, GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre ((cL B0 sE).eval ρM) →
      exprFitsW w sEnc (cL B0 sE) ρM → exprFitsW w sEnc (cL B0 pE) ρM →
      exprFitsW w sEnc (cL B0 eE) ρM → exprFitsW w sEnc (cL B0 iE) ρM →
      exprFitsW w sEnc (cL B0 trivE) ρM := by
  cases b1 with
  | false =>
    exact ⟨noOpExpr_of_exprOps_false _ (exprOps_false_cTrivialE L Δ hsO ⟨hpO, heO, hiO⟩),
      fun _ hGs fs fp fe fi =>
        exprFitsW_cTrivialE _ L Δ hLFit hEpBFit _ _ _ hGs fs ⟨exprFitsW_otherE fp, fe, fi⟩⟩
  | true =>
    exact ⟨noOpExpr_of_exprOps_false _ (exprOps_false_cTrivialB1E L tStar hsO ⟨hpO, heO, hiO⟩),
      fun _ hGs fs fp fe fi =>
        exprFitsW_cTrivialB1E _ L tStar hLFit hEpBFit (htStarFit rfl) _ _ _ hGs fs
          ⟨exprFitsW_otherE fp, fe, fi⟩⟩

private theorem FsHooksSubstSOK.vpMono (hHk : HkT) {v : vpDenAt ℓ Pt} (hv : VpInv tcPre scPre skPre v) :
    VpInv tcPost scPost skPost v := by
  exact hv.mono (Nat.le_of_succ_le hHk.tc_step) (Nat.le_of_succ_le hHk.sc_step) ((Nat.le_add_right _ _).trans hHk.sk_step)

private theorem FsHooksSubstSOK.gsPost (hHk : HkT) {s : mTy (cGsTy mVpT)}
    (hs : GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre s) :
    GsFs n q epCap idxCap maxAccCap used tcPost scPost skPost s := by
  exact hs.mono le_rfl le_rfl le_rfl le_rfl (fun _ hv => hHk.vpMono hv)

private theorem FsHooksSubstSOK.hr02 (hHk : HkT) {h r} (hh : HR0 h r) : HR2 h r := by
  exact hHk.hr12 _ _ (hHk.hr01 _ _ hh)

omit [BitCodec Pt] in
private theorem gsOK_ite_setWin {VpOK : mTy mVpT → Prop} {RecOK : mTy cRecTy → Prop}
    {Γ' : List (Ty (prngSigAt ℓ Pt))} (c : Expr (fOps B0) Γ' .bool)
    (s0 : Expr (fOps B0) Γ' (cGsTy mVpT)) (ρM : Env (mCtx Γ'))
    (hs0 : GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK RecOK ((cL B0 s0).eval ρM)) :
    GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used VpOK RecOK
      ((cL B0 (.ite c (cGsSetWin s0 (.bool true)) s0)).eval ρM) := by
  change GsOK _ _ _ _ _ _ _ (if (cL B0 c).eval ρM = true then (cL B0 (cGsSetWin s0 (.bool true))).eval ρM else (cL B0 s0).eval ρM)
  cases (cL B0 c).eval ρM
  · exact hs0
  · exact gsOK_cGsSetWin (fsPL B0) s0 (.bool true) ρM hs0

/-- Shared `caseOpt (cInTransitE ...) (.ret (.none, .fst .v0))` wrapper for `deliverEC` and `deliverForgeEC`. -/
private theorem caseOpt_cInTransit_fs {L : ℕ} {argT outT : Ty (prngSigAt ℓ Pt)}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hLFit : Fits w L) (hOps : FsDecOps n B0)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    {envMap : ∀ ⦃u⦄, Var (mCtx (.prod (esTy mVpT hsT) (.prod .bool argT) :: Γ)) u → Expr aFig8Ops Δ u}
    {rExpr : Expr aFig8Ops Δ rStT} (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    (hrWire : isWireOnly rExpr = true)
    (cE : Expr (fOps B0) (.prod (esTy mVpT hsT) (.prod .bool argT) :: Γ) ckaHdrCtT)
    (hcNo : noOpExpr cE = true) (hcFit : ∀ ρM, exprFitsW w sEnc (cP B0 cE) ρM)
    {P : Env Δ → Prop} {Q : Env Δ → (mTy (.prod (.opt outT) (esTy mVpT hsT)) × (rStT).denote) → Prop}
    {sComp : Comp (fOps B0) (fsMultiIfAt ℓ Pt) (cRecTy :: .prod (esTy mVpT hsT) (.prod .bool argT) :: Γ)
      (.prod (.opt outT) (esTy mVpT hsT))} {Bs : ℕ}
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV _) = (idOf .A, idOf .B))
    (hGs : ∀ ρ, P ρ → GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre ((evalEnvMap envMap ρ).get .zero).1.1)
    (hcLen : ∀ ρ, P ρ → ((cP B0 cE).eval (evalEnvMap envMap ρ)).2.2.1.1.length ≤ fsRecvByteCap ℓ n)
    (hNone : ∀ ρ, P ρ → Q ρ ((none, ((evalEnvMap envMap ρ).get .zero).1), rExpr.eval ρ))
    (hSome : FSOKg stage la sIdx qep' qR B0 (cRecTy :: .prod (esTy mVpT hsT) (.prod .bool argT) :: Γ)
      (liftEnv1 (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) cRecTy) envMap) (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧ (envHd ρ').1.2.1 ≤ epCap ∧ (envHd ρ').1.2.2 ≤ maxAccCap ∧ FsRecOK ℓ q n Pt (envHd ρ'))
      sComp (fun ρ' y => Q (envTl ρ') y) Bs) :
    FSOKg stage la sIdx qep' qR B0 (.prod (esTy mVpT hsT) (.prod .bool argT) :: Γ) envMap rExpr P
      (.caseOpt (cInTransitE L (esG (.fst .v0)) (otherE (.fst (.snd .v0))) cE) (.ret (.pair .none (.fst .v0))) sComp)
      Q (used * 375000000 + max 0 Bs) := by
  let P₀ : Env (mCtx (.prod (esTy mVpT hsT) (.prod .bool argT) :: Γ)) → Prop := fun ρM =>
    ρM.get (auxV _) = (idOf .A, idOf .B) ∧
    GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre (envHd ρM).1.1 ∧
    ((cP B0 cE).eval ρM).2.2.1.1.length ≤ fsRecvByteCap ℓ n
  refine SubstSrcOK.caseOpt_fsPure hwEnv (P₀ := P₀)
    (cInTransitE_fs_sessOK hw64 hℓ hLFit hOps (P := P₀) (esG (.fst .v0)) (otherE (.fst (.snd .v0))) cE
      (fun _ h => h.1)
      (fsNoOp0 (esG (.fst .v0)) eop (fun _ _ _ => trivial)
        (fun ρM h _ => by rcases ρM with _ | ⟨_, _⟩; exact h.2.1))
      (fsNoOpT (otherE (.fst (.snd .v0))) rfl (fun _ _ _ => exprFitsW_otherE trivial))
      (fsNoOp0 cE (exprOps_false_of_noOpExpr cE hcNo) (fun ρM _ _ => hcFit ρM) (fun _ h _ => h.2.2)))
    (fun ρ hp _ => ⟨hAux ρ hp, hGs ρ hp, hcLen ρ hp⟩)
    (retF hwEnv hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => hNone ρ hp.1))
    (hSome.conseq (fun ρ' ⟨hp, hq⟩ => ⟨hp, hq (envHd ρ') rfl⟩) (fun _ _ _ h => h) le_rfl)

/-- `SubstSrcOK` for `vSendStep1C` (`B_ss` work). -/
theorem vSendStep1C_substSrcOK (hHk : HkT) (h2Fit : Fits w 2) (hTcFit : Fits w tcPost)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : Expr (fOps B0) Γ hsT) (ctxE : Expr (fOps B0) Γ (cGsTy mVpT)) (pE : Expr (fOps B0) Γ .bool)
    (sE : Expr (fOps B0) Γ mVpT) (ccoinsE : Expr (fOps B0) Γ (.opt (.base .ccoins))) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hcNo : noOpExpr ccoinsE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w sEnc (cL B0 hE) ρM ∧ exprFitsW w sEnc (cL B0 ctxE) ρM ∧ exprFitsW w sEnc (cL B0 pE) ρM ∧
      exprFitsW w sEnc (cL B0 sE) ρM ∧ exprFitsW w sEnc (cL B0 ccoinsE) ρM ∧
      HR0 ((cL B0 hE).eval ρM) (rExpr.eval ρ) ∧ VpInv tcPre scPre skPre ((cL B0 sE).eval ρM)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (vSendStep1C hk hE ctxE pE sE ccoinsE)
      (fun _ yr => HR1 yr.1.2 yr.2 ∧ ∀ s1, yr.1.1 = some s1 → VpInv tcPost scPre skPre s1) B_ss := by
  have h1Fit : Fits w 1 := fits_mono (by omega) h2Fit
  dsimp only [vSendStep1C]
  refine SubstSrcOK.le_work (B := 0 + max (B_ss + max 0 0) 0) (by omega) ?_
  refine bindF (Qa := fun _ tup => HR0 tup.1.1 tup.2 ∧ VpInv tcPre scPre skPre tup.1.2.2.2.1)
    (retF hwEnv hrWire _ (by simp only [noOpExpr, hhNo, hctxNo, hpNo, hsNo, hcNo, Bool.and_self])
      (fun ρ hp hρ => let ⟨f1, f2, f3, f4, f5, _⟩ := hPre ρ hp hρ; ⟨f1, f2, f3, f4, f5⟩)
      (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2)) ?_
  refine iteF (wLF hwEnv) _ rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨tup, _⟩, _⟩
      exact exprFitsW_sendsInE h2Fit trivial ⟨trivial, h1Fit, fits_mono ((Nat.add_le_add_right hp1.2.2.1 1).trans hHk.tc_step) hTcFit⟩) ?_ ?_
  · refine bindF
      (Qa := fun _ yr1 => HR1 yr1.1.2 yr1.2 ∧ ∀ γ' T' σ' ss, yr1.1.1 = some (γ', T', σ', ss) → ∀ x, ss = .inl x → x.2 = 0)
      (hHk.startSend_ok _ (.snd (.var .zero)) _ _ _ _ _ _ _ (wLF hwEnv) rfl rfl rfl rfl rfl rfl rfl rfl
        (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1))
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨⟨tup, _⟩, _⟩
          exact ⟨trivial, trivial, trivial, ⟨trivial, h1Fit, fits_mono ((Nat.add_le_add_right hp1.1.2.2.1 1).trans hHk.tc_step) hTcFit⟩,
            trivial, trivial, trivial, hp1.1.2.1⟩)) ?_
    refine optF (wLF (wLF hwEnv)) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact retF (wLF (wLF hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hp2.1.2.1, fun _ h => nomatch h⟩)
    · exact retF (wL1 (wLF (wLF hwEnv))) rfl _ rfl
        (fun ρ3 hp3 _ => by
          rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨tup, _⟩, _⟩⟩⟩
          exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial,
            ⟨trivial, h1Fit, fits_mono ((Nat.add_le_add_right hp3.1.1.1.2.2.1 1).trans hHk.tc_step) hTcFit⟩⟩, trivial⟩)
        (fun ρ3 hp3 _ => by
          rcases ρ3 with _ | ⟨⟨γ', T', σ', ss⟩, _ | ⟨⟨res1, _⟩, _ | ⟨⟨tup, _⟩, _⟩⟩⟩
          obtain ⟨⟨⟨_, _, hv0⟩, _⟩, hHR1, hss0⟩ := hp3.1
          refine ⟨hHR1, fun s1 hs1 => ?_⟩; sub_unlift at hs1; cases Option.some.inj hs1
          exact fsVpInv_startSend hv0 ((Nat.add_le_add_right hv0.1 1).trans hHk.tc_step) le_rfl
            (fun x hx => by rw [hss0 γ' T' σ' ss hp3.2 x hx]; exact Nat.zero_le _))
  · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
        exact ⟨hHk.hr01 _ _ hp1.1.2.1, fun s1 hs1 => Option.some.inj hs1 ▸ hp1.1.2.2.mono (Nat.le_of_succ_le hHk.tc_step) le_rfl le_rfl⟩)

/-- Tail helper resetting `liftEnv` depth inside `vSendC_substSrcOK` (depth `≤ 2`). -/
private theorem vSendAfterFsSend_substSrcOK (hHk : HkT)
    {Γ4 : List (Ty (prngSigAt ℓ Pt))} {Δ4 : List (Ty sSig)}
    (env4 : ∀ ⦃u⦄, Var (mCtx Γ4) u → Expr aFig8Ops Δ4 u) (rExpr4 : Expr aFig8Ops Δ4 rStT)
    (hwEnv4 : ∀ ⦃u⦄ (v : Var (mCtx Γ4) u), isWireOnly (env4 v) = true) {P4 : Env Δ4 → Prop}
    (s1V : Var Γ4 mVpT)
    (cFs : Comp (fOps B0) (fsMultiIfAt ℓ Pt) Γ4 (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) hsT))
    (hcFs : FSOK stage la sIdx qep' qR B0 env4 rExpr4 P4 cFs
      (fun _ yr2 => HR2 yr2.1.2 yr2.2 ∧ ∀ v' ct, yr2.1.1 = some (v', ct) →
        (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct) B_fs)
    (hS1 : ∀ ρ4, P4 ρ4 → VpInv tcPost scPre skPre
      ((evalEnvMap env4 ρ4).get (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) s1V))) :
    let vS1 : Expr (fOps B0) (_ :: _ :: Γ4) mVpT := .var (.succ (.succ s1V))
    FSOK stage la sIdx qep' qR B0 env4 rExpr4 P4
      (.bind cFs (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0)))
        (.ret (.pair (.some (.pair (vpSetVS vS1 (.some (.fst .v0))) (.pair (.pair (vpTcurNat vS1) (vpTcur vS1)) (.snd .v0))))
          (.snd .v1)))))
      (fun _ yr => HR2 yr.1.2 yr.2 ∧ ∀ s2 hdr ct, yr.1.1 = some (s2, hdr, ct) →
        VpInv tcPost scPost skPost s2 ∧ hdr.1 ≤ tcPost ∧ FsSendCtOK ℓ q n Pt ct) (B_fs + max 0 0) := by
  intro vS1
  refine bindF _ hcFs ?_
  refine optF (wLF hwEnv4) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact retF (wLF hwEnv4) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ5 hp5 _ => by rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hp5.1.2.1, fun _ _ _ h => nomatch h⟩)
  · exact retF (wL1 (wLF hwEnv4)) rfl _ rfl
      (fun _ _ _ => ⟨⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩)
      (fun ρ6 hp6 _ => by
        rcases ρ6 with _ | ⟨⟨v', ct⟩, _ | ⟨⟨_, _⟩, ρ4⟩⟩
        have hs1Inv := hS1 ρ4 hp6.1.1
        obtain ⟨hv'Post, hctOK⟩ := hp6.1.2.2 v' ct hp6.2
        sub_unlift
        refine ⟨hp6.1.2.1, fun s2 hdr ct' hEq => ?_⟩
        rcases Prod.mk.inj (Option.some.inj hEq) with ⟨rfl, hRest⟩; rcases Prod.mk.inj hRest with ⟨rfl, rfl⟩
        exact ⟨fsVpInv_fsSend hs1Inv ((Nat.le_add_right _ _).trans hHk.sk_step) hv'Post, hs1Inv.1, hctOK⟩)

/-- Tail helper resetting `liftEnv` depth inside `vRecvStep1C_substSrcOK` (depth `≤ 3`). -/
private theorem vRecvStep1AfterSr_substSrcOK (hHk : HkT)
    {Γ2 : List (Ty (prngSigAt ℓ Pt))} {Δ2 : List (Ty sSig)}
    (env2 : ∀ ⦃u⦄, Var (mCtx Γ2) u → Expr aFig8Ops Δ2 u) (rExpr2 : Expr aFig8Ops Δ2 rStT)
    (hwEnv2 : ∀ ⦃u⦄ (v : Var (mCtx Γ2) u), isWireOnly (env2 v) = true) {P2 : Env Δ2 → Prop}
    (tupV : Var Γ2 (.prod hsT (.prod (cGsTy mVpT) (.prod .bool (.prod mVpT ckaHdrCtT)))))
    (t0Fn : Env Δ2 → ℕ)
    (cSr : Comp (fOps B0) (fsMultiIfAt ℓ Pt) Γ2
      (.prod (.opt (.opt (.prod (.base .γ) (.prod (.base .sig) (.sum (.base .rs) .nat))))) hsT))
    (hcSr : FSOK stage la sIdx qep' qR B0 env2 rExpr2 P2 cSr
      (fun _ yr1 => HR1 yr1.1.2 yr1.2 ∧ ∀ γ' σ' rs, yr1.1.1 = some (some (γ', σ', rs)) →
        ∀ x, rs = .inl x → x.2.1 < 2 ^ 60 ∧ (∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧ x.2.2.length = 0) B_sr)
    (hTup2 : ∀ ρ2, P2 ρ2 →
      let tup := (evalEnvMap env2 ρ2).get (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) tupV)
      tup.2.2.2.2.1.1 = t0Fn ρ2 ∧ VpInv tcPre scPre skPre tup.2.2.2.1 ∧
      tup.2.2.2.2.1.1 = tup.2.2.2.1.2.2.2.2.2.2 + 1) :
    let vT3 : Expr (fOps B0) (_ :: _ :: _ :: Γ2) _ := .var (.succ (.succ (.succ tupV)))
    FSOK stage la sIdx qep' qR B0 env2 rExpr2 P2
      (.bind cSr (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.caseOpt .v0
        (.ret (.pair (.some .none) (.snd .v1)))
        (.ret (.pair (.some (.some (vpMk (vpId (.fst (.snd (.snd (.snd vT3))))) (.fst (.snd .v0))
            (vpVS (.fst (.snd (.snd (.snd vT3)))))
            (.tset (vpVR (.fst (.snd (.snd (.snd vT3))))) (.fst (.fst (.snd (.snd (.snd (.snd vT3)))))) (.some (.snd (.snd .v0))))
            (.fst .v0) (vpTcur (.fst (.snd (.snd (.snd vT3))))) (.fst (.fst (.snd (.snd (.snd (.snd vT3))))))))) (.snd .v2))))))
      (fun ρ2 yr => HR1 yr.1.2 yr.2 ∧ ∀ s1, yr.1.1 = some (some s1) →
        VpInv tcPost scPre skPre s1 ∧ t0Fn ρ2 ≤ s1.2.2.2.2.2.2) (B_sr + max 0 (max 0 0)) := by
  intro vT3
  refine bindF _ hcSr ?_
  refine optF (wLF hwEnv2) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact retF (wLF hwEnv2) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hp3.1.2.1, fun _ h => nomatch h⟩)
  · refine optF (wL1 (wLF hwEnv2)) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact retF (wL1 (wLF hwEnv2)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ4 hp4 _ => by rcases ρ4 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hp4.1.1.2.1, fun _ h => nomatch h⟩)
    · exact retF (wL1 (wL1 (wLF hwEnv2))) rfl _ rfl
        (fun _ _ _ => ⟨⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩, trivial⟩)
        (fun ρ5 hp5 _ => by
          rcases ρ5 with _ | ⟨⟨γ', σ', rs⟩, _ | ⟨_, _ | ⟨⟨yr1, _⟩, ρ2⟩⟩⟩
          obtain ⟨ht0Fn, hv0, ht0Eq⟩ := hTup2 ρ2 hp5.1.1.1
          have hSome : yr1.1 = some (some (γ', σ', rs)) := hp5.1.2.trans (congrArg some hp5.2)
          sub_unlift
          refine ⟨hp5.1.1.2.1, fun s1 hs1 => ?_⟩
          cases Option.some.inj (Option.some.inj hs1)
          refine ⟨fsVpInv_startRecv hv0 ht0Eq ((ht0Eq ▸ Nat.add_le_add_right hv0.1 1).trans hHk.tc_step)
            le_rfl le_rfl (hp5.1.1.2.2 γ' σ' rs hSome), ?_⟩
          dsimp only [envTl_cons, envHd_cons, vT3, vpMk, vpTcurNat, compilePureAuxExpr, Expr.eval,
            Env.get_cons_zero, Env.get_cons_succ, mapVarAux]
          rw [← ht0Fn])

/-- Tail helper resetting `liftEnv` depth inside `vRecvC_substSrcOK` (depth `≤ 3`). -/
private theorem vRecvAfterFr_substSrcOK (hHk : HkT)
    {Γ5 : List (Ty (prngSigAt ℓ Pt))} {Δ5 : List (Ty sSig)}
    (env5 : ∀ ⦃u⦄, Var (mCtx Γ5) u → Expr aFig8Ops Δ5 u) (rExpr5 : Expr aFig8Ops Δ5 rStT)
    (hwEnv5 : ∀ ⦃u⦄ (v : Var (mCtx Γ5) u), isWireOnly (env5 v) = true) {P5 : Env Δ5 → Prop}
    (vV : Var Γ5 (.sum (.base .rs) .nat)) (s1V : Var Γ5 mVpT)
    (tupV : Var Γ5 (.prod hsT (.prod (cGsTy mVpT) (.prod .bool (.prod mVpT (.prod ckaHdrCtT (.opt cRecTy)))))))
    (cFr : Comp (fOps B0) (fsMultiIfAt ℓ Pt) Γ5
      (.prod (.opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))) hsT))
    (hcFr : FSOK stage la sIdx qep' qR B0 env5 rExpr5 P5 cFr
      (fun ρ5 yr2 =>
        let v0 := (evalEnvMap env5 ρ5).get (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) vV)
        HR2 yr2.1.2 yr2.2 ∧ ∀ v' idx mOut, yr2.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
            (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps) B_fr)
    (t0Fn : Env Δ5 → ℕ)
    (hInv5 : ∀ ρ5, P5 ρ5 →
      let ρM := evalEnvMap env5 ρ5
      let s1 := ρM.get (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) s1V)
      let tup := ρM.get (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) tupV)
      let v0 := ρM.get (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) vV)
      tup.2.2.2.2.1.1.1 = t0Fn ρ5 ∧ tup.2.2.2.2.1.1.1 < 2 ^ 60 ∧ VpInv tcPost scPre skPre s1 ∧
      tup.2.2.2.2.1.1.1 ≤ s1.2.2.2.2.2.2 ∧ s1.2.2.2.1 tup.2.2.2.2.1.1.1 = some v0) :
    let vS1 : Expr (fOps B0) (_ :: _ :: _ :: Γ5) mVpT := .var (.succ (.succ (.succ s1V)))
    let vT3 : Expr (fOps B0) (_ :: _ :: _ :: Γ5) _ := .var (.succ (.succ (.succ tupV)))
    let t0E : Expr (fOps B0) (_ :: _ :: _ :: Γ5) .nat := .fst (.fst (.fst (.snd (.snd (.snd (.snd vT3))))))
    FSOK stage la sIdx qep' qR B0 env5 rExpr5 P5
      (.bind cFr (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.caseOpt .v0
        (.ret (.pair (.some .none) (.snd .v1)))
        (.ret (.pair (.some (.some (.pair (vpSetVR vS1 (.tset (vpVR vS1) t0E (.some (.fst .v0))))
          (.pair t0E (.pair (.fst (.snd .v0)) (.snd (.snd .v0))))))) (.snd .v2))))))
      (fun ρ5 yr => HR2 yr.1.2 yr.2 ∧ ∀ s2 t' i' m', yr.1.1 = some (some (s2, t', i', m')) →
        t' = t0Fn ρ5 ∧ t' ≤ epCap ∧ t' < 2 ^ 60 ∧ i' ≤ maxAccCap ∧ i' < 2 ^ 192 ∧
        VpInv tcPost scPost skPost s2 ∧ FsRecvMsgOK ℓ n Pt m') (B_fr + max 0 (max 0 0)) := by
  intro vS1 vT3 t0E
  refine bindF _ hcFr ?_
  refine optF (wLF hwEnv5) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact retF (wLF hwEnv5) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ6 hp6 _ => by rcases ρ6 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hp6.1.2.1, fun _ _ _ _ h => nomatch h⟩)
  · refine optF (wL1 (wLF hwEnv5)) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact retF (wL1 (wLF hwEnv5)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ7 hp7 _ => by rcases ρ7 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hp7.1.1.2.1, fun _ _ _ _ h => nomatch h⟩)
    · exact retF (wL1 (wL1 (wLF hwEnv5))) rfl _ rfl
        (fun _ _ _ => ⟨⟨⟨⟨trivial, ⟨trivial, trivial, trivial⟩⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial⟩, trivial⟩)
        (fun ρ8 hp8 _ => by
          rcases ρ8 with _ | ⟨⟨v', idx, mOut⟩, _ | ⟨_, _ | ⟨⟨yr2, _⟩, ρ5⟩⟩⟩
          obtain ⟨ht0Eq, ht60, hs1Inv, ht0LeS1, hv0Eq⟩ := hInv5 ρ5 hp8.1.1.1
          obtain ⟨hIdxMa, hIdx192, hmOK, hv'Nat, hv'Len⟩ := hp8.1.1.2.2 v' idx mOut (hp8.1.2.trans (congrArg some hp8.2))
          sub_unlift
          refine ⟨hp8.1.1.2.1, fun s2 t' i' m' hEq => ?_⟩
          rcases Prod.mk.inj (Option.some.inj (Option.some.inj hEq)) with ⟨rfl, h3⟩
          rcases Prod.mk.inj h3 with ⟨rfl, h4⟩; rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
          dsimp only [envTl_cons, envHd_cons] at hv'Len
          set v0 := (evalEnvMap env5 ρ5).get
            (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) vV)
          exact ⟨ht0Eq, ht0LeS1.trans (hs1Inv.1.trans hHk.tc_le_ep), ht60, hIdxMa, hIdx192,
            fsVpInv_fsRecv (v' := v') (by
              rcases hv0 : v0 with y | m' <;> (rw [hv0] at hv'Len; cases v' <;> exact hv'Len))
              hs1Inv ht0LeS1 hv0Eq (Nat.le_of_succ_le hHk.sc_step) hHk.sk_step hv'Nat, hmOK⟩)

/-- Mid-level helper resetting `liftEnv` depth inside `vRecvC_substSrcOK` (depth `≤ 1` before `fsRecv_ok`). -/
private theorem vRecvAfterS1_substSrcOK (hHk : HkT)
    {Γ4 : List (Ty (prngSigAt ℓ Pt))} {Δ4 : List (Ty sSig)}
    (env4 : ∀ ⦃u⦄, Var (mCtx Γ4) u → Expr aFig8Ops Δ4 u) (rExpr4 : Expr aFig8Ops Δ4 rStT)
    (hwEnv4 : ∀ ⦃u⦄ (v : Var (mCtx Γ4) u), isWireOnly (env4 v) = true) (hr4 : isWireOnly rExpr4 = true)
    {P4 : Env Δ4 → Prop} (s1V : Var Γ4 mVpT) (yr1V : Var Γ4 (.prod (.opt (.opt mVpT)) hsT))
    (tupV : Var Γ4 (.prod hsT (.prod (cGsTy mVpT) (.prod .bool (.prod mVpT (.prod ckaHdrCtT (.opt cRecTy)))))))
    (t0Fn : Env Δ4 → ℕ)
    (hAux4 : ∀ ρ4, P4 ρ4 → (evalEnvMap env4 ρ4).get (auxV Γ4) = (idOf .A, idOf .B))
    (hInv4 : ∀ ρ4, P4 ρ4 →
      let ρM := evalEnvMap env4 ρ4
      let s1 := ρM.get (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) s1V)
      let yr1 := ρM.get (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) yr1V)
      let tup := ρM.get (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) tupV)
      HR1 yr1.2 (rExpr4.eval ρ4) ∧ GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre tup.2.1 ∧
      VpInv tcPost scPre skPre s1 ∧ tup.2.2.2.2.1.1.1 = t0Fn ρ4 ∧ tup.2.2.2.2.1.1.1 ≤ s1.2.2.2.2.2.2 ∧
      tup.2.2.2.2.1.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ tup.2.2.2.2.1.2.1 < 2 ^ 60 ∧
      tup.2.2.2.2.1.1.1 < 2 ^ 60 ∧ LocIn n .dl tup.2.2.2.2.1 ∧
      ∀ r, tup.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r) :
    let vT : Ty (prngSigAt ℓ Pt) := .sum (.base .rs) .nat
    let rT : Ty (prngSigAt ℓ Pt) := .prod vT (.prod .nat (.base .msg))
    let Γ5 := vT :: Γ4
    let Γ8 := rT :: .opt rT :: .prod (.opt (.opt rT)) hsT :: vT :: Γ4
    let vS1_0 : Expr (fOps B0) Γ4 mVpT := .var s1V
    let vT0 : Expr (fOps B0) Γ4 _ := .var tupV
    let vYr0 : Expr (fOps B0) Γ4 _ := .var yr1V
    let vYr1 : Expr (fOps B0) Γ5 _ := .var (.succ yr1V)
    let vT1 : Expr (fOps B0) Γ5 _ := .var (.succ tupV)
    let vS1_4 : Expr (fOps B0) Γ8 mVpT := .var (.succ (.succ (.succ (.succ s1V))))
    let vT4 : Expr (fOps B0) Γ8 _ := .var (.succ (.succ (.succ (.succ tupV))))
    let t0E4 : Expr (fOps B0) Γ8 .nat :=
      .fst (.fst (.fst (.snd (.snd (.snd (.snd vT4))))))
    FSOK stage la sIdx qep' qR B0 env4 rExpr4 P4
      (.caseOpt (.tget (vpVR vS1_0) (.fst (.fst (.fst (.snd (.snd (.snd (.snd vT0))))))))
        (.ret (.pair (.some .none) (.snd vYr0)))
        (.bind (hk.fsRecv (.snd vYr1) (.fst (.snd vT1)) (.fst (.snd (.snd vT1)))
            (.fst (.fst (.fst (.snd (.snd (.snd (.snd vT1))))))) .v0
            (.fst (.fst (.snd (.snd (.snd (.snd vT1))))))
            (.snd (.fst (.snd (.snd (.snd (.snd vT1)))))) (.snd (.snd (.snd (.snd (.snd vT1))))))
          (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.caseOpt .v0
            (.ret (.pair (.some .none) (.snd .v1)))
            (.ret (.pair (.some (.some (.pair (vpSetVR vS1_4 (.tset (vpVR vS1_4) t0E4 (.some (.fst .v0))))
              (.pair t0E4 (.pair (.fst (.snd .v0)) (.snd (.snd .v0))))))) (.snd .v2)))))))
      (fun ρ4 yr => HR2 yr.1.2 yr.2 ∧ ∀ s2 t' i' m', yr.1.1 = some (some (s2, t', i', m')) →
        t' = t0Fn ρ4 ∧ t' ≤ epCap ∧ t' < 2 ^ 60 ∧ i' ≤ maxAccCap ∧ i' < 2 ^ 192 ∧
        VpInv tcPost scPost skPost s2 ∧ FsRecvMsgOK ℓ n Pt m')
      (max 0 (B_fr + max 0 (max 0 0))) := by
  intro vT rT Γ5 Γ8 vS1_0 vT0 vYr0 vYr1 vT1 vS1_4 vT4 t0E4
  refine optF hwEnv4 (.tget (vpVR vS1_0) (.fst (.fst (.fst (.snd (.snd (.snd (.snd vT0))))))))
    rfl (fun _ _ _ => ⟨trivial, trivial⟩) ?_ ?_
  · exact retF hwEnv4 hr4 _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ4 hp4 _ => ⟨hHk.hr12 _ _ (hInv4 ρ4 hp4.1).1, fun _ _ _ _ h => nomatch h⟩)
  · exact vRecvAfterFr_substSrcOK hHk (Γ5 := .sum (.base .rs) .nat :: Γ4)
      _ (exprWk1 rExpr4) (wL1 hwEnv4) .zero (.succ s1V) (.succ tupV) _
      ((hHk.fsRecv_ok (Γ := .sum (.base .rs) .nat :: Γ4) _ (exprWk1 rExpr4) _ _ _ _ _ _ _ _
        (wL1 hwEnv4) (by simp [exprWk1, hr4, isWireOnly_renameM]) rfl rfl rfl rfl rfl rfl rfl rfl
        (fun ρ5 hp5 => (auxVar_fs1 _ _).trans (hAux4 _ hp5.1))
        (fun ρ5 hp5 _ => by
          rcases ρ5 with _ | ⟨v, ρ4⟩
          obtain ⟨hHR1, hGs, hs1Inv, _, _, hctLen, hctIdx60, _, hLocIn, hRec⟩ := hInv4 ρ4 hp5.1
          have hv0Eq : _ = some v := hp5.2
          sub_unlift
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            hHR1, hGs, fun x hx => hs1Inv.2.2.1 _ x (hv0Eq.trans (congrArg some hx)),
            hctLen, hctIdx60, hLocIn, hRec⟩)).conseq
        (fun _ h => h)
        (fun ρ5 _ _ h => by
          dsimp only [Expr.v0, compilePureAuxExpr, fsPureLite, Expr.eval, mapVarAux] at h ⊢
          refine ⟨h.1, fun v' idx mOut heq => ?_⟩
          obtain ⟨h1, h2, h3, h4, h5⟩ := h.2 v' idx mOut heq
          refine ⟨h1, h2, h3, h4, ?_⟩
          cases v' <;> cases hv0 : (evalEnvMap (liftEnv1 env4) ρ5).get .zero <;>
            (rw [hv0] at h5; exact h5)) le_rfl)
      (fun ρ5 => t0Fn (envTl ρ5))
      (fun ρ5 hp5 => by
        rcases ρ5 with _ | ⟨v, ρ4⟩
        obtain ⟨_, _, hs1Inv, ht0Eq, ht0Le, _, _, ht60, _, _⟩ := hInv4 ρ4 hp5.1
        sub_unlift; exact ⟨ht0Eq, ht60, hs1Inv, ht0Le, hp5.2⟩)

/-- `SubstSrcOK` for `vSendC` (`B_ss + max 65000 B_fs` work). -/
theorem vSendC_substSrcOK {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hHk : HkT) (h2Fit : Fits w 2) (hTcFit : Fits w tcPost)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : Expr (fOps B0) Γ hsT) (ctxE : Expr (fOps B0) Γ (cGsTy mVpT)) (pE : Expr (fOps B0) Γ .bool)
    (sE : Expr (fOps B0) Γ mVpT) (mE : Expr (fOps B0) Γ (.base .msg))
    (pairE : Expr (fOps B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    (ccoinsE : Expr (fOps B0) Γ (.opt (.base .ccoins))) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true) (hcNo : noOpExpr ccoinsE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w sEnc (cL B0 hE) ρM ∧ exprFitsW w sEnc (cL B0 ctxE) ρM ∧ exprFitsW w sEnc (cL B0 pE) ρM ∧
      exprFitsW w sEnc (cL B0 sE) ρM ∧ exprFitsW w sEnc (cL B0 mE) ρM ∧ exprFitsW w sEnc (cL B0 pairE) ρM ∧
      exprFitsW w sEnc (cL B0 ccoinsE) ρM ∧ HR0 ((cL B0 hE).eval ρM) (rExpr.eval ρ) ∧
      GsFs n q epCap idxCap maxAccCap (used + 1) tcPre scPre skPre ((cL B0 ctxE).eval ρM) ∧
      VpInv tcPre scPre skPre ((cL B0 sE).eval ρM) ∧
      FsSendMsgOK ℓ Pt ((cL B0 mE).eval ρM) ∧ (cL B0 pairE).eval ρM = none) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (vSendC hk hE ctxE pE sE mE pairE ccoinsE)
      (fun _ yr => HR2 yr.1.2 yr.2 ∧ ∀ s2 hdr ct, yr.1.1 = some (s2, hdr, ct) →
        VpInv tcPost scPost skPost s2 ∧ hdr.1 ≤ tcPost ∧ FsSendCtOK ℓ q n Pt ct)
      (B_ss + max 65000 B_fs) := by
  dsimp only [vSendC]
  refine SubstSrcOK.le_work (B := 0 + (B_ss + max 0 (max 65000 (B_fs + max 0 0)))) (by omega) ?_
  refine bindF (Qa := fun _ tup =>
      HR0 tup.1.1 tup.2 ∧ GsFs n q epCap idxCap maxAccCap (used + 1) tcPre scPre skPre tup.1.2.1 ∧
      VpInv tcPre scPre skPre tup.1.2.2.2.1 ∧ FsSendMsgOK ℓ Pt tup.1.2.2.2.2.1 ∧ tup.1.2.2.2.2.2.1 = none)
    (retF hwEnv hrWire _ (by simp only [noOpExpr, hhNo, hctxNo, hpNo, hsNo, hmNo, hpairNo, hcNo, Bool.and_self])
      (fun ρ hp hρ => let ⟨f1, f2, f3, f4, f5, f6, f7, _⟩ := hPre ρ hp hρ; ⟨f1, f2, f3, f4, f5, f6, f7⟩)
      (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2)) ?_
  refine bindF (Qa := fun _ yr1 => HR1 yr1.1.2 yr1.2 ∧ ∀ s1, yr1.1.1 = some s1 → VpInv tcPost scPre skPre s1)
    (vSendStep1C_substSrcOK hHk h2Fit hTcFit _ (.snd (.var .zero)) _ _ _ _ _ (wLF hwEnv) rfl rfl rfl rfl rfl rfl
      (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1))
      (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨trivial, trivial, trivial, trivial, trivial, hp1.2.1, hp1.2.2.2.1⟩)) ?_
  refine optF (wLF (wLF hwEnv)) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact retF (wLF (wLF hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hHk.hr12 _ _ hp2.1.2.1, fun _ _ _ h => nomatch h⟩)
  · refine optF (wL1 (wLF (wLF hwEnv))) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · refine SubstSrcOK.pointwise _ fun ρ3 hp3 _ => ?_
      rcases ρ3 with _ | ⟨s1, _ | ⟨⟨step1Res, r1⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
      have hs1Inv : VpInv tcPost scPre skPre s1 := hp3.1.1.2.2 s1 hp3.1.2
      exact SubstSrcOK.ret_fsPure (Γ := mVpT :: .prod (.opt mVpT) hsT :: _ :: Γ)
        (wL1 (wLF (wLF hwEnv))) (rExpr := .snd (.var (.succ .zero))) rfl
        (P₀ := fun ρM => ρM = Env.cons s1 (Env.cons step1Res (Env.cons tup (evalEnvMap envMap ρ))))
        (vSendDefaultRet_sessOK (q := q) (n := n) hOps (Qs1 := fun _ x => x = s1)
          (Qhdr := fun _ (hdr : ℕ × Option Pt) => hdr.1 = s1.2.2.2.2.2.2) (Qh1 := fun _ h => h = step1Res.2)
          .v0 (.pair (vpTcurNat .v0) (vpTcur .v0)) (.snd .v1)
          (fun _ hρEq => by subst hρEq; exact hAux ρ hp3.1.1.1.1)
          (fsNoOp0 .v0 eop (fun _ _ _ => trivial) (fun _ hρEq _ => by subst hρEq; rfl))
          (fsNoOp0 (.pair (vpTcurNat .v0) (vpTcur .v0)) eop (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ hρEq _ => by subst hρEq; rfl))
          (fsNoOp0 (.snd .v1) eop (fun _ _ _ => trivial) (fun _ hρEq _ => by subst hρEq; rfl)))
        (fun _ hρEq _ => by subst hρEq; simp only [evalEnvMap, liftEnv1, liftEnvFst, evalEnvMap_wk1]; rfl)
        (fun _ _ hρEq _ ⟨hh, s2, hdr, ct, hy, hs2Eq, hhdrEq, hctOK⟩ => by
          subst hρEq; subst hs2Eq
          refine ⟨hh.symm ▸ hHk.hr12 _ _ hp3.1.1.2.1, fun s2' hdr' ct' hEq => ?_⟩
          rcases Prod.mk.inj (Option.some.inj (hy.symm.trans hEq)) with ⟨rfl, hRest⟩; rcases Prod.mk.inj hRest with ⟨rfl, rfl⟩
          exact ⟨hs1Inv.mono le_rfl (Nat.le_of_succ_le hHk.sc_step) ((Nat.le_add_right _ _).trans hHk.sk_step), hhdrEq ▸ hs1Inv.1, hctOK⟩)
    · exact vSendAfterFsSend_substSrcOK hHk
        (Γ4 := .sum (.base .ss) .nat :: mVpT :: .prod (.opt mVpT) hsT :: _ :: Γ)
        _ (exprWk1 (exprWk1 (.snd (.var .zero))))
        (wL1 (wL1 (wLF (wLF hwEnv)))) (.succ .zero) _
        (hHk.fsSend_ok _ (exprWk1 (exprWk1 (.snd (.var .zero)))) _ _ _ _ _ _ _ _ (wL1 (wL1 (wLF (wLF hwEnv))))
          rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun ρ4 hp4 => (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp4.1.1.1.1)))))
          (fun ρ4 hp4 _ => by
            rcases ρ4 with _ | ⟨v, _ | ⟨s1, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
            exact ⟨trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial,
              hp4.1.1.2.1, hp4.1.1.1.2.2.1, fun x hx => (hp4.1.1.2.2 s1 hp4.1.2).2.1 x (hp4.2.trans (congrArg some hx)),
              hp4.1.1.1.2.2.2.2.1, hp4.1.1.1.2.2.2.2.2⟩))
        (fun ρ4 hp4 => by
          rcases ρ4 with _ | ⟨v, _ | ⟨s1, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
          sub_unlift; exact hp4.1.1.2.2 s1 hp4.1.2)

private theorem vRecvStep1C_substSrcOK (hHk : HkT) (h2Fit : Fits w 2) (hTcFit : Fits w tcPost)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : Expr (fOps B0) Γ hsT) (ctxE : Expr (fOps B0) Γ (cGsTy mVpT)) (pE : Expr (fOps B0) Γ .bool)
    (sE : Expr (fOps B0) Γ mVpT) (cE : Expr (fOps B0) Γ ckaHdrCtT) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hcNo : noOpExpr cE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w sEnc (cL B0 hE) ρM ∧ exprFitsW w sEnc (cL B0 ctxE) ρM ∧ exprFitsW w sEnc (cL B0 pE) ρM ∧
      exprFitsW w sEnc (cL B0 sE) ρM ∧ exprFitsW w sEnc (cL B0 cE) ρM ∧ HR0 ((cL B0 hE).eval ρM) (rExpr.eval ρ) ∧
      GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre ((cL B0 ctxE).eval ρM) ∧
      VpInv tcPre scPre skPre ((cL B0 sE).eval ρM) ∧
      ((cL B0 cE).eval ρM).1.1 ≤ ((cL B0 sE).eval ρM).2.2.2.2.2.2 + 1) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (vRecvStep1C hk hE ctxE pE sE cE)
      (fun ρ yr => let t0 := ((cL B0 cE).eval (evalEnvMap envMap ρ)).1.1
        HR1 yr.1.2 yr.2 ∧ ∀ s1, yr.1.1 = some (some s1) → VpInv tcPost scPre skPre s1 ∧ t0 ≤ s1.2.2.2.2.2.2) B_sr := by
  have h1Fit : Fits w 1 := fits_mono (by omega) h2Fit
  dsimp only [vRecvStep1C]
  refine SubstSrcOK.le_work (B := 0 + max (max 0 (B_sr + max 0 (max 0 0))) 0) (by omega) ?_
  refine bindF (fun ρ tup =>
      tup.1.2.2.2.2 = (cL B0 cE).eval (evalEnvMap envMap ρ) ∧ HR0 tup.1.1 tup.2 ∧
      GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre tup.1.2.1 ∧
      VpInv tcPre scPre skPre tup.1.2.2.2.1 ∧ tup.1.2.2.2.2.1.1 ≤ tup.1.2.2.2.1.2.2.2.2.2.2 + 1)
    (retF hwEnv hrWire _ (by simp only [noOpExpr, hhNo, hctxNo, hpNo, hsNo, hcNo, Bool.and_self])
      (fun ρ hp hρ => let ⟨f1, f2, f3, f4, f5, _⟩ := hPre ρ hp hρ; ⟨f1, f2, f3, f4, f5⟩)
      (fun ρ hp hρ => ⟨rfl, (hPre ρ hp hρ).2.2.2.2.2⟩)) ?_
  refine iteF (wLF hwEnv) _ rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨tup, _⟩, _⟩
      exact ⟨trivial, trivial, h1Fit, fits_mono ((Nat.add_le_add_right hp1.2.2.2.2.1.1 1).trans hHk.tc_step) hTcFit⟩) ?_ ?_
  · refine optF (wLF hwEnv) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hHk.hr01 _ _ hp1.1.1.2.2.1, fun _ h => nomatch h⟩)
    · exact vRecvStep1AfterSr_substSrcOK hHk
        (Γ2 := .base .t :: _ :: Γ) _ (exprWk1 (.snd (.var .zero))) (wL1 (wLF hwEnv)) (.succ .zero)
        (fun ρ2 => ((cL B0 cE).eval (evalEnvMap envMap (envTl (envTl ρ2)))).1.1) _
        (hHk.startRecv_ok _ (exprWk1 (.snd (.var .zero))) _ _ _ _ _ _ _ (wL1 (wLF hwEnv))
          rfl rfl rfl rfl rfl rfl rfl rfl
          (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1)))
          (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hp2.1.1.2.2.1, hp2.1.1.2.2.2.1⟩))
        (fun ρ2 hp2 => by
          rcases ρ2 with _ | ⟨_, _ | ⟨⟨tup, _⟩, _⟩⟩
          sub_unlift
          exact ⟨congrArg (fun c => c.1.1) hp2.1.1.2.1, hp2.1.1.2.2.2.2.1, of_decide_eq_true hp2.1.2⟩)
  · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨tup, _⟩, _⟩
        obtain ⟨⟨_, hcEq, hHR0, _, hv0, htLe1⟩, htNeB⟩ := hp1
        have ht0Le : tup.2.2.2.2.1.1 ≤ tup.2.2.2.1.2.2.2.2.2.2 := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htLe1 (of_decide_eq_false htNeB))
        refine ⟨hHk.hr01 _ _ hHR0, fun s1 hs1 => ?_⟩; sub_unlift at hs1
        cases Option.some.inj (Option.some.inj hs1)
        exact ⟨hv0.mono (Nat.le_of_succ_le hHk.tc_step) le_rfl le_rfl, by rw [← hcEq]; exact ht0Le⟩)

/-- `SubstSrcOK` for `vRecvC` (`B_sr + B_fr` work). -/
theorem vRecvC_substSrcOK (hHk : HkT) (h2Fit : Fits w 2) (hTcFit : Fits w tcPost)
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : Expr (fOps B0) Γ hsT) (ctxE : Expr (fOps B0) Γ (cGsTy mVpT)) (pE : Expr (fOps B0) Γ .bool)
    (sE : Expr (fOps B0) Γ mVpT) (cE : Expr (fOps B0) Γ ckaHdrCtT) (recE : Expr (fOps B0) Γ (.opt cRecTy))
    {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hcNo : noOpExpr cE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ; let cVal := (cL B0 cE).eval ρM
      exprFitsW w sEnc (cL B0 hE) ρM ∧ exprFitsW w sEnc (cL B0 ctxE) ρM ∧ exprFitsW w sEnc (cL B0 pE) ρM ∧
      exprFitsW w sEnc (cL B0 sE) ρM ∧ exprFitsW w sEnc (cL B0 cE) ρM ∧ exprFitsW w sEnc (cL B0 recE) ρM ∧
      HR0 ((cL B0 hE).eval ρM) (rExpr.eval ρ) ∧
      GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre ((cL B0 ctxE).eval ρM) ∧
      VpInv tcPre scPre skPre ((cL B0 sE).eval ρM) ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧
      LocIn n .dl cVal ∧ (∀ r, (cL B0 recE).eval ρM = some r → FsRecOK ℓ q n Pt r)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (vRecvC hk hE ctxE pE sE cE recE)
      (fun ρ yr => let t0 := ((cL B0 cE).eval (evalEnvMap envMap ρ)).1.1
        HR2 yr.1.2 yr.2 ∧ ∀ s2 t' i' m', yr.1.1 = some (some (s2, t', i', m')) →
          t' = t0 ∧ t' ≤ epCap ∧ t' < 2 ^ 60 ∧ i' ≤ maxAccCap ∧ i' < 2 ^ 192 ∧
          VpInv tcPost scPost skPost s2 ∧ FsRecvMsgOK ℓ n Pt m') (B_sr + B_fr) := by
  have _ := hPt; have h1Fit : Fits w 1 := fits_mono (by omega) h2Fit
  dsimp only [vRecvC]
  refine SubstSrcOK.le_work (B := 0 + max 0 (B_sr + max 0 (max 0 (max 0 (B_fr + max 0 (max 0 0)))))) (by omega) ?_
  refine bindF (Qa := fun ρ tup =>
      tup.1.2.2.2.2.1 = (cL B0 cE).eval (evalEnvMap envMap ρ) ∧ HR0 tup.1.1 tup.2 ∧
      GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre tup.1.2.1 ∧
      VpInv tcPre scPre skPre tup.1.2.2.2.1 ∧
      tup.1.2.2.2.2.1.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ tup.1.2.2.2.2.1.2.1 < 2 ^ 60 ∧ tup.1.2.2.2.2.1.1.1 < 2 ^ 60 ∧
      LocIn n .dl tup.1.2.2.2.2.1 ∧ (∀ r, tup.1.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r))
    (retF hwEnv hrWire _ (by simp only [noOpExpr, hhNo, hctxNo, hpNo, hsNo, hcNo, hrecNo, Bool.and_self])
      (fun ρ hp hρ => let ⟨f1, f2, f3, f4, f5, f6, _⟩ := hPre ρ hp hρ; ⟨f1, f2, f3, f4, f5, f6⟩)
      (fun ρ hp hρ => ⟨rfl, (hPre ρ hp hρ).2.2.2.2.2.2⟩)) ?_
  refine iteF (wLF hwEnv) _ rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨tup, _⟩, _⟩
      exact exprFitsW_orE (exprFitsW_sendsInE h2Fit trivial trivial)
        ⟨⟨trivial, h1Fit, fits_mono ((Nat.add_le_add_right hp1.2.2.2.2.1.1 1).trans hHk.tc_step) hTcFit⟩, trivial⟩) ?_ ?_
  · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hHk.hr02 hp1.1.2.2.1, fun _ _ _ _ h => nomatch h⟩)
  · refine bindF (Qa := fun ρ1 yr1 =>
        let t0 := ((cL B0 (.fst (.snd (.snd (.snd (.snd .v0)))))).eval (evalEnvMap (liftEnvFst envMap) ρ1)).1.1
        HR1 yr1.1.2 yr1.2 ∧ ∀ s1, yr1.1.1 = some (some s1) → VpInv tcPost scPre skPre s1 ∧ t0 ≤ s1.2.2.2.2.2.2)
      (vRecvStep1C_substSrcOK hHk h2Fit hTcFit _ (.snd (.var .zero)) _ _ _ _ _ (wLF hwEnv) rfl rfl rfl rfl rfl rfl
        (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1))
        (fun ρ1 hp1 _ => by
          rcases ρ1 with _ | ⟨⟨tup, _⟩, _⟩
          have hNotLt : ¬ (tup.2.2.2.1.2.2.2.2.2.2 + 1 < tup.2.2.2.2.1.1.1) := by
            have hb := hp1.2; dsimp only [orE, compilePureAuxExpr, Expr.eval] at hb; split_ifs at hb; exact of_decide_eq_false hb
          exact ⟨trivial, trivial, trivial, trivial, trivial, hp1.1.2.2.1, hp1.1.2.2.2.1, hp1.1.2.2.2.2.1, Nat.le_of_not_lt hNotLt⟩)) ?_
    refine optF (wLF (wLF hwEnv)) (.fst .v0) rfl (fun _ _ _ => trivial) ?_ ?_
    · exact retF (wLF (wLF hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hHk.hr12 _ _ hp2.1.2.1, fun _ _ _ _ h => nomatch h⟩)
    · refine optF (wL1 (wLF (wLF hwEnv))) .v0 rfl (fun _ _ _ => trivial) ?_ ?_
      · exact retF (wL1 (wLF (wLF hwEnv))) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; sub_unlift; exact ⟨hHk.hr12 _ _ hp3.1.1.2.1, fun _ _ _ _ h => nomatch h⟩)
      · exact vRecvAfterS1_substSrcOK hHk
          (Γ4 := mVpT :: .opt mVpT :: .prod (.opt (.opt mVpT)) hsT :: _ :: Γ)
          _ (exprWk1 (exprWk1 (.snd (.var .zero)))) (wL1 (wL1 (wLF (wLF hwEnv)))) rfl
          .zero (.succ (.succ .zero)) (.succ (.succ (.succ .zero)))
          (fun ρ4 => ((cL B0 cE).eval (evalEnvMap envMap (envTl (envTl (envTl (envTl ρ4)))))).1.1)
          (fun ρ4 hp4 => (auxVar_fs1 _ _).trans ((auxVar_fs1 _ _).trans
            ((auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp4.1.1.1.1.1)))))
          (fun ρ4 hp4 => by
            rcases ρ4 with _ | ⟨s1, _ | ⟨_, _ | ⟨⟨yr1, _⟩, _ | ⟨⟨tup, _⟩, _⟩⟩⟩⟩
            obtain ⟨hs1Inv, ht0LeS1⟩ := hp4.1.1.2.2 s1 (hp4.1.2.trans (congrArg some hp4.2))
            obtain ⟨hcEq, _, hGs, _, hctLen, hctIdx60, hctEp60, hLocIn, hRec⟩ := hp4.1.1.1.1.2
            sub_unlift at ht0LeS1; sub_unlift
            exact ⟨hp4.1.1.2.1, hGs, hs1Inv, congrArg (fun c => c.1.1) hcEq, ht0LeS1,
              hctLen, hctIdx60, hctEp60, hLocIn, hRec⟩)

private theorem commitEC_substSrcOK {L : ℕ} (hHk : HkT) (hL1Fit : Fits w (L + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u) (rExpr : Expr aFig8Ops Δ rStT)
    (esE : Expr (fOps B0) Γ (esTy mVpT hsT)) (sE : Expr (fOps B0) Γ (cGsTy mVpT))
    (pE : Expr (fOps B0) Γ .bool) (oldE newE : Expr (fOps B0) Γ mVpT) (posE : Expr (fOps B0) Γ posTy) {P : Env Δ → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hsNo : noOpExpr sE = true) (hpNo : noOpExpr pE = true)
    (holdNo : noOpExpr oldE = true) (hnewNo : noOpExpr newE = true) (hposNo : noOpExpr posE = true)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w sEnc (cL B0 esE) ρM ∧ exprFitsW w sEnc (cL B0 sE) ρM ∧ exprFitsW w sEnc (cL B0 pE) ρM ∧
      exprFitsW w sEnc (cL B0 oldE) ρM ∧ exprFitsW w sEnc (cL B0 newE) ρM ∧ exprFitsW w sEnc (cL B0 posE) ρM ∧
      HR2 ((cL B0 esE).eval ρM).2.1 (rExpr.eval ρ) ∧ GsFs n q epCap idxCap maxAccCap used tcPost scPost skPost ((cL B0 sE).eval ρM) ∧
      VpInv tcPost scPost skPost ((cL B0 newE).eval ρM) ∧
      ((cL B0 posE).eval ρM).2.1 ≤ epCap ∧ ((cL B0 posE).eval ρM).2.2 ≤ maxAccCap) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (commitEC hk L esE sE pE oldE newE posE)
      (fun ρ yr => let es0 := (cL B0 esE).eval (evalEnvMap envMap ρ)
        HR2 yr.1.2.2.1 yr.2 ∧ yr.1.2.2.2 = es0.2.2 ∧
        ∃ s_acc, yr.1.1 = some s_acc ∧ s_acc.2.2.1 = ((cL B0 sE).eval (evalEnvMap envMap ρ)).2.2.1 ∧
          GsFs n q epCap idxCap maxAccCap used tcPost scPost skPost s_acc) 0 := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ L) hL1Fit
  have hAccNo : noOpExpr (cAcceptE L sE pE newE posE) = true :=
    noOpExpr_of_exprOps_false _ (exprOps_false_cAcceptE L (exprOps_false_of_noOpExpr sE hsNo)
      (exprOps_false_of_noOpExpr pE hpNo) (exprOps_false_of_noOpExpr newE hnewNo) (exprOps_false_of_noOpExpr posE hposNo))
  dsimp only [commitEC]; rw [hHk.commit_eq]
  refine SubstSrcOK.le_work (B := 0 + (0 + max 0 0)) (by omega) ?_
  refine bindF (Qa := fun ρ tup =>
      let ρM := evalEnvMap envMap ρ
      tup.1.1 = (cL B0 esE).eval ρM ∧ tup.1.2.1.2.2.1 = ((cL B0 sE).eval ρM).2.2.1 ∧ HR2 tup.1.1.2.1 tup.2 ∧
      GsFs n q epCap idxCap maxAccCap used tcPost scPost skPost tup.1.2.1 ∧ VpInv tcPost scPost skPost tup.1.2.2.2.2)
    (retF hwEnv hrWire _ (by dsimp only [fsMultiVpTy] at hAccNo ⊢; simp only [noOpExpr, hesNo, hpNo, holdNo, hnewNo, Bool.true_and, Bool.and_true]; exact hAccNo)
      (fun ρ hp hρ => let ⟨f1, f2, f3, f4, f5, f6, _⟩ := hPre ρ hp hρ; ⟨f1, exprFitsW_cAcceptE _ L hLFit hL1Fit sE pE newE posE _ f2 f3 f5 f6, f3, f4, f5⟩)
      (fun ρ hp hρ => let ⟨_, _, _, _, _, _, hHR2, hGs, hNew, hpEp, hpIdx⟩ := hPre ρ hp hρ
        ⟨rfl, rfl, hHR2, gsOK_cAcceptE _ L sE pE newE posE _ hGs hNew hpEp hpIdx, hNew⟩)) ?_
  refine bindF (Qa := fun ρ1 yr1 => yr1.1 = (some (envHd ρ1).1.2.2.2.2, (envHd ρ1).1.1.2.1) ∧ yr1.2 = (envHd ρ1).2)
    (retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ1 _ _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨rfl, rfl⟩)) ?_
  refine optF (wLF (wLF hwEnv)) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact SubstSrcOK.of_false _ fun ρ2 hp2 => by
      rcases ρ2 with _ | ⟨⟨yr1, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩
      have h1 := hp2.1.2.1; dsimp only [envHd_cons, envTl_cons] at h1
      have h2 : yr1.1 = none := hp2.2; rw [congrArg Prod.fst h1] at h2; cases h2
  · exact retF (wL1 (wLF (wLF hwEnv))) rfl _ rfl
      (fun _ _ _ => by
        dsimp [fsMultiVpTy, compilePureAuxExpr, Expr.v0, Expr.v1, Expr.v2, mapVarAux, cGsSetStP, cGsMk, cGsSt, cGsB, cGsWin,
          cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, esMk, esG, esAbort, exprFitsW]
        exact ⟨⟨⟨trivial, trivial, trivial⟩, exprFitsW_pSet trivial trivial trivial, by repeat constructor⟩, by repeat constructor⟩)
      (fun ρ3 hp3 _ => by
        rcases ρ3 with _ | ⟨new', _ | ⟨⟨yr1, r1⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
        obtain ⟨⟨⟨_, hesEq, hsWinEq, hHR2, hGs1, hNewInv⟩, hyr1Eq, hr1Eq⟩, hSome⟩ := hp3
        dsimp only [envHd_cons, envTl_cons] at hesEq hsWinEq hHR2 hGs1 hNewInv hyr1Eq hr1Eq hSome
        cases Option.some.inj (hSome.symm.trans (congrArg Prod.fst hyr1Eq))
        have hyr1_2 : yr1.2 = tup.1.2.1 := congrArg Prod.snd hyr1Eq
        have hGsSt := hGs1.setStP tup.2.2.1 tup.2.2.2.2 hNewInv
        sub_unlift
        dsimp [compilePureAuxExpr, exprWk1, Expr.renameM, Expr.v0, Expr.v1, Expr.v2, mapVarAux, cGsSetStP, cGsMk, pSet, cGsSt,
          cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, esMk, esG, esAbort, Expr.eval, Env.get, envHd, envTl]
        exact ⟨hyr1_2.symm ▸ (hr1Eq ▸ hHR2), congrArg (fun x => x.2.2) hesEq, _, rfl, hsWinEq, hGsSt⟩)

/-- `SubstSrcOK` for `transmitEC` (`B_ss + max 65000 B_fs` work, `idxCap → idxCap + 1`,
`used → used + 2`, `Fig8DFROutBound` arm 0). -/
theorem transmitEC_substSrcOK {L Δ qep pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hHk : HkT) (π : Policy) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (h2Fit : Fits w 2) (hLFit : Fits w L) (hQepFit : Fits w qep) (hEp1Fit : Fits w (epCap + 1))
    (hEpDFit : Fits w (epCap + Δ)) (hIdx1Fit : Fits w (idxCap + 1)) (hU2Fit : Fits w (used + 2))
    (hPiStarFit : Fits w π.tStar) (hPiTLFit : ∀ x, π.tL = some x → Fits w x)
    (hQepCap : qep ≤ epCap) (hEpLt60 : epCap < 2 ^ 60) (hIdxMa : idxCap + 1 ≤ maxAccCap)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δctx u) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (fOps B0) Γ (esTy mVpT hsT)) (argE : Expr (fOps B0) Γ (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))))
    {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w sEnc (cL B0 esE) ρM ∧ exprFitsW w sEnc (cL B0 argE) ρM ∧
      HR0 ((cL B0 esE).eval ρM).2.1 (rExpr.eval ρ) ∧ GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre ((cL B0 esE).eval ρM).1 ∧
      FsSendMsgOK ℓ Pt ((cL B0 argE).eval ρM).2.1) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (transmitEC hk L Δ qep π esE argE)
      (fun _ yr => HR2 yr.1.2.2.1 yr.2 ∧ GsFs n q epCap (idxCap + 1) maxAccCap (used + 2) tcPost scPost skPost yr.1.2.1 ∧
        DFROut n q (.inl yr.1.1)) (B_ss + max 65000 B_fs) := by
  have h1Fit : Fits w 1 := fits_mono (by omega) h2Fit
  have hTcFit : Fits w tcPost := fits_mono (hHk.tc_le_ep.trans (Nat.le_succ _)) hEp1Fit
  have hU1Fit : Fits w (used + 1) := fits_mono (Nat.succ_le_succ (Nat.le_succ _)) hU2Fit
  have hGsIdle : ∀ s, GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre s →
      GsFs n q epCap (idxCap + 1) maxAccCap (used + 2) tcPost scPost skPost s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ hv => hHk.vpMono hv)
  dsimp only [transmitEC]
  refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 (max 0 ((B_ss + max 65000 B_fs) + max 0 0)))) (by omega) ?_
  refine bindF (Qa := fun _ tup =>
      HR0 tup.1.1.2.1 tup.2 ∧ GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre tup.1.1.1 ∧ FsSendMsgOK ℓ Pt tup.1.2.2.1)
    (retF hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩) (fun ρ hp hρ => (hPre ρ hp hρ).2.2)) ?_
  refine iteF (wLF hwEnv) _ rfl (fun _ _ _ => exprFitsW_orE trivial trivial) ?_ ?_
  · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hHk.hr02 hp1.1.2.1, hGsIdle _ hp1.1.2.2.1, fig8DFROutBound_inl_none w n q⟩)
  · refine optF (wLF hwEnv) _ (noOpExpr_of_exprOps_false _ (exprOps_false_cEpMgmtE Δ qep eop eop eop))
      (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact exprFitsW_cEpMgmtE _ Δ qep _ _ _ _ trivial trivial (exprFitsW_isSomeE trivial) hp1.1.2.2.1 h2Fit hQepFit hEp1Fit hEpDFit hU1Fit) ?_ ?_
    · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hHk.hr02 hp1.1.1.2.1, hGsIdle _ hp1.1.1.2.2.1, fig8DFROutBound_inl_none w n q⟩)
    · refine iteF (wL1 (wLF hwEnv)) _ (noOpExpr_of_exprOps_false _ (exprOps_false_leakDoomE L π eop eop))
        (fun _ _ _ => exprFitsW_leakDoomE _ L π _ _ _ hLFit hPiStarFit hPiTLFit trivial trivial) ?_ ?_
      · exact retF (wL1 (wLF hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩)
          (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hHk.hr02 hp2.1.1.1.2.1, hGsIdle _ hp2.1.1.1.2.2.1, fig8DFROutBound_inl_none w n q⟩)
      · refine bindF _ (vSendC_substSrcOK hOps hHk h2Fit hTcFit _ (exprWk1 (.snd (.var .zero))) _ _ _ _ _ _ _
            (wL1 (wLF hwEnv)) rfl rfl rfl rfl (by simp [pGet, cGsSt, noOpExpr, Expr.v0, Expr.v1]) rfl rfl rfl
            (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1.1)))
            (fun ρ2 hp2 _ => by
              rcases ρ2 with _ | ⟨s1, _ | ⟨⟨tup, _⟩, _⟩⟩
              have hs1Spec := gsOK_cEpMgmtE (fsPL B0) Δ qep hQepCap _ _ _ _ hp2.1.1.1.2.2.1 s1 hp2.1.2
              exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial, trivial,
                hp2.1.1.1.2.1, hs1Spec.1, hs1Spec.1.vpP tup.2.1, hp2.1.1.1.2.2.2, rfl⟩)) ?_
        refine optF (wLF (wL1 (wLF hwEnv))) _ rfl (fun _ _ _ => trivial) ?_ ?_
        · exact retF (wLF (wL1 (wLF hwEnv))) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
            (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; sub_unlift
              exact ⟨hp3.1.2.1, hGsIdle _ hp3.1.1.1.1.1.2.2.1, fig8DFROutBound_inl_none w n q⟩)
        · exact retF (wL1 (wLF (wL1 (wLF hwEnv)))) rfl _
            (by simp only [noOpExpr, esMk, esAbort, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Bool.and_true, Bool.true_and]
                exact noOpExpr_of_exprOps_false _ (exprOps_false_cRecordE L Δ eop eop eop eop eop))
            (fun ρ4 hp4 _ => by
              rcases ρ4 with _ | ⟨⟨_, _, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨s1, _ | ⟨⟨tup, _⟩, _⟩⟩⟩⟩
              have hs1OK := (gsOK_cEpMgmtE (fsPL B0) Δ qep hQepCap _ _ _ _ hp4.1.1.1.1.1.2.2.1 s1 hp4.1.1.1.2).1
              sub_unlift
              exact ⟨trivial, exprFitsW_cRecordE _ L Δ _ _ _ _ _ _ trivial trivial trivial
                ⟨⟨trivial, exprFitsW_pGet trivial trivial, ⟨exprFitsW_pGet trivial trivial, h1Fit,
                  fits_mono (Nat.succ_le_succ (hs1OK.idxP tup.2.1)) hIdx1Fit⟩⟩, trivial, trivial⟩
                trivial hs1OK hEpDFit hU2Fit, trivial, trivial⟩)
            (fun ρ4 hp4 _ => by
              rcases ρ4 with _ | ⟨⟨st', ⟨ep0, t?⟩, ct⟩, _ | ⟨⟨_, _⟩, _ | ⟨s1, _ | ⟨⟨tup, _⟩, _⟩⟩⟩⟩
              have hs1OK := (gsOK_cEpMgmtE (fsPL B0) Δ qep hQepCap _ _ _ _ hp4.1.1.1.1.1.2.2.1 s1 hp4.1.1.1.2).1
              obtain ⟨hst'Inv, hhdrLe, hctOK⟩ := hp4.1.2.2 st' (ep0, t?) ct hp4.2
              have hIdx1 : (if tup.2.1 then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) + 1 ≤ idxCap + 1 := Nat.succ_le_succ (hs1OK.idxP tup.2.1)
              sub_unlift
              refine ⟨hp4.1.2.1, ?_, fig8DFROutBound_arm0_of_fsSendCtOK (Pt := Pt) t? hℓ (lt_of_le_of_lt (hhdrLe.trans hHk.tc_le_ep) hEpLt60) hPt hctOK⟩
              dsimp only [esMk, compilePureAuxExpr, Expr.eval]
              exact gsOK_cRecordE (fsPL B0) L Δ _ _ _ _ _ _ hs1OK (fun _ hv => hHk.vpMono hv) (Nat.le_succ _)
                hst'Inv ⟨hp4.1.1.1.1.1.2.2.2, hctOK⟩ (hs1OK.epP tup.2.1) hIdx1 (hIdx1.trans hIdxMa))

/-- `SubstSrcOK` for `deliverEC` (`used * 375000000 + (B_sr + B_fr) + (400 * ℓ + 12000000)` work,
**`0 * n` wire slope!**). -/
theorem deliverEC_substSrcOK {L maxSkip : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512) (hOps : FsDecOps n B0)
    (cfg : ConfigEC (fOps B0)) (hHk : HkT) (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hSkipFit : Fits w (maxAccCap + maxSkip + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δctx u) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (fOps B0) Γ (esTy mVpT hsT)) (argE : Expr (fOps B0) Γ (.prod .bool ckaHdrCtT)) {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ; let cVal := ((cL B0 argE).eval ρM).2
      exprFitsW w sEnc (cL B0 esE) ρM ∧ exprFitsW w sEnc (cL B0 argE) ρM ∧ HR0 ((cL B0 esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre ((cL B0 esE).eval ρM).1 ∧
      cVal.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ cVal.2.1 < 2 ^ 60 ∧ cVal.1.1 < 2 ^ 60 ∧ LocIn n .dl cVal) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (deliverEC hk L maxSkip cfg esE argE)
      (fun _ yr => HR2 yr.1.2.2.1 yr.2 ∧ GsFs n q epCap idxCap maxAccCap used tcPost scPost skPost yr.1.2.1 ∧
        DFROut n q (.inr (.inl yr.1.1)))
      (used * 375000000 + (B_sr + B_fr) + (400 * ℓ + 12000000)) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hTcFit : Fits w tcPost := fits_mono hHk.tc_le_ep hEpFit
  dsimp only [deliverEC]
  refine SubstSrcOK.le_work (B := 0 + max 0 ((used * 375000000) + max 0 ((B_sr + B_fr) + max 0 (max 0 (0 + max 0 (400 * ℓ + 12000000)))))) (by omega) ?_
  refine bindF (Qa := fun _ tup => HR0 tup.1.1.2.1 tup.2 ∧ GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre tup.1.1.1 ∧
      tup.1.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ tup.1.2.2.2.1 < 2 ^ 60 ∧ tup.1.2.2.1.1 < 2 ^ 60 ∧ LocIn n .dl tup.1.2.2)
    (retF hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩) (fun ρ hp hρ => (hPre ρ hp hρ).2.2)) ?_
  refine iteF (wLF hwEnv) _ rfl (fun _ _ _ => exprFitsW_orE trivial trivial) ?_ ?_
  · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hHk.hr02 hp1.1.2.1, hHk.gsPost hp1.1.2.2.1, fig8DFROutBound_inr_inl_none w n q⟩)
  · refine caseOpt_cInTransit_fs hw64 hℓ hLFit hOps (wLF hwEnv) rfl (.snd (.snd .v0)) rfl
      (fun _ => by dsimp only [compilePureAuxExpr, exprFitsW, Expr.v0])
      (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1))
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; sub_unlift; exact hp1.1.2.2.1)
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; sub_unlift; exact hp1.1.2.2.2.1)
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; sub_unlift; exact ⟨hHk.hr02 hp1.1.2.1, hHk.gsPost hp1.1.2.2.1, fig8DFROutBound_inr_inl_none w n q⟩) ?_
    refine bindF _ (vRecvC_substSrcOK hHk h2Fit hTcFit hPt _ (exprWk1 (.snd (.var .zero)))
        _ _ _ _ _ _ (wL1 (wLF hwEnv)) rfl rfl rfl rfl rfl rfl rfl
        (fun ρ2 hp2 => (auxVar_fs1 _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1.1)))
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨r1, _ | ⟨⟨tup, _⟩, _⟩⟩
          obtain ⟨hHR0, hGs0, hctLen, hctIdx60, hctEp60, hLocIn⟩ := hp2.1.1.2
          exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial,
            hHR0, hGs0, hGs0.vpP tup.2.1, hctLen, hctIdx60, hctEp60, hLocIn, fun r hr => by cases Option.some.inj hr; exact hp2.2.2.2⟩)) ?_
    refine optF (wLF (wL1 (wLF hwEnv))) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact retF (wLF (wL1 (wLF hwEnv))) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
        (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; sub_unlift; exact ⟨hp3.1.2.1, hHk.gsPost hp3.1.1.1.1.2.2.1, fig8DFROutBound_inr_inl_none w n q⟩)
    · refine optF (wL1 (wLF (wL1 (wLF hwEnv)))) _ rfl (fun _ _ _ => trivial) ?_ ?_
      · exact retF (wL1 (wLF (wL1 (wLF hwEnv)))) rfl _
          (by simp only [noOpExpr, esMk, esG, esAbort, Expr.v1, Expr.v2, Expr.v3, Bool.and_true, Bool.true_and, Bool.and_eq_true]
              exact ⟨noOpExpr_of_exprOps_false _ (exprOps_false_cMustBeCorrectE L maxSkip eop eop eop), noOpExpr_of_exprOps_false _ (exprOps_false_cGsSetWin eop eop)⟩)
          (fun ρ4 hp4 _ => by
            rcases ρ4 with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; sub_unlift
            exact ⟨trivial, ⟨⟨trivial, exprFitsW_cMustBeCorrectE _ L maxSkip _ _ _ _ hSkipFit hp4.1.1.1.1.1.2.2.1 trivial trivial trivial⟩,
              ite_of_both (exprFitsW_cGsSetWin _ trivial trivial) trivial⟩, trivial, trivial⟩)
          (fun ρ4 hp4 _ => by
            rcases ρ4 with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; sub_unlift
            exact ⟨hp4.1.1.2.1, gsOK_ite_setWin _ (esG (.fst .v3)) _ (hHk.gsPost hp4.1.1.1.1.1.2.2.1), fig8DFROutBound_arm1_rejected w n q⟩)
      · refine bindF (Qa := fun _ yr2 => HR2 yr2.1.2.2.1 yr2.2 ∧
            ∃ s_acc, yr2.1.1 = some s_acc ∧ GsFs n q epCap idxCap maxAccCap used tcPost scPost skPost s_acc)
          ((commitEC_substSrcOK hHk hL1Fit
            (Γ := mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: cRecTy ::
              .prod (esTy mVpT hsT) (.prod .bool ckaHdrCtT) :: Γ)
            _ (exprWk1 (exprWk1 (.snd (.var .zero)))) _ _ _ _ _ _ (wL1 (wL1 (wLF (wL1 (wLF hwEnv))))) rfl rfl rfl rfl rfl rfl rfl
            (fun ρ5 hp5 _ => by
              rcases ρ5 with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨_, _ | ⟨⟨yr1, _⟩, _ | ⟨r1, _ | ⟨⟨tup, _⟩, _⟩⟩⟩⟩⟩
              obtain ⟨_, _, _, _, _, hst'Inv, _⟩ := hp5.1.1.2.2 st' t' i' m' (hp5.1.2.trans (congrArg some hp5.2))
              dsimp only; sub_unlift
              exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial,
                hp5.1.1.2.1, hHk.gsPost hp5.1.1.1.1.1.2.2.1, hst'Inv, hp5.1.1.1.2.1, hp5.1.1.1.2.2.1⟩)).conseq
            (fun _ h => h) (fun _ _ _ ⟨hHR, _, s_acc, hsEq, _, hsOK⟩ => ⟨hHR, s_acc, hsEq, hsOK⟩) le_rfl) ?_
        refine optF (wLF (wL1 (wL1 (wLF (wL1 (wLF hwEnv)))))) _ rfl (fun _ _ _ => trivial) ?_ ?_
        · exact SubstSrcOK.of_false _ fun ρ6 hp6 => by
            rcases ρ6 with _ | ⟨⟨yr2, _⟩, _⟩; obtain ⟨_, _, hsEq, _⟩ := hp6.1.2
            dsimp only [envHd_cons] at hsEq
            have hNone : yr2.1 = none := hp6.2; rw [hsEq] at hNone; cases hNone
        · refine SubstSrcOK.pointwise _ fun ρ7 hp7 _ => ?_
          rcases ρ7 with _ | ⟨s_acc0, _ | ⟨⟨yr2, r2⟩, _ | ⟨⟨st', t', i', m'⟩, _ | ⟨optIn, _ | ⟨⟨yr1, _⟩, _ | ⟨r1, _ | ⟨⟨tup, _⟩, ρ⟩⟩⟩⟩⟩⟩⟩
          obtain ⟨hHR2, s_acc1, hsEq1, hsOK1⟩ := hp7.1.2
          have hp7_2 : yr2.1 = some s_acc0 := by have h := hp7.2; sub_unlift at h; exact h
          cases Option.some.inj (hp7_2.symm.trans hsEq1)
          obtain ⟨_, _, ht60, _, hi192, _, hm'OK⟩ := hp7.1.1.1.1.2.2 st' t' i' m' (hp7.1.1.1.2.trans (congrArg some hp7.1.1.2))
          exact SubstSrcOK.ret_fsPure (Γ := cGsTy mVpT :: .prod (.opt (cGsTy mVpT)) (esTy mVpT hsT) :: mRecvInT ::
              .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: cRecTy :: .prod (esTy mVpT hsT) (.prod .bool ckaHdrCtT) :: Γ)
            (wL1 (wLF (wL1 (wL1 (wLF (wL1 (wLF hwEnv))))))) rfl (P₀ := fun ρM => ρM = Env.cons s_acc0 (Env.cons yr2 (Env.cons (st', t', i', m')
              (Env.cons optIn (Env.cons yr1 (Env.cons r1 (Env.cons tup (evalEnvMap envMap ρ))))))))
            (deliverAcceptRet_fs_sessOK (q := q) (epCap := epCap) (idxCap := idxCap) (used := used) hw64 hOps
              cfg.deliverWin hLFit hSkipFit (VpPre := VpInv tcPre scPre skPre) (VpPost := VpInv tcPost scPost skPost)
              (HsOK := fun h => HR2 h r2) (esG (.fst .v6)) (.fst (.snd .v6)) .v5 (.fst (.snd .v2))
              (.fst (.snd (.snd .v2))) (.snd (.snd (.snd .v2))) .v0 (.snd .v1)
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
              (fun _ hρEq => by subst hρEq; exact ⟨hp7.1.1.1.1.1.1.1.2.2.1, hsOK1, hHR2, ht60, hi192, hm'OK, hp7.1.1.1.1.1.2.2.2.1⟩))
            (fun _ hEq _ => by subst hEq; sub_unlift) (fun _ _ hEq _ ⟨hGsF, hHRF, hOutF⟩ => by subst hEq; exact ⟨hHRF, hGsF, hOutF⟩)

private theorem injOrDfAfterRecv_substSrcOK {L : ℕ} {argT : Ty (prngSigAt ℓ Pt)}
    (cfg : ConfigEC (fOps B0))
    (hInjNo : ∀ {Γ'} (e : Expr (fOps B0) Γ' .nat), noOpExpr e = true → noOpExpr (cfg.injectFullE e) = true)
    (hInjFit : ∀ {Γ'} (e : Expr (fOps B0) Γ' .nat) (ρM : Env (mCtx Γ')), exprFitsW w sEnc (cP B0 e) ρM → exprFitsW w sEnc (cP B0 (cfg.injectFullE e)) ρM)
    (hHk : HkT) (hL1Fit : Fits w (L + 1)) {Γ_in : List (Ty (prngSigAt ℓ Pt))} {Δ_in : List (Ty sSig)}
    (tupV : Var Γ_in (.prod (esTy mVpT hsT) (.prod .bool argT)))
    {envMap_in : ∀ ⦃u⦄, Var (mCtx Γ_in) u → Expr aFig8Ops Δ_in u} {rExpr_in : Expr aFig8Ops Δ_in rStT} {P_in : Env Δ_in → Prop}
    {cRecv : Comp (fOps B0) (fsMultiIfAt ℓ Pt) Γ_in (.prod (.opt (.opt mRecvInT)) hsT)}
    (hcRecv : FSOK stage la sIdx qep' qR B0 envMap_in rExpr_in P_in cRecv
      (fun _ yr1 => HR2 yr1.1.2 yr1.2 ∧ ∀ s2 t' i' m', yr1.1.1 = some (some (s2, t', i', m')) →
        t' ≤ epCap ∧ t' < 2 ^ 60 ∧ i' ≤ maxAccCap ∧ i' < 2 ^ 192 ∧ VpInv tcPost scPost skPost s2 ∧ FsRecvMsgOK ℓ n Pt m') (B_sr + B_fr))
    (hwEnv_in : ∀ ⦃u⦄ v, isWireOnly (envMap_in (u := u) v) = true)
    (guardE trivE : Expr (fOps B0) (mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: Γ_in) .bool)
    (hGuardNo : noOpExpr guardE = true) (hGuardFit : ∀ ρM, exprFitsW w sEnc (cL B0 guardE) ρM)
    (hTrivNo : noOpExpr trivE = true)
    (hTrivFit : ∀ ρM, GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre (ρM.get (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.succ (.succ (.succ tupV))))).1.1 →
      exprFitsW w sEnc (cL B0 trivE) ρM)
    (hGs_in : ∀ ρ, P_in ρ → GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre ((evalEnvMap envMap_in ρ).get (mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) tupV)).1.1) :
    let vT1 : Expr (fOps B0) (_ :: Γ_in) _ := .var (.succ tupV)
    let vT2 : Expr (fOps B0) (_ :: _ :: Γ_in) _ := .var (.succ (.succ tupV))
    let vT3 : Expr (fOps B0) (mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: Γ_in) _ := .var (.succ (.succ (.succ tupV)))
    FSOK stage la sIdx qep' qR B0 envMap_in rExpr_in P_in
      (.bind cRecv (.caseOpt (.fst .v0) (.ret (.pair .none (esMk (esG (.fst vT1)) (.snd .v0) (.bool true))))
        (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (esSetH (.fst vT2) (.snd .v1))))
          (.ite guardE (.ret (.pair (.some (.inl .unit)) (esSetH (.fst vT3) (.snd .v2))))
            (.ite trivE (.bind (commitEC hk L (esSetH (.fst vT3) (.snd .v2)) (esG (.fst vT3)) (.fst (.snd vT3))
                (pGet (cGsSt (esG (.fst vT3))) (.fst (.snd vT3))) (.fst .v0) (.pair (otherE (.fst (.snd vT3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
                (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair
                  (.some (.inr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2)))))))) (esSetG (.snd .v1) .v0)))))
              (.ret (.pair (.some (.inl .unit)) (esSetG (esSetH (.fst vT3) (.snd .v2)) (.ite (cfg.injectFullE (.fst (.snd .v0))) (cGsSetWin (esG (.fst vT3)) (.bool true)) (esG (.fst vT3)))))))))))
      (fun _ yr => HR2 yr.1.2.2.1 yr.2 ∧ GsFs n q epCap idxCap maxAccCap used tcPost scPost skPost yr.1.2.1 ∧ DFROut n q (.inr (.inl yr.1.1)))
      ((B_sr + B_fr) + max 0 (max 0 (max 0 (max (0 + max 0 0) 0)))) := by
  intro vT1 vT2 vT3
  refine bindF _ hcRecv ?_
  refine optF (wLF hwEnv_in) _ rfl (fun _ _ _ => trivial) ?_ ?_
  · exact retF (wLF hwEnv_in) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun ρ1' hp1' _ => by rcases ρ1' with _ | ⟨⟨_, _⟩, ρ1⟩; sub_unlift; exact ⟨hp1'.1.2.1, hHk.gsPost (hGs_in ρ1 hp1'.1.1), fig8DFROutBound_inr_inl_none w n q⟩)
  · refine optF (wL1 (wLF hwEnv_in)) _ rfl (fun _ _ _ => trivial) ?_ ?_
    · exact retF (wL1 (wLF hwEnv_in)) rfl _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩)
        (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, ρ1⟩⟩; sub_unlift; exact ⟨hp2.1.1.2.1, hHk.gsPost (hGs_in ρ1 hp2.1.1.1), fig8DFROutBound_arm1_rejected w n q⟩)
    · refine iteF (wL1 (wL1 (wLF hwEnv_in))) _ hGuardNo (fun _ _ _ => hGuardFit _) ?_ ?_
      · exact retF (wL1 (wL1 (wLF hwEnv_in))) rfl _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩)
          (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ1⟩⟩⟩; sub_unlift; exact ⟨hp3.1.1.1.2.1, hHk.gsPost (hGs_in ρ1 hp3.1.1.1.1), fig8DFROutBound_arm1_rejected w n q⟩)
      · refine iteF (wL1 (wL1 (wLF hwEnv_in))) _ hTrivNo
          (fun ρ3 hp3 _ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ1⟩⟩⟩; sub_unlift; exact hTrivFit _ (hGs_in ρ1 hp3.1.1.1.1)) ?_ ?_
        · refine bindF (Qa := fun _ yr2 => HR2 yr2.1.2.2.1 yr2.2 ∧
              ∃ s_acc, yr2.1.1 = some s_acc ∧ GsFs n q epCap idxCap maxAccCap used tcPost scPost skPost s_acc)
            ((commitEC_substSrcOK hHk hL1Fit
              (Γ := mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: Γ_in)
              _ (exprWk1 (exprWk1 (.snd (.var .zero)))) _ _ _ _ _ _ (wL1 (wL1 (wLF hwEnv_in))) rfl rfl rfl rfl rfl rfl rfl
              (fun ρ3 hp3 _ => by
                rcases ρ3 with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨_, _ | ⟨⟨yr1, _⟩, ρ1⟩⟩⟩
                obtain ⟨htEp, _, hiMa, _, hst'Inv, _⟩ := hp3.1.1.1.1.2.2 st' t' i' m' (hp3.1.1.1.2.trans (congrArg some hp3.1.1.2))
                dsimp only; sub_unlift
                exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, ⟨exprFitsW_otherE trivial, trivial, trivial⟩,
                  hp3.1.1.1.1.2.1, hHk.gsPost (hGs_in ρ1 hp3.1.1.1.1.1), hst'Inv, htEp, hiMa⟩)).conseq
              (fun _ h => h) (fun _ _ _ ⟨hHR, _, s_acc, hsEq, _, hsOK⟩ => ⟨hHR, s_acc, hsEq, hsOK⟩) le_rfl) ?_
          refine optF (wLF (wL1 (wL1 (wLF hwEnv_in)))) _ rfl (fun _ _ _ => trivial) ?_ ?_
          · exact SubstSrcOK.of_false _ fun ρ4 hp4 => by
              rcases ρ4 with _ | ⟨⟨yr2, _⟩, _⟩; obtain ⟨_, _, hsEq, _⟩ := hp4.1.2
              dsimp only [envHd_cons] at hsEq
              have hNone : yr2.1 = none := hp4.2; rw [hsEq] at hNone; cases hNone
          · exact retF (wL1 (wLF (wL1 (wL1 (wLF hwEnv_in))))) rfl _ rfl
              (fun _ _ _ => ⟨⟨trivial, trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩⟩)
              (fun ρ5 hp5 _ => by
                rcases ρ5 with _ | ⟨s_acc0, _ | ⟨⟨yr2, _⟩, _ | ⟨⟨st', t', i', m'⟩, _ | ⟨_, _ | ⟨⟨yr1, _⟩, _⟩⟩⟩⟩⟩
                obtain ⟨hHR2, s_acc1, hsEq1, hsOK1⟩ := hp5.1.2
                have hp5_2 : yr2.1 = some s_acc0 := by have h := hp5.2; sub_unlift at h; exact h
                cases Option.some.inj (hp5_2.symm.trans hsEq1)
                obtain ⟨_, ht60, _, hi192, _, hm'OK⟩ := hp5.1.1.1.1.1.1.2.2 st' t' i' m' (hp5.1.1.1.1.1.2.trans (congrArg some hp5.1.1.1.1.2))
                sub_unlift
                dsimp only [esSetG, esMk, esH, esAbort, compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get]
                exact ⟨hHR2, hsOK1, fig8DFROutBound_arm1_of_fsRecvMsgOK (msg? := some m') ht60 hi192 (fun _ hm => Option.some.inj hm ▸ hm'OK)⟩)
        · exact retF (wL1 (wL1 (wLF hwEnv_in))) rfl _
            (by have hFullNo := hInjNo (Γ' := mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: Γ_in) (.fst (.snd (.var .zero))) rfl
                simp only [esSetG, esSetH, esMk, esG, esH, esAbort, noOpExpr, Expr.v0, Expr.v2, vT3, hFullNo, Bool.and_true, Bool.true_and]
                exact noOpExpr_of_exprOps_false _ (exprOps_false_cGsSetWin eop eop))
            (fun _ _ _ => ⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩,
              ⟨by rw [compilePureAuxExpr_fsLite_eq_fsPure]; exact hInjFit _ _ trivial, ite_of_both (exprFitsW_cGsSetWin _ trivial trivial) trivial⟩⟩, trivial, trivial, trivial⟩⟩)
            (fun ρ3 hp3 _ => by
              rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ1⟩⟩⟩; sub_unlift
              exact ⟨hp3.1.1.1.1.2.1, gsOK_ite_setWin _ (esG (.fst vT3)) _ (hHk.gsPost (hGs_in ρ1 hp3.1.1.1.1.1)), fig8DFROutBound_arm1_rejected w n q⟩)

/-- Unified `SubstSrcOK` for `injectECGen b1` (`b1 = false → injectEC`, `b1 = true → injectECB1`). -/
private theorem injectEC_unified_substSrcOK {L Δ qep tStar : ℕ} (b1 : Bool)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsDecOps n B0) (cfg : ConfigEC (fOps B0))
    (hInjNo : InjNoCfg cfg) (hInjFit : InjFitCfg cfg)
    (hHk : HkT) (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEpBFit : Fits w (epCap + if b1 then 2 else Δ)) (htStarFit : b1 = true → Fits w tStar)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : EMap Γ Δctx) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (fOps B0) Γ (esTy mVpT hsT)) (argE : Expr (fOps B0) Γ (.prod .bool ckaHdrCtT))
    {P : Env Δctx → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → InjPre envMap rExpr esE argE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (injectECGen b1 hk L Δ qep tStar cfg esE argE)
      Arm1Out (used * 375000000 + (B_sr + B_fr)) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hTcFit : Fits w tcPost := fits_mono (hHk.tc_le_ep.trans (Nat.le_add_right _ _)) hEpBFit
  let Δ' : ℕ := if b1 then 2 else Δ
  let trivE : Expr (fOps B0) (mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT ::
      .prod (esTy mVpT hsT) (.prod .bool ckaHdrCtT) :: Γ) .bool :=
    let posE := Expr.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))
    if b1 then cTrivialB1E L tStar (esG (.fst .v3)) posE else cTrivialE L Δ (esG (.fst .v3)) posE
  have hEqComp : injectECGen b1 hk L Δ qep tStar cfg esE argE =
      .bind (.ret (.pair esE argE)) (.ite (orE (esAbort (.fst .v0)) (orE (cGsWin (esG (.fst .v0)))
          (orE (isSomeE (cInTransitE L (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
            (.not (cSafeInjE Δ' (esG (.fst .v0)))))))
        (.ret (.pair .none (.fst .v0)))
        (.bind (vRecvC hk (esH (.fst .v0)) (esG (.fst .v0)) (.fst (.snd .v0))
            (pGet (cGsSt (esG (.fst .v0))) (.fst (.snd .v0))) (.snd (.snd .v0)) .none)
          (.caseOpt (.fst .v0) (.ret (.pair .none (esMk (esG (.fst .v1)) (.snd .v0) (.bool true))))
            (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v2) (.snd .v1))))
              (.ite (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
                (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v3) (.snd .v2))))
                (.ite trivE (.bind (commitEC hk L (esSetH (.fst .v3) (.snd .v2)) (esG (.fst .v3))
                    (.fst (.snd .v3)) (pGet (cGsSt (esG (.fst .v3))) (.fst (.snd .v3))) (.fst .v0)
                    (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
                    (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair (.some (.inr
                      (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
                        (.some (.snd (.snd (.snd .v2)))))))) (esSetG (.snd .v1) .v0)))))
                  (.ret (.pair (.some (.inl .unit)) (esSetG (esSetH (.fst .v3) (.snd .v2))
                    (.ite (cfg.injectFullE (.fst (.snd .v0)))
                      (cGsSetWin (esG (.fst .v3)) (.bool true)) (esG (.fst .v3)))))))))))) := by
    cases b1 <;> rfl
  rw [hEqComp]
  refine SubstSrcOK.le_work (B := 0 + ((used * 375000000) +
      max 0 ((B_sr + B_fr) + max 0 (max 0 (max 0 (max (0 + max 0 0) 0)))))) (by bound_solve) ?_
  refine bindF (Qa := fun _ tup => HR0 tup.1.1.2.1 tup.2 ∧
      GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre tup.1.1.1 ∧
      tup.1.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ tup.1.2.2.2.1 < 2 ^ 60 ∧
      tup.1.2.2.1.1 < 2 ^ 60 ∧ LocIn n .dl tup.1.2.2)
    (retF hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩) (fun ρ hp hρ => (hPre ρ hp hρ).2.2)) ?_
  let P₀ : Env (mCtx (.prod (esTy mVpT hsT) (.prod .bool ckaHdrCtT) :: Γ)) → Prop := fun ρM =>
    ρM.get (auxV _) = (idOf .A, idOf .B) ∧
    GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre (envHd ρM).1.1 ∧
    (envHd ρM).2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n
  refine SubstSrcOK.ite_fsPure (wLF hwEnv) (P₀ := P₀) (Qb₀ := fun _ (_ : Bool) => True)
    (injectRefuse_fs_sessOK hw64 hℓ hLFit hEpBFit hOps (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2))
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
      exact ⟨by fs_aux; exact hAux _ hp1.1, by sub_unlift; exact hp1.2.2.1,
        by sub_unlift; exact hp1.2.2.2.1⟩)
    (retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
        exact ⟨hHk.hr02 hp1.1.2.1, hHk.gsPost hp1.1.2.2.1, fig8DFROutBound_inr_inl_none w n q⟩)) ?_
  have hTriv := trivE_noOp_fit (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) (n := n) (q := q) (epCap := epCap) (idxCap := idxCap)
    (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre) (scPre := scPre) (skPre := skPre)
    (Γ' := mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT ::
      .prod (esTy mVpT hsT) (.prod .bool ckaHdrCtT) :: Γ)
    b1 hLFit hEpBFit htStarFit (esG (.fst .v3)) (.fst (.snd .v3)) (.fst (.snd .v0))
    (.fst (.snd (.snd .v0))) eop eop eop eop
  exact injOrDfAfterRecv_substSrcOK cfg hInjNo hInjFit hHk hL1Fit .zero
    ((vRecvC_substSrcOK hHk h2Fit hTcFit hPt
      (Γ := .prod (esTy mVpT hsT) (.prod .bool ckaHdrCtT) :: Γ) _ (.snd (.var .zero))
      _ _ _ _ _ _ (wLF hwEnv) rfl rfl rfl rfl rfl rfl rfl
      (fun ρ1 hp1 => by fs_aux; exact hAux _ hp1.1.1)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨tup, _⟩, _⟩
        obtain ⟨hHR0, hGs0, hctLen, hctIdx60, hctEp60, hLocIn⟩ := hp1.1.2
        exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial,
          hHR0, hGs0, hGs0.vpP tup.2.1, hctLen, hctIdx60, hctEp60, hLocIn, fun _ h => nomatch h⟩)).conseq
      (fun _ h => h) (fun _ _ _ ⟨h1, h2⟩ => ⟨h1, fun s2 t' i' m' hs => (h2 s2 t' i' m' hs).2⟩) le_rfl)
    (wLF hwEnv) (.lt (.nat (qep + 1)) (.fst (.snd .v0))) trivE rfl
    (fun _ => by dsimp only [compilePureAuxExpr, exprFitsW, Expr.v0]; exact ⟨hQep1Fit, trivial⟩)
    hTriv.1 (fun ρM hGs0 => hTriv.2 ρM hGs0 trivial trivial trivial trivial)
    (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; sub_unlift; exact hp1.1.2.2.1)

theorem injectEC_substSrcOK {L Δ qep : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsDecOps n B0) (cfg : ConfigEC (fOps B0))
    (hInjNo : InjNoCfg cfg) (hInjFit : InjFitCfg cfg)
    (hHk : HkT) (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEpDFit : Fits w (epCap + Δ)) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : EMap Γ Δctx) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (fOps B0) Γ (esTy mVpT hsT)) (argE : Expr (fOps B0) Γ (.prod .bool ckaHdrCtT))
    {P : Env Δctx → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → InjPre envMap rExpr esE argE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (injectEC hk L Δ qep cfg esE argE)
      Arm1Out (used * 375000000 + (B_sr + B_fr)) :=
  injectEC_unified_substSrcOK (tStar := 0) false hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit
    hQep1Fit hEpDFit (fun h => nomatch h) envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux hPre

/-- `SubstSrcOK` for `injectECGen b1` (`b1 = true → injectECB1`, `b1 = false → injectEC`). -/
theorem injectECGen_substSrcOK {L Δ qep tStar : ℕ} (b1 : Bool)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsDecOps n B0) (cfg : ConfigEC (fOps B0))
    (hInjNo : InjNoCfg cfg) (hInjFit : InjFitCfg cfg)
    (hHk : HkT) (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEpD2Fit : Fits w (epCap + Δ + 2)) (htStarFit : Fits w tStar)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : EMap Γ Δctx) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (fOps B0) Γ (esTy mVpT hsT)) (argE : Expr (fOps B0) Γ (.prod .bool ckaHdrCtT))
    {P : Env Δctx → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → InjPre envMap rExpr esE argE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (injectECGen b1 hk L Δ qep tStar cfg esE argE)
      Arm1Out (used * 375000000 + (B_sr + B_fr)) :=
  injectEC_unified_substSrcOK b1 hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit
    (by cases b1 <;> exact fits_mono (by cond_solve) hEpD2Fit) (fun _ => htStarFit)
    envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux hPre

/-- Unified `SubstSrcOK` for `deliverForgeECGen b1` (`false → deliverForgeEC`, `true → deliverForgeECB1`). -/
private theorem deliverForgeEC_unified_substSrcOK {L Δ qep tStar : ℕ} (b1 : Bool)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsDecOps n B0) (cfg : ConfigEC (fOps B0))
    (hInjNo : InjNoCfg cfg) (hInjFit : InjFitCfg cfg)
    (hHk : HkT) (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEpBFit : Fits w (epCap + if b1 then 2 else Δ)) (htStarFit : b1 = true → Fits w tStar)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : EMap Γ Δctx) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (fOps B0) Γ (esTy mVpT hsT))
    (argE : Expr (fOps B0) Γ (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)))
    {P : Env Δctx → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → DfPre envMap rExpr esE argE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (deliverForgeECGen b1 hk L Δ qep tStar cfg esE argE)
      Arm1Out (2 * (used * 375000000) + 3250000 + (B_sr + B_fr)) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hTcFit : Fits w tcPost := fits_mono (hHk.tc_le_ep.trans (Nat.le_add_right _ _)) hEpBFit
  let trivE : Expr (fOps B0) (mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT ::
      cRecTy :: .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) :: Γ) .bool :=
    let posE := Expr.pair (otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))
    if b1 then cTrivialB1E L tStar (esG (.fst .v4)) posE else cTrivialE L Δ (esG (.fst .v4)) posE
  have hEqComp : deliverForgeECGen b1 hk L Δ qep tStar cfg esE argE =
      .bind (.ret (.pair esE argE)) (.ite (orE (esAbort (.fst .v0)) (cGsWin (esG (.fst .v0))))
        (.ret (.pair .none (.fst .v0)))
        (.caseOpt (cInTransitE L (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0))))
          (.ret (.pair .none (.fst .v0)))
          (.ite (orE (isSomeE (cInTransitE L (esG (.fst .v1)) (otherE (.fst (.snd .v1)))
              (.snd (.snd (.snd .v1)))))
              (orE (cCompContainsE L (esG (.fst .v1)) (cRecPos .v0))
                (.not (hdrEqE (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1)))))))
            (.ret (.pair .none (.fst .v1)))
            (.bind (vRecvC hk (esH (.fst .v1)) (esG (.fst .v1)) (.fst (.snd .v1))
                (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd (.snd .v1))) .none)
              (.caseOpt (.fst .v0) (.ret (.pair .none (esMk (esG (.fst .v2)) (.snd .v0) (.bool true))))
                (.caseOpt .v0 (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v3) (.snd .v1))))
                  (.ite (orE (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
                      (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3)))))
                    (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v4) (.snd .v2))))
                    (.ite trivE (.bind (commitEC hk L (esSetH (.fst .v4) (.snd .v2)) (esG (.fst .v4))
                        (.fst (.snd .v4)) (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4))) (.fst .v0)
                        (.pair (otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
                        (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) (.ret (.pair (.some (.inr
                          (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
                            (.some (.snd (.snd (.snd .v2)))))))) (esSetG (.snd .v1) .v0)))))
                      (.ret (.pair (.some (.inl .unit)) (esSetG (esSetH (.fst .v4) (.snd .v2))
                        (.ite (cfg.injectFullE (.fst (.snd .v0)))
                          (cGsSetWin (esG (.fst .v4)) (.bool true)) (esG (.fst .v4)))))))))))))) := by
    cases b1 <;> rfl
  rw [hEqComp]
  refine SubstSrcOK.le_work (B := 0 + max 0 ((used * 375000000) + max 0
      ((used * 375000000 + 3250000) + max 0 ((B_sr + B_fr) +
        max 0 (max 0 (max 0 (max (0 + max 0 0) 0))))))) (by bound_solve) ?_
  refine bindF (Qa := fun _ tup => HR0 tup.1.1.2.1 tup.2 ∧
      GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre tup.1.1.1 ∧
      tup.1.2.2.1.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ tup.1.2.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      tup.1.2.2.2.2.1 < 2 ^ 60 ∧ tup.1.2.2.2.1.1 < 2 ^ 60 ∧ LocIn n .dl tup.1.2.2.2)
    (retF hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hargNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩) (fun ρ hp hρ => (hPre ρ hp hρ).2.2)) ?_
  refine iteF (wLF hwEnv) _ rfl (fun _ _ _ => exprFitsW_orE trivial trivial) ?_ ?_
  · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
        exact ⟨hHk.hr02 hp1.1.2.1, hHk.gsPost hp1.1.2.2.1, fig8DFROutBound_inr_inl_none w n q⟩)
  · refine caseOpt_cInTransit_fs hw64 hℓ hLFit hOps (wLF hwEnv) rfl (.fst (.snd (.snd .v0))) rfl
      (fun _ => by dsimp only [compilePureAuxExpr, exprFitsW, Expr.v0])
      (fun ρ1 hp1 => by fs_aux; exact hAux _ hp1.1.1)
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; sub_unlift; exact hp1.1.2.2.1)
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; sub_unlift; exact hp1.1.2.2.2.1)
      (fun ρ1 hp1 => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; sub_unlift
        exact ⟨hHk.hr02 hp1.1.2.1, hHk.gsPost hp1.1.2.2.1, fig8DFROutBound_inr_inl_none w n q⟩) ?_
    let P₀2 : Env (mCtx (cRecTy :: .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) :: Γ)) →
        Prop := fun ρM =>
      ρM.get (auxV _) = (idOf .A, idOf .B) ∧
      GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre (envHd (envTl ρM)).1.1 ∧
      (envHd (envTl ρM)).2.2.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n
    refine SubstSrcOK.ite_fsPure (wL1 (wLF hwEnv)) (P₀ := P₀2) (Qb₀ := fun _ (_ : Bool) => True)
      (dfBad1_fs_sessOK hw64 hℓ hLFit hOps (esG (.fst .v1)) (.fst (.snd .v1))
        (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1))) .v0
        ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ h => h.1)
        (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩)
        (fun ρM h => by rcases ρM with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.2.1)
        (fun ρM h => by rcases ρM with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.2.2))
      (fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩
        exact ⟨by fs_aux; exact hAux _ hp2.1.1.1, by sub_unlift; exact hp2.1.1.2.2.1,
          by sub_unlift; exact hp2.1.1.2.2.2.2.1⟩)
      (retF (wL1 (wLF hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩
          exact ⟨hHk.hr02 hp2.1.1.1.2.1, hHk.gsPost hp2.1.1.1.2.2.1,
            fig8DFROutBound_inr_inl_none w n q⟩)) ?_
    have hTriv := trivE_noOp_fit (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (B0 := B0) (n := n) (q := q) (epCap := epCap) (idxCap := idxCap)
      (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre) (scPre := scPre) (skPre := skPre)
      (Γ' := mRecvInT :: .opt mRecvInT :: .prod (.opt (.opt mRecvInT)) hsT :: cRecTy ::
        .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) :: Γ)
      b1 hLFit hEpBFit htStarFit (esG (.fst .v4)) (.fst (.snd .v4)) (.fst (.snd .v0))
      (.fst (.snd (.snd .v0))) eop eop eop eop
    exact injOrDfAfterRecv_substSrcOK cfg hInjNo hInjFit hHk hL1Fit (.succ .zero)
      ((vRecvC_substSrcOK hHk h2Fit hTcFit hPt
        (Γ := cRecTy :: .prod (esTy mVpT hsT) (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)) :: Γ)
        _ (exprWk1 (.snd (.var .zero)))
        _ _ _ _ _ _ (wL1 (wLF hwEnv)) rfl rfl rfl rfl rfl rfl rfl
        (fun ρ2 hp2 => by fs_aux; exact hAux _ hp2.1.1.1.1)
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨_, _ | ⟨⟨tup, _⟩, _⟩⟩
          obtain ⟨hHR0, hGs0, _, hct'Len, hct'Idx60, hct'Ep60, hLocIn⟩ := hp2.1.1.1.2
          sub_unlift
          exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial,
            hHR0, hGs0, hGs0.vpP tup.2.1, hct'Len, hct'Idx60, hct'Ep60, hLocIn, fun _ h => nomatch h⟩)).conseq
        (fun _ h => h) (fun _ _ _ ⟨h1, h2⟩ => ⟨h1, fun s2 t' i' m' hs => (h2 s2 t' i' m' hs).2⟩) le_rfl)
      (wL1 (wLF hwEnv))
      (orE (.lt (.nat (qep + 1)) (.fst (.snd .v0))) (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3)))))
      trivE rfl (fun _ => exprFitsW_orE
        (by dsimp only [compilePureAuxExpr, exprFitsW, Expr.v0]; exact ⟨hQep1Fit, trivial⟩)
        (by dsimp only [posEpoch, cRecPos, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v3]; exact ⟨trivial, trivial⟩))
      hTriv.1 (fun ρM hGs0 => hTriv.2 ρM hGs0 trivial trivial trivial trivial)
      (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; sub_unlift; exact hp2.1.1.1.2.2.1)

theorem deliverForgeEC_substSrcOK {L Δ qep : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsDecOps n B0) (cfg : ConfigEC (fOps B0))
    (hInjNo : InjNoCfg cfg) (hInjFit : InjFitCfg cfg)
    (hHk : HkT) (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEpDFit : Fits w (epCap + Δ)) {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : EMap Γ Δctx) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (fOps B0) Γ (esTy mVpT hsT))
    (argE : Expr (fOps B0) Γ (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)))
    {P : Env Δctx → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → DfPre envMap rExpr esE argE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (deliverForgeEC hk L Δ qep cfg esE argE)
      Arm1Out (2 * (used * 375000000) + 3250000 + (B_sr + B_fr)) :=
  deliverForgeEC_unified_substSrcOK (tStar := 0) false hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit
    hQep1Fit hEpDFit (fun h => nomatch h) envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux hPre

/-- `SubstSrcOK` for `deliverForgeECGen b1` (`b1 = true → deliverForgeECB1`, `b1 = false → deliverForgeEC`). -/
theorem deliverForgeECGen_substSrcOK {L Δ qep tStar : ℕ} (b1 : Bool)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hOps : FsDecOps n B0) (cfg : ConfigEC (fOps B0))
    (hInjNo : InjNoCfg cfg) (hInjFit : InjFitCfg cfg)
    (hHk : HkT) (h2Fit : Fits w 2) (hL1Fit : Fits w (L + 1)) (hQep1Fit : Fits w (qep + 1))
    (hEpD2Fit : Fits w (epCap + Δ + 2)) (htStarFit : Fits w tStar)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : EMap Γ Δctx) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (fOps B0) Γ (esTy mVpT hsT))
    (argE : Expr (fOps B0) Γ (.prod .bool (.prod ckaHdrCtT ckaHdrCtT)))
    {P : Env Δctx → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hargNo : noOpExpr argE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → DfPre envMap rExpr esE argE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (deliverForgeECGen b1 hk L Δ qep tStar cfg esE argE)
      Arm1Out (2 * (used * 375000000) + 3250000 + (B_sr + B_fr)) :=
  deliverForgeEC_unified_substSrcOK b1 hw64 hℓ hPt hOps cfg hInjNo hInjFit hHk h2Fit hL1Fit hQep1Fit
    (by cases b1 <;> exact fits_mono (by cond_solve) hEpD2Fit) (fun _ => htStarFit)
    envMap rExpr esE argE hwEnv hrWire hesNo hargNo hAux hPre

/-- `SubstSrcOK` for `corrECShiftedPaper` (`B_rv` work, `used → used + 1`, `Fig8DFROutBound` arm 2). -/
theorem corrECShiftedPaper_substSrcOK {L l : ℕ} (π : Policy) (hHk : HkT)
    (hLFit : Fits w L) (hlFit : Fits w l) (hEp1Fit : Fits w (epCap + 1)) (hU1Fit : Fits w (used + 1))
    (hPiStarFit : Fits w π.tStar) (hPiTLFit : ∀ x, π.tL = some x → Fits w x) (hlCap : l - 1 ≤ epCap)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δctx : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δctx u) (rExpr : Expr aFig8Ops Δctx rStT)
    (esE : Expr (fOps B0) Γ (esTy mVpT hsT)) (pE : Expr (fOps B0) Γ .bool) {P : Env Δctx → Prop}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true) (hrWire : isWireOnly rExpr = true)
    (hesNo : noOpExpr esE = true) (hpNo : noOpExpr pE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w sEnc (cL B0 esE) ρM ∧ exprFitsW w sEnc (cL B0 pE) ρM ∧ HR0 ((cL B0 esE).eval ρM).2.1 (rExpr.eval ρ) ∧
      GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre ((cL B0 esE).eval ρM).1) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (corrECShiftedPaper hk L l π esE pE)
      (fun _ yr => HR2 yr.1.2.2.1 yr.2 ∧ GsFs n q epCap idxCap maxAccCap (used + 1) tcPost scPost skPost yr.1.2.1 ∧
        DFROut n q (.inr (.inr yr.1.1))) B_rv := by
  have hGsIdle : ∀ s, GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre s → GsFs n q epCap idxCap maxAccCap (used + 1) tcPost scPost skPost s :=
    fun _ hs => hs.mono le_rfl le_rfl le_rfl (Nat.le_succ _) (fun _ hv => hHk.vpMono hv)
  dsimp only [corrECShiftedPaper]
  refine SubstSrcOK.le_work (B := 0 + max 0 (max 0 (B_rv + max 0 0))) (by omega) ?_
  refine bindF (Qa := fun _ tup => HR0 tup.1.1.2.1 tup.2 ∧ GsFs n q epCap idxCap maxAccCap used tcPre scPre skPre tup.1.1.1)
    (retF hwEnv hrWire _ (by simp only [noOpExpr, hesNo, hpNo, Bool.and_self])
      (fun ρ hp hρ => ⟨(hPre ρ hp hρ).1, (hPre ρ hp hρ).2.1⟩) (fun ρ hp hρ => (hPre ρ hp hρ).2.2)) ?_
  refine iteF (wLF hwEnv) _
    (by simp only [orE, esAbort, cGsWin, noOpExpr, Expr.v0, Bool.and_true, Bool.true_and]; exact noOpExpr_of_exprOps_false _ (exprOps_false_cCorrAllowedPaperE L eop eop))
    (fun _ _ _ => exprFitsW_orE trivial (exprFitsW_orE trivial (exprFitsW_cCorrAllowedPaperE _ L hLFit _ _ _ trivial trivial))) ?_ ?_
  · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hHk.hr02 hp1.1.2.1, hGsIdle _ hp1.1.2.2, fig8DFROutBound_inr_inr_none w n q⟩)
  · refine iteF (wLF hwEnv) _
      (by simp only [orE, noOpExpr, Bool.and_true, Bool.and_eq_true]
          exact ⟨noOpExpr_of_exprOps_false _ (exprOps_false_leakDoomE L π eop (exprOps_false_cAfterCorrShiftedE L l eop eop)),
            noOpExpr_of_exprOps_false _ (exprOps_false_corrDoomE π eop eop)⟩)
      (fun ρ1 hp1 _ => by
        rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩
        exact exprFitsW_orE (exprFitsW_leakDoomE _ L π _ _ _ hLFit hPiStarFit hPiTLFit trivial
            (exprFitsW_cAfterCorrShiftedE _ L l hLFit hlFit hEp1Fit hU1Fit _ _ _ hp1.1.2.2 trivial trivial))
          (exprFitsW_corrDoomE _ π _ _ _ hPiStarFit hPiTLFit trivial trivial)) ?_ ?_
    · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩)
        (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hHk.hr02 hp1.1.1.2.1, hGsIdle _ hp1.1.1.2.2, fig8DFROutBound_inr_inr_none w n q⟩)
    · refine bindF (Qa := fun _ yr1 => HR2 yr1.1.2 yr1.2 ∧ DFROut n q (.inr (.inr yr1.1.1)))
        (hHk.reveal_ok _ (.snd (.var .zero)) _ _ _ _ (wLF hwEnv) rfl rfl rfl rfl rfl
          (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1))
          (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨tup, _⟩, _⟩; exact ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, hp1.1.1.2.1, hp1.1.1.2.2, hp1.1.1.2.2.vpP tup.2⟩)) ?_
      refine optF (wLF (wLF hwEnv)) _ rfl (fun _ _ _ => trivial) ?_ ?_
      · exact retF (wLF (wLF hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
          (fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hp2.1.2.1, hGsIdle _ hp2.1.1.1.1.2.2, fig8DFROutBound_inr_inr_none w n q⟩)
      · exact retF (wL1 (wLF (wLF hwEnv))) rfl _
          (by simp only [esMk, esAbort, noOpExpr, Expr.v0, Expr.v1, Expr.v2, Bool.and_true, Bool.true_and]; exact noOpExpr_of_exprOps_false _ (exprOps_false_cAfterCorrShiftedE L l eop eop))
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; sub_unlift
            exact ⟨trivial, exprFitsW_cAfterCorrShiftedE _ L l hLFit hlFit hEp1Fit hU1Fit _ _ _ hp3.1.1.1.1.2.2 trivial trivial, trivial, trivial⟩)
          (fun ρ3 hp3 _ => by
            rcases ρ3 with _ | ⟨stOut, _ | ⟨⟨yr1, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩
            have hOut : DFROut n q (.inr (.inr (some stOut))) := by
              have h0 := hp3.1.2.2; simp only [envHd_cons, envTl_cons] at h0; have hEq : yr1.1 = some stOut := hp3.2; rw [hEq] at h0; exact h0
            sub_unlift; refine ⟨hp3.1.2.1, ?_, hOut⟩; dsimp only [esMk, compilePureAuxExpr, Expr.eval]
            exact (gsOK_cAfterCorrShiftedE (fsPL B0) L l hlCap _ _ _ hp3.1.1.1.1.2.2).mono le_rfl le_rfl le_rfl le_rfl (fun _ hv => hHk.vpMono hv))

end WithHookParams
end EngineSubroutines

/-! ## §5. `deliverEC` Operator-Cap Instantiation -/

section DeliverECOpCertsAndWitnesses

open _root_.MainSecurity (RAMMacros)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (fsMultiOpCerts_opCap)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (sessOpByteCap_eq)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  sessOpAnsCap)

/-- Parametric instantiation of `fsMultiOpCerts_opCap` at the exact `deliverEC` / `injectECGen` /
`deliverForgeECGen` cap tuple with zero `ramWireMax` dependence. -/
theorem fsMultiOpCerts_deliverEC {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
    (idOf : Party → IdentityKey) (B0 : ℕ) (hB0 : Fits w (B0 + maxForwardJumps))
    (hHead : 16 * w * (2 * (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 24) + 80 + 2 * (ℓ / 32) + 256) < 2 ^ w) :
    FsMultiOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)).W
      idOf B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ) (fsRecvByteCap ℓ n) (2 ^ 24)
      (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23) := by
  have hbc := sessOpByteCap_eq ℓ
  have hB : Fits w B0 := fits_mono (Nat.le_add_right B0 maxForwardJumps) hB0
  refine fsMultiOpCerts_opCap hw0 hw64 hw192 (fsAnsCap ℓ q n) hPt hfin idOf
    B0 B0 (fsSendByteCap ℓ) (fsSendByteCap ℓ) (fsRecvByteCap ℓ n) (2 ^ 24)
    (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16)
    (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23) hB0 hB ?_ ?_ ?_ ?_
  · exact (Nat.mul_le_mul_left (16 * w) (by
      dsimp only [fsSendByteCap, fsRecvByteCap]; rw [hbc]; omega)).trans_lt hHead
  · exact (Nat.mul_le_mul_left (16 * w) (by omega)).trans_lt hHead
  · exact (Nat.mul_le_mul_left (16 * w) (by omega)).trans_lt hHead
  · exact (Nat.mul_le_mul_left (16 * w) (by omega)).trans_lt hHead

end DeliverECOpCertsAndWitnesses

end Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK
