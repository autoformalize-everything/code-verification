/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsAdapters  -- proof-setup: allow-public-import FsMultiOpCerts, SubstSrcOK, and prngSigAt appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthReach  -- proof-setup: allow-public-import RouterQueryCert, fsAuthCapK, fsAuthCapIn, RouterRInv, LocalRouterIn, and LocalRouterOut appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import GsOK and EngineWordFit appear in exported signatures
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds  -- proof-setup: allow-public-import corrECShiftedPaper and implECDFShiftedPaperGen appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import Fig8DFROutBound appears in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK
import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK

/-!
# Multi-Session Outer `DeliverForge` FS-AEAD Engine & Helper `SubstSrcOK` Certificates (`OuterDFFsEngineSOK`)

**Not trusted.** Provides the shared `SubstSrcOK` combinators, wire/fit/env helpers, concrete
multi-session router contract (`FsOuterQPre`, `FsOuterQPost`), party/record/book invariants
(`FsVpInv`, `FsRecOK`), `outerDFQinOf` unpackers, `Fig8DFROutBound` bridges, and shared
multi-session pure/monadic helpers (`tableLookupE`, `sessionsMemE`, `sessionsIdxOfE`,
`sessionsLenE`, `sessionsAppendOneE`, `fsTransFindE`, `fsTransFilterE`, `rangeListC`,
`unliftMultiVRE`, `unliftMultiDFVRE`, `anyExtMultiDFVRE`, `postLeakDFBucketE`,
`isHonestHdrMultiDFBucketE`) for `#56` (`SESS-ODF-6`, `B_fs`) and `#59` (`SESS-ODF-9`, `B_fs_u`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaRrTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag prngSig)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (boolEq healedByE isSomeE ltOptE maxN orE otherE pGet pSet posEpoch
  posIdx posTy sendsInE)
open CryptoGames.SM.Construction (Header anyExtMultiDFVRE
  fsMultiDFBucketHsCache fsMultiDFBucketHsTy fsMultiVpTy fsTableEntryTy
  fsTransEntryTy fsTransFilterE fsTransFindE isExtMultiDFEntryE isHonestHdrMultiDFBucketE
  postLeakDFBucketE rangeListC sessionsAppendOneE sessionsIdxOfE sessionsLenE sessionsMemE
  tableLookupE unliftMultiDFEntryE unliftMultiDFVRE unliftMultiEntryE unliftMultiVRE)
open CryptoGames.SM.Engine (cGsTL cGsTy optNatLit)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (B BV128 BV256 Comp Env Expr FSAEADTag IdKey Iface Ops PlainT PtT Sig Ty U32
  U64 Var atomicFig8Ops atomicSessionOps atomicSig ckaStT fig8HdrT fig8SmCodecDF fsRecvStOfV
  fsRecvStT fsRrDec fsSendStOfV fsSendStT fsaeadHeaderIface lctOfV lctT lctV liftRen lpubOfV lpubT
  lpubV wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl encode_sum_inr)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.Fig8Atomic (lpubOfV_lpubV)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro fig8CkaOpsShallow
  fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst exprWk1 fsMultiPureAuxBundle fsaeadMultiAtomicIface liftEnv1 liftEnvFst
  routerQueryMacro routerStTy substExpr substExpr_eval toFsTag)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_ret)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8DFQueryFit fsAnsCap
  sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le
  encode_fsSendStOfV_len_eq encode_nat_len_le_124 encode_nat_len_le_of_lt_pow encode_opt_pt_len_le
  encode_vrTbl_len_le_of_skippedSum fig8DFROutBound_arm0_of_ctLen fig8DFROutBound_arm0_of_fsAnsCap
  fig8DFROutBound_arm1_accepted_none fig8DFROutBound_arm1_accepted_some fig8DFROutBound_arm1_rejected
  fig8SmRTSer_bits_arm2_some_eq sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK hdrCtEqE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiOpCerts
  SessOK.liftReE_substExpr_wire SubstSrcOK.ret_noOp SubstSrcOK.ret_pureAux prngSigAt toFsMultiCod
  toFsMultiDom)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_add liftReE_bool liftReE_caseOpt
  liftReE_cons liftReE_findB liftReE_fst liftReE_ite liftReE_letE liftReE_nat liftReE_nil
  liftReE_none liftReE_pair liftReE_snd liftReE_some liftReE_tget liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (aEnc_bv_len_bv256 aEnc_bv_len_u32
  aEnc_plain_len encode_opt_bytes_le)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (liftReE_foldrB pureAux_of_noOps
  pureAux_op)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFQinOf)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXS)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (SubstOK.of_false env_get_succ env_get_zero
  exprFitsW_of_isWireOnly exprFitsW_substExpr exprWork_of_noOpExpr isWireOnly isWireOnly_liftEnv1
  isWireOnly_liftEnvFst isWireOnly_renameM liftQFree_of_noOpExpr noOpExpr
  noOpExpr_compilePureAuxExpr noOpExpr_of_isWireOnly noOpExpr_substExpr rangeListBucketC_substOK)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn LocalRouterOut
  fig8Ct_in_unpack fsAuthCapIn fsAuthCapK sessSendMaxF8_le_fsAuthCapK trans_msg_bytes_le)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (le_maxWNat_of_fits lpubShp maxWNat
  ofCaps sat_bv256 sat_plain sat_u32)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (sat_pt_of_len valFitsW_bytes_of_len)

/-! ## §1. Shared Wire / Fit / Env Helpers & `SubstSrcOK` Combinators -/

section SharedWireAndFits

/-- Zero-heartbeat `isWireOnly` preservation through `exprWk1`. -/
theorem isWireOnly_wk1 {S : Sig} {O : Ops S} {a : Ty S} {Γ : List (Ty S)} {t : Ty S}
    {e : Expr O Γ t} (h : isWireOnly e = true) : isWireOnly (exprWk1 (a := a) e) = true :=
  (isWireOnly_renameM _ e).trans h

theorem noOpExpr_of_exprOps_false {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : ExprOps (fun _ => False) e) : noOpExpr e = true := by
  induction e <;> simp_all [noOpExpr, ExprOps]

theorem exprOps_false_of_noOpExpr {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : noOpExpr e = true) : ExprOps (fun _ => False) e := by
  induction e <;> simp_all [noOpExpr, ExprOps]

/-- Decidable check for op-free expressions whose only numeric literals are `0` (hence `exprFitsW`
at any word width `w`). -/
@[expose] def isAutoFitsZero {S : Sig} {O : Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat n => n == 0
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => isAutoFitsZero a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      isAutoFitsZero a && isAutoFitsZero b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      isAutoFitsZero c && isAutoFitsZero a && isAutoFitsZero b
  | _, _, _ => false

theorem noOpExpr_of_isAutoFitsZero {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : isAutoFitsZero e = true) : noOpExpr e = true := by
  induction e <;> simp_all [isAutoFitsZero, noOpExpr]

theorem isAutoFitsZero_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty S₁)} {t : Ty S₁}
    (e : Expr O₁ Γ t) (h : isAutoFitsZero e = true) :
    isAutoFitsZero (compilePureAuxExpr M e) = true := by
  induction e <;> simp_all [isAutoFitsZero, compilePureAuxExpr]

theorem exprFitsW_of_isAutoFitsZero {S : Sig} {O : Ops S} {w : ℕ} (h0Fit : Fits w 0)
    (enc : (b : S.Base) → S.den b → List Bool) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : isAutoFitsZero e = true) (ρ : Env Γ) : exprFitsW w enc e ρ := by
  induction e <;> simp_all [isAutoFitsZero, exprFitsW] <;> split <;> simp_all

theorem get_auxVar_cons {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (a : Ty S₁) (Γ : List (Ty S₁)) (ρ : Env (mapCtx f auxT (a :: Γ))) :
    ρ.get (auxVar f auxT (a :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by
  cases ρ; rfl

section EnvFsHelpers

variable {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)}

theorem env_eval_fs1 {a : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u)
    (ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ)) :
    evalEnvMap (Γ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) (liftEnv1 envMap) ρ' =
      .cons (envHd ρ') (evalEnvMap envMap (envTl ρ')) := by
  rcases ρ' with _ | ⟨x, ρ⟩; exact evalEnvMap_liftEnv1 envMap x ρ

theorem env_eval_fsFst {rStTy : Ty (atomicSig ℓ Pt)} {a : Ty (prngSigAt ℓ Pt)}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u)
    (ρ' : Env (.prod (mapTy (fSortCKA ℓ Pt) a) rStTy :: Δ)) :
    evalEnvMap (Γ := mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) (liftEnvFst envMap) ρ' =
      .cons (envHd ρ').1 (evalEnvMap envMap (envTl ρ')) := by
  rcases ρ' with _ | ⟨⟨x, r⟩, ρ⟩; exact evalEnvMap_liftEnvFst envMap (x, r) ρ

theorem auxVar_fs1 {a : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u)
    (ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ)) :
    (evalEnvMap (liftEnv1 envMap) ρ').get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) =
      (evalEnvMap envMap (envTl ρ')).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) := by
  rcases ρ' with _ | ⟨_, _⟩; rw [evalEnvMap_liftEnv1]; rfl

theorem auxVar_fsFst {rStTy : Ty (atomicSig ℓ Pt)} {a : Ty (prngSigAt ℓ Pt)}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u)
    (ρ' : Env (.prod (mapTy (fSortCKA ℓ Pt) a) rStTy :: Δ)) :
    (evalEnvMap (liftEnvFst envMap) ρ').get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) =
      (evalEnvMap envMap (envTl ρ')).get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) := by
  rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; rw [evalEnvMap_liftEnvFst]; rfl

theorem hw_fs1 (a : Ty (prngSigAt ℓ Pt)) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u}
    (hw : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) u),
      isWireOnly (liftEnv1 envMap v) = true :=
  isWireOnly_liftEnv1 hw

theorem hw_fsFst (a : Ty (prngSigAt ℓ Pt)) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr O₂ Δ u}
    (hw : ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u),
      isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (a :: Γ)) u),
      isWireOnly (liftEnvFst (rStTy := routerStTy ℓ Pt) envMap v) = true :=
  isWireOnly_liftEnvFst hw

end EnvFsHelpers

end SharedWireAndFits

section BundleCongrAndCombinators

/-- `compilePureAuxExpr` depends only on `fSort` and `opMacro`; therefore `fsMultiPureAuxBundle`
and `fsPureAuxBundle` compile every `Expr` identically! -/
theorem compilePureAuxExpr_fsMulti_eq_fsPure {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep' qR B0 : ℕ) (sampBV : ProbComp (BitVec 256)) :
    ∀ {Γ : List (Ty (prngSigAt ℓ Pt))} {t : Ty (prngSigAt ℓ Pt)}
      (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t),
      compilePureAuxExpr (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 sampBV) e =
        compilePureAuxExpr (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV) e := by
  intro Γ t e; induction e <;> simp only [compilePureAuxExpr, *] <;> rfl

section AutoVars

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt
local notation "fsMapCtx" Γ:arg => mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation "fsIf" => CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
  (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
  (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

section GenSubst

variable {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
  {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}

local notation "aFig8" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

/-- Vacuous `SubstSrcOK` discharge when `P` is contradictory (`0` work, `0` elaboration of `c`). -/
theorem SubstSrcOK.of_false
    (M : PureAuxBundle S₁ sSig O₁ aFig8 I₁ I₂ auxT)
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ (I₂.smp.sDom s) → Comp aFig8 (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp aFig8 (withAtomicSmp I) [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty sSig)} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr aFig8 Δ u}
    {rExpr : Expr aFig8 Δ rStTy} {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (hFalse : ∀ ρ, P ρ → False) :
    SubstSrcOK K decT hw0 sEnc Ans Wd M mapSamp qImpl envMap rExpr P c Q B :=
  .direct (SubstOK.of_false hFalse (compilePureAuxComp M c) B)

/-- Pointwise `SubstSrcOK` constructor: fixes concrete `ρ₀ : Env Δ` with `P ρ₀` and
`EnvFitsW w (aEnc ℓ Pt) ρ₀`. -/
theorem SubstSrcOK.pointwise
    (M : PureAuxBundle S₁ sSig O₁ aFig8 I₁ I₂ auxT)
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ (I₂.smp.sDom s) → Comp aFig8 (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp aFig8 (withAtomicSmp I) [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty sSig)} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr aFig8 Δ u}
    {rExpr : Expr aFig8 Δ rStTy} {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (h : ∀ ρ₀ : Env Δ, P ρ₀ → EnvFitsW w sEnc ρ₀ →
      SubstSrcOK K decT hw0 sEnc Ans Wd M mapSamp qImpl envMap rExpr
        (fun ρ => ρ = ρ₀) c (fun _ y => Q ρ₀ y) B) :
    SubstSrcOK K decT hw0 sEnc Ans Wd M mapSamp qImpl envMap rExpr P c Q B :=
  .direct (.direct {
    fits := fun ρ hp hρ => (h ρ hp hρ).sessOK.fits ρ rfl hρ
    post := fun ρ hp hρ y hy => (h ρ hp hρ).sessOK.post ρ rfl hρ y hy
    dyn := fun ρ hp hρ => (h ρ hp hρ).sessOK.dyn ρ rfl hρ })

end GenSubst

section FsCombinators

variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "aFig8" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "fsOps" B0:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "fsPB" B0:arg => fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "fsMB" qep':arg qR:arg B0:arg =>
  fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
local notation "fsRQ" stage:arg la:arg sIdx:arg qR:arg =>
  routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
local notation:max "FSOK" stage:arg la:arg sIdx:arg qep':arg qR:arg B0:arg =>
  SubstSrcOK K decT hw0 sEnc Ans Wd (fsMB qep' qR B0)
    (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e') (fsRQ stage la sIdx qR)
local notation:max "FSOKg" stage:arg la:arg sIdx:arg qep':arg qR:arg B0:arg Γx:arg =>
  SubstSrcOK K decT hw0 sEnc Ans Wd (fsMB qep' qR B0)
    (fun s' {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e') (fsRQ stage la sIdx qR)
    (Γ := Γx)

private theorem liftReE_subst_fsPure
    {qep' qR B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (fsMapCtx Γ) u → Expr aFig8 Δ u}
    (hwEnv : ∀ ⦃u⦄ (v : Var (fsMapCtx Γ) u), isWireOnly (envMap v) = true)
    {P₀ : Env (fsMapCtx Γ) → Prop} {e : Expr (fsOps B0) Γ t}
    {Q₀ : Env (fsMapCtx Γ) → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    {P : Env Δ → Prop} {B : ℕ}
    (he : SOKw Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (compilePureAuxExpr (fsPB B0) e)) Q₀ B)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → P₀ (evalEnvMap envMap ρ)) :
    SOKw Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (substExpr envMap (compilePureAuxExpr (fsMB qep' qR B0) e)))
      (fun ρ v => Q₀ (evalEnvMap envMap ρ) v) B := by
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e
  have h0 := SessOK.liftReE_substExpr_wire envMap hwEnv (hEq.symm ▸ he)
  exact { fits := fun ρ hp hρ => h0.fits ρ (hPre ρ hp hρ) hρ
          post := fun ρ hp hρ y hy => h0.post ρ (hPre ρ hp hρ) hρ y hy
          dyn := fun ρ hp hρ => h0.dyn ρ (hPre ρ hp hρ) hρ }

private theorem liftReE_subst_noOp_fs
    {qep' qR B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (fsMapCtx Γ) u → Expr aFig8 Δ u}
    (hwEnv : ∀ ⦃u⦄ (v : Var (fsMapCtx Γ) u), isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (e : Expr (fsOps B0) Γ t) (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (fsPB B0) e) (evalEnvMap envMap ρ)) :
    SOKw Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (substExpr envMap (compilePureAuxExpr (fsMB qep' qR B0) e)))
      (fun ρ v => (compilePureAuxExpr (fsPB B0) e).eval (evalEnvMap envMap ρ) = v) 0 := by
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e
  have hSubNo : noOpExpr (substExpr envMap (compilePureAuxExpr (fsMB qep' qR B0) e)) = true :=
    noOpExpr_substExpr envMap (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (hwEnv v)) _
      (noOpExpr_compilePureAuxExpr (fsMB qep' qR B0) e heNo)
  exact SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hSubNo)
    (fun ρ hp hρ => exprFitsW_substExpr w sEnc envMap _ ρ
      (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w sEnc _ (hwEnv v) ρ) (hEq.symm ▸ heFit ρ hp hρ))
    (fun ρ _ _ => ((substExpr_eval envMap (compilePureAuxExpr (fsMB qep' qR B0) e) ρ).trans
      (congrArg (fun x : Expr aFig8 (fsMapCtx Γ) (mapTy (fSortCKA ℓ Pt) t) => x.eval (evalEnvMap envMap ρ)) hEq)).symm)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hSubNo ρ))

/-- `0`-work `SubstSrcOK.ret` on `fsMultiPureAuxBundle` from `fsPureAuxBundle`. -/
theorem SubstSrcOK.ret_noOp_fs_mp {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (fsMapCtx Γ) u → Expr aFig8 Δ u} {rExpr : Expr aFig8 Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (fsMapCtx Γ) u), isWireOnly (envMap v) = true) (hwR : isWireOnly rExpr = true)
    {P : Env Δ → Prop} (e : Expr (fsOps B0) Γ t)
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop}
    (hNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (fsPB B0) e) (evalEnvMap envMap ρ))
    (hPost : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      Q ρ ((compilePureAuxExpr (fsPB B0) e).eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.ret e) Q 0 := by
  have hEq := compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e
  exact SubstSrcOK.ret_noOp _ hwEnv hwR e hNo
    (fun ρ hp hρ => hEq.symm ▸ hFit ρ hp hρ) (fun ρ hp hρ => by rw [hEq]; exact hPost ρ hp hρ)

/-- `SubstSrcOK.bind` specialized to `fsMultiPureAuxBundle`. -/
theorem SubstSrcOK.bind_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)} {a t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (fsMapCtx Γ) u → Expr aFig8 Δ u} {rExpr : Expr aFig8 Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {c : Comp (fsOps B0) fsIf Γ a} {k : Comp (fsOps B0) fsIf (a :: Γ) t}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {Bc Bk : ℕ}
    (Qa : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) a) (routerStTy ℓ Pt)).denote → Prop)
    (hc : FSOK stage la sIdx qep' qR B0 envMap rExpr P c Qa Bc)
    (hk : FSOKg stage la sIdx qep' qR B0 (a :: Γ)
      (liftEnvFst (Γ := fsMapCtx Γ) (a := mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a)
        (rStTy := routerStTy ℓ Pt) envMap)
      (.snd (.var .zero))
      (fun ρ' : Env (.prod (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) a) (routerStTy ℓ Pt) :: Δ) =>
        P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      k (fun ρ' y => Q (envTl ρ') y) Bk) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.bind c k) Q (Bc + Bk) :=
  SubstSrcOK.bind Qa hc hk

/-- `SubstSrcOK.ret` on `fsMultiPureAuxBundle` directly from a `SessOK` proof on `fsPureAuxBundle`. -/
theorem SubstSrcOK.ret_fsPure {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (fsMapCtx Γ) u → Expr aFig8 Δ u} {rExpr : Expr aFig8 Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (fsMapCtx Γ) u), isWireOnly (envMap v) = true) (hwR : isWireOnly rExpr = true)
    {P₀ : Env (fsMapCtx Γ) → Prop} {e : Expr (fsOps B0) Γ t}
    {Q₀ : Env (fsMapCtx Γ) → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {B : ℕ}
    (he : SOKw Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (compilePureAuxExpr (fsPB B0) e)) Q₀ B)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → P₀ (evalEnvMap envMap ρ))
    (hPost : ∀ ρ y, P ρ → EnvFitsW w sEnc ρ → Q₀ (evalEnvMap envMap ρ) y → Q ρ (y, rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.ret e) Q B :=
  SubstSrcOK.ret_pureAux _ hwEnv hwR
    ((compilePureAuxExpr_fsMulti_eq_fsPure C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)) e).symm ▸ he)
    hPre hPost

/-- `SubstSrcOK.ite` from a `SessOK` boolean guard proof on `fsPureAuxBundle`. -/
theorem SubstSrcOK.ite_fsPure {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (fsMapCtx Γ) u → Expr aFig8 Δ u} {rExpr : Expr aFig8 Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (fsMapCtx Γ) u), isWireOnly (envMap v) = true)
    {P₀ : Env (fsMapCtx Γ) → Prop} {b : Expr (fsOps B0) Γ .bool}
    {Qb₀ : Env (fsMapCtx Γ) → Bool → Prop} {P : Env Δ → Prop} {c d : Comp (fsOps B0) fsIf Γ t}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {Bb Bc Bd : ℕ}
    (hb : SOKw Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (compilePureAuxExpr (fsPB B0) b)) Qb₀ Bb)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → P₀ (evalEnvMap envMap ρ))
    (hc : FSOK stage la sIdx qep' qR B0 envMap rExpr (fun ρ => P ρ ∧ Qb₀ (evalEnvMap envMap ρ) true) c Q Bc)
    (hd : FSOK stage la sIdx qep' qR B0 envMap rExpr (fun ρ => P ρ ∧ Qb₀ (evalEnvMap envMap ρ) false) d Q Bd) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.ite b c d) Q (Bb + max Bc Bd) :=
  .ite (liftReE_subst_fsPure hwEnv hb hPre) hc hd

/-- `0`-work `SubstSrcOK.ite` for op-free `b` (`noOpExpr b = true`). -/
theorem SubstSrcOK.ite_noOp_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)} {t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (fsMapCtx Γ) u → Expr aFig8 Δ u} {rExpr : Expr aFig8 Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (fsMapCtx Γ) u), isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (b : Expr (fsOps B0) Γ .bool) {c d : Comp (fsOps B0) fsIf Γ t}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {Bc Bd : ℕ}
    (hbNo : noOpExpr b = true)
    (hbFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (fsPB B0) b) (evalEnvMap envMap ρ))
    (hc : FSOK stage la sIdx qep' qR B0 envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr (fsPB B0) b).eval (evalEnvMap envMap ρ) = true) c Q Bc)
    (hd : FSOK stage la sIdx qep' qR B0 envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr (fsPB B0) b).eval (evalEnvMap envMap ρ) = false) d Q Bd) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.ite b c d) Q (max Bc Bd) :=
  (SubstSrcOK.ite (liftReE_subst_noOp_fs hwEnv b hbNo hbFit) hc hd).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- `SubstSrcOK.caseOpt` from a `SessOK` scrutinee proof on `fsPureAuxBundle`. -/
theorem SubstSrcOK.caseOpt_fsPure {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)} {a t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (fsMapCtx Γ) u → Expr aFig8 Δ u} {rExpr : Expr aFig8 Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (fsMapCtx Γ) u), isWireOnly (envMap v) = true)
    {P₀ : Env (fsMapCtx Γ) → Prop} {e : Expr (fsOps B0) Γ (.opt a)}
    {Qe₀ : Env (fsMapCtx Γ) → Option (mapTy (fSortCKA ℓ Pt) a).denote → Prop}
    {P : Env Δ → Prop} {n : Comp (fsOps B0) fsIf Γ t} {s : Comp (fsOps B0) fsIf (a :: Γ) t}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {Be Bn Bs : ℕ}
    (he : SOKw Ans Wd P₀ (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (compilePureAuxExpr (fsPB B0) e)) Qe₀ Be)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → P₀ (evalEnvMap envMap ρ))
    (hn : FSOK stage la sIdx qep' qR B0 envMap rExpr (fun ρ => P ρ ∧ Qe₀ (evalEnvMap envMap ρ) none) n Q Bn)
    (hs : FSOKg stage la sIdx qep' qR B0 (a :: Γ) (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ) => P (envTl ρ') ∧ Qe₀ (evalEnvMap envMap (envTl ρ')) (some (envHd ρ')))
      s (fun ρ' y => Q (envTl ρ') y) Bs) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.caseOpt e n s) Q (Be + max Bn Bs) :=
  .caseOpt (liftReE_subst_fsPure hwEnv he hPre) hn hs

/-- `0`-work `SubstSrcOK.caseOpt` for op-free `e` (`noOpExpr e = true`). -/
theorem SubstSrcOK.caseOpt_noOp_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)} {a t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (fsMapCtx Γ) u → Expr aFig8 Δ u} {rExpr : Expr aFig8 Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (fsMapCtx Γ) u), isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (e : Expr (fsOps B0) Γ (.opt a))
    {n : Comp (fsOps B0) fsIf Γ t} {s : Comp (fsOps B0) fsIf (a :: Γ) t}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {Bn Bs : ℕ}
    (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (fsPB B0) e) (evalEnvMap envMap ρ))
    (hn : FSOK stage la sIdx qep' qR B0 envMap rExpr
      (fun ρ => P ρ ∧ (compilePureAuxExpr (fsPB B0) e).eval (evalEnvMap envMap ρ) = none) n Q Bn)
    (hs : FSOKg stage la sIdx qep' qR B0 (a :: Γ) (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ) => P (envTl ρ') ∧
        (compilePureAuxExpr (fsPB B0) e).eval (evalEnvMap envMap (envTl ρ')) = some (envHd ρ'))
      s (fun ρ' y => Q (envTl ρ') y) Bs) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.caseOpt e n s) Q (max Bn Bs) :=
  (SubstSrcOK.caseOpt (liftReE_subst_noOp_fs hwEnv e heNo heFit) hn hs).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- `0`-work `SubstSrcOK.caseSum` for op-free `e` (`noOpExpr e = true`). -/
theorem SubstSrcOK.caseSum_noOp_fs {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)} {a b t : Ty (prngSigAt ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (fsMapCtx Γ) u → Expr aFig8 Δ u} {rExpr : Expr aFig8 Δ (routerStTy ℓ Pt)}
    (hwEnv : ∀ ⦃u⦄ (v : Var (fsMapCtx Γ) u), isWireOnly (envMap v) = true)
    {P : Env Δ → Prop} (e : Expr (fsOps B0) Γ (.sum a b))
    {l : Comp (fsOps B0) fsIf (a :: Γ) t} {r : Comp (fsOps B0) fsIf (b :: Γ) t}
    {Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) t) (routerStTy ℓ Pt)).denote → Prop} {Bl Br : ℕ}
    (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr (fsPB B0) e) (evalEnvMap envMap ρ))
    (hl : FSOKg stage la sIdx qep' qR B0 (a :: Γ) (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) a :: Δ) => P (envTl ρ') ∧
        (compilePureAuxExpr (fsPB B0) e).eval (evalEnvMap envMap (envTl ρ')) = .inl (envHd ρ'))
      l (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : FSOKg stage la sIdx qep' qR B0 (b :: Γ) (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' : Env (mapTy (fSortCKA ℓ Pt) b :: Δ) => P (envTl ρ') ∧
        (compilePureAuxExpr (fsPB B0) e).eval (evalEnvMap envMap (envTl ρ')) = .inr (envHd ρ'))
      r (fun ρ' y => Q (envTl ρ') y) Br) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (.caseSum e l r) Q (max Bl Br) :=
  (SubstSrcOK.caseSum (liftReE_subst_noOp_fs hwEnv e heNo heFit) hl hr).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

end FsCombinators

end AutoVars

end BundleCongrAndCombinators

/-! ## §2. Concrete Multi-Session Router Contract & Party / Book / Output Invariants -/

section RouterAndInvariants

/-- Router per-query input contract (`u + 1 ≤ uMax`, `Fits w sIdx`, `Fits w x.1`, and `LocalRouterIn`). -/
@[expose] def FsOuterQPre (ℓ w n uMax sIdx : ℕ) (Pt : Type) [BitCodec Pt] [SampleableType Pt]
    (g : FSHdrTag) (u : ℕ) (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote) : Prop :=
  u + 1 ≤ uMax ∧ Fits w sIdx ∧ Fits w x.1 ∧
    LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) g x.2

/-- Router per-query output contract (`Ans` on target session `x.1 = sIdx`, `LocalRouterOut` elsewhere). -/
@[expose] def FsOuterQPost (ℓ w n sIdx : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} (encT : Pt → PublicKey) {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    (Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0))
    (g : FSHdrTag) (u : ℕ) (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote)
    (y1 : ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote) : Prop :=
  if x.1 = sIdx then Ans (Sum.inr (Sum.inr (toFsTag g))) x.2 y1
  else LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u g x.2 y1

/-- Outer engine + CKA/PRNG step overhead (`0 * n` wire slope!) on top of router queries. -/
@[expose] def fsOuterStepOverhead (ℓ q : ℕ) : ℕ := 2 ^ 18 * ℓ + 2 ^ 35 * (q + 2)

/-- Step-budget fit for router per-query costs `qB`: at most 1 `.cs` + 1 main query per step. -/
@[expose] def FsOuterRouterBudget (ℓ n q : ℕ) (qB : FSHdrTag → ℕ) : Prop :=
  qB .cs + max (max (qB .tr) (qB .ch)) (max (qB .dl) (qB .ij)) + fsOuterStepOverhead ℓ q ≤
    outerDFXS ℓ n q

/-- Concrete `pqB` / `addrB` send byte cap (`4 * ℓ + 2 ^ 18`, covering `sessSendMaxF8 ℓ`). -/
@[expose] def fsSendByteCap (ℓ : ℕ) : ℕ := 4 * ℓ + 2 ^ 18

/-- Concrete `serB` receive byte cap (`(2 * n + 36 * ℓ + 2 ^ 22) / 9`). -/
@[expose] def fsRecvByteCap (ℓ n : ℕ) : ℕ := (2 * n + 36 * ℓ + 2 ^ 22) / 9

/-- Honest send message invariant (`(BitCodec.encode (lpubOfV m.1, m.2)).length ≤ sessSendMaxF8 ℓ`). -/
@[expose] def FsSendMsgOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ sessSendMaxF8 ℓ

/-- Honest ciphertext invariant covering local `fsSend`, `defaultE`, `LocalRouterOut`, and `Ans`. -/
@[expose] def FsSendCtOK (ℓ q n : ℕ) (Pt : Type) [BitCodec Pt]
    (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ct.2.1.1.length ≤ 6 * ℓ + 2 ^ 23 ∧
  ((ct.1 < 2 ^ 60 ∧ ct.2.1.1.length ≤ 4 * ℓ + 2 ^ 20) ∨
    (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ fsAnsCap ℓ q n .tr)

/-- Unified receive output message invariant (`≤ 2 * n + 48 * ℓ + 2 ^ 25` bits). -/
@[expose] def FsRecvMsgOK (ℓ n : ℕ) (Pt : Type) [BitCodec Pt]
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25

/-- Recorded in-transit entry invariant (`s0.trans`). -/
@[expose] def FsRecOK (ℓ q n : ℕ) (Pt : Type) [BitCodec Pt]
    (rec : (Bool × ℕ × ℕ) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) ×
      ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) : Prop :=
  FsSendMsgOK ℓ Pt rec.2.1 ∧ FsSendCtOK ℓ q n Pt rec.2.2.2

/-- Virtual party state invariant for multi-session `#56` and `#59`. -/
@[expose] def FsVpInv {ℓ : ℕ} {Pt : Type} (tcurCap sCntCap skipSumCap : ℕ)
    (vp : Bool × BitVec 256 × Option (Sum (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ℕ) ×
      (ℕ → Option (Sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ℕ)) ×
      (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ) : Prop :=
  vp.2.2.2.2.2.2 ≤ tcurCap ∧
  (∀ ss, vp.2.2.1 = some (.inl ss) → ss.2 ≤ sCntCap) ∧
  (∀ e rs, vp.2.2.2.1 e = some (.inl rs) → rs.2.1 < 2 ^ 60 ∧ ∀ p ∈ rs.2.2, p.1 < 2 ^ 60) ∧
  (∀ e > vp.2.2.2.2.2.2, vp.2.2.2.1 e = none) ∧
  ((List.range (vp.2.2.2.2.2.2 + 1)).map fun e =>
    match vp.2.2.2.1 e with | some (.inl rs) => rs.2.2.length | _ => 0).sum ≤ skipSumCap

theorem FsVpInv.mono {ℓ : ℕ} {Pt : Type} {tc1 tc2 sc1 sc2 sk1 sk2 : ℕ}
    (htc : tc1 ≤ tc2) (hsc : sc1 ≤ sc2) (hsk : sk1 ≤ sk2) {vp}
    (h : FsVpInv (ℓ := ℓ) (Pt := Pt) tc1 sc1 sk1 vp) :
    FsVpInv (ℓ := ℓ) (Pt := Pt) tc2 sc2 sk2 vp :=
  ⟨h.1.trans htc, fun ss hss => (h.2.1 ss hss).trans hsc, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hsk⟩

/-- Generalized `Fig8DFROutBound` arm 2 covering `tc ≤ 2 * q + 6` and `vs?` encoded length `≤ 4096`. -/
theorem fig8DFROutBound_arm2_fs {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {p : Bool} {rk : BitVec 256} {vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote}
    {vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {γv : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {cur? : Option Pt} {tc : ℕ}
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hvsLen : (BitCodec.encode (vs?.map fsSendStOfV)).length ≤ 4096) (htcBound : tc ≤ 2 * q + 6)
    (htc60 : tc < 2 ^ 60) (hNat : ∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) →
      ri < 2 ^ 60 ∧ ∀ e ∈ sk, e.1 < 2 ^ 60)
    (hSkSum : ((List.range (tc + 1)).map fun k =>
      match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ (q + 2) * 50000) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (.inr (.inr (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))))) := by
  dsimp only [Fig8DFROutBound]; rw [fig8SmRTSer_bits_arm2_some_eq]
  have hvr := encode_vrTbl_len_le_of_skippedSum (ℓ := ℓ) (Pt := Pt) vrTbl tc hNat
  have hcka : (BitCodec.encode (ReductionDsl.ckaStOfV γv)).length ≤ 513 :=
    (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by norm_num)
  have hcur : (BitCodec.encode cur?).length ≤ 513 := encode_opt_pt_len_le hPt cur?
  have htcLen := encode_nat_len_le_124 htc60
  have h1 : 383 * (tc + 1) ≤ 383 * (2 * q + 7) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 381 * ((List.range (tc + 1)).map fun k =>
      match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤
      381 * ((q + 2) * 50000) := Nat.mul_le_mul_left _ hSkSum
  have hc : 383 * 2 + 381 * 50000 ≤ 2 ^ 28 := by norm_num
  have hc0 : 1 + 1 + 256 + 4096 + 1 + 383 * 7 + 513 + 513 + 124 + 381 * 50000 * 2 ≤ 2 ^ 28 * 2 := by
    norm_num
  calc
    1 + 1 + 256 + (BitCodec.encode (vs?.map fsSendStOfV)).length +
        (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map (Option.map fsRecvStOfV))).length +
        (BitCodec.encode (ReductionDsl.ckaStOfV γv)).length +
        (BitCodec.encode cur?).length + (BitCodec.encode tc).length
      ≤ 1 + 1 + 256 + 4096 + (1 + 383 * (tc + 1) + 381 * ((List.range (tc + 1)).map fun k =>
          match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum) + 513 + 513 + 124 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add_left hvsLen _) hvr) hcka) hcur) htcLen
    _ ≤ 1 + 1 + 256 + 4096 + (1 + 383 * (2 * q + 7) + 381 * ((q + 2) * 50000)) + 513 + 513 + 124 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left h1 1) h2) _) _) _) _
    _ = (383 * 2 + 381 * 50000) * q +
          (1 + 1 + 256 + 4096 + 1 + 383 * 7 + 513 + 513 + 124 + 381 * 50000 * 2) := by ring
    _ ≤ 2 ^ 28 * q + 2 ^ 28 * 2 := Nat.add_le_add (Nat.mul_le_mul_right q hc) hc0
    _ = 2 ^ 28 * (q + 2) := by ring
    _ ≤ 48 * ℓ + 2 ^ 28 * (q + 2) := Nat.le_add_left _ _

/-- `Fig8DFROutBound` arm 0 directly from `FsSendCtOK`. -/
theorem fig8DFROutBound_arm0_of_fsSendCtOK {ℓ w n q ep : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (t? : Option Pt) {ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (_hℓ : ℓ < 10 ^ 6) (hep : ep < 2 ^ 60) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hct : FsSendCtOK ℓ q n Pt ct) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ((ep, t?), ct))) := by
  rcases ct with ⟨i, ⟨bytes, tag⟩, salt⟩
  rcases hct.2 with ⟨hi, hlen⟩ | hans
  · exact fig8DFROutBound_arm0_of_ctLen t? hep hi hPt (by
      have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
      have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
      dsimp only at hlen; rw [h20] at hlen; rw [h26]; omega)
  · exact fig8DFROutBound_arm0_of_fsAnsCap t? hep hPt (by dsimp only [fsAnsCap] at hans; exact hans)

/-- `Fig8DFROutBound` arm 1 on `some (.inr (ep, (i, msg?)))` from `ep < 2 ^ 60`, `i < 2 ^ 192`,
and `FsRecvMsgOK` on `msg?`. -/
theorem fig8DFROutBound_arm1_of_fsRecvMsgOK {ℓ w n q ep i : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {msg? : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)}
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 192) (hm : ∀ m, msg? = some m → FsRecvMsgOK ℓ n Pt m) :
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inr (ep, (i, msg?)))))) := by
  dsimp only [Fig8DFROutBound]; rw [OuterDFCkaDFAdapters.fig8SmRTSer_bits_arm1_accepted_eq_fsRr]
  have hepL := encode_nat_len_le_124 hep; have hiL := encode_nat_len_le_of_lt_pow hi
  cases msg? with
  | none =>
      have henc : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
          (fun p => (lpubOfV p.1, p.2)) (.inr (i, none))))).length = 2 + (BitCodec.encode i).length + 1 := by
        change (true :: true :: (BitCodec.encode i ++ [false])).length = _
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
      rw [henc]
      have hc : 124 + (2 + (2 * 192 + 4) + 1) ≤ 2 ^ 26 := by norm_num
      omega
  | some m =>
      have hmL := hm m rfl; unfold FsRecvMsgOK at hmL
      have henc : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
          (fun p => (lpubOfV p.1, p.2)) (.inr (i, some m))))).length =
          2 + (BitCodec.encode i).length + 1 + (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length := by
        change (true :: true :: (BitCodec.encode i ++ (true :: BitCodec.encode (lpubOfV m.1, m.2)))).length = _
        simp only [List.length_cons, List.length_append]; omega
      rw [henc]
      have hc : 2 ^ 25 + 124 + 2 + (2 * 192 + 4) + 1 ≤ 2 ^ 26 := by norm_num
      omega

private theorem encode_lpub_len (pub : LibsignalMsgPublicPart) :
    (BitCodec.encode pub).length = (BitCodec.encode pub.pn).length +
      (BitCodec.encode pub.pqmsg).length + (BitCodec.encode pub.salt).length +
      (BitCodec.encode pub.addrs).length := by
  rcases pub with ⟨pn, pq, salt, addrs⟩
  change (BitCodec.encode (pn, pq, salt, addrs)).length = _
  simp only [encode_prod_length]; omega

/-- Unpacks `(BitCodec.encode (pub, m)).length ≤ sessSendMaxF8 ℓ`. -/
theorem sendMsg_unpack {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hK : Fits w (fsAuthCapK ℓ))
    (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (hpm : (BitCodec.encode (pub, m)).length ≤ sessSendMaxF8 ℓ) :
    FsSendMsgOK ℓ Pt (lpubV (ℓ := ℓ) (Pt := Pt) pub, m) ∧
    (lpubV (ℓ := ℓ) (Pt := Pt) pub).2.1.length ≤ fsSendByteCap ℓ ∧
    optBytesLen (lpubV (ℓ := ℓ) (Pt := Pt) pub).2.2.2 ≤ fsSendByteCap ℓ ∧
    Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) (lpubV (ℓ := ℓ) (Pt := Pt) pub) ∧
    Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) m := by
  have hSend : FsSendMsgOK ℓ Pt (lpubV (ℓ := ℓ) (Pt := Pt) pub, m) := by
    unfold FsSendMsgOK; rw [lpubOfV_lpubV]; exact hpm
  obtain ⟨hpq, had⟩ := trans_msg_bytes_le hSend
  have hCapK := sessSendMaxF8_le_fsAuthCapK ℓ
  have hpubLen : (BitCodec.encode pub).length ≤ sessSendMaxF8 ℓ := by
    rw [encode_prod_length] at hpm; dsimp only at hpm; omega
  rw [encode_lpub_len] at hpubLen
  have hpqSat := (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 pub.pqmsg ((by omega : _ ≤ _).trans hCapK)).2
  have hadSat : Sat (aEnc ℓ Pt) (.opt (B 32)) (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) pub.addrs := by
    cases hAd : pub.addrs with
    | none => trivial
    | some a =>
        rw [hAd, encode_option_some_len] at hpubLen
        exact (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 a (by omega)).2
  exact ⟨hSend, hpq.trans (by dsimp only [fsSendByteCap]; omega),
    had.trans (by dsimp only [fsSendByteCap]; omega),
    ⟨sat_u32 (by dsimp only [fsAuthCapK]; omega) pub.pn, hpqSat,
      sat_bv256 (by dsimp only [fsAuthCapK]; omega) _, hadSat⟩,
    sat_plain (by dsimp only [fsAuthCapK]; omega) m⟩

/-- Unpacks incoming `(hdr, c)` with `(BitCodec.encode (hdr, c)).length ≤ sessQueryMaxF8 ℓ n`. -/
theorem recvCt_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hIn : Fits w (fsAuthCapIn ℓ n)) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hEpW : Fits w c.1.1) (hIdxW : Fits w c.2.1) (hEp60 : c.1.1 < 2 ^ 60) (hIdx60 : c.2.1 < 2 ^ 60)
    (hLen : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n) :
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).1 < 2 ^ 60 ∧ c.1.1 < 2 ^ 60 ∧
    LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl
      ((c.1.1, c.1.2), lctV (ℓ := ℓ) (Pt := Pt) c.2) := by
  obtain ⟨hserEnc, _, hlctSat⟩ := fig8Ct_in_unpack hIn c hEpW hIdxW hLen
  have hserB : c.2.2.1.1.length ≤ fsRecvByteCap ℓ n := by
    rw [bv8List_encode_length] at hserEnc; dsimp only [fsRecvByteCap, sessQueryMaxF8] at hserEnc ⊢; omega
  have hhdrSat : Sat (aEnc ℓ Pt) fig8HdrT (ofCaps (fsAuthCapK ℓ) 0 (maxWNat w) fig8HdrT) (c.1.1, c.1.2) := by
    refine ⟨le_maxWNat_of_fits hEpW, ?_⟩; dsimp only [ofCaps, fig8HdrT]
    cases c.1.2 with
    | none => exact trivial
    | some p0 => exact sat_pt_of_len (fun p => (hPt p).trans (by dsimp only [fsAuthCapK]; omega)) p0
  exact ⟨hserB, hIdx60, hEp60, hhdrSat, hlctSat⟩

/-- Converts `FsSendMsgOK` into `FsRecvMsgOK`. -/
theorem fsRecvMsgOK_of_send {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ} (hm : FsSendMsgOK ℓ Pt m) :
    FsRecvMsgOK ℓ n Pt m := by
  unfold FsSendMsgOK at hm; unfold FsRecvMsgOK; dsimp only [sessSendMaxF8] at hm; omega

/-- Converts `pv.2.1.length + optBytesLen pv.2.2.2 ≤ fsRecvByteCap ℓ n + 8` into `FsRecvMsgOK`. -/
theorem fsRecvMsgOK_of_bytes_sum {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote} {pl : Plain ℓ}
    (hsum : pv.2.1.length + optBytesLen pv.2.2.2 ≤ fsRecvByteCap ℓ n + 8) :
    FsRecvMsgOK ℓ n Pt (pv, pl) := by
  rcases pv with ⟨pn, pq, sv, addrs⟩; unfold FsRecvMsgOK; dsimp only at hsum ⊢
  rw [encode_prod_length]; dsimp only [lpubOfV]
  rw [encode_lpub_len]; dsimp only
  have hpl : (BitCodec.encode pl).length = 8 * ℓ := aEnc_plain_len (Pt := Pt) pl
  have hpn : (BitCodec.encode pn).length = 32 := aEnc_bv_len_u32 (ℓ := ℓ) (Pt := Pt) pn
  have hsv : (BitCodec.encode (ReductionDsl.salt32OfV sv)).length = 256 := by
    rw [encode_salt32OfV]; exact aEnc_bv_len_bv256 (ℓ := ℓ) (Pt := Pt) sv
  have hpq : (BitCodec.encode pq).length = 9 * pq.length + 1 := bv8List_encode_length pq
  have had : (BitCodec.encode addrs).length ≤ 9 * optBytesLen addrs + 2 := by
    cases addrs with
    | none => simp [optBytesLen, encode_option_none_len]
    | some a =>
      have hba := bv8List_encode_length a
      rw [encode_option_some_len]; dsimp only [optBytesLen]; omega
  have h9 : 9 * fsRecvByteCap ℓ n ≤ 2 * n + 36 * ℓ + 2 ^ 22 := Nat.mul_div_le _ 9
  have hc : 2 ^ 22 + 9 * 8 + 32 + 1 + 256 + 2 ≤ 2 ^ 25 := by norm_num
  omega

/-- Extracts byte-length bounds `≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23` from `FsRecvMsgOK`. -/
theorem fsRecvMsgOK_bytes_le {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ} (hm : FsRecvMsgOK ℓ n Pt m) :
    m.1.2.1.length ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 ∧
    optBytesLen m.1.2.2.2 ≤ fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23 := by
  rcases m with ⟨⟨pn, pq, sv, addrs⟩, pl⟩; unfold FsRecvMsgOK at hm; dsimp only at hm ⊢
  rw [encode_prod_length] at hm; dsimp only [lpubOfV] at hm
  rw [encode_lpub_len] at hm; dsimp only at hm
  have hdiv : 2 * n + 36 * ℓ + 2 ^ 22 ≤ 9 * fsRecvByteCap ℓ n + 8 := by
    have := Nat.div_add_mod (2 * n + 36 * ℓ + 2 ^ 22) 9
    have := Nat.mod_lt (2 * n + 36 * ℓ + 2 ^ 22) (by decide : 0 < 9)
    dsimp only [fsRecvByteCap]; omega
  have hc25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have hc23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  refine ⟨by have := bv8List_encode_length pq; rw [hc25] at hm; rw [hc22] at hdiv; rw [hc23]; omega, ?_⟩
  cases hAd : addrs with
  | none => simp [optBytesLen]
  | some a =>
      have hpq := bv8List_encode_length pq
      have ha := bv8List_encode_length a
      rw [hAd, encode_option_some_len, hc25] at hm
      dsimp only [optBytesLen]; rw [hc22] at hdiv; rw [hc23]; omega

/-- Unpacks `outerDFQinOf` on `.tr` (`tq = .inl (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))`). -/
theorem outerDFQin_tr_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hK : Fits w (fsAuthCapK ℓ)) (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ)
    (rOpt : Option (BitVec 256))
    (hQin : outerDFQinOf Pt ℓ w n (.inl (.inl (.inl (.inl (.inl (p, (pub, m), rOpt))))))) :
    FsSendMsgOK ℓ Pt (lpubV (ℓ := ℓ) (Pt := Pt) pub, m) ∧
    (lpubV (ℓ := ℓ) (Pt := Pt) pub).2.1.length ≤ fsSendByteCap ℓ ∧
    optBytesLen (lpubV (ℓ := ℓ) (Pt := Pt) pub).2.2.2 ≤ fsSendByteCap ℓ ∧
    Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) (lpubV (ℓ := ℓ) (Pt := Pt) pub) ∧
    Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) m := by
  have hfit : (BitCodec.encode ((.inl (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) :
      (Fig8DFG Pt ℓ).Domain)).length ≤ sessSendMaxF8 ℓ := hQin.2.1
  simp only [encode_sum_inl, List.length_cons, encode_prod_length] at hfit
  exact sendMsg_unpack hK pub m (by simp only [encode_prod_length]; omega)

/-- Unpacks `outerDFQinOf` on `.dl` (`tq = .inl (.inl (.inl (.inr (p, c))))`). -/
theorem outerDFQin_dl_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hIn : Fits w (fsAuthCapIn ℓ n)) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (p : Party) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hQin : outerDFQinOf Pt ℓ w n (.inl (.inl (.inl (.inr (p, c)))))) :
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).1 < 2 ^ 60 ∧ c.1.1 < 2 ^ 60 ∧
    LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl
      ((c.1.1, c.1.2), lctV (ℓ := ℓ) (Pt := Pt) c.2) := by
  have hfit : (BitCodec.encode ((.inl (.inl (.inl (.inr (p, c))))) :
      (Fig8DFG Pt ℓ).Domain)).length ≤ sessQueryMaxF8 ℓ n := hQin.2.1
  simp only [encode_sum_inl, encode_sum_inr, List.length_cons] at hfit
  rw [encode_prod_length] at hfit; dsimp only at hfit
  exact recvCt_unpack hIn hPt c hQin.1.2.1.1 hQin.1.2.2.1 hQin.2.2.2.1.1 hQin.2.2.2.2.1 (by omega)

/-- Unpacks `outerDFQinOf` on `.ij` (`tq = .inl (.inl (.inr (p, c)))`). -/
theorem outerDFQin_ij_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hIn : Fits w (fsAuthCapIn ℓ n)) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (p : Party) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hQin : outerDFQinOf Pt ℓ w n (.inl (.inl (.inr (p, c))))) :
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
    (lctV (ℓ := ℓ) (Pt := Pt) c.2).1 < 2 ^ 60 ∧ c.1.1 < 2 ^ 60 ∧
    LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .ij
      ((c.1.1, c.1.2), lctV (ℓ := ℓ) (Pt := Pt) c.2) := by
  have hfit : (BitCodec.encode ((.inl (.inl (.inr (p, c)))) :
      (Fig8DFG Pt ℓ).Domain)).length ≤ sessQueryMaxF8 ℓ n := hQin.2.1
  simp only [encode_sum_inl, encode_sum_inr, List.length_cons] at hfit
  rw [encode_prod_length] at hfit; dsimp only at hfit
  exact recvCt_unpack hIn hPt c hQin.1.2.1.1 hQin.1.2.2.1 hQin.2.2.2.1.1 hQin.2.2.2.2.1 (by omega)

/-- Unpacks `outerDFQinOf` on `.df` (`tq = .inr (p, c0, c1)`). -/
theorem outerDFQin_df_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hIn : Fits w (fsAuthCapIn ℓ n)) (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (p : Party) (c0 c1 : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hQin : outerDFQinOf Pt ℓ w n (.inr (p, c0, c1))) :
    ((lctV (ℓ := ℓ) (Pt := Pt) c0.2).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      (lctV (ℓ := ℓ) (Pt := Pt) c0.2).1 < 2 ^ 60 ∧ c0.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl
        ((c0.1.1, c0.1.2), lctV (ℓ := ℓ) (Pt := Pt) c0.2)) ∧
    ((lctV (ℓ := ℓ) (Pt := Pt) c1.2).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      (lctV (ℓ := ℓ) (Pt := Pt) c1.2).1 < 2 ^ 60 ∧ c1.1.1 < 2 ^ 60 ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl
        ((c1.1.1, c1.1.2), lctV (ℓ := ℓ) (Pt := Pt) c1.2)) := by
  have hfit : (BitCodec.encode ((.inr (p, c0, c1)) :
      (Fig8DFG Pt ℓ).Domain)).length ≤ sessQueryMaxF8 ℓ n := hQin.2.1
  simp only [encode_sum_inr, List.length_cons] at hfit
  rw [encode_prod_length, encode_prod_length] at hfit; dsimp only at hfit
  exact ⟨recvCt_unpack hIn hPt c0 hQin.1.2.1.1.1 hQin.1.2.1.2.1 hQin.2.2.2.1.1.1 hQin.2.2.2.1.2.1 (by omega),
    recvCt_unpack hIn hPt c1 hQin.1.2.2.1.1 hQin.1.2.2.2.1 hQin.2.2.2.2.1.1 hQin.2.2.2.2.2.1 (by omega)⟩

end RouterAndInvariants

/-! ## §3. Shared Multi-Session Pure & Monadic Helpers -/

section SharedHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "lRE0" => liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation "SOKw" => SessOK w (aEnc ℓ Pt) Ans Wd
local notation "fsOps" B0:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "fsPB" B0:arg => fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "fsMapCtx" Γ:arg => mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation "fsHdrTy" => ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "fsHdrCtTy" => ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "fsDFBucketHsTy" => fsMultiDFBucketHsTy (BitVec 256)
  (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
  (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private theorem fsOp_aux {B0 : ℕ} (o : CKAOp) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {a : Expr (fsOps B0) Γ ((fsOps B0).dom o)} {P : Env (fsMapCtx Γ) → Prop} {Ba Bop : ℕ}
    (ha : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) a)) (fun _ _ => True) Ba)
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hop : SOKw (fun ρ : Env [mapTy (fSortCKA ℓ Pt) ((fsOps B0).dom o), .prod IdKey IdKey] =>
      envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE0 ((fsPB B0).opMacro o)) (fun _ _ => True) Bop) :
    SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) (.op o a))) (fun _ _ => True) (Ba + Bop) :=
  (pureAux_op (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (fsPB B0) o ha
    (fun ρ _ hp _ => by simp only [envHd_cons, envTl_cons]; exact hAux ρ hp) hop).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

private theorem foldScanEqI_sessOK {B0 L pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM) (hL : Fits w L)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {eT aT : Ty (prngSigAt ℓ Pt)} {P : Env (fsMapCtx Γ) → Prop}
    (lE : Expr (fsOps B0) Γ (.list eT)) (ikE : Expr (fsOps B0) Γ (.base .i))
    (zE : Expr (fsOps B0) (.prod (.list eT) (.base .i) :: Γ) aT)
    (kE1 kE2 : Expr (fsOps B0) (eT :: aT :: .prod (.list eT) (.base .i) :: Γ) (.base .i))
    (hitE missE : Expr (fsOps B0) (eT :: aT :: .prod (.list eT) (.base .i) :: Γ) aT)
    {Bl Bi : ℕ} (Inv : ℕ → (mapTy (fSortCKA ℓ Pt) aT).denote → Prop)
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hl : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) lE)) (fun _ _ => True) Bl)
    (hik : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) ikE)) (fun _ _ => True) Bi)
    (hz : SOKw (fun ρ' : Env (fsMapCtx (.prod (.list eT) (.base .i) :: Γ)) => P (envTl ρ') ∧ True ∧ True)
      (lRE0 (compilePureAuxExpr (fsPB B0) zE)) (fun _ y => Inv 0 y) 0)
    (hk1 : ∀ j < L, SOKw (fun ρ'' : Env (fsMapCtx (eT :: aT :: .prod (.list eT) (.base .i) :: Γ)) =>
        (P (envTl (envTl (envTl ρ''))) ∧ True ∧ True) ∧ True ∧ Inv j (envHd (envTl ρ'')))
      (lRE0 (compilePureAuxExpr (fsPB B0) kE1)) (fun _ _ => True) 0)
    (hk2 : ∀ j < L, SOKw (fun ρ'' : Env (fsMapCtx (eT :: aT :: .prod (.list eT) (.base .i) :: Γ)) =>
        (P (envTl (envTl (envTl ρ''))) ∧ True ∧ True) ∧ True ∧ Inv j (envHd (envTl ρ'')))
      (lRE0 (compilePureAuxExpr (fsPB B0) kE2)) (fun _ _ => True) 0)
    (hhit : ∀ j < L, SOKw (fun ρ'' : Env (fsMapCtx (eT :: aT :: .prod (.list eT) (.base .i) :: Γ)) =>
        (P (envTl (envTl (envTl ρ''))) ∧ True ∧ True) ∧ True ∧ Inv j (envHd (envTl ρ'')))
      (lRE0 (compilePureAuxExpr (fsPB B0) hitE)) (fun _ y => Inv (j + 1) y) 0)
    (hmiss : ∀ j < L, SOKw (fun ρ'' : Env (fsMapCtx (eT :: aT :: .prod (.list eT) (.base .i) :: Γ)) =>
        (P (envTl (envTl (envTl ρ''))) ∧ True ∧ True) ∧ True ∧ Inv j (envHd (envTl ρ'')))
      (lRE0 (compilePureAuxExpr (fsPB B0) missE)) (fun _ y => Inv (j + 1) y) 0) :
    SOKw P (lRE0 (compilePureAuxExpr (fsPB B0)
      (.letE (.pair lE ikE) (.foldrB L (.fst .v0) zE (.ite (.op (O := fsOps B0) CKAOp.eqI (.pair kE1 kE2)) hitE missE)))))
      (fun _ y => ∃ n ≤ L, Inv n y) ((Bl + Bi) + L * 3250000) := by
  let P₁ : Env (fsMapCtx (.prod (.list eT) (.base .i) :: Γ)) → Prop := fun ρ' => P (envTl ρ') ∧ True ∧ True
  refine (liftReE_letE (Qb := fun _ y => ∃ n ≤ L, Inv n y) (liftReE_pair hl hik)
    (liftReE_foldrB L (ElemOK := fun _ _ => True) (Inv := fun _ n y => Inv n y) hL
      (fun _ hj => fits_mono hj hL)
      ((liftReE_fst (liftReE_var P₁ .zero)).conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
      hz fun j hj => by
        have hEqI := (fsOp_aux (B0 := B0) CKAOp.eqI (a := .pair kE1 kE2)
          ((liftReE_pair (hk1 j hj) (hk2 j hj)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          (fun ρ'' hp => by rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons]; exact hAux _ hp.1.1)
          hOps.eqI).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
        exact (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) hEqI
          (hhit j hj) (hmiss j hj)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `tableLookupE L tblE ikE` on `fsPureAuxBundle`: scans at most `L` entries (`L * 3250000` work). -/
theorem tableLookupE_sessOK {B0 L pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM) (hL : Fits w L)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (fsMapCtx Γ) → Prop}
    (tblE : Expr (fsOps B0) Γ (.list (.prod (.base .i) (.base .k))))
    (ikE : Expr (fsOps B0) Γ (.base .i)) {Bt Bi : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (htbl : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) tblE)) (fun _ _ => True) Bt)
    (hik : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) ikE)) (fun _ _ => True) Bi) :
    SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) (tableLookupE L tblE ikE))) (fun _ _ => True)
      ((Bt + Bi) + L * 3250000) :=
  (foldScanEqI_sessOK hOps hL tblE ikE .none (.snd .v2) (.fst .v0) (.some (.snd .v0)) .v1
    (fun _ _ => True) hAux htbl hik
    ((liftReE_none _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun _ _ => (liftReE_snd (liftReE_var _ (.succ (.succ .zero)))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun _ _ => (liftReE_fst (liftReE_var _ .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun _ _ => (liftReE_some (liftReE_snd (liftReE_var _ .zero))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun _ _ => (liftReE_var _ (.succ .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

/-- `sessionsMemE L sesE ikE` on `fsPureAuxBundle`: scans at most `L` entries (`L * 3250000` work). -/
theorem sessionsMemE_sessOK {B0 L pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM) (hL : Fits w L)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (fsMapCtx Γ) → Prop}
    (sesE : Expr (fsOps B0) Γ (.list (.base CKASort.i))) (ikE : Expr (fsOps B0) Γ (.base CKASort.i))
    {Bs Bi : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hses : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) sesE)) (fun _ _ => True) Bs)
    (hik : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) ikE)) (fun _ _ => True) Bi) :
    SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) (sessionsMemE L sesE ikE))) (fun _ _ => True)
      ((Bs + Bi) + L * 3250000) :=
  (foldScanEqI_sessOK hOps hL sesE ikE (.bool false) .v0 (.snd .v2) (.bool true) .v1
    (fun _ _ => True) hAux hses hik
    ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun _ _ => (liftReE_var _ .zero).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun _ _ => (liftReE_snd (liftReE_var _ (.succ (.succ .zero)))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun _ _ => (liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun _ _ => (liftReE_var _ (.succ .zero)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

/-- `sessionsIdxOfE L sesE ikE` on `fsPureAuxBundle`: returns an index `≤ L` in `L * 3250000` work! -/
theorem sessionsIdxOfE_sessOK {B0 L pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM) (hL : Fits w L)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (fsMapCtx Γ) → Prop}
    (sesE : Expr (fsOps B0) Γ (.list (.base CKASort.i))) (ikE : Expr (fsOps B0) Γ (.base CKASort.i))
    {Bs Bi : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hses : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) sesE)) (fun _ _ => True) Bs)
    (hik : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) ikE)) (fun _ _ => True) Bi) :
    SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) (sessionsIdxOfE L sesE ikE))) (fun _ idx => idx ≤ L)
      ((Bs + Bi) + L * 3250000) := by
  have h0 : Fits w 0 := Nat.two_pow_pos w; have h1 : Fits w 1 := Nat.one_lt_two_pow (Nat.ne_of_gt hw0)
  exact (foldScanEqI_sessOK hOps hL sesE ikE (.nat 0) .v0 (.snd .v2) (.nat 0) (.add .v1 (.nat 1))
    (fun k y => y ≤ k) hAux hses hik
    ((liftReE_nat _ 0 h0).conseq (fun _ h => h) (fun _ _ _ hy => by rw [hy]) le_rfl)
    (fun _ _ => (liftReE_var _ .zero).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun _ _ => (liftReE_snd (liftReE_var _ (.succ (.succ .zero)))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun _ _ => (liftReE_nat _ 0 h0).conseq (fun _ h => h) (fun _ _ _ hy => by rw [hy]; exact Nat.zero_le _) le_rfl)
    (fun j hj => (liftReE_add (liftReE_var _ (.succ .zero)) (liftReE_nat _ 1 h1)
      (fun _ _ _ hp ha hb => by
        rw [env_get_succ, env_get_zero] at ha; rw [hb]
        exact fits_mono ((Nat.add_le_add_right (ha ▸ hp.2.2) 1).trans hj) hL)).conseq
      (fun _ h => h) (fun _ _ hp ⟨_, _, ha, hb, hy⟩ => by
        rw [env_get_succ, env_get_zero] at ha; rw [hy, hb]
        exact Nat.add_le_add_right (ha ▸ hp.2.2) 1) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ ⟨k, hk, hy⟩ => hy.trans hk) le_rfl

/-- `sessionsLenE L sesE` on `fsPureAuxBundle`: returns length `≤ L` in **`0`** work! -/
theorem sessionsLenE_sessOK {B0 L : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (fsMapCtx Γ) → Prop} (sesE : Expr (fsOps B0) Γ (.list (.base CKASort.i))) {Bs : ℕ}
    (hses : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) sesE)) (fun _ _ => True) Bs) :
    SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) (sessionsLenE L sesE))) (fun _ len => len ≤ L) Bs := by
  have h0 : Fits w 0 := Nat.two_pow_pos w; have h1 : Fits w 1 := Nat.one_lt_two_pow (Nat.ne_of_gt hw0)
  exact (liftReE_foldrB (u := .nat) (Bf := 0) L (ElemOK := fun _ _ => True)
    (Inv := fun _ k (y : ℕ) => y ≤ k) hL (fun _ hj => fits_mono hj hL)
    (hses.conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    ((liftReE_nat P 0 h0).conseq (fun _ h => h) (fun _ _ _ hy => by subst hy; omega) le_rfl) fun j hj =>
      (liftReE_add (B₁ := 0) (B₂ := 0) (liftReE_var _ (.succ .zero)) (liftReE_nat _ 1 h1)
        (fun _ _ _ hp ha hb => by
          rw [env_get_succ, env_get_zero] at ha; rw [hb]
          exact fits_mono ((Nat.add_le_add_right (ha ▸ hp.2.2) 1).trans hj) hL)).conseq
        (fun _ h => h) (fun _ _ hp ⟨_, _, ha, hb, hy⟩ => by
          rw [env_get_succ, env_get_zero] at ha; rw [hy, hb]
          exact Nat.add_le_add_right (ha ▸ hp.2.2) 1) le_rfl).conseq
    (fun _ h => h) (fun _ _ _ ⟨k, hk, hy⟩ => hy.trans hk) (by omega)

/-- `sessionsAppendOneE L sesE ikE` on `fsPureAuxBundle`: **`0`** extra work! -/
theorem sessionsAppendOneE_sessOK {B0 L : ℕ} (hL1 : Fits w (L + 1)) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (fsMapCtx Γ) → Prop} (sesE : Expr (fsOps B0) Γ (.list (.base CKASort.i)))
    (ikE : Expr (fsOps B0) Γ (.base CKASort.i)) {Bs Bi : ℕ}
    (hses : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) sesE)) (fun _ _ => True) Bs)
    (hik : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) ikE)) (fun _ _ => True) Bi) :
    SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) (sessionsAppendOneE L sesE ikE)))
      (fun _ _ => True) (Bs + Bi) := by
  have hL : Fits w L := fits_mono (Nat.le_succ L) hL1; have h1 : Fits w 1 := fits_mono (by omega) hL1
  exact (liftReE_foldrB (u := .list PtT) (Bf := 0) L (ElemOK := fun _ _ => True)
    (Inv := fun _ k (acc : List Pt) => acc.length = k + 1) hL (fun _ hj => fits_mono hj hL)
    (hses.conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    ((liftReE_cons hik (liftReE_nil P) (fun _ l _ hl => by subst hl; exact h1)).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, l, _, hl, hz⟩ => by rw [hz, hl]; rfl) (Nat.add_zero Bi).le)
    fun j hj => (liftReE_cons (B₁ := 0) (B₂ := 0) (liftReE_var _ .zero) (liftReE_var _ (.succ .zero))
      (fun _ l hp hl => by
        rw [env_get_succ, env_get_zero] at hl; rw [hl, hp.2.2]
        exact fits_mono (by omega) hL1)).conseq
      (fun _ h => h) (fun _ _ hp ⟨_, l, _, hl, hz⟩ => by
        rw [env_get_succ, env_get_zero] at hl; rw [hz, List.length_cons, hl, hp.2.2]) le_rfl).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- `fsTransFindE L trE hcE` on `fsPureAuxBundle`: scans at most `cntCap` entries (`0 * n` work!). -/
theorem fsTransFindE_sessOK {B0 L n cntCap pqB addrB : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (fsMapCtx Γ) → Prop}
    (trE : Expr (fsOps B0) Γ (.list (.prod .nat fsHdrCtTy))) (hcE : Expr (fsOps B0) Γ fsHdrCtTy) {Bt Bh : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (htr : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) trE))
      (fun _ (l : List (ℕ × ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote))) =>
        (List.take L l).length ≤ cntCap ∧ ∀ e ∈ List.take L l, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) Bt)
    (hhc : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) hcE))
      (fun _ (cval : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        cval.2.2.1.1.length ≤ fsRecvByteCap ℓ n) Bh) :
    SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) (fsTransFindE L trE hcE)))
      (fun _ _ => True) ((Bt + Bh) + cntCap * 375000000) := by
  let entT : Ty (prngSigAt ℓ Pt) := .prod .nat fsHdrCtTy
  let P₁ : Env (fsMapCtx (.prod (.list entT) fsHdrCtTy :: Γ)) → Prop := fun ρ' =>
    P (envTl ρ') ∧ ((List.take L (envHd ρ').1).length ≤ cntCap ∧
      ∀ e ∈ List.take L (envHd ρ').1, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) ∧
    (envHd ρ').2.2.2.1.1.length ≤ fsRecvByteCap ℓ n
  let P₂ : Env (fsMapCtx (entT :: .prod (.list entT) fsHdrCtTy :: Γ)) → Prop :=
    fun ρ'' => P₁ (envTl ρ'') ∧ (envHd ρ'').2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23
  have hc1 : SOKw P₂ (lRE0 (.snd (.var .zero)))
      (fun _ (a : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) => a.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) 0 :=
    (liftReE_snd (liftReE_var P₂ .zero)).conseq (fun _ h => h)
      (fun _ _ hp ⟨_, hp0, ha⟩ => by rw [env_get_zero] at hp0; subst hp0; subst ha; exact hp.2) le_rfl
  have hc2 : SOKw P₂ (lRE0 (.snd (.var (.succ .zero))))
      (fun _ (b : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) => b.2.2.1.1.length ≤ fsRecvByteCap ℓ n) 0 :=
    (liftReE_snd (liftReE_var P₂ (.succ .zero))).conseq (fun _ h => h)
      (fun _ _ hp ⟨_, hp0, hb⟩ => by rw [env_get_succ, env_get_zero] at hp0; subst hp0; subst hb; exact hp.1.2.2) le_rfl
  have hPred := (hdrCtEqE_sessOK (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (fsPB B0)
    (Γ := entT :: .prod (.list entT) fsHdrCtTy :: Γ) (c₁ := .snd .v0) (c₂ := .snd .v1) (P := P₂)
    (EqTPre := fun _ _ aux => aux = (idOf .A, idOf .B))
    (EqEPre := fun (ct1 ct2 : (lctT (ℓ := ℓ) (Pt := Pt)).denote) _ =>
      min ct1.2.1.1.length ct2.2.1.1.length ≤ 2 ^ 24 ∧
      ct1.2.1.1.length ≤ fsRecvByteCap ℓ n + 2 ^ 24 ∧ ct2.2.1.1.length ≤ fsRecvByteCap ℓ n + 2 ^ 24)
    hc1 hc2 (fun _ _ _ _ _ (hp : P₂ _) _ _ _ _ => by rw [get_auxVar_cons, get_auxVar_cons]; exact hAux _ hp.1.1)
    (fun _ a _ _ ha _ => by
      have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
      have h24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
      have ha24 : a.2.2.1.1.length ≤ 2 ^ 24 := by rw [h23] at ha; rw [h24]; omega
      exact ⟨(Nat.min_le_left _ _).trans ha24, by omega, by omega⟩)
    hOps.eqT hOps.eqE).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  refine (liftReE_letE (Qb := fun _ y => ∀ x, y = some x → x.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23)
    (liftReE_pair htr hhc) (liftReE_findB L cntCap hL
      ((liftReE_fst (liftReE_var P₁ .zero)).conseq (fun _ h => h)
        (fun _ _ hp ⟨_, hp0, hl⟩ => by rw [env_get_zero] at hp0; subst hp0; subst hl; exact hp.2.1) le_rfl)
      hPred)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
  have hd : (2 : ℕ) ^ 24 / w ≤ 2 ^ 24 / 64 := Nat.div_le_div_left hw64 (by norm_num)
  have hc : (2 : ℕ) ^ 24 / 64 = 262144 := by norm_num
  have hper : 3250000 + (1377 * (2 ^ 24 / w) + 120000) ≤ 375000000 := by rw [hc] at hd; omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left cntCap hper) (Bt + Bh)).trans' (by omega)

private theorem foldr_step_sub {α : Type} (step : α → List α → List α)
    (hstep : ∀ x acc, step x acc = acc ∨ step x acc = x :: acc) : ∀ (xs : List α),
      (xs.foldr step []).length ≤ xs.length ∧ ∀ e ∈ xs.foldr step [], e ∈ xs
  | [] => ⟨le_rfl, fun _ h => nomatch h⟩
  | x :: xs => by
      rcases foldr_step_sub step hstep xs with ⟨ihL, ihM⟩
      rcases hstep x (xs.foldr step []) with h | h <;> simp only [List.foldr_cons, h]
      · exact ⟨ihL.trans (Nat.le_succ _), fun e he => List.mem_cons_of_mem x (ihM e he)⟩
      · exact ⟨Nat.succ_le_succ ihL, fun e he =>
          (List.mem_cons.mp he).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem x ∘ ihM e)⟩

/-- `fsTransFilterE L trE dropE` on `fsPureAuxBundle`: **`0`** extra work. -/
theorem fsTransFilterE_sessOK {B0 L cntCap : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    {P : Env (fsMapCtx Γ) → Prop} (trE : Expr (fsOps B0) Γ (.list (.prod .nat fsHdrCtTy)))
    (dropE : Expr (fsOps B0) Γ .nat) {Bt Bd : ℕ}
    (htr : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) trE))
      (fun _ (l : List (ℕ × ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote))) =>
        (List.take L l).length ≤ cntCap ∧ ∀ e ∈ List.take L l, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) Bt)
    (hdrop : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) dropE)) (fun _ _ => True) Bd) :
    SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) (fsTransFilterE L trE dropE)))
      (fun _ (l' : List (ℕ × ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote))) =>
        (List.take L l').length ≤ cntCap ∧ ∀ e ∈ List.take L l', e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23)
      (Bt + Bd) := by
  let entT : Ty (prngSigAt ℓ Pt) := .prod .nat fsHdrCtTy
  let bodyE : Expr (fsOps B0) (.prod (.list entT) .nat :: Γ) (.list entT) :=
    .foldrB L (.fst .v0) .nil (.ite (.not (.eqN (.fst .v0) (.snd .v2))) (.cons .v0 .v1) .v1)
  have hFold : SOKw (fun ρ' : Env (fsMapCtx (.prod (.list entT) .nat :: Γ)) =>
      P (envTl ρ') ∧ ((List.take L (envHd ρ').1).length ≤ cntCap ∧
        ∀ e ∈ List.take L (envHd ρ').1, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) ∧ True)
      (lRE0 (compilePureAuxExpr (fsPB B0) bodyE))
      (fun _ (l' : List (ℕ × ((ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote))) =>
        (List.take L l').length ≤ cntCap ∧ ∀ e ∈ List.take L l', e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) 0 :=
    pureAux_of_noOps (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (hw0 := hw0) (fsPB B0) bodyE
      (by dsimp [bodyE, ExprOps]; repeat constructor)
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨⟨l0, d0⟩, ρ0⟩
        dsimp only [bodyE, compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.v2, exprFitsW]
        refine ⟨hL, trivial, trivial, fun j _ hget => ⟨⟨trivial, trivial⟩, ?_⟩⟩
        split
        · refine ⟨trivial, trivial, fits_mono ?_ hL⟩
          have hj := (List.getElem?_eq_some_iff.mp hget).1
          have htk := List.length_take_le L l0
          have hsub := (foldr_step_sub (fun y acc => if (!decide (y.1 = d0)) = true then y :: acc else acc)
            (fun x acc => by by_cases hc : (!decide (x.1 = d0)) = true <;> simp [hc])
            (List.drop (j + 1) (List.take L l0))).1
          dsimp only [Expr.eval, Env.get_cons_succ, Env.get_cons_zero] at hj ⊢
          have : (List.drop (j + 1) (List.take L l0)).length + 1 ≤ L := by simp only [List.length_drop]; omega
          exact (Nat.add_le_add_right hsub 1).trans this
        · exact trivial)
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨⟨l0, d0⟩, ρ0⟩
        obtain ⟨_, ⟨hlen, hall⟩, _⟩ := hp'
        dsimp only [bodyE, compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.v2, Expr.eval]
        simp only [Env.get_cons_succ, Env.get_cons_zero]
        have hsub := foldr_step_sub (fun x acc => if (!decide (x.1 = d0)) = true then x :: acc else acc)
          (fun x acc => by by_cases hc : (!decide (x.1 = d0)) = true <;> simp [hc]) (List.take L l0)
        exact ⟨(List.length_take_le' L _).trans (hsub.1.trans hlen),
          fun e he => hall e (hsub.2 e (List.mem_of_mem_take he))⟩)
  exact (liftReE_letE (liftReE_pair htr hdrop) hFold).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le

/-- `rangeListC L` (`[L - 1, ..., 0]`) inside `SubstSrcOK` (**`0`** dynamic work). -/
theorem rangeListC_substSrcOK (stage la : Bool) (sIdx qep' qR B0 L : ℕ) (hL : Fits w L)
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (fsMapCtx Γ') u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    (hrWire : isWireOnly rExpr = true) : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := Γ') envMap rExpr P (rangeListC L)
      (fun ρ v => v.1.length = L ∧ (∀ k ∈ v.1, k < L) ∧ v.2 = rExpr.eval ρ) 0 :=
  .direct (rangeListBucketC_substOK stage la sIdx qep' qR B0 L hL envMap rExpr
    (noOpExpr_of_isWireOnly rExpr hrWire) (fun ρ _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) rExpr hrWire ρ))

omit [BitCodec Pt] in
/-- Pointwise evaluation upper bound for `unliftMultiVRE` / `unliftMultiDFVRE`. -/
theorem unliftMultiDFVRE_eval_props {B0 L tc skipCap : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (vRE : Expr (fsOps B0) Γ (.tbl (.opt (.sum (.base .rs) .nat)))) (rngE : Expr (fsOps B0) Γ (.list .nat))
    (ρ : Env (fsMapCtx Γ))
    (hvNat : ∀ e rs, ((compilePureAuxExpr (fsPB B0) vRE).eval ρ) e = some (.inl rs) →
      rs.2.1 < 2 ^ 60 ∧ ∀ p ∈ rs.2.2, p.1 < 2 ^ 60)
    (hvNone : ∀ e > tc, ((compilePureAuxExpr (fsPB B0) vRE).eval ρ) e = none)
    (hvSk : ((List.range (tc + 1)).map fun e =>
      match ((compilePureAuxExpr (fsPB B0) vRE).eval ρ) e with | some (.inl rs) => rs.2.2.length | _ => 0).sum ≤ skipCap) :
    let vrTbl := (compilePureAuxExpr (fsPB B0) (unliftMultiDFVRE L vRE rngE)).eval ρ
    (∀ e > tc, vrTbl e = none) ∧ (∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) →
      ri < 2 ^ 60 ∧ ∀ p ∈ sk, p.1 < 2 ^ 60) ∧
    ((List.range (tc + 1)).map fun k => match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ skipCap := by
  intro vrTbl
  let vR0 := (compilePureAuxExpr (fsPB B0) vRE).eval ρ
  let rng0 := ((compilePureAuxExpr (fsPB B0) rngE).eval ρ).take L
  let step : ℕ → (ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) → ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote :=
    fun t acc x => if x = t then match vR0 t with | some (.inl rs) => some rs | _ => none else acc x
  have hSub : ∀ (xs : List ℕ) (k : ℕ), xs.foldr step (fun _ => none) k = none ∨
      ∃ rs, vR0 k = some (.inl rs) ∧ xs.foldr step (fun _ => none) k = some rs := by
    intro xs k; induction xs with
    | nil => exact Or.inl rfl
    | cons t tl ih =>
        dsimp only [List.foldr_cons, step]; by_cases hkt : k = t
        · subst hkt; simp only [↓reduceIte]; rcases hv : vR0 k with _ | (rs | _)
          · exact Or.inl rfl
          · exact Or.inr ⟨rs, rfl, rfl⟩
          · exact Or.inl rfl
        · simp only [hkt, ↓reduceIte]; exact ih
  have hEqTbl : vrTbl = rng0.foldr step (fun _ => none) := by
    funext x
    simp only [vrTbl, unliftMultiDFVRE, unliftMultiDFEntryE, compilePureAuxExpr, mapVarAux, Expr.v0,
      Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ, vR0, rng0, step]
    generalize List.take L ((compilePureAuxExpr (fsPB B0) rngE).eval ρ) = xs
    induction xs generalizing x with
    | nil => rfl
    | cons t tl ih =>
        dsimp only [List.foldr_cons]; by_cases hxt : x = t
        · subst hxt; simp only [↓reduceIte]; rcases (compilePureAuxExpr (fsPB B0) vRE).eval ρ x with _ | (_ | _) <;> rfl
        · simp only [hxt, ↓reduceIte]; exact ih x
  refine ⟨fun e he => ?_, fun k _ rck ri sk hk => ?_, ?_⟩
  · rw [hEqTbl]; rcases hSub rng0 e with h | ⟨rs, hrs, _⟩
    · exact h
    · dsimp only [vR0] at hrs; rw [hvNone e he] at hrs; cases hrs
  · rw [hEqTbl] at hk; rcases hSub rng0 k with h | ⟨rs, hrs, htbl⟩
    · rw [h] at hk; cases hk
    · rw [htbl] at hk; cases Option.some.inj hk; exact hvNat k _ hrs
  · refine (List.sum_le_sum fun k _ => ?_).trans hvSk
    rw [hEqTbl]; rcases hSub rng0 k with h | ⟨⟨rck, ri, sk⟩, hrs, htbl⟩
    · rw [h]; exact Nat.zero_le _
    · dsimp only [vR0] at hrs; rw [htbl, hrs]

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
/-- Note `unliftMultiVRE` and `unliftMultiDFVRE` are definitionally equal! -/
theorem unliftMultiVRE_eq_df {B0 L : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (vRE : Expr (fsOps B0) Γ (.tbl (.opt (.sum (.base .rs) .nat)))) (rngE : Expr (fsOps B0) Γ (.list .nat)) :
    unliftMultiVRE L vRE rngE = unliftMultiDFVRE L vRE rngE := rfl

/-- `exprFitsW` of `unliftMultiDFVRE L vRE rngE` under `Fits w L` (`0` work!). -/
theorem exprFitsW_unliftMultiDFVRE {B0 L : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    (vRE : Expr (fsOps B0) Γ (.tbl (.opt (.sum (.base .rs) .nat)))) (rngE : Expr (fsOps B0) Γ (.list .nat))
    (ρ : Env (fsMapCtx Γ))
    (hv : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPB B0) vRE) ρ)
    (hr : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPB B0) rngE) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPB B0) (unliftMultiDFVRE L vRE rngE)) ρ := by
  dsimp only [unliftMultiDFVRE, unliftMultiDFEntryE, compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.v2, exprFitsW]
  refine ⟨⟨hv, hr⟩, hL, trivial, trivial, fun _ _ _ => ⟨trivial, trivial, ⟨trivial, trivial⟩, ?_⟩⟩
  split; · exact trivial
  · exact ⟨trivial, by split <;> exact trivial⟩

/-- `exprFitsW` of `anyExtMultiDFVRE L vRE rngE` under `Fits w L` (`0` work!). -/
theorem exprFitsW_anyExtMultiDFVRE {B0 L : ℕ} (hL : Fits w L) {Γ : List (Ty (prngSigAt ℓ Pt))}
    (vRE : Expr (fsOps B0) Γ (.tbl (.opt (.sum (.base .rs) .nat)))) (rngE : Expr (fsOps B0) Γ (.list .nat))
    (ρ : Env (fsMapCtx Γ))
    (hv : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPB B0) vRE) ρ)
    (hr : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPB B0) rngE) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPB B0) (anyExtMultiDFVRE L vRE rngE)) ρ := by
  dsimp only [anyExtMultiDFVRE, isExtMultiDFEntryE, orE, compilePureAuxExpr, mapVarAux, Expr.v0, Expr.v1, Expr.v2, exprFitsW]
  refine ⟨⟨hv, hr⟩, hL, trivial, trivial, fun _ _ _ => ⟨⟨⟨trivial, trivial⟩, ?_⟩, by split <;> exact trivial⟩⟩
  split; · exact trivial
  · exact ⟨trivial, by split <;> exact trivial⟩

/-- `exprFitsW` of `postLeakDFBucketE tL ctxE` (`0` work!). -/
theorem exprFitsW_postLeakDFBucketE {B0 : ℕ} (tL : Option ℕ) (htL : ∀ l, tL = some l → Fits w l)
    {vpT : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (ctxE : Expr (fsOps B0) Γ (cGsTy vpT)) (ρ : Env (fsMapCtx Γ))
    (hctx : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPB B0) ctxE) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPB B0) (postLeakDFBucketE tL ctxE)) ρ := by
  rcases tL with _ | l <;>
    dsimp only [postLeakDFBucketE, cGsTL, ltOptE, CryptoGames.SM.leN, optNatLit, compilePureAuxExpr, exprFitsW, Expr.eval]
  · refine ⟨hctx, ?_⟩; split; exact trivial; exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  · refine ⟨hctx, ?_⟩; split; exact trivial; exact ⟨⟨htL l rfl, trivial⟩, trivial, trivial, trivial⟩

/-- `isHonestHdrMultiDFBucketE hE hdrE` on `fsPureAuxBundle`: at most 1 `CKAOp.eqT` (`3250000` work). -/
theorem isHonestHdrMultiDFBucketE_sessOK {B0 pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (fsMapCtx Γ) → Prop}
    (hE : Expr (fsOps B0) Γ fsDFBucketHsTy) (hdrE : Expr (fsOps B0) Γ fsHdrTy) {Bh Bd : ℕ}
    (hAux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) hE)) (fun _ _ => True) Bh)
    (hhdr : SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) hdrE)) (fun _ _ => True) Bd) :
    SOKw P (lRE0 (compilePureAuxExpr (fsPB B0) (isHonestHdrMultiDFBucketE hE hdrE)))
      (fun _ _ => True) ((Bh + Bd) + 3250000) := by
  let ceT : Ty (prngSigAt ℓ Pt) := .prod (.base CKASort.t) (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt .nat)))
  let P₁ : Env (fsMapCtx (.prod fsDFBucketHsTy fsHdrTy :: Γ)) → Prop := fun ρ' => P (envTl ρ') ∧ True ∧ True
  let P₂ : Env (fsMapCtx (.base CKASort.t :: .prod fsDFBucketHsTy fsHdrTy :: Γ)) → Prop := fun ρ'' => P₁ (envTl ρ'') ∧ True
  let P₃ : Env (fsMapCtx (ceT :: .base CKASort.t :: .prod fsDFBucketHsTy fsHdrTy :: Γ)) → Prop := fun ρ''' => P₂ (envTl ρ''') ∧ True
  have hEqT := (fsOp_aux (B0 := B0) CKAOp.eqT
    (a := (.pair (.fst .v0) .v1 : Expr (fsOps B0) (ceT :: .base CKASort.t :: .prod fsDFBucketHsTy fsHdrTy :: Γ) _))
    ((liftReE_pair (liftReE_fst (liftReE_var P₃ .zero)) (liftReE_var P₃ (.succ .zero))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun ρ''' hp => by rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons]; exact hAux _ hp.1.1.1)
    hOps.eqT).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hCase2 := (liftReE_caseOpt
    ((liftReE_tget (liftReE_fst (liftReE_fst (liftReE_var P₂ (.succ .zero))))
      (liftReE_fst (liftReE_snd (liftReE_var P₂ (.succ .zero))))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
    ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)) hEqT).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hCase1 := (liftReE_caseOpt ((liftReE_snd (liftReE_snd (liftReE_var P₁ .zero))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
    ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)) hCase2).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  exact (liftReE_letE (Qb := fun _ _ => True) (liftReE_pair hh hhdr) hCase1).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end SharedHelpers

end Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK
