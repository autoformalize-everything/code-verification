/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK  -- proof-setup: allow-public-import FsHooksSubstSOK, fsPureLite, and fsMultiOpCerts_deliverEC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK  -- proof-setup: allow-public-import FsHookStepInv appears in exported hook-bundle signatures
public import Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK  -- proof-setup: allow-public-import shared fsRouterMacroQBudget and routerQueryCert_concrete_u
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import hooksFSMultiDFBucketPaperModeC and bucket init helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fsQC appears in exported RouterQueryCert and FsHooksSubstSOK signatures
public import Computational.Proofs.WordRAM.Session.RouterMacroCerts  -- proof-setup: allow-public-import RouterHooks, Shp, and maxWNat appear in exported router helper signatures
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOK  -- proof-setup: allow-public-import RouterBoundedInv and routerQueryMacroBudgetOfKd appear in exported signatures
import Computational.Proofs.WordRAM.ProofLibBridge
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.RedFSAuthBody

/-!
# Leaf `#59` (`SESS-ODF-9`, `B_fs_u`): Bucket Hook `SubstSrcOK` & Router Certificates (`OuterDFFsUBucketHooksSOK`)

**Not trusted.** Provides the bucket-mode hook certificates, concrete `#59` router certificates,
and real-hook `FsHooksSubstSOK` instantiations for `#59` (`B_fs_u`), sharing common multi-FS
combinators from `OuterDFFsRouterSOK`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (healedByE ltOptE orE senderOfE validGuessE)
open CryptoGames.SM.Construction (fsMultiDFBucketEsTy fsMultiDFBucketHsBook fsMultiDFBucketHsCache
  fsMultiDFBucketHsEmptyE fsMultiDFBucketHsLfWin fsMultiDFBucketHsMk fsMultiDFBucketHsSessionsTbl
  fsMultiDFBucketHsSetCache fsMultiDFBucketHsSetSessionsAt fsMultiDFBucketHsSetTableAt
  fsMultiDFBucketHsTableTbl fsMultiDFBucketHsTy fsMultiDFBucketPaperMainStartRecvC
  fsMultiDFBucketPaperModeStartRecvC fsMultiDFBucketPaperStartRecvC fsMultiDFBucketPaperStartSendC
  healEpoch hooksFSMultiDFBucketPaperModeC initFSMultiDFBucketPaperEStateC lookupMultiDFBucketFC
  postLeakDFBucketE regSessMultiDFBucketE regSessOptMultiDFBucketE rootFSMultiDFBucketPaperC
  sessionsAppendOneE validGuessBucketParPaperE)
open CryptoGames.SM.Engine (cGsTL cGsTy optNatLit)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase Comp Env Expr IdKey Ops Sig Ty UniformSamplerTag
  Var atomicFig8Ops atomicSessionOps atomicSig fsRecvStT fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK

open Computational.Proofs.WordRAM.Session.OuterDFFsRouterSOK (FsShiftedBookOK RsvInlOK SsvInlOK
  auxVar_fsFst bind_fs ckaOpE cpa_add cpa_fst cpa_inl cpa_ite cpa_letE cpa_mulK cpa_pair cpa_snd
  cpa_some cpa_sub cpa_tset fsCaseOptInitSender fsHonestCache_sessOK fsHonestSome_substSrcOK
  fsInitEStateCore_substSrcOK fsLiftEnv fsLookupCase_substSrcOK fsOp fsOpAuto0T fsPureBundleAt
  fsRegSessOptCore_sessOK fsRootDefault_substSrcOK fsRootLookupArm_substSrcOK
  fsRootSampleIrK_substSrcOK fsStartRecvLookupTail_substSrcOK fsStartRecvNone_substSrcOK
  fsStartSendPostRoot_substSrcOK pureAuto0 rsvInlOK_of_shifted sampleBv256_fs)

open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap fsMultiPureAuxBundle
  routerQueryMacro routerStTy)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxSlot)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK exprFitsW_healedByE)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiOpCerts SubstSrcOK.withValFitsW
  prngSigAt)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsOuterQPost FsOuterQPre FsRecOK
  FsVpInv SubstSrcOK.caseOpt_fsPure SubstSrcOK.caseOpt_noOp_fs SubstSrcOK.ite_noOp_fs
  SubstSrcOK.ret_fsPure env_eval_fs1 env_eval_fsFst exprFitsW_of_isAutoFitsZero fsRecvByteCap
  fsSendByteCap get_auxVar_cons hw_fsFst isAutoFitsZero isAutoFitsZero_compilePureAuxExpr
  noOpExpr_of_isAutoFitsZero sessionsIdxOfE_sessOK sessionsLenE_sessOK sessionsMemE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFFsSubroutinesSOK (FsHooksSubstSOK
  compilePureAuxExpr_fsLite_eq_fsPure exprOps_false_of_noOpExpr fsMultiOpCerts_deliverEC)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_add liftReE_fst liftReE_inl
  liftReE_ite liftReE_letE liftReE_mulK liftReE_nat liftReE_pair liftReE_snd liftReE_some
  liftReE_sub liftReE_tset)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (shiftedBfsRecvOpCap
  shiftedBfsRecvOpCap_le_489n shiftedBfsSendOpCap shiftedRsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly isWireOnly_liftEnv1 noOpExpr)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (fsAuthCapK)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (RouterBoundedInv)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap sessOpAnsCap)

/-! ## §1. Caps, Bucket `sIdx` Word-Fit, & Shared Re-Exports -/

section CapsAndHelpers

export OuterDFFsRouterSOK (pos_of_ge64 fits_of_lt64 fsSamplerBounds_opCap ret_noOp_fs mVpTyAt)
export OuterDFFsRouterSOK (routerQueryCert_concrete_u mBookTyAt)

/-- Bucket session index `q * (t - healEpoch tL) + j` fits in `w ≥ 64`. -/
theorem fits_bucketSIdx {w q t j : ℕ} {tL : Option ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (ht : t ≤ q + 14) (hj : j < q) :
    Fits w (q * (t - healEpoch tL) + j) :=
  fits_of_lt64 hw64 (by
    have := Nat.mul_le_mul (show q ≤ 2 ^ 31 by bound_solve) (show t - healEpoch tL ≤ 2 ^ 31 by bound_solve)
    bound_solve)

/-- Upper bound `(L - 1) * tCap + L < 2 ^ w` for `regSessMultiDFBucketE`. -/
theorem fits_bucketRegCap {w q L tCap : ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hL : L ≤ q + 1) (htCap : tCap ≤ q + 15) :
    Fits w ((L - 1) * tCap + L) :=
  fits_of_lt64 hw64 (by
    have := Nat.mul_le_mul (show L - 1 ≤ 2 ^ 31 by bound_solve) (show tCap ≤ 2 ^ 31 by bound_solve)
    bound_solve)

/-- Monotonicity of `RouterBoundedInv` across step query counts `u₁ ≤ u₂ ≤ uMax`. -/
theorem routerBoundedInv_mono {ℓ w capK uMax : ℕ} {Pt : Type} [BitCodec Pt]
    {u₁ u₂ : ℕ} {r : (routerStTy ℓ Pt).denote} (hu : u₁ ≤ u₂) (huMax : u₂ ≤ uMax)
    (h : RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u₁ r) :
    RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK uMax u₂ r :=
  ⟨Nat.le_succ_of_le huMax, h.2.mono le_rfl hu le_rfl⟩

/-- Discharges `fsMultiOpCerts_deliverEC` headroom directly from `hSlot`. -/
theorem deliverEC_headroom_of_slot {ℓ w n : ℕ}
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w) :
    16 * w * (2 * (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 24) + 80 + 2 * (ℓ / 32) + 256) < 2 ^ w := by
  have hinner : 2 * (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 24) + 80 + 2 * (ℓ / 32) + 256 ≤
      64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [fsRecvByteCap, sessQueryMaxSlot]; bound_solve
  exact lt_of_le_of_lt ((Nat.mul_le_mul_left (16 * w) hinner).trans_eq (by ring)) hSlot

private theorem fsSendOpWork_le (ℓ : ℕ) :
    2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ) ≤ 240000 * ℓ + 1200000000 := by
  dsimp only [shiftedBfsSendOpCap, fsSendByteCap]; bound_solve

private theorem fsRecvOpWork_le {ℓ w n : ℕ} (hw64 : 64 ≤ w) :
    shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n) ≤ 489 * n + 65000 * ℓ + 159000000000 := by
  have h := shiftedBfsRecvOpCap_le_489n (ℓ := ℓ) (w := w)
    (serB := fsRecvByteCap ℓ n) (n := n + 18 * ℓ + 2 ^ 21) hw64
    (by dsimp only [fsRecvByteCap]; bound_solve)
  bound_solve

end CapsAndHelpers

/-! ## §2. Bucket `mbHsTy` Prefix Invariant (`MbBucketPrefix`) & Subroutines -/

section BucketSubroutines

abbrev mbHsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiDFBucketHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev mbEsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiDFBucketEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Prefix `(cache, fTable, sessions)` invariant on `mbHsTy`. -/
@[expose] def MbBucketPrefix (_ℓ w : ℕ) (Pt : Type) [_inst : BitCodec Pt] (tblCap sesCap : ℕ)
    (p : (ℕ → Option (Pt × BitVec 256 × BitVec 256 × Option ℕ)) ×
      (ℕ → List (Pt × BitVec 256)) × (ℕ → List Pt)) : Prop :=
  (∀ t0, (p.2.1 t0).length ≤ tblCap) ∧
  (∀ t0, (p.2.2 t0).length ≤ sesCap) ∧
  (∀ t0 Tc σc kv s, p.1 t0 = some (Tc, (σc, (kv, some s))) → Fits w s)

theorem MbBucketPrefix.mono {ℓ w t1 t2 s1 s2 : ℕ} {Pt : Type} [BitCodec Pt]
    (ht : t1 ≤ t2) (hs : s1 ≤ s2) {p} (h : MbBucketPrefix ℓ w Pt t1 s1 p) :
    MbBucketPrefix ℓ w Pt t2 s2 p :=
  ⟨fun t0 => (h.1 t0).trans ht, fun t0 => (h.2.1 t0).trans hs, h.2.2⟩

private theorem MbBucketPrefix.setTableAt {ℓ w tblCap sesCap : ℕ} {Pt : Type} [BitCodec Pt]
    {ca : ℕ → Option (Pt × BitVec 256 × BitVec 256 × Option ℕ)}
    {tb : ℕ → List (Pt × BitVec 256)} {se : ℕ → List Pt}
    (h : MbBucketPrefix ℓ w Pt tblCap sesCap (ca, tb, se)) (t0 : ℕ) (ik : Pt) (kNew : BitVec 256) :
    MbBucketPrefix ℓ w Pt (tblCap + 1) sesCap
      (ca, (fun t => if t = t0 then (ik, kNew) :: tb t0 else tb t), se) :=
  ⟨fun t => if hEq : t = t0 then by
      dsimp only; simp only [hEq, ↓reduceIte]; exact Nat.succ_le_succ (h.1 t0)
    else by dsimp only; simp only [hEq, ↓reduceIte]; exact (h.1 t).trans (Nat.le_succ _),
    h.2.1, h.2.2⟩

private theorem MbBucketPrefix.setSessionsUpdate {ℓ w tblCap sesCap : ℕ} {Pt : Type} [BitCodec Pt]
    {ca : ℕ → Option (Pt × BitVec 256 × BitVec 256 × Option ℕ)}
    {tb : ℕ → List (Pt × BitVec 256)} {se : ℕ → List Pt}
    (h : MbBucketPrefix ℓ w Pt tblCap sesCap (ca, tb, se))
    (t0 : ℕ) {ses' : List Pt} (hses' : ses'.length ≤ sesCap + 1) :
    MbBucketPrefix ℓ w Pt tblCap (sesCap + 1) (ca, tb, Function.update se t0 ses') :=
  ⟨h.1, fun t => if heq : t = t0 then by dsimp only; rw [heq, Function.update_self]; exact hses'
    else by dsimp only; rw [Function.update_of_ne heq]; exact (h.2.1 t).trans (Nat.le_succ _),
    h.2.2⟩

/-- Strengthened `mbHsTy` + router step invariant matching
`OuterDFFsHooksSOK.FsHookStepInv (MbBucketPrefix ℓ w Pt tblCap sesCap) RInv cntCap u` (`rfl`). -/
@[expose] def MbBucketStepInv (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (tblCap sesCap cntCap u : ℕ)
    (h : (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)).denote) (r : (routerStTy ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (mbHsTyAt ℓ Pt)) h ∧
  MbBucketPrefix ℓ w Pt tblCap sesCap (h.1, h.2.1, h.2.2.1) ∧
  FsShiftedBookOK ℓ cntCap Pt h.2.2.2.1 ∧
  RInv u r

private theorem foldr_cons_length {α : Type} :
    ∀ (xs ys : List α), (xs.foldr List.cons ys).length = xs.length + ys.length
  | [], ys => by simp
  | _ :: xs, ys => by simp only [List.foldr_cons, List.length_cons, foldr_cons_length xs ys]; omega

section HelpersBody

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt
local notation "rStT" => routerStTy ℓ Pt
local notation "rStD" => Ty.denote (routerStTy ℓ Pt)
local notation:max "fOps" B0:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "fE" B0:arg Γ:arg t:arg => Expr (fOps B0) Γ t
local notation:max "fsPB" B0:arg => fsPureBundleAt ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "cP" B0:arg => compilePureAuxExpr (fsPB B0)
local notation:max "mCtx" Γ:arg =>
  mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "mTy" t:arg => Ty.denote (mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) t)
set_option quotPrecheck false in
local notation:max "EMap" Γ:arg Δ:arg => ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aFig8Ops Δ u
set_option quotPrecheck false in
local notation:max "WEnv" Γ:arg envMap:arg =>
  ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true
local notation:max "lRE" B0:arg e:arg =>
  liftReE (W := FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (cP B0 e)
local notation:max "SOK_E" B0:arg P:arg e:arg Q:arg B:arg =>
  SessOK w sEnc Ans Wd P (lRE B0 e) Q B
local notation:max "FSOK" st:arg la:arg sIdx:arg qep':arg qR:arg B0:arg =>
  SubstSrcOK K decT hw0 sEnc Ans Wd
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) st la sIdx qR)
local notation:max "auxV" Γ:arg =>
  auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ

private abbrev HsInvAux (tblCap sesCap cntCap : ℕ) (h0 : mTy (mbHsTyAt ℓ Pt)) : Prop :=
  MbBucketPrefix ℓ w Pt tblCap sesCap (h0.1, h0.2.1, h0.2.2.1) ∧
  FsShiftedBookOK ℓ cntCap Pt h0.2.2.2.1

local notation "HsInv" => HsInvAux (ℓ := ℓ) (w := w) (Pt := Pt)

/-- Shared static/fit parameter bundle across the `#59` bucket subroutines. -/
private structure BucketSubHyp (B0 L Δbucket qep : ℕ) (tL : Option ℕ)
    (tblCap pqB addrB serB mEqE hEqE mEqM hEqM : ℕ) : Prop where
  hw64 : 64 ≤ w
  hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM
  hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6
  hL1Fit : Fits w (L + 1)
  hqep1Fit : Fits w (qep + 1)
  htHFit : Fits w (healEpoch tL)
  htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket)
  hSIdxFit : Fits w ((L - 1) * (qep + 1) + L)
  hTbl1Fit : Fits w (tblCap + 1)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem noOpExpr_postLeakDFBucketE {O' : Ops (prngSigAt ℓ Pt)} {vpT : Ty (prngSigAt ℓ Pt)}
    {Γ'} (tL : Option ℕ) {ctxE : Expr O' Γ' (cGsTy vpT)} (hc : noOpExpr ctxE = true) :
    noOpExpr (postLeakDFBucketE tL ctxE) = true := by
  cases tL <;> simp [postLeakDFBucketE, cGsTL, ltOptE, optNatLit, Expr.v0, Expr.v1, noOpExpr, hc]

private theorem exprFitsW_postLeakDFBucketE {B0 : ℕ} {tL : Option ℕ}
    (htLFit : ∀ x, tL = some x → Fits w x) {Γ : List (Ty (prngSigAt ℓ Pt))}
    (ctxE : Expr (fOps B0) Γ (cGsTy (mVpTyAt ℓ Pt))) (ρM : Env (mCtx Γ))
    (hctx : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPB B0) ctxE) ρM) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (fsPB B0) (postLeakDFBucketE tL ctxE)) ρM := by
  dsimp only [postLeakDFBucketE, cGsTL, ltOptE, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1,
    mapVarAux, Expr.eval, Env.get]
  refine ⟨hctx, ?_⟩
  cases ((compilePureAuxExpr (fsPB B0) ctxE).eval ρM).2.2.2.2.2.1 with
  | none => exact trivial
  | some _ => cases tL with
    | none => exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
    | some x => exact ⟨⟨htLFit x rfl, trivial⟩, trivial, trivial, trivial⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem noOpExpr_validGuessBucketParPaperE {S' : Sig} {O' : Ops S'} {Γ'}
    (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) {tE : Expr O' Γ' .nat} (ht : noOpExpr tE = true) :
    noOpExpr (validGuessBucketParPaperE Δbucket tL par tE) = true := by
  cases tL <;> cases par <;>
    simp [validGuessBucketParPaperE, validGuessE, healedByE, CryptoGames.SM.leN, optNatLit,
      senderOfE, Expr.v0, Expr.v1, noOpExpr, ht]

private theorem exprFitsW_validGuessBucketParPaperE {B0 Δbucket : ℕ} (hw64 : 64 ≤ w)
    {tL : Option ℕ} (par : Bool)
    (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    {Γ : List (Ty (prngSigAt ℓ Pt))} (tE : fE B0 Γ .nat) (ρM : Env (mCtx Γ))
    (ht : exprFitsW w sEnc (cP B0 tE) ρM) :
    exprFitsW w sEnc (cP B0 (validGuessBucketParPaperE Δbucket tL par tE)) ρM := by
  have h1 : Fits w 1 := fits_of_lt64 hw64 (by norm_num)
  have h2 : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  refine ⟨exprFitsW_healedByE
    (by cases tL with | none => exact trivial | some x => exact (htLFit x rfl).1) ht
    (fun x hx => by
      cases tL with
      | none => cases hx
      | some x0 =>
        dsimp only [optNatLit, compilePureAuxExpr, Expr.eval] at hx
        cases Option.some.inj hx; exact (htLFit x rfl).2), trivial, ?_⟩
  cases par <;> (dsimp only [compilePureAuxExpr, Expr.eval, ↓reduceIte]; exact ⟨⟨h2, ht⟩, h1⟩)

private theorem lookupMultiDFBucketFC_substSrcOK {stage la : Bool} {sIdx qep' qR B0 L : ℕ}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6) (hLFit : Fits w L)
    {RInv : ℕ → rStD → Prop} {tblCap sesCap cntCap u : ℕ} (hTbl1Fit : Fits w (tblCap + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : EMap Γ Δ) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : fE B0 Γ (mbHsTyAt ℓ Pt)) (tE : fE B0 Γ .nat) (ikE : fE B0 Γ (.base .i))
    {P : Env Δ → Prop} {P₀ : Env (mCtx Γ) → Prop} {Bh Bt Bi : ℕ}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hP₀ : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → P₀ (evalEnvMap envMap ρ))
    (hh : SOK_E B0 P₀ hE (fun _ h0 => HsInv tblCap sesCap cntCap h0) Bh)
    (ht : SOK_E B0 P₀ tE (fun _ _ => True) Bt) (hik : SOK_E B0 P₀ ikE (fun _ _ => True) Bi)
    (hRInv : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → RInv u (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (lookupMultiDFBucketFC L hE tE ikE)
      (fun _ yr => MbBucketStepInv ℓ w Pt RInv (tblCap + 1) sesCap cntCap u yr.1.2 yr.2)
      ((Bh + Bt + Bi) + (L * 3250000 + 6)) := by
  let tupT : Ty (prngSigAt ℓ Pt) := .prod (mbHsTyAt ℓ Pt) (.prod .nat (.base CKASort.i))
  have hCore : FSOK stage la sIdx qep' qR B0 envMap rExpr P (lookupMultiDFBucketFC L hE tE ikE)
      (fun _ yr => HsInv (tblCap + 1) sesCap cntCap yr.1.2 ∧ RInv u yr.2)
      ((Bh + (Bt + Bi)) + ((0 + 0 + L * 3250000) + max (6 + 0) 0)) := by
    dsimp only [lookupMultiDFBucketFC]
    refine bind_fs envMap tupT (fun _ tup => HsInv tblCap sesCap cntCap tup.1.1 ∧ RInv u tup.2)
      (SubstSrcOK.ret_fsPure hwEnv hrWire (liftReE_pair hh (liftReE_pair ht hik)) hP₀
        (fun ρ _ hp hρ ⟨hh0, _⟩ => ⟨hh0, hRInv ρ hp hρ⟩)) ?_
    exact fsLookupCase_substSrcOK hw64 hOps hWs hLFit (HsInv0 := HsInv tblCap sesCap cntCap)
      (HsInv1 := HsInv (tblCap + 1) sesCap cntCap)
      (fun _ h => ⟨h.1.mono (Nat.le_succ _) le_rfl, h.2⟩) (RInv0 := RInv u)
      envMap (hw_fsFst tupT hwEnv) hAux
      (tblE := .tget (fsMultiDFBucketHsTableTbl (.fst .v0)) (.fst (.snd .v0)))
      (ikE := .snd (.snd .v0)) rfl rfl
      (setTblE := fsMultiDFBucketHsSetTableAt (.fst .v1) (.fst (.snd .v1))
        (.cons (.pair (.snd (.snd .v1)) .v0)
          (.tget (fsMultiDFBucketHsTableTbl (.fst .v1)) (.fst (.snd .v1))))) rfl
      (fun ρ2 hp2 _ => by
        rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨_, t0, _⟩, _⟩, _⟩⟩
        dsimp only [fsMultiDFBucketHsSetTableAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsCache,
          fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook,
          fsMultiDFBucketHsLfWin, compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, exprFitsW,
          Expr.eval, Env.get]
        exact ⟨trivial, ⟨trivial, ⟨trivial, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
          by erw [env_eval_fsFst, env_eval_fsFst]
             exact fits_mono (Nat.succ_le_succ (hp2.1.1.2.1.1.1 t0)) hTbl1Fit⟩,
          trivial, trivial, trivial⟩⟩)
      (fun ρ2 hp2 => by
        rcases ρ2 with _ | ⟨⟨kNew, _⟩, _ | ⟨⟨⟨_, t0, ik0⟩, _⟩, _⟩⟩
        erw [env_eval_fsFst, env_eval_fsFst]
        dsimp only [fsMultiPureAuxBundle, envHd_cons, envTl_cons, fsMultiDFBucketHsSetTableAt,
          fsMultiDFBucketHsMk, fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl,
          fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin,
          compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, Expr.eval, Env.get]
        exact ⟨hp2.1.1.2.1.1.setTableAt t0 ik0 kNew, hp2.1.1.2.1.2⟩)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨⟨hP, hB⟩, hR⟩, hv⟩ => ⟨hv.1.2, hP, hB, hR⟩) (by omega)

private theorem sessionsAppendOneE_auto_sessOK {B0 L sesCap : ℕ} (hL1Fit : Fits w (L + 1))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mCtx Γ) → Prop}
    (sesE : fE B0 Γ (.list (.base CKASort.i))) (ikE : fE B0 Γ (.base CKASort.i))
    (hSesAuto : isAutoFitsZero sesE = true) (hIkAuto : isAutoFitsZero ikE = true)
    (hSesLen : ∀ ρ, P ρ → ((cP B0 sesE).eval ρ).length ≤ sesCap) :
    SOK_E B0 P (sessionsAppendOneE L sesE ikE) (fun _ (acc : List Pt) => acc.length ≤ sesCap + 1)
      0 := by
  let MP := fsPB B0
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have h1Fit : Fits w 1 := fits_mono (by omega) hL1Fit
  have hNo : noOpExpr (sessionsAppendOneE L sesE ikE) = true := by
    simp only [sessionsAppendOneE, noOpExpr, Expr.v0, Expr.v1, Bool.and_eq_true]
    exact ⟨⟨noOpExpr_of_isAutoFitsZero sesE hSesAuto,
      noOpExpr_of_isAutoFitsZero ikE hIkAuto, trivial⟩, trivial, trivial⟩
  refine pureAux_of_noOps (w := w) (enc := sEnc) (A := Ans) (Wd := Wd) (W := FsG Pt ℓ)
    (I := fsaeadHeaderIface ℓ Pt) MP (sessionsAppendOneE L sesE ikE)
    (exprOps_false_of_noOpExpr _ hNo) (fun ρ _ _ => ?_) (fun ρ hp _ => ?_)
  · dsimp only [sessionsAppendOneE, compilePureAuxExpr, exprFitsW, Expr.v0, Expr.v1, mapVarAux,
      Expr.eval]
    refine ⟨hLFit, exprFitsW_of_isAutoFitsZero h0Fit sEnc _
        (isAutoFitsZero_compilePureAuxExpr MP sesE hSesAuto) ρ,
      ⟨exprFitsW_of_isAutoFitsZero h0Fit sEnc _
          (isAutoFitsZero_compilePureAuxExpr MP ikE hIkAuto) ρ, trivial, h1Fit⟩,
      fun j x hj => ⟨trivial, trivial, ?_⟩⟩
    simp only [Env.get_cons_zero, Env.get_cons_succ]
    have hjlt : j < (((compilePureAuxExpr MP sesE).eval ρ).take L).length :=
      (List.getElem?_eq_some_iff.mp hj).1
    have htk : (((compilePureAuxExpr MP sesE).eval ρ).take L).length ≤ L := by list_solve
    rw [foldr_cons_length, List.length_drop, List.length_singleton]
    exact fits_mono (by omega) hL1Fit
  · dsimp only [sessionsAppendOneE, compilePureAuxExpr, Expr.v0, Expr.v1, mapVarAux, Expr.eval]
    simp only [Env.get_cons_zero, Env.get_cons_succ]
    rw [foldr_cons_length, List.length_singleton]
    have htk := List.length_take (i := L) (l := (cP B0 sesE).eval ρ)
    have := hSesLen ρ hp; dsimp only [MP] at *; omega

private theorem regSessMultiDFBucketE_sessOK {B0 L tCap pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    {tL : Option ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hL1Fit : Fits w (L + 1)) (htHFit : Fits w (healEpoch tL))
    (hSIdxFit : Fits w ((L - 1) * tCap + L))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mCtx Γ) → Prop} {tblCap sesCap cntCap : ℕ}
    (hE : fE B0 Γ (mbHsTyAt ℓ Pt)) (tE : fE B0 Γ .nat) (ikE : fE B0 Γ (.base CKASort.i))
    {Bh Bt Bi : ℕ} (hAux : ∀ ρ, P ρ → ρ.get (auxV Γ) = (idOf .A, idOf .B))
    (hh : SOK_E B0 P hE (fun _ h0 => HsInv tblCap sesCap cntCap h0) Bh)
    (ht : SOK_E B0 P tE (fun _ t0 => t0 ≤ tCap) Bt)
    (hik : SOK_E B0 P ikE (fun _ _ => True) Bi) :
    SOK_E B0 P (regSessMultiDFBucketE L tL hE tE ikE)
      (fun _ (res : mTy (.prod .nat (mbHsTyAt ℓ Pt))) =>
        Fits w res.1 ∧ HsInv tblCap (sesCap + 1) cntCap res.2)
      ((Bh + Bt + Bi) + 2 * L * 3250000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) hL1Fit
  have hLm1Fit : Fits w (L - 1) := fits_mono (by omega) hL1Fit
  let tupT : Ty (prngSigAt ℓ Pt) := .prod (mbHsTyAt ℓ Pt) (.prod .nat (.base CKASort.i))
  let P₁ : Env (mCtx (tupT :: Γ)) → Prop := fun ρ' =>
    P (envTl ρ') ∧ HsInv tblCap sesCap cntCap (envHd ρ').1 ∧ (envHd ρ').2.1 ≤ tCap ∧ True
  have hAux1 : ∀ ρ', P₁ ρ' → ρ'.get (auxV (tupT :: Γ)) = (idOf .A, idOf .B) := fun ρ' hp' => by
    rw [get_auxVar_cons]; exact hAux _ hp'.1
  let ses0E : fE B0 (tupT :: Γ) (.list (.base CKASort.i)) :=
    .tget (fsMultiDFBucketHsSessionsTbl (.fst .v0)) (.fst (.snd .v0))
  let ik0E : fE B0 (tupT :: Γ) (.base CKASort.i) := .snd (.snd .v0)
  have hSes0 : SOK_E B0 P₁ ses0E (fun _ _ => True) 0 := pureAuto0 ses0E rfl (fun _ _ _ => trivial)
  have hIk0 : SOK_E B0 P₁ ik0E (fun _ _ => True) 0 := pureAuto0 ik0E rfl (fun _ _ _ => trivial)
  have hSub : SOK_E B0 P₁ (.sub (.fst (.snd .v0)) (.nat (healEpoch tL)))
      (fun _ d => d ≤ tCap) 0 := by
    rw [cpa_sub]
    exact (liftReE_sub (B₁ := 0) (B₂ := 0)
      (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁) (.fst (.snd .v0)) rfl
        (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, _, _⟩, _⟩; exact hp'.2.2.1))
      (liftReE_nat P₁ (healEpoch tL) htHFit)).conseq
      (fun _ h => h) (fun _ _ _ ⟨t0, th, ht0, _, hd⟩ => hd ▸ (Nat.sub_le t0 th).trans ht0) le_rfl
  have hMul : SOK_E B0 P₁ (.mulK (L - 1) (.sub (.fst (.snd .v0)) (.nat (healEpoch tL))))
      (fun _ m => m ≤ (L - 1) * tCap) 0 := by
    rw [cpa_mulK]
    exact (liftReE_mulK (L - 1) hLm1Fit hSub
      (fun _ _ _ hd => fits_mono ((Nat.mul_le_mul_left _ hd).trans (Nat.le_add_right _ L))
        hSIdxFit)).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, hd, hm⟩ => hm ▸ Nat.mul_le_mul_left (L - 1) hd) le_rfl
  have mkAdd : ∀ {e : fE B0 (tupT :: Γ) .nat} {Be : ℕ},
      SOK_E B0 P₁ e (fun _ x => x ≤ L) Be →
      SOK_E B0 P₁ (.add (.mulK (L - 1) (.sub (.fst (.snd .v0)) (.nat (healEpoch tL)))) e)
        (fun _ s => Fits w s) Be := fun he => by
    rw [cpa_add]
    exact (liftReE_add hMul he
        (fun _ _ _ _ hm hx => fits_mono (Nat.add_le_add hm hx) hSIdxFit)).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨_, _, hm, hx, hs⟩ => hs ▸ fits_mono (Nat.add_le_add hm hx) hSIdxFit) (by omega)
  have hSetSes : SOK_E B0 P₁ (fsMultiDFBucketHsSetSessionsAt (.fst .v0) (.fst (.snd .v0))
      (sessionsAppendOneE L ses0E ik0E)) (fun _ h' => HsInv tblCap (sesCap + 1) cntCap h') 0 := by
    dsimp only [fsMultiDFBucketHsSetSessionsAt, fsMultiDFBucketHsMk, fsMultiDFBucketHsCache,
      fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook,
      fsMultiDFBucketHsLfWin]
    nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]; rw [cpa_tset]; nth_rw 1 [cpa_pair]
    exact (liftReE_pair
      (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁) (Q' := fun ρ' ca => ca = (envHd ρ').1.1)
        (.fst (.fst .v0)) rfl (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; rfl))
      (liftReE_pair
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁) (Q' := fun ρ' tb => tb = (envHd ρ').1.2.1)
          (.fst (.snd (.fst .v0))) rfl (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; rfl))
        (liftReE_pair (liftReE_tset
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁)
              (Q' := fun ρ' se => se = (envHd ρ').1.2.2.1) (.fst (.snd (.snd (.fst .v0)))) rfl
              (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; rfl))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁) (Q' := fun ρ' t0 => t0 = (envHd ρ').2.1)
              (.fst (.snd .v0)) rfl (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; rfl))
            (sessionsAppendOneE_auto_sessOK (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans)
              (Wd := Wd) (P := P₁) (sesCap := sesCap) hL1Fit ses0E ik0E rfl rfl
              (fun ρ' hp' => by rcases ρ' with _ | ⟨⟨h0, t0, _⟩, _⟩; exact hp'.2.1.1.2.1 t0)))
          (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁)
              (Q' := fun _ bk => FsShiftedBookOK ℓ cntCap Pt bk)
              (.fst (.snd (.snd (.snd (.fst .v0))))) rfl
              (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hp'.2.1.2))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁) (Q' := fun _ _ => True)
              (.snd (.snd (.snd (.snd (.fst .v0))))) rfl (fun _ _ _ => trivial)))))).conseq
      (fun _ h => h) (fun _ _ hp' ⟨hca, htb, ⟨_, _, _, hse0, ht0, hses', hseEq⟩, hbk, _⟩ => by
        subst hse0; subst ht0; dsimp only [HsInvAux]; rw [hca, htb, hseEq]
        exact ⟨hp'.2.1.1.setSessionsUpdate _ hses', hbk⟩) (by omega)
  dsimp only [regSessMultiDFBucketE]
  rw [cpa_letE]; nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]; rw [cpa_ite]
  nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]
  refine (liftReE_letE (Qb := fun _ (res : mTy (.prod .nat (mbHsTyAt ℓ Pt))) =>
      Fits w res.1 ∧ HsInv tblCap (sesCap + 1) cntCap res.2)
    (liftReE_pair hh (liftReE_pair ht hik))
    (liftReE_ite (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (Bbody := L * 3250000)
      (sessionsMemE_sessOK hOps hLFit ses0E ik0E hAux1 hSes0 hIk0)
      ((liftReE_pair (mkAdd (sessionsIdxOfE_sessOK hOps hLFit ses0E ik0E hAux1 hSes0 hIk0))
        (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P₁)
          (Q' := fun _ h0 => HsInv tblCap (sesCap + 1) cntCap h0) (.fst .v0) rfl
          (fun ρ' hp' _ => by
            rcases ρ' with _ | ⟨⟨_, _⟩, _⟩
            exact ⟨hp'.2.1.1.mono le_rfl (Nat.le_succ _), hp'.2.1.2⟩))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega))
      ((liftReE_pair (mkAdd (sessionsLenE_sessOK hLFit ses0E hSes0)) hSetSes).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem regSessOptMultiDFBucketE_sessOK {B0 L tCap pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    {tL : Option ℕ}
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hL1Fit : Fits w (L + 1)) (htHFit : Fits w (healEpoch tL))
    (hSIdxFit : Fits w ((L - 1) * tCap + L))
    {Γ : List (Ty (prngSigAt ℓ Pt))} {P : Env (mCtx Γ) → Prop} {tblCap sesCap cntCap : ℕ}
    (hE : fE B0 Γ (mbHsTyAt ℓ Pt)) (tE : fE B0 Γ .nat) (sidE : fE B0 Γ (.opt (.base CKASort.i)))
    {Bh Bt Bs : ℕ} {Qt : Env (mCtx Γ) → ℕ → Prop} {Qs : Env (mCtx Γ) → Option Pt → Prop}
    (hAux : ∀ ρ, P ρ → ρ.get (auxV Γ) = (idOf .A, idOf .B))
    (hh : SOK_E B0 P hE (fun _ h0 => HsInv tblCap sesCap cntCap h0) Bh)
    (ht : SOK_E B0 P tE Qt Bt) (hsid : SOK_E B0 P sidE Qs Bs)
    (htSome : ∀ ρ t0 ik, P ρ → Qt ρ t0 → Qs ρ (some ik) → t0 ≤ tCap) :
    SOK_E B0 P (regSessOptMultiDFBucketE L tL hE tE sidE)
      (fun _ (res : mTy (.prod (.opt .nat) (mbHsTyAt ℓ Pt))) =>
        (∀ sIdx, res.1 = some sIdx → Fits w sIdx) ∧ HsInv tblCap (sesCap + 1) cntCap res.2)
      ((Bh + Bt + Bs) + 4 * L * 3250000) := by
  let tupT : Ty (prngSigAt ℓ Pt) := .prod (mbHsTyAt ℓ Pt) (.prod .nat (.opt (.base CKASort.i)))
  let P₁ : Env (mCtx (tupT :: Γ)) → Prop := fun ρ' =>
    P (envTl ρ') ∧ HsInv tblCap sesCap cntCap (envHd ρ').1 ∧
    Qt (envTl ρ') (envHd ρ').2.1 ∧ Qs (envTl ρ') (envHd ρ').2.2
  dsimp only [regSessOptMultiDFBucketE]; rw [cpa_letE]; nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]
  exact (liftReE_letE (liftReE_pair hh (liftReE_pair ht hsid))
    (fsRegSessOptCore_sessOK (L := L) (P₁ := P₁) (HsInv1 := HsInv tblCap (sesCap + 1) cntCap)
      (QIdx := Fits w) (.snd (.snd .v0)) rfl
      (fun (ρ' : Env (mCtx (tupT :: Γ))) ik => (envHd ρ').2.2 = some ik)
      (fun ρ' _ _ hEq => by rcases ρ' with _ | ⟨⟨_, _, _⟩, _⟩; exact hEq)
      (fun _ hp' => ⟨hp'.2.1.1.mono le_rfl (Nat.le_succ _), hp'.2.1.2⟩)
      (regSessMultiDFBucketE L tL (.fst .v1) (.fst (.snd .v1)) .v0)
      ((regSessMultiDFBucketE_sessOK (tCap := tCap) hOps hL1Fit htHFit hSIdxFit
        (.fst .v1) (.fst (.snd .v1)) .v0
        (fun ρ'' hp'' => by rw [get_auxVar_cons, get_auxVar_cons]; exact hAux _ hp''.1.1)
        (pureAuto0 (.fst .v1) rfl
          (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp''.1.2.1))
        (pureAuto0 (.fst (.snd .v1)) rfl (fun ρ'' hp'' _ => by
          rcases ρ'' with _ | ⟨ik, _ | ⟨⟨_, t0, _⟩, ρ⟩⟩
          exact htSome ρ t0 ik hp''.1.1 hp''.1.2.2.1 (hp''.2 ▸ hp''.1.2.2.2)))
        (pureAuto0 .v0 rfl (fun _ _ _ => trivial))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem rootFSMultiDFBucketPaperC_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 L Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    {RInv : ℕ → rStD → Prop} {tblCap sesCap cntCap u : ℕ}
    (H : BucketSubHyp (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      B0 L Δbucket qep tL tblCap pqB addrB serB mEqE hEqE mEqM hEqM)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : EMap Γ Δ) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : fE B0 Γ (mbHsTyAt ℓ Pt)) (tE : fE B0 Γ .nat) (plE : fE B0 Γ .bool)
    (ikE : fE B0 Γ (.base .i)) (σE : fE B0 Γ (.base .sig))
    {P : Env Δ → Prop} {P₀ : Env (mCtx Γ) → Prop} {Bh Bt Bik Bσ Bpl : ℕ}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hP₀ : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → P₀ (evalEnvMap envMap ρ))
    (hh : SOK_E B0 P₀ hE (fun _ h0 => HsInv tblCap sesCap cntCap h0) Bh)
    (ht : SOK_E B0 P₀ tE (fun ρM v => v = (cP B0 tE).eval ρM) Bt)
    (hik : SOK_E B0 P₀ ikE (fun _ _ => True) Bik) (hσ : SOK_E B0 P₀ σE (fun _ _ => True) Bσ)
    (hpl : SOK_E B0 P₀ plE (fun _ _ => True) Bpl)
    (hRInv : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → RInv u (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (rootFSMultiDFBucketPaperC L Δbucket qep tL par hE tE plE ikE σE)
      (fun ρ yr => MbBucketStepInv ℓ w Pt RInv (tblCap + 1) sesCap cntCap u yr.1.2 yr.2 ∧
        (∀ ik, yr.1.1.2.2 = some ik → (cP B0 tE).eval (evalEnvMap envMap ρ) ≤ qep + 1))
      ((Bh + Bt + Bik + Bσ + Bpl) + (L * 3250000 + 16000000)) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) H.hL1Fit
  let restT : Ty (prngSigAt ℓ Pt) :=
    .prod .nat (.prod (.base CKASort.i) (.prod (.base CKASort.sig) .bool))
  let tupT : Ty (prngSigAt ℓ Pt) := .prod (mbHsTyAt ℓ Pt) restT
  have hMono : ∀ h, HsInv tblCap sesCap cntCap h → HsInv (tblCap + 1) sesCap cntCap h :=
    fun _ h => ⟨h.1.mono (Nat.le_succ _) le_rfl, h.2⟩
  let Qsid : Env Δ → Option Pt → Prop :=
    fun ρ s => ∀ ik, s = some ik →
      (compilePureAuxExpr (fsPB B0) tE).eval (evalEnvMap envMap ρ) ≤ qep + 1
  have hCore : FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (rootFSMultiDFBucketPaperC L Δbucket qep tL par hE tE plE ikE σE)
      (fun ρ yr => (HsInv (tblCap + 1) sesCap cntCap yr.1.2 ∧ RInv u yr.2) ∧ Qsid ρ yr.1.1.2.2)
      ((Bh + (Bt + (Bik + (Bσ + Bpl)))) + max (2 * 6350000) (max
        (max (3100000 + (6 + 6350000)) (((0 + 0 + 0) + (L * 3250000 + 6)) + 6350000))
        (max (3100000 + (6 + 6350000)) (2 * 6350000)))) := by
    dsimp only [rootFSMultiDFBucketPaperC]
    refine bind_fs (idOf := idOf) (B0 := B0) envMap tupT
      (fun ρ tup => HsInv tblCap sesCap cntCap tup.1.1 ∧ RInv u tup.2 ∧
        tup.1.2.1 = (compilePureAuxExpr (fsPB B0) tE).eval (evalEnvMap envMap ρ))
      (SubstSrcOK.ret_fsPure hwEnv hrWire
        (liftReE_pair hh (liftReE_pair ht (liftReE_pair hik (liftReE_pair hσ hpl)))) hP₀
        (fun ρ _ hp hρ ⟨hh0, ht0, _⟩ => ⟨hh0, hRInv ρ hp hρ, ht0⟩)) ?_
    have henv1 := hw_fsFst tupT hwEnv
    have hNotOrLe : ∀ {pl0 : Bool} {t0 : ℕ},
        (if pl0 = true then true else decide (qep + 1 < t0)) = false → t0 ≤ qep + 1 := by
      intro pl0 t0 h; cases pl0
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at h
        exact Nat.le_of_not_lt h
      · simp only [↓reduceIte] at h; nomatch h
    refine SubstSrcOK.ite_noOp_fs henv1 _ rfl
      (fun _ _ _ => by dsimp only [orE, compilePureAuxExpr, Expr.v0, mapVarAux, exprFitsW]
                       refine ⟨trivial, ?_⟩; split <;> [exact trivial; exact ⟨H.hqep1Fit, trivial⟩])
      (fsRootDefault_substSrcOK H.hOps hMono envMap henv1 hAux (Qsid := Qsid)
        (fun _ _ h => nomatch h) (fun _ hp1 => ⟨hp1.1.1, hp1.1.2.1, hp1.1.2.2.1⟩)
        (σikPairE := .pair (.fst (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd .v0)))) rfl) ?_
    refine SubstSrcOK.ite_noOp_fs henv1 _ (noOpExpr_validGuessBucketParPaperE Δbucket tL par rfl)
      (fun ρ1 _ _ => exprFitsW_validGuessBucketParPaperE H.hw64 par H.htLFit (.fst (.snd .v0))
        (evalEnvMap (fsLiftEnv tupT envMap) ρ1) trivial) ?_ ?_
    · refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, trivial, H.htHFit⟩) ?_ ?_
      · exact fsRootSampleIrK_substSrcOK H.hw64 hPt H.hOps H.hWs hWqPt hMono envMap henv1 hAux
          (Qsid := Qsid) (fun _ hp1 => ⟨hp1.1.1.1.1, hp1.1.1.1.2.1, hp1.1.1.1.2.2.1⟩)
          (.fst (.snd (.snd (.snd .v2)))) rfl (.some .v1) rfl (fun ρ3 _ hp1 _ _ _ => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, t0, _, _, pl0⟩, _⟩, ρ⟩⟩⟩
            exact hp1.1.1.1.2.2.2 ▸ hNotOrLe hp1.1.1.2)
      · let Plk : Env (mCtx (tupT :: Γ)) → Prop := fun ρM => HsInv tblCap sesCap cntCap (envHd ρM).1
        exact fsRootLookupArm_substSrcOK H.hOps (HsInv1 := HsInv (tblCap + 1) sesCap cntCap)
          (RInv0 := RInv u) (StepInv1 := MbBucketStepInv ℓ w Pt RInv (tblCap + 1) sesCap cntCap u)
          (fun _ _ h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩) envMap henv1 hAux (Qsid := Qsid)
          (fun _ hp1 => hp1.1.1.1.1) _
          (lookupMultiDFBucketFC_substSrcOK (P₀ := Plk) H.hw64 H.hOps H.hWs hLFit H.hTbl1Fit
            (fsLiftEnv tupT envMap) (.snd (.var .zero)) (.fst .v0) (.fst (.snd .v0))
            (.fst (.snd (.snd .v0))) henv1 rfl
            (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1))
            (fun ρ1 hp1 _ => by
              rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; erw [env_eval_fsFst]; exact hp1.1.1.1.2.1)
            (pureAuto0 (.fst .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hpM))
            (pureAuto0 (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
            (pureAuto0 (.fst (.snd (.snd .v0))) rfl (fun _ _ _ => trivial))
            (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1.1.1.2.2.1))
          (.fst (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd .v1))) rfl rfl
          (fun ρ1 hp1 _ _ _ => by
            rcases ρ1 with _ | ⟨⟨⟨_, t0, _, _, pl0⟩, _⟩, _⟩
            exact hp1.1.1.1.2.2.2 ▸ hNotOrLe hp1.1.1.2)
    · refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, trivial, H.htHFit⟩) ?_
        (fsRootDefault_substSrcOK H.hOps hMono envMap henv1 hAux (Qsid := Qsid)
          (fun _ _ h => nomatch h) (fun _ hp1 => ⟨hp1.1.1.1.1, hp1.1.1.1.2.1, hp1.1.1.1.2.2.1⟩)
          (σikPairE := .pair (.fst (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd .v0)))) rfl)
      exact fsRootSampleIrK_substSrcOK H.hw64 hPt H.hOps H.hWs hWqPt hMono envMap henv1 hAux
        (Qsid := Qsid) (fun _ hp1 => ⟨hp1.1.1.1.1, hp1.1.1.1.2.1, hp1.1.1.1.2.2.1⟩)
        (.fst (.snd (.snd (.snd .v2)))) rfl .none rfl
        (fun _ _ _ hNone _ hs => by rw [hNone] at hs; cases hs)
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨⟨⟨hP, hB⟩, hR⟩, hsid⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hsid⟩) (by clear * -; omega)

private theorem fsMultiDFBucketPaperStartSendC_substSrcOK
    {stage la : Bool} {sIdx qep' qR B0 L Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    {RInv : ℕ → rStD → Prop} {tblCap sesCap cntCap u : ℕ}
    (H : BucketSubHyp (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      B0 L Δbucket qep tL tblCap pqB addrB serB mEqE hEqE mEqM hEqM)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : EMap Γ Δ) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : fE B0 Γ (mbHsTyAt ℓ Pt)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (tE : fE B0 Γ .nat) (γE : fE B0 Γ (.base .γ))
    (σE : fE B0 Γ (.base .sig)) (ccoinsE : fE B0 Γ (.opt (.base .ccoins)))
    {P : Env Δ → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hγNo : noOpExpr γE = true)
    (hσNo : noOpExpr σE = true) (hcNo : noOpExpr ccoinsE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w sEnc (cP B0 hE) ρM ∧ exprFitsW w sEnc (cP B0 ctxE) ρM ∧
      exprFitsW w sEnc (cP B0 pE) ρM ∧ exprFitsW w sEnc (cP B0 tE) ρM ∧
      exprFitsW w sEnc (cP B0 γE) ρM ∧ exprFitsW w sEnc (cP B0 σE) ρM ∧
      exprFitsW w sEnc (cP B0 ccoinsE) ρM ∧
      MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u ((cP B0 hE).eval ρM) (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiDFBucketPaperStartSendC L Δbucket qep tL par hE ctxE pE tE γE σE ccoinsE)
      (fun _ yr => MbBucketStepInv ℓ w Pt RInv (tblCap + 1) (sesCap + 1) cntCap u yr.1.2 yr.2 ∧
        ∀ γ' T' σ' ss, yr.1.1 = some (γ', T', σ', ss) → SsvInlOK ss)
      (L * 100000000 + 60000000) := by
  let tup0T : Ty (prngSigAt ℓ Pt) :=
    .prod (mbHsTyAt ℓ Pt) (.prod .nat (.prod (.base CKASort.γ)
      (.prod (.base CKASort.sig) (.prod (.opt (.base CKASort.ccoins)) .bool))))
  have hCore : FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiDFBucketPaperStartSendC L Δbucket qep tL par hE ctxE pE tE γE σE ccoinsE)
      (fun _ yr => (HsInv (tblCap + 1) (sesCap + 1) cntCap yr.1.2 ∧ RInv u yr.2) ∧
        ∀ γ' T' σ' ss, yr.1.1 = some (γ', T', σ', ss) → SsvInlOK ss)
      (0 + (max 6 0 + (((0 + 0 + 9500000 + 0 + 0) + (L * 3250000 + 16000000)) +
        (3 * 9500000 + 7 * (4 * L * 3250000))))) := by
    dsimp only [fsMultiDFBucketPaperStartSendC]
    refine bind_fs (idOf := idOf) (B0 := B0) envMap tup0T
      (fun _ tup => MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u tup.1.1 tup.2)
      (ret_noOp_fs hwEnv hrWire
        (.pair hE (.pair tE (.pair γE (.pair σE (.pair ccoinsE (postLeakDFBucketE tL ctxE))))))
        (by simp only [noOpExpr, hhNo, htNo, hγNo, hσNo, hcNo,
              noOpExpr_postLeakDFBucketE tL hctxNo, Bool.and_self])
        (fun ρ hp hρ => by
          obtain ⟨f1, f2, _, f4, f5, f6, f7, _⟩ := hPre ρ hp hρ
          exact ⟨f1, f4, f5, f6, f7,
            exprFitsW_postLeakDFBucketE (fun x hx => (H.htLFit x hx).1) ctxE _ f2⟩)
        (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2)) ?_
    have henv1 := hw_fsFst tup0T hwEnv
    refine bind_fs (idOf := idOf) (B0 := B0) (fsLiftEnv tup0T envMap) (.base CKASort.ccoins)
      (fun ρ1 cv => cv.2 = (envHd ρ1).2)
      (SubstSrcOK.caseOpt_noOp_fs henv1 (.fst (.snd (.snd (.snd (.snd .v0))))) rfl
        (fun _ _ _ => trivial)
        (sampleBv256_fs H.hw64 H.hWs tup0T envMap .ccoins (Or.inr (Or.inr (Or.inl rfl))) rfl)
        (ret_noOp_fs (isWireOnly_liftEnv1 henv1) rfl .v0 rfl (fun _ _ _ => trivial)
          (fun ρ2 _ _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl))) ?_
    have henv2 := hw_fsFst (.base CKASort.ccoins) henv1
    let P2 : Env (mCtx (.base CKASort.ccoins :: tup0T :: Γ)) → Prop := fun ρM =>
      ρM.get (auxV _) = (idOf .A, idOf .B) ∧ HsInv tblCap sesCap cntCap (envHd (envTl ρM)).1
    have hCkaSend2 := fsOpAuto0T CKAOp.ckaSend (P' := P2)
      (a := .pair (.fst (.snd (.snd .v1))) .v0) rfl (fun _ h => h.1) H.hOps.ckaSend
    let rtOutT : Ty (prngSigAt ℓ Pt) :=
      .prod (.prod (.base CKASort.sig) (.prod (.base CKASort.k) (.opt (.base CKASort.i))))
        (mbHsTyAt ℓ Pt)
    refine bind_fs (idOf := idOf) (B0 := B0)
      (fsLiftEnv (.base CKASort.ccoins) (fsLiftEnv tup0T envMap)) rtOutT
      (fun ρ2 rv => MbBucketStepInv ℓ w Pt RInv (tblCap + 1) sesCap cntCap u rv.1.2 rv.2 ∧
        (∀ ik, rv.1.1.2.2 = some ik → (envHd (envTl ρ2)).1.2.1 ≤ qep + 1))
      ((rootFSMultiDFBucketPaperC_substSrcOK (P₀ := P2) H hPt hWqPt
        (fsLiftEnv (.base CKASort.ccoins) (fsLiftEnv tup0T envMap)) (.snd (.var .zero))
        (.fst .v1) (.fst (.snd .v1)) (.snd (.snd (.snd (.snd (.snd .v1)))))
        (.snd (.snd (ckaOpE CKAOp.ckaSend (.pair (.fst (.snd (.snd .v1))) .v0))))
        (.fst (.snd (.snd (.snd .v1)))) henv2 rfl
        (fun ρ2 hp2 => (auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)))
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
          refine ⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans (hAux _ hp2.1.1)), ?_⟩
          erw [env_eval_fsFst, env_eval_fsFst]; exact ⟨hp2.1.2.2.1, hp2.1.2.2.2.1⟩)
        (pureAuto0 (.fst .v1) rfl
          (fun ρM hpM _ => by rcases ρM with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hpM.2))
        (pureAuto0 (.fst (.snd .v1)) rfl (fun _ _ _ => rfl))
        ((liftReE_snd (liftReE_snd hCkaSend2)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        (pureAuto0 (.fst (.snd (.snd (.snd .v1)))) rfl (fun _ _ _ => trivial))
        (pureAuto0 (.snd (.snd (.snd (.snd (.snd .v1))))) rfl (fun _ _ _ => trivial))
        (fun ρ2 hp2 _ => by
          rcases ρ2 with _ | ⟨⟨_, r1⟩, _ | ⟨⟨⟨_, _⟩, r0⟩, _⟩⟩
          have hrEq : r1 = r0 := hp2.2; exact hrEq ▸ hp2.1.2.2.2.2)).conseq
        (fun _ h => h) (fun ρ2 rv _ ⟨hInv, hsid⟩ => ⟨hInv, fun ik hik => by
          have h1 := hsid ik hik; rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
          erw [env_eval_fsFst, env_eval_fsFst] at h1; exact h1⟩) le_rfl) ?_
    let G3 := rtOutT :: .base CKASort.ccoins :: tup0T :: Γ
    let P3 : Env (mCtx G3) → Prop := fun ρM =>
      ρM.get (auxV G3) = (idOf .A, idOf .B) ∧ HsInv (tblCap + 1) sesCap cntCap (envHd ρM).2 ∧
      (∀ ik, (envHd ρM).1.2.2 = some ik → (envHd (envTl (envTl ρM))).2.1 ≤ qep + 1)
    have hCkaSend3 := fsOpAuto0T CKAOp.ckaSend (P' := P3)
      (a := .pair (.fst (.snd (.snd .v2))) .v1) rfl (fun _ h => h.1) H.hOps.ckaSend
    let regExpr : Expr (fOps B0) G3 (.prod (.opt .nat) (mbHsTyAt ℓ Pt)) :=
      regSessOptMultiDFBucketE L tL (.snd .v0) (.fst (.snd .v2)) (.snd (.snd (.fst .v0)))
    have hReg3 := regSessOptMultiDFBucketE_sessOK (tCap := qep + 1) H.hOps H.hL1Fit H.htHFit
      H.hSIdxFit (P := P3) (.snd .v0) (.fst (.snd .v2)) (.snd (.snd (.fst .v0)))
      (Qt := fun ρM t0 => t0 = (envHd (envTl (envTl ρM))).2.1)
      (Qs := fun ρM s => s = (envHd ρM).1.2.2) (fun _ h => h.1)
      (pureAuto0 (.snd .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hpM.2.1))
      (pureAuto0 (.fst (.snd .v2)) rfl
        (fun ρM _ _ => by rcases ρM with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; rfl))
      (pureAuto0 (.snd (.snd (.fst .v0))) rfl (fun ρM _ _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; rfl))
      (fun _ _ ik hpM htEq hsEq => htEq ▸ hpM.2.2 ik hsEq.symm)
    have hH2 : SOK_E B0 P3 (.snd regExpr) (fun _ h2 => HsInv (tblCap + 1) (sesCap + 1) cntCap h2)
        (4 * L * 3250000) := by
      rw [cpa_snd]; exact (liftReE_snd hReg3).conseq (fun _ h => h)
        (fun _ _ _ ⟨_, ⟨_, h2⟩, hy⟩ => hy ▸ h2) (by clear * -; omega)
    have hH3 : SOK_E B0 P3 (fsMultiDFBucketHsSetCache (.snd regExpr)
        (.tset (fsMultiDFBucketHsCache (.snd regExpr)) (.fst (.snd .v2)) (.some (.pair
          (.fst (.snd (ckaOpE CKAOp.ckaSend (.pair (.fst (.snd (.snd .v2))) .v1))))
          (.pair (.fst (.fst .v0)) (.pair (.fst (.snd (.fst .v0))) (.fst regExpr)))))))
        (fun _ h3 => HsInv (tblCap + 1) (sesCap + 1) cntCap h3)
        (9500000 + 6 * (4 * L * 3250000)) := by
      let ckaSendE : Expr (fOps B0) G3 _ :=
        ckaOpE (idOf := idOf) (B0 := B0) CKAOp.ckaSend (.pair (.fst (.snd (.snd .v2))) .v1)
      dsimp only [fsMultiDFBucketHsSetCache, fsMultiDFBucketHsMk, fsMultiDFBucketHsCache,
        fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook,
        fsMultiDFBucketHsLfWin]
      nth_rw 1 [cpa_pair]; rw [cpa_tset, cpa_some]
      nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]
      nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]; nth_rw 1 [cpa_pair]
      rw [cpa_fst _ (.snd regExpr), cpa_fst _ (.snd ckaSendE), cpa_snd _ ckaSendE,
        cpa_fst _ regExpr, cpa_fst _ (.snd (.snd regExpr)), cpa_fst _ (.snd (.snd (.snd regExpr))),
        cpa_fst _ (.snd (.snd (.snd (.snd regExpr)))),
        cpa_snd _ (.snd (.snd (.snd (.snd regExpr)))), cpa_snd _ (.snd (.snd (.snd regExpr))),
        cpa_snd _ (.snd (.snd regExpr)), cpa_snd _ (.snd regExpr)]
      exact SessOK.conseq (liftReE_pair (liftReE_tset (liftReE_fst hH2)
          (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst (.snd .v2)) rfl
            (fun _ _ _ => trivial))
          (liftReE_some (liftReE_pair (liftReE_fst (liftReE_snd hCkaSend3)) (liftReE_pair
            (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True) (.fst (.fst .v0)) rfl
              (fun _ _ _ => trivial))
            (liftReE_pair (pureAuto0 (idOf := idOf) (B0 := B0) (Q' := fun _ _ => True)
              (.fst (.snd (.fst .v0))) rfl (fun _ _ _ => trivial)) (liftReE_fst hReg3))))))
        (liftReE_pair (liftReE_fst (liftReE_snd hH2))
          (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd hH2)))
            (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd hH2))))
              (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd hH2)))))))) (fun _ h => h)
        (fun _ _ _ hh => by
          rcases hh with ⟨⟨ca2, t0, ent, ⟨_, ⟨hPre2a, _⟩, hca2Eq⟩, _,
            ⟨ent0, ⟨_, _, _, ⟨_, ⟨hOptFit, _⟩, hoptEq⟩⟩, hentEq⟩, hcaEq⟩,
            ⟨_, ⟨_, ⟨hPre2b, _⟩, rfl⟩, htbEq⟩, ⟨_, ⟨_, ⟨_, ⟨hPre2c, _⟩, rfl⟩, rfl⟩, hseEq⟩,
            ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, hBk2⟩, rfl⟩, rfl⟩, rfl⟩, hbkEq⟩, _⟩
          subst hca2Eq; subst hentEq; dsimp only [HsInvAux]; rw [hcaEq, htbEq, hseEq, hbkEq]
          refine ⟨⟨hPre2b.1, hPre2c.2.1, fun t Tc' σc' kv' s hca => ?_⟩, hBk2⟩
          simp only [Function.update_apply] at hca; split_ifs at hca
          · have h4 : some s = ent0.2.2.2 := congrArg (fun p => p.2.2.2) (Option.some.inj hca).symm
            rw [hoptEq] at h4; exact hOptFit s h4.symm
          · exact hPre2a.2.2 t Tc' σc' kv' s hca) (by clear * -; omega)
    exact fsStartSendPostRoot_substSrcOK (L := L)
      (Qreg := fun x => ∀ sIdx, x = some sIdx → Fits w sIdx) H.hOps envMap henv2 P3 (fun _ h => h.1)
      (fun ρ3 hp3 => by
        rcases ρ3 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩
        refine ⟨⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans
            ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))),
          ⟨hp3.2.1.2.1, hp3.2.1.2.2.1⟩, hp3.2.2⟩, hp3.2.1.2.2.2⟩)
      (.fst (.snd (.snd .v2))) rfl _
      (hReg3.conseq (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega)) _ hH3
  exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
    (fun _ yr _ ⟨⟨⟨⟨hP, hB⟩, hR⟩, hss⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hss⟩) (by clear * -; omega)

private theorem fsMultiDFBucketPaperModeStartRecvC_substSrcOK
    {stage la gMain : Bool} {sIdx qep' qR B0 L Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool}
    {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ}
    {RInv : ℕ → rStD → Prop} {tblCap sesCap cntCap u : ℕ}
    (H : BucketSubHyp (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      B0 L Δbucket qep tL tblCap pqB addrB serB mEqE hEqE mEqM hEqM)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : EMap Γ Δ) (rExpr : Expr aFig8Ops Δ rStT)
    (hE : fE B0 Γ (mbHsTyAt ℓ Pt)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (tE : fE B0 Γ .nat) (γE : fE B0 Γ (.base .γ))
    (σE : fE B0 Γ (.base .sig)) (tnE : fE B0 Γ (.base .t)) {P : Env Δ → Prop}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (_hpNo : noOpExpr pE = true)
    (htNo : noOpExpr tE = true) (hγNo : noOpExpr γE = true)
    (hσNo : noOpExpr σE = true) (htnNo : noOpExpr tnE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w sEnc (cP B0 hE) ρM ∧ exprFitsW w sEnc (cP B0 ctxE) ρM ∧
      exprFitsW w sEnc (cP B0 pE) ρM ∧ exprFitsW w sEnc (cP B0 tE) ρM ∧
      exprFitsW w sEnc (cP B0 γE) ρM ∧ exprFitsW w sEnc (cP B0 σE) ρM ∧
      exprFitsW w sEnc (cP B0 tnE) ρM ∧
      MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u ((cP B0 hE).eval ρM) (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiDFBucketPaperModeStartRecvC L Δbucket qep gMain tL par hE ctxE pE tE γE σE tnE)
      (fun _ yr => MbBucketStepInv ℓ w Pt RInv (tblCap + 1) (sesCap + 1) cntCap u yr.1.2 yr.2 ∧
        ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) → RsvInlOK rs)
      (L * 20000000 + 30000000) := by
  have hLFit : Fits w L := fits_mono (Nat.le_succ _) H.hL1Fit
  have hMono : ∀ (h : mTy (mbHsTyAt ℓ Pt)),
      HsInv tblCap sesCap cntCap h → HsInv (tblCap + 1) (sesCap + 1) cntCap h :=
    fun _ h => ⟨h.1.mono (Nat.le_succ _) (Nat.le_succ _), h.2⟩
  dsimp only [fsMultiDFBucketPaperModeStartRecvC]
  cases gMain
  · let restT : Ty (prngSigAt ℓ Pt) :=
      .prod .nat (.prod (.base CKASort.γ) (.prod (.base CKASort.sig) (.prod (.base CKASort.t) .bool)))
    let tup0T : Ty (prngSigAt ℓ Pt) := .prod (mbHsTyAt ℓ Pt) restT
    have hCore : FSOK stage la sIdx qep' qR B0 envMap rExpr P
        (fsMultiDFBucketPaperStartRecvC L Δbucket qep tL par hE ctxE pE tE γE σE tnE)
        (fun _ yr => (HsInv (tblCap + 1) (sesCap + 1) cntCap yr.1.2 ∧ RInv u yr.2) ∧
          ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) → RsvInlOK rs)
        (0 + (3250000 + max (max (max 0 (max (3200000 + (3200000 + 6350000) + (3200000 + 6350000))
          (((0 + 0 + 3200000) + (L * 3250000 + 6)) +
            (3200000 + (3200000 + 6350000) + (3200000 + 2 * L * 3250000) +
              (3200000 + 2 * L * 3250000))))) 0) 3200000)) := by
      dsimp only [fsMultiDFBucketPaperStartRecvC]
      refine bind_fs (idOf := idOf) (B0 := B0) envMap tup0T
        (fun _ tup => MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u tup.1.1 tup.2)
        (ret_noOp_fs hwEnv hrWire
          (.pair hE (.pair tE (.pair γE (.pair σE (.pair tnE (postLeakDFBucketE tL ctxE))))))
          (by simp only [noOpExpr, hhNo, htNo, hγNo, hσNo, htnNo,
                noOpExpr_postLeakDFBucketE tL hctxNo, Bool.and_self])
          (fun ρ hp hρ => by
            obtain ⟨f1, f2, _, f4, f5, f6, f7, _⟩ := hPre ρ hp hρ
            exact ⟨f1, f4, f5, f6, f7,
              exprFitsW_postLeakDFBucketE (fun x hx => (H.htLFit x hx).1) ctxE _ f2⟩)
          (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2)) ?_
      have henv1 := hw_fsFst tup0T hwEnv
      refine SubstSrcOK.caseOpt_fsPure henv1 (Qe₀ := fun _ _ => True)
        (fsHonestCache_sessOK H.hOps (cacheE := fsMultiDFBucketHsCache (.fst .v0))
          (tE := .fst (.snd .v0)) (tnE := .fst (.snd (.snd (.snd (.snd .v1))))) rfl rfl rfl)
        (fun ρ1 hp1 _ => (auxVar_fsFst _ _).trans (hAux _ hp1.1)) ?_
        (fsHonestSome_substSrcOK H.hOps hMono (RInv0 := RInv u)
          (fun _ _ h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩) envMap henv1 hAux
          (γtPairE := .pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd .v1)))))) rfl)
      refine SubstSrcOK.ite_noOp_fs henv1 _
        (by dsimp only [orE, noOpExpr, Expr.v0]
            rw [noOpExpr_validGuessBucketParPaperE Δbucket tL par rfl]; rfl)
        (fun ρ1 _ _ => ⟨⟨H.hqep1Fit, trivial⟩, exprFitsW_validGuessBucketParPaperE H.hw64 par
          H.htLFit (.fst (.snd .v0)) (evalEnvMap (fsLiftEnv tup0T envMap) ρ1) trivial⟩) ?_
        (fsStartRecvNone_substSrcOK envMap henv1
          (fun _ hp1 => ⟨hMono _ ⟨hp1.1.1.2.2.1, hp1.1.1.2.2.2.1⟩, hp1.1.1.2.2.2.2⟩)
          (.some .none) (Or.inr rfl))
      refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => ⟨trivial, trivial, H.htHFit⟩)
        (fsStartRecvNone_substSrcOK envMap henv1
          (fun _ hp1 => ⟨hMono _ ⟨hp1.1.1.1.2.2.1, hp1.1.1.1.2.2.2.1⟩, hp1.1.1.1.2.2.2.2⟩)
          .none (Or.inl rfl)) ?_
      refine SubstSrcOK.ite_noOp_fs henv1 _ rfl (fun _ _ _ => trivial) ?_ ?_
      · let P1p : Env (mCtx (tup0T :: Γ)) → Prop := fun ρM =>
          ρM.get (auxV _) = (idOf .A, idOf .B) ∧ HsInv tblCap sesCap cntCap (envHd ρM).1
        have hCkaRecvP := fsOpAuto0T CKAOp.ckaReceive (P' := P1p)
          (a := .pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0)))))) rfl
          (fun _ h => h.1) H.hOps.ckaReceive
        have hPrngUpP : SOK_E B0 P1p (ckaOpE CKAOp.prngUp
            (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (ckaOpE CKAOp.ckaReceive
              (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0))))))))))
            (fun _ _ => True) (3200000 + 6350000) :=
          (fsOp CKAOp.prngUp (P' := P1p) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
            (Qop := fun _ _ => True)
            (by rw [cpa_pair, cpa_snd]
                exact (liftReE_pair (pureAuto0 (Q' := fun _ _ => True) (.fst (.snd (.snd (.snd .v0))))
                    rfl (fun _ _ _ => trivial)) (liftReE_snd hCkaRecvP)).conseq
                  (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)
            (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
            H.hOps.prngUp).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
        have hRsInitP : SOK_E B0 P1p (.inl (u := .nat) (ckaOpE CKAOp.fsInitReceiver
            (.snd (ckaOpE CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v0))))
              (.snd (ckaOpE CKAOp.ckaReceive
                (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0)))))))))))))
            (fun _ rsv => RsvInlOK rsv) (3200000 + 6350000) := by
          rw [cpa_inl]
          exact (liftReE_inl (b := .nat) (fsOp CKAOp.fsInitReceiver (P' := P1p)
            (Qa := fun _ _ => True) (Pop := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
            (Qop := fun _ rs => shiftedRsInitPost rs)
            (by rw [cpa_snd]; exact (liftReE_snd hPrngUpP).conseq
                  (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
            (fun ρM _ hpM _ => by simp only [envHd_cons, envTl_cons]; exact hpM.1)
            H.hOps.fsInitReceiver)).conseq (fun _ h => h)
            (fun _ _ _ ⟨_, ⟨_, _, hrs⟩, hy⟩ => hy ▸ rsvInlOK_of_shifted hrs) (by omega)
        exact SubstSrcOK.conseq (SubstSrcOK.ret_fsPure henv1 rfl
          (liftReE_pair (liftReE_some (liftReE_some (liftReE_pair (liftReE_fst hCkaRecvP)
            (liftReE_pair (liftReE_fst hPrngUpP) hRsInitP))))
            (pureAuto0 (idOf := idOf) (B0 := B0) (P' := P1p)
              (Q' := fun _ h0 => HsInv (tblCap + 1) (sesCap + 1) cntCap h0) (.fst .v0) rfl
              (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hMono _ hpM.2)))
          (fun ρ1 hp1 _ => by
            rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩
            refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1.1), ?_⟩
            erw [env_eval_fsFst]; exact ⟨hp1.1.1.1.1.2.2.1, hp1.1.1.1.1.2.2.2.1⟩)
          (fun ρ1 _ hp1 _ ⟨⟨_, ⟨_, ⟨_, _, hrs⟩, rfl⟩, hy1⟩, hh0⟩ => by
            rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩
            exact ⟨⟨hh0, hp1.1.1.1.1.2.2.2.2⟩, fun _ _ _ hs => by
              rw [hy1] at hs; cases Option.some.inj (Option.some.inj hs); exact hrs⟩))
          (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega)
      · let P1k : Env (mCtx (tup0T :: Γ)) → Prop := fun ρM =>
          ρM.get (auxV _) = (idOf .A, idOf .B) ∧ HsInv tblCap sesCap cntCap (envHd ρM).1
        have hCkaRecv1 := fsOpAuto0T CKAOp.ckaReceive (P' := P1k)
          (a := .pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0)))))) rfl
          (fun _ h => h.1) H.hOps.ckaReceive
        refine bind_fs (idOf := idOf) (B0 := B0) (fsLiftEnv tup0T envMap)
          (.prod (.base CKASort.k) (mbHsTyAt ℓ Pt))
          (fun _ kv => MbBucketStepInv ℓ w Pt RInv (tblCap + 1) sesCap cntCap u kv.1.2 kv.2)
          (lookupMultiDFBucketFC_substSrcOK (P₀ := P1k) H.hw64 H.hOps H.hWs hLFit H.hTbl1Fit
            (fsLiftEnv tup0T envMap) (.snd (.var .zero)) (.fst .v0) (.fst (.snd .v0))
            (.snd (ckaOpE CKAOp.ckaReceive
              (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd (.snd .v0)))))))) henv1 rfl
            (fun ρ1 hp1 => (auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1.1))
            (fun ρ1 hp1 _ => by
              rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩
              refine ⟨(auxVar_fsFst _ _).trans (hAux _ hp1.1.1.1.1.1), ?_⟩
              erw [env_eval_fsFst]; exact ⟨hp1.1.1.1.1.2.2.1, hp1.1.1.1.1.2.2.2.1⟩)
            (pureAuto0 (.fst .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hpM.2))
            (pureAuto0 (.fst (.snd .v0)) rfl (fun _ _ _ => trivial))
            (by rw [cpa_snd]; exact (liftReE_snd hCkaRecv1).conseq
                  (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
            (fun ρ1 hp1 _ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1.1.1.1.2.2.2.2)) ?_
        let P2k : Env (mCtx (.prod (.base CKASort.k) (mbHsTyAt ℓ Pt) :: tup0T :: Γ)) → Prop :=
          fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧
            HsInv (tblCap + 1) sesCap cntCap (envHd ρM).2 ∧ (envHd (envTl ρM)).2.1 ≤ qep + 1
        have hCkaRecv2 := fsOpAuto0T CKAOp.ckaReceive (P' := P2k)
          (a := .pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd .v1)))))) rfl
          (fun _ h => h.1) H.hOps.ckaReceive
        have hReg2 := regSessMultiDFBucketE_sessOK (tCap := qep + 1) H.hOps H.hL1Fit H.htHFit
          H.hSIdxFit (P := P2k) (.snd .v0) (.fst (.snd .v1))
          (.snd (ckaOpE CKAOp.ckaReceive
            (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd .v1))))))))
          (fun _ h => h.1)
          (pureAuto0 (.snd .v0) rfl
            (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hpM.2.1))
          (pureAuto0 (.fst (.snd .v1)) rfl
            (fun ρM hpM _ => by rcases ρM with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact hpM.2.2))
          (by rw [cpa_snd]; exact (liftReE_snd hCkaRecv2).conseq
                (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        exact fsStartRecvLookupTail_substSrcOK (L := L) (QIdx := fun x => Fits w x)
          H.hOps envMap henv1 P2k (fun _ h => h.1)
          (fun ρ2 hp2 => by
            rcases ρ2 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨⟨_, t0, _⟩, _⟩, _⟩⟩
            have ht0Le : t0 ≤ qep + 1 := by
              have h1' : (!decide (qep + 1 < t0)) = true := ((Bool.and_eq_true _ _).mp hp2.1.1.1.2).1
              simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1'
              exact Nat.le_of_not_lt h1'
            refine ⟨⟨(auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans
                (hAux _ hp2.1.1.1.1.1.1)), ?_⟩, hp2.2.2.2.2⟩
            erw [env_eval_fsFst, env_eval_fsFst]; exact ⟨⟨hp2.2.2.1, hp2.2.2.2.1⟩, ht0Le⟩)
          (.pair (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd (.snd .v1))))))
          (.fst (.snd (.snd (.snd .v1)))) rfl rfl _
          (hReg2.conseq (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega))
    exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
      (fun _ yr _ ⟨⟨⟨⟨hP, hB⟩, hR⟩, hrs⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hrs⟩) (by clear * -; omega)
  · let restT : Ty (prngSigAt ℓ Pt) := .prod .nat (.prod (.base CKASort.γ) (.base CKASort.t))
    let tup0T : Ty (prngSigAt ℓ Pt) := .prod (mbHsTyAt ℓ Pt) restT
    have hCore : FSOK stage la sIdx qep' qR B0 envMap rExpr P
        (fsMultiDFBucketPaperMainStartRecvC Δbucket qep tL par hE ctxE pE tE γE σE tnE)
        (fun _ yr => (HsInv (tblCap + 1) (sesCap + 1) cntCap yr.1.2 ∧ RInv u yr.2) ∧
          ∀ γ' σ' rs, yr.1.1 = some (some (γ', σ', rs)) → RsvInlOK rs)
        (0 + (3250000 + max (max 0 0) 3200000)) := by
      dsimp only [fsMultiDFBucketPaperMainStartRecvC]
      refine bind_fs (idOf := idOf) (B0 := B0) envMap tup0T
        (fun _ tup => MbBucketStepInv ℓ w Pt RInv tblCap sesCap cntCap u tup.1.1 tup.2)
        (ret_noOp_fs hwEnv hrWire (.pair hE (.pair tE (.pair γE tnE)))
          (by simp only [noOpExpr, hhNo, htNo, hγNo, htnNo, Bool.and_self])
          (fun ρ hp hρ => let ⟨f1, _, _, f4, f5, _, f7, _⟩ := hPre ρ hp hρ; ⟨f1, f4, f5, f7⟩)
          (fun ρ hp hρ => (hPre ρ hp hρ).2.2.2.2.2.2.2)) ?_
      have henv1 := hw_fsFst tup0T hwEnv
      refine SubstSrcOK.caseOpt_fsPure henv1 (Qe₀ := fun _ _ => True)
        (fsHonestCache_sessOK H.hOps (cacheE := fsMultiDFBucketHsCache (.fst .v0))
          (tE := .fst (.snd .v0)) (tnE := .snd (.snd (.snd .v1))) rfl rfl rfl)
        (fun ρ1 hp1 _ => (auxVar_fsFst _ _).trans (hAux _ hp1.1)) ?_
        (fsHonestSome_substSrcOK H.hOps hMono (RInv0 := RInv u)
          (fun _ _ h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩) envMap henv1 hAux
          (γtPairE := .pair (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1)))) rfl)
      refine SubstSrcOK.ite_noOp_fs henv1 _
        (by dsimp only [orE, noOpExpr, Expr.v0]
            rw [noOpExpr_validGuessBucketParPaperE Δbucket tL par rfl]; rfl)
        (fun ρ1 _ _ => ⟨⟨⟨H.hqep1Fit, trivial⟩, exprFitsW_validGuessBucketParPaperE H.hw64 par
          H.htLFit (.fst (.snd .v0)) (evalEnvMap (fsLiftEnv tup0T envMap) ρ1) trivial⟩,
          ⟨trivial, trivial, H.htHFit⟩⟩)
        (fsStartRecvNone_substSrcOK envMap henv1
          (fun _ hp1 => ⟨hMono _ ⟨hp1.1.1.2.2.1, hp1.1.1.2.2.2.1⟩, hp1.1.1.2.2.2.2⟩)
          .none (Or.inl rfl))
        (fsStartRecvNone_substSrcOK envMap henv1
          (fun _ hp1 => ⟨hMono _ ⟨hp1.1.1.2.2.1, hp1.1.1.2.2.2.1⟩, hp1.1.1.2.2.2.2⟩)
          (.some .none) (Or.inr rfl))
    exact (SubstSrcOK.withValFitsW hCore).conseq (fun _ h => h)
      (fun _ yr _ ⟨⟨⟨⟨hP, hB⟩, hR⟩, hrs⟩, hv⟩ => ⟨⟨hv.1.2, hP, hB, hR⟩, hrs⟩) (by omega)

/-- `SubstSrcOK` for `initFSMultiDFBucketPaperEStateC L Δbucket qep tL par (.bool false)`. -/
theorem initFSMultiDFBucketPaperEStateC_substSrcOK
    {n q : ℕ} {stage la : Bool} {sIdx qep' qR B0 L Δbucket qep epCap idxCap maxAccCap : ℕ}
    {tL : Option ℕ} {par : Bool} {pqB addrB serB mEqE hEqE mEqM hEqM : ℕ} (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB serB mEqE hEqE mEqM hEqM)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (hWqPt : Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ 3100000)
    (hL1Fit : Fits w (L + 1)) (hqep1Fit : Fits w (qep + 1)) (htHFit : Fits w (healEpoch tL))
    (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (hSIdxFit : Fits w ((L - 1) * (qep + 1) + L)) {RInv : ℕ → rStD → Prop}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty sSig)}
    (envMap : EMap Γ Δ) (rExpr : Expr aFig8Ops Δ rStT) {P : Env Δ → Prop}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hR0 : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → RInv 0 (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (initFSMultiDFBucketPaperEStateC L Δbucket qep tL par (.bool false))
      (fun _ yr => ValFitsW w sEnc (mapTy (fSortCKA ℓ Pt) (mbEsTyAt ℓ Pt)) yr.1 ∧
        GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap 0 (FsVpInv (ℓ := ℓ) (Pt := Pt) 0 0 0)
          (FsRecOK ℓ q n Pt) yr.1.1 ∧
        MbBucketStepInv ℓ w Pt RInv 1 1 0 0 yr.1.2.1 yr.2) (L * 70000000 + 40000000) := by
  have h1Fit : Fits w 1 := fits_of_lt64 hw64 (by norm_num)
  have H : BucketSubHyp (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      B0 L Δbucket qep tL 0 pqB addrB serB mEqE hEqE mEqM hEqM :=
    ⟨hw64, hOps, hWs, hL1Fit, hqep1Fit, htHFit, htLFit, hSIdxFit, h1Fit⟩
  have henv3 := hw_fsFst (.base CKASort.kc) (hw_fsFst (.base CKASort.kr) (hw_fsFst .bool hwEnv))
  let P3 : Env (mCtx (.base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)) → Prop :=
    fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B)
  dsimp only [initFSMultiDFBucketPaperEStateC]
  exact (fsInitEStateCore_substSrcOK (n := n) (q := q) (epCap := epCap) (idxCap := idxCap)
    (maxAccCap := maxAccCap) (L := L) hw64 hOps hWs (HsInv0 := HsInv 1 0 0) (HsInv1 := HsInv 1 1 0)
    (RInv0 := RInv 0) (Qreg := fun _ => True) envMap rExpr hwEnv hrWire hAux hR0 _
    ((rootFSMultiDFBucketPaperC_substSrcOK (P₀ := P3) H hPt hWqPt
      (fsLiftEnv (.base CKASort.kc) (fsLiftEnv (.base CKASort.kr) (fsLiftEnv .bool envMap)))
      (.snd (.var .zero)) fsMultiDFBucketHsEmptyE (.nat 0) (.bool false)
      (ckaOpE CKAOp.lamI .unit) (ckaOpE CKAOp.prngInit .v1) henv3 rfl
      (fun ρ3 hp3 => (auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans
        ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))))
      (fun ρ3 hp3 _ => (auxVar_fsFst _ _).trans ((auxVar_fsFst _ _).trans
        ((auxVar_fsFst _ _).trans (hAux _ hp3.1.1.1))))
      (pureAuto0 fsMultiDFBucketHsEmptyE rfl
        (fun _ _ _ => ⟨⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _,
            fun _ _ _ _ _ h => nomatch h⟩,
          fun _ _ h => by
            dsimp only [fsMultiDFBucketHsEmptyE, fsMultiDFBucketHsMk, compilePureAuxExpr,
              Expr.eval] at h
            cases h⟩))
      (pureAuto0 (.nat 0) rfl (fun _ _ _ => rfl))
      (fsOpAuto0T CKAOp.lamI (P' := P3) (a := .unit) rfl (fun _ h => h) hOps.lamI)
      (fsOpAuto0T CKAOp.prngInit (P' := P3) (a := .v1) rfl (fun _ h => h) hOps.prngInit)
      (pureAuto0 (Q' := fun _ _ => True) (.bool false) rfl (fun _ _ _ => trivial))
      (fun ρ3 hp3 hρ3 => by
        rcases ρ3 with _ | ⟨⟨_, r2⟩, _ | ⟨⟨_, r1⟩, _ | ⟨⟨_, r0⟩, ρ⟩⟩⟩
        have hrEq : r2 = rExpr.eval ρ := hp3.2.trans (hp3.1.2.trans hp3.1.1.2)
        exact hrEq ▸ hR0 ρ hp3.1.1.1 hρ3.2.2.2)).conseq
      (fun _ h => h) (fun _ _ _ h => ⟨⟨h.1.2.1, h.1.2.2.1⟩, h.1.2.2.2⟩) le_rfl)
    (regSessOptMultiDFBucketE L tL (.snd .v0) (.nat 0) (.snd (.snd (.fst .v0))))
    ((regSessOptMultiDFBucketE_sessOK (tCap := qep + 1) hOps hL1Fit htHFit hSIdxFit
      (.snd .v0) (.nat 0) (.snd (.snd (.fst .v0))) (Qt := fun _ t0 => t0 = 0)
      (Qs := fun _ _ => True) (fun _ h => h.1)
      (pureAuto0 (.snd .v0) rfl (fun ρM hpM _ => by rcases ρM with _ | ⟨⟨_, _⟩, _⟩; exact hpM.2))
      (pureAuto0 (.nat 0) rfl (fun _ _ _ => rfl))
      (pureAuto0 (.snd (.snd (.fst .v0))) rfl (fun _ _ _ => trivial))
      (fun _ _ _ _ ht0 _ => by omega)).conseq
      (fun _ h => h) (fun _ _ _ h => ⟨trivial, h.2⟩) (by omega))
    (by omega)).conseq (fun _ h => h)
    (fun _ _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ⟨h3, h4.1, h4.2, h5⟩⟩) le_rfl

end HelpersBody
end BucketSubroutines

/-! ## §3. Full `FsHooksSubstSOK` Assembly (`hooksFSMultiDFBucketPaperModeC`) -/

section HooksBundleAssembly

open Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK (FsChalAnsOK FsHookStepInv
  fsChalAnsOK_opCap fsHookStepInv_hr01 fsHookStepInv_hr12 fsMultiDFBucketFsSendC_substSrcOK
  fsMultiDFBucketModeRevealC_substSrcOK fsMultiDFBucketPaperFsRecvC_substSrcOK)

/-- **Byte-cap-free `FsHooksSubstSOK` on `hooksFSMultiDFBucketPaperModeC`** (`#59`, `SESS-ODF-9`). -/
theorem hooksFSMultiDFBucketPaperModeC_substSOK
    {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey) {stage_u : ℕ} (stage la gMain par : Bool) (tL : Option ℕ)
    {sIdx qep' qR B0 L Δcka Δbucket qep : ℕ}
    {epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost : ℕ}
    {tblPre tblPost sesPre sesPost cntPre cntPost u0 : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqR : qR ≤ 2 * q + 2)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (pos_of_ge64 hw64))
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat))
    (hB0Fit : Fits w (B0 + maxForwardJumps)) (hL1Fit : Fits w (L + 1)) (hqep1Fit : Fits w (qep + 1))
    (htHFit : Fits w (healEpoch tL))
    (htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w Δbucket ∧ Fits w (x + Δbucket))
    (hRegCapFit : Fits w ((L - 1) * (qep + 1) + L)) (hsIdxFit : Fits w sIdx)
    (hEpDelta : Fits w (epCap + (2 + Δcka))) (htbl : tblPre + 1 ≤ tblPost) (hTblFit : Fits w tblPost)
    (hses : sesPre + 1 ≤ sesPost) (hCntStep : cntPre + 1 ≤ cntPost) (hCntLtL : cntPre < L)
    (hCntFit : Fits w cntPost) (hu2 : u0 + 2 ≤ 2 * q + 2) (htcStep : tcPre + 1 ≤ tcPost)
    (htcLeEp : tcPost ≤ epCap) (htcBound : tcPre ≤ 2 * q + 6) (htc60 : tcPre < 2 ^ 60)
    (hscStep : scPre + 1 ≤ scPost) (hsc60 : scPost < 2 ^ 60)
    (hskStep : skPre + maxForwardJumps ≤ skPost) (hskBound : skPre ≤ (q + 2) * 50000)
    (hBAcc : B0 ≤ maxAccCap) (huAcc : (2 * q + 2) * (maxForwardJumps + 1) ≤ maxAccCap)
    (hCapAcc : fsCapNat ≤ maxAccCap) (hAcc192 : maxAccCap < 2 ^ 192) :
    let hw0 := pos_of_ge64 hw64
    let Ans := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
    let Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
      (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q)).W
    let RInv := RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q + 2)
    let qB := OuterDFFsRouterSOK.fsRouterMacroQBudget (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) ℓ w n q qR Pt idOf
    FsHooksSubstSOK (idOf := idOf) hw0 Ans Wd n q stage_u stage la sIdx qep' qR B0
      (hooksFSMultiDFBucketPaperModeC L B0 Δcka Δbucket qep gMain tL par la)
      epCap idxCap maxAccCap used tcPre tcPost scPre scPost skPre skPost
      (FsHookStepInv (ℓ := ℓ) (w := w) (MbBucketPrefix ℓ w Pt tblPre sesPre) RInv cntPre u0)
      (FsHookStepInv (ℓ := ℓ) (w := w) (MbBucketPrefix ℓ w Pt tblPost sesPost) RInv cntPre u0)
      (FsHookStepInv (ℓ := ℓ) (w := w) (MbBucketPrefix ℓ w Pt tblPost sesPost) RInv cntPost (u0 + 2))
      (L * 100000000 + 60000000) (qB .cs + max (qB .tr) (qB .ch) + (240000 * ℓ + 1200000000))
      (L * 20000000 + 30000000)
      (max (489 * n + 65000 * ℓ + 159000000000)
        (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij)))
      (qB .cs) := by
  intro hw0 Ans Wd RInv qB
  obtain ⟨hWs, hWqPt⟩ := fsSamplerBounds_opCap hw64 hw192 hPt hfin
  have hc := routerQueryCert_concrete_u idOf stage la hw64 hw192 hq32 hqR hsIdxFit hSlot hPt hfin
  have hAns := fsChalAnsOK_opCap (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
  have hOps := fsMultiOpCerts_deliverEC (q := q) hw0 hw64 hw192 hPt hfin idOf B0 hB0Fit
    (deliverEC_headroom_of_slot hSlot)
  have hK := (OuterDFFsRouterSOK.fsMultiRouterBudget_of_slotHeadroom_fits hw64 hq32 hqR hsIdxFit
    hSlot).1.fits_cap
  have Hsub : BucketSubHyp (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      B0 L Δbucket qep tL tblPre (fsSendByteCap ℓ) (fsSendByteCap ℓ) (fsRecvByteCap ℓ n)
      (2 ^ 24) (fsRecvByteCap ℓ n + 2 ^ 24) (2 * fsSendByteCap ℓ + 16)
      (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23) :=
    ⟨hw64, hOps, hWs, hL1Fit, hqep1Fit, htHFit, htLFit, hRegCapFit, fits_mono htbl hTblFit⟩
  have hu60 : u0 + 2 < 2 ^ 60 := by clear * - hu2 hq32; bound_solve
  have hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄,
      u₁ ≤ u₂ → u₂ ≤ 2 * q + 2 → RInv u₁ r0 → RInv u₂ r0 := fun _ _ _ hu huM hr =>
    routerBoundedInv_mono hu huM hr
  refine
    { hr01 := fsHookStepInv_hr01 fun _ hp =>
        hp.mono (le_trans (Nat.le_succ _) htbl) (le_trans (Nat.le_succ _) hses)
      hr12 := fsHookStepInv_hr12 (Nat.le_of_succ_le hCntStep) (Nat.le_add_right u0 2) hu2 hRMono
      tc_step := htcStep, tc_le_ep := htcLeEp, sc_step := hscStep, sc_lt60 := hsc60
      sk_step := hskStep, commit_eq := fun _ _ _ _ _ => rfl
      startSend_ok := ?_, fsSend_ok := ?_, startRecv_ok := ?_, fsRecv_ok := ?_, reveal_ok := ?_ }
  · intro _ _ envMap rExpr hE ctxE pE tE γE σE ccoinsE _ hwEnv hrWire hhNo hctxNo hpNo htNo hγNo
      hσNo hcNo hAux hPre
    exact (fsMultiDFBucketPaperStartSendC_substSrcOK (qep' := qep') (RInv := RInv)
      (tblCap := tblPre) (sesCap := sesPre) (cntCap := cntPre) (u := u0) Hsub hPt hWqPt
      envMap rExpr hE ctxE pE tE γE σE ccoinsE hwEnv hrWire hhNo hctxNo hpNo htNo hγNo hσNo hcNo
      hAux (fun ρ hp hρ => by
        have hp0 := hPre ρ hp hρ; simp only [compilePureAuxExpr_fsLite_eq_fsPure] at hp0; exact hp0)).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨hInv, hPost⟩ => ⟨fsHookStepInv_hr01 (fun _ hp => hp.mono htbl hses) _ _ hInv, hPost⟩)
      le_rfl
  · intro _ _ envMap rExpr hE ctxE pE tE vE hdrE mE pairE _ hwEnv hrWire hhNo hctxNo hpNo htNo
      hvNo hhdrNo hmNo hpairNo hAux hPre
    exact (fsMultiDFBucketFsSendC_substSrcOK (laAux := la) (qep' := qep') (epCap := epCap)
      (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre) (scPre := scPre)
      (skPre := skPre) (HPrefix1 := MbBucketPrefix ℓ w Pt tblPost sesPost) hc hAns hOps hK hsIdxFit
      hEpDelta hPt hscStep hsc60 hCntStep hCntFit hu2 hu60 hRMono envMap rExpr hE ctxE pE tE vE
      hdrE mE pairE hwEnv hrWire hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux (fun ρ hp hρ => by
        have hp0 := hPre ρ hp hρ; simp only [compilePureAuxExpr_fsLite_eq_fsPure] at hp0; exact hp0)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_le_add_left (fsSendOpWork_le ℓ) _)
  · intro _ _ envMap rExpr hE ctxE pE tE γE σE tnE _ hwEnv hrWire hhNo hctxNo hpNo htNo hγNo hσNo
      htnNo hAux hPre
    exact (fsMultiDFBucketPaperModeStartRecvC_substSrcOK (gMain := gMain) (qep' := qep')
      (RInv := RInv) (tblCap := tblPre) (sesCap := sesPre) (cntCap := cntPre) (u := u0) Hsub
      envMap rExpr hE ctxE pE tE γE σE tnE hwEnv hrWire hhNo hctxNo hpNo htNo hγNo hσNo htnNo hAux
      (fun ρ hp hρ => by
        have hp0 := hPre ρ hp hρ; simp only [compilePureAuxExpr_fsLite_eq_fsPure] at hp0
        exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2.1, hp0.2.2.2.2.2.1,
          hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1⟩)).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨hInv, hPost⟩ => ⟨fsHookStepInv_hr01 (fun _ hp => hp.mono htbl hses) _ _ hInv, hPost⟩)
      le_rfl
  · intro _ _ envMap rExpr hE ctxE pE tE vE hdrE ctE recE _ hwEnv hrWire hhNo hctxNo hpNo htNo
      hvNo hhdrNo hctNo hrecNo hAux hPre
    exact (fsMultiDFBucketPaperFsRecvC_substSrcOK (laAux := la) (qep' := qep') (Δcka := Δcka)
      (epCap := epCap) (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre)
      (scPre := scPre) (skPre := skPre) (HPrefix1 := MbBucketPrefix ℓ w Pt tblPost sesPost)
      hc hAns hOps hw64 hℓ (fits_mono (Nat.le_succ _) hL1Fit) hsIdxFit hEpDelta hBAcc huAcc
      hCapAcc hAcc192 hCntLtL (Nat.le_of_succ_le hCntStep) hu2 hRMono envMap rExpr hE ctxE pE tE
      vE hdrE ctE recE hwEnv hrWire hhNo hctxNo hpNo htNo hvNo hhdrNo hctNo hrecNo hAux (fun ρ hp hρ => by
        have hp0 := hPre ρ hp hρ; simp only [compilePureAuxExpr_fsLite_eq_fsPure] at hp0; exact hp0)).conseq
      (fun _ h => h) (fun ρ _ _ hPost => by
        dsimp only [RInv, OuterDFFsHooksSOK.FsRecvPost] at hPost ⊢
        refine ⟨hPost.1, fun v' idx mOut h => ?_⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := hPost.2 v' idx mOut h
        simp only [compilePureAuxExpr_fsLite_eq_fsPure]
        refine ⟨h1, h2, h3, h4, ?_⟩
        cases v' <;>
          cases hv0 : ((compilePureAuxExpr
            (SessionCostedFig8.BundlesCompilers.fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0
              ($ᵗ (BitVec 256))) vE).eval (evalEnvMap envMap ρ)) <;>
            (rw [hv0] at h5; exact h5))
      (max_le_max (fsRecvOpWork_le hw64) le_rfl)
  · intro _ _ envMap rExpr hE ctxE pE vpE _ hwEnv hrWire hhNo hctxNo hpNo hvpNo hAux hPre
    exact (fsMultiDFBucketModeRevealC_substSrcOK (gMain := gMain) (laAux := la) (qep' := qep')
      (epCap := epCap) (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre)
      (scPre := scPre) (skPre := skPre) (HPrefix0 := MbBucketPrefix ℓ w Pt tblPre sesPre)
      (HPrefix1 := MbBucketPrefix ℓ w Pt tblPost sesPost) hc hAns hw192
      (fits_mono (Nat.le_succ _) hL1Fit) hsIdxFit htHFit hPt htcBound htc60
      (lt_of_lt_of_le (Nat.lt_of_succ_le hscStep) (Nat.le_of_lt hsc60)) hskBound
      (fun _ hp => hp.mono (le_trans (Nat.le_succ _) htbl) (le_trans (Nat.le_succ _) hses))
      (Nat.le_of_succ_le hCntStep) hu2 hRMono envMap rExpr hE ctxE pE vpE hwEnv hrWire hhNo
      hctxNo hpNo hvpNo hAux (fun ρ hp hρ => by
        have hp0 := hPre ρ hp hρ; simp only [compilePureAuxExpr_fsLite_eq_fsPure] at hp0; exact hp0)).conseq
      (fun _ h => h) (fun _ _ _ ⟨hInv, hOut, _⟩ => ⟨hInv, hOut⟩) le_rfl

end HooksBundleAssembly

end Computational.Proofs.WordRAM.Session.OuterDFFsUBucketHooksSOK
