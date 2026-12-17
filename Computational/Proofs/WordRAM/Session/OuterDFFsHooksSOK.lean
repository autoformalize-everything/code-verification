/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK  -- proof-setup: allow-public-import FsVpInv, FsRecOK, FsSendMsgOK, FsSendCtOK, FsRecvMsgOK, FsMultiOpCerts, FsOuterQPre, FsOuterQPost, and SubstSrcOK appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import fsMultiDFBucketPaperFsRecvC, fsMultiDFBucketForgedHdrRevealC, and fsMultiDFBucketModeRevealC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import DFPkgFs appears in dummyFig8SmDFRed_dfPkgFs
import Computational.Proofs.WordRAM.ProofLibBridge
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.RedFSAuthBody
import Computational.Proofs.WordRAM.Session.RedFSAuthPosts
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK

/-!
# Shared Multi-Session FS-AEAD Hook `SubstSrcOK` Certificates (`OuterDFFsHooksSOK`)

**Not trusted.** Proves shared `SubstSrcOK` certificates for the multi-session FS-AEAD hooks
consumed by `#56` (`SESS-ODF-6`, `B_fs` over `fsMultiHsTy`) and `#59` (`SESS-ODF-9`, `B_fs_u`
over `fsMultiDFBucketHsTy`):

1. **§1 Strengthened Book & Step Hook Invariants (`FsBookStrongOK`, `FsHookStepInv`)**
2. **§2 Challenger Answer & `FsOuterQPost` Unpackers (`FsChalAnsOK`, `fsChalAnsOK_opCap`)**
3. **§3–§5 Unified Hook `SubstSrcOK` Certificates (`fsSend`, `fsRecv`, `reveal`) & `dummyFig8SmDFRed`**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (healedByE maxN orE pGet)
open CryptoGames.SM.Construction (Mode anyExtMultiDFVRE fsMultiDFBucketForgedHdrRevealC
  fsMultiDFBucketFsSendC fsMultiDFBucketHsBook fsMultiDFBucketHsCache fsMultiDFBucketHsGetBookAt
  fsMultiDFBucketHsLfWin fsMultiDFBucketHsMk fsMultiDFBucketHsSessionsTbl fsMultiDFBucketHsSetBookAt
  fsMultiDFBucketHsSetLfWin fsMultiDFBucketHsTableTbl fsMultiDFBucketHsTy fsMultiDFBucketModeRevealC
  fsMultiDFBucketPaperFsRecvC fsMultiDFBucketRevealC fsMultiDFSessBookTy fsMultiFsRecvC
  fsMultiFsSendC fsMultiHsBook fsMultiHsCache fsMultiHsGetBookAt fsMultiHsLfWin fsMultiHsMk
  fsMultiHsSessions fsMultiHsSetBookAt fsMultiHsSetLfWin fsMultiHsTable fsMultiHsTy
  fsMultiRevealC fsMultiVpTy fsTransEntryTy fsTransFilterE fsTransFindE fsaeadMultiHeaderAdIface
  healEpoch rangeListC unliftMultiDFVRE unliftMultiVRE)
open CryptoGames.SM.Engine (cGsEpoch cGsTL cGsTy cRecMsg cRecTy cSafeChE realPartyE vpId vpMk
  vpRoot vpTcur vpTcurNat vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp Env Expr FSAEADTag IdKey Iface Ops PlainT Sig Ty Var atomicFig8Ops
  atomicSessionOps atomicSig ckaStT fig8HdrT fig8SmCodecDF fsRecvStT fsRrDec fsSendStOfV fsSendStT
  fsaeadHeaderIface lctOfV lctT lpubOfV lpubT)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst exprWk1 exprWk1_eval fsMultiPureAuxBundle liftEnv1 liftEnvFst
  routerQueryMacro routerStTy toFsTag)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fsAnsCap sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_fsSendStOfV_len_eq
  encode_nat_len_le_of_lt_pow sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound
  dummyFig8SmDFRed_dfSimPkg fig8DFROutBound_inr_inr_none valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK exprFitsW_healedByE
  exprFitsW_maxN exprFitsW_orE exprFitsW_pGet)
open Computational.Proofs.WordRAM.Session.OuterDFFsAdapters (FsMultiOpCerts
  SubstSrcOK.le_work SubstSrcOK.query_router_noOp SubstSrcOK.withValFitsW
  envFitsW_evalEnvMap_wire outerDFQinOf_valFitsW prngSigAt toFsMultiCod toFsMultiDom)
open Computational.Proofs.WordRAM.Session.OuterDFFsEngineSOK (FsOuterQPost FsOuterQPre FsRecOK
  FsRecvMsgOK FsSendCtOK FsSendMsgOK FsVpInv SubstSrcOK.bind_fs SubstSrcOK.caseOpt_fsPure
  SubstSrcOK.caseOpt_noOp_fs SubstSrcOK.caseSum_noOp_fs SubstSrcOK.ite_fsPure
  SubstSrcOK.ite_noOp_fs SubstSrcOK.of_false SubstSrcOK.pointwise SubstSrcOK.ret_fsPure
  SubstSrcOK.ret_noOp_fs_mp compilePureAuxExpr_fsMulti_eq_fsPure exprFitsW_anyExtMultiDFVRE
  exprFitsW_of_isAutoFitsZero exprFitsW_unliftMultiDFVRE fig8DFROutBound_arm2_fs fsRecvByteCap
  fsRecvMsgOK_of_bytes_sum fsRecvMsgOK_of_send fsSendByteCap fsTransFilterE_sessOK
  fsTransFindE_sessOK isAutoFitsZero isAutoFitsZero_compilePureAuxExpr isWireOnly_wk1
  noOpExpr_of_isAutoFitsZero rangeListC_substSrcOK unliftMultiDFVRE_eval_props
  unliftMultiVRE_eq_df)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_fst liftReE_inl liftReE_inr liftReE_ite liftReE_none liftReE_not
  liftReE_pair liftReE_snd liftReE_some liftReE_tget liftReE_tset liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (sessOpByteCap shiftedBfsRecvOpCap
  shiftedBfsSendOpCap shiftedFsRecvPost shiftedFsRecvPre shiftedFsSendPost shiftedFsSendPre)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_op)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgFs outerDFQinOf)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerPrimCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (exprWork_of_noOpExpr isWireOnly
  isWireOnly_liftEnv1 isWireOnly_liftEnvFst isWireOnly_renameM liftQFree_of_noOpExpr noOpExpr
  noOpExpr_compilePureAuxExpr)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (encode_opt_lct_length_eq)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn LocalRouterOut fsAuthCapIn
  fsAuthCapK lPubOfExpr_eval_bytes_sum_le localRouterOut_dl_idx_le localRouterOut_ij_idx_le
  sessSendMaxF8_le_fsAuthCapK trans_msg_bytes_le)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (le_maxWNat_of_fits lpubShp maxWNat
  ofCaps sat_bv256 sat_plain sat_u32)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (sat_pt_of_len valFitsW_bytes_of_len)

/-! ## §1. Strengthened Book & Step Hook Invariants (`FsBookStrongOK`, `FsHookStepInv`) -/

section BookAndStepInv

abbrev mBookTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiDFSessBookTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev fsMultiHdrIface (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :=
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

abbrev mVpTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev mHsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev mbHsTyAt (ℓ : ℕ) (Pt : Type) : Ty (prngSigAt ℓ Pt) :=
  fsMultiDFBucketHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Polymorphic 5-tuple hook state type unifying `mHsTyAt` (`#56`) and `mbHsTyAt` (`#59`). -/
@[expose, reducible] def hsBookTailTy {ℓ : ℕ} {Pt : Type}
    (t1 t2 t3 : Ty (prngSigAt ℓ Pt)) : Ty (prngSigAt ℓ Pt) :=
  .prod t1 (.prod t2 (.prod t3 (.prod (.tbl (.opt (mBookTyAt ℓ Pt))) .bool)))

@[expose] def FsBookStrongOK (ℓ cntCap : ℕ) (Pt : Type) [BitCodec Pt]
    (bk : (mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)).denote) : Prop :=
  bk.2.1 ≤ cntCap ∧ bk.2.2.length ≤ cntCap ∧
  ∀ e ∈ bk.2.2, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23

theorem FsBookStrongOK.mono {ℓ c1 c2 : ℕ} {Pt : Type} [BitCodec Pt] (hc : c1 ≤ c2)
    {bk : (mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)).denote} (h : FsBookStrongOK ℓ c1 Pt bk) :
    FsBookStrongOK ℓ c2 Pt bk :=
  ⟨h.1.trans hc, h.2.1.trans hc, h.2.2⟩

@[expose] def FsBookStrongTblOK (ℓ cntCap : ℕ) (Pt : Type) [BitCodec Pt]
    (book : ℕ → Option ((mapTy (fSortCKA ℓ Pt) (mBookTyAt ℓ Pt)).denote)) : Prop :=
  ∀ s bk, book s = some bk → FsBookStrongOK ℓ cntCap Pt bk

theorem fsBookStrongTblOK_mono {ℓ c1 c2 : ℕ} {Pt : Type} [BitCodec Pt] (hc : c1 ≤ c2)
    {book} (h : FsBookStrongTblOK ℓ c1 Pt book) : FsBookStrongTblOK ℓ c2 Pt book :=
  fun s bk hs => (h s bk hs).mono hc

private theorem fsBookStrongTblOK_set {ℓ cntCap : ℕ} {Pt : Type} [BitCodec Pt]
    {book} (h : FsBookStrongTblOK ℓ cntCap Pt book) (s0 : ℕ) {bk0}
    (hbk0 : FsBookStrongOK ℓ cntCap Pt bk0) :
    FsBookStrongTblOK ℓ cntCap Pt (fun s => if s = s0 then some bk0 else book s) := by
  intro s bk hs; by_cases heq : s = s0
  · subst heq; simp only [↓reduceIte, Option.some.injEq] at hs; exact hs ▸ hbk0
  · simp only [heq, ↓reduceIte] at hs; exact h s bk hs

/-- Unified hook + router step invariant for `HR0` / `HR1` / `HR2` in `FsHooksSubstSOK`. -/
@[expose] def FsHookStepInv {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    (HPrefix : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote × (mapTy (fSortCKA ℓ Pt) t3).denote → Prop)
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (cntCap u : ℕ)
    (h : (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote)
    (r : (routerStTy ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)) h ∧
  HPrefix (h.1, h.2.1, h.2.2.1) ∧ FsBookStrongTblOK ℓ cntCap Pt h.2.2.2.1 ∧ RInv u r

theorem fsHookStepInv_hr01 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {HPrefix0 HPrefix1 : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote × (mapTy (fSortCKA ℓ Pt) t3).denote → Prop}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {cntCap u : ℕ}
    (hPref : ∀ p, HPrefix0 p → HPrefix1 p)
    (h : (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote) (r : (routerStTy ℓ Pt).denote)
    (h0 : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix0 RInv cntCap u h r) :
    FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntCap u h r :=
  ⟨h0.1, hPref _ h0.2.1, h0.2.2.1, h0.2.2.2⟩

theorem fsHookStepInv_hr12 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {HPrefix1 : (mapTy (fSortCKA ℓ Pt) t1).denote ×
      (mapTy (fSortCKA ℓ Pt) t2).denote × (mapTy (fSortCKA ℓ Pt) t3).denote → Prop}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop} {cntPre cntPost u0 u2 uMax : ℕ}
    (hCnt : cntPre ≤ cntPost) (hu : u0 ≤ u2) (huMax : u2 ≤ uMax)
    (hRMono : ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : (routerStTy ℓ Pt).denote⦄,
      u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0)
    (h : (mapTy (fSortCKA ℓ Pt) (hsBookTailTy t1 t2 t3)).denote) (r : (routerStTy ℓ Pt).denote)
    (h1 : FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPre u0 h r) :
    FsHookStepInv (ℓ := ℓ) (w := w) HPrefix1 RInv cntPost u2 h r :=
  ⟨h1.1, h1.2.1, fsBookStrongTblOK_mono hCnt h1.2.2.1, hRMono hu huMax h1.2.2.2⟩

end BookAndStepInv

/-! ## §2. Challenger Answer & `FsOuterQPost` Unpackers (`FsChalAnsOK`, `fsChalAnsOK_opCap`) -/

section ChalAnsUnpack

structure FsChalAnsOK (ℓ w n q : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w)
    (Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) hw0)) : Prop where
  tr_ok : ∀ x ct, Ans (.inr (.inr .tr)) x (some ct) → FsSendCtOK ℓ q n Pt ct
  ch_ok : ∀ x ct, Ans (.inr (.inr .ch)) x (some ct) → FsSendCtOK ℓ q n Pt ct
  dl_ok : ∀ x idx mo, Ans (.inr (.inr .dl)) x (some (.inr (idx, mo))) →
    idx ≤ fsCapNat ∧ idx < 2 ^ 192 ∧ (∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
  ij_ok : ∀ x idx mo, Ans (.inr (.inr .ij)) x (some (.inr (idx, mo))) →
    idx ≤ fsCapNat ∧ idx < 2 ^ 192 ∧ (∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m)
  cs_ok : ∀ x ss, Ans (.inr (.inr .cs)) x (some ss) →
    (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096

private theorem fsSendCtOK_of_len {ℓ n q : ℕ} {Pt : Type} [BitCodec Pt]
    (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (hlen : (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ fsAnsCap ℓ q n .tr) :
    FsSendCtOK ℓ q n Pt ct := by
  have hlen' := hlen; rw [encode_opt_lct_length_eq (ℓ := ℓ) (Pt := Pt) ct] at hlen'
  dsimp only [fsAnsCap] at hlen'; exact ⟨by bound_solve, Or.inr hlen⟩

private theorem fsRecvOut_of_len {ℓ n q : ℕ} {Pt : Type} [BitCodec Pt]
    (idx : ℕ) (mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))
    (hlen : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
      (fun p => (lpubOfV p.1, p.2)) (.inr (idx, mo))))).length ≤ fsAnsCap ℓ q n .dl)
    (hidx : idx < fsCapNat + 1) :
    idx ≤ fsCapNat ∧ idx < 2 ^ 192 ∧ (∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m) := by
  have hcap192 : fsCapNat < 2 ^ 192 := by dsimp only [fsCapNat]; norm_num
  refine ⟨Nat.le_of_lt_succ hidx, lt_of_le_of_lt (Nat.le_of_lt_succ hidx) hcap192, fun m hm => ?_⟩
  subst hm
  have henc : (BitCodec.encode (some (fsRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
        (fun p => (lpubOfV p.1, p.2)) (.inr (idx, some m))))).length =
      2 + (BitCodec.encode idx).length + 1 +
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length := by
    change (true :: true ::
      (BitCodec.encode idx ++ (true :: BitCodec.encode (lpubOfV m.1, m.2)))).length = _
    list_solve
  rw [henc] at hlen; dsimp only [fsAnsCap] at hlen; unfold FsRecvMsgOK; bound_solve

/-- Zero-residual instantiation of `FsChalAnsOK` on `fsChalAnsA_opCap`. -/
theorem fsChalAnsOK_opCap {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) :
    FsChalAnsOK ℓ w n q hw0
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat) where
  tr_ok _ ct h := fsSendCtOK_of_len ct h.1
  ch_ok _ ct h := fsSendCtOK_of_len ct h.1
  dl_ok _ idx mo h := fsRecvOut_of_len (q := q) idx mo h.1 h.2.2.1
  ij_ok _ idx mo h := fsRecvOut_of_len (q := q) idx mo h.1 h.2.2.1
  cs_ok _ ss h := by
    have hlen : (BitCodec.encode (some (fsSendStOfV ss))).length ≤ fsAnsCap ℓ q n .cs := h.1
    dsimp only [fsAnsCap] at hlen; bound_solve

private theorem fsSendCtOK_of_qPost_tr {ℓ w n q sIdx u : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) hw0)}
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hu60 : u + 1 < 2 ^ 60)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag .tr))).denote)
    (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (hq : FsOuterQPost ℓ w n sIdx Pt C encT Ans .tr u x (some ct)) : FsSendCtOK ℓ q n Pt ct := by
  unfold FsOuterQPost at hq; split_ifs at hq with heq
  · exact hAns.tr_ok x.2 ct hq
  · dsimp only [LocalRouterOut, Sat] at hq
    have hserEnc : (BitCodec.encode ct.2.1.1).length ≤ fsAuthCapK ℓ := hq.2.1.1.2
    rw [bv8List_encode_length] at hserEnc; dsimp only [fsAuthCapK] at hserEnc
    exact ⟨by bound_solve, Or.inl ⟨lt_of_le_of_lt hq.1 hu60, by bound_solve⟩⟩

private theorem fsRecvOut_of_qPost (isDl : Bool) {ℓ w n q sIdx u maxAccCap : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) hw0)}
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans) (hCapAcc : fsCapNat ≤ maxAccCap)
    (huAcc : (u + 1) * (maxForwardJumps + 1) ≤ maxAccCap) (hAcc192 : maxAccCap < 2 ^ 192)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag .dl))).denote)
    (hct : x.2.2.2.1.1.length ≤ fsRecvByteCap ℓ n) (idx : ℕ)
    (mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))
    (hq : match isDl with
      | true => FsOuterQPost ℓ w n sIdx Pt C encT Ans .dl u x (some (.inr (idx, mo)))
      | false => FsOuterQPost ℓ w n sIdx Pt C encT Ans .ij u x (some (.inr (idx, mo)))) :
    idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ (∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m) := by
  cases isDl <;> (dsimp only at hq; unfold FsOuterQPost at hq; split_ifs at hq with heq)
  · obtain ⟨h1, h2, h3⟩ := hAns.ij_ok x.2 idx mo hq; exact ⟨h1.trans hCapAcc, h2, h3⟩
  · have hidxAcc : idx ≤ maxAccCap := (localRouterOut_ij_idx_le hq rfl).trans huAcc
    exact ⟨hidxAcc, lt_of_le_of_lt hidxAcc hAcc192, fun ⟨pv, pl⟩ hm =>
      fsRecvMsgOK_of_bytes_sum ((Nat.add_le_add_right hct 8).trans'
        (lPubOfExpr_eval_bytes_sum_le C encT x.2.2.2 (hq.2 idx pv pl (hm ▸ rfl))))⟩
  · obtain ⟨h1, h2, h3⟩ := hAns.dl_ok x.2 idx mo hq; exact ⟨h1.trans hCapAcc, h2, h3⟩
  · have hidxAcc : idx ≤ maxAccCap := (localRouterOut_dl_idx_le hq rfl).trans huAcc
    exact ⟨hidxAcc, lt_of_le_of_lt hidxAcc hAcc192, fun ⟨pv, pl⟩ hm =>
      fsRecvMsgOK_of_bytes_sum ((Nat.add_le_add_right hct 8).trans'
        (lPubOfExpr_eval_bytes_sum_le C encT x.2.2.2 (hq.2 idx pv pl (hm ▸ rfl))))⟩

/-- Unpacks `FsOuterQPost` on `.cs` (`y1 = some ss`) into length `≤ 4096`. -/
theorem vsLen_of_qPost_cs {ℓ w n q sIdx u : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w} (hw192 : w ≤ 192)
    {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) hw0)}
    (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag .cs))).denote)
    (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote)
    (hq : FsOuterQPost ℓ w n sIdx Pt C encT Ans .cs u x (some ss)) :
    (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096 := by
  unfold FsOuterQPost at hq; split_ifs at hq with heq
  · exact hAns.cs_ok x.2 ss hq
  · dsimp only [LocalRouterOut, Sat] at hq
    have hlt192 : ss.2 < 2 ^ 192 :=
      lt_of_lt_of_le (Nat.lt_of_le_pred (Nat.two_pow_pos w) hq.2)
        (Nat.pow_le_pow_right (by decide : 0 < 2) hw192)
    rw [encode_option_some_len, encode_fsSendStOfV_len_eq]
    have hnat := encode_nat_len_le_of_lt_pow hlt192; omega

private theorem localRouterIn_tr_of_sendMsgOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] (hK : Fits w (fsAuthCapK ℓ))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hdr : ℕ × Option Pt)
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)
    (hEpW : Fits w hdr.1) (hm : FsSendMsgOK ℓ Pt m) :
    LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .tr (hdr, m) := by
  have hhdrSat : Sat (aEnc ℓ Pt) fig8HdrT (ofCaps (fsAuthCapK ℓ) 0 (maxWNat w) fig8HdrT) hdr := by
    refine ⟨le_maxWNat_of_fits hEpW, ?_⟩
    cases hdr.2 with
    | none => exact trivial
    | some p0 => exact sat_pt_of_len (fun p => (hPt p).trans (by dsimp only [fsAuthCapK]; omega)) p0
  rcases m with ⟨⟨pn, pq, sv, addrs⟩, pl⟩
  unfold FsSendMsgOK at hm; rw [encode_prod_length] at hm; dsimp only at hm
  have hpubEq : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (sv, addrs))))).length =
      (BitCodec.encode pn).length + (BitCodec.encode pq).length +
      (BitCodec.encode (ReductionDsl.salt32OfV sv)).length + (BitCodec.encode addrs).length := by
    change (BitCodec.encode (pn, pq, ReductionDsl.salt32OfV sv, addrs)).length = _
    simp only [encode_prod_length]; omega
  rw [hpubEq] at hm
  have hCapK := sessSendMaxF8_le_fsAuthCapK ℓ
  have hpqSat := (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 pq
    ((by omega : (BitCodec.encode pq).length ≤ sessSendMaxF8 ℓ).trans hCapK)).2
  have hadSat : Sat (aEnc ℓ Pt) (.opt (ReductionDsl.B 32)) (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) addrs := by
    cases hAd : addrs with
    | none => exact trivial
    | some a =>
      rw [hAd, encode_option_some_len] at hm
      exact (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 a (by omega)).2
  exact ⟨hhdrSat, ⟨sat_u32 (by dsimp only [fsAuthCapK]; omega) pn, hpqSat,
    sat_bv256 (by dsimp only [fsAuthCapK]; omega) sv, hadSat⟩,
    sat_plain (by dsimp only [fsAuthCapK]; omega) pl⟩

end ChalAnsUnpack

/-! ## §3. Local Tactics & Shared Polymorphic Helpers (`lazyCsQueryMark`, `fsSend`) -/

private theorem fsMB_fSort_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {qep' qR B0 : ℕ} :
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).fSort =
      fSortCKA ℓ Pt := rfl

local macro "fs_env" : tactic =>
  `(tactic| (try simp only [envTl_cons, envHd_cons] at *))

local macro "fs_eval" : tactic =>
  `(tactic| (try dsimp only [fsMB_fSort_eq, envTl_cons, envHd_cons]
             dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr,
               Expr.eval, Env.get, Env.get_cons_zero, Env.get_cons_succ]))

local macro "fs_eval" " at " h:ident : tactic =>
  `(tactic| (try dsimp only [fsMB_fSort_eq, envTl_cons, envHd_cons] at $h:ident
             dsimp only [mapVarAux, exprWk1, Expr.renameM, compilePureAuxExpr,
               Expr.eval, Env.get, Env.get_cons_zero, Env.get_cons_succ] at $h:ident))

local macro "fs_prep" : tactic =>
  `(tactic| (try rw [compilePureAuxExpr_fsMulti_eq_fsPure]
             try dsimp only [fsMultiPureAuxBundle]))

local macro "fs_unlift" : tactic =>
  `(tactic| repeat first | erw [evalEnvMap_liftEnv1] | erw [evalEnvMap_liftEnvFst])

local macro "fs_unlift" " at " h:ident : tactic =>
  `(tactic| repeat first | erw [evalEnvMap_liftEnv1] at $h:ident
                         | erw [evalEnvMap_liftEnvFst] at $h:ident)

local macro "fs_dunlift" : tactic =>
  `(tactic| (fs_env
             repeat first | erw [evalEnvMap_liftEnv1] | erw [evalEnvMap_liftEnvFst]))

section HookCerts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)}

local notation "ckaPsT" => ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "ckaHdrT" => ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "ckaHdrCtT" => ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
local notation "fsMultiHdrI" => fsaeadMultiHeaderAdIface (BitVec 256)
  (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  (BitVec 256) (BitVec 256) (BitVec 256)
  (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

local notation:max "fOps" B0:arg => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "aOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation:max "fsPB" B0:arg =>
  fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation:max "fsMB" qep':arg qR:arg B0:arg =>
  fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
local notation:max "rQM" stage:arg la:arg sIdx:arg qR:arg =>
  routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
local notation:max "mCtx" Γ:arg =>
  mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "mTy" t:arg => mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) t
local notation:max "auxV" Γ:arg =>
  auxVar (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation:max "cP" B0:arg => compilePureAuxExpr (fsPB B0)
local notation:max "lRE0" => liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation:max "FSOK" stage:arg la:arg sIdx:arg qep':arg qR:arg B0:arg =>
  SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd (fsMB qep' qR B0)
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (rQM stage la sIdx qR)
local notation:max "FSOKg" stage:arg la:arg sIdx:arg qep':arg qR:arg B0:arg Γx:arg =>
  SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd (fsMB qep' qR B0)
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (rQM stage la sIdx qR) (Γ := Γx)
local notation:max "rCert" stage:arg la:arg sIdx:arg qR:arg RInv:arg n:arg uMax:arg qB:arg =>
  RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv
    (FsOuterQPre ℓ w n uMax sIdx Pt) (FsOuterQPost ℓ w n sIdx Pt C encT Ans) qB
local notation:max "fsRCerts" B0:arg pqB:arg addrB:arg n:arg =>
  FsMultiOpCerts hw0 Ans Wd idOf B0 B0 pqB addrB (fsRecvByteCap ℓ n) (2 ^ 24)
    (fsRecvByteCap ℓ n + 2 ^ 24) (2 * pqB + 16) (fsRecvByteCap ℓ n + 2 * ℓ + 2 ^ 23)

local notation "wL1" => isWireOnly_liftEnv1
local notation "wLF" => isWireOnly_liftEnvFst
local notation "retF" => SubstSrcOK.ret_noOp_fs_mp
local notation "bindF" => SubstSrcOK.bind_fs
local notation "optF" => SubstSrcOK.caseOpt_noOp_fs
local notation "sumF" => SubstSrcOK.caseSum_noOp_fs
local notation "iteF" => SubstSrcOK.ite_noOp_fs
local notation "sEnc" => aEnc ℓ Pt
local notation "rStT" => routerStTy ℓ Pt
local notation "rStD" => Ty.denote (routerStTy ℓ Pt)
local notation "BkOK" => FsBookStrongTblOK ℓ
local notation "HkInv" => FsHookStepInv (ℓ := ℓ) (w := w)
set_option quotPrecheck false in
local notation:max "EMap" Γ:arg Δ:arg => ∀ ⦃u⦄, Var (mCtx Γ) u → Expr aOps Δ u
set_option quotPrecheck false in
local notation:max "WEnv" Γ:arg envMap:arg => ∀ ⦃u⦄ (v : Var (mCtx Γ) u), isWireOnly (envMap v) = true
set_option quotPrecheck false in
local notation:max "WEnvOf" e:arg => ∀ ⦃u⦄ v, isWireOnly (e (u := u) v) = true
set_option quotPrecheck false in
local notation:max "RMonoT" RInv:arg uMax:arg =>
  ∀ ⦃u₁ u₂ : ℕ⦄ ⦃r0 : rStD⦄, u₁ ≤ u₂ → u₂ ≤ uMax → RInv u₁ r0 → RInv u₂ r0
set_option quotPrecheck false in
local notation:max "PrefT" t1:arg t2:arg t3:arg =>
  (mTy t1).denote × (mTy t2).denote × (mTy t3).denote → Prop
local notation:max "lE1" tyA:arg e:arg => liftEnv1 (a := mTy tyA) e
local notation:max "lEF" tyA:arg e:arg => liftEnvFst (a := mTy tyA) (rStTy := rStT) e
local notation:max "fE" B0:arg Γ:arg t:arg => Expr (fOps B0) Γ t
local notation:max "mVar" v:arg =>
  mapVarAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) v
local notation:max "autoFit" B0:arg e:arg h:arg =>
  exprFitsW_of_isAutoFitsZero (Nat.two_pow_pos w) sEnc _
    (isAutoFitsZero_compilePureAuxExpr (fsPB B0) e h)

private abbrev getBkE {B0 : ℕ} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (hX : fE B0 Γ (hsBookTailTy t1 t2 t3)) (sX : fE B0 Γ .nat) : fE B0 Γ (mBookTyAt ℓ Pt) :=
  Expr.caseOpt (.tget (.fst (.snd (.snd (.snd hX)))) sX) (.pair (.bool false) (.pair (.nat 0) .nil)) .v0

private abbrev setBkE {B0 : ℕ} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (hX : fE B0 Γ (hsBookTailTy t1 t2 t3)) (sX : fE B0 Γ .nat)
    (entX : fE B0 Γ (mBookTyAt ℓ Pt)) : fE B0 Γ (hsBookTailTy t1 t2 t3) :=
  Expr.pair (.fst hX) (.pair (.fst (.snd hX)) (.pair (.fst (.snd (.snd hX)))
    (.pair (.tset (.fst (.snd (.snd (.snd hX)))) sX (.some entX)) (.snd (.snd (.snd (.snd hX)))))))

private abbrev setLfWinE {B0 : ℕ} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (hX : fE B0 Γ (hsBookTailTy t1 t2 t3)) : fE B0 Γ (hsBookTailTy t1 t2 t3) :=
  Expr.pair (.fst hX) (.pair (.fst (.snd hX)) (.pair (.fst (.snd (.snd hX)))
    (.pair (.fst (.snd (.snd (.snd hX)))) (.bool true))))

private abbrev fsSendTupTy (t1 t2 t3 : Ty (prngSigAt ℓ Pt)) : Ty (prngSigAt ℓ Pt) :=
  .prod (hsBookTailTy t1 t2 t3) (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod .bool
    (.prod (.sum (.base .ss) .nat) (.prod ckaHdrT
      (.prod (.base .msg) (.opt (.prod (.base .msg) (.base .msg))))))))

private theorem sessOK_of_noOp_fs {B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))}
    {t : Ty (prngSigAt ℓ Pt)} {P₀ : Env (mCtx Γ) → Prop} (e : fE B0 Γ t)
    (heNo : noOpExpr e = true)
    (heFit : ∀ ρM, P₀ ρM → exprFitsW w sEnc (cP B0 e) ρM) :
    SessOK w sEnc Ans Wd P₀ (lRE0 (cP B0 e)) (fun ρM y => y = (cP B0 e).eval ρM) 0 :=
  Fig8LiftReSOK.SessOK.liftRe_ret _
    (liftQFree_of_noOpExpr _ (noOpExpr_compilePureAuxExpr (fsPB B0) e heNo))
    (fun ρM hp _ => heFit ρM hp) (fun _ _ _ => rfl)
    (fun ρM _ _ => le_of_eq (exprWork_of_noOpExpr _ _ (noOpExpr_compilePureAuxExpr (fsPB B0) e heNo) ρM))

omit [SampleableType Pt] in
private theorem hsSetBook_stepInv {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    (HPrefix : PrefT t1 t2 t3) (RInv : ℕ → rStD → Prop) {cntCap u : ℕ}
    {h : (mTy (hsBookTailTy t1 t2 t3)).denote} {r : rStD}
    (hhFit : ValFitsW w sEnc (mTy (hsBookTailTy t1 t2 t3)) h)
    (hPref : HPrefix (h.1, h.2.1, h.2.2.1)) (hBkTbl : BkOK cntCap Pt h.2.2.2.1) (hR : RInv u r)
    (sIdx0 : ℕ) (bkNew : (mTy (mBookTyAt ℓ Pt)).denote)
    (hbkFit : ValFitsW w sEnc (mTy (mBookTyAt ℓ Pt)) bkNew)
    (hbkOK : FsBookStrongOK ℓ cntCap Pt bkNew) :
    HkInv HPrefix RInv cntCap u
      (h.1, (h.2.1, (h.2.2.1, ((fun s => if s = sIdx0 then some bkNew else h.2.2.2.1 s), h.2.2.2.2)))) r := by
  refine ⟨⟨hhFit.1, hhFit.2.1, hhFit.2.2.1, fun s hsFit => ?_, hhFit.2.2.2.2⟩,
    hPref, fsBookStrongTblOK_set hBkTbl sIdx0 hbkOK, hR⟩
  dsimp only [ValFitsW]; by_cases hs : s = sIdx0
  · subst hs; simp only [↓reduceIte]; exact hbkFit
  · simp only [hs, ↓reduceIte]; exact hhFit.2.2.2.1 s hsFit

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem getBookAt_props {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {cntCap : ℕ}
    {h : (mTy (hsBookTailTy t1 t2 t3)).denote}
    (hhFit : ValFitsW w sEnc (mTy (hsBookTailTy t1 t2 t3)) h)
    (hBkTbl : BkOK cntCap Pt h.2.2.2.1) (sIdx0 : ℕ) (hsFit : Fits w sIdx0) :
    let bk : (mTy (mBookTyAt ℓ Pt)).denote :=
      match h.2.2.2.1 sIdx0 with | none => (false, (0, [])) | some b => b
    ValFitsW w sEnc (mTy (mBookTyAt ℓ Pt)) bk ∧ FsBookStrongOK ℓ cntCap Pt bk := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  rcases hget : h.2.2.2.1 sIdx0 with _ | b
  · exact ⟨⟨trivial, h0Fit, h0Fit, fun _ hm => nomatch hm⟩,
      ⟨Nat.zero_le _, Nat.zero_le _, fun _ hm => nomatch hm⟩⟩
  · have ht := hhFit.2.2.2.1 sIdx0 hsFit; rw [hget] at ht; exact ⟨ht, hBkTbl sIdx0 b hget⟩

omit [SampleableType Pt] in
private theorem hsSetBook_markCorr_stepInv {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    (HPrefix : PrefT t1 t2 t3) (RInv : ℕ → rStD → Prop) {cntPre cntPost u : ℕ} (hCnt : cntPre ≤ cntPost)
    {h : (mTy (hsBookTailTy t1 t2 t3)).denote} {r : rStD}
    (hhFit : ValFitsW w sEnc (mTy (hsBookTailTy t1 t2 t3)) h)
    (hPref : HPrefix (h.1, h.2.1, h.2.2.1)) (hBkTbl : BkOK cntPre Pt h.2.2.2.1) (hR : RInv u r)
    (sIdx0 : ℕ) (hsFit : Fits w sIdx0) :
    let bk0 : (mTy (mBookTyAt ℓ Pt)).denote :=
      match h.2.2.2.1 sIdx0 with | none => (false, (0, [])) | some b => b
    HkInv HPrefix RInv cntPost u
      (h.1, (h.2.1, (h.2.2.1,
        ((fun s => if s = sIdx0 then some (true, bk0.2) else h.2.2.2.1 s), h.2.2.2.2)))) r := by
  have hBk := getBookAt_props hhFit hBkTbl sIdx0 hsFit
  exact hsSetBook_stepInv HPrefix RInv hhFit hPref (fsBookStrongTblOK_mono hCnt hBkTbl) hR sIdx0 _
    ⟨trivial, hBk.1.2⟩ (hBk.2.mono hCnt)

omit [SampleableType Pt] in
private theorem hsSetLfWin_stepInv {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    (HPrefix : PrefT t1 t2 t3) (RInv : ℕ → rStD → Prop) {cntCap u : ℕ}
    {h : (mTy (hsBookTailTy t1 t2 t3)).denote} {r : rStD}
    (hInv : HkInv HPrefix RInv cntCap u h r) :
    HkInv HPrefix RInv cntCap u (h.1, (h.2.1, (h.2.2.1, (h.2.2.2.1, true)))) r :=
  ⟨⟨hInv.1.1, hInv.1.2.1, hInv.1.2.2.1, hInv.1.2.2.2.1, trivial⟩,
    hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩

/-- Shared lazy-`.cs` router query + `setBk` corruption mark combinator (`qB .cs + max 0 0` work). -/
private theorem lazyCsQueryMark_substSrcOK
    {n uMax : ℕ} {stage la : Bool} {sIdx qep' qR B0 cntPre cntPost u0 uOut : ℕ}
    {RInv : ℕ → rStD → Prop} {qB : FSHdrTag → ℕ}
    {t1 t2 t3 outT : Ty (prngSigAt ℓ Pt)} {HPrefix1 : PrefT t1 t2 t3}
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hsIdxFit : Fits w sIdx)
    (hCnt : cntPre ≤ cntPost) (hu1 : u0 + 1 ≤ uOut) (huOut : uOut ≤ uMax) (hRMono : RMonoT RInv uMax)
    (envMap : EMap (.nat :: Γ) Δ) (rExpr : Expr aOps Δ rStT)
    (hwEnv : WEnv (.nat :: Γ) envMap) (hrWire : isWireOnly rExpr = true)
    (noneValE : fE B0 (.opt (.base .ss) :: .nat :: Γ) outT)
    (hNoneE : fE B0 (.opt (.base .ss) :: .nat :: Γ) (hsBookTailTy t1 t2 t3))
    (someValE : fE B0 (.base .ss :: .opt (.base .ss) :: .nat :: Γ) outT)
    (hSomeE : fE B0 (.base .ss :: .opt (.base .ss) :: .nat :: Γ) (hsBookTailTy t1 t2 t3))
    (sSomeE : fE B0 (.base .ss :: .opt (.base .ss) :: .nat :: Γ) .nat)
    (bkTailE : fE B0 (.base .ss :: .opt (.base .ss) :: .nat :: Γ)
      (.prod .nat (.list (.prod .nat ckaHdrCtT))))
    (hAutoN : isAutoFitsZero (.pair noneValE hNoneE) = true)
    (hAutoS : isAutoFitsZero (.pair someValE (setBkE hSomeE sSomeE (.pair (.bool true) bkTailE))) = true)
    {P : Env Δ → Prop} {QVal : Env Δ → (mTy outT).denote → Prop}
    (QCs : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (hCsPost : ∀ (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag .cs))).denote) ss,
      FsOuterQPost ℓ w n sIdx Pt C encT Ans .cs u0 x (some ss) → QCs ss)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ; let sIdx0 := ρM.get .zero
      Fits w sIdx0 ∧ ∃ h0, HkInv HPrefix1 RInv cntPre u0 h0 (rExpr.eval ρ) ∧
        (∀ qcs, (cP B0 hNoneE).eval (.cons qcs ρM) = h0 ∧
          QVal ρ ((cP B0 noneValE).eval (.cons qcs ρM))) ∧
        (∀ ss, QCs ss → (cP B0 hSomeE).eval (.cons ss (.cons (some ss) ρM)) = h0 ∧
          (cP B0 sSomeE).eval (.cons ss (.cons (some ss) ρM)) = sIdx0 ∧
          (cP B0 bkTailE).eval (.cons ss (.cons (some ss) ρM)) =
            (match h0.2.2.2.1 sIdx0 with | none => (0, []) | some b => b.2) ∧
          QVal ρ ((cP B0 someValE).eval (.cons ss (.cons (some ss) ρM))))) :
    FSOKg stage la sIdx qep' qR B0 (.nat :: Γ) envMap rExpr P
      (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit))
        (.caseOpt .v0 (.ret (.pair noneValE hNoneE))
          (.ret (.pair someValE (setBkE hSomeE sSomeE (.pair (.bool true) bkTailE))))))
      (fun ρ yh => HkInv HPrefix1 RInv cntPost uOut yh.1.2 yh.2 ∧ QVal ρ yh.1.1)
      (qB .cs + max 0 0) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨hs0Fit, h0, hInv0, hNoneEv, hSomeEv⟩ := hPre ρ₀ hp₀ hρ₀
  refine bindF (Qa := fun _ qcs => RInv uOut qcs.2 ∧ ∀ ss, qcs.1 = some ss → QCs ss)
    (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0) (Γ := .nat :: Γ) hc .cs u0
      envMap rExpr (.pair .v0 .unit) hwEnv rfl hrWire (fun _ _ => by fs_prep; exact ⟨trivial, trivial⟩)
      (fun ρ hEq => by subst ρ; exact ⟨⟨hu1.trans huOut, hsIdxFit, hs0Fit, trivial⟩, hInv0.2.2.2⟩)
      (fun _ _ _ hqp hri => ⟨hRMono hu1 huOut hri, fun ss hss => hCsPost _ ss (hss ▸ hqp)⟩)) ?_
  let env1 := lEF (.opt (.base CKASort.ss)) envMap
  have hw1 : WEnvOf env1 := wLF hwEnv
  refine optF hw1 .v0 rfl (fun _ _ _ => trivial) ?_ ?_
  · exact retF hw1 rfl _ (noOpExpr_of_isAutoFitsZero _ hAutoN) (fun _ _ _ => autoFit B0 _ hAutoN _)
      (by rintro (_ | ⟨⟨qcs1, r1⟩, ρ⟩) ⟨⟨hEq, hR1, _⟩, _⟩ _
          fs_env; subst hEq
          fs_unlift; fs_eval; obtain ⟨hhN, hqvN⟩ := hNoneEv qcs1; rw [hhN]
          exact ⟨⟨hInv0.1, hInv0.2.1, fsBookStrongTblOK_mono hCnt hInv0.2.2.1, hR1⟩, hqvN⟩)
  · exact retF (wL1 hw1) rfl _ (noOpExpr_of_isAutoFitsZero _ hAutoS) (fun _ _ _ => autoFit B0 _ hAutoS _)
      (by fs_prep; rintro (_ | ⟨ss, _ | ⟨⟨qcs1, r1⟩, ρ⟩⟩) ⟨⟨hEq, hR1, hQCs⟩, hSome⟩ _
          fs_env; subst ρ
          fs_unlift at hSome; dsimp only [Expr.v0] at hSome; fs_eval at hSome; fs_unlift
          obtain ⟨hhS, hsS, htS, hqvS⟩ := hSomeEv ss (hQCs ss hSome)
          rw [hSome]; dsimp only [setBkE]; fs_eval; rw [hhS, hsS, htS]
          have hM := hsSetBook_markCorr_stepInv HPrefix1 RInv hCnt hInv0.1 hInv0.2.1
            hInv0.2.2.1 hR1 (ρM₀.get .zero) hs0Fit
          refine ⟨?_, hqvS⟩
          rcases hget : h0.2.2.2.1 (ρM₀.get .zero) with _ | b <;>
            (dsimp only at hM ⊢; rw [hget] at hM; exact hM))

abbrev FsSendPre {n q B0 epCap idxCap maxAccCap used tcPre scPre skPre cntPre u0 : ℕ}
    {RInv : ℕ → rStD → Prop} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} (HPrefix1 : PrefT t1 t2 t3)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (hsBookTailTy t1 t2 t3)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (tE : fE B0 Γ .nat) (vE : fE B0 Γ (.sum (.base .ss) .nat))
    (hdrE : fE B0 Γ ckaHdrT) (mE : fE B0 Γ (.base .msg))
    (pairE : fE B0 Γ (.opt (.prod (.base .msg) (.base .msg)))) (ρ : Env Δ) : Prop :=
  let MP := fsPB B0; let ρM := evalEnvMap envMap ρ
  exprFitsW w sEnc (compilePureAuxExpr MP hE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP ctxE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP pE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP tE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP vE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP hdrE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP mE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP pairE) ρM ∧
  HkInv HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
  GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
    (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
    ((compilePureAuxExpr MP ctxE).eval ρM) ∧
  (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x → x.2 ≤ scPre) ∧
  FsSendMsgOK ℓ Pt ((compilePureAuxExpr MP mE).eval ρM) ∧
  (compilePureAuxExpr MP pairE).eval ρM = none

abbrev FsSendPost {n q scPost cntPost u2 : ℕ}
    {RInv : ℕ → rStD → Prop} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} (HPrefix1 : PrefT t1 t2 t3)
    (yr : (Ty.prod (mTy (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct)))
      (hsBookTailTy t1 t2 t3))) rStT).denote) : Prop :=
  HkInv HPrefix1 RInv cntPost u2 yr.1.2 yr.2 ∧
  ∀ v' ct, yr.1.1 = some (v', ct) →
    (∀ x, v' = .inl x → x.2 ≤ scPost) ∧ FsSendCtOK ℓ q n Pt ct

private structure SendHyp (n q uMax : ℕ) (stage la : Bool)
    (sIdx qep' qR B0 B Δcka epCap scPre scPost cntPre cntPost u0 serB mEqE hEqE mEqM hEqM : ℕ)
    (RInv : ℕ → rStD → Prop) (qB : FSHdrTag → ℕ) : Prop where
  hc : rCert stage la sIdx qR RInv n uMax qB
  hAns : FsChalAnsOK ℓ w n q hw0 Ans
  hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ)
    serB mEqE hEqE mEqM hEqM
  hK : Fits w (fsAuthCapK ℓ)
  hsIdxFit : Fits w sIdx
  hEpDelta : Fits w (epCap + (2 + Δcka))
  hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512
  hSc : scPre + 1 ≤ scPost
  hSc60 : scPost < 2 ^ 60
  hCntStep : cntPre + 1 ≤ cntPost
  hCntFit : Fits w cntPost
  hu2 : u0 + 2 ≤ uMax
  hu60 : u0 + 2 < 2 ^ 60
  hRMono : RMonoT RInv uMax

private abbrev fsSendTrChComp {B0 : ℕ} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {Γ : List (Ty (prngSigAt ℓ Pt))}
    (pairE : fE B0 Γ (.opt (.prod (.base .msg) (.base .msg))))
    (sIdxE : fE B0 Γ .nat) (hdrE : fE B0 Γ ckaHdrT) (mE : fE B0 Γ (.base .msg))
    (sIdxChE : fE B0 (.prod (.base .msg) (.base .msg) :: Γ) .nat)
    (hdrChE : fE B0 (.prod (.base .msg) (.base .msg) :: Γ) ckaHdrT)
    (hNoneE : fE B0 (.opt (.base .ct) :: Γ) (hsBookTailTy t1 t2 t3))
    (sIdxSomeE : fE B0 (.base .ct :: .opt (.base .ct) :: Γ) .nat)
    (hSomeE : fE B0 (.base .ct :: .opt (.base .ct) :: Γ) (hsBookTailTy t1 t2 t3))
    (hdrSomeE : fE B0 (.base .ct :: .opt (.base .ct) :: Γ) ckaHdrT) :
    Comp (fOps B0) fsMultiHdrI Γ
      (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) (hsBookTailTy t1 t2 t3)) :=
  .bind (.caseOpt pairE
      (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.tr (.pair sIdxE (.pair hdrE mE)))
      (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ch (.pair sIdxChE (.pair hdrChE .v0))))
    (.caseOpt .v0 (.ret (.pair .none hNoneE))
      (.ret (.pair (.some (.pair (.inr sIdxSomeE) .v0))
        (setBkE hSomeE sIdxSomeE (.pair (.fst (getBkE hSomeE sIdxSomeE))
          (.pair (.add (.fst (.snd (getBkE hSomeE sIdxSomeE))) (.nat 1))
            (.cons (.pair (.add (.fst (.snd (getBkE hSomeE sIdxSomeE))) (.nat 1))
                (.pair hdrSomeE .v0))
              (.snd (.snd (getBkE hSomeE sIdxSomeE))))))))))

section SendCore

variable {n q uMax : ℕ} {stage la : Bool}
  {sIdx qep' qR B0 B Δcka epCap idxCap maxAccCap used tcPre scPre scPost skPre cntPre cntPost u0 : ℕ}
  {serB mEqE hEqE mEqM hEqM : ℕ}
  {qB : FSHdrTag → ℕ} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
  {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}

local notation:max "SH" RInv:arg => SendHyp (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf)
  (hw0 := hw0) (Ans := Ans) (Wd := Wd) n q uMax stage la sIdx qep' qR B0 B Δcka epCap
  scPre scPost cntPre cntPost u0 serB mEqE hEqE mEqM hEqM RInv qB
local notation:max "SPre" RInv:arg HPref:arg => FsSendPre (w := w) (n := n) (q := q) (epCap := epCap)
  (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre) (scPre := scPre)
  (skPre := skPre) (cntPre := cntPre) (u0 := u0) (RInv := RInv) HPref
local notation:max "SPost" RInv:arg HPref:arg => FsSendPost (w := w) (n := n) (q := q)
  (scPost := scPost) (cntPost := cntPost) (u2 := u0 + 2) (RInv := RInv) HPref

private theorem fsSendInl_substSrcOK {RInv : ℕ → rStD → Prop} (H : SH RInv) {HPrefix1 : PrefT t1 t2 t3}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (ssE : fE B0 Γ (.base .ss)) (hdrE : fE B0 Γ ckaHdrT)
    (mE : fE B0 Γ (.base .msg)) (h0E : fE B0 Γ (hsBookTailTy t1 t2 t3))
    {P : Env Δ → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hssNo : noOpExpr ssE = true) (hhdrNo : noOpExpr hdrE = true)
    (hmNo : noOpExpr mE = true) (hh0No : noOpExpr h0E = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ
      exprFitsW w sEnc (cP B0 ssE) ρM ∧ exprFitsW w sEnc (cP B0 hdrE) ρM ∧
      exprFitsW w sEnc (cP B0 mE) ρM ∧ exprFitsW w sEnc (cP B0 h0E) ρM ∧
      ((cP B0 ssE).eval ρM).2 ≤ scPre ∧ FsSendMsgOK ℓ Pt ((cP B0 mE).eval ρM) ∧
      HkInv HPrefix1 RInv cntPre u0 ((cP B0 h0E).eval ρM) (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.ret (.pair (.some (.pair
        (.inl (u := .nat) (.fst (.op (O := fOps B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))
        (.snd (.op (O := fOps B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))) h0E))
      (fun _ yr => SPost RInv HPrefix1 yr)
      (2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) := by
  let P₀ : Env (mCtx Γ) → Prop := fun ρM =>
    ρM.get (auxV Γ) = (idOf .A, idOf .B) ∧
    exprFitsW w sEnc (cP B0 ssE) ρM ∧ exprFitsW w sEnc (cP B0 hdrE) ρM ∧
    exprFitsW w sEnc (cP B0 mE) ρM ∧ exprFitsW w sEnc (cP B0 h0E) ρM ∧
    ((cP B0 ssE).eval ρM).2 ≤ scPre ∧ FsSendMsgOK ℓ Pt ((cP B0 mE).eval ρM)
  have hArg : SessOK w sEnc Ans Wd P₀ (lRE0 (cP B0 (.pair ssE (.pair hdrE mE))))
      (fun ρM v => v = ((cP B0 ssE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 mE).eval ρM)) 0 :=
    (liftReE_pair (sessOK_of_noOp_fs ssE hssNo fun _ h => h.2.1)
      (liftReE_pair (sessOK_of_noOp_fs hdrE hhdrNo fun _ h => h.2.2.1)
        (sessOK_of_noOp_fs mE hmNo fun _ h => h.2.2.2.1))).conseq
      (fun _ h => h) (fun _ _ _ ⟨h1, h2, h3⟩ => Prod.ext h1 (Prod.ext h2 h3)) (by omega)
  have hOp : SessOK w sEnc Ans Wd P₀
      (lRE0 (cP B0 (.op (O := fOps B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))
      (fun ρM res => shiftedFsSendPost (sessOpByteCap ℓ)
        ((cP B0 ssE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 mE).eval ρM) res)
      (shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) :=
    (pureAux_op (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (W := FsG Pt ℓ)
      (I := fsaeadHeaderIface ℓ Pt) (fsPB B0) CKAOp.fsSend (P := P₀)
      (Pop := fun ρ => shiftedFsSendPre (fsSendByteCap ℓ) (fsSendByteCap ℓ) (envHd ρ) ∧
        envHd (envTl ρ) = (idOf .A, idOf .B))
      (Qop := fun ρ res => shiftedFsSendPost (sessOpByteCap ℓ) (envHd ρ) res)
      (a := .pair ssE (.pair hdrE mE)) hArg (fun _ x hp hEq => by
        dsimp only [envTl_cons, envHd_cons, shiftedFsSendPre]; rw [hEq]
        obtain ⟨hpq, had⟩ := trans_msg_bytes_le hp.2.2.2.2.2.2
        exact ⟨⟨lt_of_le_of_lt ((Nat.add_le_add_right hp.2.2.2.2.2.1 1).trans H.hSc) H.hSc60,
          hpq.trans (by dsimp only [fsSendByteCap]; omega),
          had.trans (by dsimp only [fsSendByteCap]; omega)⟩, hp.1⟩)
      H.hOps.fsSend).conseq (fun _ h => h)
      (fun _ _ _ ⟨_, hEq, hPost⟩ => by
        dsimp only [fsPureAuxBundle, envTl_cons, envHd_cons] at *; rw [← hEq]; exact hPost)
      (Nat.zero_add _).le
  have hFull : SessOK w sEnc Ans Wd P₀
      (lRE0 (cP B0 (.pair (.some (.pair
        (.inl (u := .nat) (.fst (.op (O := fOps B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))
        (.snd (.op (O := fOps B0) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))))) h0E)))
      (fun ρM y => (∃ o1 o2, y.1 = some (.inl o1.1, o2.2) ∧
        shiftedFsSendPost (sessOpByteCap ℓ) ((cP B0 ssE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 mE).eval ρM) o1 ∧
        shiftedFsSendPost (sessOpByteCap ℓ) ((cP B0 ssE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 mE).eval ρM) o2) ∧
        y.2 = (cP B0 h0E).eval ρM)
      (2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) :=
    (liftReE_pair (liftReE_some (liftReE_pair (liftReE_inl (b := .nat) (liftReE_fst hOp)) (liftReE_snd hOp)))
      (sessOK_of_noOp_fs h0E hh0No fun _ h => h.2.2.2.2.1)).conseq (fun _ h => h)
    (fun _ _ _ h => by
      rcases h with ⟨⟨⟨w1, w2⟩, ⟨⟨v1, ⟨o1, ho1, rfl⟩, hw1⟩, ⟨o2, ho2, hw2⟩⟩, hy1⟩, hh⟩
      dsimp only at hw1 hw2
      exact ⟨⟨o1, o2, hy1.trans (congrArg some (congrArg₂ Prod.mk hw1 hw2)), ho1, ho2⟩, hh⟩) (by omega)
  exact SubstSrcOK.ret_fsPure hwEnv hrWire hFull
    (fun ρ hp hρ => by
      obtain ⟨f1, f2, f3, f4, hsc0, hm0, _⟩ := hPre ρ hp hρ; exact ⟨hAux ρ hp, f1, f2, f3, f4, hsc0, hm0⟩)
    (fun ρ y hp hρ ⟨⟨o1, o2, hEq1, ho1, ho2⟩, hhEq⟩ => by
      obtain ⟨_, _, _, _, hsc0, _, hH1⟩ := hPre ρ hp hρ
      refine ⟨hhEq ▸ fsHookStepInv_hr12 (Nat.le_of_succ_le H.hCntStep)
        (Nat.le_add_right u0 2) H.hu2 H.hRMono _ _ hH1, fun v' ct hSome => ?_⟩
      rw [hEq1] at hSome; rcases Prod.mk.inj (Option.some.inj hSome) with ⟨rfl, rfl⟩
      have hbc := OuterDFPrngOpsOpCap.sessOpByteCap_eq ℓ
      have hlen : o2.2.2.1.1.length ≤ 2 * ℓ + 1820 := by rw [← hbc]; exact ho2.2.2
      exact ⟨fun x hx => by
          cases Sum.inl.inj hx
          exact (le_trans (le_of_eq ho1.1) (Nat.add_le_add_right hsc0 1)).trans H.hSc,
        ⟨by clear * - hlen; bound_solve, Or.inl ⟨lt_of_le_of_lt ((le_trans (le_of_eq ho2.2.1)
          (Nat.add_le_add_right hsc0 1)).trans H.hSc) H.hSc60, by clear * - hlen; bound_solve⟩⟩⟩)

private theorem fsSendTrChTail_substSrcOK {u1 : ℕ} {RInv : ℕ → rStD → Prop} (H : SH RInv)
    {HPrefix1 : PrefT t1 t2 t3} (hu12 : u1 + 1 ≤ u0 + 2) (hu1_60 : u1 + 1 < 2 ^ 60)
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (pairE : fE B0 Γ (.opt (.prod (.base .msg) (.base .msg))))
    (sIdxE : fE B0 Γ .nat) (hdrE : fE B0 Γ ckaHdrT) (mE : fE B0 Γ (.base .msg))
    (sIdxChE : fE B0 (.prod (.base .msg) (.base .msg) :: Γ) .nat)
    (hdrChE : fE B0 (.prod (.base .msg) (.base .msg) :: Γ) ckaHdrT)
    (hNoneE : fE B0 (.opt (.base .ct) :: Γ) (hsBookTailTy t1 t2 t3))
    (sIdxSomeE : fE B0 (.base .ct :: .opt (.base .ct) :: Γ) .nat)
    (hSomeE : fE B0 (.base .ct :: .opt (.base .ct) :: Γ) (hsBookTailTy t1 t2 t3))
    (hdrSomeE : fE B0 (.base .ct :: .opt (.base .ct) :: Γ) ckaHdrT)
    (hpairNo : noOpExpr pairE = true) (hsIdxNo : noOpExpr sIdxE = true)
    (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true) (hhNoneNo : noOpExpr hNoneE = true)
    (hsIdxSomeAuto : isAutoFitsZero sIdxSomeE = true) (hhSomeAuto : isAutoFitsZero hSomeE = true)
    (hhdrSomeAuto : isAutoFitsZero hdrSomeE = true) {P : Env Δ → Prop}
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ; let s0 := (cP B0 sIdxE).eval ρM
      let hdr0 := (cP B0 hdrE).eval ρM; let m0 := (cP B0 mE).eval ρM
      (cP B0 pairE).eval ρM = none ∧ exprFitsW w sEnc (cP B0 pairE) ρM ∧
      exprFitsW w sEnc (cP B0 sIdxE) ρM ∧ exprFitsW w sEnc (cP B0 hdrE) ρM ∧
      exprFitsW w sEnc (cP B0 mE) ρM ∧
      Fits w s0 ∧ ValFitsW w sEnc (mTy ckaHdrT) hdr0 ∧ FsSendMsgOK ℓ Pt m0 ∧
      ∃ h1, HkInv HPrefix1 RInv cntPre u1 h1 (rExpr.eval ρ) ∧
        (∀ qtr, exprFitsW w sEnc (cP B0 hNoneE) (.cons qtr ρM) ∧
          (cP B0 hNoneE).eval (.cons qtr ρM) = h1) ∧
        (∀ ct qtr, (cP B0 sIdxSomeE).eval (.cons ct (.cons qtr ρM)) = s0 ∧
          (cP B0 hSomeE).eval (.cons ct (.cons qtr ρM)) = h1 ∧
          (cP B0 hdrSomeE).eval (.cons ct (.cons qtr ρM)) = hdr0)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsSendTrChComp pairE sIdxE hdrE mE sIdxChE hdrChE hNoneE sIdxSomeE hSomeE hdrSomeE)
      (fun _ yr => SPost RInv HPrefix1 yr)
      (max (qB .tr) (qB .ch) + max 0 0) := by
  have h1Fit : Fits w 1 := fits_mono (by have := H.hCntStep; omega) H.hCntFit
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨hpairNone, fpair, fsIdx, fhdr, fm, hsIdx0Fit, hhdr0Vf, hm0OK, h1, hInv1, hhNone, hSomeEv⟩ :=
    hPre ρ₀ hp₀ hρ₀
  refine bindF (Qa := fun _ qtr => RInv (u0 + 2) qtr.2 ∧
      ValFitsW w sEnc (.opt (lctT (ℓ := ℓ) (Pt := Pt))) qtr.1 ∧
      ∀ ct, qtr.1 = some ct → FsSendCtOK ℓ q n Pt ct) ?_ ?_
  · refine optF hwEnv pairE hpairNo (fun _ hEq _ => by subst hEq; exact fpair) ?_ ?_
    · refine (SubstSrcOK.withValFitsW (SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0)
        (Γ := Γ) H.hc .tr u1 envMap rExpr (.pair sIdxE (.pair hdrE mE)) hwEnv
        (by simp [noOpExpr, hsIdxNo, hhdrNo, hmNo]) hrWire
        (Q := fun _ y => RInv (u0 + 2) y.2 ∧ ∀ ct, y.1 = some ct → FsSendCtOK ℓ q n Pt ct)
        (fun ρ ⟨hEq, _⟩ => by subst ρ; rw [compilePureAuxExpr_fsMulti_eq_fsPure]; exact ⟨fsIdx, fhdr, fm⟩)
        (fun ρ ⟨hEq, _⟩ => by
          subst ρ; rw [compilePureAuxExpr_fsMulti_eq_fsPure]
          exact ⟨⟨hu12.trans H.hu2, H.hsIdxFit, hsIdx0Fit,
            localRouterIn_tr_of_sendMsgOK H.hK H.hPt _ _ hhdr0Vf.1 hm0OK⟩, hInv1.2.2.2⟩)
        (fun _ _ _ hqp hri => ⟨H.hRMono hu12 H.hu2 hri,
          fun ct hct => fsSendCtOK_of_qPost_tr H.hAns hu1_60 _ ct (hct ▸ hqp)⟩))).conseq
        (fun _ h => h) (fun _ _ _ ⟨⟨hri, hct⟩, hvf⟩ => ⟨hri, hvf.1, hct⟩) le_rfl
    · exact SubstSrcOK.of_false _ fun ρ' ⟨hEq, hSome⟩ => by
        rcases ρ' with _ | ⟨_, ρ⟩; fs_env
        subst hEq; rw [hpairNone] at hSome; cases hSome
  · refine optF (wLF hwEnv) .v0 rfl (fun _ _ _ => trivial) ?_ ?_
    · exact retF (wLF hwEnv) rfl _ (by simp [noOpExpr, hhNoneNo])
        (by rintro (_ | ⟨⟨qtr1, r2⟩, ρ⟩) ⟨⟨hEq, _⟩, _⟩ _
            fs_dunlift; subst hEq; exact ⟨trivial, (hhNone qtr1).1⟩)
        (by rintro (_ | ⟨⟨qtr1, r2⟩, ρ⟩) ⟨⟨hEq, hR2, _, _⟩, _⟩ _
            fs_dunlift; subst hEq; fs_eval; rw [(hhNone qtr1).2]
            exact ⟨⟨hInv1.1, hInv1.2.1, fsBookStrongTblOK_mono (Nat.le_of_succ_le H.hCntStep)
              hInv1.2.2.1, hR2⟩, fun _ _ h => nomatch h⟩)
    · have hBkAuto : isAutoFitsZero (getBkE hSomeE sIdxSomeE) = true := by
        simp [isAutoFitsZero, Expr.v0, hhSomeAuto, hsIdxSomeAuto]
      have hAutoFit : ∀ ρM, exprFitsW w sEnc (cP B0 (getBkE hSomeE sIdxSomeE)) ρM :=
        autoFit B0 _ hBkAuto
      have hBkProps := getBookAt_props hInv1.1 hInv1.2.2.1 _ hsIdx0Fit; dsimp only at hBkProps
      exact retF (wL1 (wLF hwEnv)) rfl _
        (by simp [noOpExpr, Expr.v0, noOpExpr_of_isAutoFitsZero _ hsIdxSomeAuto,
              noOpExpr_of_isAutoFitsZero _ hhSomeAuto, noOpExpr_of_isAutoFitsZero _ hhdrSomeAuto])
        (by
          fs_prep; rintro (_ | ⟨ct, _ | ⟨⟨qtr1, r2⟩, ρ⟩⟩) ⟨⟨hEq, _⟩, _⟩ _
          fs_env; subst ρ; fs_unlift
          obtain ⟨hsEv, hhEv, _⟩ := hSomeEv ct qtr1
          have hStepFit : ∀ {k : ℕ}, k ≤ cntPre → Fits w (k + 1) :=
            fun hk => fits_mono ((Nat.add_le_add_right hk 1).trans H.hCntStep) H.hCntFit
          have hF := autoFit B0 _ hsIdxSomeAuto (.cons ct (.cons qtr1 ρM₀))
          have hFh := autoFit B0 _ hhSomeAuto (.cons ct (.cons qtr1 ρM₀))
          have hFhdr := autoFit B0 _ hhdrSomeAuto (.cons ct (.cons qtr1 ρM₀))
          dsimp only [setBkE, compilePureAuxExpr, exprFitsW, Expr.v0]
          refine ⟨⟨hF, trivial⟩, hFh, hFh, hFh, ⟨hFh, hF, hAutoFit _,
            ⟨⟨hAutoFit _, h1Fit, ?_⟩, ⟨⟨hAutoFit _, h1Fit, ?_⟩, ⟨hFhdr, trivial⟩⟩,
              hAutoFit _, ?_⟩⟩, hFh⟩ <;>
            (fs_eval; rw [hhEv, hsEv]
             rcases hget : h1.2.2.2.1 ((cP B0 sIdxE).eval ρM₀) with _ | b <;>
               (rw [hget] at hBkProps
                first | exact hStepFit hBkProps.2.1 | exact hStepFit hBkProps.2.2.1)))
        (by
          fs_prep; rintro (_ | ⟨ct, _ | ⟨⟨qtr1, r2⟩, ρ⟩⟩) ⟨⟨hEq, hR2, hvfOpt, hCtPost⟩, hSome⟩ _
          fs_env; subst ρ
          fs_unlift; fs_unlift at hSome; dsimp only [Expr.v0] at hSome; fs_eval at hSome
          have hctOK : FsSendCtOK ℓ q n Pt ct := hCtPost ct hSome
          have hctVf : ValFitsW w sEnc (lctT (ℓ := ℓ) (Pt := Pt)) ct := by
            rw [hSome] at hvfOpt; exact hvfOpt
          obtain ⟨hsEv, hhEv, hhdrEv⟩ := hSomeEv ct qtr1
          refine ⟨?_, fun v' ct' hOutEq => ?_⟩
          · dsimp only [setBkE, getBkE, Expr.v0]; fs_eval; rw [hhEv, hsEv, hhdrEv]
            rcases hget : h1.2.2.2.1 ((cP B0 sIdxE).eval ρM₀) with _ | b <;>
              (rw [hget] at hBkProps
               have hCnt1Fit := fits_mono ((Nat.add_le_add_right hBkProps.2.1 1).trans H.hCntStep) H.hCntFit
               have hLen1Fit := fits_mono ((Nat.add_le_add_right hBkProps.2.2.1 1).trans H.hCntStep) H.hCntFit
               refine hsSetBook_stepInv HPrefix1 RInv hInv1.1 hInv1.2.1
                 (fsBookStrongTblOK_mono (Nat.le_of_succ_le H.hCntStep) hInv1.2.2.1) hR2 _ _
                 ⟨trivial, hCnt1Fit, hLen1Fit, fun e he => by
                   rcases List.mem_cons.mp he with rfl | hm
                   · exact ⟨hCnt1Fit, hhdr0Vf, hctVf⟩
                   · exact hBkProps.1.2.2.2 e hm⟩
                 ⟨(Nat.add_le_add_right hBkProps.2.1 1).trans H.hCntStep,
                  (Nat.add_le_add_right hBkProps.2.2.1 1).trans H.hCntStep, fun e he => by
                   rcases List.mem_cons.mp he with rfl | hm
                   · exact hctOK.1
                   · exact hBkProps.2.2.2 e hm⟩)
          · dsimp only [Expr.v0] at hOutEq; fs_eval at hOutEq
            rcases Prod.mk.inj (Option.some.inj hOutEq) with ⟨rfl, rfl⟩
            exact ⟨(fun _ hx => nomatch hx), hctOK⟩)

private theorem fsSendCore_substSrcOK (lazyCs : Bool) {RInv : ℕ → rStD → Prop} (H : SH RInv)
    {HPrefix1 : PrefT t1 t2 t3} (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (hsBookTailTy t1 t2 t3)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (tE : fE B0 Γ .nat) (vE : fE B0 Γ (.sum (.base .ss) .nat))
    (hdrE : fE B0 Γ ckaHdrT) (mE : fE B0 Γ (.base .msg))
    (pairE : fE B0 Γ (.opt (.prod (.base .msg) (.base .msg)))) {P : Env Δ → Prop}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (hpNo : noOpExpr pE = true) (_htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true)
    (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      SPre RInv HPrefix1 envMap rExpr hE ctxE pE tE vE hdrE mE pairE ρ) :
    let inrBody : Comp (fOps B0) fsMultiHdrI (.nat :: fsSendTupTy t1 t2 t3 :: Γ)
        (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) (hsBookTailTy t1 t2 t3)) :=
      if lazyCs then
        .bind (.ite (.and (.not (cSafeChE (2 + Δcka) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))
              (.not (.fst (getBkE (.fst .v1) .v0))))
            (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit)) (.caseOpt .v0
              (.ret (.pair (.bool false) (.fst .v2)))
              (.ret (.pair (.bool true) (setBkE (.fst .v3) .v2 (.pair (.bool true)
                (.pair (.fst (.snd (getBkE (.fst .v3) .v2))) (.snd (.snd (getBkE (.fst .v3) .v2))))))))))
            (.ret (.pair (.bool true) (.fst .v1))))
          (.ite (.not (.fst .v0)) (.ret (.pair .none (.snd .v0)))
            (fsSendTrChComp (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))) .v1
              (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
              .v2 (.fst (.snd (.snd (.snd (.snd .v3))))) (.snd .v1) .v3 (.snd .v2)
              (.fst (.snd (.snd (.snd (.snd .v4)))))))
      else
        .ite (.and (.not (cSafeChE (2 + Δcka) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))
            (.not (.fst (getBkE (.fst .v1) .v0))))
          (.ret (.pair .none (.fst .v1)))
          (fsSendTrChComp (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0
            (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
            .v1 (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst .v2) .v2 (.fst .v3)
            (.fst (.snd (.snd (.snd (.snd .v3))))))
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.bind (.ret (.pair hE (.pair ctxE (.pair pE (.pair vE (.pair hdrE (.pair mE pairE)))))))
        (.caseSum (.fst (.snd (.snd (.snd .v0)))) (.ret (.pair (.some (.pair
            (.inl (u := .nat) (.fst (.op (O := fOps B0) CKAOp.fsSend (.pair .v0
              (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))))
            (.snd (.op (O := fOps B0) CKAOp.fsSend (.pair .v0
              (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))))))
          (.fst .v1))) inrBody))
      (fun _ yr => SPost RInv HPrefix1 yr)
      (qB .cs + max (qB .tr) (qB .ch) +
        2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) := by
  intro inrBody
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, fctx, fp, _, fv, fhdr, fm, fpair, hInv0, hGs0, hvInl, hmOK, hpairNone⟩ := hPre ρ₀ hp₀ hρ₀
  have hhdrVf := exprFitsW_val w sEnc _ ρM₀ (envFitsW_evalEnvMap_wire w sEnc envMap hwEnv hρ₀) fhdr
  have hvVf := exprFitsW_val w sEnc _ ρM₀ (envFitsW_evalEnvMap_wire w sEnc envMap hwEnv hρ₀) fv
  refine SubstSrcOK.le_work
    (B := 0 + max (2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ))
      (qB .cs + (max (qB .tr) (qB .ch) + max 0 0))) (by omega) ?_
  let tup0 := ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 pE).eval ρM₀,
    (cP B0 vE).eval ρM₀, (cP B0 hdrE).eval ρM₀, (cP B0 mE).eval ρM₀, (cP B0 pairE).eval ρM₀)
  refine bindF (Qa := fun _ tup => tup.1 = tup0 ∧ tup.2 = rExpr.eval ρ₀)
    (retF hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, hpNo, hvNo, hhdrNo, hmNo, hpairNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, fp, fv, fhdr, fm, fpair⟩)
      (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩)) ?_
  refine sumF (wLF hwEnv) (.fst (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial) ?_ ?_
  · exact fsSendInl_substSrcOK (Γ := .base .ss :: fsSendTupTy t1 t2 t3 :: Γ) H
      (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero)))
      .v0 (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
      (.fst .v1) (wL1 (wLF hwEnv)) rfl rfl rfl rfl rfl
      (by rintro (_ | ⟨_, _ | ⟨_, ρ⟩⟩) ⟨⟨hEq, _⟩, _⟩
          fs_env; subst ρ; fs_unlift; exact hAux ρ₀ hp₀)
      (by rintro (_ | ⟨ss, _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨hEq, htupEq, hrEq⟩, hInl⟩ _
          fs_env; subst ρ; subst r0
          fs_unlift at hInl; fs_unlift; dsimp only [Expr.v0, Expr.v1] at hInl ⊢
          fs_eval at hInl; fs_eval; rw [htupEq] at hInl ⊢
          exact ⟨trivial, trivial, trivial, trivial, hvInl ss hInl, hmOK, hInv0⟩)
  · let env2 := lE1 .nat (lEF (fsSendTupTy t1 t2 t3) envMap)
    have hw2 : WEnvOf env2 := wL1 (wLF hwEnv)
    have hCondFit : ∀ ρ2 : Env (mTy .nat :: .prod (mTy (fsSendTupTy t1 t2 t3)) rStT :: Δ),
        ((envTl (envTl ρ2) = ρ₀ ∧ (envHd (envTl ρ2)).1 = tup0 ∧
            (envHd (envTl ρ2)).2 = rExpr.eval ρ₀) ∧
          (cP B0 (.fst (.snd (.snd (.snd .v0))) :
            fE B0 (fsSendTupTy t1 t2 t3 :: Γ) _)).eval
            (evalEnvMap (liftEnvFst envMap) (envTl ρ2)) = .inr (envHd ρ2)) →
        exprFitsW w sEnc (cP B0 (.and (.not (cSafeChE (2 + Δcka) (.fst (.snd .v1))
          (.fst (.snd (.snd .v1))))) (.not (.fst (getBkE (.fst .v1) .v0)))))
          (evalEnvMap env2 ρ2) := by
      rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨hEq, htupEq, _⟩, _⟩
      fs_env; subst ρ; dsimp only [env2]; fs_unlift
      have hGs' : GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap (used + 1)
          (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt) tup.2.1 := by
        rw [htupEq]; exact hGs0
      exact ⟨⟨⟨trivial, trivial⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
        fun x hx => ⟨fits_mono (by omega) H.hEpDelta,
          fits_mono (Nat.add_le_add_right (hGs'.tL_le x hx) (2 + Δcka)) H.hEpDelta⟩⟩,
        autoFit B0 _ rfl _⟩
    have hInrFit : ∀ (sIdx' : ℕ) tup (r0 : rStD), tup = tup0 →
        (cP B0 (.fst (.snd (.snd (.snd .v0))) :
          fE B0 (fsSendTupTy t1 t2 t3 :: Γ) _)).eval
          (evalEnvMap (liftEnvFst envMap) (.cons (tup, r0) ρ₀)) = .inr sIdx' → Fits w sIdx' := by
      intro sIdx' tup r0 htupEq hInr
      rw [evalEnvMap_liftEnvFst] at hInr; dsimp only [Expr.v0] at hInr; fs_eval at hInr
      rw [htupEq] at hInr; dsimp only [tup0] at hInr; have hv := hvVf; rw [hInr] at hv; exact hv
    cases lazyCs
    · dsimp only [inrBody, Bool.false_eq_true, ↓reduceIte]
      refine SubstSrcOK.le_work (B := max 0 (max (qB .tr) (qB .ch) + max 0 0)) (by omega) ?_
      refine iteF hw2 _ rfl (fun ρ2 hp2 _ => hCondFit ρ2 hp2) ?_ ?_
      · exact retF hw2 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _
              fs_env; subst ρ; subst r0
              fs_unlift; dsimp only [Expr.v1]; fs_eval; rw [htupEq]
              exact ⟨fsHookStepInv_hr12 (Nat.le_of_succ_le H.hCntStep)
                (Nat.le_add_right u0 2) H.hu2 H.hRMono _ _ hInv0, fun _ _ h => nomatch h⟩)
      · exact fsSendTrChTail_substSrcOK (Γ := .nat :: fsSendTupTy t1 t2 t3 :: Γ) (u1 := u0) H
          (by omega) (by have := H.hu60; omega) env2 (exprWk1 (.snd (.var .zero))) hw2 rfl
          (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))) .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) .v1 (.fst (.snd (.snd (.snd (.snd .v2)))))
          (.fst .v2) .v2 (.fst .v3) (.fst (.snd (.snd (.snd (.snd .v3)))))
          rfl rfl rfl rfl rfl rfl rfl rfl
          (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨⟨hEq, htupEq, hrEq⟩, hInr⟩, _⟩ _
              fs_env; subst ρ; subst r0
              have hs0F := hInrFit sIdx' tup (rExpr.eval ρ₀) htupEq hInr
              dsimp only [env2]; fs_unlift; dsimp only [Expr.v0, Expr.v1]; fs_eval; rw [htupEq]
              exact ⟨hpairNone, trivial, trivial, trivial, trivial, hs0F, hhdrVf, hmOK,
                (cP B0 hE).eval ρM₀, hInv0, fun _ => ⟨trivial, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩)
    · dsimp only [inrBody, ↓reduceIte]
      refine SubstSrcOK.le_work
        (B := max (qB .cs + max 0 0) 0 + max 0 (max (qB .tr) (qB .ch) + max 0 0)) (by omega) ?_
      refine bindF (Qa := fun _ okh => HkInv HPrefix1 RInv cntPre (u0 + 1) okh.1.2 okh.2) ?_ ?_
      · refine iteF hw2 _ rfl (fun ρ2 hp2 _ => hCondFit ρ2 hp2) ?_ ?_
        · refine (lazyCsQueryMark_substSrcOK (Γ := fsSendTupTy t1 t2 t3 :: Γ)
            (QVal := fun _ _ => True) H.hc H.hsIdxFit le_rfl
            le_rfl (by have := H.hu2; omega) H.hRMono env2 (exprWk1 (.snd (.var .zero))) hw2 rfl
            (.bool false) (.fst .v2) (.bool true) (.fst .v3) .v2
            (.pair (.fst (.snd (getBkE (.fst .v3) .v2))) (.snd (.snd (getBkE (.fst .v3) .v2))))
            rfl rfl (fun _ => True) (fun _ _ _ => trivial)
            (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨⟨hEq, htupEq, hrEq⟩, hInr⟩, _⟩ _
                fs_env; subst ρ; subst r0
                have hs0F := hInrFit sIdx' tup (rExpr.eval ρ₀) htupEq hInr
                dsimp only [env2]; fs_unlift; refine ⟨hs0F, (cP B0 hE).eval ρM₀, hInv0, ?_, ?_⟩
                · intro _; dsimp only [Expr.v2]; fs_eval; rw [htupEq]; exact ⟨rfl, trivial⟩
                · intro _ _; dsimp only [getBkE, Expr.v0, Expr.v2, Expr.v3]; fs_eval; rw [htupEq]
                  refine ⟨rfl, rfl, ?_, trivial⟩
                  cases ((cP B0 hE).eval ρM₀).2.2.2.1 sIdx' <;> rfl)).conseq
            (fun _ h => h) (fun _ _ _ h => h.1) le_rfl
        · exact retF hw2 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
            (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _
                fs_env; subst ρ; subst r0
                fs_unlift; dsimp only [Expr.v1]; fs_eval; rw [htupEq]
                exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1,
                  H.hRMono (by omega) (by have := H.hu2; omega) hInv0.2.2.2⟩)
      · let env3b := lEF (.prod .bool (hsBookTailTy t1 t2 t3)) env2
        have hw3 : WEnvOf env3b := wLF hw2
        refine iteF hw3 (.not (.fst .v0)) rfl (fun _ _ _ => trivial) ?_ ?_
        · exact retF hw3 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
            (by rintro (_ | ⟨⟨okh1, r1⟩, _⟩) ⟨⟨_, hInv1⟩, _⟩ _; fs_dunlift
                exact ⟨fsHookStepInv_hr12 (Nat.le_of_succ_le H.hCntStep)
                  (Nat.add_le_add_left (by decide : 1 ≤ 2) u0) H.hu2 H.hRMono _ _ hInv1,
                  fun _ _ h => nomatch h⟩)
        · exact fsSendTrChTail_substSrcOK
            (Γ := .prod .bool (hsBookTailTy t1 t2 t3) :: .nat :: fsSendTupTy t1 t2 t3 :: Γ)
            (u1 := u0 + 1) H le_rfl H.hu60 env3b (.snd (.var .zero)) hw3 rfl
            (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))) .v1 (.fst (.snd (.snd (.snd (.snd .v2)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))) .v2 (.fst (.snd (.snd (.snd (.snd .v3)))))
            (.snd .v1) .v3 (.snd .v2) (.fst (.snd (.snd (.snd (.snd .v4)))))
            rfl rfl rfl rfl rfl rfl rfl rfl
            (by rintro (_ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩)
                  ⟨⟨⟨⟨hEq, htupEq, _⟩, hInr⟩, hInv1⟩, _⟩ _
                fs_env; subst hEq
                have hs0F := hInrFit sIdx' tup r0 htupEq hInr
                dsimp only [env3b, env2]; fs_unlift; dsimp only [Expr.v1, Expr.v2]; fs_eval; rw [htupEq]
                exact ⟨hpairNone, trivial, trivial, trivial, trivial, hs0F, hhdrVf, hmOK,
                  okh1.2, hInv1, fun _ => ⟨trivial, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩)

end SendCore

/-- **`SubstSrcOK` for `fsMultiFsSendC Δcka la`** (`#56`, `mHsTyAt`, both `la = true` and `false`). -/
theorem fsMultiFsSendC_substSrcOK {n q uMax : ℕ} {stage la : Bool}
    {sIdx qep' qR B0 B Δcka epCap idxCap maxAccCap used tcPre scPre scPost skPre cntPre cntPost u0 : ℕ}
    {serB mEqE hEqE mEqM hEqM : ℕ} {RInv : ℕ → rStD → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      serB mEqE hEqE mEqM hEqM)
    (hK : Fits w (fsAuthCapK ℓ)) (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hSc : scPre + 1 ≤ scPost)
    (hSc60 : scPost < 2 ^ 60) (hCntStep : cntPre + 1 ≤ cntPost) (hCntFit : Fits w cntPost)
    (hu2 : u0 + 2 ≤ uMax) (hu60 : u0 + 2 < 2 ^ 60) (hRMono : RMonoT RInv uMax)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (mHsTyAt ℓ Pt)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (tE : fE B0 Γ .nat) (vE : fE B0 Γ (.sum (.base .ss) .nat))
    (hdrE : fE B0 Γ ckaHdrT) (mE : fE B0 Γ (.base .msg))
    (pairE : fE B0 Γ (.opt (.prod (.base .msg) (.base .msg)))) {P : Env Δ → Prop}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (hpNo : noOpExpr pE = true) (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true)
    (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      FsSendPre (w := w) (n := n) (q := q) (epCap := epCap) (idxCap := idxCap)
        (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre) (scPre := scPre) (skPre := skPre)
        (cntPre := cntPre) (u0 := u0) (RInv := RInv) HPrefix1 envMap rExpr
        hE ctxE pE tE vE hdrE mE pairE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiFsSendC Δcka la hE ctxE pE tE vE hdrE mE pairE)
      (fun _ yr => FsSendPost (w := w) (n := n) (q := q) (scPost := scPost) (cntPost := cntPost)
        (u2 := u0 + 2) (RInv := RInv) HPrefix1 yr)
      (qB .cs + max (qB .tr) (qB .ch) +
        2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) := by
  have H : SendHyp n q uMax stage la sIdx qep' qR B0 B Δcka epCap scPre scPost cntPre cntPost u0
      serB mEqE hEqE mEqM hEqM RInv qB :=
    ⟨hc, hAns, hOps, hK, hsIdxFit, hEpDelta, hPt, hSc, hSc60, hCntStep, hCntFit, hu2, hu60, hRMono⟩
  cases la
  · dsimp only [fsMultiFsSendC, Bool.false_eq_true, ↓reduceIte, fsMultiHsGetBookAt,
      fsMultiHsSetBookAt, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions,
      fsMultiHsBook, fsMultiHsLfWin]
    exact fsSendCore_substSrcOK true H envMap rExpr hE ctxE pE tE vE hdrE mE pairE
      hwEnv hrWire hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux hPre
  · dsimp only [fsMultiFsSendC, ↓reduceIte, fsMultiHsGetBookAt, fsMultiHsSetBookAt, fsMultiHsMk,
      fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions, fsMultiHsBook, fsMultiHsLfWin]
    exact fsSendCore_substSrcOK false H envMap rExpr hE ctxE pE tE vE hdrE mE pairE
      hwEnv hrWire hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux hPre

/-- **`SubstSrcOK` for `fsMultiDFBucketFsSendC Δcka laAux`** (`#59`, `mbHsTyAt`). -/
theorem fsMultiDFBucketFsSendC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 B Δcka epCap idxCap maxAccCap used tcPre scPre scPost skPre cntPre cntPost u0 : ℕ}
    {serB mEqE hEqE mEqM hEqM : ℕ} {RInv : ℕ → rStD → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : FsMultiOpCerts hw0 Ans Wd idOf B0 B (fsSendByteCap ℓ) (fsSendByteCap ℓ)
      serB mEqE hEqE mEqM hEqM)
    (hK : Fits w (fsAuthCapK ℓ)) (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hSc : scPre + 1 ≤ scPost)
    (hSc60 : scPost < 2 ^ 60) (hCntStep : cntPre + 1 ≤ cntPost) (hCntFit : Fits w cntPost)
    (hu2 : u0 + 2 ≤ uMax) (hu60 : u0 + 2 < 2 ^ 60) (hRMono : RMonoT RInv uMax)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (mbHsTyAt ℓ Pt)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (tE : fE B0 Γ .nat) (vE : fE B0 Γ (.sum (.base .ss) .nat))
    (hdrE : fE B0 Γ ckaHdrT) (mE : fE B0 Γ (.base .msg))
    (pairE : fE B0 Γ (.opt (.prod (.base .msg) (.base .msg)))) {P : Env Δ → Prop}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (hpNo : noOpExpr pE = true) (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true)
    (hhdrNo : noOpExpr hdrE = true) (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      FsSendPre (w := w) (n := n) (q := q) (epCap := epCap) (idxCap := idxCap)
        (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre) (scPre := scPre) (skPre := skPre)
        (cntPre := cntPre) (u0 := u0) (RInv := RInv) HPrefix1 envMap rExpr
        hE ctxE pE tE vE hdrE mE pairE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiDFBucketFsSendC Δcka laAux hE ctxE pE tE vE hdrE mE pairE)
      (fun _ yr => FsSendPost (w := w) (n := n) (q := q) (scPost := scPost) (cntPost := cntPost)
        (u2 := u0 + 2) (RInv := RInv) HPrefix1 yr)
      (qB .cs + max (qB .tr) (qB .ch) +
        2 * shiftedBfsSendOpCap ℓ (fsSendByteCap ℓ) (fsSendByteCap ℓ)) := by
  dsimp only [fsMultiDFBucketFsSendC, fsMultiDFBucketHsGetBookAt, fsMultiDFBucketHsSetBookAt,
    fsMultiDFBucketHsMk, fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl,
    fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin]
  exact fsSendCore_substSrcOK true ⟨hc, hAns, hOps, hK, hsIdxFit, hEpDelta, hPt, hSc, hSc60,
    hCntStep, hCntFit, hu2, hu60, hRMono⟩ envMap rExpr hE ctxE pE tE vE hdrE mE pairE
    hwEnv hrWire hhNo hctxNo hpNo htNo hvNo hhdrNo hmNo hpairNo hAux hPre

/-! ## §4. Polymorphic `fsRecv` Hook Certificates (`fsMultiFsRecvC`, `fsMultiDFBucketPaperFsRecvC`) -/

private abbrev fsRecvTupTy (hsTy : Ty (prngSigAt ℓ Pt)) : Ty (prngSigAt ℓ Pt) :=
  .prod hsTy (.prod (cGsTy (mVpTyAt ℓ Pt)) (.prod .nat (.prod (.sum (.base .rs) .nat)
    (.prod ckaHdrT (.prod (.base .ct) (.opt cRecTy))))))
private abbrev fsRecvQResTy : Ty (prngSigAt ℓ Pt) :=
  .opt (.sum .unit (.prod .nat (.opt (.base .msg))))
private abbrev fsRecvSumTy : Ty (prngSigAt ℓ Pt) := .sum .unit (.prod .nat (.opt (.base .msg)))
private abbrev fsRecvIdxMoTy : Ty (prngSigAt ℓ Pt) := .prod .nat (.opt (.base .msg))
abbrev fsRecvOutOptTy : Ty (prngSigAt ℓ Pt) :=
  .opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg)))

private abbrev mkH4Expr (B0 L : ℕ) {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    {Γ : List (Ty (prngSigAt ℓ Pt))}
    (h0E h1E : fE B0 Γ (hsBookTailTy t1 t2 t3)) (sIdxE msgIdxE : fE B0 Γ .nat)
    (hdrE : fE B0 Γ ckaHdrT) (ctE : fE B0 Γ (.base .ct)) : fE B0 Γ (hsBookTailTy t1 t2 t3) :=
  setBkE h1E sIdxE (.pair (.fst (getBkE h1E sIdxE)) (.pair (.fst (.snd (getBkE h1E sIdxE)))
    (fsTransFilterE L (.snd (.snd (getBkE h1E sIdxE)))
      (Expr.caseOpt (fsTransFindE L (.snd (.snd (getBkE h0E sIdxE))) (.pair hdrE ctE))
        msgIdxE (.fst .v0)))))

private abbrev fsRecvOutExpr {B0 : ℕ} {Γ : List (Ty (prngSigAt ℓ Pt))}
    (sIdx1E : fE B0 (.base .msg :: fsRecvIdxMoTy :: Γ) .nat)
    (sIdx2E : fE B0 (cRecTy :: fsRecvIdxMoTy :: Γ) .nat)
    (recE : fE B0 (fsRecvIdxMoTy :: Γ) (.opt cRecTy)) :
    fE B0 (fsRecvIdxMoTy :: Γ) (.opt fsRecvOutOptTy) :=
  .caseOpt (.snd .v0) (.caseOpt recE .none
    (.some (.some (.pair (.inr sIdx2E) (.pair (.fst .v1) (cRecMsg .v0))))))
    (.some (.some (.pair (.inr sIdx1E) (.pair (.fst .v1) .v0))))

private abbrev FilterBookProps {B0 n cntPre : ℕ} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
    (HPrefix1 : PrefT t1 t2 t3) {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (h0E h1E : fE B0 Γ' (hsBookTailTy t1 t2 t3)) (sIdxE msgIdxE : fE B0 Γ' .nat)
    (hdrE : fE B0 Γ' ckaHdrT) (ctE : fE B0 Γ' (.base .ct)) (ρM : Env (mCtx Γ')) : Prop :=
  exprFitsW w sEnc (cP B0 h0E) ρM ∧ exprFitsW w sEnc (cP B0 h1E) ρM ∧
  exprFitsW w sEnc (cP B0 sIdxE) ρM ∧ exprFitsW w sEnc (cP B0 msgIdxE) ρM ∧
  exprFitsW w sEnc (cP B0 hdrE) ρM ∧ exprFitsW w sEnc (cP B0 ctE) ρM ∧
  ValFitsW w sEnc (mTy (hsBookTailTy t1 t2 t3)) ((cP B0 h1E).eval ρM) ∧
  HPrefix1 (((cP B0 h1E).eval ρM).1, ((cP B0 h1E).eval ρM).2.1, ((cP B0 h1E).eval ρM).2.2.1) ∧
  BkOK cntPre Pt ((cP B0 h0E).eval ρM).2.2.2.1 ∧
  BkOK cntPre Pt ((cP B0 h1E).eval ρM).2.2.2.1 ∧
  Fits w ((cP B0 sIdxE).eval ρM) ∧ ((cP B0 ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n

private abbrev FsRecvInrPost {n maxAccCap cntPost u2 : ℕ}
    {RInv : ℕ → rStD → Prop} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} (HPrefix1 : PrefT t1 t2 t3)
    (yr : (Ty.prod (mTy (.prod (.opt fsRecvOutOptTy) (hsBookTailTy t1 t2 t3))) rStT).denote) : Prop :=
  HkInv HPrefix1 RInv cntPost u2 yr.1.2 yr.2 ∧
  ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
    idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x)

abbrev FsRecvPre {n q B0 epCap idxCap maxAccCap used tcPre scPre skPre cntPre u0 : ℕ}
    {RInv : ℕ → rStD → Prop} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} (HPrefix1 : PrefT t1 t2 t3)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (hsBookTailTy t1 t2 t3)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (tE : fE B0 Γ .nat) (vE : fE B0 Γ (.sum (.base .rs) .nat))
    (hdrE : fE B0 Γ ckaHdrT) (ctE : fE B0 Γ (.base .ct)) (recE : fE B0 Γ (.opt cRecTy))
    (ρ : Env Δ) : Prop :=
  let MP := fsPB B0; let ρM := evalEnvMap envMap ρ
  let hdrVal := (compilePureAuxExpr MP hdrE).eval ρM
  let ctVal := (compilePureAuxExpr MP ctE).eval ρM
  exprFitsW w sEnc (compilePureAuxExpr MP hE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP ctxE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP pE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP tE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP vE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP hdrE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP ctE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP recE) ρM ∧
  HkInv HPrefix1 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
  GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
    (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
    ((compilePureAuxExpr MP ctxE).eval ρM) ∧
  (∀ x, (compilePureAuxExpr MP vE).eval ρM = .inl x →
    x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
  ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ ctVal.1 < 2 ^ 60 ∧
  LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl (hdrVal, ctVal) ∧
  (∀ r, (compilePureAuxExpr MP recE).eval ρM = some r → FsRecOK ℓ q n Pt r)

abbrev FsRecvPost {n B0 maxAccCap cntPost u2 : ℕ}
    {RInv : ℕ → rStD → Prop} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} (HPrefix1 : PrefT t1 t2 t3)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : EMap Γ Δ) (vE : fE B0 Γ (.sum (.base .rs) .nat)) (ρ : Env Δ)
    (yr : (Ty.prod (mTy (.prod (.opt fsRecvOutOptTy) (hsBookTailTy t1 t2 t3))) rStT).denote) : Prop :=
  let MP := fsPB B0; let v0 := (compilePureAuxExpr MP vE).eval (evalEnvMap envMap ρ)
  HkInv HPrefix1 RInv cntPost u2 yr.1.2 yr.2 ∧
  ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
    idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
    (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
    (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤
      (match v0 with | .inl x => x.2.2.length | .inr _ => 0) + maxForwardJumps

private structure RecvHyp (n q uMax : ℕ) (stage la : Bool)
    (sIdx qep' qR B0 L Δcka epCap maxAccCap cntPre cntPost u0 pqB addrB : ℕ)
    (RInv : ℕ → rStD → Prop) (qB : FSHdrTag → ℕ) : Prop where
  hc : rCert stage la sIdx qR RInv n uMax qB
  hAns : FsChalAnsOK ℓ w n q hw0 Ans
  hOps : fsRCerts B0 pqB addrB n
  hw64 : 64 ≤ w
  hℓ : ℓ < 10 ^ 6
  hL : Fits w L
  hsIdxFit : Fits w sIdx
  hEpDelta : Fits w (epCap + (2 + Δcka))
  hBAcc : B0 ≤ maxAccCap
  huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap
  hCapAcc : fsCapNat ≤ maxAccCap
  hAcc192 : maxAccCap < 2 ^ 192
  hCntLtL : cntPre < L
  hCnt : cntPre ≤ cntPost
  hu2 : u0 + 2 ≤ uMax
  hRMono : RMonoT RInv uMax

section RecvCore

variable {n q uMax : ℕ} {stage la : Bool}
  {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 pqB addrB : ℕ}
  {qB : FSHdrTag → ℕ} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
  {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}

local notation:max "RH" RInv:arg => RecvHyp (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf)
  (hw0 := hw0) (Ans := Ans) (Wd := Wd) n q uMax stage la sIdx qep' qR B0 L Δcka epCap
  maxAccCap cntPre cntPost u0 pqB addrB RInv qB
local notation:max "RPre" RInv:arg HPref:arg => FsRecvPre (w := w) (n := n) (q := q) (epCap := epCap)
  (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre) (scPre := scPre)
  (skPre := skPre) (cntPre := cntPre) (u0 := u0) (RInv := RInv) HPref
local notation:max "RPost" RInv:arg HPref:arg => FsRecvPost (w := w) (n := n)
  (maxAccCap := maxAccCap) (cntPost := cntPost) (u2 := u0 + 2) (RInv := RInv) HPref
local notation:max "RInrP" RInv:arg HPref:arg => FsRecvInrPost (w := w) (n := n)
  (maxAccCap := maxAccCap) (cntPost := cntPost) (u2 := u0 + 2) (RInv := RInv) HPref

private theorem fsRecvInl_substSrcOK {RInv : ℕ → rStD → Prop} (H : RH RInv) {HPrefix1 : PrefT t1 t2 t3}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (rsE : fE B0 Γ (.base .rs)) (hdrE : fE B0 Γ ckaHdrT) (ctE : fE B0 Γ (.base .ct))
    (h0NoneE : fE B0 Γ (hsBookTailTy t1 t2 t3))
    (h0SomeE : fE B0 (.prod (.base .rs) (.prod .nat (.base .msg)) :: Γ) (hsBookTailTy t1 t2 t3))
    {P : Env Δ → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hrsNo : noOpExpr rsE = true) (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hh0NoneNo : noOpExpr h0NoneE = true) (hh0SomeNo : noOpExpr h0SomeE = true)
    (hh0SomeFit : ∀ x ρM, exprFitsW w sEnc (cP B0 h0NoneE) ρM →
      exprFitsW w sEnc (cP B0 h0SomeE) (.cons x ρM))
    (hh0SomeEval : ∀ x ρM, (cP B0 h0SomeE).eval (.cons x ρM) = (cP B0 h0NoneE).eval ρM)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ; let rsVal := (cP B0 rsE).eval ρM
      let ctVal := (cP B0 ctE).eval ρM
      exprFitsW w sEnc (cP B0 rsE) ρM ∧ exprFitsW w sEnc (cP B0 hdrE) ρM ∧
      exprFitsW w sEnc (cP B0 ctE) ρM ∧ exprFitsW w sEnc (cP B0 h0NoneE) ρM ∧
      rsVal.2.1 < 2 ^ 60 ∧ (∀ p ∈ rsVal.2.2, p.1 < 2 ^ 60) ∧
      ctVal.2.1.1.length ≤ fsRecvByteCap ℓ n ∧ ctVal.1 < 2 ^ 60 ∧
      HkInv HPrefix1 RInv cntPre u0 ((cP B0 h0NoneE).eval ρM) (rExpr.eval ρ)) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.caseOpt (.op (O := fOps B0) (CKAOp.fsReceive B0) (.pair rsE (.pair hdrE ctE)))
        (.ret (.pair (.some .none) h0NoneE))
        (.ret (.pair (.some (.some (.pair (.inl (u := .nat) (.fst .v0)) (.snd .v0)))) h0SomeE)))
      (fun ρ yr =>
        let rs0 := (cP B0 rsE).eval (evalEnvMap envMap ρ)
        HkInv HPrefix1 RInv cntPost (u0 + 2) yr.1.2 yr.2 ∧
        ∀ v' idx mOut, yr.1.1 = some (some (v', idx, mOut)) →
          idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧
          (∀ x, v' = .inl x → x.2.1 < 2 ^ 60 ∧ ∀ p ∈ x.2.2, p.1 < 2 ^ 60) ∧
          (match v' with | .inl x => x.2.2.length | .inr _ => 0) ≤ rs0.2.2.length + maxForwardJumps)
      (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) := by
  let P₀ : Env (mCtx Γ) → Prop := fun ρM =>
    ρM.get (auxV Γ) = (idOf .A, idOf .B) ∧
    exprFitsW w sEnc (cP B0 rsE) ρM ∧ exprFitsW w sEnc (cP B0 hdrE) ρM ∧
    exprFitsW w sEnc (cP B0 ctE) ρM ∧
    ((cP B0 rsE).eval ρM).2.1 < 2 ^ 60 ∧ (∀ p ∈ ((cP B0 rsE).eval ρM).2.2, p.1 < 2 ^ 60) ∧
    ((cP B0 ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n ∧ ((cP B0 ctE).eval ρM).1 < 2 ^ 60
  have hArg : SessOK w sEnc Ans Wd P₀ (lRE0 (cP B0 (.pair rsE (.pair hdrE ctE))))
      (fun ρM y => y = ((cP B0 rsE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 ctE).eval ρM)) 0 :=
    (liftReE_pair (sessOK_of_noOp_fs rsE hrsNo fun _ h => h.2.1)
      (liftReE_pair (sessOK_of_noOp_fs hdrE hhdrNo fun _ h => h.2.2.1)
        (sessOK_of_noOp_fs ctE hctNo fun _ h => h.2.2.2.1))).conseq
      (fun _ h => h) (fun _ _ _ ⟨h1, h2, h3⟩ => Prod.ext h1 (Prod.ext h2 h3)) (by omega)
  have hOp : SessOK w sEnc Ans Wd P₀
      (lRE0 (cP B0 (.op (O := fOps B0) (CKAOp.fsReceive B0) (.pair rsE (.pair hdrE ctE)))))
      (fun ρM res => shiftedFsRecvPost B0 B0 (fsRecvByteCap ℓ n)
        ((cP B0 rsE).eval ρM, (cP B0 hdrE).eval ρM, (cP B0 ctE).eval ρM) res)
      (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) :=
    (pureAux_op (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) (W := FsG Pt ℓ)
      (I := fsaeadHeaderIface ℓ Pt) (fsPB B0) (CKAOp.fsReceive B0) (P := P₀)
      (Pop := fun ρ => shiftedFsRecvPre (fsRecvByteCap ℓ n) (envHd ρ) ∧
        envHd (envTl ρ) = (idOf .A, idOf .B))
      (Qop := fun ρ res => shiftedFsRecvPost B0 B0 (fsRecvByteCap ℓ n) (envHd ρ) res)
      (a := .pair rsE (.pair hdrE ctE)) hArg (fun _ x hp hEq => by
        fs_env; subst hEq
        obtain ⟨hAux0, _, _, _, hr1, hr2, hc1, hc2⟩ := hp; exact ⟨⟨hc1, hc2, hr1, hr2⟩, hAux0⟩)
      H.hOps.fsReceive).conseq (fun _ h => h)
      (fun _ _ _ ⟨_, hEq, hPost⟩ => by
        dsimp only [fsPureAuxBundle, envTl_cons, envHd_cons] at *; rw [← hEq]; exact hPost)
      (Nat.zero_add _).le
  refine SubstSrcOK.le_work (B := shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n) + max 0 0) (by omega) ?_
  refine SubstSrcOK.caseOpt_fsPure hwEnv hOp (fun ρ hp hρ => by
      obtain ⟨f1, f2, f3, _, hr1, hr2, hc1, hc2, _⟩ := hPre ρ hp hρ
      exact ⟨hAux ρ hp, f1, f2, f3, hr1, hr2, hc1, hc2⟩) ?_ ?_
  · exact retF hwEnv hrWire _ (by simp [noOpExpr, hh0NoneNo])
      (fun ρ ⟨hp, _⟩ hρ => ⟨trivial, (hPre ρ hp hρ).2.2.2.1⟩)
      (fun ρ ⟨hp, _⟩ hρ => ⟨fsHookStepInv_hr12 H.hCnt (Nat.le_add_right u0 2) H.hu2 H.hRMono _ _
        (hPre ρ hp hρ).2.2.2.2.2.2.2.2, fun _ _ _ h => nomatch h⟩)
  · exact retF (wL1 hwEnv) (isWireOnly_wk1 hrWire) _ (by simp [noOpExpr, Expr.v0, hh0SomeNo])
      (by rintro (_ | ⟨x, ρ⟩) ⟨hp, _⟩ hρ'; erw [evalEnvMap_liftEnv1]
          exact ⟨⟨trivial, trivial⟩, hh0SomeFit x _ (hPre ρ hp hρ'.2).2.2.2.1⟩)
      (by rintro (_ | ⟨⟨rs', idx', pub, pl⟩, ρ⟩) ⟨hp, hPost⟩ hρ'
          have hPre0 := hPre ρ hp hρ'.2; erw [evalEnvMap_liftEnv1]
          dsimp only [Expr.v0]; fs_eval; erw [hh0SomeEval, exprWk1_eval]
          refine ⟨fsHookStepInv_hr12 H.hCnt (Nat.le_add_right u0 2) H.hu2 H.hRMono _ _
            hPre0.2.2.2.2.2.2.2.2, ?_⟩
          intro v' idx mOut hSome
          rcases Prod.mk.inj (Option.some.inj (Option.some.inj hSome)) with ⟨rfl, hRest⟩
          rcases Prod.mk.inj hRest with ⟨rfl, rfl⟩; dsimp only [shiftedFsRecvPost] at hPost
          have hc60 : (2 : ℕ) ^ 60 ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
          exact ⟨hPost.2.2.2.1.trans H.hBAcc, lt_of_lt_of_le hPost.2.2.2.2.1 hc60,
            fsRecvMsgOK_of_bytes_sum hPost.2.2.2.2.2,
            fun x hx => by cases Sum.inl.inj hx; exact ⟨hPost.1, hPost.2.1⟩,
            hPost.2.2.1.trans (Nat.add_le_add_right (Nat.min_le_right _ _) _)⟩)

private theorem getBk_fit {P₀ : Env (mCtx Γ) → Prop}
    (hE : fE B0 Γ (hsBookTailTy t1 t2 t3)) (sIdxE : fE B0 Γ .nat)
    (hProps : ∀ ρM, P₀ ρM → exprFitsW w sEnc (cP B0 hE) ρM ∧ exprFitsW w sEnc (cP B0 sIdxE) ρM) :
    ∀ ρM, P₀ ρM → exprFitsW w sEnc (cP B0 (getBkE hE sIdxE)) ρM := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  intro ρM hp; obtain ⟨fh, fs⟩ := hProps ρM hp
  dsimp only [getBkE, compilePureAuxExpr, exprFitsW, Expr.v0]; fs_eval
  refine ⟨⟨fh, fs⟩, ?_⟩
  cases ((cP B0 hE).eval ρM).2.2.2.1 ((cP B0 sIdxE).eval ρM) with
  | none => exact ⟨trivial, h0Fit, trivial⟩ | some _ => exact trivial

private theorem getBkTr_sessOK {RInv : ℕ → rStD → Prop} (_H : RH RInv) {P₀ : Env (mCtx Γ) → Prop}
    (hE : fE B0 Γ (hsBookTailTy t1 t2 t3)) (sIdxE : fE B0 Γ .nat)
    (hhNo : noOpExpr hE = true) (hsNo : noOpExpr sIdxE = true)
    (hProps : ∀ ρM, P₀ ρM → exprFitsW w sEnc (cP B0 hE) ρM ∧
      exprFitsW w sEnc (cP B0 sIdxE) ρM ∧ BkOK cntPre Pt ((cP B0 hE).eval ρM).2.2.2.1) :
    SessOK w sEnc Ans Wd P₀ (lRE0 (cP B0 (.snd (.snd (getBkE hE sIdxE)))))
      (fun _ l => (List.take L l).length ≤ cntPre ∧
        ∀ e ∈ List.take L l, e.2.2.2.1.1.length ≤ 6 * ℓ + 2 ^ 23) 0 :=
  (sessOK_of_noOp_fs (.snd (.snd (getBkE hE sIdxE))) (by simp [noOpExpr, Expr.v0, hhNo, hsNo])
    (getBk_fit hE sIdxE fun ρM hp => ⟨(hProps ρM hp).1, (hProps ρM hp).2.1⟩)).conseq
    (fun _ h => h) (fun ρM l hp hEq => by
      subst hEq; have hBkTbl := (hProps ρM hp).2.2
      dsimp only [getBkE, Expr.v0]; fs_eval
      rcases hget : ((cP B0 hE).eval ρM).2.2.2.1 ((cP B0 sIdxE).eval ρM) with _ | b
      · exact ⟨(List.length_take_le' L []).trans (Nat.zero_le _),
          fun _ hm => nomatch List.mem_of_mem_take hm⟩
      · have hb := hBkTbl _ b hget
        exact ⟨(List.length_take_le' L b.2.2).trans hb.2.1,
          fun e he => hb.2.2 e (List.mem_of_mem_take he)⟩) le_rfl

private theorem matched_sessOK {RInv : ℕ → rStD → Prop} (H : RH RInv) {P₀ : Env (mCtx Γ) → Prop}
    (hE : fE B0 Γ (hsBookTailTy t1 t2 t3)) (sIdxE : fE B0 Γ .nat)
    (hdrE : fE B0 Γ ckaHdrT) (ctE : fE B0 Γ (.base .ct))
    (hhNo : noOpExpr hE = true) (hsNo : noOpExpr sIdxE = true)
    (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hAux : ∀ ρM, P₀ ρM → ρM.get (auxV Γ) = (idOf .A, idOf .B))
    (hProps : ∀ ρM, P₀ ρM → exprFitsW w sEnc (cP B0 hE) ρM ∧ exprFitsW w sEnc (cP B0 sIdxE) ρM ∧
      exprFitsW w sEnc (cP B0 hdrE) ρM ∧ exprFitsW w sEnc (cP B0 ctE) ρM ∧
      BkOK cntPre Pt ((cP B0 hE).eval ρM).2.2.2.1 ∧
      ((cP B0 ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n) :
    SessOK w sEnc Ans Wd P₀
      (lRE0 (cP B0 (fsTransFindE L (.snd (.snd (getBkE hE sIdxE))) (.pair hdrE ctE))))
      (fun _ _ => True) (cntPre * 375000000) := by
  have hTr := getBkTr_sessOK H hE sIdxE hhNo hsNo fun ρM hp =>
    ⟨(hProps ρM hp).1, (hProps ρM hp).2.1, (hProps ρM hp).2.2.2.2.1⟩
  have hHc : SessOK w sEnc Ans Wd P₀ (lRE0 (cP B0 (.pair hdrE ctE)))
      (fun _ cval => cval.2.2.1.1.length ≤ fsRecvByteCap ℓ n) 0 :=
    (sessOK_of_noOp_fs (w := w) (.pair hdrE ctE) (by simp [noOpExpr, hhdrNo, hctNo])
      fun ρM hp => by dsimp only [compilePureAuxExpr, exprFitsW]; exact ⟨(hProps ρM hp).2.2.1, (hProps ρM hp).2.2.2.1⟩).conseq
      (fun _ h => h) (fun ρM cval hp hEq => by subst hEq; exact (hProps ρM hp).2.2.2.2.2) le_rfl
  exact (fsTransFindE_sessOK H.hw64 H.hℓ H.hL H.hOps
    (.snd (.snd (getBkE hE sIdxE))) (.pair hdrE ctE) hAux hTr hHc).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le

private theorem matchedOrFalse_sessOK {RInv : ℕ → rStD → Prop} (H : RH RInv)
    {P₀ : Env (mCtx Γ) → Prop} (h0E : fE B0 Γ (hsBookTailTy t1 t2 t3))
    (sIdxE : fE B0 Γ .nat) (hdrE : fE B0 Γ ckaHdrT)
    (ctE : fE B0 Γ (.base .ct)) (noneE : fE B0 Γ .bool)
    (hh0No : noOpExpr h0E = true) (hsNo : noOpExpr sIdxE = true)
    (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true) (hNoneNo : noOpExpr noneE = true)
    (hAux : ∀ ρM, P₀ ρM → ρM.get (auxV Γ) = (idOf .A, idOf .B))
    (hProps : ∀ ρM, P₀ ρM → exprFitsW w sEnc (cP B0 h0E) ρM ∧ exprFitsW w sEnc (cP B0 sIdxE) ρM ∧
      exprFitsW w sEnc (cP B0 hdrE) ρM ∧ exprFitsW w sEnc (cP B0 ctE) ρM ∧
      BkOK cntPre Pt ((cP B0 h0E).eval ρM).2.2.2.1 ∧
      ((cP B0 ctE).eval ρM).2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      exprFitsW w sEnc (cP B0 noneE) ρM) :
    SessOK w sEnc Ans Wd P₀
      (lRE0 (cP B0 (.caseOpt (fsTransFindE L (.snd (.snd (getBkE h0E sIdxE))) (.pair hdrE ctE))
        noneE (.bool false)))) (fun _ _ => True) (cntPre * 375000000) := by
  have hMatch := matched_sessOK (P₀ := P₀) H h0E sIdxE hdrE ctE hh0No hsNo hhdrNo hctNo hAux
    fun ρM hp => by obtain ⟨f0, fs, fh, fc, hb, hl, _⟩ := hProps ρM hp; exact ⟨f0, fs, fh, fc, hb, hl⟩
  have hNone : SessOK w sEnc Ans Wd (fun ρM => P₀ ρM ∧ True) (lRE0 (cP B0 noneE))
      (fun _ _ => True) 0 :=
    (sessOK_of_noOp_fs (P₀ := fun ρM => P₀ ρM ∧ True) noneE hNoneNo
      fun ρM ⟨hp, _⟩ => (hProps ρM hp).2.2.2.2.2.2).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  exact (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0) hMatch
    (fun _ _ _ _ => trivial) hNone
    ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le

private theorem filterSetBk_sessOK {RInv : ℕ → rStD → Prop} (H : RH RInv)
    {HPrefix1 : PrefT t1 t2 t3} {P₀ : Env (mCtx Γ) → Prop}
    (h0E h1E : fE B0 Γ (hsBookTailTy t1 t2 t3)) (sIdxE msgIdxE : fE B0 Γ .nat)
    (hdrE : fE B0 Γ ckaHdrT) (ctE : fE B0 Γ (.base .ct)) (hh0No : noOpExpr h0E = true)
    (hh1No : noOpExpr h1E = true) (hsNo : noOpExpr sIdxE = true) (hmNo : noOpExpr msgIdxE = true)
    (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true)
    (hAux : ∀ ρM, P₀ ρM → ρM.get (auxV Γ) = (idOf .A, idOf .B))
    (hProps : ∀ ρM, P₀ ρM →
      FilterBookProps (w := w) (n := n) (cntPre := cntPre) HPrefix1 h0E h1E sIdxE msgIdxE hdrE ctE ρM) :
    SessOK w sEnc Ans Wd P₀ (lRE0 (cP B0 (mkH4Expr B0 L h0E h1E sIdxE msgIdxE hdrE ctE)))
      (fun _ (h4Val : (mTy (hsBookTailTy t1 t2 t3)).denote) =>
        ValFitsW w sEnc (mTy (hsBookTailTy t1 t2 t3)) h4Val ∧
        HPrefix1 (h4Val.1, h4Val.2.1, h4Val.2.2.1) ∧ BkOK cntPost Pt h4Val.2.2.2.1)
      (cntPre * 375000000) := by
  have hBk1Fit := getBk_fit h1E sIdxE fun ρM hp => ⟨(hProps ρM hp).2.1, (hProps ρM hp).2.2.1⟩
  have hMatch := matched_sessOK H h0E sIdxE hdrE ctE hh0No hsNo hhdrNo hctNo hAux
    fun ρM hp => by
      obtain ⟨fh0, _, fs, _, fhdr, fct, _, _, hBk0, _, _, hctLen⟩ := hProps ρM hp
      exact ⟨fh0, fs, fhdr, fct, hBk0, hctLen⟩
  have hDrop : SessOK w sEnc Ans Wd P₀
      (lRE0 (cP B0 (Expr.caseOpt (fsTransFindE L (.snd (.snd (getBkE h0E sIdxE))) (.pair hdrE ctE))
        msgIdxE (.fst .v0)))) (fun _ _ => True) (cntPre * 375000000) :=
    (liftReE_caseOpt (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := 0) hMatch
      (fun _ _ _ _ => trivial)
      ((sessOK_of_noOp_fs (w := w) msgIdxE hmNo
        fun ρM ⟨hp, _⟩ => (hProps ρM hp).2.2.2.1).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((sessOK_of_noOp_fs (w := w) (.fst (.v0 : Expr (fOps B0) _ _)) rfl
        fun _ _ => by dsimp only [compilePureAuxExpr, Expr.v0, exprFitsW]).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero _).le
  have hTr1 := getBkTr_sessOK H h1E sIdxE hh1No hsNo fun ρM hp =>
    ⟨(hProps ρM hp).2.1, (hProps ρM hp).2.2.1, (hProps ρM hp).2.2.2.2.2.2.2.2.2.1⟩
  have hTrs' := OuterDFFsAdapters.SessOK.withValFitsW
    (fsTransFilterE_sessOK H.hL (.snd (.snd (getBkE h1E sIdxE))) _ hTr1 hDrop)
  have hNewBk := liftReE_some (liftReE_pair
    (sessOK_of_noOp_fs (.fst (getBkE h1E sIdxE)) (by simp [noOpExpr, Expr.v0, hh1No, hsNo]) hBk1Fit)
    (liftReE_pair
      (sessOK_of_noOp_fs (.fst (.snd (getBkE h1E sIdxE))) (by simp [noOpExpr, Expr.v0, hh1No, hsNo]) hBk1Fit)
      hTrs'))
  have hTset := liftReE_tset
    (sessOK_of_noOp_fs (.fst (.snd (.snd (.snd h1E)))) (by simp [noOpExpr, hh1No])
      fun ρM hp => (hProps ρM hp).2.1)
    (sessOK_of_noOp_fs sIdxE hsNo fun ρM hp => (hProps ρM hp).2.2.1) hNewBk
  exact (OuterDFFsAdapters.SessOK.withValFitsW (liftReE_pair
    (sessOK_of_noOp_fs (.fst h1E) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1)
    (liftReE_pair
      (sessOK_of_noOp_fs (.fst (.snd h1E)) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1)
      (liftReE_pair
        (sessOK_of_noOp_fs (.fst (.snd (.snd h1E))) (by simp [noOpExpr, hh1No]) fun ρM hp => (hProps ρM hp).2.1)
        (liftReE_pair hTset
          (sessOK_of_noOp_fs (.snd (.snd (.snd (.snd h1E)))) (by simp [noOpExpr, hh1No])
            fun ρM hp => (hProps ρM hp).2.1)))))).conseq
    (fun _ h => h)
    (fun ρM h4Val hp ⟨⟨hEq1, hEq2, hEq3,
        ⟨t0, s0, bOpt, ht0, _, ⟨⟨scV, cntV, l'⟩, ⟨_, hcntEq, ⟨htkLen, htkMem⟩, _⟩, hbOptEq⟩, hTblEq⟩, _⟩,
        hh4Vf⟩ => by
      subst hbOptEq; obtain ⟨_, _, _, _, _, _, hh1Vf, hPref1, _, hBk1, hsFit, _⟩ := hProps ρM hp
      dsimp only at hcntEq htkLen htkMem
      have hlLen : l'.length ≤ cntPre := by rw [List.length_take] at htkLen; have := H.hCntLtL; omega
      have htkEq : List.take L l' = l' := List.take_of_length_le (by have := H.hCntLtL; omega)
      have hcntLe : cntV ≤ cntPre := by
        rw [hcntEq]; have hBkP := getBookAt_props hh1Vf hBk1 _ hsFit
        dsimp only [getBkE, Expr.v0]; fs_eval
        cases hget : ((cP B0 h1E).eval ρM).2.2.2.1 ((cP B0 sIdxE).eval ρM) with
        | none => exact Nat.zero_le _
        | some b => dsimp only at hBkP; rw [hget] at hBkP; exact hBkP.2.1
      refine ⟨hh4Vf, by rw [hEq1, hEq2, hEq3]; exact hPref1, ?_⟩
      rw [hTblEq, ht0]; intro s bk hs; by_cases heq : s = s0
      · subst heq; rw [Function.update_self] at hs; injection hs with hs'; subst hs'
        exact ⟨hcntLe.trans H.hCnt, hlLen.trans H.hCnt, fun e he => htkMem e (htkEq.symm ▸ he)⟩
      · rw [Function.update_of_ne heq] at hs; exact (hBk1 s bk hs).mono H.hCnt) (by omega)

/-- Shared `.ij`/`.dl` query + `.caseOpt` + `.caseSum` unpack block parameterized by `(tupV, sIdxV)`. -/
private theorem fsRecvQueryUnpack_substSrcOK {u1 BIdxMo : ℕ} {RInv : ℕ → rStD → Prop} (H : RH RInv)
    {HPrefix1 : PrefT t1 t2 t3} (hu12 : u1 + 1 ≤ u0 + 2)
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (tupV : Var Γ (fsRecvTupTy (hsBookTailTy t1 t2 t3))) (sIdxV : Var Γ .nat)
    (hNoneE : fE B0 (fsRecvQResTy :: Γ) (hsBookTailTy t1 t2 t3))
    (hInlE : fE B0 (.unit :: fsRecvSumTy :: fsRecvQResTy :: Γ) (hsBookTailTy t1 t2 t3))
    (cIdxMo : Comp (fOps B0) (fsMultiHdrIface ℓ Pt)
      (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: Γ)
      (.prod (.opt fsRecvOutOptTy) (hsBookTailTy t1 t2 t3)))
    (hhNoneNo : noOpExpr hNoneE = true) (hhInlNo : noOpExpr hInlE = true) {P : Env Δ → Prop}
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap envMap ρ; let tup := ρM.get (mVar tupV); let sIdx0 := ρM.get (mVar sIdxV)
      Fits w sIdx0 ∧ BkOK cntPre Pt tup.1.2.2.2.1 ∧
      tup.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      LocalRouterIn (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl
        (tup.2.2.2.2.1, tup.2.2.2.2.2.1) ∧ RInv u1 (rExpr.eval ρ) ∧
      ∃ h1, ValFitsW w sEnc (mTy (hsBookTailTy t1 t2 t3)) h1 ∧
        HPrefix1 (h1.1, h1.2.1, h1.2.2.1) ∧ BkOK cntPre Pt h1.2.2.2.1 ∧
        (∀ qr, exprFitsW w sEnc (cP B0 hNoneE) (.cons qr ρM) ∧ (cP B0 hNoneE).eval (.cons qr ρM) = h1) ∧
        (∀ u s qr, exprFitsW w sEnc (cP B0 hInlE) (.cons u (.cons s (.cons qr ρM))) ∧
          (cP B0 hInlE).eval (.cons u (.cons s (.cons qr ρM))) = h1))
    (hIdxMo : ∀ ρ₀, P ρ₀ → EnvFitsW w sEnc ρ₀ →
      FSOKg stage la sIdx qep' qR B0 (fsRecvIdxMoTy :: fsRecvSumTy :: fsRecvQResTy :: Γ)
        (lE1 fsRecvIdxMoTy (lE1 fsRecvSumTy (lEF fsRecvQResTy envMap)))
        (exprWk1 (exprWk1 (.snd (.var .zero))))
        (fun ρ3 => envTl (envTl (envTl ρ3)) = ρ₀ ∧
          RInv (u0 + 2) (envHd (envTl (envTl ρ3))).2 ∧
          (envHd ρ3).1 ≤ maxAccCap ∧ (envHd ρ3).1 < 2 ^ 192 ∧
          ∀ m, (envHd ρ3).2 = some m → FsRecvMsgOK ℓ n Pt m)
        cIdxMo (fun _ yr => RInrP RInv HPrefix1 yr) BIdxMo) :
    let tE : fE B0 Γ _ := .var tupV; let sE : fE B0 Γ .nat := .var sIdxV
    let tW : fE B0 (.prod .nat ckaHdrCtT :: Γ) _ := .var (.succ tupV)
    let sW : fE B0 (.prod .nat ckaHdrCtT :: Γ) .nat := .var (.succ sIdxV)
    FSOKg stage la sIdx qep' qR B0 Γ envMap rExpr P
      (.bind (.caseOpt (fsTransFindE L (.snd (.snd (getBkE (.fst tE) sE)))
            (.pair (.fst (.snd (.snd (.snd (.snd tE))))) (.fst (.snd (.snd (.snd (.snd (.snd tE))))))))
          (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ij (.pair sE
            (.pair (.fst (.snd (.snd (.snd (.snd tE))))) (.fst (.snd (.snd (.snd (.snd (.snd tE)))))))))
          (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.dl (.pair sW
            (.pair (.fst (.snd (.snd (.snd (.snd tW))))) (.fst (.snd (.snd (.snd (.snd (.snd tW))))))))))
        (.caseOpt .v0 (.ret (.pair .none hNoneE))
          (.caseSum .v0 (.ret (.pair (.some .none) hInlE)) cIdxMo)))
      (fun _ yr => RInrP RInv HPrefix1 yr)
      ((cntPre * 375000000 + max (qB .dl) (qB .ij)) + max 0 (max 0 BIdxMo)) := by
  intro tE sE tW sW
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  obtain ⟨hsFit, hBk0, hctLen, hLR0, hR1, h1, hh1Vf, hPref1, hBk1, hhNone, hhInl⟩ := hPre ρ₀ hp₀ hρ₀
  have hu1 : u1 + 1 ≤ uMax := hu12.trans H.hu2
  have hMatch := matched_sessOK (P₀ := fun ρM => ρM = evalEnvMap envMap ρ₀) H
    (.fst tE) sE (.fst (.snd (.snd (.snd (.snd tE))))) (.fst (.snd (.snd (.snd (.snd (.snd tE))))))
    rfl rfl rfl rfl (fun _ hEq => by subst hEq; exact hAux ρ₀ hp₀)
    (fun _ hEq => by subst hEq; exact ⟨trivial, trivial, trivial, trivial, hBk0, hctLen⟩)
  refine bindF (Qa := fun _ qres => RInv (u0 + 2) qres.2 ∧
      ∀ idx mo, qres.1 = some (.inr (idx, mo)) →
        idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ ∀ m, mo = some m → FsRecvMsgOK ℓ n Pt m) ?_ ?_
  · refine SubstSrcOK.le_work (B := cntPre * 375000000 + max (qB .ij) (qB .dl)) (by omega) ?_
    refine SubstSrcOK.caseOpt_fsPure hwEnv hMatch (fun _ hEq _ => by subst hEq; rfl) ?_ ?_
    · exact SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0) (Γ := Γ) H.hc .ij u1
        envMap rExpr _ hwEnv rfl hrWire (fun _ _ => by fs_prep; exact ⟨trivial, trivial, trivial⟩)
        (fun ρ ⟨hEq, _⟩ => by subst ρ; fs_prep; exact ⟨⟨hu1, H.hsIdxFit, hsFit, hLR0⟩, hR1⟩)
        (fun ρ y ⟨hEq, _⟩ hqp hri => ⟨H.hRMono hu12 H.hu2 hri, fun idx mo hy => by
          subst ρ; rw [compilePureAuxExpr_fsMulti_eq_fsPure] at hqp
          dsimp only [toFsMultiDom, toFsMultiCod] at hqp; fs_eval at hqp; rw [hy] at hqp
          exact fsRecvOut_of_qPost false H.hAns H.hCapAcc
            ((Nat.mul_le_mul_right _ hu1).trans H.huAcc) H.hAcc192 _ hctLen idx mo hqp⟩)
    · exact SubstSrcOK.query_router_noOp (qep' := qep') (B0 := B0)
        (Γ := .prod .nat ckaHdrCtT :: Γ) H.hc .dl u1 (liftEnv1 envMap) (exprWk1 rExpr) _
        (wL1 hwEnv) rfl (isWireOnly_wk1 hrWire)
        (fun _ _ => by fs_prep; exact ⟨trivial, trivial, trivial⟩)
        (by fs_prep; rintro (_ | ⟨x, ρ⟩) ⟨hEq, _⟩; fs_env; subst hEq
            rw [evalEnvMap_liftEnv1, exprWk1_eval]; exact ⟨⟨hu1, H.hsIdxFit, hsFit, hLR0⟩, hR1⟩)
        (fun ρ' y ⟨hEq, _⟩ hqp hri => ⟨H.hRMono hu12 H.hu2 hri, fun idx mo hy => by
          rcases ρ' with _ | ⟨x, ρ⟩; change ρ = ρ₀ at hEq; subst hEq
          erw [compilePureAuxExpr_fsMulti_eq_fsPure, evalEnvMap_liftEnv1] at hqp
          dsimp only [toFsMultiDom, toFsMultiCod] at hqp; fs_eval at hqp; rw [hy] at hqp
          exact fsRecvOut_of_qPost true H.hAns H.hCapAcc
            ((Nat.mul_le_mul_right _ hu1).trans H.huAcc) H.hAcc192 _ hctLen idx mo hqp⟩)
  · let env1 := lEF fsRecvQResTy envMap
    have hw1 : WEnvOf env1 := wLF hwEnv
    refine optF hw1 .v0 rfl (fun _ _ _ => trivial) ?_ ?_
    · exact retF hw1 rfl _ (by simp [noOpExpr, hhNoneNo])
        (by rintro (_ | ⟨⟨qr, _⟩, ρ⟩) ⟨⟨hEq, _⟩, _⟩ _
            fs_env; subst ρ
            fs_unlift; exact ⟨trivial, (hhNone qr).1⟩)
        (by rintro (_ | ⟨⟨qr, r2⟩, ρ⟩) ⟨⟨hEq, hR2, _⟩, _⟩ _
            fs_env; subst ρ
            fs_unlift; fs_eval; rw [(hhNone qr).2]
            exact ⟨⟨hh1Vf, hPref1, fsBookStrongTblOK_mono H.hCnt hBk1, hR2⟩, fun _ _ _ h => nomatch h⟩)
    · let env2 := lE1 fsRecvSumTy env1
      have hw2 : WEnvOf env2 := wL1 hw1
      refine sumF hw2 .v0 rfl (fun _ _ _ => trivial) ?_ ?_
      · exact retF (wL1 hw2) rfl _ (by simp [noOpExpr, hhInlNo])
          (by fs_prep; rintro (_ | ⟨u, _ | ⟨s, _ | ⟨⟨qr, _⟩, ρ⟩⟩⟩) ⟨⟨⟨hEq, _⟩, _⟩, _⟩ _
              fs_env; subst ρ; fs_unlift
              exact ⟨trivial, (hhInl u s qr).1⟩)
          (by fs_prep; rintro (_ | ⟨u, _ | ⟨s, _ | ⟨⟨qr, r2⟩, ρ⟩⟩⟩) ⟨⟨⟨hEq, hR2, _⟩, _⟩, _⟩ _
              fs_env; subst ρ
              fs_unlift; fs_eval; rw [(hhInl u s qr).2]
              exact ⟨⟨hh1Vf, hPref1, fsBookStrongTblOK_mono H.hCnt hBk1, hR2⟩, fun _ _ _ h => nomatch h⟩)
      · exact (hIdxMo ρ₀ hp₀ hρ₀).conseq (by
          fs_prep; rintro (_ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qr, r2⟩, ρ⟩⟩⟩) ⟨⟨⟨hEq, hR2, hQPost⟩, hSomeQ⟩, hInrQ⟩
          fs_env; subst ρ
          fs_unlift at hSomeQ; fs_unlift at hInrQ
          dsimp only [Expr.v0] at hSomeQ hInrQ; fs_eval at hSomeQ; fs_eval at hInrQ
          have hIM := hQPost msgIdx mo' (hSomeQ.trans (congrArg some hInrQ))
          exact ⟨rfl, hR2, hIM.1, hIM.2.1, hIM.2.2⟩) (fun _ _ _ h => h) le_rfl

private abbrev fsRecvAcceptComp (laGate : Option (Option Bool)) (wrapCaseOpt : Bool)
    {B0 L : ℕ} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (tupV : Var (fsRecvIdxMoTy :: Γ') (fsRecvTupTy (hsBookTailTy t1 t2 t3)))
    (sIdxV : Var (fsRecvIdxMoTy :: Γ') .nat)
    (h1E : fE B0 (fsRecvIdxMoTy :: Γ') (hsBookTailTy t1 t2 t3))
    (h1E' : fE B0 (fsRecvOutOptTy :: fsRecvIdxMoTy :: Γ') (hsBookTailTy t1 t2 t3)) :
    Comp (fOps B0) (fsMultiHdrIface ℓ Pt) (fsRecvIdxMoTy :: Γ')
      (.prod (.opt fsRecvOutOptTy) (hsBookTailTy t1 t2 t3)) :=
  let tE : fE B0 (fsRecvIdxMoTy :: Γ') _ := .var tupV
  let tW : fE B0 (fsRecvOutOptTy :: fsRecvIdxMoTy :: Γ') _ := .var (.succ tupV)
  let sE : fE B0 (fsRecvIdxMoTy :: Γ') .nat := .var sIdxV
  let outE := fsRecvOutExpr (.var (.succ sIdxV)) (.var (.succ sIdxV))
    (.snd (.snd (.snd (.snd (.snd (.snd tE))))))
  let accBody : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) (fsRecvIdxMoTy :: Γ')
      (.prod (.opt fsRecvOutOptTy) (hsBookTailTy t1 t2 t3)) :=
    if wrapCaseOpt then
      .caseOpt outE
        (.ret (.pair .none (mkH4Expr B0 L (.fst tE) h1E sE (.fst .v0)
          (.fst (.snd (.snd (.snd (.snd tE))))) (.fst (.snd (.snd (.snd (.snd (.snd tE)))))))))
        (.ret (.pair (.some .v0) (mkH4Expr B0 L (.fst tW) h1E' (.var (.succ sIdxV)) (.fst .v1)
          (.fst (.snd (.snd (.snd (.snd tW))))) (.fst (.snd (.snd (.snd (.snd (.snd tW)))))))))
    else
      .ret (.pair outE (mkH4Expr B0 L (.fst tE) h1E sE (.fst .v0)
        (.fst (.snd (.snd (.snd (.snd tE))))) (.fst (.snd (.snd (.snd (.snd (.snd tE))))))))
  let rawCond : fE B0 (fsRecvIdxMoTy :: Γ') .bool :=
    .caseOpt (fsTransFindE L (.snd (.snd (getBkE (.fst tE) sE)))
      (.pair (.fst (.snd (.snd (.snd (.snd tE))))) (.fst (.snd (.snd (.snd (.snd (.snd tE))))))))
      (.and (.not (.fst (getBkE h1E sE))) (.lt (.fst (.snd (getBkE h1E sE))) (.fst .v0))) (.bool false)
  match laGate with
  | none => accBody
  | some none => .ite rawCond (.ret (.pair .none (setLfWinE h1E))) accBody
  | some (some laF) => .ite (.and (.bool laF) rawCond) (.ret (.pair .none (setLfWinE h1E))) accBody

/-- Unified accept tail + optional lookahead-window `ite` gate (`laGate = none`: direct accept;
`some none`: raw gate; `some (some laF)`: `and laF` gate), parameterized by `(tupV, sIdxV, h1E, h1E')`. -/
private theorem fsRecvAccept_substSrcOK (laGate : Option (Option Bool)) (wrapCaseOpt : Bool)
    {RInv : ℕ → rStD → Prop} (H : RH RInv) {HPrefix1 : PrefT t1 t2 t3}
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty (atomicSig ℓ Pt))}
    (env' : EMap (fsRecvIdxMoTy :: Γ') Δ') (rExpr' : Expr aOps Δ' rStT)
    (hw' : WEnv (fsRecvIdxMoTy :: Γ') env') (hr' : isWireOnly rExpr' = true)
    (tupV : Var (fsRecvIdxMoTy :: Γ') (fsRecvTupTy (hsBookTailTy t1 t2 t3)))
    (sIdxV : Var (fsRecvIdxMoTy :: Γ') .nat)
    (h1E : fE B0 (fsRecvIdxMoTy :: Γ') (hsBookTailTy t1 t2 t3))
    (h1E' : fE B0 (fsRecvOutOptTy :: fsRecvIdxMoTy :: Γ') (hsBookTailTy t1 t2 t3))
    (hh1Auto : isAutoFitsZero h1E = true) (hh1Auto' : isAutoFitsZero h1E' = true)
    (hh1Wk : ∀ x ρM, (cP B0 h1E').eval (.cons x ρM) = (cP B0 h1E).eval ρM) {P' : Env Δ' → Prop}
    (hAux : ∀ ρ, P' ρ → (evalEnvMap env' ρ).get (auxV _) = (idOf .A, idOf .B))
    (hPost : ∀ ρ, P' ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap env' ρ; let tup := ρM.get (mVar tupV); let h1 := (cP B0 h1E).eval ρM
      RInv (u0 + 2) (rExpr'.eval ρ) ∧
      (ρM.get .zero).1 ≤ maxAccCap ∧ (ρM.get .zero).1 < 2 ^ 192 ∧
      (∀ m, (ρM.get .zero).2 = some m → FsRecvMsgOK ℓ n Pt m) ∧
      (∀ r, tup.2.2.2.2.2.2 = some r → FsRecOK ℓ q n Pt r) ∧
      BkOK cntPre Pt tup.1.2.2.2.1 ∧ tup.2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n ∧
      Fits w (ρM.get (mVar sIdxV)) ∧
      ValFitsW w sEnc (mTy (hsBookTailTy t1 t2 t3)) h1 ∧ HPrefix1 (h1.1, h1.2.1, h1.2.2.1) ∧
      BkOK cntPre Pt h1.2.2.2.1) :
    FSOKg stage la sIdx qep' qR B0 (fsRecvIdxMoTy :: Γ') env' rExpr' P'
      (fsRecvAcceptComp (L := L) laGate wrapCaseOpt tupV sIdxV h1E h1E')
      (fun _ yr => RInrP RInv HPrefix1 yr) (2 * (cntPre * 375000000)) := by
  dsimp only [fsRecvAcceptComp]
  let tE : fE B0 (fsRecvIdxMoTy :: Γ') _ := .var tupV
  let tW : fE B0 (fsRecvOutOptTy :: fsRecvIdxMoTy :: Γ') _ := .var (.succ tupV)
  let sE : fE B0 (fsRecvIdxMoTy :: Γ') .nat := .var sIdxV
  let outE := fsRecvOutExpr (.var (.succ sIdxV)) (.var (.succ sIdxV))
    (.snd (.snd (.snd (.snd (.snd (.snd tE))))))
  let accBody : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) (fsRecvIdxMoTy :: Γ')
      (.prod (.opt fsRecvOutOptTy) (hsBookTailTy t1 t2 t3)) :=
    if wrapCaseOpt then
      .caseOpt outE
        (.ret (.pair .none (mkH4Expr B0 L (.fst tE) h1E sE (.fst .v0)
          (.fst (.snd (.snd (.snd (.snd tE))))) (.fst (.snd (.snd (.snd (.snd (.snd tE)))))))))
        (.ret (.pair (.some .v0) (mkH4Expr B0 L (.fst tW) h1E' (.var (.succ sIdxV)) (.fst .v1)
          (.fst (.snd (.snd (.snd (.snd tW))))) (.fst (.snd (.snd (.snd (.snd (.snd tW)))))))))
    else
      .ret (.pair outE (mkH4Expr B0 L (.fst tE) h1E sE (.fst .v0)
        (.fst (.snd (.snd (.snd (.snd tE))))) (.fst (.snd (.snd (.snd (.snd (.snd tE))))))))
  let rawCond : fE B0 (fsRecvIdxMoTy :: Γ') .bool :=
    .caseOpt (fsTransFindE L (.snd (.snd (getBkE (.fst tE) sE)))
      (.pair (.fst (.snd (.snd (.snd (.snd tE))))) (.fst (.snd (.snd (.snd (.snd (.snd tE))))))))
      (.and (.not (.fst (getBkE h1E sE))) (.lt (.fst (.snd (getBkE h1E sE))) (.fst .v0))) (.bool false)
  have hh1No := noOpExpr_of_isAutoFitsZero _ hh1Auto
  have hh1No' := noOpExpr_of_isAutoFitsZero _ hh1Auto'
  have hh1Fit : ∀ ρM, exprFitsW w sEnc (cP B0 h1E) ρM := autoFit B0 _ hh1Auto
  have hh1Fit' : ∀ ρM, exprFitsW w sEnc (cP B0 h1E') ρM := autoFit B0 _ hh1Auto'
  have hOutAuto : isAutoFitsZero outE = true := by simp [outE, tE, cRecMsg, isAutoFitsZero, Expr.v0, Expr.v1]
  have hOutFit : ∀ ρM, exprFitsW w sEnc (cP B0 outE) ρM := autoFit B0 _ hOutAuto
  have hOutPost : ∀ ρ, P' ρ → EnvFitsW w sEnc ρ →
      ∀ v' idx mOut, (cP B0 outE).eval (evalEnvMap env' ρ) = some (some (v', idx, mOut)) →
        idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x) := by
    intro ρ hp hρ v' idx mOut hYr
    obtain ⟨_, hIdxAcc, hIdx192, hMoOK, hRec, _⟩ := hPost ρ hp hρ
    dsimp only [outE, tE, fsRecvOutExpr, cRecMsg, Expr.v0, Expr.v1] at hYr; fs_eval at hYr
    rcases hmo : ((evalEnvMap env' ρ).get .zero).2 with _ | m
    · rw [hmo] at hYr
      cases hrec : ((evalEnvMap env' ρ).get (mVar tupV)).2.2.2.2.2.2 with
      | none => rw [hrec] at hYr; cases hYr
      | some r =>
        rw [hrec] at hYr
        rcases Prod.mk.inj (Option.some.inj (Option.some.inj hYr)) with ⟨rfl, hRest⟩
        rcases Prod.mk.inj hRest with ⟨rfl, rfl⟩
        exact ⟨hIdxAcc, hIdx192, fsRecvMsgOK_of_send (hRec r hrec).1, fun _ h => nomatch h⟩
    · rw [hmo] at hYr
      rcases Prod.mk.inj (Option.some.inj (Option.some.inj hYr)) with ⟨rfl, hRest⟩
      rcases Prod.mk.inj hRest with ⟨rfl, rfl⟩
      exact ⟨hIdxAcc, hIdx192, hMoOK m hmo, fun _ h => nomatch h⟩
  let P₀ : Env (mCtx (fsRecvIdxMoTy :: Γ')) → Prop := fun ρM =>
    ρM.get (auxV _) = (idOf .A, idOf .B) ∧
    FilterBookProps (w := w) (n := n) (cntPre := cntPre) HPrefix1
      (.fst tE) h1E sE (.fst .v0) (.fst (.snd (.snd (.snd (.snd tE)))))
      (.fst (.snd (.snd (.snd (.snd (.snd tE)))))) ρM
  have hBr : ∀ ρ, P' ρ → EnvFitsW w sEnc ρ → P₀ (evalEnvMap env' ρ) := by
    intro ρ hp hρ; obtain ⟨_, _, _, _, _, hBk0, hctL, hsF, hh1Vf, hPr1, hBk1⟩ := hPost ρ hp hρ
    exact ⟨hAux ρ hp, trivial, hh1Fit _, trivial, trivial, trivial, trivial, hh1Vf, hPr1, hBk0, hBk1, hsF, hctL⟩
  have hAcc : FSOKg stage la sIdx qep' qR B0 (fsRecvIdxMoTy :: Γ') env' rExpr' P' accBody
      (fun _ yr => RInrP RInv HPrefix1 yr) (cntPre * 375000000) := by
    have hRet0 : ∀ (oE : fE B0 (fsRecvIdxMoTy :: Γ') (.opt fsRecvOutOptTy))
        (_ : noOpExpr oE = true) (_ : ∀ ρM, P₀ ρM → exprFitsW w sEnc (cP B0 oE) ρM)
        {Pk : Env Δ' → Prop} (_ : ∀ ρ, Pk ρ → P' ρ)
        (_ : ∀ ρ, Pk ρ → EnvFitsW w sEnc ρ → ∀ v' idx mOut,
          (cP B0 oE).eval (evalEnvMap env' ρ) = some (some (v', idx, mOut)) →
            idx ≤ maxAccCap ∧ idx < 2 ^ 192 ∧ FsRecvMsgOK ℓ n Pt mOut ∧ (∀ x, v' ≠ .inl x)),
        FSOKg stage la sIdx qep' qR B0 (fsRecvIdxMoTy :: Γ') env' rExpr' Pk
          (.ret (.pair oE (mkH4Expr B0 L (.fst tE) h1E sE (.fst .v0)
            (.fst (.snd (.snd (.snd (.snd tE))))) (.fst (.snd (.snd (.snd (.snd (.snd tE)))))))))
          (fun _ yr => RInrP RInv HPrefix1 yr) (cntPre * 375000000) := by
      intro oE hoN hoF Pk hPk hPo
      have hH4 := filterSetBk_sessOK (Γ := fsRecvIdxMoTy :: Γ') (P₀ := P₀) (HPrefix1 := HPrefix1) H
        (.fst tE) h1E sE (.fst .v0) (.fst (.snd (.snd (.snd (.snd tE)))))
        (.fst (.snd (.snd (.snd (.snd (.snd tE)))))) rfl hh1No rfl rfl rfl rfl (fun _ h => h.1) (fun _ h => h.2)
      have hFull := (liftReE_pair (sessOK_of_noOp_fs oE hoN hoF) hH4).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
      exact SubstSrcOK.ret_fsPure hw' hr' hFull (fun ρ hp hρ => hBr ρ (hPk ρ hp) hρ)
        fun ρ yr hp hρ ⟨hOutEq, hh4Vf, hPref4, hBk4⟩ =>
          ⟨⟨hh4Vf, hPref4, hBk4, (hPost ρ (hPk ρ hp) hρ).1⟩,
            fun v' idx mOut hYr => hPo ρ hp hρ v' idx mOut (hOutEq.symm.trans hYr)⟩
    cases wrapCaseOpt
    · dsimp only [accBody, Bool.false_eq_true, ↓reduceIte]
      exact hRet0 outE (noOpExpr_of_isAutoFitsZero _ hOutAuto) (fun ρM _ => hOutFit ρM) (fun _ h => h) hOutPost
    · dsimp only [accBody, ↓reduceIte]
      refine (optF hw' outE (noOpExpr_of_isAutoFitsZero _ hOutAuto) (fun _ _ _ => hOutFit _) ?_ ?_).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.max_self _).le
      · exact hRet0 .none rfl (fun _ _ => trivial) (fun _ h => h.1) (fun _ _ _ _ _ _ h => nomatch h)
      · have hH4' := filterSetBk_sessOK (Γ := fsRecvOutOptTy :: fsRecvIdxMoTy :: Γ')
          (P₀ := fun ρM => P₀ (envTl ρM)) (HPrefix1 := HPrefix1) H
          (.fst tW) h1E' (.var (.succ sIdxV)) (.fst .v1) (.fst (.snd (.snd (.snd (.snd tW)))))
          (.fst (.snd (.snd (.snd (.snd (.snd tW)))))) rfl hh1No' rfl rfl rfl rfl
          (fun ρM h => by rcases ρM with _ | ⟨_, _⟩; exact h.1)
          (fun ρM h => by
            rcases ρM with _ | ⟨x, ρM'⟩; obtain ⟨_, _, _, _, _, _, hh1Vf, hPr1, hBk0, hBk1, hsF, hctL⟩ := h.2
            refine ⟨trivial, hh1Fit' _, trivial, trivial, trivial, trivial, ?_, ?_, hBk0, ?_, hsF, hctL⟩ <;>
              rwa [hh1Wk])
        have hFull' := (liftReE_pair
          (sessOK_of_noOp_fs (idOf := idOf) (B0 := B0) (Γ := fsRecvOutOptTy :: fsRecvIdxMoTy :: Γ') (.some .v0)
            (by simp [noOpExpr, Expr.v0])
            (fun _ _ => by dsimp only [compilePureAuxExpr, exprFitsW, Expr.v0])) hH4').conseq
          (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
        exact SubstSrcOK.ret_fsPure (wL1 hw') (isWireOnly_wk1 hr') hFull'
          (by rintro (_ | ⟨x, ρ⟩) ⟨hp, _⟩ hρ'; erw [evalEnvMap_liftEnv1]; exact hBr ρ hp hρ'.2)
          (by rintro (_ | ⟨x, ρ⟩) yr ⟨hp, hOut⟩ hρ' ⟨hOutEq, hh4Vf, hPref4, hBk4⟩
              fs_env; erw [exprWk1_eval]
              refine ⟨⟨hh4Vf, hPref4, hBk4, (hPost ρ hp hρ'.2).1⟩, fun v' idx mOut hYr => ?_⟩
              have hYr' := hOutEq.symm.trans hYr; erw [evalEnvMap_liftEnv1] at hYr'
              dsimp only [Expr.v0] at hYr'; fs_eval at hYr'
              exact hOutPost ρ hp hρ'.2 v' idx mOut (hOut.trans hYr'))
  cases laGate with
  | none => exact SubstSrcOK.le_work (by omega) hAcc
  | some laOpt =>
    have hNoneAuto : isAutoFitsZero (.and (.not (.fst (getBkE h1E sE)))
        (.lt (.fst (.snd (getBkE h1E sE))) (.fst .v0))) = true := by
      simp [sE, isAutoFitsZero, Expr.v0, hh1Auto]
    have hRetAuto : isAutoFitsZero (.pair (.none (t := fsRecvOutOptTy)) (setLfWinE h1E)) = true := by
      simp [isAutoFitsZero, hh1Auto]
    let Pg : Env (mCtx (fsRecvIdxMoTy :: Γ')) → Prop := fun ρM =>
      ρM.get (auxV _) = (idOf .A, idOf .B) ∧ BkOK cntPre Pt (ρM.get (mVar tupV)).1.2.2.2.1 ∧
      (ρM.get (mVar tupV)).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
    have hRaw := matchedOrFalse_sessOK (P₀ := Pg) H (.fst tE) sE
      (.fst (.snd (.snd (.snd (.snd tE))))) (.fst (.snd (.snd (.snd (.snd (.snd tE))))))
      (.and (.not (.fst (getBkE h1E sE))) (.lt (.fst (.snd (getBkE h1E sE))) (.fst .v0)))
      rfl rfl rfl rfl (noOpExpr_of_isAutoFitsZero _ hNoneAuto) (fun _ h => h.1)
      fun ρM h => ⟨trivial, trivial, trivial, trivial, h.2.1, h.2.2, autoFit B0 _ hNoneAuto ρM⟩
    let condE : fE B0 (fsRecvIdxMoTy :: Γ') .bool :=
      match laOpt with | some laF => .and (.bool laF) rawCond | none => rawCond
    have hCond : SessOK w sEnc Ans Wd Pg (lRE0 (cP B0 condE)) (fun _ _ => True) (cntPre * 375000000) := by
      cases laOpt with
      | none => exact hRaw
      | some laF =>
        exact (liftReE_and (liftReE_bool Pg laF) hRaw).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
          (Nat.zero_add _).le
    have hIte := SubstSrcOK.ite_fsPure hw' hCond
      (fun ρ hp hρ => let ⟨_, _, _, _, _, hBk0, hctLen, _⟩ := hPost ρ hp hρ; ⟨hAux ρ hp, hBk0, hctLen⟩)
      (retF hw' hr' _ (noOpExpr_of_isAutoFitsZero _ hRetAuto) (fun _ _ _ => autoFit B0 _ hRetAuto _)
        (fun ρ ⟨hp, _⟩ hρ => by
          obtain ⟨hR2, _, _, _, _, _, _, _, hh1Vf, hPr1, hBk1⟩ := hPost ρ hp hρ
          dsimp only [FsRecvInrPost, setLfWinE, compilePureAuxExpr, Expr.eval]
          exact ⟨hsSetLfWin_stepInv HPrefix1 RInv
            ⟨hh1Vf, hPr1, fsBookStrongTblOK_mono H.hCnt hBk1, hR2⟩, fun _ _ _ h => nomatch h⟩))
      (hAcc.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    cases laOpt <;> exact SubstSrcOK.le_work (by omega) hIte

private theorem fsRecvBindCaseSum_substSrcOK {BInr : ℕ} {RInv : ℕ → rStD → Prop} (H : RH RInv)
    {HPrefix1 : PrefT t1 t2 t3} (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (hsBookTailTy t1 t2 t3)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (tE : fE B0 Γ .nat) (vE : fE B0 Γ (.sum (.base .rs) .nat))
    (hdrE : fE B0 Γ ckaHdrT) (ctE : fE B0 Γ (.base .ct)) (recE : fE B0 Γ (.opt cRecTy))
    (cInr : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) (.nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
      (.prod (.opt fsRecvOutOptTy) (hsBookTailTy t1 t2 t3)))
    {P : Env Δ → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      RPre RInv HPrefix1 envMap rExpr hE ctxE pE tE vE hdrE ctE recE ρ)
    (hInrArm : ∀ ρ₀, P ρ₀ → EnvFitsW w sEnc ρ₀ →
      let ρM₀ := evalEnvMap envMap ρ₀
      let tup0 : (mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))).denote :=
        ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 tE).eval ρM₀, (cP B0 vE).eval ρM₀,
         (cP B0 hdrE).eval ρM₀, (cP B0 ctE).eval ρM₀, (cP B0 recE).eval ρM₀)
      FSOKg stage la sIdx qep' qR B0 (.nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
        (lE1 .nat (lEF (fsRecvTupTy (hsBookTailTy t1 t2 t3)) envMap))
        (exprWk1 (.snd (.var .zero)))
        (fun ρ2 : Env (mTy .nat :: .prod (mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))) rStT :: Δ) =>
          (envTl (envTl ρ2) = ρ₀ ∧ (envHd (envTl ρ2)).1 = tup0 ∧ (envHd (envTl ρ2)).2 = rExpr.eval ρ₀) ∧
          (cP B0 (.fst (.snd (.snd (.snd .v0))) :
            fE B0 (fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ) (.sum (.base .rs) .nat))).eval
            (evalEnvMap (lEF (fsRecvTupTy (hsBookTailTy t1 t2 t3)) envMap) (envTl ρ2)) = .inr (envHd ρ2))
        cInr (fun _ yr => RInrP RInv HPrefix1 yr) BInr) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.bind (.ret (.pair hE (.pair ctxE (.pair tE (.pair vE (.pair hdrE (.pair ctE recE)))))))
        (.caseSum (.fst (.snd (.snd (.snd .v0))))
          (.caseOpt (.op (O := fOps B0) (CKAOp.fsReceive B0)
              (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))
            (.ret (.pair (.some .none) (.fst .v1)))
            (.ret (.pair (.some (.some (.pair (.inl (u := .nat) (.fst .v0)) (.snd .v0)))) (.fst .v2))))
          cInr))
      (RPost RInv HPrefix1 envMap vE)
      (max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) BInr) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, fctx, _, ft, fv, fhdr, fct, frec, hInv0, _, hvInl, hctLen, hct60, _, _⟩ := hPre ρ₀ hp₀ hρ₀
  refine SubstSrcOK.le_work (B := 0 + max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n)) BInr) (by omega) ?_
  refine bindF (Qa := fun _ tup => tup.1 = ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀,
      (cP B0 tE).eval ρM₀, (cP B0 vE).eval ρM₀, (cP B0 hdrE).eval ρM₀, (cP B0 ctE).eval ρM₀,
      (cP B0 recE).eval ρM₀) ∧ tup.2 = rExpr.eval ρ₀)
    (retF hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, htNo, hvNo, hhdrNo, hctNo, hrecNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, ft, fv, fhdr, fct, frec⟩)
      (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩)) ?_
  refine sumF (wLF hwEnv) (.fst (.snd (.snd (.snd .v0)))) rfl (fun _ _ _ => trivial) ?_ ?_
  · refine (fsRecvInl_substSrcOK (HPrefix1 := HPrefix1)
      (Γ := .base .rs :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ) H
      (liftEnv1 (liftEnvFst envMap)) (exprWk1 (.snd (.var .zero))) .v0
      (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
      (.fst .v1) (.fst .v2) (wL1 (wLF hwEnv)) rfl rfl rfl rfl rfl rfl
      (fun _ _ _ => by dsimp only [Expr.v2, compilePureAuxExpr, exprFitsW]) (fun _ _ => rfl)
      (by rintro (_ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨hEq, _⟩, _⟩
          fs_env; subst ρ; fs_unlift; exact hAux ρ₀ hp₀)
      (by rintro (_ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨hEq, htupEq, hrEq⟩, hInl⟩ _
          fs_env; subst ρ; subst r0
          fs_unlift at hInl; fs_unlift; dsimp only [Expr.v0, Expr.v1] at hInl ⊢
          fs_eval at hInl; fs_eval; rw [htupEq] at hInl ⊢; obtain ⟨hr1, hr2⟩ := hvInl rs hInl
          exact ⟨trivial, trivial, trivial, trivial, hr1, hr2, hctLen, hct60, hInv0⟩)).conseq
      (fun _ h => h)
      (by rintro (_ | ⟨rs, _ | ⟨⟨tup, r0⟩, ρ⟩⟩) yr ⟨⟨hEq, htupEq, _⟩, hInl⟩ ⟨hInv2, hOut⟩
          fs_env; subst ρ; fs_unlift at hInl; fs_unlift at hOut
          dsimp only [Expr.v0] at hInl hOut; fs_eval at hInl; fs_eval at hOut
          rw [congrArg (fun x => x.2.2.2.1) htupEq] at hInl
          refine ⟨hInv2, fun v' idx mOut hSome => ?_⟩
          obtain ⟨c1, c2, c3, c4, c5⟩ := hOut v' idx mOut hSome
          exact ⟨c1, c2, c3, c4, by dsimp only [ρM₀] at hInl; rw [hInl]; rcases v' with _ | _ <;> exact c5⟩)
      le_rfl
  · exact (hInrArm ρ₀ hp₀ hρ₀).conseq (fun _ h => h)
      (fun _ _ _ ⟨hInv2, hOut⟩ => ⟨hInv2, fun v' idx mOut hSome => by
        obtain ⟨c1, c2, c3, hNotInl⟩ := hOut v' idx mOut hSome
        exact ⟨c1, c2, c3, fun x hx => (hNotInl x hx).elim,
          by rcases v' with x | _; exact (hNotInl x rfl).elim; exact Nat.zero_le _⟩⟩) le_rfl

/-- Unified lazy-`.cs` ok-gate + `.ij`/`.dl` query + accept pipeline shared by
`fsMultiDFBucketPaperFsRecvC` (`some (some laAux), false`) and `fsMultiFsRecvC` `laAux = false` (`none, true`). -/
private theorem fsRecvOkAccept_substSrcOK (laGate : Option (Option Bool)) (wrapCaseOpt : Bool)
    {RInv : ℕ → rStD → Prop} (H : RH RInv) {HPrefix1 : PrefT t1 t2 t3}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (hsBookTailTy t1 t2 t3)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (tE : fE B0 Γ .nat) (vE : fE B0 Γ (.sum (.base .rs) .nat))
    (hdrE : fE B0 Γ ckaHdrT) (ctE : fE B0 Γ (.base .ct)) (recE : fE B0 Γ (.opt cRecTy))
    {P : Env Δ → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true) (hhdrNo : noOpExpr hdrE = true)
    (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      RPre RInv HPrefix1 envMap rExpr hE ctxE pE tE vE hdrE ctE recE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.bind (.ret (.pair hE (.pair ctxE (.pair tE (.pair vE (.pair hdrE (.pair ctE recE)))))))
        (.caseSum (.fst (.snd (.snd (.snd .v0))))
          (.caseOpt (.op (O := fOps B0) (CKAOp.fsReceive B0)
              (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))))))
            (.ret (.pair (.some .none) (.fst .v1)))
            (.ret (.pair (.some (.some (.pair (.inl (u := .nat) (.fst .v0)) (.snd .v0)))) (.fst .v2))))
          (.bind (.caseOpt (fsTransFindE L (.snd (.snd (getBkE (.fst .v1) .v0)))
                (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
              (.ite (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1)))))
                  (.not (.fst (getBkE (.fst .v1) .v0))))
                (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit)) (.caseOpt .v0
                    (.ret (.pair (.bool false) (.fst .v2)))
                    (.ret (.pair (.bool true)
                      (setBkE (.fst .v3) .v2 (.pair (.bool true) (.snd (getBkE (.fst .v3) .v2))))))))
                (.ret (.pair (.bool true) (.fst .v1))))
              (.ret (.pair (.bool true) (.fst .v2))))
            (.ite (.not (.fst .v0)) (.ret (.pair .none (.snd .v0)))
              (.bind (.caseOpt (fsTransFindE L (.snd (.snd (getBkE (.fst .v2) .v1)))
                    (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))))
                  (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.ij (.pair .v1
                    (.pair (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))))
                  (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.dl (.pair .v2
                    (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))))))
                (.caseOpt .v0 (.ret (.pair .none (.snd .v1)))
                  (.caseSum .v0 (.ret (.pair (.some .none) (.snd .v3)))
                    (fsRecvAcceptComp (L := L) laGate wrapCaseOpt
                      (.succ (.succ (.succ (.succ (.succ .zero)))))
                      (.succ (.succ (.succ (.succ .zero)))) (.snd .v3) (.snd .v4)))))))))
      (RPost RInv HPrefix1 envMap vE)
      (max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij))) := by
  have hΔ : Fits w (2 + Δcka) := fits_mono (by omega) H.hEpDelta
  refine SubstSrcOK.le_work (B := max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
      ((cntPre * 375000000 + max (max (qB .cs + max 0 0) 0) 0) +
        max 0 ((cntPre * 375000000 + max (qB .dl) (qB .ij)) +
          max 0 (max 0 (2 * (cntPre * 375000000))))))
    (by simp only [Nat.max_zero, Nat.zero_max, Nat.add_zero]
        apply max_le_max le_rfl; generalize max (qB .dl) (qB .ij) = qdlij; omega) ?_
  refine fsRecvBindCaseSum_substSrcOK H envMap rExpr hE ctxE pE tE vE hdrE ctE recE _
    hwEnv hrWire hhNo hctxNo htNo hvNo hhdrNo hctNo hrecNo hAux hPre fun ρ₀ hp₀ hρ₀ => ?_
  obtain ⟨_, _, _, _, fv, _, _, _, hInv0, hGs0, _, hctLen, _, hLR, hRec⟩ := hPre ρ₀ hp₀ hρ₀
  let ρM₀ := evalEnvMap envMap ρ₀
  let tup0 : (mTy (fsRecvTupTy (hsBookTailTy t1 t2 t3))).denote :=
    ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀, (cP B0 tE).eval ρM₀, (cP B0 vE).eval ρM₀,
     (cP B0 hdrE).eval ρM₀, (cP B0 ctE).eval ρM₀, (cP B0 recE).eval ρM₀)
  have hvVf := exprFitsW_val w sEnc _ _ (envFitsW_evalEnvMap_wire w sEnc envMap hwEnv hρ₀) fv
  let env2 := lE1 .nat (lEF (fsRecvTupTy (hsBookTailTy t1 t2 t3)) envMap)
  have hw2 : WEnvOf env2 := wL1 (wLF hwEnv)
  have hMatchGate := matched_sessOK (Γ := .nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
    (P₀ := fun ρM => ρM.get (auxV _) = (idOf .A, idOf .B) ∧
      BkOK cntPre Pt (ρM.get (.succ .zero)).1.2.2.2.1 ∧
      (ρM.get (.succ .zero)).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n) H
    (.fst .v1) .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
    (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
    rfl rfl rfl rfl (fun _ h => h.1) (fun _ h => ⟨trivial, trivial, trivial, trivial, h.2.1, h.2.2⟩)
  refine bindF (Qa := fun _ okh => HkInv HPrefix1 RInv cntPre (u0 + 1) okh.1.2 okh.2) ?_ ?_
  · refine SubstSrcOK.caseOpt_fsPure hw2 hMatchGate
      (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨hEq, htupEq, _⟩, _⟩ _
          fs_env; subst ρ; subst tup; fs_unlift; exact ⟨hAux ρ₀ hp₀, hInv0.2.2.1, hctLen⟩) ?_ ?_
    · refine iteF hw2 _ rfl
        (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩ _
            fs_env; subst ρ; subst tup; fs_unlift
            exact ⟨exprFitsW_healedByE (O := aOps) trivial trivial
                fun x hx => ⟨hΔ, fits_mono (Nat.add_le_add_right (hGs0.tL_le x hx) (2 + Δcka)) H.hEpDelta⟩,
              autoFit B0 _ rfl _⟩) ?_ ?_
      · refine (lazyCsQueryMark_substSrcOK (Γ := fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
          (QVal := fun _ _ => True) H.hc H.hsIdxFit le_rfl le_rfl (by have := H.hu2; omega) H.hRMono env2
          (exprWk1 (.snd (.var .zero))) hw2 rfl (.bool false) (.fst .v2) (.bool true) (.fst .v3) .v2
          (.snd (getBkE (.fst .v3) .v2)) rfl rfl (fun _ => True) (fun _ _ _ => trivial)
          (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨⟨⟨hEq, htupEq, hrEq⟩, hInr⟩, _⟩, _⟩ _
              fs_env; subst ρ; subst tup; subst r0
              rw [evalEnvMap_liftEnvFst] at hInr; dsimp only [Expr.v0] at hInr; fs_eval at hInr
              have hs0F : Fits w sIdx' := by have hv := hvVf; rw [hInr] at hv; exact hv
              dsimp only [env2]; fs_unlift; refine ⟨hs0F, tup0.1, hInv0, ?_, ?_⟩
              · intro _; dsimp only [Expr.v2]; fs_eval; exact ⟨rfl, trivial⟩
              · intro _ _; dsimp only [getBkE, Expr.v0, Expr.v2, Expr.v3]; fs_eval
                refine ⟨rfl, rfl, ?_, trivial⟩; cases tup0.1.2.2.2.1 sIdx' <;> rfl)).conseq
          (fun _ h => h) (fun _ _ _ h => h.1) le_rfl
      · exact retF hw2 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩, _⟩ _
              fs_env; subst ρ; subst tup; subst r0; fs_unlift; dsimp only [Expr.v1]; fs_eval
              exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1,
                H.hRMono (by omega) (by have := H.hu2; omega) hInv0.2.2.2⟩)
    · exact retF (wL1 hw2) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (by fs_prep; rintro (_ | ⟨mEnt, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩) ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _
            fs_env; subst ρ; subst tup; subst r0; fs_unlift; dsimp only [Expr.v2]; fs_eval
            exact ⟨hInv0.1, hInv0.2.1, hInv0.2.2.1,
              H.hRMono (by omega) (by have := H.hu2; omega) hInv0.2.2.2⟩)
  · let env3 := lEF (.prod .bool (hsBookTailTy t1 t2 t3)) env2
    have hw3 : WEnvOf env3 := wLF hw2
    refine iteF hw3 (.not (.fst .v0)) rfl (fun _ _ _ => trivial) ?_ ?_
    · exact retF hw3 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (by rintro (_ | ⟨⟨okh1, r1⟩, _⟩) ⟨⟨_, hInv1⟩, _⟩ _; fs_dunlift
            exact ⟨fsHookStepInv_hr12 H.hCnt (Nat.add_le_add_left (by decide : 1 ≤ 2) u0)
              H.hu2 H.hRMono _ _ hInv1, fun _ _ _ h => nomatch h⟩)
    · exact fsRecvQueryUnpack_substSrcOK
        (Γ := .prod .bool (hsBookTailTy t1 t2 t3) :: .nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
        (u1 := u0 + 1) H le_rfl env3 (.snd (.var .zero)) hw3 rfl (.succ (.succ .zero)) (.succ .zero)
        (.snd .v1) (.snd .v3) _ rfl rfl
        (by rintro (_ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩) ⟨⟨⟨⟨hEq, _⟩, _⟩, _⟩, _⟩
            fs_env; subst ρ; dsimp only [env3, env2]; fs_unlift; exact hAux ρ₀ hp₀)
        (by rintro (_ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩) ⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, hInv1⟩, _⟩ hρ3
            fs_env; subst ρ; subst tup; dsimp only [env3, env2]; fs_unlift
            exact ⟨hρ3.2.1, hInv0.2.2.1, hctLen, hLR, hInv1.2.2.2, okh1.2, hInv1.1, hInv1.2.1,
              hInv1.2.2.1, fun _ => ⟨trivial, rfl⟩, fun _ _ _ => ⟨trivial, rfl⟩⟩)
        fun ρ3₀ hp3₀ _ => fsRecvAccept_substSrcOK laGate wrapCaseOpt H
          (Γ' := fsRecvSumTy :: fsRecvQResTy :: .prod .bool (hsBookTailTy t1 t2 t3) ::
            .nat :: fsRecvTupTy (hsBookTailTy t1 t2 t3) :: Γ)
          (lE1 fsRecvIdxMoTy (lE1 fsRecvSumTy (lEF fsRecvQResTy env3)))
          (exprWk1 (exprWk1 (.snd (.var .zero)))) (wL1 (wL1 (wLF hw3))) rfl
          (.succ (.succ (.succ (.succ (.succ .zero))))) (.succ (.succ (.succ (.succ .zero))))
          (.snd .v3) (.snd .v4) rfl rfl (fun _ _ => rfl)
          (by rintro (_ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, ρ3⟩⟩⟩) ⟨hEq3, _⟩
              fs_env; rw [← hEq3] at hp3₀; rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              obtain ⟨⟨⟨⟨hEq, _, _⟩, _⟩, _⟩, _⟩ := hp3₀; fs_env; subst ρ
              dsimp only [env3, env2]; fs_unlift; exact hAux ρ₀ hp₀)
          (by rintro (_ | ⟨⟨msgIdx, mo'⟩, _ | ⟨resSum, _ | ⟨⟨qres1, r2⟩, ρ3⟩⟩⟩) ⟨hEq3, hR2, hAcc, h192, hMo⟩ hρ6
              fs_env; rw [← hEq3] at hp3₀; rcases ρ3 with _ | ⟨⟨okh1, r1⟩, _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩
              obtain ⟨⟨⟨⟨hEq, htupEq, _⟩, _⟩, hInv1⟩, _⟩ := hp3₀; fs_env; subst ρ; subst tup
              dsimp only [env3, env2]; fs_unlift; fs_eval
              exact ⟨hR2, hAcc, h192, hMo, hRec, hInv0.2.2.1, hctLen, hρ6.2.2.2.2.1,
                hInv1.1, hInv1.2.1, hInv1.2.2.1⟩)

end RecvCore

/-- **`SubstSrcOK` for `fsMultiDFBucketPaperFsRecvC L B0 laAux Δcka`** (`#59`, `mbHsTyAt`). -/
theorem fsMultiDFBucketPaperFsRecvC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {pqB addrB : ℕ} {RInv : ℕ → rStD → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka))) (hBAcc : B0 ≤ maxAccCap)
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    (hu2 : u0 + 2 ≤ uMax) (hRMono : RMonoT RInv uMax)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (mbHsTyAt ℓ Pt)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (tE : fE B0 Γ .nat) (vE : fE B0 Γ (.sum (.base .rs) .nat))
    (hdrE : fE B0 Γ ckaHdrT) (ctE : fE B0 Γ (.base .ct)) (recE : fE B0 Γ (.opt cRecTy))
    {P : Env Δ → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (_hpNo : noOpExpr pE = true) (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true)
    (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      FsRecvPre (w := w) (n := n) (q := q) (epCap := epCap) (idxCap := idxCap)
        (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre) (scPre := scPre) (skPre := skPre)
        (cntPre := cntPre) (u0 := u0) (RInv := RInv) HPrefix1 envMap rExpr
        hE ctxE pE tE vE hdrE ctE recE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiDFBucketPaperFsRecvC L B0 laAux Δcka hE ctxE pE tE vE hdrE ctE recE)
      (FsRecvPost (w := w) (n := n) (maxAccCap := maxAccCap) (cntPost := cntPost)
        (u2 := u0 + 2) (RInv := RInv) HPrefix1 envMap vE)
      (max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij))) := by
  dsimp only [fsMultiDFBucketPaperFsRecvC, fsMultiDFBucketHsGetBookAt, fsMultiDFBucketHsSetBookAt,
    fsMultiDFBucketHsSetLfWin, fsMultiDFBucketHsMk, fsMultiDFBucketHsCache,
    fsMultiDFBucketHsTableTbl, fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook,
    fsMultiDFBucketHsLfWin]
  exact fsRecvOkAccept_substSrcOK (some (some laAux)) false
    ⟨hc, hAns, hOps, hw64, hℓ, hL, hsIdxFit, hEpDelta, hBAcc, huAcc, hCapAcc, hAcc192,
      hCntLtL, hCnt, hu2, hRMono⟩
    envMap rExpr hE ctxE pE tE vE hdrE ctE recE
    hwEnv hrWire hhNo hctxNo htNo hvNo hhdrNo hctNo hrecNo hAux hPre

/-- **`SubstSrcOK` for `fsMultiFsRecvC L B0 laAux Δcka`** (`#56`, `mHsTyAt`, both `laAux`). -/
theorem fsMultiFsRecvC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool}
    {sIdx qep' qR B0 L Δcka epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {pqB addrB : ℕ} {RInv : ℕ → rStD → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hOps : fsRCerts B0 pqB addrB n) (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hL : Fits w L)
    (hsIdxFit : Fits w sIdx) (hEpDelta : Fits w (epCap + (2 + Δcka))) (hBAcc : B0 ≤ maxAccCap)
    (huAcc : uMax * (maxForwardJumps + 1) ≤ maxAccCap) (hCapAcc : fsCapNat ≤ maxAccCap)
    (hAcc192 : maxAccCap < 2 ^ 192) (hCntLtL : cntPre < L) (hCnt : cntPre ≤ cntPost)
    (hu2 : u0 + 2 ≤ uMax) (hRMono : RMonoT RInv uMax)
    {HPrefix1 : _ → Prop} {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (mHsTyAt ℓ Pt)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (tE : fE B0 Γ .nat) (vE : fE B0 Γ (.sum (.base .rs) .nat))
    (hdrE : fE B0 Γ ckaHdrT) (ctE : fE B0 Γ (.base .ct)) (recE : fE B0 Γ (.opt cRecTy))
    {P : Env Δ → Prop} (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (_hpNo : noOpExpr pE = true) (htNo : noOpExpr tE = true) (hvNo : noOpExpr vE = true)
    (hhdrNo : noOpExpr hdrE = true) (hctNo : noOpExpr ctE = true) (hrecNo : noOpExpr recE = true)
    (hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      FsRecvPre (w := w) (n := n) (q := q) (epCap := epCap) (idxCap := idxCap)
        (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre) (scPre := scPre) (skPre := skPre)
        (cntPre := cntPre) (u0 := u0) (RInv := RInv) HPrefix1 envMap rExpr
        hE ctxE pE tE vE hdrE ctE recE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiFsRecvC L B0 laAux Δcka hE ctxE pE tE vE hdrE ctE recE)
      (FsRecvPost (w := w) (n := n) (maxAccCap := maxAccCap) (cntPost := cntPost)
        (u2 := u0 + 2) (RInv := RInv) HPrefix1 envMap vE)
      (max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        (4 * (cntPre * 375000000) + qB .cs + max (qB .dl) (qB .ij))) := by
  have H : RecvHyp n q uMax stage la sIdx qep' qR B0 L Δcka epCap maxAccCap cntPre cntPost u0
      pqB addrB RInv qB :=
    ⟨hc, hAns, hOps, hw64, hℓ, hL, hsIdxFit, hEpDelta, hBAcc, huAcc, hCapAcc, hAcc192,
      hCntLtL, hCnt, hu2, hRMono⟩
  cases laAux
  · dsimp only [fsMultiFsRecvC, Bool.false_eq_true, ↓reduceIte, fsMultiHsGetBookAt,
      fsMultiHsSetBookAt, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions,
      fsMultiHsBook, fsMultiHsLfWin]
    exact fsRecvOkAccept_substSrcOK none true H envMap rExpr hE ctxE pE tE vE hdrE ctE recE
      hwEnv hrWire hhNo hctxNo htNo hvNo hhdrNo hctNo hrecNo hAux hPre
  · dsimp only [fsMultiFsRecvC, ↓reduceIte, fsMultiHsGetBookAt, fsMultiHsSetBookAt,
      fsMultiHsSetLfWin, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions,
      fsMultiHsBook, fsMultiHsLfWin]
    refine SubstSrcOK.le_work (B := max (shiftedBfsRecvOpCap ℓ w (fsRecvByteCap ℓ n))
        (cntPre * 375000000 + max 0 ((cntPre * 375000000 + max (qB .dl) (qB .ij)) +
          max 0 (max 0 (2 * (cntPre * 375000000))))))
      (by simp only [Nat.zero_max]; apply max_le_max le_rfl
          generalize max (qB .dl) (qB .ij) = qdlij; omega) ?_
    refine fsRecvBindCaseSum_substSrcOK H envMap rExpr hE ctxE pE tE vE hdrE ctE recE _
      hwEnv hrWire hhNo hctxNo htNo hvNo hhdrNo hctNo hrecNo hAux hPre fun ρ₀ hp₀ hρ₀ => ?_
    obtain ⟨_, _, _, _, _, _, _, _, hInv0, hGs0, _, hctLen, _, hLR, hRec⟩ := hPre ρ₀ hp₀ hρ₀
    let env2 := lE1 .nat (lEF (fsRecvTupTy (mHsTyAt ℓ Pt)) envMap)
    have hw2 : WEnvOf env2 := wL1 (wLF hwEnv)
    have hΔ : Fits w (2 + Δcka) := fits_mono (by omega) hEpDelta
    let P₀2 : Env (mCtx (.nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)) → Prop := fun ρM =>
      ρM.get (auxV _) = (idOf .A, idOf .B) ∧ BkOK cntPre Pt (ρM.get (.succ .zero)).1.2.2.2.1 ∧
      GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre)
        (FsRecOK ℓ q n Pt) (ρM.get (.succ .zero)).2.1 ∧
      (ρM.get (.succ .zero)).2.2.2.2.2.1.2.1.1.length ≤ fsRecvByteCap ℓ n
    have hBlocked := matchedOrFalse_sessOK (P₀ := P₀2) H (.fst .v1) .v0
      (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
      (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + Δcka) (.fst (.snd (.snd .v1)))))
        (.not (.fst (getBkE (.fst .v1) .v0))))
      rfl rfl rfl rfl (by simp [healedByE, cGsTL, CryptoGames.SM.leN, noOpExpr, Expr.v0, Expr.v1])
      (fun _ h => h.1) fun ρM h => ⟨trivial, trivial, trivial, trivial, h.2.1, h.2.2.2, by
        dsimp only [compilePureAuxExpr, exprFitsW]
        exact ⟨exprFitsW_healedByE (O := aOps) trivial trivial fun x hx =>
            ⟨hΔ, fits_mono (Nat.add_le_add_right (h.2.2.1.tL_le x hx) (2 + Δcka)) hEpDelta⟩,
          autoFit B0 (.not (.fst (getBkE (.fst .v1) .v0))) rfl ρM⟩⟩
    refine SubstSrcOK.ite_fsPure hw2 hBlocked
      (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨hEq, htupEq, _⟩, _⟩ _
          fs_env; subst ρ; subst tup; fs_unlift; exact ⟨hAux ρ₀ hp₀, hInv0.2.2.1, hGs0, hctLen⟩) ?_ ?_
    · exact retF hw2 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ _
            fs_env; subst ρ; subst r0
            fs_unlift; dsimp only [Expr.v1]; fs_eval; rw [congrArg Prod.fst htupEq]
            exact ⟨fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _ hInv0,
              fun _ _ _ h => nomatch h⟩)
    · refine fsRecvQueryUnpack_substSrcOK (Γ := .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
        (u1 := u0) H (by omega) env2 (exprWk1 (.snd (.var .zero))) hw2 rfl
        (.succ .zero) .zero (.fst .v2) (.fst .v4) _ rfl rfl
        (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨⟨hEq, _⟩, _⟩, _⟩
            fs_env; subst ρ; fs_unlift; exact hAux ρ₀ hp₀)
        (by rintro (_ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨⟨hEq, htupEq, hrEq⟩, _⟩, _⟩ hρ2
            fs_env; subst ρ; subst r0; subst tup; fs_unlift
            exact ⟨hρ2.1, hInv0.2.2.1, hctLen, hLR, hInv0.2.2.2, ((cP B0 hE).eval (evalEnvMap envMap ρ₀)),
              hInv0.1, hInv0.2.1, hInv0.2.2.1, fun _ => ⟨trivial, rfl⟩, fun _ _ _ => ⟨trivial, rfl⟩⟩)
        fun ρ2₀ hp2₀ _ => fsRecvAccept_substSrcOK (some none) true H
          (Γ' := fsRecvSumTy :: fsRecvQResTy :: .nat :: fsRecvTupTy (mHsTyAt ℓ Pt) :: Γ)
          (lE1 fsRecvIdxMoTy (lE1 fsRecvSumTy (lEF fsRecvQResTy env2)))
          (exprWk1 (exprWk1 (.snd (.var .zero)))) (wL1 (wL1 (wLF hw2))) rfl
          (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ .zero)))
          (.fst .v4) (.fst .v5) rfl rfl (fun _ _ => rfl)
          (by rintro (_ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, ρ2⟩⟩⟩) ⟨hEq2, _⟩
              fs_env; rw [← hEq2] at hp2₀; rcases ρ2 with _ | ⟨_, _ | ⟨_, ρ⟩⟩
              obtain ⟨⟨⟨hEq, _, _⟩, _⟩, _⟩ := hp2₀; fs_env; subst ρ
              dsimp only [env2]; fs_unlift; exact hAux ρ₀ hp₀)
          (by rintro (_ | ⟨⟨msgIdx, mo'⟩, _ | ⟨_, _ | ⟨⟨_, r2⟩, ρ2⟩⟩⟩) ⟨hEq2, hR2, hAcc, h192, hMo⟩ hρ5
              fs_env; rw [← hEq2] at hp2₀; rcases ρ2 with _ | ⟨sIdx', _ | ⟨⟨tup, r0⟩, ρ⟩⟩
              obtain ⟨⟨⟨hEq, htupEq, _⟩, _⟩, _⟩ := hp2₀; fs_env; subst ρ; subst tup
              dsimp only [env2]; fs_unlift; fs_eval
              exact ⟨hR2, hAcc, h192, hMo, hRec, hInv0.2.2.1, hctLen, hρ5.2.2.2.1,
                hInv0.1, hInv0.2.1, hInv0.2.2.1⟩)

/-! ## §5. Polymorphic `reveal` Hook Certificates & `dummyFig8SmDFRed_dfPkgFs` -/

abbrev FsRevealPre {n q B0 epCap idxCap maxAccCap used tcPre scPre skPre cntPre u0 : ℕ}
    {RInv : ℕ → rStD → Prop} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} (HPrefix0 : PrefT t1 t2 t3)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (hsBookTailTy t1 t2 t3)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (vpE : fE B0 Γ (mVpTyAt ℓ Pt)) (ρ : Env Δ) : Prop :=
  let MP := fsPB B0; let ρM := evalEnvMap envMap ρ
  exprFitsW w sEnc (compilePureAuxExpr MP hE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP ctxE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP pE) ρM ∧
  exprFitsW w sEnc (compilePureAuxExpr MP vpE) ρM ∧
  HkInv HPrefix0 RInv cntPre u0 ((compilePureAuxExpr MP hE).eval ρM) (rExpr.eval ρ) ∧
  GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used
    (FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre) (FsRecOK ℓ q n Pt)
    ((compilePureAuxExpr MP ctxE).eval ρM) ∧
  FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((compilePureAuxExpr MP vpE).eval ρM)

abbrev FsRevealPost {n q cntPost u2 : ℕ}
    {RInv : ℕ → rStD → Prop} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)} (HPrefix1 : PrefT t1 t2 t3)
    (yr : (Ty.prod (mTy (.prod (.opt ckaPsT) (hsBookTailTy t1 t2 t3))) rStT).denote) : Prop :=
  HkInv HPrefix1 RInv cntPost u2 yr.1.2 yr.2 ∧
  Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr yr.1.1)) ∧
  (∀ st, yr.1.1 = some st → ∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem encode_vsOpt_none_le_4096 :
    (BitCodec.encode ((none : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote).map fsSendStOfV)).length ≤ 4096 := by
  dsimp only [Option.map]; rw [encode_option_none_len]; decide

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem encode_vsOpt_some_local_le_4096 {scPre : ℕ} (hsc60 : scPre < 2 ^ 60)
    (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) (hss : ss.2 ≤ scPre) :
    (BitCodec.encode ((some ss).map fsSendStOfV)).length ≤ 4096 := by
  dsimp only [Option.map]
  have hc60 : (2 : ℕ) ^ 60 ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
  rw [encode_option_some_len, encode_fsSendStOfV_len_eq]
  have hnat := encode_nat_len_le_of_lt_pow (lt_of_le_of_lt hss (lt_of_lt_of_le hsc60 hc60)); bound_solve

private structure RevealHyp (n q uMax : ℕ) (stage la : Bool)
    (sIdx qep' qR B0 L tcPre scPre skPre cntPre cntPost u0 : ℕ)
    (RInv : ℕ → rStD → Prop) (qB : FSHdrTag → ℕ) : Prop where
  hc : rCert stage la sIdx qR RInv n uMax qB
  hAns : FsChalAnsOK ℓ w n q hw0 Ans
  hw192 : w ≤ 192
  hL : Fits w L
  hsIdxFit : Fits w sIdx
  hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512
  htcBound : tcPre ≤ 2 * q + 6
  htc60 : tcPre < 2 ^ 60
  hsc60 : scPre < 2 ^ 60
  hskBound : skPre ≤ (q + 2) * 50000
  hCnt : cntPre ≤ cntPost
  hu2 : u0 + 2 ≤ uMax
  hRMono : RMonoT RInv uMax

section RevealCore

variable {n q uMax : ℕ} {stage la : Bool}
  {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
  {qB : FSHdrTag → ℕ} {t1 t2 t3 : Ty (prngSigAt ℓ Pt)}
  {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}

local notation:max "RvH" RInv:arg =>
  RevealHyp (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf)
    (hw0 := hw0) (Ans := Ans) (Wd := Wd) n q uMax stage la sIdx qep' qR B0 L
    tcPre scPre skPre cntPre cntPost u0 RInv qB
local notation:max "RvPre" RInv:arg HPref:arg => FsRevealPre (w := w) (n := n) (q := q)
  (epCap := epCap) (idxCap := idxCap) (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre)
  (scPre := scPre) (skPre := skPre) (cntPre := cntPre) (u0 := u0) (RInv := RInv) HPref
local notation:max "RvPost" RInv:arg HPref:arg => FsRevealPost (w := w) (n := n) (q := q)
  (cntPost := cntPost) (u2 := u0 + 2) (RInv := RInv) HPref

private theorem revealUnlift_post {RInv : ℕ → rStD → Prop} (H : RvH RInv)
    {Γ' : List (Ty (prngSigAt ℓ Pt))} (vpE : fE B0 Γ' (mVpTyAt ℓ Pt))
    (rngE : fE B0 Γ' (.list .nat)) (ρM : Env (mCtx Γ'))
    (ssReal : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote)
    (hvsLen : (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
    (hVp : FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((cP B0 vpE).eval ρM)) :
    let vp0 := (cP B0 vpE).eval ρM; let vrTbl0 := (cP B0 (unliftMultiDFVRE L (vpVR vpE) rngE)).eval ρM
    Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some (vp0.1, vp0.2.1, ssReal, vrTbl0,
      vp0.2.2.2.2.1, vp0.2.2.2.2.2.1, vp0.2.2.2.2.2.2)))) ∧
    ∀ k > vp0.2.2.2.2.2.2, vrTbl0 k = none := by
  intro vp0 vrTbl0
  have hUnl := unliftMultiDFVRE_eval_props (B0 := B0) (L := L) (tc := vp0.2.2.2.2.2.2)
    (skipCap := skPre) (vpVR vpE) rngE ρM hVp.2.2.1 hVp.2.2.2.1
    ((le_of_eq (congrArg List.sum (List.map_congr_left fun e _ => by
      dsimp only [vpVR, compilePureAuxExpr, Expr.eval]
      rcases vp0.2.2.2.1 e with _ | (_ | _) <;> rfl))).trans hVp.2.2.2.2)
  exact ⟨fig8DFROutBound_arm2_fs (w := w) (n := n) (q := q) (p := vp0.1) (rk := vp0.2.1)
    (vrTbl := vrTbl0) (γv := vp0.2.2.2.2.1) (cur? := vp0.2.2.2.2.2.1) H.hPt hvsLen
    (hVp.1.trans H.htcBound) (lt_of_le_of_lt hVp.1 H.htc60) hUnl.2.1
    ((le_of_eq (congrArg List.sum (List.map_congr_left fun k _ => by
      rcases hvk : vrTbl0 k with _ | ⟨_, _, _⟩ <;> (dsimp only [vrTbl0] at hvk; rw [hvk])))).trans
      (hUnl.2.2.trans H.hskBound)), hUnl.1⟩

/-- Unified `rangeListC L → (optional anyExtMultiDFVRE guard) → ret (some (realPartyE ...), hE)`
tail shared by all 3 reveal hook variants. -/
private theorem revealRangeUnlift_substSrcOK (useDF : Bool)
    {HPrefix1 : PrefT t1 t2 t3} {RInv : ℕ → rStD → Prop} (H : RvH RInv)
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty (atomicSig ℓ Pt))}
    (env' : EMap (.opt (.base .ss) :: Γ') Δ') (rExpr' : Expr aOps Δ' rStT)
    (hw' : WEnv (.opt (.base .ss) :: Γ') env') (hr' : isWireOnly rExpr' = true)
    (vpE : fE B0 (.list .nat :: .opt (.base .ss) :: Γ') (mVpTyAt ℓ Pt))
    (hE : fE B0 (.list .nat :: .opt (.base .ss) :: Γ') (hsBookTailTy t1 t2 t3))
    (hvpAuto : isAutoFitsZero vpE = true) (hhAuto : isAutoFitsZero hE = true) {P' : Env Δ' → Prop}
    (hPre : ∀ ρ, P' ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap env' ρ; let ssReal := ρM.get .zero
      (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096 ∧
      ∀ rng, let ρM' := Env.cons rng ρM
        HkInv HPrefix1 RInv cntPost (u0 + 2) ((cP B0 hE).eval ρM') (rExpr'.eval ρ) ∧
        FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((cP B0 vpE).eval ρM')) :
    let vrExpr := if useDF then unliftMultiDFVRE L (vpVR vpE) .v0 else unliftMultiVRE L (vpVR vpE) .v0
    let retSome := Comp.ret (I := fsMultiHdrIface ℓ Pt)
      (.pair (.some (realPartyE vpE (vpΓ vpE) (vpRoot vpE) .v1 vrExpr)) hE)
    let kBody : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) (.list .nat :: .opt (.base .ss) :: Γ')
        (.prod (.opt ckaPsT) (hsBookTailTy t1 t2 t3)) :=
      if useDF then .ite (anyExtMultiDFVRE L (vpVR vpE) .v0) (.ret (.pair .none hE)) retSome
      else retSome
    FSOKg stage la sIdx qep' qR B0 (.opt (.base .ss) :: Γ') env' rExpr' P' (.bind (rangeListC L) kBody)
      (fun _ yr => RvPost RInv HPrefix1 yr) 0 := by
  intro vrExpr retSome kBody
  have hvpNo := noOpExpr_of_isAutoFitsZero _ hvpAuto
  have hhNo := noOpExpr_of_isAutoFitsZero _ hhAuto
  have hvpFit : ∀ ρM, exprFitsW w sEnc (cP B0 vpE) ρM := autoFit B0 _ hvpAuto
  have hhFit : ∀ ρM, exprFitsW w sEnc (cP B0 hE) ρM := autoFit B0 _ hhAuto
  let env1 := lEF (.list .nat) env'
  have hw1 : WEnvOf env1 := wLF hw'
  have hRetSome : ∀ {P1 : Env (.prod (mTy (.list .nat)) rStT :: Δ') → Prop},
      (∀ rng r1 ρ, P1 (.cons (rng, r1) ρ) → P' ρ ∧ r1 = rExpr'.eval ρ) →
      FSOKg stage la sIdx qep' qR B0 (.list .nat :: .opt (.base .ss) :: Γ') env1 (.snd (.var .zero))
        P1 retSome (fun _ yr => RvPost RInv HPrefix1 yr) 0 := by
    intro P1 hP1
    exact retF hw1 rfl _
      (by cases useDF <;> simp [vrExpr, realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat,
            unliftMultiDFVRE, unliftMultiVRE, CryptoGames.SM.Construction.unliftMultiDFEntryE,
            CryptoGames.SM.Construction.unliftMultiEntryE, vpVR, noOpExpr, Expr.v0, Expr.v1, Expr.v2, hvpNo, hhNo])
      (fun ρ1 _ _ => by
        have hVr : exprFitsW w sEnc (cP B0 vrExpr) (evalEnvMap env1 ρ1) := by
          cases useDF
          · dsimp only [vrExpr, Bool.false_eq_true, ↓reduceIte]; rw [unliftMultiVRE_eq_df]
            exact exprFitsW_unliftMultiDFVRE H.hL (vpVR vpE) .v0 _ (hvpFit _) trivial
          · dsimp only [vrExpr, ↓reduceIte]
            exact exprFitsW_unliftMultiDFVRE H.hL (vpVR vpE) .v0 _ (hvpFit _) trivial
        exact ⟨⟨⟨hvpFit _, hvpFit _, hvpFit _, trivial, hVr⟩,
          trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, hhFit _⟩)
      (by rintro (_ | ⟨⟨rng, r1⟩, ρ⟩) hp1 hρ1
          obtain ⟨hp', hrEq⟩ := hP1 rng r1 ρ hp1; subst r1
          obtain ⟨hvsLen, hRng⟩ := hPre ρ hp' hρ1.2; obtain ⟨hInv2, hVp⟩ := hRng rng
          dsimp only [FsRevealPost, env1]; fs_unlift
          have hVrEq : (cP B0 vrExpr).eval (.cons rng (evalEnvMap env' ρ)) =
              (cP B0 (unliftMultiDFVRE L (vpVR vpE) .v0)).eval (.cons rng (evalEnvMap env' ρ)) := by
            cases useDF <;> simp only [vrExpr, Bool.false_eq_true, ↓reduceIte, unliftMultiVRE_eq_df]
          have hPost := revealUnlift_post H vpE .v0 (.cons rng (evalEnvMap env' ρ))
            ((evalEnvMap env' ρ).get .zero) hvsLen hVp
          dsimp only [realPartyE, vpMk, vpId, vpΓ, vpRoot, vpTcur, vpTcurNat, Expr.v0, Expr.v1]
          fs_eval; rw [hVrEq]
          exact ⟨hInv2, hPost.1, fun st hst => by cases Option.some.inj hst; exact hPost.2⟩)
  refine SubstSrcOK.le_work (B := 0 + if useDF then max 0 0 else 0) (by cases useDF <;> decide) ?_
  refine bindF _ (rangeListC_substSrcOK stage la sIdx qep' qR B0 L H.hL env' rExpr' hr') ?_
  cases useDF
  · dsimp only [kBody, Bool.false_eq_true, ↓reduceIte]
    exact hRetSome fun _ _ _ ⟨hp', _, _, hrEq⟩ => ⟨hp', hrEq⟩
  · simp only [kBody, ↓reduceIte]
    refine iteF hw1 (anyExtMultiDFVRE L (vpVR vpE) .v0)
      (by simp [anyExtMultiDFVRE, CryptoGames.SM.Construction.isExtMultiDFEntryE, vpVR,
            noOpExpr, Expr.v0, Expr.v1, Expr.v2, hvpNo])
      (fun ρ1 _ _ => exprFitsW_anyExtMultiDFVRE H.hL (vpVR vpE) .v0 (evalEnvMap env1 ρ1) (hvpFit _) trivial) ?_ ?_
    · exact retF hw1 rfl _ (by simp [noOpExpr, hhNo]) (fun ρ1 _ _ => ⟨trivial, hhFit _⟩)
        (by rintro (_ | ⟨⟨rng, r1⟩, ρ⟩) ⟨⟨hp', _, _, hrEq⟩, _⟩ hρ1
            simp only [envTl_cons, envHd_cons] at hp' hrEq; subst hrEq
            dsimp only [FsRevealPost, env1]; fs_unlift; fs_eval
            exact ⟨((hPre ρ hp' hρ1.2).2 rng).1, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
    · exact hRetSome fun _ _ _ ⟨⟨hp', _, _, hrEq⟩, _⟩ => ⟨hp', hrEq⟩

private theorem revealLazyCsGate_substSrcOK {HPrefix0 HPrefix1 : PrefT t1 t2 t3}
    {RInv : ℕ → rStD → Prop} (H : RvH RInv) (hPref : ∀ p, HPrefix0 p → HPrefix1 p)
    (envMap : EMap (.prod (hsBookTailTy t1 t2 t3) (mVpTyAt ℓ Pt) :: Γ) Δ) (rExpr : Expr aOps Δ rStT)
    {P : Env Δ → Prop} (hwEnv : WEnv (.prod (hsBookTailTy t1 t2 t3) (mVpTyAt ℓ Pt) :: Γ) envMap) (hrWire : isWireOnly rExpr = true)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      let tup := (evalEnvMap envMap ρ).get .zero
      ValFitsW w sEnc (mTy (mVpTyAt ℓ Pt)) tup.2 ∧
      HkInv HPrefix0 RInv cntPre u0 tup.1 (rExpr.eval ρ) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre tup.2) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.caseOpt (vpVS (.snd .v0)) (.ret (.pair (.some .none) (.fst .v0)))
        (.caseSum .v0 (.ret (.pair (.some (.some .v0)) (.fst .v2)))
          (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit)) (.caseOpt .v0
              (.ret (.pair .none (.fst .v3)))
              (.ret (.pair (.some (.some .v0))
                (setBkE (.fst .v4) .v2 (.pair (.bool true) (.snd (getBkE (.fst .v4) .v2))))))))))
      (fun _ yh => HkInv HPrefix1 RInv cntPost (u0 + 2) yh.1.2 yh.2 ∧
        ∀ ssReal, yh.1.1 = some ssReal → (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
      (qB .cs) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  obtain ⟨hvpVf0, hInv0, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
  have hInv1_0 := fsHookStepInv_hr01 hPref _ _ hInv0
  refine SubstSrcOK.le_work (B := max 0 (max 0 (qB .cs + max 0 0))) (by omega) ?_
  refine optF hwEnv (vpVS (.snd .v0)) (by simp [vpVS, noOpExpr, Expr.v0]) (fun _ _ _ => trivial) ?_ ?_
  · exact retF hwEnv hrWire _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ ⟨hEq, _⟩ _ => by
        subst ρ
        exact ⟨fsHookStepInv_hr12 H.hCnt (Nat.le_add_right u0 2) H.hu2 H.hRMono _ _ hInv1_0,
          fun ssReal hSome => by cases Option.some.inj hSome; exact encode_vsOpt_none_le_4096⟩)
  · let env1 := lE1 (.sum (.base CKASort.ss) .nat) envMap
    have hw1 : WEnvOf env1 := wL1 hwEnv
    refine sumF hw1 .v0 rfl (fun _ _ _ => trivial) ?_ ?_
    · exact retF (wL1 hw1) (isWireOnly_wk1 (isWireOnly_wk1 hrWire)) _ rfl
        (fun _ _ _ => ⟨trivial, trivial⟩)
        (by fs_prep; rintro (_ | ⟨ss, _ | ⟨ssv, ρ⟩⟩) ⟨⟨hEq, hSome⟩, hInl⟩ _
            fs_env; subst ρ
            fs_unlift at hInl; dsimp only [vpVS, Expr.v0] at hInl hSome; fs_eval at hInl; fs_eval at hSome
            have hssLe := hVp0.2.1 ss (hSome.trans (congrArg some hInl))
            fs_unlift; erw [exprWk1_eval, exprWk1_eval]; dsimp only [Expr.v0, Expr.v2]; fs_eval
            exact ⟨fsHookStepInv_hr12 H.hCnt (Nat.le_add_right u0 2) H.hu2 H.hRMono _ _ hInv1_0,
              fun ssReal hOut => by
                cases Option.some.inj hOut; exact encode_vsOpt_some_local_le_4096 H.hsc60 ss hssLe⟩)
    · let env2 := lE1 .nat env1
      exact lazyCsQueryMark_substSrcOK
        (Γ := .sum (.base .ss) .nat :: .prod (hsBookTailTy t1 t2 t3) (mVpTyAt ℓ Pt) :: Γ)
        (u0 := u0) (uOut := u0 + 2)
        (QVal := fun _ yh => ∀ ssReal, yh = some ssReal → (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
        H.hc H.hsIdxFit H.hCnt (by omega) H.hu2 H.hRMono
        env2 (exprWk1 (exprWk1 rExpr)) (wL1 hw1) (isWireOnly_wk1 (isWireOnly_wk1 hrWire))
        .none (.fst .v3) (.some (.some .v0)) (.fst .v4) .v2 (.snd (getBkE (.fst .v4) .v2))
        rfl rfl (fun ss => (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 4096)
        (fun x ss hqp => vsLen_of_qPost_cs H.hw192 H.hAns x ss hqp)
        (by fs_prep; rintro (_ | ⟨sIdx', _ | ⟨ssv, ρ⟩⟩) ⟨⟨hEq, hSome⟩, hInr⟩ _
            fs_env; subst ρ; dsimp only [env2, env1] at hInr ⊢
            fs_unlift at hInr; dsimp only [vpVS, Expr.v0] at hInr hSome; fs_eval at hInr; fs_eval at hSome
            have hs0F : Fits w sIdx' := by have hv := hvpVf0.2.2.1; rw [hSome, hInr] at hv; exact hv
            fs_unlift; rw [exprWk1_eval, exprWk1_eval]
            refine ⟨hs0F, ((evalEnvMap envMap ρ₀).get .zero).1, hInv1_0, ?_, ?_⟩
            · intro _; dsimp only [Expr.v3]; fs_eval; exact ⟨rfl, fun _ h => nomatch h⟩
            · intro ss hLen; dsimp only [getBkE, Expr.v0, Expr.v2, Expr.v4]; fs_eval
              refine ⟨rfl, rfl, ?_, fun ssReal hOut => by cases Option.some.inj hOut; exact hLen⟩
              cases ((evalEnvMap envMap ρ₀).get .zero).1.2.2.2.1 sIdx' <;> rfl)

private abbrev rStarAbortE {B0 : ℕ} {Γ' : List (Ty (prngSigAt ℓ Pt))}
    (tStar : ℕ) (vpE : fE B0 Γ' (mVpTyAt ℓ Pt)) : fE B0 Γ' .bool :=
  .caseOpt (.tget (vpVR vpE) (.nat tStar)) (.bool false) (.caseSum .v0 (.bool false) (.bool true))

/-- Unified `ite (rStarAbortE tStar vp0E) (ret (none, h0E)) (rangeListC L >>= ...)` tail shared by
both `laAux = false` and `laAux = true` branches of `fsMultiRevealC`. -/
private theorem revealVrGate_substSrcOK (tStar : ℕ)
    {HPrefix1 : PrefT t1 t2 t3} {RInv : ℕ → rStD → Prop} (H : RvH RInv) (htStarFit : Fits w tStar)
    {Γ' : List (Ty (prngSigAt ℓ Pt))} {Δ' : List (Ty (atomicSig ℓ Pt))}
    (env' : EMap (.opt (.base .ss) :: Γ') Δ') (rExpr' : Expr aOps Δ' rStT)
    (hw' : WEnv (.opt (.base .ss) :: Γ') env') (hr' : isWireOnly rExpr' = true)
    (vp0E : fE B0 (.opt (.base .ss) :: Γ') (mVpTyAt ℓ Pt))
    (h0E : fE B0 (.opt (.base .ss) :: Γ') (hsBookTailTy t1 t2 t3))
    (vp1E : fE B0 (.list .nat :: .opt (.base .ss) :: Γ') (mVpTyAt ℓ Pt))
    (h1E : fE B0 (.list .nat :: .opt (.base .ss) :: Γ') (hsBookTailTy t1 t2 t3))
    (hvp0A : isAutoFitsZero vp0E = true) (hh0A : isAutoFitsZero h0E = true)
    (hvp1A : isAutoFitsZero vp1E = true) (hh1A : isAutoFitsZero h1E = true)
    (hvpWk : ∀ rng ρM, (cP B0 vp1E).eval (.cons rng ρM) = (cP B0 vp0E).eval ρM)
    (hhWk : ∀ rng ρM, (cP B0 h1E).eval (.cons rng ρM) = (cP B0 h0E).eval ρM) {P' : Env Δ' → Prop}
    (hPre : ∀ ρ, P' ρ → EnvFitsW w sEnc ρ →
      let ρM := evalEnvMap env' ρ; let ssReal := ρM.get .zero
      (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096 ∧
      HkInv HPrefix1 RInv cntPost (u0 + 2) ((cP B0 h0E).eval ρM) (rExpr'.eval ρ) ∧
      FsVpInv (ℓ := ℓ) (Pt := Pt) tcPre scPre skPre ((cP B0 vp0E).eval ρM)) :
    FSOKg stage la sIdx qep' qR B0 (.opt (.base .ss) :: Γ') env' rExpr' P'
      (.ite (rStarAbortE tStar vp0E) (.ret (.pair .none h0E))
        (.bind (rangeListC L) (.ret (.pair (.some (realPartyE vp1E (vpΓ vp1E) (vpRoot vp1E) .v1
          (unliftMultiVRE L (vpVR vp1E) .v0))) h1E))))
      (fun _ yr => RvPost RInv HPrefix1 yr) 0 := by
  have hvp0No := noOpExpr_of_isAutoFitsZero _ hvp0A
  have hh0No := noOpExpr_of_isAutoFitsZero _ hh0A
  refine (iteF hw' (rStarAbortE tStar vp0E) (by simp [vpVR, noOpExpr, Expr.v0, hvp0No])
    (fun _ _ _ => by
      dsimp only [rStarAbortE, vpVR, compilePureAuxExpr, exprFitsW, Expr.v0]
      refine ⟨⟨autoFit B0 _ hvp0A _, htStarFit⟩, ?_⟩
      split; exact trivial; refine ⟨trivial, ?_⟩; split <;> exact trivial)
    (retF hw' hr' (.pair .none h0E) (by simp [noOpExpr, hh0No])
      (fun _ _ _ => autoFit B0 (.pair .none h0E) (by simp [isAutoFitsZero, hh0A]) _)
      (fun ρ ⟨hp, _⟩ hρ => ⟨(hPre ρ hp hρ).2.1, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩))
    (revealRangeUnlift_substSrcOK false H env' rExpr' hw' hr' vp1E h1E hvp1A hh1A
      (fun ρ ⟨hp, _⟩ hρ =>
        let ⟨hLen, hInv, hVp⟩ := hPre ρ hp hρ
        ⟨hLen, fun rng => ⟨hhWk rng _ ▸ hInv, hvpWk rng _ ▸ hVp⟩⟩))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.max_self 0).le

/-- Unified lazy-`.cs` reveal pipeline shared by `fsMultiDFBucketRevealC` (`useDF = true`) and
`fsMultiRevealC` `laAux = false` (`useDF = false`). -/
private theorem revealLazyCsCore_substSrcOK (useDF : Bool) (tStar : ℕ)
    {HPrefix0 HPrefix1 : PrefT t1 t2 t3} {RInv : ℕ → rStD → Prop}
    (H : RvH RInv) (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (htStarFit : useDF = false → Fits w tStar)
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (hsBookTailTy t1 t2 t3)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (vpE : fE B0 Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hvpNo : noOpExpr vpE = true)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      RvPre RInv HPrefix0 envMap rExpr hE ctxE pE vpE ρ) :
    let Γ3 := .opt (.base .ss) :: .prod (.opt (.opt (.base .ss))) (hsBookTailTy t1 t2 t3) ::
      .prod (hsBookTailTy t1 t2 t3) (mVpTyAt ℓ Pt) :: Γ
    let unliftC : Comp (fOps B0) (fsMultiHdrIface ℓ Pt) Γ3
        (.prod (.opt ckaPsT) (hsBookTailTy t1 t2 t3)) :=
      if useDF then
        .bind (rangeListC L) (.ite (anyExtMultiDFVRE L (vpVR (.snd .v3)) .v0) (.ret (.pair .none (.snd .v2)))
          (.ret (.pair (.some (realPartyE (.snd .v3) (vpΓ (.snd .v3)) (vpRoot (.snd .v3)) .v1
            (unliftMultiDFVRE L (vpVR (.snd .v3)) .v0))) (.snd .v2))))
      else
        .ite (rStarAbortE tStar (.snd .v2)) (.ret (.pair .none (.snd .v1)))
          (.bind (rangeListC L) (.ret (.pair (.some (realPartyE (.snd .v3) (vpΓ (.snd .v3))
            (vpRoot (.snd .v3)) .v1 (unliftMultiVRE L (vpVR (.snd .v3)) .v0))) (.snd .v2))))
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (.bind (.ret (.pair hE vpE))
        (.bind (.caseOpt (vpVS (.snd .v0)) (.ret (.pair (.some .none) (.fst .v0)))
            (.caseSum .v0 (.ret (.pair (.some (.some .v0)) (.fst .v2)))
              (.bind (.query (I := fsMultiHdrIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit)) (.caseOpt .v0
                (.ret (.pair .none (.fst .v3)))
                (.ret (.pair (.some (.some .v0))
                  (setBkE (.fst .v4) .v2 (.pair (.bool true) (.snd (getBkE (.fst .v4) .v2))))))))))
          (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0))) unliftC)))
      (fun _ yr => RvPost RInv HPrefix1 yr) (qB .cs) := by
  intro Γ3 unliftC
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, _, _, fvp, hInv0, _, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
  have hvpVf := exprFitsW_val w sEnc _ ρM₀ (envFitsW_evalEnvMap_wire w sEnc envMap hwEnv hρ₀) fvp
  refine SubstSrcOK.le_work (B := 0 + (qB .cs + max 0 0)) (by omega) ?_
  refine bindF (Qa := fun _ tup => tup.1 = ((cP B0 hE).eval ρM₀, (cP B0 vpE).eval ρM₀) ∧ tup.2 = rExpr.eval ρ₀)
    (retF hwEnv hrWire _ (by simp [noOpExpr, hhNo, hvpNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fvp⟩) (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩)) ?_
  refine bindF (Qa := fun _ yh => HkInv HPrefix1 RInv cntPost (u0 + 2) yh.1.2 yh.2 ∧
      ∀ ssReal, yh.1.1 = some ssReal → (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096)
    (revealLazyCsGate_substSrcOK H hPref (liftEnvFst envMap) (.snd (.var .zero)) (wLF hwEnv) rfl
      (by rintro (_ | ⟨⟨tup, r0⟩, ρ⟩) ⟨hEq, htupEq, hrEq⟩ _
          fs_env; subst hEq; subst hrEq; fs_unlift; fs_eval; rw [htupEq]; exact ⟨hvpVf, hInv0, hVp0⟩)) ?_
  let env2 := lEF (.prod (.opt (.opt (.base .ss))) (hsBookTailTy t1 t2 t3))
    (lEF (.prod (hsBookTailTy t1 t2 t3) (mVpTyAt ℓ Pt)) envMap)
  have hw2 : WEnvOf env2 := wLF (wLF hwEnv)
  refine optF hw2 (.fst .v0) rfl (fun _ _ _ => trivial) ?_ ?_
  · exact retF hw2 rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (by rintro (_ | ⟨⟨yh1, r2⟩, _⟩) ⟨⟨_, hInv2, _⟩, _⟩ _; fs_dunlift
          exact ⟨hInv2, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
  · cases useDF
    · dsimp only [unliftC, Bool.false_eq_true, ↓reduceIte]
      exact revealVrGate_substSrcOK tStar H (htStarFit rfl)
        (Γ' := .prod (.opt (.opt (.base .ss))) (hsBookTailTy t1 t2 t3) ::
          .prod (hsBookTailTy t1 t2 t3) (mVpTyAt ℓ Pt) :: Γ)
        (lE1 (.opt (.base .ss)) env2) (exprWk1 (.snd (.var .zero))) (wL1 hw2) rfl
        (.snd .v2) (.snd .v1) (.snd .v3) (.snd .v2) rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
        (by rintro (_ | ⟨ssReal, _ | ⟨⟨yh1, r2⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩) ⟨⟨⟨hEq, htupEq, _⟩, hInv2, hLen⟩, hSome⟩ _
            fs_env; subst hEq; subst tup; dsimp only [env2] at hSome ⊢
            fs_unlift at hSome; dsimp only [Expr.v0] at hSome; fs_eval at hSome
            fs_unlift; rw [exprWk1_eval]; dsimp only [Expr.v1, Expr.v2]; fs_eval
            exact ⟨hLen ssReal hSome, hInv2, hVp0⟩)
    · dsimp only [unliftC, ↓reduceIte]
      exact revealRangeUnlift_substSrcOK true H
        (Γ' := .prod (.opt (.opt (.base .ss))) (hsBookTailTy t1 t2 t3) ::
          .prod (hsBookTailTy t1 t2 t3) (mVpTyAt ℓ Pt) :: Γ)
        (lE1 (.opt (.base .ss)) env2) (exprWk1 (.snd (.var .zero))) (wL1 hw2) rfl
        (.snd .v3) (.snd .v2) rfl rfl
        (by rintro (_ | ⟨ssReal, _ | ⟨⟨yh1, r2⟩, _ | ⟨⟨tup, r0⟩, ρ⟩⟩⟩) ⟨⟨⟨hEq, htupEq, _⟩, hInv2, hLen⟩, hSome⟩ _
            fs_env; subst hEq; subst tup; dsimp only [env2] at hSome ⊢
            fs_unlift at hSome; dsimp only [Expr.v0] at hSome; fs_eval at hSome
            fs_unlift; rw [exprWk1_eval]; exact ⟨hLen ssReal hSome, fun _ => ⟨hInv2, hVp0⟩⟩)

private theorem fsMultiDFBucketRevealC_substSrcOK {laAux : Bool}
    {HPrefix0 HPrefix1 : _ → Prop} {RInv : ℕ → rStD → Prop}
    (H : RvH RInv) (hPref : ∀ p, HPrefix0 p → HPrefix1 p)
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (mbHsTyAt ℓ Pt)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (vpE : fE B0 Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hvpNo : noOpExpr vpE = true)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → RvPre RInv HPrefix0 envMap rExpr hE ctxE pE vpE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (fsMultiDFBucketRevealC L laAux hE ctxE pE vpE)
      (fun _ yr => RvPost RInv HPrefix1 yr) (qB .cs) := by
  dsimp only [fsMultiDFBucketRevealC, fsMultiDFBucketHsGetBookAt, fsMultiDFBucketHsSetBookAt,
    fsMultiDFBucketHsMk, fsMultiDFBucketHsCache, fsMultiDFBucketHsTableTbl,
    fsMultiDFBucketHsSessionsTbl, fsMultiDFBucketHsBook, fsMultiDFBucketHsLfWin]
  exact revealLazyCsCore_substSrcOK true 0 H hPref (fun h => nomatch h)
    envMap rExpr hE ctxE pE vpE hwEnv hrWire hhNo hvpNo hPre

private theorem fsMultiDFBucketForgedHdrRevealC_substSrcOK {laAux : Bool} {tL : Option ℕ}
    {HPrefix0 HPrefix1 : _ → Prop} {RInv : ℕ → rStD → Prop}
    (H : RvH RInv) (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (htHFit : Fits w (healEpoch tL))
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (mbHsTyAt ℓ Pt)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (vpE : fE B0 Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → RvPre RInv HPrefix0 envMap rExpr hE ctxE pE vpE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiDFBucketForgedHdrRevealC L laAux tL hE ctxE pE vpE)
      (fun _ yr => RvPost RInv HPrefix1 yr) (qB .cs) := by
  refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
  let ρM₀ := evalEnvMap envMap ρ₀
  obtain ⟨fh, fctx, fp, fvp, hInv0, hGs0, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
  dsimp only [fsMultiDFBucketForgedHdrRevealC]
  refine SubstSrcOK.le_work (B := 0 + max 0 (qB .cs)) (by omega) ?_
  refine bindF (Qa := fun _ tup => tup.1 = ((cP B0 hE).eval ρM₀, (cP B0 ctxE).eval ρM₀,
      (cP B0 pE).eval ρM₀, (cP B0 vpE).eval ρM₀) ∧ tup.2 = rExpr.eval ρ₀)
    (retF hwEnv hrWire _ (by simp [noOpExpr, hhNo, hctxNo, hpNo, hvpNo])
      (fun _ hEq _ => by subst hEq; exact ⟨fh, fctx, fp, fvp⟩)
      (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩)) ?_
  refine iteF (wLF hwEnv) _
    (by simp [orE, maxN, CryptoGames.SM.leN, vpTcurNat, cGsEpoch, noOpExpr, Expr.v0])
    (fun _ _ _ => exprFitsW_orE (O := aOps) ⟨trivial, htHFit⟩
      ⟨exprFitsW_maxN (O := aOps) trivial trivial, htHFit⟩) ?_ ?_
  · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (by rintro (_ | ⟨⟨tup, r0⟩, ρ⟩) ⟨⟨hEq, htupEq, hrEq⟩, _⟩ _
          fs_env; subst hEq; subst hrEq; fs_unlift
          dsimp only [Expr.v0]; fs_eval; rw [htupEq]
          exact ⟨fsHookStepInv_hr12 H.hCnt (Nat.le_add_right u0 2) H.hu2 H.hRMono _ _
            (fsHookStepInv_hr01 hPref _ _ hInv0), fig8DFROutBound_inr_inr_none w n q,
            fun _ h => nomatch h⟩)
  · exact fsMultiDFBucketRevealC_substSrcOK (laAux := laAux) (Γ := _ :: Γ) H hPref
      (liftEnvFst envMap) (.snd (.var .zero)) (.fst .v0) (.fst (.snd .v0))
      (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))) (wLF hwEnv) rfl rfl rfl
      (by rintro (_ | ⟨⟨tup, r0⟩, ρ⟩) ⟨⟨hEq, htupEq, hrEq⟩, _⟩ _
          fs_env; subst hEq; subst hrEq
          dsimp only [FsRevealPre]; fs_unlift; dsimp only [Expr.v0]; fs_eval; rw [htupEq]
          exact ⟨trivial, trivial, trivial, trivial, hInv0, hGs0, hVp0⟩)

end RevealCore

/-- **`SubstSrcOK` for `fsMultiDFBucketModeRevealC L gMain laAux tL`** (`#59`, `mbHsTyAt`). -/
theorem fsMultiDFBucketModeRevealC_substSrcOK {n q uMax : ℕ} {stage la gMain laAux : Bool}
    {tL : Option ℕ} {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {RInv : ℕ → rStD → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hw192 : w ≤ 192) (hL : Fits w L) (hsIdxFit : Fits w sIdx) (htHFit : Fits w (healEpoch tL))
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512) (htcBound : tcPre ≤ 2 * q + 6)
    (htc60 : tcPre < 2 ^ 60) (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000)
    {HPrefix0 HPrefix1 : _ → Prop} (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost)
    (hu2 : u0 + 2 ≤ uMax) (hRMono : RMonoT RInv uMax)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (mbHsTyAt ℓ Pt)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (vpE : fE B0 Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true)
    (hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (_hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      FsRevealPre (w := w) (n := n) (q := q) (epCap := epCap) (idxCap := idxCap)
        (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre) (scPre := scPre) (skPre := skPre)
        (cntPre := cntPre) (u0 := u0) (RInv := RInv) HPrefix0 envMap rExpr hE ctxE pE vpE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P
      (fsMultiDFBucketModeRevealC L gMain laAux tL hE ctxE pE vpE)
      (fun _ yr => FsRevealPost (w := w) (n := n) (q := q) (cntPost := cntPost) (u2 := u0 + 2)
        (RInv := RInv) HPrefix1 yr) (qB .cs) := by
  have H : RevealHyp n q uMax stage la sIdx qep' qR B0 L tcPre scPre skPre cntPre cntPost u0 RInv qB :=
    ⟨hc, hAns, hw192, hL, hsIdxFit, hPt, htcBound, htc60, hsc60, hskBound, hCnt, hu2, hRMono⟩
  cases gMain
  · exact fsMultiDFBucketForgedHdrRevealC_substSrcOK H hPref htHFit envMap rExpr hE ctxE pE vpE
      hwEnv hrWire hhNo hctxNo hpNo hvpNo hPre
  · exact fsMultiDFBucketRevealC_substSrcOK (laAux := laAux) H hPref envMap rExpr hE ctxE pE vpE
      hwEnv hrWire hhNo hvpNo hPre

/-- **`SubstSrcOK` for `fsMultiRevealC L mo laAux`** (`#56`, `mHsTyAt`, both `laAux`). -/
theorem fsMultiRevealC_substSrcOK {n q uMax : ℕ} {stage la laAux : Bool} {mo : Mode}
    {sIdx qep' qR B0 L epCap idxCap maxAccCap used tcPre scPre skPre cntPre cntPost u0 : ℕ}
    {RInv : ℕ → rStD → Prop} {qB : FSHdrTag → ℕ}
    (hc : rCert stage la sIdx qR RInv n uMax qB) (hAns : FsChalAnsOK ℓ w n q hw0 Ans)
    (hw192 : w ≤ 192) (hL : Fits w L) (hsIdxFit : Fits w sIdx) (htStarFit : Fits w mo.tStar)
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512) (htcBound : tcPre ≤ 2 * q + 6)
    (htc60 : tcPre < 2 ^ 60) (hsc60 : scPre < 2 ^ 60) (hskBound : skPre ≤ (q + 2) * 50000)
    {HPrefix0 HPrefix1 : _ → Prop} (hPref : ∀ p, HPrefix0 p → HPrefix1 p) (hCnt : cntPre ≤ cntPost)
    (hu2 : u0 + 2 ≤ uMax) (hRMono : RMonoT RInv uMax)
    {Γ : List (Ty (prngSigAt ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : EMap Γ Δ) (rExpr : Expr aOps Δ rStT)
    (hE : fE B0 Γ (mHsTyAt ℓ Pt)) (ctxE : fE B0 Γ (cGsTy (mVpTyAt ℓ Pt)))
    (pE : fE B0 Γ .bool) (vpE : fE B0 Γ (mVpTyAt ℓ Pt)) {P : Env Δ → Prop}
    (hwEnv : WEnv Γ envMap) (hrWire : isWireOnly rExpr = true)
    (hhNo : noOpExpr hE = true) (_hctxNo : noOpExpr ctxE = true)
    (_hpNo : noOpExpr pE = true) (hvpNo : noOpExpr vpE = true)
    (_hAux : ∀ ρ, P ρ → (evalEnvMap envMap ρ).get (auxV Γ) = (idOf .A, idOf .B))
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      FsRevealPre (w := w) (n := n) (q := q) (epCap := epCap) (idxCap := idxCap)
        (maxAccCap := maxAccCap) (used := used) (tcPre := tcPre) (scPre := scPre) (skPre := skPre)
        (cntPre := cntPre) (u0 := u0) (RInv := RInv) HPrefix0 envMap rExpr hE ctxE pE vpE ρ) :
    FSOK stage la sIdx qep' qR B0 envMap rExpr P (fsMultiRevealC L mo laAux hE ctxE pE vpE)
      (fun _ yr => FsRevealPost (w := w) (n := n) (q := q) (cntPost := cntPost) (u2 := u0 + 2)
        (RInv := RInv) HPrefix1 yr) (qB .cs) := by
  have H : RevealHyp n q uMax stage la sIdx qep' qR B0 L tcPre scPre skPre cntPre cntPost u0 RInv qB :=
    ⟨hc, hAns, hw192, hL, hsIdxFit, hPt, htcBound, htc60, hsc60, hskBound, hCnt, hu2, hRMono⟩
  cases laAux
  · dsimp only [fsMultiRevealC, Bool.false_eq_true, ↓reduceIte, fsMultiHsGetBookAt,
      fsMultiHsSetBookAt, fsMultiHsMk, fsMultiHsCache, fsMultiHsTable, fsMultiHsSessions,
      fsMultiHsBook, fsMultiHsLfWin]
    exact revealLazyCsCore_substSrcOK false mo.tStar H hPref (fun _ => htStarFit)
      envMap rExpr hE ctxE pE vpE hwEnv hrWire hhNo hvpNo hPre
  · refine SubstSrcOK.pointwise _ fun ρ₀ hp₀ hρ₀ => ?_
    let ρM₀ := evalEnvMap envMap ρ₀
    obtain ⟨fh, _, _, fvp, hInv0, _, hVp0⟩ := hPre ρ₀ hp₀ hρ₀
    have hInv2_0 := fsHookStepInv_hr12 hCnt (Nat.le_add_right u0 2) hu2 hRMono _ _
      (fsHookStepInv_hr01 hPref _ _ hInv0)
    dsimp only [fsMultiRevealC, ↓reduceIte]
    refine SubstSrcOK.le_work (B := 0 + max 0 0) (by omega) ?_
    refine bindF (Qa := fun _ tup => tup.1 = ((cP B0 hE).eval ρM₀, (cP B0 vpE).eval ρM₀) ∧ tup.2 = rExpr.eval ρ₀)
      (retF hwEnv hrWire _ (by simp [noOpExpr, hhNo, hvpNo])
        (fun _ hEq _ => by subst hEq; exact ⟨fh, fvp⟩) (fun _ hEq _ => by subst hEq; exact ⟨rfl, rfl⟩)) ?_
    let ssOptOptE : fE B0 (.prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ) (.opt (.opt (.base .ss))) :=
      .caseOpt (vpVS (.snd .v0)) (.some .none) (.caseSum .v0 (.some (.some .v0)) .none)
    refine optF (wLF hwEnv) ssOptOptE (by simp [ssOptOptE, vpVS, noOpExpr, Expr.v0])
      (fun _ _ _ => by
        dsimp only [ssOptOptE, vpVS, compilePureAuxExpr, exprFitsW, Expr.v0]; fs_eval
        refine ⟨trivial, ?_⟩; split; exact trivial; refine ⟨trivial, ?_⟩; split <;> exact trivial) ?_ ?_
    · exact retF (wLF hwEnv) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (by rintro (_ | ⟨⟨tup, r0⟩, ρ⟩) ⟨⟨hEq, htupEq, hrEq⟩, _⟩ _
            fs_env; subst hEq; subst hrEq; fs_unlift; dsimp only [Expr.v0]; fs_eval; rw [htupEq]
            exact ⟨hInv2_0, fig8DFROutBound_inr_inr_none w n q, fun _ h => nomatch h⟩)
    · exact revealVrGate_substSrcOK mo.tStar H htStarFit
        (Γ' := .prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt) :: Γ)
        (lE1 (.opt (.base .ss)) (lEF (.prod (mHsTyAt ℓ Pt) (mVpTyAt ℓ Pt)) envMap))
        (exprWk1 (.snd (.var .zero))) (wL1 (wLF hwEnv)) rfl
        (.snd .v1) (.fst .v1) (.snd .v2) (.fst .v2) rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
        (by rintro (_ | ⟨ssReal, _ | ⟨⟨tup, r0⟩, ρ⟩⟩) ⟨⟨hEq, htupEq, hrEq⟩, hSome⟩ _
            fs_env; subst ρ; subst tup
            fs_unlift at hSome; dsimp only [ssOptOptE, vpVS, Expr.v0] at hSome; fs_eval at hSome
            have hvsLen : (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 4096 := by
              cases hvs : ((cP B0 vpE).eval ρM₀).2.2.1 with
              | none => rw [hvs] at hSome; cases Option.some.inj hSome; exact encode_vsOpt_none_le_4096
              | some ssv =>
                rw [hvs] at hSome; cases ssv with
                | inl ss =>
                  dsimp only at hSome; cases Option.some.inj hSome
                  exact encode_vsOpt_some_local_le_4096 hsc60 ss (hVp0.2.1 ss hvs)
                | inr _ => cases hSome
            fs_unlift; rw [exprWk1_eval]; dsimp only [Expr.v1]; fs_eval; rw [hrEq]
            exact ⟨hvsLen, hInv2_0, hVp0⟩)

end HookCerts

/-- Closed `DFPkgFs` for `dummyFig8SmDFRed` (else-branch of `clampDFRed` / `clampDFFsRed`). -/
noncomputable def dummyFig8SmDFRed_dfPkgFs
    {ℓ w n qep q xDI xDS xDF : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      (dummyFig8SmDFRed ℓ C Dh encPt encT lam (withAtomicSmp (fsaeadHeaderIface ℓ Pt))) := by
  have hw0 := pos_of_ramWordWindow hWin
  unfold DFPkgFs
  exact (dummyFig8SmDFRed_dfSimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) n q
    (fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat) (capMax := outerPrimCap ℓ)
      hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n)
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
    (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
    (outerDFQinOf Pt ℓ w n) (outerDFQinOf_valFitsW hWin hℓ hW) q).mono_bounds
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

end Computational.Proofs.WordRAM.Session.OuterDFFsHooksSOK
