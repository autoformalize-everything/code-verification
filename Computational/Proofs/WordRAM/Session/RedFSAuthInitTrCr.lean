/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthReach  -- proof-setup: allow-public-import FsAuthReach, fsAuthRInitPred, RouterRInv, LocalRouterIn, LocalRouterOut, and RouterQueryCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly, noOpExpr, SrcROutOK, and RedFSAuth4ArmCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstSrcOK and liftReE appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import PrimQueryBnd, PrimAnsOk, and FitsBytesHead appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire
public import Computational.Proofs.WordRAM.Session.AutoSessRestRedFs  -- proof-setup: allow-public-import FsSig, FsOO, FsHsRaw, FsVpRaw, FsGsRaw, FsRecRaw, FsAnsPred, FsSiteD, and fsMultiBnd appear in exported signatures

/-!
# `#47 redFSAuth` `init`, `.tr`, & `.cr` Arm Discharges (`Session/RedFSAuthInitTrCr`, C7B-FS)

**Not trusted.** Discharges `hInit` (`initFSMultiBucketAuthEStateC`) and `hTrCr` (`.tr` and `.cr`
arms) of `RedFSAuthReach.redFSAuth4ArmCert_of_arms`, parametric over `RouterQueryCert`, at the
concrete `sessDynKit` + `fsQC` + `fsCertAns` hooks.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (Header healEpoch)
open CryptoVerification.E2E (Bytes idsOf vecU8)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif BV256 Comp Env Expr IdKey Iface Ops PlainT PtT Sig Ty
  UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig ckaStT fig8CtOfV
  fig8HdrT fig8SmCodec fsRecvStT fsSendStOfV fsSendStT fsaeadHeaderIface lctOfV lctT lpubOfV
  lpubT lpubV partyToBool)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (anyExtMultiBucketVRE
  fsMultiBucketAuthFsSendC fsMultiBucketAuthRevealC fsMultiBucketAuthStartSendC
  hooksFSMultiBucketAuthC initFSMultiBucketAuthEStateC lookupMultiBucketFC mbHsBook mbHsCache
  mbHsEmptyE mbHsGetBookAt mbHsLfWin mbHsMk mbHsSessionsTbl mbHsSetBookAt mbHsSetCache
  mbHsSetSessionsAt mbHsSetTableAt mbHsTableTbl postLeakBucketE rangeListBucketC
  redFSAuthMultiBucketProg regSessMultiBucketE regSessOptMultiBucketE rootFSMultiBucketAuthC
  sessionsAppendOneBucketE unliftMultiBucketEntryE unliftMultiBucketVRE validGuessBucketParAuthE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length encode_sum_inl
  encode_sum_inr)
open Computational.Proofs.ReductionDsl.Fig8Atomic (fsSendExpr lpubOfV_lpubV)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 evalEnvMap
  evalEnvMap_liftEnv1 evalEnvMap_liftEnvFst exprWk1 fsMultiPureAuxBundle liftEnv1 liftEnvFst
  routerQueryMacro routerStTy toFsTag)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length fsSendExpr_core
  optPtPred pureOpSite valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsQC_cs_XQ_le fsQC_tr_XQ_le)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_ret)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8XI fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (eval_maxN eval_maxOptE
  exprFitsW_boolEq exprFitsW_cCompSetE exprFitsW_cLeakE exprFitsW_healedByE exprFitsW_isSomeE
  exprFitsW_ltOptE exprFitsW_maxN exprFitsW_orE exprFitsW_pGet exprFitsW_pSet exprFitsW_sendsInE
  exprFitsW_validGuessE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_add liftReE_bool
  liftReE_caseOpt liftReE_fst liftReE_inl liftReE_inr liftReE_ite liftReE_letE liftReE_nat
  liftReE_pair liftReE_snd liftReE_some liftReE_tset liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimAnsOk PrimQueryBnd
  ckaInitAExpr_ok ckaInitBExpr_ok ckaSendExpr_ok defaultEExpr_ok fitsBytesHead_bytes
  fitsBytesHead_io fsInitRecvExpr_ok fsInitSendExpr_ok lamIExpr_ok primAnsOk_of_sessWireAnsA
  prngInitExpr_ok prngUpExpr_ok qb_bytesLit1_le qb_pbytesLit32_le qb_pkOfPbytes_le qb_u32Lit0_le
  qb_u8Lit_le valFitsW_pt)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_succ env_get_zero
  exprFitsW_of_isWireOnly exprWork_of_noOpExpr isWireOnly isWireOnly_liftEnv1 isWireOnly_liftEnvFst
  liftQFree_of_noOpExpr noOpExpr noOpExpr_of_isWireOnly rangeListBucketC_substOK
  sessDynKit_ws_eq_6)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire (SubstSrcOK.caseOpt_src
  SubstSrcOK.ret_noOp SubstSrcOK.ret_src primQueryBnd_fsQC)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (FsMultiCkaRed RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (SrcROutOK encode_fsSendSt_length
  encode_nat_length_le_of_lt_pow encode_opt_fig8Ct_length_eq encode_opt_lct_length_eq
  encode_opt_partyState_le_fig8CrCap_of_vSLen encode_option_length_le encode_option_some_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (FsAuthReach FsAuthStTy LocalRouterIn
  LocalRouterOut SubstSrcOK.query_router_noOp SubstSrcOK.sample_bv256_fsMulti
  SubstSrcOK.sample_pt_fsMulti envInitTop2 envTop3 fig8Qin_tr_unpack fsAuthCapIn fsAuthCapK
  fsAuthRInitPred fsMultiCodEq fsMultiDomEq isWireOnly_envInitTop2 isWireOnly_envTop3
  mkHandle5Arm_cr_substOK mkHandle5Arm_tr_substOK)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterStInv fits_maxWNat
  le_maxWNat_of_fits lpubShp maxWNat ofCaps)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.AutoSessRestRedFs (FsAnsPred FsGsRaw FsHsRaw
  FsOO FsRecRaw FsSig FsSiteD FsVpRaw eval_cGsMk eval_cGsMk_fields eval_cons_aux
  eval_ite_aux eval_letE_aux eval_mbHsGetBookAt_none eval_mbHsGetBookAt_some
  eval_mbHsSetBookAt eval_pair_aux eval_some_aux exprFitsW_cGsMk exprFitsW_mbHsGetBookAt
  fits_const_le fsMapSamp fsMultiBnd liftReE_pureAux_op mkFsBundle pbaTableLookupE_ok
  sBind sCaseOpt sCaseSum sExPre sFalse sIte sNoOp sRet sWithFits sWithFitsConseq
  sessionsIdxOfBucketE_ok sessionsLenBucketE_ok sessionsMemBucketE_ok)

attribute [local irreducible]
  Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro

/-! ## §1. Env Helpers & Transparent Hook Abbreviations -/

@[simp] private theorem env_cons_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x :=
  (env_get_zero _).trans (envHd_cons _ _)

@[simp] private theorem env_cons_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get (.succ v) = ρ.get v :=
  (env_get_succ _ _).trans (congrArg (Env.get · v) (envTl_cons _ _))

local macro "unroll_env" : tactic =>
  `(tactic| repeat first | rw [evalEnvMap_liftEnv1] | rw [evalEnvMap_liftEnvFst])

local macro "unroll_env_at" h:ident : tactic =>
  `(tactic| repeat first | rw [evalEnvMap_liftEnv1] at $h:ident | rw [evalEnvMap_liftEnvFst] at $h:ident)

local macro "cpa_eval" : tactic =>
  `(tactic| simp only [compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.v4, Expr.v5, Expr.v6, mapVarAux, env_cons_get_zero, env_cons_get_succ])

local macro "cpa_eval_at" h:ident : tactic =>
  `(tactic| simp only [compilePureAuxExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.v4, Expr.v5, Expr.v6, mapVarAux, env_cons_get_zero, env_cons_get_succ] at $h:ident)

private abbrev sIdxCapOf (q qep' : ℕ) : ℕ := (q + 1) * (qep' + 2) + (q + 1) + 1
private abbrev maxAccCapOf (q : ℕ) : ℕ := max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat

private abbrev e1 {S : Sig} {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: Γ)) :=
  envHd (envTl ρ)
private abbrev e2 {S : Sig} {a b c : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: c :: Γ)) :=
  envHd (envTl (envTl ρ))
private abbrev e3 {S : Sig} {a b c d : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: Γ)) :=
  envHd (envTl (envTl (envTl ρ)))

/-- Transparent shorthand for the concrete `sessDynKit … fsQC` dynamic cost site map. -/
noncomputable abbrev FsAuthWd (ℓ n q : ℕ) {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :=
  (sessDynKit hWin.1 hWin.2 RAMMacros.none
    (A := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
    (fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) (pos_of_ramWordWindow hWin)
      hLawfulPt C K Dh encPt encT decT lam)
    (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n q)).W

/-- Transparent shorthand for a single `handle`-arm `SubstOK` obligation at `tq` and budget `xS`. -/
abbrev FsAuthHandleGoal (ℓ n q : ℕ) {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t k xS : ℕ)
    (tq : (Fig8G Pt ℓ).Domain) : Prop :=
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
  let Wd := FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam
  let B0 := (q + 1) * (maxForwardJumps + 1)
  let sIdx := (q + 1) * (t - healEpoch tL) + j
  let qR := min (2 * q) (q + 2)
  let idOf := idsOf idA idB
  let gMain := decide (j = 0)
  let par := decide (Party.senderOf t == .A)
  let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
  let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
    redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
  let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
  let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
  let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
    (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
        (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
          (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
  SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
    (fun ρ =>
      FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
        (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
      (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
        (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
      (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
    (Comp.wkTop3 (compilePureAuxComp M R.handle))
    (fun _ v =>
      FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
        ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
      SrcROutOK (ℓ := ℓ) (Pt := Pt)
        (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
        tq v.1.1) xS

/-! ## §2. Concrete `fsQC` & `fsCertAns` `PrimAnsOk` & `fsSendExpr` -/

section FsQCOps

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "SReI(" h ")" =>
  reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w h)
local notation "WD(" h ")" =>
  SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (SReI(h))
local notation "PSite" => pureOpSite C K Dh encPt encT decT lam

theorem primAnsOk_fsCertAns {n q : ℕ} (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    PrimAnsOk C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
      ((18 * ℓ + 2 ^ 14) / 9) ((18 * ℓ + 2 ^ 14) / 9) :=
  let h := primAnsOk_of_sessWireAnsA (ℓ := ℓ) (w := w) (cap := 18 * ℓ + 2 ^ 14)
    C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt) hw0
  ⟨h.aesEnc_len, h.sigEnc_len⟩

private theorem bits_le_succ (n : ℕ) : ReductionDsl.bits n ≤ n + 1 := by
  dsimp only [ReductionDsl.bits]; by_cases hn : n = 0
  · subst hn; simp
  · have := Nat.pow_log_le_self 2 hn; have := Nat.lt_two_pow_self (n := Nat.log 2 n); omega

private theorem dummyKey_vecU8_len :
    (vecU8 CryptoGames.Ratchet.LibsignalInst.dummyKey.bytes).length = 32 := by
  simp [vecU8, CryptoVerification.E2E.toU8,
    CryptoGames.Ratchet.LibsignalInst.dummyKey.bytes.toList_length]

private theorem qb_u32OfNat_w192 (hWin : RAMWordWindow w) {Wd : WD(pos_of_ramWordWindow hWin)}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) Wd)
    {n : ℕ} (hn : Fits w n) : Wd.f (PSite .u32OfNat) n ≤ 5000 := by
  have hn192 : n < 2 ^ 192 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hWin.2)
  have hbt : ReductionDsl.bits n ≤ 192 := by
    dsimp only [ReductionDsl.bits]; by_cases h0 : n = 0
    · subst h0; simp
    · have := Nat.log_lt_of_lt_pow h0 hn192; omega
  have h := qb.ok_pure .u32OfNat n
  rw [show (atomicPureOps ℓ Pt).cost .u32OfNat = 1 from rfl,
    show compSz ℓ Pt w .u32OfNat n = ReductionDsl.bits n / 256 + 2 from rfl] at h
  rw [show ReductionDsl.bits n / 256 = 0 by omega] at h; exact h.trans (by omega)

private theorem qb_bytesLen_le {hw0 : 0 < w} {Wd : WD(hw0)}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {capRaw : ℕ}
    (raw : List (BitVec 8)) (hr : raw.length ≤ capRaw) :
    Wd.f (PSite (.bytesLen 32)) raw ≤ 1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 20000 := by
  have h := qb.ok_pure (.bytesLen 32) raw; have hbl := bits_le_succ raw.length
  rw [show (atomicPureOps ℓ Pt).cost (.bytesLen 32) = 8 from rfl,
    show compSz ℓ Pt w (.bytesLen 32) raw =
      ((raw.length + 31) / 32 + 1) + (ReductionDsl.bits raw.length / 256 + 1) from rfl] at h
  exact h.trans (by omega)

private theorem qb_bytesTake_le {hw0 : 0 < w} {Wd : WD(hw0)}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {capRaw : ℕ}
    (n : ℕ) (raw : List (BitVec 8)) (hn : n ≤ capRaw) (hr : raw.length ≤ capRaw) :
    Wd.f (PSite (.bytesTake 32)) (n, raw) ≤
      1377 * (2 * (capRaw / 32)) + 1377 * (capRaw / 256) + 60000 := by
  have h := qb.ok_pure (.bytesTake 32) (n, raw); have hbt := bits_le_succ n
  have htlen : (raw.take n).length ≤ capRaw := (List.length_take_le' n raw).trans hr
  rw [show (atomicPureOps ℓ Pt).cost (.bytesTake 32) = 33 from rfl,
    show compSz ℓ Pt w (.bytesTake 32) (n, raw) =
      (1 + (ReductionDsl.bits n / 256 + 1) + ((raw.length + 31) / 32 + 1)) +
      (((raw.take n).length + 31) / 32 + 1) from rfl] at h
  exact h.trans (by omega)

private theorem qb_bytesDrop_le {hw0 : 0 < w} {Wd : WD(hw0)}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {capRaw : ℕ}
    (n : ℕ) (raw : List (BitVec 8)) (hne : n = raw.length - 8) (hr : raw.length ≤ capRaw) :
    Wd.f (PSite (.bytesDrop 32)) (n, raw) ≤
      1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 60000 := by
  have h := qb.ok_pure (.bytesDrop 32) (n, raw)
  have hn : n ≤ capRaw := by rw [hne]; exact (Nat.sub_le _ _).trans hr
  have hbt := bits_le_succ n
  have hdlen : (raw.drop n).length ≤ 8 := by rw [List.length_drop, hne]; omega
  rw [show (atomicPureOps ℓ Pt).cost (.bytesDrop 32) = 33 from rfl,
    show compSz ℓ Pt w (.bytesDrop 32) (n, raw) =
      (1 + (ReductionDsl.bits n / 256 + 1) + ((raw.length + 31) / 32 + 1)) +
      (((raw.drop n).length + 31) / 32 + 1) from rfl] at h
  exact h.trans (by omega)

private theorem qb_bytesTakeK8_le {hw0 : 0 < w} {Wd : WD(hw0)}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (bs : List (BitVec 8)) (hbs : bs.length ≤ 8) :
    Wd.f (PSite (.bytesTakeK 32 8)) bs ≤ 62000 := by
  have h := qb.ok_pure (.bytesTakeK 32 8) bs
  have htlen : (bs.take 8).length ≤ 8 := List.length_take_le 8 bs
  rw [show (atomicPureOps ℓ Pt).cost (.bytesTakeK 32 8) = 40 from rfl,
    show compSz ℓ Pt w (.bytesTakeK 32 8) bs =
      ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) from rfl] at h
  exact h.trans (by omega)

private theorem qb_bytesToU64Le_le {hw0 : 0 < w} {Wd : WD(hw0)}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (bs : List (BitVec 8)) (hbs : bs.length ≤ 8) :
    Wd.f (PSite .bytesToU64Le) bs ≤ 17000 := by
  have h := qb.ok_pure .bytesToU64Le bs
  rw [show (atomicPureOps ℓ Pt).cost .bytesToU64Le = 8 from rfl,
    show compSz ℓ Pt w .bytesToU64Le bs = ((bs.length + 31) / 32 + 1) + 1 from rfl] at h
  exact h.trans (by omega)

/-- **`fsSendExpr` (`CKAOp.fsSend`)** valid across all `w ∈ [64, 192]` under `Fits w (ss.2 + 1)`. -/
private theorem fsSendExpr_of_primQueryBnd (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (SReI(pos_of_ramWordWindow hWin))} {Wd : WD(pos_of_ramWordWindow hWin)}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) Wd)
    (pa : PrimAnsOk C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) A
      ((18 * ℓ + 2 ^ 14) / 9) ((18 * ℓ + 2 ^ 14) / 9)) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
        let (ss, _, pub, _) := envHd ρ
        Fits w (ss.2 + 1) ∧ pub.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧
        optBytesLen pub.2.2.2 ≤ 4 * ℓ + 2 ^ 17)
      (liftReE C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (fsSendExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ res => res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ (18 * ℓ + 2 ^ 14) / 9)
      ((2 * qb.qHmac1 + 20000) +
        (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
          (qb.qSigEncSlope * ((18 * ℓ + 2 ^ 14) / 9 + (4 * ℓ + 2 ^ 17) + (4 * ℓ + 2 ^ 17)) +
            qb.qSigEncBase) + 1377 * (6 * (((18 * ℓ + 2 ^ 14) / 9) / 32)) + 260000)) := by
  let rawCap : ℕ := (18 * ℓ + 2 ^ 14) / 9; let pqB : ℕ := 4 * ℓ + 2 ^ 17
  have hHead : FitsBytesHead w ℓ (max (rawCap + pqB + pqB) rawCap) := by
    unfold FitsBytesHead; have hw192 : w ≤ 192 := hWin.2
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) hWin.1)
    rw [Nat.max_eq_left (by omega)]
    exact lt_of_le_of_lt (Nat.mul_le_mul (show 16 * w ≤ 16 * 192 by omega) le_rfl)
      (by dsimp only [rawCap, pqB]; omega)
  exact (fsSendExpr_core hWin.1 (PtPre := fun _ => True) (IdxPre := fun _ => True)
    (pqCap := pqB) (adCap := pqB) (ctCap := rawCap) (rawCap := rawCap)
    (bSigEnc := qb.qSigEncSlope * (rawCap + pqB + pqB) + qb.qSigEncBase)
    (fitsBytesHead_bytes hWin.1 hHead (by omega)) (fitsBytesHead_bytes hWin.1 hHead (by omega))
    (fitsBytesHead_io hHead (by have := Nat.min_le_right (w / 256) ((rawCap + 1) / 256); omega))
    (qb_bytesLit1_le qb _) (qb_bytesLit1_le qb _) (fun k s hs => qb.ok_hmac1 k s hs.le)
    (qb_u32Lit0_le qb) (fun x => qb.ok_derive x) (fun x => qb.ok_aesEnc x)
    (fun x ct hy => pa.aesEnc_len x ct hy)
    (qb_pbytesLit32_le qb _ dummyKey_vecU8_len) (qb_pkOfPbytes_le qb _ dummyKey_vecU8_len)
    (fun p _ => qb.ok_ptEnc p) (qb_u8Lit_le qb currentVersion)
    (fun _ hn _ => qb_u32OfNat_w192 hWin qb hn)
    (fun hdr ct pq ad? idS idR mk hct hpq had => (qb.ok_sigEnc hdr ct pq ad? idS idR mk).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hct hpq) had)) _))
    (fun x raw hy => pa.sigEnc_len x raw hy)
    (fun raw hr => qb_bytesLen_le qb raw hr) (fun n raw hn hr => qb_bytesTake_le qb n raw hn hr)
    (fun n raw hne hr => qb_bytesDrop_le qb n raw hne hr)
    (fun bs hbs => qb_bytesTakeK8_le qb bs hbs)
    (fun bs hbs => qb_bytesToU64Le_le qb bs hbs)).conseq
    (fun ρ h => by
      rcases ρ with _ | ⟨⟨_, ⟨_, t?⟩, _, _⟩, _⟩
      exact ⟨h.1, trivial, by cases t? <;> trivial, h.2.1, h.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (by
      have : 4 * (rawCap / 256) ≤ rawCap / 32 := by omega
      dsimp only [rawCap, pqB]; omega)

end FsQCOps

/-! ## §3. Shared Multi-Bucket Helper Certificates -/

section MultiBucketHelpers

abbrev FsMultiSig (ℓ : ℕ) (Pt : Type) : Sig := FsSig ℓ Pt
abbrev FsMultiOps (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (B0 : ℕ) : Ops (FsMultiSig ℓ Pt) := FsOO ℓ Pt C Dh encPt encT idOf lam B0
abbrev FsMultiHsRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) := FsHsRaw ℓ Pt
abbrev FsAuthHsTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := mapTy (fSortCKA ℓ Pt) (FsHsRaw ℓ Pt)
abbrev FsAuthVpRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) := FsVpRaw ℓ Pt
abbrev FsAuthVpTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := mapTy (fSortCKA ℓ Pt) (FsVpRaw ℓ Pt)

/-- Hook-state structural invariant mirroring `FsAuthReach.{cache_ok, tbl_len, sess_len, book_ok}`. -/
@[expose] def MbHsInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (sIdxCap tblCap sessCap bkCap : ℕ) (hs : (FsAuthHsTy ℓ Pt).denote) : Prop :=
  (∀ e ce sIdx, hs.1 e = some ce → ce.2.2.2 = some sIdx → sIdx ≤ sIdxCap) ∧
  (∀ e, (hs.2.1 e).length ≤ tblCap) ∧
  (∀ e, (hs.2.2.1 e).length ≤ sessCap) ∧
  (∀ sIdx bk, hs.2.2.2.1 sIdx = some bk →
    bk.2.1 ≤ bkCap ∧ bk.2.2.length ≤ bkCap ∧
    ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)

theorem MbHsInv.empty {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (sIdxCap tblCap sessCap bkCap : ℕ) :
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap
      (fun _ => none, fun _ => [], fun _ => [], fun _ => none, false) :=
  ⟨(fun _ _ _ h => by cases h), (fun _ => Nat.zero_le _),
   (fun _ => Nat.zero_le _), (fun _ _ h => by cases h)⟩

theorem MbHsInv.mono {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {sIdxCap tblCap sessCap bkCap tblCap' sessCap' bkCap' : ℕ}
    (ht : tblCap ≤ tblCap') (hs : sessCap ≤ sessCap') (hb : bkCap ≤ bkCap')
    {h : (FsAuthHsTy ℓ Pt).denote}
    (hh : MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap h) :
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap' sessCap' bkCap' h :=
  ⟨hh.1, fun e => (hh.2.1 e).trans ht, fun e => (hh.2.2.1 e).trans hs,
   fun sIdx bk hbk =>
     let ⟨b1, b2, b3⟩ := hh.2.2.2 sIdx bk hbk; ⟨b1.trans hb, b2.trans hb, b3⟩⟩

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}

local notation "RSt" => routerStTy ℓ Pt
local notation "HsT" => FsHsRaw ℓ Pt
local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FsOps(" B0 ")" => FsOO ℓ Pt C Dh encPt encT idOf lam B0
local notation "Bnd(" qep' "," qR "," B0 ")" =>
  fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
local notation "MSamp(" qep' "," qR "," B0 ")" => fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
local notation "RQImpl(" st "," la "," sIdx "," qR ")" =>
  routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) st la sIdx qR
local notation "LReE" => liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation "FsAns" => FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0
local notation "FsSD" => FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0
local notation "MbInv" => MbHsInv (ℓ := ℓ) (Pt := Pt)
local notation "MCtx(" Γ ")" => mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ
local notation "MT(" t ")" => mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t

private theorem sRetL {Ans : FsAns} {Wd : FsSD} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr FOps Γ t) (hno : noOpExpr e = true)
    (hf : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SessOK w (aEnc ℓ Pt) Ans Wd P (LReE e) Q 0 :=
  SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) e
    (liftQFree_of_noOpExpr _ hno) hf hq
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hno ρ))

/-- Shared post-argument-packing `SubstSrcOK` body of `lookupMultiBucketFC`. -/
theorem lookupMultiBucketFC_body_ok (hw64 : 64 ≤ w) {Ans : FsAns} {Wd : FsSD}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Bbv : ℕ} (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv)
    (stage la : Bool) (sIdx qep' qR B0 L : ℕ) (hL : Fits w L)
    {sIdxCap tblCap sessCap bkCap : ℕ} (hTblFit : Fits w (tblCap + 1))
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true)
    {P1 : Env (.prod (MT(.prod HsT (.prod .nat (.base .i)))) RSt :: Δ) → Prop}
    {rTarget : Env (.prod (MT(.prod HsT (.prod .nat (.base .i)))) RSt :: Δ) → (RSt).denote}
    (hP1 : ∀ ρ1, P1 ρ1 → MbInv sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1 ∧
      (envHd ρ1).2 = rTarget ρ1) :
    let M := Bnd(qep', qR, B0)
    let tupT : Ty (FsSig ℓ Pt) := .prod HsT (.prod .nat (.base .i))
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M (MSamp(qep', qR, B0)) (RQImpl(stage, la, sIdx, qR))
      (Γ := tupT :: Γ) (liftEnvFst envMap) (.snd (.var .zero)) P1
      (.caseOpt (CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaTableLookupE L
          (.tget (mbHsTableTbl (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0)))
        (.bind (.sample CKASamp.k .unit)
          (.ret (.pair .v0 (mbHsSetTableAt (.fst .v1) (.fst (.snd .v1))
            (.cons (.pair (.snd (.snd .v1)) .v0)
              (.tget (mbHsTableTbl (.fst .v1)) (.fst (.snd .v1))))))))
        (.ret (.pair .v0 (.fst .v1))))
      (fun ρ1 v => MbInv sIdxCap (tblCap + 1) sessCap bkCap v.1.2 ∧ v.2 = rTarget ρ1)
      (L * qb.qPtEq + Bbv) := by
  intro M tupT
  have henv1 := isWireOnly_liftEnvFst (a := MT(tupT)) (rStTy := RSt) henv
  have hLookup := pbaTableLookupE_ok (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (idOf := idOf) (hw0 := hw0) (Ans := Ans) (Wd := Wd) (B0 := B0)
    (sampM := M.sampMacro) (queryM := M.queryMacro) hL qb (Γ := tupT :: Γ) (P := fun _ => True)
    (.tget (mbHsTableTbl (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))
    (sNoOp (M := M) (A := Ans) (Wd := Wd) _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
    (sNoOp (M := M) (A := Ans) (Wd := Wd) _ rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
  refine (SubstSrcOK.caseOpt_src (M := M) (mapSamp := MSamp(qep', qR, B0))
    (qImpl := RQImpl(stage, la, sIdx, qR)) (Γ := tupT :: Γ) (rExpr := .snd (.var .zero))
    (Bn := Bbv) (Bs := 0) henv1 hLookup (fun _ _ => trivial) (fun _ _ _ _ => trivial) ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · refine sBind (M := M)
      (SubstSrcOK.sample_bv256_fsMulti stage la sIdx qep' qR B0 (Γ := tupT :: Γ)
        (liftEnvFst envMap) (.snd (.var .zero)) rfl
        (fun _ _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ rfl _) .k
        (Or.inr (Or.inr (Or.inr rfl))) (fun _ _ _ => ⟨hBv, fun y _ => valFitsW_bv256 hw64 y⟩)
        (fun ρ' v => v.2 = (envHd ρ').2) (fun ρ' _ _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl) rfl)
      (sRet (M := M) (isWireOnly_liftEnvFst henv1) rfl rfl
        (fun ρ'' hp'' _ => by
          rcases ρ'' with _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨h0, t0, _⟩, _⟩, _⟩⟩
          dsimp only [M, fsMultiBnd, fsMultiPureAuxBundle] at *; unroll_env
          exact ⟨trivial, trivial, ⟨⟨trivial, trivial,
            ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
              fits_mono (Nat.succ_le_succ ((hP1 _ hp''.1.1).1.2.1 t0)) hTblFit⟩⟩,
            trivial, trivial, trivial⟩⟩)
        (fun ρ'' hp'' => by
          rcases ρ'' with _ | ⟨⟨_, _⟩, _ | ⟨⟨⟨h0, t0, _⟩, _⟩, _⟩⟩
          obtain ⟨hInv0, hr0⟩ := hP1 _ hp''.1.1
          refine ⟨⟨hInv0.1, fun e => ?_, hInv0.2.2.1, hInv0.2.2.2⟩, hp''.2.trans hr0⟩
          dsimp only [M, fsMultiBnd, fsMultiPureAuxBundle, mbHsSetTableAt, mbHsMk, mbHsCache,
            mbHsTableTbl, mbHsSessionsTbl, mbHsBook, mbHsLfWin] at *
          unroll_env; cpa_eval
          change (if e = t0 then _ :: h0.2.1 t0 else h0.2.1 e).length ≤ tblCap + 1
          split_ifs
          · exact Nat.succ_le_succ (hInv0.2.1 _)
          · exact (hInv0.2.1 e).trans (Nat.le_succ _))) (Nat.add_zero _).le
  · exact sRet (M := M) (isWireOnly_liftEnv1 henv1) (rExpr := (Expr.var (.succ .zero)).snd) rfl rfl
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ'' hp'' => by
        rcases ρ'' with _ | ⟨_, _ | ⟨⟨⟨_, _, _⟩, _⟩, _⟩⟩
        obtain ⟨hInv0, hr0⟩ := hP1 _ hp''.1
        exact ⟨hInv0.mono (Nat.le_succ _) le_rfl le_rfl, hr0⟩)

theorem lookupMultiBucketFC_ok (hw64 : 64 ≤ w) {Ans : FsAns} {Wd : FsSD}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (stage la : Bool) (sIdx qep' qR B0 L : ℕ) (hL : Fits w L)
    {sIdxCap tblCap sessCap bkCap : ℕ} (hTblFit : Fits w (tblCap + 1))
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u) (rExpr : Expr FOps Δ RSt)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hr : isWireOnly rExpr = true)
    (hE : Expr (FsOps(B0)) Γ HsT) (tE : Expr (FsOps(B0)) Γ .nat) (ikE : Expr (FsOps(B0)) Γ (.base .i))
    {P : Env Δ → Prop} (hhNo : noOpExpr hE = true) (htNo : noOpExpr tE = true) (hiNo : noOpExpr ikE = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) (.pair hE (.pair tE ikE)))
        (evalEnvMap envMap ρ))
    (hInv : ∀ ρ, P ρ →
      MbInv sIdxCap tblCap sessCap bkCap
        ((compilePureAuxExpr (Bnd(qep', qR, B0)) hE).eval (evalEnvMap envMap ρ))) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd (Bnd(qep', qR, B0)) (MSamp(qep', qR, B0))
      (RQImpl(stage, la, sIdx, qR)) (Γ := Γ) envMap rExpr P
      (lookupMultiBucketFC L hE tE ikE)
      (fun ρ v => MbInv sIdxCap (tblCap + 1) sessCap bkCap v.1.2 ∧ v.2 = rExpr.eval ρ)
      (L * qb.qPtEq + 6) := by
  dsimp only [lookupMultiBucketFC]
  refine sBind (M := Bnd(qep', qR, B0))
    (sRet (M := Bnd(qep', qR, B0)) henv hr (by simp [noOpExpr, hhNo, htNo, hiNo]) hFit
      (Q := fun ρ (v : ((FsAuthHsTy ℓ Pt).denote × ℕ × Pt) × (RSt).denote) =>
        MbInv sIdxCap tblCap sessCap bkCap v.1.1 ∧ v.2 = rExpr.eval ρ)
      (fun ρ hp => ⟨hInv ρ hp, rfl⟩))
    (lookupMultiBucketFC_body_ok hw64 qb hWs stage la sIdx qep' qR B0 L hL hTblFit envMap henv
      (rTarget := fun ρ1 => rExpr.eval (envTl ρ1)) (fun _ h => h.2)) (Nat.zero_add _).le

private theorem foldr_cons_singleton {α : Type} (ik : α) :
    ∀ (xs : List α), xs.foldr (fun x acc => x :: acc) [ik] = xs ++ [ik]
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (foldr_cons_singleton ik xs)

/-- Polymorphic `regSessMultiBucketE` certificate over any `mkFsBundle` and argument budgets. -/
theorem regSessMultiBucketE_mkFs_ok (hw64 : 64 ≤ w) {Ans : FsAns} {Wd : FsSD}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (q qep' B0 L Bik : ℕ) (gMain : Bool) (tL : Option ℕ)
    (hLq : L ≤ q + 1) (hL1 : Fits w (L + 1)) (hTH : Fits w (healEpoch tL))
    {sIdxCap tblCap sessCap bkCap : ℕ}
    (hsIdxCap : (q + 1) * (qep' + 2) + (q + 1) + 1 ≤ sIdxCap) (hsIdxFit : Fits w sIdxCap)
    {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) → Comp FOps I₂ [MT(I₁.smp.sDom s), .prod IdKey IdKey] MT(I₁.smp.sTy s))
    (queryM : (g : I₁.Tag) → Comp FOps I₂ [MT(I₁.dom g), .prod IdKey IdKey] MT(I₁.cod g))
    {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx(Γ)) → Prop}
    (hE : Expr (FsOps(B0)) Γ HsT) (tE : Expr (FsOps(B0)) Γ .nat) (ikE : Expr (FsOps(B0)) Γ (.base .i))
    (hh : SessOK w (aEnc ℓ Pt) Ans Wd P
      (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) hE))
      (fun _ hv => MbInv sIdxCap tblCap sessCap bkCap hv) 0)
    (ht : SessOK w (aEnc ℓ Pt) Ans Wd P
      (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) tE))
      (fun _ tv => tv ≤ qep' + 2) 0)
    (hik : SessOK w (aEnc ℓ Pt) Ans Wd P
      (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) ikE))
      (fun _ _ => True) Bik) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM)
        (regSessMultiBucketE L gMain tL hE tE ikE)))
      (fun _ (res : ℕ × (FsAuthHsTy ℓ Pt).denote) =>
        res.1 ≤ sIdxCap ∧ MbInv sIdxCap tblCap (sessCap + 1) bkCap res.2)
      (Bik + 2 * L * qb.qPtEq) := by
  let M := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
  have hL : Fits w L := fits_mono (Nat.le_succ L) hL1
  have hOffFit : Fits w (if gMain then 0 else 1) := by cases gMain <;> exact fits_const_le hw64 (by norm_num)
  have hArg := (liftReE_pair hh (liftReE_pair ht hik)).conseq
    (Q' := fun _ (v : (FsAuthHsTy ℓ Pt).denote × ℕ × Pt) =>
      MbInv sIdxCap tblCap sessCap bkCap v.1 ∧ v.2.1 ≤ qep' + 2) (B' := Bik)
    (fun _ h => h) (fun _ _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩) (by omega)
  dsimp only [regSessMultiBucketE, compilePureAuxExpr]
  refine (liftReE_letE (Qb := fun _ (res : ℕ × (FsAuthHsTy ℓ Pt).denote) =>
      res.1 ≤ sIdxCap ∧ MbInv sIdxCap tblCap (sessCap + 1) bkCap res.2) hArg ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) le_rfl
  let P₁ : Env (MCtx(.prod HsT (.prod .nat (.base .i)) :: Γ)) → Prop :=
    fun ρ' => P (envTl ρ') ∧ MbInv sIdxCap tblCap sessCap bkCap (envHd ρ').1 ∧ (envHd ρ').2.1 ≤ qep' + 2
  have hSesOk := sNoOp (M := M) (A := Ans) (Wd := Wd) (P := P₁) (Q := fun _ _ => True)
    (.tget (mbHsSessionsTbl (.fst .v0)) (.fst (.snd .v0))) rfl
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
  have hIkOk := sNoOp (M := M) (A := Ans) (Wd := Wd) (P := P₁) (Q := fun _ _ => True)
    (.snd (.snd .v0)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hMem := sessionsMemBucketE_ok (Ans := Ans) (Wd := Wd) (B0 := B0)
    (sampM := sampM) (queryM := queryM) hL qb _ _ hSesOk hIkOk
  have hMulSub : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (LReE (.mulK L (.sub (.fst (.snd (.var .zero))) (.nat (healEpoch tL)))))
      (fun _ m => m ≤ (q + 1) * (qep' + 2)) 0 :=
    sRetL _ rfl
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨⟨_, _, _⟩, _⟩
        exact ⟨hL, ⟨trivial, hTH⟩,
          fits_mono ((Nat.mul_le_mul hLq ((Nat.sub_le _ _).trans hp'.2.2)).trans (by omega)) hsIdxFit⟩)
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨⟨_, _, _⟩, _⟩; exact Nat.mul_le_mul hLq ((Nat.sub_le _ _).trans hp'.2.2))
  have hOffE : SessOK w (aEnc ℓ Pt) Ans Wd P₁ (LReE (.nat (if gMain then 0 else 1)))
      (fun _ o => o ≤ 1) 0 :=
    sRetL _ rfl (fun _ _ _ => hOffFit) (fun _ _ _ => by dsimp only [Expr.eval]; cases gMain <;> simp)
  have mkIdxSum : ∀ {eB : Expr FOps _ .nat} {Bb : ℕ},
      SessOK w (aEnc ℓ Pt) Ans Wd P₁ (LReE eB) (fun _ b => b ≤ L) Bb →
      SessOK w (aEnc ℓ Pt) Ans Wd P₁
        (LReE (.add (.add (.mulK L (.sub (.fst (.snd (.var .zero))) (.nat (healEpoch tL)))) eB)
          (.nat (if gMain then 0 else 1)))) (fun _ s => s ≤ sIdxCap) Bb := fun hB =>
    (liftReE_add ((liftReE_add hMulSub hB (fun _ _ _ _ ha hb => fits_mono
        ((Nat.add_le_add ha (hb.trans hLq)).trans ((Nat.le_succ _).trans hsIdxCap)) hsIdxFit)).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, ha, hb, hy⟩ => hy ▸ Nat.add_le_add ha (hb.trans hLq))
      (Nat.zero_add _).le) hOffE
      (fun _ _ _ _ ha hb => fits_mono ((Nat.add_le_add ha hb).trans hsIdxCap) hsIdxFit)).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, ha, hb, hy⟩ => hy ▸ (Nat.add_le_add ha hb).trans hsIdxCap)
      (Nat.add_zero _).le
  have hBrTrue := (liftReE_pair
    (mkIdxSum (sessionsIdxOfBucketE_ok (Ans := Ans) (Wd := Wd) (B0 := B0)
      (sampM := sampM) (queryM := queryM) hL qb _ _ hSesOk hIkOk))
    (sRetL (P := P₁) (Q := fun _ h => MbInv sIdxCap tblCap (sessCap + 1) bkCap h) (.fst (.var .zero))
      rfl (fun _ _ _ => trivial)
      (fun ρ' hp' _ => by rcases ρ' with _ | ⟨⟨_, _, _⟩, _⟩; exact hp'.2.1.mono le_rfl (Nat.le_succ _) le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
  have hH1 : SessOK w (aEnc ℓ Pt) Ans Wd P₁
      (LReE (compilePureAuxExpr M (mbHsSetSessionsAt (.fst .v0) (.fst (.snd .v0))
        (sessionsAppendOneBucketE L (.tget (mbHsSessionsTbl (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))))))
      (fun _ h => MbInv sIdxCap tblCap (sessCap + 1) bkCap h) 0 := by
    refine sNoOp (M := M) _ rfl
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨⟨h0, t0, ik0⟩, ρ⟩
        refine ⟨trivial, trivial, ⟨trivial, trivial, ?_⟩, trivial, trivial⟩
        dsimp only [sessionsAppendOneBucketE, compilePureAuxExpr, exprFitsW, Expr.eval, mbHsSessionsTbl]
        refine ⟨hL, ⟨trivial, trivial⟩, ⟨trivial, trivial, fits_const_le hw64 (by norm_num)⟩,
          fun j x hget => ⟨trivial, trivial, ?_⟩⟩
        have hjlt : j < ((h0.2.2.1 t0).take L).length := by
          have h1 := (List.getElem?_eq_some_iff.mp hget).1
          simpa [compilePureAuxExpr, mbHsSessionsTbl, Expr.v0, mapVarAux, Expr.eval] using h1
        have htk := List.length_take_le L (h0.2.2.1 t0)
        change Fits w ((List.foldr (fun y acc => y :: acc) [ik0] (((h0.2.2.1 t0).take L).drop (j + 1))).length + 1)
        rw [foldr_cons_singleton, List.length_append, List.length_drop, List.length_singleton]
        exact fits_mono (by omega) hL1)
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨⟨h0, t0, ik0⟩, ρ⟩
        have hInv0 := hp'.2.1; refine ⟨hInv0.1, hInv0.2.1, fun e => ?_, hInv0.2.2.2⟩
        dsimp only [mbHsSetSessionsAt, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl, mbHsBook,
          mbHsLfWin, sessionsAppendOneBucketE]
        cpa_eval; split_ifs
        · change (List.foldr (fun y acc => y :: acc) [ik0] ((h0.2.2.1 t0).take L)).length ≤ sessCap + 1
          rw [foldr_cons_singleton, List.length_append, List.length_singleton, List.length_take]
          exact Nat.succ_le_succ ((Nat.min_le_right _ _).trans (hInv0.2.2.1 t0))
        · exact (hInv0.2.2.1 e).trans (Nat.le_succ _))
  have hBrFalse := (liftReE_pair
    (mkIdxSum (sessionsLenBucketE_ok (Ans := Ans) (Wd := Wd) (B0 := B0)
      (sampM := sampM) (queryM := queryM) hL1 _ hSesOk)) hH1).conseq
    (fun _ h => h) (fun _ _ _ h => h) le_rfl
  exact (liftReE_ite (a := .prod .nat (FsAuthHsTy ℓ Pt))
    (Q := fun _ res => res.1 ≤ sIdxCap ∧ MbInv sIdxCap tblCap (sessCap + 1) bkCap res.2)
    (Bbody := L * qb.qPtEq) hMem hBrTrue
    (hBrFalse.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by ring_nf; exact le_rfl)

theorem regSessMultiBucketE_ok (hw64 : 64 ≤ w) {Ans : FsAns} {Wd : FsSD}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (q qep' qR B0 L : ℕ) (gMain : Bool) (tL : Option ℕ)
    (hLq : L ≤ q + 1) (hL1 : Fits w (L + 1)) (hTH : Fits w (healEpoch tL))
    {sIdxCap tblCap sessCap bkCap : ℕ}
    (hsIdxCap : (q + 1) * (qep' + 2) + (q + 1) + 1 ≤ sIdxCap) (hsIdxFit : Fits w sIdxCap)
    {Γ : List (Ty (FsSig ℓ Pt))}
    (hE : Expr (FsOps(B0)) Γ HsT) (tE : Expr (FsOps(B0)) Γ .nat) (ikE : Expr (FsOps(B0)) Γ (.base .i))
    {P : Env (MCtx(Γ)) → Prop}
    (hhNo : noOpExpr hE = true) (htNo : noOpExpr tE = true) (hiNo : noOpExpr ikE = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) (.pair hE (.pair tE ikE))) ρ)
    (hPre : ∀ ρ, P ρ →
      let M := Bnd(qep', qR, B0)
      MbInv sIdxCap tblCap sessCap bkCap ((compilePureAuxExpr M hE).eval ρ) ∧
      (compilePureAuxExpr M tE).eval ρ ≤ qep' + 2) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (LReE (compilePureAuxExpr (Bnd(qep', qR, B0)) (regSessMultiBucketE L gMain tL hE tE ikE)))
      (fun _ (res : ℕ × (FsAuthHsTy ℓ Pt).denote) =>
        res.1 ≤ sIdxCap ∧ MbInv sIdxCap tblCap (sessCap + 1) bkCap res.2)
      (2 * L * qb.qPtEq) :=
  (regSessMultiBucketE_mkFs_ok hw64 qb q qep' B0 L 0 gMain tL hLq hL1 hTH hsIdxCap hsIdxFit
    (Bnd(qep', qR, B0)).sampMacro (Bnd(qep', qR, B0)).queryMacro hE tE ikE
    (sNoOp (M := Bnd(qep', qR, B0)) (A := Ans) (Wd := Wd) hE hhNo
      (fun ρ hp hf => (hFit ρ hp hf).1) (fun ρ hp _ => (hPre ρ hp).1))
    (sNoOp (M := Bnd(qep', qR, B0)) (A := Ans) (Wd := Wd) tE htNo
      (fun ρ hp hf => (hFit ρ hp hf).2.1) (fun ρ hp _ => (hPre ρ hp).2))
    (sNoOp (M := Bnd(qep', qR, B0)) (A := Ans) (Wd := Wd) ikE hiNo
      (fun ρ hp hf => (hFit ρ hp hf).2.2) (fun _ _ _ => trivial))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

private theorem regSessOptMultiBucketE_ok (hw64 : 64 ≤ w) {Ans : FsAns} {Wd : FsSD}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (q qep' qR B0 L : ℕ) (gMain : Bool) (tL : Option ℕ)
    (hLq : L ≤ q + 1) (hL1 : Fits w (L + 1)) (hTH : Fits w (healEpoch tL))
    {sIdxCap tblCap sessCap bkCap : ℕ}
    (hsIdxCap : sIdxCapOf q qep' ≤ sIdxCap) (hsIdxFit : Fits w sIdxCap)
    {Γ : List (Ty (FsSig ℓ Pt))}
    (hE : Expr (FsOps(B0)) Γ HsT) (tE : Expr (FsOps(B0)) Γ .nat)
    (sidE : Expr (FsOps(B0)) Γ (.opt (.base .i))) {P : Env (MCtx(Γ)) → Prop}
    (hhNo : noOpExpr hE = true) (htNo : noOpExpr tE = true) (hsidNo : noOpExpr sidE = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) (.pair hE (.pair tE sidE))) ρ)
    (hPre : ∀ ρ, P ρ →
      let M := Bnd(qep', qR, B0)
      MbInv sIdxCap tblCap sessCap bkCap ((compilePureAuxExpr M hE).eval ρ) ∧
      (∀ ik, (compilePureAuxExpr M sidE).eval ρ = some ik → (compilePureAuxExpr M tE).eval ρ ≤ qep' + 2)) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (LReE (compilePureAuxExpr (Bnd(qep', qR, B0)) (regSessOptMultiBucketE L gMain tL hE tE sidE)))
      (fun _ (res : Option ℕ × (FsAuthHsTy ℓ Pt).denote) =>
        (∀ sIdx', res.1 = some sIdx' → sIdx' ≤ sIdxCap) ∧
        MbInv sIdxCap tblCap (sessCap + 1) bkCap res.2)
      (4 * L * qb.qPtEq) := by
  let M := Bnd(qep', qR, B0)
  have hArg := sNoOp (M := M) (A := Ans) (Wd := Wd) (.pair hE (.pair tE sidE))
    (by simp [noOpExpr, hhNo, htNo, hsidNo])
    (Q := fun _ (v : (FsAuthHsTy ℓ Pt).denote × ℕ × Option Pt) =>
      MbInv sIdxCap tblCap sessCap bkCap v.1 ∧ (∀ ik, v.2.2 = some ik → v.2.1 ≤ qep' + 2))
    hFit (fun ρ hp _ => hPre ρ hp)
  dsimp only [regSessOptMultiBucketE, compilePureAuxExpr]
  refine (liftReE_letE (b := .prod (.opt .nat) (FsAuthHsTy ℓ Pt))
    (Qb := fun _ (res : Option ℕ × (FsAuthHsTy ℓ Pt).denote) =>
      (∀ sIdx', res.1 = some sIdx' → sIdx' ≤ sIdxCap) ∧
      MbInv sIdxCap tblCap (sessCap + 1) bkCap res.2) hArg ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  let P₁ : Env (MCtx(.prod HsT (.prod .nat (.opt (.base .i))) :: Γ)) → Prop := fun ρ' =>
    P (envTl ρ') ∧ MbInv sIdxCap tblCap sessCap bkCap (envHd ρ').1 ∧
      (∀ ik, (envHd ρ').2.2 = some ik → (envHd ρ').2.1 ≤ qep' + 2)
  let P₂ : Env (MCtx(.base .i :: .prod HsT (.prod .nat (.opt (.base .i))) :: Γ)) → Prop :=
    fun ρ'' => P₁ (envTl ρ'') ∧ (e1 ρ'').2.1 ≤ qep' + 2
  have hReg := regSessMultiBucketE_ok (idOf := idOf) (Ans := Ans) (Wd := Wd) hw64 qb q qep' qR B0 L gMain tL
    hLq hL1 hTH hsIdxCap hsIdxFit (.fst .v1) (.fst (.snd .v1)) .v0 rfl rfl rfl (P := P₂)
    (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
    (fun ρ'' hp'' => by rcases ρ'' with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact ⟨hp''.1.2.1, hp''.2⟩)
  exact (liftReE_caseOpt
    (Qa := fun (ρ' : Env (MCtx(.prod HsT (.prod .nat (.opt (.base .i))) :: Γ))) _ =>
      (envHd ρ').2.1 ≤ qep' + 2)
    (Bbody := 4 * L * qb.qPtEq)
    (sRetL (w := w) (P := P₁) (Q := fun ρ' s => s = (envHd ρ').2.2) (.snd (.snd (.var .zero))) rfl
      (fun _ _ _ => by simp [exprFitsW]) (fun ρ' _ _ => by rcases ρ' with _ | ⟨_, _⟩; rfl))
    (fun _ ik hp' hs => hp'.2.2 ik hs.symm)
    ((sRetL (w := w) (P := P₁) (.pair (.none (t := .nat)) (.fst (.var .zero))) rfl
      (fun _ _ _ => by simp [exprFitsW])
      (fun ρ' hp' _ => by
        rcases ρ' with _ | ⟨⟨_, _, _⟩, _⟩
        exact ⟨(fun _ h => by cases h), hp'.2.1.mono le_rfl (Nat.le_succ _) le_rfl⟩)).conseq
      (fun _ h => h.1) (fun _ _ _ h => h) (Nat.zero_le _))
    ((liftReE_pair (liftReE_some (liftReE_fst hReg)) (liftReE_snd hReg)).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨_, ⟨_, hp1, h1⟩, h2⟩, ⟨_, hp2, h3⟩⟩ =>
        ⟨(fun _ hs => by rw [h2, h1] at hs; cases hs; exact hp1.1), h3 ▸ hp2.2⟩)
      (by ring_nf; exact le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

private theorem rootFSMultiBucketAuthC_ok (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {Ans : FsAns} {Wd : FsSD}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6)
    (stage la par : Bool) (sIdx qep' qR B0 L Δcka : ℕ) (tL : Option ℕ)
    (hL : Fits w L) (hQepFit : Fits w (qep' + 2)) (hDeltaFit : Fits w (2 + Δcka))
    (htLFit : ∀ x, tL = some x → Fits w (x + (2 + Δcka))) (hTHFit : Fits w (healEpoch tL))
    {sIdxCap tblCap sessCap bkCap Bargs : ℕ} (hTblFit : Fits w (tblCap + 1))
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u) (rExpr : Expr FOps Δ RSt)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hr : isWireOnly rExpr = true)
    (hE : Expr (FsOps(B0)) Γ HsT) (tE : Expr (FsOps(B0)) Γ .nat) (plE : Expr (FsOps(B0)) Γ .bool)
    (ikE : Expr (FsOps(B0)) Γ (.base .i)) (σE : Expr (FsOps(B0)) Γ (.base .sig))
    {P₀ : Env (MCtx(Γ)) → Prop} {P : Env Δ → Prop} (hP : ∀ ρ, P ρ → P₀ (evalEnvMap envMap ρ))
    (hArgs : SessOK w (aEnc ℓ Pt) Ans Wd P₀
      (LReE (compilePureAuxExpr (Bnd(qep', qR, B0)) (.pair hE (.pair tE (.pair plE (.pair ikE σE))))))
      (fun ρ₀ (tup : (FsAuthHsTy ℓ Pt).denote × ℕ × Bool × Pt × BitVec 256) =>
        MbInv sIdxCap tblCap sessCap bkCap tup.1 ∧
        tup.2.1 = (compilePureAuxExpr (Bnd(qep', qR, B0)) tE).eval ρ₀) Bargs) :
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd (Bnd(qep', qR, B0)) (MSamp(qep', qR, B0))
      (RQImpl(stage, la, sIdx, qR)) (Γ := Γ) envMap rExpr P
      (rootFSMultiBucketAuthC L Δcka qep' tL par hE tE plE ikE σE)
      (fun ρ v =>
        (∀ ik, v.1.1.2.2 = some ik → (compilePureAuxExpr (Bnd(qep', qR, B0)) tE).eval (evalEnvMap envMap ρ) ≤ qep' + 1) ∧
        MbInv sIdxCap (tblCap + 1) sessCap bkCap v.1.2 ∧ v.2 = rExpr.eval ρ)
      (Bargs + (qb.qExtractPrf + qb.qRootExpand) +
        max (qb.qSamplePt + 6 + (qb.qExtractPrf + qb.qRootExpand)) (L * qb.qPtEq + 6)) := by
  let M := Bnd(qep', qR, B0); let mapSamp := MSamp(qep', qR, B0)
  let qImpl := RQImpl(stage, la, sIdx, qR)
  have h2 : Fits w 2 := fits_const_le hw64 (by norm_num)
  have h1 : Fits w 1 := fits_const_le hw64 (by norm_num)
  have hQep1 : Fits w (qep' + 1) := fits_mono (Nat.le_succ _) hQepFit
  let Bup := qb.qExtractPrf + qb.qRootExpand
  let Btail := max (qb.qSamplePt + 6 + Bup) (L * qb.qPtEq + 6)
  dsimp only [rootFSMultiBucketAuthC]
  refine sBind (M := M) (SubstSrcOK.ret_src (M := M) henv hr hArgs hP
    (Q := fun ρ (v : ((FsAuthHsTy ℓ Pt).denote × ℕ × Bool × Pt × BitVec 256) × (RSt).denote) =>
      MbInv sIdxCap tblCap sessCap bkCap v.1.1 ∧
      v.1.2.1 = (compilePureAuxExpr M tE).eval (evalEnvMap envMap ρ) ∧ v.2 = rExpr.eval ρ)
    (fun _ _ _ ⟨hI, ht⟩ => ⟨hI, ht, rfl⟩)) ?_ (by rw [Nat.add_assoc])
  let tupT : Ty (FsSig ℓ Pt) := .prod HsT (.prod .nat (.prod .bool (.prod (.base .i) (.base .sig))))
  let outRootT : Ty (FsSig ℓ Pt) := .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) HsT
  let Δ1 : List (Ty (atomicSig ℓ Pt)) := .prod (MT(tupT)) RSt :: Δ
  have henv1 := isWireOnly_liftEnvFst (a := MT(tupT)) (rStTy := RSt) henv
  let Qout : Env Δ1 → ((BitVec 256 × BitVec 256 × Option Pt) × (FsAuthHsTy ℓ Pt).denote) × (RSt).denote → Prop :=
    fun ρ1 v => (∀ ik, v.1.1.2.2 = some ik → (envHd ρ1).1.2.1 ≤ qep' + 1) ∧
      MbInv sIdxCap (tblCap + 1) sessCap bkCap v.1.2 ∧ v.2 = (envHd ρ1).2
  have hUpGen : ∀ (Γ₁ : List (Ty (FsSig ℓ Pt)))
      (σA : Expr (FsOps(B0)) Γ₁ (.base .sig)) (ikA : Expr (FsOps(B0)) Γ₁ (.base .i)),
      noOpExpr σA = true → noOpExpr ikA = true →
      (∀ ρ₀, exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M (.pair σA ikA)) ρ₀) →
      SessOK w (aEnc ℓ Pt) Ans Wd (fun (_ : Env (MCtx(Γ₁))) => True)
        (LReE (compilePureAuxExpr M (Expr.op (O := FsOps(B0)) CKAOp.prngUp (.pair σA ikA))))
        (fun _ _ => True) Bup := fun _ σA ikA hσNo hikNo hFitA =>
    (liftReE_pureAux_op (Ans := Ans) (Wd := Wd) M CKAOp.prngUp
      (Qa := fun _ _ => True) (Pop := fun _ => True) (Qop := fun _ _ => True)
      (sNoOp (.pair σA ikA) (by simp [noOpExpr, hσNo, hikNo]) (fun ρ₀ _ _ => hFitA ρ₀) (fun _ _ _ => trivial))
      (fun _ _ _ _ => trivial) (prngUpExpr_ok (A := Ans) hw64 qb _)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add _).le
  have hRootLeaf : ∀ {Γ₁ : List (Ty (FsSig ℓ Pt))} {Pleaf : Env (MCtx(Γ₁)) → Prop} {Bsig Bk : ℕ}
      {eSig : Expr FOps (MCtx(Γ₁)) BV256} {eK : Expr FOps (MCtx(Γ₁)) BV256}
      {eOpt : Expr FOps (MCtx(Γ₁)) (.opt (PtT (ℓ := ℓ) (Pt := Pt)))}
      {eH : Expr FOps (MCtx(Γ₁)) (FsAuthHsTy ℓ Pt)} {flag : Bool},
      SessOK w (aEnc ℓ Pt) Ans Wd Pleaf (LReE eSig) (fun _ _ => True) Bsig →
      SessOK w (aEnc ℓ Pt) Ans Wd Pleaf (LReE eK) (fun _ _ => True) Bk →
      SessOK w (aEnc ℓ Pt) Ans Wd Pleaf (LReE eOpt) (fun _ o => ∀ ik, o = some ik → flag = true) 0 →
      SessOK w (aEnc ℓ Pt) Ans Wd Pleaf (LReE eH)
        (fun _ h => MbInv sIdxCap (tblCap + 1) sessCap bkCap h) 0 →
      SessOK w (aEnc ℓ Pt) Ans Wd Pleaf (LReE (.pair (.pair eSig (.pair eK eOpt)) eH))
        (fun _ (y : (BitVec 256 × BitVec 256 × Option Pt) × (FsAuthHsTy ℓ Pt).denote) =>
          (∀ ik, y.1.2.2 = some ik → flag = true) ∧ MbInv sIdxCap (tblCap + 1) sessCap bkCap y.2)
        (Bsig + Bk) := fun hSig hK hOpt hH =>
    (liftReE_pair (liftReE_pair hSig (liftReE_pair hK hOpt)) hH).conseq
      (fun _ h => h) (fun _ _ _ h => ⟨h.1.2.2, h.2⟩) (by omega)
  have hP0Up := hUpGen (tupT :: Γ) (.snd (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd .v0))))
    rfl rfl (fun _ => ⟨trivial, trivial⟩)
  have hRetBothNone : ∀ {P1 : Env Δ1 → Prop},
      (∀ ρ1, P1 ρ1 → MbInv sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1) →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := tupT :: Γ) (t := outRootT)
        (liftEnvFst envMap) (.snd (.var .zero)) P1
        (.ret (.pair (.pair
          (.fst (Expr.op (O := FsOps(B0)) CKAOp.prngUp
            (.pair (.snd (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd .v0)))))))
          (.pair (.snd (Expr.op (O := FsOps(B0)) CKAOp.prngUp
            (.pair (.snd (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd .v0)))))))
            (Expr.none (S := FsSig ℓ Pt) (t := .base CryptoGames.CKA.CKASort.i)))) (.fst .v0)))
        Qout (2 * Bup) := fun hI1 =>
    let P0Inv : Env (MCtx(tupT :: Γ)) → Prop := fun ρ₀ => MbInv sIdxCap tblCap sessCap bkCap (envHd ρ₀).1
    (SubstSrcOK.ret_src henv1 rfl
      (hRootLeaf (Bsig := Bup) (Bk := Bup) (flag := false)
        ((liftReE_fst hP0Up).conseq (P' := P0Inv) (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
        ((liftReE_snd hP0Up).conseq (P' := P0Inv) (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
        (sRetL (P := P0Inv) (.none (t := PtT (ℓ := ℓ) (Pt := Pt))) rfl
          (fun _ _ _ => trivial) (fun _ _ _ _ h => by cases h))
        (sRetL (P := P0Inv) (.fst (.var .zero)) rfl (fun _ _ _ => trivial)
          (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨⟨_, _⟩, _⟩; exact hp₀.mono (Nat.le_succ _) le_rfl le_rfl)))
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact hI1 _ hp1)
      (fun ρ1 _ _ ⟨ho, hi⟩ => ⟨(fun ik h => nomatch (ho ik h)), hi, by rcases ρ1 with _ | ⟨_, _⟩; rfl⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine sIte (M := M) (Bc := Bup + Btail) (Bd := Bup + Btail) henv1 rfl
    (fun _ _ _ => exprFitsW_orE trivial ⟨hQep1, trivial⟩)
    ((hRetBothNone fun _ hp1 => hp1.1.2.1).conseq (fun _ h => h)
      (fun _ _ hp1 hq => ⟨fun ik hik => hp1.1.2.2.1 ▸ hq.1 ik hik, hq.2.1, hq.2.2.trans hp1.1.2.2.2⟩)
      (by dsimp only [Bup, Btail]; omega)) ?_ (Nat.max_self _).le
  have ht0Le : ∀ (ρ1 : Env Δ1),
      ((compilePureAuxExpr M (Γ := tupT :: Γ)
          (CryptoGames.SM.orE (.fst (.snd (.snd .v0))) (.lt (.nat (qep' + 1)) (.fst (.snd .v0))))).eval
        (evalEnvMap (liftEnvFst (a := MT(tupT)) (rStTy := RSt) envMap) ρ1) = false) →
      (envHd ρ1).1.2.1 ≤ qep' + 1 := fun ρ1 hOr => by
    dsimp only [Δ1] at ρ1; rcases ρ1 with _ | ⟨⟨⟨_, t0, pl0, _, _⟩, _⟩, _⟩
    change (if pl0 then true else decide (qep' + 1 < t0)) = false at hOr
    cases pl0; exact Nat.le_of_not_lt (decide_eq_false_iff_not.mp hOr); cases hOr
  have hFitVG : ∀ (ρ1 : Env Δ1), exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr M (Γ := tupT :: Γ) (validGuessBucketParAuthE Δcka tL par (.fst (.snd .v0))))
      (evalEnvMap (liftEnvFst (a := MT(tupT)) (rStTy := RSt) envMap) ρ1) := fun _ => by
    dsimp only [validGuessBucketParAuthE]
    refine ⟨exprFitsW_validGuessE
      (by cases ht : tL with | none => exact trivial | some x => exact fits_mono (Nat.le_add_right x _) (htLFit x ht))
      trivial (fun x hx => by
        have htl : tL = some x := by
          cases ht : tL with
          | none => simp [CryptoGames.SM.Engine.optNatLit, compilePureAuxExpr, Expr.eval, ht] at hx
          | some y =>
            rw [ht] at hx
            exact congrArg some (Option.some.inj (by simpa [CryptoGames.SM.Engine.optNatLit, compilePureAuxExpr, Expr.eval] using hx))
        exact ⟨hDeltaFit, htLFit x htl⟩), ⟨trivial, ?_⟩⟩
    split_ifs <;> exact ⟨⟨h2, trivial⟩, h1⟩
  have hOptGen : ∀ {Γ₁ : List (Ty (FsSig ℓ Pt))} {Pleaf : Env (MCtx(Γ₁)) → Prop}
      (flag : Bool) (eSome : Expr (FsOps(B0)) Γ₁ (.base .i)), noOpExpr eSome = true →
      (∀ ρ₀, exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M eSome) ρ₀) →
      SessOK w (aEnc ℓ Pt) Ans Wd Pleaf
        (LReE (compilePureAuxExpr M (if flag then Expr.some eSome
          else Expr.none (S := FsSig ℓ Pt) (t := .base CryptoGames.CKA.CKASort.i))))
        (fun _ o => ∀ ik, o = some ik → flag = true) 0 := fun flag eSome hNo hF => by
    cases flag
    · exact sRetL .none rfl (fun _ _ _ => trivial) (fun _ _ _ _ h => by cases h)
    · exact sNoOp (M := M) (A := Ans) (Wd := Wd) (.some eSome) hNo (fun ρ₀ _ _ => hF ρ₀)
        (fun _ _ _ _ _ => rfl)
  have hSampBranch : ∀ (someIr : Bool) {P1 : Env Δ1 → Prop},
      (∀ ρ1, P1 ρ1 → MbInv sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1 ∧
        (someIr = true → (envHd ρ1).1.2.1 ≤ qep' + 1)) →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := tupT :: Γ) (t := outRootT)
        (liftEnvFst envMap) (.snd (.var .zero)) P1
        (.bind (.sample CKASamp.i .unit) (.bind (.sample CKASamp.k .unit) (.ret (.pair (.pair
          (.fst (Expr.op (O := FsOps(B0)) CKAOp.prngUp (.pair (.snd (.snd (.snd (.snd .v2)))) .v1)))
          (.pair .v0 (if someIr then .some .v1
            else Expr.none (S := FsSig ℓ Pt) (t := .base CryptoGames.CKA.CKASort.i)))) (.fst .v2)))))
        Qout (qb.qSamplePt + 6 + Bup) := fun someIr {P1} hI1 => by
    have henv3 := isWireOnly_liftEnvFst (a := BV256) (rStTy := RSt)
      (isWireOnly_liftEnvFst (a := PtT (ℓ := ℓ) (Pt := Pt)) (rStTy := RSt) henv1)
    have hUpIr := hUpGen (.base .k :: .base .i :: tupT :: Γ) (.snd (.snd (.snd (.snd .v2)))) .v1
      rfl rfl (fun _ => ⟨trivial, trivial⟩)
    let Pleaf : Env (MCtx(.base .k :: .base .i :: tupT :: Γ)) → Prop :=
      fun ρ₀ => MbInv sIdxCap tblCap sessCap bkCap (e2 ρ₀).1
    refine sBind (M := M)
      (SubstSrcOK.sample_pt_fsMulti (Ans := Ans) (Wd := Wd) stage la sIdx qep' qR B0
        (Γ := tupT :: Γ) (liftEnvFst envMap) (.snd (.var .zero)) (P := P1) rfl
        (fun _ _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ rfl _)
        (fun _ _ _ => ⟨qb.ok_samplePt (), fun y _ => valFitsW_pt hw64 hPt y⟩)
        (fun ρ1 v => v.2 = (envHd ρ1).2) (fun ρ1 _ _ _ _ => by rcases ρ1 with _ | ⟨_, _⟩; rfl))
      (sBind (M := M)
        (SubstSrcOK.sample_bv256_fsMulti (Ans := Ans) (Wd := Wd) stage la sIdx qep' qR B0
          (Γ := .base .i :: tupT :: Γ) (liftEnvFst (liftEnvFst envMap)) (.snd (.var .zero))
          (P := fun ρ2 => P1 (envTl ρ2) ∧ (envHd ρ2).2 = (e1 ρ2).2) rfl
          (fun _ _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ rfl _) .k
          (Or.inr (Or.inr (Or.inr rfl))) (fun _ _ _ => ⟨hWs, fun y _ => valFitsW_bv256 hw64 y⟩)
          (fun ρ2 v => v.2 = (envHd ρ2).2) (fun ρ2 _ _ _ => by rcases ρ2 with _ | ⟨_, _⟩; rfl) rfl)
        ((SubstSrcOK.ret_src henv3 rfl
          (hRootLeaf (Bsig := Bup) (Bk := 0) (flag := someIr)
            ((liftReE_fst hUpIr).conseq (P' := Pleaf) (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
            (sRetL (P := Pleaf) (Q := fun _ _ => True) (.var .zero) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
            (hOptGen (Pleaf := Pleaf) someIr .v1 rfl fun _ => trivial)
            (sRetL (P := Pleaf) (.fst (.var (.succ (.succ .zero)))) rfl (fun _ _ _ => trivial)
              (fun ρ₀ hp₀ _ => by
                rcases ρ₀ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩
                exact hp₀.mono (Nat.le_succ _) le_rfl le_rfl)))
          (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩; exact (hI1 _ hp3.1.1).1)
          (fun ρ3 _ hp3 ⟨ho, hi⟩ => by
            rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, ρ1⟩⟩
            exact ⟨fun ik hik => (hI1 ρ1 hp3.1.1).2 (ho ik hik), hi, hp3.2.trans hp3.1.2⟩)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le) le_rfl) (by omega)
  have hLookupBranch : ∀ (someIk : Bool) {P1 : Env Δ1 → Prop},
      (∀ ρ1, P1 ρ1 → MbInv sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1 ∧
        (someIk = true → (envHd ρ1).1.2.1 ≤ qep' + 1)) →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := tupT :: Γ) (t := outRootT)
        (liftEnvFst envMap) (.snd (.var .zero)) P1
        (.bind (lookupMultiBucketFC L (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))))
          (.ret (.pair (.pair
            (.fst (Expr.op (O := FsOps(B0)) CKAOp.prngUp
              (.pair (.snd (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd (.snd .v1)))))))
            (.pair (.fst .v0) (if someIk then .some (.fst (.snd (.snd (.snd .v1))))
              else Expr.none (S := FsSig ℓ Pt) (t := .base CryptoGames.CKA.CKASort.i)))) (.snd .v0))))
        Qout ((L * qb.qPtEq + 6) + Bup) := fun someIk {P1} hI1 => by
    have henv2 := isWireOnly_liftEnvFst (a := .prod BV256 (FsAuthHsTy ℓ Pt)) (rStTy := RSt) henv1
    have hUpIk := hUpGen (.prod (.base .k) HsT :: tupT :: Γ)
      (.snd (.snd (.snd (.snd .v1)))) (.fst (.snd (.snd (.snd .v1)))) rfl rfl (fun _ => ⟨trivial, trivial⟩)
    let Pleaf : Env (MCtx(.prod (.base .k) HsT :: tupT :: Γ)) → Prop :=
      fun ρ₀ => MbInv sIdxCap (tblCap + 1) sessCap bkCap (envHd ρ₀).2
    exact SubstSrcOK.bind _
      (lookupMultiBucketFC_ok (Ans := Ans) (Wd := Wd) hw64 qb hWs stage la sIdx qep' qR B0 L hL hTblFit
        (Γ := tupT :: Γ) (liftEnvFst envMap) (.snd (.var .zero)) henv1 rfl (.fst .v0) (.fst (.snd .v0))
        (.fst (.snd (.snd (.snd .v0)))) rfl rfl rfl (P := P1) (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact (hI1 _ hp1).1))
      ((SubstSrcOK.ret_src henv2 rfl (P₀ := Pleaf)
        (hRootLeaf (Bsig := Bup) (Bk := 0) (flag := someIk)
          ((liftReE_fst hUpIk).conseq (P' := Pleaf) (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
          (sRetL (P := Pleaf) (Q := fun _ _ => True) (.fst (.var .zero)) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
          (hOptGen (Pleaf := Pleaf) someIk (.fst (.snd (.snd (.snd .v1)))) rfl fun _ => trivial)
          (sRetL (P := Pleaf) (.snd (.var .zero)) rfl (fun _ _ _ => trivial)
            (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨⟨_, _⟩, _⟩; exact hp₀)))
        (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩; exact hp2.2.1)
        (fun ρ2 _ hp2 ⟨ho, hi⟩ => by
          rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨fun ik hik => (hI1 _ hp2.1).2 (ho ik hik), hi, hp2.2.2⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le)
  have liftB : ∀ {P1 : Env Δ1 → Prop} {c : Comp (FsOps(B0)) _ (tupT :: Γ) outRootT} {B1 : ℕ},
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := tupT :: Γ) (liftEnvFst envMap)
        (.snd (.var .zero)) P1 c Qout B1 → B1 ≤ Bup + Btail →
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := tupT :: Γ) (liftEnvFst envMap)
        (.snd (.var .zero)) P1 c Qout (Bup + Btail) := fun h hB => h.conseq (fun _ x => x) (fun _ _ _ x => x) hB
  refine SubstSrcOK.conseq (Q := Qout) (B := Bup + Btail) ?_ (fun _ h => h)
    (fun _ _ hp1 hq => ⟨fun ik hik => hp1.1.2.2.1 ▸ hq.1 ik hik, hq.2.1, hq.2.2.trans hp1.1.2.2.2⟩) le_rfl
  refine sIte (M := M) (Bc := Bup + Btail) (Bd := Bup + Btail) henv1
    (by cases tL <;> cases par <;> rfl) (fun ρ1 _ _ => hFitVG ρ1) ?_ ?_ (Nat.max_self _).le
  · exact sIte (M := M) (Bc := Bup + Btail) (Bd := Bup + Btail) henv1 rfl (fun _ _ _ => ⟨trivial, trivial, hTHFit⟩)
      (liftB (hSampBranch true fun ρ1 hp1 => ⟨hp1.1.1.1.2.1, fun _ => ht0Le ρ1 hp1.1.1.2⟩) (by dsimp only [Bup, Btail]; omega))
      (liftB (hLookupBranch true fun ρ1 hp1 => ⟨hp1.1.1.1.2.1, fun _ => ht0Le ρ1 hp1.1.1.2⟩) (by dsimp only [Bup, Btail]; omega))
      (Nat.max_self _).le
  · exact sIte (M := M) (Bc := Bup + Btail) (Bd := Bup + Btail) henv1 rfl (fun _ _ _ => ⟨trivial, trivial, hTHFit⟩)
      (liftB (hSampBranch false fun _ hp1 => ⟨hp1.1.1.1.2.1, fun h => by cases h⟩) (by dsimp only [Bup, Btail]; omega))
      (sIte (M := M) (Bc := Bup + Btail) (Bd := Bup + Btail) henv1 rfl (fun _ _ _ => ⟨trivial, hTHFit⟩)
        (liftB (hLookupBranch false fun _ hp1 => ⟨hp1.1.1.1.1.2.1, fun h => by cases h⟩) (by dsimp only [Bup, Btail]; omega))
        (liftB (hRetBothNone fun _ hp1 => hp1.1.1.1.1.2.1) (by dsimp only [Bup, Btail]; omega))
        (Nat.max_self _).le) (Nat.max_self _).le

end MultiBucketHelpers

private abbrev FsMultiIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
    (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

/-! ## §4. `hInit` & `hBInit` Discharge (`initFSMultiBucketAuthEStateC` → `FsAuthReach … q`) -/

section InitDischarge

open _root_.CryptoGames.SM.Engine (cGsInitE esMk mkPartiesE vpMk)

structure FsAuthWordFit (ℓ w n q qep' : ℕ) (tL : Option ℕ) : Prop where
  fit0 : Fits w 0
  fit1 : Fits w 1
  fit2 : Fits w 2
  fit3 : Fits w 3
  fitL : Fits w (q + 1)
  fitL1 : Fits w (q + 2)
  fitQep2 : Fits w (qep' + 5)
  fitTH : Fits w (healEpoch tL)
  fitTL : ∀ x, tL = some x → Fits w (x + 5)
  fitSIdx : Fits w ((q + 1) * (qep' + 2) + (q + 1) + 1)
  fitCapK : Fits w (fsAuthCapK ℓ)
  fitCapIn : Fits w (fsAuthCapIn ℓ n)
  fitMaxAcc : Fits w (max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat + maxForwardJumps + 2)

theorem fsAuthWordFit_of_bounds {ℓ w n qep q qep' : ℕ} {tL : Option ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep' : qep' ≤ q + 5)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1)) :
    FsAuthWordFit ℓ w n q qep' tL := by
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW; clear hW
  have hpow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hJumps : maxForwardJumps = 25000 := rfl
  have hFsCap : fsCapNat = 2 ^ 58 - 1 := rfl
  have hH1 : 2 ^ 50 * (q + 2) < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt (Nat.le_add_right _ _) hHead)
  have hH2 : 2 ^ 48 * (q + 2) ^ 2 < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_le_of_lt (Nat.le_add_right _ _) hHead)
  have hH13 : 2 ^ 50 * (q + 2) + 2048 * (w + 1) * (q + 3) * (n + 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right _ _) _) hHead
  clear hHead
  have h2le : 2 ≤ 2048 * (w + 1) * (q + 3) := by
    have : 1 ≤ w + 1 := by omega
    have : 1 ≤ q + 3 := by omega
    nlinarith
  have hnBound : 2 * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) :=
    (Nat.mul_le_mul_right n h2le).trans (Nat.mul_le_mul_left _ (Nat.le_succ n))
  have hsIdxBound : (q + 1) * (qep' + 2) + (q + 1) + 1 ≤ 8 * (q + 2) ^ 2 := by nlinarith
  have htLBound : ∀ x, tL = some x → x ≤ qep' + 1 := by
    intro x hx; subst hx
    simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      reduceCtorEq, false_or] at htL
    obtain ⟨m, hm, hmeq⟩ := htL; cases hmeq; omega
  have hthBound : healEpoch tL ≤ qep' + 4 := by
    cases ht : tL with
    | none => simp [healEpoch]
    | some x => have hx := htLBound x ht; simp only [healEpoch]; omega
  have hCapKConst : fsAuthCapK ℓ ≤ 44388608 := by
    dsimp only [fsAuthCapK]
    have : (2 : ℕ) ^ 23 = 8388608 := by norm_num
    omega
  have hCapK50 : fsAuthCapK ℓ ≤ 2 ^ 50 * (q + 2) :=
    hCapKConst.trans (le_trans (by norm_num : 44388608 ≤ 2 ^ 50 * 2) (Nat.mul_le_mul_left _ (by omega)))
  have hFitQep2 : Fits w (qep' + 5) :=
    lt_of_le_of_lt (le_trans (show qep' + 5 ≤ 5 * (q + 2) by omega)
      (Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 2 ^ 50))) hH1
  refine
    { fit0 := fits_const_le hw64 (by norm_num), fit1 := fits_const_le hw64 (by norm_num)
      fit2 := fits_const_le hw64 (by norm_num), fit3 := fits_const_le hw64 (by norm_num)
      fitL := lt_of_le_of_lt (le_trans (show q + 1 ≤ 1 * (q + 2) by omega)
        (Nat.mul_le_mul_right _ (by norm_num : 1 ≤ 2 ^ 50))) hH1
      fitL1 := lt_of_le_of_lt (le_trans (show q + 2 ≤ 1 * (q + 2) by omega)
        (Nat.mul_le_mul_right _ (by norm_num : 1 ≤ 2 ^ 50))) hH1
      fitQep2 := hFitQep2, fitTH := fits_mono (by omega) hFitQep2
      fitTL := fun x hx => lt_of_le_of_lt
        (le_trans (show x + 5 ≤ 6 * (q + 2) by have := htLBound x hx; omega)
          (Nat.mul_le_mul_right _ (by norm_num : 6 ≤ 2 ^ 50))) hH1
      fitSIdx := lt_of_le_of_lt
        (hsIdxBound.trans (Nat.mul_le_mul_right _ (by norm_num : 8 ≤ 2 ^ 48))) hH2
      fitCapK := lt_of_le_of_lt hCapK50 hH1
      fitCapIn := by
        unfold Fits fsAuthCapIn; rw [Nat.add_assoc, Nat.add_comm (2 * n)]
        exact lt_of_le_of_lt (Nat.add_le_add hCapK50 hnBound) hH13
      fitMaxAcc := by
        show max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat + maxForwardJumps + 2 < 2 ^ w
        rw [hJumps, hFsCap]
        rcases le_total ((2 * q + 1) * (25000 + 1)) (2 ^ 58 - 1) with hle | hge
        · rw [Nat.max_eq_right hle]; exact lt_of_lt_of_le (by norm_num) hpow64
        · rw [Nat.max_eq_left hge]
          exact lt_of_le_of_lt
            (le_trans (show (2 * q + 1) * (25000 + 1) + 25000 + 2 ≤ 50002 * (q + 2) by omega)
              (Nat.mul_le_mul_right _ (by norm_num : 50002 ≤ 2 ^ 50))) hH1 }

@[expose] def redFSAuthBInit (w q : ℕ) : ℕ :=
  let qPtLam := 3002 * 1024 + w + 13000
  let qPrf := 3002 * 1024 + w + 112000
  let qExp := 3002 * 1024 + w + 38000
  let qSmp := 149 * 1024 + w + 2000
  let qEq := 3002 * 1024 + w + 162000
  let qBase := 3002 * 1024 + w + 13000
  let qDh := 3002 * 1024 + w + 112000
  12 + (qPtLam + (qPrf + qExp) + max (qSmp + 6 + (qPrf + qExp)) ((q + 1) * qEq + 6)) +
    2 * ((qBase + qDh) + 8 * (q + 1) * qEq) + 4 * (q + 1) * qEq

theorem redFSAuthBInit_le_fig8XI {ℓ w q : ℕ} (hw192 : w ≤ 192) :
    2 ^ 20 + redFSAuthBInit w q ≤ fig8XI ℓ q := by
  unfold redFSAuthBInit fig8XI; dsimp only
  have hEqB : 3002 * 1024 + w + 162000 ≤ 3300000 := by omega
  have h1 := Nat.mul_le_mul_left (q + 1) hEqB
  have h8 := Nat.mul_le_mul_left (8 * (q + 1)) hEqB
  have h4 := Nat.mul_le_mul_left (4 * (q + 1)) hEqB
  omega

private def VpInitOK {ℓ : ℕ} {Pt : Type} (sIdxCap : ℕ)
    (vp : (mapTy (fSortCKA ℓ Pt) (FsVpRaw ℓ Pt)).denote) : Prop :=
  vp.2.2.2.2.2.2 = 0 ∧
  (∀ ss, vp.2.2.1 = some (.inl ss) → ss.2 = 0) ∧
  (∀ sIdx, vp.2.2.1 = some (.inr sIdx) → sIdx ≤ sIdxCap) ∧
  (∀ e > 0, vp.2.2.2.1 e = none) ∧
  (∀ e sIdx, vp.2.2.2.1 e = some (.inr sIdx) → sIdx ≤ sIdxCap) ∧
  (∀ e rs, vp.2.2.2.1 e = some (.inl rs) → rs.2.1 = 0 ∧ rs.2.2 = [])

theorem redFSAuth_init_substSrcOK {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1)) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let Wd := FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    let idOf := idsOf idA idB
    let gMain := decide (j = 0)
    let par := decide (Party.senderOf t == .A)
    let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
    let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
    let mapSamp := fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [.unit])
      (envInitTop2 (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)) (.snd (.var .zero))
      (fun ρ => (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ fsAuthRInitPred ℓ w Pt (envHd ρ).2)
      R.init
      (fun _ v =>
        FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf q
          ((v.1.2, (idOf .A, idOf .B)), v.2))
      (redFSAuthBInit w q) := by
  intro hw0 Ans Wd B0 sIdx qR idOf gMain par M R mapSamp qImpl
  let AnsR : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0 := Ans
  let FOps := atomicFig8Ops ℓ Pt C Dh encPt encT lam
  let OO := FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0
  let RSt := routerStTy ℓ Pt
  let MbInv := MbHsInv (ℓ := ℓ) (Pt := Pt)
  let sIdxCap := sIdxCapOf q qep'
  have hw64 : 64 ≤ w := hWin.1
  have wf := fsAuthWordFit_of_bounds hw64 hℓ hW hqep' htL
  let qb := primQueryBnd_fsQC (ℓ := ℓ) (w := w) (n := n) (q := q)
    hWin hLawfulPt hPt C K Dh encPt encT decT lam
  have hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6 :=
    le_of_eq (sessDynKit_ws_eq_6 hWin.1 hWin.2
      (fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam)
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q)
      (UniformSamplerTag.base AtomicBaseUnif.bv256) ())
  let env0 := envInitTop2 (O := FOps) (auxT := .prod IdKey IdKey) (rStTy := RSt)
  have henv0 := isWireOnly_envInitTop2 (O := FOps) (auxT := .prod IdKey IdKey) (rStTy := RSt)
  have henv1 := isWireOnly_liftEnvFst (a := .bool) (rStTy := RSt) henv0
  have henv2 := isWireOnly_liftEnvFst (a := BV256) (rStTy := RSt) henv1
  have henv3 := isWireOnly_liftEnvFst (a := BV256) (rStTy := RSt) henv2
  let tupRootT : Ty (FsMultiSig ℓ Pt) :=
    .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) (FsMultiHsRawTy ℓ Pt)
  have henv4 := isWireOnly_liftEnvFst (a := mapTy M.fSort tupRootT) (rStTy := RSt) henv3
  let GsInit (g : (mapTy M.fSort (FsGsRaw ℓ Pt)).denote) : Prop :=
    VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap g.1.1 ∧ VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap g.1.2 ∧
    g.2.1 = false ∧ g.2.2.1 = false ∧ g.2.2.2.1 = (0, 0) ∧ g.2.2.2.2.1 = (0, 0) ∧
    g.2.2.2.2.2.1 = none ∧ g.2.2.2.2.2.2.1 = [] ∧ g.2.2.2.2.2.2.2.1 = [] ∧
    g.2.2.2.2.2.2.2.2.2.1 = (fun _ => 0, fun _ => 0) ∧
    g.2.2.2.2.2.2.2.2.2.2.1 = [] ∧ g.2.2.2.2.2.2.2.2.2.2.2 = []
  let Δ0 : List (Ty (atomicSig ℓ Pt)) :=
    [.prod .unit RSt, .prod (.prod IdKey IdKey) RSt,
     .prod (.prod .unit (.prod IdKey IdKey)) RSt, .unit]
  let Qraw : Env Δ0 → (Unit × (FsAuthStTy ℓ Pt).denote) × (RSt).denote → Prop :=
    fun _ v => (GsInit v.1.2.1.1 ∧ v.1.2.2 = none) ∧
      MbInv sIdxCap 1 1 0 v.1.2.1.2.1 ∧ fsAuthRInitPred ℓ w Pt v.2
  let LRe {Δ₁ t} := liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (Γ := Δ₁) (t := t)
  have mkOp : ∀ {Γ₁ : List (Ty (FsMultiSig ℓ Pt))} {o : OO.Op} {aE : Expr OO Γ₁ (OO.dom o)}
      {P₁ : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ₁) → Prop}
      {Qop : (mapTy M.fSort (OO.cod o)).denote → Prop} {Bo : ℕ},
      noOpExpr aE = true →
      (∀ ρ₀, P₁ ρ₀ → EnvFitsW w (aEnc ℓ Pt) ρ₀ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M aE) ρ₀) →
      SessOK w (aEnc ℓ Pt) AnsR Wd (fun _ => True) (LRe (M.opMacro o)) (fun _ r => Qop r) Bo →
      SessOK w (aEnc ℓ Pt) AnsR Wd P₁
        (LRe (compilePureAuxExpr M (Expr.op (O := OO) o aE))) (fun _ r => Qop r) Bo :=
    fun hNo hFa hO =>
      (liftReE_pureAux_op (Ans := AnsR) (Wd := Wd) M _ (Qa := fun _ _ => True) (Pop := fun _ => True)
        (sNoOp (M := M) (A := AnsR) (Wd := Wd) _ hNo hFa (fun _ _ _ => trivial))
        (fun _ _ _ _ => trivial) hO).conseq (fun _ h => h) (fun _ _ _ ⟨_, _, hr⟩ => hr) (Nat.zero_add _).le
  refine SubstSrcOK.conseq (M := M) (t := .prod .unit R.σ)
    (Q := fun ρ v => Qraw ρ v ∧ ValFitsW w (aEnc ℓ Pt) (.prod (.prod .unit (FsAuthStTy ℓ Pt)) RSt) v)
    (B := redFSAuthBInit w q) ?_ (fun _ h => h)
    (fun _ v _ ⟨⟨⟨hGs, _⟩, hMb, hR⟩, hFitS, hFitR⟩ => ?_) le_rfl
  · refine sWithFits (M := M) (t := .prod .unit R.σ) (Q := Qraw) ?_
    dsimp only [R, redFSAuthMultiBucketProg, initFSMultiBucketAuthEStateC]
    let esT := CryptoGames.SM.Engine.esTy (FsAuthVpRawTy ℓ Pt) (FsMultiHsRawTy ℓ Pt)
    let Qes : Env Δ0 → (mapTy M.fSort esT).denote × (RSt).denote → Prop := fun _ ve =>
      GsInit ve.1.1 ∧ MbInv sIdxCap 1 1 0 ve.1.2.1 ∧ fsAuthRInitPred ℓ w Pt ve.2
    have hEs : SubstSrcOK K decT hw0 (aEnc ℓ Pt) AnsR Wd M mapSamp qImpl (Γ := [.unit])
        env0 (.snd (.var .zero))
        (fun ρ => (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ fsAuthRInitPred ℓ w Pt (envHd ρ).2)
        (initFSMultiBucketAuthEStateC (q + 1) 1 qep' gMain tL par (.bool false))
        Qes (redFSAuthBInit w q) := by
      dsimp only [initFSMultiBucketAuthEStateC]
      have hb0 := sRet (M := M) (mapSamp := mapSamp) (qImpl := qImpl) (enc := aEnc ℓ Pt)
        (A := AnsR) (Wd := Wd) (Γ := [.unit]) (t := .bool) (envMap := env0) (rExpr := .snd (.var .zero))
        (B := 0)
        (P := fun ρ => (e1 ρ).1 = (idOf .A, idOf .B) ∧ fsAuthRInitPred ℓ w Pt (envHd ρ).2)
        (e := .bool false) (Q := fun _ v => v.1 = false ∧ fsAuthRInitPred ℓ w Pt v.2)
        henv0 rfl rfl (fun _ _ _ => trivial) (fun ρ hp => ⟨rfl, by rcases ρ with _ | ⟨_, _⟩; exact hp.2⟩)
      have mkBv : ∀ {Γs : List (Ty (FsMultiSig ℓ Pt))} {Δs : List (Ty (atomicSig ℓ Pt))} {aS : Ty (atomicSig ℓ Pt)}
          (eM : ∀ ⦃u⦄, Var (mapCtx M.fSort (.prod IdKey IdKey) Γs) u → Expr FOps (.prod aS RSt :: Δs) u)
          (s : CryptoGames.CKA.CKASamp) (hs : s = .kr ∨ s = .kc ∨ s = .ccoins ∨ s = .k)
          (hTy : mapTy M.fSort ((FsMultiIface ℓ Pt).smp.sTy s) = BV256)
          (Pb : Env (.prod aS RSt :: Δs) → Prop),
          SubstSrcOK K decT hw0 (aEnc ℓ Pt) AnsR Wd M mapSamp qImpl (Γ := Γs) eM (.snd (.var .zero))
            (fun ρs => Pb ρs ∧ fsAuthRInitPred ℓ w Pt (envHd ρs).2) (.sample s .unit)
            (fun ρs v => Pb ρs ∧ fsAuthRInitPred ℓ w Pt v.2) 6 := fun eM s hs hTy Pb =>
        SubstSrcOK.sample_bv256_fsMulti (idOf := idOf) (Ans := AnsR) (Wd := Wd)
          stage la sIdx qep' qR B0 eM (.snd (.var .zero)) rfl (fun _ _ => trivial) s hs
          (fun _ _ _ => ⟨hWs, fun y _ => valFitsW_bv256 hw64 y⟩)
          (fun ρs v => Pb ρs ∧ fsAuthRInitPred ℓ w Pt v.2)
          (fun ρs _ hp _ => ⟨hp.1, by rcases ρs with _ | ⟨_, _⟩; exact hp.2⟩) hTy
      have hkr := mkBv (Γs := [.bool, .unit]) (liftEnvFst (a := .bool) (rStTy := RSt) env0)
        .kr (Or.inl rfl) rfl (fun ρ1 => (envHd ρ1).1 = false)
      have hkc := mkBv (Γs := [.base .kr, .bool, .unit])
        (liftEnvFst (a := BV256) (rStTy := RSt) (liftEnvFst (a := .bool) (rStTy := RSt) env0))
        .kc (Or.inr (Or.inl rfl)) rfl (fun ρ2 => (e1 ρ2).1 = false)
      let Γ3 : List (Ty (FsMultiSig ℓ Pt)) := [.base .kc, .base .kr, .bool, .unit]
      have hArgsRoot : SessOK w (aEnc ℓ Pt) AnsR Wd
          (fun (_ : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ3)) => True)
          (LRe (compilePureAuxExpr M (.pair mbHsEmptyE (.pair (.nat 0) (.pair (.bool false)
            (.pair (Expr.op (O := OO) CKAOp.lamI .unit) (Expr.op (O := OO) CKAOp.prngInit .v1)))))))
          (fun ρ₀ tup => MbInv sIdxCap 0 0 0 tup.1 ∧
            tup.2.1 = (compilePureAuxExpr M (.nat 0 : Expr OO Γ3 .nat)).eval ρ₀) qb.qPtLam :=
        (liftReE_pair
          (sNoOp (M := M) (A := AnsR) (Wd := Wd) (mbHsEmptyE : Expr OO Γ3 (FsMultiHsRawTy ℓ Pt))
            rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩)
            (fun _ _ _ => MbHsInv.empty sIdxCap 0 0 0))
          (liftReE_pair (liftReE_nat (enc := aEnc ℓ Pt) (A := AnsR) (Wd := Wd) _ 0 wf.fit0)
            (liftReE_pair (liftReE_bool (enc := aEnc ℓ Pt) (A := AnsR) (Wd := Wd) _ false)
              (liftReE_pair
                (mkOp (Γ₁ := Γ3) (o := CKAOp.lamI) (aE := .unit) rfl (fun _ _ _ => trivial)
                  (lamIExpr_ok (A := AnsR) hw64 hPt qb _))
                (mkOp (Γ₁ := Γ3) (o := CKAOp.prngInit) (aE := .v1) rfl (fun _ _ _ => trivial)
                  (prngInitExpr_ok (A := AnsR) _)))))).conseq
          (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) (by omega)
      have hRoot := rootFSMultiBucketAuthC_ok (Ans := AnsR) (Wd := Wd) hw64 hPt qb hWs
        stage la par sIdx qep' qR B0 (q + 1) 1 tL
        wf.fitL (fits_mono (by omega) wf.fitQep2) wf.fit3
        (fun x hx => fits_mono (by omega) (wf.fitTL x hx)) wf.fitTH wf.fit1
        (Γ := Γ3) (liftEnvFst (liftEnvFst (liftEnvFst env0))) (.snd (.var .zero)) henv3 rfl
        mbHsEmptyE (.nat 0) (.bool false) (Expr.op (O := OO) CKAOp.lamI .unit)
        (Expr.op (O := OO) CKAOp.prngInit .v1)
        (P := fun ρ3 => (e2 ρ3).1 = false ∧ fsAuthRInitPred ℓ w Pt (envHd ρ3).2)
        (fun _ _ => trivial) hArgsRoot
      let Γ4 : List (Ty (FsMultiSig ℓ Pt)) := tupRootT :: Γ3
      let P4 : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ4) → Prop := fun ρ₀ =>
        MbInv sIdxCap 1 0 0 (envHd ρ₀).2 ∧ e3 ρ₀ = false
      let regPE : Expr OO Γ4 (.prod (.opt .nat) (FsMultiHsRawTy ℓ Pt)) :=
        if gMain then regSessOptMultiBucketE (q + 1) true tL (.snd .v0) (.nat 0) (.snd (.snd (.fst .v0)))
        else .pair .none (.snd .v0)
      have hRegP : SessOK w (aEnc ℓ Pt) AnsR Wd P4 (LRe (compilePureAuxExpr M regPE))
          (fun _ res => (∀ sIdx', res.1 = some sIdx' → sIdx' ≤ sIdxCap) ∧
            MbInv sIdxCap 1 1 0 res.2) (4 * (q + 1) * qb.qPtEq) := by
        dsimp only [regPE]; cases gMain
        · exact (SessOK.liftRe_ret (w := w) (enc := aEnc ℓ Pt) (A := AnsR) (Wd := Wd) (B := 0)
            (.pair (.none (t := .nat)) (.snd (.var .zero))) rfl (fun _ _ _ => by simp [exprFitsW])
            (fun ρ₀ hp₀ _ => by
              rcases ρ₀ with _ | ⟨⟨_, _⟩, _⟩
              exact ⟨(fun _ h => by cases h), hp₀.1.mono le_rfl (Nat.le_succ _) le_rfl⟩)
            (fun _ _ _ => le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)
        · exact regSessOptMultiBucketE_ok (Ans := AnsR) (Wd := Wd) hw64 qb q qep' qR B0 (q + 1)
            true tL le_rfl wf.fitL1 wf.fitTH le_rfl wf.fitSIdx (.snd .v0) (.nat 0)
            (.snd (.snd (.fst .v0))) rfl rfl rfl (fun _ _ _ => ⟨trivial, wf.fit0, trivial⟩)
            (fun ρ₀ hp₀ => by rcases ρ₀ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hp₀.1, fun _ _ => Nat.zero_le _⟩)
      have mkSv : ∀ {α : Ty (FsMultiSig ℓ Pt)} {eInl : Expr OO Γ4 α}
          {Pα : (mapTy M.fSort α).denote → Prop},
          SessOK w (aEnc ℓ Pt) AnsR Wd P4 (LRe (compilePureAuxExpr M eInl)) (fun _ x => Pα x) 0 →
          SessOK w (aEnc ℓ Pt) AnsR Wd P4
            (LRe (compilePureAuxExpr M (.caseOpt (.fst regPE) (.inl eInl) (.inr .v0))))
            (fun _ sv => (∀ a, sv = .inl a → Pα a) ∧ (∀ sIdx', sv = .inr sIdx' → sIdx' ≤ sIdxCap))
            (4 * (q + 1) * qb.qPtEq) := fun hInl =>
        (liftReE_caseOpt (Qa := fun _ x => x ≤ sIdxCap) (Bbody := 0) (liftReE_fst hRegP)
          (fun _ x _ ⟨_, hp, h1⟩ => hp.1 x h1.symm)
          ((liftReE_inl hInl).conseq (fun _ h => h.1)
            (fun _ _ _ ⟨_, ha, hEq⟩ =>
              ⟨(fun _ h => by rw [hEq] at h; cases h; exact ha), fun _ h => by rw [hEq] at h; cases h⟩) le_rfl)
          ((liftReE_inr (liftReE_var _ .zero)).conseq (fun _ h => h)
            (fun ρ' _ hp' ⟨_, hx, hEq⟩ => by
              rcases ρ' with _ | ⟨_, _⟩
              exact ⟨(fun _ h => by rw [hEq] at h; cases h),
                fun _ h => by rw [hEq] at h; cases h; subst hx; exact hp'.2⟩) le_rfl)).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by omega)
      let ssv0E : Expr OO Γ4 (.sum (.base .ss) .nat) :=
        .caseOpt (.fst regPE) (.inl (Expr.op (O := OO) CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0)
      let rsv0E : Expr OO Γ4 (.sum (.base .rs) .nat) :=
        .caseOpt (.fst regPE) (.inl (Expr.op (O := OO) CKAOp.fsInitReceiver (.fst (.snd (.fst .v0))))) (.inr .v0)
      have hSsv0 := mkSv (Pα := fun (s : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) => s.2 = 0)
        (mkOp (o := CKAOp.fsInitSender) (aE := .fst (.snd (.fst .v0))) rfl
          (fun _ _ _ => trivial) (fsInitSendExpr_ok (A := AnsR) hw64 _))
      have hRsv0 := mkSv (Pα := fun (s : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => s.2.1 = 0 ∧ s.2.2 = [])
        (mkOp (o := CKAOp.fsInitReceiver) (aE := .fst (.snd (.fst .v0))) rfl
          (fun _ _ _ => trivial) (fsInitRecvExpr_ok (A := AnsR) hw64 _))
      let pABE : Expr OO Γ4 _ :=
        mkPartiesE (Expr.op (O := OO) CKAOp.ckaInitA .v1) (Expr.op (O := OO) CKAOp.ckaInitB .v1)
          (.fst (.fst .v0)) ssv0E rsv0E
      have hPAB : SessOK w (aEnc ℓ Pt) AnsR Wd P4 (LRe (compilePureAuxExpr M pABE))
          (fun _ pAB => VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap pAB.1 ∧
            VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap pAB.2)
          ((qb.qPtBase + qb.qPtDh) + 8 * (q + 1) * qb.qPtEq) := by
        let tup5T : Ty (FsMultiSig ℓ Pt) :=
          .prod (.base .γ) (.prod (.base .γ) (.prod (.base .sig)
            (.prod (.sum (.base .ss) .nat) (.sum (.base .rs) .nat))))
        have hBody := sNoOp (M := M) (A := AnsR) (Wd := Wd) (Γ := tup5T :: Γ4)
          (t := .prod (FsAuthVpRawTy ℓ Pt) (FsAuthVpRawTy ℓ Pt))
          (.pair (vpMk (.bool (CryptoGames.SM.partyEnc .A)) (.fst (.snd (.snd .v0))) .none
              (.tset (.tconst .none) (.nat 0) (.some (.snd (.snd (.snd (.snd .v0))))))
              (.fst .v0) .none (.nat 0))
            (vpMk (.bool (CryptoGames.SM.partyEnc .B)) (.fst (.snd (.snd .v0)))
              (.some (.fst (.snd (.snd (.snd .v0))))) (.tconst .none)
              (.fst (.snd .v0)) .none (.nat 0))) rfl
          (P := fun ρ5 => P4 (envTl ρ5) ∧
            (True ∧ True ∧ True ∧
              ((∀ ss, (envHd ρ5).2.2.2.1 = .inl ss → ss.2 = 0) ∧
               (∀ sIdx', (envHd ρ5).2.2.2.1 = .inr sIdx' → sIdx' ≤ sIdxCap)) ∧
              ((∀ rs, (envHd ρ5).2.2.2.2 = .inl rs → rs.2.1 = 0 ∧ rs.2.2 = []) ∧
               (∀ sIdx', (envHd ρ5).2.2.2.2 = .inr sIdx' → sIdx' ≤ sIdxCap))))
          (Q := fun _ pAB => VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap pAB.1 ∧
            VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap pAB.2)
          (fun _ _ _ => ⟨⟨trivial, trivial, trivial, ⟨trivial, wf.fit0, trivial⟩,
              trivial, trivial, wf.fit0⟩,
            ⟨trivial, trivial, trivial, trivial, trivial, trivial, wf.fit0⟩⟩)
          (fun ρ5 hp5 _ => by
            rcases ρ5 with _ | ⟨⟨γA0, γB0, σ0, ssB0, rsA0⟩, _⟩
            obtain ⟨_, _, _, _, hSs, hRs⟩ := hp5; dsimp only [envHd_cons] at hSs hRs
            refine ⟨⟨rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
              (fun e he => ite_eq_right_iff.mpr fun h => by
                change 0 < e at he; change e = 0 at h; omega),
              (fun e sIdx' he => by
                change (if e = 0 then some rsA0 else none) = some (.inr sIdx') at he
                split_ifs at he; exact hRs.2 sIdx' (Option.some.inj he)),
              (fun e rs he => by
                change (if e = 0 then some rsA0 else none) = some (.inl rs) at he
                split_ifs at he; exact hRs.1 rs (Option.some.inj he))⟩,
              ⟨rfl, (fun ss h => hSs.1 ss (Option.some.inj h)),
               (fun sIdx' h => hSs.2 sIdx' (Option.some.inj h)),
               (fun _ _ => rfl), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩⟩)
        dsimp only [pABE, mkPartiesE, compilePureAuxExpr]
        exact (liftReE_letE (liftReE_pair
          (mkOp (Γ₁ := Γ4) (o := CKAOp.ckaInitA) (aE := .v1) (P₁ := P4) rfl
            (fun _ _ _ => trivial) (ckaInitAExpr_ok (A := AnsR) hw64 hPt qb _))
          (liftReE_pair
            (mkOp (Γ₁ := Γ4) (o := CKAOp.ckaInitB) (aE := .v1) (P₁ := P4) rfl
              (fun _ _ _ => trivial) (ckaInitBExpr_ok (A := AnsR) _))
            (liftReE_pair
              (sNoOp (A := AnsR) (Wd := Wd) (.fst (.fst .v0) : Expr OO Γ4 (.base .sig)) rfl
                (P := P4) (Q := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial))
              (liftReE_pair hSsv0 hRsv0)))) hBody).conseq
          (fun _ h => h) (fun _ _ _ h => h) (by simp only [Nat.mul_assoc]; omega)
      have hGsTail := sNoOp (M := M) (A := AnsR) (Wd := Wd) (Γ := Γ4)
        (t := .prod .bool (.prod .bool (.prod (.prod .nat .nat) (.prod (.prod .nat .nat)
          (.prod (.opt .nat) (.prod (.list (FsRecRaw ℓ Pt)) (.prod (.list CryptoGames.SM.posTy)
            (.prod (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool)))
              (.prod (.prod (.tbl .nat) (.tbl .nat)) (.prod (.list .nat) (.list (.prod .bool .nat))))))))))))
        (.pair (.v3 : Expr OO Γ4 .bool)
          (.pair (.bool false) (.pair (.pair (.nat 0) (.nat 0)) (.pair (.pair (.nat 0) (.nat 0))
            (.pair (.none (t := .nat)) (.pair (.nil (t := CryptoGames.SM.Engine.cRecTy))
              (.pair (.nil (t := CryptoGames.SM.posTy))
                (.pair (.pair (.tconst (.tconst (.bool false))) (.tconst (.tconst (.bool false))))
                  (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0)))
                    (.pair (.nil (t := .nat)) (.nil (t := .prod .bool .nat)))))))))))) rfl
        (P := P4) (Q := fun _ tl => tl.1 = false ∧ tl.2.1 = false ∧ tl.2.2.1 = (0, 0) ∧
          tl.2.2.2.1 = (0, 0) ∧ tl.2.2.2.2.1 = none ∧ tl.2.2.2.2.2.1 = [] ∧
          tl.2.2.2.2.2.2.1 = [] ∧ tl.2.2.2.2.2.2.2.2.1 = (fun _ => 0, fun _ => 0) ∧
          tl.2.2.2.2.2.2.2.2.2.1 = [] ∧ tl.2.2.2.2.2.2.2.2.2.2 = [])
        (fun _ _ _ => ⟨trivial, trivial, ⟨wf.fit0, wf.fit0⟩, ⟨wf.fit0, wf.fit0⟩,
          trivial, trivial, trivial, ⟨trivial, trivial⟩, ⟨wf.fit0, wf.fit0⟩, trivial, trivial⟩)
        (fun ρ₀ hp₀ _ => by
          rcases ρ₀ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨hp₀.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have hEsExpr : SessOK w (aEnc ℓ Pt) AnsR Wd P4
          (LRe (compilePureAuxExpr M (esMk (cGsInitE (.fst pABE) (.snd pABE) .v3) (.snd regPE) (.bool false))))
          (fun _ es => GsInit es.1 ∧ MbInv sIdxCap 1 1 0 es.2.1)
          (2 * ((qb.qPtBase + qb.qPtDh) + 8 * (q + 1) * qb.qPtEq) + 4 * (q + 1) * qb.qPtEq) := by
        dsimp only [esMk, cGsInitE, compilePureAuxExpr]
        exact SessOK.conseq
          (liftReE_pair (liftReE_pair (liftReE_pair (liftReE_fst hPAB) (liftReE_snd hPAB)) hGsTail)
            (liftReE_pair (liftReE_snd hRegP)
              (liftReE_bool (enc := aEnc ℓ Pt) (A := AnsR) (Wd := Wd) _ false)))
          (fun _ h => h)
          (fun _ _ _ ⟨⟨⟨⟨_, hp1, h1⟩, ⟨_, hp2, h2⟩⟩, htl⟩, ⟨_, hreg, h3⟩, _⟩ =>
            ⟨⟨h1 ▸ hp1.1, h2 ▸ hp2.2, htl⟩, h3 ▸ hreg.2⟩)
          (by simp only [Nat.mul_assoc]; omega)
      refine sBind (M := M) hb0
        (sBind (M := M) (hkr.conseq (fun _ hp1 => hp1.2) (fun _ _ _ h => h) le_rfl)
          (sBind (M := M) (hkc.conseq (fun _ hp2 => hp2.2) (fun _ _ _ h => h) le_rfl)
            (sBind (M := M) (hRoot.conseq (fun _ hp3 => hp3.2) (fun _ _ _ h => h) le_rfl)
              (SubstSrcOK.ret_src henv4 rfl hEsExpr
                (fun ρ4 hp4 => by
                  rcases ρ4 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
                  exact ⟨hp4.2.2.1, hp4.1.1.1.2.1⟩)
                (fun ρ4 _ hp4 ⟨hGs, hMb⟩ => by
                  rcases ρ4 with _ | ⟨⟨_, r4⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
                  dsimp only [envHd_cons, envTl_cons] at hp4
                  exact ⟨hGs, hMb, by
                    change fsAuthRInitPred ℓ w Pt r4; rw [hp4.2.2.2]; exact hp4.1.2.2⟩))
              le_rfl) le_rfl) le_rfl)
        (by dsimp only [qb, primQueryBnd_fsQC, redFSAuthBInit]; simp only [Nat.mul_assoc]; omega)
    have henvEs := isWireOnly_liftEnvFst (a := mapTy M.fSort esT) (rStTy := RSt) henv0
    exact sBind (M := M) hEs
      (sRet (M := M) (A := AnsR) (Wd := Wd) (Γ := [esT, .unit])
        (envMap := liftEnvFst env0) (rExpr := .snd (.var .zero)) henvEs rfl rfl
        (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; unroll_env; cpa_eval
          exact ⟨⟨hp1.2.1, rfl⟩, hp1.2.2.1, hp1.2.2.2⟩)) (Nat.add_zero _).le
  · obtain ⟨hVpA, hVpB, _, _, hEp, hIdx, hTL, hTr, hCh, hMa, hLk, hCr⟩ := hGs
    have hq0 : q - q = 0 := Nat.sub_self q
    refine
      { valFits_s := hFitS.2, valFits_r := hFitR, aux_eq := rfl
        router_inv := ⟨0, Nat.zero_le _, hR.1⟩
        vp_ok := fun vp hvp => by
          have ⟨htcur, hss, hsIdxS, hvRgt, hvRinr, hvRinl⟩ :
              VpInitOK (ℓ := ℓ) (Pt := Pt) sIdxCap vp := by rcases hvp with rfl | rfl <;> assumption
          refine ⟨htcur ▸ Nat.zero_le _, fun ss h => (hss ss h) ▸ Nat.zero_le _, hsIdxS,
            fun e he => hvRgt e (htcur ▸ he), hvRinr,
            fun e rs hrs => by obtain ⟨h1, h2⟩ := hvRinl e rs hrs; simp [h1, h2], ?_⟩
          rw [htcur]; dsimp only [List.range, List.range.loop, List.map, List.sum_cons, List.sum_nil]
          cases h0 : vp.2.2.2.1 0 with
          | none => exact Nat.zero_le _
          | some sv => cases sv with
            | inl rs => dsimp only; rw [(hvRinl 0 rs h0).2]; exact Nat.zero_le _
            | inr _ => exact Nat.zero_le _
        ep_le := by rw [hEp]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        idx_le := by rw [hIdx]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        tL_le := fun _ hx => by rw [hTL] at hx; cases hx
        trans_len := by rw [hTr]; exact Nat.zero_le _
        trans_ok := fun _ hx => by rw [hTr] at hx; cases hx
        chall_len := by rw [hCh]; exact Nat.zero_le _
        maxAcc_le := fun _ => by
          rw [congrArg Prod.fst hMa, congrArg Prod.snd hMa]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        leaks_len := by rw [hLk]; exact Nat.zero_le _
        corrs_len := by rw [hCr]; exact Nat.zero_le _
        cache_ok := hMb.1
        tbl_len := fun e => (hMb.2.1 e).trans (by rw [hq0])
        sess_len := fun e => (hMb.2.2.1 e).trans (by rw [hq0])
        book_ok := fun sIdx' bk hbk => by
          obtain ⟨b1, b2, b3⟩ := hMb.2.2.2 sIdx' bk hbk
          exact ⟨b1.trans (Nat.zero_le _), b2.trans (Nat.zero_le _), b3⟩ }

end InitDischarge

/-! ## §5. `.tr` & `.cr` Arm Discharges & Concrete `FsAuthQPre`/`FsAuthQPost` -/

section TrCrDischarge

open _root_.CryptoGames.SM (boolEq isSomeE maxN maxOptE orE otherE pGet pSet posSender)
open _root_.CryptoGames.SM.Engine (cAfterCorrE cCompInsertE cEpMgmtE cGsB cGsChall cGsComp
  cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSt cGsTL cGsTrans cGsWin cLeakE cRecPos
  cRecordE cSafeChE esAbort esG esH esMk realPartyE vSendC vSendStep1C vpΓ vpId vpMk vpRoot
  vpSetVS vpTcur vpTcurNat vpVR vpVS)

abbrev FsAuthGsRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) := FsGsRaw ℓ Pt
abbrev FsAuthGsTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := mapTy (fSortCKA ℓ Pt) (FsAuthGsRawTy ℓ Pt)
abbrev FsAuthRecRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) := FsRecRaw ℓ Pt

/-- Per-party reachability invariant at `used` elapsed queries. -/
@[expose] def VpReachOK {ℓ : ℕ} {Pt : Type} (sIdxCap used : ℕ)
    (vp : (FsAuthVpTy ℓ Pt).denote) : Prop :=
  vp.2.2.2.2.2.2 ≤ used ∧
  (∀ ss, vp.2.2.1 = some (.inl ss) → ss.2 ≤ used) ∧
  (∀ sIdx, vp.2.2.1 = some (.inr sIdx) → sIdx ≤ sIdxCap) ∧
  (∀ e > vp.2.2.2.2.2.2, vp.2.2.2.1 e = none) ∧
  (∀ e sIdx, vp.2.2.2.1 e = some (.inr sIdx) → sIdx ≤ sIdxCap) ∧
  (∀ e rs, vp.2.2.2.1 e = some (.inl rs) →
    rs.2.1 ≤ used * (maxForwardJumps + 1) ∧ rs.2.2.length ≤ used * maxForwardJumps) ∧
  ((List.range (vp.2.2.2.2.2.2 + 1)).map fun e =>
    match vp.2.2.2.1 e with | some (.inl rs) => rs.2.2.length | _ => 0).sum ≤
    used * maxForwardJumps

theorem VpReachOK.mono {ℓ : ℕ} {Pt : Type} {sIdxCap u₁ u₂ : ℕ} (hu : u₁ ≤ u₂)
    {vp : (FsAuthVpTy ℓ Pt).denote} (h : VpReachOK sIdxCap u₁ vp) :
    VpReachOK sIdxCap u₂ vp := by
  have hm1 := Nat.mul_le_mul_right (maxForwardJumps + 1) hu
  have hm0 := Nat.mul_le_mul_right maxForwardJumps hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1.trans hu, fun ss hs => (h2 ss hs).trans hu, h3, h4, h5,
    fun e rs hrs => ⟨(h6 e rs hrs).1.trans hm1, (h6 e rs hrs).2.trans hm0⟩, h7.trans hm0⟩

/-- Compact game-state slice of `FsAuthReach` at `used` elapsed queries. -/
structure FsAuthGsInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (sIdxCap qep' used leakCap maxAccCap : ℕ) (g : (FsAuthGsTy ℓ Pt).denote) : Prop where
  vpA : VpReachOK sIdxCap used g.1.1
  vpB : VpReachOK sIdxCap used g.1.2
  ep_le : g.2.2.2.1.1 ≤ qep' + 2 ∧ g.2.2.2.1.2 ≤ qep' + 2
  idx_le : g.2.2.2.2.1.1 ≤ used ∧ g.2.2.2.2.1.2 ≤ used
  tL_le : ∀ x, g.2.2.2.2.2.1 = some x → x ≤ qep' + 2
  trans_len : g.2.2.2.2.2.2.1.length ≤ used
  trans_ok : ∀ rec ∈ g.2.2.2.2.2.2.1,
    rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
    (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25
  chall_len : g.2.2.2.2.2.2.2.1.length ≤ used
  maxAcc_le : ∀ e, g.2.2.2.2.2.2.2.2.2.1.1 e ≤ maxAccCap ∧ g.2.2.2.2.2.2.2.2.2.1.2 e ≤ maxAccCap
  leaks_len : g.2.2.2.2.2.2.2.2.2.2.1.length ≤ leakCap
  corrs_len : g.2.2.2.2.2.2.2.2.2.2.2.length ≤ leakCap

private theorem FsAuthGsInv.monoLeak {ℓ sIdxCap qep' used l1 l2 maxAccCap : ℕ} {Pt : Type} [BitCodec Pt]
    {g : (FsAuthGsTy ℓ Pt).denote} (h : FsAuthGsInv sIdxCap qep' used l1 maxAccCap g) (hl : l1 ≤ l2) :
    FsAuthGsInv sIdxCap qep' used l2 maxAccCap g :=
  ⟨h.vpA, h.vpB, h.ep_le, h.idx_le, h.tL_le, h.trans_len, h.trans_ok, h.chall_len, h.maxAcc_le,
   h.leaks_len.trans hl, h.corrs_len.trans hl⟩

theorem _root_.Computational.Proofs.WordRAM.Session.RedFSAuthReach.FsAuthReach.toInv
    {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    {gMain la : Bool} {tL : Option ℕ} {par : Bool} {idOf : Party → IdentityKey} {k : ℕ}
    {sr : ((FsAuthStTy ℓ Pt).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote}
    (h : FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k sr) :
    let sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1
    let maxAccCap := max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
    FsAuthGsInv sIdxCap qep' (q - k) (q - k) maxAccCap sr.1.1.1.1 ∧
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap (q - k + 1) (q - k + 1) (q - k) sr.1.1.1.2.1 ∧
    (∃ u ≤ 2 * (q - k), RouterStInv (fsAuthCapK ℓ) u (maxWNat w) sr.2) :=
  ⟨⟨h.vp_ok _ (Or.inl rfl), h.vp_ok _ (Or.inr rfl), h.ep_le, h.idx_le, h.tL_le, h.trans_len,
    h.trans_ok, h.chall_len, h.maxAcc_le, h.leaks_len, h.corrs_len⟩,
   ⟨h.cache_ok, h.tbl_len, h.sess_len, h.book_ok⟩, h.router_inv⟩

theorem FsAuthReach.ofInv {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    {gMain la : Bool} {tL : Option ℕ} {par : Bool} {idOf : Party → IdentityKey} {k : ℕ}
    {st : (FsAuthStTy ℓ Pt).denote} {r : (routerStTy ℓ Pt).denote}
    (hFitS : ValFitsW w (aEnc ℓ Pt) (FsAuthStTy ℓ Pt) st)
    (hFitR : ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r)
    (hGs : FsAuthGsInv ((q + 1) * (qep' + 2) + (q + 1) + 1) qep' (q - k) (q - k)
      (max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat) st.1.1)
    (hMb : MbHsInv (ℓ := ℓ) (Pt := Pt) ((q + 1) * (qep' + 2) + (q + 1) + 1)
      (q - k + 1) (q - k + 1) (q - k) st.1.2.1)
    (hR : ∃ u ≤ 2 * (q - k), RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r) :
    FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
      ((st, (idOf .A, idOf .B)), r) where
  valFits_s := hFitS; valFits_r := hFitR; aux_eq := rfl; router_inv := hR
  vp_ok _ hvp := by rcases hvp with rfl | rfl; exact hGs.vpA; exact hGs.vpB
  ep_le := hGs.ep_le; idx_le := hGs.idx_le; tL_le := hGs.tL_le; trans_len := hGs.trans_len
  trans_ok := hGs.trans_ok; chall_len := hGs.chall_len; maxAcc_le := hGs.maxAcc_le
  leaks_len := hGs.leaks_len; corrs_len := hGs.corrs_len
  cache_ok := hMb.1; tbl_len := hMb.2.1; sess_len := hMb.2.2.1; book_ok := hMb.2.2.2

private abbrev MbHsBookEntryOK (ℓ bkCap : ℕ) {Pt : Type} [BitCodec Pt]
    (entry : Bool × ℕ × List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) : Prop :=
  entry.2.1 ≤ bkCap ∧ entry.2.2.length ≤ bkCap ∧
  ∀ te ∈ entry.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25

private theorem mbHsInv_setBook {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {sIdxCap tblCap sessCap bkCap : ℕ}
    {h : (FsAuthHsTy ℓ Pt).denote} (hInv : MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap h)
    (sIdx' : ℕ) (entry : Bool × ℕ × List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote))
    (hEnt : MbHsBookEntryOK ℓ bkCap entry) :
    MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap
      (h.1, h.2.1, h.2.2.1, Function.update h.2.2.2.1 sIdx' (some entry), h.2.2.2.2) := by
  refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, fun j bk hbk => ?_⟩
  simp only [Function.update] at hbk; split_ifs at hbk with hj
  · subst hj; injection hbk with hbk; subst hbk; exact hEnt
  · exact hInv.2.2.2 j bk hbk

private theorem mbHsGetBookAt_entry_ok {ℓ qep' qR B0 : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {Γ : List (Ty (FsMultiSig ℓ Pt))}
    {sIdxCap tblCap sessCap bkCap : ℕ} {h : (FsAuthHsTy ℓ Pt).denote}
    (hInv : MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap bkCap h)
    (hE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ (FsMultiHsRawTy ℓ Pt))
    (iE : Expr (FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (hh : (compilePureAuxExpr (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0) hE).eval ρ = h) :
    MbHsBookEntryOK ℓ bkCap (Pt := Pt)
      ((compilePureAuxExpr (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0) (mbHsGetBookAt hE iE)).eval ρ) := by
  let M := fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
  cases hbk : h.2.2.2.1 ((compilePureAuxExpr M iE).eval ρ) with
  | none =>
    rw [eval_mbHsGetBookAt_none M hE iE ρ (by rw [hh]; exact hbk)]
    exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ hm => nomatch hm⟩
  | some b =>
    rw [eval_mbHsGetBookAt_some M hE iE ρ (by rw [hh]; exact hbk)]
    exact hInv.2.2.2 _ b hbk

private theorem vpReachOK_step1 {ℓ : ℕ} {Pt : Type} {sIdxCap used : ℕ}
    {s0 : (FsAuthVpTy ℓ Pt).denote} (hs0 : VpReachOK sIdxCap used s0)
    (γ' : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) (T' : Pt) (σ' : BitVec 256)
    (ssv : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ)
    (hssv : (∀ ss, ssv = .inl ss → ss.2 = 0) ∧ (∀ sIdx', ssv = .inr sIdx' → sIdx' ≤ sIdxCap)) :
    VpReachOK sIdxCap (used + 1)
      (s0.1, σ', some ssv, s0.2.2.2.1, γ', some T', s0.2.2.2.2.2.2 + 1) := by
  obtain ⟨h1, _, _, h4, h5, h6, h7⟩ := hs0
  have hm1 := Nat.mul_le_mul_right (maxForwardJumps + 1) (Nat.le_succ used)
  have hm0 := Nat.mul_le_mul_right maxForwardJumps (Nat.le_succ used)
  refine ⟨Nat.succ_le_succ h1,
    (fun ss hs => by injection hs with hs; subst hs; rw [hssv.1 ss rfl]; exact Nat.zero_le _),
    (fun sIdx' hs => by injection hs with hs; exact hssv.2 sIdx' hs),
    (fun e he => h4 e (Nat.lt_of_succ_lt he)), h5,
    (fun e rs hrs => ⟨(h6 e rs hrs).1.trans hm1, (h6 e rs hrs).2.trans hm0⟩), ?_⟩
  dsimp only
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    h4 _ (Nat.lt_succ_self _)]
  exact (Nat.add_zero _).le.trans (h7.trans hm0)

private theorem vpReachOK_setVS {ℓ : ℕ} {Pt : Type} {sIdxCap u : ℕ}
    {s1 : (FsAuthVpTy ℓ Pt).denote} (hs1 : VpReachOK sIdxCap u s1)
    (v' : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ)
    (hv' : (∀ ss', v' = .inl ss' → ss'.2 ≤ u) ∧ (∀ sIdx', v' = .inr sIdx' → sIdx' ≤ sIdxCap)) :
    VpReachOK sIdxCap u
      (s1.1, s1.2.1, some v', s1.2.2.2.1, s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2) :=
  ⟨hs1.1, (fun ss' h => by injection h with h; exact hv'.1 ss' h),
   (fun sIdx' h => by injection h with h; exact hv'.2 sIdx' h),
   hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2⟩

private theorem encode_ct_bounds_of_enc {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {hdr : Header Pt} (hhdr : hdr.1 < 2 ^ 192)
    {ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hbEnc : (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
    (hOptCt : (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ 48 * ℓ + 2 ^ 25 + 640) :
    (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
    (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr, ct)))).length ≤ 48 * ℓ + 2 ^ 26 := by
  refine ⟨hbEnc, ?_⟩
  change (BitCodec.encode (some (hdr, lctOfV ct))).length ≤ 48 * ℓ + 2 ^ 26
  rw [RedFSAuthPosts.encode_opt_fig8Ct_length_eq]
  have hH1 := RedFSAuthPosts.encode_nat_length_le_of_lt_pow hhdr
  have hH2 := RedFSAuthPosts.encode_option_length_le hdr.2 fun p _ => hPt p
  have : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  omega

private theorem encode_ct_bounds_of_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {hdr : Header Pt} (hhdr : hdr.1 < 2 ^ 192)
    {ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote} (hidx : ct.1 < 2 ^ 192)
    (hbytes : ct.2.1.1.length ≤ (18 * ℓ + 2 ^ 14) / 9) :
    (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
    (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr, ct)))).length ≤ 48 * ℓ + 2 ^ 26 := by
  have hbEnc : (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 := by
    rw [bv8List_encode_length]
    have : (2 : ℕ) ^ 14 = 16384 := by norm_num
    have : (2 : ℕ) ^ 25 = 33554432 := by norm_num
    omega
  exact encode_ct_bounds_of_enc hPt hhdr hbEnc (by
    rw [RedFSAuthPosts.encode_opt_lct_length_eq (ℓ := ℓ) (Pt := Pt) ct]
    have hI := RedFSAuthPosts.encode_nat_length_le_of_lt_pow hidx
    rw [bv8List_encode_length] at hbEnc; omega)

private theorem encode_ct_bounds_of_fsAns_tr {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {hdr : Header Pt} (hhdr : hdr.1 < 2 ^ 192)
    {x2 : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote} {ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hAns : fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .tr)) x2 (some ct)) :
    (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
    (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr, ct)))).length ≤ 48 * ℓ + 2 ^ 26 := by
  have h1 : (BitCodec.encode (some (lctOfV (ℓ := ℓ) (Pt := Pt) ct))).length ≤ fsAnsCap ℓ q n .tr := hAns.1
  dsimp only [fsAnsCap] at h1
  exact encode_ct_bounds_of_enc hPt hhdr
    (by have hl := RedFSAuthPosts.encode_opt_lct_length_eq (ℓ := ℓ) (Pt := Pt) ct
        rw [bv8List_encode_length]; omega) (by omega)

private theorem encode_ct_bounds_of_localRouterOut_tr {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] {C : Crypto} {encT : Pt → PublicKey}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {hdr : Header Pt} (hhdr : hdr.1 < 2 ^ 192)
    {u : ℕ} (hu1 : u + 1 < 2 ^ 192) {x2 : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote}
    {ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hOut : LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .tr x2 (some ct)) :
    (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
    (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr, ct)))).length ≤ 48 * ℓ + 2 ^ 26 := by
  have hidx : ct.1 < 2 ^ 192 := lt_of_le_of_lt hOut.1 hu1
  have hser : (BitCodec.encode ct.2.1.1).length ≤ 36 * ℓ + 2 ^ 23 := hOut.2.1.1.2
  have : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have hbEnc : (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 := by omega
  exact encode_ct_bounds_of_enc hPt hhdr hbEnc (by
    rw [RedFSAuthPosts.encode_opt_lct_length_eq (ℓ := ℓ) (Pt := Pt) ct]
    have hI := RedFSAuthPosts.encode_nat_length_le_of_lt_pow hidx
    rw [bv8List_encode_length] at hser; omega)

section PureAuxEngine

variable {ℓ : ℕ} {Pt : Type}
  {O₁ : Ops (FsSig ℓ Pt)} {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
  {I₁ : Iface (FsSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T} {auxT : Ty (atomicSig ℓ Pt)}

local notation "GsT" => FsGsRaw ℓ Pt
local notation "VpT" => FsVpRaw ℓ Pt
local notation "RecT" => FsRecRaw ℓ Pt
local notation "MT(" t ")" => mapTy (fSortCKA ℓ Pt) t
local notation "MCtx(" Γ ")" => mapCtx (fSortCKA ℓ Pt) auxT Γ

private abbrev mkFsPureAux
    (opM : (o : O₁.Op) → Expr O₂ [MT(O₁.dom o), auxT] MT(O₁.cod o))
    (smpM : (s : I₁.smp.Samp) → Comp O₂ I₂ [MT(I₁.smp.sDom s), auxT] MT(I₁.smp.sTy s))
    (qryM : (g : I₁.Tag) → Comp O₂ I₂ [MT(I₁.dom g), auxT] MT(I₁.cod g)) :
    PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT :=
  ⟨fSortCKA ℓ Pt, opM, smpM, qryM⟩

private theorem eval_cGsCorrs (M : PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsSig ℓ Pt))} (e : Expr O₁ Γ GsT) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (cGsCorrs e)).eval ρ = ((compilePureAuxExpr M e).eval ρ).2.2.2.2.2.2.2.2.2.2.2 := rfl

private theorem eval_vpSetVS (M : PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsSig ℓ Pt))} (sE : Expr O₁ Γ VpT) (vE : Expr O₁ Γ (.opt (.sum (.base .ss) .nat)))
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (vpSetVS sE vE)).eval ρ =
      (let s := (compilePureAuxExpr M sE).eval ρ
       (s.1, s.2.1, (compilePureAuxExpr M vE).eval ρ, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2)) := by
  dsimp only [vpSetVS, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur, vpTcurNat]; cpa_eval

private theorem eval_realPartyE (M : PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) O₁ O₂ I₁ I₂ auxT)
    {Γ : List (Ty (FsSig ℓ Pt))} (vpE : Expr O₁ Γ VpT) (γE : Expr O₁ Γ (.base .γ))
    (σE : Expr O₁ Γ (.base .sig)) (vSE : Expr O₁ Γ (.opt (.base .ss)))
    (vRE : Expr O₁ Γ (.tbl (.opt (.base .rs)))) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    (compilePureAuxExpr M (realPartyE vpE γE σE vSE vRE)).eval ρ =
      (let vp := (compilePureAuxExpr M vpE).eval ρ
       (vp.1, (compilePureAuxExpr M σE).eval ρ, (compilePureAuxExpr M vSE).eval ρ,
        (compilePureAuxExpr M vRE).eval ρ, (compilePureAuxExpr M γE).eval ρ,
        vp.2.2.2.2.2.1, vp.2.2.2.2.2.2)) := by
  dsimp only [realPartyE, vpMk, vpId, vpTcur, vpTcurNat]; cpa_eval

variable [BitCodec Pt]
  {opM : (o : O₁.Op) → Expr O₂ [mapTy (fSortCKA ℓ Pt) (O₁.dom o), auxT] (mapTy (fSortCKA ℓ Pt) (O₁.cod o))}
  {smpM : (s : I₁.smp.Samp) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), auxT]
    (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
  {qryM : (g : I₁.Tag) → Comp O₂ I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), auxT]
    (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
  {Γ : List (Ty (FsSig ℓ Pt))}

local notation "M0" => mkFsPureAux opM smpM qryM

omit [BitCodec Pt] in
private theorem eval_cLeakE_tuple (sE : Expr O₁ Γ GsT) (lE : Expr O₁ Γ .nat) (ρ : Env (MCtx(Γ))) :
    (compilePureAuxExpr M0 (cLeakE sE lE)).eval ρ =
      (let s := (compilePureAuxExpr M0 sE).eval ρ; let l := (compilePureAuxExpr M0 lE).eval ρ
       (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1,
        some (match s.2.2.2.2.2.1 with | none => l | some x => max x l),
        s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1,
        (match s.2.2.2.2.2.1 with | none => l | some x => max x l) :: s.2.2.2.2.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.2.2.2.2)) := by
  unfold cLeakE; rw [eval_letE_aux M0, eval_cGsMk M0, eval_pair_aux M0]
  generalize (compilePureAuxExpr M0 sE).eval ρ = s; generalize (compilePureAuxExpr M0 lE).eval ρ = l
  rw [eval_some_aux M0, eval_cons_aux M0]
  have hm : (compilePureAuxExpr M0 (maxOptE (cGsTL (.fst .v0)) (.snd .v0))).eval
      (Env.cons (t := MT(.prod GsT .nat)) (s, l) ρ) =
      (match s.2.2.2.2.2.1 with | none => l | some x => max x l) := by
    change (maxOptE (O' := O₂) (.fst (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero)))))))) (.snd (.var .zero))).eval
      (Env.cons (t := MT(.prod GsT .nat)) (s, l) ρ) = _
    rw [eval_maxOptE]; simp only [Expr.eval, env_cons_get_zero]; cases s.2.2.2.2.2.1 <;> rfl
  dsimp only [mkFsPureAux, Expr.v0] at hm ⊢; rw [hm]
  dsimp only [cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTrans, cGsChall, cGsComp,
    cGsMaxAcc, cGsLeaks, cGsCorrs]; cpa_eval

private theorem cLeakE_fsAuth_inv {qep' sIdxCap vpU used maxAccCap : ℕ}
    (sE : Expr O₁ Γ GsT) (lE : Expr O₁ Γ .nat) (ρ : Env (MCtx(Γ)))
    (hs : FsAuthGsInv sIdxCap qep' vpU used maxAccCap ((compilePureAuxExpr M0 sE).eval ρ))
    (hl : (compilePureAuxExpr M0 lE).eval ρ ≤ qep' + 2) :
    let out := (compilePureAuxExpr M0 (cLeakE sE lE)).eval ρ
    FsAuthGsInv sIdxCap qep' vpU (used + 1) maxAccCap out ∧
    out.2.2.2.1 = ((compilePureAuxExpr M0 sE).eval ρ).2.2.2.1 ∧
    out.2.2.2.2.2.2.2.2.2.2.2 = ((compilePureAuxExpr M0 sE).eval ρ).2.2.2.2.2.2.2.2.2.2.2 := by
  dsimp only; rw [eval_cLeakE_tuple]
  generalize (compilePureAuxExpr M0 sE).eval ρ = s0 at hs ⊢
  generalize (compilePureAuxExpr M0 lE).eval ρ = l0 at hl ⊢
  exact ⟨⟨hs.vpA, hs.vpB, hs.ep_le, hs.idx_le,
    (fun x hx => by injection hx with hx; subst hx; cases ht : s0.2.2.2.2.2.1 with
      | none => exact hl | some y => exact max_le (hs.tL_le y ht) hl),
    hs.trans_len, hs.trans_ok, hs.chall_len, hs.maxAcc_le,
    Nat.succ_le_succ hs.leaks_len, hs.corrs_len.trans (Nat.le_succ _)⟩, rfl, rfl⟩

private theorem cEpMgmtE_fsAuth_fits {w qep' sIdxCap used maxAccCap : ℕ}
    (h2 : Fits w 2) (hQep : Fits w qep') (hEp1 : Fits w (qep' + 3))
    (hEpDelta : Fits w (qep' + 5)) (hU1 : Fits w (used + 1))
    (sE : Expr O₁ Γ GsT) (pE badE : Expr O₁ Γ .bool) (ρ₀ : Env (MCtx(Γ)))
    (hsF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 sE) ρ₀)
    (hpF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 pE) ρ₀)
    (hbF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 badE) ρ₀)
    (hs : FsAuthGsInv sIdxCap qep' used used maxAccCap ((compilePureAuxExpr M0 sE).eval ρ₀)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 (cEpMgmtE 3 qep' sE pE badE)) ρ₀ := by
  have h1 : Fits w 1 := fits_mono (by omega) h2; have h0 : Fits w 0 := fits_mono (by omega) h2
  have h3 : Fits w 3 := fits_mono (by omega) hEpDelta
  let s0 := (compilePureAuxExpr M0 sE).eval ρ₀; let p0 := (compilePureAuxExpr M0 pE).eval ρ₀
  let bad0 := (compilePureAuxExpr M0 badE).eval ρ₀
  have hEpFit : Fits w ((if p0 then s0.2.2.2.1.2 else s0.2.2.2.1.1) + 1) :=
    fits_mono (Nat.succ_le_succ (by cases p0; exact hs.ep_le.1; exact hs.ep_le.2)) hEp1
  refine ⟨⟨hsF, hpF, hbF⟩, exprFitsW_sendsInE h2 trivial ⟨exprFitsW_pGet trivial trivial, h1, hEpFit⟩, ?_⟩
  split_ifs with hsend
  · refine ⟨⟨hQep, exprFitsW_pGet trivial trivial, h1, hEpFit⟩, ?_⟩
    split_ifs
    · exact trivial
    · let ρe : Env (MCtx(.prod GsT (.prod .bool .bool) :: Γ)) :=
        Env.cons (t := MT(.prod GsT (.prod .bool .bool))) (s0, p0, bad0) ρ₀
      let iteLeakE : Expr O₁ (.prod GsT (.prod .bool .bool) :: Γ) GsT :=
        .ite (.and (.snd (.snd .v0)) (.not (cSafeChE 3 (.fst .v0) (.fst (.snd .v0)))))
          (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))) (.fst .v0)
      have hIteF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 iteLeakE) ρe := by
        refine ⟨⟨trivial, ⟨⟨trivial, trivial⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
          fun x hx => ⟨h3, fits_mono (Nat.add_le_add_right (hs.tL_le x hx) 3) hEpDelta⟩⟩⟩, ?_⟩
        split_ifs
        · exact exprFitsW_cLeakE M0 (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))
            ρe trivial ⟨exprFitsW_pGet trivial trivial, h1, hEpFit⟩ (fits_mono (Nat.succ_le_succ hs.leaks_len) hU1)
        · exact trivial
      have heqEp : ((compilePureAuxExpr M0 iteLeakE).eval ρe).2.2.2.1 = s0.2.2.2.1 := by
        change (if (compilePureAuxExpr M0 (.and (.snd (.snd .v0))
            (.not (cSafeChE 3 (.fst .v0) (.fst (.snd .v0)))) : Expr O₁ _ .bool)).eval ρe = true then
          (compilePureAuxExpr M0 (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))).eval ρe
          else s0).2.2.2.1 = s0.2.2.2.1
        split_ifs <;> rfl
      exact ⟨hIteF, exprFitsW_cGsMk M0 _ _ _ _ _ _ _ _ _ _ _ _ _ trivial trivial trivial
        (exprFitsW_pSet trivial trivial ⟨exprFitsW_pGet trivial trivial, h1, by
          change Fits w ((if p0 then ((compilePureAuxExpr M0 iteLeakE).eval ρe).2.2.2.1.2
            else ((compilePureAuxExpr M0 iteLeakE).eval ρe).2.2.2.1.1) + 1)
          rw [heqEp]; exact hEpFit⟩)
        (exprFitsW_pSet trivial trivial h0) trivial trivial trivial trivial trivial trivial trivial⟩
  · refine ⟨⟨hQep, exprFitsW_pGet trivial trivial⟩, ?_⟩; split_ifs <;> exact trivial

private theorem cEpMgmtE_fsAuth_inv {qep' sIdxCap used maxAccCap : ℕ}
    (sE : Expr O₁ Γ GsT) (pE badE : Expr O₁ Γ .bool) (ρ₀ : Env (MCtx(Γ)))
    (hs : FsAuthGsInv sIdxCap qep' used used maxAccCap ((compilePureAuxExpr M0 sE).eval ρ₀))
    {g1 : (FsAuthGsTy ℓ Pt).denote}
    (hg1 : (compilePureAuxExpr M0 (cEpMgmtE 3 qep' sE pE badE)).eval ρ₀ = some g1) :
    FsAuthGsInv sIdxCap qep' used (used + 1) maxAccCap g1 ∧
    (if (compilePureAuxExpr M0 pE).eval ρ₀ then g1.2.2.2.1.2 else g1.2.2.2.1.1) ≤ qep' + 2 := by
  unfold cEpMgmtE at hg1; rw [eval_letE_aux M0, eval_pair_aux M0, eval_pair_aux M0] at hg1
  generalize (compilePureAuxExpr M0 sE).eval ρ₀ = s0 at hs hg1
  generalize (compilePureAuxExpr M0 pE).eval ρ₀ = p0 at hg1 ⊢
  generalize (compilePureAuxExpr M0 badE).eval ρ₀ = bad0 at hg1
  have hepP : (if p0 then s0.2.2.2.1.2 else s0.2.2.2.1.1) ≤ qep' + 2 := by
    cases p0; exact hs.ep_le.1; exact hs.ep_le.2
  rw [eval_ite_aux M0] at hg1; split_ifs at hg1 with hsend
  · rw [eval_ite_aux M0] at hg1; split_ifs at hg1 with hlt1
    · exact nomatch hg1
    · have hepNextLe2 : (if p0 then s0.2.2.2.1.2 else s0.2.2.2.1.1) + 1 ≤ qep' + 2 :=
        (Nat.le_of_not_lt fun h => hlt1 (decide_eq_true h)).trans (Nat.le_add_right qep' 2)
      rw [eval_letE_aux M0] at hg1
      generalize hs1Eq : (compilePureAuxExpr M0
        (.ite (.and (.snd (.snd .v0)) (.not (cSafeChE 3 (.fst .v0) (.fst (.snd .v0)))))
          (cLeakE (.fst .v0) (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))) (.fst .v0))).eval
        (Env.cons (t := MT(.prod GsT (.prod .bool .bool))) (s0, p0, bad0) ρ₀) = s1 at hg1
      have ⟨hs1, hepEq⟩ : FsAuthGsInv sIdxCap qep' used (used + 1) maxAccCap s1 ∧ s1.2.2.2.1 = s0.2.2.2.1 := by
        rw [eval_ite_aux M0] at hs1Eq; split_ifs at hs1Eq
        · subst hs1Eq
          have hL := cLeakE_fsAuth_inv (opM := opM) (smpM := smpM) (qryM := qryM) (.fst .v0)
            (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))
            (Env.cons (t := MT(.prod GsT (.prod .bool .bool))) (s0, p0, bad0) ρ₀) hs
            (by dsimp only [cGsEpoch, pGet]; cpa_eval; exact hepNextLe2)
          exact ⟨hL.1, hL.2.1⟩
        · change s0 = s1 at hs1Eq; subst hs1Eq; exact ⟨hs.monoLeak (Nat.le_succ _), rfl⟩
      rw [eval_some_aux M0, eval_cGsMk M0] at hg1
      dsimp only [cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc,
        cGsLeaks, cGsCorrs, pSet, pGet] at hg1; cpa_eval_at hg1
      injection hg1 with hg1; subst hg1
      refine ⟨⟨hs1.vpA, hs1.vpB,
        (by cases p0
            · exact ⟨by dsimp only at hepNextLe2 ⊢; rw [hepEq]; exact hepNextLe2, hs1.ep_le.2⟩
            · exact ⟨hs1.ep_le.1, by dsimp only at hepNextLe2 ⊢; rw [hepEq]; exact hepNextLe2⟩),
        (by cases p0; exact ⟨Nat.zero_le _, hs1.idx_le.2⟩; exact ⟨hs1.idx_le.1, Nat.zero_le _⟩),
        hs1.tL_le, hs1.trans_len, hs1.trans_ok, hs1.chall_len, hs1.maxAcc_le, hs1.leaks_len, hs1.corrs_len⟩,
        by cases p0 <;> (dsimp only at hepNextLe2 ⊢; rw [hepEq]; exact hepNextLe2)⟩
  · rw [eval_ite_aux M0] at hg1; split_ifs at hg1
    · exact nomatch hg1
    · cpa_eval_at hg1; injection hg1 with hg1; subst hg1; exact ⟨hs.monoLeak (Nat.le_succ _), hepP⟩

private theorem cRecordE_fsAuth_fits {w q qep' sIdxCap used maxAccCap : ℕ}
    (hEpDelta : Fits w (qep' + 5)) (hU1 : Fits w (used + 1))
    (sE : Expr O₁ Γ GsT) (pE : Expr O₁ Γ .bool) (stE : Expr O₁ Γ VpT) (rE : Expr O₁ Γ RecT)
    (ρ₀ : Env (MCtx(Γ)))
    (hsF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 sE) ρ₀)
    (hpF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 pE) ρ₀)
    (hstF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 stE) ρ₀)
    (hrF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 rE) ρ₀)
    (hs : FsAuthGsInv sIdxCap qep' used (used + 1) maxAccCap ((compilePureAuxExpr M0 sE).eval ρ₀)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 (cRecordE (q + 1) 3 sE pE stE rE (.bool false))) ρ₀ := by
  refine ⟨⟨hsF, hpF, hstF, hrF, trivial⟩, exprFitsW_cGsMk M0 _ _ _ _ _ _ _ _ _ _ _ _ _
    (exprFitsW_pSet trivial trivial trivial) trivial trivial trivial
    (exprFitsW_pSet trivial trivial trivial) trivial
    ⟨trivial, trivial, fits_mono (Nat.succ_le_succ hs.trans_len) hU1⟩ ⟨trivial, trivial⟩
    ⟨⟨⟨trivial, trivial⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
      fun x hx => ⟨fits_mono (by omega) hEpDelta, fits_mono (Nat.add_le_add_right (hs.tL_le x hx) 3) hEpDelta⟩⟩, ?_⟩
    trivial trivial trivial⟩
  split_ifs
  · exact trivial
  · exact exprFitsW_cCompSetE M0 _ _ _ _ trivial trivial trivial

private theorem cRecordE_fsAuth_inv {q qep' sIdxCap used maxAccCap : ℕ}
    (sE : Expr O₁ Γ GsT) (pE : Expr O₁ Γ .bool) (stE : Expr O₁ Γ VpT) (rE : Expr O₁ Γ RecT)
    (ρ₀ : Env (MCtx(Γ)))
    (hs : FsAuthGsInv sIdxCap qep' used (used + 1) maxAccCap ((compilePureAuxExpr M0 sE).eval ρ₀))
    (hst : VpReachOK sIdxCap (used + 1) ((compilePureAuxExpr M0 stE).eval ρ₀))
    (hrec : let r0 := (compilePureAuxExpr M0 rE).eval ρ₀
      r0.1.2.1 ≤ qep' + 2 ∧ r0.1.2.2 ≤ used + 1 ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) r0.2.1.1, r0.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
      (BitCodec.encode r0.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) :
    FsAuthGsInv sIdxCap qep' (used + 1) (used + 1) maxAccCap
      ((compilePureAuxExpr M0 (cRecordE (q + 1) 3 sE pE stE rE (.bool false))).eval ρ₀) := by
  let s0 := (compilePureAuxExpr M0 sE).eval ρ₀; let p0 := (compilePureAuxExpr M0 pE).eval ρ₀
  let st0 := (compilePureAuxExpr M0 stE).eval ρ₀; let r0 := (compilePureAuxExpr M0 rE).eval ρ₀
  let ρe : Env (MCtx(.prod GsT (.prod .bool (.prod VpT (.prod RecT .bool))) :: Γ)) :=
    Env.cons (t := MT(.prod GsT (.prod .bool (.prod VpT (.prod RecT .bool))))) (s0, p0, st0, r0, false) ρ₀
  let compOut := (compilePureAuxExpr M0 (.ite (cSafeChE 3 (.fst .v0) (.fst (.snd .v0))) (cGsComp (.fst .v0))
    (cCompInsertE (cGsComp (.fst .v0)) (cRecPos (.fst (.snd (.snd (.snd .v0)))))) :
      Expr O₁ _ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))).eval ρe
  change FsAuthGsInv sIdxCap qep' (used + 1) (used + 1) maxAccCap
    (if p0 then (s0.1.1, st0) else (st0, s0.1.2), s0.2.1, s0.2.2.1, s0.2.2.2.1,
     (if p0 then (s0.2.2.2.2.1.1, r0.1.2.2) else (r0.1.2.2, s0.2.2.2.2.1.2)),
     s0.2.2.2.2.2.1, r0 :: s0.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.1, compOut,
     s0.2.2.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.2.2.2)
  exact ⟨(by cases p0; exact hst; exact hs.vpA.mono (Nat.le_succ _)),
    (by cases p0; exact hs.vpB.mono (Nat.le_succ _); exact hst), hs.ep_le,
    (by cases p0; exact ⟨hrec.2.1, hs.idx_le.2.trans (Nat.le_succ _)⟩; exact ⟨hs.idx_le.1.trans (Nat.le_succ _), hrec.2.1⟩),
    hs.tL_le, Nat.succ_le_succ hs.trans_len,
    (fun rec hmem => by
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hrec
      · obtain ⟨a1, a2, a3, a4⟩ := hs.trans_ok rec htl; exact ⟨a1, a2.trans (Nat.le_succ _), a3, a4⟩),
    hs.chall_len.trans (Nat.le_succ _), hs.maxAcc_le, hs.leaks_len, hs.corrs_len⟩

private theorem cAfterCorrE_fsAuth_fits {w q qep' sIdxCap used maxAccCap : ℕ}
    (hL : Fits w (q + 1)) (hU1 : Fits w (used + 1)) (sE : Expr O₁ Γ GsT) (pE : Expr O₁ Γ .bool)
    (ρ₀ : Env (MCtx(Γ))) (hsF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 sE) ρ₀)
    (hpF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 pE) ρ₀)
    (hs : FsAuthGsInv sIdxCap qep' used used maxAccCap ((compilePureAuxExpr M0 sE).eval ρ₀)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 (cAfterCorrE (q + 1) sE pE)) ρ₀ := by
  let s0 := (compilePureAuxExpr M0 sE).eval ρ₀; let p0 := (compilePureAuxExpr M0 pE).eval ρ₀
  let ρe : Env (MCtx(.prod GsT .bool :: Γ)) := Env.cons (t := MT(.prod GsT .bool)) (s0, p0) ρ₀
  let compE : Expr O₁ (.prod GsT .bool :: Γ) (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))) :=
    .foldrB (q + 1) (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
      (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2))) (cCompInsertE .v1 (cRecPos .v0)) .v1)
  have hcompF : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 compE) ρe := by
    refine ⟨hL, trivial, trivial, fun _ _ _ => ⟨exprFitsW_boolEq trivial trivial, ?_⟩⟩
    split_ifs
    · exact exprFitsW_cCompSetE M0 _ _ _ _ trivial trivial trivial
    · exact trivial
  have hs1F : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M0 (cGsMk (cGsSt (.fst .v0)) (cGsB (.fst .v0))
      (cGsWin (.fst .v0)) (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0)) (cGsTrans (.fst .v0))
      (cGsChall (.fst .v0)) compE (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0)))) ρe :=
    exprFitsW_cGsMk M0 _ _ _ _ _ _ _ _ _ _ _ _ ρe
      trivial trivial trivial trivial trivial trivial trivial trivial hcompF trivial trivial trivial
  have hLeakF := exprFitsW_cLeakE M0 _ (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))) ρe hs1F
    (exprFitsW_maxN trivial trivial) (fits_mono (Nat.succ_le_succ hs.leaks_len) hU1)
  exact ⟨⟨hsF, hpF⟩, exprFitsW_cGsMk M0 _ _ _ _ _ _ _ _ _ _ _ _ ρe
    hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF hLeakF
    ⟨⟨trivial, exprFitsW_pGet trivial trivial⟩, hLeakF, fits_mono (Nat.succ_le_succ hs.corrs_len) hU1⟩⟩

private theorem cAfterCorrE_fsAuth_inv {q qep' sIdxCap used maxAccCap : ℕ}
    (sE : Expr O₁ Γ GsT) (pE : Expr O₁ Γ .bool) (ρ₀ : Env (MCtx(Γ)))
    (hs : FsAuthGsInv sIdxCap qep' used used maxAccCap ((compilePureAuxExpr M0 sE).eval ρ₀)) :
    FsAuthGsInv sIdxCap qep' (used + 1) (used + 1) maxAccCap
      ((compilePureAuxExpr M0 (cAfterCorrE (q + 1) sE pE)).eval ρ₀) := by
  unfold cAfterCorrE; rw [eval_letE_aux M0, eval_pair_aux M0]
  generalize (compilePureAuxExpr M0 sE).eval ρ₀ = s0 at hs ⊢
  generalize (compilePureAuxExpr M0 pE).eval ρ₀ = p0
  rw [eval_cGsMk_fields M0, eval_cons_aux M0, eval_cGsCorrs M0,
    eval_cLeakE_tuple (opM := opM) (smpM := smpM) (qryM := qryM), eval_cGsMk M0]
  generalize (compilePureAuxExpr M0 (.foldrB (q + 1) (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
      (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2))) (cCompInsertE .v1 (cRecPos .v0)) .v1))).eval
      (Env.cons (t := MT(.prod GsT .bool)) (s0, p0) ρ₀) = comp1
  have hl0 : (compilePureAuxExpr M0 (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0))))).eval
      (Env.cons (t := MT(.prod GsT .bool)) (s0, p0) ρ₀) ≤ qep' + 2 := by
    change (maxN (O' := O₂) (.fst (.fst (.snd (.snd (.snd (.fst (.var .zero)))))))
      (.snd (.fst (.snd (.snd (.snd (.fst (.var .zero)))))))).eval
      (Env.cons (t := MT(.prod GsT .bool)) (s0, p0) ρ₀) ≤ qep' + 2
    rw [eval_maxN]; simp only [Expr.eval, env_cons_get_zero]; exact max_le hs.ep_le.1 hs.ep_le.2
  generalize (compilePureAuxExpr M0 (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0))))).eval
      (Env.cons (t := MT(.prod GsT .bool)) (s0, p0) ρ₀) = l0 at hl0 ⊢
  generalize (compilePureAuxExpr M0 (.pair (.snd .v0) (pGet (cGsEpoch (.fst .v0)) (.snd .v0)))).eval
      (Env.cons (t := MT(.prod GsT .bool)) (s0, p0) ρ₀) = corrHd
  dsimp only [cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall,
    cGsMaxAcc, cGsLeaks, cGsCorrs]; cpa_eval
  exact ⟨hs.vpA.mono (Nat.le_succ _), hs.vpB.mono (Nat.le_succ _), hs.ep_le,
    ⟨hs.idx_le.1.trans (Nat.le_succ _), hs.idx_le.2.trans (Nat.le_succ _)⟩,
    (fun x hx => by injection hx with hx; subst hx; cases ht : s0.2.2.2.2.2.1 with
      | none => exact hl0 | some y => exact max_le (hs.tL_le y ht) hl0),
    hs.trans_len.trans (Nat.le_succ _),
    (fun rec hmem => by obtain ⟨a1, a2, a3, a4⟩ := hs.trans_ok rec hmem; exact ⟨a1, a2.trans (Nat.le_succ _), a3, a4⟩),
    hs.chall_len.trans (Nat.le_succ _), hs.maxAcc_le,
    Nat.succ_le_succ hs.leaks_len, Nat.succ_le_succ hs.corrs_len⟩

end PureAuxEngine

@[expose] def redFSAuthBcSend (w : ℕ) : ℕ :=
  let qPtBase := 3002 * 1024 + w + 13000; let qPtDh := 3002 * 1024 + w + 112000
  max (qPtBase + 2 * qPtDh) (2 * qPtBase + qPtDh)

@[expose] def redFSAuthBroot (w q : ℕ) : ℕ :=
  let qSamplePt := 149 * 1024 + w + 2000; let qExtractPrf := 3002 * 1024 + w + 112000
  let qRootExpand := 3002 * 1024 + w + 38000; let qPtEq := 3002 * 1024 + w + 162000
  redFSAuthBcSend w + (qExtractPrf + qRootExpand) +
    max (qSamplePt + 6 + (qExtractPrf + qRootExpand)) ((q + 1) * qPtEq + 6)

@[expose] def redFSAuthBstart (w q : ℕ) : ℕ :=
  6 + redFSAuthBroot w q + (3 * redFSAuthBcSend w + 28 * (q + 1) * (3002 * 1024 + w + 162000))

@[expose] def redFSAuthBfsSend (ℓ w : ℕ) : ℕ :=
  let qPtEnc := 3002 * 1024 + w + 90000; let qHmac1 := 3002 * 1024 + w + 40000
  let qDerive := 3002 * 1024 + w + 66000
  let qAesEnc := 776 * ℓ + 3002 * (18 * ℓ + 2 ^ 14) + w + 50000
  let qSigEncBase := 3002 * (18 * ℓ + 2 ^ 14) + w + 125000
  (2 * qHmac1 + 20000) + (qDerive + qAesEnc + max 160000 qPtEnc +
    (873 * ((18 * ℓ + 2 ^ 14) / 9 + (4 * ℓ + 2 ^ 17) + (4 * ℓ + 2 ^ 17)) + qSigEncBase) +
    1377 * (6 * (((18 * ℓ + 2 ^ 14) / 9) / 32)) + 260000)

@[expose] def redFSAuthTrLocalB (ℓ w q : ℕ) : ℕ :=
  redFSAuthBstart w q + 65000 + 2 * redFSAuthBfsSend ℓ w

private abbrev FsSendTup7RawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (FsMultiHsRawTy ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool
    (.prod (.sum (.base .ss) .nat) (.prod (.prod .nat (.opt (.base .t)))
      (.prod (.base .msg) (.opt (.prod (.base .msg) (.base .msg))))))))

private abbrev FsSendOutRawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) (FsMultiHsRawTy ℓ Pt)

private structure FsSendTup7Inv {ℓ w qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (sIdxCap tblCap sessCap used : ℕ)
    (t7 : (mapTy (fSortCKA ℓ Pt) (FsSendTup7RawTy ℓ Pt)).denote) : Prop where
  pair_none : t7.2.2.2.2.2.2 = none
  mbInv : MbHsInv (ℓ := ℓ) (Pt := Pt) sIdxCap tblCap sessCap used t7.1
  tL_le : ∀ x, t7.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2
  ss_le : ∀ ss, t7.2.2.2.1 = .inl ss → ss.2 ≤ used
  sIdx_le : ∀ sIdx', t7.2.2.2.1 = .inr sIdx' → sIdx' ≤ sIdxCap
  hdr_fit : Fits w t7.2.2.2.2.1.1
  pq_le : t7.2.2.2.2.2.1.1.2.1.length ≤ 4 * ℓ + 2 ^ 17
  ad_le : optBytesLen t7.2.2.2.2.2.1.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17
  enc_le : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) t7.2.2.2.2.2.1.1,
    t7.2.2.2.2.2.1.2)).length ≤ sessSendMaxF8 ℓ
  sat_pub : Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) t7.2.2.2.2.2.1.1
  sat_plain : Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) t7.2.2.2.2.2.1.2

private abbrev FsSendVpTup7RawTy (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (FsMultiHsRawTy ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) (.prod .bool
    (.prod (FsAuthVpRawTy ℓ Pt)
      (.prod (.base .msg) (.prod (.opt (.prod (.base .msg) (.base .msg))) (.opt (.base .ccoins)))))))

private abbrev FsSendOutOk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (sIdxCap used : ℕ)
    (hdr0 : (fig8HdrT (ℓ := ℓ) (Pt := Pt)).denote)
    (vpOut : ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    Prop :=
  (∀ ss', vpOut.1 = .inl ss' → ss'.2 ≤ used + 1) ∧
  (∀ sIdx', vpOut.1 = .inr sIdx' → sIdx' ≤ sIdxCap) ∧
  (BitCodec.encode vpOut.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
  (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (hdr0, vpOut.2)))).length ≤ 48 * ℓ + 2 ^ 26

private abbrev CtOutOk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (sIdxCap used : ℕ)
    (res : (FsAuthVpTy ℓ Pt).denote ×
      (fig8HdrT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  VpReachOK sIdxCap (used + 1) res.1 ∧
  (BitCodec.encode res.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
  (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) res.2))).length ≤ 48 * ℓ + 2 ^ 26

private abbrev TrPsRawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  @CryptoGames.CKA.ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev TrR0RawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .opt (.prod (.prod .nat (.opt (.base .t))) (.base .ct))

private abbrev TrR2RawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))

private abbrev TrRSumRawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .sum (.sum (.sum (.sum (TrR0RawT ℓ Pt) (TrR0RawT ℓ Pt)) (TrR2RawT ℓ Pt)) (TrR2RawT ℓ Pt))
    (.opt (TrPsRawT ℓ Pt))

private abbrev TrEsRawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  CryptoGames.SM.Engine.esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)

private abbrev TrRawHandleOutT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (TrRSumRawT ℓ Pt) (.prod (TrEsRawT ℓ Pt) (.opt .nat))

private abbrev TrQ0RawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))

private abbrev TrQ1RawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))

private abbrev TrQ2RawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct))

private abbrev TrQSumRawT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .sum (.sum (.sum (.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)) (TrQ2RawT ℓ Pt)) (TrQ2RawT ℓ Pt)) .bool

private abbrev TrVSendSomeT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (FsVpRaw ℓ Pt) (.prod (.prod .nat (.opt (.base .t))) (.base .ct))

private abbrev TrVSendOutT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (.opt (TrVSendSomeT ℓ Pt)) (FsHsRaw ℓ Pt)

private abbrev TrΓArm (ℓ : ℕ) (Pt : Type) : List (Ty (FsSig ℓ Pt)) :=
  [TrQ0RawT ℓ Pt, .sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt),
   .sum (.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)) (TrQ2RawT ℓ Pt),
   .sum (.sum (.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)) (TrQ2RawT ℓ Pt)) (TrQ2RawT ℓ Pt),
   .prod (TrEsRawT ℓ Pt) (.prod (.opt .nat) (TrQSumRawT ℓ Pt)),
   .prod (TrEsRawT ℓ Pt) (.opt .nat), TrQSumRawT ℓ Pt]

private abbrev TrΓTr0 (ℓ : ℕ) (Pt : Type) := TrQ0RawT ℓ Pt :: TrΓArm ℓ Pt
private abbrev TrΓS1 (ℓ : ℕ) (Pt : Type) := FsAuthGsRawTy ℓ Pt :: TrΓTr0 ℓ Pt
private abbrev TrΓVS (ℓ : ℕ) (Pt : Type) := TrVSendOutT ℓ Pt :: TrΓS1 ℓ Pt
private abbrev TrΓVSS (ℓ : ℕ) (Pt : Type) := TrVSendSomeT ℓ Pt :: TrΓVS ℓ Pt

private abbrev TrQrawArm {ℓ w n q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (k : ℕ) (tq : (Fig8G Pt ℓ).Domain)
    (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (FsAuthStTy ℓ Pt)) (routerStTy ℓ Pt)).denote) : Prop :=
  FsAuthGsInv (sIdxCapOf q qep') qep' (q - k) (q - k) (maxAccCapOf q) v.1.2.1.1 ∧
  MbHsInv (ℓ := ℓ) (Pt := Pt) (sIdxCapOf q qep') (q - k + 1) (q - k + 1) (q - k) v.1.2.1.2.1 ∧
  (∃ u' ≤ 2 * (q - k), RouterStInv (fsAuthCapK ℓ) u' (maxWNat w) v.2) ∧
  SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26)
    (48 * ℓ + 2 ^ 28 * (q + 2)) tq v.1.1

private abbrev TrRecordSomeExpr {ℓ : ℕ} {Pt : Type} {O₁ : Ops (FsMultiSig ℓ Pt)} (q : ℕ) :
    Expr O₁ (TrΓVSS ℓ Pt) (TrRawHandleOutT ℓ Pt) :=
  let v8 := Expr.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  let recE := Expr.pair (.pair (.fst .v3) (.pair (pGet (cGsEpoch .v2) (.fst .v3))
    (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1)))) (.pair (.fst (.snd .v3)) (.snd .v0))
  .pair (.inl (.inl (.inl (.inl (.some (.snd .v0))))))
    (.pair (esMk (cRecordE (q + 1) 3 .v2 (.fst .v3) (.fst .v0) recE (.bool false))
      (.snd .v1) (esAbort (.fst v8))) (.fst (.snd v8)))

private abbrev CrTup3T (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (FsMultiHsRawTy ℓ Pt) (.prod (FsAuthGsRawTy ℓ Pt) (FsAuthVpRawTy ℓ Pt))
private abbrev CrSsOutT (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (.opt (.opt (.base .ss))) (FsMultiHsRawTy ℓ Pt)
private abbrev CrOutRevT (ℓ : ℕ) (Pt : Type) : Ty (FsMultiSig ℓ Pt) :=
  .prod (.opt (TrPsRawT ℓ Pt)) (FsMultiHsRawTy ℓ Pt)

private def RevealP1 {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (used : ℕ)
    (t3 : (mapTy (fSortCKA ℓ Pt) (FsMultiHsRawTy ℓ Pt)).denote ×
      (FsAuthGsTy ℓ Pt).denote × (FsAuthVpTy ℓ Pt).denote)
    (r0 : (routerStTy ℓ Pt).denote) : Prop :=
  MbHsInv (ℓ := ℓ) (Pt := Pt) (sIdxCapOf q qep') (used + 1) (used + 1) used t3.1 ∧
  VpReachOK (sIdxCapOf q qep') used t3.2.2 ∧
  ValFitsW w (aEnc ℓ Pt) (FsAuthVpTy ℓ Pt) t3.2.2 ∧ (∃ u ≤ 2 * used, RInv u r0)

private abbrev CrQSs {ℓ q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (used : ℕ)
    (vs : (Ty.prod (mapTy (fSortCKA ℓ Pt) (CrSsOutT ℓ Pt)) (routerStTy ℓ Pt)).denote) : Prop :=
  (∀ ssReal, vs.1.1 = some ssReal → (BitCodec.encode (ssReal.map fsSendStOfV)).length ≤ 2 ^ 12) ∧
  MbHsInv (ℓ := ℓ) (Pt := Pt) (sIdxCapOf q qep') (used + 1) (used + 1) used vs.1.2 ∧
  (∃ u' ≤ 2 * (used + 1), RInv u' vs.2)

private abbrev CrQRev {ℓ n q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop) (used : ℕ) (p : Party)
    (v : (Ty.prod (mapTy (fSortCKA ℓ Pt) (CrOutRevT ℓ Pt)) (routerStTy ℓ Pt)).denote) : Prop :=
  SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26)
    (48 * ℓ + 2 ^ 28 * (q + 2)) (.inr p) (.inr v.1.1) ∧
  MbHsInv (ℓ := ℓ) (Pt := Pt) (sIdxCapOf q qep') (used + 1) (used + 1) used v.1.2 ∧
  (∃ u' ≤ 2 * (used + 1), RInv u' v.2)

private theorem foldr_tset_eq_none_or {α : Type} (f : ℕ → Option α) :
    ∀ (xs : List ℕ) (m : ℕ),
      (xs.foldr (fun t acc => Function.update acc t (f t)) (fun _ => none)) m = none ∨
      (xs.foldr (fun t acc => Function.update acc t (f t)) (fun _ => none)) m = f m
  | [], _ => Or.inl rfl
  | t :: xs, m => by
    dsimp only [List.foldr]
    by_cases h : m = t
    · subst h; exact Or.inr (Function.update_self _ _ _)
    · rw [Function.update_of_ne h]; exact foldr_tset_eq_none_or f xs m

private def unliftVRFn {α β : Type} (vR : ℕ → Option (α ⊕ β)) (t : ℕ) : Option α :=
  match vR t with | some (.inl rs) => some rs | _ => none

private theorem sum_unlift_vR_le {α β : Type} (f : α → ℕ)
    (vR0 : ℕ → Option (α ⊕ β)) (vR' : ℕ → Option α)
    (hvR' : ∀ m, vR' m = none ∨ vR' m = unliftVRFn vR0 m) :
    ∀ (ks : List ℕ),
      (ks.map fun m => match vR' m with | none => 0 | some rs => f rs).sum ≤
      (ks.map fun m => match vR0 m with | some (.inl rs) => f rs | _ => 0).sum
  | [] => le_rfl
  | m :: ks => by
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ (sum_unlift_vR_le f vR0 vR' hvR' ks)
    rcases hvR' m with hm | hm
    · rw [hm]; exact Nat.zero_le _
    · rw [hm]; dsimp only [unliftVRFn]
      cases vR0 m with | none => exact le_rfl | some sv => cases sv <;> exact le_rfl

private theorem unlift_foldr_map_eq_some {α β γ : Type} (g : α → γ)
    (vR0 : ℕ → Option (α ⊕ β)) (xs : List ℕ) (m : ℕ) (rs : γ)
    (h : ((xs.foldr (fun t acc => Function.update acc t (unliftVRFn vR0 t)) (fun _ => none)) m).map g
      = some rs) : ∃ rv : α, vR0 m = some (.inl rv) ∧ g rv = rs := by
  rcases foldr_tset_eq_none_or (unliftVRFn vR0) xs m with hn | hf
  · rw [hn] at h; cases h
  · rw [hf] at h; dsimp only [unliftVRFn] at h
    cases h0 : vR0 m with
    | none => rw [h0] at h; cases h
    | some sv => rw [h0] at h; cases sv with
      | inl rv => injection h with h; exact ⟨rv, rfl, h⟩
      | inr _ => cases h

/-- Bundled proof regime for all internal `.tr` and `.cr` arm discharges. -/
private structure TrCrCtx {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey}
    (stage la gMain par : Bool) (sIdx qep' qR B0 : ℕ) (tL : Option ℕ) where
  hWin : RAMWordWindow w
  hℓ : ℓ < 10 ^ 6
  hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768
  Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)
  Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)
  hAnsEq : Ans = fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
  qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
    (pos_of_ramWordWindow hWin) Wd
  pa : PrimAnsOk C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
    (pos_of_ramWordWindow hWin) Ans ((18 * ℓ + 2 ^ 14) / 9) ((18 * ℓ + 2 ^ 14) / 9)
  hWs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6
  wf : FsAuthWordFit ℓ w n q qep' tL
  h2qLt192 : 2 * q < 2 ^ 192
  RInv : ℕ → (routerStTy ℓ Pt).denote → Prop
  QPre : (g : FSHdrTag) → ℕ →
    (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop
  QPost : (g : FSHdrTag) → ℕ →
    (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
    ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop
  qB : FSHdrTag → ℕ
  hc : RouterQueryCert idOf (pos_of_ramWordWindow hWin) Ans Wd stage la sIdx qR RInv QPre QPost qB
  hRInv_of : ∀ u ≤ 2 * q, ∀ r, RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r → RInv u r
  hRInv_to : ∀ u ≤ 2 * q, ∀ r, RInv u r → RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r
  hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit, x.1 ≤ sIdxCapOf q qep' → QPre .cs u x
  hQPre_tr : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote,
    x.1 ≤ sIdxCapOf q qep' → x.2.1.1 < 2 ^ 192 →
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.2.1, x.2.2.2)).length ≤ sessSendMaxF8 ℓ →
    LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .tr x.2 → QPre .tr u x
  hQPost_cs : ∀ u < 2 * q, ∀ (x : ℕ × Unit) y1, QPost .cs u x y1 →
    (x.1 = sIdx ∧ fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .cs)) () y1) ∨
    (x.1 ≠ sIdx ∧ LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .cs () y1)
  hQPost_tr : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) y1,
    QPost .tr u x y1 →
    (x.1 = sIdx ∧ fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .tr)) x.2 y1) ∨
    (x.1 ≠ sIdx ∧ LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .tr x.2 y1)

section TrCrUnified

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {stage la gMain par : Bool} {sIdx qep' qR B0 : ℕ} {tL : Option ℕ}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FsOps" => FsMultiOps ℓ Pt C Dh encPt encT idOf lam B0
local notation "Bnd" =>
  fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0
local notation "MSamp" => fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
local notation "RQImpl" => routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
local notation "RSt" => routerStTy ℓ Pt
local notation "HsT" => FsMultiHsRawTy ℓ Pt
local notation "GsT" => FsAuthGsRawTy ℓ Pt
local notation "VpT" => FsAuthVpRawTy ℓ Pt
local notation "FSt" => PureAuxBundle.fSort Bnd
local notation "MT(" t ")" => mapTy (S₁ := FsSig ℓ Pt) FSt t
local notation "MCtx(" Γ ")" => mapCtx (S₁ := FsSig ℓ Pt) FSt (Ty.prod IdKey IdKey) Γ
local notation "MbInv" => MbHsInv (ℓ := ℓ) (Pt := Pt)
local notation "LReE(" h ")" => liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) h
local notation "TCtx" =>
  TrCrCtx (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf)
    stage la gMain par sIdx qep' qR B0 tL
local notation "SOK(" ctx "," G "," eM "," rE "," P "," c "," Q "," B ")" =>
  SubstSrcOK K decT (pos_of_ramWordWindow (TrCrCtx.hWin ctx)) (aEnc ℓ Pt) (TrCrCtx.Ans ctx)
    (TrCrCtx.Wd ctx) Bnd MSamp RQImpl (Γ := G) eM rE P c Q B
local notation "EOK(" ctx "," P "," e "," Q "," B ")" =>
  SessOK w (aEnc ℓ Pt) (TrCrCtx.Ans ctx) (TrCrCtx.Wd ctx) P
    (LReE(pos_of_ramWordWindow (TrCrCtx.hWin ctx)) (compilePureAuxExpr Bnd e)) Q B
local notation "ROK(" k ")" =>
  FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
local notation "SrcOk(" tq ")" =>
  SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26)
    (48 * ℓ + 2 ^ 28 * (q + 2)) tq

set_option quotPrecheck false in
local notation "TrTop3" =>
  envTop3 (O := FOps) (a := MT(.prod (TrEsRawT ℓ Pt) (.opt .nat)))
    (b := MT(TrQSumRawT ℓ Pt)) (d := .prod IdKey IdKey)
    (x := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey))
    (y := (fig8SmCodec ℓ Pt).Q) (rStTy := RSt)

set_option quotPrecheck false in
local notation "TrEnvArm" =>
  liftEnv1 (a := MT(TrQ0RawT ℓ Pt))
    (liftEnv1 (a := MT(.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)))
      (liftEnv1 (a := MT(.sum (.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)) (TrQ2RawT ℓ Pt)))
        (liftEnv1 (a := MT(.sum (.sum (.sum (TrQ0RawT ℓ Pt) (TrQ1RawT ℓ Pt)) (TrQ2RawT ℓ Pt)) (TrQ2RawT ℓ Pt)))
          (liftEnvFst (a := MT(.prod (TrEsRawT ℓ Pt) (.prod (.opt .nat) (TrQSumRawT ℓ Pt))))
            (rStTy := RSt) TrTop3))))

set_option quotPrecheck false in
local notation "TrEnvTr0" => liftEnvFst (a := MT(TrQ0RawT ℓ Pt)) (rStTy := RSt) TrEnvArm
set_option quotPrecheck false in
local notation "TrEnvS1" => liftEnv1 (a := MT(GsT)) TrEnvTr0
set_option quotPrecheck false in
local notation "TrEnvVS" => liftEnvFst (a := MT(TrVSendOutT ℓ Pt)) (rStTy := RSt) TrEnvS1
set_option quotPrecheck false in
local notation "TrEnvVSS" => liftEnv1 (a := MT(TrVSendSomeT ℓ Pt)) TrEnvVS

set_option quotPrecheck false in
local notation "TrΔArm" =>
  ([MT(TrQ0RawT ℓ Pt), MT((TrQ0RawT ℓ Pt).sum (TrQ1RawT ℓ Pt)),
    MT(((TrQ0RawT ℓ Pt).sum (TrQ1RawT ℓ Pt)).sum (TrQ2RawT ℓ Pt)),
    MT((((TrQ0RawT ℓ Pt).sum (TrQ1RawT ℓ Pt)).sum (TrQ2RawT ℓ Pt)).sum (TrQ2RawT ℓ Pt)),
    .prod (MT((TrEsRawT ℓ Pt).prod (Ty.nat.opt.prod (TrQSumRawT ℓ Pt)))) RSt,
    .prod (MT(.prod (TrEsRawT ℓ Pt) (.opt .nat))) RSt, .prod (MT(TrQSumRawT ℓ Pt)) RSt,
    .prod (.prod IdKey IdKey) RSt, .prod (.prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) RSt,
    (fig8SmCodec ℓ Pt).Q] : List (Ty (atomicSig ℓ Pt)))

set_option quotPrecheck false in
local notation "isWireOnly_TrEnvArm" =>
  isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1
    (isWireOnly_liftEnvFst (isWireOnly_envTop3 (O := FOps))))))

set_option quotPrecheck false in
local notation "TrPTr0" => fun (k : ℕ)
    (xTr : Bool × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) × Option (BitVec 256))
    (ρT : Env (.prod (MT(TrQ0RawT ℓ Pt)) RSt :: TrΔArm)) =>
  let ρ1 := envTl (envTl (envTl (envTl (envTl ρT))))
  ROK(k + 1) ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), (idOf .A, idOf .B)), (envHd ρ1).2) ∧
  (envHd ρT).1 = xTr ∧ (envHd ρT).2 = (envHd ρ1).2

set_option quotPrecheck false in
local notation "TrPS1" => fun (k : ℕ)
    (xTr : Bool × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) × Option (BitVec 256))
    (ρS1 : Env (MT(GsT) :: .prod (MT(TrQ0RawT ℓ Pt)) RSt :: TrΔArm)) =>
  TrPTr0 k xTr (envTl ρS1) ∧
  FsAuthGsInv (sIdxCapOf q qep') qep' (q - (k + 1)) (q - (k + 1) + 1) (maxAccCapOf q) (envHd ρS1) ∧
  (if (e1 ρS1).1.1 then (envHd ρS1).2.2.2.1.2 else (envHd ρS1).2.2.2.1.1) ≤ qep' + 2

set_option quotPrecheck false in
local notation "TrPVS" => fun (RInv : ℕ → (RSt).denote → Prop) (k : ℕ)
    (xTr : Bool × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) × Option (BitVec 256))
    (ρVS : Env (.prod (MT(TrVSendOutT ℓ Pt)) RSt :: MT(GsT) :: .prod (MT(TrQ0RawT ℓ Pt)) RSt :: TrΔArm)) =>
  let sIdxCap := sIdxCapOf q qep'; let used := q - (k + 1)
  TrPS1 k xTr (envTl ρVS) ∧
  (∀ res, (envHd ρVS).1.1 = some res → CtOutOk sIdxCap used res) ∧
  MbInv sIdxCap (used + 2) (used + 2) (used + 1) (envHd ρVS).1.2 ∧
  (∃ u' ≤ 2 * (used + 1), RInv u' (envHd ρVS).2)

private abbrev bcSendOf (ctx : TCtx) : ℕ :=
  max (ctx.qb.qPtBase + 2 * ctx.qb.qPtDh) (2 * ctx.qb.qPtBase + ctx.qb.qPtDh)

private abbrev bRootOf (ctx : TCtx) : ℕ :=
  bcSendOf ctx + (ctx.qb.qExtractPrf + ctx.qb.qRootExpand) +
    max (ctx.qb.qSamplePt + 6 + (ctx.qb.qExtractPrf + ctx.qb.qRootExpand))
      ((q + 1) * ctx.qb.qPtEq + 6)

private abbrev bStartOf (ctx : TCtx) : ℕ :=
  6 + bRootOf ctx + (3 * bcSendOf ctx + 28 * (q + 1) * ctx.qb.qPtEq)

private abbrev bFsSendOf (ctx : TCtx) : ℕ :=
  (2 * ctx.qb.qHmac1 + 20000) +
    (ctx.qb.qDerive + ctx.qb.qAesEnc + max 160000 ctx.qb.qPtEnc +
      (ctx.qb.qSigEncSlope * ((18 * ℓ + 2 ^ 14) / 9 + (4 * ℓ + 2 ^ 17) + (4 * ℓ + 2 ^ 17)) +
        ctx.qb.qSigEncBase) +
      1377 * (6 * (((18 * ℓ + 2 ^ 14) / 9) / 32)) + 260000)

private theorem trNoOp (ctx : TCtx) {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : Env (MCtx(Γ)) → Prop} (e : Expr FsOps Γ t) (hNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr Bnd e) ρ) :
    EOK(ctx, P, e, fun _ _ => True, 0) :=
  sNoOp (M := Bnd) (A := ctx.Ans) (Wd := ctx.Wd) e hNo hFit (fun _ _ _ => trivial)

private theorem trOp (ctx : TCtx) {Γ : List (Ty (FsSig ℓ Pt))} {o : (FsOps).Op} {P : Env (MCtx(Γ)) → Prop}
    {Qop : (MT((FsOps).cod o)).denote → Prop} {Bo : ℕ}
    (aE : Expr FsOps Γ ((FsOps).dom o)) (hNo : noOpExpr aE = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr Bnd aE) ρ)
    (hO : SessOK w (aEnc ℓ Pt) ctx.Ans ctx.Wd (fun _ => True)
      (LReE(pos_of_ramWordWindow ctx.hWin) ((Bnd).opMacro o)) (fun _ r => Qop r) Bo) :
    EOK(ctx, P, Expr.op (O := FsOps) o aE, fun _ r => Qop r, Bo) :=
  (liftReE_pureAux_op (Ans := ctx.Ans) (Wd := ctx.Wd) Bnd o (Qa := fun _ _ => True) (Pop := fun _ => True)
    (trNoOp ctx aE hNo hFit) (fun _ _ _ _ => trivial) hO).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, hr⟩ => hr) (Nat.zero_add _).le

private theorem trQueryRouter1 (ctx : TCtx) (g : FSHdrTag) (u : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u) (rExpr : Expr FOps Δ RSt)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hr : isWireOnly rExpr = true)
    (argE : Expr FsOps Γ ((FsMultiIface ℓ Pt).dom g)) (hargNo : noOpExpr argE = true)
    {P : Env Δ → Prop} {Q : Env Δ → (MT((FsMultiIface ℓ Pt).cod g)).denote × (RSt).denote → Prop}
    (hArgFit : ∀ ρ, P ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr Bnd argE) (evalEnvMap envMap ρ))
    (hPre : ∀ ρ, P ρ →
      ctx.QPre g u (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g))
        ((compilePureAuxExpr Bnd argE).eval (evalEnvMap envMap ρ))) ∧
      ctx.RInv u (rExpr.eval ρ))
    (hPost : ∀ ρ y, P ρ →
      ctx.QPost g u (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g))
        ((compilePureAuxExpr Bnd argE).eval (evalEnvMap envMap ρ)))
        (cast (congrArg Ty.denote (fsMultiCodEq ℓ Pt g)) y.1) →
      ctx.RInv (u + 1) y.2 → Q ρ y) :
    SOK(ctx, Γ, envMap, rExpr, P, Comp.query (O := FsOps) (I := FsMultiIface ℓ Pt) g argE,
      Q, ctx.qB g) :=
  SubstSrcOK.query_router_noOp ctx.hc g u (qep' := qep') (B0 := B0) (Γ := Γ) envMap rExpr argE
    (fun _ v => noOpExpr_of_isWireOnly _ (henv v)) hargNo (noOpExpr_of_isWireOnly _ hr)
    (fun ρ hp => ⟨fun _ v => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (henv v) ρ,
      hArgFit ρ hp, exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ hr ρ⟩)
    hPre hPost

private theorem trExU (ctx : TCtx) {uMax B : ℕ}
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {β : Ty (FsSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u} {rExpr : Expr FOps Δ RSt}
    {P : ℕ → Env Δ → Prop} {c : Comp FsOps (FsMultiIface ℓ Pt) Γ β}
    {Q : Env Δ → (MT(β)).denote × (RSt).denote → Prop}
    (h : ∀ u ≤ uMax, SOK(ctx, Γ, envMap, rExpr, fun ρ => u ≤ uMax ∧ P u ρ, c, Q, B)) :
    SOK(ctx, Γ, envMap, rExpr, fun ρ => ∃ u ≤ uMax, P u ρ, c, Q, B) :=
  (sExPre (P := fun u ρ => u ≤ uMax ∧ P u ρ) fun u => by
    by_cases hu : u ≤ uMax
    · exact h u hu
    · exact sFalse fun _ hp => hu hp.1).conseq
    (fun _ ⟨u, hu, hp⟩ => ⟨u, hu, hp⟩) (fun _ _ _ hq => hq) le_rfl

private theorem fsMultiBucketAuthStartSendC_ok (ctx : TCtx)
    {tblCap sessCap bkCap : ℕ} (hTblFit : Fits w (tblCap + 1))
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u) (rExpr : Expr FOps Δ RSt)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hr : isWireOnly rExpr = true)
    (hE : Expr FsOps Γ HsT) (ctxE : Expr FsOps Γ GsT) (pE : Expr FsOps Γ .bool)
    (tE : Expr FsOps Γ .nat) (γE : Expr FsOps Γ (.base .γ)) (σE : Expr FsOps Γ (.base .sig))
    (rE : Expr FsOps Γ (.opt (.base .ccoins)))
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (htNo : noOpExpr tE = true)
    (hγNo : noOpExpr γE = true) (hσNo : noOpExpr σE = true) (hrENo : noOpExpr rE = true)
    {P : Env Δ → Prop}
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr Bnd
        (.pair hE (.pair ctxE (.pair tE (.pair γE (.pair σE rE)))))) (evalEnvMap envMap ρ))
    (hPre : ∀ ρ, P ρ →
      MbInv (sIdxCapOf q qep') tblCap sessCap bkCap
        ((compilePureAuxExpr Bnd hE).eval (evalEnvMap envMap ρ))) :
    SOK(ctx, Γ, envMap, rExpr, P,
      fsMultiBucketAuthStartSendC (q + 1) 1 qep' gMain tL par hE ctxE pE tE γE σE rE,
      fun ρ v =>
        (∀ v1, v.1.1 = some v1 → (∀ ss, v1.2.2.2 = .inl ss → ss.2 = 0) ∧
          (∀ sIdx', v1.2.2.2 = .inr sIdx' → sIdx' ≤ sIdxCapOf q qep')) ∧
        MbInv (sIdxCapOf q qep') (tblCap + 1) (sessCap + 1) bkCap v.1.2 ∧ v.2 = rExpr.eval ρ,
      bStartOf ctx) := by
  let sIdxCap := sIdxCapOf q qep'; let BcSend := bcSendOf ctx; let Broot := bRootOf ctx
  let tup6T : Ty (FsSig ℓ Pt) :=
    .prod HsT (.prod GsT (.prod .nat (.prod (.base .γ) (.prod (.base .sig) (.opt (.base .ccoins))))))
  let tupRootT : Ty (FsSig ℓ Pt) :=
    .prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) HsT
  have h6No : noOpExpr (.pair hE (.pair ctxE (.pair tE (.pair γE (.pair σE rE))))) = true := by
    simp [noOpExpr, hhNo, hctxNo, htNo, hγNo, hσNo, hrENo]
  let env1 := liftEnvFst (a := MT(tup6T)) (rStTy := RSt) envMap
  have henv1 := isWireOnly_liftEnvFst (a := MT(tup6T)) (rStTy := RSt) henv
  have henv1s := isWireOnly_liftEnv1 (a := BV256) henv1
  have henv2 := isWireOnly_liftEnvFst (a := BV256) (rStTy := RSt) henv1
  have henv3 := isWireOnly_liftEnvFst (a := MT(tupRootT)) (rStTy := RSt) henv2
  let Γ2 := .base .ccoins :: tup6T :: Γ; let Γ3 := tupRootT :: Γ2
  let P2_0 : Env (MCtx(Γ2)) → Prop := fun ρ₀ => MbInv sIdxCap tblCap sessCap bkCap (e1 ρ₀).1
  let P3 : Env (MCtx(Γ3)) → Prop := fun ρ₀ =>
    MbInv sIdxCap (tblCap + 1) sessCap bkCap (envHd ρ₀).2 ∧
    (∀ ik, (envHd ρ₀).1.2.2 = some ik → (e2 ρ₀).2.2.1 ≤ qep' + 2)
  refine sBind (Bc := 0) (Bk := bStartOf ctx)
    (Qc := fun ρ (v : (MT(tup6T)).denote × (RSt).denote) =>
      MbInv sIdxCap tblCap sessCap bkCap v.1.1 ∧ v.2 = rExpr.eval ρ)
    (sRet henv hr h6No hFit fun ρ hp => ⟨hPre ρ hp, rfl⟩) ?_ (Nat.zero_add _).le
  refine sBind (Bc := 6) (Bk := Broot + (3 * BcSend + 28 * (q + 1) * ctx.qb.qPtEq))
    (Qc := fun (ρ1 : Env (.prod (MT(tup6T)) RSt :: Δ)) (vc : BitVec 256 × (RSt).denote) =>
      MbInv sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1 ∧ vc.2 = (envHd ρ1).2)
    (sCaseOpt (Bn := 6) (Bs := 0) henv1 rfl (fun _ _ _ => trivial)
      ((SubstSrcOK.sample_bv256_fsMulti (idOf := idOf) (Ans := ctx.Ans) (Wd := ctx.Wd) (Bbv := 6)
        stage la sIdx qep' qR B0 (Γ := tup6T :: Γ) env1 (.snd (.var .zero))
        (P := fun ρ1 => (P (envTl ρ1) ∧ MbInv sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1 ∧
            (envHd ρ1).2 = rExpr.eval (envTl ρ1)) ∧
          (compilePureAuxExpr Bnd (.snd (.snd (.snd (.snd (.snd .v0)))) :
            Expr FsOps (tup6T :: Γ) (.opt (.base .ccoins)))).eval (evalEnvMap env1 ρ1) = none)
        rfl (fun _ _ => trivial) .ccoins (Or.inr (Or.inr (Or.inl rfl)))
        (fun _ _ _ => ⟨ctx.hWs, fun y _ => valFitsW_bv256 ctx.hWin.1 y⟩)
        (fun ρ1 vc => MbInv sIdxCap tblCap sessCap bkCap (envHd ρ1).1.1 ∧ vc.2 = (envHd ρ1).2)
        (fun ρ1 _ hp1 _ => by rcases ρ1 with _ | ⟨_, _⟩; exact ⟨hp1.1.2.1, rfl⟩) rfl).conseq
        (fun _ h => h) (fun _ _ _ h => h) le_rfl)
      (sRet henv1s rfl rfl (fun _ _ _ => trivial) fun ρ1' hp1' => by
        rcases ρ1' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp1'.1.2.1, rfl⟩) (by omega))
    ?_ (by dsimp only [bStartOf, Broot, BcSend]; omega)
  have hArgsRoot : EOK(ctx, P2_0,
      .pair (.fst .v1) (.pair (.fst (.snd (.snd .v1))) (.pair (postLeakBucketE tL (.fst (.snd .v1)))
        (.pair (.snd (.snd (Expr.op (O := FsOps) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
          (.fst (.snd (.snd (.snd (.snd .v1)))))))),
      fun ρ₀ tup => MbInv sIdxCap tblCap sessCap bkCap tup.1 ∧
        tup.2.1 = (compilePureAuxExpr Bnd (.fst (.snd (.snd .v1)) : Expr FsOps Γ2 .nat)).eval ρ₀,
      BcSend) := by
    have hCS := trOp ctx (o := CKAOp.ckaSend) (P := P2_0) (.pair (.fst (.snd (.snd (.snd .v1)))) .v0) rfl
      (fun _ _ _ => ⟨trivial, trivial⟩) (ckaSendExpr_ok (A := ctx.Ans) ctx.hWin.1 ctx.hPt ctx.qb _)
    refine SessOK.conseq (liftReE_pair
      (sNoOp (M := Bnd) (A := ctx.Ans) (Wd := ctx.Wd) (Γ := Γ2) (P := P2_0) (.fst .v1) rfl
        (Q := fun _ h => MbInv sIdxCap tblCap sessCap bkCap h) (fun _ _ _ => trivial)
        (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp₀))
      (liftReE_pair
        (sNoOp (M := Bnd) (A := ctx.Ans) (Wd := ctx.Wd) (Γ := Γ2) (P := P2_0) (.fst (.snd (.snd .v1))) rfl
          (Q := fun ρ₀ t => t = (compilePureAuxExpr Bnd (.fst (.snd (.snd .v1)) : Expr FsOps Γ2 .nat)).eval ρ₀)
          (fun _ _ _ => trivial) (fun _ _ _ => rfl))
        (liftReE_pair
          (trNoOp ctx (P := P2_0) (postLeakBucketE tL (.fst (.snd .v1))) (by cases tL <;> rfl) fun ρ₀ _ _ => by
            dsimp only [postLeakBucketE, compilePureAuxExpr, exprFitsW]; refine ⟨trivial, ?_⟩
            cases _ : ((compilePureAuxExpr Bnd (cGsTL (.fst (.snd .v1)) : Expr FsOps Γ2 (.opt .nat))).eval ρ₀) with
            | none => exact trivial
            | some _ =>
              exact exprFitsW_ltOptE (by
                cases ht : tL with
                | none => exact trivial
                | some x => exact fits_mono (by omega) (ctx.wf.fitTL x ht)) trivial)
          (liftReE_pair (liftReE_snd (liftReE_snd hCS))
            (trNoOp ctx (P := P2_0) (.fst (.snd (.snd (.snd (.snd .v1))))) rfl fun _ _ _ => trivial)))))
      (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1⟩) (by dsimp only [BcSend, bcSendOf]; omega)
  have hRoot := rootFSMultiBucketAuthC_ok (Ans := ctx.Ans) (Wd := ctx.Wd) ctx.hWin.1 ctx.hPt
    ctx.qb ctx.hWs stage la par sIdx qep' qR B0 (q + 1) 1 tL ctx.wf.fitL
    (fits_mono (by omega) ctx.wf.fitQep2) ctx.wf.fit3
    (fun x hx => fits_mono (by omega) (ctx.wf.fitTL x hx)) ctx.wf.fitTH hTblFit
    (Γ := Γ2) (liftEnvFst env1) (.snd (.var .zero)) henv2 rfl
    (.fst .v1) (.fst (.snd (.snd .v1))) (postLeakBucketE tL (.fst (.snd .v1)))
    (.snd (.snd (Expr.op (O := FsOps) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
    (.fst (.snd (.snd (.snd (.snd .v1)))))
    (P := fun ρ2 => MbInv sIdxCap tblCap sessCap bkCap (e1 ρ2).1.1 ∧
      (envHd ρ2).2 = rExpr.eval (envTl (envTl ρ2)))
    (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp2.1) hArgsRoot
  refine sBind (Bc := Broot) (Bk := 3 * BcSend + 28 * (q + 1) * ctx.qb.qPtEq)
    (hRoot.conseq (fun _ hp2 => ⟨hp2.2.1, hp2.2.2.trans hp2.1.2.2⟩) (fun _ _ _ h => h) le_rfl)
    ?_ le_rfl
  let cOutE : Expr FsOps Γ3 (.prod (.base .γ) (.prod (.base .t) (.base .i))) :=
    Expr.op (O := FsOps) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v2)))) .v1)
  have hCOut : EOK(ctx, P3, cOutE, fun _ _ => True, BcSend) :=
    trOp ctx (o := CKAOp.ckaSend) (P := P3) (.pair (.fst (.snd (.snd (.snd .v2)))) .v1) rfl
      (fun _ _ _ => ⟨trivial, trivial⟩) (ckaSendExpr_ok (A := ctx.Ans) ctx.hWin.1 ctx.hPt ctx.qb _)
  let regPE : Expr FsOps Γ3 (.prod (.opt .nat) HsT) :=
    regSessOptMultiBucketE (q + 1) gMain tL (.snd .v0) (.fst (.snd (.snd .v2))) (.snd (.snd (.fst .v0)))
  have hRegP : EOK(ctx, P3, regPE,
      fun _ res => (∀ sIdx', res.1 = some sIdx' → sIdx' ≤ sIdxCap) ∧
        MbInv sIdxCap (tblCap + 1) (sessCap + 1) bkCap res.2, 4 * (q + 1) * ctx.qb.qPtEq) :=
    regSessOptMultiBucketE_ok (Ans := ctx.Ans) (Wd := ctx.Wd) ctx.hWin.1 ctx.qb q qep' qR B0
      (q + 1) gMain tL le_rfl ctx.wf.fitL1 ctx.wf.fitTH le_rfl ctx.wf.fitSIdx (.snd .v0)
      (.fst (.snd (.snd .v2))) (.snd (.snd (.fst .v0))) rfl rfl rfl
      (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
      (fun ρ₀ hp₀ => by rcases ρ₀ with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hp₀.1, hp₀.2⟩)
  let ssvE : Expr FsOps Γ3 (.sum (.base .ss) .nat) :=
    .caseOpt (.fst regPE) (.inl (Expr.op (O := FsOps) CKAOp.fsInitSender (.fst (.snd (.fst .v0))))) (.inr .v0)
  have hSsv : EOK(ctx, P3, ssvE,
      fun _ ssv => (∀ ss, ssv = .inl ss → ss.2 = 0) ∧ (∀ sIdx', ssv = .inr sIdx' → sIdx' ≤ sIdxCap),
      4 * (q + 1) * ctx.qb.qPtEq) := by
    have hInitS := trOp ctx (o := CKAOp.fsInitSender) (P := P3) (.fst (.snd (.fst .v0))) rfl
      (fun _ _ _ => trivial) (fsInitSendExpr_ok (A := ctx.Ans) ctx.hWin.1 _)
    exact (liftReE_caseOpt (Qa := fun _ x => x ≤ sIdxCap) (Bbody := 0) (liftReE_fst hRegP)
      (fun _ x _ ⟨_, hp, h1⟩ => hp.1 x h1.symm)
      ((liftReE_inl hInitS).conseq (fun _ h => h.1) (fun _ _ _ ⟨_, hs, hEq⟩ =>
        ⟨(fun _ h => by rw [hEq] at h; cases h; exact hs), fun _ h => by rw [hEq] at h; cases h⟩) le_rfl)
      ((liftReE_inr (liftReE_var _ .zero)).conseq (fun _ h => h) (fun ρ' _ hp' ⟨_, hx, hEq⟩ => by
        rcases ρ' with _ | ⟨_, _⟩
        exact ⟨(fun _ h => by rw [hEq] at h; cases h),
          fun _ h => by rw [hEq] at h; cases h; subst hx; exact hp'.2⟩) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hSig' := trNoOp ctx (P := P3) (.fst (.fst .v0)) rfl fun _ _ _ => trivial
  let cache'E : Expr FsOps Γ3 _ :=
    .tset (mbHsCache (.snd regPE)) (.fst (.snd (.snd .v2)))
      (.some (.pair (.fst (.snd cOutE)) (.pair (.fst (.fst .v0))
        (.pair (.fst (.snd (.fst .v0))) (.fst regPE)))))
  have hCache' : EOK(ctx, P3, cache'E,
      fun _ cTbl => ∀ e ce sIdx', cTbl e = some ce → ce.2.2.2 = some sIdx' → sIdx' ≤ sIdxCap,
      BcSend + 8 * (q + 1) * ctx.qb.qPtEq) :=
    (liftReE_tset (liftReE_fst (liftReE_snd hRegP))
      (trNoOp ctx (P := P3) (.fst (.snd (.snd .v2))) rfl fun _ _ _ => trivial)
      (liftReE_some (liftReE_pair (liftReE_fst (liftReE_snd hCOut)) (liftReE_pair hSig'
        (liftReE_pair (trNoOp ctx (P := P3) (.fst (.snd (.fst .v0))) rfl fun _ _ _ => trivial)
          (liftReE_fst hRegP)))))).conseq
      (fun _ h => h)
      (fun _ _ _ ⟨_, _, _, hc0, _, hov, hEq⟩ e ce sIdx' hce hs => by
        rw [hEq] at hce; simp only [Function.update] at hce; split_ifs at hce with he
        · subst he; obtain ⟨_, ⟨_, _, _, _, ⟨hopt, _⟩, hxEq⟩, hovEq⟩ := hov
          rw [hovEq] at hce; cases hce; rw [hxEq] at hs; exact hopt sIdx' hs
        · obtain ⟨_, ⟨_, ⟨_, hMb⟩, hpEq⟩, hc0Eq⟩ := hc0
          rw [hc0Eq, hpEq] at hce; exact hMb.1 e ce sIdx' hce hs)
      (by simp only [Nat.mul_assoc]; omega)
  have hR2 : EOK(ctx, P3, .snd regPE,
      fun _ h2 => MbInv sIdxCap (tblCap + 1) (sessCap + 1) bkCap h2, 4 * (q + 1) * ctx.qb.qPtEq) :=
    (liftReE_snd hRegP).conseq (fun _ h => h) (fun _ _ _ ⟨_, hp, hEq⟩ => hEq ▸ hp.2) le_rfl
  have hH3 : EOK(ctx, P3, mbHsSetCache (.snd regPE) cache'E,
      fun _ h3 => MbInv sIdxCap (tblCap + 1) (sessCap + 1) bkCap h3,
      BcSend + 24 * (q + 1) * ctx.qb.qPtEq) :=
    (liftReE_pair hCache' (liftReE_pair
      ((liftReE_fst (liftReE_snd hR2)).conseq (fun _ h => h)
        (fun _ _ _ ⟨_, ⟨_, hm, h1⟩, h2⟩ => h2 ▸ h1 ▸ hm.2.1) le_rfl)
      (liftReE_pair
        ((liftReE_fst (liftReE_snd (liftReE_snd hR2))).conseq (fun _ h => h)
          (fun _ _ _ ⟨_, ⟨_, ⟨_, hm, h1⟩, h2⟩, h3⟩ => h3 ▸ h2 ▸ h1 ▸ hm.2.2.1) le_rfl)
        (liftReE_pair
          ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd hR2)))).conseq (fun _ h => h)
            (fun _ _ _ ⟨_, ⟨_, ⟨_, ⟨_, hm, h1⟩, h2⟩, h3⟩, h4⟩ => h4 ▸ h3 ▸ h2 ▸ h1 ▸ hm.2.2.2) le_rfl)
          ((liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd hR2)))).conseq (fun _ h => h)
            (fun _ _ _ _ => trivial) le_rfl))))).conseq
      (fun _ h => h) (fun _ _ _ ⟨hc, htb, hse, hbk, _⟩ => ⟨hc, htb, hse, hbk⟩)
      (by simp only [Nat.mul_assoc]; omega)
  exact SubstSrcOK.ret_src henv3 rfl
    ((liftReE_pair (liftReE_some (liftReE_pair (liftReE_fst hCOut)
        (liftReE_pair (liftReE_fst (liftReE_snd hCOut)) (liftReE_pair hSig' hSsv)))) hH3).conseq
      (Q' := fun _ (res : Option ((ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Pt × BitVec 256 ×
          ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ)) × (FsAuthHsTy ℓ Pt).denote) =>
        (∀ v1, res.1 = some v1 → (∀ ss, v1.2.2.2 = .inl ss → ss.2 = 0) ∧
          (∀ sIdx', v1.2.2.2 = .inr sIdx' → sIdx' ≤ sIdxCap)) ∧
        MbInv sIdxCap (tblCap + 1) (sessCap + 1) bkCap res.2)
      (B' := 3 * BcSend + 28 * (q + 1) * ctx.qb.qPtEq) (fun _ h => h)
      (fun _ _ _ ⟨⟨_, hx, hSomeEq⟩, hh3⟩ =>
        ⟨(fun _ hv1 => by rw [hSomeEq] at hv1; cases hv1; exact hx.2.2.2), hh3⟩)
      (by simp only [Nat.mul_assoc]; omega))
    (fun ρ3 hp3 => by
      rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩
      exact ⟨hp3.2.2.1, fun ik hik => (hp3.2.1 ik hik).trans (Nat.le_succ _)⟩)
    (fun ρ3 _ hp3 ⟨hOpt, hh3⟩ => by
      rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩
      exact ⟨hOpt, hh3, hp3.2.2.2.trans (hp3.1.2.2.trans hp3.1.1.2.2)⟩)

private theorem fsMultiBucketAuthFsSendC_okStep (ctx : TCtx)
    {tblCap sessCap used : ℕ} (huLt : 2 * used + 1 < 2 * q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    let tup7T := FsSendTup7RawTy ℓ Pt
    let envR := liftEnv1 (a := MT(.nat)) (liftEnvFst (a := MT(tup7T)) (rStTy := RSt) envMap)
    let rR : Expr FOps (.nat :: .prod (MT(tup7T)) RSt :: Δ) RSt := exprWk1 (.snd (.var .zero))
    SOK(ctx, .nat :: tup7T :: Γ, envR, rR,
      fun ρR => FsSendTup7Inv (w := w) (qep' := qep') (sIdxCapOf q qep') tblCap sessCap used (e1 ρR).1 ∧
        envHd ρR ≤ sIdxCapOf q qep' ∧ (∃ u ≤ 2 * used, ctx.RInv u (e1 ρR).2),
      .ite (.and (.not (cSafeChE 3 (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))
          (.not (.fst (mbHsGetBookAt (.fst .v1) .v0))))
        (.bind (Comp.query (O := FsOps) (I := FsMultiIface ℓ Pt) FSHdrTag.cs (.pair .v0 .unit))
          (.caseOpt .v0 (.ret (.pair (.bool false) (.fst .v2)))
            (.ret (.pair (.bool true) (mbHsSetBookAt (.fst .v3) .v2 (.pair (.bool true) (.pair
              (.fst (.snd (mbHsGetBookAt (.fst .v3) .v2)))
              (.snd (.snd (mbHsGetBookAt (.fst .v3) .v2))))))))))
        (.ret (.pair (.bool true) (.fst .v1))),
      fun _ vok => MbInv (sIdxCapOf q qep') tblCap sessCap used vok.1.2 ∧
        (∃ u1 ≤ 2 * used + 1, ctx.RInv u1 vok.2),
      ctx.qB .cs) := by
  intro tup7T envR rR
  let sIdxCap := sIdxCapOf q qep'
  have henv1rM : ∀ ⦃u⦄ v, isWireOnly (envR (u := u) v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv)
  have henvCs := isWireOnly_liftEnvFst (a := MT(.opt (.base .ss))) (rStTy := RSt) henv1rM
  have henvCsS := isWireOnly_liftEnv1 (a := MT(.base .ss)) henvCs
  refine sIte (Bc := ctx.qB .cs) (Bd := 0) henv1rM rfl
    (fun ρR hpR _ => by
      rcases ρR with _ | ⟨sIdx', _ | ⟨⟨t7, r1⟩, ρ⟩⟩
      exact ⟨⟨⟨trivial, trivial⟩, exprFitsW_healedByE trivial (exprFitsW_pGet trivial trivial)
        fun x hx => by
          dsimp only [envR] at hx; unroll_env_at hx; dsimp only [cGsTL] at hx; cpa_eval_at hx
          exact ⟨ctx.wf.fit3, fits_mono (Nat.add_le_add_right (hpR.1.tL_le x hx) 3) ctx.wf.fitQep2⟩⟩,
        exprFitsW_mbHsGetBookAt Bnd ctx.wf.fit0 (.fst .v1) .v0
          (evalEnvMap envR (.cons sIdx' (.cons (t7, r1) ρ))) trivial trivial⟩)
    ?_
    (sRet henv1rM rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      fun ρR ⟨⟨hp1, _, ⟨u, hu, hrInv⟩⟩, _⟩ => by
        rcases ρR with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩
        dsimp only [envR, rR, exprWk1, Expr.renameM]; unroll_env; cpa_eval
        exact ⟨hp1.mbInv, u, hu.trans (by omega), hrInv⟩) (Nat.max_zero _).le
  refine (trExU ctx (uMax := 2 * used)
    (P := fun u (ρR : Env (.nat :: .prod (MT(tup7T)) RSt :: Δ)) =>
      FsSendTup7Inv (w := w) (qep' := qep') sIdxCap tblCap sessCap used (e1 ρR).1 ∧
      envHd ρR ≤ sIdxCap ∧ ctx.RInv u (rR.eval ρR)) fun u hu => ?_).conseq
    (fun ρR ⟨⟨hp1, hsIdx, ⟨u, hu, hrInv⟩⟩, _⟩ => by
      rcases ρR with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨u, hu, hp1, hsIdx, hrInv⟩)
    (fun _ _ _ h => h) le_rfl
  refine sBind (Bc := ctx.qB .cs) (Bk := 0)
    (trQueryRouter1 ctx .cs u (Γ := .nat :: tup7T :: Γ) envR rR henv1rM rfl (.pair .v0 .unit) rfl
      (Q := fun _ y => True ∧ ctx.RInv (u + 1) y.2)
      (fun _ _ => ⟨trivial, trivial⟩) (fun ρR hpR => by
        rcases ρR with _ | ⟨sIdx', _ | ⟨⟨_, _⟩, _⟩⟩
        exact ⟨ctx.hQPre_cs u (by omega) (sIdx', ()) hpR.2.2.1, hpR.2.2.2⟩)
      (fun _ _ _ _ hri => ⟨trivial, hri⟩)) ?_ (Nat.add_zero _).le
  exact sCaseOpt (Bn := 0) (Bs := 0) henvCs rfl (fun _ _ _ => trivial)
    (sRet henvCs rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρC ⟨⟨hpC, _, hri⟩, _⟩ => by
      rcases ρC with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩
      dsimp only [envR]; unroll_env; cpa_eval; exact ⟨hpC.2.1.mbInv, u + 1, by omega, hri⟩)
    (sRet henvCsS rfl rfl
      (fun ρCS _ _ => by
        have hBkF := exprFitsW_mbHsGetBookAt Bnd ctx.wf.fit0 (.fst .v3) .v2
          (evalEnvMap (liftEnv1 (liftEnvFst envR)) ρCS) trivial trivial
        exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial, ⟨trivial, ⟨hBkF, hBkF⟩⟩⟩, trivial⟩)
      (fun ρCS hpCS => by
        rcases ρCS with _ | ⟨ss, _ | ⟨⟨csOpt, _⟩, _ | ⟨sIdx', _ | ⟨⟨t7, _⟩, ρ⟩⟩⟩⟩
        have hInv0 := hpCS.1.1.2.1.mbInv
        dsimp only [envR, exprWk1, Expr.renameM]; unroll_env
        rw [eval_pair_aux _, eval_mbHsSetBookAt _]
        let ρeval := Env.cons ss (.cons csOpt (.cons sIdx' (.cons t7 (evalEnvMap envMap ρ))))
        have hiEq : (compilePureAuxExpr Bnd
            (.v2 : Expr FsOps (.base .ss :: .opt (.base .ss) :: .nat :: tup7T :: Γ) .nat)).eval ρeval =
            sIdx' := by dsimp only [ρeval]; cpa_eval
        have hhEq : (compilePureAuxExpr Bnd
            (.fst .v3 : Expr FsOps (.base .ss :: .opt (.base .ss) :: .nat :: tup7T :: Γ) _)).eval ρeval =
            t7.1 := by dsimp only [ρeval]; cpa_eval
        rw [hiEq, hhEq]
        refine ⟨mbHsInv_setBook hInv0 sIdx' _ ?_, u + 1, by omega, hpCS.1.2.2⟩
        rw [eval_pair_aux _, eval_pair_aux _]
        exact mbHsGetBookAt_entry_ok hInv0 (.fst .v3) .v2 ρeval hhEq)) le_rfl

private theorem fsMultiBucketAuthFsSendC_afterOk (ctx : TCtx)
    {tblCap sessCap used : ℕ} (huLt : 2 * used + 1 < 2 * q) (hU1Fit : Fits w (used + 1))
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    let tup7T := FsSendTup7RawTy ℓ Pt
    let okHT : Ty (FsSig ℓ Pt) := .prod .bool HsT
    let envR := liftEnv1 (a := MT(.nat)) (liftEnvFst (a := MT(tup7T)) (rStTy := RSt) envMap)
    let envR1 := liftEnvFst (a := MT(okHT)) (rStTy := RSt) envR
    SOK(ctx, okHT :: .nat :: tup7T :: Γ, envR1, .snd (.var .zero),
      fun ρR1 => (FsSendTup7Inv (w := w) (qep' := qep') (sIdxCapOf q qep') tblCap sessCap used
          (e2 ρR1).1 ∧ e1 ρR1 ≤ sIdxCapOf q qep') ∧
        MbInv (sIdxCapOf q qep') tblCap sessCap used (envHd ρR1).1.2 ∧
        (∃ u1 ≤ 2 * used + 1, ctx.RInv u1 (envHd ρR1).2),
      .ite (.not (.fst .v0)) (.ret (.pair .none (.snd .v0)))
        (.bind (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))
            (Comp.query (O := FsOps) (I := FsMultiIface ℓ Pt) FSHdrTag.tr
              (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2)))))
                (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))))
            (Comp.query (O := FsOps) (I := FsMultiIface ℓ Pt) FSHdrTag.ch
              (.pair .v2 (.pair (.fst (.snd (.snd (.snd (.snd .v3))))) .v0))))
          (.caseOpt .v0 (.ret (.pair .none (.snd .v1)))
            (.ret (.pair (.some (.pair (.inr .v3 : Expr FsOps _ (.sum (.base .ss) .nat)) .v0))
              (let bk1 := mbHsGetBookAt (.snd .v2) .v3
               let cnt' := Expr.add (.fst (.snd bk1)) (.nat 1)
               let tr' := Expr.cons (.pair cnt' (.pair (.fst (.snd (.snd (.snd (.snd .v4))))) .v0))
                 (.snd (.snd bk1))
               mbHsSetBookAt (.snd .v2) .v3 (.pair (.fst bk1) (.pair cnt' tr'))))))),
      fun ρR1 v =>
        (∀ vpOut, v.1.1 = some vpOut → FsSendOutOk (sIdxCapOf q qep') used (e2 ρR1).1.2.2.2.2.1 vpOut) ∧
        MbInv (sIdxCapOf q qep') tblCap sessCap (used + 1) v.1.2 ∧
        (∃ u' ≤ 2 * (used + 1), ctx.RInv u' v.2),
      ctx.qB .tr) := by
  intro tup7T okHT envR envR1
  let sIdxCap := sIdxCapOf q qep'
  have hpow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) ctx.hWin.2
  have henvR1 : ∀ ⦃u⦄ v, isWireOnly (envR1 (u := u) v) = true :=
    isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv))
  have henvCt := isWireOnly_liftEnvFst (a := MT(.opt (.base .ct))) (rStTy := RSt) henvR1
  have henvCtS := isWireOnly_liftEnv1 (a := MT(.base .ct)) henvCt
  let ΓR1 := okHT :: .nat :: tup7T :: Γ
  refine sIte (Bc := 0) (Bd := ctx.qB .tr) henvR1 rfl (fun _ _ _ => trivial)
    (sRet henvR1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      fun ρR1 ⟨⟨_, hMb1, ⟨u1, hu1, hri⟩⟩, _⟩ => by
        rcases ρR1 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩
        dsimp only [envR1, envR]; unroll_env; cpa_eval
        exact ⟨(fun _ h => nomatch h), hMb1.mono le_rfl le_rfl (Nat.le_succ _),
          u1, hu1.trans (by omega), hri⟩)
    ?_ (Nat.zero_max _).le
  refine (trExU ctx (uMax := 2 * used + 1)
    (P := fun u1 (ρR1 : Env (.prod (MT(okHT)) RSt :: .nat :: .prod (MT(tup7T)) RSt :: Δ)) =>
      FsSendTup7Inv (w := w) (qep' := qep') sIdxCap tblCap sessCap used (e2 ρR1).1 ∧
      e1 ρR1 ≤ sIdxCap ∧ MbInv sIdxCap tblCap sessCap used (envHd ρR1).1.2 ∧
      ctx.RInv u1 (envHd ρR1).2) fun u1 hu1 => ?_).conseq
    (fun _ ⟨⟨⟨hp1, hsIdx⟩, hMb1, ⟨u1, hu1, hri⟩⟩, _⟩ => ⟨u1, hu1, hp1, hsIdx, hMb1, hri⟩)
    (fun _ _ _ h => h) le_rfl
  have hu1Lt2q : u1 < 2 * q := by omega
  refine sBind (Bc := ctx.qB .tr) (Bk := 0)
    (Qc := fun (ρR1 : Env (.prod (MT(okHT)) RSt :: .nat :: .prod (MT(tup7T)) RSt :: Δ))
        (y : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote × (RSt).denote) =>
      ctx.QPost .tr u1 (e1 ρR1, ((e2 ρR1).1.2.2.2.2.1, (e2 ρR1).1.2.2.2.2.2.1)) y.1 ∧
      ctx.RInv (u1 + 1) y.2)
    (sCaseOpt (Bn := ctx.qB .tr) (Bs := 0) henvR1 rfl (fun _ _ _ => trivial)
      (trQueryRouter1 ctx .tr u1 (Γ := ΓR1) envR1 (.snd (.var .zero)) henvR1 rfl
        (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))) rfl
        (fun _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρR1 ⟨hpU, _⟩ => by
          rcases ρR1 with _ | ⟨⟨_, _⟩, _ | ⟨sIdx', _ | ⟨⟨t7, _⟩, _⟩⟩⟩
          dsimp only [envR1, envR]; unroll_env; cpa_eval
          dsimp only [e1, e2, envHd_cons, envTl_cons] at hpU
          have hp1 := hpU.2.1
          have hSatHdr : Sat (aEnc ℓ Pt) fig8HdrT (ofCaps (fsAuthCapK ℓ) 0 (maxWNat w) fig8HdrT)
              t7.2.2.2.2.1 :=
            ⟨le_maxWNat_of_fits hp1.hdr_fit, by
              cases t7.2.2.2.2.1.2 with
              | none => exact trivial
              | some pt =>
                exact ⟨by change 1 ≤ fsAuthCapK ℓ + 2; omega, (ctx.hPt pt).trans (by
                  dsimp only [fsAuthCapK, ofCaps, fig8HdrT, PtT]
                  have : (2 : ℕ) ^ 23 = 8388608 := by norm_num
                  omega)⟩⟩
          exact ⟨ctx.hQPre_tr u1 hu1Lt2q (sIdx', (t7.2.2.2.2.1, t7.2.2.2.2.2.1)) hpU.2.2.1
            (lt_of_lt_of_le hp1.hdr_fit hpow192) hp1.enc_le
            ⟨hSatHdr, hp1.sat_pub, hp1.sat_plain⟩, hpU.2.2.2.2⟩)
        (fun ρR1 _ _ hqp hri => by
          rcases ρR1 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩
          dsimp only [envR1, envR] at hqp; unroll_env_at hqp; cpa_eval_at hqp; exact ⟨hqp, hri⟩))
      (sFalse fun ρP ⟨⟨_, hp1, _⟩, hEq⟩ => by
        rcases ρP with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨t7, _⟩, _⟩⟩⟩⟩
        dsimp only [e2, envTl_cons, envHd_cons] at hp1 hEq; dsimp only [envR1, envR] at hEq
        unroll_env_at hEq; cpa_eval_at hEq; rw [hp1.pair_none] at hEq; cases hEq)
      (Nat.max_zero _).le) ?_ (Nat.add_zero _).le
  exact sCaseOpt (Bn := 0) (Bs := 0) henvCt rfl (fun _ _ _ => trivial)
    (sRet henvCt rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      fun ρCt ⟨⟨⟨_, _, _, hMb1, _⟩, _, hri⟩, _⟩ => by
        rcases ρCt with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
        dsimp only [envR1, envR]; unroll_env; cpa_eval
        exact ⟨(fun _ h => nomatch h), hMb1.mono le_rfl le_rfl (Nat.le_succ _), u1 + 1, by omega, hri⟩)
    (sRet henvCtS rfl rfl
      (fun ρCtS ⟨⟨hpU, _⟩, _⟩ _ => by
        rcases ρCtS with _ | ⟨ct, _ | ⟨⟨ctOpt, _⟩, _ | ⟨⟨⟨ok, h1⟩, _⟩, _ | ⟨sIdx', _ | ⟨⟨t7, _⟩, ρ⟩⟩⟩⟩⟩
        dsimp only [envR1, envR]; unroll_env
        let ρeval : Env (MCtx(.base .ct :: .opt (.base .ct) :: ΓR1)) :=
          .cons ct (.cons ctOpt (.cons (ok, h1) (.cons sIdx' (.cons t7 (evalEnvMap envMap ρ)))))
        have hBk1F := exprFitsW_mbHsGetBookAt Bnd ctx.wf.fit0 (.snd .v2) .v3 ρeval trivial trivial
        have hEnt := mbHsGetBookAt_entry_ok (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (idOf := idOf) (lam := lam) (qep' := qep') (qR := qR) (B0 := B0)
          hpU.2.2.2.1 (.snd .v2) .v3 ρeval rfl
        exact ⟨⟨trivial, trivial⟩, trivial, trivial, trivial, ⟨trivial, trivial, ⟨hBk1F,
          ⟨hBk1F, ctx.wf.fit1, fits_mono (Nat.succ_le_succ hEnt.1) hU1Fit⟩,
          ⟨⟨⟨hBk1F, ctx.wf.fit1, fits_mono (Nat.succ_le_succ hEnt.1) hU1Fit⟩, trivial, trivial⟩,
            hBk1F, fits_mono (Nat.succ_le_succ hEnt.2.1) hU1Fit⟩⟩⟩, trivial⟩)
      (fun ρCtS ⟨⟨hpU, hqp, hri⟩, hSomeEq⟩ => by
        rcases ρCtS with _ | ⟨ct, _ | ⟨⟨ctOpt, _⟩, _ | ⟨⟨⟨ok, h1⟩, _⟩, _ | ⟨sIdx', _ | ⟨⟨t7, _⟩, ρ⟩⟩⟩⟩⟩
        dsimp only [envTl_cons, envHd_cons] at hSomeEq
        dsimp only [envR1, envR, exprWk1, Expr.renameM] at hSomeEq ⊢
        unroll_env_at hSomeEq; cpa_eval_at hSomeEq; subst hSomeEq; unroll_env
        have hhdrLt : t7.2.2.2.2.1.1 < 2 ^ 192 := lt_of_lt_of_le hpU.2.1.hdr_fit hpow192
        have hctB : (BitCodec.encode ct.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 ∧
            (BitCodec.encode (some (fig8CtOfV (ℓ := ℓ) (Pt := Pt) (t7.2.2.2.2.1, ct)))).length ≤
              48 * ℓ + 2 ^ 26 := by
          rcases ctx.hQPost_tr u1 hu1Lt2q _ (some ct) hqp with ⟨_, hAns⟩ | ⟨_, hOut⟩
          · exact encode_ct_bounds_of_fsAns_tr ctx.hPt hhdrLt hAns
          · exact encode_ct_bounds_of_localRouterOut_tr ctx.hPt hhdrLt
              (by have := ctx.h2qLt192; omega) hOut
        rw [eval_pair_aux _, eval_mbHsSetBookAt _]
        let ρeval : Env (MCtx(.base .ct :: .opt (.base .ct) :: ΓR1)) :=
          .cons ct (Env.cons (t := MT(.opt (.base .ct))) (some ct)
            (.cons (ok, h1) (.cons sIdx' (.cons t7 (evalEnvMap envMap ρ)))))
        have hiEq : (compilePureAuxExpr Bnd
            (.v3 : Expr FsOps (.base .ct :: .opt (.base .ct) :: ΓR1) .nat)).eval ρeval = sIdx' := by
          dsimp only [ρeval]; cpa_eval
        have hhEq : (compilePureAuxExpr Bnd
            (.snd .v2 : Expr FsOps (.base .ct :: .opt (.base .ct) :: ΓR1) _)).eval ρeval = h1 := by
          dsimp only [ρeval]; cpa_eval
        rw [hiEq, hhEq]
        refine ⟨(fun _ hv => by
          cpa_eval_at hv; cases hv
          exact ⟨(fun _ h => nomatch h), (fun _ h => by cases h; exact hpU.2.2.1), hctB.1, hctB.2⟩),
          mbHsInv_setBook (hpU.2.2.2.1.mono le_rfl le_rfl (Nat.le_succ _)) sIdx' _ ?_,
          u1 + 1, by omega, hri⟩
        rw [eval_pair_aux _, eval_pair_aux _, eval_cons_aux _, eval_pair_aux _, eval_pair_aux _]
        have hEnt := mbHsGetBookAt_entry_ok hpU.2.2.2.1 (.snd .v2) .v3 ρeval hhEq
        exact ⟨Nat.succ_le_succ hEnt.1, Nat.succ_le_succ hEnt.2.1, fun te hte => by
          rcases List.mem_cons.mp hte with rfl | hm; exact hctB.1; exact hEnt.2.2 te hm⟩)) le_rfl

private theorem fsMultiBucketAuthFsSendC_none_ok (ctx : TCtx)
    {tblCap sessCap used : ℕ} (huLt : 2 * used + 1 < 2 * q) (hU1Fit : Fits w (used + 1))
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u) (rExpr : Expr FOps Δ RSt)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hr : isWireOnly rExpr = true)
    (hE : Expr FsOps Γ HsT) (ctxE : Expr FsOps Γ GsT) (pE : Expr FsOps Γ .bool)
    (tE : Expr FsOps Γ .nat) (ssvE : Expr FsOps Γ (.sum (.base .ss) .nat))
    (hdrE : Expr FsOps Γ (.prod .nat (.opt (.base .t)))) (mE : Expr FsOps Γ (.base .msg))
    (pairE : Expr FsOps Γ (.opt (.prod (.base .msg) (.base .msg))))
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hssvNo : noOpExpr ssvE = true) (hhdrNo : noOpExpr hdrE = true)
    (hmNo : noOpExpr mE = true) (hpairNo : noOpExpr pairE = true) {P : Env Δ → Prop}
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr Bnd
        (.pair hE (.pair ctxE (.pair pE (.pair ssvE (.pair hdrE (.pair mE pairE)))))))
        (evalEnvMap envMap ρ))
    (hPre : ∀ ρ, P ρ →
      let ρ₀ := evalEnvMap envMap ρ
      FsSendTup7Inv (w := w) (qep' := qep') (sIdxCapOf q qep') tblCap sessCap used
        ((compilePureAuxExpr Bnd hE).eval ρ₀, (compilePureAuxExpr Bnd ctxE).eval ρ₀,
          (compilePureAuxExpr Bnd pE).eval ρ₀, (compilePureAuxExpr Bnd ssvE).eval ρ₀,
          (compilePureAuxExpr Bnd hdrE).eval ρ₀, (compilePureAuxExpr Bnd mE).eval ρ₀,
          (compilePureAuxExpr Bnd pairE).eval ρ₀) ∧
      (∃ u ≤ 2 * used, ctx.RInv u (rExpr.eval ρ))) :
    SOK(ctx, Γ, envMap, rExpr, P,
      fsMultiBucketAuthFsSendC 1 la hE ctxE pE tE ssvE hdrE mE pairE,
      fun ρ v =>
        (∀ vpOut, v.1.1 = some vpOut →
          FsSendOutOk (sIdxCapOf q qep') used ((compilePureAuxExpr Bnd hdrE).eval (evalEnvMap envMap ρ)) vpOut) ∧
        MbInv (sIdxCapOf q qep') tblCap sessCap (used + 1) v.1.2 ∧
        (∃ u' ≤ 2 * (used + 1), ctx.RInv u' v.2),
      max (2 * bFsSendOf ctx) (ctx.qB .cs + ctx.qB .tr)) := by
  let sIdxCap := sIdxCapOf q qep'; let BfsSend := bFsSendOf ctx
  let tup7T := FsSendTup7RawTy ℓ Pt; let outT := FsSendOutRawTy ℓ Pt
  have h7No : noOpExpr (.pair hE (.pair ctxE (.pair pE (.pair ssvE (.pair hdrE (.pair mE pairE)))))) = true := by
    simp [noOpExpr, hhNo, hctxNo, hpNo, hssvNo, hhdrNo, hmNo, hpairNo]
  have henv1 := isWireOnly_liftEnvFst (a := MT(tup7T)) (rStTy := RSt) henv
  have henv1l := isWireOnly_liftEnv1 (a := fsSendStT) henv1
  refine sBind (Bc := 0) (Bk := max (2 * BfsSend) (ctx.qB .cs + ctx.qB .tr))
    (Qc := fun ρ (v : (MT(tup7T)).denote × (RSt).denote) =>
      v.1.2.2.2.2.1 = (compilePureAuxExpr Bnd hdrE).eval (evalEnvMap envMap ρ) ∧
      FsSendTup7Inv (w := w) (qep' := qep') sIdxCap tblCap sessCap used v.1 ∧
      (∃ u ≤ 2 * used, ctx.RInv u v.2))
    (sRet henv hr h7No hFit fun ρ hp => ⟨rfl, (hPre ρ hp).1, (hPre ρ hp).2⟩) ?_ (Nat.zero_add _).le
  refine sCaseSum (Bl := 2 * BfsSend) (Br := ctx.qB .cs + ctx.qB .tr) henv1 rfl
    (fun _ _ _ => trivial) ?_ ?_ le_rfl
  · let ΓL := .base .ss :: tup7T :: Γ
    let P0L : Env (MCtx(ΓL)) → Prop := fun ρ₀ =>
      (envHd ρ₀).2 ≤ used ∧ Fits w (e1 ρ₀).2.2.2.2.1.1 ∧
      (e1 ρ₀).2.2.2.2.2.1.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧
      optBytesLen (e1 ρ₀).2.2.2.2.2.1.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17 ∧
      MbInv sIdxCap tblCap sessCap used (e1 ρ₀).1
    let oE : Expr FsOps ΓL (.prod (.base .ss) (.base .ct)) :=
      Expr.op (O := FsOps) CKAOp.fsSend
        (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
    have hO : EOK(ctx, P0L, oE, fun ρ₀ res => res.1.2 = (envHd ρ₀).2 + 1 ∧
        res.2.1 = (envHd ρ₀).2 + 1 ∧ res.2.2.1.1.length ≤ (18 * ℓ + 2 ^ 14) / 9, BfsSend) :=
      (liftReE_pureAux_op (Ans := ctx.Ans) (Wd := ctx.Wd) (Γ := ΓL) Bnd CKAOp.fsSend (P := P0L)
        (Qa := fun ρ₀ x => x.1.2 = (envHd ρ₀).2 ∧ x.2.2.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧
          optBytesLen x.2.2.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17)
        (Pop := fun ρm => let (ss, _, pub, _) := envHd ρm; Fits w (ss.2 + 1) ∧
          pub.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen pub.2.2.2 ≤ 4 * ℓ + 2 ^ 17)
        (Qop := fun ρm res => res.1.2 = (envHd ρm).1.2 + 1 ∧ res.2.1 = (envHd ρm).1.2 + 1 ∧
          res.2.2.1.1.length ≤ (18 * ℓ + 2 ^ 14) / 9)
        (sNoOp (M := Bnd) (.pair .v0 (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
          rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨rfl, hp₀.2.2.1, hp₀.2.2.2.1⟩))
        (fun _ _ hp₀ hx => ⟨fits_mono (by rw [hx.1]; exact Nat.succ_le_succ hp₀.1) hU1Fit, hx.2⟩)
        (fsSendExpr_of_primQueryBnd ctx.hWin ctx.hℓ ctx.qb ctx.pa)).conseq
        (fun _ h => h) (fun _ _ _ ⟨_, hx, hr⟩ => ⟨hx.1 ▸ hr.1, hx.1 ▸ hr.2.1, hr.2.2⟩) (Nat.zero_add _).le
    have hLeafL : EOK(ctx, P0L, (.pair (.some (.pair (.inl (.fst oE)) (.snd oE))) (.fst .v1) : Expr FsOps ΓL outT),
        fun ρ₀ res => (∀ vpOut, res.1 = some vpOut → FsSendOutOk sIdxCap used (e1 ρ₀).2.2.2.2.1 vpOut) ∧
          MbInv sIdxCap tblCap sessCap (used + 1) res.2, 2 * BfsSend) :=
      (liftReE_pair (liftReE_some (liftReE_pair (liftReE_inl (liftReE_fst hO)) (liftReE_snd hO)))
        (sNoOp (M := Bnd) (A := ctx.Ans) (Wd := ctx.Wd) (Γ := ΓL) (.fst .v1) rfl (P := P0L)
          (Q := fun _ h => MbInv sIdxCap tblCap sessCap (used + 1) h) (fun _ _ _ => trivial)
          (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp₀.2.2.2.2.mono le_rfl le_rfl (Nat.le_succ _)))).conseq
        (fun _ h => h)
        (fun ρ₀ _ hp₀ ⟨⟨_, ⟨⟨_, ⟨_, ho1, hEq1⟩, hInlEq⟩, ⟨_, ho2, hEq2⟩⟩, hSomeEq⟩, hh⟩ => by
          refine ⟨fun vpOut hv => ?_, hh⟩; rw [hSomeEq] at hv; injection hv with hv
          obtain ⟨hvp1, hvp2⟩ := Prod.mk.inj hv
          have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) ctx.hWin.2
          have hctB := encode_ct_bounds_of_local (ct := vpOut.2) ctx.hPt
            (lt_of_lt_of_le hp₀.2.1 hpow)
            (by rw [← hvp2, hEq2, ho2.2.1]
                exact lt_of_le_of_lt (Nat.succ_le_succ hp₀.1) (lt_of_lt_of_le hU1Fit hpow))
            (by rw [← hvp2, hEq2]; exact ho2.2.2)
          exact ⟨(fun _ h => by
              rw [← hvp1, hInlEq] at h; cases h; rw [hEq1, ho1.1]; exact Nat.succ_le_succ hp₀.1),
            (fun _ h => by rw [← hvp1, hInlEq] at h; cases h), hctB.1, hctB.2⟩) (by omega)
    exact SubstSrcOK.ret_src henv1l rfl hLeafL
      (fun ρL ⟨⟨_, _, hinv, _⟩, hss⟩ => by
        rcases ρL with _ | ⟨ss, _ | ⟨⟨_, _⟩, _⟩⟩
        exact ⟨hinv.ss_le ss hss, hinv.hdr_fit, hinv.pq_le, hinv.ad_le, hinv.mbInv⟩)
      (fun ρL _ ⟨⟨_, hHdr, _, ⟨u, hu, hrInv⟩⟩, _⟩ ⟨hOpt, hh⟩ => by
        rcases ρL with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩
        exact ⟨by rw [← hHdr]; exact hOpt, hh, u, hu.trans (by omega), hrInv⟩)
  · exact (sBind (Bc := ctx.qB .cs) (Bk := ctx.qB .tr)
      (Qb := fun (ρR : Env (.nat :: .prod (MT(tup7T)) RSt :: Δ))
        (v : (MT(outT)).denote × (RSt).denote) =>
        (∀ vpOut, v.1.1 = some vpOut → FsSendOutOk sIdxCap used (e1 ρR).1.2.2.2.2.1 vpOut) ∧
        MbInv sIdxCap tblCap sessCap (used + 1) v.1.2 ∧
        (∃ u' ≤ 2 * (used + 1), ctx.RInv u' v.2))
      (fsMultiBucketAuthFsSendC_okStep ctx huLt envMap henv)
      ((fsMultiBucketAuthFsSendC_afterOk ctx huLt hU1Fit envMap henv).conseq
        (fun _ hpR1 => ⟨⟨hpR1.1.1, hpR1.1.2.1⟩, hpR1.2.1, hpR1.2.2⟩) (fun _ _ _ h => h) le_rfl)
      le_rfl).conseq
      (fun ρR ⟨⟨_, _, hinv, hR⟩, hsIdxEq⟩ => by
        rcases ρR with _ | ⟨sIdx', _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hinv, hinv.sIdx_le sIdx' hsIdxEq, hR⟩)
      (fun ρR _ ⟨⟨_, hHdr, _⟩, _⟩ ⟨hOpt, hMb, hR⟩ => by
        rcases ρR with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨by rw [← hHdr]; exact hOpt, hMb, hR⟩) le_rfl

private theorem vSendStep1C_tr_ok (ctx : TCtx) {used : ℕ} (huLe : used + 1 ≤ q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    let tup7V := FsSendVpTup7RawTy ℓ Pt
    let env1 := liftEnvFst (a := MT(tup7V)) (rStTy := RSt) envMap
    SOK(ctx, tup7V :: Γ, env1, .snd (.var .zero),
      fun ρ1 => MbInv (sIdxCapOf q qep') (used + 1) (used + 1) used (envHd ρ1).1.1 ∧
        VpReachOK (sIdxCapOf q qep') used (envHd ρ1).1.2.2.2.1,
      vSendStep1C (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la)
        (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0))))
        (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))),
      fun ρ1 vs1 =>
        (∀ s1v, vs1.1.1 = some s1v → VpReachOK (sIdxCapOf q qep') (used + 1) s1v ∧
          (∀ ss, s1v.2.2.1 = some (.inl ss) → ss.2 ≤ used)) ∧
        MbInv (sIdxCapOf q qep') (used + 2) (used + 2) used vs1.1.2 ∧ vs1.2 = (envHd ρ1).2,
      bStartOf ctx) := by
  intro tup7V env1
  let sIdxCap := sIdxCapOf q qep'
  have hU1Fit : Fits w (used + 1) := fits_mono (huLe.trans (Nat.le_succ q)) ctx.wf.fitL
  have hU2Fit : Fits w (used + 2) := fits_mono (by omega : used + 2 ≤ q + 2) ctx.wf.fitL1
  have henv1 : ∀ ⦃u⦄ v, isWireOnly (env1 (u := u) v) = true := isWireOnly_liftEnvFst henv
  let Γ1 := tup7V :: Γ
  let tup5T : Ty (FsSig ℓ Pt) := .prod HsT (.prod GsT (.prod .bool (.prod VpT (.opt (.base .ccoins)))))
  let Γ5 := tup5T :: Γ1; let env5 := liftEnvFst (a := MT(tup5T)) (rStTy := RSt) env1
  have henvS5 := isWireOnly_liftEnvFst (a := MT(tup5T)) (rStTy := RSt) henv1
  let startOutT : Ty (FsSig ℓ Pt) :=
    .prod (.opt (.prod (.base .γ) (.prod (.base .t) (.prod (.base .sig) (.sum (.base .ss) .nat))))) HsT
  have henvStart := isWireOnly_liftEnvFst (a := MT(startOutT)) (rStTy := RSt) henvS5
  have henvStartS := isWireOnly_liftEnv1
    (a := MT(.prod (.base .γ) (.prod (.base .t) (.prod (.base .sig) (.sum (.base .ss) .nat))))) henvStart
  refine sBind (Bc := 0) (Bk := bStartOf ctx)
    (Qc := fun (ρ1 : Env (.prod (MT(tup7V)) RSt :: Δ)) (v5 : (MT(tup5T)).denote × (RSt).denote) =>
      MbInv sIdxCap (used + 1) (used + 1) used v5.1.1 ∧
      VpReachOK sIdxCap used v5.1.2.2.2.1 ∧ v5.2 = (envHd ρ1).2)
    (sRet henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩) fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨_, _⟩; dsimp only [env1]; unroll_env; cpa_eval; exact ⟨hp1.1, hp1.2, rfl⟩)
    ?_ (Nat.zero_add _).le
  refine sIte (Bc := bStartOf ctx) (Bd := 0) henvS5 rfl
    (fun ρ5 hp5 _ => by
      rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩; unroll_env
      exact exprFitsW_sendsInE ctx.wf.fit2 trivial
        ⟨trivial, ctx.wf.fit1, fits_mono (Nat.succ_le_succ hp5.2.2.1.1) hU1Fit⟩)
    ?_
    (sRet henvS5 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ5 ⟨⟨_, hp5⟩, _⟩ => by
      rcases ρ5 with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; dsimp only [env5]; unroll_env; cpa_eval
      exact ⟨(fun _ h => by cases h; exact ⟨hp5.2.1.mono (Nat.le_succ _), hp5.2.1.2.1⟩),
        hp5.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp5.2.2⟩) (Nat.max_zero _).le
  have hCallStart := fsMultiBucketAuthStartSendC_ok ctx
    (tblCap := used + 1) (sessCap := used + 1) (bkCap := used) hU2Fit
    (Γ := Γ5) env5 (.snd (.var .zero)) henvS5 rfl
    (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.add (vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))
    (vpΓ (.fst (.snd (.snd (.snd .v0))))) (vpRoot (.fst (.snd (.snd (.snd .v0)))))
    (.snd (.snd (.snd (.snd .v0)))) rfl rfl rfl rfl rfl rfl
    (P := fun ρ5 => MbInv sIdxCap (used + 1) (used + 1) used (envHd ρ5).1.1 ∧
      VpReachOK sIdxCap used (envHd ρ5).1.2.2.2.1 ∧ (envHd ρ5).2 = (e1 ρ5).2)
    (fun ρ5 hp5 _ => by
      rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩; dsimp only [env5]; unroll_env
      exact ⟨trivial, trivial, ⟨trivial, ctx.wf.fit1, fits_mono (Nat.succ_le_succ hp5.2.1.1) hU1Fit⟩,
        trivial, trivial, trivial⟩)
    (fun ρ5 hp5 => by
      rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩; dsimp only [env5]; unroll_env; cpa_eval; exact hp5.1)
  refine sBind (Bc := bStartOf ctx) (Bk := 0)
    (Qc := fun (ρ5 : Env (.prod (MT(tup5T)) RSt :: .prod (MT(tup7V)) RSt :: Δ))
        (v : (MT(startOutT)).denote × (RSt).denote) =>
      (∀ v1, v.1.1 = some v1 → (∀ ss, v1.2.2.2 = .inl ss → ss.2 = 0) ∧
        (∀ sIdx', v1.2.2.2 = .inr sIdx' → sIdx' ≤ sIdxCap)) ∧
      MbInv sIdxCap (used + 2) (used + 2) used v.1.2 ∧ v.2 = (envHd ρ5).2)
    (hCallStart.conseq (fun _ h => h.1.2) (fun ρ5 _ _ ⟨h1, h2, h3⟩ => by
      rcases ρ5 with _ | ⟨_, _⟩; simp only [Expr.eval, env_cons_get_zero] at h3; exact ⟨h1, h2, h3⟩)
      le_rfl) ?_ (Nat.add_zero _).le
  exact sCaseOpt (Bn := 0) (Bs := 0) henvStart rfl (fun _ _ _ => trivial)
    (sRet henvStart rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      fun ρS ⟨⟨⟨⟨_, hp5⟩, _⟩, _, hMb2, hrEq⟩, _⟩ => by
        rcases ρS with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; dsimp only [env5]; unroll_env; cpa_eval
        exact ⟨(fun _ h => nomatch h), hMb2, hrEq.trans hp5.2.2⟩)
    (sRet henvStartS rfl rfl
      (fun ρSS ⟨⟨⟨⟨_, hp5⟩, _⟩, _⟩, _⟩ _ => by
        rcases ρSS with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; unroll_env
        exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial,
          ⟨trivial, ctx.wf.fit1, fits_mono (Nat.succ_le_succ hp5.2.1.1) hU1Fit⟩⟩, trivial⟩)
      (fun ρSS ⟨⟨⟨⟨_, hp5⟩, _⟩, hOpt, hMb2, hrEq⟩, hSomeEq⟩ => by
        rcases ρSS with _ | ⟨⟨γ', T', σ', ssv⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩⟩⟩
        dsimp only [envTl_cons, envHd_cons] at hSomeEq; unroll_env_at hSomeEq; cpa_eval_at hSomeEq
        have hs := hOpt _ hSomeEq; have hVp' := vpReachOK_step1 hp5.2.1 γ' T' σ' ssv hs
        dsimp only [env5, exprWk1, Expr.renameM]; unroll_env
        rw [eval_pair_aux _, eval_some_aux _]; dsimp only [vpMk, vpId, vpVR, vpTcurNat]; cpa_eval
        exact ⟨(fun _ h => by
          cases h; exact ⟨hVp', fun ss hs' => by cases hs'; rw [hs.1 ss rfl]; exact Nat.zero_le _⟩),
          hMb2, hrEq.trans hp5.2.2⟩)) le_rfl

private theorem vSendC_tr_ok (ctx : TCtx) {used : ℕ} (huLe : used + 1 ≤ q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u) (rExpr : Expr FOps Δ RSt)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hr : isWireOnly rExpr = true)
    (hE : Expr FsOps Γ HsT) (ctxE : Expr FsOps Γ GsT) (pE : Expr FsOps Γ .bool)
    (sE : Expr FsOps Γ VpT) (mE : Expr FsOps Γ (.base .msg))
    (rE : Expr FsOps Γ (.opt (.base .ccoins)))
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hpNo : noOpExpr pE = true)
    (hsNo : noOpExpr sE = true) (hmNo : noOpExpr mE = true) (hrENo : noOpExpr rE = true)
    {P : Env Δ → Prop}
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr Bnd (.pair hE (.pair ctxE (.pair pE (.pair sE
        (.pair mE (.pair (Expr.none (S := FsSig ℓ Pt) (t := .prod (.base .msg) (.base .msg)))
          rE))))))) (evalEnvMap envMap ρ))
    (hPre : ∀ ρ, P ρ →
      let ρ₀ := evalEnvMap envMap ρ; let sIdxCap := sIdxCapOf q qep'
      let h0 := (compilePureAuxExpr Bnd hE).eval ρ₀
      let ctx0 := (compilePureAuxExpr Bnd ctxE).eval ρ₀
      let s0 := (compilePureAuxExpr Bnd sE).eval ρ₀
      let m0 := (compilePureAuxExpr Bnd mE).eval ρ₀
      MbInv sIdxCap (used + 1) (used + 1) used h0 ∧
      (∀ x, ctx0.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧ VpReachOK sIdxCap used s0 ∧
      m0.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen m0.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17 ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m0.1, m0.2)).length ≤ sessSendMaxF8 ℓ ∧
      Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) m0.1 ∧
      Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) m0.2 ∧
      (∃ u ≤ 2 * used, ctx.RInv u (rExpr.eval ρ))) :
    SOK(ctx, Γ, envMap, rExpr, P,
      vSendC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) hE ctxE pE sE mE .none rE,
      fun _ v => (∀ res, v.1.1 = some res → CtOutOk (sIdxCapOf q qep') used res) ∧
        MbInv (sIdxCapOf q qep') (used + 2) (used + 2) (used + 1) v.1.2 ∧
        (∃ u' ≤ 2 * (used + 1), ctx.RInv u' v.2),
      bStartOf ctx + max 65000 (max (2 * bFsSendOf ctx) (ctx.qB .cs + ctx.qB .tr))) := by
  let sIdxCap := sIdxCapOf q qep'; let Bstart := bStartOf ctx; let BfsSend := bFsSendOf ctx
  have hpow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) ctx.hWin.2
  have hU1Fit : Fits w (used + 1) := fits_mono (huLe.trans (Nat.le_succ q)) ctx.wf.fitL
  let tup7V := FsSendVpTup7RawTy ℓ Pt; let outVT := TrVSendOutT ℓ Pt
  let step1OutT : Ty (FsSig ℓ Pt) := .prod (.opt VpT) HsT; let fsSendOutT := FsSendOutRawTy ℓ Pt
  have h7No : noOpExpr (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE
      (.pair (Expr.none (S := FsSig ℓ Pt) (t := .prod (.base .msg) (.base .msg))) rE)))))) = true := by
    simp [noOpExpr, hhNo, hctxNo, hpNo, hsNo, hmNo, hrENo]
  let env1 := liftEnvFst (a := MT(tup7V)) (rStTy := RSt) envMap
  let env2 := liftEnvFst (a := MT(step1OutT)) (rStTy := RSt) env1
  let env2s := liftEnv1 (a := MT(VpT)) env2
  let env2SV := liftEnv1 (a := MT(.sum (.base .ss) .nat)) env2s
  let envFsOut := liftEnvFst (a := MT(fsSendOutT)) (rStTy := RSt) env2SV
  have henv1 := isWireOnly_liftEnvFst (a := MT(tup7V)) (rStTy := RSt) henv
  have henv2 := isWireOnly_liftEnvFst (a := MT(step1OutT)) (rStTy := RSt) henv1
  have henv2s := isWireOnly_liftEnv1 (a := MT(VpT)) henv2
  have henv2sv := isWireOnly_liftEnv1 (a := MT(.sum (.base .ss) .nat)) henv2s
  have henvFsOut := isWireOnly_liftEnvFst (a := MT(fsSendOutT)) (rStTy := RSt) henv2sv
  have henvFsOutS := isWireOnly_liftEnv1 (a := MT(.prod (.sum (.base .ss) .nat) (.base .ct))) henvFsOut
  let P1 : Env [.prod (MT(tup7V)) RSt] → Prop := fun ρ1 =>
    let t7 := (envHd ρ1).1
    MbInv sIdxCap (used + 1) (used + 1) used t7.1 ∧
    (∀ x, t7.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧ VpReachOK sIdxCap used t7.2.2.2.1 ∧
    t7.2.2.2.2.1.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen t7.2.2.2.2.1.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17 ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) t7.2.2.2.2.1.1, t7.2.2.2.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
    Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) t7.2.2.2.2.1.1 ∧
    Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) t7.2.2.2.2.1.2 ∧
    t7.2.2.2.2.2.1 = none ∧ (∃ u ≤ 2 * used, ctx.RInv u (envHd ρ1).2)
  refine sBind (Bc := 0) (Bk := Bstart + max 65000 (max (2 * BfsSend) (ctx.qB .cs + ctx.qB .tr)))
    (Qc := fun _ v => P1 (.cons v .nil))
    (sRet henv hr h7No hFit fun ρ hp => by
      have hp0 := hPre ρ hp
      exact ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2.1, hp0.2.2.2.2.2.1,
        hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2.1, rfl, hp0.2.2.2.2.2.2.2.2⟩) ?_ (Nat.zero_add _).le
  refine sBind (Bc := Bstart) (Bk := max 65000 (max (2 * BfsSend) (ctx.qB .cs + ctx.qB .tr)))
    (Qc := fun (ρ1 : Env (.prod (MT(tup7V)) RSt :: Δ)) (vs1 : (MT(step1OutT)).denote × (RSt).denote) =>
      (∀ s1v, vs1.1.1 = some s1v → VpReachOK sIdxCap (used + 1) s1v ∧
        (∀ ss, s1v.2.2.1 = some (.inl ss) → ss.2 ≤ used)) ∧
      MbInv sIdxCap (used + 2) (used + 2) used vs1.1.2 ∧ vs1.2 = (envHd ρ1).2)
    ((vSendStep1C_tr_ok ctx huLe envMap henv).conseq
      (fun _ h => ⟨h.2.1, h.2.2.2.1⟩) (fun _ _ _ h => h) le_rfl) ?_ le_rfl
  refine sCaseOpt (Bn := 0) (Bs := max 65000 (max (2 * BfsSend) (ctx.qB .cs + ctx.qB .tr)))
    henv2 rfl (fun _ _ _ => trivial)
    (sRet henv2 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ2 ⟨⟨⟨_, hp1⟩, _, hMb2, hrEq⟩, _⟩ => by
      rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩; dsimp only [envHd_cons, envTl_cons] at hp1 hMb2 hrEq
      dsimp only [env2]; unroll_env; cpa_eval; obtain ⟨u, hu, hri⟩ := hp1.2.2.2.2.2.2.2.2.2
      exact ⟨(fun _ h => nomatch h), hMb2.mono le_rfl le_rfl (Nat.le_succ _), u, hu.trans (by omega), hrEq ▸ hri⟩)
    ?_ (Nat.zero_max _).le
  refine sCaseOpt (Bn := 65000) (Bs := max (2 * BfsSend) (ctx.qB .cs + ctx.qB .tr))
    henv2s rfl (fun _ _ _ => trivial) ?_ ?_ le_rfl
  · let Γ2S := VpT :: step1OutT :: tup7V :: Γ
    let P0D : Env (MCtx(Γ2S)) → Prop := fun ρ₀ =>
      VpReachOK sIdxCap (used + 1) (envHd ρ₀) ∧ MbInv sIdxCap (used + 2) (used + 2) used (e1 ρ₀).2
    have hDefOp := trOp ctx (o := CKAOp.defaultE) (P := P0D) (Qop := fun e => e.1 = 0 ∧ e.2.1.1 = [])
      .unit rfl (fun _ _ _ => trivial) (defaultEExpr_ok (A := ctx.Ans) ctx.hWin.1 ctx.qb _)
    have hLeafD : EOK(ctx, P0D, (.pair (.some (.pair .v0 (.pair (.pair (vpTcurNat .v0) (vpTcur .v0))
        (Expr.op (O := FsOps) CKAOp.defaultE .unit)))) (.snd .v1) : Expr FsOps Γ2S outVT),
        fun _ out => (∀ res, out.1 = some res → CtOutOk sIdxCap used res) ∧
          MbInv sIdxCap (used + 2) (used + 2) (used + 1) out.2, 65000) :=
      (liftReE_pair (liftReE_some (liftReE_pair
        (sNoOp (M := Bnd) (A := ctx.Ans) (Wd := ctx.Wd) (Γ := Γ2S) .v0 rfl (P := P0D)
          (Q := fun ρ₀ s1v => s1v = envHd ρ₀) (fun _ _ _ => trivial) (fun ρ₀ _ _ => by rcases ρ₀ with _ | ⟨_, _⟩; rfl))
        (liftReE_pair (sNoOp (M := Bnd) (A := ctx.Ans) (Wd := ctx.Wd) (Γ := Γ2S)
            (t := .prod .nat (.opt (.base .t))) (.pair (vpTcurNat .v0) (vpTcur .v0)) rfl (P := P0D)
            (Q := fun ρ₀ hdr => hdr.1 = (envHd ρ₀).2.2.2.2.2.2) (fun _ _ _ => ⟨trivial, trivial⟩)
            (fun ρ₀ _ _ => by rcases ρ₀ with _ | ⟨_, _⟩; rfl)) hDefOp)))
        (sNoOp (M := Bnd) (A := ctx.Ans) (Wd := ctx.Wd) (Γ := Γ2S) (.snd .v1) rfl (P := P0D)
          (Q := fun _ h => MbInv sIdxCap (used + 2) (used + 2) (used + 1) h) (fun _ _ _ => trivial)
          (fun ρ₀ hp₀ _ => by rcases ρ₀ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp₀.2.mono le_rfl le_rfl (Nat.le_succ _)))).conseq
        (fun _ h => h)
        (fun _ _ hp₀ ⟨⟨_, ⟨hs1Eq, hhdrEq, hdef⟩, hSomeEq⟩, hh⟩ => by
          refine ⟨fun res hres => ?_, hh⟩; rw [hSomeEq] at hres; injection hres with hres
          have h1 := congrArg Prod.fst hres; have h21 := congrArg (fun x => x.2.1) hres
          have h22 := congrArg (fun x => x.2.2) hres
          have hctB := encode_ct_bounds_of_local (hdr := res.2.1) (ct := res.2.2) ctx.hPt
            (by rw [← h21, hhdrEq]; exact lt_of_le_of_lt hp₀.1.1 (lt_of_lt_of_le hU1Fit hpow192))
            (by rw [← h22, hdef.1]; norm_num) (by rw [← h22, hdef.2]; simp)
          exact ⟨h1 ▸ hs1Eq ▸ hp₀.1, hctB.1, hctB.2⟩) (by omega)
    exact SubstSrcOK.ret_src henv2s rfl hLeafD
      (fun ρS ⟨⟨⟨⟨_, hp1⟩, hs1Opt, hMb2, _⟩, hs1Eq⟩, _⟩ => by
        rcases ρS with _ | ⟨s1v, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩
        dsimp only [envHd_cons, envTl_cons] at hs1Opt hMb2 hs1Eq; unroll_env_at hs1Eq; cpa_eval_at hs1Eq
        exact ⟨(hs1Opt s1v hs1Eq).1, hMb2⟩)
      (fun ρS _ ⟨⟨⟨⟨_, hp1⟩, _, _, hrEq⟩, _⟩, _⟩ ⟨hOpt, hh⟩ => by
        rcases ρS with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩
        dsimp only [envHd_cons, envTl_cons] at hp1 hrEq; obtain ⟨u, hu, hri⟩ := hp1.2.2.2.2.2.2.2.2.2
        exact ⟨hOpt, hh, u, hu.trans (by omega), hrEq ▸ hri⟩)
  · let Γ2SV := .sum (.base .ss) .nat :: VpT :: step1OutT :: tup7V :: Γ
    have hCallFsSend := fsMultiBucketAuthFsSendC_none_ok ctx
      (tblCap := used + 2) (sessCap := used + 2) (used := used) (by omega) hU1Fit
      (Γ := Γ2SV) env2SV (exprWk1 (exprWk1 (.snd (.var .zero)))) henv2sv rfl
      (.snd .v2) (.fst (.snd .v3)) (.fst (.snd (.snd .v3))) (vpTcurNat .v1) .v0
      (.pair (vpTcurNat .v1) (vpTcur .v1))
      (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))
      rfl rfl rfl rfl rfl rfl rfl
      (P := fun ρSV => P1 (.cons (e3 ρSV) .nil) ∧ VpReachOK sIdxCap (used + 1) (e1 ρSV) ∧
        (∀ ss, (e1 ρSV).2.2.1 = some (.inl ss) → ss.2 ≤ used) ∧ (e1 ρSV).2.2.1 = some (envHd ρSV) ∧
        MbInv sIdxCap (used + 2) (used + 2) used (e2 ρSV).1.2 ∧ (e2 ρSV).2 = (e3 ρSV).2)
      (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial⟩)
      (fun ρSV ⟨hp1, hs1v, hssU, hvEq, hMb2, hrEq⟩ => by
        rcases ρSV with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
        dsimp only [e1, e2, e3, envHd_cons, envTl_cons] at hs1v hssU hvEq hMb2 hrEq hp1
        dsimp only [env2SV, env2s, env2, env1, exprWk1, Expr.renameM]; unroll_env
        dsimp only [vpTcurNat, vpTcur]; cpa_eval
        exact ⟨⟨hp1.2.2.2.2.2.2.2.2.1, hMb2, hp1.2.1, fun ss hs => hssU ss (hs ▸ hvEq),
          fun sIdx' hs => hs1v.2.2.1 sIdx' (hs ▸ hvEq), fits_mono hs1v.1 hU1Fit, hp1.2.2.2.1,
          hp1.2.2.2.2.1, hp1.2.2.2.2.2.1, hp1.2.2.2.2.2.2.1, hp1.2.2.2.2.2.2.2.1⟩,
          hrEq ▸ hp1.2.2.2.2.2.2.2.2.2⟩)
    refine sBind (Bc := max (2 * BfsSend) (ctx.qB .cs + ctx.qB .tr)) (Bk := 0)
      (Qc := fun ρSV (v : (MT(fsSendOutT)).denote × (RSt).denote) =>
        let hdr0 := (compilePureAuxExpr Bnd (.pair (vpTcurNat .v1) (vpTcur .v1) :
          Expr FsOps Γ2SV (.prod .nat (.opt (.base .t))))).eval (evalEnvMap env2SV ρSV)
        (∀ vpOut, v.1.1 = some vpOut → FsSendOutOk sIdxCap used hdr0 vpOut) ∧
        MbInv sIdxCap (used + 2) (used + 2) (used + 1) v.1.2 ∧
        (∃ u' ≤ 2 * (used + 1), ctx.RInv u' v.2))
      (hCallFsSend.conseq (fun ρSV ⟨⟨⟨⟨_, hp1⟩, hs1Opt, hMb2, hrEq⟩, hs1Eq⟩, hvEq⟩ => by
        rcases ρSV with _ | ⟨_, _ | ⟨s1v, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
        dsimp only [e1, e2, e3, envHd_cons, envTl_cons] at hp1 hs1Opt hMb2 hrEq hs1Eq hvEq ⊢
        unroll_env_at hs1Eq; unroll_env_at hvEq; dsimp only [vpVS] at hs1Eq hvEq
        cpa_eval_at hs1Eq; cpa_eval_at hvEq
        have hs1 := hs1Opt s1v hs1Eq; exact ⟨hp1, hs1.1, hs1.2, hvEq, hMb2, hrEq⟩)
        (fun _ _ _ h => h) le_rfl) ?_ (Nat.add_zero _).le
    exact sCaseOpt (Bn := 0) (Bs := 0) henvFsOut rfl (fun _ _ _ => trivial)
      (sRet henvFsOut rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρFO ⟨⟨_, _, hMb3, hR3⟩, _⟩ => by
        rcases ρFO with _ | ⟨⟨_, _⟩, _⟩; dsimp only [envFsOut]; unroll_env; cpa_eval
        exact ⟨(fun _ h => nomatch h), hMb3, hR3⟩)
      (sRet henvFsOutS rfl rfl
        (fun _ _ _ => ⟨⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial,
          trivial⟩, ⟨trivial, trivial⟩, trivial⟩, trivial⟩)
        (fun ρFOS hpFOS => by
          rcases ρFOS with _ | ⟨⟨v', ct⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨s1v, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hs1Opt, _, _⟩, hs1Eq⟩, _⟩, hOpt, hMb3, hR3⟩, hSomeEq⟩ := hpFOS
          dsimp only [envTl_cons, envHd_cons] at hs1Opt hs1Eq hOpt hMb3 hR3 hSomeEq
          dsimp only [envFsOut, env2SV, env2s, env2, exprWk1, Expr.renameM] at hs1Eq hOpt hSomeEq ⊢
          unroll_env_at hs1Eq; unroll_env_at hSomeEq; unroll_env_at hOpt
          dsimp only [vpTcurNat, vpTcur] at hs1Eq hOpt hSomeEq
          cpa_eval_at hs1Eq; cpa_eval_at hOpt; cpa_eval_at hSomeEq
          have hvct := hOpt (v', ct) hSomeEq
          have hVpSet := vpReachOK_setVS (hs1Opt s1v hs1Eq).1 v' ⟨hvct.1, hvct.2.1⟩
          unroll_env; rw [eval_pair_aux _, eval_some_aux _, eval_pair_aux _, eval_vpSetVS _, eval_pair_aux _]
          dsimp only [vpTcur, vpTcurNat]; cpa_eval
          exact ⟨(fun _ h => by cases h; exact ⟨hVpSet, hvct.2.2.1, hvct.2.2.2⟩), hMb3, hR3⟩)) le_rfl

private theorem redFSAuth_tr_record_ok (ctx : TCtx) {k : ℕ} (hk : k < q) (p : Party)
    (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (rOpt : Option (BitVec 256))
    (hQin : fig8QinOf Pt ℓ w n (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) :
    let xTr := (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt))
    SOK(ctx, TrΓVS ℓ Pt, TrEnvVS, .snd (.var .zero), TrPVS ctx.RInv k xTr,
      .caseOpt (.fst .v0)
        (.ret (.pair (.inl (.inl (.inl (.inl .none))))
          (.pair (esMk (esG (.fst .v7)) (.snd .v0) (.bool true)) (.fst (.snd .v7)))))
        (.ret (TrRecordSomeExpr q)),
      fun _ v => TrQrawArm (w := w) (n := n) (q := q) (qep' := qep') k
        (.inl (.inl (.inl (.inl (p, (pub, m), rOpt))))) v, 0) := by
  intro xTr
  have huEq : q - k = q - (k + 1) + 1 := by omega
  have hU1Fit : Fits w (q - (k + 1) + 1) := fits_mono (by omega : q - (k + 1) + 1 ≤ q + 1) ctx.wf.fitL
  have hUnp := fig8Qin_tr_unpack ctx.wf.fitCapK p pub m rOpt hQin
  have henvArm : ∀ ⦃u⦄ (v : Var (MCtx(TrΓArm ℓ Pt)) u), isWireOnly (TrEnvArm (u := u) v) = true :=
    isWireOnly_TrEnvArm
  have henvVS := isWireOnly_liftEnvFst (a := MT(TrVSendOutT ℓ Pt)) (rStTy := RSt)
    (isWireOnly_liftEnv1 (a := MT(GsT))
      (isWireOnly_liftEnvFst (a := MT(TrQ0RawT ℓ Pt)) (rStTy := RSt) henvArm))
  refine sCaseOpt (Bn := 0) (Bs := 0) henvVS rfl (fun _ _ _ => trivial) ?_ ?_
  · exact sRet henvVS rfl rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩)
      fun ρVS hpVS => by
        rcases ρVS with _ | ⟨⟨vs0, rV⟩, _ | ⟨s1v, _ | ⟨⟨x0, rT⟩, _ | ⟨x5, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩⟩⟩⟩⟩
        obtain ⟨⟨⟨⟨hReach, _, _⟩, _, _⟩, _, hMb3, ⟨u', hu', hri'⟩⟩, _⟩ := hpVS
        unroll_env; dsimp only [esMk, esG]; cpa_eval
        exact ⟨(hReach.mono_le (Nat.le_succ k)).toInv.1, huEq ▸ hMb3,
          ⟨u', huEq ▸ hu', ctx.hRInv_to u' (hu'.trans (by omega)) rV hri'⟩, fun _ h => nomatch h⟩
  · exact sRet (isWireOnly_liftEnv1 (a := MT(TrVSendSomeT ℓ Pt)) henvVS) rfl rfl
      (fun ρVSS hpVSS _ => by
        rcases ρVSS with _ | ⟨⟨st', ct⟩, _ | ⟨⟨vs0, rV⟩, _ | ⟨s1v, _ | ⟨⟨x0, rT⟩, _ | ⟨x5, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩
        obtain ⟨⟨⟨⟨_, _, _⟩, hs1Inv, _⟩, _, _, _⟩, _⟩ := hpVSS
        dsimp only [envTl_cons, envHd_cons] at hs1Inv
        unroll_env
        have hIdxP : (if x0.1 then s1v.2.2.2.2.1.2 else s1v.2.2.2.2.1.1) ≤ q - (k + 1) := by
          cases x0.1; exact hs1Inv.idx_le.1; exact hs1Inv.idx_le.2
        exact ⟨trivial, ⟨cRecordE_fsAuth_fits (q := q) (Γ := TrΓVSS ℓ Pt)
          (opM := (Bnd).opMacro) (smpM := (Bnd).sampMacro) (qryM := (Bnd).queryMacro)
          ctx.wf.fitQep2 hU1Fit .v2 (.fst .v3) (.fst .v0)
          (.pair (.pair (.fst .v3) (.pair (pGet (cGsEpoch .v2) (.fst .v3))
            (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1)))) (.pair (.fst (.snd .v3)) (.snd .v0)))
          (.cons (st', ct) (.cons vs0 (.cons s1v (.cons x0 (.cons x5 (.cons x4 (.cons x3 (.cons x2
            (.cons (es0, win0, q0) (evalEnvMap TrTop3 tail))))))))))
          trivial trivial trivial ⟨⟨trivial, exprFitsW_pGet trivial trivial,
            ⟨exprFitsW_pGet trivial trivial, ctx.wf.fit1, fits_mono (Nat.succ_le_succ hIdxP) hU1Fit⟩⟩,
            trivial, trivial⟩ hs1Inv, trivial, trivial⟩, trivial⟩)
      (fun ρVSS hpVSS => by
        rcases ρVSS with _ | ⟨⟨st', ct⟩, _ | ⟨⟨vs0, rV⟩, _ | ⟨s1v, _ | ⟨⟨x0, rT⟩, _ | ⟨x5, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩
        obtain ⟨⟨⟨⟨_, hxEq, _⟩, hs1Inv, hepLe⟩, hOpt, hMb3, ⟨u', hu', hri'⟩⟩, hSomeEq⟩ := hpVSS
        dsimp only [envTl_cons, envHd_cons] at hxEq hepLe hSomeEq hs1Inv hOpt hMb3 hri'
        unroll_env_at hSomeEq; cpa_eval_at hSomeEq
        obtain ⟨hst', hct25, hct26⟩ := hOpt (st', ct) hSomeEq
        dsimp only [exprWk1, Expr.renameM]; unroll_env
        have hIdxP : (if x0.1 then s1v.2.2.2.2.1.2 else s1v.2.2.2.2.1.1) ≤ q - (k + 1) := by
          cases x0.1; exact hs1Inv.idx_le.1; exact hs1Inv.idx_le.2
        have hmEq : x0.2.1 = (lpubV (ℓ := ℓ) (Pt := Pt) pub, m) := congrArg (Prod.fst ∘ Prod.snd) hxEq
        have hGs' := cRecordE_fsAuth_inv (q := q) (Γ := TrΓVSS ℓ Pt)
          (opM := (Bnd).opMacro) (smpM := (Bnd).sampMacro) (qryM := (Bnd).queryMacro)
          .v2 (.fst .v3) (.fst .v0)
          (.pair (.pair (.fst .v3) (.pair (pGet (cGsEpoch .v2) (.fst .v3))
            (.add (pGet (cGsIdx .v2) (.fst .v3)) (.nat 1)))) (.pair (.fst (.snd .v3)) (.snd .v0)))
          (.cons (st', ct) (.cons vs0 (.cons s1v (.cons x0 (.cons x5 (.cons x4 (.cons x3 (.cons x2
            (.cons (es0, win0, q0) (evalEnvMap TrTop3 tail))))))))))
          hs1Inv hst' ⟨hepLe, Nat.succ_le_succ hIdxP,
            by change (BitCodec.encode (lpubOfV x0.2.1.1, x0.2.1.2)).length ≤ sessSendMaxF8 ℓ
               rw [hmEq, lpubOfV_lpubV]; exact hUnp.1, hct25⟩
        rw [eval_pair_aux _]; dsimp only [esMk, esAbort]; cpa_eval
        exact ⟨huEq ▸ hGs', huEq ▸ hMb3,
          ⟨u', huEq ▸ hu', ctx.hRInv_to u' (hu'.trans (by omega)) rV hri'⟩,
          fun _ hcOut => by cases hcOut; exact hct26⟩)

private theorem redFSAuth_tr_epInv_step
    {k : ℕ} (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (rOpt : Option (BitVec 256))
    (ρS1 : Env (MT(GsT) :: .prod (MT(TrQ0RawT ℓ Pt)) RSt :: TrΔArm))
    (hpS1 : (TrPTr0 k (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt)) (envTl ρS1) ∧
        (compilePureAuxExpr Bnd
          (orE (esAbort (.fst .v5)) (cGsWin (esG (.fst .v5))) : Expr FsOps (TrΓTr0 ℓ Pt) .bool)).eval
          (evalEnvMap TrEnvTr0 (envTl ρS1)) = false) ∧
      (compilePureAuxExpr Bnd
        (cEpMgmtE 3 qep' (esG (.fst .v5)) (.fst .v0) (isSomeE (.snd (.snd .v0))) :
          Expr FsOps (TrΓTr0 ℓ Pt) (.opt GsT))).eval
        (evalEnvMap TrEnvTr0 (envTl ρS1)) = some (envHd ρS1)) :
    TrPS1 k (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt)) ρS1 := by
  rcases ρS1 with _ | ⟨s1v, _ | ⟨⟨x0, rT⟩, _ | ⟨x5, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨⟨hP0, _⟩, hs1Eq⟩ := hpS1
  dsimp only [envTl_cons, envHd_cons] at hs1Eq; unroll_env_at hs1Eq
  have hEp := cEpMgmtE_fsAuth_inv (qep' := qep') (Γ := TrΓTr0 ℓ Pt)
    (opM := (Bnd).opMacro) (smpM := (Bnd).sampMacro) (qryM := (Bnd).queryMacro)
    (esG (.fst .v5)) (.fst .v0) (isSomeE (.snd (.snd .v0)))
    (.cons x0 (.cons x5 (.cons x4 (.cons x3 (.cons x2 (.cons (es0, win0, q0)
      (evalEnvMap TrTop3 tail))))))) hP0.1.toInv.1 hs1Eq
  exact ⟨hP0, hEp.1, hEp.2⟩

private theorem redFSAuth_tr_vSendPre_step (ctx : TCtx) {k : ℕ} (hk : k < q) (p : Party)
    (pub : LibsignalMsgPublicPart) (m : Plain ℓ) (rOpt : Option (BitVec 256))
    (hQin : fig8QinOf Pt ℓ w n (.inl (.inl (.inl (.inl (p, (pub, m), rOpt))))))
    (ρS1 : Env (MT(GsT) :: .prod (MT(TrQ0RawT ℓ Pt)) RSt :: TrΔArm))
    (hpS1 : TrPS1 k (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt)) ρS1) :
    let used := q - (k + 1); let ρ₀ := evalEnvMap TrEnvS1 ρS1
    let h0 := (compilePureAuxExpr Bnd (esH (.fst .v6) : Expr FsOps (TrΓS1 ℓ Pt) _)).eval ρ₀
    let ctx0 := (compilePureAuxExpr Bnd (.v0 : Expr FsOps (TrΓS1 ℓ Pt) _)).eval ρ₀
    let s0 := (compilePureAuxExpr Bnd (pGet (cGsSt .v0) (.fst .v1) : Expr FsOps (TrΓS1 ℓ Pt) _)).eval ρ₀
    let m0 := (compilePureAuxExpr Bnd (.fst (.snd .v1) : Expr FsOps (TrΓS1 ℓ Pt) _)).eval ρ₀
    MbInv (sIdxCapOf q qep') (used + 1) (used + 1) used h0 ∧
    (∀ x, ctx0.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧ VpReachOK (sIdxCapOf q qep') used s0 ∧
    m0.1.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen m0.1.2.2.2 ≤ 4 * ℓ + 2 ^ 17 ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m0.1, m0.2)).length ≤ sessSendMaxF8 ℓ ∧
    Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) m0.1 ∧
    Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) m0.2 ∧
    (∃ u ≤ 2 * used, ctx.RInv u ((exprWk1 (.snd (.var .zero)) : Expr FOps _ RSt).eval ρS1)) := by
  have hUnp := fig8Qin_tr_unpack ctx.wf.fitCapK p pub m rOpt hQin
  rcases ρS1 with _ | ⟨s1v, _ | ⟨⟨x0, rT⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨⟨hReach, hxEq, hrEq⟩, hs1Inv, _⟩ := hpS1
  dsimp only [envHd_cons, envTl_cons] at hxEq hrEq hs1Inv; subst hrEq
  dsimp only [exprWk1, Expr.renameM]; unroll_env
  dsimp only [esH, cGsSt, pGet]; cpa_eval
  have hInv0 := hReach.toInv; obtain ⟨u, hu, hri0⟩ := hInv0.2.2
  have hmEq : x0.2.1 = (lpubV (ℓ := ℓ) (Pt := Pt) pub, m) := congrArg (Prod.fst ∘ Prod.snd) hxEq
  rw [hmEq]
  exact ⟨hInv0.2.1, hs1Inv.tL_le, by cases x0.1; exact hs1Inv.vpA; exact hs1Inv.vpB,
    hUnp.2.1, hUnp.2.2.1, by rw [lpubOfV_lpubV]; exact hUnp.1, hUnp.2.2.2.1, hUnp.2.2.2.2,
    u, hu, ctx.hRInv_of u (hu.trans (by omega)) rT hri0⟩

private theorem redFSAuth_tr_body_ok (ctx : TCtx)
    {xS : ℕ} (hxSTr : ctx.qB .cs + ctx.qB .tr + (bStartOf ctx + 65000 + 2 * bFsSendOf ctx) ≤ xS)
    {k : ℕ} (hk : k < q) (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ)
    (rOpt : Option (BitVec 256))
    (hQin : fig8QinOf Pt ℓ w n (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) :
    let xTr := (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt))
    SOK(ctx, TrΓArm ℓ Pt, TrEnvArm, exprWk1 (exprWk1 (exprWk1 (exprWk1 (.snd (.var .zero))))),
      fun ρ5 => let ρ1 := envTl (envTl (envTl (envTl ρ5)))
        ROK(k + 1) ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), (idOf .A, idOf .B)), (envHd ρ1).2) ∧
        envHd ρ5 = xTr ∧ (e3 ρ1).1 = (idOf .A, idOf .B),
      .bind (.ret .v0)
        (.ite (orE (esAbort (.fst .v5)) (cGsWin (esG (.fst .v5))))
          (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (.pair (.fst .v5) (.fst (.snd .v5)))))
          (.caseOpt (cEpMgmtE 3 qep' (esG (.fst .v5)) (.fst .v0) (isSomeE (.snd (.snd .v0))))
            (.ret (.pair (.inl (.inl (.inl (.inl .none)))) (.pair (.fst .v5) (.fst (.snd .v5)))))
            (.bind (vSendC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la)
                (esH (.fst .v6)) .v0 (.fst .v1) (pGet (cGsSt .v0) (.fst .v1))
                (.fst (.snd .v1)) .none (.snd (.snd .v1)))
              (.caseOpt (.fst .v0)
                (.ret (.pair (.inl (.inl (.inl (.inl .none))))
                  (.pair (esMk (esG (.fst .v7)) (.snd .v0) (.bool true)) (.fst (.snd .v7)))))
                (.ret (TrRecordSomeExpr q)))))),
      fun _ v => TrQrawArm (w := w) (n := n) (q := q) (qep' := qep') k
        (.inl (.inl (.inl (.inl (p, (pub, m), rOpt))))) v, xS) := by
  intro xTr
  let used : ℕ := q - (k + 1); have huLe : used + 1 ≤ q := by dsimp only [used]; omega
  have henvArm : ∀ ⦃u⦄ (v : Var (MCtx(TrΓArm ℓ Pt)) u), isWireOnly (TrEnvArm (u := u) v) = true :=
    isWireOnly_TrEnvArm
  have henvTr0 := isWireOnly_liftEnvFst (a := MT(TrQ0RawT ℓ Pt)) (rStTy := RSt) henvArm
  have henvS1 := isWireOnly_liftEnv1 (a := MT(GsT)) henvTr0
  have hUnchInv : ∀ (st0 : (FsAuthStTy ℓ Pt).denote) (r0 : (RSt).denote),
      ROK(k + 1) ((st0, (idOf .A, idOf .B)), r0) →
      TrQrawArm (w := w) (n := n) (q := q) (qep' := qep') k
        (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))
        ((.inl (.inl (.inl (.inl none))), st0), r0) := fun st0 r0 hR0 =>
    let hM := (hR0.mono_le (Nat.le_succ k)).toInv; ⟨hM.1, hM.2.1, hM.2.2, fun _ h => nomatch h⟩
  refine sBind (Bc := 0) (Bk := xS)
    (sRet henvArm rfl rfl (fun _ _ _ => trivial)
      (Q := fun (ρ5 : Env TrΔArm) vx => let ρ1 := envTl (envTl (envTl (envTl ρ5)))
        ROK(k + 1) ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), (idOf .A, idOf .B)), (envHd ρ1).2) ∧
        vx.1 = xTr ∧ vx.2 = (envHd ρ1).2)
      (fun ρ5 hp5 => by
        rcases ρ5 with _ | ⟨x5, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩⟩⟩⟩
        dsimp only [exprWk1, Expr.renameM]; unroll_env; cpa_eval; exact ⟨hp5.1, hp5.2.1, rfl⟩))
    (SubstSrcOK.conseq (B' := xS) ?_ (fun _ h => h.2) (fun _ _ _ h => h) le_rfl) (Nat.zero_add _).le
  refine sIte (Bc := 0) (Bd := xS) henvTr0 rfl (fun _ _ _ => exprFitsW_orE trivial trivial)
    (sRet henvTr0 rfl rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) fun ρT hpT => by
      rcases ρT with _ | ⟨⟨_, rT⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩⟩⟩⟩⟩
      obtain ⟨⟨hReach, _, hrEq⟩, _⟩ := hpT; change rT = r0 at hrEq; subst hrEq
      unroll_env; cpa_eval; exact hUnchInv (es0, win0) rT hReach)
    ?_ (Nat.zero_max _).le
  refine sCaseOpt (Bn := 0) (Bs := xS) henvTr0 rfl ?_ ?_ ?_ (Nat.zero_max _).le
  · intro ρT hpT _
    rcases ρT with _ | ⟨⟨x0, rT⟩, _ | ⟨x5, _ | ⟨x4, _ | ⟨x3, _ | ⟨x2, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩⟩⟩
    obtain ⟨⟨hReach, _, _⟩, _⟩ := hpT; unroll_env
    exact cEpMgmtE_fsAuth_fits (qep' := qep') (Γ := TrΓTr0 ℓ Pt)
      (opM := (Bnd).opMacro) (smpM := (Bnd).sampMacro) (qryM := (Bnd).queryMacro)
      ctx.wf.fit2 (fits_mono (by omega) ctx.wf.fitQep2) (fits_mono (by omega) ctx.wf.fitQep2)
      ctx.wf.fitQep2 (fits_mono (huLe.trans (Nat.le_succ q)) ctx.wf.fitL)
      (esG (.fst .v5)) (.fst .v0) (isSomeE (.snd (.snd .v0)))
      (.cons x0 (.cons x5 (.cons x4 (.cons x3 (.cons x2 (.cons (es0, win0, q0) (evalEnvMap TrTop3 tail)))))))
      trivial trivial (exprFitsW_isSomeE trivial) hReach.toInv.1
  · exact sRet henvTr0 rfl rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) fun ρT hpT => by
      rcases ρT with _ | ⟨⟨_, rT⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩⟩⟩⟩⟩
      obtain ⟨⟨⟨hReach, _, hrEq⟩, _⟩, _⟩ := hpT; change rT = r0 at hrEq; subst hrEq
      unroll_env; cpa_eval; exact hUnchInv (es0, win0) rT hReach
  · refine SubstSrcOK.conseq (P := TrPS1 k xTr) ?_ (redFSAuth_tr_epInv_step p pub m rOpt) (fun _ _ _ h => h) le_rfl
    refine sBind
      (vSendC_tr_ok ctx huLe (Γ := TrΓS1 ℓ Pt) TrEnvS1 (exprWk1 (.snd (.var .zero)))
        henvS1 rfl (esH (.fst .v6)) .v0 (.fst .v1) (pGet (cGsSt .v0) (.fst .v1))
        (.fst (.snd .v1)) (.snd (.snd .v1)) rfl rfl rfl rfl rfl rfl (P := TrPS1 k xTr)
        (fun _ _ _ => ⟨trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial, trivial⟩)
        (redFSAuth_tr_vSendPre_step ctx hk p pub m rOpt hQin))
      (redFSAuth_tr_record_ok ctx hk p pub m rOpt hQin)
      (le_trans (by omega :
        bStartOf ctx + max 65000 (max (2 * bFsSendOf ctx) (ctx.qB .cs + ctx.qB .tr)) + 0 ≤
        ctx.qB .cs + ctx.qB .tr + (bStartOf ctx + 65000 + 2 * bFsSendOf ctx)) hxSTr)

private theorem eval_unliftMultiBucketVRE {Γ : List (Ty (FsSig ℓ Pt))} (L : ℕ)
    (vRE : Expr FsOps Γ (.tbl (.opt (.sum (.base .rs) .nat)))) (rngE : Expr FsOps Γ (.list .nat))
    (ρ : Env (MCtx(Γ))) :
    (compilePureAuxExpr Bnd (unliftMultiBucketVRE L vRE rngE)).eval ρ =
      (((compilePureAuxExpr Bnd rngE).eval ρ).take L).foldr
        (fun t acc => Function.update acc t (unliftVRFn ((compilePureAuxExpr Bnd vRE).eval ρ) t))
        (fun _ => none) := by
  dsimp only [unliftMultiBucketVRE, unliftMultiBucketEntryE]; cpa_eval
  refine congrFun (congrArg₂ List.foldr (funext fun t => funext fun acc => funext fun j => ?_) rfl) _
  by_cases hj : j = t
  · subst hj; simp only [ite_true, Function.update_self]; dsimp only [unliftVRFn]
    cases ((compilePureAuxExpr Bnd vRE).eval ρ) j with | none => rfl | some sv => cases sv <;> rfl
  · simp [hj]

private theorem fsMultiBucketAuthRevealC_ssStep_ok (ctx : TCtx) {used : ℕ} (huLe : used + 1 ≤ q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) :
    let env1 := liftEnvFst (a := MT(CrTup3T ℓ Pt)) (rStTy := RSt) envMap
    SOK(ctx, CrTup3T ℓ Pt :: Γ, env1, .snd (.var .zero),
      fun ρ1 => RevealP1 (w := w) (q := q) (qep' := qep') ctx.RInv used (envHd ρ1).1 (envHd ρ1).2,
      .caseOpt (vpVS (.snd (.snd .v0))) (.ret (.pair (.some .none) (.fst .v0)))
        (.caseSum .v0 (.ret (.pair (.some (.some .v0)) (.fst .v2)))
          (.bind (.query FSHdrTag.cs (.pair .v0 .unit))
            (.caseOpt .v0 (.ret (.pair .none (.fst .v3)))
              (.ret (.pair (.some (.some .v0))
                (mbHsSetBookAt (.fst .v4) .v2
                  (.pair (.bool true) (.snd (mbHsGetBookAt (.fst .v4) .v2))))))))),
      fun _ vs => CrQSs (q := q) (qep' := qep') ctx.RInv used vs, ctx.qB .cs) := by
  intro env1
  let hw0 := pos_of_ramWordWindow ctx.hWin; let sIdxCap := sIdxCapOf q qep'
  have hpow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) ctx.hWin.2
  have henv1 := isWireOnly_liftEnvFst (a := MT(CrTup3T ℓ Pt)) (rStTy := RSt) henv
  have henv1S := isWireOnly_liftEnv1 (a := MT(.sum (.base .ss) .nat)) henv1
  have henv1SL := isWireOnly_liftEnv1 (a := MT(.base .ss)) henv1S
  have henv1SR := isWireOnly_liftEnv1 (a := MT(.nat)) henv1S
  have hvSLen_of_lt : ∀ ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote, ss.2 < 2 ^ 192 →
      (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 2 ^ 12 := fun ss hlt => by
    rw [encode_option_some_length, encode_fsSendSt_length]
    have hi := encode_nat_length_le_of_lt_pow hlt
    change 256 + (BitCodec.encode ss.2).length + 1 ≤ 2 ^ 12; omega
  let Γ1 := CrTup3T ℓ Pt :: Γ; let ΓSR : List (Ty (FsSig ℓ Pt)) := .nat :: .sum (.base .ss) .nat :: Γ1
  let envSR := liftEnv1 (a := MT(.nat)) (liftEnv1 (a := MT(.sum (.base .ss) .nat)) env1)
  have hCsInr : SOK(ctx, ΓSR, envSR, exprWk1 (exprWk1 (.snd (.var .zero))),
      fun ρSR => ∃ u ≤ 2 * used, envHd ρSR ≤ sIdxCap ∧
        MbInv sIdxCap (used + 1) (used + 1) used (e2 ρSR).1.1 ∧ ctx.RInv u (e2 ρSR).2,
      .bind (.query FSHdrTag.cs (.pair .v0 .unit))
        (.caseOpt .v0 (.ret (.pair .none (.fst .v3)))
          (.ret (.pair (.some (.some .v0))
            (mbHsSetBookAt (.fst .v4) .v2 (.pair (.bool true) (.snd (mbHsGetBookAt (.fst .v4) .v2))))))),
      fun _ vs => CrQSs (q := q) (qep' := qep') ctx.RInv used vs, ctx.qB .cs) := by
    refine trExU ctx (uMax := 2 * used) fun u hu => ?_
    have huLt2q : u < 2 * q := by omega
    have henvCs := isWireOnly_liftEnvFst (a := MT(.opt (.base .ss))) (rStTy := RSt) henv1SR
    have henvCsS := isWireOnly_liftEnv1 (a := MT(.base .ss)) henvCs
    refine sBind (Bk := 0)
      (trQueryRouter1 ctx .cs u (Γ := ΓSR) envSR (exprWk1 (exprWk1 (.snd (.var .zero)))) henv1SR rfl
        (.pair .v0 .unit) rfl
        (Q := fun ρSR y => ctx.QPost .cs u (envHd ρSR, ()) y.1 ∧ ctx.RInv (u + 1) y.2)
        (fun _ _ => ⟨trivial, trivial⟩) (fun ρSR hpSR => by
          rcases ρSR with _ | ⟨sIdx', _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩
          exact ⟨ctx.hQPre_cs u huLt2q (sIdx', ()) hpSR.2.1, hpSR.2.2.2⟩)
        (fun ρSR _ _ hqp hri => by
          rcases ρSR with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hqp, hri⟩))
      (sCaseOpt (Bn := 0) (Bs := 0) henvCs rfl (fun _ _ _ => trivial) ?_ ?_ le_rfl)
      (Nat.add_zero _).le
    · exact sRet henvCs rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρC hpC => by
        rcases ρC with _ | ⟨⟨_, rC⟩, _ | ⟨sIdx', _ | ⟨_, _ | ⟨⟨t3, _⟩, ρ⟩⟩⟩⟩
        obtain ⟨⟨⟨_, _, hMb0, _⟩, _, hri⟩, _⟩ := hpC
        dsimp only [envSR, env1]; unroll_env; cpa_eval
        exact ⟨(fun _ h => nomatch h), hMb0, u + 1, by omega, hri⟩
    · exact sRet henvCsS rfl rfl
        (fun ρCS _ _ => ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial, ⟨trivial,
          exprFitsW_mbHsGetBookAt Bnd ctx.wf.fit0 (.fst .v4) .v2
            (evalEnvMap (liftEnv1 (liftEnvFst envSR)) ρCS) trivial trivial⟩⟩, trivial⟩)
        (fun ρCS hpCS => by
          rcases ρCS with _ | ⟨ss, _ | ⟨⟨csOpt, rC⟩, _ | ⟨sIdx', _ | ⟨ssv, _ | ⟨⟨t3, _⟩, ρ⟩⟩⟩⟩⟩
          obtain ⟨⟨⟨_, _, hMb0, _⟩, hqp, hri⟩, hSomeEq⟩ := hpCS
          dsimp only [envTl_cons, envHd_cons] at hSomeEq
          dsimp only [envSR, env1] at hSomeEq ⊢; unroll_env_at hSomeEq; cpa_eval_at hSomeEq
          subst hSomeEq; unroll_env
          have hvSLen : (BitCodec.encode (some (fsSendStOfV ss))).length ≤ 2 ^ 12 := by
            rcases ctx.hQPost_cs u huLt2q (sIdx', ()) (some ss) hqp with ⟨_, hAns⟩ | ⟨_, hOut⟩
            · exact hAns.1
            · exact hvSLen_of_lt ss
                (lt_of_le_of_lt hOut.2 (lt_of_lt_of_le (fits_maxWNat hw0) hpow192))
          rw [eval_pair_aux _]; dsimp only [exprWk1, Expr.renameM]; rw [eval_mbHsSetBookAt _]
          let ρeval : Env (MCtx(.base .ss :: .opt (.base .ss) :: ΓSR)) :=
            .cons ss (Env.cons (t := MT(.opt (.base .ss))) (some ss)
              (.cons sIdx' (.cons ssv (.cons t3 (evalEnvMap envMap ρ)))))
          have hiEq : (compilePureAuxExpr Bnd
              (.v2 : Expr FsOps (.base .ss :: .opt (.base .ss) :: ΓSR) .nat)).eval ρeval = sIdx' := by
            dsimp only [ρeval]; cpa_eval
          have hhEq : (compilePureAuxExpr Bnd
              (.fst .v4 : Expr FsOps (.base .ss :: .opt (.base .ss) :: ΓSR) _)).eval ρeval = t3.1 := by
            dsimp only [ρeval]; cpa_eval
          rw [hiEq, hhEq]
          have hBk := mbHsGetBookAt_entry_ok hMb0 (.fst .v4) .v2 ρeval hhEq
          refine ⟨(fun ssReal h => by cpa_eval_at h; cases h; exact hvSLen),
            mbHsInv_setBook hMb0 sIdx' _ ?_, u + 1, by omega, hri⟩
          rw [eval_pair_aux _]; exact hBk)
  refine sCaseOpt (Bn := 0) (Bs := ctx.qB .cs) henv1 rfl (fun _ _ _ => trivial) ?_ ?_ (Nat.zero_max _).le
  · exact sRet henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨⟨t3, r0⟩, ρ⟩; dsimp only [env1]; unroll_env; cpa_eval
      obtain ⟨u, hu, hri⟩ := hp1.1.2.2.2
      exact ⟨(fun ssReal h => by cases h; change ([] : List Bool).length + 1 ≤ 2 ^ 12; norm_num),
        hp1.1.1, u, hu.trans (by omega), hri⟩
  · refine sCaseSum (Bl := 0) (Br := ctx.qB .cs) henv1S rfl (fun _ _ _ => trivial) ?_ ?_ (Nat.zero_max _).le
    · exact sRet henv1SL rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρSL hpSL => by
        rcases ρSL with _ | ⟨ss, _ | ⟨ssv, _ | ⟨⟨t3, r0⟩, ρ⟩⟩⟩
        obtain ⟨⟨hp1, hvEq⟩, hInlEq⟩ := hpSL
        dsimp only [envTl_cons, envHd_cons] at hvEq hInlEq; dsimp only [env1] at hvEq hInlEq ⊢
        unroll_env_at hvEq; unroll_env_at hInlEq; unroll_env
        dsimp only [vpVS, exprWk1, Expr.renameM] at hvEq hInlEq ⊢
        cpa_eval_at hvEq; cpa_eval_at hInlEq; cpa_eval
        subst hInlEq; obtain ⟨u, hu, hri⟩ := hp1.2.2.2
        have hssLt : ss.2 < 2 ^ 192 := lt_of_le_of_lt ((hp1.2.1.2.1 ss hvEq).trans (Nat.le_succ _))
          (lt_of_lt_of_le (fits_mono (huLe.trans (Nat.le_succ q)) ctx.wf.fitL) hpow192)
        exact ⟨(fun ssReal h => by cases h; exact hvSLen_of_lt ss hssLt), hp1.1, u, hu.trans (by omega), hri⟩
    · exact hCsInr.conseq (fun ρSR hpSR => by
        rcases ρSR with _ | ⟨sIdx', _ | ⟨ssv, _ | ⟨⟨t3, r0⟩, ρ⟩⟩⟩
        obtain ⟨⟨hp1, hvEq⟩, hInrEq⟩ := hpSR
        dsimp only [envTl_cons, envHd_cons] at hvEq hInrEq ⊢; dsimp only [env1] at hvEq hInrEq
        unroll_env_at hvEq; unroll_env_at hInrEq; dsimp only [vpVS] at hvEq hInrEq
        cpa_eval_at hvEq; cpa_eval_at hInrEq; subst hInrEq; obtain ⟨u, hu, hri⟩ := hp1.2.2.2
        exact ⟨u, hu, hp1.2.1.2.2.1 sIdx' hvEq, hp1.1, hri⟩) (fun _ _ _ h => h) le_rfl

private theorem fsMultiBucketAuthRevealC_afterSs_ok (ctx : TCtx) {used : ℕ} (huLe : used + 1 ≤ q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (p : Party) :
    let env2 := liftEnvFst (a := MT(CrSsOutT ℓ Pt)) (rStTy := RSt)
      (liftEnvFst (a := MT(CrTup3T ℓ Pt)) (rStTy := RSt) envMap)
    SOK(ctx, CrSsOutT ℓ Pt :: CrTup3T ℓ Pt :: Γ, env2, .snd (.var .zero),
      fun ρ2 => RevealP1 (w := w) (q := q) (qep' := qep') ctx.RInv used (e1 ρ2).1 (e1 ρ2).2 ∧
        CrQSs (q := q) (qep' := qep') ctx.RInv used (envHd ρ2),
      .caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0)))
        (.bind (rangeListBucketC (q + 1))
          (.ite (anyExtMultiBucketVRE (q + 1) (vpVR (.snd (.snd .v3))) .v0)
            (.ret (.pair .none (.snd .v2)))
            (.ret (.pair (.some (realPartyE (.snd (.snd .v3)) (vpΓ (.snd (.snd .v3)))
              (vpRoot (.snd (.snd .v3))) .v1 (unliftMultiBucketVRE (q + 1) (vpVR (.snd (.snd .v3))) .v0)))
              (.snd .v2))))),
      fun _ v => CrQRev (n := n) (q := q) (qep' := qep') ctx.RInv used p v, 0) := by
  intro env2
  have hpow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) ctx.hWin.2
  have henv1 := isWireOnly_liftEnvFst (a := MT(CrTup3T ℓ Pt)) (rStTy := RSt) henv
  have henv2 := isWireOnly_liftEnvFst (a := MT(CrSsOutT ℓ Pt)) (rStTy := RSt) henv1
  have henv2S := isWireOnly_liftEnv1 (a := MT(.opt (.base .ss))) henv2
  have henvRng := isWireOnly_liftEnvFst (a := .list .nat) (rStTy := RSt) henv2S
  let Γ2 := CrSsOutT ℓ Pt :: CrTup3T ℓ Pt :: Γ
  let Γ2S : List (Ty (FsSig ℓ Pt)) := .opt (.base .ss) :: Γ2
  let env2S := liftEnv1 (a := MT(.opt (.base .ss))) env2
  have hNoneCr : SrcOk(.inr p) (.inr none) := fun _ h => nomatch h
  have hRng : SOK(ctx, Γ2S, env2S, exprWk1 (.snd (.var .zero)), fun _ => True,
      rangeListBucketC (q + 1), fun ρS vr => vr.2 = (e1 ρS).2, 0) :=
    .direct ((rangeListBucketC_substOK (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam)
      stage la sIdx qep' qR B0 (q + 1) ctx.wf.fitL (Γ' := Γ2S) env2S
      (exprWk1 (.snd (.var .zero))) rfl (fun _ _ => by simp [exprWk1, Expr.renameM, exprFitsW])).conseq
      (fun _ h => h) (fun ρS _ _ h => by rcases ρS with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.2.2) le_rfl)
  refine sCaseOpt (Bn := 0) (Bs := 0) henv2 rfl (fun _ _ _ => trivial) ?_ ?_ le_rfl
  · exact sRet henv2 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ2 hp2 => by
      rcases ρ2 with _ | ⟨⟨_, r1⟩, _⟩; obtain ⟨⟨_, _, hMb1, hR1⟩, _⟩ := hp2
      dsimp only [env2]; unroll_env; cpa_eval; exact ⟨hNoneCr, hMb1, hR1⟩
  · refine sBind (Bk := 0) (hRng.conseq (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl)
      (sIte (Bc := 0) (Bd := 0) henvRng rfl ?_ ?_ ?_ le_rfl) le_rfl
    · intro _ _ _
      refine ⟨⟨trivial, trivial⟩, ctx.wf.fitL, trivial, trivial,
        fun _ _ _ => ⟨⟨⟨trivial, trivial⟩, ?_⟩, by split_ifs <;> trivial⟩⟩
      cases _ : ((compilePureAuxExpr Bnd (.tget (.fst .v2) .v0 : Expr FsOps _ _)).eval _) with
      | none => exact trivial
      | some _ => exact ⟨trivial, by cases _ : ((compilePureAuxExpr Bnd _).eval _) <;> trivial⟩
    · exact sRet henvRng rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρRng hpRng => by
        rcases ρRng with _ | ⟨⟨_, rRng⟩, _ | ⟨_, _ | ⟨⟨_, r1⟩, _⟩⟩⟩
        obtain ⟨⟨⟨⟨_, _, hMb1, hR1⟩, _⟩, hrEq⟩, _⟩ := hpRng
        have hrEq' : rRng = r1 := hrEq; subst hrEq'
        dsimp only [env2S, env2]; unroll_env; cpa_eval; exact ⟨hNoneCr, hMb1, hR1⟩
    · exact sRet henvRng rfl rfl
        (fun _ _ _ => by
          refine ⟨⟨⟨trivial, trivial, trivial, trivial, ?_⟩, trivial, trivial, trivial,
            trivial, trivial, trivial, trivial⟩, trivial⟩
          refine ⟨⟨trivial, trivial⟩, ctx.wf.fitL, trivial, trivial,
            fun _ _ _ => ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, ?_⟩⟩⟩
          cases _ : ((compilePureAuxExpr Bnd (.tget (.fst .v2) .v0 : Expr FsOps _ _)).eval _) with
          | none => exact trivial
          | some _ => exact ⟨trivial, by cases _ : ((compilePureAuxExpr Bnd _).eval _) <;> trivial⟩)
        (fun ρRng hpRng => by
          rcases ρRng with _ | ⟨⟨rng, rRng⟩, _ | ⟨ssReal, _ | ⟨⟨ssOut, r1⟩, _ | ⟨⟨t3, r0⟩, ρ⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨hp1, hvSOpt, hMb1, hR1⟩, hSomeEq⟩, hrEq⟩, _⟩ := hpRng
          have hrEq' : rRng = r1 := hrEq; subst hrEq'
          dsimp only [e1, envTl_cons, envHd_cons] at hp1 hSomeEq
          dsimp only [env2] at hSomeEq; unroll_env_at hSomeEq; cpa_eval_at hSomeEq
          have hvSLen := hvSOpt ssReal hSomeEq; have hVp := hp1.2.1; have hVpFit := hp1.2.2.1
          let vp0 := t3.2.2; let vR0c := vp0.2.2.2.1; let fUnl := unliftVRFn vR0c
          let vR' := (rng.take (q + 1)).foldr (fun t acc => Function.update acc t (fUnl t)) (fun _ => none)
          have hvR'_or : ∀ m, vR' m = none ∨ vR' m = fUnl m :=
            foldr_tset_eq_none_or fUnl (rng.take (q + 1))
          rw [eval_pair_aux Bnd]; dsimp only [env2S, env2]; unroll_env
          have h2Eq : (compilePureAuxExpr Bnd (.snd .v2 : Expr FsOps (.list .nat :: Γ2S) _)).eval
              (.cons rng (.cons ssReal (.cons ssOut (.cons t3 (evalEnvMap envMap ρ))))) = ssOut.2 := rfl
          refine ⟨?_, h2Eq.symm ▸ hMb1, hR1⟩
          intro stOut hstOut
          change some ((compilePureAuxExpr Bnd (realPartyE _ _ _ _ _)).eval _) = some stOut at hstOut
          rw [eval_realPartyE Bnd, eval_unliftMultiBucketVRE (q + 1)] at hstOut
          dsimp only [vpVR, vpΓ, vpRoot] at hstOut; cpa_eval_at hstOut; cases hstOut
          have hU1Fit : Fits w (used + 1) := fits_mono (huLe.trans (Nat.le_succ q)) ctx.wf.fitL
          refine ⟨le_trans (encode_opt_partyState_le_fig8CrCap_of_vSLen _ q ctx.hPt hvSLen
              (lt_of_le_of_lt (hVp.1.trans (Nat.le_succ _)) (lt_of_lt_of_le hU1Fit hpow192))
              (hVp.1.trans (by omega : used ≤ q + 10)) ?_ ?_ ?_) (Nat.le_add_left _ _),
            fun m hm => by
              change vR' m = none; rcases hvR'_or m with hn | hf
              · exact hn
              · rw [hf]; dsimp only [fUnl, unliftVRFn, vR0c, vp0]; rw [hVp.2.2.2.1 m hm]⟩
          · intro m _ rs hrs
            obtain ⟨rv, hrvEq, rfl⟩ :=
              unlift_foldr_map_eq_some ReductionDsl.fsRecvStOfV vR0c (rng.take (q + 1)) m rs hrs
            exact lt_of_lt_of_le (fits_mono (((hVp.2.2.2.2.2.1 m rv hrvEq).1.trans
              (Nat.mul_le_mul_right _ (by omega : used ≤ 2 * q + 1))).trans
              ((le_max_left _ fsCapNat).trans (Nat.le_trans (Nat.le_add_right _ maxForwardJumps)
                (Nat.le_add_right _ 2)))) ctx.wf.fitMaxAcc) hpow192
          · intro m hm rs hrs kp hkp
            obtain ⟨rv, hrvEq, rfl⟩ :=
              unlift_foldr_map_eq_some ReductionDsl.fsRecvStOfV vR0c (rng.take (q + 1)) m rs hrs
            have hTblFit := hVpFit.2.2.2.1 m
              (fits_mono ((Nat.le_of_lt_succ hm).trans (hVp.1.trans (Nat.le_succ _))) hU1Fit)
            dsimp only [vR0c, vp0] at hrvEq; rw [hrvEq] at hTblFit
            exact lt_of_lt_of_le (hTblFit.2.2.2 kp hkp).1 hpow192
          · change ((List.range (vp0.2.2.2.2.2.2 + 1)).map fun m =>
              match (vR' m).map ReductionDsl.fsRecvStOfV with
              | none => 0 | some rs => rs.skippedKeys.length).sum ≤ (q + 2) * maxForwardJumps
            refine le_trans
              (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun m _ => by cases vR' m <;> rfl)))
              ((sum_unlift_vR_le (fun (rv : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rv.2.2.length)
                vR0c vR' hvR'_or _).trans
                (le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun m _ => by
                  dsimp only [vR0c, vp0]; cases t3.2.2.2.2.2.1 m with
                  | none => rfl | some s => cases s <;> rfl)))
                  (hVp.2.2.2.2.2.2.trans (Nat.mul_le_mul_right _ (by omega : used ≤ q + 2))))))

private theorem fsMultiBucketAuthRevealC_ok (ctx : TCtx) {used : ℕ} (huLe : used + 1 ≤ q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx(Γ)) u → Expr FOps Δ u) (rExpr : Expr FOps Δ RSt)
    (henv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (hr : isWireOnly rExpr = true)
    (hE : Expr FsOps Γ HsT) (ctxE : Expr FsOps Γ GsT) (pE : Expr FsOps Γ .bool) (vpE : Expr FsOps Γ VpT)
    (hhNo : noOpExpr hE = true) (hctxNo : noOpExpr ctxE = true) (hvpNo : noOpExpr vpE = true)
    (p : Party) {P : Env Δ → Prop}
    (hFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr Bnd (.pair hE (.pair ctxE vpE))) (evalEnvMap envMap ρ))
    (hPre : ∀ ρ, P ρ →
      let ρ₀ := evalEnvMap envMap ρ
      RevealP1 (w := w) (q := q) (qep' := qep') ctx.RInv used
        ((compilePureAuxExpr Bnd hE).eval ρ₀, (compilePureAuxExpr Bnd ctxE).eval ρ₀,
          (compilePureAuxExpr Bnd vpE).eval ρ₀) (rExpr.eval ρ)) :
    SOK(ctx, Γ, envMap, rExpr, P, fsMultiBucketAuthRevealC (q + 1) gMain la tL hE ctxE pE vpE,
      fun _ v => CrQRev (n := n) (q := q) (qep' := qep') ctx.RInv used p v, ctx.qB .cs) := by
  have henv1 := isWireOnly_liftEnvFst (a := MT(CrTup3T ℓ Pt)) (rStTy := RSt) henv
  have hNoneCr : SrcOk(.inr p) (.inr none) := fun _ h => nomatch h
  refine sBind (Bc := 0) (Bk := ctx.qB .cs)
    (sRet henv hr (by simp [noOpExpr, hhNo, hctxNo, hvpNo]) hFit
      (fun ρ hp => by rw [eval_pair_aux Bnd, eval_pair_aux Bnd]; exact hPre ρ hp)
      (Q := fun _ v => RevealP1 (w := w) (q := q) (qep' := qep') ctx.RInv used v.1 v.2))
    (SubstSrcOK.conseq (B' := ctx.qB .cs) ?_ (fun _ h => h.2) (fun _ _ _ h => h) le_rfl) (Nat.zero_add _).le
  refine sIte (Bc := 0) (Bd := ctx.qB .cs) henv1 rfl
    (fun _ _ _ => ⟨trivial, exprFitsW_orE ⟨trivial, ctx.wf.fitTH⟩ ⟨exprFitsW_maxN trivial trivial, ctx.wf.fitTH⟩⟩)
    (sRet henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨⟨t3, r0⟩, ρ⟩; unroll_env; cpa_eval
      obtain ⟨u, hu, hri⟩ := hp1.1.2.2.2; exact ⟨hNoneCr, hp1.1.1, u, hu.trans (by omega), hri⟩)
    (sBind (Bk := 0)
      ((fsMultiBucketAuthRevealC_ssStep_ok ctx huLe envMap henv).conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      ((fsMultiBucketAuthRevealC_afterSs_ok ctx huLe envMap henv p).conseq
        (fun _ hp2 => ⟨hp2.1.1, hp2.2⟩) (fun _ _ _ h => h) le_rfl) (Nat.add_zero _).le) (Nat.zero_max _).le

private theorem redFSAuth_cr_arm_body (ctx : TCtx) {xS : ℕ} (hxSCr : ctx.qB .cs ≤ xS)
    {k : ℕ} (hk : k < q) (p : Party) :
    let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
      redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
    let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := RSt)
      (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := RSt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := RSt)
          (envFst2 (O := FOps)
            (a := (compilePureAuxRed Bnd (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
            (b := (fig8SmCodec ℓ Pt).Q) (r := RSt))))
    SubstOK K decT (pos_of_ramWordWindow ctx.hWin) (aEnc ℓ Pt) ctx.Ans ctx.Wd MSamp RQImpl
      env3 (.snd (.var .zero))
      (fun ρ => ROK(k + 1) (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
          (.cons ((fig8SmCodec ℓ Pt).qenc (.inr p)) .nil) ∧
        (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
      (Comp.wkTop3 (compilePureAuxComp Bnd R.handle))
      (fun _ out => ROK(k) ((out.1.2, (idOf .A, idOf .B)), out.2) ∧ SrcOk(.inr p) out.1.1) xS := by
  let used : ℕ := q - (k + 1); have huEq : q - k = used + 1 := by dsimp only [used]; omega
  have huLe : used + 1 ≤ q := by dsimp only [used]; omega
  have hU1Fit : Fits w (used + 1) := fits_mono (huLe.trans (Nat.le_succ q)) ctx.wf.fitL
  let M := Bnd; let mapSamp := MSamp; let qImpl := RQImpl; let top3 := TrTop3
  refine mkHandle5Arm_cr_substOK (auxT := .prod IdKey IdKey) (rStTy := RSt)
    (adσ := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (bQ := (fig8SmCodec ℓ Pt).Q)
    (esT := TrEsRawT ℓ Pt) (q0T := TrQ0RawT ℓ Pt) (q1T := TrQ1RawT ℓ Pt) (q2T := TrQ2RawT ℓ Pt)
    (q3T := TrQ2RawT ℓ Pt) (q4T := .bool) (r0T := TrR0RawT ℓ Pt)
    (r1T := .prod (.prod .nat (.opt (.base .t))) (.base .ct)) (r2T := TrR2RawT ℓ Pt)
    (r3T := TrR2RawT ℓ Pt) (r4T := .opt (TrPsRawT ℓ Pt)) M mapSamp qImpl _ _ _ _
    (idOf .A, idOf .B) (partyToBool p) (ROK(k + 1)) (ROK(k)) (SrcOk(.inr p)) xS ?_
  dsimp only
  apply sWithFitsConseq (Qraw := TrQrawArm (w := w) (n := n) (q := q) (qep' := qep') k (.inr p))
  case hQ =>
    intro v ⟨hGs, hMb, hR, hSrc⟩ ⟨⟨_, hFitS⟩, hFitR⟩
    exact ⟨FsAuthReach.ofInv hFitS hFitR hGs hMb hR, hSrc⟩
  have henvTop3 : ∀ ⦃u⦄ v, isWireOnly (top3 (u := u) v) = true := isWireOnly_envTop3
  have henvArm := isWireOnly_liftEnv1 (a := MT(.bool))
    (isWireOnly_liftEnvFst (a := MT(.prod (TrEsRawT ℓ Pt) (.prod (.opt .nat) (TrQSumRawT ℓ Pt))))
      (rStTy := RSt) henvTop3)
  have henvRev := isWireOnly_liftEnvFst (a := MT(CrOutRevT ℓ Pt)) (rStTy := RSt) henvArm
  have henvRevS := isWireOnly_liftEnv1 (a := MT(TrPsRawT ℓ Pt)) henvRev
  have hNoneCr : SrcOk(.inr p) (.inr none) := fun _ h => nomatch h
  let ΓArmCr : List (Ty (FsSig ℓ Pt)) :=
    [.bool, .prod (TrEsRawT ℓ Pt) (.prod (.opt .nat) (TrQSumRawT ℓ Pt)),
     .prod (TrEsRawT ℓ Pt) (.opt .nat), TrQSumRawT ℓ Pt]
  let envArmCr := liftEnv1 (a := MT(.bool))
    (liftEnvFst (a := MT(.prod (TrEsRawT ℓ Pt) (.prod (.opt .nat) (TrQSumRawT ℓ Pt)))) (rStTy := RSt) top3)
  have hRevCall := fsMultiBucketAuthRevealC_ok ctx huLe (Γ := ΓArmCr) envArmCr
    (exprWk1 (.snd (.var .zero))) henvArm rfl
    (esH (.fst .v1)) (esG (.fst .v1)) .v0 (pGet (cGsSt (esG (.fst .v1))) .v0) rfl rfl rfl p
    (P := fun ρ2 => let ρ1 := envTl ρ2
      ROK(k + 1) ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), (idOf .A, idOf .B)), (envHd ρ1).2))
    (fun _ _ _ => ⟨trivial, trivial, exprFitsW_pGet trivial trivial⟩)
    (fun ρ2 hReach => by
      rcases ρ2 with _ | ⟨p0, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩
      dsimp only [envArmCr, exprWk1, Expr.renameM]; unroll_env; dsimp only [esH, esG, cGsSt, pGet]; cpa_eval
      have hInv0 := hReach.toInv; obtain ⟨u, hu, hri0⟩ := hInv0.2.2
      exact ⟨hInv0.2.1, by cases p0; exact hInv0.1.vpA; exact hInv0.1.vpB,
        by cases p0; exact hReach.valFits_s.1.1.1.1; exact hReach.valFits_s.1.1.1.2,
        u, hu, ctx.hRInv_of u (hu.trans (by omega)) r0 hri0⟩)
  refine sIte (M := M) (Bc := 0) (Bd := ctx.qB .cs) henvArm rfl
    (fun _ _ _ => exprFitsW_orE trivial (exprFitsW_orE trivial
      ⟨⟨trivial, trivial⟩, ⟨ctx.wf.fitL, trivial, fun _ _ => exprFitsW_boolEq trivial trivial⟩,
       ⟨ctx.wf.fitL, trivial, fun _ _ => ⟨exprFitsW_boolEq trivial trivial,
         ⟨⟨trivial, trivial⟩, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩⟩⟩⟩))
    (sRet (M := M) henvArm rfl rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) fun ρ2 hp2 => by
      rcases ρ2 with _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩; obtain ⟨⟨hReach, _, _⟩, _⟩ := hp2
      dsimp only [exprWk1, Expr.renameM]; unroll_env; cpa_eval
      have hM := (hReach.mono_le (Nat.le_succ k)).toInv; exact ⟨hM.1, hM.2.1, hM.2.2, hNoneCr⟩)
    ?_ (le_trans (Nat.zero_max _).le hxSCr)
  let ΓRev : List (Ty (FsSig ℓ Pt)) := CrOutRevT ℓ Pt :: ΓArmCr
  let envRev := liftEnvFst (a := MT(CrOutRevT ℓ Pt)) (rStTy := RSt) envArmCr
  let ΓRevS : List (Ty (FsSig ℓ Pt)) := TrPsRawT ℓ Pt :: ΓRev
  let envRevS := liftEnv1 (a := MT(TrPsRawT ℓ Pt)) envRev
  let outT : Ty (FsSig ℓ Pt) :=
    .prod (.sum (.sum (.sum (.sum (TrR0RawT ℓ Pt) (TrR0RawT ℓ Pt)) (TrR2RawT ℓ Pt)) (TrR2RawT ℓ Pt))
      (.opt (TrPsRawT ℓ Pt))) (.prod (TrEsRawT ℓ Pt) (.opt .nat))
  refine sBind (M := M) (Bk := 0) (hRevCall.conseq (fun _ hp => hp.1.1) (fun _ _ _ h => h) le_rfl)
    (sCaseOpt (M := M) (Bn := 0) (Bs := 0) henvRev rfl (fun _ _ _ => trivial) ?_ ?_ le_rfl) (Nat.add_zero _).le
  · refine sRet (M := M) (Γ := ΓRev) (t := outT) (envMap := envRev) (rExpr := .snd (.var .zero))
      (e := .pair (.inr .none) (.pair (esMk (esG (.fst .v2)) (.snd .v0) (.bool true)) (.fst (.snd .v2))))
      henvRev rfl rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩) ?_
    intro ρR hpR
    rcases ρR with _ | ⟨⟨_, rR⟩, _ | ⟨_, _ | ⟨⟨⟨es0, win0, _⟩, r0⟩, _⟩⟩⟩
    obtain ⟨⟨⟨⟨hReach, _, _⟩, _⟩, _, hMb1, ⟨u', hu', hri'⟩⟩, _⟩ := hpR
    dsimp only [envRev, envArmCr]; unroll_env; dsimp only [esMk, esG]; cpa_eval
    exact ⟨(hReach.mono_le (Nat.le_succ k)).toInv.1,
      huEq ▸ hMb1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
      ⟨u', huEq ▸ hu', ctx.hRInv_to u' (hu'.trans (by omega)) rR hri'⟩, hNoneCr⟩
  · refine sRet (M := M) (Γ := ΓRevS) (t := outT) (envMap := envRevS) (rExpr := exprWk1 (.snd (.var .zero)))
      (e := .pair (.inr (.some .v0))
        (.pair (esMk (cAfterCorrE (q + 1) (esG (.fst .v3)) .v2) (.snd .v1) (esAbort (.fst .v3)))
          (.fst (.snd .v3))))
      henvRevS rfl rfl ?_ ?_
    · intro ρRS hpRS _
      rcases ρRS with _ | ⟨stOut, _ | ⟨⟨rv0, _⟩, _ | ⟨p0, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩
      obtain ⟨⟨⟨⟨hReach, _, _⟩, _⟩, _, _, _⟩, _⟩ := hpRS
      dsimp only [envRevS, envRev, envArmCr]; unroll_env
      exact ⟨trivial, ⟨cAfterCorrE_fsAuth_fits (Γ := ΓRevS)
        (opM := M.opMacro) (smpM := M.sampMacro) (qryM := M.queryMacro)
        ctx.wf.fitL hU1Fit (esG (.fst .v3)) .v2
        (.cons stOut (.cons rv0 (.cons p0 (.cons (es0, win0, q0) (evalEnvMap top3 tail)))))
        trivial trivial hReach.toInv.1, trivial, trivial⟩, trivial⟩
    · intro ρRS hpRS
      rcases ρRS with _ | ⟨stOut, _ | ⟨⟨⟨revOpt1, revH⟩, rR⟩, _ | ⟨p0, _ | ⟨⟨⟨es0, win0, q0⟩, r0⟩, tail⟩⟩⟩⟩
      obtain ⟨⟨⟨⟨hReach, _, _⟩, _⟩, hSrc, hMb1, ⟨u', hu', hri'⟩⟩, hSomeEq⟩ := hpRS
      dsimp only [envTl_cons, envHd_cons] at hReach hSrc hMb1 hri' hSomeEq
      unroll_env_at hSomeEq; cpa_eval_at hSomeEq; subst hSomeEq
      dsimp only [envRevS, envRev, envArmCr, exprWk1, Expr.renameM]; unroll_env
      have hGs' := cAfterCorrE_fsAuth_inv (q := q) (Γ := ΓRevS)
        (opM := M.opMacro) (smpM := M.sampMacro) (qryM := M.queryMacro)
        (esG (.fst .v3)) .v2
        (.cons stOut (.cons (some stOut, revH) (.cons p0 (.cons (es0, win0, q0) (evalEnvMap top3 tail)))))
        hReach.toInv.1
      rw [eval_pair_aux M]; dsimp only [esMk, esAbort, compilePureAuxExpr, Expr.eval]
      simp only [Expr.v0, Expr.v1, Expr.v3, env_cons_get_zero, env_cons_get_succ]
      exact ⟨huEq ▸ hGs', huEq ▸ hMb1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
        ⟨u', huEq ▸ hu', ctx.hRInv_to u' (hu'.trans (by omega)) rR hri'⟩, hSrc⟩

end TrCrUnified

/-! ### Concrete **`hTrCr`** Combiner & `Wd.q` Helpers -/

theorem fsAuth_wd_cs_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam).q (.inr (.inr .cs)) () ≤
      68 * 2 ^ 12 + w + 6485 :=
  fsQC_cs_XQ_le (pos_of_ramWordWindow hWin) n q

theorem fsAuth_wd_tr_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) (hhdr : x2.1.1 < 2 ^ 192)
    (hpm : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x2.2.1, x2.2.2)).length ≤ sessSendMaxF8 ℓ) :
    (FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam).q (.inr (.inr .tr)) x2 ≤
      6756 * ℓ + w + 2 ^ 32 := by
  have htr := fsQC_tr_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) n q x2
  have hH1 := encode_nat_length_le_of_lt_pow hhdr
  have hH2 := encode_option_length_le x2.1.2 fun p _ => hPt p
  have hDomLen :
      (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .tr x2) : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤
      6 + (BitCodec.encode x2.1.1).length + (BitCodec.encode x2.1.2).length + sessSendMaxF8 ℓ := by
    rw [encode_sum_inr, List.length_cons]
    change (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (x2.1, (lpubOfV x2.2.1, x2.2.2)))))) : (FsG Pt ℓ).Domain)).length + 1 ≤ _
    rw [encode_sum_inl, List.length_cons, encode_sum_inl, List.length_cons,
      encode_sum_inl, List.length_cons, encode_sum_inl, List.length_cons,
      encode_sum_inl, List.length_cons, encode_prod_length]
    dsimp only; rw [encode_prod_length]; omega
  dsimp only [sessSendMaxF8] at hDomLen
  have : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  exact htr.trans (by omega)

theorem redFSAuth_hTrCr_of_router {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert (idsOf idA idB) (pos_of_ramWordWindow hWin)
      (fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
      (FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam)
      stage la ((q + 1) * (t - healEpoch tL) + j) (min (2 * q) (q + 2)) RInv QPre QPost qB)
    (hRInv_of : ∀ u ≤ 2 * q, ∀ r, RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r → RInv u r)
    (hRInv_to : ∀ u ≤ 2 * q, ∀ r, RInv u r → RouterStInv (fsAuthCapK ℓ) u (maxWNat w) r)
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → QPre .cs u x)
    (hQPre_tr : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → x.2.1.1 < 2 ^ 192 →
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) x.2.2.1, x.2.2.2)).length ≤ sessSendMaxF8 ℓ →
      LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .tr x.2 → QPre .tr u x)
    (hQPost_cs : ∀ u < 2 * q, ∀ (x : ℕ × Unit) y1, QPost .cs u x y1 →
      (x.1 = (q + 1) * (t - healEpoch tL) + j ∧
        fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .cs)) () y1) ∨
      (x.1 ≠ (q + 1) * (t - healEpoch tL) + j ∧
        LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .cs () y1))
    (hQPost_tr : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) y1,
      QPost .tr u x y1 →
      (x.1 = (q + 1) * (t - healEpoch tL) + j ∧
        fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr .tr)) x.2 y1) ∨
      (x.1 ≠ (q + 1) * (t - healEpoch tL) + j ∧
        LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u .tr x.2 y1))
    {xS : ℕ} (hxS : qB .cs + qB .tr + redFSAuthTrLocalB ℓ w q ≤ xS) :
    ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
      ((∃ p m rOpt, tq = .inl (.inl (.inl (.inl (p, m, rOpt))))) ∨ (∃ p, tq = .inr p)) →
      FsAuthHandleGoal ℓ n q hWin hLawfulPt C K idA idB Dh encPt encT decT lam
        stage la j qep' tL t k xS tq := by
  have wf := fsAuthWordFit_of_bounds hWin.1 hℓ hW hqep' htL
  have h2qLt192 : 2 * q < 2 ^ 192 := by
    have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
    have hHead := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
    have h2q50 : 2 * q < 2 ^ 50 * (q + 2) :=
      lt_of_le_of_lt (show 2 * q ≤ 2 * (q + 2) by omega)
        (Nat.mul_lt_mul_of_pos_right (by norm_num : 2 < 2 ^ 50) (by omega))
    exact lt_of_lt_of_le
      ((lt_of_lt_of_le h2q50 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))).trans hHead)
      hpow
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  let B0 := (q + 1) * (maxForwardJumps + 1); let sIdx := (q + 1) * (t - healEpoch tL) + j
  let qR := min (2 * q) (q + 2); let idOf := idsOf idA idB
  let gMain := decide (j = 0); let par := decide (Party.senderOf t == .A)
  let ctx : TrCrCtx (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf)
      stage la gMain par sIdx qep' qR B0 tL :=
    { hWin, hℓ, hPt, Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
      Wd := FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam, hAnsEq := rfl
      qb := primQueryBnd_fsQC (ℓ := ℓ) (w := w) (n := n) (q := q)
        hWin hLawfulPt hPt C K Dh encPt encT decT lam
      pa := primAnsOk_fsCertAns (ℓ := ℓ) (w := w) (n := n) (q := q) hw0 C K Dh encPt encT decT lam
      hWs := le_of_eq (sessDynKit_ws_eq_6 hWin.1 hWin.2
        (fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam)
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q)
        (UniformSamplerTag.base AtomicBaseUnif.bv256) ())
      wf, h2qLt192, RInv, QPre, QPost, qB, hc, hRInv_of, hRInv_to,
      hQPre_cs, hQPre_tr, hQPost_cs, hQPost_tr }
  intro k hk tq hQin hArm
  rcases hArm with ⟨p, ⟨pub, m⟩, rOpt, rfl⟩ | ⟨p, rfl⟩
  · dsimp only [FsAuthHandleGoal]
    refine mkHandle5Arm_tr_substOK (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
      (adσ := .prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (bQ := (fig8SmCodec ℓ Pt).Q)
      (esT := TrEsRawT ℓ Pt) (q0T := TrQ0RawT ℓ Pt) (q1T := TrQ1RawT ℓ Pt) (q2T := TrQ2RawT ℓ Pt)
      (q3T := TrQ2RawT ℓ Pt) (q4T := .bool) (r0T := TrR0RawT ℓ Pt)
      (r1T := .prod (.prod .nat (.opt (.base .t))) (.base .ct)) (r2T := TrR2RawT ℓ Pt)
      (r3T := TrR2RawT ℓ Pt) (r4T := .opt (TrPsRawT ℓ Pt))
      (fsMultiBnd ℓ Pt C Dh encPt encT idOf lam qep' qR B0)
      (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      _ _ _ _ (idOf .A, idOf .B) (partyToBool p, ((lpubV (ℓ := ℓ) (Pt := Pt) pub, m), rOpt))
      (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1))
      (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k)
      (SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26)
        (48 * ℓ + 2 ^ 28 * (q + 2)) (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) xS ?_
    apply sWithFitsConseq
      (Qraw := TrQrawArm (w := w) (n := n) (q := q) (qep' := qep') k
        (.inl (.inl (.inl (.inl (p, (pub, m), rOpt))))))
    case hQ =>
      intro v ⟨hGs, hMb, hR, hSrc⟩ ⟨⟨_, hFitS⟩, hFitR⟩
      exact ⟨FsAuthReach.ofInv hFitS hFitR hGs hMb hR, hSrc⟩
    exact redFSAuth_tr_body_ok ctx hxS hk p pub m rOpt hQin
  · exact redFSAuth_cr_arm_body ctx (by dsimp only [ctx]; omega) hk p

@[expose] def FsAuthBext (ℓ w n q : ℕ) : FSHdrTag → ℕ
  | .cs => 68 * 2 ^ 12 + w + 6485
  | .tr | .ch => 6756 * ℓ + w + 2 ^ 32
  | .cr => 2 ^ 36 * (q + 2)
  | .dl | .ij => 400 * n + 10000 * ℓ + w + 2 ^ 32

@[expose] def FsAuthQPre {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} (Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0)
    (sIdx : ℕ) (g : FSHdrTag) (u : ℕ)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote) : Prop :=
  u < 2 * q ∧
  (x.1 = sIdx → Wd.q (.inr (.inr (toFsTag g))) x.2 ≤ FsAuthBext ℓ w n q g) ∧
  (x.1 ≠ sIdx → LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) g x.2)

@[expose] def FsAuthQPost {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (sIdx : ℕ) (g : FSHdrTag) (u : ℕ)
    (x : (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote)
    (y1 : ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) y1 ∧
  ((x.1 = sIdx ∧ fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr (toFsTag g))) x.2 y1) ∨
   (x.1 ≠ sIdx ∧ LocalRouterOut C encT (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) u g x.2 y1))

end TrCrDischarge

end Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr
