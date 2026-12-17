/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessRestRegimeRedFSAuthDlIjA  -- proof-setup: allow-public-import MsgOutOK, FsAuthStepBudget, and receive invariants appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst  -- proof-setup: allow-public-import redFSAuthDlIjRecvBOfCap and FsAuthHandleGoal appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK

/-!
# `#47 redFSAuth` Receive-Side Monadic Part B & `.dl`/`.ij` Closure (`Session/SessRestRegimeRedFSAuthDlIjB`)

**Not trusted.** Consolidated `fsRecv`, `vRecvC`, `commitEC`, `deliverEC`, `injectEC`,
`fsCertAns_{dl,ij}_bounds`, and polymorphic `redFSAuth_hDlIj_of_router` closing the `.dl`
and `.ij` arms of `#47 redFSAuth` using `ValFitsW`-free `MbHsInv`/`GsInv`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (RecvResult admissibleLastLeakGuesses healedByE maxAccGet maxAccSet maxN
  otherE pGet pSet posEpoch posIdx posTy validGuessE)
open CryptoGames.SM.Construction (Header bucketAuthCfgEC healEpoch)
open CryptoGames.SM.Engine (cAcceptE cChallContainsE cDeleteE cGsEpoch cGsMaxAcc cGsSetWin cGsSt
  cGsTL cGsTrans cGsTy cGsWin cMustBeCorrectE cRecMsg cRecPos cTrivialE commitEC deliverEC
  esAbort esG esH esMk esSetG esSetH esTy injectEC optNatLit vRecvC vpId vpMk vpRoot vpSetVR
  vpTcur vpTcurNat vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (Fig8G sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif Comp Env Expr IdKey PlainT Ty UniformSamplerTag Var
  atomicFig8Ops atomicSig fig8CtV fig8HdrT fig8SmCodec fsRecvStT fsRrDec fsaeadHeaderIface lctT
  lpubOfV lpubT partyToBool)

namespace Computational.Proofs.WordRAM.Session.SessRestRegimeRedFSAuthDlIjB

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsMultiBucketAuthCommitC
  fsMultiBucketAuthFsRecvC fsTransFilterBucketE fsTransFindBucketE hooksFSMultiBucketAuthC
  mbHsBook mbHsCache mbHsGetBookAt mbHsLfWin mbHsSessionsTbl mbHsSetBookAt mbHsSetLfWin
  mbHsTableTbl redFSAuthMultiBucketProg)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length encode_sum_inl
  encode_sum_inr)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr
  compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 evalEnvMap
  evalEnvMap_liftEnv1 evalEnvMap_liftEnvFst exprWk1 fsaeadMultiAtomicIface liftEnv1 liftEnvFst
  routerQueryMacro routerStTy toFsTag)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessRestRedFs (FsAnsPred FsBookEntRaw FsCacheEntRaw
  FsGsRaw FsHsRaw FsOO FsRecRaw FsRecvTupRaw FsSig FsSiteD FsTblEntRaw FsTransEntRaw FsVpRaw
  fsMapSamp mkFsBundle sBind sCaseOpt sCaseSum sIte sRet sRetSrc sWithFitsConseq)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsCertAns_sat_ofCapAndNat)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_ret)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (eval_maxAccSet_fst
  eval_maxAccSet_snd exprFitsW_cAcceptE exprFitsW_healedByE exprFitsW_leN exprFitsW_maxAccGet
  exprFitsW_minN exprFitsW_orE exprFitsW_pGet exprFitsW_pSet exprFitsW_posEq exprFitsW_sendsInE
  foldr_filter_length_le foldr_filter_mem)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_ite liftReE_letE liftReE_not liftReE_pair liftReE_some liftReE_tset)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (PrimQueryBnd fits_mono)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (liftReE_of_noOps)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly isWireOnly_liftEnv1
  isWireOnly_liftEnvFst noOpExpr noOpExpr_of_isWireOnly sessDynKit_ws_eq_6)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire (EnvOfHenv SubstSrcOK.caseOpt_src
  SubstSrcOK.ite_src SubstSrcOK.of_pre_le SubstSrcOK.ret_src SubstSrcOK.withValFitsW envMapOfHenv
  henv_after intro_henv1 intro_henvFst isWireOnly_wk_var0_snd primQueryBnd_fsQC)
open Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr (FsAuthHandleGoal FsAuthWd)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (FsMultiCkaRed RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst (redFSAuthDlIjRecvBOfCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (SrcROutOK encode_nat_length_le_of_lt_pow
  encode_option_some_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (FsAuthReach FsAuthStTy LocalRouterIn
  fig8Ct_in_unpack fsAuthCapIn fsAuthCapK isWireOnly_envTop3 mkHandle5Arm_dl_substOK
  mkHandle5Arm_ij_substOK)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterStInv le_maxWNat_of_fits
  maxWNat ofCaps wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SessRestRegimeRedFSAuthDlIjA (FsAuthStepBudget FsGsTy
  FsHsTy FsVpTy GsInv MbHsInv MsgOutOK VpInv cGsSetStP_vp_mem cInTransitE_fs_ok cpa_maxAccSet
  env_cons_eta env_cons_get_succ env_cons_get_zero env_eta2 env_eta3 eqMOp_deliver_ok
  evalEnvMap_liftEnv1_eq evalEnvMap_liftEnvFst_eq eval_cpa_and eval_cpa_bool eval_cpa_cGsFields
  eval_cpa_cGsMk eval_cpa_cGsSetStP eval_cpa_esMk eval_cpa_esSetG eval_cpa_esSetH eval_cpa_fst
  eval_cpa_inl eval_cpa_inr eval_cpa_ite eval_cpa_letE eval_cpa_lt eval_cpa_maxAccGet
  eval_cpa_maxN eval_cpa_nat eval_cpa_none eval_cpa_pGet eval_cpa_pSet eval_cpa_pair
  eval_cpa_snd eval_cpa_some eval_cpa_unit eval_cpa_v0 eval_cpa_v1 eval_cpa_v2 eval_cpa_v3
  eval_cpa_v4 eval_cpa_v5 eval_cpa_v6 eval_cpa_v7 eval_var0_snd_eq eval_wk1_var0_snd_eq
  eval_wk2_var0_snd_eq eval_wk3_var0_snd_eq exprFitsW_compile_wire exprFitsW_mbHsGetBookAt
  exprFitsW_validGuessE_tL fits_cpa_and fits_cpa_bool fits_cpa_cGsMk fits_cpa_fst fits_cpa_inl
  fits_cpa_inr fits_cpa_ite fits_cpa_letE fits_cpa_pair fits_cpa_snd fits_cpa_some fits_cpa_unit
  fits_cpa_v2 fits_cpa_var fsAuthStepBudget_of_fig8 fsBnd fsReceiveOp_ok fsRecvBudget
  fsRecv_cs_some_post fsRecv_lfWin_post fsTransFilterBucketE_ok isHonestHdrMultiBucketE_ok
  isWireOnly_exprWk1 matchedBucket_ok mbHsGetBookAt_eval_bounds msgOutOK_of_trans
  nodup_map_sum_update_le on_mkFsBundle query_router_fsBnd sessOK_noOp_const startRecvBudget
  vRecvStep1C_ok)

attribute [local irreducible]
  Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro

local macro "unroll_env" : tactic =>
  `(tactic| simp only [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq,
    eval_wk1_var0_snd_eq, eval_wk2_var0_snd_eq, eval_wk3_var0_snd_eq])
local macro "unroll_env_at" h:ident : tactic =>
  `(tactic| simp only [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq, eval_var0_snd_eq,
    eval_wk1_var0_snd_eq, eval_wk2_var0_snd_eq, eval_wk3_var0_snd_eq] at $h:ident)
local macro "cpa_eval" : tactic =>
  `(tactic| simp only [eval_cpa_pair, eval_cpa_fst, eval_cpa_snd, eval_cpa_some, eval_cpa_none,
    eval_cpa_inl, eval_cpa_inr, eval_cpa_unit, eval_cpa_bool, eval_cpa_nat, eval_cpa_lt,
    eval_cpa_ite, eval_cpa_and, eval_cpa_esMk, eval_cpa_esSetG, eval_cpa_esSetH,
    eval_cpa_cGsSetStP, eval_cpa_v0, eval_cpa_v1, eval_cpa_v2, eval_cpa_v3, eval_cpa_v4,
    eval_cpa_v5, eval_cpa_v6, eval_cpa_v7])
local macro "cpa_eval_at" h:ident : tactic =>
  `(tactic| simp only [eval_cpa_pair, eval_cpa_fst, eval_cpa_snd, eval_cpa_some, eval_cpa_none,
    eval_cpa_inl, eval_cpa_inr, eval_cpa_unit, eval_cpa_bool, eval_cpa_nat, eval_cpa_lt,
    eval_cpa_ite, eval_cpa_and, eval_cpa_esMk, eval_cpa_esSetG, eval_cpa_esSetH,
    eval_cpa_cGsSetStP, eval_cpa_v0, eval_cpa_v1, eval_cpa_v2, eval_cpa_v3, eval_cpa_v4,
    eval_cpa_v5, eval_cpa_v6, eval_cpa_v7] at $h:ident)
local macro "wire_ok" : tactic =>
  `(tactic| simp [esSetH, esMk, esG, esH, esAbort, pGet, cGsSt, cRecPos, otherE,
    isWireOnly, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6])

local notation "wk0" => isWireOnly_wk_var0_snd
local notation "wk1" => isWireOnly_exprWk1 isWireOnly_wk_var0_snd
local notation "wk2" => isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd)
local notation "wk3" =>
  isWireOnly_exprWk1 (isWireOnly_exprWk1 (isWireOnly_exprWk1 isWireOnly_wk_var0_snd))

private abbrev e1 {S : ReductionDsl.Sig} {a b : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: Γ)) := envHd (envTl ρ)
private abbrev e2 {S : ReductionDsl.Sig} {a b c : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: Γ)) := envHd (envTl (envTl ρ))
private abbrev e3 {S : ReductionDsl.Sig} {a b c d : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: Γ)) := envHd (envTl (envTl (envTl ρ)))
private abbrev e4 {S : ReductionDsl.Sig} {a b c d e : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: e :: Γ)) := envHd (envTl (envTl (envTl (envTl ρ))))
private abbrev e5 {S : ReductionDsl.Sig} {a b c d e f : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: e :: f :: Γ)) :=
  envHd (envTl (envTl (envTl (envTl (envTl ρ)))))
private abbrev e6 {S : ReductionDsl.Sig} {a b c d e f g : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: e :: f :: g :: Γ)) :=
  envHd (envTl (envTl (envTl (envTl (envTl (envTl ρ))))))
private abbrev e7 {S : ReductionDsl.Sig} {a b c d e f g h : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: e :: f :: g :: h :: Γ)) :=
  envHd (envTl (envTl (envTl (envTl (envTl (envTl (envTl ρ)))))))
private abbrev t4 {S : ReductionDsl.Sig} {a b c d : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: Γ)) := envTl (envTl (envTl (envTl ρ)))
private abbrev t6 {S : ReductionDsl.Sig} {a b c d e f : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: e :: f :: Γ)) :=
  envTl (envTl (envTl (envTl (envTl (envTl ρ)))))
private abbrev t7 {S : ReductionDsl.Sig} {a b c d e f g : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: b :: c :: d :: e :: f :: g :: Γ)) :=
  envTl (envTl (envTl (envTl (envTl (envTl (envTl ρ))))))

private abbrev sIdxCap (q qep' : ℕ) : ℕ := (q + 1) * (qep' + 2) + (q + 1) + 1
private abbrev idxCap (q : ℕ) : ℕ := max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
private abbrev MsgT (ℓ : ℕ) (Pt : Type) := (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ
private abbrev SendOK (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (m : MsgT ℓ Pt) : Prop :=
  (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ sessSendMaxF8 ℓ
private abbrev QEnc (ℓ n : ℕ) (b : Bytes) : Prop :=
  (BitCodec.encode b).length ≤ sessQueryMaxF8 ℓ n
private abbrev LctSat (w ℓ n : ℕ) (Pt : Type) [BitCodec Pt] :=
  Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n))
private abbrev Src26 (ℓ n q : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] :=
  SrcROutOK (ℓ := ℓ) (Pt := Pt)
    (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2))
private abbrev InrOutT (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))
private abbrev InrCtx (ℓ : ℕ) (Pt : Type) (Γ : List (Ty (FsSig ℓ Pt))) : List (Ty (FsSig ℓ Pt)) :=
  .prod .nat (.opt (.base .msg)) :: .sum .unit (.prod .nat (.opt (.base .msg))) ::
    .opt (.sum .unit (.prod .nat (.opt (.base .msg)))) ::
    .prod .bool (FsHsRaw ℓ Pt) :: .nat :: FsRecvTupRaw ℓ Pt :: Γ

/-! ## §1. `fsRecv`, `vRecvC`, & `commitEC` `SubstSrcOK` Certificates -/

section MonadicB

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
  {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}
  {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
  {QPre : (g : FSHdrTag) → ℕ →
    (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
  {QPost : (g : FSHdrTag) → ℕ →
    (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
    ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
  {qB : FSHdrTag → ℕ}

local notation "AFO" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FO(" B0 ")" => FsOO ℓ Pt C Dh encPt encT idOf lam B0
local notation "MCtx" => mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey)
local notation "MT(" t ")" => mapTy (fSortCKA ℓ Pt) t
local notation "RSt" => routerStTy ℓ Pt
local notation "RStD" => Ty.denote (routerStTy ℓ Pt)
local notation "RStI(" w "," u ")" => RouterStInv (fsAuthCapK ℓ) u (maxWNat w)
local notation "SOK" => SessOK w (aEnc ℓ Pt) Ans Wd
local notation "SSOK" => SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd
local notation "LReE" => liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation "Bnd(" qep' "," qR "," B0 ")" =>
  fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) qep' qR B0
local notation "MSamp(" qep' "," qR "," B0 ")" => fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0
local notation "RQImpl(" st "," la "," s "," qR ")" =>
  routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) st la s qR

attribute [local simp] env_cons_get_zero env_cons_get_succ

private theorem noOpE {qep' qR B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u} {P : Env Δ → Prop}
    {ι₁ : Type 0} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : ReductionDsl.Iface (FsSig ℓ Pt) T₁} {I₂ : ReductionDsl.Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [MT(I₁.smp.sDom s), .prod IdKey IdKey] MT(I₁.smp.sTy s))
    (queryM : (g : I₁.Tag) → Comp AFO I₂ [MT(I₁.dom g), .prod IdKey IdKey] MT(I₁.cod g))
    {t : Ty (FsSig ℓ Pt)} {Q : (MT(t)).denote → Prop}
    (e : Expr (FO(B0)) Γ t) (he : noOpExpr e = true)
    (hf : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) (evalEnvMap envMap ρ) →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) e) (evalEnvMap envMap ρ))
    (hq : ∀ ρ, P ρ → Q ((compilePureAuxExpr (Bnd(qep', qR, B0)) e).eval (evalEnvMap envMap ρ))) :
    SOK (fun ρ₀ => ∃ ρ, P ρ ∧ ρ₀ = evalEnvMap envMap ρ)
      (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) e))
      (fun _ v => Q v) 0 :=
  sessOK_noOp_const (qep' := qep') (qR := qR) sampM queryM e he hf hq

private theorem noOpE_triv {qep' qR B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    {Δ : List (Ty (atomicSig ℓ Pt))} {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    {P : Env Δ → Prop} {ι₁ : Type 0} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : ReductionDsl.Iface (FsSig ℓ Pt) T₁} {I₂ : ReductionDsl.Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [MT(I₁.smp.sDom s), .prod IdKey IdKey] MT(I₁.smp.sTy s))
    (queryM : (g : I₁.Tag) → Comp AFO I₂ [MT(I₁.dom g), .prod IdKey IdKey] MT(I₁.cod g))
    {t : Ty (FsSig ℓ Pt)} (e : Expr (FO(B0)) Γ t) (he : noOpExpr e = true)
    (hf : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) (evalEnvMap envMap ρ) →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) e) (evalEnvMap envMap ρ)) :
    SOK (fun ρ₀ => ∃ ρ, P ρ ∧ ρ₀ = evalEnvMap envMap ρ)
      (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) e))
      (fun _ _ => True) 0 :=
  noOpE (qep' := qep') (qR := qR) sampM queryM e he hf (fun _ _ => trivial)

private theorem noOpE_wire {qep' qR B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    {Δ : List (Ty (atomicSig ℓ Pt))} {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    {P : Env Δ → Prop} {ι₁ : Type 0} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : ReductionDsl.Iface (FsSig ℓ Pt) T₁} {I₂ : ReductionDsl.Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [MT(I₁.smp.sDom s), .prod IdKey IdKey] MT(I₁.smp.sTy s))
    (queryM : (g : I₁.Tag) → Comp AFO I₂ [MT(I₁.dom g), .prod IdKey IdKey] MT(I₁.cod g))
    {t : Ty (FsSig ℓ Pt)} {Q : (MT(t)).denote → Prop}
    (e : Expr (FO(B0)) Γ t) (hw : isWireOnly e = true)
    (hq : ∀ ρ, P ρ → Q ((compilePureAuxExpr (Bnd(qep', qR, B0)) e).eval (evalEnvMap envMap ρ))) :
    SOK (fun ρ₀ => ∃ ρ, P ρ ∧ ρ₀ = evalEnvMap envMap ρ)
      (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) e))
      (fun _ v => Q v) 0 :=
  noOpE (qep' := qep') (qR := qR) sampM queryM e (noOpExpr_of_isWireOnly _ hw)
    (fun ρ _ _ => exprFitsW_compile_wire (Bnd(qep', qR, B0)) e hw (evalEnvMap envMap ρ)) hq

private theorem liftReE_bool_triv {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (b : Bool) (B : ℕ) :
    SOK P (LReE (.bool b : Expr AFO Γ .bool)) (fun _ _ => True) B :=
  (liftReE_bool (enc := aEnc ℓ Pt) (A := Ans) (Wd := Wd) P b).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le B)

private theorem liftReE_ite_triv {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {B1 B2 B : ℕ}
    {c : Expr AFO Γ .bool} {e1 e2 : Expr AFO Γ t}
    (hc : SOK P (LReE c) (fun _ _ => True) B1)
    (h1 : SOK P (LReE e1) (fun _ _ => True) B2)
    (h2 : SOK P (LReE e2) (fun _ _ => True) B2) (hB : B1 + B2 ≤ B) :
    SOK P (LReE (.ite c e1 e2)) (fun _ _ => True) B :=
  (liftReE_ite hc h1 h2).conseq (fun _ h => h) (fun _ _ _ _ => trivial) hB

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem gsInv_vp_pGet {q qep' u : ℕ} {g : (FsGsTy ℓ Pt).denote}
    (hg : GsInv q qep' u g) (p : Bool) :
    VpInv q qep' u u (if p then g.1.2 else g.1.1) := by
  cases p <;> [exact hg.vp_ok _ (Or.inl rfl); exact hg.vp_ok _ (Or.inr rfl)]

/-- Bundled step-budget, primitive-query, and router-query contract shared across all
receive-side certificates (`fsRecv`, `vRecvC`, `deliverEC`, `injectEC`). -/
private structure DlIjCtx (n q qep' qR B0 sIdxTarget Bbv : ℕ) (stage la : Bool) (tL : Option ℕ)
    (idOf : Party → IdentityKey) (hw0 : 0 < w)
    (Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0)
    (Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0)
    (RInv : ℕ → RStD → Prop)
    (QPre : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop)
    (QPost : (g : FSHdrTag) → ℕ →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop)
    (qB : FSHdrTag → ℕ) where
  hb : FsAuthStepBudget w ℓ n q qep' tL
  hB0Eq : B0 = (q + 1) * (maxForwardJumps + 1)
  hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768
  qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd
  hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv
  hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdxTarget qR RInv QPre QPost qB
  hRInv_of : ∀ u ≤ 2 * q, ∀ r, RStI(w, u) r → RInv u r
  hRInv_to : ∀ u ≤ 2 * q, ∀ r, RInv u r → RStI(w, u) r
  hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit, x.1 ≤ sIdxCap q qep' → QPre .cs u x
  hQPre_dl : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .dl).denote,
    x.1 ≤ sIdxCap q qep' → Fits w x.2.1.1 → QEnc ℓ n x.2.2.2.1.1 →
    LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl x.2 → QPre .dl u x
  hQPre_ij : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .ij).denote,
    x.1 ≤ sIdxCap q qep' → Fits w x.2.1.1 → QEnc ℓ n x.2.2.2.1.1 →
    LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .ij x.2 → QPre .ij u x
  hQPost_dl : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .dl).denote) y1,
    QEnc ℓ n x.2.2.2.1.1 → QPost .dl u x y1 →
    ∀ idx mo, y1 = some (.inr (idx, mo)) →
      idx ≤ idxCap q ∧ (∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg)
  hQPost_ij : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .ij).denote) y1,
    QEnc ℓ n x.2.2.2.1.1 → QPost .ij u x y1 →
    ∀ idx mo, y1 = some (.inr (idx, mo)) →
      idx ≤ idxCap q ∧ (∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg)

private theorem ser_len_of_sessQueryMaxF8 {ℓ n : ℕ} (ser : Bytes)
    (hser : QEnc ℓ n ser) : ser.length ≤ n + 4 * ℓ + 2 ^ 20 := by
  dsimp only [QEnc] at hser; rw [bv8List_encode_length] at hser
  dsimp only [sessQueryMaxF8] at hser; omega

private abbrev InrOutOK (ℓ n q qep' : ℕ) (Pt : Type) [BitCodec Pt]
    (vOut : Option (Option (((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ) ×
      (ℕ × MsgT ℓ Pt)))) : Prop :=
  ∀ v' idx mOut, vOut = some (some (v', (idx, mOut))) →
    idx ≤ idxCap q ∧ MsgOutOK ℓ n Pt mOut ∧
    (∀ sIdx'', v' = .inr sIdx'' → sIdx'' ≤ sIdxCap q qep') ∧
    (∀ rs', v' = .inl rs' → False)

private abbrev fsRecvOutE {B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))} :
    Expr (FO(B0)) (InrCtx ℓ Pt Γ) (InrOutT ℓ Pt) :=
  .caseOpt (.snd .v0) (.caseOpt (.snd (.snd (.snd (.snd (.snd (.snd .v5))))))
      .none (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) (cRecMsg .v0))))))
    (.some (.some (.pair (.inr .v5) (.pair (.fst .v1) .v0))))

private abbrev fsRecvStep4MbHsE {B0 : ℕ} (q : ℕ) {Γ : List (Ty (FsSig ℓ Pt))} :
    Expr (FO(B0)) (InrCtx ℓ Pt Γ) (FsHsRaw ℓ Pt) :=
  mbHsSetBookAt (.snd .v3) .v4 (.pair (.fst (mbHsGetBookAt (.snd .v3) .v4))
    (.pair (.fst (.snd (mbHsGetBookAt (.snd .v3) .v4)))
      (fsTransFilterBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.snd .v3) .v4)))
        (.caseOpt (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.fst .v5) .v4)))
            (.pair (.fst (.snd (.snd (.snd (.snd .v5)))))
              (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))
          (.fst .v0) (.fst .v0)))))

private abbrev envInrOf {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u) :=
  liftEnv1 (a := MT((.prod .nat (.opt (.base .msg)) : Ty (FsSig ℓ Pt))))
    (liftEnv1 (a := MT((.sum .unit (.prod .nat (.opt (.base .msg))) : Ty (FsSig ℓ Pt))))
      (liftEnvFst (a := MT((.opt (.sum .unit (.prod .nat (.opt (.base .msg)))) : Ty (FsSig ℓ Pt))))
        (rStTy := RSt)
        (liftEnvFst (a := MT((.prod .bool (FsHsRaw ℓ Pt) : Ty (FsSig ℓ Pt)))) (rStTy := RSt)
          (liftEnv1 (a := MT((.nat : Ty (FsSig ℓ Pt))))
            (liftEnvFst (a := MT(FsRecvTupRaw ℓ Pt)) (rStTy := RSt) envMap)))))

omit [BitCodec Pt] [SampleableType Pt] in
private theorem evalEnvMap_envInrOf {Γ : List (Ty (FsSig ℓ Pt))}
    {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u) (ρ6) :
    evalEnvMap (envInrOf envMap) ρ6 =
      .cons (envHd ρ6) (.cons (e1 ρ6) (.cons (e2 ρ6).1 (.cons (e3 ρ6).1
        (.cons (e4 ρ6) (.cons (e5 ρ6).1 (evalEnvMap envMap (t6 ρ6))))))) := by
  dsimp only [envInrOf]; unroll_env

private abbrev FsInrPre (w n q qep' used : ℕ) {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ2 : Env (MT((.nat : Ty (FsSig ℓ Pt))) :: .prod (MT(FsRecvTupRaw ℓ Pt)) RSt :: Δ)) : Prop :=
  let sIdx' := envHd ρ2; let tup := (e1 ρ2).1
  MbHsInv q qep' (used + 1) (used + 1) used tup.1 ∧
  (∀ x, tup.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
  sIdx' ≤ sIdxCap q qep' ∧ Fits w tup.2.2.2.2.1.1 ∧
  QEnc ℓ n tup.2.2.2.2.2.1.2.1.1 ∧ LctSat w ℓ n Pt tup.2.2.2.2.2.1 ∧
  (∀ r, tup.2.2.2.2.2.2 = some r → SendOK ℓ r.2.1) ∧ RStI(w, 2 * used) (e1 ρ2).2

private abbrev FsAfter1Pre (w n q qep' used : ℕ) {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ3 : Env (.prod (MT((.prod .bool (FsHsRaw ℓ Pt) : Ty (FsSig ℓ Pt)))) RSt ::
      MT((.nat : Ty (FsSig ℓ Pt))) :: .prod (MT(FsRecvTupRaw ℓ Pt)) RSt :: Δ)) : Prop :=
  let tup := (e2 ρ3).1
  MbHsInv q qep' (used + 1) (used + 1) used tup.1 ∧
  MbHsInv q qep' (used + 1) (used + 1) used (envHd ρ3).1.2 ∧
  RStI(w, 2 * used + 1) (envHd ρ3).2 ∧ e1 ρ3 ≤ sIdxCap q qep' ∧ Fits w tup.2.2.2.2.1.1 ∧
  QEnc ℓ n tup.2.2.2.2.2.1.2.1.1 ∧ LctSat w ℓ n Pt tup.2.2.2.2.2.1 ∧
  (∀ r, tup.2.2.2.2.2.2 = some r → SendOK ℓ r.2.1)

private abbrev FsAfter2Pre (w n q qep' used : ℕ) {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ6 : Env (MT((.prod .nat (.opt (.base .msg)) : Ty (FsSig ℓ Pt))) ::
      MT((.sum .unit (.prod .nat (.opt (.base .msg))) : Ty (FsSig ℓ Pt))) ::
      .prod (MT((.opt (.sum .unit (.prod .nat (.opt (.base .msg)))) : Ty (FsSig ℓ Pt)))) RSt ::
      .prod (MT((.prod .bool (FsHsRaw ℓ Pt) : Ty (FsSig ℓ Pt)))) RSt ::
      MT((.nat : Ty (FsSig ℓ Pt))) :: .prod (MT(FsRecvTupRaw ℓ Pt)) RSt :: Δ)) : Prop :=
  let tup := (e5 ρ6).1
  MbHsInv q qep' (used + 1) (used + 1) used tup.1 ∧
  MbHsInv q qep' (used + 1) (used + 1) used (e3 ρ6).1.2 ∧
  RStI(w, 2 * (used + 1)) (e2 ρ6).2 ∧ e4 ρ6 ≤ sIdxCap q qep' ∧
  QEnc ℓ n tup.2.2.2.2.2.1.2.1.1 ∧ (envHd ρ6).1 ≤ idxCap q ∧
  (∀ msg, (envHd ρ6).2 = some msg → MsgOutOK ℓ n Pt msg) ∧
  (∀ r, tup.2.2.2.2.2.2 = some r → SendOK ℓ r.2.1)

private abbrev deliverBudget (n q used Bbv : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (qB : FSHdrTag → ℕ) : ℕ :=
  used * (qb.qPtEq + 370000000) + (startRecvBudget q Bbv qb + fsRecvBudget n used qb qB) +
    (1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000)

private abbrev injectBudget (n q used Bbv : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (qB : FSHdrTag → ℕ) : ℕ :=
  used * (qb.qPtEq + 370000000) + (startRecvBudget q Bbv qb + fsRecvBudget n used qb qB)

section WithCtx

variable {n q qep' qR B0 sIdxTarget Bbv : ℕ} {stage la gMain par : Bool} {tL : Option ℕ}

local notation "DCtx" =>
  DlIjCtx n q qep' qR B0 sIdxTarget Bbv stage la tL idOf hw0 Ans Wd RInv QPre QPost qB
local notation "NOp(" g0 "," m0 "," p0 "," t0 "," q0 ")" =>
  noOpE (idOf := idOf) (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) (B0 := B0)
    (Γ := g0) (envMap := m0) (P := p0) (t := t0) (Q := q0)
local notation "NOpT(" g0 "," m0 "," p0 ")" =>
  noOpE_triv (idOf := idOf) (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) (B0 := B0)
    (Γ := g0) (envMap := m0) (P := p0)
local notation "NOpW(" g0 "," m0 "," p0 "," q0 ")" =>
  noOpE_wire (idOf := idOf) (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) (B0 := B0)
    (Γ := g0) (envMap := m0) (P := p0) (Q := q0)
local notation "Bnd" => Bnd(qep', qR, B0)
local notation "MSamp" => MSamp(qep', qR, B0)
local notation "RQImpl" => RQImpl(stage, la, sIdxTarget, qR)

private theorem fsRecv_inr_outE_eval {Γ : List (Ty (FsSig ℓ Pt))}
    (msgIdx : ℕ) (mo' : Option (MsgT ℓ Pt))
    (v1 : Unit ⊕ (ℕ × Option (MsgT ℓ Pt))) (v2 : Option (Unit ⊕ (ℕ × Option (MsgT ℓ Pt))))
    (v3 : Bool × (FsHsTy ℓ Pt).denote) (sIdx' : ℕ)
    (hsIdx : sIdx' ≤ sIdxCap q qep') (hIdxB : msgIdx ≤ idxCap q)
    (hMoPost : ∀ msg, mo' = some msg → MsgOutOK ℓ n Pt msg)
    (tup : (MT(FsRecvTupRaw ℓ Pt)).denote) (ρ_rest : Env (MCtx Γ))
    (hrec : ∀ r, tup.2.2.2.2.2.2 = some r → SendOK ℓ r.2.1) :
    InrOutOK ℓ n q qep' Pt ((compilePureAuxExpr Bnd (fsRecvOutE (B0 := B0) (Γ := Γ))).eval
      (.cons (msgIdx, mo') (.cons v1 (.cons v2 (.cons v3 (.cons sIdx' (.cons tup ρ_rest))))))) := by
  intro v' idx mOut hOutEq
  cases hMo : mo' with
  | none => cases hRec : tup.2.2.2.2.2.2 with
    | none =>
      simp [hMo, hRec, compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux,
        Expr.eval, Expr.v0, Expr.v1, Expr.v5] at hOutEq
    | some r =>
      have hrecR := hrec r hRec
      simp [hMo, hRec, cRecMsg, compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux,
        Expr.eval, Expr.v0, Expr.v1, Expr.v5] at hOutEq
      obtain ⟨rfl, rfl, rfl⟩ := hOutEq
      exact ⟨hIdxB, msgOutOK_of_trans hrecR,
        fun _ hs => by cases hs; exact hsIdx, fun _ hs => nomatch hs⟩
  | some msg =>
    have hMoM := hMoPost msg hMo
    simp [hMo, compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux,
      Expr.eval, Expr.v0, Expr.v1, Expr.v5] at hOutEq
    obtain ⟨rfl, rfl, rfl⟩ := hOutEq
    exact ⟨hIdxB, hMoM, fun _ hs => by cases hs; exact hsIdx, fun _ hs => nomatch hs⟩

private theorem fsRecv_inr_step4_trs' {used : ℕ} (ctx : DCtx)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    {ι₁ : Type 0} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : ReductionDsl.Iface (FsSig ℓ Pt) T₁} {I₂ : ReductionDsl.Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [MT(I₁.smp.sDom s), .prod IdKey IdKey] MT(I₁.smp.sTy s))
    (queryM : (g : I₁.Tag) → Comp AFO I₂ [MT(I₁.dom g), .prod IdKey IdKey] MT(I₁.cod g)) :
    let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    let inrCtx := InrCtx ℓ Pt Γ
    let dropE : Expr (FO(B0)) inrCtx .nat :=
      .caseOpt (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.fst .v5) .v4)))
        (.pair (.fst (.snd (.snd (.snd (.snd .v5)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))))) (.fst .v0) (.fst .v0)
    SOK (fun ρ₀ => ∃ ρ6, FsAfter2Pre w n q qep' used ρ6 ∧ ρ₀ = evalEnvMap (envInrOf envMap) ρ6)
      (LReE (compilePureAuxExpr M₀ (fsTransFilterBucketE (q + 1)
        (.snd (.snd (mbHsGetBookAt (.snd .v3) .v4))) dropE)))
      (fun _ (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        l.length ≤ used + 1 ∧ ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
      (used * (ctx.qb.qPtEq + 370000000)) := by
  intro M₀ inrCtx dropE
  let envInr := envInrOf envMap
  let P2 := FsAfter2Pre w n q qep' used (Δ := Δ); let bFind := used * (ctx.qb.qPtEq + 370000000)
  have hEnvInr := evalEnvMap_envInrOf envMap
  have hTrs1 := NOp(inrCtx, envInr, P2, .list (FsTransEntRaw ℓ Pt),
      fun (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        l.length ≤ used + 1 ∧ ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
    sampM queryM (.snd (.snd (mbHsGetBookAt (.snd .v3) .v4))) rfl
    (fun ρ6 _ _ => exprFitsW_mbHsGetBookAt (w := w) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (idOf := idOf) (lam := lam) (qep' := qep') (qR := qR) (B0 := B0)
      (Γ := inrCtx) (.snd .v3) .v4 rfl rfl (evalEnvMap envInr ρ6))
    (fun ρ6 hp6 =>
      let h := mbHsGetBookAt_eval_bounds (idOf := idOf) (qep' := qep') (qR := qR) (B0 := B0)
        (Γ := inrCtx) (.snd .v3) .v4 (evalEnvMap envInr ρ6)
        (by rw [hEnvInr ρ6, eval_cpa_snd, eval_cpa_v3]; exact hp6.2.1)
      ⟨h.2.1.trans (Nat.le_succ _), h.2.2⟩)
  have hMatched := matchedBucket_ok (idOf := idOf) (Ans := Ans) (Wd := Wd)
    (qep' := qep') (qR := qR) (B0 := B0)
    (uTbl := used + 1) (uSess := used + 1) (uBk := used) (Γ := inrCtx) (envMap := envInr)
    (P := P2) sampM queryM ctx.hb ctx.qb (.fst .v5) .v4
    (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))
    rfl rfl rfl rfl
    (fun ρ6 hp6 => by rw [hEnvInr ρ6, eval_cpa_fst, eval_cpa_v5]; exact hp6.1)
    (fun ρ6 hp6 => by
      rw [hEnvInr ρ6, eval_cpa_fst, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd,
        eval_cpa_snd, eval_cpa_snd, eval_cpa_v5]
      exact ser_len_of_sessQueryMaxF8 _ hp6.2.2.2.2.1)
  have hDrop : SOK (fun ρ₀ => ∃ ρ6, P2 ρ6 ∧ ρ₀ = evalEnvMap envInr ρ6)
      (LReE (compilePureAuxExpr M₀ dropE)) (fun _ _ => True) bFind :=
    (liftReE_caseOpt hMatched (Qa := fun _ _ => True) (Q := fun _ _ => True) (fun _ _ _ _ => trivial)
      (liftReE_of_noOps (compilePureAuxExpr M₀ (.fst .v0 : Expr _ inrCtx .nat))
        trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (liftReE_of_noOps (compilePureAuxExpr M₀ (.fst .v0 : Expr _ (FsTransEntRaw ℓ Pt :: inrCtx) .nat))
        trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero bFind).le
  exact fsTransFilterBucketE_ok (B0 := B0) (uBk := used + 1) (Bdrop := bFind) (Γ := inrCtx)
    ctx.hb (.snd (.snd (mbHsGetBookAt (.snd .v3) .v4))) dropE hTrs1 hDrop

private theorem fsRecv_inr_step4_bkNew {used : ℕ} (ctx : DCtx)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    {ι₁ : Type 0} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : ReductionDsl.Iface (FsSig ℓ Pt) T₁} {I₂ : ReductionDsl.Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [MT(I₁.smp.sDom s), .prod IdKey IdKey] MT(I₁.smp.sTy s))
    (queryM : (g : I₁.Tag) → Comp AFO I₂ [MT(I₁.dom g), .prod IdKey IdKey] MT(I₁.cod g)) :
    let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    let inrCtx := InrCtx ℓ Pt Γ
    let dropE : Expr (FO(B0)) inrCtx .nat :=
      .caseOpt (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.fst .v5) .v4)))
        (.pair (.fst (.snd (.snd (.snd (.snd .v5)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v5)))))))) (.fst .v0) (.fst .v0)
    SOK (fun ρ₀ => ∃ ρ6, FsAfter2Pre w n q qep' used ρ6 ∧ ρ₀ = evalEnvMap (envInrOf envMap) ρ6)
      (LReE (compilePureAuxExpr M₀ (.tset (mbHsBook (.snd .v3)) .v4
        (.some (.pair (.fst (mbHsGetBookAt (.snd .v3) .v4))
          (.pair (.fst (.snd (mbHsGetBookAt (.snd .v3) .v4)))
            (fsTransFilterBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.snd .v3) .v4))) dropE)))))))
      (fun _ bkTbl' => ∀ s bk, bkTbl' s = some bk → bk.2.1 ≤ used + 1 ∧ bk.2.2.length ≤ used + 1 ∧
        ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
      (used * (ctx.qb.qPtEq + 370000000)) := by
  intro M₀ inrCtx dropE
  let envInr := envInrOf envMap; let P2 := FsAfter2Pre w n q qep' used (Δ := Δ)
  have hEnvInr := evalEnvMap_envInrOf envMap
  have hBkFit : ∀ ρ6, exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr (Bnd(qep', qR, B0)) (mbHsGetBookAt (.snd .v3) .v4 : Expr _ inrCtx _))
      (evalEnvMap envInr ρ6) := fun ρ6 =>
    exprFitsW_mbHsGetBookAt (w := w) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) (qep' := qep') (qR := qR) (B0 := B0)
      (Γ := inrCtx) (.snd .v3) .v4 rfl rfl (evalEnvMap envInr ρ6)
  have hBkTbl := NOp(inrCtx, envInr, P2, .tbl (.opt (FsBookEntRaw ℓ Pt)),
      fun bkt => ∀ s bk, bkt s = some bk → bk.2.1 ≤ used + 1 ∧ bk.2.2.length ≤ used + 1 ∧
        ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
    sampM queryM (mbHsBook (.snd .v3)) rfl (fun _ _ _ => trivial) (fun ρ6 hp6 s bk (hbk : _ = some bk) => by
      dsimp only [mbHsBook] at hbk
      rw [hEnvInr ρ6, eval_cpa_fst, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_snd, eval_cpa_v3] at hbk
      obtain ⟨b1, b2, b3⟩ := hp6.2.1.book_ok s bk hbk
      exact ⟨b1.trans (Nat.le_succ _), b2.trans (Nat.le_succ _), b3⟩)
  have hCnt := NOp(inrCtx, envInr, P2, .nat, fun c => c ≤ used + 1)
    sampM queryM (.fst (.snd (mbHsGetBookAt (.snd .v3) .v4))) rfl (fun ρ6 _ _ => hBkFit ρ6)
    (fun ρ6 hp6 =>
      (mbHsGetBookAt_eval_bounds (idOf := idOf) (qep' := qep') (qR := qR) (B0 := B0)
        (Γ := inrCtx) (.snd .v3) .v4 (evalEnvMap envInr ρ6)
        (by rw [hEnvInr ρ6, eval_cpa_snd, eval_cpa_v3]; exact hp6.2.1)).1.trans (Nat.le_succ _))
  have hTrs' := fsRecv_inr_step4_trs' (used := used) (envMap := envMap) ctx sampM queryM
  exact (liftReE_tset hBkTbl
      (NOpT(inrCtx, envInr, P2) sampM queryM .v4 rfl fun _ _ _ => trivial)
      (liftReE_some (liftReE_pair
        (NOpT(inrCtx, envInr, P2) sampM queryM
          (.fst (mbHsGetBookAt (.snd .v3) .v4)) rfl fun ρ6 _ _ => hBkFit ρ6)
        (liftReE_pair hCnt hTrs')))).conseq
    (fun _ h => h)
    (fun _ bkTbl' _ ⟨tbl0, idx0, optEnt, htbl0, _, ⟨ent, ⟨_, hcnt, hlen, hel⟩, hsome⟩, hset⟩ => by
      subst hset hsome; intro s bk hbk; by_cases hs : s = idx0
      · subst hs; rw [Function.update_self] at hbk; cases hbk; exact ⟨hcnt, hlen, hel⟩
      · rw [Function.update_of_ne hs] at hbk; exact htbl0 s bk hbk) (by omega)

private theorem fsRecv_inr_step4_mbHs {used : ℕ} (ctx : DCtx)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    {ι₁ : Type 0} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : ReductionDsl.Iface (FsSig ℓ Pt) T₁} {I₂ : ReductionDsl.Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [MT(I₁.smp.sDom s), .prod IdKey IdKey] MT(I₁.smp.sTy s))
    (queryM : (g : I₁.Tag) → Comp AFO I₂ [MT(I₁.dom g), .prod IdKey IdKey] MT(I₁.cod g)) :
    let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SOK (fun ρ₀ => ∃ ρ6, FsAfter2Pre w n q qep' used ρ6 ∧ ρ₀ = evalEnvMap (envInrOf envMap) ρ6)
      (LReE (compilePureAuxExpr M₀ (fsRecvStep4MbHsE (B0 := B0) q (Γ := Γ))))
      (fun _ h => MbHsInv q qep' (used + 1) (used + 1) (used + 1) h)
      (used * (ctx.qb.qPtEq + 370000000)) := by
  intro M₀
  let inrCtx := InrCtx ℓ Pt Γ; let envInr := envInrOf envMap
  let P2 := FsAfter2Pre w n q qep' used (Δ := Δ)
  have hEnvInr := evalEnvMap_envInrOf envMap
  have hCa := NOp(inrCtx, envInr, P2, .tbl (.opt (FsCacheEntRaw ℓ Pt)),
      fun c => ∀ e ce sIdx, c e = some ce → ce.2.2.2 = some sIdx → sIdx ≤ sIdxCap q qep')
    sampM queryM (mbHsCache (.snd .v3)) rfl (fun _ _ _ => trivial) (fun ρ6 hp6 => by
      dsimp only [mbHsCache]; rw [hEnvInr ρ6]; cpa_eval; exact hp6.2.1.cache_ok)
  have hTb := NOp(inrCtx, envInr, P2, .tbl (.list (FsTblEntRaw ℓ Pt)), fun tb => ∀ e, (tb e).length ≤ (used + 1) + 1)
    sampM queryM (mbHsTableTbl (.snd .v3)) rfl (fun _ _ _ => trivial) (fun ρ6 hp6 => by
      dsimp only [mbHsTableTbl]; rw [hEnvInr ρ6]; cpa_eval; exact hp6.2.1.tbl_len)
  have hSe := NOp(inrCtx, envInr, P2, .tbl (.list (.base .i)), fun se => ∀ e, (se e).length ≤ (used + 1) + 1)
    sampM queryM (mbHsSessionsTbl (.snd .v3)) rfl (fun _ _ _ => trivial) (fun ρ6 hp6 => by
      dsimp only [mbHsSessionsTbl]; rw [hEnvInr ρ6]; cpa_eval; exact hp6.2.1.sess_len)
  have hBkNew := fsRecv_inr_step4_bkNew (used := used) (envMap := envMap) ctx sampM queryM
  exact (liftReE_pair hCa (liftReE_pair hTb (liftReE_pair hSe (liftReE_pair hBkNew
    (NOpT(inrCtx, envInr, P2) sampM queryM
      (mbHsLfWin (.snd .v3)) rfl fun _ _ _ => trivial))))).conseq
    (fun _ h => h) (fun _ _ _ ⟨hca, htb, hse, hbk, _⟩ => ⟨hca, htb, hse, hbk⟩) (by omega)

private theorem fsRecv_inr_step4_ok {used : ℕ} (ctx : DCtx)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) :
    SSOK Bnd MSamp RQImpl (Γ := InrCtx ℓ Pt Γ) (t := .prod (InrOutT ℓ Pt) (FsHsRaw ℓ Pt))
      (envInrOf envMap) (exprWk1 (exprWk1 (.snd (.var .zero)))) (FsAfter2Pre w n q qep' used)
      (.ret (.pair (fsRecvOutE (B0 := B0)) (fsRecvStep4MbHsE (B0 := B0) q)))
      (fun _ yh => MbHsInv q qep' (used + 1) (used + 1) (used + 1) yh.1.2 ∧
        RStI(w, 2 * (used + 1)) yh.2 ∧ InrOutOK ℓ n q qep' Pt yh.1.1)
      (used * (ctx.qb.qPtEq + 370000000)) := by
  let inrCtx := InrCtx ℓ Pt Γ; let envInr := envInrOf envMap
  let henvInr : ∀ ⦃u⦄ (v : Var (MCtx inrCtx) u), isWireOnly (envInr v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv)))))
  let P2 : EnvOfHenv henvInr → Prop := FsAfter2Pre w n q qep' used (Δ := Δ)
  have hEnvInr := evalEnvMap_envInrOf envMap
  refine SubstSrcOK.ret_src (M := Bnd) (Γ := inrCtx) (t := .prod (InrOutT ℓ Pt) (FsHsRaw ℓ Pt))
    (P₀ := fun ρ₀ => ∃ ρ6, P2 ρ6 ∧ ρ₀ = evalEnvMap envInr ρ6)
    (Q₀ := fun _ y1 => MbHsInv q qep' (used + 1) (used + 1) (used + 1) y1.2 ∧
      InrOutOK ℓ n q qep' Pt y1.1)
    henvInr wk2 ?_ (fun ρ6 hp6 => ⟨ρ6, hp6, rfl⟩)
    (fun ρ6 _ hp6 ⟨hh', hout⟩ => by rw [eval_wk2_var0_snd_eq]; exact ⟨hh', hp6.2.2.1, hout⟩)
  refine on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => ?_
  have hOut := NOpW(inrCtx, envInr, P2, InrOutOK ℓ n q qep' Pt)
    sampM queryM (fsRecvOutE (B0 := B0)) rfl
    (fun ρ6 hp6 v' idx mOut hOutEq => by
      obtain ⟨_, _, _, hsIdx, _, hIdxB, hMoPost, hrec⟩ := hp6; rw [hEnvInr ρ6] at hOutEq
      exact fsRecv_inr_outE_eval (qep' := qep') (qR := qR) (B0 := B0) (Γ := Γ)
        (envHd ρ6).1 (envHd ρ6).2 (e1 ρ6) (e2 ρ6).1 (e3 ρ6).1 (e4 ρ6)
        hsIdx hIdxB hMoPost (e5 ρ6).1 (evalEnvMap envMap (t6 ρ6)) hrec v' idx mOut hOutEq)
  exact (liftReE_pair hOut (fsRecv_inr_step4_mbHs ctx sampM queryM)).conseq
    (fun _ h => h) (fun _ _ _ ⟨hout, hmb⟩ => ⟨hmb, hout⟩) (Nat.zero_add _).le

private theorem fsRecv_inr_step1_ok {used : ℕ} (ctx : DCtx) (hused : used < q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) :
    let rCtx : List (Ty (FsSig ℓ Pt)) := .nat :: FsRecvTupRaw ℓ Pt :: Γ
    let envR := liftEnv1 (a := MT((.nat : Ty (FsSig ℓ Pt))))
      (liftEnvFst (a := MT(FsRecvTupRaw ℓ Pt)) (rStTy := RSt) envMap)
    let bFind := used * (ctx.qb.qPtEq + 370000000)
    SSOK Bnd MSamp RQImpl (Γ := rCtx) envR (exprWk1 (.snd (.var .zero)))
      (FsInrPre w n q qep' used)
      (.caseOpt (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.fst .v1) .v0)))
          (.pair (.fst (.snd (.snd (.snd (.snd .v1)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))))
        (.ite (.and (.not (healedByE (cGsTL (.fst (.snd .v1))) (2 + 1) (.fst (.snd (.snd .v1)))))
            (.not (.fst (mbHsGetBookAt (.fst .v1) .v0))))
          (.bind (.query FSHdrTag.cs (.pair .v0 .unit))
            (.caseOpt .v0 (.ret (.pair (.bool false) (.fst .v2)))
              (.ret (.pair (.bool true)
                (mbHsSetBookAt (.fst .v3) .v2 (.pair (.bool true) (.snd (mbHsGetBookAt (.fst .v3) .v2))))))))
          (.ret (.pair (.bool true) (.fst .v1))))
        (.ret (.pair (.bool true) (.fst .v2))))
      (fun _ yh => MbHsInv q qep' (used + 1) (used + 1) used yh.1.2 ∧
        RStI(w, 2 * used + 1) yh.2) (bFind + max (qB .cs) 0) := by
  intro rCtx envR bFind
  let henvR : ∀ ⦃u⦄ (v : Var (MCtx rCtx) u), isWireOnly (envR v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv)
  refine SubstSrcOK.caseOpt_src (M := Bnd) (Γ := rCtx) (a := FsTransEntRaw ℓ Pt)
    (Be := bFind) (Bn := qB .cs) (Bs := 0) henvR
    (P₀ := fun ρ₀ => ∃ ρ2, FsInrPre w n q qep' used ρ2 ∧ ρ₀ = evalEnvMap (envMapOfHenv henvR) ρ2)
    (Qe₀ := fun _ _ => True) (Qe := fun _ _ => True)
    (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM =>
      matchedBucket_ok (qep' := qep') (qR := qR) (uTbl := used + 1) (uSess := used + 1) (uBk := used)
        (Γ := rCtx) (envMap := envMapOfHenv henvR) (P := FsInrPre w n q qep' used)
        sampM queryM ctx.hb ctx.qb (.fst .v1) .v0 (.fst (.snd (.snd (.snd (.snd .v1)))))
        (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) rfl rfl rfl rfl
        (fun ρ2 hp2 => by dsimp only [envMapOfHenv, envR]; unroll_env; cpa_eval; exact hp2.1)
        (fun ρ2 hp2 => by
          dsimp only [envMapOfHenv, envR]; unroll_env; cpa_eval
          exact ser_len_of_sessQueryMaxF8 _ hp2.2.2.2.2.1))
    (fun ρ2 hp2 => ⟨ρ2, hp2, rfl⟩) (fun _ _ _ _ => trivial) ?_
    (sRet (isWireOnly_liftEnv1 henvR) wk2 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ3 hp3 => by
      rw [env_eta3 ρ3]
      exact ⟨hp3.1.1, hp3.1.2.2.2.2.2.2.2.mono le_rfl (Nat.le_succ _) le_rfl⟩))
  refine sIte (Bc := qB .cs) (Bd := 0) henvR rfl
    (fun ρ2 hp2 _ =>
      ⟨exprFitsW_healedByE trivial trivial fun x hx => by
          dsimp only [envMapOfHenv, envR] at hx
          rw [evalEnvMap_liftEnv1_eq, evalEnvMap_liftEnvFst_eq] at hx
          exact ⟨ctx.hb.wf.fit3, fits_mono (Nat.add_le_add_right (hp2.1.2.1 x hx) 3) ctx.hb.wf.fitQep2⟩,
       exprFitsW_mbHsGetBookAt (idOf := idOf) (qep' := qep') (qR := qR) (B0 := B0)
         (.fst .v1) .v0 rfl rfl (evalEnvMap _ ρ2)⟩)
    ?_ (sRet henvR wk1 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ2 hp2 => by
      dsimp only [envMapOfHenv, envR]; unroll_env; cpa_eval
      exact ⟨hp2.1.1.1, hp2.1.1.2.2.2.2.2.2.2.mono le_rfl (Nat.le_succ _) le_rfl⟩))
    (Nat.max_eq_left (Nat.zero_le _)).le
  apply SubstSrcOK.of_pre_le (FsInrPre w n q qep' used) (fun _ hp2 => hp2.1.1) le_rfl
  have hCsQ := query_router_fsBnd (qep' := qep') (B0 := B0) ctx.hc .cs (2 * used)
    (Γ := rCtx) envR (exprWk1 (.snd (.var .zero))) (.pair .v0 .unit) henvR rfl wk1
    (P := FsInrPre w n q qep' used) (Q := fun _ y => RStI(w, 2 * used + 1) y.2)
    (fun ρ2 hp2 => by
      dsimp only [envR]; unroll_env; cpa_eval
      exact ⟨ctx.hQPre_cs (2 * used) (by omega) (envHd ρ2, ()) hp2.2.2.1,
        ctx.hRInv_of (2 * used) (by omega) (e1 ρ2).2 hp2.2.2.2.2.2.2.2⟩)
    (fun _ y _ _ hri => ctx.hRInv_to (2 * used + 1) (by omega) y.2 hri)
  refine sBind (Bk := 0) hCsQ ?_ (Nat.add_zero _).le
  have henvCs := henv_after hCsQ henvR
  refine sCaseOpt (Bn := 0) (Bs := 0) henvCs rfl (fun _ _ _ => trivial)
    (sRet henvCs wk0 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ3 hp3 => by
      dsimp only [envMapOfHenv, envR]; unroll_env; cpa_eval; exact ⟨hp3.1.1.1, hp3.1.2⟩))
    ?_ (Nat.max_self _).le
  exact sRet (isWireOnly_liftEnv1 henvCs) wk1 rfl
    (fun ρ4 _ _ => ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial, ⟨trivial,
      exprFitsW_mbHsGetBookAt (idOf := idOf) (qep' := qep') (qR := qR) (B0 := B0)
        (.fst .v3) .v2 rfl rfl (evalEnvMap _ ρ4)⟩⟩, trivial⟩⟩⟩⟩⟩)
    (fun ρ4 hp4 => by
      dsimp only [envMapOfHenv, envR]; unroll_env
      exact ⟨fsRecv_cs_some_post (q := q) (qep' := qep') (qR := qR) (B0 := B0) (used := used)
        (envHd ρ4) (e1 ρ4).1 (e2 ρ4) (e3 ρ4).1.1 (e3 ρ4).1.2 (evalEnvMap envMap (t4 ρ4))
        hp4.1.1.1, hp4.1.2⟩)

private theorem fsRecv_inr_afterStep1_ok {used : ℕ} (ctx : DCtx) (hused : used < q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) :
    let okCtx : List (Ty (FsSig ℓ Pt)) := .prod .bool (FsHsRaw ℓ Pt) :: .nat :: FsRecvTupRaw ℓ Pt :: Γ
    let envOk := liftEnvFst (a := MT((.prod .bool (FsHsRaw ℓ Pt) : Ty (FsSig ℓ Pt)))) (rStTy := RSt)
      (liftEnv1 (a := MT((.nat : Ty (FsSig ℓ Pt))))
        (liftEnvFst (a := MT(FsRecvTupRaw ℓ Pt)) (rStTy := RSt) envMap))
    let bFind := used * (ctx.qb.qPtEq + 370000000)
    let srcI := CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
      (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
      (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
    SSOK Bnd MSamp RQImpl (Γ := okCtx) (t := .prod (InrOutT ℓ Pt) (FsHsRaw ℓ Pt))
      envOk (.snd (.var .zero)) (FsAfter1Pre w n q qep' used)
      (.bind (.caseOpt (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt (.fst .v2) .v1)))
            (.pair (.fst (.snd (.snd (.snd (.snd .v2)))))
              (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))))
          (.query (I := srcI) FSHdrTag.ij (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))))
          (.query (I := srcI) FSHdrTag.dl (.pair .v2 (.pair (.fst (.snd (.snd (.snd (.snd .v3)))))
            (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))))))
        (.caseOpt .v0 (.ret (.pair .none (.snd .v1)))
          (.caseSum .v0 (.ret (.pair (.some .none) (.snd .v3)))
            (.ite (.and (.bool la) (.caseOpt (fsTransFindBucketE (q + 1)
                    (.snd (.snd (mbHsGetBookAt (.fst .v5) .v4)))
                    (.pair (.fst (.snd (.snd (.snd (.snd .v5)))))
                      (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))))
                  (.and (.not (.fst (mbHsGetBookAt (.snd .v3) .v4)))
                    (.lt (.fst (.snd (mbHsGetBookAt (.snd .v3) .v4))) (.fst .v0))) (.bool false)))
              (.ret (.pair .none (mbHsSetLfWin (.snd .v3) (.bool true))))
              (.ret (.pair (fsRecvOutE (B0 := B0)) (fsRecvStep4MbHsE (B0 := B0) q)))))))
      (fun _ y => MbHsInv q qep' (used + 1) (used + 1) (used + 1) y.1.2 ∧
        RStI(w, 2 * (used + 1)) y.2 ∧ InrOutOK ℓ n q qep' Pt y.1.1)
      (bFind + max (qB .ij) (qB .dl) + (bFind + bFind)) := by
  intro okCtx envOk bFind srcI
  let henvOk : ∀ ⦃u⦄ (v : Var (MCtx okCtx) u), isWireOnly (envOk v) = true :=
    isWireOnly_liftEnvFst (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv))
  let P1 := FsAfter1Pre w n q qep' used (Δ := Δ)
  have hHdrSat : ∀ (hdr : ℕ × Option Pt), Fits w hdr.1 →
      Sat (aEnc ℓ Pt) fig8HdrT (ofCaps (fsAuthCapK ℓ) 0 (maxWNat w) fig8HdrT) hdr :=
    fun ⟨_, optPt⟩ hep =>
      ⟨le_maxWNat_of_fits hep, match optPt with
        | none => trivial
        | some p => Computational.Proofs.WordRAM.Session.SlotOtccaSessOK.sat_pt_of_len
            (fun q' => (ctx.hPt q').trans (by dsimp only [fsAuthCapK]; omega)) p⟩
  refine sBind (Bc := bFind + max (qB .ij) (qB .dl)) (Bk := bFind + bFind)
    (Qc := fun _ (yr : (((fsaeadHeaderIface ℓ Pt).cod .dl).denote × RStD)) =>
      RStI(w, 2 * (used + 1)) yr.2 ∧
      ∀ idx mo, yr.1 = some (.inr (idx, mo)) →
        idx ≤ idxCap q ∧ (∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg)) ?_ ?_ le_rfl
  · refine SubstSrcOK.caseOpt_src (M := Bnd) (Γ := okCtx) (a := FsTransEntRaw ℓ Pt)
      (Be := bFind) (Bn := qB .ij) (Bs := qB .dl) henvOk
      (P₀ := fun ρ₀ => ∃ ρ3, P1 ρ3 ∧ ρ₀ = evalEnvMap envOk ρ3)
      (Qe₀ := fun _ _ => True) (Qe := fun _ _ => True)
      (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM =>
        matchedBucket_ok (qep' := qep') (qR := qR) (B0 := B0) (uTbl := used + 1)
          (uSess := used + 1) (uBk := used) (Γ := okCtx) (envMap := envOk) (P := P1)
          sampM queryM ctx.hb ctx.qb (.fst .v2) .v1 (.fst (.snd (.snd (.snd (.snd .v2)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))) rfl rfl rfl rfl
          (fun ρ3 hp3 => by dsimp only [envOk]; unroll_env; cpa_eval; exact hp3.1)
          (fun ρ3 hp3 => by
            dsimp only [envOk]; unroll_env; cpa_eval
            exact ser_len_of_sessQueryMaxF8 _ hp3.2.2.2.2.2.1))
      (fun ρ3 hp3 => ⟨ρ3, hp3, rfl⟩) (fun _ _ _ _ => trivial) ?_ ?_
    · apply SubstSrcOK.of_pre_le P1 (fun _ hp3 => hp3.1) le_rfl
      exact query_router_fsBnd (qep' := qep') (B0 := B0) ctx.hc .ij (2 * used + 1)
        (Γ := okCtx) envOk (.snd (.var .zero))
        (.pair .v1 (.pair (.fst (.snd (.snd (.snd (.snd .v2)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v2)))))))) henvOk rfl wk0
        (fun ρ3 hp3 => by
          dsimp only [envOk]; unroll_env; cpa_eval
          obtain ⟨_, _, hr2, hsIdx, hhdrFit, heEnc, heSat, _⟩ := hp3
          exact ⟨ctx.hQPre_ij (2 * used + 1) (by omega) _ hsIdx hhdrFit heEnc
              ⟨hHdrSat _ hhdrFit, heSat⟩, ctx.hRInv_of (2 * used + 1) (by omega) _ hr2⟩)
        (fun ρ3 y hp3 hqp hri => by
          dsimp only [envOk] at hqp; unroll_env_at hqp; cpa_eval_at hqp
          exact ⟨(ctx.hRInv_to ((2 * used + 1) + 1) (by omega) y.2 hri).mono le_rfl (by omega) le_rfl,
            ctx.hQPost_ij (2 * used + 1) (by omega) _ y.1 hp3.2.2.2.2.2.1 hqp⟩)
    · apply intro_henv1 henvOk; intro henvOk1
      apply SubstSrcOK.of_pre_le (fun ρ4 => P1 (envTl ρ4)) (fun _ hp4 => hp4.1) le_rfl
      exact query_router_fsBnd (qep' := qep') (B0 := B0) ctx.hc .dl (2 * used + 1)
        (Γ := FsTransEntRaw ℓ Pt :: okCtx) (liftEnv1 envOk) (exprWk1 (.snd (.var .zero)))
        (.pair .v2 (.pair (.fst (.snd (.snd (.snd (.snd .v3)))))
          (.fst (.snd (.snd (.snd (.snd (.snd .v3)))))))) henvOk1 rfl wk1
        (fun ρ4 hp4 => by
          dsimp only [envOk]; unroll_env; cpa_eval
          obtain ⟨_, _, hr2, hsIdx, hhdrFit, heEnc, heSat, _⟩ := hp4
          exact ⟨ctx.hQPre_dl (2 * used + 1) (by omega) _ hsIdx hhdrFit heEnc
              ⟨hHdrSat _ hhdrFit, heSat⟩, ctx.hRInv_of (2 * used + 1) (by omega) _ hr2⟩)
        (fun ρ4 y hp4 hqp hri => by
          dsimp only [envOk] at hqp; unroll_env_at hqp; cpa_eval_at hqp
          exact ⟨(ctx.hRInv_to ((2 * used + 1) + 1) (by omega) y.2 hri).mono le_rfl (by omega) le_rfl,
            ctx.hQPost_dl (2 * used + 1) (by omega) _ y.1 hp4.2.2.2.2.2.1 hqp⟩)
  · apply intro_henvFst henvOk; intro henvRes
    refine sCaseOpt (Bn := 0) (Bs := bFind + bFind) henvRes rfl (fun _ _ _ => trivial)
      (sRet henvRes wk0 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ4 hp4 => by
        dsimp only [envMapOfHenv, envOk]; unroll_env; cpa_eval
        exact ⟨hp4.1.1.2.1.mono le_rfl le_rfl (Nat.le_succ _), hp4.1.2.1, fun _ _ _ h => nomatch h⟩)) ?_
    apply intro_henv1 henvRes; intro henvResS
    refine sCaseSum (Bl := 0) (Br := bFind + bFind) henvResS rfl (fun _ _ _ => trivial)
      (sRet (isWireOnly_liftEnv1 henvResS) wk2 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ6 hp6 => by
        dsimp only [envMapOfHenv, envOk]; unroll_env; cpa_eval
        exact ⟨hp6.1.1.1.2.1.mono le_rfl le_rfl (Nat.le_succ _),
          hp6.1.1.2.1, fun _ _ _ h => nomatch h⟩)) ?_
    apply intro_henv1 henvResS; intro henvInr
    let P2 := FsAfter2Pre w n q qep' used (Δ := Δ)
    apply SubstSrcOK.of_pre_le P2 (fun ρ6 hp6 => by
        obtain ⟨⟨⟨hpA1, hr3, hResPost⟩, hSomeEq⟩, hInrEq⟩ := hp6
        rw [evalEnvMap_liftEnvFst_eq, eval_cpa_v0] at hSomeEq
        rw [evalEnvMap_liftEnv1_eq, eval_cpa_v0] at hInrEq
        obtain ⟨hIdxB, hMoPost⟩ := hResPost (envHd ρ6).1 (envHd ρ6).2
          (hSomeEq.trans (congrArg some hInrEq))
        exact ⟨hpA1.1, hpA1.2.1, hr3, hpA1.2.2.2.1, hpA1.2.2.2.2.2.1,
          hIdxB, hMoPost, hpA1.2.2.2.2.2.2.2⟩)
      (show bFind + max 0 bFind ≤ bFind + bFind by omega)
    let inrCtx := InrCtx ℓ Pt Γ; let envInr := envInrOf envMap
    have hEnvInr := evalEnvMap_envInrOf envMap
    refine SubstSrcOK.ite_src (M := Bnd) (Γ := inrCtx) (Bb := bFind) (Bc := 0)
      (Bd := bFind) henvInr (P₀ := fun ρ₀ => ∃ ρ6, P2 ρ6 ∧ ρ₀ = evalEnvMap envInr ρ6)
      (Qb₀ := fun _ _ => True) (Qb := fun _ _ => True)
      (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => by
        have hMatched := matchedBucket_ok (idOf := idOf) (Ans := Ans) (Wd := Wd)
          (qep' := qep') (qR := qR) (B0 := B0)
          (uTbl := used + 1) (uSess := used + 1) (uBk := used) (Γ := inrCtx) (envMap := envInr)
          (P := P2) sampM queryM ctx.hb ctx.qb (.fst .v5) .v4
          (.fst (.snd (.snd (.snd (.snd .v5))))) (.fst (.snd (.snd (.snd (.snd (.snd .v5))))))
          (by wire_ok) (by wire_ok) (by wire_ok) (by wire_ok)
          (fun ρ6 hp6 => by rw [hEnvInr ρ6]; cpa_eval; exact hp6.1)
          (fun ρ6 hp6 => by rw [hEnvInr ρ6]; cpa_eval; exact ser_len_of_sessQueryMaxF8 _ hp6.2.2.2.2.1)
        have hNoneLa := noOpE_triv (idOf := idOf) (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR)
          (B0 := B0) (Γ := inrCtx) (envMap := envInr) (P := P2) sampM queryM
          (.and (.not (.fst (mbHsGetBookAt (.snd .v3) .v4)))
            (.lt (.fst (.snd (mbHsGetBookAt (.snd .v3) .v4))) (.fst .v0))) rfl
          (fun ρ6 _ _ => by
            have h := exprFitsW_mbHsGetBookAt (w := w) (C := C) (Dh := Dh) (encPt := encPt)
              (encT := encT) (idOf := idOf) (lam := lam) (qep' := qep') (qR := qR)
              (B0 := B0) (Γ := inrCtx) (.snd .v3) .v4 (by wire_ok) (by wire_ok) (evalEnvMap envInr ρ6)
            simpa only [compilePureAuxExpr, exprFitsW] using ⟨h, h, trivial⟩)
        have hIsLa := (liftReE_caseOpt hMatched (Qa := fun _ _ => True) (Q := fun _ _ => True)
          (fun _ _ _ _ => trivial) (hNoneLa.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
          (liftReE_bool_triv false 0)).conseq
          (Q' := fun _ _ => True) (B' := bFind) (fun _ h => h)
          (fun _ _ _ _ => trivial) (Nat.add_zero bFind).le
        exact (liftReE_and (liftReE_bool _ la) hIsLa).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add bFind).le)
      (fun ρ6 hp6 => ⟨ρ6, hp6, rfl⟩) (fun _ _ _ _ => trivial)
      (sRet henvInr wk2 rfl (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩)
        (fun ρ6 hp6 => by
          rw [hEnvInr ρ6, eval_wk2_var0_snd_eq]
          obtain ⟨hh1', hnone⟩ := fsRecv_lfWin_post (q := q) (qep' := qep') (qR := qR) (B0 := B0)
            (used := used) (a1 := .prod .nat (.opt (.base .msg)))
            (a2 := .sum .unit (.prod .nat (.opt (.base .msg))))
            (a3 := .opt (.sum .unit (.prod .nat (.opt (.base .msg))))) (a4 := .bool)
            (Γ := .nat :: FsRecvTupRaw ℓ Pt :: Γ)
            (envHd ρ6) (e1 ρ6) (e2 ρ6).1 (e3 ρ6).1.1 (e3 ρ6).1.2
            (.cons (e4 ρ6) (.cons (e5 ρ6).1 (evalEnvMap envMap (t6 ρ6))))
            (hp6.1.2.1.mono le_rfl le_rfl (Nat.le_succ _))
          exact ⟨hh1', hp6.1.2.2.1, fun _ _ _ ho => by rw [hnone] at ho; cases ho⟩))
      ((fsRecv_inr_step4_ok ctx henv).conseq (fun _ hp6 => hp6.1) (fun _ _ _ h => h) le_rfl)

private theorem fsMultiBucketAuthFsRecvC_ok {used : ℕ} (ctx : DCtx) (hused : used < q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u} {rExpr : Expr AFO Δ RSt} {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) (hr : isWireOnly rExpr = true)
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (ctxE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt))
    (pE : Expr (FO(B0)) Γ .bool) (tE : Expr (FO(B0)) Γ .nat)
    (rsvE : Expr (FO(B0)) Γ (.sum (.base .rs) .nat))
    (hdrE : Expr (FO(B0)) Γ (.prod .nat (.opt (.base .t))))
    (eE : Expr (FO(B0)) Γ (.base .ct)) (recE : Expr (FO(B0)) Γ (.opt (FsRecRaw ℓ Pt)))
    (hhW : isWireOnly hE = true) (hctxW : isWireOnly ctxE = true) (htW : isWireOnly tE = true)
    (hrsvW : isWireOnly rsvE = true) (hhdrW : isWireOnly hdrE = true) (heW : isWireOnly eE = true)
    (hrecW : isWireOnly recE = true)
    (hPreIn : ∀ ρ, P ρ →
      let ρm := evalEnvMap envMap ρ
      MbHsInv q qep' (used + 1) (used + 1) used ((compilePureAuxExpr Bnd hE).eval ρm) ∧
      (∀ x, ((compilePureAuxExpr Bnd ctxE).eval ρm).2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
      (∀ rs, (compilePureAuxExpr Bnd rsvE).eval ρm = .inl rs →
        rs.2.1 ≤ used * (maxForwardJumps + 1)) ∧
      (∀ sIdx', (compilePureAuxExpr Bnd rsvE).eval ρm = .inr sIdx' → sIdx' ≤ sIdxCap q qep') ∧
      QEnc ℓ n ((compilePureAuxExpr Bnd eE).eval ρm).2.1.1 ∧
      LctSat w ℓ n Pt ((compilePureAuxExpr Bnd eE).eval ρm) ∧
      (∀ r, (compilePureAuxExpr Bnd recE).eval ρm = some r → SendOK ℓ r.2.1) ∧
      RStI(w, 2 * used) (rExpr.eval ρ)) :
    SSOK Bnd MSamp RQImpl envMap rExpr P
      (fsMultiBucketAuthFsRecvC (q + 1) B0 la 1 hE ctxE pE tE rsvE hdrE eE recE)
      (fun ρ y =>
        let rsv0 := (compilePureAuxExpr Bnd rsvE).eval (evalEnvMap envMap ρ)
        MbHsInv q qep' (used + 1) (used + 1) (used + 1) y.1.2 ∧ RStI(w, 2 * (used + 1)) y.2 ∧
        ∀ v' idx mOut, y.1.1 = some (some (v', (idx, mOut))) →
          idx ≤ idxCap q ∧ MsgOutOK ℓ n Pt mOut ∧
          (∀ sIdx', v' = .inr sIdx' → sIdx' ≤ sIdxCap q qep') ∧
          (∀ rs', v' = .inl rs' → ∃ rs, rsv0 = .inl rs ∧
            rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
            rs'.2.2.length ≤ rs.2.2.length + maxForwardJumps))
      (fsRecvBudget n used ctx.qb qB) := by
  have _ := pE; let wLen := (2 * n + 36 * ℓ + 2 ^ 22) / 9
  let bLocal := 2 * (1377 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) + 1377 * ((wLen + 8) / w) +
    (ctx.qb.qMacSlope + max ctx.qb.qMacSlope ctx.qb.qAesDecSlope) * (wLen + 8) +
    25001 * (2 * ctx.qb.qHmac1 + 20000) + ctx.qb.qDerive + max 160000 ctx.qb.qPtEnc +
    ctx.qb.qMacBase + ctx.qb.qAesDecBase + 650000
  let bFind := used * (ctx.qb.qPtEq + 370000000)
  let bExt := 4 * bFind + qB .cs + max (qB .ij) (qB .dl)
  have heLen_wLen : ∀ ser : Bytes, QEnc ℓ n ser → ser.length ≤ wLen := by
    intro ser hser; dsimp only [QEnc] at hser; rw [bv8List_encode_length] at hser
    dsimp only [sessQueryMaxF8, wLen] at hser ⊢; omega
  let tupE := Expr.pair hE (.pair ctxE (.pair tE (.pair rsvE (.pair hdrE (.pair eE recE)))))
  have htupW : isWireOnly tupE = true := by
    simp [tupE, isWireOnly, hhW, hctxW, htW, hrsvW, hhdrW, heW, hrecW]
  have hRet0 : SSOK Bnd MSamp RQImpl envMap rExpr P (.ret tupE)
      (fun ρ v => (MbHsInv q qep' (used + 1) (used + 1) used v.1.1 ∧
        (∀ x, v.1.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
        v.1.2.2.2.1 = (compilePureAuxExpr Bnd rsvE).eval (evalEnvMap envMap ρ) ∧
        (∀ rs, v.1.2.2.2.1 = .inl rs → rs.2.1 ≤ used * (maxForwardJumps + 1)) ∧
        (∀ sIdx', v.1.2.2.2.1 = .inr sIdx' → sIdx' ≤ sIdxCap q qep') ∧
        QEnc ℓ n v.1.2.2.2.2.2.1.2.1.1 ∧ LctSat w ℓ n Pt v.1.2.2.2.2.2.1 ∧
        (∀ r, v.1.2.2.2.2.2.2 = some r → SendOK ℓ r.2.1) ∧ RStI(w, 2 * used) v.2) ∧
        ValFitsW w (aEnc ℓ Pt) (.prod (MT(FsRecvTupRaw ℓ Pt)) RSt) v) 0 :=
    SubstSrcOK.withValFitsW (sRet (M := Bnd) henv hr (noOpExpr_of_isWireOnly _ htupW)
      (fun ρ _ _ => exprFitsW_compile_wire Bnd tupE htupW (evalEnvMap envMap ρ))
      (fun ρ hp =>
        let ⟨hh, htl, hrs, hsIdx, heEnc, heSat, hrec, hrInv⟩ := hPreIn ρ hp
        ⟨hh, htl, rfl, hrs, hsIdx, heEnc, heSat, hrec, hrInv⟩))
  dsimp only [fsMultiBucketAuthFsRecvC]
  refine sBind (Bk := max bLocal bExt) hRet0 ?_
    (by dsimp only [fsRecvBudget, wLen, bLocal, bExt, bFind]; omega)
  have henv1 := henv_after hRet0 henv
  refine sCaseSum (Bl := bLocal) (Br := bExt) henv1 rfl (fun _ _ _ => trivial) ?_ ?_
  · apply intro_henv1 henv1; intro henvL
    apply SubstSrcOK.of_pre_le _ (fun _ h => h) (Nat.add_zero bLocal).le
    let inlCtx : List (Ty (FsSig ℓ Pt)) := .base .rs :: FsRecvTupRaw ℓ Pt :: Γ
    let P_inl : EnvOfHenv henvL → Prop := fun ρ2 =>
      (envHd ρ2).2.1 ≤ used * (maxForwardJumps + 1) ∧ (e1 ρ2).1.2.2.2.2.2.1.2.1.1.length ≤ wLen
    refine SubstSrcOK.caseOpt_src (M := Bnd) (Γ := inlCtx)
      (a := .prod (.base .rs) (.prod .nat (.base .msg))) (Be := bLocal) (Bn := 0) (Bs := 0) henvL
      (P₀ := fun ρ₀ => ∃ ρ2, P_inl ρ2 ∧ ρ₀ = evalEnvMap (envMapOfHenv henvL) ρ2)
      (Qe₀ := fun ρ₀ (res : Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × MsgT ℓ Pt))) =>
        ∀ rs' i' mOut, res = some (rs', (i', mOut)) →
          rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
          rs'.2.2.length ≤ (envHd ρ₀).2.2.length + maxForwardJumps ∧ i' ≤ B0 ∧ MsgOutOK ℓ n Pt mOut)
      (Qe := fun ρ2 (res : Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × MsgT ℓ Pt))) =>
        let rs2 : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote := envHd ρ2
        ∀ rs' i' mOut, res = some (rs', (i', mOut)) →
          rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
          rs'.2.2.length ≤ rs2.2.2.length + maxForwardJumps ∧ i' ≤ B0 ∧ MsgOutOK ℓ n Pt mOut)
      (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => by
        let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
        let rsVar : Expr (FO(B0)) inlCtx (.base .rs) := .v0
        have hrsS : SOK (fun ρ₀ => ∃ ρ2, P_inl ρ2 ∧ ρ₀ = evalEnvMap (envMapOfHenv henvL) ρ2)
            (LReE (compilePureAuxExpr M₀ rsVar))
            (fun ρ₀ (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
              rs = (compilePureAuxExpr M₀ rsVar).eval ρ₀ ∧ rs.2.1 ≤ used * (maxForwardJumps + 1)) 0 :=
          SessOK.liftRe_ret _ rfl (fun _ _ _ => trivial)
            (fun _ ⟨ρ2, hp2, hEq⟩ _ => by subst hEq; rw [env_eta2 ρ2]; exact ⟨rfl, hp2.1⟩)
            (fun _ _ _ => le_rfl)
        exact (fsReceiveOp_ok ctx.hb hused ctx.hB0Eq ctx.hPt ctx.qb rsVar _ _ hrsS
          (noOpE_wire (qep' := qep') (qR := qR) (B0 := B0) (Γ := inlCtx)
            (envMap := envMapOfHenv henvL) (P := P_inl) (Q := fun _ => True) sampM queryM
            (.fst (.snd (.snd (.snd (.snd .v1))))) rfl fun _ _ => trivial)
          (noOpE_wire (qep' := qep') (qR := qR) (B0 := B0) (Γ := inlCtx)
            (envMap := envMapOfHenv henvL) (P := P_inl)
            (Q := fun (e0 : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => e0.2.1.1.length ≤ wLen)
            sampM queryM (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) rfl
            fun ρ2 hp2 => by rw [env_eta2 ρ2]; exact hp2.2)).conseq
          (fun _ h => h) (fun ρ₀ _ _ h rs' i' mOut hEq => by
            rw [env_cons_eta ρ₀] at h; exact h rs' i' mOut hEq) le_rfl)
      (fun ρ2 hp2 => ⟨ρ2, (by
        rw [env_eta2 ρ2] at hp2
        obtain ⟨⟨_, ⟨_, _, _, hrs, _, heEnc, _⟩, _⟩, hrsvEq⟩ := hp2
        exact ⟨hrs (envHd ρ2) hrsvEq, heLen_wLen _ heEnc⟩), rfl⟩)
      (fun ρ2 _ _ h => by rw [env_eta2 ρ2] at h; exact h)
      (sRet henvL wk1 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ2 hp2 => by
        rw [env_eta2 ρ2] at hp2 ⊢
        obtain ⟨⟨⟨_, ⟨hh0, _, _, _, _, _, _, _, hr1⟩, _⟩, _⟩, _⟩ := hp2
        exact ⟨hh0.mono le_rfl le_rfl (Nat.le_succ _),
          hr1.mono le_rfl (by omega) le_rfl, fun _ _ _ h => nomatch h⟩))
      (sRet (isWireOnly_liftEnv1 henvL) wk2 rfl
        (fun ρ3 _ _ => exprFitsW_compile_wire Bnd _ rfl (evalEnvMap _ ρ3))
        (fun ρ3 hp3 => by
          let rs' := (envHd ρ3).1; let i' := (envHd ρ3).2.1
          let mOut := (envHd ρ3).2.2; let rs := e1 ρ3
          rw [env_eta3 ρ3] at hp3 ⊢
          obtain ⟨⟨⟨_, ⟨hh0, _, hrsv0Eq, _, _, _, _, _, hr1⟩, _⟩, hrsvInl⟩, hPost⟩ := hp3
          obtain ⟨h1, h2, h3, h4⟩ := hPost rs' i' mOut rfl
          dsimp only [envMapOfHenv, henvL, henv1]
          rw [evalEnvMap_liftEnv1, evalEnvMap_liftEnv1, evalEnvMap_liftEnvFst]
          simp only [eval_cpa_pair, eval_cpa_some, eval_cpa_inl, eval_cpa_fst, eval_cpa_snd,
            eval_cpa_v0, eval_cpa_v2, exprWk1]
          refine ⟨hh0.mono le_rfl le_rfl (Nat.le_succ _), hr1.mono le_rfl (by omega) le_rfl,
            fun v' idx mOut' ho => ?_⟩
          have ho2 := Prod.mk.inj (Option.some.inj (Option.some.inj ho))
          have ho3 := Prod.mk.inj ho2.2
          have hiB : i' ≤ idxCap q :=
            (h3.trans (by rw [ctx.hB0Eq]; exact Nat.mul_le_mul_right _ (by omega))).trans (le_max_left _ _)
          exact ⟨ho3.1 ▸ hiB, ho3.2 ▸ h4, (fun _ h => nomatch (ho2.1.trans h)),
            fun rs'' hrs'' => ⟨rs, hrsv0Eq.symm.trans hrsvInl,
              Sum.inl.inj (ho2.1.trans hrs'') ▸ h1, Sum.inl.inj (ho2.1.trans hrs'') ▸ h2⟩⟩))
  · apply intro_henv1 henv1; intro henvR
    refine SubstSrcOK.conseq (M := Bnd) (P := FsInrPre w n q qep' used)
      (Q := fun _ (y : (MT(.prod (InrOutT ℓ Pt) (FsHsRaw ℓ Pt))).denote × RStD) =>
        MbHsInv q qep' (used + 1) (used + 1) (used + 1) y.1.2 ∧
        RStI(w, 2 * (used + 1)) y.2 ∧ InrOutOK ℓ n q qep' Pt y.1.1) ?_
      (fun ρ2 hp2 => by
        rw [env_eta2 ρ2] at hp2
        obtain ⟨⟨_, ⟨hh0, htl, _, _, hsIdx, heEnc, heSat, hrec, hr1⟩, hvf⟩, hrsvInr⟩ := hp2
        exact ⟨hh0, htl, hsIdx (envHd ρ2) hrsvInr, hvf.1.2.2.2.2.1.1, heEnc, heSat, hrec, hr1⟩)
      (fun _ _ _ ⟨hh, hr, hout⟩ => ⟨hh, hr, fun v' idx mOut ho =>
        let ⟨h1, h2, h3, h4⟩ := hout v' idx mOut ho
        ⟨h1, h2, h3, fun rs' hrs' => nomatch (h4 rs' hrs')⟩⟩)
      (show (bFind + max (qB .cs) 0) + (bFind + max (qB .ij) (qB .dl) + (bFind + bFind)) ≤ bExt by
        dsimp only [bExt]; omega)
    refine sBind (Bk := bFind + max (qB .ij) (qB .dl) + (bFind + bFind))
      (fsRecv_inr_step1_ok ctx hused henv) ?_ le_rfl
    apply intro_henvFst henvR; intro henvOk
    refine sIte (Bc := 0) (Bd := bFind + max (qB .ij) (qB .dl) + (bFind + bFind))
      henvOk rfl (fun _ _ _ => trivial)
      (sRet henvOk wk0 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ3 hp3 => by
        dsimp only [envMapOfHenv]; unroll_env; cpa_eval
        exact ⟨hp3.1.2.1.mono le_rfl le_rfl (Nat.le_succ _),
          hp3.1.2.2.mono le_rfl (by omega) le_rfl, fun _ _ _ h => nomatch h⟩))
      ?_ (Nat.max_eq_right (Nat.zero_le _)).le
    apply SubstSrcOK.of_pre_le (FsAfter1Pre w n q qep' used)
      (fun _ hp3 => ⟨hp3.1.1.1, hp3.1.2.1, hp3.1.2.2, hp3.1.1.2.2.1, hp3.1.1.2.2.2.1,
        hp3.1.1.2.2.2.2.1, hp3.1.1.2.2.2.2.2.1, hp3.1.1.2.2.2.2.2.2.1⟩) le_rfl
    exact fsRecv_inr_afterStep1_ok ctx hused henv

private abbrev VRecvTupRaw (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (FsHsRaw ℓ Pt) (.prod (FsGsRaw ℓ Pt) (.prod .bool (.prod (FsVpRaw ℓ Pt)
    (.prod (.prod (.prod .nat (.opt (.base .t))) (.base .ct)) (.opt (FsRecRaw ℓ Pt))))))

private theorem vRecv_final_post {used : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    (vim : (MT((.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg)) : Ty (FsSig ℓ Pt)))).denote)
    (resInner : (MT((.opt (.prod (.sum (.base .rs) .nat)
      (.prod .nat (.base .msg))) : Ty (FsSig ℓ Pt)))).denote)
    (yr2 : (MT((.prod (InrOutT ℓ Pt) (FsHsRaw ℓ Pt)))).denote × RStD)
    (v : (MT((.sum (.base .rs) .nat : Ty (FsSig ℓ Pt)))).denote)
    (s1 : (MT(FsVpRaw ℓ Pt)).denote) (x5 : Option (MT(FsVpRaw ℓ Pt)).denote)
    (x6 : (MT((.prod (.opt (.opt (FsVpRaw ℓ Pt))) (FsHsRaw ℓ Pt)))).denote × RStD)
    (tupR0 : (MT(VRecvTupRaw ℓ Pt)).denote × RStD) (ρ_rest : Env (MCtx Γ))
    (hs1 : VpInv q qep' (used + 1) used s1)
    (hvEq : s1.2.2.2.1 tupR0.1.2.2.2.2.1.1.1 = some v) (ht0Le : tupR0.1.2.2.2.2.1.1.1 ≤ s1.2.2.2.2.2.2)
    (hh2 : MbHsInv q qep' (used + 1) (used + 1) (used + 1) yr2.1.2)
    (hIdxB : vim.2.1 ≤ idxCap q) (hMsgOK : MsgOutOK ℓ n Pt vim.2.2)
    (hvInr : ∀ sIdx', vim.1 = Sum.inr sIdx' → sIdx' ≤ sIdxCap q qep')
    (hvInl : ∀ (rs' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), vim.1 = Sum.inl rs' →
      ∃ (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), v = Sum.inl rs ∧
        rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
        rs'.2.2.length ≤ rs.2.2.length + maxForwardJumps) :
    let vrElemT : Ty (FsSig ℓ Pt) := .sum (.base .rs) .nat
    let Γ8 : List (Ty (FsSig ℓ Pt)) :=
      .prod vrElemT (.prod .nat (.base .msg)) :: .opt (.prod vrElemT (.prod .nat (.base .msg))) ::
        .prod (InrOutT ℓ Pt) (FsHsRaw ℓ Pt) :: vrElemT :: FsVpRaw ℓ Pt :: .opt (FsVpRaw ℓ Pt) ::
        .prod (.opt (.opt (FsVpRaw ℓ Pt))) (FsHsRaw ℓ Pt) :: VRecvTupRaw ℓ Pt :: Γ
    let eV : Expr (FO(B0)) Γ8
        (.prod (.opt (.opt (.prod (FsVpRaw ℓ Pt) (.prod .nat (.prod .nat (.base .msg)))))) (FsHsRaw ℓ Pt)) :=
      .pair (.some (.some (.pair
        (vpSetVR .v4 (.tset (vpVR .v4) (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7))))))) (.some (.fst .v0))))
        (.pair (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7)))))))
          (.pair (.fst (.snd .v0)) (.snd (.snd .v0))))))) (.snd .v2)
    let ρ8 : Env (MCtx Γ8) :=
      .cons vim (.cons resInner (.cons yr2.1 (.cons v (.cons s1 (.cons x5 (.cons x6.1 (.cons tupR0.1 ρ_rest)))))))
    MbHsInv q qep' (used + 1) (used + 1) (used + 1) ((compilePureAuxExpr Bnd eV).eval ρ8).2 ∧
    (∀ (s2 : (MT(FsVpRaw ℓ Pt)).denote) (t0' idx' : ℕ) (mOut' : MsgT ℓ Pt),
      ((compilePureAuxExpr Bnd eV).eval ρ8).1 = some (some (s2, (t0', (idx', mOut')))) →
      VpInv q qep' (used + 1) (used + 1) s2 ∧ t0' ≤ used + 1 ∧
      idx' ≤ idxCap q ∧ MsgOutOK ℓ n Pt mOut') := by
  intro vrElemT Γ8 eV ρ8
  have hEq : (compilePureAuxExpr Bnd eV).eval ρ8 =
      (some (some ((s1.1, s1.2.1, s1.2.2.1,
        (fun i => if i = tupR0.1.2.2.2.2.1.1.1 then some vim.1 else s1.2.2.2.1 i),
        s1.2.2.2.2.1, s1.2.2.2.2.2.1, s1.2.2.2.2.2.2),
        (tupR0.1.2.2.2.2.1.1.1, (vim.2.1, vim.2.2)))), yr2.1.2) := by
    dsimp only [vrElemT, Γ8, eV, ρ8]
    simp only [vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, compilePureAuxExpr,
      Expr.eval, ReductionDsl.MacroLift.mapVarAux, Expr.v0, Expr.v2, Expr.v4, Expr.v7,
      env_cons_get_zero, env_cons_get_succ]
  rw [hEq]; refine ⟨hh2, fun s2 t0' idx' mOut' hRet => ?_⟩; cases hRet
  refine ⟨⟨hs1.1, hs1.2.1, hs1.2.2.1,
    (fun e he => by
      simp only [Nat.ne_of_gt (Nat.lt_of_le_of_lt ht0Le he), ↓reduceIte]; exact hs1.2.2.2.1 e he),
    (fun e sIdx'' hs => by
      by_cases he : e = tupR0.1.2.2.2.2.1.1.1
      · simp only [he, ↓reduceIte, Option.some.injEq] at hs; exact hvInr sIdx'' hs
      · simp only [he, ↓reduceIte] at hs; exact hs1.2.2.2.2.1 e sIdx'' hs),
    (fun e rs' hrs' => by
      by_cases he : e = tupR0.1.2.2.2.2.1.1.1
      · simp only [he, ↓reduceIte, Option.some.injEq] at hrs'
        obtain ⟨rs, hrsV, h1, h2⟩ := hvInl rs' hrs'; subst hrsV
        have := (hs1.2.2.2.2.2.1 tupR0.1.2.2.2.2.1.1.1 rs hvEq).2; exact ⟨h1, by nlinarith⟩
      · simp only [he, ↓reduceIte] at hrs'
        have hrs0 := hs1.2.2.2.2.2.1 e rs' hrs'
        exact ⟨hrs0.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
          hrs0.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩),
    ?_⟩, ht0Le.trans hs1.1, hIdxB, hMsgOK⟩
  have hUpd := nodup_map_sum_update_le (List.range (s1.2.2.2.2.2.2 + 1)) List.nodup_range
    (fun e => match s1.2.2.2.1 e with | some (.inl rs) => rs.2.2.length | _ => 0)
    (fun e => match (if e = tupR0.1.2.2.2.2.1.1.1 then some vim.1 else s1.2.2.2.1 e) with
      | some (.inl rs) => rs.2.2.length | _ => 0)
    tupR0.1.2.2.2.2.1.1.1 maxForwardJumps
    (fun e hne => by simp only [hne, ↓reduceIte]; exact le_rfl)
    (by
      simp only [↓reduceIte]; cases hv' : vim.1 with
      | inr _ => exact Nat.zero_le _
      | inl rs' => obtain ⟨rs, hrsV, _, h2⟩ := hvInl rs' hv'; subst hrsV; rw [hvEq]; exact h2)
  exact (hUpd.trans (Nat.add_le_add_right hs1.2.2.2.2.2.2 _)).trans (by rw [Nat.add_one_mul])

private abbrev VRecvPVPre (w n q qep' used : ℕ) {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ5 : Env (MT((.sum (.base .rs) .nat : Ty (FsSig ℓ Pt))) :: MT(FsVpRaw ℓ Pt) ::
      MT((.opt (FsVpRaw ℓ Pt))) ::
      .prod (MT((.prod (.opt (.opt (FsVpRaw ℓ Pt))) (FsHsRaw ℓ Pt)))) RSt ::
      .prod (MT(VRecvTupRaw ℓ Pt)) RSt :: Δ)) : Prop :=
  let s1 := e1 ρ5; let tup := (e4 ρ5).1; let t0 := tup.2.2.2.2.1.1.1
  VpInv q qep' (used + 1) used s1 ∧ s1.2.2.2.1 t0 = some (envHd ρ5) ∧ t0 ≤ s1.2.2.2.2.2.2 ∧
  MbHsInv q qep' (used + 1) (used + 1) used (e3 ρ5).1.2 ∧
  (∀ x, tup.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
  QEnc ℓ n tup.2.2.2.2.1.2.2.1.1 ∧ LctSat w ℓ n Pt tup.2.2.2.2.1.2 ∧
  (∀ r, tup.2.2.2.2.2 = some r → SendOK ℓ r.2.1) ∧ RStI(w, 2 * used) (e3 ρ5).2

private theorem vRecvC_afterPV_ok {used : ℕ} (ctx : DCtx) (hused : used < q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) :
    let vCtx5 : List (Ty (FsSig ℓ Pt)) :=
      .sum (.base .rs) .nat :: FsVpRaw ℓ Pt :: .opt (FsVpRaw ℓ Pt) ::
        .prod (.opt (.opt (FsVpRaw ℓ Pt))) (FsHsRaw ℓ Pt) :: VRecvTupRaw ℓ Pt :: Γ
    let env5 := liftEnv1 (a := MT((.sum (.base .rs) .nat : Ty (FsSig ℓ Pt))))
      (liftEnv1 (a := MT(FsVpRaw ℓ Pt)) (liftEnv1 (a := MT((.opt (FsVpRaw ℓ Pt))))
        (liftEnvFst (a := MT((.prod (.opt (.opt (FsVpRaw ℓ Pt))) (FsHsRaw ℓ Pt)))) (rStTy := RSt)
          (liftEnvFst (a := MT(VRecvTupRaw ℓ Pt)) (rStTy := RSt) envMap))))
    SSOK Bnd MSamp RQImpl (Γ := vCtx5) env5 (exprWk1 (exprWk1 (exprWk1 (.snd (.var .zero)))))
      (VRecvPVPre w n q qep' used)
      (.bind (fsMultiBucketAuthFsRecvC (q + 1) B0 la 1 (.snd .v3) (.fst (.snd .v4))
          (.fst (.snd (.snd .v4))) (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))) .v0
          (.fst (.fst (.snd (.snd (.snd (.snd .v4)))))) (.snd (.fst (.snd (.snd (.snd (.snd .v4))))))
          (.snd (.snd (.snd (.snd (.snd .v4))))))
        (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0)))
          (.caseOpt .v0 (.ret (.pair (.some .none) (.snd .v1)))
            (.ret (.pair (.some (.some (.pair
              (vpSetVR .v4 (.tset (vpVR .v4)
                (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7))))))) (.some (.fst .v0))))
              (.pair (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v7)))))))
                (.pair (.fst (.snd .v0)) (.snd (.snd .v0))))))) (.snd .v2))))))
      (fun _ y => MbHsInv q qep' (used + 1) (used + 1) (used + 1) y.1.2 ∧
        RStI(w, 2 * (used + 1)) y.2 ∧
        ∀ s2 t0 idx mOut, y.1.1 = some (some (s2, (t0, (idx, mOut)))) →
          VpInv q qep' (used + 1) (used + 1) s2 ∧ t0 ≤ used + 1 ∧
          idx ≤ idxCap q ∧ MsgOutOK ℓ n Pt mOut)
      (fsRecvBudget n used ctx.qb qB) := by
  intro vCtx5 env5
  let henv5 : ∀ ⦃u⦄ (v : Var (MCtx vCtx5) u), isWireOnly (env5 v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1
      (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst henv))))
  have hFsRecv := fsMultiBucketAuthFsRecvC_ok (P := VRecvPVPre w n q qep' used)
    ctx hused henv5 wk3 (.snd .v3) (.fst (.snd .v4)) (.fst (.snd (.snd .v4)))
    (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))) .v0
    (.fst (.fst (.snd (.snd (.snd (.snd .v4)))))) (.snd (.fst (.snd (.snd (.snd (.snd .v4))))))
    (.snd (.snd (.snd (.snd (.snd .v4))))) rfl rfl rfl rfl rfl rfl rfl
    (fun ρ5 hp5 => by
      obtain ⟨hs1, hvEq, _, hh1, htl, heEnc, heSat, hrec, hr1⟩ := hp5
      dsimp only [envMapOfHenv, env5]; unroll_env; cpa_eval
      exact ⟨hh1, htl, fun rs hrs => (hs1.2.2.2.2.2.1 _ rs (hvEq.trans (congrArg some hrs))).1,
        fun sIdx' hsIdx => hs1.2.2.2.2.1 _ sIdx' (hvEq.trans (congrArg some hsIdx)),
        heEnc, heSat, hrec, hr1⟩)
  refine sBind (Bk := 0) hFsRecv ?_
  have henv6 := henv_after hFsRecv henv5
  refine sCaseOpt (Bn := 0) (Bs := 0) henv6 rfl (fun _ _ _ => trivial)
    (sRet henv6 wk0 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ6 hp6 => by
      dsimp only [envMapOfHenv]; unroll_env; cpa_eval
      exact ⟨hp6.1.2.1, hp6.1.2.2.1, fun _ _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv6; intro henv7
  refine sCaseOpt (Bn := 0) (Bs := 0) henv7 rfl (fun _ _ _ => trivial)
    (sRet henv7 wk1 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ7 hp7 => by
      dsimp only [envMapOfHenv]; unroll_env; cpa_eval
      exact ⟨hp7.1.1.2.1, hp7.1.1.2.2.1, fun _ _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv7; intro henv8
  exact sRet henv8 wk2 rfl
    (fun _ _ _ => ⟨⟨⟨⟨trivial, ⟨trivial, trivial, trivial⟩⟩,
      ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩,
      ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩)
    (fun ρ8 hp8 => by
      obtain ⟨⟨⟨hpV, hh2, hr2, hResPost⟩, hSome1⟩, hSome2⟩ := hp8
      dsimp only [envMapOfHenv, env5] at hSome1 hSome2 ⊢
      unroll_env_at hSome1; unroll_env_at hSome2; unroll_env
      cpa_eval_at hSome1; cpa_eval_at hSome2
      obtain ⟨hIdxB, hMsgOK, hvInr, hvInl⟩ :=
        hResPost (envHd ρ8).1 (envHd ρ8).2.1 (envHd ρ8).2.2 (hSome1.trans (congrArg some hSome2))
      have hvInl' : ∀ rs', (envHd ρ8).1 = Sum.inl rs' → ∃ rs, e3 ρ8 = Sum.inl rs ∧
          rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
          rs'.2.2.length ≤ rs.2.2.length + maxForwardJumps := by
        intro rs' hv'; obtain ⟨rs, hEq0, h1, h2⟩ := hvInl rs' hv'
        dsimp only [env5] at hEq0; rw [evalEnvMap_liftEnv1_eq, eval_cpa_v0] at hEq0
        exact ⟨rs, hEq0, h1, h2⟩
      obtain ⟨hh2', hPost⟩ := vRecv_final_post (n := n) (q := q) (qep' := qep') (qR := qR)
        (used := used) (envHd ρ8) (e1 ρ8) (e2 ρ8) (e3 ρ8) (e4 ρ8) (e5 ρ8) (e6 ρ8) (e7 ρ8)
        (evalEnvMap envMap (envTl (t7 ρ8))) hpV.1 hpV.2.1 hpV.2.2.1 hh2 hIdxB hMsgOK hvInr hvInl'
      exact ⟨hh2', hr2, hPost⟩)

private theorem vRecvC_ok {used : ℕ} (ctx : DCtx) (hused : used < q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u} {rExpr : Expr AFO Δ RSt} {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) (hr : isWireOnly rExpr = true)
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (ctxE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt))
    (pE : Expr (FO(B0)) Γ .bool) (sE : Expr (FO(B0)) Γ (FsVpRaw ℓ Pt))
    (cE : Expr (FO(B0)) Γ (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))
    (recE : Expr (FO(B0)) Γ (.opt (FsRecRaw ℓ Pt)))
    (hhW : isWireOnly hE = true) (hctxW : isWireOnly ctxE = true) (hpW : isWireOnly pE = true)
    (hsW : isWireOnly sE = true) (hcW : isWireOnly cE = true) (hrecW : isWireOnly recE = true)
    (hPre : ∀ ρ, P ρ →
      let ρm := evalEnvMap envMap ρ
      MbHsInv q qep' used used used ((compilePureAuxExpr Bnd hE).eval ρm) ∧
      VpInv q qep' used used ((compilePureAuxExpr Bnd sE).eval ρm) ∧
      (∀ x, ((compilePureAuxExpr Bnd ctxE).eval ρm).2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
      QEnc ℓ n ((compilePureAuxExpr Bnd cE).eval ρm).2.2.1.1 ∧
      LctSat w ℓ n Pt ((compilePureAuxExpr Bnd cE).eval ρm).2 ∧
      (∀ r, (compilePureAuxExpr Bnd recE).eval ρm = some r → SendOK ℓ r.2.1) ∧
      RStI(w, 2 * used) (rExpr.eval ρ)) :
    SSOK Bnd MSamp RQImpl envMap rExpr P
      (vRecvC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) hE ctxE pE sE cE recE)
      (fun _ y => MbHsInv q qep' (used + 1) (used + 1) (used + 1) y.1.2 ∧
        RStI(w, 2 * (used + 1)) y.2 ∧
        ∀ s2 t0 idx mOut, y.1.1 = some (some (s2, (t0, (idx, mOut)))) →
          VpInv q qep' (used + 1) (used + 1) s2 ∧ t0 ≤ used + 1 ∧
          idx ≤ idxCap q ∧ MsgOutOK ℓ n Pt mOut)
      (startRecvBudget q Bbv ctx.qb + fsRecvBudget n used ctx.qb qB) := by
  let b1 := startRecvBudget q Bbv ctx.qb; let b2 := fsRecvBudget n used ctx.qb qB
  let tupE := Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE))))
  have htupW : isWireOnly tupE = true := by
    simp [tupE, isWireOnly, hhW, hctxW, hpW, hsW, hcW, hrecW]
  have hRet0 : SSOK Bnd MSamp RQImpl envMap rExpr P (.ret tupE)
      (fun _ v => MbHsInv q qep' used used used v.1.1 ∧ VpInv q qep' used used v.1.2.2.2.1 ∧
        (∀ x, v.1.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
        QEnc ℓ n v.1.2.2.2.2.1.2.2.1.1 ∧ LctSat w ℓ n Pt v.1.2.2.2.2.1.2 ∧
        (∀ r, v.1.2.2.2.2.2 = some r → SendOK ℓ r.2.1) ∧ RStI(w, 2 * used) v.2) 0 :=
    sRet henv hr (noOpExpr_of_isWireOnly _ htupW)
      (fun ρ _ _ => exprFitsW_compile_wire Bnd tupE htupW (evalEnvMap envMap ρ)) hPre
  dsimp only [vRecvC, hooksFSMultiBucketAuthC]; refine sBind (Bk := b1 + b2) hRet0 ?_
  have henv1 := henv_after hRet0 henv
  refine sIte (Bc := 0) (Bd := b1 + b2) henv1 rfl
    (fun ρ1 hp1 _ => by
      have hs0 : ((envHd ρ1).1.2.2.2.1.2.2.2.2.2.2 : ℕ) ≤ used := hp1.2.2.1.1
      rw [env_cons_eta ρ1]
      exact exprFitsW_orE (exprFitsW_sendsInE ctx.hb.wf.fit2 trivial trivial)
        ⟨⟨trivial, ctx.hb.wf.fit1,
          fits_mono (Nat.le_trans (Nat.add_le_add_right hs0 1) (by omega)) ctx.hb.wf.fitL1⟩, trivial⟩)
    (sRet henv1 wk0 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ1 hp1 => by
      dsimp only [envMapOfHenv]; unroll_env; cpa_eval
      exact ⟨hp1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
        hp1.1.2.2.2.2.2.2.2.mono le_rfl (by omega) le_rfl, fun _ _ _ _ h => nomatch h⟩)) ?_
  have hStep1 := vRecvStep1C_ok (idOf := idOf) (Ans := Ans) (Wd := Wd)
    (qR := qR) (B0 := B0) (sIdx := sIdxTarget) (stage := stage)
    (la := la) (gMain := gMain) (par := par)
    (P := fun (ρ1 : EnvOfHenv henv1) =>
      MbHsInv q qep' used used used (envHd ρ1).1.1 ∧
      VpInv q qep' used used (envHd ρ1).1.2.2.2.1 ∧
      (∀ x, (envHd ρ1).1.2.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2) ∧
      QEnc ℓ n (envHd ρ1).1.2.2.2.2.1.2.2.1.1 ∧ LctSat w ℓ n Pt (envHd ρ1).1.2.2.2.2.1.2 ∧
      (∀ r, (envHd ρ1).1.2.2.2.2.2 = some r → SendOK ℓ r.2.1) ∧ RStI(w, 2 * used) (envHd ρ1).2)
    ctx.hb hused ctx.hPt ctx.qb ctx.hBv henv1 wk0 (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd .v0)))) (.fst (.snd (.snd (.snd (.snd .v0)))))
    (by wire_ok) (by wire_ok) (by wire_ok) (by wire_ok) (by wire_ok)
    (fun ρ1 hp1 => by dsimp only [envMapOfHenv]; unroll_env; cpa_eval; exact hp1.1)
    (fun ρ1 hp1 => by dsimp only [envMapOfHenv]; unroll_env; cpa_eval; exact hp1.2.1)
  apply SubstSrcOK.of_pre_le _ (fun _ hp1 => hp1.1.2) le_rfl
  refine sBind (Bk := b2) hStep1 ?_
  have henv2 := henv_after hStep1 henv1
  refine sCaseOpt (Bn := 0) (Bs := b2) henv2 rfl (fun _ _ _ => trivial)
    (sRet henv2 wk0 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ2 hp2 => by
      dsimp only [envMapOfHenv, henv2]; unroll_env; cpa_eval
      have hrEq : (envHd ρ2).2 = (e1 ρ2).2 := by simpa only [eval_var0_snd_eq] using hp2.1.2.2.1
      exact ⟨hp2.1.2.1.mono le_rfl le_rfl (Nat.le_succ _),
        (hrEq.symm ▸ hp2.1.1.2.2.2.2.2.2).mono le_rfl (by omega) le_rfl, fun _ _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv2; intro henv3
  refine sCaseOpt (Bn := 0) (Bs := b2) henv3 rfl (fun _ _ _ => trivial)
    (sRet henv3 wk1 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ3 hp3 => by
      dsimp only [envMapOfHenv, henv3, henv2]; unroll_env; cpa_eval
      have hrEq : (e1 ρ3).2 = (e2 ρ3).2 := by simpa only [eval_var0_snd_eq] using hp3.1.1.2.2.1
      exact ⟨hp3.1.1.2.1.mono le_rfl le_rfl (Nat.le_succ _),
        (hrEq.symm ▸ hp3.1.1.1.2.2.2.2.2.2).mono le_rfl (by omega) le_rfl, fun _ _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv3; intro henv4
  refine sCaseOpt (Bn := 0) (Bs := b2) henv4 rfl (fun _ _ _ => ⟨trivial, trivial⟩)
    (sRet henv4 wk2 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ4 hp4 => by
      dsimp only [envMapOfHenv, henv4, henv3, henv2]; unroll_env; cpa_eval
      have hrEq : (e2 ρ4).2 = (e3 ρ4).2 := by simpa only [eval_var0_snd_eq] using hp4.1.1.1.2.2.1
      exact ⟨hp4.1.1.1.2.1.mono le_rfl le_rfl (Nat.le_succ _),
        (hrEq.symm ▸ hp4.1.1.1.1.2.2.2.2.2.2).mono le_rfl (by omega) le_rfl, fun _ _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv4; intro henv5
  apply SubstSrcOK.of_pre_le (VRecvPVPre w n q qep' used) (fun ρ5 hp5 => by
      obtain ⟨⟨⟨⟨hp1Pre, hh1, hrEq, hs1Post⟩, hSome1⟩, hSome2⟩, hVrEq⟩ := hp5
      dsimp only [envMapOfHenv, henv4, henv3, henv2, vpVR] at hSome1 hSome2 hVrEq
      unroll_env_at hSome1; unroll_env_at hSome2; unroll_env_at hVrEq; unroll_env_at hrEq
      cpa_eval_at hSome1; cpa_eval_at hSome2
      simp only [compilePureAuxExpr, Expr.eval, ReductionDsl.MacroLift.mapVarAux,
        Expr.v0, Expr.v3, env_cons_get_zero, env_cons_get_succ] at hVrEq
      have hs1 := hs1Post (e1 ρ5) (hSome1.trans (congrArg some hSome2))
      have ht0Le : (e4 ρ5).1.2.2.2.2.1.1.1 ≤ (e1 ρ5).2.2.2.2.2.2 := by
        by_contra hgt; have hnone := hs1.2.2.2.1 _ (Nat.lt_of_not_ge hgt); rw [hnone] at hVrEq; cases hVrEq
      exact ⟨hs1, hVrEq, ht0Le, hh1, hp1Pre.2.2.1, hp1Pre.2.2.2.1,
        hp1Pre.2.2.2.2.1, hp1Pre.2.2.2.2.2.1, hrEq.symm ▸ hp1Pre.2.2.2.2.2.2⟩) le_rfl
  exact vRecvC_afterPV_ok ctx hused henv

private theorem cDeleteE_gsInv {u : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    (sE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt)) (posE : Expr (FO(B0)) Γ posTy) (ρm : Env (MCtx Γ))
    (hs0 : GsInv q qep' u ((compilePureAuxExpr Bnd sE).eval ρm)) :
    GsInv q qep' u ((compilePureAuxExpr Bnd (cDeleteE (q + 1) sE posE)).eval ρm) := by
  dsimp only [cDeleteE]; rw [eval_cpa_letE, eval_cpa_pair]
  let ρd := Env.cons (t := MT((.prod (FsGsRaw ℓ Pt) posTy : Ty (FsSig ℓ Pt))))
    ((compilePureAuxExpr Bnd sE).eval ρm, (compilePureAuxExpr Bnd posE).eval ρm) ρm
  obtain ⟨hd1, _, _, hd4, hd5, hd6, hd7, hd8, _, hd10, hd11, hd12⟩ :=
    eval_cpa_cGsFields Bnd (.fst .v0) ρd
  have hsFst : (compilePureAuxExpr Bnd (.fst .v0)).eval ρd =
      (compilePureAuxExpr Bnd sE).eval ρm := by rw [eval_cpa_fst, eval_cpa_v0]
  rw [hsFst] at hd1 hd4 hd5 hd6 hd7 hd8 hd10 hd11 hd12
  rw [eval_cpa_cGsMk, hd1, hd4, hd5, hd6, hd10, hd11, hd12]
  refine ⟨hs0.vp_ok, hs0.ep_le, hs0.idx_le, hs0.tL_le, ?_, ?_, ?_,
    hs0.maxAcc_le, hs0.leaks_len, hs0.corrs_len⟩
  · change (List.foldr _ [] (((compilePureAuxExpr Bnd (cGsTrans (.fst .v0))).eval ρd).take (q + 1))).length ≤ u
    rw [hd7]; exact (foldr_filter_length_le _ _).trans
      (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hs0.trans_len)
  · intro rec hrec
    change rec ∈ List.foldr _ [] (((compilePureAuxExpr Bnd (cGsTrans (.fst .v0))).eval ρd).take (q + 1)) at hrec
    rw [hd7] at hrec; exact hs0.trans_ok rec (List.mem_of_mem_take (foldr_filter_mem _ _ hrec))
  · change (List.foldr _ [] (((compilePureAuxExpr Bnd
      (CryptoGames.SM.Engine.cGsChall (.fst .v0))).eval ρd).take (q + 1))).length ≤ u
    rw [hd8]; exact (foldr_filter_length_le _ _).trans
      (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hs0.chall_len)

private theorem cAcceptE_gsInv {u : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    (sE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt)) (pE : Expr (FO(B0)) Γ .bool)
    (newE : Expr (FO(B0)) Γ (FsVpRaw ℓ Pt)) (posE : Expr (FO(B0)) Γ posTy) (ρm : Env (MCtx Γ))
    (hs0 : GsInv q qep' u ((compilePureAuxExpr Bnd sE).eval ρm))
    (hnew : VpInv q qep' u u ((compilePureAuxExpr Bnd newE).eval ρm))
    (hposEp : ((compilePureAuxExpr Bnd posE).eval ρm).2.1 ≤ qep' + 2)
    (hposIdx : ((compilePureAuxExpr Bnd posE).eval ρm).2.2 ≤ idxCap q) :
    GsInv q qep' u ((compilePureAuxExpr Bnd (cAcceptE (q + 1) sE pE newE posE)).eval ρm) := by
  have hdel := cDeleteE_gsInv (q := q) (qep' := qep') (qR := qR) (B0 := B0) sE posE ρm hs0
  dsimp only [cAcceptE]; rw [eval_cpa_letE, eval_cpa_pair, eval_cpa_pair, eval_cpa_pair]
  generalize hg1Eq : (compilePureAuxExpr Bnd (cDeleteE (q + 1) sE posE)).eval ρm = g1 at hdel
  generalize hp0Eq' : (compilePureAuxExpr Bnd pE).eval ρm = p0
  generalize hnewEq' : (compilePureAuxExpr Bnd newE).eval ρm = newSt at hnew
  generalize hposEq' : (compilePureAuxExpr Bnd posE).eval ρm = pos at hposEp hposIdx
  let ρ₁ := Env.cons (t := MT((.prod (FsGsRaw ℓ Pt) (.prod .bool (.prod (FsVpRaw ℓ Pt) posTy)))))
    (g1, p0, newSt, pos) ρm
  obtain ⟨hf1, _, _, hf4, hf5, hf6, hf7, hf8, _, hf10, hf11, hf12⟩ :=
    eval_cpa_cGsFields Bnd (.fst .v0) ρ₁
  have hs1Eq : (compilePureAuxExpr Bnd (.fst .v0)).eval ρ₁ = g1 := by dsimp only [ρ₁]; cpa_eval
  rw [hs1Eq] at hf1 hf4 hf5 hf6 hf7 hf8 hf10 hf11 hf12
  have hp0Eq : (compilePureAuxExpr Bnd (.fst (.snd .v0))).eval ρ₁ = p0 := by dsimp only [ρ₁]; cpa_eval
  have hst0Eq : (compilePureAuxExpr Bnd (.fst (.snd (.snd .v0)))).eval ρ₁ = newSt := by
    dsimp only [ρ₁]; cpa_eval
  have hpe : (compilePureAuxExpr Bnd (posEpoch (.snd (.snd (.snd .v0))))).eval ρ₁ = pos.2.1 := by
    dsimp only [posEpoch, ρ₁]; cpa_eval
  have hpi : (compilePureAuxExpr Bnd (posIdx (.snd (.snd (.snd .v0))))).eval ρ₁ = pos.2.2 := by
    dsimp only [posIdx, ρ₁]; cpa_eval
  rw [eval_cpa_cGsMk, hf5, hf6, hf7, hf8, hf11, hf12]
  refine ⟨?_, ?_, hdel.idx_le, hdel.tL_le, hdel.trans_len, hdel.trans_ok,
    hdel.chall_len, ?_, hdel.leaks_len, hdel.corrs_len⟩
  · intro vp hvp; dsimp only at hvp; rw [eval_cpa_pSet, hf1, hp0Eq, hst0Eq] at hvp
    cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hvp
    · rcases hvp with rfl | rfl <;> [exact hnew; exact hdel.vp_ok _ (Or.inr rfl)]
    · rcases hvp with rfl | rfl <;> [exact hdel.vp_ok _ (Or.inl rfl); exact hnew]
  · dsimp only; rw [eval_cpa_pSet, hf4, hp0Eq]
    have hmEp : (compilePureAuxExpr Bnd
        (maxN (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0)))
          (posEpoch (.snd (.snd (.snd .v0)))))).eval ρ₁ ≤ qep' + 2 := by
      rw [eval_cpa_maxN, eval_cpa_pGet, hp0Eq, hf4, hpe]; refine max_le ?_ hposEp
      split_ifs <;> [exact hdel.ep_le.2; exact hdel.ep_le.1]
    cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      [exact ⟨hmEp, hdel.ep_le.2⟩; exact ⟨hdel.ep_le.1, hmEp⟩]
  · intro e; dsimp only
    have hmMa : (compilePureAuxExpr Bnd
        (maxN (maxAccGet (cGsMaxAcc (.fst .v0)) (.fst (.snd .v0)) (posEpoch (.snd (.snd (.snd .v0)))))
          (posIdx (.snd (.snd (.snd .v0)))))).eval ρ₁ ≤ idxCap q := by
      rw [eval_cpa_maxN, eval_cpa_maxAccGet, hp0Eq, hf10, hpe, hpi]; refine max_le ?_ hposIdx
      split_ifs <;> [exact (hdel.maxAcc_le _).2; exact (hdel.maxAcc_le _).1]
    rw [cpa_maxAccSet]
    exact ⟨by rw [eval_maxAccSet_fst]; split_ifs <;> [exact hmMa; exact (hdel.maxAcc_le e).1],
      by rw [eval_maxAccSet_snd]; split_ifs <;> [exact hmMa; exact (hdel.maxAcc_le e).2]⟩

private theorem cGsSetWin_gsInv {u : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    (sE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt)) (bE : Expr (FO(B0)) Γ .bool) (ρ : Env (MCtx Γ))
    (hs : GsInv q qep' u ((compilePureAuxExpr Bnd sE).eval ρ)) :
    GsInv q qep' u ((compilePureAuxExpr Bnd (cGsSetWin sE bE)).eval ρ) := by
  dsimp only [cGsSetWin]; rw [eval_cpa_letE, eval_cpa_pair, eval_cpa_cGsMk]
  obtain ⟨f1, f2, _, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ :=
    eval_cpa_cGsFields Bnd (.fst .v0 : Expr _ (.prod (FsGsRaw ℓ Pt) .bool :: Γ) _)
      (.cons ((compilePureAuxExpr Bnd sE).eval ρ, (compilePureAuxExpr Bnd bE).eval ρ) ρ)
  rw [eval_cpa_fst, eval_cpa_v0] at f1 f2 f4 f5 f6 f7 f8 f9 f10 f11 f12
  dsimp only at f1 f2 f4 f5 f6 f7 f8 f9 f10 f11 f12
  rw [f1, f2, eval_cpa_snd, eval_cpa_v0, f4, f5, f6, f7, f8, f9, f10, f11, f12]
  exact ⟨hs.vp_ok, hs.ep_le, hs.idx_le, hs.tL_le, hs.trans_len, hs.trans_ok,
    hs.chall_len, hs.maxAcc_le, hs.leaks_len, hs.corrs_len⟩

private theorem commitEC_ok {used : ℕ} (ctx : DCtx)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u} {rExpr : Expr AFO Δ RSt} {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) (hr : isWireOnly rExpr = true)
    (esE : Expr (FO(B0)) Γ (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)))
    (sE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt)) (pE : Expr (FO(B0)) Γ .bool)
    (oldE newE : Expr (FO(B0)) Γ (FsVpRaw ℓ Pt)) (posE : Expr (FO(B0)) Γ posTy)
    (hesW : isWireOnly esE = true) (hsW : isWireOnly sE = true) (hpW : isWireOnly pE = true)
    (holdW : isWireOnly oldE = true) (hnewW : isWireOnly newE = true) (hposW : isWireOnly posE = true)
    (hPre : ∀ ρ, P ρ →
      let ρm := evalEnvMap envMap ρ
      GsInv q qep' (used + 1) ((compilePureAuxExpr Bnd esE).eval ρm).1 ∧
      MbHsInv q qep' (used + 1) (used + 1) (used + 1) ((compilePureAuxExpr Bnd esE).eval ρm).2.1 ∧
      GsInv q qep' (used + 1) ((compilePureAuxExpr Bnd sE).eval ρm) ∧
      VpInv q qep' (used + 1) (used + 1) ((compilePureAuxExpr Bnd newE).eval ρm) ∧
      ((compilePureAuxExpr Bnd posE).eval ρm).2.1 ≤ qep' + 2 ∧
      ((compilePureAuxExpr Bnd posE).eval ρm).2.2 ≤ idxCap q) :
    SSOK Bnd MSamp RQImpl envMap rExpr P
      (commitEC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la)
        (q + 1) esE sE pE oldE newE posE)
      (fun ρ y => GsInv q qep' (used + 1) y.1.2.1 ∧
        MbHsInv q qep' (used + 1) (used + 1) (used + 1) y.1.2.2.1 ∧
        y.2 = rExpr.eval ρ ∧ ∀ s_acc, y.1.1 = some s_acc → GsInv q qep' (used + 1) s_acc) 0 := by
  dsimp only [commitEC, hooksFSMultiBucketAuthC, fsMultiBucketAuthCommitC]
  have hStep0 : SSOK Bnd MSamp RQImpl envMap rExpr P
      (.ret (.pair esE (.pair (cAcceptE (q + 1) sE pE newE posE) (.pair pE (.pair oldE newE)))))
      (fun ρ v => GsInv q qep' (used + 1) v.1.1.1 ∧
        MbHsInv q qep' (used + 1) (used + 1) (used + 1) v.1.1.2.1 ∧
        VpInv q qep' (used + 1) (used + 1) v.1.2.2.2.2 ∧
        GsInv q qep' (used + 1) v.1.2.1 ∧ v.2 = rExpr.eval ρ) 0 :=
    sRet henv hr
      (by simp [cAcceptE, cDeleteE, CryptoGames.SM.Engine.cCompDeleteE,
        CryptoGames.SM.Engine.cCompSetE, CryptoGames.SM.Engine.cGsMk, cGsSt,
        CryptoGames.SM.Engine.cGsB, cGsWin, cGsEpoch, CryptoGames.SM.Engine.cGsIdx,
        cGsTL, cGsTrans, CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp,
        cGsMaxAcc, CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs,
        pSet, pGet, maxAccSet, maxAccGet, maxN, CryptoGames.SM.leN, CryptoGames.SM.posEq,
        CryptoGames.SM.boolEq, cRecPos, CryptoGames.SM.posSender, posEpoch, posIdx,
        noOpExpr, Expr.v0, Expr.v1, Expr.v2, noOpExpr_of_isWireOnly _ hesW,
        noOpExpr_of_isWireOnly _ hsW, noOpExpr_of_isWireOnly _ hpW,
        noOpExpr_of_isWireOnly _ holdW, noOpExpr_of_isWireOnly _ hnewW,
        noOpExpr_of_isWireOnly _ hposW])
      (fun ρ _ _ => let ρm := evalEnvMap envMap ρ
        ⟨exprFitsW_compile_wire Bnd esE hesW ρm,
         ⟨exprFitsW_cAcceptE Bnd (q + 1) ctx.hb.wf.fitL ctx.hb.wf.fitL1 sE pE newE posE ρm
            (exprFitsW_compile_wire Bnd sE hsW ρm) (exprFitsW_compile_wire Bnd pE hpW ρm)
            (exprFitsW_compile_wire Bnd newE hnewW ρm) (exprFitsW_compile_wire Bnd posE hposW ρm),
          ⟨exprFitsW_compile_wire Bnd pE hpW ρm,
            ⟨exprFitsW_compile_wire Bnd oldE holdW ρm, exprFitsW_compile_wire Bnd newE hnewW ρm⟩⟩⟩⟩)
      (fun ρ hp => by
        obtain ⟨hesG, hesH, hs0, hnew, hposEp, hposIdx⟩ := hPre ρ hp; cpa_eval
        exact ⟨hesG, hesH, hnew,
          cAcceptE_gsInv (u := used + 1) sE pE newE posE (evalEnvMap envMap ρ) hs0 hnew hposEp hposIdx,
          trivial⟩)
  refine sBind (Bk := 0) hStep0 ?_; have henv1 := henv_after hStep0 henv
  have hStep1 : SSOK Bnd MSamp RQImpl (envMapOfHenv henv1) (.snd (.var .zero))
      (fun ρ1 => P (envTl ρ1) ∧ GsInv q qep' (used + 1) (envHd ρ1).1.1.1 ∧
        MbHsInv q qep' (used + 1) (used + 1) (used + 1) (envHd ρ1).1.1.2.1 ∧
        VpInv q qep' (used + 1) (used + 1) (envHd ρ1).1.2.2.2.2 ∧
        GsInv q qep' (used + 1) (envHd ρ1).1.2.1 ∧ (envHd ρ1).2 = rExpr.eval (envTl ρ1))
      (.ret (.pair (.some (.snd (.snd (.snd (.snd .v0))))) (esH (.fst .v0))))
      (fun ρ1 w1 => GsInv q qep' (used + 1) (envHd ρ1).1.1.1 ∧
        MbHsInv q qep' (used + 1) (used + 1) (used + 1) (envHd ρ1).1.1.2.1 ∧
        VpInv q qep' (used + 1) (used + 1) (envHd ρ1).1.2.2.2.2 ∧
        GsInv q qep' (used + 1) (envHd ρ1).1.2.1 ∧ w1.2 = rExpr.eval (envTl ρ1) ∧
        w1.1.1 = some (envHd ρ1).1.2.2.2.2 ∧ w1.1.2 = (envHd ρ1).1.1.2.1) 0 :=
    sRet henv1 wk0 (by simp [esH, noOpExpr, Expr.v0]) (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ1 hp1 => by
      dsimp only [esH]; unroll_env; cpa_eval
      exact ⟨hp1.2.1, hp1.2.2.1, hp1.2.2.2.1, hp1.2.2.2.2.1, hp1.2.2.2.2.2, trivial, trivial⟩)
  refine sBind (Bk := 0) hStep1 ?_; have henv2 := henv_after hStep1 henv1
  refine sCaseOpt (Bn := 0) (Bs := 0) henv2 rfl (fun _ _ _ => trivial)
    (sRet henv2 wk0 (by simp [esMk, esG, noOpExpr, Expr.v0, Expr.v1])
      (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩) (fun ρ2 hp2 => by
        obtain ⟨hesG, hesH, _, _, hr2Eq, _, hh'Eq⟩ := hp2.1.2
        dsimp only [envMapOfHenv, esG]; unroll_env; cpa_eval
        exact ⟨hesG, hh'Eq.symm ▸ hesH, hr2Eq, fun _ h => nomatch h⟩))
    (sRet (isWireOnly_liftEnv1 henv2) wk1 rfl
      (fun _ _ _ => ⟨⟨⟨trivial, trivial, trivial⟩,
        ⟨exprFitsW_pSet trivial trivial trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial,
          ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
        ⟨trivial, ⟨trivial, trivial⟩⟩⟩)
      (fun ρ3 hp3 => by
        obtain ⟨hesG, hesH, hnew, hs1P, hr2Eq, hresEq, hh'Eq⟩ := hp3.1.2
        have hSomeEq : (e1 ρ3).1.1 = some (envHd ρ3) := by
          have h := hp3.2; rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v0] at h; exact h
        have hnewEq : envHd ρ3 = (e2 ρ3).1.2.2.2.2 := Option.some.inj (hSomeEq.symm.trans hresEq)
        dsimp only [envMapOfHenv, esG, esAbort]; unroll_env; cpa_eval
        refine ⟨hesG, hh'Eq.symm ▸ hesH, hr2Eq, fun s_acc hsAcc => ?_⟩
        rw [← Option.some.inj hsAcc]
        refine ⟨fun vp hvp => ?_, hs1P.ep_le, hs1P.idx_le, hs1P.tL_le, hs1P.trans_len,
          hs1P.trans_ok, hs1P.chall_len, hs1P.maxAcc_le, hs1P.leaks_len, hs1P.corrs_len⟩
        rcases cGsSetStP_vp_mem (e2 ρ3).1.2.1 (envHd ρ3) vp hvp with hOld | rfl
        · exact hs1P.vp_ok vp hOld
        · exact hnewEq ▸ hnew))

/-! ## §2. `deliverEC_ok` & `injectEC_ok` -/

private abbrev DlIjTup4Ty (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (FsVpRaw ℓ Pt) (.prod .nat (.prod .nat (.base .msg)))
private abbrev DlIjArgTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt))
    (.prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))
private abbrev DlIjRetTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg))))))
    (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt))

private abbrev DlIjPost (w n q qep' used : ℕ)
    (y : ((Option (Unit ⊕ (ℕ × (ℕ × Option (MsgT ℓ Pt)))) ×
      ((FsGsTy ℓ Pt).denote × (FsHsTy ℓ Pt).denote × Bool)) × RStD)) : Prop :=
  GsInv q qep' (used + 1) y.1.2.1 ∧ MbHsInv q qep' (used + 1) (used + 1) (used + 1) y.1.2.2.1 ∧
  RStI(w, 2 * (used + 1)) y.2 ∧
  ∀ t' i' mOut, y.1.1 = some (.inr (t', (i', mOut))) →
    t' ≤ used + 1 ∧ i' ≤ idxCap q ∧ (∀ m, mOut = some m → MsgOutOK ℓ n Pt m)

private abbrev DlIjStep0Post (w n q qep' used : ℕ)
    (v : (MT(DlIjArgTy ℓ Pt)).denote × RStD) : Prop :=
  GsInv q qep' used v.1.1.1 ∧ MbHsInv q qep' used used used v.1.1.2.1 ∧
  QEnc ℓ n v.1.2.2.2.2.1.1 ∧ v.1.2.2.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20 ∧
  LctSat w ℓ n Pt v.1.2.2.2 ∧ RStI(w, 2 * used) v.2

private abbrev DlIjPre (w n q qep' qR B0 used : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u) (rExpr : Expr AFO Δ RSt) (P : Env Δ → Prop)
    (esE : Expr (FO(B0)) Γ (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)))
    (argE : Expr (FO(B0)) Γ (.prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))) : Prop :=
  ∀ ρ, P ρ →
    let ρm := evalEnvMap envMap ρ
    GsInv q qep' used ((compilePureAuxExpr (Bnd(qep', qR, B0)) esE).eval ρm).1 ∧
    MbHsInv q qep' used used used ((compilePureAuxExpr (Bnd(qep', qR, B0)) esE).eval ρm).2.1 ∧
    QEnc ℓ n ((compilePureAuxExpr (Bnd(qep', qR, B0)) argE).eval ρm).2.2.2.1.1 ∧
    (((compilePureAuxExpr (Bnd(qep', qR, B0)) argE).eval ρm).2.2.2.1.1).length ≤ n + 4 * ℓ + 2 ^ 20 ∧
    LctSat w ℓ n Pt ((compilePureAuxExpr (Bnd(qep', qR, B0)) argE).eval ρm).2.2 ∧
    RStI(w, 2 * used) (rExpr.eval ρ)

private abbrev DeliverAccPre (w n q qep' used : ℕ) {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ5 : Env (MT(DlIjTup4Ty ℓ Pt) :: MT((.opt (DlIjTup4Ty ℓ Pt))) ::
      .prod (MT((.prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt)))) RSt ::
      MT(FsRecRaw ℓ Pt) :: .prod (MT(DlIjArgTy ℓ Pt)) RSt :: Δ)) : Prop :=
  let tup4 := envHd ρ5; let r1 := e3 ρ5
  GsInv q qep' (used + 1) (e4 ρ5).1.1.1 ∧ MbHsInv q qep' (used + 1) (used + 1) (used + 1) (e2 ρ5).1.2 ∧
  RStI(w, 2 * (used + 1)) (e2 ρ5).2 ∧ VpInv q qep' (used + 1) (used + 1) tup4.1 ∧
  tup4.2.1 ≤ used + 1 ∧ tup4.2.2.1 ≤ idxCap q ∧ MsgOutOK ℓ n Pt tup4.2.2.2 ∧
  r1.1.2.1 ≤ qep' + 2 ∧ r1.1.2.2 ≤ idxCap q ∧ SendOK ℓ r1.2.1

private abbrev InjectVRPre (w n q qep' used : ℕ) {Δ : List (Ty (atomicSig ℓ Pt))}
    (ρ4 : Env (MT(DlIjTup4Ty ℓ Pt) :: MT((.opt (DlIjTup4Ty ℓ Pt))) ::
      .prod (MT((.prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt)))) RSt ::
      .prod (MT(DlIjArgTy ℓ Pt)) RSt :: Δ)) : Prop :=
  let tup4 := envHd ρ4
  GsInv q qep' (used + 1) (e3 ρ4).1.1.1 ∧ MbHsInv q qep' (used + 1) (used + 1) (used + 1) (e2 ρ4).1.2 ∧
  RStI(w, 2 * (used + 1)) (e2 ρ4).2 ∧ VpInv q qep' (used + 1) (used + 1) tup4.1 ∧
  tup4.2.1 ≤ used + 1 ∧ tup4.2.2.1 ≤ idxCap q ∧ MsgOutOK ℓ n Pt tup4.2.2.2

private theorem dlIj_step0_ok {used : ℕ}
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u} {rExpr : Expr AFO Δ RSt} {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) (hr : isWireOnly rExpr = true)
    (esE : Expr (FO(B0)) Γ (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)))
    (argE : Expr (FO(B0)) Γ (.prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct))))
    (hesW : isWireOnly esE = true) (hargW : isWireOnly argE = true)
    (hPre : DlIjPre w n q qep' qR B0 used envMap rExpr P esE argE) :
    SSOK Bnd MSamp RQImpl envMap rExpr P (.ret (.pair esE argE))
      (fun _ => DlIjStep0Post w n q qep' used) 0 :=
  sRet henv hr (by simp [noOpExpr, noOpExpr_of_isWireOnly _ hesW, noOpExpr_of_isWireOnly _ hargW])
    (fun ρ _ _ => ⟨exprFitsW_compile_wire Bnd esE hesW (evalEnvMap envMap ρ),
      exprFitsW_compile_wire Bnd argE hargW (evalEnvMap envMap ρ)⟩) hPre

private theorem dlIj_cInTransit_ok {used : ℕ} (ctx : DCtx)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    {ι₁ : Type 0} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : ReductionDsl.Iface (FsSig ℓ Pt) T₁} {I₂ : ReductionDsl.Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [MT(I₁.smp.sDom s), .prod IdKey IdKey] MT(I₁.smp.sTy s))
    (queryM : (g : I₁.Tag) → Comp AFO I₂ [MT(I₁.dom g), .prod IdKey IdKey] MT(I₁.cod g)) :
    let env1 := liftEnvFst (a := MT(DlIjArgTy ℓ Pt)) (rStTy := RSt) envMap
    let P1 : Env (.prod (MT(DlIjArgTy ℓ Pt)) RSt :: Δ) → Prop :=
      fun ρ1 => DlIjStep0Post w n q qep' used (envHd ρ1)
    let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
    SOK (fun ρ₀ => ∃ ρ1, P1 ρ1 ∧ ρ₀ = evalEnvMap env1 ρ1)
      (LReE (compilePureAuxExpr M₀ (CryptoGames.SM.Engine.cInTransitE (q + 1)
        (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) :
        Expr (FO(B0)) (DlIjArgTy ℓ Pt :: Γ) (.opt (FsRecRaw ℓ Pt)))))
      (fun _ rOpt => ∀ rec, rOpt = some rec → rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
        SendOK ℓ rec.2.1 ∧ (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
      (used * (ctx.qb.qPtEq + 370000000)) := by
  intro env1 P1 M₀
  exact cInTransitE_fs_ok ctx.hb ctx.qb (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))
    (noOpE_wire (qep' := qep') (qR := qR) (B0 := B0) (Γ := DlIjArgTy ℓ Pt :: Γ) (envMap := env1)
      (P := P1) (Q := GsInv q qep' used) sampM queryM (esG (.fst .v0)) (by wire_ok)
      fun ρ1 hp1 => by rw [env_cons_eta ρ1]; exact hp1.1)
    (noOpE_wire (qep' := qep') (qR := qR) (B0 := B0) (Γ := DlIjArgTy ℓ Pt :: Γ) (envMap := env1)
      (P := P1) (Q := fun _ => True) sampM queryM (otherE (.fst (.snd .v0))) (by wire_ok)
      fun _ _ => trivial)
    (noOpE_wire (qep' := qep') (qR := qR) (B0 := B0) (Γ := DlIjArgTy ℓ Pt :: Γ) (envMap := env1)
      (P := P1) (Q := fun (c : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        c.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20)
      sampM queryM (.snd (.snd .v0)) rfl fun ρ1 hp1 => by rw [env_cons_eta ρ1]; exact hp1.2.2.2.1)

private theorem exprFitsW_cMustBeCorrectE_fs {used : ℕ} (hb : FsAuthStepBudget w ℓ n q qep' tL)
    {Γ : List (Ty (FsSig ℓ Pt))} (sE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt))
    (pE : Expr (FO(B0)) Γ .bool) (rE : Expr (FO(B0)) Γ (FsRecRaw ℓ Pt))
    (hsW : isWireOnly sE = true) (hpW : isWireOnly pE = true) (hrW : isWireOnly rE = true)
    (ρ : Env (MCtx Γ)) (hs : GsInv q qep' used ((compilePureAuxExpr Bnd sE).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr Bnd (cMustBeCorrectE (q + 1) maxForwardJumps sE pE rE)) ρ := by
  have hma_le : (if (compilePureAuxExpr Bnd pE).eval ρ then
        ((compilePureAuxExpr Bnd sE).eval ρ).2.2.2.2.2.2.2.2.2.1.2
      else ((compilePureAuxExpr Bnd sE).eval ρ).2.2.2.2.2.2.2.2.2.1.1)
      ((compilePureAuxExpr Bnd rE).eval ρ).1.2.1 ≤ idxCap q := by
    cases (compilePureAuxExpr Bnd pE).eval ρ <;> [exact (hs.maxAcc_le _).1; exact (hs.maxAcc_le _).2]
  exact ⟨⟨exprFitsW_compile_wire Bnd sE hsW ρ, exprFitsW_compile_wire Bnd pE hpW ρ,
      exprFitsW_compile_wire Bnd rE hrW ρ⟩,
    ⟨⟨trivial, trivial⟩, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩,
    exprFitsW_leN trivial ⟨⟨exprFitsW_maxAccGet trivial trivial trivial,
      fits_mono (by omega) hb.wf.fitMaxAcc,
      fits_mono (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.add_le_add_right hma_le maxForwardJumps)))
        hb.wf.fitMaxAcc⟩, hb.wf.fit1,
      fits_mono (Nat.le_succ_of_le (Nat.succ_le_succ (Nat.add_le_add_right hma_le maxForwardJumps)))
        hb.wf.fitMaxAcc⟩⟩

private theorem exprFitsW_cTrivialE_fs {used : ℕ} (hb : FsAuthStepBudget w ℓ n q qep' tL)
    {Γ : List (Ty (FsSig ℓ Pt))} (sE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt))
    (posE : Expr (FO(B0)) Γ posTy) (hsW : isWireOnly sE = true) (hpW : isWireOnly posE = true)
    (ρ : Env (MCtx Γ)) (hs : GsInv q qep' used ((compilePureAuxExpr Bnd sE).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr Bnd (cTrivialE (q + 1) 3 sE posE)) ρ :=
  ⟨⟨exprFitsW_compile_wire Bnd sE hsW ρ, exprFitsW_compile_wire Bnd posE hpW ρ⟩,
    exprFitsW_orE ⟨⟨trivial, trivial⟩, ⟨exprFitsW_pGet trivial trivial, trivial⟩, trivial⟩
      ⟨⟨hb.wf.fitL, trivial, fun _ _ => exprFitsW_posEq trivial trivial⟩,
       exprFitsW_healedByE trivial trivial fun x hx =>
         ⟨hb.wf.fit3, fits_mono (Nat.add_le_add_right (hs.tL_le x hx) 3) hb.wf.fitQep2⟩⟩⟩

private theorem deliver_outE_fits (hL : Fits w (q + 1))
    {a b c d e g : Ty (FsSig ℓ Pt)} {Γ : List (Ty (FsSig ℓ Pt))} :
    let finCtx := a :: b :: .prod c (.prod .nat (.prod .nat (.base .msg))) :: d :: e ::
      FsRecRaw ℓ Pt :: .prod (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)) g :: Γ
    let eOut : Expr (FO(B0)) finCtx
        (.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))) :=
      .some (.inr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
        (.ite (cChallContainsE (q + 1) (esG (.fst .v6)) (cRecPos .v5))
          .none (.some (.snd (.snd (.snd .v2))))))))
    ∀ ρ₀ : Env (MCtx finCtx), exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr Bnd eOut) ρ₀ := by
  intro finCtx eOut ρ₀; dsimp only [eOut]
  rw [fits_cpa_some, fits_cpa_inr, fits_cpa_pair, fits_cpa_pair, fits_cpa_ite]
  refine ⟨by rw [fits_cpa_fst, fits_cpa_snd, fits_cpa_v2]; trivial,
    by rw [fits_cpa_fst, fits_cpa_snd, fits_cpa_snd, fits_cpa_v2]; trivial, ?_, ?_⟩
  · dsimp only [cChallContainsE, CryptoGames.SM.Engine.cGsChall, cRecPos, esG,
      Expr.v0, Expr.v1, Expr.v5, Expr.v6, compilePureAuxExpr, exprFitsW]
    exact ⟨⟨trivial, trivial⟩, hL, trivial, fun _ _ => exprFitsW_posEq trivial trivial⟩
  · split_ifs
    · trivial
    · rw [fits_cpa_some, fits_cpa_snd, fits_cpa_snd, fits_cpa_snd, fits_cpa_v2]; trivial

omit [BitCodec Pt] in
private theorem deliver_outE_eval {a b c : Ty (FsSig ℓ Pt)} {Γ : List (Ty (FsSig ℓ Pt))}
    (chE : Expr (FO(B0)) (a :: b :: .prod c (.prod .nat (.prod .nat (.base .msg))) :: Γ) .bool)
    (s_acc : (MT(a)).denote) (accYr_1 : (MT(b)).denote)
    (tup4 : (MT((.prod c (.prod .nat (.prod .nat (.base .msg)))))).denote)
    (ρ_rest : Env (MCtx Γ)) :
    let Γ3 := a :: b :: .prod c (.prod .nat (.prod .nat (.base .msg))) :: Γ
    let eOut : Expr (FO(B0)) Γ3 (.opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))) :=
      .some (.inr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
        (.ite chE .none (.some (.snd (.snd (.snd .v2))))))))
    ∀ (t'' i'' : ℕ) (mOut : Option (MsgT ℓ Pt)),
      (compilePureAuxExpr Bnd eOut).eval (.cons s_acc (.cons accYr_1 (.cons tup4 ρ_rest))) =
        some (.inr (t'', (i'', mOut))) →
      t'' = tup4.2.1 ∧ i'' = tup4.2.2.1 ∧ (∀ m : MsgT ℓ Pt, mOut = some m → m = tup4.2.2.2) := by
  intro Γ3 eOut t'' i'' mOut hEq; dsimp only [Γ3, eOut] at hEq
  cpa_eval_at hEq; simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hEq
  obtain ⟨ht, hi, hmOut⟩ := hEq; refine ⟨ht.symm, hi.symm, fun m hm => ?_⟩
  by_cases hch : (compilePureAuxExpr Bnd chE).eval (.cons s_acc (.cons accYr_1 (.cons tup4 ρ_rest))) = true
  · simp only [hch] at hmOut; subst hmOut; cases hm
  · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hmOut; subst hmOut; cases hm; rfl

private theorem deliverEC_afterAcc_ok {used : ℕ} (ctx : DCtx)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) :
    let accCtx : List (Ty (FsSig ℓ Pt)) :=
      DlIjTup4Ty ℓ Pt :: .opt (DlIjTup4Ty ℓ Pt) ::
        .prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt) ::
        FsRecRaw ℓ Pt :: DlIjArgTy ℓ Pt :: Γ
    let env5 := liftEnv1 (a := MT(DlIjTup4Ty ℓ Pt)) (liftEnv1 (a := MT((.opt (DlIjTup4Ty ℓ Pt))))
      (liftEnvFst (a := MT((.prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt)))) (rStTy := RSt)
        (liftEnv1 (a := MT(FsRecRaw ℓ Pt)) (liftEnvFst (a := MT(DlIjArgTy ℓ Pt)) (rStTy := RSt) envMap))))
    let hk := hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la
    let bEqM := 1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000
    SSOK Bnd MSamp RQImpl (Γ := accCtx) (t := DlIjRetTy ℓ Pt) env5
      (exprWk1 (exprWk1 (.snd (.var .zero)))) (DeliverAccPre w n q qep' used)
      (.bind (commitEC hk (q + 1) (esSetH (.fst .v4) (.snd .v2)) (esG (.fst .v4)) (.fst (.snd .v4))
          (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4))) (.fst .v0) (cRecPos .v3))
        (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0)))
          (.ret (.pair (.some (.inr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
                (.ite (cChallContainsE (q + 1) (esG (.fst .v6)) (cRecPos .v5))
                  .none (.some (.snd (.snd (.snd .v2)))))))))
            (esSetG (.snd .v1) (.ite (.and (.and (.bool false)
                  (cMustBeCorrectE (q + 1) maxForwardJumps (esG (.fst .v6)) (.fst (.snd .v6)) .v5))
                (.not (.and (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5)))
                  (.and (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5)))
                    (.op (O := FO(B0)) CKAOp.eqM (.pair (.snd (.snd (.snd .v2))) (cRecMsg .v5)))))))
                (cGsSetWin .v0 (.bool true)) .v0))))))
      (fun _ => DlIjPost w n q qep' used) (0 + bEqM) := by
  intro accCtx env5 hk bEqM
  let henv5 : ∀ ⦃u⦄ (v : Var (MCtx accCtx) u), isWireOnly (env5 v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst
      (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst henv))))
  have hCommit := commitEC_ok (gMain := gMain) (par := par) (P := DeliverAccPre w n q qep' used)
    ctx henv5 wk2 (esSetH (.fst .v4) (.snd .v2)) (esG (.fst .v4)) (.fst (.snd .v4))
    (pGet (cGsSt (esG (.fst .v4))) (.fst (.snd .v4))) (.fst .v0) (cRecPos .v3)
    (by wire_ok) (by wire_ok) (by wire_ok) (by wire_ok) (by wire_ok) (by wire_ok)
    (fun ρ5 hp5 => by
      dsimp only [envMapOfHenv, env5, esG, cRecPos]; unroll_env; cpa_eval
      exact ⟨hp5.1, hp5.2.1, hp5.1, hp5.2.2.2.1, hp5.2.2.2.2.2.2.2.1, hp5.2.2.2.2.2.2.2.2.1⟩)
  refine sBind (Bk := bEqM) hCommit ?_; have henv6 := henv_after hCommit henv5
  refine sCaseOpt (Bn := 0) (Bs := bEqM) henv6 rfl (fun _ _ _ => trivial)
    (sRet henv6 wk0 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ6 hp6 => by
      have hrEq : (envHd ρ6).2 = (e3 ρ6).2 := by have h := hp6.1.2.2.2.1; rw [eval_wk2_var0_snd_eq] at h; exact h
      unroll_env; cpa_eval
      exact ⟨hp6.1.2.1, hp6.1.2.2.1, hrEq ▸ hp6.1.1.2.2.1, fun _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv6; intro henv7
  let P_fin : EnvOfHenv henv7 → Prop := fun ρ7 =>
    GsInv q qep' (used + 1) (e6 ρ7).1.1.1 ∧ GsInv q qep' (used + 1) (envHd ρ7) ∧
    MbHsInv q qep' (used + 1) (used + 1) (used + 1) (e1 ρ7).1.2.2.1 ∧
    RStI(w, 2 * (used + 1)) (e1 ρ7).2 ∧ (e2 ρ7).2.1 ≤ used + 1 ∧
    (e2 ρ7).2.2.1 ≤ idxCap q ∧ MsgOutOK ℓ n Pt (e2 ρ7).2.2.2 ∧ SendOK ℓ (e5 ρ7).2.1
  apply SubstSrcOK.of_pre_le P_fin (fun ρ7 hp7 => by
      obtain ⟨⟨hpAcc, _, hhAcc, hrEq, hsAccPost⟩, hSomeEq⟩ := hp7
      rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v0] at hSomeEq
      rw [eval_wk2_var0_snd_eq] at hrEq
      exact ⟨hpAcc.1, hsAccPost (envHd ρ7) hSomeEq, hhAcc, hrEq ▸ hpAcc.2.2.1,
        hpAcc.2.2.2.2.1, hpAcc.2.2.2.2.2.1, hpAcc.2.2.2.2.2.2.1, hpAcc.2.2.2.2.2.2.2.2.2⟩) le_rfl
  let finCtx : List (Ty (FsSig ℓ Pt)) :=
    FsGsRaw ℓ Pt :: .prod (.opt (FsGsRaw ℓ Pt)) (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)) :: accCtx
  let env7 := envMapOfHenv henv7
  have hEnv7 : ∀ ρ7, evalEnvMap env7 ρ7 =
      .cons (envHd ρ7) (.cons (e1 ρ7).1 (.cons (e2 ρ7) (.cons (e3 ρ7)
        (.cons (e4 ρ7).1 (.cons (e5 ρ7) (.cons (e6 ρ7).1 (evalEnvMap envMap (t7 ρ7)))))))) :=
    fun _ => by dsimp only [env7, envMapOfHenv, henv6, env5]; unroll_env
  refine sRetSrc (Pe := fun ρe => ∃ ρ7, P_fin ρ7 ∧ ρe = evalEnvMap env7 ρ7)
    (Qe := fun _ (y : (MT(DlIjRetTy ℓ Pt)).denote) =>
      GsInv q qep' (used + 1) y.2.1 ∧ MbHsInv q qep' (used + 1) (used + 1) (used + 1) y.2.2.1 ∧
      ∀ t' i' mOut, y.1 = some (.inr (t', (i', mOut))) →
        t' ≤ used + 1 ∧ i' ≤ idxCap q ∧ (∀ m, mOut = some m → MsgOutOK ℓ n Pt m))
    (Be := bEqM) henv7 wk1 (fun ρ7 hp7 => ⟨ρ7, hp7, rfl⟩)
    (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => by
      let nO {t} {Q} := noOpE (idOf := idOf) (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR)
        (B0 := B0) (Γ := finCtx) (envMap := env7) (P := P_fin) (t := t) (Q := Q) sampM queryM
      let nOT {t} := noOpE_triv (idOf := idOf) (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR)
        (B0 := B0) (Γ := finCtx) (envMap := env7) (P := P_fin) (t := t) sampM queryM
      let nOW {t} {Q} := noOpE_wire (idOf := idOf) (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR)
        (B0 := B0) (Γ := finCtx) (envMap := env7) (P := P_fin) (t := t) (Q := Q) sampM queryM
      have hOutE := nO (t := .opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg))))))
        (Q := fun out => ∀ t' i' mOut, out = some (.inr (t', (i', mOut))) →
          t' ≤ used + 1 ∧ i' ≤ idxCap q ∧ (∀ m, mOut = some m → MsgOutOK ℓ n Pt m))
        (.some (.inr (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2)))
          (.ite (cChallContainsE (q + 1) (esG (.fst .v6)) (cRecPos .v5))
            .none (.some (.snd (.snd (.snd .v2))))))))) rfl
        (fun ρ7 _ _ => deliver_outE_fits (qep' := qep') (qR := qR) (B0 := B0) ctx.hb.wf.fitL
          (evalEnvMap env7 ρ7))
        (fun ρ7 hp7 t'' i'' mOut hEq => by
          rw [hEnv7 ρ7] at hEq
          obtain ⟨ht'', hi'', hmEq⟩ := deliver_outE_eval (qep' := qep') (qR := qR) (B0 := B0)
            (cChallContainsE (q + 1) (esG (.fst .v6)) (cRecPos .v5)) (envHd ρ7) (e1 ρ7).1 (e2 ρ7)
            (.cons (e3 ρ7) (.cons (e4 ρ7).1 (.cons (e5 ρ7) (.cons (e6 ρ7).1 (evalEnvMap envMap (t7 ρ7))))))
            t'' i'' mOut hEq
          exact ⟨ht'' ▸ hp7.2.2.2.2.1, hi'' ▸ hp7.2.2.2.2.2.1,
            fun m hm => hmEq m hm ▸ hp7.2.2.2.2.2.2.1⟩)
      have hMust := nOT (.and (.bool false)
          (cMustBeCorrectE (q + 1) maxForwardJumps (esG (.fst .v6)) (.fst (.snd .v6)) .v5)) rfl
        (fun ρ7 hp7 _ => by
          rw [fits_cpa_and, fits_cpa_bool]
          exact ⟨trivial, exprFitsW_cMustBeCorrectE_fs (qR := qR) (B0 := B0) (used := used + 1)
            ctx.hb (esG (.fst .v6)) (.fst (.snd .v6)) .v5 (by wire_ok) (by wire_ok) (by wire_ok)
            (evalEnvMap env7 ρ7) (by dsimp only [esG]; rw [hEnv7 ρ7]; cpa_eval; exact hp7.1)⟩)
      have hM1 := nOW (t := .base .msg) (Q := MsgOutOK ℓ n Pt) (.snd (.snd (.snd .v2))) rfl
        (fun ρ7 hp7 => by rw [hEnv7 ρ7]; cpa_eval; exact hp7.2.2.2.2.2.2.1)
      have hM2 := nOW (t := .base .msg) (Q := SendOK ℓ) (cRecMsg .v5) rfl
        (fun ρ7 hp7 => by dsimp only [cRecMsg]; rw [hEnv7 ρ7]; cpa_eval; exact hp7.2.2.2.2.2.2.2)
      have hBad := (liftReE_and hMust (liftReE_not (liftReE_and
        (nOT (.eqN (.fst (.snd .v2)) (posEpoch (cRecPos .v5))) rfl fun _ _ _ => ⟨trivial, trivial⟩)
        (liftReE_and (nOT (.eqN (.fst (.snd (.snd .v2))) (posIdx (cRecPos .v5))) rfl
            fun _ _ _ => ⟨trivial, trivial⟩)
          (eqMOp_deliver_ok (B0 := B0) ctx.hb ctx.qb (.snd (.snd (.snd .v2))) (cRecMsg .v5) hM1 hM2))))).conseq
        (B' := bEqM) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
      have hSetWinTrue := nO (t := FsGsRaw ℓ Pt) (Q := GsInv q qep' (used + 1))
        (cGsSetWin .v0 (.bool true)) rfl
        (fun _ _ _ => ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial,
          ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (fun ρ7 hp7 => cGsSetWin_gsInv (q := q) (qep' := qep') (qR := qR) (B0 := B0) .v0 (.bool true)
          (evalEnvMap env7 ρ7) (by rw [hEnv7 ρ7]; cpa_eval; exact hp7.2.1))
      have hGFinal := (liftReE_ite hBad hSetWinTrue (nO (t := FsGsRaw ℓ Pt)
          (Q := GsInv q qep' (used + 1)) .v0 rfl (fun _ _ _ => trivial)
          (fun ρ7 hp7 => by rw [hEnv7 ρ7]; cpa_eval; exact hp7.2.1))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero bEqM).le
      have hSetG := liftReE_letE (Qb := fun _ (es : (FsGsTy ℓ Pt).denote × (FsHsTy ℓ Pt).denote × Bool) =>
          GsInv q qep' (used + 1) es.1 ∧ MbHsInv q qep' (used + 1) (used + 1) (used + 1) es.2.1)
        (liftReE_pair (nO (t := esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt))
          (Q := fun es => MbHsInv q qep' (used + 1) (used + 1) (used + 1) es.2.1) (.snd .v1) rfl
          (fun _ _ _ => trivial) (fun ρ7 hp7 => by rw [hEnv7 ρ7]; cpa_eval; exact hp7.2.2.1)) hGFinal)
        (SessOK.liftRe_ret (B := 0)
          (.pair (.snd (.var .zero)) (.pair (.fst (.snd (.fst (.var .zero))))
            (.snd (.snd (.fst (.var .zero)))))) rfl
          (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ' hp' _ => by rw [env_cons_eta ρ']; exact ⟨hp'.2.2, hp'.2.1⟩) (fun _ _ _ => le_rfl))
      exact (liftReE_pair hOutE hSetG).conseq
        (fun _ h => h) (fun _ _ _ ⟨hout, hg, hh⟩ => ⟨hg, hh, hout⟩) (by dsimp only [bEqM]; omega))
    (fun ρ7 _ hp7 ⟨hg, hh, hout⟩ => by rw [eval_wk1_var0_snd_eq]; exact ⟨hg, hh, hp7.2.2.2.1, hout⟩)

private theorem deliverEC_ok {used : ℕ} (ctx : DCtx) (hused : used < q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u} {rExpr : Expr AFO Δ RSt} {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) (hr : isWireOnly rExpr = true)
    (esE : Expr (FO(B0)) Γ (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)))
    (argE : Expr (FO(B0)) Γ (.prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct))))
    (hesW : isWireOnly esE = true) (hargW : isWireOnly argE = true)
    (hPre : DlIjPre w n q qep' qR B0 used envMap rExpr P esE argE) :
    SSOK Bnd MSamp RQImpl envMap rExpr P
      (deliverEC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la)
        (q + 1) maxForwardJumps (bucketAuthCfgEC 1 tL) esE argE)
      (fun _ => DlIjPost w n q qep' used) (deliverBudget n q used Bbv ctx.qb qB) := by
  let bTr := used * (ctx.qb.qPtEq + 370000000)
  let bVR := startRecvBudget q Bbv ctx.qb + fsRecvBudget n used ctx.qb qB
  let bEqM := 1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000
  have hStep0 := dlIj_step0_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (qep' := qep') (qR := qR) (B0 := B0) (sIdxTarget := sIdxTarget)
    (stage := stage) (la := la) henv hr esE argE hesW hargW hPre
  dsimp only [deliverEC, bucketAuthCfgEC]
  refine sBind (Bk := bTr + bVR + bEqM) hStep0 ?_
    (by dsimp only [deliverBudget, bTr, bVR, bEqM]; omega)
  have henv1 := henv_after hStep0 henv
  refine sIte (Bc := 0) (Bd := bTr + bVR + bEqM) henv1 rfl
    (fun _ _ _ => exprFitsW_orE trivial trivial)
    (sRet henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ1 hp1 => by
      rw [env_cons_eta ρ1]
      exact ⟨hp1.1.2.1.mono (Nat.le_succ _),
        hp1.1.2.2.1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
        hp1.1.2.2.2.2.2.2.mono le_rfl (by omega) le_rfl, fun _ _ _ h => nomatch h⟩)) ?_
  let P1 : EnvOfHenv henv1 → Prop := fun ρ1 => DlIjStep0Post w n q qep' used (envHd ρ1)
  apply SubstSrcOK.of_pre_le P1 (fun _ hp1 => hp1.1.2)
    (show bTr + max 0 (bVR + bEqM) ≤ bTr + bVR + bEqM by omega)
  refine SubstSrcOK.caseOpt_src (M := Bnd) (Γ := DlIjArgTy ℓ Pt :: Γ)
    (a := FsRecRaw ℓ Pt) (Be := bTr) (Bn := 0) (Bs := bVR + bEqM) henv1
    (P₀ := fun ρ₀ => ∃ ρ1, P1 ρ1 ∧ ρ₀ = evalEnvMap _ ρ1)
    (Qe₀ := fun _ rOpt => ∀ rec, rOpt = some rec → rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
      SendOK ℓ rec.2.1 ∧ (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
    (Qe := fun _ rOpt => ∀ rec, rOpt = some rec → rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
      SendOK ℓ rec.2.1 ∧ (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
    (on_mkFsBundle _ fun sampM queryM => dlIj_cInTransit_ok ctx sampM queryM)
    (fun ρ1 hp1 => ⟨ρ1, hp1, rfl⟩) (fun _ _ _ h => h)
    (sRet henv1 wk0 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ1 hp1 => by
      rw [env_cons_eta ρ1]
      exact ⟨hp1.1.1.mono (Nat.le_succ _),
        hp1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
        hp1.1.2.2.2.2.2.mono le_rfl (by omega) le_rfl, fun _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv1; intro henv2
  let P_r1 : EnvOfHenv henv2 → Prop := fun ρ2 =>
    let r1 := envHd ρ2; let es0 := (e1 ρ2).1.1; let c0 := (e1 ρ2).1.2.2
    GsInv q qep' used es0.1 ∧ MbHsInv q qep' used used used es0.2.1 ∧
    r1.1.2.1 ≤ qep' + 2 ∧ r1.1.2.2 ≤ used ∧ SendOK ℓ r1.2.1 ∧
    QEnc ℓ n c0.2.2.1.1 ∧ LctSat w ℓ n Pt c0.2 ∧ RStI(w, 2 * used) (e1 ρ2).2
  apply SubstSrcOK.of_pre_le P_r1
    (fun ρ2 hp2 => let ⟨rEp, rIdx, rMsg, _⟩ := hp2.2 (envHd ρ2) rfl
      ⟨hp2.1.1, hp2.1.2.1, rEp, rIdx, rMsg, hp2.1.2.2.1, hp2.1.2.2.2.2.1, hp2.1.2.2.2.2.2⟩) le_rfl
  have hVR := vRecvC_ok (gMain := gMain) (par := par) (P := P_r1) ctx hused henv2 wk1
    (esH (.fst .v1)) (esG (.fst .v1)) (.fst (.snd .v1))
    (pGet (cGsSt (esG (.fst .v1))) (.fst (.snd .v1))) (.snd (.snd .v1)) (.some .v0)
    rfl rfl rfl (by wire_ok) rfl rfl
    (fun ρ2 hp2 => by
      obtain ⟨hg0, hh0, _, _, rMsg, heEnc, heSat, hr0⟩ := hp2; rw [env_eta2 ρ2]
      exact ⟨hh0, gsInv_vp_pGet hg0 _, hg0.tL_le, heEnc, heSat,
        fun r hr => by cases hr; exact rMsg, hr0⟩)
  refine sBind (Bk := bEqM) hVR ?_; have henv3 := henv_after hVR henv2
  refine sCaseOpt (Bn := 0) (Bs := bEqM) henv3 rfl (fun _ _ _ => trivial)
    (sRet henv3 wk0 rfl (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩) (fun ρ3 hp3 => by
      rw [env_eta3 ρ3]
      exact ⟨hp3.1.1.1.mono (Nat.le_succ _), hp3.1.2.1, hp3.1.2.2.1, fun _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv3; intro henv4
  refine sCaseOpt (Bn := 0) (Bs := bEqM) henv4 rfl (fun _ _ _ => trivial)
    (sRet henv4 wk1 rfl
      (fun ρ4 hp4 _ => by
        refine ⟨trivial, ⟨⟨⟨trivial, exprFitsW_cMustBeCorrectE_fs (qR := qR) (used := used) ctx.hb
          (esG (.fst .v3)) (.fst (.snd .v3)) .v2 rfl rfl rfl _
          (by dsimp only [envMapOfHenv, esG]; unroll_env; cpa_eval; exact hp4.1.1.1.1)⟩, ?_⟩,
          ⟨trivial, trivial⟩⟩⟩
        split_ifs
        · exact ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial,
            ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        · exact trivial)
      (fun ρ4 hp4 => by
        dsimp only [envMapOfHenv, henv4, henv3, henv2, henv1, esMk, esG, esAbort]; unroll_env
        simp only [eval_cpa_pair, eval_cpa_some, eval_cpa_inl, eval_cpa_unit, eval_cpa_ite,
          eval_cpa_and, eval_cpa_bool, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          eval_cpa_fst, eval_cpa_snd, eval_cpa_v1, eval_cpa_v3]
        exact ⟨hp4.1.1.1.1.mono (Nat.le_succ _), hp4.1.1.2.1, hp4.1.1.2.2.1,
          fun _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv4; intro henv5
  apply SubstSrcOK.of_pre_le (DeliverAccPre w n q qep' used) (fun ρ5 hp5 => by
      obtain ⟨⟨⟨hpR1, hh', hr', hVRPost⟩, hSome1⟩, hSome2⟩ := hp5
      dsimp only [envMapOfHenv] at hSome1 hSome2
      unroll_env_at hSome1; unroll_env_at hSome2; cpa_eval_at hSome1; cpa_eval_at hSome2
      obtain ⟨hst', ht', hi', hm'⟩ := hVRPost (envHd ρ5).1 (envHd ρ5).2.1 (envHd ρ5).2.2.1
        (envHd ρ5).2.2.2 (hSome1.trans (congrArg some hSome2))
      have hrIdxMax : (e3 ρ5).1.2.2 ≤ idxCap q :=
        (hpR1.2.2.2.1.trans ((Nat.le_of_lt hused).trans
          ((Nat.le_mul_of_pos_right q (Nat.succ_pos _)).trans
            (Nat.mul_le_mul_right _ (by omega))))).trans (le_max_left _ _)
      exact ⟨hpR1.1.mono (Nat.le_succ _), hh', hr', hst', ht', hi', hm',
        hpR1.2.2.1, hrIdxMax, hpR1.2.2.2.2.1⟩) (Nat.zero_add bEqM).le
  exact deliverEC_afterAcc_ok (gMain := gMain) (par := par) ctx henv

private theorem inject_nontrivial_fits_and_eval {used : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    (vgE : Expr (FO(B0)) (DlIjTup4Ty ℓ Pt :: .opt (DlIjTup4Ty ℓ Pt) ::
      .prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt) :: DlIjArgTy ℓ Pt :: Γ) .bool)
    (tup4 : (MT(DlIjTup4Ty ℓ Pt)).denote) (resInner : Option (MT(DlIjTup4Ty ℓ Pt)).denote)
    (yr3 : (MT((.prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt)))).denote × RStD)
    (esPcR0 : (MT(DlIjArgTy ℓ Pt)).denote × RStD) (ρ_rest : Env (MCtx Γ)) :
    let Γ4 : List (Ty (FsSig ℓ Pt)) := DlIjTup4Ty ℓ Pt :: .opt (DlIjTup4Ty ℓ Pt) ::
      .prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt) :: DlIjArgTy ℓ Pt :: Γ
    let eInj : Expr (FO(B0)) Γ4 (DlIjRetTy ℓ Pt) :=
      .pair (.some (.inl .unit)) (esSetG (esSetH (.fst .v3) (.snd .v2))
        (.ite vgE (cGsSetWin (esG (.fst .v3)) (.bool true)) (esG (.fst .v3))))
    let ρm := Env.cons tup4 (.cons resInner (.cons yr3.1 (.cons esPcR0.1 ρ_rest)))
    (exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr Bnd vgE) ρm →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr Bnd eInj) ρm) ∧
    (GsInv q qep' (used + 1) esPcR0.1.1.1 →
      MbHsInv q qep' (used + 1) (used + 1) (used + 1) yr3.1.2 →
      GsInv q qep' (used + 1) ((compilePureAuxExpr Bnd eInj).eval ρm).2.1 ∧
      MbHsInv q qep' (used + 1) (used + 1) (used + 1)
        ((compilePureAuxExpr Bnd eInj).eval ρm).2.2.1 ∧
      ((compilePureAuxExpr Bnd eInj).eval ρm).1 = some (.inl ())) := by
  intro Γ4 eInj ρm; refine ⟨fun hVg => ?_, fun hs0 hh0 => ?_⟩
  · dsimp only [eInj, esSetG, esSetH, esMk, esG, esH, esAbort, cGsSetWin, cGsSt,
      CryptoGames.SM.Engine.cGsB, cGsEpoch, CryptoGames.SM.Engine.cGsIdx, cGsTL, cGsTrans,
      CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp, cGsMaxAcc,
      CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs,
      Expr.v0, Expr.v2, Expr.v3]
    simp only [fits_cpa_letE, fits_cpa_pair, fits_cpa_some, fits_cpa_inl, fits_cpa_unit,
      fits_cpa_ite, fits_cpa_cGsMk, fits_cpa_bool, fits_cpa_fst, fits_cpa_snd, fits_cpa_var,
      and_self, and_true, true_and, ite_self]; exact hVg
  · have hEq : ∃ win' : Bool, (compilePureAuxExpr Bnd eInj).eval ρm =
        (some (.inl ()), ((esPcR0.1.1.1.1, esPcR0.1.1.1.2.1, win', esPcR0.1.1.1.2.2.2),
          yr3.1.2, esPcR0.1.1.2.2)) := by
      dsimp only [Γ4, eInj, ρm, esSetG, esSetH, esMk, esG, esH, esAbort, cGsSetWin, cGsSt,
        CryptoGames.SM.Engine.cGsB, cGsEpoch, CryptoGames.SM.Engine.cGsIdx, cGsTL, cGsTrans,
        CryptoGames.SM.Engine.cGsChall, CryptoGames.SM.Engine.cGsComp, cGsMaxAcc,
        CryptoGames.SM.Engine.cGsLeaks, CryptoGames.SM.Engine.cGsCorrs]
      simp only [eval_cpa_letE, eval_cpa_pair, eval_cpa_some, eval_cpa_inl, eval_cpa_unit,
        eval_cpa_ite, eval_cpa_cGsMk, eval_cpa_bool, eval_cpa_fst, eval_cpa_snd,
        eval_cpa_v0, eval_cpa_v2, eval_cpa_v3]
      split_ifs <;> [exact ⟨true, rfl⟩; exact ⟨esPcR0.1.1.1.2.2.1, rfl⟩]
    obtain ⟨_, hwEq⟩ := hEq; rw [hwEq]
    exact ⟨⟨hs0.vp_ok, hs0.ep_le, hs0.idx_le, hs0.tL_le, hs0.trans_len, hs0.trans_ok,
      hs0.chall_len, hs0.maxAcc_le, hs0.leaks_len, hs0.corrs_len⟩, hh0, rfl⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem noOpExpr_inject_nontrivial {O : ReductionDsl.Ops (FsSig ℓ Pt)} (tL : Option ℕ)
    {vpT hsT a b c d : Ty (FsSig ℓ Pt)} {Γ : List (Ty (FsSig ℓ Pt))} :
    let ctx4 : List (Ty (FsSig ℓ Pt)) :=
      .prod vpT (.prod .nat a) :: b :: .prod c hsT :: .prod (esTy vpT hsT) d :: Γ
    noOpExpr (O := O) (Γ := ctx4)
      (.pair (.some (.inl .unit : Expr O ctx4 (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))))
        (esSetG (esSetH (.fst .v3) (.snd .v2))
          (.ite (validGuessE (2 + 1) (optNatLit tL) (.fst (.snd .v0)))
            (cGsSetWin (esG (.fst .v3)) (.bool true)) (esG (.fst .v3))))) = true := by
  cases tL <;> rfl

private theorem injectEC_afterVR_ok {used : ℕ} (ctx : DCtx)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) :
    let injCtx4 : List (Ty (FsSig ℓ Pt)) :=
      DlIjTup4Ty ℓ Pt :: .opt (DlIjTup4Ty ℓ Pt) ::
        .prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt) :: DlIjArgTy ℓ Pt :: Γ
    let env4 := liftEnv1 (a := MT(DlIjTup4Ty ℓ Pt)) (liftEnv1 (a := MT((.opt (DlIjTup4Ty ℓ Pt))))
      (liftEnvFst (a := MT((.prod (.opt (.opt (DlIjTup4Ty ℓ Pt))) (FsHsRaw ℓ Pt)))) (rStTy := RSt)
        (liftEnvFst (a := MT(DlIjArgTy ℓ Pt)) (rStTy := RSt) envMap)))
    let hk := hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la
    SSOK Bnd MSamp RQImpl (Γ := injCtx4) env4 (exprWk1 (exprWk1 (.snd (.var .zero))))
      (InjectVRPre w n q qep' used)
      (.ite (.lt (.nat (qep' + 1)) (.fst (.snd .v0)))
        (.ret (.pair (.some (.inl .unit)) (esSetH (.fst .v3) (.snd .v2))))
        (.ite (cTrivialE (q + 1) 3 (esG (.fst .v3))
            (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
          (.bind (commitEC hk (q + 1) (esSetH (.fst .v3) (.snd .v2)) (esG (.fst .v3))
              (.fst (.snd .v3)) (pGet (cGsSt (esG (.fst .v3))) (.fst (.snd .v3))) (.fst .v0)
              (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
            (.caseOpt (.fst .v0) (.ret (.pair .none (.snd .v0)))
              (.ret (.pair (.some (.inr (.pair (.fst (.snd .v2))
                  (.pair (.fst (.snd (.snd .v2))) (.some (.snd (.snd (.snd .v2))))))))
                (esSetG (.snd .v1) .v0)))))
          (.ret (.pair (.some (.inl .unit)) (esSetG (esSetH (.fst .v3) (.snd .v2))
            (.ite (validGuessE (2 + 1) (optNatLit tL) (.fst (.snd .v0)))
              (cGsSetWin (esG (.fst .v3)) (.bool true)) (esG (.fst .v3))))))))
      (fun _ => DlIjPost w n q qep' used) 0 := by
  intro injCtx4 env4 hk
  let henv4 : ∀ ⦃u⦄ (v : Var (MCtx injCtx4) u), isWireOnly (env4 v) = true :=
    isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst henv)))
  refine sIte (Bc := 0) (Bd := 0) henv4 rfl
    (fun _ _ _ => ⟨fits_mono (by omega) ctx.hb.wf.fitQep2, trivial⟩)
    (sRet henv4 wk2 rfl
      (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩)
      (fun ρ4 hp4 => by
        dsimp only [envMapOfHenv, env4]; unroll_env; cpa_eval
        exact ⟨hp4.1.1, hp4.1.2.1, hp4.1.2.2.1, fun _ _ _ h => nomatch h⟩)) ?_
  refine sIte (Bc := 0) (Bd := 0) henv4 rfl
    (fun ρ4 hp4 _ => exprFitsW_cTrivialE_fs (B0 := B0) (used := used + 1) ctx.hb (esG (.fst .v3))
      (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
      rfl rfl (evalEnvMap (envMapOfHenv henv4) ρ4)
      (by dsimp only [envMapOfHenv, env4, esG]; unroll_env; cpa_eval; exact hp4.1.1)) ?_ ?_
  · have hCommit := commitEC_ok (gMain := gMain) (par := par)
      (P := fun ρ4 => InjectVRPre w n q qep' used ρ4 ∧
        (compilePureAuxExpr Bnd (.lt (.nat (qep' + 1)) (.fst (.snd .v0)) :
          Expr _ injCtx4 .bool)).eval (evalEnvMap (envMapOfHenv henv4) ρ4) = false)
      ctx henv4 wk2 (esSetH (.fst .v3) (.snd .v2)) (esG (.fst .v3)) (.fst (.snd .v3))
      (pGet (cGsSt (esG (.fst .v3))) (.fst (.snd .v3))) (.fst .v0)
      (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
      (by wire_ok) (by wire_ok) (by wire_ok) (by wire_ok) (by wire_ok) (by wire_ok)
      (fun ρ4 hp4 => by
        dsimp only [envMapOfHenv, env4, esG, otherE]; unroll_env; cpa_eval
        have hltF : decide (qep' + 1 < (envHd ρ4).2.1) = false := by
          have h2 := hp4.2; dsimp only [envMapOfHenv, env4] at h2
          unroll_env_at h2; cpa_eval_at h2; exact h2
        exact ⟨hp4.1.1, hp4.1.2.1, hp4.1.1, hp4.1.2.2.2.1,
          Nat.le_succ_of_le (Nat.not_lt.mp (of_decide_eq_false hltF)), hp4.1.2.2.2.2.2.1⟩)
    apply SubstSrcOK.of_pre_le _ (fun _ hp4 => hp4.1) le_rfl
    refine sBind (Bk := 0) hCommit ?_; have henv5 := henv_after hCommit henv4
    refine sCaseOpt (Bn := 0) (Bs := 0) henv5 rfl (fun _ _ _ => trivial)
      (sRet henv5 wk0 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ5 hp5 => by
        have hrEq : (envHd ρ5).2 = (e3 ρ5).2 := by have h := hp5.1.2.2.2.1; rw [eval_wk2_var0_snd_eq] at h; exact h
        unroll_env; cpa_eval
        exact ⟨hp5.1.2.1, hp5.1.2.2.1, hrEq ▸ hp5.1.1.1.2.2.1, fun _ _ _ h => nomatch h⟩))
      (sRet (isWireOnly_liftEnv1 henv5) wk1 rfl
        (fun _ _ _ => ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
          ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩)
        (fun ρ6 hp6 => by
          obtain ⟨⟨⟨hpIj4, _⟩, _, hhAcc, hrEq0, hsAccPost⟩, hSomeEq0⟩ := hp6
          rw [evalEnvMap_liftEnvFst_eq, eval_cpa_fst, eval_cpa_v0] at hSomeEq0
          rw [eval_wk2_var0_snd_eq] at hrEq0
          dsimp only [envMapOfHenv, henv5, env4]; unroll_env; cpa_eval
          refine ⟨hsAccPost (envHd ρ6) hSomeEq0, hhAcc, hrEq0 ▸ hpIj4.2.2.1,
            fun t'' i'' mOut hRet => ?_⟩
          have h1 := Prod.mk.inj (Sum.inr.inj (Option.some.inj hRet))
          have h2 := Prod.mk.inj h1.2
          exact ⟨h1.1 ▸ hpIj4.2.2.2.2.1, h2.1 ▸ hpIj4.2.2.2.2.2.1,
            fun m hm => Option.some.inj (h2.2.trans hm) ▸ hpIj4.2.2.2.2.2.2⟩))
  · exact sRet (M := Bnd) henv4 wk2 (noOpExpr_inject_nontrivial (O := FO(B0)) tL)
      (fun ρ4 _ _ => by
        have hFit := exprFitsW_validGuessE_tL (idOf := idOf) (qR := qR) (B0 := B0) (Γ := injCtx4)
          ctx.hb (.fst (.snd .v0) : Expr (FO(B0)) injCtx4 .nat) rfl (evalEnvMap (envMapOfHenv henv4) ρ4)
        dsimp only [envMapOfHenv, env4] at hFit ⊢; unroll_env_at hFit; unroll_env
        exact (inject_nontrivial_fits_and_eval (q := q) (qep' := qep') (qR := qR) (used := used)
          (validGuessE (2 + 1) (optNatLit tL) (.fst (.snd .v0))) (envHd ρ4) (e1 ρ4) (e2 ρ4) (e3 ρ4)
          (evalEnvMap envMap (t4 ρ4))).1 hFit)
      (fun ρ4 hp4 => by
        dsimp only [envMapOfHenv, env4]; unroll_env
        obtain ⟨hgP, hhP, hInl⟩ := (inject_nontrivial_fits_and_eval (w := w) (q := q) (qep' := qep')
          (qR := qR) (used := used) (validGuessE (2 + 1) (optNatLit tL) (.fst (.snd .v0)))
          (envHd ρ4) (e1 ρ4) (e2 ρ4) (e3 ρ4) (evalEnvMap envMap (t4 ρ4))).2 hp4.1.1.1 hp4.1.1.2.1
        exact ⟨hgP, hhP, hp4.1.1.2.2.1, fun _ _ _ ho => by rw [hInl] at ho; cases ho⟩)

private theorem injectEC_ok {used : ℕ} (ctx : DCtx) (hused : used < q)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u} {rExpr : Expr AFO Δ RSt} {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) (hr : isWireOnly rExpr = true)
    (esE : Expr (FO(B0)) Γ (esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)))
    (argE : Expr (FO(B0)) Γ (.prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct))))
    (hesW : isWireOnly esE = true) (hargW : isWireOnly argE = true)
    (hPre : DlIjPre w n q qep' qR B0 used envMap rExpr P esE argE) :
    SSOK Bnd MSamp RQImpl envMap rExpr P
      (injectEC (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la)
        (q + 1) 3 qep' (bucketAuthCfgEC 1 tL) esE argE)
      (fun _ => DlIjPost w n q qep' used) (injectBudget n q used Bbv ctx.qb qB) := by
  let bTr := used * (ctx.qb.qPtEq + 370000000)
  let bVR := startRecvBudget q Bbv ctx.qb + fsRecvBudget n used ctx.qb qB
  have hStep0 := dlIj_step0_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (qep' := qep') (qR := qR) (B0 := B0) (sIdxTarget := sIdxTarget)
    (stage := stage) (la := la) henv hr esE argE hesW hargW hPre
  dsimp only [injectEC, bucketAuthCfgEC]
  refine sBind (Bk := bTr + max 0 bVR) hStep0 ?_ (by dsimp only [injectBudget, bTr, bVR]; omega)
  have henv1 := henv_after hStep0 henv
  let P1 : EnvOfHenv henv1 → Prop := fun ρ1 => DlIjStep0Post w n q qep' used (envHd ρ1)
  let injCtx1 : List (Ty (FsSig ℓ Pt)) := DlIjArgTy ℓ Pt :: Γ
  let env1 := envMapOfHenv henv1
  apply SubstSrcOK.of_pre_le P1 (fun _ hp1 => hp1.2) le_rfl
  refine SubstSrcOK.ite_src (M := Bnd) (Γ := injCtx1) (Bb := bTr) (Bc := 0)
    (Bd := bVR) henv1 (P₀ := fun ρ₀ => ∃ ρ1, P1 ρ1 ∧ ρ₀ = evalEnvMap env1 ρ1)
    (Qb₀ := fun _ _ => True) (Qb := fun _ _ => True)
    (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => by
      have hIsSome := (liftReE_caseOpt (dlIj_cInTransit_ok (envMap := envMap) ctx sampM queryM)
        (Qa := fun _ _ => True) (Q := fun _ _ => True) (fun _ _ _ _ => trivial)
        (liftReE_bool_triv false 0) (liftReE_bool_triv true 0)).conseq
        (Q' := fun _ _ => True) (B' := bTr) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero bTr).le
      have hNotSafe := NOpT(injCtx1, env1, P1) sampM queryM
        (.not (CryptoGames.SM.Engine.cSafeInjE 3 (esG (.fst .v0)))) rfl
        (fun ρ1 hp1 _ => ⟨trivial, exprFitsW_healedByE trivial (exprFitsW_minN trivial trivial)
          fun x hx => by
            rw [env_cons_eta ρ1] at hx
            exact ⟨ctx.hb.wf.fit3, fits_mono (Nat.add_le_add_right (hp1.1.tL_le x hx) 3) ctx.hb.wf.fitQep2⟩⟩)
      have hOr3 := liftReE_ite_triv hIsSome (liftReE_bool_triv true 0) hNotSafe (Nat.add_zero bTr).le
      have hWin := NOpW(injCtx1, env1, P1, fun _ => True) sampM queryM
        (cGsWin (esG (.fst .v0))) rfl fun _ _ => trivial
      have hOr2 := liftReE_ite_triv hWin (liftReE_bool_triv true bTr) hOr3 (Nat.zero_add bTr).le
      have hAb := NOpW(injCtx1, env1, P1, fun _ => True) sampM queryM
        (esAbort (.fst .v0)) rfl fun _ _ => trivial
      exact liftReE_ite_triv hAb (liftReE_bool_triv true bTr) hOr2 (Nat.zero_add bTr).le)
    (fun ρ1 hp1 => ⟨ρ1, hp1, rfl⟩) (fun _ _ _ _ => trivial)
    (sRet henv1 wk0 rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ1 hp1 => by
      rw [env_cons_eta ρ1]
      exact ⟨hp1.1.1.mono (Nat.le_succ _),
        hp1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _),
        hp1.1.2.2.2.2.2.mono le_rfl (by omega) le_rfl, fun _ _ _ h => nomatch h⟩)) ?_
  have hVR := vRecvC_ok (gMain := gMain) (par := par) (P := P1) ctx hused henv1 wk0
    (esH (.fst .v0)) (esG (.fst .v0)) (.fst (.snd .v0))
    (pGet (cGsSt (esG (.fst .v0))) (.fst (.snd .v0))) (.snd (.snd .v0)) .none
    rfl rfl rfl (by wire_ok) rfl rfl
    (fun ρ1 hp1 => by
      obtain ⟨hg0, hh0, heEnc, _, heSat, hr0⟩ := hp1; rw [env_cons_eta ρ1]
      exact ⟨hh0, gsInv_vp_pGet hg0 _, hg0.tL_le, heEnc, heSat, (fun _ h => nomatch h), hr0⟩)
  apply SubstSrcOK.of_pre_le _ (fun _ hp1 => hp1.1) (Nat.add_zero bVR).le
  refine sBind (Bk := 0) hVR ?_; have henv2 := henv_after hVR henv1
  refine sCaseOpt (Bn := 0) (Bs := 0) henv2 rfl (fun _ _ _ => trivial)
    (sRet henv2 wk0 rfl (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩) (fun ρ2 hp2 => by
      rw [env_eta2 ρ2]
      exact ⟨hp2.1.1.1.mono (Nat.le_succ _), hp2.1.2.1, hp2.1.2.2.1, fun _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv2; intro henv3
  refine sCaseOpt (Bn := 0) (Bs := 0) henv3 rfl (fun _ _ _ => trivial)
    (sRet henv3 wk1 rfl (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩)
      (fun ρ3 hp3 => by
        rw [env_eta3 ρ3]
        exact ⟨hp3.1.1.1.1.mono (Nat.le_succ _), hp3.1.1.2.1, hp3.1.1.2.2.1,
          fun _ _ _ h => nomatch h⟩)) ?_
  apply intro_henv1 henv3; intro henv4
  apply SubstSrcOK.of_pre_le (InjectVRPre w n q qep' used) (fun ρ4 hp4 => by
      obtain ⟨⟨⟨hp1, hh', hr', hVRPost⟩, hSome1⟩, hSome2⟩ := hp4
      dsimp only [envMapOfHenv] at hSome1 hSome2
      unroll_env_at hSome1; unroll_env_at hSome2; cpa_eval_at hSome1; cpa_eval_at hSome2
      obtain ⟨hst', ht', hi', hm'⟩ := hVRPost (envHd ρ4).1 (envHd ρ4).2.1 (envHd ρ4).2.2.1
        (envHd ρ4).2.2.2 (hSome1.trans (congrArg some hSome2))
      exact ⟨hp1.1.mono (Nat.le_succ _), hh', hr', hst', ht', hi', hm'⟩) le_rfl
  exact injectEC_afterVR_ok (gMain := gMain) (par := par) ctx henv

end WithCtx
end MonadicB

/-! ## §3. `SrcROutOK`, `fsCertAns` Bounds, & **`redFSAuth_hDlIj_of_router`** -/

section DlIjClosure

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "RSt" => routerStTy ℓ Pt
local notation "RStD" => Ty.denote (routerStTy ℓ Pt)
local notation "RStI(" u ")" => RouterStInv (fsAuthCapK ℓ) u (maxWNat w)
local notation "MT(" t ")" => mapTy (fSortCKA ℓ Pt) t

omit [SampleableType Pt] in
private theorem srcROutOK_dl_of_msgOutOK
    (p : Party) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (rr? : Option (Unit ⊕ (ℕ × ℕ × Option (MsgT ℓ Pt))))
    (hrr : ∀ t' i' mOut, rr? = some (.inr (t', (i', mOut))) →
      t' < 2 ^ 192 ∧ i' < 2 ^ 192 ∧ (∀ m, mOut = some m → MsgOutOK ℓ n Pt m)) :
    Src26 ℓ n q Pt (.inl (.inl (.inr (p, c)))) (.inl (.inl (.inr rr?))) := by
  intro rr hEq; subst hEq
  rcases rr with ⟨⟩ | ⟨t', i', mOut⟩
  · change (BitCodec.encode (some (RecvResult.rejected :
      RecvResult (LibsignalMsgPublicPart × Plain ℓ)))).length ≤ _
    rw [encode_option_some_length]; change 1 + 1 ≤ _; omega
  · obtain ⟨ht, hi, hmOut⟩ := hrr t' i' mOut rfl
    have htL := encode_nat_length_le_of_lt_pow ht; have hiL := encode_nat_length_le_of_lt_pow hi
    cases mOut with
    | none =>
      change (BitCodec.encode (some (RecvResult.accepted t' i'
        (none : Option (LibsignalMsgPublicPart × Plain ℓ))))).length ≤ _
      rw [encode_option_some_length]
      have hAcc : (BitCodec.encode (RecvResult.accepted t' i'
          (none : Option (LibsignalMsgPublicPart × Plain ℓ)))).length =
          1 + (BitCodec.encode t').length + (BitCodec.encode i').length + 1 := by
        change (true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ [false]))).length = _
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
      rw [hAcc]; omega
    | some m =>
      have hm := hmOut m rfl; unfold MsgOutOK at hm
      change (BitCodec.encode (some (RecvResult.accepted t' i'
        (some (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2))))).length ≤ _
      rw [encode_option_some_length]
      have hAcc : (BitCodec.encode (RecvResult.accepted t' i'
          (some (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)))).length =
          1 + (BitCodec.encode t').length + (BitCodec.encode i').length +
            (1 + (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length) := by
        change (true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++
          (true :: BitCodec.encode (lpubOfV m.1, m.2))))).length = _
        simp only [List.length_cons, List.length_append]; omega
      rw [hAcc]; omega

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem msgOutOK_of_fsRrDec_len {idx : ℕ} {msg : MsgT ℓ Pt}
    (hlen : (BitCodec.encode (some (fsRrDec (msgT := .prod lpubT PlainT)
      (fun (pv, m) => (lpubOfV (ℓ := ℓ) (Pt := Pt) pv, m)) (.inr (idx, some msg))))).length ≤
      2 * n + 48 * ℓ + 2 ^ 25) : MsgOutOK ℓ n Pt msg := by
  rw [encode_option_some_length] at hlen
  have hAcc : (BitCodec.encode (fsRrDec (msgT := .prod lpubT PlainT)
      (fun (pv, m) => (lpubOfV (ℓ := ℓ) (Pt := Pt) pv, m)) (.inr (idx, some msg)))).length =
      1 + (BitCodec.encode idx).length +
        (1 + (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) msg.1, msg.2)).length) := by
    change (true :: (BitCodec.encode idx ++
      BitCodec.encode (some (lpubOfV (ℓ := ℓ) (Pt := Pt) msg.1, msg.2)))).length = _
    rw [List.length_cons, List.length_append, encode_option_some_length]; omega
  rw [hAcc] at hlen; unfold MsgOutOK; omega

/-- Extracts `idx ≤ fsCapNat` and `MsgOutOK ℓ n Pt msg` from `fsCertAns` on `.dl`. -/
theorem fsCertAns_dl_bounds (x2 : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote)
    {idx : ℕ} {mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)}
    (hy : fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
      (.inr (.inr .dl)) x2 (some (.inr (idx, mo)))) :
    idx ≤ fsCapNat ∧ ∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg :=
  ⟨(fsCertAns_sat_ofCapAndNat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) .dl x2 _ hy).1,
   fun _ hmsg => by subst hmsg; exact msgOutOK_of_fsRrDec_len hy.1⟩

/-- Extracts `idx ≤ fsCapNat` and `MsgOutOK ℓ n Pt msg` from `fsCertAns` on `.ij`. -/
theorem fsCertAns_ij_bounds (x2 : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote)
    {idx : ℕ} {mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)}
    (hy : fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
      (.inr (.inr .ij)) x2 (some (.inr (idx, mo)))) :
    idx ≤ fsCapNat ∧ ∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg :=
  ⟨(fsCertAns_sat_ofCapAndNat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) .ij x2 _ hy).1,
   fun _ hmsg => by subst hmsg; exact msgOutOK_of_fsRrDec_len hy.1⟩

end DlIjClosure

/-- Polymorphic **`.dl` + `.ij`** (`hDlIj`) combiner matching `redFSAuth4ArmCert_of_arms`'s `hDlIj`. -/
theorem redFSAuth_hDlIj_of_router {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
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
    (hQPre_cs : ∀ u < 2 * q, ∀ x : ℕ × Unit, x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → QPre .cs u x)
    (hQPre_dl : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .dl).denote,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → Fits w x.2.1.1 →
      (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n →
      LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .dl x.2 → QPre .dl u x)
    (hQPre_ij : ∀ u < 2 * q, ∀ x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .ij).denote,
      x.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 → Fits w x.2.1.1 →
      (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n →
      LocalRouterIn (fsAuthCapK ℓ) (fsAuthCapIn ℓ n) (maxWNat w) .ij x.2 → QPre .ij u x)
    (hQPost_dl : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .dl).denote) y1,
      (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n → QPost .dl u x y1 →
      ∀ idx mo, y1 = some (.inr (idx, mo)) →
        idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
        (∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg))
    (hQPost_ij : ∀ u < 2 * q, ∀ (x : ℕ × ((fsaeadHeaderIface ℓ Pt).dom .ij).denote) y1,
      (BitCodec.encode x.2.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n → QPost .ij u x y1 →
      ∀ idx mo, y1 = some (.inr (idx, mo)) →
        idx ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
        (∀ msg, mo = some msg → MsgOutOK ℓ n Pt msg))
    {xS : ℕ} (hxS : redFSAuthDlIjRecvBOfCap (2 ^ 22) ℓ w n q qB ≤ xS) :
    ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
      ((∃ p c, tq = .inl (.inl (.inr (p, c)))) ∨ (∃ p c, tq = .inl (.inr (p, c)))) →
      FsAuthHandleGoal ℓ n q hWin hLawfulPt C K idA idB Dh encPt encT decT lam
        stage la j qep' tL t k xS tq := by
  intro k hk tq hQin hArm
  let hw0 := pos_of_ramWordWindow hWin
  let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
  let Wd := FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam
  let B0 := (q + 1) * (maxForwardJumps + 1); let sIdx := (q + 1) * (t - healEpoch tL) + j
  let qR := min (2 * q) (q + 2); let idOf := idsOf idA idB
  let gMain := decide (j = 0); let par := decide (Party.senderOf t == .A)
  let M := fsBnd (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) qep' qR B0
  let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
    redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
  let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
  let used := q - (k + 1)
  have hused : used < q := by omega
  have huEq : q - k = used + 1 := by omega
  have hb := fsAuthStepBudget_of_fig8 hWin hℓ hW hqep' htL
  let qb := primQueryBnd_fsQC (ℓ := ℓ) (w := w) (n := n) (q := q)
    hWin hLawfulPt hPt C K Dh encPt encT decT lam
  have hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6 :=
    le_of_eq (sessDynKit_ws_eq_6 hWin.1 hWin.2
      (fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam)
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q)
      (UniformSamplerTag.base AtomicBaseUnif.bv256) ())
  let ctx : DlIjCtx n q qep' qR B0 sIdx 6 stage la tL idOf hw0 Ans Wd RInv QPre QPost qB :=
    ⟨hb, rfl, hPt, qb, hBv, hc, hRInv_of, hRInv_to, hQPre_cs, hQPre_dl, hQPre_ij, hQPost_dl, hQPost_ij⟩
  have hUsedFind : used * (qb.qPtEq + 370000000) ≤ q * (qb.qPtEq + 370000000) :=
    Nat.mul_le_mul_right _ (by omega)
  have hFsRecvLe : fsRecvBudget n used qb qB ≤
      max (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (((2 * n + 36 * ℓ + 2 ^ 22) / 9) / 32)) +
          1377 * ((((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 8) / w) +
          1746 * (((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 8) +
          25001 * (2 * qb.qHmac1 + 20000) + qb.qDerive + max 160000 qb.qPtEnc +
          qb.qMacBase + qb.qAesDecBase + 650000)
        (4 * (q * (qb.qPtEq + 370000000)) + qB .cs + max (qB .ij) (qB .dl)) := by
    dsimp only [fsRecvBudget, qb, primQueryBnd_fsQC]
    exact max_le (le_max_left _ _)
      (le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hUsedFind) _) _)
        (le_max_right _ _))
  have hBaseLe : used * (qb.qPtEq + 370000000) + (startRecvBudget q 6 qb + fsRecvBudget n used qb qB) ≤
      (q * (qb.qPtEq + 370000000) + startRecvBudget q 6 qb) +
        max (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (((2 * n + 36 * ℓ + 2 ^ 22) / 9) / 32)) +
            1377 * ((((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 8) / w) +
            1746 * (((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 8) +
            25001 * (2 * qb.qHmac1 + 20000) + qb.qDerive + max 160000 qb.qPtEnc +
            qb.qMacBase + qb.qAesDecBase + 650000)
          (4 * (q * (qb.qPtEq + 370000000)) + qB .cs + max (qB .ij) (qB .dl)) := by
    rw [← Nat.add_assoc]; exact Nat.add_le_add (Nat.add_le_add_right hUsedFind _) hFsRecvLe
  have hxS_dl : deliverBudget n q used 6 qb qB ≤ xS := by
    dsimp only [deliverBudget, startRecvBudget, redFSAuthDlIjRecvBOfCap, qb, primQueryBnd_fsQC]
      at hBaseLe hxS ⊢
    exact (Nat.add_le_add hBaseLe (le_max_left _ _)).trans hxS
  have hxS_ij : injectBudget n q used 6 qb qB + qb.qPtEq ≤ xS := by
    dsimp only [injectBudget, startRecvBudget, redFSAuthDlIjRecvBOfCap, qb, primQueryBnd_fsQC]
      at hBaseLe hxS ⊢
    exact (Nat.add_le_add hBaseLe (le_max_right _ _)).trans hxS
  have hReachToGsMb : ∀ (st : (FsAuthStTy ℓ Pt).denote) (r0 : (routerStTy ℓ Pt).denote),
      FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
        ((st, (idOf .A, idOf .B)), r0) →
      GsInv q qep' used st.1.1 ∧ MbHsInv q qep' used used used st.1.2.1 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) r0 :=
    fun _ _ hR => let ⟨_, hu0, hr0⟩ := hR.router_inv
      ⟨⟨hR.vp_ok, hR.ep_le, hR.idx_le, hR.tL_le, hR.trans_len, hR.trans_ok,
          hR.chall_len, hR.maxAcc_le, hR.leaks_len, hR.corrs_len⟩,
       ⟨hR.cache_ok, hR.tbl_len, hR.sess_len, hR.book_ok⟩, hr0.mono le_rfl hu0 le_rfl⟩
  have hGsMbToReach : ∀ (st' : (FsAuthStTy ℓ Pt).denote) (r' : (routerStTy ℓ Pt).denote),
      ValFitsW w (aEnc ℓ Pt) (FsAuthStTy ℓ Pt) st' → ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r' →
      GsInv q qep' (used + 1) st'.1.1 → MbHsInv q qep' (used + 1) (used + 1) (used + 1) st'.1.2.1 →
      RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) r' →
      FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
        ((st', (idOf .A, idOf .B)), r') :=
    fun _ _ hfs hfr hg hh hr' =>
      { valFits_s := hfs, valFits_r := hfr, aux_eq := rfl, router_inv := ⟨2 * (used + 1), by omega, hr'⟩,
        vp_ok := fun vp hvp => huEq ▸ hg.vp_ok vp hvp, ep_le := hg.ep_le,
        idx_le := huEq ▸ hg.idx_le, tL_le := hg.tL_le, trans_len := huEq ▸ hg.trans_len,
        trans_ok := fun rec hrec => let ⟨a, b, c, d⟩ := hg.trans_ok rec hrec; ⟨a, huEq ▸ b, c, d⟩,
        chall_len := huEq ▸ hg.chall_len, maxAcc_le := hg.maxAcc_le,
        leaks_len := huEq ▸ hg.leaks_len, corrs_len := huEq ▸ hg.corrs_len,
        cache_ok := hh.cache_ok, tbl_len := fun e => huEq ▸ hh.tbl_len e,
        sess_len := fun e => huEq ▸ hh.sess_len e, book_ok := fun s bk hbk => huEq ▸ hh.book_ok s bk hbk }
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hOutBounds : ∀ {t' i' : ℕ}, t' ≤ used + 1 → i' ≤ idxCap q → t' < 2 ^ 192 ∧ i' < 2 ^ 192 :=
    fun ht' hi' => ⟨lt_of_lt_of_le (fits_mono (by omega) hb.wf.fitL1) hPow192,
      lt_of_lt_of_le (fits_mono (hi'.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
        hb.wf.fitMaxAcc) hPow192⟩
  let esT0 : Ty (FsSig ℓ Pt) := esTy (FsVpRaw ℓ Pt) (FsHsRaw ℓ Pt)
  let q0T0 : Ty (FsSig ℓ Pt) := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let q1T0 : Ty (FsSig ℓ Pt) := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let q2T0 : Ty (FsSig ℓ Pt) := .prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct))
  let q3T0 : Ty (FsSig ℓ Pt) := .prod .bool (.prod (.prod .nat (.opt (.base .t))) (.base .ct))
  let q4T0 : Ty (FsSig ℓ Pt) := .bool
  let qSumT0 : Ty (FsSig ℓ Pt) := .sum (.sum (.sum (.sum q0T0 q1T0) q2T0) q3T0) q4T0
  let r0T0 : Ty (FsSig ℓ Pt) := .opt (.prod (.prod .nat (.opt (.base .t))) (.base .ct))
  let r1T0 : Ty (FsSig ℓ Pt) := .prod (.prod .nat (.opt (.base .t))) (.base .ct)
  let r2T0 : Ty (FsSig ℓ Pt) := .opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))
  let r3T0 : Ty (FsSig ℓ Pt) := .opt (.sum .unit (.prod .nat (.prod .nat (.opt (.base .msg)))))
  let r4T0 : Ty (FsSig ℓ Pt) := .opt (@CryptoGames.CKA.ckaPsTy (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
    (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
    (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
  let rSumT0 : Ty (FsSig ℓ Pt) := .sum (.sum (.sum (.sum r0T0 (.opt r1T0)) r2T0) r3T0) r4T0
  let adσ0 := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ
  let henvBase := isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) (.prod esT0 (.prod (.opt .nat) qSumT0)))
    (rStTy := routerStTy ℓ Pt)
    (isWireOnly_envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := FsAuthStTy ℓ Pt)
      (b := fig8SrcQT ℓ Pt) (d := .prod IdKey IdKey) (x := adσ0)
      (y := (fig8SmCodec ℓ Pt).Q) (rStTy := routerStTy ℓ Pt))
  let QrawOf (tq0) (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (FsAuthStTy ℓ Pt)) (routerStTy ℓ Pt)).denote) : Prop :=
    GsInv q qep' (used + 1) v.1.2.1.1 ∧ MbHsInv q qep' (used + 1) (used + 1) (used + 1) v.1.2.1.2.1 ∧
    RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) v.2 ∧ Src26 ℓ n q Pt tq0 v.1.1
  rcases hArm with ⟨p, c, rfl⟩ | ⟨p, c, rfl⟩
  · have hqH := fig8QinOf_hQin _ hQin
    have hcLen : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n := by
      have hlen := hqH.2
      rw [encode_sum_inl, List.length_cons, encode_sum_inl, List.length_cons,
        encode_sum_inr, List.length_cons, encode_prod_length] at hlen; dsimp only at hlen; omega
    obtain ⟨hserEnc, hserBytes, hlctSat⟩ :=
      fig8Ct_in_unpack hb.wf.fitCapIn c hqH.1.2.1.1 hqH.1.2.2.1 hcLen
    refine mkHandle5Arm_dl_substOK (adσ := adσ0) (bQ := (fig8SmCodec ℓ Pt).Q)
      (esT := esT0) (q0T := q0T0) (q1T := q1T0) (q2T := q2T0) (q3T := q3T0) (q4T := q4T0)
      (r0T := r0T0) (r1T := r1T0) (r2T := r2T0) (r3T := r3T0) (r4T := r4T0)
      M (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0) qImpl _ _ _ _
      (idOf .A, idOf .B) (partyToBool p, fig8CtV (ℓ := ℓ) (Pt := Pt) c)
      (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1))
      (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k)
      (Src26 ℓ n q Pt (.inl (.inl (.inr (p, c))))) xS ?_
    have henvArm := isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) q2T0)
      (isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.sum (.sum q0T0 q1T0) q2T0))
        (isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.sum (.sum (.sum q0T0 q1T0) q2T0) q3T0))
          henvBase))
    have hDlStep := deliverEC_ok (gMain := gMain) (par := par)
      (Γ := [q2T0, .sum (.sum q0T0 q1T0) q2T0, .sum (.sum (.sum q0T0 q1T0) q2T0) q3T0,
        .prod esT0 (.prod (.opt .nat) qSumT0), .prod esT0 (.opt .nat), qSumT0])
      (P := fun (ρ4 : EnvOfHenv henvArm) =>
        GsInv q qep' used (e3 ρ4).1.1.1 ∧ MbHsInv q qep' used used used (e3 ρ4).1.1.2.1 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) (e3 ρ4).2 ∧
        envHd ρ4 = (partyToBool p, fig8CtV (ℓ := ℓ) (Pt := Pt) c))
      ctx hused henvArm wk3 (.fst .v3) .v0 rfl rfl
      (fun ρ4 hp4 => by
        obtain ⟨hg0, hh0, hr0, hxEq⟩ := hp4
        dsimp only [henvArm, henvBase]; unroll_env; simp only [eval_cpa_fst, eval_cpa_v0, eval_cpa_v3, hxEq]
        exact ⟨hg0, hh0, hserEnc, hserBytes, hlctSat, hr0⟩)
    refine sWithFitsConseq (Qraw := QrawOf (.inl (.inl (.inr (p, c))))) ?_
      (fun v ⟨hg', hh', hr', hsrc⟩ ⟨⟨_, hfs⟩, hfr⟩ => ⟨hGsMbToReach v.1.2 v.2 hfs hfr hg' hh' hr', hsrc⟩)
    refine sBind (Bk := 0) (hDlStep.conseq (fun ρ4 hp4 =>
          let ⟨hg0, hh0, hr0⟩ := hReachToGsMb ((e3 ρ4).1.1, (e3 ρ4).1.2.1) (e3 ρ4).2 hp4.1
          ⟨hg0, hh0, hr0, hp4.2.1⟩) (fun _ _ _ h => h) le_rfl)
      (sRet (henv_after hDlStep henvArm) wk0 rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩)
        (fun ρ5 hp5 => by
          obtain ⟨_, hg', hh', hr', hout⟩ := hp5
          have hsrc := srcROutOK_dl_of_msgOutOK (q := q) p c (envHd ρ5).1.1 fun t' i' mOut hEq =>
            let ⟨ht', hi', hm'⟩ := hout t' i' mOut hEq; let ⟨htF, hiF⟩ := hOutBounds ht' hi'
            ⟨htF, hiF, hm'⟩
          dsimp only [envMapOfHenv, henv_after]; unroll_env; cpa_eval; exact ⟨hg', hh', hr', hsrc⟩))
      ((Nat.add_zero _).le.trans hxS_dl)
  · have hqH := fig8QinOf_hQin _ hQin
    have hcLen : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n := by
      have hlen := hqH.2
      rw [encode_sum_inl, List.length_cons, encode_sum_inr, List.length_cons, encode_prod_length] at hlen
      dsimp only at hlen; omega
    obtain ⟨hserEnc, hserBytes, hlctSat⟩ :=
      fig8Ct_in_unpack hb.wf.fitCapIn c hqH.1.2.1.1 hqH.1.2.2.1 hcLen
    refine mkHandle5Arm_ij_substOK (adσ := adσ0) (bQ := (fig8SmCodec ℓ Pt).Q)
      (esT := esT0) (q0T := q0T0) (q1T := q1T0) (q2T := q2T0) (q3T := q3T0) (q4T := q4T0)
      (r0T := r0T0) (r1T := r1T0) (r2T := r2T0) (r3T := r3T0) (r4T := r4T0)
      M (fsMapSamp ℓ Pt C Dh encPt encT lam qep' qR B0) qImpl _ _ _ _
      (idOf .A, idOf .B) (partyToBool p, fig8CtV (ℓ := ℓ) (Pt := Pt) c)
      (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1))
      (FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k)
      (Src26 ℓ n q Pt (.inl (.inr (p, c)))) xS ?_
    have henvArm := isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) q3T0)
      (isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) (.sum (.sum (.sum q0T0 q1T0) q2T0) q3T0))
        henvBase)
    have hInjStep := injectEC_ok (gMain := gMain) (par := par)
      (Γ := [q3T0, .sum (.sum (.sum q0T0 q1T0) q2T0) q3T0,
        .prod esT0 (.prod (.opt .nat) qSumT0), .prod esT0 (.opt .nat), qSumT0])
      (P := fun (ρ3 : EnvOfHenv henvArm) =>
        GsInv q qep' used (e2 ρ3).1.1.1 ∧ MbHsInv q qep' used used used (e2 ρ3).1.1.2.1 ∧
        RouterStInv (fsAuthCapK ℓ) (2 * used) (maxWNat w) (e2 ρ3).2 ∧
        envHd ρ3 = (partyToBool p, fig8CtV (ℓ := ℓ) (Pt := Pt) c))
      ctx hused henvArm wk2 (.fst .v2) .v0 rfl rfl
      (fun ρ3 hp3 => by
        obtain ⟨hg0, hh0, hr0, hxEq⟩ := hp3
        dsimp only [henvArm, henvBase]; unroll_env; simp only [eval_cpa_fst, eval_cpa_v0, eval_cpa_v2, hxEq]
        exact ⟨hg0, hh0, hserEnc, hserBytes, hlctSat, hr0⟩)
    have henvAfter := henv_after hInjStep henvArm
    let P_afterInj : EnvOfHenv henvAfter → Prop := fun ρ4 =>
      GsInv q qep' used (e3 ρ4).1.1.1 ∧ GsInv q qep' (used + 1) (envHd ρ4).1.2.1 ∧
      MbHsInv q qep' (used + 1) (used + 1) (used + 1) (envHd ρ4).1.2.2.1 ∧
      RouterStInv (fsAuthCapK ℓ) (2 * (used + 1)) (maxWNat w) (envHd ρ4).2 ∧
      ∀ t' i' mOut, (envHd ρ4).1.1 = some (.inr (t', (i', mOut))) →
        t' ≤ used + 1 ∧ i' ≤ idxCap q ∧ (∀ m, mOut = some m → MsgOutOK ℓ n Pt m)
    let ijRetCtx : List (Ty (FsSig ℓ Pt)) :=
      [.prod r3T0 esT0, q3T0, .sum (.sum (.sum q0T0 q1T0) q2T0) q3T0,
        .prod esT0 (.prod (.opt .nat) qSumT0), .prod esT0 (.opt .nat), qSumT0]
    let envAfter := envMapOfHenv henvAfter
    refine sWithFitsConseq (Qraw := QrawOf (.inl (.inr (p, c)))) ?_
      (fun v ⟨hg', hh', hr', hsrc⟩ ⟨⟨_, hfs⟩, hfr⟩ => ⟨hGsMbToReach v.1.2 v.2 hfs hfr hg' hh' hr', hsrc⟩)
    refine sBind (Bk := qb.qPtEq) (hInjStep.conseq (fun ρ3 hp3 =>
          let ⟨hg0, hh0, hr0⟩ := hReachToGsMb ((e2 ρ3).1.1, (e2 ρ3).1.2.1) (e2 ρ3).2 hp3.1
          ⟨hg0, hh0, hr0, hp3.2.1⟩) (fun _ _ _ h => h) le_rfl) ?_ hxS_ij
    apply SubstSrcOK.of_pre_le P_afterInj (fun ρ4 hp4 =>
        let ⟨hg0, _, _⟩ := hReachToGsMb ((e3 ρ4).1.1, (e3 ρ4).1.2.1) (e3 ρ4).2 hp4.1.1
        ⟨hg0, hp4.2.1, hp4.2.2.1, hp4.2.2.2.1, hp4.2.2.2.2⟩) le_rfl
    refine sRetSrc (Pe := fun ρe => ∃ ρ4, P_afterInj ρ4 ∧ ρe = evalEnvMap envAfter ρ4)
      (Qe := fun _ (v : (Ty.prod (fig8SrcRT ℓ Pt) (FsAuthStTy ℓ Pt)).denote) =>
        GsInv q qep' (used + 1) v.2.1.1 ∧ MbHsInv q qep' (used + 1) (used + 1) (used + 1) v.2.1.2.1 ∧
        Src26 ℓ n q Pt (.inl (.inr (p, c))) v.1)
      (Be := qb.qPtEq) henvAfter wk0 (fun ρ4 hp4 => ⟨ρ4, hp4, rfl⟩)
      (on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => by
        let nO {t} {Q} := noOpE (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) (B0 := B0)
          (idOf := idOf) (Γ := ijRetCtx) (envMap := envAfter) (P := P_afterInj) (t := t) (Q := Q) sampM queryM
        let nOT {t} := noOpE_triv (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) (B0 := B0)
          (idOf := idOf) (Γ := ijRetCtx) (envMap := envAfter) (P := P_afterInj) (t := t) sampM queryM
        have hOutE := nO (Q := Src26 ℓ n q Pt (.inl (.inr (p, c))))
          (.inl (.inr (.fst .v0)) : Expr _ ijRetCtx rSumT0) rfl (fun _ _ _ => trivial)
          (fun ρ4 hp4 => by
            dsimp only [envAfter, envMapOfHenv, henvAfter]; unroll_env; cpa_eval
            exact srcROutOK_dl_of_msgOutOK (q := q) p c (envHd ρ4).1.1 fun t' i' mOut hEq =>
              let ⟨ht', hi', hm'⟩ := hp4.2.2.2.2 t' i' mOut hEq
              let ⟨htF, hiF⟩ := hOutBounds ht' hi'; ⟨htF, hiF, hm'⟩)
        have hEs' := nO (t := esT0)
          (Q := fun es1 => GsInv q qep' (used + 1) es1.1 ∧
            MbHsInv q qep' (used + 1) (used + 1) (used + 1) es1.2.1)
          (.snd .v0 : Expr _ ijRetCtx esT0) rfl (fun _ _ _ => trivial) (fun ρ4 hp4 => by
            dsimp only [envAfter, envMapOfHenv, henvAfter]; unroll_env; cpa_eval
            exact ⟨hp4.2.1, hp4.2.2.1⟩)
        have hEpChk := nOT
          (.eqN (.fst (.fst (.snd .v1))) (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v3))) (.fst .v1))) (.nat 1)))
          (by simp [vpTcurNat, pGet, cGsSt, esG, noOpExpr, Expr.v0, Expr.v1, Expr.v3])
          (fun ρ4 hp4 _ => by
            dsimp only [envAfter, envMapOfHenv, henvAfter, henvArm, vpTcurNat, cGsSt, esG]; unroll_env
            have htcur : ((if (e1 ρ4).1 then (e3 ρ4).1.1.1.1.2 else (e3 ρ4).1.1.1.1.1).2.2.2.2.2.2 : ℕ) ≤ used :=
              (gsInv_vp_pGet hp4.1 _).1
            refine ⟨trivial, ⟨exprFitsW_pGet trivial trivial, hb.wf.fit1, ?_⟩⟩
            change Fits w (((compilePureAuxExpr M (pGet (.fst (.fst (.fst (.v3 : Expr _ ijRetCtx _))))
              (.fst .v1))).eval _).2.2.2.2.2.2 + 1)
            rw [eval_cpa_pGet, eval_cpa_fst, eval_cpa_v1, eval_cpa_fst, eval_cpa_fst, eval_cpa_fst, eval_cpa_v3]
            exact fits_mono (Nat.le_trans (Nat.add_le_add_right htcur 1) (by dsimp only [used]; omega)) hb.wf.fitL1)
        have hHon := isHonestHdrMultiBucketE_ok (Ans := Ans) (Wd := Wd) (B0 := B0) qb
          (esH (.fst .v3)) (.fst (.snd .v1))
          (nOT (esH (.fst .v3)) rfl fun _ _ _ => trivial)
          (nOT (.fst (.snd .v1)) rfl fun _ _ _ => trivial)
        have hOrG := liftReE_ite_triv (liftReE_bool_triv gMain 0) (liftReE_bool_triv true qb.qPtEq)
          ((liftReE_and hEpChk (liftReE_not hHon)).conseq (B' := qb.qPtEq)
            (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add qb.qPtEq).le)
          (Nat.zero_add qb.qPtEq).le
        have hWinCond := (liftReE_and (nOT (.and (.not (cGsWin (esG (.fst .v3))))
            (cGsWin (esG (.snd .v0)))) rfl fun _ _ _ => ⟨trivial, trivial⟩) hOrG).conseq
          (B' := qb.qPtEq) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add qb.qPtEq).le
        have hWinEp' := liftReE_ite_triv hWinCond
          (nOT (.some (.fst (.fst (.snd .v1)))) rfl fun _ _ _ => trivial)
          (nOT (.fst (.snd .v3)) rfl fun _ _ _ => trivial) (Nat.add_zero qb.qPtEq).le
        exact (liftReE_pair hOutE (liftReE_pair hEs' hWinEp')).conseq
          (fun _ h => h) (fun _ _ _ ⟨hsrc, ⟨hg', hh'⟩, _⟩ => ⟨hg', hh', hsrc⟩) (by omega))
      (fun ρ4 _ hp4 ⟨hg', hh', hsrc⟩ => by rw [eval_var0_snd_eq]; exact ⟨hg', hh', hp4.2.2.2.1, hsrc⟩)

end Computational.Proofs.WordRAM.Session.SessRestRegimeRedFSAuthDlIjB
