/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFPrngPkg -- proof-setup: allow-public-import PrngVpInv, BucketHsOK, DFPkgPrng, and SessAdvUnliftSimHoles appear in exported signatures

/-!
# Leaf `#58` (`SESS-ODF-8`): Stage-2 Bucket `B_prng_u` `DFPkgPrng` (`OuterDFPrngBucketPkg`)

**Not trusted.** Closes **leaf `#58` (`SESS-ODF-8`)** — the Stage-2 `(tL, par)`-bucket hybrid
PRF-PRNG `DeliverForge` reduction family `(v1SessionRedsHaltedClamped …).B_prng_u tL par t` —
by directly dispatching the 6 arms through `OuterDFEngineSendSOK.bucketHandle_{trArm,crArm}_sessOK`,
`OuterDFEngineRecvSOK.{deliverEC,injectEC,deliverForgeEC}_step_sessOK`, and `OuterDFPrngHooksSOK`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun ckaPsTy ckaSMQDF ckaSMRDF)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses boolEq healedByE isSomeE leN maxN maxOptE orE
  otherE pGet pSet posEpoch posIdx posSender sendsInE)
open CryptoGames.SM.Engine (ConfigEC HooksC cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx
  cGsLeaks cGsMaxAcc cGsMk cGsSt cGsTL cGsTrans cGsTy cGsWin cRecPos cRecTy cSafeChE esAbort esG
  esH esMk esSetAbort esSetG esSetH vpId vpMk vpRoot vpSetVR vpSetVS vpTcur vpTcurNat vpVR
  vpVS vpΓ)
open CryptoGames.SM.Construction (bucketParPaperAuthCfgEC healEpoch hooksPRNGBucketSplitPaperC
  isHonestHdrPRNGBucketE prngBucketEsTy prngBucketHsTy prngBucketRedEsTy prngBucketRevealSplitC
  prngVpTy redPRNGAuthDFPaperBucketSplitProg redPRNGAuthDFPaperBucketSplitProgGen)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr IdKey Ty Var fig8SmCodecDF prngTargetIface)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngBucketPkg

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters fSortCKA
  fig8CkaOpsShallow fig8SrcQDFT fig8SrcRDFT prngPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal
  ckaDFCompilePureAuxRed_finish_sessOK ckaDFCompilePureAuxRed_handle_sessOK
  ckaDFCompilePureAuxRed_init_sessOK fig8SplitIn_sessOK_sessDynKit idKey_valFitsW sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK exprFitsW_pGet)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvOutPost deliverEC_step_sessOK
  deliverForgeEC_step_sessOK injectEC_step_sessOK liftReE_orE_ok)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (bucketHandle_crArm_sessOK
  bucketHandle_trArm_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK (BucketHsOK PrngVpInv
  bucketHs_valFitsW bucketParPaperAuthCfgEC_injectFullE_sessOK dfSimPkg_B_prng_u_of_kitTriple
  initPRNGBucketHybridEStateC_sessOK isHonestHdrPRNGBucketE_sessOK prngBeqMOpCap
  prngBucketBstartRecv prngBucketBstartSend prngBucketRevealSplitC_sessOK
  prngBucketSplitRecvHooksStepSOK_opCap prngBucketSplitSendHooksStepSOK_opCap prngChalBnd_4200000
  prngHdrCtOK prngOpCerts_opCap prngOutMsgOK prngRecOK prngRecvOpSOK_opCap prngSendCtOK
  prngSendMsgOK prngSrcIface redPRNGBucketSplit_finish_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_ret_eq
  liftReE_and liftReE_bool liftReE_ite liftReE_none liftReE_not liftReE_pair liftReE_unit
  liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngPkg (PrngPsOK PrngQueryPayloadOK PrngRawOutOK
  PrngRrOK outerDFQinOf_imp_prngQueryPayloadOK prngGs_valFitsW prngRawOutOK_imp_match_and_outBound
  prngReveal_to_psOK prng_hfin_opCap)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_bind pureAux_caseSumC
  pureAux_of_noOps pureAux_ret)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg (fit_maxAccSkip_pair
  fit_maxAccSkip_succ fits_of_lt64 idx_succ_le_maxAcc pos_of_ge64 ptLen_le_512_of_eq
  recvOutPost_imp_rr sessOK_conseq_env)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgPrng outerDFQinOf
  outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXF outerDFXI outerDFXS)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap prngChalAnsA_opCap
  prngSessQueryCode_opCap sessOpAnsCap)

local notation:25 h:25 " <~ " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ hq => hq) hB
local notation:25 h:25 " <~T " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB

/-! ## §1. Closed `(xDI, xDS, xDF)` Ceilings & `PrngBucketReach` -/

section CapsAndReach

@[expose] def prngBucketInitWork (q : ℕ) : ℕ := 3250000 * (q + 1) + 35000000
@[expose] def prngBucketStepWork (ℓ n q : ℕ) : ℕ :=
  489 * n + 120000 * ℓ + 205000000 * q + 161000000000

theorem prngBucketInitWork_le_outerDFXI (ℓ q : ℕ) : prngBucketInitWork q ≤ outerDFXI ℓ q := by
  dsimp only [prngBucketInitWork, outerDFXI]; omega

theorem prngBucketStepWork_le_outerDFXS (ℓ n q : ℕ) :
    prngBucketStepWork ℓ n q ≤ outerDFXS ℓ n q := by
  dsimp only [prngBucketStepWork, outerDFXS]; omega

local notation "PBRedEsT" ℓ_:max Pt_:max => (prngBucketRedEsTy : Ty (ckaSrcSig ℓ_ Pt_))

/-- Reachability invariant at remaining query fuel `k ≤ q` on the compiled bucket state. -/
@[expose] def PrngBucketReach (ℓ q : ℕ) (Pt : Type) [SampleableType Pt]
    (idOf : Party → IdentityKey) (k : ℕ)
    (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (PBRedEsT ℓ Pt)).denote ×
      (IdentityKey × IdentityKey)) : Prop :=
  let j := q - k
  k ≤ q ∧ st.2 = (idOf .A, idOf .B) ∧
  GsOK (fSortCKA ℓ Pt) (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
    (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) st.1.1.1 ∧
  BucketHsOK (2 * q + 6) (j + 1) st.1.1.2.1 ∧ ∀ e, st.1.2 = some e → e < 2 ^ 60

/-- Discharges `KitSessTriple.reachVal` for `PrngBucketReach`. -/
theorem prngBucketReach_valFitsW {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idOf : Party → IdentityKey) (k : ℕ)
    (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (PBRedEsT ℓ Pt)).denote ×
      (IdentityKey × IdentityKey))
    (_hk : k ≤ q) (hR : PrngBucketReach ℓ q Pt idOf k st) :
    ValFitsW w (aEnc ℓ Pt)
      (.prod (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (PBRedEsT ℓ Pt)) (.prod IdKey IdKey))
      st := by
  obtain ⟨_, haux, hGs, hHs, hWin⟩ := hR
  refine ⟨⟨⟨prngGs_valFitsW hw64 hℓ hq (Nat.sub_le q k) hPt hGs,
      bucketHs_valFitsW hw64 (fun p => (hPt p).trans (by decide)) (fits_of_lt64 hw64 (by omega))
        (fits_of_lt64 hw64 (by omega)) st.1.1.2.1 hHs, trivial⟩, ?_⟩,
    haux ▸ ⟨idKey_valFitsW hw64 _, idKey_valFitsW hw64 _⟩⟩
  cases hw : st.1.2 with
  | none => trivial
  | some e => exact fits_of_lt64 hw64 (lt_trans (hWin e hw) (by norm_num))

end CapsAndReach

/-! ## §2. Concrete 6-Arm Bucket `handle`, `KitSessTriple`, & Ruled `DFPkgPrng` (`#58`) -/

section ConcreteBucket

@[simp] private theorem b_get_zero {S : ReductionDsl.Sig} {a : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) : ρ.get .zero = envHd ρ := by cases ρ; rfl
@[simp] private theorem b_get_succ {S : ReductionDsl.Sig} {a b : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) (v : Var Γ b) : ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl
@[simp] private theorem b_aux_succ {S₁ S₂ : ReductionDsl.Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (a : Ty S₁) (Γ : List (Ty S₁)) (ρ : Env (mapCtx f auxT (a :: Γ))) :
    ρ.get (auxVar f auxT (a :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by cases ρ; rfl
@[simp] private theorem b_aux_nil {S₁ S₂ : ReductionDsl.Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (ρ : Env (mapCtx f auxT [])) : ρ.get (auxVar f auxT []) = envHd ρ := by cases ρ; rfl
@[simp] private theorem b_mva_zero {S₁ S₂ : ReductionDsl.Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a : Ty S₁} {Γ : List (Ty S₁)} : mapVarAux f auxT (Var.zero : Var (a :: Γ) a) = .zero := rfl
@[simp] private theorem b_mva_succ {S₁ S₂ : ReductionDsl.Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a b : Ty S₁} {Γ : List (Ty S₁)} (v : Var Γ b) :
    mapVarAux f auxT (Var.succ v : Var (a :: Γ) b) = .succ (mapVarAux f auxT v) := rfl

local macro "es_no_ops" : tactic =>
  `(tactic| simp only [ExprOps, esMk, esG, esH, esAbort, esSetAbort, esSetH, esSetG, vpMk, vpId,
    vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, vpSetVS, vpSetVR, cGsB, cGsChall, cGsComp,
    cGsCorrs, cGsEpoch, cGsIdx, cGsLeaks, cGsMaxAcc, cGsMk, cGsSt, cGsTL, cGsTrans, cGsWin,
    cRecPos, posSender, posEpoch, posIdx, pGet, pSet, orE, boolEq, otherE, isSomeE, sendsInE,
    cSafeChE, healedByE, leN, maxN, maxOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Expr.v5, Expr.v6, Expr.v7, and_self, true_and, and_true])

local macro "eval_env_proj" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [esMk, esG, esH, esAbort, cGsSt, cGsEpoch, cGsIdx, cRecPos, posIdx, pGet,
    vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    compilePureAuxExpr, Expr.eval, mapVarAux, b_mva_zero, b_mva_succ, b_aux_succ, b_aux_nil,
    b_get_zero, b_get_succ, Env.get_cons_zero, Env.get_cons_succ, envHd, envTl] $(loc)?)

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt
local notation "PrngA" => prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "PrngQC" hw64:max => prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (pos_of_ge64 hw64)
  (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "PrngReI" hw64:max => sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam
  (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
local notation "PrngW" hw64:max hw192:max hfin:max =>
  Computational.Proofs.WordRAM.Session.AtomicT1.DynKit.W
    (sessDynKit hw64 hw192 RAMMacros.none hfin (PrngQC hw64))
local notation "B0_p" => (q + 1) * (maxForwardJumps + 1)
local notation "PrngM" idOf:max B0:max =>
  prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "SlotH" => 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w

local macro "fits_triv" : tactic =>
  `(tactic| simp only [esMk, esG, esH, esAbort, cGsSt, cGsWin, pGet, vpTcur, vpTcurNat, orE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    compilePureAuxExpr, exprFitsW, and_self, true_and, and_true])

local macro "peel_sum " m:term "," e:term "," qe:term : tactic =>
  `(tactic| (refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
             refine pureAux_caseSumC (I := prngTargetIface ℓ Pt) (Γ := _ :: _) $m (Qe := ?qe)
               (Be := 0) ?_ (fun _ _ _ h => h) (fun _ _ _ h => h) ?_ ?_
             case qe => exact $qe
             · exact pureAux_of_noOps (I := prngTargetIface ℓ Pt) $m $e (by es_no_ops)
                 (fun _ _ _ => by fits_triv)
                 (fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; first | exact hp.2.1.1 | exact hp.2)))

local notation "pTgt" => prngTargetIface ℓ Pt
local notation "pRE[" hw64 "]" => liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
local notation "pRC[" hw64 "]" => liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
local notation "pOps[" idOf "]" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_p
local notation "bSOK[" hw64 "," A' "," Wd' "]" => SessOK (I := PrngReI hw64) w sEnc A' Wd'
local notation "bE[" hw64 "," M' "]" e:arg => pRE[hw64] (compilePureAuxExpr M' e)
local notation "bC[" hw64 "," M' "]" c:arg => pRC[hw64] (compilePureAuxComp M' c)
local notation "bVp[" j "]" => PrngVpInv j j (j * maxForwardJumps)
local notation "bHs[" j "]" => BucketHsOK (2 * q + 6) (j + 1)
local notation "bDen[" M' "," t "]" => Ty.denote (mapTy (PureAuxBundle.fSort M') t)

local macro "bNoOps " m:term "," e:term "," post:term : tactic =>
  `(tactic| exact pureAux_of_noOps (I := pTgt) $m $e (by es_no_ops) (fun _ _ _ => by fits_triv) $post)

private theorem prngBucketSplit_handle_of {qep_c t0 j : ℕ} {tL : Option ℕ} {par gMain : Bool}
    (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) (hqep : qep_c ≤ q + 4) (hj : j < q) (idOf : Party → IdentityKey)
    {A' : AnsPred (PrngReI hw64)}
    {Wd' : SiteD (ReductionDsl.atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (PrngReI hw64)}
    (M' : PureAuxBundle (ckaSrcSig ℓ Pt) (ReductionDsl.atomicSig ℓ Pt) pOps[idOf]
      (ReductionDsl.atomicFig8Ops ℓ Pt C Dh encPt encT lam) (prngSrcIface ℓ Pt)
      (Computational.Proofs.WordRAM.Session.Fig8Compile.withAtomicSmp pTgt) (.prod IdKey IdKey))
    {VpPre VpMid VpPost : bDen[M', prngVpTy] → Prop} {HsPre HsPost : bDen[M', prngBucketHsTy] → Prop}
    {RecOK : bDen[M', cRecTy] → Prop} {MsgOK : bDen[M', .base .msg] → Prop}
    {CtOK HdrCtOK : bDen[M', .prod (.prod .nat (.opt (.base .t))) (.base .ct)] → Prop}
    {OutMsgOK : ℕ → ℕ → bDen[M', .base .msg] → Prop}
    {RrOK : bDen[M', .sum .unit (.prod .nat (.prod .nat (.opt (.base .msg))))] → Prop}
    {PsOK : bDen[M', ckaPsTy _ _ _ _ _ _ _ _ _ _ _ _] → Prop}
    {EqEPre : bDen[M', .base .ct] → bDen[M', .base .ct] → IdentityKey × IdentityKey → Prop}
    {EqMPre : bDen[M', .base .msg] → bDen[M', .base .msg] → IdentityKey × IdentityKey → Prop}
    (hTcur : ∀ v, VpPre v → v.2.2.2.2.2.2 ≤ j) (hHdrEp : ∀ hc, HdrCtOK hc → hc.1.1 < 2 ^ 60)
    (hRecMk : ∀ p t i m ct, MsgOK m → CtOK ct → RecOK ((p, t, i), m, ct)) :
    let R := redPRNGAuthDFPaperBucketSplitProg (q + 1) B0_p 1 (qep_c + 1) maxForwardJumps tL par gMain t0
    let QOK : bDen[M', ckaSMQDF _ _ _ _ _ _ _ _ _ _ _ _] → Prop
      | .inl (.inl (.inl (.inl (.inl (_, m, _))))) => MsgOK m
      | .inl (.inl (.inl (.inl (.inr (_, m0, m1, _))))) => MsgOK m0 ∧ MsgOK m1
      | .inl (.inl (.inl (.inr (_, c)))) | .inl (.inl (.inr (_, c))) => HdrCtOK c
      | .inl (.inr _) => True
      | .inr (_, c1, c2) => HdrCtOK c1 ∧ HdrCtOK c2
    let ROK : bDen[M', ckaSMRDF _ _ _ _ _ _ _ _ _ _ _ _] → Prop
      | .inl (.inl (.inl (.inl (.inl ct?)))) | .inl (.inl (.inl (.inl (.inr ct?)))) =>
          ∀ hc, ct? = some hc → CtOK hc
      | .inl (.inl (.inl (.inr rr?))) | .inl (.inl (.inr rr?)) | .inr rr? =>
          ∀ rr, rr? = some rr → RrOK rr
      | .inl (.inr ps?) => ∀ ps, ps? = some ps → PsOK ps
    OuterDFEngineSendSOK.SendHooksStepSOK (I := pTgt) (hw0 := pos_of_ge64 hw64) (enc := sEnc) (A := A')
      (Wd := Wd') M' (hooksPRNGBucketSplitPaperC (q + 1) B0_p 4 (qep_c + 1) tL par gMain t0)
      (fun aux => aux = (idOf .A, idOf .B)) HsPre HsPost
      (GsOK M'.fSort (2 * q + 6) j B0_p (2 * j + 1) VpPre RecOK) VpPre VpMid VpPost MsgOK CtOK
      (2 * q + 6) (prngBucketBstartSend (q + 1)) (120000 * ℓ + 330000000) 65000 →
    OuterDFEngineRecvSOK.RecvHooksStepSOK (I := pTgt) (hw0 := pos_of_ge64 hw64) (enc := sEnc) (A := A')
      (Wd := Wd') M' (hooksPRNGBucketSplitPaperC (q + 1) B0_p 4 (qep_c + 1) tL par gMain t0)
      (2 * q + 6) j B0_p (2 * j) (fun aux => aux = (idOf .A, idOf .B)) VpPre VpMid VpPost HsPre HsPost
      RecOK HdrCtOK OutMsgOK (prngBucketBstartRecv (q + 1)) (489 * n + 64000 * ℓ + 158100000000) 0 →
    OuterDFEngineRecvSOK.RecvOpSOK (I := pTgt) (hw0 := pos_of_ge64 hw64) (enc := sEnc) (A := A')
      (Wd := Wd') M' (2 * q + 6) B0_p (fun aux => aux = (idOf .A, idOf .B))
      RecOK HdrCtOK OutMsgOK (fun _ _ aux => aux = (idOf .A, idOf .B)) EqEPre EqMPre
      3250000 45000000 (prngBeqMOpCap ℓ) →
    (∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))} (tE : Expr _ Γ' .nat) {P' : Env _ → Prop},
      (∀ ρ, P' ρ → ρ.get (auxVar M'.fSort (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr M' tE) ρ ∧
        (compilePureAuxExpr M' tE).eval ρ ≤ qep_c + 1 + 1 ∧ (compilePureAuxExpr M' tE).eval ρ ≤ 2 * q + 6) →
      bSOK[hw64, A', Wd'] P' (bE[hw64, M'] ((bucketParPaperAuthCfgEC 4 tL par).injectFullE tE))
        (fun _ _ => True) 0) →
    (∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))} {P' : Env _ → Prop} {hE : Expr _ Γ' prngBucketHsTy} {hdrE : Expr _ Γ' _},
      (∀ ρ, P' ρ → ρ.get (auxVar M'.fSort (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) →
      bSOK[hw64, A', Wd'] P' (bE[hw64, M'] hE) (fun _ _ => True) 0 →
      bSOK[hw64, A', Wd'] P' (bE[hw64, M'] hdrE) (fun _ _ => True) 0 →
      bSOK[hw64, A', Wd'] P' (bE[hw64, M'] (isHonestHdrPRNGBucketE hE hdrE)) (fun _ _ => True) 3250000) →
    (∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))} {P' : Env _ → Prop} {hE : Expr _ Γ' prngBucketHsTy}
        {ctxE : Expr _ Γ' (cGsTy prngVpTy)} {pE : Expr _ Γ' .bool} {vpE : Expr _ Γ' prngVpTy},
      bSOK[hw64, A', Wd'] P' (bE[hw64, M'] hE) (fun _ h => HsPre h) 0 →
      bSOK[hw64, A', Wd'] P' (bE[hw64, M'] ctxE) (fun _ _ => True) 0 →
      bSOK[hw64, A', Wd'] P' (bE[hw64, M'] vpE) (fun _ vp => VpPre vp) 0 →
      bSOK[hw64, A', Wd'] P' (bC[hw64, M'] (prngBucketRevealSplitC tL par gMain hE ctxE pE vpE))
        (fun _ y => HsPost y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps) 4200000) →
    (∀ es0 res, RecvOutPost (I := pTgt) M' (2 * q + 6) j B0_p (2 * j) VpPost HsPost RecOK OutMsgOK es0 res →
      (∀ rr, res.1 = some rr → RrOK rr) ∧
      GsOK M'.fSort (2 * q + 6) (j + 1) B0_p (2 * (j + 1)) VpPost RecOK res.2.1 ∧ HsPost res.2.2.1) →
    bSOK[hw64, A', Wd']
      (fun ρ : Env (mapCtx M'.fSort (.prod IdKey IdKey) [prngBucketRedEsTy, ckaSMQDF _ _ _ _ _ _ _ _ _ _ _ _]) =>
        GsOK M'.fSort (2 * q + 6) j B0_p (2 * j) VpPre RecOK (envHd ρ).1.1 ∧
        HsPre (envHd ρ).1.2.1 ∧ (∀ e, (envHd ρ).2 = some e → e < 2 ^ 60) ∧
        QOK (envHd (envTl ρ)) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (bC[hw64, M'] R.handle)
      (fun _ y => ROK y.1 ∧ GsOK M'.fSort (2 * q + 6) (j + 1) B0_p (2 * (j + 1)) VpPost RecOK y.2.1.1 ∧
        HsPost y.2.1.2.1 ∧ (∀ e, y.2.2 = some e → e < 2 ^ 60))
      (prngBucketStepWork ℓ n q) := by
  intro R QOK ROK hSendHk' hRecvHk' hRecvOps' hInjFull' hHon' hRev' hRr'
  let B0 := B0_p
  let hk : HooksC pOps[idOf] (prngSrcIface ℓ Pt) (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)
      prngBucketHsTy := hooksPRNGBucketSplitPaperC (q + 1) B0 4 (qep_c + 1) tL par gMain t0
  let cfg : ConfigEC pOps[idOf] := bucketParPaperAuthCfgEC 4 tL par
  have hF : ∀ k, k < 2 ^ 64 → Fits w k := fun _ hk => fits_of_lt64 hw64 hk
  have hVpMono : ∀ v, VpPre v → VpPost v := fun _ hv => hSendHk'.vpMid_post _ (hSendHk'.vpPre_mid _ hv)
  have hHsMono : ∀ h, HsPre h → HsPost h := hSendHk'.hs_mono
  dsimp only [R, redPRNGAuthDFPaperBucketSplitProg, redPRNGAuthDFPaperBucketSplitProgGen]
  let qTy : Ty (ckaSrcSig ℓ Pt) := ckaSMQDF _ _ _ _ _ _ _ _ _ _ _ _
  let tupTy : Ty (ckaSrcSig ℓ Pt) := .prod prngBucketEsTy (.prod (.opt .nat) qTy)
  refine (pureAux_bind (I := pTgt) (hw0 := pos_of_ge64 hw64) (enc := sEnc)
    (A := A') (Wd := Wd') M' (Γ := [prngBucketRedEsTy, qTy]) (a := tupTy)
    (Qa := fun (ρ : Env (mapCtx M'.fSort (.prod IdKey IdKey) [prngBucketRedEsTy, qTy]))
        (tup : (mapTy M'.fSort tupTy).denote) =>
      (QOK tup.2.2 ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B)) ∧
      GsOK M'.fSort (2 * q + 6) j B0 (2 * j) VpPre RecOK tup.1.1 ∧
      HsPre tup.1.2.1 ∧ (∀ e, tup.2.1 = some e → e < 2 ^ 60))
    (pureAux_ret (I := pTgt) M' (pureAux_of_noOps (I := pTgt) M' (.pair (.fst .v0) (.pair (.snd .v0) .v1))
      (by es_no_ops) (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨⟨hp.2.2.2.1, hp.2.2.2.2⟩, hp.1, hp.2.1, hp.2.2.1⟩)))
    ?_) <~ (Nat.zero_add _).le
  peel_sum M', (.snd (.snd .v0)), (fun _ q0 => QOK q0)
  · peel_sum M', .v0, (fun _ qb => QOK (.inl qb))
    · peel_sum M', .v0, (fun _ q4 => QOK (.inl (.inl q4)))
      · peel_sum M', .v0, (fun _ q3 => QOK (.inl (.inl (.inl q3))))
        · peel_sum M', .v0, (fun _ q2 => QOK (.inl (.inl (.inl (.inl q2)))))
          · exact (bucketHandle_trArm_sessOK (I := pTgt) (A := A') (Wd := Wd') (hw0 := pos_of_ge64 hw64)
              (enc := sEnc) M' hk (L := q + 1) (Δ := 2 + 1) (qep := qep_c + 1) (epCap := 2 * q + 6)
              (idxCap := j) (maxAccCap := B0) (used := 2 * j) (WinEpOK := fun o => ∀ e, o = some e → e < 2 ^ 60)
              (hF 1 (by norm_num)) (hF 2 (by norm_num)) (hF _ (by omega)) (hF _ (by omega))
              (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) (by omega)
              (idx_succ_le_maxAcc hj) (fun p t i m ct _ _ hm hct => hRecMk p t i m ct hm hct) hSendHk'
              (vTup := .succ (.succ (.succ (.succ .zero)))) (wrapOut := fun e => .inl (.inl (.inl (.inl (.inl e)))))
              (fun _ h => by simpa [ExprOps] using h)
              (fun _ _ h => by simpa [compilePureAuxExpr, exprFitsW] using h) (RPost := ROK)
              (fun _ _ h => by cases h) (fun _ _ hct _ h => by cases Option.some.inj h; exact hct)
              (fun ρ hp _ => by
                rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
                exact ⟨by eval_env_proj; exact hp.1.1.1.1.1.2.1.2, hp.2,
                  hp.1.1.1.1.1.2.2.1, hp.1.1.1.1.1.2.2.2.1, hp.1.1.1.1.1.2.2.2.2⟩)) <~
              (by clear * -; dsimp only [prngBucketBstartSend, prngBucketStepWork]; omega)
          · exact (pureAux_ret (I := pTgt) (Γ := _ :: _) M' (pureAux_of_noOps (I := pTgt) (Γ := _ :: _) M' _
              (by es_no_ops) (fun _ _ _ => by fits_triv) (fun _ hp _ => by
                eval_env_proj
                exact ⟨(fun _ h => nomatch h),
                  hp.1.1.1.1.1.2.2.1.mono le_rfl (Nat.le_succ _) le_rfl (Nat.le_add_right _ 2) hVpMono,
                  hHsMono _ hp.1.1.1.1.1.2.2.2.1, hp.1.1.1.1.1.2.2.2.2⟩))) <~ (Nat.zero_le _)
        · exact (pureAux_bind (I := pTgt) (Γ := _ :: _) M'
            (deliverEC_step_sessOK (I := pTgt) M' hk (q + 1) maxForwardJumps cfg
              (hF 2 (by norm_num)) (hF _ (by omega)) (hF _ (by omega)) (fit_maxAccSkip_succ hw64 hq)
              hRecvHk' hRecvOps' (fun ρ hp => by eval_env_proj; exact hp.1.1.1.1.2.1.2)
              (.fst Expr.v4) Expr.v0 (esVal := fun ρ => (envHd (envTl (envTl (envTl (envTl ρ))))).1)
              (by es_no_ops) (by es_no_ops) (fun _ _ _ => by fits_triv) (fun _ _ _ => by fits_triv)
              (fun ρ hp _ => by eval_env_proj; exact ⟨trivial, hp.1.1.1.1.2.2.1, hp.1.1.1.1.2.2.2.1, hp.2⟩))
            (pureAux_ret (I := pTgt) (Γ := _ :: _) M' (pureAux_of_noOps (I := pTgt) M'
              (.pair (.inl (.inl (.inl (.inr (.fst .v0))))) (.pair (.snd .v0) (.fst (.snd .v5))))
              (by es_no_ops) (fun _ _ _ => by fits_triv) (fun _ hp _ => by
                eval_env_proj; have hO := hRr' _ _ hp.2
                exact ⟨hO.1, hO.2.1, hO.2.2, hp.1.1.1.1.1.2.2.2.2⟩)))) <~
            (by clear * - hj; dsimp only [prngBucketBstartRecv, prngBeqMOpCap, prngBucketStepWork]; omega)
      · refine' (pureAux_bind (I := pTgt) (Γ := _ :: _) M' (Bk := 3250000)
          (injectEC_step_sessOK (I := pTgt) M' hk (q + 1) (2 + 1) (qep_c + 1) cfg
            (hF 2 (by norm_num)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega))
            (hF _ (by omega)) hRecvHk' hRecvOps' hInjFull'
            (fun ρ hp => by eval_env_proj; exact hp.1.1.1.2.1.2) (.fst Expr.v3) Expr.v0
            (esVal := fun ρ => (envHd (envTl (envTl (envTl ρ)))).1) (by es_no_ops) (by es_no_ops)
            (fun _ _ _ => by fits_triv) (fun _ _ _ => by fits_triv)
            (fun ρ hp _ => by eval_env_proj; exact ⟨trivial, hp.1.1.1.2.2.1, hp.1.1.1.2.2.2.1, hp.2⟩))
          ?hk).conseq (fun _ h => h) (fun _ _ _ h => h)
          (by clear * - hj; dsimp only [prngBucketBstartRecv, prngBucketStepWork]; omega)
        case hk =>
          refine (pureAux_ret (I := pTgt) (Γ := _ :: _) M'
            (liftReE_pair (by bNoOps M', (.inl (.inl (.inr (.fst .v0)))), (fun _ _ _ => rfl))
              (liftReE_pair (by bNoOps M', (.snd .v0), (fun _ _ _ => rfl))
                (liftReE_ite (Bc := 0 + (0 + (0 + 3250000))) (Bbody := 0)
                  (Q := fun _ y => ∀ e, y = some e → e < 2 ^ 60)
                  (liftReE_and (Qa := fun _ _ => True) (Qb := fun _ _ => True)
                    (by bNoOps M', (.and (.not (cGsWin (esG (.fst .v4)))) (cGsWin (esG (.snd .v0)))),
                      (fun _ _ _ => trivial))
                    (liftReE_orE_ok M' (liftReE_bool _ gMain)
                      ((liftReE_and (Qa := fun _ _ => True) (B₁ := 0) (B₂ := 3250000) ?hEqN
                        (liftReE_not (Qa := fun _ _ => True)
                          (hHon' (fun ρ hp => by eval_env_proj; exact hp.1.1.1.1.2.1.2)
                            (by bNoOps M', (esH (.fst .v4)), (fun _ _ _ => trivial))
                            (by bNoOps M', (.fst (.snd .v1)), (fun _ _ _ => trivial))))) <~T le_rfl)))
                  (by bNoOps M', (.some (.fst (.fst (.snd .v1)))), (fun ρ hp _ e he => by
                    eval_env_proj at he; cases Option.some.inj he; exact hHdrEp _ hp.1.2))
                  (by bNoOps M', (.fst (.snd .v4)), (fun ρ hp _ e he => by
                    eval_env_proj at he; exact hp.1.1.1.1.2.2.2.2 e he)))))).conseq
            (fun _ h => h) (fun ρ y hp hy => by
              obtain ⟨hy1, hy21, hy22⟩ := hy; have hO := hRr' _ _ hp.2
              dsimp only [compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, b_mva_zero] at hy1 hy21
              rw [b_get_zero] at hy1 hy21; rw [← hy1, ← hy21]; exact ⟨hO.1, hO.2.1, hO.2.2, hy22⟩) (by omega)
          case hEqN =>
            refine pureAux_of_noOps (I := pTgt) M'
              (.eqN (.fst (.fst (.snd .v1))) (.add (vpTcurNat (pGet (cGsSt (esG (.fst .v4))) (.fst .v1))) (.nat 1)))
              (by es_no_ops) (fun ρ hp _ => ?_) (fun _ _ _ => trivial)
            simp only [vpTcurNat, esG, cGsSt, Expr.v1, Expr.v4, compilePureAuxExpr, exprFitsW]
            refine ⟨trivial, exprFitsW_pGet trivial trivial, hF 1 (by norm_num), ?_⟩
            eval_env_proj
            exact lt_of_le_of_lt (Nat.succ_le_succ (hTcur _ (hp.1.1.1.1.2.2.1.vpP (envHd (envTl ρ)).1)))
              (hF (j + 1) (by omega))
    · exact (bucketHandle_crArm_sessOK (I := pTgt) (A := A') (Wd := Wd') (hw0 := pos_of_ge64 hw64)
        (enc := sEnc) M' (L := q + 1) (epCap := 2 * q + 6) (idxCap := j) (maxAccCap := B0) (used := 2 * j)
        (Breveal := 4200000) (rT := ckaSMRDF _ _ _ _ _ _ _ _ _ _ _ _)
        (AuxOK := fun aux => aux = (idOf .A, idOf .B)) (HsPre := HsPre) (HsPost := HsPost)
        (VpPre := VpPre) (VpPost := VpPost) (RecOK := RecOK) (PsOK := PsOK)
        (WinEpOK := fun o => ∀ e, o = some e → e < 2 ^ 60) (hF _ (by omega)) (hF _ (by omega))
        hVpMono hHsMono (vTup := .succ .zero)
        (revC := prngBucketRevealSplitC tL par gMain (esH (.fst Expr.v2))
          (esG (.fst Expr.v2)) Expr.v0 (pGet (cGsSt (esG (.fst Expr.v2))) Expr.v0))
        (fun hRevPre => sessOK_conseq_env (hRev' (P' := fun ρ => _ ∧ EnvFitsW w sEnc ρ) (pE := Expr.v0)
          (by bNoOps M', (esH (.fst Expr.v2)), (fun ρ hp _ => by
            have h := hRevPre ρ hp.1 hp.2; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
            eval_env_proj at h ⊢; exact h.2.1))
          (by bNoOps M', (esG (.fst Expr.v2)), (fun _ _ _ => trivial))
          (pureAux_of_noOps (I := pTgt) M' (pGet (cGsSt (esG (.fst Expr.v2))) Expr.v0)
            (by es_no_ops) (fun _ _ _ => exprFitsW_pGet (by fits_triv) (by fits_triv))
            (fun ρ hp _ => by
              have h := hRevPre ρ hp.1 hp.2; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
              eval_env_proj at h ⊢; exact h.2.2.2))) (fun _ _ _ _ h => h) le_rfl)
        (wrapOut := fun e => .inl (.inr e)) (fun _ h => by dsimp only [ExprOps]; exact h)
        (fun _ _ h => by dsimp only [compilePureAuxExpr, exprFitsW]; exact h) (RPost := ROK)
        (fun _ _ h => by cases h) (fun _ _ hps _ h => by cases Option.some.inj h; exact hps)
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
          exact ⟨by eval_env_proj; exact hp.1.1.2.1.2, hp.1.1.2.2.1, hp.1.1.2.2.2.1, hp.1.1.2.2.2.2⟩)) <~
        (by clear * -; dsimp only [prngBucketStepWork]; omega)
  · exact (pureAux_bind (I := pTgt) (Γ := _ :: _) M'
      (deliverForgeEC_step_sessOK (I := pTgt) M' hk (q + 1) (2 + 1) (qep_c + 1) cfg
        (hF 2 (by norm_num)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega))
        (hF _ (by omega)) hRecvHk' hRecvOps' hInjFull'
        (fun ρ hp => by eval_env_proj; exact hp.1.2.1.2) (.fst Expr.v1) Expr.v0
        (esVal := fun ρ => (envHd (envTl ρ)).1) (by es_no_ops) (by es_no_ops)
        (fun _ _ _ => by fits_triv) (fun _ _ _ => by fits_triv)
        (fun ρ hp _ => by eval_env_proj; exact ⟨trivial, hp.1.2.2.1, hp.1.2.2.2.1, hp.2.1, hp.2.2⟩))
      (pureAux_ret (I := pTgt) (Γ := _ :: _) M' (pureAux_of_noOps (I := pTgt) M'
        (.pair (.inr (.fst .v0)) (.pair (.snd .v0)
          (.ite (.and (.and (.not (cGsWin (esG (.fst .v2)))) (cGsWin (esG (.snd .v0)))) (.bool gMain))
            (.some (.fst (.fst (.snd (.snd .v1))))) (.fst (.snd .v2)))))
        (by es_no_ops) (fun _ _ _ => by fits_triv; split <;> trivial)
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
          have hO := hRr' _ _ hp.2; refine ⟨hO.1, hO.2.1, hO.2.2, fun e he => ?_⟩
          eval_env_proj at he; split_ifs at he
          · cases Option.some.inj he; exact hHdrEp _ hp.1.2.2
          · exact hp.1.1.2.2.2.2 e he)))) <~
      (by clear * - hj; dsimp only [prngBucketBstartRecv, prngBucketStepWork]; omega)

theorem prngBucketSplit_handle_core_sessOK {qep_c t0 j : ℕ} {tL : Option ℕ} {par gMain : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hqep : qep_c ≤ q + 4) (ht0 : t0 ≤ 2 * q + 8) (htH : healEpoch tL ≤ t0) (hj : j < q)
    (hSlot : SlotH) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (PrngReI hw64) PrngA) (idOf : Party → IdentityKey)
    (qVal : (fig8SrcQDFT ℓ Pt).denote) (hqPayload : PrngQueryPayloadOK ℓ n Pt qVal) :
    let B0 := B0_p; let M := PrngM idOf B0
    let R := redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 (qep_c + 1) maxForwardJumps tL par gMain t0
    SessOK (I := PrngReI hw64) w sEnc PrngA (PrngW hw64 hw192 hfin)
      (fun (ρ : Env [mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) prngBucketRedEsTy,
          fig8SrcQDFT ℓ Pt, .prod IdKey IdKey]) =>
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j) (PrngVpInv j j (j * maxForwardJumps))
          (prngRecOK ℓ (2 * q + 6)) (envHd ρ).1.1 ∧
        BucketHsOK (2 * q + 6) (j + 1) (envHd ρ).1.2.1 ∧
        (∀ e, (envHd ρ).2 = some e → e < 2 ^ 60) ∧
        envHd (envTl ρ) = qVal ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (pRC[hw64] (compilePureAuxComp M R.handle))
      (fun _ (y : ((fig8SrcRDFT ℓ Pt).prod
          (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) prngBucketRedEsTy)).denote) =>
        PrngRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1))
          (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
          (prngRecOK ℓ (2 * q + 6)) y.2.1.1 ∧
        BucketHsOK (2 * q + 6) (j + 2) y.2.1.2.1 ∧ (∀ e, y.2.2 = some e → e < 2 ^ 60))
      (prngBucketStepWork ℓ n q) := by
  intro B0 M R
  have hF : ∀ k, k < 2 ^ 64 → Fits w k := fun _ hk => fits_of_lt64 hw64 hk
  have htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w (3 + 1) ∧ Fits w (x + (3 + 1)) := fun x hx => by
    rw [hx] at htH; change x + 2 ≤ t0 at htH
    exact ⟨hF _ (by omega), hF _ (by norm_num), hF _ (by omega)⟩
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hSkEq : j * maxForwardJumps + maxForwardJumps = (j + 1) * maxForwardJumps :=
    (Nat.succ_mul j maxForwardJumps).symm
  have hops := prngOpCerts_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 hB0 hB hSlot
  have hSendHk := prngBucketSplitSendHooksStepSOK_opCap (q + 1) 4 (qep_c + 1) (2 * q + 6) (j + 1) j j
    (j * maxForwardJumps) tL par gMain t0
    (CtxOK := GsOK M.fSort (2 * q + 6) j B0 (2 * j + 1) bVp[j] (prngRecOK ℓ (2 * q + 6)))
    (hF 2 (by norm_num)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega))
    htLFit (by omega) (by omega) hops
  rw [hSkEq] at hSendHk
  have hRecvHk := prngBucketSplitRecvHooksStepSOK_opCap (q + 1) 4 (qep_c + 1) (2 * q + 6) j B0 (2 * j)
    (j + 1) j j (j * maxForwardJumps) tL par gMain t0 (hF 2 (by norm_num)) (hF _ (by omega))
    (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) htLFit (by omega) le_rfl hops
  rw [hSkEq] at hRecvHk
  have hStep := prngBucketSplit_handle_of (qep_c := qep_c) (t0 := t0) (j := j) (tL := tL)
    (par := par) (gMain := gMain) hw64 hq hqep hj idOf
    (A' := PrngA) (Wd' := PrngW hw64 hw192 hfin) M (RrOK := PrngRrOK ℓ n) (PsOK := PrngPsOK ℓ q)
    (fun _ hv => hv.tcur_le) (fun _ hc => hc.1) (fun _ _ _ _ _ hm hct => ⟨hm, hct⟩)
    hSendHk hRecvHk (prngRecvOpSOK_opCap hℓ (2 * q + 6) B0 hops)
    (fun {_} tE {_} _ htNo htFit =>
      bucketParPaperAuthCfgEC_injectFullE_sessOK (hw0 := pos_of_ge64 hw64) (A := PrngA)
        (Wd := PrngW hw64 hw192 hfin) (idOf := idOf) (B0 := B0) 4 tL par (hF 2 (by norm_num)) htLFit
        (pureAux_of_noOps (I := pTgt) (enc := sEnc) M tE htNo
          (fun ρ hp hρ => (htFit ρ hp hρ).1) (fun _ _ _ => trivial)))
    (fun haux hh hhdr => isHonestHdrPRNGBucketE_sessOK (hw0 := pos_of_ge64 hw64) (idOf := idOf) (B0 := B0)
      haux hh hhdr hops.eqT)
    (fun hh hctx hvp => (prngBucketRevealSplitC_sessOK (hw0 := pos_of_ge64 hw64) (A := PrngA)
      (Wd := PrngW hw64 hw192 hfin) (idOf := idOf) (B0 := B0) hw64 (2 * q + 6) (j + 1) tL par gMain
      (hF _ (by omega)) (fun x hx => (htLFit x hx).1) (Qvp := fun _ vp => bVp[j] vp)
      (fun _ _ hv => hv.tcur_le.trans (by omega : j ≤ 2 * q + 6)) hh hctx hvp
      (prngChalBnd_4200000 (pos_of_ge64 hw64) hw64 hw192 hPt hfin)).conseq (fun _ h => h)
      (fun _ _ _ hy => ⟨hSendHk.hs_mono _ hy.2, fun ps hEq =>
        (hy.1 ps hEq).elim fun _ h => prngReveal_to_psOK hq hj h.1 h.2⟩) le_rfl)
    (fun _ _ h => recvOutPost_imp_rr (I := pTgt) M hq h (PrngRrOK ℓ n) trivial
      (fun _ _ _ he hi hm => And.intro he (And.intro hi fun m h => (hm m h).2)))
  refine hStep.conseq (fun ρ hp => ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2⟩)
    (fun _ y _ hy => ⟨?_, hy.2.1, hy.2.2.1, hy.2.2.2⟩) le_rfl
  · rw [hp.2.2.2.1]; rcases qVal with (((((_ | _) | _) | _) | _) | _) <;> exact hqPayload
  · rcases y with ⟨(((((_ | _) | _) | _) | _) | _), _⟩ <;> exact hy.1

theorem prngBucketSplit_kitSessTriple {qep_c t0 xDI xDS xDF : ℕ} {tL : Option ℕ} {par gMain : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hqep : qep_c ≤ q + 4) (ht0 : t0 ≤ 2 * q + 8) (htH : healEpoch tL ≤ t0)
    (hSlot : SlotH) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (PrngReI hw64) PrngA) (idOf : Party → IdentityKey)
    (hxDI : prngBucketInitWork q ≤ xDI) (hxDS : prngBucketStepWork ℓ n q ≤ xDS) (hxDF : 0 ≤ xDF) :
    let B0 := B0_p; let M := PrngM idOf B0
    let R := redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 (qep_c + 1) maxForwardJumps tL par gMain t0
    KitSessTriple hw64 hw192 hfin (PrngQC hw64)
      (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
      (PrngBucketReach ℓ q Pt idOf) (outerDFQinOf Pt ℓ w n)
      (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r) q xDI xDS xDF := by
  intro B0 M R; have hF : ∀ k, k < 2 ^ 64 → Fits w k := fun _ hk => fits_of_lt64 hw64 hk
  have htLk : ∀ k, k ≤ 4 → ∀ x, tL = some x → Fits w x ∧ Fits w k ∧ Fits w (x + k) := fun k hk x hx => by
    rw [hx] at htH; change x + 2 ≤ t0 at htH
    exact ⟨hF _ (by omega), hF _ (by omega), hF _ (by omega)⟩
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hops := prngOpCerts_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 hB0 hB hSlot
  have hInitEs := initPRNGBucketHybridEStateC_sessOK (hw0 := pos_of_ge64 hw64) (A := PrngA)
    (Wd := PrngW hw64 hw192 hfin) (idOf := idOf) (B0 := B0) (q + 1) (3 + 1) tL par t0
    (hF 2 (by norm_num)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) (htLk 4 le_rfl)
    (RecOK := prngRecOK ℓ (2 * q + 6)) (2 * q + 6) B0 hops.toPrngBaseCerts
    (Γ := [.unit]) (bE := .bool false) (P := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h) ((liftReE_bool _ false) <~T le_rfl)
  refine { reachVal := fun k st hk hR => prngBucketReach_valFitsW hw64 hℓ hq hPt idOf k st hk hR,
           init := ?_, handle := ?_, fin := ?_ }
  · have hCoreInit : SessOK (I := PrngReI hw64) w sEnc PrngA (PrngW hw64 hw192 hfin)
        (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
        (pRC[hw64] (compilePureAuxComp M R.init))
        (fun _ y => GsOK (fSortCKA ℓ Pt) 0 0 B0 0 (PrngVpInv 0 0 0) (prngRecOK ℓ (2 * q + 6)) y.2.1.1 ∧
          BucketHsOK (2 * q + 6) 1 y.2.1.2.1 ∧ y.2.2 = none) (3250000 * (q + 1) + 33000000) := by
      dsimp only [R, redPRNGAuthDFPaperBucketSplitProg, redPRNGAuthDFPaperBucketSplitProgGen,
        compilePureAuxComp, compilePureAuxExpr, mapTy]
      refine (liftReC_bind_ok (Bk := 0) hInitEs ?_) <~ (by omega)
      rw [liftReC_ret_eq]
      exact (liftReE_pair (liftReE_unit _) (liftReE_pair (liftReE_var _ .zero) (liftReE_none _))).conseq
        (fun _ h => h)
        (fun ρ y hp hy => by rcases ρ with _ | ⟨_, _⟩; exact ⟨hy.2.1 ▸ hp.2.1, hy.2.1 ▸ hp.2.2, hy.2.2⟩)
        (Nat.zero_le 0)
    exact (ckaDFCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam pTgt (hw0 := pos_of_ge64 hw64)
      idOf M.opMacro M.sampMacro M.queryMacro R (Pin := fun _ => True)
      (Qout := fun y => PrngBucketReach ℓ q Pt idOf q y.2)
      (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam pTgt hw64 hw192 RAMMacros.none idOf hfin _)
      hCoreInit (fun _ hst => ⟨le_rfl, rfl,
        by dsimp only; rw [Nat.sub_self]; exact hst.1.mono (Nat.zero_le _) le_rfl le_rfl le_rfl (fun _ h => h),
        by dsimp only; rw [Nat.sub_self]; exact hst.2.1,
        fun _ he => by rw [hst.2.2] at he; exact nomatch he⟩)) <~
      ((by dsimp only [prngBucketInitWork]; omega : 560000 + _ ≤ prngBucketInitWork q).trans hxDI)
  · intro k hk qt hqt
    let j := q - (k + 1)
    have hj1 : q - k = j + 1 := by omega
    have hCoreH := prngBucketSplit_handle_core_sessOK (qep_c := qep_c) (t0 := t0) (j := j)
      (tL := tL) (par := par) (gMain := gMain) hw64 hw192 hℓ hq hqep ht0 htH (by omega) hSlot hPt hfin idOf
      (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt)) (outerDFQinOf_imp_prngQueryPayloadOK qt hqt)
    exact (ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam pTgt (hw0 := pos_of_ge64 hw64)
      idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun st => GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j) bVp[j] (prngRecOK ℓ (2 * q + 6)) st.1.1 ∧
        bHs[j] st.1.2.1 ∧ (∀ e, st.2 = some e → e < 2 ^ 60))
      (q := (fig8SmCodecDF ℓ Pt).qenc qt)
      (Qc := fun _ y => PrngRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1)) bVp[j + 1] (prngRecOK ℓ (2 * q + 6)) y.2.1.1 ∧
        bHs[j + 1] y.2.1.2.1 ∧ (∀ e, y.2.2 = some e → e < 2 ^ 60))
      (Qout := fun v => PrngBucketReach ℓ q Pt idOf k v.2 ∧
        (Fig8DFRMatch qt v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1))
      (hCoreH.conseq (fun _ ⟨⟨hGs, hHs, hWin⟩, hqenc, haux⟩ => ⟨hGs, hHs, hWin, hqenc, haux⟩)
        (fun _ _ _ h => h) le_rfl)
      (fun _ r _ _ ⟨hOut, hGs', hHs', hWin'⟩ =>
        ⟨⟨Nat.le_of_lt hk, rfl, by dsimp only; rw [hj1]; exact hGs', by dsimp only; rw [hj1]; exact hHs',
          hWin'⟩, prngRawOutOK_imp_match_and_outBound hq hPt qt r hOut⟩)).conseq
      (fun _ ⟨⟨_, haux, hGs, hHs, hWin⟩, hqenc⟩ => ⟨⟨hGs, hHs, hWin⟩, haux, hqenc⟩)
      (fun _ _ _ h => h) hxDS
  · intro _ _
    exact (ckaDFCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam pTgt (hw0 := pos_of_ge64 hw64)
      idOf M.opMacro M.sampMacro M.queryMacro R (Pst := fun _ => True) (Qout := fun _ => True)
      ((redPRNGBucketSplit_finish_sessOK (hw0 := pos_of_ge64 hw64) (A := PrngA)
        (Wd := PrngW hw64 hw192 hfin) (idOf := idOf) (B0 := B0) (q + 1) B0 1 4 (qep_c + 1)
        maxForwardJumps t0 tL par gMain (hF 2 (by norm_num)) (hF _ (by omega)) (hF _ (by omega))
        (htLk 3 (by decide))).conseq (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ hR => ⟨trivial, hR.2.1⟩) (fun _ _ _ h => h) hxDF

end ConcreteBucket

section Leaf58Exports

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ}

/-- **`DFPkgPrng` for clamped `B_prng_u`** at `(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`. -/
noncomputable def dfPkg_B_prng_u
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1))
    (par : Bool) (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u
        tL par t) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll _ _ := prng_hfin_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hLaw
  exact dfSimPkg_B_prng_u_of_kitTriple C K idA idB Dh encPt encT decT lam hWin hℓ
    (outerDF_qMaxFit hWin hℓ hW) hfin
    (prngSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)
    ((by dsimp only [prngBucketInitWork]; omega : 560000 ≤ prngBucketInitWork q).trans
      (prngBucketInitWork_le_outerDFXI ℓ q))
    tL htL par t ht
    (fun qep_c hqep _ htc gMain t0 ht0_le htH_le =>
      have htc' := Finset.mem_Ico.1 htc
      ⟨PrngBucketReach ℓ q Pt (idsOf idA idB),
        prngBucketSplit_kitSessTriple (qep_c := qep_c) (t0 := t0) (tL := tL) (par := par)
          (gMain := gMain) hWin.1 hWin.2 hℓ (by omega) hqep (by omega) htH_le
          (sessQueryMaxSlot_fits_headroom48 hWin hℓ hW) (ptLen_le_512_of_eq hPtF) hfin
          (idsOf idA idB) (prngBucketInitWork_le_outerDFXI ℓ q)
          (prngBucketStepWork_le_outerDFXS ℓ n q) (Nat.zero_le outerDFXF)⟩)

end Leaf58Exports

end Computational.Proofs.WordRAM.Session.OuterDFPrngBucketPkg
