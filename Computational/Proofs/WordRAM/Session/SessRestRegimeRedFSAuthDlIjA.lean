/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AutoSessRestRedFs  -- proof-setup: allow-public-import FsAnsPred, FsSiteD, FsSig, FsOO, Fs*Raw, fsMapSamp, and mkFsBundle appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire  -- proof-setup: allow-public-import PrimQueryBnd, FitsBytesHead, SubstSrcOK, isWireOnly, noOpExpr, and RouterQueryCert appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr  -- proof-setup: allow-public-import FsAuthWordFit appears in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK
import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks

/-!
# `#47 redFSAuth` Receive-Side Invariants, Pure & Monadic Part A (`Session/SessRestRegimeRedFSAuthDlIjA`)

**Not trusted.** Consolidated receive-side step budget (`FsAuthStepBudget`), `ValFitsW`-free
pure invariants (`VpInv`, `MbHsInv`, `GsInv`, `MsgOutOK`), pure `mkFsBundle` `SessOK` certs,
monadic `SubstSrcOK` Part A (`lookupMultiBucketFC`, `startRecv`, `vRecvStep1C`, `matchedBucket`,
`fsRecv_{cs_some,lfWin}_post`), and generic `compilePureAuxExpr` `eval`/`fits` lemmas.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses healedByE leN ltOptE maxAccGet maxAccSet maxN
  pGet pSet posTy senderOfE validGuessE)
open CryptoGames.SM.Construction (healEpoch)
open CryptoGames.SM.Engine (cGsEpoch cGsLeaks cGsMaxAcc cGsSetStP cGsSt cGsTL cGsTrans cGsTy
  cGsWin cInTransitE cRecCt cRecTy esMk esSetG esSetH esTy hdrCtEqE optNatLit optTEqE vRecvStep1C
  vpId vpMk vpRoot vpTcur vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif BV256 Comp Env Expr IdKey Iface Ops PlainT PtT Sig Ty
  UniformSamplerTag Var atomicFig8Ops atomicSig fsRecvStT fsaeadHeaderIface lctT lpubOfV lpubT)

namespace Computational.Proofs.WordRAM.Session.SessRestRegimeRedFSAuthDlIjA

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (
  fsMultiBucketAuthStartRecvC fsTransFilterBucketE fsTransFindBucketE hooksFSMultiBucketAuthC
  isHonestHdrMultiBucketE lookupMultiBucketFC mbHsBook mbHsCache mbHsGetBookAt mbHsLfWin mbHsMk
  mbHsSessionsTbl mbHsSetBookAt mbHsSetLfWin mbHsSetSessionsAt mbHsTableTbl postLeakBucketE
  regSessMultiBucketE sessionsAppendOneBucketE sessionsIdxOfBucketE sessionsLenBucketE
  validGuessBucketParAuthE)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.Fig8Atomic (eqEExpr eqPtExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnvFst exprWk1 fsMultiPureAuxBundle fsaeadMultiAtomicIface liftEnv1 liftEnvFst
  routerQueryMacro routerStTy toFsTag)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV)
open Computational.Proofs.WordRAM.Session.AutoSessRestRedFs (FsAnsPred FsCacheEntRaw FsGsRaw
  FsHsRaw FsOO FsRecRaw FsSig FsSiteD FsTransEntRaw FsVpRaw fsMapSamp liftReE_pureAux_op
  mkFsBundle pbaTableLookupE_ok sBind sCaseOpt sIte sRet sessionsAppendOneBucketE_ok
  sessionsIdxOfBucketE_ok sessionsLenBucketE_ok sessionsMemBucketE_ok)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length optPtBitsLe
  valFitsW_bv256)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_ret)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (eval_maxN exprFitsW_ltOptE
  exprFitsW_validGuessE foldr_filter_length_le foldr_filter_mem)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_add liftReE_and liftReE_bool
  liftReE_caseOpt liftReE_eqN liftReE_findB liftReE_fst liftReE_inl liftReE_inr liftReE_ite
  liftReE_letE liftReE_mulK liftReE_nat liftReE_none liftReE_not liftReE_pair liftReE_snd
  liftReE_some liftReE_sub liftReE_tget liftReE_var qFree_extract)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimQueryBnd
  aEnc_bv_len_bv256 aEnc_bv_len_u32 aEnc_plain_len ckaRecvExpr_ok encode_opt_bytes_le eqEExpr_ok
  eqMExpr_ok eqPtExpr_ok fits_mono fsInitRecvExpr_ok prngUpExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (exprOps_false_compilePureAuxExpr
  liftReE_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (env_get_succ env_get_zero
  exprFitsW_of_isWireOnly exprWork_of_noOpExpr isWireOnly isWireOnly_liftEnv1
  isWireOnly_liftEnvFst isWireOnly_renameM liftQFree_of_noOpExpr noOpExpr
  noOpExpr_compilePureAuxExpr noOpExpr_of_isWireOnly)
open Computational.Proofs.WordRAM.Session.RedFSAuthDlIjWire (EnvOfHenv SubstSrcOK.caseOpt_src
  SubstSrcOK.of_pre_le SubstSrcOK.ret_noOp SubstSrcOK.ret_src fsRecvExpr_of_primQueryBnd
  isWireOnly_wk_var0_snd)
open Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr (FsAuthWordFit
  fsAuthWordFit_of_bounds lookupMultiBucketFC_body_ok regSessMultiBucketE_mkFs_ok)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (encode_option_some_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (SubstSrcOK.query_router_noOp
  SubstSrcOK.sample_bv256_fsMulti fsMultiCodEq fsMultiDomEq trans_msg_bytes_le)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)

attribute [local irreducible]
  Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiSampMacro

/-! ## §1. Step Budget, Pure Invariants (`VpInv`, `MbHsInv`, `GsInv`), & `MsgOutOK` -/

/-- Consolidated word-width & byte-headroom bundle for `.dl` and `.ij` of
`redFSAuthMultiBucketProg`. -/
structure FsAuthStepBudget (w ℓ n q qep' : ℕ) (tL : Option ℕ) : Prop where
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hℓ : ℓ < 10 ^ 6
  wf : FsAuthWordFit ℓ w n q qep' tL
  headBig : FitsBytesHead w ℓ (2 * (n + 6 * ℓ + 2 ^ 24))

private theorem fitsBytesHead_mono {w ℓ a b : ℕ} (h : a ≤ b) (hb : FitsBytesHead w ℓ b) :
    FitsBytesHead w ℓ a :=
  fits_mono (Nat.mul_le_mul_left (16 * w) (by omega)) hb

theorem FsAuthStepBudget.headMsg {w ℓ n q qep' : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) : FitsBytesHead w ℓ (2 * (n + 6 * ℓ + 2 ^ 22)) :=
  fitsBytesHead_mono (by omega) hb.headBig

theorem FsAuthStepBudget.headWire {w ℓ n q qep' : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) :
    FitsBytesHead w ℓ (2 * ((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 80) :=
  fitsBytesHead_mono (by omega) hb.headBig

theorem FsAuthStepBudget.fitB0 {w ℓ n q qep' : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) :
    Fits w ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps + 2) :=
  fits_mono (Nat.add_le_add_right (Nat.add_le_add_right
    ((Nat.mul_le_mul_right _ (by omega)).trans (le_max_left _ _)) _) _) hb.wf.fitMaxAcc

/-- Derives `FsAuthStepBudget` directly from `#47 redFSAuth` `Fig8` slice hypotheses. -/
theorem fsAuthStepBudget_of_fig8 {w ℓ n qep q qep' : ℕ} {tL : Option ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep' : qep' ≤ q + 5) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1)) :
    FsAuthStepBudget w ℓ n q qep' tL := by
  have hHead := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
  have hwf := fsAuthWordFit_of_bounds hWin.1 hℓ hW hqep' htL
  have hw192 := hWin.2
  have hwn : 6144 * (w * n) ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
    calc 6144 * (w * n) = 2048 * w * 3 * n := by ring
      _ ≤ 2048 * (w + 1) * (q + 3) * (n + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 2048 (Nat.le_succ w)) (by omega)) (Nat.le_succ n)
  have hwℓ : w * ℓ ≤ 192 * 1000000 := Nat.mul_le_mul hw192 (by omega)
  have hwℓ32 : w * (ℓ / 32) ≤ 192 * 31250 := Nat.mul_le_mul hw192 (by omega)
  refine ⟨hWin.1, hw192, hℓ, hwf, ?_⟩
  unfold FitsBytesHead Fits
  have hexp : 16 * w * (2 * (n + 6 * ℓ + 2 ^ 24) + 2 * (ℓ / 32) + 256) =
      32 * (w * n) + 192 * (w * ℓ) + 32 * (w * (ℓ / 32)) + 536875008 * w := by ring
  omega

abbrev FsVpTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := mapTy (fSortCKA ℓ Pt) (FsVpRaw ℓ Pt)
abbrev FsHsTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := mapTy (fSortCKA ℓ Pt) (FsHsRaw ℓ Pt)
abbrev FsGsTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := mapTy (fSortCKA ℓ Pt) (FsGsRaw ℓ Pt)
abbrev FsRecTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := mapTy (fSortCKA ℓ Pt) (FsRecRaw ℓ Pt)

/-- Per-party `vp_ok` invariant decoupled into epoch ceiling `uEp` and skip ceiling `uSkip`. -/
@[expose] def VpInv {ℓ : ℕ} {Pt : Type} (q qep' uEp uSkip : ℕ)
    (vp : (FsVpTy ℓ Pt).denote) : Prop :=
  vp.2.2.2.2.2.2 ≤ uEp ∧
  (∀ ss, vp.2.2.1 = some (.inl ss) → ss.2 ≤ uEp) ∧
  (∀ sIdx, vp.2.2.1 = some (.inr sIdx) → sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
  (∀ e > vp.2.2.2.2.2.2, vp.2.2.2.1 e = none) ∧
  (∀ e sIdx, vp.2.2.2.1 e = some (.inr sIdx) → sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
  (∀ e rs, vp.2.2.2.1 e = some (.inl rs) →
    rs.2.1 ≤ uSkip * (maxForwardJumps + 1) ∧ rs.2.2.length ≤ uSkip * maxForwardJumps) ∧
  ((List.range (vp.2.2.2.2.2.2 + 1)).map fun e =>
    match vp.2.2.2.1 e with | some (.inl rs) => rs.2.2.length | _ => 0).sum ≤
    uSkip * maxForwardJumps

theorem VpInv.mono {ℓ : ℕ} {Pt : Type} {q qep' uEp₁ uEp₂ uSkip₁ uSkip₂ : ℕ}
    (hEp : uEp₁ ≤ uEp₂) (hSk : uSkip₁ ≤ uSkip₂) {vp : (FsVpTy ℓ Pt).denote}
    (h : VpInv q qep' uEp₁ uSkip₁ vp) : VpInv q qep' uEp₂ uSkip₂ vp :=
  let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  let hm1 := Nat.mul_le_mul_right (maxForwardJumps + 1) hSk
  let hm0 := Nat.mul_le_mul_right maxForwardJumps hSk
  ⟨h1.trans hEp, fun ss hs => (h2 ss hs).trans hEp, h3, h4, h5,
    fun e rs hrs => ⟨(h6 e rs hrs).1.trans hm1, (h6 e rs hrs).2.trans hm0⟩, h7.trans hm0⟩

/-- Single-point `List.Nodup` map-sum update bound. -/
theorem nodup_map_sum_update_le : ∀ (xs : List ℕ) (_hnd : xs.Nodup)
    (f g : ℕ → ℕ) (t0 δ : ℕ) (_heq : ∀ e, e ≠ t0 → g e ≤ f e) (_ht0 : g t0 ≤ f t0 + δ),
    (xs.map g).sum ≤ (xs.map f).sum + δ
  | [], _, _, _, _, _, _, _ => Nat.zero_le _
  | x :: tl, hnd, f, g, t0, δ, heq, ht0 => by
    obtain ⟨hx_not_mem, hnd_tl⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hxt : x = t0
    · subst hxt
      have htl_le : ∀ ys : List ℕ, x ∉ ys → (ys.map g).sum ≤ (ys.map f).sum := by
        intro ys; induction ys with
        | nil => intro _; exact le_rfl
        | cons y ys ih =>
          intro hnot
          have hys := ih fun hz => hnot (List.mem_cons_of_mem y hz)
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (heq y fun hyx => hnot (hyx ▸ List.mem_cons_self ..)) hys
      have := htl_le tl hx_not_mem; omega
    · have := nodup_map_sum_update_le tl hnd_tl f g t0 δ heq ht0
      have := heq x hxt; omega

/-- Pure hook-state invariant `MbHsInv` (decoupled from `ValFitsW`, which is recovered once
at the top-level `FsAuthReach` boundary via `sWithFitsConseq`). -/
structure MbHsInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (q qep' uTbl uSess uBk : ℕ) (h : (FsHsTy ℓ Pt).denote) : Prop where
  cache_ok : ∀ e ce sIdx, h.1 e = some ce → ce.2.2.2 = some sIdx →
    sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1
  tbl_len : ∀ e, (h.2.1 e).length ≤ uTbl + 1
  sess_len : ∀ e, (h.2.2.1 e).length ≤ uSess + 1
  book_ok : ∀ sIdx bk, h.2.2.2.1 sIdx = some bk →
    bk.2.1 ≤ uBk ∧ bk.2.2.length ≤ uBk ∧
    ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25

private theorem MbHsInv.toInit {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {q qep' uT uS uB : ℕ}
    {h : (FsHsTy ℓ Pt).denote} (hh : MbHsInv q qep' uT uS uB h) :
    RedFSAuthInitTrCr.MbHsInv (ℓ := ℓ) (Pt := Pt)
      ((q + 1) * (qep' + 2) + (q + 1) + 1) (uT + 1) (uS + 1) uB h :=
  ⟨hh.cache_ok, hh.tbl_len, hh.sess_len, hh.book_ok⟩

private theorem MbHsInv.ofInit {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {q qep' uT uS uB : ℕ}
    {h : (FsHsTy ℓ Pt).denote}
    (hh : RedFSAuthInitTrCr.MbHsInv (ℓ := ℓ) (Pt := Pt)
      ((q + 1) * (qep' + 2) + (q + 1) + 1) (uT + 1) (uS + 1) uB h) :
    MbHsInv q qep' uT uS uB h :=
  ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2⟩

theorem MbHsInv.mono {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {q qep' uT₁ uT₂ uS₁ uS₂ uB₁ uB₂ : ℕ} (hT : uT₁ ≤ uT₂) (hS : uS₁ ≤ uS₂) (hB : uB₁ ≤ uB₂)
    {h : (FsHsTy ℓ Pt).denote} (hh : MbHsInv q qep' uT₁ uS₁ uB₁ h) :
    MbHsInv q qep' uT₂ uS₂ uB₂ h where
  cache_ok := hh.cache_ok
  tbl_len e := (hh.tbl_len e).trans (Nat.add_le_add_right hT 1)
  sess_len e := (hh.sess_len e).trans (Nat.add_le_add_right hS 1)
  book_ok sIdx bk hbk := let ⟨b1, b2, b3⟩ := hh.book_ok sIdx bk hbk; ⟨b1.trans hB, b2.trans hB, b3⟩

/-- Pure engine game-state invariant `GsInv` (decoupled from `ValFitsW`). -/
structure GsInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (q qep' used : ℕ) (g : (FsGsTy ℓ Pt).denote) : Prop where
  vp_ok : ∀ vp, (vp = g.1.1 ∨ vp = g.1.2) → VpInv q qep' used used vp
  ep_le : g.2.2.2.1.1 ≤ qep' + 2 ∧ g.2.2.2.1.2 ≤ qep' + 2
  idx_le : g.2.2.2.2.1.1 ≤ used ∧ g.2.2.2.2.1.2 ≤ used
  tL_le : ∀ x, g.2.2.2.2.2.1 = some x → x ≤ qep' + 2
  trans_len : g.2.2.2.2.2.2.1.length ≤ used
  trans_ok : ∀ rec ∈ g.2.2.2.2.2.2.1,
    rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
    (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25
  chall_len : g.2.2.2.2.2.2.2.1.length ≤ used
  maxAcc_le : ∀ e,
    g.2.2.2.2.2.2.2.2.2.1.1 e ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
    g.2.2.2.2.2.2.2.2.2.1.2 e ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
  leaks_len : g.2.2.2.2.2.2.2.2.2.2.1.length ≤ used
  corrs_len : g.2.2.2.2.2.2.2.2.2.2.2.length ≤ used

theorem GsInv.mono {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {q qep' u₁ u₂ : ℕ} (hu : u₁ ≤ u₂) {g : (FsGsTy ℓ Pt).denote}
    (hg : GsInv q qep' u₁ g) : GsInv q qep' u₂ g where
  vp_ok vp hvp := (hg.vp_ok vp hvp).mono hu hu
  ep_le := hg.ep_le
  idx_le := ⟨hg.idx_le.1.trans hu, hg.idx_le.2.trans hu⟩
  tL_le := hg.tL_le
  trans_len := hg.trans_len.trans hu
  trans_ok rec hrec := let ⟨r1, r2, r3, r4⟩ := hg.trans_ok rec hrec; ⟨r1, r2.trans hu, r3, r4⟩
  chall_len := hg.chall_len.trans hu
  maxAcc_le := hg.maxAcc_le
  leaks_len := hg.leaks_len.trans hu
  corrs_len := hg.corrs_len.trans hu

/-- Unified output message bound across all 4 receive message sources. -/
@[expose] def MsgOutOK (ℓ n : ℕ) (Pt : Type) [BitCodec Pt]
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25

private theorem encode_lpubOfV_length {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) :
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) pv)).length =
      (BitCodec.encode pv.1).length + (BitCodec.encode pv.2.1).length +
      (BitCodec.encode (ReductionDsl.salt32OfV pv.2.2.1)).length +
      (BitCodec.encode pv.2.2.2).length := by
  rcases pv with ⟨pn, pq, sv, addrs⟩
  change (BitCodec.encode (pn, pq, ReductionDsl.salt32OfV sv, addrs)).length = _
  simp only [encode_prod_length]; omega

theorem msgOutOK_bytes_le {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ} (hm : MsgOutOK ℓ n Pt m) :
    m.1.2.1.length ≤ n + 6 * ℓ + 2 ^ 22 ∧ optBytesLen m.1.2.2.2 ≤ n + 6 * ℓ + 2 ^ 22 := by
  rcases m with ⟨⟨pn, pq, sv, addrs⟩, pl⟩
  unfold MsgOutOK at hm; rw [encode_prod_length, encode_lpubOfV_length] at hm; dsimp only at hm ⊢
  have hpq : (BitCodec.encode pq).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by omega
  have had : (BitCodec.encode addrs).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by omega
  have hc25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have hc22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  refine ⟨by rw [bv8List_encode_length, hc25] at hpq; rw [hc22]; omega, ?_⟩
  cases addrs with
  | none => simp [optBytesLen]
  | some a =>
    rw [encode_option_some_length, bv8List_encode_length, hc25] at had
    dsimp only [optBytesLen]; rw [hc22]; omega

theorem msgOutOK_of_bytes_sum {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote} {pl : Plain ℓ} {wLen : ℕ}
    (hsum : pv.2.1.length + optBytesLen pv.2.2.2 ≤ wLen + 8)
    (hwLen : 9 * wLen ≤ 2 * n + 36 * ℓ + 2 ^ 22) :
    MsgOutOK ℓ n Pt (pv, pl) := by
  rcases pv with ⟨pn, pq, sv, addrs⟩
  unfold MsgOutOK; rw [encode_prod_length, encode_lpubOfV_length]; dsimp only at hsum ⊢
  have hpl : (BitCodec.encode pl).length = 8 * ℓ := aEnc_plain_len (Pt := Pt) pl
  have hpn : (BitCodec.encode pn).length = 32 := aEnc_bv_len_u32 (ℓ := ℓ) (Pt := Pt) pn
  have hsv : (BitCodec.encode (ReductionDsl.salt32OfV sv)).length = 256 := by
    rw [encode_salt32OfV]; exact aEnc_bv_len_bv256 (ℓ := ℓ) (Pt := Pt) sv
  have hpq := bv8List_encode_length pq
  have had := encode_opt_bytes_le addrs
  have ho : OuterDFPrngOps.optBytesLen addrs = optBytesLen addrs := by cases addrs <;> rfl
  rw [ho] at had; rw [hpn, hpq, hsv, hpl]; omega

theorem msgOutOK_of_trans {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ}
    (hpm : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m.1, m.2)).length ≤ sessSendMaxF8 ℓ) :
    MsgOutOK ℓ n Pt m := by
  unfold MsgOutOK; dsimp only [sessSendMaxF8] at hpm; omega

/-- Eta-expanded `fsMultiPureAuxBundle` whose `.fSort` reduces directly to `fSortCKA ℓ Pt`. -/
abbrev fsBnd {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {idOf : Party → IdentityKey} (qep' qR B0 : ℕ) :
    PureAuxBundle (FsSig ℓ Pt) (atomicSig ℓ Pt) (FsOO ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).opMacro
  sampMacro := (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).sampMacro
  queryMacro := (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))).queryMacro

/-! ## §2. Pure `SessOK` Helpers on `mkFsBundle` -/

theorem env_var0 {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl

theorem env_var1 {S : Sig} {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: Γ)) :
    ρ.get (.succ .zero) = envHd (envTl ρ) := by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl

theorem isWireOnly_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      isWireOnly e = true → isWireOnly (compilePureAuxExpr M e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .none, _ | _, _, .bool _, _ => rfl
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .not a, h => isWireOnly_compilePureAuxExpr M a h
  | _, _, .pair a b, h | _, _, .and a b, h | _, _, .letE a b, h => by
      dsimp only [compilePureAuxExpr, isWireOnly] at h ⊢; rw [Bool.and_eq_true] at h ⊢
      exact ⟨isWireOnly_compilePureAuxExpr M a h.1, isWireOnly_compilePureAuxExpr M b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h => by
      dsimp only [compilePureAuxExpr, isWireOnly] at h ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at h ⊢
      exact ⟨⟨isWireOnly_compilePureAuxExpr M a h.1.1, isWireOnly_compilePureAuxExpr M b h.1.2⟩,
        isWireOnly_compilePureAuxExpr M c h.2⟩
  | _, _, .nat _, h | _, _, .nil, h | _, _, .op _ _, h | _, _, .mulK _ _, h
  | _, _, .divK _ _, h | _, _, .modK _ _, h | _, _, .len _, h | _, _, .tconst _, h
  | _, _, .add _ _, h | _, _, .sub _ _, h | _, _, .lt _ _, h | _, _, .eqN _ _, h
  | _, _, .cons _ _, h | _, _, .take _ _, h | _, _, .appendL _ _ _, h
  | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h | _, _, .mapB _ _ _, h
  | _, _, .tget _ _, h | _, _, .foldrB _ _ _ _, h | _, _, .tset _ _ _, h => nomatch h

section PureBundleCerts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
  {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}

local notation "AFO" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FO(" B0 ")" => FsOO ℓ Pt C Dh encPt encT idOf lam B0
local notation "MCtx" => mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey)
local notation "SOK" => SessOK w (aEnc ℓ Pt) Ans Wd
local notation "LReE" => liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0

omit [SampleableType Pt] in
theorem exprFitsW_compile_wire {S₁ : Sig} {O₁ : Ops S₁}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {auxT : Ty (atomicSig ℓ Pt)} (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ AFO I₁ I₂ auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (he : isWireOnly e = true)
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) ρ :=
  exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (isWireOnly_compilePureAuxExpr M e he) ρ

theorem fsPureAux_of_noOps {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ AFO I₁ I₂ auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (e : Expr O₁ Γ t) {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    (hno : ExprOps (fun _ => False) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :
    SOK P (LReE (compilePureAuxExpr M e)) Q 0 :=
  liftReE_of_noOps (compilePureAuxExpr M e) (exprOps_false_compilePureAuxExpr M e hno) hfit hpost

section MkFsBundleOps

variable {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
  {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
  {sampM : (s : I₁.smp.Samp) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
  {queryM : (g : I₁.Tag) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}

local notation "MkB(" B0 ")" => mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM

private theorem sAtomWire {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Q : Env Δ → t.denote → Prop}
    (e : Expr AFO Δ t) (he : isWireOnly e = true) (hQ : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    SOK P (LReE e) Q 0 :=
  SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ (noOpExpr_of_isWireOnly e he))
    (fun ρ _ _ => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) e he ρ) (fun ρ hp _ => hQ ρ hp)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ (noOpExpr_of_isWireOnly e he) ρ))

private theorem sWire {B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    {P : Env (MCtx Γ) → Prop} {t : Ty (FsSig ℓ Pt)}
    {Q : Env (MCtx Γ) → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    (e : Expr (FO(B0)) Γ t) (he : isWireOnly e = true)
    (hQ : ∀ ρ, P ρ → Q ρ ((compilePureAuxExpr (MkB(B0)) e).eval ρ)) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) e)) Q 0 := by
  let M := MkB(B0)
  exact SessOK.liftRe_ret _
    (liftQFree_of_noOpExpr _ (noOpExpr_compilePureAuxExpr M e (noOpExpr_of_isWireOnly e he)))
    (fun ρ _ _ => exprFitsW_compile_wire M e he ρ) (fun ρ hp _ => hQ ρ hp)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _
      (noOpExpr_compilePureAuxExpr M e (noOpExpr_of_isWireOnly e he)) ρ))

private theorem wireExpr_ok {B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    {P : Env (MCtx Γ) → Prop} {t : Ty (FsSig ℓ Pt)}
    (e : Expr (FO(B0)) Γ t) (he : isWireOnly e = true) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) e)) (fun _ _ => True) 0 :=
  sWire e he (fun _ _ => trivial)

private theorem eqE_fs_ok {n q qep' : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd) :
    SOK (fun ρe : Env [.prod lctT lctT, .prod IdKey IdKey] =>
        (envHd ρe).1.2.1.1.length ≤ 2 ^ 24 ∧ (envHd ρe).2.2.1.1.length ≤ n + 6 * ℓ + 2 ^ 24)
      (LReE (eqEExpr ℓ Pt C Dh encPt encT lam)) (fun _ _ => True) 370000000 :=
  (eqEExpr_ok (A := Ans) hb.hw64 qb (mB := 2 ^ 24) (hB := n + 6 * ℓ + 2 ^ 24)
    (fun _ ⟨h1, h2⟩ => ⟨(Nat.min_le_left _ _).trans h1, by omega, h2⟩) hb.headBig).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by
      have hd : 2 ^ 24 / w ≤ 2 ^ 24 / 64 := Nat.div_le_div_left hb.hw64 (by norm_num)
      have hc : (2 : ℕ) ^ 24 / 64 = 262144 := by norm_num
      rw [hc] at hd; omega)

private theorem eqE_pre_of_enc {n q qep' : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) {bs1 bs2 : Bytes}
    (h1 : (BitCodec.encode bs1).length ≤ 48 * ℓ + 2 ^ 25)
    (h2 : bs2.length ≤ n + 4 * ℓ + 2 ^ 20) :
    bs1.length ≤ 2 ^ 24 ∧ bs2.length ≤ n + 6 * ℓ + 2 ^ 24 := by
  rw [bv8List_encode_length] at h1; have := hb.hℓ; omega

private theorem sok_t {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Q : Env Δ → t.denote → Prop} {c} {B : ℕ}
    (h : SOK P c Q B) : SOK P c (fun _ _ => True) B :=
  h.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

private theorem sok_tle {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Q : Env Δ → t.denote → Prop} {c} {B B' : ℕ}
    (h : SOK P c Q B) (hB : B ≤ B') : SOK P c (fun _ _ => True) B' :=
  h.conseq (fun _ h => h) (fun _ _ _ _ => trivial) hB

private theorem fsHdrCtEqE_ok {B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop}
    {c₁ c₂ : Expr (FO(B0)) Γ (.prod (.prod .nat (.opt (.base .t))) (.base .ct))}
    {Q₁ Q₂ : Env (MCtx Γ) →
      (mapTy (fSortCKA ℓ Pt) (.prod (.prod .nat (.opt (.base .t))) (.base .ct) : Ty (FsSig ℓ Pt))).denote → Prop}
    {B_eqT B_eqE : ℕ} {EqEPre : (lctT (ℓ := ℓ) (Pt := Pt)).denote → (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    (h₁ : SOK P (LReE (compilePureAuxExpr (MkB(B0)) c₁)) Q₁ 0)
    (h₂ : SOK P (LReE (compilePureAuxExpr (MkB(B0)) c₂)) Q₂ 0)
    (hpreE : ∀ ρ a b, P ρ → Q₁ ρ a → Q₂ ρ b → EqEPre a.2 b.2)
    (heqT : SOK (fun _ : Env [.prod PtT PtT, .prod IdKey IdKey] => True)
      (LReE (eqPtExpr ℓ Pt C Dh encPt encT lam)) (fun _ _ => True) B_eqT)
    (heqE : SOK (fun ρ : Env [.prod lctT lctT, .prod IdKey IdKey] => EqEPre (envHd ρ).1 (envHd ρ).2)
      (LReE (eqEExpr ℓ Pt C Dh encPt encT lam)) (fun _ _ => True) B_eqE) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) (hdrCtEqE c₁ c₂))) (fun _ _ => True) (B_eqT + B_eqE) := by
  let M := MkB(B0)
  let hct : Ty (FsSig ℓ Pt) := .prod (.prod .nat (.opt (.base .t))) (.base .ct)
  let P₁ : Env (MCtx (.prod hct hct :: Γ)) → Prop := fun ρ' =>
    P (envTl ρ') ∧ Q₁ (envTl ρ') (envHd ρ').1 ∧ Q₂ (envTl ρ') (envHd ρ').2
  refine sok_tle (liftReE_letE (Qb := fun _ _ => True) (liftReE_pair h₁ h₂) ?_) (Nat.zero_add _).le
  have hEqN : SOK P₁ (LReE (compilePureAuxExpr M (.eqN (.fst (.fst (.fst .v0))) (.fst (.fst (.snd .v0))))))
      (fun _ _ => True) 0 :=
    sok_tle (liftReE_eqN (wireExpr_ok (.fst (.fst (.fst .v0))) rfl)
      (wireExpr_ok (.fst (.fst (.snd .v0))) rfl)) (Nat.zero_add _).le
  let tTy : Ty (FsSig ℓ Pt) := .base .t
  let Γ₂ := MCtx (.prod (.opt tTy) (.opt tTy) :: .prod hct hct :: Γ)
  have hOpT : SOK (fun _ : Env (MCtx (tTy :: tTy :: .prod (.opt tTy) (.opt tTy) :: .prod hct hct :: Γ)) => True)
      (LReE (compilePureAuxExpr M (Expr.op (O := FO(B0)) CKAOp.eqT (.pair .v1 .v0)))) (fun _ _ => True) B_eqT :=
    sok_tle (liftReE_pureAux_op M CKAOp.eqT (wireExpr_ok (.pair .v1 .v0) rfl)
      (Pop := fun _ => True) (fun _ _ _ _ => trivial) heqT) (Nat.zero_add _).le
  have hOptT : SOK P₁ (LReE (compilePureAuxExpr M (optTEqE (.snd (.fst (.fst .v0))) (.snd (.fst (.snd .v0))) :
        Expr (FO(B0)) (.prod hct hct :: Γ) .bool))) (fun _ _ => True) B_eqT :=
    sok_tle (liftReE_letE (Qb := fun _ _ => True) (wireExpr_ok (.pair (.snd (.fst (.fst .v0))) (.snd (.fst (.snd .v0)))) rfl)
      ((liftReE_caseOpt (wireExpr_ok (P := fun _ : Env Γ₂ => True) (.fst .v0) rfl)
        (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
        (sok_tle (wireExpr_ok (.caseOpt (.snd .v0) (.bool true) (.bool false)) rfl) (Nat.zero_le _))
        (sok_tle (liftReE_caseOpt (wireExpr_ok (.snd .v1) rfl) (Qa := fun _ _ => True) (fun _ _ _ _ => trivial)
          (sok_tle (liftReE_bool _ false) (Nat.zero_le _))
          (hOpT.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)) (Nat.zero_add _).le)).conseq
        (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_add _).le)) (Nat.zero_add _).le
  have hE := sok_tle (liftReE_pureAux_op M CKAOp.eqE (P := P₁)
    (a := (.pair (.snd (.fst .v0)) (.snd (.snd .v0)) : Expr (FO(B0)) (.prod hct hct :: Γ) (.prod (.base .ct) (.base .ct))))
    (sWire (Γ := .prod hct hct :: Γ) (.pair (.snd (.fst .v0)) (.snd (.snd .v0))) rfl
      (Q := fun ρ' p => p = ((envHd ρ').1.2, (envHd ρ').2.2)) (fun ρ' _ => by cases ρ'; rfl))
    (Pop := fun ρe => EqEPre (envHd ρe).1 (envHd ρe).2)
    (fun ρ' p hp hpe => by rcases ρ' with _ | ⟨⟨a, b⟩, ρ⟩; rw [hpe]; exact hpreE ρ a b hp.1 hp.2.1 hp.2.2)
    heqE) (Nat.zero_add _).le
  exact sok_tle (liftReE_and (liftReE_and hEqN hOptT) hE) (by omega)

private theorem regSessMultiBucketE_ok {n q qep' B0 uTbl uSess uBk Bik : ℕ} {gMain : Bool}
    {tL : Option ℕ} (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop}
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (tE : Expr (FO(B0)) Γ .nat) (ikE : Expr (FO(B0)) Γ (.base .i))
    (hh : SOK P (LReE (compilePureAuxExpr (MkB(B0)) hE)) (fun _ hv => MbHsInv q qep' uTbl uSess uBk hv) 0)
    (ht : SOK P (LReE (compilePureAuxExpr (MkB(B0)) tE)) (fun _ tv => tv ≤ qep' + 1) 0)
    (hik : SOK P (LReE (compilePureAuxExpr (MkB(B0)) ikE)) (fun _ _ => True) Bik) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) (regSessMultiBucketE (q + 1) gMain tL hE tE ikE)))
      (fun _ (out : ℕ × (FsHsTy ℓ Pt).denote) =>
        out.1 ≤ (q + 1) * (qep' + 2) + (q + 1) + 1 ∧ MbHsInv q qep' uTbl (uSess + 1) uBk out.2)
      (Bik + 2 * ((q + 1) * qb.qPtEq)) :=
  (regSessMultiBucketE_mkFs_ok (idOf := idOf) (Ans := Ans) (Wd := Wd) hb.hw64 qb q qep' B0 (q + 1) Bik
    gMain tL le_rfl hb.wf.fitL1 hb.wf.fitTH (sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1)
    (tblCap := uTbl + 1) (sessCap := uSess + 1) (bkCap := uBk) le_rfl hb.wf.fitSIdx sampM queryM hE tE ikE
    (hh.conseq (fun _ h => h) (fun _ _ _ h => h.toInit) le_rfl)
    (ht.conseq (fun _ h => h) (fun _ _ _ h => Nat.le_succ_of_le h) le_rfl) hik).conseq
    (fun _ h => h) (fun _ _ _ ⟨h1, h2⟩ => ⟨h1, MbHsInv.ofInit h2⟩) (le_of_eq (by rw [Nat.mul_assoc]))

/-- `isHonestHdrMultiBucketE hE hdrE` on `mkFsBundle`: charges `qb.qPtEq`. -/
theorem isHonestHdrMultiBucketE_ok {B0 : ℕ}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop}
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (hdrE : Expr (FO(B0)) Γ (.prod .nat (.opt (.base .t))))
    (hh : SOK P (LReE (compilePureAuxExpr (MkB(B0)) hE)) (fun _ _ => True) 0)
    (hhdr : SOK P (LReE (compilePureAuxExpr (MkB(B0)) hdrE)) (fun _ _ => True) 0) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) (isHonestHdrMultiBucketE hE hdrE)))
      (fun _ _ => True) qb.qPtEq := by
  let M := MkB(B0); let tTy : Ty (FsSig ℓ Pt) := .base .t
  let tupTy : Ty (FsSig ℓ Pt) := .prod (FsHsRaw ℓ Pt) (.prod .nat (.opt tTy))
  let P₁ : Env (MCtx (tupTy :: Γ)) → Prop := fun ρ' => P (envTl ρ')
  let P₂ : Env (MCtx (tTy :: tupTy :: Γ)) → Prop := fun ρ'' => P₁ (envTl ρ'')
  let P₃ : Env (MCtx (FsCacheEntRaw ℓ Pt :: tTy :: tupTy :: Γ)) → Prop := fun ρ''' => P₂ (envTl ρ''')
  have hOp : SOK P₃ (LReE (compilePureAuxExpr M (Expr.op (O := FO(B0)) CKAOp.eqT (.pair (.fst .v0) .v1) :
        Expr (FO(B0)) (FsCacheEntRaw ℓ Pt :: tTy :: tupTy :: Γ) .bool))) (fun _ _ => True) qb.qPtEq :=
    sok_tle (liftReE_pureAux_op M CKAOp.eqT
      (a := (.pair (.fst .v0) .v1 : Expr (FO(B0)) (FsCacheEntRaw ℓ Pt :: tTy :: tupTy :: Γ) (.prod tTy tTy)))
      (wireExpr_ok (.pair (.fst .v0) .v1) rfl) (Pop := fun _ => True) (fun _ _ _ _ => trivial)
      (eqPtExpr_ok qb _)) (Nat.zero_add _).le
  have hTget : SOK P₂ (LReE (.tget (.fst (.fst (.var (.succ .zero)))) (.fst (.snd (.var (.succ .zero))))))
      (fun _ _ => True) 0 :=
    sok_tle (liftReE_tget (sAtomWire (.fst (.fst (.var (.succ .zero)))) rfl (Q := fun _ _ => True) fun _ _ => trivial)
      (sAtomWire (.fst (.snd (.var (.succ .zero)))) rfl (Q := fun _ _ => True) fun _ _ => trivial)) (Nat.zero_add _).le
  have hSomeTn : SOK P₂ (LReE (.caseOpt (.tget (.fst (.fst (.var (.succ .zero)))) (.fst (.snd (.var (.succ .zero)))))
        (.bool false) (compilePureAuxExpr M (Expr.op (O := FO(B0)) CKAOp.eqT (.pair (.fst .v0) .v1) :
            Expr (FO(B0)) (FsCacheEntRaw ℓ Pt :: tTy :: tupTy :: Γ) .bool)))) (fun _ _ => True) qb.qPtEq :=
    sok_tle (liftReE_caseOpt hTget
      (Qa := fun _ _ => True) (fun _ _ _ _ => trivial) (sok_tle (liftReE_bool _ false) (Nat.zero_le _))
      (hOp.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)) (by omega)
  exact sok_tle (liftReE_letE (Qb := fun _ _ => True) (liftReE_pair hh hhdr)
    ((liftReE_caseOpt (wireExpr_ok (.snd (.snd .v0)) rfl) (Qa := fun _ _ => True)
      (fun _ _ _ _ => trivial) (sok_tle (liftReE_bool _ false) (Nat.zero_le _))
      (hSomeTn.conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h.1) (fun _ _ _ _ => trivial) (by omega))) (Nat.zero_add _).le

private theorem fsTransFindBucketE_ok {n q qep' B0 uBk : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop}
    (trE : Expr (FO(B0)) Γ (.list (FsTransEntRaw ℓ Pt)))
    (hcE : Expr (FO(B0)) Γ (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))
    (htr : SOK P (LReE (compilePureAuxExpr (MkB(B0)) trE))
      (fun _ (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        l.length ≤ uBk ∧ ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) 0)
    (hhc : SOK P (LReE (compilePureAuxExpr (MkB(B0)) hcE))
      (fun _ (hc : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        hc.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20) 0) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) (fsTransFindBucketE (q + 1) trE hcE)))
      (fun _ _ => True) (uBk * (qb.qPtEq + 370000000)) := by
  let trEntTy : Ty (FsSig ℓ Pt) := FsTransEntRaw ℓ Pt
  let hctTy : Ty (FsSig ℓ Pt) := .prod (.prod .nat (.opt (.base .t))) (.base .ct)
  let P₁ : Env (MCtx (.prod (.list trEntTy) hctTy :: Γ)) → Prop := fun ρ' =>
    P (envTl ρ') ∧ ((envHd ρ').1.length ≤ uBk ∧
      ∀ te ∈ (envHd ρ').1, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) ∧
    (envHd ρ').2.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20
  let Elem : Env (MCtx (.prod (.list trEntTy) hctTy :: Γ)) → (mapTy (fSortCKA ℓ Pt) trEntTy).denote → Prop :=
    fun _ te => (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25
  let P₂ : Env (MCtx (trEntTy :: .prod (.list trEntTy) hctTy :: Γ)) → Prop :=
    fun ρ'' => P₁ (envTl ρ'') ∧ Elem (envTl ρ'') (envHd ρ'')
  have hList : SOK P₁ (LReE (.fst (.var .zero)))
      (fun ρ' l => (l.take (q + 1)).length ≤ uBk ∧ ∀ te ∈ l.take (q + 1), Elem ρ' te) 0 :=
    sAtomWire (.fst (.var .zero)) rfl fun ρ' hp => by
      cases ρ'
      exact ⟨by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hp.2.1.1,
        fun te hte => hp.2.1.2 te (List.mem_of_mem_take hte)⟩
  have hPred := fsHdrCtEqE_ok (sampM := sampM) (queryM := queryM) (P := P₂)
    (EqEPre := fun c1 c2 => c1.2.1.1.length ≤ 2 ^ 24 ∧ c2.2.1.1.length ≤ n + 6 * ℓ + 2 ^ 24)
    (c₁ := (.snd .v0 : Expr (FO(B0)) (trEntTy :: .prod (.list trEntTy) hctTy :: Γ) hctTy))
    (c₂ := (.snd .v1 : Expr (FO(B0)) (trEntTy :: .prod (.list trEntTy) hctTy :: Γ) hctTy))
    (sWire (Γ := trEntTy :: .prod (.list trEntTy) hctTy :: Γ) (.snd .v0) rfl
      (Q := fun ρ'' v => v = (envHd ρ'').2) fun ρ'' _ => by cases ρ''; rfl)
    (sWire (Γ := trEntTy :: .prod (.list trEntTy) hctTy :: Γ) (.snd .v1) rfl
      (Q := fun ρ'' v => v = (envHd (envTl ρ'')).2) fun ρ'' _ => by
        rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
    (fun _ _ _ hp ha hb' => by subst ha hb'; exact eqE_pre_of_enc hb hp.2 hp.1.2.2)
    (eqPtExpr_ok qb _) (eqE_fs_ok (Ans := Ans) hb qb)
  exact sok_tle (liftReE_letE (Qb := fun _ _ => True) (liftReE_pair htr hhc)
    (sok_tle (liftReE_findB (q + 1) uBk hb.wf.fitL hList hPred) (Nat.zero_add _).le)) (Nat.zero_add _).le

/-- `cInTransitE (q + 1) sE qpE cE` under `GsInv`: charges `used * (qb.qPtEq + 370000000)`. -/
theorem cInTransitE_fs_ok {n q qep' B0 used : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop}
    (sE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt)) (qpE : Expr (FO(B0)) Γ .bool)
    (cE : Expr (FO(B0)) Γ (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))
    (hs : SOK P (LReE (compilePureAuxExpr (MkB(B0)) sE)) (fun _ g => GsInv q qep' used g) 0)
    (hqp : SOK P (LReE (compilePureAuxExpr (MkB(B0)) qpE)) (fun _ _ => True) 0)
    (hc : SOK P (LReE (compilePureAuxExpr (MkB(B0)) cE))
      (fun _ (cval : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) =>
        cval.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20) 0) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) (cInTransitE (q + 1) sE qpE cE)))
      (fun _ y => ∀ rec : (FsRecTy ℓ Pt).denote, y = some rec →
        rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
        (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
      (used * (qb.qPtEq + 370000000)) := by
  let recSrcTy : Ty (FsSig ℓ Pt) := FsRecRaw ℓ Pt
  let hctTy : Ty (FsSig ℓ Pt) := .prod (.prod .nat (.opt (.base .t))) (.base .ct)
  let P₁ : Env (MCtx (.prod (FsGsRaw ℓ Pt) (.prod .bool hctTy) :: Γ)) → Prop := fun ρ' =>
    P (envTl ρ') ∧ GsInv q qep' used (envHd ρ').1 ∧ True ∧ (envHd ρ').2.2.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20
  let Elem : (FsRecTy ℓ Pt).denote → Prop := fun rec =>
    rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ used ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
    (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25
  let P₂ : Env (MCtx (recSrcTy :: .prod (FsGsRaw ℓ Pt) (.prod .bool hctTy) :: Γ)) → Prop :=
    fun ρ'' => P₁ (envTl ρ'') ∧ Elem (envHd ρ'')
  have hTrans : SOK P₁ (LReE (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero))))))))))
      (fun _ l => (l.take (q + 1)).length ≤ used ∧ ∀ rec ∈ l.take (q + 1), Elem rec) 0 :=
    sAtomWire (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.var .zero))))))))) rfl fun ρ' hp => by
      cases ρ'
      exact ⟨by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hp.2.1.trans_len,
        fun rec hrec => hp.2.1.trans_ok rec (List.mem_of_mem_take hrec)⟩
  have hBool : SOK P₂ (LReE (compilePureAuxExpr (MkB(B0))
      (.ite (.fst (.fst .v0)) (.fst (.snd .v1)) (.not (.fst (.snd .v1)))))) (fun _ _ => True) 0 :=
    fsPureAux_of_noOps (MkB(B0)) (.ite (.fst (.fst .v0)) (.fst (.snd .v1)) (.not (.fst (.snd .v1))))
      ⟨trivial, trivial, trivial⟩ (fun _ _ _ => ⟨trivial, by split_ifs <;> trivial⟩) (fun _ _ _ => trivial)
  have hCt := fsHdrCtEqE_ok (sampM := sampM) (queryM := queryM) (P := P₂)
    (EqEPre := fun c1 c2 => c1.2.1.1.length ≤ 2 ^ 24 ∧ c2.2.1.1.length ≤ n + 6 * ℓ + 2 ^ 24)
    (c₁ := (cRecCt .v0 : Expr (FO(B0)) (recSrcTy :: .prod (FsGsRaw ℓ Pt) (.prod .bool hctTy) :: Γ) hctTy))
    (c₂ := (.snd (.snd .v1) : Expr (FO(B0)) (recSrcTy :: .prod (FsGsRaw ℓ Pt) (.prod .bool hctTy) :: Γ) hctTy))
    (sWire (Γ := recSrcTy :: .prod (FsGsRaw ℓ Pt) (.prod .bool hctTy) :: Γ) (cRecCt .v0) rfl
      (Q := fun ρ'' v => v = (envHd ρ'').2.2) fun ρ'' _ => by cases ρ''; rfl)
    (sWire (Γ := recSrcTy :: .prod (FsGsRaw ℓ Pt) (.prod .bool hctTy) :: Γ) (.snd (.snd .v1)) rfl
      (Q := fun ρ'' v => v = (envHd (envTl ρ'')).2.2) fun ρ'' _ => by
        rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
    (fun _ _ _ hp ha hb' => by subst ha hb'; exact eqE_pre_of_enc hb hp.2.2.2.2 hp.1.2.2.2)
    (eqPtExpr_ok qb _) (eqE_fs_ok (Ans := Ans) hb qb)
  have hLet := liftReE_letE (Qb := fun _ y => ∀ rec, y = some rec → Elem rec)
    (liftReE_pair hs (liftReE_pair hqp hc))
    ((liftReE_findB (q + 1) used hb.wf.fitL hTrans (sok_tle (liftReE_and hBool hCt) (Nat.zero_add _).le)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le)
  exact hLet.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `CKAOp.ckaReceive` on `mkFsBundle`: charges `max qb.qPtBase qb.qPtDh`. -/
theorem ckaReceiveOp_ok {B0 : ℕ} (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop}
    (γE : Expr (FO(B0)) Γ (.base .γ)) (tnE : Expr (FO(B0)) Γ (.base .t))
    (hγ : SOK P (LReE (compilePureAuxExpr (MkB(B0)) γE)) (fun _ _ => True) 0)
    (htn : SOK P (LReE (compilePureAuxExpr (MkB(B0)) tnE)) (fun _ _ => True) 0) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) (.op CKAOp.ckaReceive (.pair γE tnE))))
      (fun _ _ => True) (max qb.qPtBase qb.qPtDh) :=
  sok_tle (liftReE_pureAux_op (MkB(B0)) CKAOp.ckaReceive (a := .pair γE tnE)
    (sok_t (liftReE_pair hγ htn)) (Pop := fun _ => True) (fun _ _ _ _ => trivial)
    (ckaRecvExpr_ok hw64 hPt qb _)) (Nat.zero_add _).le

/-- `CKAOp.prngUp` on `mkFsBundle`: charges `Bik + (qb.qExtractPrf + qb.qRootExpand)`. -/
theorem prngUpOp_ok {B0 Bik : ℕ} (hw64 : 64 ≤ w)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop}
    (σE : Expr (FO(B0)) Γ (.base .sig)) (ikE : Expr (FO(B0)) Γ (.base .i))
    (hσ : SOK P (LReE (compilePureAuxExpr (MkB(B0)) σE)) (fun _ _ => True) 0)
    (hik : SOK P (LReE (compilePureAuxExpr (MkB(B0)) ikE)) (fun _ _ => True) Bik) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) (.op CKAOp.prngUp (.pair σE ikE))))
      (fun _ _ => True) (Bik + (qb.qExtractPrf + qb.qRootExpand)) :=
  sok_t (liftReE_pureAux_op (MkB(B0)) CKAOp.prngUp (a := .pair σE ikE)
    (sok_tle (liftReE_pair hσ hik) (Nat.zero_add _).le) (Pop := fun _ => True)
    (fun _ _ _ _ => trivial) (prngUpExpr_ok hw64 qb _))

/-- `CKAOp.fsInitReceiver` on `mkFsBundle`: charges `Bk`, returning `rs` with `rs.2.1 = 0 ∧ rs.2.2 = []`. -/
theorem fsInitRecvOp_ok {B0 Bk : ℕ} (hw64 : 64 ≤ w)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop} (kE : Expr (FO(B0)) Γ (.base .k))
    (hk : SOK P (LReE (compilePureAuxExpr (MkB(B0)) kE)) (fun _ _ => True) Bk) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) (.op CKAOp.fsInitReceiver kE)))
      (fun _ (s : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => s.2.1 = 0 ∧ s.2.2 = []) Bk :=
  (liftReE_pureAux_op (MkB(B0)) CKAOp.fsInitReceiver (a := kE) hk
    (Pop := fun _ => True) (fun _ _ _ _ => trivial) (fsInitRecvExpr_ok hw64 _)).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, hs⟩ => hs) (Nat.add_zero _).le

/-- `CKAOp.fsReceive B0` on `mkFsBundle`. -/
theorem fsReceiveOp_ok {n q qep' B0 used : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (hB0Eq : B0 = (q + 1) * (maxForwardJumps + 1))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop}
    (rsE : Expr (FO(B0)) Γ (.base .rs)) (hdrE : Expr (FO(B0)) Γ (.prod .nat (.opt (.base .t))))
    (eE : Expr (FO(B0)) Γ (.base .ct))
    (hrs : SOK P (LReE (compilePureAuxExpr (MkB(B0)) rsE))
      (fun ρ (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
        rs = (compilePureAuxExpr (MkB(B0)) rsE).eval ρ ∧ rs.2.1 ≤ used * (maxForwardJumps + 1)) 0)
    (hhdr : SOK P (LReE (compilePureAuxExpr (MkB(B0)) hdrE)) (fun _ _ => True) 0)
    (he : SOK P (LReE (compilePureAuxExpr (MkB(B0)) eE))
      (fun _ (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ct.2.1.1.length ≤ (2 * n + 36 * ℓ + 2 ^ 22) / 9) 0) :
    let M := MkB(B0)
    SOK P (LReE (compilePureAuxExpr M (.op (CKAOp.fsReceive B0) (.pair rsE (.pair hdrE eE)))))
      (fun ρ (res : Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ×
          (ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)))) =>
        ∀ rs' i' mOut, res = some (rs', (i', mOut)) →
          rs'.2.1 ≤ (used + 1) * (maxForwardJumps + 1) ∧
          rs'.2.2.length ≤ ((compilePureAuxExpr M rsE).eval ρ).2.2.length + maxForwardJumps ∧
          i' ≤ B0 ∧ MsgOutOK ℓ n Pt mOut)
      (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (((2 * n + 36 * ℓ + 2 ^ 22) / 9) / 32)) +
        1377 * ((((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 8) / w) +
        (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (((2 * n + 36 * ℓ + 2 ^ 22) / 9) + 8) +
        25001 * (2 * qb.qHmac1 + 20000) +
        qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 650000) := by
  intro M; let wLen := (2 * n + 36 * ℓ + 2 ^ 22) / 9
  have hB0 : Fits w B0 := fits_mono (by rw [hB0Eq]; omega) hb.fitB0
  have hB01 : Fits w (B0 + 1) := fits_mono (by rw [hB0Eq]; omega) hb.fitB0
  have hB0Skip : Fits w (B0 + maxForwardJumps) := fits_mono (by rw [hB0Eq]; omega) hb.fitB0
  have hOp := fsRecvExpr_of_primQueryBnd (A := Ans) hb.hw64 hb.hw192 qb B0 B0 wLen hB0 hB01 hB0 hb.headWire
  exact (liftReE_pureAux_op M (CKAOp.fsReceive B0) (a := .pair rsE (.pair hdrE eE))
    ((liftReE_pair hrs (liftReE_pair hhdr he)).conseq (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (by omega))
    (Pop := fun ρe => let (rs, hdr, (_, wsc)) := envHd ρe
      Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
      wsc.1.1.length ≤ wLen ∧ optPtBitsLe 768 hdr.2)
    (fun _ ⟨rs, hdr, _⟩ _ ⟨⟨_, hrsLe⟩, _, hctLe⟩ =>
      ⟨fits_mono (by
          change rs.2.1 ≤ used * (maxForwardJumps + 1) at hrsLe
          have h1 : rs.2.1 + maxForwardJumps + 1 ≤ (used + 1) * (maxForwardJumps + 1) := by
            rw [Nat.add_one_mul]; exact Nat.add_le_add_right hrsLe (maxForwardJumps + 1)
          have h2 : (used + 1) * (maxForwardJumps + 1) ≤ (q + 1) * (maxForwardJumps + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          exact h1.trans (h2.trans (by omega))) hb.fitB0,
       hB0Skip, hctLe, match hdr.2 with | none => trivial | some p => hPt p⟩) hOp).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨rs, _, ct⟩, ⟨⟨hrsEq, hrsLe⟩, _, hctLe⟩, hpost⟩ rs' i' ⟨pub, m⟩ hres => by
      change rs.2.1 ≤ used * (maxForwardJumps + 1) at hrsLe
      obtain ⟨h1, h2, h3, h4⟩ := hpost rs' i' pub m hres
      change rs'.2.1 ≤ rs.2.1 + maxForwardJumps + 1 at h1
      change rs'.2.2.length ≤ min B0 rs.2.2.length + maxForwardJumps at h2
      change pub.2.1.length + optBytesLen pub.2.2.2 ≤ ct.2.1.1.length + 8 at h4
      exact ⟨by rw [Nat.add_one_mul]; exact h1.trans (Nat.add_le_add_right hrsLe (maxForwardJumps + 1)),
        hrsEq ▸ h2.trans (Nat.add_le_add_right (Nat.min_le_right B0 rs.2.2.length) maxForwardJumps),
        h3, msgOutOK_of_bytes_sum (wLen := wLen) (h4.trans (Nat.add_le_add_right hctLe 8)) (Nat.mul_div_le _ 9)⟩)
    (Nat.zero_add _).le

/-- `fsTransFilterBucketE (q + 1) trE dropE` on `mkFsBundle`. -/
theorem fsTransFilterBucketE_ok {n q qep' B0 uBk Bdrop : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop}
    (trE : Expr (FO(B0)) Γ (.list (FsTransEntRaw ℓ Pt))) (dropE : Expr (FO(B0)) Γ .nat)
    (htr : SOK P (LReE (compilePureAuxExpr (MkB(B0)) trE))
      (fun _ (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        l.length ≤ uBk ∧ ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) 0)
    (hdrop : SOK P (LReE (compilePureAuxExpr (MkB(B0)) dropE)) (fun _ _ => True) Bdrop) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) (fsTransFilterBucketE (q + 1) trE dropE)))
      (fun _ (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        l.length ≤ uBk ∧ ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) Bdrop := by
  let M := MkB(B0); let trEntTy : Ty (FsSig ℓ Pt) := FsTransEntRaw ℓ Pt
  let P₁ : Env (MCtx (.prod (.list trEntTy) .nat :: Γ)) → Prop := fun ρ' =>
    P (envTl ρ') ∧ ((envHd ρ').1.length ≤ uBk ∧
      ∀ te ∈ (envHd ρ').1, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) ∧ True
  have hBody : SOK P₁ (LReE (compilePureAuxExpr M (Expr.foldrB (q + 1) (.fst .v0) .nil
        (.ite (.not (.eqN (.fst .v0) (.snd .v2))) (.cons .v0 .v1) .v1) :
        Expr (FO(B0)) (.prod (.list trEntTy) .nat :: Γ) (.list trEntTy))))
      (fun _ (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        l.length ≤ uBk ∧ ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25) 0 :=
    fsPureAux_of_noOps M _ (by simp [ExprOps, Expr.v0, Expr.v1, Expr.v2])
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨⟨trs0, drop0⟩, _⟩
        refine ⟨hb.wf.fitL, trivial, trivial, fun j _ _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩
        split_ifs
        · refine ⟨trivial, trivial, fits_mono (Nat.succ_le_succ ((foldr_filter_length_le
            (fun (x : (mapTy (fSortCKA ℓ Pt) trEntTy).denote) (_ : List _) => !decide (x.1 = drop0))
            (List.drop (j + 1) (trs0.take (q + 1)))).trans (by simp only [List.length_drop, List.length_take]; omega)))
            hb.wf.fitL1⟩
        · exact trivial)
      (fun ρ' hp _ => by
        rcases ρ' with _ | ⟨⟨trs0, drop0⟩, _⟩
        let pred : (mapTy (fSortCKA ℓ Pt) trEntTy).denote → List (mapTy (fSortCKA ℓ Pt) trEntTy).denote → Bool :=
          fun x _ => !decide (x.1 = drop0)
        exact ⟨(foldr_filter_length_le pred (trs0.take (q + 1))).trans
            (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans hp.2.1.1),
          fun te hte => hp.2.1.2 te (List.mem_of_mem_take (foldr_filter_mem pred (trs0.take (q + 1)) hte))⟩)
  exact (liftReE_letE (Qb := fun _ (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
      l.length ≤ uBk ∧ ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
    (liftReE_pair htr hdrop) hBody).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem startRecv_honest_ok {q qep' B0 uTbl uSess uBk : ℕ}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop}
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (tE : Expr (FO(B0)) Γ .nat) (tnE : Expr (FO(B0)) Γ (.base .t))
    (hh : SOK P (LReE (compilePureAuxExpr (MkB(B0)) hE)) (fun _ hv => MbHsInv q qep' uTbl uSess uBk hv) 0)
    (ht : SOK P (LReE (compilePureAuxExpr (MkB(B0)) tE)) (fun _ _ => True) 0)
    (htnWire : isWireOnly tnE = true) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0))
        (.caseOpt (.tget (mbHsCache hE) tE) .none
          (.ite (.op (O := FO(B0)) CKAOp.eqT (.pair (.fst .v0) (tnE.renameM (fun _ v => Var.succ v))))
            (.some (.snd .v0)) .none))))
      (fun _ (optEnt : Option (BitVec 256 × BitVec 256 × Option ℕ)) =>
        ∀ ent sIdx, optEnt = some ent → ent.2.2 = some sIdx →
          sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) qb.qPtEq := by
  let M := MkB(B0); let cEntTy : Ty (FsSig ℓ Pt) := FsCacheEntRaw ℓ Pt
  let Qent := fun (optEnt : Option (BitVec 256 × BitVec 256 × Option ℕ)) =>
    ∀ ent sIdx, optEnt = some ent → ent.2.2 = some sIdx → sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1
  have hLookup := (liftReE_tget (liftReE_fst hh) ht).conseq
    (Q' := fun _ (ce? : Option (Pt × BitVec 256 × BitVec 256 × Option ℕ)) =>
      ∀ ce sIdx, ce? = some ce → ce.2.2.2 = some sIdx → sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
    (fun _ h => h)
    (fun _ ce? _ ⟨tbl, tv, ⟨hv, hhInv, htbl⟩, _, hce⟩ ce sIdx h1 h2 => by
      subst htbl; rw [hce] at h1; exact hhInv.cache_ok tv ce sIdx h1 h2) le_rfl
  let P₁ : Env (MCtx (cEntTy :: Γ)) → Prop := fun ρ' =>
    P (envTl ρ') ∧ ∀ sIdx, (envHd ρ').2.2.2 = some sIdx → sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1
  have hEqT : SOK P₁ (LReE (compilePureAuxExpr M
        (.op CKAOp.eqT (.pair (.fst .v0) (tnE.renameM (fun _ v => Var.succ v)))))) (fun _ _ => True) qb.qPtEq :=
    sok_tle (liftReE_pureAux_op M CKAOp.eqT (a := .pair (.fst .v0) (tnE.renameM (fun _ v => Var.succ v)))
      (sok_t (liftReE_pair (wireExpr_ok (.fst .v0) rfl) (wireExpr_ok _ ((isWireOnly_renameM _ tnE).trans htnWire))))
      (Pop := fun _ => True) (fun _ _ _ _ => trivial) (eqPtExpr_ok qb _)) (Nat.zero_add _).le
  have hSomeEnt : SOK P₁ (LReE (.some (.snd (.var .zero)))) (fun _ => Qent) 0 :=
    sAtomWire (.some (.snd (.var .zero))) rfl fun ρ' hp _ sIdx ha hb' => by cases ρ'; cases ha; exact hp.2 sIdx hb'
  have hNoneEnt : ∀ {Γ' : List (Ty (FsSig ℓ Pt))} {P' : Env (MCtx Γ') → Prop},
      SOK P' (LReE (.none (t := .prod BV256 (.prod BV256 (.opt .nat))))) (fun _ => Qent) 0 := fun {_ _} =>
    sAtomWire (.none (t := .prod BV256 (.prod BV256 (.opt .nat)))) rfl fun _ _ _ _ h => nomatch h
  exact (liftReE_caseOpt hLookup
    (Qa := fun _ (ce : Pt × BitVec 256 × BitVec 256 × Option ℕ) =>
      ∀ sIdx, ce.2.2.2 = some sIdx → sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
    (fun _ ce _ hce sIdx hs => hce ce sIdx rfl hs)
    (hNoneEnt.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _))
    ((liftReE_ite hEqT hSomeEnt hNoneEnt).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- `CKAOp.eqM` on `mkFsBundle` for `deliverEC`'s final `eqOut` check. -/
theorem eqMOp_deliver_ok {n q qep' B0 : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : Env (MCtx Γ) → Prop}
    (m1E m2E : Expr (FO(B0)) Γ (.base .msg))
    (hm1 : SOK P (LReE (compilePureAuxExpr (MkB(B0)) m1E))
      (fun _ (m1 : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) => MsgOutOK ℓ n Pt m1) 0)
    (hm2 : SOK P (LReE (compilePureAuxExpr (MkB(B0)) m2E))
      (fun _ (m2 : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) =>
        (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) m2.1, m2.2)).length ≤ sessSendMaxF8 ℓ) 0) :
    SOK P (LReE (compilePureAuxExpr (MkB(B0)) (.op CKAOp.eqM (.pair m1E m2E))))
      (fun _ _ => True) (1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000) := by
  have hOp := eqMExpr_ok (A := Ans) hb.hw64 qb
    (P := fun ρe : Env [.prod (.prod lpubT PlainT) (.prod lpubT PlainT), .prod IdKey IdKey] =>
      MsgOutOK ℓ n Pt (envHd ρe).1 ∧
      (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (envHd ρe).2.1, (envHd ρe).2.2)).length ≤ sessSendMaxF8 ℓ)
    (mB := 8 * ℓ + 2 ^ 18) (hB := n + 6 * ℓ + 2 ^ 22)
    (fun ρe ⟨h1, h2⟩ => by
      obtain ⟨h1pq, h1ad⟩ := msgOutOK_bytes_le h1; obtain ⟨h2pq, h2ad⟩ := trans_msg_bytes_le h2
      have mpq := (Nat.min_le_right (envHd ρe).1.1.2.1.length _).trans h2pq
      have mad := (Nat.min_le_right (optBytesLen (envHd ρe).1.1.2.2.2) _).trans h2ad
      have ho1 : OuterDFPrngOps.optBytesLen (envHd ρe).1.1.2.2.2 = optBytesLen (envHd ρe).1.1.2.2.2 := by
        cases (envHd ρe).1.1.2.2.2 <;> rfl
      have ho2 : OuterDFPrngOps.optBytesLen (envHd ρe).2.1.2.2.2 = optBytesLen (envHd ρe).2.1.2.2.2 := by
        cases (envHd ρe).2.1.2.2.2 <;> rfl
      dsimp only; rw [ho1, ho2]; exact ⟨by omega, h1pq, by omega, h1ad, by omega⟩) hb.headMsg
  exact sok_tle (liftReE_pureAux_op (MkB(B0)) CKAOp.eqM (a := .pair m1E m2E)
    ((liftReE_pair hm1 hm2).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl)
    (fun _ _ _ h => h) hOp) (Nat.zero_add _).le

end MkFsBundleOps

/-- Converts any `SessOK` goal on `fsBnd` into `mkFsBundle` with opaque `sampM`/`queryM`. -/
theorem on_mkFsBundle {qep' qR B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : Env (MCtx Γ) → Prop} {Q : Env (MCtx Γ) → (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    {B : ℕ} (e : Expr (FO(B0)) Γ t)
    (h : ∀ {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁} {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
        (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
        (queryM : (g : I₁.Tag) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.cod g))),
      SOK P (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) e)) Q B) :
    SOK P (LReE (compilePureAuxExpr (fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) qep' qR B0) e)) Q B := h _ _

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem on_mkFsBundle_expr {qep' qR B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (e : Expr (FO(B0)) Γ t) (Pr : Expr AFO (MCtx Γ) (mapTy (fSortCKA ℓ Pt) t) → Prop)
    (h : ∀ {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁} {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
        (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
        (queryM : (g : I₁.Tag) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.cod g))),
      Pr (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) e)) :
    Pr (compilePureAuxExpr (fsBnd (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (lam := lam) qep' qR B0) e) := h _ _

end PureBundleCerts

/-! ## §3. Monadic `SubstSrcOK` Part A (`lookupMultiBucketFC`, `startRecv`, `vRecvStep1C`) -/

theorem isWireOnly_exprWk1 {S : Sig} {O : Ops S} {a t : Ty S} {Δ : List (Ty S)}
    {rExpr : Expr O Δ t} (hr : isWireOnly rExpr = true) :
    isWireOnly (exprWk1 (a := a) rExpr) = true := (isWireOnly_renameM _ rExpr).trans hr

theorem env_cons_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := (env_get_zero _).trans (envHd_cons _ _)

theorem env_cons_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ b) : (Env.cons x ρ).get (.succ v) = ρ.get v :=
  (env_get_succ _ _).trans (congrArg (Env.get · v) (envTl_cons _ _))

section MonadicCerts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
  {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0}

local notation "AFO" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FO(" B0 ")" => FsOO ℓ Pt C Dh encPt encT idOf lam B0
local notation "MCtx" => mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey)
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

omit [BitCodec Pt] in
theorem compilePureAuxExpr_mkFsBundle_eq {qep' qR B0 : ℕ}
    {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁} {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryM : (g : I₁.Tag) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)} (e : Expr (FO(B0)) Γ t) :
    compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 (I₁ := I₁) (I₂ := I₂) sampM queryM) e =
      compilePureAuxExpr (Bnd(qep', qR, B0)) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih => dsimp only [compilePureAuxExpr]; rw [ih]; rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => dsimp only [compilePureAuxExpr]; rw [ih]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb => dsimp only [compilePureAuxExpr]; rw [iha, ihb]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => dsimp only [compilePureAuxExpr]; rw [iha, ihb, ihc]

theorem sessOK_noOp_const {qep' qR B0 : ℕ}
    {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁} {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryM : (g : I₁.Tag) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    {P : Env Δ → Prop} {Q : (mapTy (fSortCKA ℓ Pt) t).denote → Prop}
    (e : Expr (FO(B0)) Γ t) (heNo : noOpExpr e = true)
    (heFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) (evalEnvMap envMap ρ) →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) e) (evalEnvMap envMap ρ))
    (hePost : ∀ ρ, P ρ → Q ((compilePureAuxExpr (Bnd(qep', qR, B0)) e).eval (evalEnvMap envMap ρ))) :
    SOK (fun ρ₀ => ∃ ρ, P ρ ∧ ρ₀ = evalEnvMap envMap ρ)
      (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) e)) (fun _ v => Q v) 0 := by
  let M₀ := mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM
  have hCompEq := compilePureAuxExpr_mkFsBundle_eq (qep' := qep') (qR := qR) sampM queryM e
  exact SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ (noOpExpr_compilePureAuxExpr M₀ e heNo))
    (fun _ ⟨ρ, hp, hEq⟩ hρ₀ => by rw [hCompEq, hEq]; exact heFit ρ hp (hEq ▸ hρ₀))
    (fun _ ⟨ρ, hp, hEq⟩ _ => by rw [hCompEq, hEq]; exact hePost ρ hp)
    (fun ρ₀ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ (noOpExpr_compilePureAuxExpr M₀ e heNo) ρ₀))

private theorem lookupMultiBucketFC_ok {n q qep' qR B0 sIdx uTbl uSess uBk Bik Bbv : ℕ}
    {stage la : Bool} {tL : Option ℕ} (hb : FsAuthStepBudget w ℓ n q qep' tL) (huTbl : uTbl ≤ q)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    {rExpr : Expr AFO Δ (routerStTy ℓ Pt)} {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) (hr : isWireOnly rExpr = true)
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (tE : Expr (FO(B0)) Γ .nat) (ikE : Expr (FO(B0)) Γ (.base .i))
    (hhNo : noOpExpr hE = true) (htNo : noOpExpr tE = true)
    (hhFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) (evalEnvMap envMap ρ) →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) hE) (evalEnvMap envMap ρ))
    (htFit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) (evalEnvMap envMap ρ) →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) tE) (evalEnvMap envMap ρ))
    (hhInv : ∀ ρ, P ρ →
      MbHsInv q qep' uTbl uSess uBk ((compilePureAuxExpr (Bnd(qep', qR, B0)) hE).eval (evalEnvMap envMap ρ)))
    (hik : ∀ {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁} {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
        (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
        (queryM : (g : I₁.Tag) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
            (mapTy (fSortCKA ℓ Pt) (I₁.cod g))),
      SOK (fun ρ₀ => ∃ ρ, P ρ ∧ ρ₀ = evalEnvMap envMap ρ)
        (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) ikE)) (fun _ _ => True) Bik) :
    SSOK (Bnd(qep', qR, B0)) (MSamp(qep', qR, B0)) (RQImpl(stage, la, sIdx, qR)) envMap rExpr P
      (lookupMultiBucketFC (q + 1) hE tE ikE)
      (fun ρ (y : (BitVec 256 × (FsHsTy ℓ Pt).denote) × (routerStTy ℓ Pt).denote) =>
        MbHsInv q qep' (uTbl + 1) uSess uBk y.1.2 ∧ y.2 = rExpr.eval ρ)
      (Bik + ((q + 1) * qb.qPtEq + Bbv)) := by
  let M := Bnd(qep', qR, B0)
  have hRet0 : SSOK M (MSamp(qep', qR, B0)) (RQImpl(stage, la, sIdx, qR)) envMap rExpr P
      (.ret (.pair hE (.pair tE ikE)))
      (fun ρ (v : ((FsHsTy ℓ Pt).denote × (ℕ × Pt)) × (routerStTy ℓ Pt).denote) =>
        MbHsInv q qep' uTbl uSess uBk v.1.1 ∧ v.2 = rExpr.eval ρ) Bik :=
    SubstSrcOK.ret_src henv hr (P₀ := fun ρ₀ => ∃ ρ, P ρ ∧ ρ₀ = evalEnvMap envMap ρ)
      (Q₀ := fun _ (tup : (FsHsTy ℓ Pt).denote × (ℕ × Pt)) => MbHsInv q qep' uTbl uSess uBk tup.1)
      (on_mkFsBundle (.pair hE (.pair tE ikE)) fun sampM queryM =>
        (liftReE_pair
          (sessOK_noOp_const (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
            (qep' := qep') (qR := qR) sampM queryM hE hhNo hhFit hhInv)
          (liftReE_pair (sessOK_noOp_const (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
              (qep' := qep') (qR := qR) (Q := fun _ => True) sampM queryM tE htNo htFit (fun _ _ => trivial))
            (hik sampM queryM))).conseq (fun _ h => h) (fun _ _ _ h => h.1) (by omega))
      (fun ρ hp => ⟨ρ, hp, rfl⟩) (fun _ _ _ h => ⟨h, rfl⟩)
  dsimp only [lookupMultiBucketFC]
  refine SubstSrcOK.bind _ hRet0
    ((lookupMultiBucketFC_body_ok (idOf := idOf) (Ans := Ans) (Wd := Wd) hb.hw64 qb hBv
      stage la sIdx qep' qR B0 (q + 1) hb.wf.fitL
      (sIdxCap := (q + 1) * (qep' + 2) + (q + 1) + 1) (tblCap := uTbl + 1)
      (sessCap := uSess + 1) (bkCap := uBk) (fits_mono (by omega) hb.wf.fitL1) envMap henv
      (rTarget := fun ρ1 => rExpr.eval (envTl ρ1))
      (fun _ h => ⟨h.2.1.toInit, h.2.2⟩)).conseq (fun _ h => h)
      (fun _ _ _ ⟨h1, h2⟩ => ⟨MbHsInv.ofInit h1, h2⟩) le_rfl)

theorem query_router_fsBnd {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv QPre QPost qB) (g : FSHdrTag) (u : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃v⦄, Var (MCtx Γ) v → Expr AFO Δ v) (rExpr : Expr AFO Δ (routerStTy ℓ Pt))
    (e : Expr (FO(B0)) Γ ((CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))).dom g))
    {P : Env Δ → Prop} {Q : Env Δ → _ → Prop}
    (henv : ∀ ⦃v⦄ (x : Var _ v), isWireOnly (envMap x) = true) (heW : isWireOnly e = true) (hr : isWireOnly rExpr = true)
    (hPre : ∀ ρ, P ρ →
      QPre g u (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g))
        ((compilePureAuxExpr (Bnd(qep', qR, B0)) e).eval (evalEnvMap envMap ρ))) ∧ RInv u (rExpr.eval ρ))
    (hPost : ∀ ρ y, P ρ →
      QPost g u (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g))
          ((compilePureAuxExpr (Bnd(qep', qR, B0)) e).eval (evalEnvMap envMap ρ)))
        (cast (congrArg Ty.denote (fsMultiCodEq ℓ Pt g)) y.1) → RInv (u + 1) y.2 → Q ρ y) :
    SSOK (Bnd(qep', qR, B0)) (MSamp(qep', qR, B0)) (RQImpl(stage, la, sIdx, qR))
      (Γ := Γ) envMap rExpr P (.query g e) Q (qB g) :=
  SubstSrcOK.query_router_noOp hc g u (Γ := Γ) envMap rExpr e
    (fun _ x => noOpExpr_of_isWireOnly _ (henv x)) (noOpExpr_of_isWireOnly _ heW) (noOpExpr_of_isWireOnly _ hr)
    (fun ρ _ => ⟨fun _ x => exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ (henv x) ρ,
      exprFitsW_compile_wire (Bnd(qep', qR, B0)) e heW (evalEnvMap envMap ρ),
      exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ hr ρ⟩) hPre hPost

theorem noOpExpr_validGuessE_tL {S : Sig} {O : Ops S} {Γ : List (Ty S)}
    (Δ : ℕ) (tL : Option ℕ) (tE : Expr O Γ .nat) (ht : noOpExpr tE = true) :
    noOpExpr (validGuessE Δ (optNatLit tL) tE) = true := by
  cases tL <;> simp [validGuessE, healedByE, optNatLit, leN, Expr.v0, Expr.v1, noOpExpr, ht]

theorem exprFitsW_validGuessE_tL {n q qep' qR B0 : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) {Γ : List (Ty (FsSig ℓ Pt))}
    (tE : Expr (FO(B0)) Γ .nat) (ht : isWireOnly tE = true) (ρ : Env (MCtx Γ)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) (validGuessE 3 (optNatLit tL) tE)) ρ := by
  have htFit := exprFitsW_compile_wire (w := w) (Bnd(qep', qR, B0)) tE ht ρ
  cases htL : tL with
  | none => exact exprFitsW_validGuessE trivial htFit (fun _ h => nomatch h)
  | some x =>
    have hx5 := hb.wf.fitTL x htL
    exact exprFitsW_validGuessE (fits_mono (by omega) hx5) htFit fun y hy => by
      change some x = some y at hy; cases hy; exact ⟨hb.wf.fit3, fits_mono (by omega) hx5⟩

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
theorem noOpExpr_postLeakBucketE {qep' qR B0 : ℕ} (tL : Option ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} (ctxE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt)) (hctx : isWireOnly ctxE = true) :
    have _ := (qep', qR); noOpExpr (postLeakBucketE tL ctxE) = true := by
  have hc := noOpExpr_of_isWireOnly ctxE hctx
  cases tL <;> simp [postLeakBucketE, cGsTL, ltOptE, optNatLit, Expr.v0, Expr.v1, noOpExpr, hc]

theorem exprFitsW_postLeakBucketE {n q qep' qR B0 : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) {Γ : List (Ty (FsSig ℓ Pt))}
    (ctxE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt)) (hctx : isWireOnly ctxE = true) (ρ : Env (MCtx Γ)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) (postLeakBucketE tL ctxE)) ρ := by
  refine ⟨exprFitsW_compile_wire (w := w) (Bnd(qep', qR, B0)) (cGsTL ctxE) hctx ρ, ?_⟩
  cases (compilePureAuxExpr (Bnd(qep', qR, B0)) (cGsTL ctxE)).eval ρ with
  | none => exact trivial
  | some _ => cases htL : tL with
    | none => exact exprFitsW_ltOptE trivial trivial
    | some x => exact exprFitsW_ltOptE (fits_mono (by omega) (hb.wf.fitTL x htL)) trivial

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
theorem noOpExpr_validGuessBucketParAuthE {qep' qR B0 : ℕ} (tL : Option ℕ) (par : Bool)
    {Γ : List (Ty (FsSig ℓ Pt))} (tE : Expr (FO(B0)) Γ .nat) (ht : noOpExpr tE = true) :
    have _ := (qep', qR); noOpExpr (validGuessBucketParAuthE 1 tL par tE) = true := by
  simp only [validGuessBucketParAuthE, noOpExpr, Bool.and_eq_true]
  exact ⟨noOpExpr_validGuessE_tL 3 tL tE ht, by cases par <;> simp [senderOfE, noOpExpr, ht]⟩

theorem exprFitsW_validGuessBucketParAuthE {n q qep' qR B0 : ℕ} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (par : Bool) {Γ : List (Ty (FsSig ℓ Pt))}
    (tE : Expr (FO(B0)) Γ .nat) (ht : isWireOnly tE = true) (ρ : Env (MCtx Γ)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) (validGuessBucketParAuthE 1 tL par tE)) ρ := by
  refine ⟨exprFitsW_validGuessE_tL hb tE ht ρ, trivial, ?_⟩
  cases par <;> exact ⟨⟨hb.wf.fit2, exprFitsW_compile_wire (w := w) (Bnd(qep', qR, B0)) tE ht ρ⟩, hb.wf.fit1⟩

/-- Budget of `fsMultiBucketAuthStartRecvC` (and `vRecvStep1C`). -/
abbrev startRecvBudget {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0} (q Bbv : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd) : ℕ :=
  qb.qPtEq + 5 * max qb.qPtBase qb.qPtDh + 2 * (qb.qExtractPrf + qb.qRootExpand) +
    5 * ((q + 1) * qb.qPtEq) + Bbv

private abbrev RsvOutOK {ℓ : ℕ} {Pt : Type} (q qep' : ℕ)
    (rsv : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ) : Prop :=
  (∀ rs, rsv = .inl rs → rs.2.1 = 0 ∧ rs.2.2 = []) ∧
  (∀ sIdx', rsv = .inr sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)

private abbrev StartRecvTupTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (FsHsRaw ℓ Pt) (.prod (FsGsRaw ℓ Pt) (.prod .nat (.prod (.base .γ) (.prod (.base .sig) (.base .t)))))

private abbrev StartRecvRetTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (.opt (.opt (.prod (.base .γ) (.prod (.base .sig) (.sum (.base .rs) .nat))))) (FsHsRaw ℓ Pt)

private theorem startRecv_mkSome {q qep' used : ℕ} {Δ' : List (Ty (atomicSig ℓ Pt))}
    {P₀ : Env Δ' → Prop} {Bγ Bσ Brsv Bh Btot : ℕ}
    {eγ : Expr AFO Δ' (mapTy (fSortCKA ℓ Pt) (.base CryptoGames.CKA.CKASort.γ : Ty (FsSig ℓ Pt)))}
    {eσ : Expr AFO Δ' (mapTy (fSortCKA ℓ Pt) (.base CryptoGames.CKA.CKASort.sig : Ty (FsSig ℓ Pt)))}
    {ersv : Expr AFO Δ' (mapTy (fSortCKA ℓ Pt) (.sum (.base CryptoGames.CKA.CKASort.rs) .nat : Ty (FsSig ℓ Pt)))}
    {eh : Expr AFO Δ' (FsHsTy ℓ Pt)}
    (hγ : SOK P₀ (LReE eγ) (fun _ _ => True) Bγ) (hσ : SOK P₀ (LReE eσ) (fun _ _ => True) Bσ)
    (hrsv : SOK P₀ (LReE ersv) (fun _ => RsvOutOK (ℓ := ℓ) (Pt := Pt) q qep') Brsv)
    (hh' : SOK P₀ (LReE eh) (fun _ hv => MbHsInv q qep' (used + 1) (used + 1) used hv) Bh)
    (hB : Bγ + (Bσ + Brsv) + Bh ≤ Btot) :
    SOK P₀ (LReE (.pair (.some (.some (.pair eγ (.pair eσ ersv)))) eh))
      (fun _ out => MbHsInv q qep' (used + 1) (used + 1) used out.2 ∧
        ∀ γ' σ' rsv, out.1 = some (some (γ', (σ', rsv))) → RsvOutOK (ℓ := ℓ) (Pt := Pt) q qep' rsv) Btot :=
  (liftReE_pair (liftReE_some (liftReE_some (liftReE_pair hγ (liftReE_pair hσ hrsv)))) hh').conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨a, ⟨b, ⟨_, _, hrsv0⟩, h1⟩, h2⟩, hh0⟩ =>
      ⟨hh0, fun _ _ _ ho => by rw [h2, h1] at ho; cases ho; exact hrsv0⟩) hB

private theorem rsvInl_of_initRecv {q qep' B0 Bk : ℕ} {Γ' : List (Ty (FsSig ℓ Pt))}
    {P₀ : Env (MCtx Γ') → Prop}
    {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁} {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
    {queryM : (g : I₁.Tag) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}
    (hw64 : 64 ≤ w) (kE : Expr (FO(B0)) Γ' (.base .k))
    (hk : SOK P₀ (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) kE))
      (fun _ _ => True) Bk) :
    SOK P₀ (LReE (.inl (u := .nat) (compilePureAuxExpr
        (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM) (.op CKAOp.fsInitReceiver kE))))
      (fun _ => RsvOutOK (ℓ := ℓ) (Pt := Pt) q qep') Bk :=
  (liftReE_inl (b := .nat) (fsInitRecvOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
    (sampM := sampM) (queryM := queryM) hw64 kE hk)).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, hrs0, h1⟩ => ⟨(fun _ hrs => by rw [h1] at hrs; cases hrs; exact hrs0),
      (fun _ h => by rw [h1] at h; cases h)⟩) le_rfl

private theorem startRecv_vg_ok {n q qep' qR B0 sIdx used Bbv : ℕ}
    {stage la par : Bool} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    {rExpr : Expr AFO Δ (routerStTy ℓ Pt)}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) :
    let M := Bnd(qep', qR, B0)
    let tupTy := StartRecvTupTy ℓ Pt; let retTy0 := StartRecvRetTy ℓ Pt
    let Bbody := 5 * max qb.qPtBase qb.qPtDh + 2 * (qb.qExtractPrf + qb.qRootExpand) +
      5 * ((q + 1) * qb.qPtEq) + Bbv
    let henv1 : ∀ ⦃u⦄ (v : Var (MCtx (tupTy :: Γ)) u),
        isWireOnly (liftEnvFst (rStTy := routerStTy ℓ Pt) envMap v) = true := isWireOnly_liftEnvFst henv
    let P_vg : EnvOfHenv henv1 → Prop := fun ρ1 =>
      MbHsInv q qep' used used used (envHd ρ1).1.1 ∧ (envHd ρ1).2 = rExpr.eval (envTl ρ1) ∧
      (envHd ρ1).1.2.2.1 ≤ qep' + 1
    let Qout : EnvOfHenv henv1 → (mapTy M.fSort retTy0).denote × (routerStTy ℓ Pt).denote → Prop :=
      fun ρ1 y => MbHsInv q qep' (used + 1) (used + 1) used y.1.2 ∧ y.2 = rExpr.eval (envTl ρ1) ∧
        ∀ γ' σ' rsv, y.1.1 = some (some (γ', (σ', rsv))) → RsvOutOK (ℓ := ℓ) (Pt := Pt) q qep' rsv
    let kkE : Expr (FO(B0)) (tupTy :: Γ) (.prod (.base .γ) (.base .i)) :=
      .op (O := FO(B0)) CKAOp.ckaReceive (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0))))))
    let kkE1 : Expr (FO(B0)) (.prod (.base .k) (FsHsRaw ℓ Pt) :: tupTy :: Γ) (.prod (.base .γ) (.base .i)) :=
      .op (O := FO(B0)) CKAOp.ckaReceive (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd (.snd .v1))))))
    SSOK M (MSamp(qep', qR, B0)) (RQImpl(stage, la, sIdx, qR)) (Γ := tupTy :: Γ)
      (liftEnvFst envMap) (.snd (.var .zero)) P_vg
      (.ite (postLeakBucketE tL (.fst (.snd .v0)))
        (.ret (.pair (.some (.some (.pair (.fst kkE)
          (.pair (.fst (.op (O := FO(B0)) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.snd .v0))))) (.snd kkE))))
            (.inl (.op (O := FO(B0)) CKAOp.fsInitReceiver
              (.snd (.op (O := FO(B0)) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.snd .v0))))) (.snd kkE))))))))))
          (.fst .v0)))
        (.ite (validGuessBucketParAuthE 1 tL par (.fst (.snd (.snd .v0))))
          (.bind (lookupMultiBucketFC (q + 1) (.fst .v0) (.fst (.snd (.snd .v0))) (.snd kkE))
            (.ret (.pair (.some (.some (.pair (.fst kkE1)
              (.pair (.fst (.op (O := FO(B0)) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.snd kkE1))))
                (.inr (.fst (regSessMultiBucketE (q + 1) false tL (.snd .v0) (.fst (.snd (.snd .v1))) (.snd kkE1))))))))
              (.snd (regSessMultiBucketE (q + 1) false tL (.snd .v0) (.fst (.snd (.snd .v1))) (.snd kkE1))))))
          (.ite (.not (.lt (.fst (.snd (.snd .v0))) (.nat (healEpoch tL))))
            (.bind (lookupMultiBucketFC (q + 1) (.fst .v0) (.fst (.snd (.snd .v0))) (.snd kkE))
              (.ret (.pair (.some (.some (.pair (.fst kkE1)
                (.pair (.fst (.op (O := FO(B0)) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.snd .v1))))) (.snd kkE1))))
                  (.inl (.op (O := FO(B0)) CKAOp.fsInitReceiver (.fst .v0))))))) (.snd .v0))))
            (.ret (.pair (.some .none) (.fst .v0))))))
      Qout Bbody := by
  intro M tupTy retTy0 Bbody henv1 P_vg Qout kkE kkE1
  let Q₀_sr : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))}, Env Δ' → (mapTy M.fSort retTy0).denote → Prop :=
    fun _ out => MbHsInv q qep' (used + 1) (used + 1) used out.2 ∧
      ∀ γ' σ' rsv, out.1 = some (some (γ', (σ', rsv))) → RsvOutOK (ℓ := ℓ) (Pt := Pt) q qep' rsv
  let khTy : Ty (FsSig ℓ Pt) := .prod (.base .k) (FsHsRaw ℓ Pt)
  refine sIte (M := M) (Bc := 3 * max qb.qPtBase qb.qPtDh + 2 * (qb.qExtractPrf + qb.qRootExpand))
    (Bd := Bbody) henv1 (noOpExpr_postLeakBucketE (qep' := qep') (qR := qR) tL (.fst (.snd .v0)) rfl)
    (fun ρ1 _ _ => exprFitsW_postLeakBucketE hb (.fst (.snd .v0)) rfl (evalEnvMap _ ρ1)) ?_ ?_
    (by dsimp only [Bbody]; omega)
  · let P₀ : Env (MCtx (tupTy :: Γ)) → Prop := fun ρ₀ => MbHsInv q qep' used used used (envHd ρ₀).1
    refine SubstSrcOK.ret_src (M := M) (Γ := tupTy :: Γ) (t := retTy0) henv1 isWireOnly_wk_var0_snd
      (P₀ := P₀) (Q₀ := Q₀_sr) ?_
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1.1)
      (fun ρ1 _ hp1 ⟨hh', hrsv⟩ => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hh', hp1.1.2.1, hrsv⟩)
    refine on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => ?_
    let γE0 : Expr (FO(B0)) (tupTy :: Γ) (.base .γ) := .fst (.snd (.snd (.snd .v0)))
    let σE0 : Expr (FO(B0)) (tupTy :: Γ) (.base .sig) := .fst (.snd (.snd (.snd (.snd .v0))))
    let tnE0 : Expr (FO(B0)) (tupTy :: Γ) (.base .t) := .snd (.snd (.snd (.snd (.snd .v0))))
    let prngE0 := Expr.op (O := FO(B0)) CKAOp.prngUp (.pair σE0 (.snd kkE))
    have hkk := ckaReceiveOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      (sampM := sampM) (queryM := queryM) (P := P₀) hb.hw64 hPt qb γE0 tnE0
      (wireExpr_ok γE0 rfl) (wireExpr_ok tnE0 rfl)
    have hpOp := prngUpOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      (sampM := sampM) (queryM := queryM) (P := P₀) hb.hw64 qb σE0 (.snd kkE)
      (wireExpr_ok σE0 rfl) (sok_t (liftReE_snd hkk))
    exact startRecv_mkSome (sok_t (liftReE_fst hkk)) (sok_t (liftReE_fst hpOp))
      (rsvInl_of_initRecv (sampM := sampM) (queryM := queryM) hb.hw64 (.snd prngE0) (sok_t (liftReE_snd hpOp)))
      (sWire (.fst .v0) rfl fun ρ₀ hp => by cases ρ₀; exact hp.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl)
      (by omega)
  · apply SubstSrcOK.of_pre_le P_vg (fun _ hp1 => hp1.1) le_rfl
    have hLookup := lookupMultiBucketFC_ok (K := K) (decT := decT) (idOf := idOf) (hw0 := hw0) (Ans := Ans)
      (Wd := Wd) (stage := stage) (la := la) (sIdx := sIdx) (qR := qR) (B0 := B0) (uTbl := used)
      (uSess := used) (uBk := used) (Bik := max qb.qPtBase qb.qPtDh) (P := P_vg) hb hused.le qb hBv henv1
      isWireOnly_wk_var0_snd (.fst .v0) (.fst (.snd (.snd .v0))) (.snd kkE)
      rfl rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1)
      (fun sampM queryM => (liftReE_snd (ckaReceiveOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans)
        (Wd := Wd) (sampM := sampM) (queryM := queryM) hb.hw64 hPt qb (.fst (.snd (.snd (.snd .v0))))
        (.snd (.snd (.snd (.snd (.snd .v0)))))
        (wireExpr_ok (.fst (.snd (.snd (.snd .v0)))) rfl)
        (wireExpr_ok (.snd (.snd (.snd (.snd (.snd .v0))))) rfl))).conseq
        (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
    refine sIte (M := M) (Bc := Bbody) (Bd := Bbody) henv1
      (noOpExpr_validGuessBucketParAuthE (qep' := qep') (qR := qR) tL par (.fst (.snd (.snd .v0))) rfl)
      (fun ρ1 _ _ => exprFitsW_validGuessBucketParAuthE hb par (.fst (.snd (.snd .v0))) rfl (evalEnvMap _ ρ1))
      ?_ ?_ (Nat.max_self _).le
    · apply SubstSrcOK.of_pre_le P_vg (fun _ hp1 => hp1.1) le_rfl
      refine sBind (M := M)
        (Bk := 4 * max qb.qPtBase qb.qPtDh + (qb.qExtractPrf + qb.qRootExpand) + 4 * ((q + 1) * qb.qPtEq))
        hLookup ?_ (by dsimp only [Bbody]; omega)
      let P₀ : Env (MCtx (khTy :: tupTy :: Γ)) → Prop := fun ρ₀ =>
        MbHsInv q qep' (used + 1) used used (envHd ρ₀).2 ∧ (envHd (envTl ρ₀)).2.2.1 ≤ qep' + 1
      refine SubstSrcOK.ret_src (M := M) (Γ := khTy :: tupTy :: Γ) (t := retTy0)
        (isWireOnly_liftEnvFst henv1) isWireOnly_wk_var0_snd (P₀ := P₀) (Q₀ := Q₀_sr) ?_
        (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨⟨⟨_, _⟩, _⟩, _ | ⟨⟨⟨_, _, _, _⟩, _⟩, _⟩⟩; exact ⟨hp2.2.1, hp2.1.2.2⟩)
        (fun ρ2 _ hp2 ⟨hh', hrsv⟩ => by rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hh', hp2.2.2.trans hp2.1.2.1, hrsv⟩)
      refine on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => ?_
      let γE1 : Expr (FO(B0)) (khTy :: tupTy :: Γ) (.base .γ) := .fst (.snd (.snd (.snd .v1)))
      let σE1 : Expr (FO(B0)) (khTy :: tupTy :: Γ) (.base .sig) := .fst (.snd (.snd (.snd (.snd .v1))))
      let tnE1 : Expr (FO(B0)) (khTy :: tupTy :: Γ) (.base .t) := .snd (.snd (.snd (.snd (.snd .v1))))
      have hkk := ckaReceiveOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (sampM := sampM) (queryM := queryM) (P := P₀) hb.hw64 hPt qb γE1 tnE1
        (wireExpr_ok γE1 rfl) (wireExpr_ok tnE1 rfl)
      have hkk2 := sok_t (liftReE_snd hkk)
      have hσ' := sok_t (liftReE_fst (prngUpOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (sampM := sampM) (queryM := queryM) (P := P₀) hb.hw64 qb σE1 (.snd kkE1)
        (wireExpr_ok σE1 rfl) hkk2))
      have hReg := regSessMultiBucketE_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (gMain := false) (sampM := sampM) (queryM := queryM) (P := P₀) hb qb (.snd .v0) (.fst (.snd (.snd .v1))) (.snd kkE1)
        (sWire (.snd .v0) rfl fun ρ₀ hp => by cases ρ₀; exact hp.1)
        (sWire (.fst (.snd (.snd .v1))) rfl fun ρ₀ hp => by rcases ρ₀ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2) hkk2
      exact startRecv_mkSome (sok_t (liftReE_fst hkk)) hσ'
        ((liftReE_inr (a := fsRecvStT (ℓ := ℓ) (Pt := Pt)) (liftReE_fst hReg)).conseq (fun _ h => h)
          (fun _ _ _ ⟨_, ⟨_, hr1, h1⟩, h2⟩ => ⟨(fun _ h => by rw [h2] at h; cases h),
            (fun _ hs => by rw [h2] at hs; cases hs; subst h1; exact hr1.1)⟩) le_rfl)
        ((liftReE_snd hReg).conseq (fun _ h => h) (fun _ _ _ ⟨_, hr2, h1⟩ => by subst h1; exact hr2.2) le_rfl)
        (by omega)
    · apply SubstSrcOK.of_pre_le P_vg (fun _ hp1 => hp1.1) le_rfl
      refine sIte (M := M) (Bc := Bbody) (Bd := 0) henv1 rfl (fun _ _ _ => ⟨trivial, hb.wf.fitTH⟩) ?_
        (sRet (M := M) henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by
          rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩
          exact ⟨hp1.1.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp1.1.2.1, fun _ _ _ h => nomatch h⟩)
        (Nat.max_eq_left (Nat.zero_le _)).le
      apply SubstSrcOK.of_pre_le P_vg (fun _ hp1 => hp1.1) le_rfl
      refine sBind (M := M) (Bk := 2 * max qb.qPtBase qb.qPtDh + (qb.qExtractPrf + qb.qRootExpand))
        hLookup ?_ (by dsimp only [Bbody]; omega)
      let P₀ : Env (MCtx (khTy :: tupTy :: Γ)) → Prop := fun ρ₀ => MbHsInv q qep' (used + 1) used used (envHd ρ₀).2
      refine SubstSrcOK.ret_src (M := M) (Γ := khTy :: tupTy :: Γ) (t := retTy0)
        (isWireOnly_liftEnvFst henv1) isWireOnly_wk_var0_snd (P₀ := P₀) (Q₀ := Q₀_sr) ?_
        (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨⟨_, _⟩, _⟩; exact hp2.2.1)
        (fun ρ2 _ hp2 ⟨hh', hrsv⟩ => by rcases ρ2 with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hh', hp2.2.2.trans hp2.1.2.1, hrsv⟩)
      refine on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => ?_
      let γE1 : Expr (FO(B0)) (khTy :: tupTy :: Γ) (.base .γ) := .fst (.snd (.snd (.snd .v1)))
      let σE1 : Expr (FO(B0)) (khTy :: tupTy :: Γ) (.base .sig) := .fst (.snd (.snd (.snd (.snd .v1))))
      let tnE1 : Expr (FO(B0)) (khTy :: tupTy :: Γ) (.base .t) := .snd (.snd (.snd (.snd (.snd .v1))))
      have hkk := ckaReceiveOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (sampM := sampM) (queryM := queryM) (P := P₀) hb.hw64 hPt qb γE1 tnE1
        (wireExpr_ok γE1 rfl) (wireExpr_ok tnE1 rfl)
      have hσ' := sok_t (liftReE_fst (prngUpOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
        (sampM := sampM) (queryM := queryM) (P := P₀) hb.hw64 qb σE1 (.snd kkE1)
        (wireExpr_ok σE1 rfl) (sok_t (liftReE_snd hkk))))
      exact startRecv_mkSome (sok_t (liftReE_fst hkk)) hσ'
        (rsvInl_of_initRecv (sampM := sampM) (queryM := queryM) hb.hw64 (.fst .v0) (wireExpr_ok (.fst .v0) rfl))
        (sWire (.snd .v0) rfl fun ρ₀ hp => by cases ρ₀; exact hp.mono le_rfl (Nat.le_succ _) le_rfl)
        (by omega)

private theorem fsMultiBucketAuthStartRecvC_ok {n q qep' qR B0 sIdx used Bbv : ℕ}
    {stage la gMain par : Bool} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    {rExpr : Expr AFO Δ (routerStTy ℓ Pt)} {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) (hr : isWireOnly rExpr = true)
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (ctxE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt))
    (pE : Expr (FO(B0)) Γ .bool) (tE : Expr (FO(B0)) Γ .nat)
    (γE : Expr (FO(B0)) Γ (.base .γ)) (σE : Expr (FO(B0)) Γ (.base .sig)) (tnE : Expr (FO(B0)) Γ (.base .t))
    (hhW : isWireOnly hE = true) (hctxW : isWireOnly ctxE = true) (htW : isWireOnly tE = true)
    (hγW : isWireOnly γE = true) (hσW : isWireOnly σE = true) (htnW : isWireOnly tnE = true)
    (hhInv : ∀ ρ, P ρ →
      MbHsInv q qep' used used used ((compilePureAuxExpr (Bnd(qep', qR, B0)) hE).eval (evalEnvMap envMap ρ))) :
    SSOK (Bnd(qep', qR, B0)) (MSamp(qep', qR, B0)) (RQImpl(stage, la, sIdx, qR)) envMap rExpr P
      (fsMultiBucketAuthStartRecvC (q + 1) 1 qep' gMain tL par hE ctxE pE tE γE σE tnE)
      (fun ρ y => MbHsInv q qep' (used + 1) (used + 1) used y.1.2 ∧ y.2 = rExpr.eval ρ ∧
        ∀ γ' σ' rsv, y.1.1 = some (some (γ', (σ', rsv))) → RsvOutOK (ℓ := ℓ) (Pt := Pt) q qep' rsv)
      (startRecvBudget q Bbv qb) := by
  have _ := pE; let M := Bnd(qep', qR, B0)
  have hQep1 : Fits w (qep' + 1) := fits_mono (by omega) hb.wf.fitQep2
  let tupE := Expr.pair hE (.pair ctxE (.pair tE (.pair γE (.pair σE tnE))))
  have htupW : isWireOnly tupE = true := by simp [tupE, isWireOnly, hhW, hctxW, htW, hγW, hσW, htnW]
  let tupTy := StartRecvTupTy ℓ Pt; let retTy0 := StartRecvRetTy ℓ Pt
  have henv1 : ∀ ⦃u⦄ (v : Var (MCtx (tupTy :: Γ)) u),
      isWireOnly (liftEnvFst (rStTy := routerStTy ℓ Pt) envMap v) = true := isWireOnly_liftEnvFst henv
  let Bbody := 5 * max qb.qPtBase qb.qPtDh + 2 * (qb.qExtractPrf + qb.qRootExpand) +
    5 * ((q + 1) * qb.qPtEq) + Bbv
  let Qout : EnvOfHenv henv1 → (mapTy M.fSort retTy0).denote × (routerStTy ℓ Pt).denote → Prop :=
    fun ρ1 y => MbHsInv q qep' (used + 1) (used + 1) used y.1.2 ∧ y.2 = rExpr.eval (envTl ρ1) ∧
      ∀ γ' σ' rsv, y.1.1 = some (some (γ', (σ', rsv))) → RsvOutOK (ℓ := ℓ) (Pt := Pt) q qep' rsv
  let retNone : ∀ {P1 : EnvOfHenv henv1 → Prop}
      (e0 : Expr (FO(B0)) (tupTy :: Γ) (.opt (.opt (.prod (.base .γ) (.prod (.base .sig) (.sum (.base .rs) .nat)))))),
      noOpExpr e0 = true → (∀ ρ₀, exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e0) ρ₀) →
      (∀ ρ₀ γ' σ' rsv, (compilePureAuxExpr M e0).eval ρ₀ = some (some (γ', (σ', rsv))) → False) →
      (∀ ρ1, P1 ρ1 → MbHsInv q qep' used used used (envHd ρ1).1.1 ∧ (envHd ρ1).2 = rExpr.eval (envTl ρ1)) →
      SSOK M (MSamp(qep', qR, B0)) (RQImpl(stage, la, sIdx, qR)) (Γ := tupTy :: Γ)
        (liftEnvFst envMap) (.snd (.var .zero)) P1 (.ret (.pair e0 (.fst .v0))) Qout 0 :=
    fun e0 hno hfit hnot hP1 =>
      sRet (M := M) henv1 rfl (by simp [noOpExpr, hno, Expr.v0]) (fun _ _ _ => ⟨hfit _, trivial⟩)
        (fun ρ1 hp1 => by
          obtain ⟨hh0, hr1⟩ := hP1 ρ1 hp1; rcases ρ1 with _ | ⟨⟨⟨_, _⟩, _⟩, _⟩
          exact ⟨hh0.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hr1, fun _ _ _ h => (hnot _ _ _ _ h).elim⟩)
  let Q₀_sr : ∀ {Δ' : List (Ty (atomicSig ℓ Pt))}, Env Δ' → (mapTy M.fSort retTy0).denote → Prop :=
    fun _ out => MbHsInv q qep' (used + 1) (used + 1) used out.2 ∧
      ∀ γ' σ' rsv, out.1 = some (some (γ', (σ', rsv))) → RsvOutOK (ℓ := ℓ) (Pt := Pt) q qep' rsv
  dsimp only [fsMultiBucketAuthStartRecvC]
  refine sBind (M := M) (Bc := 0) (Bk := qb.qPtEq + max Bbody Bbody)
    (Qc := fun ρ (v : (mapTy M.fSort tupTy).denote × (routerStTy ℓ Pt).denote) =>
      MbHsInv q qep' used used used v.1.1 ∧ v.2 = rExpr.eval ρ)
    (sRet (M := M) henv hr (noOpExpr_of_isWireOnly _ htupW)
      (fun ρ _ _ => exprFitsW_compile_wire M tupE htupW (evalEnvMap envMap ρ))
      (fun ρ hp => ⟨hhInv ρ hp, rfl⟩)) ?_ (by dsimp only [startRecvBudget, Bbody]; omega)
  refine SubstSrcOK.caseOpt_src (M := M) (Γ := tupTy :: Γ) (Be := qb.qPtEq) (Bn := Bbody) (Bs := Bbody) henv1
    (P₀ := fun ρ₀ => MbHsInv q qep' used used used (envHd ρ₀).1)
    (Qe₀ := fun _ (optEnt : Option (BitVec 256 × BitVec 256 × Option ℕ)) =>
      ∀ ent sIdx', optEnt = some ent → ent.2.2 = some sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
    (Qe := fun _ (optEnt : Option (BitVec 256 × BitVec 256 × Option ℕ)) =>
      ∀ ent sIdx', optEnt = some ent → ent.2.2 = some sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
    (on_mkFsBundle _ fun sampM queryM =>
      startRecv_honest_ok (Γ := tupTy :: Γ) qb (.fst .v0) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd (.snd .v0)))))
        (sWire (.fst .v0) rfl fun ρ₀ hp => by cases ρ₀; exact hp)
        (wireExpr_ok (.fst (.snd (.snd .v0))) rfl) rfl)
    (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2.1) (fun _ _ _ h => h) ?_ ?_
  · refine sIte (M := M) (Bc := 0) (Bd := Bbody) henv1 rfl (fun _ _ _ => trivial) ?_ ?_ (Nat.max_eq_right (Nat.zero_le _)).le
    · refine sIte (M := M) (Bc := 0) (Bd := 0) henv1
        (by simp only [noOpExpr, Expr.v0, Bool.and_eq_true]
            exact ⟨⟨⟨trivial, trivial⟩, noOpExpr_validGuessE_tL 3 tL (.fst (.snd (.snd .v0))) rfl⟩, ⟨trivial, trivial, trivial⟩⟩)
        (fun ρ1 _ _ => ⟨⟨⟨hQep1, trivial⟩, exprFitsW_validGuessE_tL hb (.fst (.snd (.snd .v0))) rfl (evalEnvMap _ ρ1)⟩,
          ⟨trivial, ⟨trivial, hb.wf.fitTH⟩⟩⟩)
        (retNone .none rfl (fun _ => trivial) (fun _ _ _ _ h => nomatch h) (fun _ hp => hp.1.1.1.2))
        (retNone (.some .none) rfl (fun _ => trivial) (fun _ _ _ _ h => nomatch h) (fun _ hp => hp.1.1.1.2)) le_rfl
    · refine sIte (M := M) (Bc := Bbody) (Bd := 0) henv1
        (by simp only [noOpExpr, Expr.v0, Bool.and_eq_true]
            exact ⟨⟨trivial, trivial⟩, noOpExpr_validGuessE_tL 3 tL (.fst (.snd (.snd .v0))) rfl⟩)
        (fun ρ1 _ _ => ⟨⟨hQep1, trivial⟩, exprFitsW_validGuessE_tL hb (.fst (.snd (.snd .v0))) rfl (evalEnvMap _ ρ1)⟩)
        ?_ (retNone (.some .none) rfl (fun _ => trivial) (fun _ _ _ _ h => nomatch h) (fun _ hp => hp.1.1.1.2))
        (Nat.max_eq_left (Nat.zero_le _)).le
      let P_vg : EnvOfHenv henv1 → Prop := fun ρ1 =>
        MbHsInv q qep' used used used (envHd ρ1).1.1 ∧ (envHd ρ1).2 = rExpr.eval (envTl ρ1) ∧ (envHd ρ1).1.2.2.1 ≤ qep' + 1
      apply SubstSrcOK.of_pre_le P_vg (fun ρ1 hp1 => by
        refine ⟨hp1.1.1.1.2.1, hp1.1.1.1.2.2, ?_⟩
        have hc := hp1.2; rcases ρ1 with _ | ⟨⟨⟨_, _, t0, _⟩, _⟩, _⟩
        change (!decide (qep' + 1 < t0) && _) = true at hc
        rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact Nat.le_of_not_lt hc.1) le_rfl
      refine sIte (M := M) (Bc := 0) (Bd := Bbody) henv1 rfl (fun _ _ _ => ⟨trivial, ⟨trivial, hb.wf.fitTH⟩⟩)
        (retNone .none rfl (fun _ => trivial) (fun _ _ _ _ h => nomatch h) (fun _ hp => ⟨hp.1.1, hp.1.2.1⟩))
        ?_ (Nat.max_eq_right (Nat.zero_le _)).le
      apply SubstSrcOK.of_pre_le P_vg (fun _ hp1 => hp1.1) le_rfl
      exact startRecv_vg_ok (qR := qR) (B0 := B0) (sIdx := sIdx) (stage := stage) (la := la) (par := par)
        (rExpr := rExpr) hb hused hPt qb hBv henv
  · let entTy : Ty (FsSig ℓ Pt) := .prod (.base .sig) (.prod (.base .k) (.opt .nat))
    refine SubstSrcOK.of_pre_le _ (fun _ h => h) (show max qb.qPtBase qb.qPtDh ≤ Bbody by dsimp only [Bbody]; omega) ?_
    let P₀ : Env (MCtx (entTy :: tupTy :: Γ)) → Prop := fun ρ₀ =>
      MbHsInv q qep' used used used (envHd (envTl ρ₀)).1 ∧
      ∀ sIdx', (envHd ρ₀).2.2 = some sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1
    refine SubstSrcOK.ret_src (M := M) (Γ := entTy :: tupTy :: Γ) (t := retTy0)
      (isWireOnly_liftEnv1 henv1) (isWireOnly_exprWk1 isWireOnly_wk_var0_snd) (P₀ := P₀) (Q₀ := Q₀_sr) ?_
      (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨ent, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩; exact ⟨hp2.1.2.1, fun sIdx' hs => hp2.2 ent sIdx' rfl hs⟩)
      (fun ρ2 _ hp2 ⟨hh', hrsv⟩ => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨hh', hp2.1.2.2, hrsv⟩)
    refine on_mkFsBundle (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR) _ fun sampM queryM => ?_
    have hOptIdx : SOK P₀ (LReE (.snd (.snd (.var .zero))))
        (fun _ (o : Option ℕ) => ∀ sIdx', o = some sIdx' → sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) 0 :=
      sAtomWire (.snd (.snd (.var .zero))) rfl fun ρ₀ hp => by cases ρ₀; exact hp.2
    let γE1 : Expr (FO(B0)) (entTy :: tupTy :: Γ) (.base .γ) := .fst (.snd (.snd (.snd .v1)))
    let tnE1 : Expr (FO(B0)) (entTy :: tupTy :: Γ) (.base .t) := .snd (.snd (.snd (.snd (.snd .v1))))
    have hγ1 := sok_t (liftReE_fst (ckaReceiveOp_ok (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      (sampM := sampM) (queryM := queryM) (P := P₀) hb.hw64 hPt qb γE1 tnE1
      (wireExpr_ok γE1 rfl) (wireExpr_ok tnE1 rfl)))
    exact startRecv_mkSome hγ1 (wireExpr_ok (.fst .v0) rfl)
      (liftReE_caseOpt hOptIdx (t := .sum (fsRecvStT (ℓ := ℓ) (Pt := Pt)) .nat)
        (Qa := fun _ (sIdx' : ℕ) => sIdx' ≤ (q + 1) * (qep' + 2) + (q + 1) + 1)
        (Q := fun _ => RsvOutOK (ℓ := ℓ) (Pt := Pt) q qep')
        (fun _ sIdx' _ h => h sIdx' rfl)
        ((rsvInl_of_initRecv (sampM := sampM) (queryM := queryM) hb.hw64 (.fst (.snd .v0))
          (wireExpr_ok (.fst (.snd .v0)) rfl)).conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
        (sAtomWire (.inr (t := fsRecvStT (ℓ := ℓ) (Pt := Pt)) (.var .zero)) rfl fun ρ' hp' => by
          cases ρ'; exact ⟨(fun _ h => nomatch h), (fun _ hs => by cases hs; exact hp'.2)⟩))
      (sWire (.fst .v1) rfl fun ρ₀ hp => by
        rcases ρ₀ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl)
      (by omega)

/-- `SubstSrcOK` for `vRecvStep1C (hooksFSMultiBucketAuthC ...)`. -/
theorem vRecvStep1C_ok {n q qep' qR B0 sIdx used Bbv : ℕ}
    {stage la gMain par : Bool} {tL : Option ℕ}
    (hb : FsAuthStepBudget w ℓ n q qep' tL) (hused : used < q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u}
    {rExpr : Expr AFO Δ (routerStTy ℓ Pt)} {P : Env Δ → Prop}
    (henv : ∀ ⦃u⦄ (v : Var (MCtx Γ) u), isWireOnly (envMap v) = true) (hr : isWireOnly rExpr = true)
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (ctxE : Expr (FO(B0)) Γ (FsGsRaw ℓ Pt))
    (pE : Expr (FO(B0)) Γ .bool) (sE : Expr (FO(B0)) Γ (FsVpRaw ℓ Pt))
    (cE : Expr (FO(B0)) Γ (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))
    (hhW : isWireOnly hE = true) (hctxW : isWireOnly ctxE = true)
    (hpW : isWireOnly pE = true) (hsW : isWireOnly sE = true) (hcW : isWireOnly cE = true)
    (hhInv : ∀ ρ, P ρ →
      MbHsInv q qep' used used used ((compilePureAuxExpr (Bnd(qep', qR, B0)) hE).eval (evalEnvMap envMap ρ)))
    (hsInv : ∀ ρ, P ρ →
      VpInv q qep' used used ((compilePureAuxExpr (Bnd(qep', qR, B0)) sE).eval (evalEnvMap envMap ρ))) :
    SSOK (Bnd(qep', qR, B0)) (MSamp(qep', qR, B0)) (RQImpl(stage, la, sIdx, qR)) envMap rExpr P
      (vRecvStep1C (hooksFSMultiBucketAuthC (q + 1) B0 1 qep' gMain tL par la) hE ctxE pE sE cE)
      (fun ρ y => MbHsInv q qep' (used + 1) (used + 1) used y.1.2 ∧ y.2 = rExpr.eval ρ ∧
        ∀ s1, y.1.1 = some (some s1) → VpInv q qep' (used + 1) used s1)
      (startRecvBudget q Bbv qb) := by
  let M := Bnd(qep', qR, B0)
  let tupStep1Ty : Ty (FsSig ℓ Pt) :=
    .prod (FsHsRaw ℓ Pt) (.prod (FsGsRaw ℓ Pt) (.prod .bool (.prod (FsVpRaw ℓ Pt)
      (.prod (.prod .nat (.opt (.base .t))) (.base .ct)))))
  let tupE := Expr.pair hE (.pair ctxE (.pair pE (.pair sE cE)))
  have htupW : isWireOnly tupE = true := by simp [tupE, isWireOnly, hhW, hctxW, hpW, hsW, hcW]
  have henv1 := isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) tupStep1Ty) (rStTy := routerStTy ℓ Pt) henv
  dsimp only [vRecvStep1C, hooksFSMultiBucketAuthC]
  refine sBind (Bk := startRecvBudget q Bbv qb)
    (sRet (M := M) henv hr (noOpExpr_of_isWireOnly _ htupW)
      (fun ρ _ _ => exprFitsW_compile_wire M tupE htupW (evalEnvMap envMap ρ))
      (Q := fun ρ (v : (mapTy M.fSort tupStep1Ty).denote × (routerStTy ℓ Pt).denote) =>
        MbHsInv q qep' used used used v.1.1 ∧ VpInv q qep' used used v.1.2.2.2.1 ∧ v.2 = rExpr.eval ρ)
      (fun ρ hp => ⟨hhInv ρ hp, hsInv ρ hp, rfl⟩)) ?_ (Nat.zero_add _).le
  refine sIte (Bc := startRecvBudget q Bbv qb) (Bd := 0) henv1 rfl
    (fun ρ1 hp1 _ => by
      rcases ρ1 with _ | ⟨⟨⟨_, _, _, s0, _⟩, _⟩, _⟩
      have htcur : (s0 : (FsVpTy ℓ Pt).denote).2.2.2.2.2.2 ≤ used := hp1.2.2.1.1
      refine ⟨trivial, ⟨trivial, hb.wf.fit1, ?_⟩⟩
      simp only [evalEnvMap_liftEnvFst, fsBnd, CryptoGames.SM.Engine.vpTcurNat,
        compilePureAuxExpr, Expr.eval, Expr.v0]
      exact fits_mono ((Nat.succ_le_succ htcur).trans (by omega)) hb.wf.fitL1) ?_
    (sRet henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨⟨⟨_, _, _, _, _⟩, _⟩, _⟩
      exact ⟨hp1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp1.1.2.2.2,
        fun _ hs1 => by cases hs1; exact hp1.1.2.2.1.mono (Nat.le_succ _) le_rfl⟩) (Nat.max_eq_left (Nat.zero_le _)).le
  refine sCaseOpt (Bn := 0) (Bs := startRecvBudget q Bbv qb) henv1 rfl (fun _ _ _ => trivial)
    (sRet henv1 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ1 hp1 => by
      rcases ρ1 with _ | ⟨⟨⟨_, _, _, _, _⟩, _⟩, _⟩
      exact ⟨hp1.1.1.2.1.mono (Nat.le_succ _) (Nat.le_succ _) le_rfl, hp1.1.1.2.2.2, fun _ h => nomatch h⟩) ?_
    (Nat.max_eq_right (Nat.zero_le _)).le
  let srInnerTy : Ty (FsSig ℓ Pt) := .opt (.prod (.base .γ) (.prod (.base .sig) (.sum (.base .rs) .nat)))
  let srOutTy : Ty (FsSig ℓ Pt) := .prod (.opt srInnerTy) (FsHsRaw ℓ Pt)
  have henv2 := isWireOnly_liftEnv1 (a := PtT (ℓ := ℓ) (Pt := Pt)) henv1
  have henv3 := isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) srOutTy) (rStTy := routerStTy ℓ Pt) henv2
  have henv4 := isWireOnly_liftEnv1 (a := mapTy (fSortCKA ℓ Pt) srInnerTy) henv3
  refine sBind (Bk := 0)
    (fsMultiBucketAuthStartRecvC_ok (Γ := .base .t :: tupStep1Ty :: Γ)
      (stage := stage) (la := la) (gMain := gMain) (par := par) (sIdx := sIdx) (qR := qR) (used := used)
      hb hused hPt qb hBv henv2 (isWireOnly_exprWk1 rfl)
      (.fst .v1) (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) (.fst (.fst (.snd (.snd (.snd (.snd .v1))))))
      (vpΓ (.fst (.snd (.snd (.snd .v1))))) (vpRoot (.fst (.snd (.snd (.snd .v1))))) .v0
      rfl rfl rfl rfl rfl rfl (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩; exact hp2.1.1.2.1)) ?_
    (Nat.add_zero _).le
  refine sCaseOpt (Bn := 0) (Bs := 0) henv3 rfl (fun _ _ _ => trivial)
    (sRet henv3 rfl rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ3 hp3 => by
      rcases ρ3 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩
      exact ⟨hp3.1.2.1, hp3.1.2.2.1.trans hp3.1.1.1.1.2.2.2, fun _ h => nomatch h⟩) ?_ le_rfl
  refine sCaseOpt (Bn := 0) (Bs := 0) henv4 rfl (fun _ _ _ => trivial)
    (sRet henv4 (isWireOnly_exprWk1 rfl) rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ4 hp4 => by
      rcases ρ4 with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
      exact ⟨hp4.1.1.2.1, hp4.1.1.2.2.1.trans hp4.1.1.1.1.1.2.2.2, fun _ h => nomatch h⟩) ?_ le_rfl
  exact sRet (isWireOnly_liftEnv1 henv4) (isWireOnly_exprWk1 (isWireOnly_exprWk1 rfl)) rfl
    (fun _ _ _ => ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩, trivial⟩)
    fun ρ5 hp5 => by
      rcases ρ5 with _ | ⟨⟨γ', σ', rsv⟩, _ | ⟨inner, _ | ⟨⟨⟨res, h1⟩, r3⟩, _ | ⟨Tn, _ | ⟨⟨⟨h0, ctx0, p0, s0, c0⟩, r1⟩, ρ⟩⟩⟩⟩⟩
      dsimp at hp5
      obtain ⟨⟨⟨⟨_, _, hs0, hr1⟩, hEqCond⟩, _⟩, hh1, hr3, hrsvOut⟩ := hp5.1.1
      have ht0Eq : c0.1.1 = s0.2.2.2.2.2.2 + 1 := of_decide_eq_true hEqCond
      have hrsvOK := hrsvOut γ' σ' rsv (hp5.1.2.trans (congrArg some hp5.2))
      refine ⟨hh1, hr3.trans hr1, fun s1 hs1 => ?_⟩
      have hs1Eq : s1 = ((s0.1, σ', s0.2.2.1, (fun x => if x = c0.1.1 then some rsv else s0.2.2.2.1 x),
          γ', s0.2.2.2.2.2.1, c0.1.1) : (FsVpTy ℓ Pt).denote) := by
        simp only [evalEnvMap_liftEnv1, fsBnd, vpMk, vpId, vpVS, vpVR, vpTcur, compilePureAuxExpr,
          ReductionDsl.MacroLift.mapVarAux, Expr.eval, Expr.v0, Expr.v2, Expr.v4, Env.get_cons_succ, Env.get_cons_zero] at hs1
        injection hs1 with hs1; injection hs1 with hs1; exact hs1.symm
      subst hs1Eq
      let s0v : (FsVpTy ℓ Pt).denote := s0; change VpInv q qep' used used s0v at hs0
      obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩ := hs0
      let tcur0 : ℕ := s0v.2.2.2.2.2.2; have ht0Nat : (c0.1.1 : ℕ) = tcur0 + 1 := ht0Eq
      let rsv' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ⊕ ℕ := rsv
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      refine ⟨ht0Nat.trans_le (Nat.succ_le_succ hv1), fun ss hss => (hv2 ss hss).trans (Nat.le_succ _),
        hv3, fun e he => ?_, fun e sIdx' he => ?_, fun e rs0 he => ?_, ?_⟩
      · have heNat : (c0.1.1 : ℕ) < e := he
        simp only [Nat.ne_of_gt heNat, ↓reduceIte]
        exact hv4 e (Nat.lt_of_le_of_lt (Nat.le_add_right tcur0 1) (ht0Nat ▸ heNat))
      · dsimp only at he; by_cases het : e = c0.1.1
        · subst het; simp only [↓reduceIte] at he; cases he; exact hrsvOK.2 sIdx' rfl
        · simp only [het, ↓reduceIte] at he; exact hv5 e sIdx' he
      · dsimp only at he; by_cases het : e = c0.1.1
        · subst het; simp only [↓reduceIte] at he; cases he
          obtain ⟨hz1, hz2⟩ := hrsvOK.1 rs0 rfl; rw [hz1, hz2]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        · simp only [het, ↓reduceIte] at he; exact hv6 e rs0 he
      · show (List.map (fun (e : ℕ) => match if e = (c0.1.1 : ℕ) then some rsv' else s0v.2.2.2.1 e with
            | some (Sum.inl rs) => rs.2.2.length | _ => 0) (List.range ((c0.1.1 : ℕ) + 1))).sum ≤ used * maxForwardJumps
        rw [ht0Nat, List.range_succ, List.map_append, List.sum_append]
        have hlast : (List.map (fun (e : ℕ) => match if e = tcur0 + 1 then some rsv' else s0v.2.2.2.1 e with
            | some (Sum.inl rs) => rs.2.2.length | _ => 0) [tcur0 + 1]).sum = 0 := by
          simp only [List.map_cons, List.map_nil, ↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero]
          rcases hr : rsv' with rs0 | sIdx'
          · dsimp only; rw [(hrsvOK.1 rs0 hr).2]; rfl
          · rfl
        have hprefix := List.map_congr_left (l := List.range (tcur0 + 1))
          (f := fun (e : ℕ) => match if e = tcur0 + 1 then some rsv' else s0v.2.2.2.1 e with
            | some (Sum.inl rs) => rs.2.2.length | _ => 0)
          (g := fun (e : ℕ) => match s0v.2.2.2.1 e with | some (Sum.inl rs) => rs.2.2.length | _ => 0)
          fun e he => by
            simp only [Nat.ne_of_lt (List.mem_range.mp he), ↓reduceIte]
            cases s0v.2.2.2.1 e with | none => rfl | some v => cases v <;> rfl
        rw [hlast, hprefix, Nat.add_zero]; exact hv7

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
theorem noOpExpr_mbHsGetBookAt {B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (sE : Expr (FO(B0)) Γ .nat)
    (hh : noOpExpr hE = true) (hs : noOpExpr sE = true) :
    noOpExpr (mbHsGetBookAt hE sE) = true := by
  simp [mbHsGetBookAt, mbHsBook, Expr.v0, noOpExpr, hh, hs]

theorem exprFitsW_mbHsGetBookAt {qep' qR B0 : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (sE : Expr (FO(B0)) Γ .nat)
    (hh : isWireOnly hE = true) (hs : isWireOnly sE = true) (ρ : Env (MCtx Γ)) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr (Bnd(qep', qR, B0)) (mbHsGetBookAt hE sE)) ρ := by
  refine ⟨⟨exprFitsW_compile_wire (w := w) (Bnd(qep', qR, B0)) hE hh ρ,
    exprFitsW_compile_wire (w := w) (Bnd(qep', qR, B0)) sE hs ρ⟩, ?_⟩
  cases (compilePureAuxExpr (Bnd(qep', qR, B0)) (.tget (mbHsBook hE) sE)).eval ρ with
  | none => exact ⟨trivial, Nat.two_pow_pos w, trivial⟩
  | some _ => exact trivial

theorem mbHsGetBookAt_eval_bounds {q qep' qR B0 uTbl uSess uBk : ℕ} {Γ : List (Ty (FsSig ℓ Pt))}
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (sE : Expr (FO(B0)) Γ .nat) (ρ : Env (MCtx Γ))
    (hh : MbHsInv q qep' uTbl uSess uBk ((compilePureAuxExpr (Bnd(qep', qR, B0)) hE).eval ρ)) :
    let bk := (compilePureAuxExpr (Bnd(qep', qR, B0)) (mbHsGetBookAt hE sE)).eval ρ
    bk.2.1 ≤ uBk ∧ bk.2.2.length ≤ uBk ∧
      ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 := by
  dsimp only [mbHsGetBookAt, mbHsBook, compilePureAuxExpr, Expr.eval, Expr.v0, Env.get_cons_zero]
  cases hbk : ((compilePureAuxExpr (Bnd(qep', qR, B0)) hE).eval ρ).2.2.2.1
      ((compilePureAuxExpr (Bnd(qep', qR, B0)) sE).eval ρ) with
  | none => exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => nomatch h⟩
  | some bk => exact hh.book_ok _ bk hbk

/-- Reusable `SessOK` certificate for `matched := fsTransFindBucketE (q + 1) ...`. -/
theorem matchedBucket_ok {n q qep' qR B0 uTbl uSess uBk : ℕ} {tL : Option ℕ}
    {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁} {I₁ : Iface (FsSig ℓ Pt) T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (sampM : (s : I₁.smp.Samp) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryM : (g : I₁.Tag) → Comp AFO I₂ [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    (hb : FsAuthStepBudget w ℓ n q qep' tL)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    {Γ : List (Ty (FsSig ℓ Pt))} {Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var (MCtx Γ) u → Expr AFO Δ u} {P : Env Δ → Prop}
    (hE : Expr (FO(B0)) Γ (FsHsRaw ℓ Pt)) (sE : Expr (FO(B0)) Γ .nat)
    (hdrE : Expr (FO(B0)) Γ (.prod .nat (.opt (.base .t)))) (eE : Expr (FO(B0)) Γ (.base .ct))
    (hhW : isWireOnly hE = true) (hsW : isWireOnly sE = true)
    (hhdrW : isWireOnly hdrE = true) (heW : isWireOnly eE = true)
    (hhInv : ∀ ρ, P ρ →
      MbHsInv q qep' uTbl uSess uBk ((compilePureAuxExpr (Bnd(qep', qR, B0)) hE).eval (evalEnvMap envMap ρ)))
    (heLen : ∀ ρ, P ρ →
      ((compilePureAuxExpr (Bnd(qep', qR, B0)) eE).eval (evalEnvMap envMap ρ)).2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20) :
    SOK (fun ρ₀ => ∃ ρ, P ρ ∧ ρ₀ = evalEnvMap envMap ρ)
      (LReE (compilePureAuxExpr (mkFsBundle C Dh encPt encT idOf lam B0 sampM queryM)
        (fsTransFindBucketE (q + 1) (.snd (.snd (mbHsGetBookAt hE sE))) (.pair hdrE eE))))
      (fun _ _ => True) (uBk * (qb.qPtEq + 370000000)) :=
  fsTransFindBucketE_ok (uBk := uBk) hb qb _ _
    (sessOK_noOp_const (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      (qep' := qep') (qR := qR) (envMap := envMap) (P := P)
      (Q := fun (l : List (ℕ × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)) =>
        l.length ≤ uBk ∧ ∀ te ∈ l, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25)
      sampM queryM (.snd (.snd (mbHsGetBookAt hE sE)))
      (noOpExpr_mbHsGetBookAt hE sE (noOpExpr_of_isWireOnly _ hhW) (noOpExpr_of_isWireOnly _ hsW))
      (fun ρ _ _ => exprFitsW_mbHsGetBookAt hE sE hhW hsW (evalEnvMap envMap ρ))
      (fun ρ hp => let h := mbHsGetBookAt_eval_bounds (qep' := qep') (qR := qR) hE sE (evalEnvMap envMap ρ) (hhInv ρ hp); ⟨h.2.1, h.2.2⟩))
    (sessOK_noOp_const (K := K) (decT := decT) (hw0 := hw0) (Ans := Ans) (Wd := Wd)
      (qep' := qep') (qR := qR) (envMap := envMap) (P := P)
      (Q := fun (hc : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) => hc.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20)
      sampM queryM (.pair hdrE eE)
      (by simp only [noOpExpr, Bool.and_eq_true]; exact ⟨noOpExpr_of_isWireOnly _ hhdrW, noOpExpr_of_isWireOnly _ heW⟩)
      (fun ρ _ _ => ⟨exprFitsW_compile_wire (Bnd(qep', qR, B0)) hdrE hhdrW (evalEnvMap envMap ρ),
        exprFitsW_compile_wire (Bnd(qep', qR, B0)) eE heW (evalEnvMap envMap ρ)⟩) heLen)

/-- Budget of `fsMultiBucketAuthFsRecvC`. -/
abbrev fsRecvBudget {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0} (n used : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 Wd)
    (qB : FSHdrTag → ℕ) : ℕ :=
  let wLen := (2 * n + 36 * ℓ + 2 ^ 22) / 9
  let bLocal := 2 * (1377 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) + 1377 * ((wLen + 8) / w) +
    (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (wLen + 8) + 25001 * (2 * qb.qHmac1 + 20000) +
    qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 650000
  max bLocal (4 * (used * (qb.qPtEq + 370000000)) + qB .cs + max (qB .ij) (qB .dl))

theorem fsRecv_cs_some_post {q qep' qR B0 used : ℕ}
    {a b d : Ty (FsSig ℓ Pt)} {Γ : List (Ty (FsSig ℓ Pt))}
    (v0 : (mapTy (fSortCKA ℓ Pt) a).denote) (v1 : (mapTy (fSortCKA ℓ Pt) b).denote)
    (sIdx' : ℕ) (h0 : (FsHsTy ℓ Pt).denote) (d0 : (mapTy (fSortCKA ℓ Pt) d).denote)
    (ρ_rest : Env (MCtx Γ)) (hh0 : MbHsInv q qep' (used + 1) (used + 1) used h0) :
    let eCs : Expr (FO(B0)) (a :: b :: .nat :: .prod (FsHsRaw ℓ Pt) d :: Γ) (.prod .bool (FsHsRaw ℓ Pt)) :=
      .pair (.bool true) (mbHsSetBookAt (.fst .v3) .v2 (.pair (.bool true) (.snd (mbHsGetBookAt (.fst .v3) .v2))))
    MbHsInv q qep' (used + 1) (used + 1) used
      ((compilePureAuxExpr (Bnd(qep', qR, B0)) eCs).eval (.cons v0 (.cons v1 (.cons sIdx' (.cons (h0, d0) ρ_rest))))).2 := by
  intro eCs
  refine on_mkFsBundle_expr (qep' := qep') (qR := qR) (B0 := B0) eCs (fun ec => MbHsInv q qep' (used + 1) (used + 1) used
      (ec.eval (.cons v0 (.cons v1 (.cons sIdx' (.cons (h0, d0) ρ_rest))))).2) fun _ _ => ?_
  dsimp only [eCs]
  simp only [mbHsSetBookAt, mbHsGetBookAt, mbHsMk, mbHsCache, mbHsTableTbl, mbHsSessionsTbl,
    mbHsBook, mbHsLfWin, compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux, Expr.eval,
    Expr.v0, Expr.v2, Expr.v3, env_cons_get_zero, env_cons_get_succ]
  refine ⟨hh0.cache_ok, hh0.tbl_len, hh0.sess_len, fun s bk hbk => ?_⟩
  by_cases hs : s = sIdx'
  · subst hs; simp only [↓reduceIte, Option.some.injEq] at hbk; subst hbk
    cases hbk0 : h0.2.2.2.1 s with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => nomatch h⟩
    | some b0 => exact hh0.book_ok s b0 hbk0
  · simp only [hs, ↓reduceIte] at hbk; exact hh0.book_ok s bk hbk

theorem fsRecv_lfWin_post {q qep' qR B0 used : ℕ}
    {a1 a2 a3 a4 : Ty (FsSig ℓ Pt)} {Γ : List (Ty (FsSig ℓ Pt))}
    (v1 : (mapTy (fSortCKA ℓ Pt) a1).denote) (v2 : (mapTy (fSortCKA ℓ Pt) a2).denote)
    (v3 : (mapTy (fSortCKA ℓ Pt) a3).denote) (ok0 : (mapTy (fSortCKA ℓ Pt) a4).denote)
    (h1 : (FsHsTy ℓ Pt).denote) (ρ_rest : Env (MCtx Γ))
    (hh1 : MbHsInv q qep' (used + 1) (used + 1) (used + 1) h1) :
    let outT : Ty (FsSig ℓ Pt) :=
      .opt (.opt (.prod (.sum (.base CryptoGames.CKA.CKASort.rs) .nat) (.prod .nat (.base CryptoGames.CKA.CKASort.msg))))
    let eLf : Expr (FO(B0)) (a1 :: a2 :: a3 :: .prod a4 (FsHsRaw ℓ Pt) :: Γ) (.prod outT (FsHsRaw ℓ Pt)) :=
      .pair .none (mbHsSetLfWin (.snd .v3) (.bool true))
    let y1 := (compilePureAuxExpr (Bnd(qep', qR, B0)) eLf).eval (.cons v1 (.cons v2 (.cons v3 (.cons (ok0, h1) ρ_rest))))
    MbHsInv q qep' (used + 1) (used + 1) (used + 1) y1.2 ∧ y1.1 = none := by
  intro outT eLf
  refine on_mkFsBundle_expr (qep' := qep') (qR := qR) (B0 := B0) eLf (fun ec =>
      let y1 := ec.eval (.cons v1 (.cons v2 (.cons v3 (.cons (ok0, h1) ρ_rest))))
      MbHsInv q qep' (used + 1) (used + 1) (used + 1) y1.2 ∧ y1.1 = none) fun _ _ => ?_
  dsimp only
  exact ⟨⟨hh1.cache_ok, hh1.tbl_len, hh1.sess_len, hh1.book_ok⟩, rfl⟩

end MonadicCerts

/-! ## §4. Generic `compilePureAuxExpr` `eval` & `exprFitsW` Lemmas -/

section GenericCPA

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι₁ : Type} {T₁ : OracleSpec ι₁}
  {I₁ : Iface S₁ T₁} {I₂ : Iface S₂ T₁} {auxTy : Ty S₂}

theorem cGsSetStP_vp_mem {Vp Rest : Type} (s1 : (Vp × Vp) × Rest) {Q : Prop} [Decidable Q] (st' vp : Vp)
    (hvp : vp = (if Q then (s1.1.1, st') else (st', s1.1.2)).1 ∨
      vp = (if Q then (s1.1.1, st') else (st', s1.1.2)).2) :
    (vp = s1.1.1 ∨ vp = s1.1.2) ∨ vp = st' := by
  by_cases hQ : Q <;> simp only [hQ, ↓reduceIte] at hvp <;> rcases hvp with rfl | rfl <;> simp

section Eval

variable (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxTy) {Γ : List (Ty S₁)}

local notation "cpa(" e ")" => compilePureAuxExpr M e
local notation "ECtx" => Env (mapCtx M.fSort auxTy Γ)

theorem eval_cpa_pair {a b : Ty S₁} (e₁ : Expr O₁ Γ a) (e₂ : Expr O₁ Γ b) (ρ : ECtx) :
    (cpa(.pair e₁ e₂)).eval ρ = ((cpa(e₁)).eval ρ, (cpa(e₂)).eval ρ) := rfl
theorem eval_cpa_fst {a b : Ty S₁} (e : Expr O₁ Γ (.prod a b)) (ρ : ECtx) :
    (cpa(.fst e)).eval ρ = ((cpa(e)).eval ρ).1 := rfl
theorem eval_cpa_snd {a b : Ty S₁} (e : Expr O₁ Γ (.prod a b)) (ρ : ECtx) :
    (cpa(.snd e)).eval ρ = ((cpa(e)).eval ρ).2 := rfl
theorem eval_cpa_some {a : Ty S₁} (e : Expr O₁ Γ a) (ρ : ECtx) :
    (cpa(.some e)).eval ρ = some ((cpa(e)).eval ρ) := rfl
theorem eval_cpa_none {a : Ty S₁} (ρ : ECtx) :
    (compilePureAuxExpr M (.none : Expr O₁ Γ (.opt a))).eval ρ = none := rfl
theorem eval_cpa_inl {a b : Ty S₁} (e : Expr O₁ Γ a) (ρ : ECtx) :
    (compilePureAuxExpr M (.inl e : Expr O₁ Γ (.sum a b))).eval ρ = Sum.inl ((cpa(e)).eval ρ) := rfl
theorem eval_cpa_inr {a b : Ty S₁} (e : Expr O₁ Γ b) (ρ : ECtx) :
    (compilePureAuxExpr M (.inr e : Expr O₁ Γ (.sum a b))).eval ρ = Sum.inr ((cpa(e)).eval ρ) := rfl
theorem eval_cpa_unit (ρ : ECtx) : (compilePureAuxExpr M (.unit : Expr O₁ Γ .unit)).eval ρ = () := rfl
theorem eval_cpa_bool (b : Bool) (ρ : ECtx) :
    (compilePureAuxExpr M (.bool b : Expr O₁ Γ .bool)).eval ρ = b := rfl
theorem eval_cpa_nat (n : ℕ) (ρ : ECtx) :
    (compilePureAuxExpr M (.nat n : Expr O₁ Γ .nat)).eval ρ = n := rfl
theorem eval_cpa_lt (e₁ e₂ : Expr O₁ Γ .nat) (ρ : ECtx) :
    (cpa(.lt e₁ e₂)).eval ρ = decide ((cpa(e₁)).eval ρ < (cpa(e₂)).eval ρ) := rfl
theorem eval_cpa_ite {a : Ty S₁} (c : Expr O₁ Γ .bool) (t f : Expr O₁ Γ a) (ρ : ECtx) :
    (cpa(.ite c t f)).eval ρ = if (cpa(c)).eval ρ then (cpa(t)).eval ρ else (cpa(f)).eval ρ := rfl
theorem eval_cpa_letE {a b : Ty S₁} (e₁ : Expr O₁ Γ a) (e₂ : Expr O₁ (a :: Γ) b) (ρ : ECtx) :
    (cpa(.letE e₁ e₂)).eval ρ = (cpa(e₂)).eval (.cons ((cpa(e₁)).eval ρ) ρ) := rfl
theorem eval_cpa_and (e₁ e₂ : Expr O₁ Γ .bool) (ρ : ECtx) :
    (cpa(.and e₁ e₂)).eval ρ = ((cpa(e₁)).eval ρ && (cpa(e₂)).eval ρ) := rfl
theorem eval_cpa_pGet {t : Ty S₁} (m : Expr O₁ Γ (.prod t t)) (p : Expr O₁ Γ .bool) (ρ : ECtx) :
    (cpa(pGet m p)).eval ρ = if (cpa(p)).eval ρ then ((cpa(m)).eval ρ).2 else ((cpa(m)).eval ρ).1 := rfl
theorem eval_cpa_pSet {t : Ty S₁} (m : Expr O₁ Γ (.prod t t)) (p : Expr O₁ Γ .bool) (v : Expr O₁ Γ t) (ρ : ECtx) :
    (cpa(pSet m p v)).eval ρ = if (cpa(p)).eval ρ then (((cpa(m)).eval ρ).1, (cpa(v)).eval ρ)
      else ((cpa(v)).eval ρ, ((cpa(m)).eval ρ).2) := rfl
theorem eval_cpa_maxN (a b : Expr O₁ Γ .nat) (ρ : ECtx) :
    (cpa(maxN a b)).eval ρ = max ((cpa(a)).eval ρ) ((cpa(b)).eval ρ) := eval_maxN (cpa(a)) (cpa(b)) ρ
theorem eval_cpa_maxAccGet (ma : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr O₁ Γ .bool) (ep : Expr O₁ Γ .nat) (ρ : ECtx) :
    (cpa(maxAccGet ma p ep)).eval ρ =
      (if (cpa(p)).eval ρ then ((cpa(ma)).eval ρ).2 else ((cpa(ma)).eval ρ).1) ((cpa(ep)).eval ρ) := rfl
theorem cpa_maxAccSet (ma : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr O₁ Γ .bool) (ep val : Expr O₁ Γ .nat) :
    cpa(maxAccSet ma p ep val) = maxAccSet (cpa(ma)) (cpa(p)) (cpa(ep)) (cpa(val)) := rfl

end Eval

theorem evalEnvMap_liftEnv1_eq {a : Ty S₂} {Γ Δ : List (Ty S₂)}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr O₂ Δ u) (ρ : Env (a :: Δ)) :
    evalEnvMap (liftEnv1 σ) ρ = Env.cons (envHd ρ) (evalEnvMap σ (envTl ρ)) := by
  cases ρ; exact evalEnvMap_liftEnv1 σ _ _
theorem evalEnvMap_liftEnvFst_eq {a rStTy : Ty S₂} {Γ Δ : List (Ty S₂)}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr O₂ Δ u) (ρ : Env (.prod a rStTy :: Δ)) :
    evalEnvMap (liftEnvFst σ) ρ = Env.cons (envHd ρ).1 (evalEnvMap σ (envTl ρ)) := by
  cases ρ; exact evalEnvMap_liftEnvFst σ _ _
theorem eval_var0_snd_eq {a b : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (.prod a b :: Δ)) :
    ((.snd (.var .zero) : Expr O₂ (.prod a b :: Δ) b)).eval ρ = (envHd ρ).2 := by cases ρ; rfl
theorem eval_wk1_var0_snd_eq {c a b : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (c :: .prod a b :: Δ)) :
    (exprWk1 (.snd (.var .zero) : Expr O₂ (.prod a b :: Δ) b)).eval ρ = (envHd (envTl ρ)).2 := by
  cases ρ with | cons _ ρ1 => cases ρ1; rfl
theorem env_cons_eta {a : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (a :: Δ)) :
    ρ = Env.cons (envHd ρ) (envTl ρ) := by cases ρ; rfl
theorem env_eta2 {a b : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (a :: b :: Δ)) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ)) (envTl (envTl ρ))) := by
  cases ρ with | cons _ ρ1 => cases ρ1; rfl
theorem env_eta3 {a b c : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (a :: b :: c :: Δ)) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ)) (.cons (envHd (envTl (envTl ρ))) (envTl (envTl (envTl ρ))))) := by
  cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ ρ2 => cases ρ2; rfl
theorem eval_wk2_var0_snd_eq {d c a b : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (d :: c :: .prod a b :: Δ)) :
    (exprWk1 (exprWk1 (.snd (.var .zero) : Expr O₂ (.prod a b :: Δ) b))).eval ρ = (envHd (envTl (envTl ρ))).2 := by
  cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ ρ2 => cases ρ2; rfl
theorem eval_wk3_var0_snd_eq {e d c a b : Ty S₂} {Δ : List (Ty S₂)} (ρ : Env (e :: d :: c :: .prod a b :: Δ)) :
    (exprWk1 (exprWk1 (exprWk1 (.snd (.var .zero) : Expr O₂ (.prod a b :: Δ) b)))).eval ρ =
      (envHd (envTl (envTl (envTl ρ)))).2 := by
  cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ ρ2 => cases ρ2 with | cons _ ρ3 => cases ρ3; rfl

section Vars

variable (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxTy) {Γ : List (Ty S₁)}

local notation "DT(" t ")" => Ty.denote (mapTy M.fSort t)

theorem eval_cpa_v0 {a : Ty S₁} (x : DT(a)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v0 : Expr O₁ (a :: Γ) a)).eval (.cons x ρ) = x := rfl
theorem eval_cpa_v1 {a b : Ty S₁} (x : DT(a)) (y : DT(b)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v1 : Expr O₁ (a :: b :: Γ) b)).eval (.cons x (.cons y ρ)) = y := rfl
theorem eval_cpa_v2 {a b c : Ty S₁} (x : DT(a)) (y : DT(b)) (z : DT(c)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v2 : Expr O₁ (a :: b :: c :: Γ) c)).eval (.cons x (.cons y (.cons z ρ))) = z := rfl
theorem eval_cpa_v3 {a b c d : Ty S₁} (x : DT(a)) (y : DT(b)) (z : DT(c)) (u : DT(d))
    (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v3 : Expr O₁ (a :: b :: c :: d :: Γ) d)).eval
      (.cons x (.cons y (.cons z (.cons u ρ)))) = u := rfl
theorem eval_cpa_v4 {a b c d e : Ty S₁} (x : DT(a)) (y : DT(b)) (z : DT(c)) (u : DT(d)) (v : DT(e))
    (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v4 : Expr O₁ (a :: b :: c :: d :: e :: Γ) e)).eval
      (.cons x (.cons y (.cons z (.cons u (.cons v ρ))))) = v := rfl
theorem eval_cpa_v5 {a b c d e f : Ty S₁} (x0 : DT(a)) (x1 : DT(b)) (x2 : DT(c)) (x3 : DT(d))
    (x4 : DT(e)) (x5 : DT(f)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v5 : Expr O₁ (a :: b :: c :: d :: e :: f :: Γ) f)).eval
      (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 ρ)))))) = x5 := rfl
theorem eval_cpa_v6 {a b c d e f g : Ty S₁} (x0 : DT(a)) (x1 : DT(b)) (x2 : DT(c)) (x3 : DT(d))
    (x4 : DT(e)) (x5 : DT(f)) (x6 : DT(g)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v6 : Expr O₁ (a :: b :: c :: d :: e :: f :: g :: Γ) g)).eval
      (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 ρ))))))) = x6 := rfl
theorem eval_cpa_v7 {a b c d e f g h : Ty S₁} (x0 : DT(a)) (x1 : DT(b)) (x2 : DT(c)) (x3 : DT(d))
    (x4 : DT(e)) (x5 : DT(f)) (x6 : DT(g)) (x7 : DT(h)) (ρ : Env (mapCtx M.fSort auxTy Γ)) :
    (compilePureAuxExpr M (.v7 : Expr O₁ (a :: b :: c :: d :: e :: f :: g :: h :: Γ) h)).eval
      (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 (.cons x7 ρ)))))))) = x7 := rfl

end Vars

section Fits

variable {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}
  (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxTy) {Γ : List (Ty S₁)}

local notation "FW(" e "," ρ ")" => exprFitsW w enc (compilePureAuxExpr M e) ρ
local notation "ECtx" => Env (mapCtx M.fSort auxTy Γ)

theorem fits_cpa_pair {a b : Ty S₁} (e₁ : Expr O₁ Γ a) (e₂ : Expr O₁ Γ b) (ρ : ECtx) :
    FW(.pair e₁ e₂, ρ) ↔ FW(e₁, ρ) ∧ FW(e₂, ρ) := Iff.rfl
theorem fits_cpa_and (e₁ e₂ : Expr O₁ Γ .bool) (ρ : ECtx) :
    FW(.and e₁ e₂, ρ) ↔ FW(e₁, ρ) ∧ FW(e₂, ρ) := Iff.rfl
theorem fits_cpa_fst {a b : Ty S₁} (e : Expr O₁ Γ (.prod a b)) (ρ : ECtx) : FW(.fst e, ρ) ↔ FW(e, ρ) := Iff.rfl
theorem fits_cpa_snd {a b : Ty S₁} (e : Expr O₁ Γ (.prod a b)) (ρ : ECtx) : FW(.snd e, ρ) ↔ FW(e, ρ) := Iff.rfl
theorem fits_cpa_some {a : Ty S₁} (e : Expr O₁ Γ a) (ρ : ECtx) : FW(.some e, ρ) ↔ FW(e, ρ) := Iff.rfl
theorem fits_cpa_inr {a b : Ty S₁} (e : Expr O₁ Γ b) (ρ : ECtx) :
    exprFitsW w enc (compilePureAuxExpr M (.inr e : Expr O₁ Γ (.sum a b))) ρ ↔ FW(e, ρ) := Iff.rfl
theorem fits_cpa_inl {a b : Ty S₁} (e : Expr O₁ Γ a) (ρ : ECtx) :
    exprFitsW w enc (compilePureAuxExpr M (.inl e : Expr O₁ Γ (.sum a b))) ρ ↔ FW(e, ρ) := Iff.rfl
theorem fits_cpa_unit (ρ : ECtx) : exprFitsW w enc (compilePureAuxExpr M (.unit : Expr O₁ Γ .unit)) ρ ↔ True := Iff.rfl
theorem fits_cpa_bool (b : Bool) (ρ : ECtx) :
    exprFitsW w enc (compilePureAuxExpr M (.bool b : Expr O₁ Γ .bool)) ρ ↔ True := Iff.rfl
theorem fits_cpa_ite {a : Ty S₁} (c : Expr O₁ Γ .bool) (t f : Expr O₁ Γ a) (ρ : ECtx) :
    FW(.ite c t f, ρ) ↔ FW(c, ρ) ∧ if (compilePureAuxExpr M c).eval ρ then FW(t, ρ) else FW(f, ρ) := Iff.rfl
theorem fits_cpa_var {a : Ty S₁} (v : Var Γ a) (ρ : ECtx) : FW(.var v, ρ) ↔ True := Iff.rfl
theorem fits_cpa_letE {a b : Ty S₁} (e₁ : Expr O₁ Γ a) (e₂ : Expr O₁ (a :: Γ) b) (ρ : ECtx) :
    FW(.letE e₁ e₂, ρ) ↔ FW(e₁, ρ) ∧ FW(e₂, .cons ((compilePureAuxExpr M e₁).eval ρ) ρ) := Iff.rfl
theorem fits_cpa_v2 {a b c : Ty S₁} (ρ : Env (mapCtx M.fSort auxTy (a :: b :: c :: Γ))) :
    exprFitsW w enc (compilePureAuxExpr M (.v2 : Expr O₁ (a :: b :: c :: Γ) c)) ρ ↔ True := Iff.rfl

end Fits

end GenericCPA

section GenericCGs

variable {S₂ : Sig} {O₂ : Ops S₂} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₂ : Iface S₂ T₁}
  {auxTy : Ty S₂} {KC Γc CCoins T I KR RSt Ks SS RS Ms Es : Type}
  {O₁ : Ops (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es)}
  {I₁ : Iface (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es) T₁}
  (M : PureAuxBundle (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es) S₂ O₁ O₂ I₁ I₂ auxTy)
  {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es))}
  {vpT : Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es)}

local notation "cpa(" e ")" => compilePureAuxExpr M e
local notation "ECtx" => Env (mapCtx M.fSort auxTy Γ)
local notation "CSig" => CryptoGames.CKA.ckaSig KC Γc CCoins T I KR RSt Ks SS RS Ms Es

theorem eval_cpa_cGsMk (a1 : Expr O₁ Γ (.prod vpT vpT)) (a2 a3 : Expr O₁ Γ .bool)
    (a4 a5 : Expr O₁ Γ (.prod .nat .nat)) (a6 : Expr O₁ Γ (.opt .nat))
    (a7 : Expr O₁ Γ (.list (@cRecTy KC Γc CCoins T I KR RSt Ks SS RS Ms Es)))
    (a8 : Expr O₁ Γ (.list posTy)) (a9 : Expr O₁ Γ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))
    (a10 : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat))) (a11 : Expr O₁ Γ (.list .nat))
    (a12 : Expr O₁ Γ (.list (.prod .bool .nat))) (ρ : ECtx) :
    (cpa(CryptoGames.SM.Engine.cGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)).eval ρ =
      ((cpa(a1)).eval ρ, (cpa(a2)).eval ρ, (cpa(a3)).eval ρ, (cpa(a4)).eval ρ, (cpa(a5)).eval ρ,
       (cpa(a6)).eval ρ, (cpa(a7)).eval ρ, (cpa(a8)).eval ρ, (cpa(a9)).eval ρ, (cpa(a10)).eval ρ,
       (cpa(a11)).eval ρ, (cpa(a12)).eval ρ) := rfl

theorem eval_cpa_cGsFields (sE : Expr O₁ Γ (cGsTy vpT)) (ρ : ECtx) :
    let sv := (cpa(sE)).eval ρ
    (cpa(cGsSt sE)).eval ρ = sv.1 ∧ (cpa(CryptoGames.SM.Engine.cGsB sE)).eval ρ = sv.2.1 ∧
    (cpa(cGsWin sE)).eval ρ = sv.2.2.1 ∧ (cpa(cGsEpoch sE)).eval ρ = sv.2.2.2.1 ∧
    (cpa(CryptoGames.SM.Engine.cGsIdx sE)).eval ρ = sv.2.2.2.2.1 ∧
    (cpa(cGsTL sE)).eval ρ = sv.2.2.2.2.2.1 ∧ (cpa(cGsTrans sE)).eval ρ = sv.2.2.2.2.2.2.1 ∧
    (cpa(CryptoGames.SM.Engine.cGsChall sE)).eval ρ = sv.2.2.2.2.2.2.2.1 ∧
    (cpa(CryptoGames.SM.Engine.cGsComp sE)).eval ρ = sv.2.2.2.2.2.2.2.2.1 ∧
    (cpa(cGsMaxAcc sE)).eval ρ = sv.2.2.2.2.2.2.2.2.2.1 ∧
    (cpa(cGsLeaks sE)).eval ρ = sv.2.2.2.2.2.2.2.2.2.2.1 ∧
    (cpa(CryptoGames.SM.Engine.cGsCorrs sE)).eval ρ = sv.2.2.2.2.2.2.2.2.2.2.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem eval_cpa_cGsSetStP (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool)
    (st' : Expr O₁ Γ vpT) (ρ : ECtx) :
    (cpa(cGsSetStP s p st')).eval ρ =
      let sv := (cpa(s)).eval ρ
      (if (cpa(p)).eval ρ then (sv.1.1, (cpa(st')).eval ρ) else ((cpa(st')).eval ρ, sv.1.2), sv.2) := rfl

theorem eval_cpa_esMk {hsT : Ty CSig} (g : Expr O₁ Γ (cGsTy vpT)) (h : Expr O₁ Γ hsT)
    (ab : Expr O₁ Γ .bool) (ρ : ECtx) :
    (cpa(esMk g h ab)).eval ρ = ((cpa(g)).eval ρ, (cpa(h)).eval ρ, (cpa(ab)).eval ρ) := rfl

theorem eval_cpa_esSetG {hsT : Ty CSig} (es : Expr O₁ Γ (esTy vpT hsT))
    (g : Expr O₁ Γ (cGsTy vpT)) (ρ : ECtx) :
    (cpa(esSetG es g)).eval ρ = ((cpa(g)).eval ρ, ((cpa(es)).eval ρ).2.1, ((cpa(es)).eval ρ).2.2) := rfl

theorem eval_cpa_esSetH {hsT : Ty CSig} (es : Expr O₁ Γ (esTy vpT hsT))
    (h : Expr O₁ Γ hsT) (ρ : ECtx) :
    (cpa(esSetH es h)).eval ρ = (((cpa(es)).eval ρ).1, (cpa(h)).eval ρ, ((cpa(es)).eval ρ).2.2) := rfl

theorem fits_cpa_cGsMk {w : ℕ} {enc : (b : S₂.Base) → S₂.den b → List Bool}
    (a1 : Expr O₁ Γ (.prod vpT vpT)) (a2 a3 : Expr O₁ Γ .bool)
    (a4 a5 : Expr O₁ Γ (.prod .nat .nat)) (a6 : Expr O₁ Γ (.opt .nat))
    (a7 : Expr O₁ Γ (.list (@cRecTy KC Γc CCoins T I KR RSt Ks SS RS Ms Es)))
    (a8 : Expr O₁ Γ (.list posTy)) (a9 : Expr O₁ Γ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))
    (a10 : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat))) (a11 : Expr O₁ Γ (.list .nat))
    (a12 : Expr O₁ Γ (.list (.prod .bool .nat))) (ρ : ECtx) :
    exprFitsW w enc (cpa(CryptoGames.SM.Engine.cGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) ρ ↔
      (exprFitsW w enc (cpa(a1)) ρ ∧ exprFitsW w enc (cpa(a2)) ρ ∧ exprFitsW w enc (cpa(a3)) ρ ∧
       exprFitsW w enc (cpa(a4)) ρ ∧ exprFitsW w enc (cpa(a5)) ρ ∧ exprFitsW w enc (cpa(a6)) ρ ∧
       exprFitsW w enc (cpa(a7)) ρ ∧ exprFitsW w enc (cpa(a8)) ρ ∧ exprFitsW w enc (cpa(a9)) ρ ∧
       exprFitsW w enc (cpa(a10)) ρ ∧ exprFitsW w enc (cpa(a11)) ρ ∧ exprFitsW w enc (cpa(a12)) ρ) := Iff.rfl

end GenericCGs

end Computational.Proofs.WordRAM.Session.SessRestRegimeRedFSAuthDlIjA
