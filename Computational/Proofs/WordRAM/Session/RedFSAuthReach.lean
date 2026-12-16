/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import RedFSAuth4ArmCert, SrcROutOK, mkHandle5Arm, and SubstOK wire helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterMacroCerts  -- proof-setup: allow-public-import RouterStInv, maxWNat, ofCaps, lpubShp, and wireSaltCtShp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift  -- proof-setup: allow-public-import optPtBitsLe, ckaStBitsLe, and valFitsW helpers appear in exported signatures
public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import lPubOfExpr appears in LocalRouterOut
import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK
import Computational.Proofs.MainSecurity.BitCodecProofs

/-!
# `#47 redFSAuth` Shared Reachability Invariant & 4-Arm Split (`Session/RedFSAuthReach`, C7B-FS)

**Not trusted.** Shared router caps/shapes, canonical `FsAuthReach` invariant, `fig8QinOf`
unpackers, `SubstOK.renameM` / `wkTop3` strippers, polymorphic 5-arm peelers, `SubstSrcOK`
sampler/query rules, and `redFSAuth4ArmCert_of_arms`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (Header healEpoch)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase B BV256 Comp Env Expr IdKey Iface Ops PlainT Sig
  Ty UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig fig8HdrT fig8SmCodec
  fsRrT fsSendStT fsaeadHeaderIface lctT lctV liftRen lpubOfV lpubT lpubV wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthReach

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (redFSAuthMultiBucketProg)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length encode_sum_inl)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 envId1 evalEnvMap exprWk1
  fsMultiPureAuxBundle fsaeadMultiAtomicIface liftEnv1 liftEnv2 liftEnvFold liftEnvFst liftEnvMk3
  liftEnvPred2 routerQueryMacro routerStTy substExpr substNoQueryComp substQueryComp toFsTag)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bv8List_encode_length valFitsW_pk)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_ret)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (RedFSAuth4ArmCert SubstOK.of_false
  env_get_succ env_get_zero exprWork_of_noOpExpr isWireOnly isWireOnly_liftEnv1
  isWireOnly_liftEnvFst lExprOK_pair_noOp lExprOK_substPair_wire liftQFree_of_noOpExpr
  mkHandle5Arm noOpExpr noOpExpr_compilePureAuxExpr substOK_caseSum_wire)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (FsMultiCkaRed RouterQueryCert
  initRouterSt_valFitsW)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (SrcROutOK encode_option_some_length)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (RouterStInv lpubShp maxWNat ofCaps
  sat_bv256 sat_plain sat_u32 sat_u64 wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (valFitsW_bytes_of_len)

/-! ## §1. Router Caps, `fsAuthRInitPred`, & Router Contract -/

section CapsAndInit

@[expose] def fsAuthCapK (ℓ : ℕ) : ℕ := 36 * ℓ + 2 ^ 23
@[expose] def fsAuthCapIn (ℓ n : ℕ) : ℕ := 2 * n + 36 * ℓ + 2 ^ 23

theorem sessSendMaxF8_le_fsAuthCapK (ℓ : ℕ) : sessSendMaxF8 ℓ ≤ fsAuthCapK ℓ := by
  dsimp only [sessSendMaxF8, fsAuthCapK]; omega

theorem sessQueryMaxF8_le_fsAuthCapIn (ℓ n : ℕ) : sessQueryMaxF8 ℓ n ≤ fsAuthCapIn ℓ n := by
  dsimp only [sessQueryMaxF8, fsAuthCapIn]; omega

@[expose] def fsAuthRInitPred (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (r : (routerStTy ℓ Pt).denote) : Prop :=
  RouterStInv (fsAuthCapK ℓ) 0 (maxWNat w) r ∧ ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r

theorem fsAuthRInitPred_init (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    fsAuthRInitPred ℓ w Pt (fun _ => (false, none), fun _ => (false, none)) :=
  ⟨⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩, initRouterSt_valFitsW⟩

@[expose] def RouterRInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (capK uMax w : ℕ) (u : ℕ)
    (r : (routerStTy ℓ Pt).denote) : Prop :=
  u ≤ uMax → RouterStInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) r

@[expose] def LocalRouterIn {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (capK capIn maxNat : ℕ) :
    (g : FSHdrTag) → ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote → Prop
  | .tr, x2 =>
      Sat (aEnc ℓ Pt) fig8HdrT (ofCaps capK 0 maxNat fig8HdrT) x2.1 ∧
      Sat (aEnc ℓ Pt) lpubT (lpubShp capK) x2.2.1 ∧
      Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) x2.2.2
  | .ch, x2 =>
      Sat (aEnc ℓ Pt) fig8HdrT (ofCaps capK 0 maxNat fig8HdrT) x2.1 ∧
      Sat (aEnc ℓ Pt) lpubT (lpubShp capK) x2.2.1.1 ∧
      Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) x2.2.1.2 ∧
      Sat (aEnc ℓ Pt) lpubT (lpubShp capK) x2.2.2.1 ∧
      Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) x2.2.2.2
  | .cs, _ | .cr, _ => True
  | .dl, x2 | .ij, x2 =>
      Sat (aEnc ℓ Pt) fig8HdrT (ofCaps capK 0 maxNat fig8HdrT) x2.1 ∧
      Sat (aEnc ℓ Pt) lctT (maxNat, wireSaltCtShp capIn) x2.2

@[expose] def LocalRouterOut {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (capK capIn maxNat u : ℕ) :
    (g : FSHdrTag) → ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop
  | .tr, _, y1 | .ch, _, y1 => Sat (aEnc ℓ Pt) (.opt lctT) (u + 1, wireSaltCtShp capK) y1
  | .cs, _, y1 => Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxNat) y1
  | .cr, _, y1 => y1 = none
  | .dl, x2, y1 | .ij, x2, y1 =>
      Sat (aEnc ℓ Pt) (.opt (fsRrT (.prod lpubT PlainT)))
        ((), ((u + 1) * (maxForwardJumps + 1), (lpubShp (capIn + 72), (capK + 2, capK)))) y1 ∧
      (∀ idx pv pl, y1 = some (.inr (idx, some (pv, pl))) →
        (Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr ℓ Pt C encT (.var .zero)).eval
          (.cons x2.2.2 .nil) = some pv)

theorem localRouterOut_dl_idx_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {C : Crypto} {encT : Pt → PublicKey} {capK capIn maxNat u : ℕ}
    {x2 : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote}
    {y1 : ((fsaeadHeaderIface ℓ Pt).cod .dl).denote}
    (h : LocalRouterOut (ℓ := ℓ) (Pt := Pt) C encT capK capIn maxNat u .dl x2 y1)
    {idx : ℕ} {mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)}
    (hy : y1 = some (.inr (idx, mo))) : idx ≤ (u + 1) * (maxForwardJumps + 1) := by
  subst hy; exact h.1.1

theorem localRouterOut_ij_idx_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {C : Crypto} {encT : Pt → PublicKey} {capK capIn maxNat u : ℕ}
    {x2 : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote}
    {y1 : ((fsaeadHeaderIface ℓ Pt).cod .ij).denote}
    (h : LocalRouterOut (ℓ := ℓ) (Pt := Pt) C encT capK capIn maxNat u .ij x2 y1)
    {idx : ℕ} {mo : Option ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)}
    (hy : y1 = some (.inr (idx, mo))) : idx ≤ (u + 1) * (maxForwardJumps + 1) := by
  subst hy; exact h.1.1

theorem lPubOfExpr_eval_bytes_sum_le {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    (wsc : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) {pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote}
    (h : (Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr ℓ Pt C encT (.var .zero)).eval
      (.cons wsc .nil) = some pv) :
    pv.2.1.length + optBytesLen pv.2.2.2 ≤ wsc.1.1.length + 8 := by
  have happ : (Computational.Proofs.ReductionDsl.FsAtomicOps.opPure ℓ Pt C encT .bytesAppend8
      (.pair (.fst (.fst (.var .zero)))
        (Computational.Proofs.ReductionDsl.FsAtomicOps.opPure ℓ Pt C encT
          (.bytesLit 8 (List.replicate 8 0#8)) .unit))).eval
      (.cons wsc (.cons wsc .nil)) = wsc.1.1 ++ List.replicate 8 0#8 := by
    simp [Computational.Proofs.ReductionDsl.FsAtomicOps.opPure_eval,
      ReductionDsl.AtomicPureOp.eval, Expr.eval]
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.lPubOfExpr, Expr.eval] at h
  simp only [Computational.Proofs.ReductionDsl.FsAtomicOps.env_get_zero] at h
  rw [Computational.Proofs.ReductionDsl.FsAtomicOps.opPure_eval, happ] at h
  cases hp : (ReductionDsl.atomicPureOps ℓ Pt).eval .signalMsgParse
      (wsc.1.1 ++ List.replicate 8 0#8) with
  | none =>
    rw [show ReductionDsl.AtomicPureOp.eval ℓ Pt .signalMsgParse
      (wsc.1.1 ++ List.replicate 8 0#8) = none from hp] at h; cases h
  | some p4 =>
    rcases p4 with ⟨hdr, ct, pq, addr?⟩
    have hsum := signalMsgParse_eval_sum_le ℓ Pt (wsc.1.1 ++ List.replicate 8 0#8) hp
    rw [List.length_append, List.length_replicate] at hsum
    rw [show ReductionDsl.AtomicPureOp.eval ℓ Pt .signalMsgParse
      (wsc.1.1 ++ List.replicate 8 0#8) = some (hdr, ct, pq, addr?) from hp] at h
    dsimp only [Expr.eval, Computational.Proofs.ReductionDsl.FsAtomicOps.env_get_zero,
      Computational.Proofs.ReductionDsl.FsAtomicOps.env_get_succ] at h
    injection h with hpv; subst hpv; dsimp only; omega

end CapsAndInit

/-! ## §2. Shared Reachability Invariant `FsAuthReach` -/

section Reachability

abbrev FsAuthStTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (fSortCKA ℓ Pt)
    (@Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.fsMultiBucketRedEsTy
      (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
      (BitVec 256) (BitVec 256) (BitVec 256)
      (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))

structure FsAuthReach {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (gMain la : Bool) (tL : Option ℕ) (par : Bool) (idOf : Party → IdentityKey) (k : ℕ)
    (sr : ((FsAuthStTy ℓ Pt).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote) :
    Prop where
  valFits_s  : ValFitsW w (aEnc ℓ Pt) (FsAuthStTy ℓ Pt) sr.1.1
  valFits_r  : ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) sr.2
  aux_eq     : sr.1.2 = (idOf .A, idOf .B)
  router_inv : ∃ u ≤ 2 * (q - k), RouterStInv (fsAuthCapK ℓ) u (maxWNat w) sr.2
  vp_ok      : ∀ vp, (vp = sr.1.1.1.1.1.1 ∨ vp = sr.1.1.1.1.1.2) →
    vp.2.2.2.2.2.2 ≤ q - k ∧
    (∀ ss, vp.2.2.1 = some (.inl ss) → ss.2 ≤ q - k) ∧
    (∀ sIdx, vp.2.2.1 = some (.inr sIdx) → sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
    (∀ e > vp.2.2.2.2.2.2, vp.2.2.2.1 e = none) ∧
    (∀ e sIdx, vp.2.2.2.1 e = some (.inr sIdx) → sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1) ∧
    (∀ e rs, vp.2.2.2.1 e = some (.inl rs) →
      rs.2.1 ≤ (q - k) * (maxForwardJumps + 1) ∧ rs.2.2.length ≤ (q - k) * maxForwardJumps) ∧
    ((List.range (vp.2.2.2.2.2.2 + 1)).map fun e =>
      match vp.2.2.2.1 e with | some (.inl rs) => rs.2.2.length | _ => 0).sum ≤
      (q - k) * maxForwardJumps
  ep_le      : sr.1.1.1.1.2.2.2.1.1 ≤ qep' + 2 ∧ sr.1.1.1.1.2.2.2.1.2 ≤ qep' + 2
  idx_le     : sr.1.1.1.1.2.2.2.2.1.1 ≤ q - k ∧ sr.1.1.1.1.2.2.2.2.1.2 ≤ q - k
  tL_le      : ∀ x, sr.1.1.1.1.2.2.2.2.2.1 = some x → x ≤ qep' + 2
  trans_len  : sr.1.1.1.1.2.2.2.2.2.2.1.length ≤ q - k
  trans_ok   : ∀ rec ∈ sr.1.1.1.1.2.2.2.2.2.2.1,
    rec.1.2.1 ≤ qep' + 2 ∧ rec.1.2.2 ≤ q - k ∧
    (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) rec.2.1.1, rec.2.1.2)).length ≤ sessSendMaxF8 ℓ ∧
    (BitCodec.encode rec.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25
  chall_len  : sr.1.1.1.1.2.2.2.2.2.2.2.1.length ≤ q - k
  maxAcc_le  : ∀ e,
    sr.1.1.1.1.2.2.2.2.2.2.2.2.2.1.1 e ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat ∧
    sr.1.1.1.1.2.2.2.2.2.2.2.2.2.1.2 e ≤ max ((2 * q + 1) * (maxForwardJumps + 1)) fsCapNat
  leaks_len  : sr.1.1.1.1.2.2.2.2.2.2.2.2.2.2.1.length ≤ q - k
  corrs_len  : sr.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.length ≤ q - k
  cache_ok   : ∀ e ce sIdx, sr.1.1.1.2.1.1 e = some ce → ce.2.2.2 = some sIdx →
    sIdx ≤ (q + 1) * (qep' + 2) + (q + 1) + 1
  tbl_len    : ∀ e, (sr.1.1.1.2.1.2.1 e).length ≤ q - k + 1
  sess_len   : ∀ e, (sr.1.1.1.2.1.2.2.1 e).length ≤ q - k + 1
  book_ok    : ∀ sIdx bk, sr.1.1.1.2.1.2.2.2.1 sIdx = some bk →
    bk.2.1 ≤ q - k ∧ bk.2.2.length ≤ q - k ∧
    ∀ te ∈ bk.2.2, (BitCodec.encode te.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25

theorem FsAuthReach.mono_le {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    {gMain la : Bool} {tL : Option ℕ} {par : Bool} {idOf : Party → IdentityKey} {k₁ k₂ : ℕ}
    (hk : k₂ ≤ k₁) {sr : ((FsAuthStTy ℓ Pt).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote}
    (h : FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k₁ sr) :
    FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k₂ sr := by
  have hd : q - k₁ ≤ q - k₂ := Nat.sub_le_sub_left hk q
  have hm1 := Nat.mul_le_mul_right (maxForwardJumps + 1) hd
  have hm0 := Nat.mul_le_mul_right maxForwardJumps hd
  obtain ⟨u, hu, hrinv⟩ := h.router_inv
  exact
    { valFits_s := h.valFits_s, valFits_r := h.valFits_r, aux_eq := h.aux_eq
      router_inv := ⟨u, hu.trans (Nat.mul_le_mul_left 2 hd), hrinv⟩
      vp_ok := fun vp hvp => let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.vp_ok vp hvp
        ⟨h1.trans hd, fun ss hs => (h2 ss hs).trans hd, h3, h4, h5,
          fun e rs hrs => ⟨(h6 e rs hrs).1.trans hm1, (h6 e rs hrs).2.trans hm0⟩, h7.trans hm0⟩
      ep_le := h.ep_le, idx_le := ⟨h.idx_le.1.trans hd, h.idx_le.2.trans hd⟩
      tL_le := h.tL_le, trans_len := h.trans_len.trans hd
      trans_ok := fun rec hrec => let ⟨r1, r2, r3, r4⟩ := h.trans_ok rec hrec; ⟨r1, r2.trans hd, r3, r4⟩
      chall_len := h.chall_len.trans hd, maxAcc_le := h.maxAcc_le
      leaks_len := h.leaks_len.trans hd, corrs_len := h.corrs_len.trans hd
      cache_ok := h.cache_ok
      tbl_len := fun e => (h.tbl_len e).trans (Nat.add_le_add_right hd 1)
      sess_len := fun e => (h.sess_len e).trans (Nat.add_le_add_right hd 1)
      book_ok := fun sIdx bk hbk => let ⟨b1, b2, b3⟩ := h.book_ok sIdx bk hbk
        ⟨b1.trans hd, b2.trans hd, b3⟩ }

theorem FsAuthReach.mono {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    {gMain la : Bool} {tL : Option ℕ} {par : Bool} {idOf : Party → IdentityKey}
    (k : ℕ) (_hk : k < q)
    (sr : ((FsAuthStTy ℓ Pt).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote)
    (h : FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1) sr) :
    FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k sr :=
  h.mono_le (Nat.le_succ k)

theorem valFitsW_idKey {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (ik : IdentityKey) :
    ValFitsW w (aEnc ℓ Pt) IdKey ik :=
  valFitsW_pk (ℓ := ℓ) (Pt := Pt) hw ik.publicKey

theorem FsAuthReach.fits_and_aux {ℓ w q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    (hw : 64 ≤ w) {gMain la : Bool} {tL : Option ℕ} {par : Bool} {idOf : Party → IdentityKey}
    (k : ℕ) (_hk : k ≤ q) (s : (FsAuthStTy ℓ Pt).denote × (IdentityKey × IdentityKey))
    (r : (routerStTy ℓ Pt).denote)
    (h : FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k (s, r)) :
    ValFitsW w (aEnc ℓ Pt) (.prod (.prod (FsAuthStTy ℓ Pt) (.prod IdKey IdKey)) (routerStTy ℓ Pt))
      (s, r) ∧ s.2 = (idOf .A, idOf .B) :=
  ⟨⟨⟨h.valFits_s, ⟨valFitsW_idKey (ℓ := ℓ) (Pt := Pt) hw s.2.1,
    valFitsW_idKey (ℓ := ℓ) (Pt := Pt) hw s.2.2⟩⟩, h.valFits_r⟩, h.aux_eq⟩

end Reachability

/-! ## §3. `fig8QinOf` Unpackers -/

section QinUnpack

private theorem pub_bytes_le_of_len {ℓ : ℕ} {pub : LibsignalMsgPublicPart}
    (hpubLen : (BitCodec.encode pub).length ≤ sessSendMaxF8 ℓ) :
    (BitCodec.encode pub.pqmsg).length ≤ sessSendMaxF8 ℓ ∧
    (BitCodec.encode pub.addrs).length ≤ sessSendMaxF8 ℓ ∧
    pub.pqmsg.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen pub.addrs ≤ 4 * ℓ + 2 ^ 17 := by
  rcases pub with ⟨pn, pq, salt, addrs⟩
  have hpubEq : (BitCodec.encode ({ pn, pqmsg := pq, salt, addrs } : LibsignalMsgPublicPart)).length =
      (BitCodec.encode pn).length + (BitCodec.encode pq).length +
      (BitCodec.encode salt).length + (BitCodec.encode addrs).length := by
    change (BitCodec.encode (pn, pq, salt, addrs)).length = _; simp only [encode_prod_length]; omega
  rw [hpubEq] at hpubLen
  have hpqEnc : (BitCodec.encode pq).length ≤ sessSendMaxF8 ℓ := by omega
  have hadEnc : (BitCodec.encode addrs).length ≤ sessSendMaxF8 ℓ := by omega
  refine ⟨hpqEnc, hadEnc, ?_, ?_⟩
  · dsimp only; rw [bv8List_encode_length] at hpqEnc; dsimp only [sessSendMaxF8] at hpqEnc; omega
  · cases hAd : addrs with
    | none => simp [optBytesLen]
    | some a =>
      rw [hAd, encode_option_some_length, bv8List_encode_length] at hadEnc
      dsimp only [optBytesLen, sessSendMaxF8] at hadEnc ⊢; omega

theorem fig8Qin_tr_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hK : Fits w (fsAuthCapK ℓ)) (p : Party) (pub : LibsignalMsgPublicPart) (m : Plain ℓ)
    (rOpt : Option (BitVec 256))
    (hQin : fig8QinOf Pt ℓ w n (.inl (.inl (.inl (.inl (p, (pub, m), rOpt)))))) :
    (BitCodec.encode (pub, m)).length ≤ sessSendMaxF8 ℓ ∧
    pub.pqmsg.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen pub.addrs ≤ 4 * ℓ + 2 ^ 17 ∧
    Sat (aEnc ℓ Pt) lpubT (lpubShp (fsAuthCapK ℓ)) (lpubV (ℓ := ℓ) (Pt := Pt) pub) ∧
    Sat (aEnc ℓ Pt) PlainT (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) m := by
  have hfit : (BitCodec.encode
      ((.inl (.inl (.inl (.inl (p, (pub, m), rOpt))))) : (Fig8G Pt ℓ).Domain)).length ≤
      sessSendMaxF8 ℓ := hQin.2
  simp only [encode_sum_inl, List.length_cons, encode_prod_length] at hfit
  have hpm : (BitCodec.encode (pub, m)).length ≤ sessSendMaxF8 ℓ := by
    simp only [encode_prod_length]; omega
  obtain ⟨hpqEnc, hadEnc, hpqBytes, hadBytes⟩ :=
    pub_bytes_le_of_len (ℓ := ℓ) (pub := pub) (by rw [encode_prod_length] at hpm; omega)
  have hCapK := sessSendMaxF8_le_fsAuthCapK ℓ
  have hadSat : Sat (aEnc ℓ Pt) (.opt (B 32)) (fsAuthCapK ℓ + 2, fsAuthCapK ℓ) pub.addrs := by
    cases hAd : pub.addrs with
    | none => trivial
    | some a =>
      rw [hAd, encode_option_some_length] at hadEnc
      exact (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 a (by omega)).2
  exact ⟨hpm, hpqBytes, hadBytes,
    ⟨sat_u32 (by dsimp only [fsAuthCapK]; omega) pub.pn,
     (valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hK 32 pub.pqmsg (hpqEnc.trans hCapK)).2,
     sat_bv256 (by dsimp only [fsAuthCapK]; omega) _, hadSat⟩,
    sat_plain (by dsimp only [fsAuthCapK]; omega) m⟩

theorem trans_msg_bytes_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote} {m : Plain ℓ}
    (hpm : (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) pv, m)).length ≤ sessSendMaxF8 ℓ) :
    pv.2.1.length ≤ 4 * ℓ + 2 ^ 17 ∧ optBytesLen pv.2.2.2 ≤ 4 * ℓ + 2 ^ 17 := by
  rw [encode_prod_length] at hpm; dsimp only at hpm
  obtain ⟨_, _, hpq, had⟩ := pub_bytes_le_of_len (ℓ := ℓ) (pub := lpubOfV (ℓ := ℓ) (Pt := Pt) pv) (by omega)
  exact ⟨hpq, had⟩

theorem fig8Ct_in_unpack {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    (hIn : Fits w (fsAuthCapIn ℓ n)) (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (_hEpFit : Fits w c.1.1) (hIdxFit : Fits w c.2.1)
    (hLen : (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n) :
    (BitCodec.encode c.2.2.1.1).length ≤ sessQueryMaxF8 ℓ n ∧
    c.2.2.1.1.length ≤ n + 4 * ℓ + 2 ^ 20 ∧
    Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp (fsAuthCapIn ℓ n))
      (lctV (ℓ := ℓ) (Pt := Pt) c.2) := by
  rcases c with ⟨hdr, idx, ⟨ser, tag⟩, salt⟩
  dsimp only at hIdxFit ⊢; simp only [encode_prod_length] at hLen
  have hserEnc : (BitCodec.encode ser).length ≤ sessQueryMaxF8 ℓ n := by omega
  have hserBytes : ser.length ≤ n + 4 * ℓ + 2 ^ 20 := by
    rw [bv8List_encode_length] at hserEnc; dsimp only [sessQueryMaxF8] at hserEnc; omega
  exact ⟨hserEnc, hserBytes,
    ⟨RouterMacroCerts.le_maxWNat_of_fits hIdxFit,
     ⟨(valFitsW_bytes_of_len (ℓ := ℓ) (Pt := Pt) hIn 32 ser
        (hserEnc.trans (sessQueryMaxF8_le_fsAuthCapIn ℓ n))).2,
      sat_u64 (by dsimp only [fsAuthCapIn]; omega) tag⟩,
     sat_bv256 (by dsimp only [fsAuthCapIn]; omega) _⟩⟩

end QinUnpack

/-! ## §4. `SubstOK.renameM`, Polymorphic 5-Arm Peelers, `SubstSrcOK` Helpers & Combiner -/

section Peelers

private theorem liftEnv1_comp_liftRen {S : Sig} {O : Ops S} {a : Ty S} {Γ Γ' Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftEnv1 envMap (liftRen ren v)) =
      liftEnv1 (fun ⦃_⦄ v => envMap (ren v)) := by funext _ v; cases v <;> rfl

private theorem liftEnv2_comp_liftRen {S : Sig} {O : Ops S} {a b : Ty S} {Γ Γ' Δ : List (Ty S)}
    (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: b :: Γ) _) => liftEnv2 envMap (liftRen (liftRen ren) v)) =
      liftEnv2 (fun ⦃_⦄ v => envMap (ren v)) := by
  funext _ v; cases v with | zero => rfl | succ v' => cases v' <;> rfl

private theorem liftEnvFst_comp_liftRen {S : Sig} {O : Ops S} {a rStTy : Ty S}
    {Γ Γ' Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u)
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftEnvFst (rStTy := rStTy) envMap (liftRen ren v)) =
      liftEnvFst (rStTy := rStTy) (fun ⦃_⦄ v => envMap (ren v)) := by funext _ v; cases v <;> rfl

private theorem liftEnvFold_comp_liftRen {S : Sig} {O : Ops S} {a b rStTy : Ty S}
    {Γ Γ' Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u)
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: b :: Γ) _) =>
      liftEnvFold (rStTy := rStTy) envMap (liftRen (liftRen ren) v)) =
      liftEnvFold (rStTy := rStTy) (fun ⦃_⦄ v => envMap (ren v)) := by
  funext _ v; cases v with | zero => rfl | succ v' => cases v' <;> rfl

private theorem liftEnvPred2_comp_liftRen {S : Sig} {O : Ops S} {a x : Ty S}
    {Γ Γ' Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u)
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftEnvPred2 (x := x) envMap (liftRen ren v)) =
      liftEnvPred2 (x := x) (fun ⦃_⦄ v => envMap (ren v)) := by funext _ v; cases v <;> rfl

private theorem liftEnvMk3_comp_liftRen {S : Sig} {O : Ops S} {a y x : Ty S}
    {Γ Γ' Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u)
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftEnvMk3 (y := y) (x := x) envMap (liftRen ren v)) =
      liftEnvMk3 (y := y) (x := x) (fun ⦃_⦄ v => envMap (ren v)) := by funext _ v; cases v <;> rfl

theorem substExpr_renameM {S : Sig} {O : Ops S} {Γ Γ' Δ : List (Ty S)} {t : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (e : Expr O Γ t) :
    substExpr envMap (e.renameM ren) = substExpr (fun ⦃_⦄ v => envMap (ren v)) e := by
  induction e generalizing Γ' Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih | len _ ih | op _ _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | tconst _ ih => simp only [Expr.renameM, substExpr, ih]
  | pair _ _ iha ihb | add _ _ iha ihb | sub _ _ iha ihb | eqN _ _ iha ihb | lt _ _ iha ihb
  | and _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb => simp only [Expr.renameM, substExpr, iha, ihb]
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => simp only [Expr.renameM, substExpr, ih1, ih2, ih3]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    simp only [Expr.renameM, substExpr, iha, ihb, liftEnv1_comp_liftRen]
  | caseOpt _ _ _ ihe ihn ihs | caseSum _ _ _ ihe ihn ihs =>
    simp only [Expr.renameM, substExpr, ihe, ihn, ihs, liftEnv1_comp_liftRen]
  | foldrB _ _ _ _ ihl ihz ihf => simp only [Expr.renameM, substExpr, ihl, ihz, ihf, liftEnv2_comp_liftRen]

private theorem comp_queries_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Γ' : List (Ty S)} {t : Ty S} (qc : I.Tag → ℕ) (sc : I.smp.Samp → ℕ)
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (c : Comp O I Γ t) :
    (c.renameM ren).queries qc sc = c.queries qc sc := by
  induction c generalizing Γ' with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
    simp only [Comp.renameM, Comp.queries, ihc, ihk]
  | iter _ _ _ ih | foldM _ _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih => simp only [Comp.renameM, Comp.queries, ih]

private theorem substNoQueryComp_renameM {S : Sig} {O : Ops S}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    {Γ Γ' Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u)
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (c : Comp O I₁ Γ t)
    (h : (c.renameM ren).queries (fun _ => 1) (fun _ => 0) = 0) :
    substNoQueryComp mapSamp envMap (c.renameM ren) h =
      substNoQueryComp mapSamp (fun ⦃_⦄ v => envMap (ren v)) c
        (by rwa [comp_queries_renameM] at h) := by
  induction c generalizing Γ' Δ with
  | ret _ | sample _ _ => simp only [Comp.renameM, substNoQueryComp, substExpr_renameM]
  | query _ _ => exfalso; simp [Comp.renameM, Comp.queries] at h
  | bind _ _ ihc ihk => simp only [Comp.renameM, substNoQueryComp, ihc, ihk, liftEnv1_comp_liftRen]
  | ite _ _ _ ihc ihd => simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ihc, ihd]
  | caseOpt _ _ _ ihn ihs | caseSum _ _ _ ihn ihs =>
    simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ihn, ihs, liftEnv1_comp_liftRen]
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih =>
    cases n <;> simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ih, liftEnv1_comp_liftRen]
  | foldM K _ _ _ ih =>
    cases K <;> simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ih, liftEnv2_comp_liftRen]
  | mapM K _ _ ih | consumeFirstM K _ _ _ ih =>
    cases K with
    | zero => rfl
    | succ _ => simp only [Comp.renameM, substNoQueryComp, substExpr_renameM, ih, liftEnv1_comp_liftRen]

theorem substQueryComp_renameM {S : Sig} {O : Ops S}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    {Γ Γ' Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u)
    (rExpr : Expr O Δ rStTy) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (c : Comp O I₁ Γ t) :
    substQueryComp mapSamp qImpl envMap rExpr (c.renameM ren) =
      substQueryComp mapSamp qImpl (fun ⦃_⦄ v => envMap (ren v)) rExpr c := by
  induction c generalizing Γ' Δ with
  | ret _ | sample _ _ | query _ _ => simp only [Comp.renameM, substQueryComp, substExpr_renameM]
  | bind _ _ ihc ihk => simp only [Comp.renameM, substQueryComp, ihc, ihk, liftEnvFst_comp_liftRen]
  | ite _ _ _ ihc ihd => simp only [Comp.renameM, substQueryComp, substExpr_renameM, ihc, ihd]
  | caseOpt _ _ _ ihn ihs | caseSum _ _ _ ihn ihs =>
    simp only [Comp.renameM, substQueryComp, substExpr_renameM, ihn, ihs, liftEnv1_comp_liftRen]
  | iter _ _ _ ih => simp only [Comp.renameM, substQueryComp, substExpr_renameM, ih, liftEnvFst_comp_liftRen]
  | foldM _ _ _ _ ih => simp only [Comp.renameM, substQueryComp, substExpr_renameM, ih, liftEnvFold_comp_liftRen]
  | findM K l p ih =>
    cases K with
    | zero => rfl
    | succ K =>
      have hq := comp_queries_renameM (fun _ => 1) (fun _ => 0) ren (.findM (K + 1) l p)
      by_cases hc0 : (Comp.findM (K + 1) l p).queries (fun _ => 1) (fun _ => 0) = 0
      · have hc0r : (Comp.findM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := hq.trans hc0
        simp only [Comp.renameM, substQueryComp, hc0r, hc0, ↓reduceDIte]
        exact congrArg (fun c => Comp.bind c _)
          (substNoQueryComp_renameM mapSamp envMap ren (.findM (K + 1) l p) (hq.trans hc0))
      · have hc0' : ¬ (Comp.findM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := fun h => hc0 (hq.symm.trans h)
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte, substExpr_renameM, ih,
          liftEnvPred2_comp_liftRen]
  | anyM K l p ih =>
    cases K with
    | zero => rfl
    | succ K =>
      have hq := comp_queries_renameM (fun _ => 1) (fun _ => 0) ren (.anyM (K + 1) l p)
      by_cases hc0 : (Comp.anyM (K + 1) l p).queries (fun _ => 1) (fun _ => 0) = 0
      · have hc0r : (Comp.anyM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := hq.trans hc0
        simp only [Comp.renameM, substQueryComp, hc0r, hc0, ↓reduceDIte]
        exact congrArg (fun c => Comp.bind c _)
          (substNoQueryComp_renameM mapSamp envMap ren (.anyM (K + 1) l p) (hq.trans hc0))
      · have hc0' : ¬ (Comp.anyM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := fun h => hc0 (hq.symm.trans h)
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte, substExpr_renameM, ih,
          liftEnvPred2_comp_liftRen]
  | mapM K l p ih =>
    cases K with
    | zero => rfl
    | succ K =>
      have hq := comp_queries_renameM (fun _ => 1) (fun _ => 0) ren (.mapM (K + 1) l p)
      by_cases hc0 : (Comp.mapM (K + 1) l p).queries (fun _ => 1) (fun _ => 0) = 0
      · have hc0r : (Comp.mapM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := hq.trans hc0
        simp only [Comp.renameM, substQueryComp, hc0r, hc0, ↓reduceDIte]
        exact congrArg (fun c => Comp.bind c _)
          (substNoQueryComp_renameM mapSamp envMap ren (.mapM (K + 1) l p) (hq.trans hc0))
      · have hc0' : ¬ (Comp.mapM (K + 1) (l.renameM ren) (p.renameM (liftRen ren))).queries
            (fun _ => 1) (fun _ => 0) = 0 := fun h => hc0 (hq.symm.trans h)
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte, substExpr_renameM, ih,
          liftEnvPred2_comp_liftRen]
  | consumeFirstM K l p mk ih =>
    cases K with
    | zero => rfl
    | succ K =>
      have hq := comp_queries_renameM (fun _ => 1) (fun _ => 0) ren (.consumeFirstM (K + 1) l p mk)
      by_cases hc0 : (Comp.consumeFirstM (K + 1) l p mk).queries (fun _ => 1) (fun _ => 0) = 0
      · have hc0r : ((Comp.consumeFirstM (K + 1) l p mk).renameM ren).queries (fun _ => 1) (fun _ => 0) = 0 := hq.trans hc0
        simp only [Comp.renameM, substQueryComp,
          show (Comp.consumeFirstM (K + 1) (l.renameM ren) (p.renameM (liftRen ren)) (mk.renameM (liftRen ren))).queries (fun _ => 1) (fun _ => 0) = 0 from hc0r,
          hc0, ↓reduceDIte]
        exact congrArg (fun c => Comp.bind c _)
          (substNoQueryComp_renameM mapSamp envMap ren (.consumeFirstM (K + 1) l p mk) hc0r)
      · have hc0' : ¬ (Comp.consumeFirstM (K + 1) (l.renameM ren) (p.renameM (liftRen ren)) (mk.renameM (liftRen ren))).queries (fun _ => 1) (fun _ => 0) = 0 :=
          fun h => hc0 (hq.symm.trans h)
        simp only [Comp.renameM, substQueryComp, hc0', hc0, ↓reduceDIte, substExpr_renameM, ih,
          liftEnvPred2_comp_liftRen, liftEnvMk3_comp_liftRen]

@[expose] def envTop3 {S : Sig} {O : Ops S} {a b d x y rStTy : Ty S} :
    ∀ ⦃u⦄, Var [a, b, d] u → Expr O [.prod a rStTy, .prod b rStTy, .prod d rStTy, .prod x rStTy, y] u
  | _, .zero => .fst (.var .zero)
  | _, .succ .zero => .fst (.var (.succ .zero))
  | _, .succ (.succ .zero) => .fst (.var (.succ (.succ .zero)))

theorem isWireOnly_envTop3 {S : Sig} {O : Ops S} {a b d x y rStTy : Ty S} :
    ∀ ⦃u⦄ (v : Var [a, b, d] u),
      isWireOnly (envTop3 (O := O) (a := a) (b := b) (d := d) (x := x) (y := y) (rStTy := rStTy) v) = true
  | _, .zero | _, .succ .zero | _, .succ (.succ .zero) => rfl

@[expose] def envInitTop2 {S : Sig} {O : Ops S} {auxT rStTy : Ty S} :
    ∀ ⦃u⦄, Var [.unit, auxT] u →
      Expr O [.prod .unit rStTy, .prod auxT rStTy, .prod (.prod .unit auxT) rStTy, .unit] u
  | _, .zero => .fst (.var .zero)
  | _, .succ .zero => .fst (.var (.succ .zero))

theorem isWireOnly_envInitTop2 {S : Sig} {O : Ops S} {auxT rStTy : Ty S} :
    ∀ ⦃u⦄ (v : Var [.unit, auxT] u),
      isWireOnly (envInitTop2 (O := O) (auxT := auxT) (rStTy := rStTy) v) = true
  | _, .zero | _, .succ .zero => rfl

section SubstBase

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

theorem SubstOK.renameM {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁} {rStTy : Ty (atomicSig ℓ Pt)}
    {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₁.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₁.smp.sTy s)}
    {qImpl : (g : I₁.Tag) → Comp FOps (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)}
    {Γ Γ' Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ' u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {B : ℕ}
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) {c : Comp FOps I₁ Γ t}
    (h : SubstOK K decT hw0 enc Ans Wd mapSamp qImpl (fun ⦃_⦄ v => envMap (ren v)) rExpr P c Q B) :
    SubstOK K decT hw0 enc Ans Wd mapSamp qImpl envMap rExpr P (c.renameM ren) Q B :=
  .direct (by rw [substQueryComp_renameM]; exact h.sessOK)

theorem SubstOK.wkTop3 {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁}
    {a b d x y rStTy t : Ty (atomicSig ℓ Pt)}
    {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₁.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₁.smp.sTy s)}
    {qImpl : (g : I₁.Tag) → Comp FOps (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)}
    {rExpr : Expr FOps [.prod a rStTy, .prod b rStTy, .prod d rStTy, .prod x rStTy, y] rStTy}
    {P : Env [.prod a rStTy, .prod b rStTy, .prod d rStTy, .prod x rStTy, y] → Prop}
    {Q : Env [.prod a rStTy, .prod b rStTy, .prod d rStTy, .prod x rStTy, y] →
      (Ty.prod t rStTy).denote → Prop} {B : ℕ} {c : Comp FOps I₁ [a, b, d] t}
    (h : SubstOK K decT hw0 enc Ans Wd mapSamp qImpl
      (envTop3 (O := FOps) (a := a) (b := b) (d := d) (x := x) (y := y) (rStTy := rStTy)) rExpr P c Q B) :
    SubstOK K decT hw0 enc Ans Wd mapSamp qImpl
      (liftEnvFst (a := a) (rStTy := rStTy) (liftEnvFst (a := b) (rStTy := rStTy)
        (liftEnvFst (a := d) (rStTy := rStTy) (envFst2 (O := FOps) (a := x) (b := y) (r := rStTy)))))
      rExpr P (Comp.wkTop3 c) Q B := by
  dsimp only [Comp.wkTop3]
  exact SubstOK.renameM _ (Eq.ndrec
    (motive := fun em => SubstOK K decT hw0 enc Ans Wd mapSamp qImpl em rExpr P c Q B) h
    (by funext _ v; rcases v with _ | _ | _ | ⟨⟨⟩⟩ <;> rfl))

theorem substOK_wkTop2_of_src {S₀ : Sig} {O₀ : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₀ : Iface S₀ T₀} {I₁ : Iface (atomicSig ℓ Pt) T₀} {auxT rStTy : Ty (atomicSig ℓ Pt)} {outT : Ty S₀}
    (M : PureAuxBundle S₀ (atomicSig ℓ Pt) O₀ FOps I₀ I₁ auxT)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₁.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp FOps (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (cInit : Comp O₀ I₀ [.unit] outT)
    {P : Env [.prod .unit rStTy, .prod auxT rStTy, .prod (.prod .unit auxT) rStTy, .unit] → Prop}
    {Q : Env [.prod .unit rStTy, .prod auxT rStTy, .prod (.prod .unit auxT) rStTy, .unit] →
      (Ty.prod (mapTy M.fSort outT) rStTy).denote → Prop} {B : ℕ}
    (hSrc : SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [.unit])
      (envInitTop2 (auxT := auxT) (rStTy := rStTy)) (.snd (.var .zero)) P cInit Q B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
      (liftEnvFst (a := .unit) (rStTy := rStTy) (liftEnvFst (a := auxT) (rStTy := rStTy)
        (liftEnvFst (a := .prod .unit auxT) (rStTy := rStTy) (envId1 (O := FOps) (a := .unit)))))
      (.snd (.var .zero)) P (Comp.wkTop2 (compilePureAuxComp M cInit)) Q B := by
  dsimp only [Comp.wkTop2]
  exact SubstOK.renameM _ (Eq.ndrec
    (motive := fun em => SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl em (.snd (.var .zero))
      P (compilePureAuxComp M cInit) Q B) hSrc.substOK
    (by funext _ v; rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl))

private theorem peelSumWire_inl {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁}
    {rStTy : Ty (atomicSig ℓ Pt)}
    {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₁.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₁.smp.sTy s)}
    {qImpl : (g : I₁.Tag) → Comp FOps (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop}
    {e : Expr FOps Γ (.sum a b)} {cL : Comp FOps I₁ (a :: Γ) t} {cR : Comp FOps I₁ (b :: Γ) t}
    (xVal : a.denote) (B : ℕ) (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    (he : isWireOnly e = true) (hEq : ∀ ρ, P ρ → (substExpr envMap e).eval ρ = .inl xVal)
    (hL : SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧ envHd ρ' = xVal) cL (fun ρ' y => Q (envTl ρ') y) B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl envMap rExpr P (.caseSum e cL cR) Q B :=
  substOK_caseSum_wire (fun _ y => y = xVal) (fun _ _ => False) B henv he
    (fun ρ hp => ⟨fun _ hx => by rw [hEq ρ hp] at hx; cases hx; rfl,
      fun _ hy => by rw [hEq ρ hp] at hy; cases hy⟩) hL (SubstOK.of_false (fun _ h => h.2) _ B)

private theorem peelSumWire_inr {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁}
    {rStTy : Ty (atomicSig ℓ Pt)}
    {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₁.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₁.smp.sTy s)}
    {qImpl : (g : I₁.Tag) → Comp FOps (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop}
    {e : Expr FOps Γ (.sum a b)} {cL : Comp FOps I₁ (a :: Γ) t} {cR : Comp FOps I₁ (b :: Γ) t}
    (yVal : b.denote) (B : ℕ) (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    (he : isWireOnly e = true) (hEq : ∀ ρ, P ρ → (substExpr envMap e).eval ρ = .inr yVal)
    (hR : SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' => P (envTl ρ') ∧ envHd ρ' = yVal) cR (fun ρ' y => Q (envTl ρ') y) B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl envMap rExpr P (.caseSum e cL cR) Q B :=
  substOK_caseSum_wire (fun _ _ => False) (fun _ y => y = yVal) B henv he
    (fun ρ hp => ⟨(fun _ hx => by rw [hEq ρ hp] at hx; cases hx),
      fun _ hy => by rw [hEq ρ hp] at hy; cases hy; rfl⟩) (SubstOK.of_false (fun _ h => h.2) _ B) hR

section Handle5Arm

variable {S₀ : Sig} {O₀ : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀}
  {I₀ : Iface S₀ T₀} {I₁ : Iface (atomicSig ℓ Pt) T₀} {auxT rStTy adσ bQ : Ty (atomicSig ℓ Pt)}
  (M : PureAuxBundle S₀ (atomicSig ℓ Pt) O₀ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₀ I₁ auxT)
  (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₁.smp.sDom s) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₁.smp.sTy s))
  (qImpl : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
  {esT q0T q1T q2T q3T q4T r0T r1T r2T r3T r4T : Ty S₀}
  (cTr : Comp O₀ I₀ [q0T, .sum q0T q1T, .sum (.sum q0T q1T) q2T, .sum (.sum (.sum q0T q1T) q2T) q3T,
      .prod esT (.prod (.opt .nat) (.sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T)),
      .prod esT (.opt .nat), .sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T]
    (.prod (.sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T) (.prod esT (.opt .nat))))
  (cDl : Comp O₀ I₀ [q2T, .sum (.sum q0T q1T) q2T, .sum (.sum (.sum q0T q1T) q2T) q3T,
      .prod esT (.prod (.opt .nat) (.sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T)),
      .prod esT (.opt .nat), .sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T]
    (.prod (.sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T) (.prod esT (.opt .nat))))
  (cIj : Comp O₀ I₀ [q3T, .sum (.sum (.sum q0T q1T) q2T) q3T,
      .prod esT (.prod (.opt .nat) (.sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T)),
      .prod esT (.opt .nat), .sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T]
    (.prod (.sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T) (.prod esT (.opt .nat))))
  (cCr : Comp O₀ I₀ [q4T,
      .prod esT (.prod (.opt .nat) (.sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T)),
      .prod esT (.opt .nat), .sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T]
    (.prod (.sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T) (.prod esT (.opt .nat))))

set_option quotPrecheck false in
local notation "qSumT" => Ty.sum (.sum (.sum (.sum q0T q1T) q2T) q3T) q4T
set_option quotPrecheck false in
local notation "rSumT" => Ty.sum (.sum (.sum (.sum r0T (.opt r1T)) r2T) r3T) r4T
set_option quotPrecheck false in
local notation "envTop5" => envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
  (a := mapTy M.fSort (.prod esT (.opt .nat))) (b := mapTy M.fSort qSumT) (d := auxT)
  (x := adσ) (y := bQ) (rStTy := rStTy)
set_option quotPrecheck false in
local notation "env3_5" => liftEnvFst (a := mapTy M.fSort (.prod esT (.opt .nat))) (rStTy := rStTy)
  (liftEnvFst (a := mapTy M.fSort qSumT) (rStTy := rStTy)
    (liftEnvFst (a := auxT) (rStTy := rStTy)
      (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := adσ) (b := bQ) (r := rStTy))))
set_option quotPrecheck false in
local notation "out5D" =>
  (Ty.prod (.prod (mapTy M.fSort rSumT) (mapTy M.fSort (.prod esT (.opt .nat)))) rStTy).denote
set_option quotPrecheck false in
local notation "handle5C" => Comp.wkTop3 (compilePureAuxComp M
  (mkHandle5Arm (esT := esT) (q0T := q0T) (q1T := q1T) (q2T := q2T) (q3T := q3T) (q4T := q4T)
    (r0T := r0T) (r1T := r1T) (r2T := r2T) (r3T := r3T) (r4T := r4T) cTr cDl cIj cCr))

private theorem mkHandle5Arm_preamble (axVal : auxT.denote) (qVal : (mapTy M.fSort qSumT).denote)
    (Pre Post : ((mapTy M.fSort (.prod esT (.opt .nat))).denote × auxT.denote) × rStTy.denote → Prop)
    (QOut : (mapTy M.fSort rSumT).denote → Prop) (B : ℕ)
    (hBody :
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
        (liftEnvFst (rStTy := rStTy) envTop5) (.snd (.var .zero))
        (fun (ρ1 : Env [.prod (mapTy M.fSort (.prod esT (.prod (.opt .nat) qSumT))) rStTy,
            .prod (mapTy M.fSort (.prod esT (.opt .nat))) rStTy,
            .prod (mapTy M.fSort qSumT) rStTy, .prod auxT rStTy, .prod adσ rStTy, bQ]) =>
          (Pre (((envHd (envTl ρ1)).1, (envHd (envTl (envTl (envTl ρ1)))).1), (envHd (envTl ρ1)).2) ∧
            (envHd (envTl (envTl ρ1))).1 = qVal ∧ (envHd (envTl (envTl (envTl ρ1)))).1 = axVal) ∧
          (envHd ρ1).1.1 = (envHd (envTl ρ1)).1.1 ∧ (envHd ρ1).1.2.1 = (envHd (envTl ρ1)).1.2 ∧
          (envHd ρ1).1.2.2 = qVal ∧ (envHd ρ1).2 = (envHd (envTl ρ1)).2)
        (compilePureAuxComp M (.caseSum (.snd (.snd (.var .zero)))
          (.caseSum (.var .zero) (.caseSum (.var .zero) (.caseSum (.var .zero) cTr
            (.ret (.pair (.inl (.inl (.inl (.inr .none))))
              (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
                (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))))) cDl) cIj) cCr))
        (fun _ (v : out5D) => Post ((v.1.2, axVal), v.2) ∧ QOut v.1.1) B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3_5 (.snd (.var .zero))
      (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = qVal ∧ (envHd (envTl (envTl ρ))).1 = axVal)
      handle5C (fun _ (v : out5D) => Post ((v.1.2, axVal), v.2) ∧ QOut v.1.1) B := by
  refine SubstOK.wkTop3 ?_
  have hW3 := isWireOnly_envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    (a := mapTy M.fSort (.prod esT (.opt .nat))) (b := mapTy M.fSort qSumT) (d := auxT)
    (x := adσ) (y := bQ) (rStTy := rStTy)
  dsimp only [mapTy, mkHandle5Arm, compilePureAuxComp, compilePureAuxExpr,
    ReductionDsl.MacroLift.mapVarAux]
  refine SubstOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le
  exact SubstOK.bind (Bc := 0) (Bk := B)
    (fun ρ v => v.1.1 = (envHd ρ).1.1 ∧ v.1.2.1 = (envHd ρ).1.2 ∧
      v.1.2.2 = qVal ∧ v.2 = (envHd ρ).2)
    (.ret (lExprOK_substPair_wire (rExpr := .snd (.var .zero)) hW3 rfl rfl fun ρ hp => by
      simp only [envTop3, substExpr, Expr.eval, env_get_succ, env_get_zero]
      exact ⟨trivial, trivial, hp.2.1, trivial⟩)) hBody

set_option quotPrecheck false in
local notation "hW3_5" =>
  isWireOnly_liftEnvFst (a := mapTy M.fSort (.prod esT (.prod (.opt .nat) qSumT))) (rStTy := rStTy)
    (isWireOnly_envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (a := mapTy M.fSort (.prod esT (.opt .nat))) (b := mapTy M.fSort qSumT) (d := auxT)
      (x := adσ) (y := bQ) (rStTy := rStTy))

theorem mkHandle5Arm_tr_substOK (axVal : auxT.denote) (xTr : (mapTy M.fSort q0T).denote)
    (Pre Post : ((mapTy M.fSort (.prod esT (.opt .nat))).denote × auxT.denote) × rStTy.denote → Prop)
    (QOut : (mapTy M.fSort rSumT).denote → Prop) (B : ℕ)
    (hArm :
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl
        (Γ := [q0T, .sum q0T q1T, .sum (.sum q0T q1T) q2T, .sum (.sum (.sum q0T q1T) q2T) q3T,
          .prod esT (.prod (.opt .nat) qSumT), .prod esT (.opt .nat), qSumT])
        (liftEnv1 (liftEnv1 (liftEnv1 (liftEnv1 (liftEnvFst (rStTy := rStTy) envTop5)))))
        (exprWk1 (exprWk1 (exprWk1 (exprWk1 (.snd (.var .zero))))))
        (fun ρ5 => let ρ1 := envTl (envTl (envTl (envTl ρ5)))
          Pre ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), axVal), (envHd ρ1).2) ∧
          envHd ρ5 = xTr ∧ (envHd (envTl (envTl (envTl ρ1)))).1 = axVal) cTr
        (fun _ (v : out5D) => Post ((v.1.2, axVal), v.2) ∧ QOut v.1.1) B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3_5 (.snd (.var .zero))
      (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = .inl (.inl (.inl (.inl xTr))) ∧ (envHd (envTl (envTl ρ))).1 = axVal)
      handle5C (fun _ (v : out5D) => Post ((v.1.2, axVal), v.2) ∧ QOut v.1.1) B := by
  have hW3 := hW3_5
  refine mkHandle5Arm_preamble M mapSamp qImpl cTr cDl cIj cCr axVal (.inl (.inl (.inl (.inl xTr)))) Pre Post QOut B ?_
  dsimp only [compilePureAuxComp, compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux]
  refine peelSumWire_inl (Sum.inl (Sum.inl (Sum.inl xTr))) B hW3 rfl
    (fun _ hp => by simpa only [substExpr, liftEnvFst, Expr.eval, env_get_zero] using hp.2.2.2.1) ?_
  refine peelSumWire_inl (Sum.inl (Sum.inl xTr)) B (isWireOnly_liftEnv1 hW3) rfl
    (fun _ hp => by simpa only [substExpr, liftEnv1, Expr.eval, env_get_zero] using hp.2) ?_
  refine peelSumWire_inl (Sum.inl xTr) B (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hW3)) rfl
    (fun _ hp => by simpa only [substExpr, liftEnv1, Expr.eval, env_get_zero] using hp.2) ?_
  refine peelSumWire_inl xTr B (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hW3))) rfl
    (fun _ hp => by simpa only [substExpr, liftEnv1, Expr.eval, env_get_zero] using hp.2) ?_
  exact hArm.substOK.conseq
    (fun ρ5 ⟨⟨⟨⟨⟨⟨hPre, _, hAx⟩, hesEq, hwinEq, _, hrEq⟩, _⟩, _⟩, _⟩, hxEq⟩ =>
      ⟨by rw [show ((envHd (envTl (envTl (envTl (envTl ρ5))))).1.1,
            (envHd (envTl (envTl (envTl (envTl ρ5))))).1.2.1) = _ from Prod.ext hesEq hwinEq,
          hrEq, ← hAx]; exact hPre, hxEq, hAx⟩) (fun _ _ _ hq => hq) le_rfl

theorem mkHandle5Arm_dl_substOK (axVal : auxT.denote) (xDl : (mapTy M.fSort q2T).denote)
    (Pre Post : ((mapTy M.fSort (.prod esT (.opt .nat))).denote × auxT.denote) × rStTy.denote → Prop)
    (QOut : (mapTy M.fSort rSumT).denote → Prop) (B : ℕ)
    (hArm :
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl
        (Γ := [q2T, .sum (.sum q0T q1T) q2T, .sum (.sum (.sum q0T q1T) q2T) q3T,
          .prod esT (.prod (.opt .nat) qSumT), .prod esT (.opt .nat), qSumT])
        (liftEnv1 (liftEnv1 (liftEnv1 (liftEnvFst (rStTy := rStTy) envTop5))))
        (exprWk1 (exprWk1 (exprWk1 (.snd (.var .zero)))))
        (fun ρ4 => let ρ1 := envTl (envTl (envTl ρ4))
          Pre ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), axVal), (envHd ρ1).2) ∧
          envHd ρ4 = xDl ∧ (envHd (envTl (envTl (envTl ρ1)))).1 = axVal) cDl
        (fun _ (v : out5D) => Post ((v.1.2, axVal), v.2) ∧ QOut v.1.1) B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3_5 (.snd (.var .zero))
      (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = .inl (.inl (.inr xDl)) ∧ (envHd (envTl (envTl ρ))).1 = axVal)
      handle5C (fun _ (v : out5D) => Post ((v.1.2, axVal), v.2) ∧ QOut v.1.1) B := by
  have hW3 := hW3_5
  refine mkHandle5Arm_preamble M mapSamp qImpl cTr cDl cIj cCr axVal (.inl (.inl (.inr xDl))) Pre Post QOut B ?_
  dsimp only [compilePureAuxComp, compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux]
  refine peelSumWire_inl (Sum.inl (Sum.inr xDl)) B hW3 rfl
    (fun _ hp => by simpa only [substExpr, liftEnvFst, Expr.eval, env_get_zero] using hp.2.2.2.1) ?_
  refine peelSumWire_inl (Sum.inr xDl) B (isWireOnly_liftEnv1 hW3) rfl
    (fun _ hp => by simpa only [substExpr, liftEnv1, Expr.eval, env_get_zero] using hp.2) ?_
  refine peelSumWire_inr xDl B (isWireOnly_liftEnv1 (isWireOnly_liftEnv1 hW3)) rfl
    (fun _ hp => by simpa only [substExpr, liftEnv1, Expr.eval, env_get_zero] using hp.2) ?_
  exact hArm.substOK.conseq
    (fun ρ4 ⟨⟨⟨⟨⟨hPre, _, hAx⟩, hesEq, hwinEq, _, hrEq⟩, _⟩, _⟩, hxEq⟩ =>
      ⟨by rw [show ((envHd (envTl (envTl (envTl ρ4)))).1.1,
            (envHd (envTl (envTl (envTl ρ4)))).1.2.1) = _ from Prod.ext hesEq hwinEq,
          hrEq, ← hAx]; exact hPre, hxEq, hAx⟩) (fun _ _ _ hq => hq) le_rfl

theorem mkHandle5Arm_ij_substOK (axVal : auxT.denote) (xIj : (mapTy M.fSort q3T).denote)
    (Pre Post : ((mapTy M.fSort (.prod esT (.opt .nat))).denote × auxT.denote) × rStTy.denote → Prop)
    (QOut : (mapTy M.fSort rSumT).denote → Prop) (B : ℕ)
    (hArm :
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl
        (Γ := [q3T, .sum (.sum (.sum q0T q1T) q2T) q3T,
          .prod esT (.prod (.opt .nat) qSumT), .prod esT (.opt .nat), qSumT])
        (liftEnv1 (liftEnv1 (liftEnvFst (rStTy := rStTy) envTop5)))
        (exprWk1 (exprWk1 (.snd (.var .zero))))
        (fun ρ3 => let ρ1 := envTl (envTl ρ3)
          Pre ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), axVal), (envHd ρ1).2) ∧
          envHd ρ3 = xIj ∧ (envHd (envTl (envTl (envTl ρ1)))).1 = axVal) cIj
        (fun _ (v : out5D) => Post ((v.1.2, axVal), v.2) ∧ QOut v.1.1) B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3_5 (.snd (.var .zero))
      (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = .inl (.inr xIj) ∧ (envHd (envTl (envTl ρ))).1 = axVal)
      handle5C (fun _ (v : out5D) => Post ((v.1.2, axVal), v.2) ∧ QOut v.1.1) B := by
  have hW3 := hW3_5
  refine mkHandle5Arm_preamble M mapSamp qImpl cTr cDl cIj cCr axVal (.inl (.inr xIj)) Pre Post QOut B ?_
  dsimp only [compilePureAuxComp, compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux]
  refine peelSumWire_inl (Sum.inr xIj) B hW3 rfl
    (fun _ hp => by simpa only [substExpr, liftEnvFst, Expr.eval, env_get_zero] using hp.2.2.2.1) ?_
  refine peelSumWire_inr xIj B (isWireOnly_liftEnv1 hW3) rfl
    (fun _ hp => by simpa only [substExpr, liftEnv1, Expr.eval, env_get_zero] using hp.2) ?_
  exact hArm.substOK.conseq
    (fun ρ3 ⟨⟨⟨⟨hPre, _, hAx⟩, hesEq, hwinEq, _, hrEq⟩, _⟩, hxEq⟩ =>
      ⟨by rw [show ((envHd (envTl (envTl ρ3))).1.1,
            (envHd (envTl (envTl ρ3))).1.2.1) = _ from Prod.ext hesEq hwinEq,
          hrEq, ← hAx]; exact hPre, hxEq, hAx⟩) (fun _ _ _ hq => hq) le_rfl

theorem mkHandle5Arm_cr_substOK (axVal : auxT.denote) (xCr : (mapTy M.fSort q4T).denote)
    (Pre Post : ((mapTy M.fSort (.prod esT (.opt .nat))).denote × auxT.denote) × rStTy.denote → Prop)
    (QOut : (mapTy M.fSort rSumT).denote → Prop) (B : ℕ)
    (hArm :
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl
        (Γ := [q4T, .prod esT (.prod (.opt .nat) qSumT), .prod esT (.opt .nat), qSumT])
        (liftEnv1 (liftEnvFst (rStTy := rStTy) envTop5))
        (exprWk1 (.snd (.var .zero)))
        (fun ρ2 => let ρ1 := envTl ρ2
          Pre ((((envHd ρ1).1.1, (envHd ρ1).1.2.1), axVal), (envHd ρ1).2) ∧
          envHd ρ2 = xCr ∧ (envHd (envTl (envTl (envTl ρ1)))).1 = axVal) cCr
        (fun _ (v : out5D) => Post ((v.1.2, axVal), v.2) ∧ QOut v.1.1) B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3_5 (.snd (.var .zero))
      (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = .inr xCr ∧ (envHd (envTl (envTl ρ))).1 = axVal)
      handle5C (fun _ (v : out5D) => Post ((v.1.2, axVal), v.2) ∧ QOut v.1.1) B := by
  have hW3 := hW3_5
  refine mkHandle5Arm_preamble M mapSamp qImpl cTr cDl cIj cCr axVal (.inr xCr) Pre Post QOut B ?_
  dsimp only [compilePureAuxComp, compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux]
  refine peelSumWire_inr xCr B hW3 rfl
    (fun _ hp => by simpa only [substExpr, liftEnvFst, Expr.eval, env_get_zero] using hp.2.2.2.1) ?_
  exact hArm.substOK.conseq
    (fun ρ2 ⟨⟨⟨hPre, _, hAx⟩, hesEq, hwinEq, _, hrEq⟩, hxEq⟩ =>
      ⟨by rw [show ((envHd (envTl ρ2)).1.1, (envHd (envTl ρ2)).1.2.1) = _ from Prod.ext hesEq hwinEq,
          hrEq, ← hAx]; exact hPre, hxEq, hAx⟩) (fun _ _ _ hq => hq) le_rfl

end Handle5Arm

end SubstBase

private theorem envFitsW_tl {w : ℕ} {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {a : Ty S} {Γ : List (Ty S)} {ρ : Env (a :: Γ)} (h : EnvFitsW w enc ρ) :
    EnvFitsW w enc (envTl ρ) := by rcases ρ with _ | ⟨_, _⟩; exact h.2

theorem fsMultiDomEq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [SampleableType Pt] (g : FSHdrTag) :
    mapTy (fSortCKA ℓ Pt)
      ((CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
        (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))).dom g) =
    Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)) := by cases g <;> rfl

theorem fsMultiCodEq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [SampleableType Pt] (g : FSHdrTag) :
    mapTy (fSortCKA ℓ Pt)
      ((CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
        (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))).cod g) =
    (fsaeadHeaderIface ℓ Pt).cod (toFsTag g) := by cases g <;> rfl

section FsMultiSrcRules

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "fsMultiSrcIface" =>
  CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
    (BitVec 256) (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
    (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

local notation "FsBnd(" qep' "," qR "," B0 ")" =>
  fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
local notation "FsQImpl(" st "," la "," sIdx "," qR ")" =>
  routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) st la sIdx qR

private theorem substOK_sample_unit_fsMulti (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    {Γ' Δ : List (Ty (atomicSig ℓ Pt))} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr FOps Δ u)
    (rExpr : Expr FOps Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    {s' : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp} {B : ℕ}
    {Q : Env Δ → (Ty.prod ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s') (routerStTy ℓ Pt)).denote → Prop}
    (hSamp : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ' : Env (.prod .unit (routerStTy ℓ Pt) :: Δ) => P (envTl ρ') ∧ envHd ρ' = ((), rExpr.eval (envTl ρ')))
      (Computational.Proofs.WordRAM.Session.LiftReC.liftReC C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) hw0 (.sample (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) s' .unit))
      (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ'))) B) :
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp (FsQImpl(stage, la, sIdx, qR))
      (liftEnvFst (a := .unit) (rStTy := routerStTy ℓ Pt) envMap) (.snd (.var .zero))
      (fun ρ' : Env (.prod .unit (routerStTy ℓ Pt) :: Δ) => P (envTl ρ') ∧ envHd ρ' = ((), rExpr.eval (envTl ρ')))
      (.sample (I := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) s' .unit) (fun ρ' y => Q (envTl ρ') y) B := by
  refine SubstOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
  exact SubstOK.sample _ (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ'))) hSamp
    ⟨rfl, fun ρ'' hp'' _ => ⟨⟨trivial, trivial⟩, le_rfl, by
      rcases ρ'' with _ | ⟨y, _ | ⟨⟨_, rVal⟩, ρ⟩⟩
      have hrEq : rVal = rExpr.eval ρ := congrArg Prod.snd hp''.1.2; subst hrEq; exact hp''.2⟩⟩

private theorem unit_pair_sessOK {qep' qR B0 : ℕ} {Γ : List _} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var _ u → Expr FOps Δ u) (rExpr : Expr FOps Δ (routerStTy ℓ Pt))
    {P : Env Δ → Prop} (hrNo : noOpExpr rExpr = true)
    (hrFit : ∀ ρ, P ρ → exprFitsW w (aEnc ℓ Pt) rExpr ρ) :
    SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.pair (substExpr envMap (compilePureAuxExpr (FsBnd(qep', qR, B0)) (Γ := Γ) .unit)) rExpr))
      (fun ρ v => v = ((), rExpr.eval ρ)) 0 := by
  have hPairNo : noOpExpr (.pair (substExpr envMap
      (compilePureAuxExpr (FsBnd(qep', qR, B0)) (Γ := Γ) .unit)) rExpr) = true := by
    simp [compilePureAuxExpr, substExpr, noOpExpr, hrNo]
  exact SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hPairNo) (fun ρ hp _ => ⟨trivial, hrFit ρ hp⟩)
    (fun _ _ _ => rfl) (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hPairNo ρ))

theorem SubstSrcOK.sample_bv256_fsMulti (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    {Γ : List _} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var _ u → Expr FOps Δ u) (rExpr : Expr FOps Δ (routerStTy ℓ Pt))
    {P : Env Δ → Prop} (hrNo : noOpExpr rExpr = true)
    (hrFit : ∀ ρ, P ρ → exprFitsW w (aEnc ℓ Pt) rExpr ρ)
    (s : CKASamp) (hs : s = .kr ∨ s = .kc ∨ s = .ccoins ∨ s = .k) {Bbv : ℕ}
    (hBv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv ∧
      (∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).smp.samp
          (UniformSamplerTag.base AtomicBaseUnif.bv256) ()),
        ValFitsW w (aEnc ℓ Pt) (.base .bv256) y))
    (Q : Env Δ → (Ty.prod BV256 (routerStTy ℓ Pt)).denote → Prop)
    (hQ : ∀ ρ (y : BitVec 256), P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (y, rExpr.eval ρ)) :
    let M := FsBnd(qep', qR, B0)
    let mapSamp : ∀ (s' : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s') →
          Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s') :=
      fun s' {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e
    ∀ (hTy : mapTy M.fSort ((fsMultiSrcIface).smp.sTy s) = BV256),
      SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp (FsQImpl(stage, la, sIdx, qR)) (Γ := Γ)
        envMap rExpr P (.sample s .unit)
        (fun ρ v => Q ρ (cast (congrArg Ty.denote hTy) v.1, v.2)) Bbv := by
  intro M mapSamp hTy
  have he := unit_pair_sessOK (idOf := idOf) (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR)
    (B0 := B0) (Γ := Γ) envMap rExpr hrNo hrFit
  have hSamp : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ' : Env (.prod .unit (routerStTy ℓ Pt) :: Δ) => P (envTl ρ') ∧ envHd ρ' = ((), rExpr.eval (envTl ρ')))
      (Computational.Proofs.WordRAM.Session.LiftReC.liftReC C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) hw0 (.sample (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (UniformSamplerTag.base AtomicUnifBase.bv256) .unit))
      (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ'))) Bbv :=
    (Computational.Proofs.WordRAM.Session.LiftReTabledSOK.SessOK.liftRe_sample_bv256 (Be := 0) .unit rfl
      (fun ρ' hp hρ' => ⟨by simp [exprFitsW], Nat.zero_le _, (hBv (envTl ρ') hp.1 (envFitsW_tl hρ')).1⟩)
      (fun ρ' hp hρ' y hy => ⟨(hBv (envTl ρ') hp.1 (envFitsW_tl hρ')).2 y hy,
        hQ (envTl ρ') y hp.1 (envFitsW_tl hρ')⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bbv).le
  rcases hs with rfl | rfl | rfl | rfl
  all_goals
    refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bbv).le
    exact SubstSrcOK.sample _ (fun ρ v => v = ((), rExpr.eval ρ)) he
      (substOK_sample_unit_fsMulti (idOf := idOf) (Ans := Ans) (Wd := Wd) stage la sIdx qep' qR B0 envMap rExpr hSamp)

theorem SubstSrcOK.sample_pt_fsMulti (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    {Γ : List _} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃u⦄, Var _ u → Expr FOps Δ u) (rExpr : Expr FOps Δ (routerStTy ℓ Pt))
    {P : Env Δ → Prop} (hrNo : noOpExpr rExpr = true)
    (hrFit : ∀ ρ, P ρ → exprFitsW w (aEnc ℓ Pt) rExpr ρ) {Bpt : ℕ}
    (hPt : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ Bpt ∧
      (∀ y, Ans (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y →
        ValFitsW w (aEnc ℓ Pt) (.base .pt) y))
    (Q : Env Δ → (Ty.prod (ReductionDsl.PtT (ℓ := ℓ) (Pt := Pt)) (routerStTy ℓ Pt)).denote → Prop)
    (hQ : ∀ ρ (y : Pt), P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Ans (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y → Q ρ (y, rExpr.eval ρ)) :
    let M := FsBnd(qep', qR, B0)
    let mapSamp : ∀ (s' : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s') →
          Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s') :=
      fun s' {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp (FsQImpl(stage, la, sIdx, qR)) (Γ := Γ)
      envMap rExpr P (.sample CKASamp.i .unit) Q Bpt := by
  intro M mapSamp
  have he := unit_pair_sessOK (idOf := idOf) (Ans := Ans) (Wd := Wd) (qep' := qep') (qR := qR)
    (B0 := B0) (Γ := Γ) envMap rExpr hrNo hrFit
  refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bpt).le
  refine SubstSrcOK.sample (M := M) (mapSamp := mapSamp) (qImpl := FsQImpl(stage, la, sIdx, qR)) (e := .unit)
    CKASamp.i (fun ρ v => v = ((), rExpr.eval ρ)) he ?_
  have hSamp : SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ' : Env (.prod .unit (routerStTy ℓ Pt) :: Δ) => P (envTl ρ') ∧ envHd ρ' = ((), rExpr.eval (envTl ρ')))
      (Computational.Proofs.WordRAM.Session.LiftReC.liftReC C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) hw0 (.sample (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (UniformSamplerTag.base AtomicUnifBase.pt) .unit))
      (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ'))) Bpt :=
    (Computational.Proofs.WordRAM.Session.LiftReTabledSOK.SessOK.liftRe_sample_pt (Be := 0) .unit rfl
      (fun ρ' hp hρ' => ⟨by simp [exprFitsW], Nat.zero_le _, (hPt (envTl ρ') hp.1 (envFitsW_tl hρ')).1⟩)
      (fun ρ' hp hρ' y hy => ⟨(hPt (envTl ρ') hp.1 (envFitsW_tl hρ')).2 y hy,
        hQ (envTl ρ') y hp.1 (envFitsW_tl hρ') hy⟩)).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bpt).le
  exact substOK_sample_unit_fsMulti (idOf := idOf) (Ans := Ans) (Wd := Wd) stage la sIdx qep' qR B0 envMap rExpr hSamp

theorem SubstSrcOK.query_router_noOp {stage la : Bool} {sIdx qep' qR B0 : ℕ}
    {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop} {qB : FSHdrTag → ℕ}
    (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv QPre QPost qB) (g : FSHdrTag) (u : ℕ)
    {Γ : List _} {Δ : List (Ty (atomicSig ℓ Pt))}
    (envMap : ∀ ⦃v⦄, Var _ v → Expr FOps Δ v) (rExpr : Expr FOps Δ (routerStTy ℓ Pt)) (e : _)
    {P : Env Δ → Prop} {Q : Env Δ → _ → Prop}
    (henvNo : ∀ ⦃v⦄ (x : Var _ v), noOpExpr (envMap x) = true)
    (heNo : noOpExpr e = true) (hrNo : noOpExpr rExpr = true)
    (hFit : ∀ ρ, P ρ → (∀ ⦃v⦄ (x : Var _ v), exprFitsW w (aEnc ℓ Pt) (envMap x) ρ) ∧
      exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e)
        (evalEnvMap envMap ρ) ∧ exprFitsW w (aEnc ℓ Pt) rExpr ρ)
    (hPre : ∀ ρ, P ρ →
      QPre g u (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g))
        ((compilePureAuxExpr (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e).eval
          (evalEnvMap envMap ρ))) ∧ RInv u (rExpr.eval ρ))
    (hPost : ∀ ρ y, P ρ →
      QPost g u (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g))
        ((compilePureAuxExpr (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e).eval
          (evalEnvMap envMap ρ)))
        (cast (congrArg Ty.denote (fsMultiCodEq ℓ Pt g)) y.1) → RInv (u + 1) y.2 → Q ρ y) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e'
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := Γ) envMap rExpr P (.query g e) Q (qB g) := by
  intro M mapSamp qImpl
  have hePair := lExprOK_pair_noOp (K := K) (decT := decT) (hw0 := hw0) (Wd := Wd)
    (envMap := envMap) (e := compilePureAuxExpr M e) (rExpr := rExpr) (P := P)
    (Q := fun ρ v => v.1 = (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) ∧
      (QPre g u (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g)) v.1) ∧ RInv u v.2))
    henvNo (noOpExpr_compilePureAuxExpr M e heNo) hrNo hFit (fun ρ hp => ⟨rfl, hPre ρ hp⟩)
  have heSess : SessOK w (aEnc ℓ Pt) Ans Wd P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.pair (substExpr envMap (compilePureAuxExpr M e)) rExpr))
      (fun ρ v => v.1 = (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) ∧
        (QPre g u (cast (congrArg Ty.denote (fsMultiDomEq ℓ Pt g)) v.1) ∧ RInv u v.2)) 0 :=
    SessOK.liftRe_ret _ hePair.1 (fun ρ hp hρ => (hePair.2 ρ hp hρ).1)
      (fun ρ hp hρ => (hePair.2 ρ hp hρ).2.2) (fun ρ hp hρ => (hePair.2 ρ hp hρ).2.1)
  refine SubstSrcOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add (qB g)).le
  refine SubstSrcOK.query (M := M) (mapSamp := mapSamp) (qImpl := qImpl) (e := e) g _ heSess ?_
  cases g
  all_goals
    refine SubstOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    exact hc.substQuery _ u (qep := qep') (B0 := B0)
      ⟨rfl, fun ρ' hp' _ => ⟨⟨trivial, trivial⟩, le_rfl, by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hp'.2.2⟩⟩
      fun ρ' y hp' hqp hri => by
        rcases ρ' with _ | ⟨⟨qv, rv⟩, ρ⟩
        have hqvEq : qv = (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) := hp'.2.1
        subst hqvEq; exact hPost ρ y hp'.1 hqp hri

end FsMultiSrcRules

/-- Transparent shorthand for the `init` / `handle`-arm obligations of `redFSAuth4ArmCert_of_arms`. -/
abbrev FsAuth4ArmInitObl {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t bInit : ℕ) : Prop :=
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
  let hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)) Ans :=
    fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
  let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
  let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
  let B0 := (q + 1) * (maxForwardJumps + 1); let sIdx := (q + 1) * (t - healEpoch tL) + j
  let qR := min (2 * q) (q + 2); let idOf := idsOf idA idB
  let gMain := decide (j = 0); let par := decide (Party.senderOf t == .A)
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
    redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
  let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
    fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
  let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
  SubstSrcOK K decT hw0 (aEnc ℓ Pt) Ans Wd M mapSamp qImpl (Γ := [.unit])
    (envInitTop2 (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)) (.snd (.var .zero))
    (fun ρ => (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ fsAuthRInitPred ℓ w Pt (envHd ρ).2)
    R.init (fun _ v => FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf q
      ((v.1.2, (idOf .A, idOf .B)), v.2)) bInit

abbrev FsAuth4ArmHandleObl {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t xS : ℕ)
    (ArmP : (Fig8G Pt ℓ).Domain → Prop) : Prop :=
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
  let hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)) Ans :=
    fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
  let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
  let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
  let B0 := (q + 1) * (maxForwardJumps + 1); let sIdx := (q + 1) * (t - healEpoch tL) + j
  let qR := min (2 * q) (q + 2); let idOf := idsOf idA idB
  let gMain := decide (j = 0); let par := decide (Party.senderOf t == .A)
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  let R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0 :=
    redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps gMain la tL par
  let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
    fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
  let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
  let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
    (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
      (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
        (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
          (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
  ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq → ArmP tq →
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
      (fun ρ => FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf (k + 1)
          (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
        (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
      (Comp.wkTop3 (compilePureAuxComp M R.handle))
      (fun _ v => FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') gMain la tL par idOf k
          ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
        SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26)
          (48 * ℓ + 2 ^ 28 * (q + 2)) tq v.1.1) xS

/-- Master 4-arm combiner assembling `R.init` + `.tr`/`.cr` + `.dl`/`.ij` into `RedFSAuth4ArmCert`. -/
theorem redFSAuth4ArmCert_of_arms {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (bInit xI xS : ℕ) (hBInit : 2 ^ 20 + bInit ≤ xI)
    (hInit : FsAuth4ArmInitObl (ℓ := ℓ) (w := w) (n := n) (q := q) hWin hLawfulPt C K idA idB Dh
      encPt encT decT lam stage la j qep' tL t bInit)
    (hTrCr : FsAuth4ArmHandleObl (ℓ := ℓ) (w := w) (n := n) (q := q) hWin hLawfulPt C K idA idB Dh
      encPt encT decT lam stage la j qep' tL t xS
      fun tq => (∃ p m rOpt, tq = .inl (.inl (.inl (.inl (p, m, rOpt))))) ∨ (∃ p, tq = .inr p))
    (hDlIj : FsAuth4ArmHandleObl (ℓ := ℓ) (w := w) (n := n) (q := q) hWin hLawfulPt C K idA idB Dh
      encPt encT decT lam stage la j qep' tL t xS
      fun tq => (∃ p c, tq = .inl (.inl (.inr (p, c)))) ∨ (∃ p c, tq = .inl (.inr (p, c)))) :
    RedFSAuth4ArmCert (ℓ := ℓ) (w := w) (n := n) (q := q) hWin hLawfulPt C K idA idB Dh encPt
      encT decT lam stage la j qep' tL t xI xS := by
  refine ⟨⟨FsAuthReach (ℓ := ℓ) (w := w) (q := q) (qep' := qep') (decide (j = 0)) la tL
      (decide (Party.senderOf t == .A)) (idsOf idA idB),
    fsAuthRInitPred ℓ w Pt, bInit, hBInit, fsAuthRInitPred_init ℓ w Pt,
    fun k s r hk hR => hR.fits_and_aux hWin.1 k hk s r,
    fun _ k hk sr hR => hR.mono k hk sr,
    substOK_wkTop2_of_src _ _ _ _ hInit, fun k hk tq hQin hNotCh => ?_⟩⟩
  rcases tq with (((⟨p, m, rOpt⟩ | ⟨p, m0, m1, rOpt⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · exact hTrCr k hk _ hQin (Or.inl ⟨p, m, rOpt, rfl⟩)
  · exact absurd rfl (hNotCh p m0 m1 rOpt)
  · exact hDlIj k hk _ hQin (Or.inl ⟨p, c, rfl⟩)
  · exact hDlIj k hk _ hQin (Or.inr ⟨p, c, rfl⟩)
  · exact hTrCr k hk _ hQin (Or.inr ⟨p, rfl⟩)

end Peelers

end Computational.Proofs.WordRAM.Session.RedFSAuthReach
