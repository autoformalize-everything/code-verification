/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimAdapters  -- proof-setup: allow-public-import clamped_challSim_fig8SimPkg and clamped_privRedB_fig8SimPkg appear in exported results
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import fig8CertAns and SessAdvUnliftSimHoles appear in exported results
public import Computational.Proofs.WordRAM.Session.ChallSimQueryCerts  -- proof-setup: allow-public-import f8TightChalWeight appears in exported step bounds
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import ProofLib.Solvers

/-!
# Concrete `Fig8SimPkg` instantiations for `#40` (`challSim`) and `#41` (`privRedB i`) (`ChallSimPkgInst`)

**Not trusted.** Discharges `SmHandlerCerts` against `fig8CertAns` and `fig8QC`, reusing
`SessRestRegimeChallSimEqCt` for `ptEq` and `lctEq` bounds.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C)
open CryptoGames.SM (smCodec)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (SMTag atomicSig fig8CtOfV fig8CtV fig8SmCodec fig8SmIface)

namespace Computational.Proofs.WordRAM.Session.ChallSimPkgInst

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (fig8CtOfV_fig8CtV lctEqBody lpubOfV_lpubV)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimAdapters (clamped_challSim_fig8SimPkg
  clamped_privRedB_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.ChallSimHandlers (SmHandlerCerts SmQOk SmSrcIface
  smHandleBudget smSendBudget)
open Computational.Proofs.WordRAM.Session.ChallSimPosts (fig8ROutBound_and_tail_of_ans_cr
  fig8ROutBound_of_ans_ch fig8ROutBound_of_ans_dl fig8ROutBound_of_ans_ij fig8ROutBound_of_ans_tr)
open Computational.Proofs.WordRAM.Session.ChallSimQueryCerts (f8SessQueryCode_opCap_chal_XQ_le
  f8TightChalWeight tightW_q_chal)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (liftReX)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap fig8QC fig8XF fig8XI
  fig8XS)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg
  fig8_valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.Fig8SimResidualInst (fig8CertAns)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8_gsuppFiniteAll_opCap sessOpAnsCap
  sessOpAnsCap_le_primCap)
open Computational.Proofs.WordRAM.Session.SessRestRegimeChallSim (MirrorRegimeAt SmAuxT SmSrcSig)
open Computational.Proofs.WordRAM.Session.SessRestRegimeChallSimEqCt (LctEqOK deliverPtEqBound
  exprWork_lctEqBody_sessDynKit_le fig8Ct_bytes_len_le_encode tightW_q_ptEq_le)
open SessionPrim (sessPrimSpec)

/-- Non-`.cr` ceiling for `challSim` / `privRedB`. -/
@[expose] def smNonCrBound (ℓ n q : ℕ) : ℕ :=
  330 * n + 2 ^ 20 * ℓ + 2 ^ 34 * (q + 2)

private def smBtr (ℓ w n q : ℕ) : ℕ :=
  97 * (sessSendMaxF8 ℓ + 270) + f8TightChalWeight w (fig8AnsCap ℓ q n) .tr
private def smBch (ℓ w n q : ℕ) : ℕ :=
  97 * (2 * sessSendMaxF8 ℓ + 270) + f8TightChalWeight w (fig8AnsCap ℓ q n) .ch
private def smBdl (ℓ w n q : ℕ) : ℕ :=
  97 * (sessQueryMaxF8 ℓ n + 16) + f8TightChalWeight w (fig8AnsCap ℓ q n) .dl
private def smBij (ℓ w n q : ℕ) : ℕ :=
  97 * (sessQueryMaxF8 ℓ n + 16) + f8TightChalWeight w (fig8AnsCap ℓ q n) .ij
private def smBcrTight (ℓ w n q : ℕ) : ℕ :=
  97 * 3 + f8TightChalWeight w (fig8AnsCap ℓ q n) .cr
private def smBptEq (_ℓ w : ℕ) : ℕ := deliverPtEqBound 512 1024 w
private def smBlct (ℓ w : ℕ) : ℕ :=
  1377 * (((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9) / w + 1) + 1377 * 76
private def smBblank (ℓ : ℕ) : ℕ := 2754 * (ℓ / 32) + 8262

private def smMsgOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (m : LibsignalMsgPublicPart × Plain ℓ) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .msg) (toDenSM ℓ Pt .msg m)

private def smCtOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (c : Fig8C Pt) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (toDenSM ℓ Pt .ct c) ∧
    (BitCodec.encode c).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16

private def smQTrOk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (qTr : Bool × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256)) : Prop :=
  smMsgOK (Pt := Pt) w qTr.2.1 ∧ (BitCodec.encode qTr.2.1).length ≤ sessSendMaxF8 ℓ

private def smQChOk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ)
    (qCh : Bool × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256)) : Prop :=
  smMsgOK (Pt := Pt) w qCh.2.1 ∧ smMsgOK (Pt := Pt) w qCh.2.2.1 ∧
    (BitCodec.encode qCh.2.1).length ≤ sessSendMaxF8 ℓ ∧
    (BitCodec.encode qCh.2.2.1).length ≤ sessSendMaxF8 ℓ

private def smQDlOk {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (n : ℕ) (qDl : Bool × Fig8C Pt) : Prop :=
  (BitCodec.encode qDl.2).length ≤ sessQueryMaxF8 ℓ n

private theorem encode_lBlank_length (ℓ : ℕ) (m : LibsignalMsgPublicPart × Plain ℓ) :
    (BitCodec.encode (lBlank ℓ m)).length = (BitCodec.encode m).length := by
  rcases m with ⟨pub, p⟩
  change (BitCodec.encode pub ++ BitCodec.encode (default : Plain ℓ)).length =
    (BitCodec.encode pub ++ BitCodec.encode p).length
  rw [List.length_append, List.length_append, encode_plain_length, encode_plain_length]

private theorem smMsgOK_lBlank {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {m : LibsignalMsgPublicPart × Plain ℓ} (h : smMsgOK (Pt := Pt) w m) :
    smMsgOK (Pt := Pt) w (lBlank ℓ m) := by
  rcases m with ⟨pub, p⟩; refine ⟨h.1, ?_⟩
  change Fits w (BitCodec.encode (default : Plain ℓ)).length
  have h2 : Fits w (BitCodec.encode p).length := h.2
  rwa [encode_plain_length, ← encode_plain_length ℓ p]

private theorem encode_opt_bv256_len (r : Option (BitVec 256)) :
    (BitCodec.encode r).length ≤ 257 := by
  cases r with
  | none => decide
  | some v =>
      change (true :: BitCodec.encode v).length ≤ 257
      rw [List.length_cons, show (BitCodec.encode v).length = 256 from List.length_ofFn]

section PkgInst

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]

local notation "TOVAL" =>
  Computational.Proofs.ReductionDsl.MacroLift.toVal (S₁ := SmSrcSig ℓ Pt) (S₂ := atomicSig ℓ Pt)
    (fSortSM ℓ Pt) (toDenSM ℓ Pt)

private theorem encode_toQ_tr_le (p : Bool) (m : LibsignalMsgPublicPart × Plain ℓ)
    (r : Option (BitVec 256)) :
    (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ .tr (TOVAL ((SmSrcIface ℓ Pt).dom .tr) (p, m, r))) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤ (BitCodec.encode m).length + 270 := by
  have heq : (fig8SmWireBij ℓ Pt).toQ .tr (TOVAL ((SmSrcIface ℓ Pt).dom .tr) (p, m, r)) =
      .inl (.inl (.inl (.inl (ReductionDsl.boolToParty p, m, r)))) := by
    rcases m with ⟨_, _⟩
    simp only [fig8SmWireBij, Computational.Proofs.WordRAM.Session.Fig8WireBij.fig8ToQ,
      Computational.Proofs.ReductionDsl.MacroLift.toVal, toDenSM, lpubOfV_lpubV]
    cases p <;> cases r <;> rfl
  rw [heq]; have hp : (BitCodec.encode (ReductionDsl.boolToParty p)).length = 1 := by cases p <;> rfl
  have hr := encode_opt_bv256_len r
  simp only [BitCodec.encode, List.length_cons, List.length_append] at *; omega

private theorem encode_toQ_ch_le (p : Bool) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ)
    (r : Option (BitVec 256)) :
    (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ .ch (TOVAL ((SmSrcIface ℓ Pt).dom .ch) (p, m₀, m₁, r))) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤
      (BitCodec.encode m₀).length + (BitCodec.encode m₁).length + 270 := by
  have heq : (fig8SmWireBij ℓ Pt).toQ .ch (TOVAL ((SmSrcIface ℓ Pt).dom .ch) (p, m₀, m₁, r)) =
      .inl (.inl (.inl (.inr (ReductionDsl.boolToParty p, m₀, m₁, r)))) := by
    rcases m₀ with ⟨_, _⟩; rcases m₁ with ⟨_, _⟩
    simp only [fig8SmWireBij, Computational.Proofs.WordRAM.Session.Fig8WireBij.fig8ToQ,
      Computational.Proofs.ReductionDsl.MacroLift.toVal, toDenSM, lpubOfV_lpubV]
    cases p <;> cases r <;> rfl
  rw [heq]; have hp : (BitCodec.encode (ReductionDsl.boolToParty p)).length = 1 := by cases p <;> rfl
  have hr := encode_opt_bv256_len r
  simp only [BitCodec.encode, List.length_cons, List.length_append] at *; omega

private theorem encode_toQ_dl_ij_le (p : Bool) (c : Fig8C Pt) :
    (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ .dl (TOVAL ((SmSrcIface ℓ Pt).dom .dl) (p, c))) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤ (BitCodec.encode c).length + 16 ∧
    (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ .ij (TOVAL ((SmSrcIface ℓ Pt).dom .ij) (p, c))) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length ≤ (BitCodec.encode c).length + 16 := by
  have hp : (BitCodec.encode (ReductionDsl.boolToParty p)).length = 1 := by cases p <;> rfl
  constructor
  · have heq : (fig8SmWireBij ℓ Pt).toQ .dl (TOVAL ((SmSrcIface ℓ Pt).dom .dl) (p, c)) =
        .inl (.inl (.inr (ReductionDsl.boolToParty p, c))) := by
      simp only [fig8SmWireBij, Computational.Proofs.WordRAM.Session.Fig8WireBij.fig8ToQ,
        Computational.Proofs.ReductionDsl.MacroLift.toVal, toDenSM, fig8CtOfV_fig8CtV]
    rw [heq]; change (true :: false :: false :: true :: (BitCodec.encode _ ++ BitCodec.encode c)).length ≤ _
    simp only [List.length_cons, List.length_append]; omega
  · have heq : (fig8SmWireBij ℓ Pt).toQ .ij (TOVAL ((SmSrcIface ℓ Pt).dom .ij) (p, c)) =
        .inl (.inr (ReductionDsl.boolToParty p, c)) := by
      simp only [fig8SmWireBij, Computational.Proofs.WordRAM.Session.Fig8WireBij.fig8ToQ,
        Computational.Proofs.ReductionDsl.MacroLift.toVal, toDenSM, fig8CtOfV_fig8CtV]
    rw [heq]; change (true :: false :: true :: (BitCodec.encode _ ++ BitCodec.encode c)).length ≤ _
    simp only [List.length_cons, List.length_append]; omega

section PkgInstFull

variable [Inhabited Pt] [DecidableEq Pt] [Zero Pt]

private theorem lctEqOK_fig8 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))) A)
    (aux : (SmAuxT ℓ Pt).denote) (c₁ c₂ : Fig8C Pt)
    (hc₁ : (BitCodec.encode c₁).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hc₂ : (BitCodec.encode c₂).length ≤ sessQueryMaxF8 ℓ n) :
    LctEqOK (by omega)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fig8QC C K Dh encPt encT decT lam w (by omega) n q)).W
      (toDenSM ℓ Pt .ct c₁) (toDenSM ℓ Pt .ct c₂) (smBlct ℓ w) := by
  have hb1 := (fig8Ct_bytes_len_le_encode (ℓ := ℓ) c₁).trans hc₁
  have hb2 := (fig8Ct_bytes_len_le_encode (ℓ := ℓ) c₂).trans hc₂
  have hb1Len : (toDenSM ℓ Pt .ct c₁).2.2.1.1.length ≤ (48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 := by omega
  have hb2Len : (toDenSM ℓ Pt .ct c₂).2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9 := by omega
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW
  have hwn : 16 * w * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + sessQueryMaxF8 ℓ n / 9 / 32 + 10) <
      2 ^ w := by
    dsimp only [sessQueryMaxF8]
    have hconst : 16 * 192 * ((48 * 10 ^ 6 + 2 ^ 25 + 2 ^ 16) / 9 / 32 +
        (36 * 10 ^ 6 + 2 ^ 22) / 9 / 32 + 12) < 2 ^ 50 := by decide
    have hpart1 : 16 * w * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (36 * ℓ + 2 ^ 22) / 9 / 32 + 10) <
        2 ^ 50 * (q + 2) := by
      have hm : 16 * w * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (36 * ℓ + 2 ^ 22) / 9 / 32 + 10) ≤
          16 * 192 * ((48 * 10 ^ 6 + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (36 * 10 ^ 6 + 2 ^ 22) / 9 / 32 + 12) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
      bound_solve
    have hlin : 16 * w * (2 * n / 9 / 32 + 2) ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
      have : 2 * n / 9 / 32 ≤ n := by omega
      have h1 : 16 * w * (2 * n / 9 / 32 + 2) ≤ 2048 * (w + 1) * (n + 1) := by nlinarith
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
    have hsplit : 16 * w * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (2 * n + 36 * ℓ + 2 ^ 22) / 9 / 32 + 10) ≤
        16 * w * ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9 / 32 + (36 * ℓ + 2 ^ 22) / 9 / 32 + 10) +
          16 * w * (2 * n / 9 / 32 + 2) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    exact lt_of_le_of_lt hsplit (lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hpart1 hlin)
      (le_trans (by bound_solve) hHead.le))
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 16 * w * ((1 + ((toDenSM ℓ Pt .ct c₁).2.2.1.1.length + 31) / 32 + 1 +
        ((toDenSM ℓ Pt .ct c₂).2.2.1.1.length + 31) / 32 + 1 + 1) + 1) < 2 ^ w
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hwn
  · change 16 * w * ((1 + 1 + 1 + 1) + 1) < 2 ^ w; bound_solve
  · change 16 * w * ((1 + 1 + 1 + 1) + 1) < 2 ^ w; bound_solve
  · have hwork := exprWork_lctEqBody_sessDynKit_le (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt)
      (hw64 := hw64) (hw192 := hw192) RAMMacros.none hfin
      (fig8QC C K Dh encPt encT decT lam w (by omega) n q)
      (toDenSM ℓ Pt .ct c₁) (toDenSM ℓ Pt .ct c₂) aux hb1Len
    simp only [liftReX, lctEqBody, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure, inlOpsE,
      exprWork, ReductionDsl.Expr.eval, ReductionDsl.Env.get, Nat.add_zero, Nat.zero_add] at hwork
    dsimp only [smBlct]; linarith

omit [SampleableType Pt] [Inhabited Pt] [DecidableEq Pt] in
private theorem smQOk_of_fig8QinOf (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) ∧
      SmQOk (smQTrOk (ℓ := ℓ) (Pt := Pt) w) (smQChOk (ℓ := ℓ) (Pt := Pt) w)
        (smQDlOk (ℓ := ℓ) (Pt := Pt) n) (smQDlOk (ℓ := ℓ) (Pt := Pt) n) (fun _ => True)
        ((smCodec Unit (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt) Unit
          (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt)).qenc t) := by
  have hQ := fig8QinOf_hQin t ht
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW
  have hFitLen : Fits w (BitCodec.encode t).length := by
    have hl : (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n := hQ.2
    dsimp only [sessQueryMaxF8] at hl
    have h2 : 2 * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by
      have : 1 ≤ (w + 1) * (q + 3) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      nlinarith
    have h3 : 36 * ℓ + 2 ^ 22 < 2 ^ 50 := by clear hHead hQ hW h2 hl; omega
    have h4 : 2 ^ 50 ≤ 2 ^ 50 * (q + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have hsum : 2 * n + 36 * ℓ + 2 ^ 22 <
        2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) := by
      clear hHead hW hQ hl; bound_solve
    exact lt_of_le_of_lt hl (lt_trans hsum hHead)
  have hVal := fig8_valFitsW_qenc_of_natFieldsFit_and_fits t hQ.1 hFitLen
  refine ⟨hVal, ?_⟩; rcases ht with ⟨_, hfit⟩
  rcases t with (((⟨p, m, r⟩ | ⟨p, m₀, m₁, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · change (false :: false :: false :: false :: (BitCodec.encode p ++ (BitCodec.encode m ++ BitCodec.encode r))).length ≤ _ at hfit
    simp only [List.length_cons, List.length_append] at hfit
    dsimp only [SmQOk, smQTrOk, smCodec, CryptoGames.SM.smCodec]; exact ⟨hVal.2.1, by omega⟩
  · change (false :: false :: false :: true :: (BitCodec.encode p ++ (BitCodec.encode m₀ ++ (BitCodec.encode m₁ ++ BitCodec.encode r)))).length ≤ _ at hfit
    simp only [List.length_cons, List.length_append] at hfit
    dsimp only [SmQOk, smQChOk, smCodec, CryptoGames.SM.smCodec]
    exact ⟨hVal.2.1, hVal.2.2.1, by omega, by omega⟩
  · change (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ _ at hfit
    simp only [List.length_cons, List.length_append] at hfit
    dsimp only [SmQOk, smQDlOk, smCodec, CryptoGames.SM.smCodec]; omega
  · change (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ _ at hfit
    simp only [List.length_cons, List.length_append] at hfit
    dsimp only [SmQOk, smQDlOk, smCodec, CryptoGames.SM.smCodec]; omega
  · trivial

private theorem fig8Hfin {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hLawfulPt : LawfulBitCodec Pt) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8CertAns C K Dh encPt encT decT lam w n q) :=
  f8_gsuppFiniteAll_opCap (ℓ := ℓ) (w := w) (capNat := fig8CapNat) (capMax := fig8PrimCap ℓ)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hLawfulPt (sessOpAnsCap_le_primCap ℓ) (fig8AnsCap ℓ q n)
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)

private theorem smRealCerts_of_cr {Bcr : ℕ} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey)
    (hCr : ∀ p : Bool,
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
        (pos_of_ramWordWindow hWin) n q).XQ (.inr (.inr .cr)) p + 6 ≤ Bcr) :
    SmHandlerCerts (ℓ := ℓ) (w := w) (n := n) (q := q) (qep := min qep (q + 4) + 1)
      (B₀ := fig8CapNat) (pos_of_ramWordWindow hWin)
      (fig8CertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none
        (fig8Hfin (ℓ := ℓ) (n := n) (q := q) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) hLawfulPt)
        (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      idOf (smMsgOK (ℓ := ℓ) (Pt := Pt) w) (smCtOK (ℓ := ℓ) (Pt := Pt) w)
      (smQTrOk (ℓ := ℓ) (Pt := Pt) w) (smQChOk (ℓ := ℓ) (Pt := Pt) w)
      (smQDlOk (ℓ := ℓ) (Pt := Pt) n) (smQDlOk (ℓ := ℓ) (Pt := Pt) n) (fun _ => True)
      (smBtr ℓ w n q) (smBch ℓ w n q) (smBdl ℓ w n q) (smBij ℓ w n q) Bcr
      (smBptEq ℓ w) (smBlct ℓ w) (smBblank ℓ) 6 := by
  have hw64 := hWin.1; have hw192 := hWin.2; have hw0 := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll _ _ := fig8Hfin (ℓ := ℓ) (n := n) (q := q) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hLawfulPt
  refine
    { hw64 := hw64, hw192 := hw192, hℓ := hℓ
      reg := MirrorRegimeAt.of_hW hw64 hW (by omega) (Nat.succ_le_succ (min_le_right qep (q + 4)))
        (by decide : fig8CapNat ≤ 2 ^ 60)
      hBit := le_rfl
      hBlankW := by
        change 1377 * (ℓ / 32 + 2) + 1377 * (1 + (ℓ / 32 + 1)) ≤ 2754 * (ℓ / 32) + 8262; omega
      hPtEq := fun ⟨p₁, p₂⟩ =>
        tightW_q_ptEq_le (fig8SmWireBij ℓ Pt) hw64 hw192 hw0 RAMMacros.none hfin
          (fig8QC C K Dh encPt encT decT lam w hw0 n q) hPt p₁ p₂ le_rfl
      hMsgTr := fun _ _ _ h => h.1
      hMsgCh := fun _ _ _ _ h => ⟨h.1, h.2.1⟩
      hBlankTr := fun _ _ _ _ b h => by
        cases b <;> exact ⟨⟨by first | exact h.1 | exact h.2.1, by first | exact h.2.2.1 | exact h.2.2.2⟩,
          ⟨smMsgOK_lBlank (by first | exact h.1 | exact h.2.1),
            by rw [encode_lBlank_length]; first | exact h.2.2.1 | exact h.2.2.2⟩⟩
      hBlankCh := fun _ _ _ _ b h => by
        cases b <;> exact ⟨smMsgOK_lBlank (by first | exact h.1 | exact h.2.1),
          by first | exact h.1 | exact h.2.1,
          by rw [encode_lBlank_length]; first | exact h.2.2.1 | exact h.2.2.2,
          by first | exact h.2.2.1 | exact h.2.2.2⟩
      hTrQ := fun p m r h =>
        tightW_q_chal hw64 hw192 hw0 hfin .tr _
          ((encode_toQ_tr_le p m r).trans (Nat.add_le_add_right h.2 270))
      hTrA := fun _ _ _ y _ hy => by
        refine ⟨hy.2.1, ?_, fig8ROutBound_of_ans_tr (capPrim := 0) hy⟩
        rintro c rfl; refine ⟨hy.2.1, ?_⟩
        have hlen : (BitCodec.encode (some (fig8CtOfV (fig8CtV c)))).length ≤ fig8AnsCap ℓ q n .tr := hy.1
        rw [fig8CtOfV_fig8CtV (ℓ := ℓ) c] at hlen
        exact (show (BitCodec.encode c).length ≤ (true :: BitCodec.encode c).length by simp).trans hlen
      hChQ := fun p m₀ m₁ r h =>
        tightW_q_chal hw64 hw192 hw0 hfin .ch _
          ((encode_toQ_ch_le p m₀ m₁ r).trans (by
            have h1 : (BitCodec.encode m₀).length ≤ sessSendMaxF8 ℓ := h.2.2.1
            have h2 : (BitCodec.encode m₁).length ≤ sessSendMaxF8 ℓ := h.2.2.2
            exact Nat.add_le_add_right (by omega) 270))
      hChA := fun _ _ _ _ y _ hy => by
        refine ⟨hy.2.1, ?_, fig8ROutBound_of_ans_ch (capPrim := 0) hy⟩
        rintro c rfl; refine ⟨hy.2.1, ?_⟩
        have hlen : (BitCodec.encode (some (fig8CtOfV (fig8CtV c)))).length ≤ fig8AnsCap ℓ q n .ch := hy.1
        rw [fig8CtOfV_fig8CtV (ℓ := ℓ) c] at hlen
        exact (show (BitCodec.encode c).length ≤ (true :: BitCodec.encode c).length by simp).trans hlen
      hDlQ := fun p c h =>
        tightW_q_chal hw64 hw192 hw0 hfin .dl _ ((encode_toQ_dl_ij_le p c).1.trans (Nat.add_le_add_right h 16))
      hDlA := fun _ _ y _ hy => ⟨hy.2.1, fig8ROutBound_of_ans_dl (capPrim := 0) hy⟩
      hLctEq := fun c₁ c₂ hc₁ ⟨_, hc₂⟩ =>
        lctEqOK_fig8 hw64 hw192 hℓ hW hfin (idOf .A, idOf .B) c₁ c₂ hc₁.2 hc₂
      hIjQ := fun p c h =>
        tightW_q_chal hw64 hw192 hw0 hfin .ij _ ((encode_toQ_dl_ij_le p c).2.trans (Nat.add_le_add_right h 16))
      hIjA := fun _ _ y _ hy => by
        refine ⟨hy.2.1, fig8ROutBound_of_ans_ij (capPrim := 0) hy, ?_⟩
        rintro t' i' m rfl; exact ⟨Nat.lt_succ_iff.mp hy.2.2.1, Nat.lt_succ_iff.mp hy.2.2.2.1⟩
      hCrQ := fun p _ => hCr p
      hCrA := fun _ y _ hy =>
        ⟨hy.2.1, (fig8ROutBound_and_tail_of_ans_cr (capPrim := 0) hy).1,
          (fig8ROutBound_and_tail_of_ans_cr (capPrim := 0) hy).2⟩ }

private theorem smInitBudget_le_fig8XI (ℓ q : ℕ) : 300000 + 6 ≤ fig8XI ℓ q := by
  dsimp only [fig8XI]; bound_solve

private theorem smNonCr_le_bound (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (realEpoch : Option ℕ) :
    max (max (max (smBtr ℓ w n q)
      (smSendBudget (smBtr ℓ w n q) (smBch ℓ w n q) (smBblank ℓ) realEpoch))
      (smBdl ℓ w n q + q * (smBptEq ℓ w + smBlct ℓ w))) (smBij ℓ w n q) ≤
      smNonCrBound ℓ n q := by
  have hBtr : smBtr ℓ w n q ≤ smNonCrBound ℓ n q := by
    dsimp only [smBtr, smNonCrBound, f8TightChalWeight, fig8AnsCap, sessSendMaxF8]; omega
  have hBch : smBch ℓ w n q + smBblank ℓ ≤ smNonCrBound ℓ n q := by
    dsimp only [smBch, smBblank, smNonCrBound, f8TightChalWeight, fig8AnsCap, sessSendMaxF8]; omega
  have hle : smBtr ℓ w n q ≤ smBch ℓ w n q := by
    dsimp only [smBtr, smBch, f8TightChalWeight, fig8AnsCap, sessSendMaxF8]; omega
  have hSend : smSendBudget (smBtr ℓ w n q) (smBch ℓ w n q) (smBblank ℓ) realEpoch ≤
      smNonCrBound ℓ n q := by
    cases realEpoch with
    | none => exact hBtr
    | some _ => dsimp only [smSendBudget]; bound_solve
  have hIter : smBptEq ℓ w + smBlct ℓ w ≤ 2 ^ 30 := by
    have hd : ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9) / w ≤ ((48 * ℓ + 2 ^ 25 + 2 ^ 16) / 9) / 64 :=
      Nat.div_le_div_left hw64 (by decide)
    dsimp only [smBptEq, smBlct, deliverPtEqBound]; omega
  have hBdl : smBdl ℓ w n q ≤ 330 * n + 6756 * ℓ + 2 ^ 32 := by
    dsimp only [smBdl, f8TightChalWeight, fig8AnsCap, sessQueryMaxF8]; omega
  have hDl : smBdl ℓ w n q + q * (smBptEq ℓ w + smBlct ℓ w) ≤ smNonCrBound ℓ n q := by
    have hqIter := Nat.mul_le_mul_left q hIter; dsimp only [smNonCrBound]; omega
  have hBij : smBij ℓ w n q ≤ smNonCrBound ℓ n q := by
    dsimp only [smBij, smNonCrBound, f8TightChalWeight, fig8AnsCap, sessQueryMaxF8]; omega
  exact max_le (max_le (max_le hBtr hSend) hDl) hBij

/-- Closed `.cr` query-weight theorem for `fig8QC`. -/
theorem fig8QC_cr_XQ_le {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (p : Bool) :
    (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n q).XQ (.inr (.inr .cr)) p + 6 ≤ 2 ^ 42 * (q + 2) := by
  have hqlen : (BitCodec.encode (.inr ((fig8SmWireBij ℓ Pt).toQ .cr p) :
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain)).length = 3 := by cases p <;> rfl
  have h1 := f8SessQueryCode_opCap_chal_XQ_le (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (capNat := fig8CapNat)
    (pos_of_ramWordWindow hWin) hWin.2 (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) .cr p
  rw [hqlen] at h1
  exact h1.trans (by have := hWin.2; dsimp only [f8TightChalWeight, fig8AnsCap]; omega)

private theorem smHandleBudget_of_cr_le {Bcr : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hℓ : ℓ < 10 ^ 6) (realEpoch : Option ℕ) :
    smHandleBudget q (smBtr ℓ w n q) (smBch ℓ w n q) (smBdl ℓ w n q) (smBij ℓ w n q) Bcr
      (smBptEq ℓ w) (smBlct ℓ w) (smBblank ℓ) realEpoch ≤ max (smNonCrBound ℓ n q) Bcr := by
  have h1 := smNonCr_le_bound (ℓ := ℓ) (w := w) (n := n) (q := q) hw64 hw192 hℓ realEpoch
  dsimp only [smHandleBudget]
  exact max_le ((le_max_left _ _).trans (h1.trans (le_max_left _ _)))
    (max_le ((le_max_right _ _).trans (h1.trans (le_max_left _ _))) (le_max_right _ _))

private theorem fits_epoch_of_hW {i : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hi : i < min qep (q + 4) + 2) : Fits w i := by
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW
  have hmin : min qep (q + 4) + 2 ≤ 2 ^ 50 * (q + 2) := by
    have := min_le_right qep (q + 4); clear hHead hW; omega
  have hle : 2 ^ 50 * (q + 2) ≤
      2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1) := by
    clear hHead hW hmin hi; bound_solve
  exact lt_trans (lt_of_lt_of_le hi (hmin.trans hle)) hHead

end PkgInstFull
end PkgInst

section Exports

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- `#40` (`challSim`) `Fig8SimPkg` parametric in `.cr` bound `Bcr`. -/
noncomputable def challSim_fig8SimPkg_of_cr {Bcr : ℕ}
    (hCr : ∀ p : Bool, (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n q).XQ (.inr (.inr .cr)) p + 6 ≤ Bcr) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (max (smNonCrBound ℓ n q) Bcr) fig8XF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim :=
  clamped_challSim_fig8SimPkg hWin.1 hWin.2 idA idB
    (fig8Hfin (pos_of_ramWordWindow hWin) hLawfulPt)
    (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (smRealCerts_of_cr hWin hℓ hW hLawfulPt hPt (CryptoVerification.E2E.idsOf idA idB) hCr)
    (fun _ h => h) (fun _ h => h.1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).2)
    (smInitBudget_le_fig8XI ℓ q) (smHandleBudget_of_cr_le hWin.1 hWin.2 hℓ none)

/-- `#40` (`challSim`) zero-residual `Fig8SimPkg` directly at `fig8XS`. -/
noncomputable def challSim_fig8SimPkg :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.challSim :=
  (challSim_fig8SimPkg_of_cr hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
    (fig8QC_cr_XQ_le hWin)).mono_bounds le_rfl (by dsimp only [smNonCrBound, fig8XS]; omega) le_rfl

/-- `#41` (`privRedB i`) `Fig8SimPkg` parametric in `.cr` bound `Bcr`. -/
noncomputable def privRedB_fig8SimPkg_of_cr {Bcr : ℕ}
    (hCr : ∀ p : Bool, (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n q).XQ (.inr (.inr .cr)) p + 6 ≤ Bcr)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (max (smNonCrBound ℓ n q) Bcr) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i) :=
  clamped_privRedB_fig8SimPkg hWin.1 hWin.2 idA idB i
    (fig8Hfin (pos_of_ramWordWindow hWin) hLawfulPt)
    (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
    (smRealCerts_of_cr hWin hℓ hW hLawfulPt hPt (CryptoVerification.E2E.idsOf idA idB) hCr)
    (fun _ h => h) (fun _ h => h.1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).1)
    (fun t ht => (smQOk_of_fig8QinOf hWin.1 hℓ hW t ht).2)
    (fits_epoch_of_hW hWin.1 hW) (smInitBudget_le_fig8XI ℓ q)
    (smHandleBudget_of_cr_le hWin.1 hWin.2 hℓ (some i)) (fun _ => hi)

/-- `#41` (`privRedB i`) zero-residual `Fig8SimPkg` directly at `fig8XS`. -/
noncomputable def privRedB_fig8SimPkg (i : ℕ) (hi : i < qep + 1 + 1) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.privRedB i) :=
  (privRedB_fig8SimPkg_of_cr hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
    (fig8QC_cr_XQ_le hWin) i hi).mono_bounds le_rfl
    (by dsimp only [smNonCrBound, fig8XS]; omega) le_rfl

end Exports

private theorem ramWidthOK_of_mul_lt_pow {w T n : ℕ} (h : (T + n + 1) * (w + 1) < 2 ^ w) :
    RAMWidthOK w T n :=
  Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by positivity) h)

/-- Machine-checked `RAMWidthOK` witness for Regime A (`w = 64`). -/
theorem regimeA_hW : RAMWidthOK 64 (2 * sessionRAMTimeMax 64 105 100 (2 ^ 20)) (2 ^ 20) :=
  ramWidthOK_of_mul_lt_pow (by decide)

/-- Machine-checked `RAMWidthOK` witness for Regime B (`w = 192`). -/
theorem regimeB_hW :
    RAMWidthOK 192 (2 * sessionRAMTimeMax 64 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) :=
  ramWidthOK_of_mul_lt_pow (by decide)

end Computational.Proofs.WordRAM.Session.ChallSimPkgInst
