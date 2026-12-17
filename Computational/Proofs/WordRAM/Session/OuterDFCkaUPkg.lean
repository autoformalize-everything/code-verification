/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import DFPkgCka appears in exported signatures
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts
import Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness
import Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket
import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg

/-!
# `#57` (`SESS-ODF-7`, `B_cka_u`) Zero-Residual Concrete Instantiation (`OuterDFCkaUPkg`)

**Not trusted.** Closes leaf **`#57` (`SESS-ODF-7`, `B_cka_u`)** with **zero residual assumptions**
via `OuterDFRegimeShiftedPkg`, `OuterDFCkaQueryCerts.dfSimPkg_clamped_of_kitTriple`, and
`OuterDFCkaSendWitness`: `ckaUXInit`, `ckaUXStep`, `B_cka_u_pkg`, and `B_cka_u_pkg_ruled`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (Mode bucketParPaperAuthCfgEC ckaBucketEsTy healEpoch
  hooksCKABucketParPaperC redCKAAuthDFPaperBucketProgGen)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedRaw_eq
  v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction Env IdKey Ty ckaTargetIface fig8SmCodecDF)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaUPkg

open Computational.Proofs.ReductionDsl.MacroLift (guardRed_pos mapCtx)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaPureAuxBundle
  fSortCKA fig8CkaOpsShallow fig8SrcQDFT fig8SrcRDFT)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (redCKAAuthDFPaperBucketAtomicProg)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (ckaCommitC_sessOK ckaRevealC_sessOK
  ckaStartSendC_sessOK initCKAEStateC_gsOK_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig
  dfSimPkg_clamped_of_kitTriple)
open Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness (ckaOpCap_query_le
  ckaRecvHooks_shifted_of ckaSendHooks_shifted_of_startSend ckaShiftedOpCerts_concrete
  ckaShiftedRecvOpSOK_concrete cka_hfin_opCap)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (admissibleLastLeakGuesses_some_add_le
  bucketParPaperAuthCfgEC_injectFullE_sessOK ckaSrcIface compileCkaDF_bucket_finish_sessOK
  hooksCKABucketParPaperC_startRecv_sessOK redCKAAuthDFPaperBucketProgGen_init_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (deliverEC_sessOK
  deliverForgeEC_sessOK injectEC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK
  (redCKAAuthDFPaperBucketProgGen_handle_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (fits_mono)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_B_cka_u_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg (ShiftedPsOK
  ShiftedQueryPayloadOK ShiftedRawOutOK ShiftedRecOK ShiftedRrOK VpInvCore ckaDF_kitSessTriple_of
  engineWordFit_gen fits_of_lt64 idx_succ_le_maxAcc outerDFQinOf_imp_shiftedQueryPayloadOK
  pos_of_ge64 recvOutPost_imp_rr sessOK_conseq_env shiftedRawOutOK_imp_match_and_outBound)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgCka outerDFQinOf
  outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXF outerDFXI outerDFXS)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap sessOpAnsCap)

local notation:25 h:25 " <~T " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB

/-! ## §1. Budgets & Core `KitSessTriple` -/

/-- Closed `init` dynamic work ceiling for `B_cka_u` (`64,000,000 ≤ outerDFXI ℓ q`). -/
@[expose] def ckaUXInit : ℕ := 64000000

/-- Closed per-query `handle` dynamic work ceiling for `B_cka_u`. -/
@[expose] def ckaUXStep (ℓ n q : ℕ) : ℕ :=
  500 * n + 200000 * ℓ + 200000000 * (q + 2) + 160000000000

theorem ckaUXInit_le_outerDFXI (ℓ q : ℕ) : ckaUXInit ≤ outerDFXI ℓ q := by
  dsimp only [ckaUXInit, outerDFXI]; omega

theorem ckaUXStep_le_outerDFXS (ℓ n q : ℕ) : ckaUXStep ℓ n q ≤ outerDFXS ℓ n q := by
  dsimp only [ckaUXStep, outerDFXS]; omega

section Core

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt
local notation "ckaReI" hw64:max =>
  sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64)
local notation "ckaA" => ckaChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "ckaQC" hw64:max => ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
  (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (pos_of_ge64 hw64)
  (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "ckaM" idOf:max B0:max =>
  ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "ckaAd" idOf:max => ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
local notation "B0_u" => (q + 1) * (maxForwardJumps + 1)

private abbrev ckaProg (idOf : Party → IdentityKey) (q qep_c : ℕ) (tL : Option ℕ) (par : Bool) :
    CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1)))
      (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ)
      (CryptoGames.CKA.ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool :=
  redCKAAuthDFPaperBucketProgGen (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 (qep_c + 1)
    maxForwardJumps tL par

private def ckaUReach (idOf : Party → IdentityKey) (qep_c : ℕ) (tL : Option ℕ) (par : Bool)
    (m : ℕ) (st : (compilePureAuxRed (ckaM idOf B0_u) (ckaAd idOf)
      (ckaProg (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        idOf q qep_c tL par)).σ.denote) : Prop :=
  ValFitsW w sEnc _ st ∧ st.2 = (idOf .A, idOf .B) ∧
    GsOK (fSortCKA ℓ Pt) (2 * q + 6) (q - m) B0_u (2 * (q - m))
      (VpInvCore (q - m) (q - m) (q - m)) (ShiftedRecOK ℓ) st.1.1.1

private theorem raw_B_cka_u_handle_core {qep_ref qep_c k : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey)
    (hfin : GsuppFiniteAll (ckaReI hWin.1) ckaA)
    (hqep_c : qep_c ≤ q + 4) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1))
    (par : Bool) (hk : k < q) (qVal : (fig8SrcQDFT ℓ Pt).denote)
    (hqPayload : ShiftedQueryPayloadOK ℓ n Pt qVal) :
    let idOf := idsOf idA idB; let M := ckaM idOf B0_u
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (ckaQC hWin.1)).W
    let R := ckaProg (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) idOf q qep_c tL par
    SessOK (I := ckaReI hWin.1) w sEnc ckaA Wd
      (fun (ρ : Env [ReductionDsl.MacroLift.mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaBucketEsTy,
          fig8SrcQDFT ℓ Pt, .prod IdKey IdKey]) =>
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) k B0_u (2 * k) (VpInvCore k k k)
          (ShiftedRecOK ℓ) (envHd ρ).1.1 ∧
        envHd (envTl ρ) = qVal ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (Computational.Proofs.WordRAM.Session.LiftReC.liftReC C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (pos_of_ge64 hWin.1)
        (Computational.Proofs.ReductionDsl.PureAuxMacroLift.compilePureAuxComp M R.handle))
      (fun _ (y : ((fig8SrcRDFT ℓ Pt).prod
          (ReductionDsl.MacroLift.mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaBucketEsTy)).denote) =>
        ShiftedRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (k + 1) B0_u (2 * k + 2)
          (VpInvCore (k + 1) (k + 1) (k + 1)) (ShiftedRecOK ℓ) y.2.1.1)
      (ckaUXStep ℓ n q) := by
  intro idOf M Wd R
  have hq : q < 2 ^ 40 := by omega
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hCkaOps := ckaShiftedOpCerts_concrete (n := n) (q := q) hWin.1 hWin.2 hq hSlot hPt hfin idOf
  have htL_le : ∀ l, tL = some l → l + 4 ≤ qep_c + 2 :=
    fun l hl => admissibleLastLeakGuesses_some_add_le (hl ▸ htL)
  have htL4 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 4) := fun l hl =>
    have := htL_le l hl; ⟨fits_of_lt64 hWin.1 (by omega), fits_of_lt64 hWin.1 (by omega)⟩
  have hQTag := ckaOpCap_query_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hWin.1 hWin.2 hfin
  have hTH : Fits w (healEpoch tL + 1) := by
    cases hs : tL with
    | none => exact fits_of_lt64 hWin.1 (by dsimp only [healEpoch]; norm_num)
    | some l => have := htL_le l hs; exact fits_of_lt64 hWin.1 (by dsimp only [healEpoch]; omega)
  have hFit := engineWordFit_gen (w := w) (q := q) (Δ := 2 + 1) (qep_c := qep_c) (l := 0)
    (tStar := 0) (idxCap := k) (usedCap := 2 * k + 2) hWin.1 hq (by decide) hqep_c
    (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
  let hkC : CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_u)
      (ckaSrcIface ℓ Pt) (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs)
      CryptoGames.SM.Construction.ckaHsTy := hooksCKABucketParPaperC B0_u 1 4 tL par
  have hSendHk := ckaSendHooks_shifted_of_startSend (j := k) hWin.1 hWin.2 hq hk hSlot hPt hfin
    idOf hkC (fun _ _ _ _ _ _ _ _ => rfl) fun {_} hE ctxE pE tE γvE σE rE {_} haux hh hp ht hγ hσ hr =>
      (ckaStartSendC_sessOK idOf B0_u B0_u 1 ⟨true, tL, 0⟩ hWin.1 hPt hTH
        (fits_mono (Nat.le_add_right _ _) hTH) hCkaOps (BsBv256 := 6) le_rfl
        (hQTag .chall) (hQTag .send) (hQTag .sendBad) (hQTag .corr) hE ctxE pE tE γvE σE rE
        haux hh hp (ht <~T le_rfl) hγ hσ hr).conseq (fun _ h => h)
        (fun _ _ _ hy _ _ _ _ hEq => by rw [hEq] at hy; exact hy) (by norm_num)
  have hRecvHk := ckaRecvHooks_shifted_of (j := k) hWin.1 hWin.2 hq hk hSlot hPt hfin idOf hkC
    (fun _ _ _ _ _ _ _ _ => rfl)
    (fun {_} hE ctxE pE tE γE σE tnE {_} haux hh ht hγ hσ htn =>
      (hooksCKABucketParPaperC_startRecv_sessOK (hw0 := pos_of_ge64 hWin.1) (Ac := ckaA) (Wdc := Wd)
        idOf B0_u B0_u 1 4 hWin.1 (fits_of_lt64 hWin.1 (by norm_num)) tL htL4 par
        hCkaOps.toStartRecv hE ctxE pE tE γE σE tnE haux hh ht hγ hσ htn).conseq (fun _ h => h)
        (fun _ _ _ ⟨hy, _⟩ _ _ _ hEq => by rw [hEq] at hy; exact hy) (by norm_num))
    (fun {_} hE s1E pE oldE newE {_} hh hp hold hnew =>
      (ckaCommitC_sessOK idOf B0_u 1 ⟨true, tL, 0⟩ hWin.1 hPt hTH (hQTag .receive) (hQTag .corr)
        hE s1E pE oldE newE hh hp hold hnew).conseq (fun _ h => h)
        (fun _ _ _ ⟨h1, _⟩ => h1) (by norm_num))
  have hRecvOps := ckaShiftedRecvOpSOK_concrete (n := n) hWin.1 hWin.2 hℓ hq hSlot hPt hfin idOf
  have hInjFull := fun {Γ' : List (Ty (ckaSrcSig ℓ Pt))} (tE : ReductionDsl.Expr _ Γ' .nat)
      {P' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop}
      (_ : ∀ ρ, P' ρ → ρ.get (ReductionDsl.MacroLift.auxVar M.fSort (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B))
      (htNo : Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps (fun _ => False) tE)
      (htFit : ∀ ρ, P' ρ → EnvFitsW w sEnc ρ →
        Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w sEnc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep_c + 1 + 1 ∧ (compilePureAuxExpr M tE).eval ρ ≤ 2 * q + 6) =>
    (bucketParPaperAuthCfgEC_injectFullE_sessOK (I := ckaTargetIface ℓ Pt)
      (hw0 := pos_of_ge64 hWin.1) (A := ckaA) (Wd := Wd) idOf B0_u M hWin.1 4
      (fits_of_lt64 hWin.1 (by norm_num)) tL htL4 par
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hWin.1) (enc := sEnc)
        (A := ckaA) (Wd := Wd) M tE (Q := fun _ _ => True) htNo
        (fun ρ hp hρ => (htFit ρ hp hρ).1) (fun _ _ _ => trivial))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero 0).le
  have hEp0 : Fits w (2 * q + 6) := fits_mono (by omega) hFit.fitEpDelta
  have hEp3 : Fits w (2 * q + 6 + (2 + 1)) := fits_mono (by omega) hFit.fitEpDelta
  have hQep1 : Fits w (qep_c + 1 + 1) := fits_mono (by omega) hFit.fitQep1
  have hCoreH := redCKAAuthDFPaperBucketProgGen_handle_sessOK (A := ckaA) (Wd := Wd)
    (hw0 := pos_of_ge64 hWin.1) idOf (B0 := B0_u) (L := q + 1) (B := B0_u) (Δcka := 1)
    (Δbucket := 4) (qep := qep_c + 1) (maxSkip := maxForwardJumps) (epCap := 2 * q + 6)
    (idxCap := k) (maxAccCap := B0_u) (used := 2 * k) tL par
    (Qquery := ShiftedQueryPayloadOK ℓ n Pt) (HsOK := fun _ => True) (RrOK := ShiftedRrOK ℓ n)
    (PsOK := ShiftedPsOK ℓ q) hFit (by omega) (idx_succ_le_maxAcc hk)
    (fun _ hv => hv.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _))
    (fun _ _ _ _ _ _ _ hm hct => ⟨hm, hct⟩) (fun _ hx _ => hx) hSendHk
    (fun {Γ'} hE ctxE pE vpE {P0} hNo hPr =>
      let P' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop := fun ρ => P0 ρ ∧ EnvFitsW w sEnc ρ
      let pT {t} (e : ReductionDsl.Expr _ Γ' t) hno hfit :=
        pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hWin.1) (enc := sEnc)
          (A := ckaA) (Wd := Wd) M e (P := P') (Q := fun _ _ => True) hno hfit (fun _ _ _ => trivial)
      sessOK_conseq_env
        (ckaRevealC_sessOK (A := ckaA) (Wd := Wd) (hw0 := pos_of_ge64 hWin.1) idOf B0_u hWin.1 hPt
          (hQTag .corr) hE ctxE pE vpE
          (pT hE hNo.1 fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1)
          (pT pE hNo.2.2.1 fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2.2.1)
          (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hWin.1) (enc := sEnc)
            (A := ckaA) (Wd := Wd) M vpE (P := P') (Q := fun _ vp => VpInvCore k k k vp) hNo.2.2.2
            (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2.2.2) (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.1)))
        (fun _ _ _ _ ho => ⟨trivial, fun ps hps =>
          let ⟨_, hvp0, hsh⟩ := ho.1 ps hps; hvp0.toPsOK hq hk hsh.2.2.1 hsh.2.2.2.1 hsh.2.2.2.2.2⟩)
        le_rfl)
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => sessOK_conseq_env
      (deliverEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hWin.1) (enc := sEnc)
        (A := ckaA) (Wd := Wd) M hkC (q + 1) maxForwardJumps (bucketParPaperAuthCfgEC 4 tL par)
        hFit.fit2 hFit.fitL1 hEp0 (fits_mono (by omega) hFit.fitMaxAccSkip) hRecvHk hRecvOps
        (P := fun ρ => P0 ρ ∧ EnvFitsW w sEnc ρ) (fun ρ hp => (hPr ρ hp.1 hp.2).1) esE xE
        (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ) hesNo hxNo
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1) (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
        (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial, (hPr ρ hp.1 hp.2).2.2.2.1⟩))
      (fun _ _ _ _ ho => recvOutPost_imp_rr (I := ckaTargetIface ℓ Pt) M hq ho (ShiftedRrOK ℓ n)
        trivial (fun _ _ _ he hi hm => And.intro he (And.intro hi hm))) le_rfl)
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => sessOK_conseq_env
      (injectEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hWin.1) (enc := sEnc)
        (A := ckaA) (Wd := Wd) M hkC (q + 1) (2 + 1) (qep_c + 1) (bucketParPaperAuthCfgEC 4 tL par)
        hFit.fit2 hFit.fitL1 hEp0 hEp3 hQep1 hRecvHk hRecvOps hInjFull
        (P := fun ρ => P0 ρ ∧ EnvFitsW w sEnc ρ) (fun ρ hp => (hPr ρ hp.1 hp.2).1) esE xE
        (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ) hesNo hxNo
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1) (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
        (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial, (hPr ρ hp.1 hp.2).2.2.2.1⟩))
      (fun _ _ _ _ ho => recvOutPost_imp_rr (I := ckaTargetIface ℓ Pt) M hq ho (ShiftedRrOK ℓ n)
        trivial (fun _ _ _ he hi hm => And.intro he (And.intro hi hm))) le_rfl)
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => sessOK_conseq_env
      (deliverForgeEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hWin.1) (enc := sEnc)
        (A := ckaA) (Wd := Wd) M hkC (q + 1) (2 + 1) (qep_c + 1) (bucketParPaperAuthCfgEC 4 tL par)
        hFit.fit2 hFit.fitL1 hEp0 hEp3 hQep1 hRecvHk hRecvOps hInjFull
        (P := fun ρ => P0 ρ ∧ EnvFitsW w sEnc ρ) (fun ρ hp => (hPr ρ hp.1 hp.2).1) esE xE
        (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ) hesNo hxNo
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1) (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
        (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial, (hPr ρ hp.1 hp.2).2.2.2.1.1,
          (hPr ρ hp.1 hp.2).2.2.2.1.2⟩))
      (fun _ _ _ _ ho => recvOutPost_imp_rr (I := ckaTargetIface ℓ Pt) M hq ho (ShiftedRrOK ℓ n)
        trivial (fun _ _ _ he hi hm => And.intro he (And.intro hi hm))) le_rfl)
    (P := fun ρ => GsOK (fSortCKA ℓ Pt) (2 * q + 6) k B0_u (2 * k) (VpInvCore k k k)
        (ShiftedRecOK ℓ) (envHd ρ).1.1 ∧
      envHd (envTl ρ) = qVal ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (fun ρ ⟨hGs, hqEq, haux⟩ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      exact ⟨haux, hGs, trivial, Eq.mp (congrArg (ShiftedQueryPayloadOK ℓ n Pt) hqEq.symm) hqPayload⟩)
  exact hCoreH.conseq (fun _ h => h) (fun _ y _ hy => ⟨by
      rcases y with ⟨(((((_ | _) | _) | _) | _) | _), _⟩
      · exact hy.1
      · intro _ h; rw [hy.1] at h; cases h
      all_goals exact hy.1, hy.2.1⟩) (by clear * - hk; dsimp only [ckaUXStep]; omega)

private theorem raw_B_cka_u_kitTriple {qep_ref qep_c xDI xDS xDF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey)
    (hfin : GsuppFiniteAll (ckaReI hWin.1) ckaA)
    (hqep_c : qep_c ≤ q + 4) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1))
    (par : Bool) (hxDI : ckaUXInit ≤ xDI) (hxDS : ckaUXStep ℓ n q ≤ xDS) :
    let R' := compilePureAuxRed (ckaM (idsOf idA idB) B0_u) (ckaAd (idsOf idA idB))
      (ckaProg (idsOf idA idB) q qep_c tL par)
    KitSessTriple hWin.1 hWin.2 hfin (ckaQC hWin.1) R'
      (ckaUReach (w := w) (q := q) (idsOf idA idB) qep_c tL par) (outerDFQinOf Pt ℓ w n)
      (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      q xDI xDS xDF := by
  intro R'
  let idOf := idsOf idA idB; let M := ckaM idOf B0_u
  let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (ckaQC hWin.1)).W
  let R := ckaProg (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (lam := lam) idOf q qep_c tL par
  have hq : q < 2 ^ 40 := by omega
  have hCkaOps := ckaShiftedOpCerts_concrete (n := n) (q := q) hWin.1 hWin.2 hq
    (sessQueryMaxSlot_fits_headroom48 hWin hℓ hW) hPt hfin idOf
  have htL3 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + (2 + 1)) := fun l hl =>
    have := admissibleLastLeakGuesses_some_add_le (hl ▸ htL)
    ⟨fits_of_lt64 hWin.1 (by omega), fits_of_lt64 hWin.1 (by omega)⟩
  exact ckaDF_kitSessTriple_of (n := n) (q := q) hWin.1 hWin.2 hfin (ckaQC hWin.1) idOf
    M.opMacro M.sampMacro M.queryMacro R
    (ckaUReach (w := w) (q := q) idOf qep_c tL par)
    (fun y => GsOK (fSortCKA ℓ Pt) (2 * q + 6) 0 B0_u 0 (VpInvCore 0 0 0) (ShiftedRecOK ℓ) y.2.1.1 ∧
      y.2.2 = none)
    (fun k st1 => GsOK (fSortCKA ℓ Pt) (2 * q + 6) k B0_u (2 * k) (VpInvCore k k k) (ShiftedRecOK ℓ) st1.1.1)
    (fun k y => ShiftedRawOutOK ℓ n q Pt y.1 ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) (k + 1) B0_u (2 * k + 2)
        (VpInvCore (k + 1) (k + 1) (k + 1)) (ShiftedRecOK ℓ) y.2.1.1)
    (fun _ _ _ hR => hR.1)
    ((redCKAAuthDFPaperBucketProgGen_init_sessOK (hw0 := pos_of_ge64 hWin.1) (A := ckaA) (Wd := Wd)
      (B0 := B0_u) (L := q + 1) (B := B0_u) (Δcka := 1) (Δbucket := 4) (qep := qep_c + 1)
      (maxSkip := maxForwardJumps) idOf tL par
      (initCKAEStateC_gsOK_sessOK (A := ckaA) (Wd := Wd) (hw0 := pos_of_ge64 hWin.1)
        (RecOK := ShiftedRecOK ℓ) idOf B0_u B0_u (2 * q + 6) B0_u hWin.1 ⟨true, tL, 0⟩ hCkaOps
        (BsBv256 := 6) le_rfl (fun _ h => h)
        (fun _ hvs htc hvr => VpInvCore.initA hvs htc hvr)
        (fun _ hvs htc hvr => VpInvCore.initB hvs htc hvr))).conseq
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h) (fun _ _ _ h => h) le_rfl)
    (fun _ h hv => ⟨hv, rfl, by dsimp only; rw [Nat.sub_self]; exact h.1⟩)
    ((by dsimp only [ckaUXInit]; norm_num : _ ≤ ckaUXInit).trans hxDI)
    (fun _ _ _ _ hR => ⟨hR.2.2, hR.2.1⟩)
    (fun k hk t ht => raw_B_cka_u_handle_core hWin hℓ hq32 hW hPt idA idB hfin hqep_c tL htL par hk
      (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc t)) (outerDFQinOf_imp_shiftedQueryPayloadOK t ht))
    (fun m hm t r _ ⟨hOut, hGs'⟩ hv =>
      ⟨⟨hv, rfl, by
          dsimp only; rw [show q - m = q - (m + 1) + 1 by omega]
          exact hGs'.mono le_rfl le_rfl le_rfl (by omega) (fun _ h => h)⟩,
        shiftedRawOutOK_imp_match_and_outBound hq hPt t r hOut⟩) hxDS
    (fun m _ => (compileCkaDF_bucket_finish_sessOK (hw0 := pos_of_ge64 hWin.1) (A := ckaA) (Wd := Wd)
      (B0 := B0_u) (L := q + 1) (B := B0_u) (Δcka := 1) (Δbucket := 4) (qep := qep_c + 1)
      (maxSkip := maxForwardJumps) idOf tL par hWin.1 (fits_of_lt64 hWin.1 (by omega))
      (fits_of_lt64 hWin.1 (by norm_num)) htL3
      (fun st1 => GsOK (fSortCKA ℓ Pt) (2 * q + 6) (q - m) B0_u (2 * (q - m))
        (VpInvCore (q - m) (q - m) (q - m)) (ShiftedRecOK ℓ) st1.1.1)).conseq
      (fun _ hR => ⟨hR.2.2, hR.2.1⟩) (fun _ _ _ _ => trivial) (Nat.zero_le xDF))

end Core

/-! ## §2. Clamped `B_cka_u_pkg` & `B_cka_u_pkg_ruled` Exports (`#57` `SESS-ODF-7`) -/

/-- **Parametric `#57` (`SESS-ODF-7`, `B_cka_u`) `DFPkgCka`** on `v1SessionRedsHaltedClamped`
at any `(xDI, xDS, xDF)` with `ckaUXInit ≤ xDI` and `ckaUXStep ℓ n q ≤ xDS`. -/
@[local irreducible] noncomputable def B_cka_u_pkg {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q xDI xDS xDF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (hxDI : ckaUXInit ≤ xDI) (hxDS : ckaUXStep ℓ n q ≤ xDS) :
    DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) :=
  let hfin : GsuppFiniteAll _ _ := cka_hfin_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hLaw
  dfSimPkg_clamped_of_kitTriple C K idA idB Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
    hWin (outerDF_qMaxFit hWin hℓ hW) hfin
    (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (fun r => r.B_cka_u tL par) (fun k => tL ∈ admissibleLastLeakGuesses 4 (k + 1 + 1)) htL
    (fun _ => by rw [v1SessionRedsHaltedRaw_eq]) (fun _ => rfl)
    (fun qep_c _ _ => v1SessionRedsHaltedClamped_B_cka_u_redOps (Pt := Pt) (ℓ := ℓ) (qep := qep_c)
      (q := q) C K idA idB Dh encPt encT decT lam tL par)
    (fun qep_c hqep htLc => by
      have heq : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_cka_u tL par =
          compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam
              ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
            (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
            (ckaProg (idsOf idA idB) q qep_c tL par) := by
        dsimp only [v1SessionRedsPaper, redCKAAuthDFPaperBucketAtomicProg]
        exact guardRed_pos hℓ _ _ _ _
      rw [heq]
      exact ⟨ckaUReach (w := w) (q := q) (idsOf idA idB) qep_c tL par,
        raw_B_cka_u_kitTriple hWin hℓ hq32 hW hPt idA idB hfin hqep tL htLc par hxDI hxDS⟩)

/-- **Specialized `B_cka_u` `DFPkgCka`** at `(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`. -/
noncomputable def B_cka_u_pkg_ruled {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) :=
  B_cka_u_pkg hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam tL htL par
    (ckaUXInit_le_outerDFXI ℓ q) (ckaUXStep_le_outerDFXS ℓ n q)

end Computational.Proofs.WordRAM.Session.OuterDFCkaUPkg
