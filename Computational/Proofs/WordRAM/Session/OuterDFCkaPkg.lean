/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg  -- proof-setup: allow-public-import re-exports ShiftedVp, ShiftedRawOutOK, ShiftedRrOK, ShiftedOutMsgOK, ShiftedRecOK, serCap, vrSkippedSum, and outerDFQinOf_imp_shiftedQueryPayloadOK
public import Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK  -- proof-setup: allow-public-import redCKAAuthDFShiftedPaperGenProg and ckaDFToFig8Adapters appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap  -- proof-setup: allow-public-import ckaChalAnsA_opCap and ckaSessQueryCode_opCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK  -- proof-setup: allow-public-import EngineWordFit appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK  -- proof-setup: allow-public-import RecvHooksSOK/RecvOpSOK infrastructure used in shifted CKA package
public import Computational.Proofs.WordRAM.Session.ChallSimDFInst  -- proof-setup: allow-public-import OuterDFBudgetOK / outerDFParams appear in exported signatures
import Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine
import Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness

/-!
# Leaf `#54` (`SESS-ODF-4`): Shifted `B_cka` (`B_cka2` & `B_cka3`) `DFPkgCka` (`OuterDFCkaPkg`)

**Not trusted.** Instantiates the shared `OuterDFRegimeShiftedPkg` functor for both shifted CKA
`DeliverForge` reductions `(v1SessionRedsHaltedClamped …).B_cka (some (t - 2)) t` and
`B_cka (some (t - 3)) t`, exporting `ckaShifted_handle_core_sessOK`, `ckaShifted_kitSessTriple`,
`dfPkg_B_cka2`, and `dfPkg_B_cka3`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM.Engine (HooksC modeCfgEC)
open CryptoGames.SM.Construction (Mode ckaShiftedEsTy ckaShiftedHsTy ckaVpTy hooksCKAShiftedC
  redCKAAuthDFShiftedPaperGenProg)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (CkaG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Env IdKey ckaTargetIface fig8SmCodecDF)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaPkg

open Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine (implECDFShiftedPaperGen_sessOK)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed_pos mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaPureAuxBundle
  fig8CkaOpsShallow fig8SrcQDFT fig8SrcRDFT fSortCKA)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal idKey_valFitsW sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (bv256_valFitsW
  ckaShiftedCommitC_sessOK ckaShiftedRevealC_sessOK ckaShiftedSrcIface ckaShiftedStartRecvC_sessOK
  ckaShiftedStartSendC_sessOK compileCkaDF_shifted_finish_sessOK
  redCKAAuthDFShiftedPaperGenProg_init_gsOK_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig
  dfSimPkg_shiftedCase_of_kitTriple)
open Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness (ckaOpCap_query_le
  ckaRecvHooks_shifted_of ckaSendHooks_shifted_of_startSend ckaShiftedOpCerts_concrete
  ckaShiftedRecvOpSOK_concrete cka_hfin_opCap)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (GsOK gs_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeShiftedPkg (ShiftedMsgOK ShiftedPsOK
  ShiftedQueryPayloadOK VpInvCore ckaDF_kitSessTriple_of ckaSt_valFitsW engineWordFit_gen
  fit_maxAccSkip_succ fits_of_lt64 idx_succ_le_maxAcc modeCfgEC_challMsg_props
  modeCfgEC_challOK_zero modeCfgEC_injectFull_zero pos_of_ge64 ptLen_le_512_of_eq pt_valFitsW
  recvOutPost_imp_rr sessOK_conseq_env shiftedRawOutOK_imp_match_and_outBound shiftedRec_valFitsW
  vpInvCore_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_B_cka_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgCka outerDFQinOf
  outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXF outerDFXI outerDFXS)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap sessOpAnsCap)

local notation:25 h:25 " <~ " hB:26 =>
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ hq => hq) hB

/-! ## §1. Re-Exported Shared Regime Guards, `ShiftedVp`, & `ShiftedReach` -/

export OuterDFRegimeShiftedPkg (serCap vrSkippedSum ShiftedOutMsgOK ShiftedRecOK ShiftedRrOK)

abbrev ShiftedRawOutOK := @OuterDFRegimeShiftedPkg.ShiftedRawOutOK
abbrev outerDFQinOf_imp_shiftedQueryPayloadOK :=
  @OuterDFRegimeShiftedPkg.outerDFQinOf_imp_shiftedQueryPayloadOK

/-- Closed per-step dynamic work ceiling covering all 6 arms of `implECDFShiftedPaperGen`. -/
@[expose] def shiftedStepWork (ℓ n q : ℕ) : ℕ :=
  489 * n + 120000 * ℓ + 200000000 * q + 159100000000

theorem shiftedStepWork_le_outerDFXS (ℓ n q : ℕ) : shiftedStepWork ℓ n q ≤ outerDFXS ℓ n q := by
  dsimp only [shiftedStepWork, outerDFXS]; omega

/-- 3-parameter virtual party invariant instantiated from `VpInvCore`. -/
abbrev ShiftedVp {ℓ : ℕ} {Pt : Type} (sends tcCap skSteps : ℕ)
    (v : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote) : Prop :=
  VpInvCore (ℓ := ℓ) (Pt := Pt) sends tcCap skSteps v

/-- Reachability invariant at remaining query fuel `k ≤ q` on compiled `ckaShiftedEsTy`. -/
@[expose] def ShiftedReach (ℓ q : ℕ) (Pt : Type) (idOf : Party → IdentityKey) (k : ℕ)
    (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy).denote ×
      (IdentityKey × IdentityKey)) : Prop :=
  let j := q - k
  k ≤ q ∧ st.2 = (idOf .A, idOf .B) ∧
  GsOK (fSortCKA ℓ Pt) (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
    (ShiftedVp j j j) (ShiftedRecOK ℓ) st.1.1

private theorem shiftedReach_valFitsW {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idOf : Party → IdentityKey) (k : ℕ)
    (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy).denote ×
      (IdentityKey × IdentityKey))
    (_hk : k ≤ q) (hR : ShiftedReach ℓ q Pt idOf k st) :
    ValFitsW w (aEnc ℓ Pt)
      (.prod (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy) (.prod IdKey IdKey))
      st := by
  obtain ⟨_, haux, hGs⟩ := hR
  have hmf : maxForwardJumps = 25000 := rfl
  refine ⟨⟨gs_valFitsW hGs (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by rw [hmf]; omega)) (fits_of_lt64 hw64 (by omega))
      (fun vp hvp => vpInvCore_valFitsW hw64 hq (Nat.sub_le q k) hPt vp hvp
        (bv256_valFitsW hw64 vp.2.1)
        (by cases vp.2.2.2.2.1 with | none => trivial | some g => exact ckaSt_valFitsW hw64 hPt g))
      (shiftedRec_valFitsW hw64 hℓ hPt),
    ⟨fun k _ => by cases st.1.2.1.1 k with
        | none => trivial | some ti => exact ⟨pt_valFitsW hw64 hPt ti.1, pt_valFitsW hw64 hPt ti.2⟩,
      by cases st.1.2.1.2.1 with | none => trivial | some g => exact ckaSt_valFitsW hw64 hPt g,
      by cases st.1.2.1.2.2 with | none => trivial | some g => exact ckaSt_valFitsW hw64 hPt g⟩,
    trivial⟩, haux ▸ ⟨idKey_valFitsW hw64 _, idKey_valFitsW hw64 _⟩⟩

/-! ## §2. Concrete `CkaOpCerts`, Hooks, `handle`, & `KitSessTriple` -/

section ConcreteShifted

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt
local notation "CkaA" => ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "CkaQC" hw64:max => ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (pos_of_ge64 hw64)
  (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "CkaReI" hw64:max => sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam
  (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64)
local notation "CkaW" hw64:max hw192:max hfin:max =>
  Computational.Proofs.WordRAM.Session.AtomicT1.DynKit.W
    (sessDynKit hw64 hw192 RAMMacros.none hfin (CkaQC hw64))
local notation "B0_c" => (q + 1) * (maxForwardJumps + 1)
local notation "CkaM" idOf:max B:max => ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B ($ᵗ (BitVec 256))

/-- Unified 6-arm `SessOK` for `(redCKAAuthDFShiftedPaperGenProg …).handle` at step `j < q`. -/
theorem ckaShifted_handle_core_sessOK {Δcka qep_c l tStarH tStar j : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hΔ : Δcka ≤ 2)
    (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStarH : tStarH ≤ 2 * q + 6)
    (htStar : tStar ≤ 2 * q + 6) (hj : j < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll (CkaReI hw64) CkaA)
    (idOf : Party → IdentityKey) (qVal : (fig8SrcQDFT ℓ Pt).denote)
    (hqPayload : ShiftedQueryPayloadOK ℓ n Pt qVal) :
    let B := B0_c; let M := CkaM idOf B
    let R := redCKAAuthDFShiftedPaperGenProg (q + 1) B Δcka (qep_c + 1) maxForwardJumps l tStarH tStar
    SessOK (I := CkaReI hw64) w sEnc CkaA (CkaW hw64 hw192 hfin)
      (fun (ρ : Env [mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy,
          fig8SrcQDFT ℓ Pt, .prod IdKey IdKey]) =>
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B (2 * j) (ShiftedVp j j j) (ShiftedRecOK ℓ) (envHd ρ).1 ∧
        envHd (envTl ρ) = qVal ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64)
        (compilePureAuxComp M R.handle))
      (fun _ (y : ((fig8SrcRDFT ℓ Pt).prod
          (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy)).denote) =>
        ShiftedRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B (2 * (j + 1))
          (ShiftedVp (j + 1) (j + 1) (j + 1)) (ShiftedRecOK ℓ) y.2.1)
      (shiftedStepWork ℓ n q) := by
  intro B M R
  have hF : ∀ k, k < 2 ^ 64 → Fits w k := fun _ hk => fits_of_lt64 hw64 hk
  have hwf := engineWordFit_gen (w := w) (q := q) (Δ := 2 + Δcka) (qep_c := qep_c)
    (l := l) (tStar := tStar) (idxCap := j) (usedCap := 2 * j + 2)
    hw64 hq (by omega) hqep hl htStar (by omega) (by omega)
  have hwf1 := engineWordFit_gen (w := w) (q := q) (Δ := 2 + Δcka) (qep_c := qep_c)
    (l := l) (tStar := tStar) (idxCap := j) (usedCap := 2 * j + 1)
    hw64 hq (by omega) hqep hl htStar (by omega) (by omega)
  let mo : Mode := ⟨true, some (l - 1), tStar⟩
  let hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) (ckaShiftedSrcIface ℓ Pt)
      (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaShiftedHsTy :=
    hooksCKAShiftedC B l tStarH
  have htStarFit : Fits w tStar := hF _ (by omega)
  have hOps := ckaShiftedOpCerts_concrete (n := n) (q := q) hw64 hw192 hq hSlot hPt hfin idOf
  have hWq := ckaOpCap_query_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw64 hw192 hfin
  have hSendHk := ckaSendHooks_shifted_of_startSend (j := j) hw64 hw192 hq hj hSlot hPt hfin idOf
    hk (fun _ _ _ _ _ _ _ _ => rfl) fun {_} hE ctxE pE tE γvE σE rE {_} haux hh hp ht hγ hσ hr =>
      (ckaShiftedStartSendC_sessOK idOf B l (2 * q + 6) hw64 hPt (hF _ (by omega)) (hF _ (by omega))
        hOps.ckaSend hOps.prngUp hOps.fsInitSender (BsBv256 := 6) le_rfl
        (hWq .chall) (hWq .send) (hWq .sendBad) (hWq .corr) hE ctxE pE tE γvE σE rE
        haux hh hp ht hγ hσ hr).conseq (fun _ h => h)
        (fun _ _ _ hy _ _ _ _ hEq => by rw [hEq] at hy; exact hy) (by norm_num)
  have hRecvHk := ckaRecvHooks_shifted_of (j := j) hw64 hw192 hq hj hSlot hPt hfin idOf hk
    (fun _ _ _ _ _ _ _ _ => rfl)
    (fun {_} hE ctxE pE tE γE σE tnE {_} haux hh ht hγ hσ htn =>
      (ckaShiftedStartRecvC_sessOK idOf B tStarH (hF _ (by omega)) hOps.toStartRecv
        hE ctxE pE tE γE σE tnE haux hh ht hγ hσ htn).conseq (fun _ h => h)
        (fun _ _ _ hy _ _ _ hEq => by have hrs := hy.1; rw [hEq] at hrs; exact hrs) (by norm_num))
    (fun {_} hE s1E pE oldE newE {_} hh hp hold hnew =>
      (ckaShiftedCommitC_sessOK idOf B l (2 * q + 6) hw64 hPt (hF _ (by omega)) (hF _ (by omega))
        (hWq .receive) (hWq .corr) hE s1E pE oldE newE hh hp hold hnew
        (fun _ _ _ hv => hv.tc_le.trans (by omega))) <~ (by norm_num))
  have hMain := implECDFShiftedPaperGen_sessOK (I := ckaTargetIface ℓ Pt)
    (hw0 := pos_of_ge64 hw64) (enc := sEnc) (A := CkaA) (Wd := CkaW hw64 hw192 hfin)
    M (decide (Δcka = 0)) hk (q + 1) l (2 + Δcka) (qep_c + 1) maxForwardJumps tStar
    (modeCfgEC _ mo) mo.policy (RrOK := ShiftedRrOK ℓ n) (PsOK := ShiftedPsOK ℓ q)
    (Breveal := 800000) (Bstep := shiftedStepWork ℓ n q) hwf hwf1 hwf.fit2 hwf.fitL1 (hF _ (by omega))
    (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) htStarFit (fit_maxAccSkip_succ hw64 hq) le_rfl
    (fun x hx => by cases Option.some.inj hx.symm; exact hF _ (by omega))
    (by omega) (by omega) (idx_succ_le_maxAcc hj) (fun _ _ _ _ _ _ _ hm hct => ⟨hm, hct⟩)
    hSendHk hRecvHk (ckaShiftedRecvOpSOK_concrete (n := n) hw64 hw192 hℓ hq hSlot hPt hfin idOf)
    (fun {Γ'} tE {P'} _ htNo htFit => modeCfgEC_injectFull_zero (I := ckaTargetIface ℓ Pt)
      M mo htStarFit tE htNo (fun ρ hp hρ => (htFit ρ hp hρ).1))
    (fun {Γ'} tE {P'} htNo htFit => modeCfgEC_challOK_zero (I := ckaTargetIface ℓ Pt)
      M mo htStarFit tE htNo htFit)
    (fun {Γ'} tE bE m0E m1E _ hb hm0 hm1 => modeCfgEC_challMsg_props (I := ckaTargetIface ℓ Pt)
      M mo (ShiftedMsgOK ℓ) tE bE m0E m1E hb hm0 hm1)
    (fun {Γ'} hE ctxE pE vpE {P'} hNo hPre =>
      let P'' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop := fun ρ => P' ρ ∧ EnvFitsW w sEnc ρ
      sessOK_conseq_env
        (ckaShiftedRevealC_sessOK (hw0 := pos_of_ge64 hw64) (A := CkaA) (P := P'')
          idOf B l (2 * q + 6) hw64 hPt (hF _ (by omega)) (hF _ (by omega)) (hWq .corr)
          hE ctxE pE vpE (Qh := fun _ _ => True) (Qvp := fun _ vp => ShiftedVp j j j vp)
          (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := sEnc) M hE hNo.1 (P := P'')
            (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.1) (fun _ _ _ => trivial))
          (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := sEnc) M pE hNo.2.2.1 (P := P'')
            (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.1) (fun _ _ _ => trivial))
          (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := sEnc) M vpE hNo.2.2.2 (P := P'')
            (Q := fun _ vp => ShiftedVp j j j vp)
            (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2) (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.1))
          (fun _ _ _ hvp => hvp.tc_le.trans (by omega)))
        (fun _ _ _ _ ⟨hps, _⟩ => ⟨trivial, fun ps hEq =>
          let ⟨_, hvp, hsh⟩ := hps ps hEq; hvp.toPsOK hq hj hsh.2.2.1 hsh.2.2.2.1 hsh.2.2.2.2.2⟩)
        (by norm_num : 0 + (0 + 0) + 800000 ≤ 800000))
    (fun _ _ hpost => recvOutPost_imp_rr (I := ckaTargetIface ℓ Pt) M hq hpost (ShiftedRrOK ℓ n)
      trivial (fun _ _ _ he hi hm => And.intro he (And.intro hi hm)))
    (by clear * -; dsimp only [shiftedStepWork]; omega) (by clear * -; dsimp only [shiftedStepWork]; omega)
    (by clear * - hj; dsimp only [shiftedStepWork]; omega) (by clear * - hj; dsimp only [shiftedStepWork]; omega)
    (by clear * -; dsimp only [shiftedStepWork]; omega) (by clear * - hj; dsimp only [shiftedStepWork]; omega)
  dsimp only [R, redCKAAuthDFShiftedPaperGenProg]
  refine hMain.conseq (fun ρ hp => ⟨hp.2.2, hp.1, trivial, ?_⟩) (fun _ y _ hy => ⟨?_, hy.2.1⟩) le_rfl
  · rw [hp.2.1]; rcases qVal with (((((_ | _) | _) | _) | _) | _) <;> exact hqPayload
  · rcases y with ⟨(((((_ | _) | _) | _) | _) | _), _⟩ <;> exact hy.1

/-- **`KitSessTriple` for `compilePureAuxRed … (redCKAAuthDFShiftedPaperGenProg …)`**. -/
theorem ckaShifted_kitSessTriple {Δcka qep_c l tStarH tStar : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hΔ : Δcka ≤ 2)
    (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStarH : tStarH ≤ 2 * q + 6)
    (htStar : tStar ≤ 2 * q + 6)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll (CkaReI hw64) CkaA)
    (idOf : Party → IdentityKey) :
    let B := B0_c; let M := CkaM idOf B
    let R := redCKAAuthDFShiftedPaperGenProg (q + 1) B Δcka (qep_c + 1) maxForwardJumps l tStarH tStar
    KitSessTriple hw64 hw192 hfin (CkaQC hw64)
      (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
      (ShiftedReach ℓ q Pt idOf) (outerDFQinOf Pt ℓ w n)
      (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF := by
  intro B M R
  have hOps := ckaShiftedOpCerts_concrete (n := n) (q := q) hw64 hw192 hq hSlot hPt hfin idOf
  exact ckaDF_kitSessTriple_of (n := n) (q := q) hw64 hw192 hfin (CkaQC hw64) idOf
    M.opMacro M.sampMacro M.queryMacro R (ShiftedReach ℓ q Pt idOf)
    (fun y => GsOK (fSortCKA ℓ Pt) (2 * q + 6) 0 B 0 (ShiftedVp 0 0 0) (ShiftedRecOK ℓ) y.2.1)
    (fun j es => GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B (2 * j) (ShiftedVp j j j) (ShiftedRecOK ℓ) es.1)
    (fun j y => ShiftedRawOutOK ℓ n q Pt y.1 ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B (2 * (j + 1))
        (ShiftedVp (j + 1) (j + 1) (j + 1)) (ShiftedRecOK ℓ) y.2.1)
    (fun k st hk hR => shiftedReach_valFitsW hw64 hℓ hq hPt idOf k st hk hR)
    (redCKAAuthDFShiftedPaperGenProg_init_gsOK_sessOK (L := q + 1) (B := B) (Δcka := Δcka)
      (qep := qep_c + 1) (maxSkip := maxForwardJumps) (l := l) (tStarH := tStarH) (tStar := tStar)
      (epCap := 2 * q + 6) (maxAccCap := B) (VpOK := ShiftedVp 0 0 0) (RecOK := ShiftedRecOK ℓ)
      idOf hw64 hPt hOps.prngInit hOps.lamI hOps.prngUp hOps.fsInitSender hOps.fsInitReceiver
      (BsBv256 := 6) le_rfl (ckaOpCap_query_le hw64 hw192 hfin .corr)
      (P := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h)
      (fun _ hvs htc hvr => VpInvCore.initA hvs htc hvr)
      (fun _ hvs htc hvr => VpInvCore.initB hvs htc hvr))
    (fun _ hGs _ => ⟨le_rfl, rfl, by rw [Nat.sub_self]; exact hGs⟩) (by dsimp only [outerDFXI]; omega)
    (fun _ _ _ _ ⟨_, haux, hGs⟩ => ⟨hGs, haux⟩)
    (fun j hj qt hqt => ckaShifted_handle_core_sessOK (Δcka := Δcka) (qep_c := qep_c) (l := l)
      (tStarH := tStarH) (tStar := tStar) (j := j) hw64 hw192 hℓ hq hΔ hqep hl htStarH htStar hj
      hSlot hPt hfin idOf (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt))
      (outerDFQinOf_imp_shiftedQueryPayloadOK qt hqt))
    (fun k hk qt r _ ⟨hOut, hGs'⟩ _ =>
      ⟨⟨Nat.le_of_lt hk, rfl, by dsimp only; rw [show q - k = q - (k + 1) + 1 by omega]; exact hGs'⟩,
        shiftedRawOutOK_imp_match_and_outBound hq hPt qt r hOut⟩)
    (shiftedStepWork_le_outerDFXS ℓ n q)
    (fun _ _ => (compileCkaDF_shifted_finish_sessOK (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := pos_of_ge64 hw64)
      (A := CkaA) (Wd := CkaW hw64 hw192 hfin) idOf B (q + 1) B Δcka (qep_c + 1) maxForwardJumps
      l tStarH tStar (fits_of_lt64 hw64 (by norm_num)) (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by omega)) (Pst := fun _ => True)).conseq
      (fun _ hR => ⟨trivial, hR.2.1⟩) (fun _ _ _ h => h) (Nat.zero_le outerDFXF))

end ConcreteShifted

/-! ## §3. Clamped `DFPkgCka` Exports (`#54`) -/

section Leaf54Exports

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ}

private noncomputable def dfPkg_B_cka_shifted
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (d Δcka l tStarH t : ℕ) (ht : t ∈ Finset.Ico d (qep + 1 + 2)) (hΔ : Δcka ≤ 2)
    (hl : l ≤ t) (htH : tStarH ≤ t)
    (hEq : ∀ qep_c, d ≤ t →
      (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_cka
        (some (t - d)) t =
      compilePureAuxRed
        (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
        (redCKAAuthDFShiftedPaperGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) Δcka (qep_c + 1)
          maxForwardJumps l tStarH t)) :
    DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        (some (t - d)) t) :=
  let hfin : GsuppFiniteAll _ _ := cka_hfin_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hLaw
  dfSimPkg_shiftedCase_of_kitTriple C K idA idB Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
    hWin (outerDF_qMaxFit hWin hℓ hW) hfin
    (ckaSessQueryCode_opCap w (pos_of_ge64 hWin.1) (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (fun r => r.B_cka (some (t - d)) t) d t ht
    (fun _ => by rw [CryptoVerification.E2E.v1SessionRedsHaltedRaw_eq]) (fun _ => rfl)
    (fun qep_c _ _ => v1SessionRedsHaltedClamped_B_cka_redOps (Pt := Pt) (ℓ := ℓ)
      C K idA idB Dh encPt encT decT lam qep_c q (some (t - d)) t)
    (fun qep_c => compilePureAuxRed
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
      (redCKAAuthDFShiftedPaperGenProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) Δcka (qep_c + 1)
        maxForwardJumps l tStarH t)) hEq
    fun qep_c hqep _ hlt =>
      ⟨ShiftedReach ℓ q Pt (idsOf idA idB),
        ckaShifted_kitSessTriple (Δcka := Δcka) (qep_c := qep_c) (l := l) (tStarH := tStarH) (tStar := t)
          hWin.1 hWin.2 hℓ (by omega) hΔ hqep (by omega) (by omega) (by omega)
          (sessQueryMaxSlot_fits_headroom48 hWin hℓ hW) (ptLen_le_512_of_eq hPtF) hfin (idsOf idA idB)⟩

/-- **`DFPkgCka` for clamped `B_cka2`** (`(some (t - 2), t)`, `t ∈ Ico 2 (qep + 3)`, `#54`). -/
noncomputable def dfPkg_B_cka2
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) :
    DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        (some (t - 2)) t) :=
  dfPkg_B_cka_shifted hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam 2 0 (t - 1) 0 t ht
    (by decide) (Nat.sub_le _ _) (Nat.zero_le _) fun _ h2 => by
      have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨h2, rfl⟩
      dsimp only [v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redCKAAuthDFCasePaperAtomicProg]
      split_ifs; unfold Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic
      exact guardRed_pos hℓ _ _ _ _

/-- **`DFPkgCka` for clamped `B_cka3`** (`(some (t - 3), t)`, `t ∈ Ico 3 (qep + 3)`, `#54`). -/
noncomputable def dfPkg_B_cka3
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) :
    DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        (some (t - 3)) t) :=
  dfPkg_B_cka_shifted hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam 3 1 (t - 2) t t ht
    (by decide) (Nat.sub_le _ _) le_rfl fun _ h3 => by
      have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
      have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨h3, rfl⟩
      dsimp only [v1SessionRedsPaper,
        Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper.redCKAAuthDFCasePaperAtomicProg]
      split_ifs; unfold Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic
      exact guardRed_pos hℓ _ _ _ _

end Leaf54Exports

end Computational.Proofs.WordRAM.Session.OuterDFCkaPkg
