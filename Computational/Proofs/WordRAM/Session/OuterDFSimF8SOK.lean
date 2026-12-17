/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep  -- proof-setup: allow-public-import re-exports sessionRAMTimeMax_mono_qep and ramWidthOK_mono_qep
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import OuterSimPkg, RAMWordWindow, SessAdvUnliftSimHoles, outerDFParams, and v1SessionRedsHaltedClamped appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew
import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Closed `SessOK`, `OuterSimPkg`, & `SessAdvUnliftSimHoles` for `simFig8` (`#51` / `SESS-ODF-1`)

**Not trusted.** Discharges `MkPubF8SessOK` from `OuterDFSimCryptoSOK`, unites `Send` + `Corrupt`
(`OuterDFSimF8SOKSendCorr`) with `Receive` (`OuterDFSimF8SOKRecvSame` + `OuterDFSimF8SOKRecvNew`)
across `simHaltedStepDispatchC`, and exports:

* `simFig8_outerSimPkg`: closed `OuterSimPkg` for `(v1SessionRedsHaltedClamped …).simFig8`.
* `simFig8_sessAdvSimHoles`: closed `SessAdvUnliftSimHoles` for `#51` (`SESS-ODF-1`).
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G SessG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Env e2eSessionCodec fig8SmIface smQT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedRawStepC
  simFig8RedProgHalted simFig8RedProgHaltedReal simHaltedT)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap sessionClassesAbs sharedWF_f8)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep (fits_qep_min_succ)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (OuterSimPkg Q_sess
  simFig8_sessAdvSimHoles_of_pkg valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  f8CryptoQuerySuite_opCap mkPubAtomicC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (outerPrimCap skCap spqrSiteD1600)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach f8Reach_valFitsW
  f8SessQueryCodeAll_opCap_suite simFig8Clamped_cost_le simFig8Clamped_size_le
  simFig8FinishHaltedC_sessOK simFig8InitHaltedC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvNew (extractHaltedRecvOptE_sessOK
  simHaltedStepDispatchC_recv_opCap_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKRecvSame (liftSessReC_caseOpt_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr (MkPubF8SessOK
  simHaltedStepDispatchC_sendCorr_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8AnsCap outerDFParams
  outerSessTS outerSessXF outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8SessQueryCodeAll_opCap
  f8_gsuppFiniteAll_opCap fig8ChalAnsA_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimF8SOK

abbrev sessionRAMTimeMax_mono_qep := @OuterDFRegimeSimStep.sessionRAMTimeMax_mono_qep
abbrev ramWidthOK_mono_qep := @OuterDFRegimeSimStep.ramWidthOK_mono_qep

private theorem mkPubF8_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega) A qc) :
    MkPubF8SessOK C K Dh encPt encT decT lam idA idB w (by omega) A qc := by
  intro Γ P sBaseE qBE rqE pnE hsb hq hrq hpn
  exact (mkPubAtomicC_sessOK hw64 hw192 hPt hℓ idA idB A qc hCrypto sBaseE qBE rqE pnE
    (hsb.conseq (fun _ h => h)
      (fun _ _ _ h => ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩) le_rfl)
    hq hrq hpn).conseq
    (fun _ h => h) (fun _ _ _ hy out hout => ⟨(hy out hout).2.1, (hy out hout).2.2.2.2⟩) (by omega)

private theorem simFig8HaltedRawStepC_sessOK {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k < q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp) :
    let hw0 := pos_of_ramWordWindow hWin
    let A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) :=
      fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let qc := f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8AnsCap ℓ q n) fig8CapNat
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] =>
        F8Reach ℓ q (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q))
      (fun _ v => F8Reach ℓ q k v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  intro hw0 A qc
  have hSuite := f8SessQueryCodeAll_opCap_suite (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hWin.2 (fig8AnsCap ℓ q n)
  have hCrypto := f8CryptoQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0 (fig8AnsCap ℓ q n)
  have hcapTag := fits_fig8AnsCap hWin hℓ hq32 hW
  let P0 : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop :=
    fun ρ => F8Reach ℓ q (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp
  have hExtr := extractHaltedRecvOptE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (hw0 := by omega) (A := A) (qc := qc)
    inp hQ (P := P0) (fun _ hp => hp.2)
  have hSendCorr := simHaltedStepDispatchC_sendCorr_sessOK (n := n) (qep := qep) (q := q)
    (k := k + 1) hWin.1 hWin.2 hPt hℓ hq32 (Nat.succ_pos k) (Nat.succ_le_of_lt hk)
    (fits_mono (Nat.le_succ qep) hqep) idA idB (fig8AnsCap ℓ q n) hcapTag ⟨le_rfl, le_rfl⟩
    (by dsimp only [fig8AnsCap, skCap]; omega)
    A qc hSuite (mkPubF8_sessOK hWin.1 hWin.2 hPt hℓ idA idB A qc hCrypto) inp
    (P := P0) (fun _ hp => hp.1)
  have hRecv := simHaltedStepDispatchC_recv_opCap_sessOK (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (n := n) (qep := qep) (q := q) (k := k + 1)
    hWin.1 hWin.2 hPt hℓ hq32 (Nat.succ_pos k) (Nat.succ_le_of_lt hk) hW hqep
    idA idB (fig8AnsCap ℓ q n) hcapTag ⟨le_rfl, le_rfl⟩ inp (P0 := P0) (fun _ hp => hp.1)
  dsimp only [simFig8HaltedRawStepC,
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simHaltedStepDispatchC]
  exact (liftSessReC_caseOpt_sessOK hExtr
    (hSendCorr.conseq (fun _ hp => hp.1) (fun _ _ _ h => h) le_rfl)
    (hRecv.conseq (fun ρ' hp' => ⟨hp'.1, hp'.2 (envHd ρ') rfl⟩) (fun _ _ _ h => h) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- **Closed `OuterSimPkg` for `(v1SessionRedsHaltedClamped … qep q).simFig8` (`0` residual
hypotheses).** -/
noncomputable def simFig8_outerSimPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OuterSimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin)
        (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
      (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8 :=
  let hw0 := pos_of_ramWordWindow hWin
  let qep' := min qep (q + 4)
  have hRedEq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8 =
      simFig8RedProgHaltedReal (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep' q := by
    rw [v1SessionRedsHaltedClamped_simFig8_eq]; unfold simFig8RedProgHalted; simp only [hℓ, ↓reduceIte]; rfl
  have hW' := ramWidthOK_mono_qep (Nat.min_le_left qep (q + 4)) hW
  have hqepFit := fits_qep_min_succ hWin.1 hq32 (qep := qep)
  let A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)) :=
    fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
  let qc := f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
    (fig8AnsCap ℓ q n) fig8CapNat
  have hSz0 := simFig8Clamped_size_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32 C K idA idB Dh encPt encT decT lam
  have hCost0 := simFig8Clamped_cost_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32 C K idA idB Dh encPt encT decT lam
  let pkgReal : OuterSimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q A qc
        (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
        (simFig8RedProgHaltedReal (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep' q) :=
    OuterSimPkg.of_sessOK (Ans := A) hWin.1 hWin.2
      (fun {_} oa => f8_gsuppFiniteAll_opCap (w := w) (capNat := fig8CapNat) (capMax := outerPrimCap ℓ)
        hLawfulPt (fun o => (sessOpAnsCap_le_primCap ℓ o).trans
          (by dsimp only [outerPrimCap]; exact Nat.add_le_add_right (Nat.mul_le_mul_right ℓ (by decide)) _))
        (fig8AnsCap ℓ q n)
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (by omega)) oa)
      qc (simFig8RedProgHaltedReal (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep' q)
      (by rwa [hRedEq] at hSz0) (by rwa [hRedEq] at hCost0) (F8Reach ℓ q)
      (valFitsW_smQenc hWin.1 hℓ hW) (fun _ _ hk hR => f8Reach_valFitsW hWin.1 hℓ hq32 hk hR)
      (simFig8InitHaltedC_sessOK hWin.1 hWin.2 hPt hℓ C K Dh encPt encT decT lam (fig8AnsCap ℓ q n) A qc
        (f8SessQueryCodeAll_opCap_suite (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (by omega) hWin.2 (fig8AnsCap ℓ q n)))
      (fun _ hk t ht =>
        simFig8HaltedRawStepC_sessOK hWin hPt hℓ hq32 hk hW' hqepFit
          C K idA idB Dh encPt encT decT lam t ht)
      (fun _ _ => simFig8FinishHaltedC_sessOK C K Dh encPt encT decT lam A qc)
  hRedEq ▸ pkgReal

/-- **Closed `SessAdvUnliftSimHoles` for `#51` (`SESS-ODF-1`: `simFig8`, `0` residual hypotheses).** -/
theorem simFig8_sessAdvSimHoles {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    SessAdvUnliftSimHoles (sharedWF_f8 Pt ℓ w n q) (fig8SmWireBij ℓ Pt) (gameOf (SessG ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).sess
      (outerDFParams ℓ w (pos_of_ramWordWindow hWin) n (atomicSpqrStateSplitTbl ℓ Pt w)
        C K idA idB Dh encPt encT decT lam qep q).simFig8
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simFig8 := by
  obtain ⟨k, hk, h⟩ := hPtF
  exact simFig8_sessAdvSimHoles_of_pkg hWin hLawfulPt ⟨k, hk, h⟩ hℓ hq32 hW C K idA idB Dh encPt encT decT lam
    (simFig8_outerSimPkg hWin hLawfulPt (fun p => (h p).le.trans hk) hℓ hq32 hW C K idA idB Dh encPt encT decT lam)

end Computational.Proofs.WordRAM.Session.OuterDFSimF8SOK
