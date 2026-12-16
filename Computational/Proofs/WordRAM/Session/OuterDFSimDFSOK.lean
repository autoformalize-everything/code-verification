/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep  -- proof-setup: allow-public-import re-exports sessionRAMTimeMax_mono_qep and ramWidthOK_mono_qep
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import OuterSimPkg, RAMWordWindow, SessAdvUnliftSimHoles, outerDFParams, and v1SessionRedsHaltedClamped appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit  -- proof-setup: allow-public-import DFQuerySuite appears in public dfQuerySuite_opCap
import Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Closed `SessOK`, `OuterSimPkg`, & `SessAdvUnliftSimHoles` for `simDeliverForge` (`#52` / `SESS-ODF-2`)

**Not trusted.** Exports `dfQuerySuite_opCap` across all 38 tags of
`sessBaseIface … (fig8SmIfaceDF ℓ Pt)`, discharges `WireSnapMkPubDFSessOK`, `ParseRecvDFSpec`, and
`KnownSeedDFSpec` from `OuterDFSimCryptoSOK`, and exports `simDeliverForge_outerSimPkg` and
`simDeliverForge_sessAdvSimHoles`.
-/

public section

set_option autoImplicit false

open OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG SessG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction Env SMTagDF atomicSessionOps atomicSig e2eSessionCodec
  fig8SmIfaceDF smQT)
open SessionPrim (SessOp)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT
  dfStepHaltedC simDeliverForgeFinishHaltedC simDeliverForgeInitHaltedC
  simDeliverForgeRedProgHalted)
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
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeAll_cap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap sessionClassesAbs sharedWF_df)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCodeAll_tight)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_simDeliverForge_eq)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep (fits_qep_min_succ natCap_lt61)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (OuterSimPkg Q_sess
  simDeliverForge_sessAdvSimHoles_of_pkg valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimCryptoSOK (CryptoQuerySuite
  dfCryptoQuerySuite_opCap fits_wire_of_ramWidthOK knownSeedDecryptAtomicFastC_sessOK
  parseRecvAtomicC_pw_sessOK pq_len_le_3600000_of_sat_pqShp wireSnapMkPubAtomicC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj
  dfSessQueryCodeAll_tight_XQ_le_of_sat outerPrimCap spqrSiteD1600)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite DFReach dfReach_valFitsW
  sessOpAnsCapLocal sessOpOfBaseTagLocal simDeliverForgeClamped_cost_le
  simDeliverForgeClamped_size_le simDeliverForgeFinishHaltedC_sessOK
  simDeliverForgeInitHaltedC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv (KnownSeedDFSpec ParseRecvDFSpec
  dfStepHaltedC_sessOK_succ)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase (noGrow_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend (WireSnapMkPubDFSessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8DFAnsCap outerDFParams
  outerSessTS outerSessXF outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfSessQueryCodeAll_opCap
  df_gsuppFiniteAll_opCap sessAnsPred_opCap sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOK

abbrev sessionRAMTimeMax_mono_qep := @OuterDFRegimeSimStep.sessionRAMTimeMax_mono_qep
abbrev ramWidthOK_mono_qep := @OuterDFRegimeSimStep.ramWidthOK_mono_qep

/-! ## §1. `DFQuerySuite` Inhabitation (`dfQuerySuite_opCap`) -/

private theorem sessOpAnsCapLocal_eq (ℓ : ℕ) (o : SessOp) :
    sessOpAnsCapLocal ℓ o = sessOpAnsCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o <;> rfl
  all_goals rfl

private theorem sessOpOfBaseTagLocal_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {I : ReductionDsl.Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) :
    sessOpOfBaseTagLocal g = sessOpOfBaseTag g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  case inr.inl => rcases s with _ | _ | (_ | _ | _ | _) <;> rfl
  all_goals rfl

/-- Concrete `DFQuerySuite` instance across all 38 tags of `sessBaseIface … (fig8SmIfaceDF ℓ Pt)`. -/
theorem dfQuerySuite_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (hw192 : w ≤ 192) (capTag : SMTagDF → ℕ) :
    DFQuerySuite (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 capTag
      (dfChalAnsA_opCap (ℓ := ℓ) w (sessOpAnsCap ℓ) capTag fig8CapNat)
      (dfSessQueryCodeAll_opCap (ℓ := ℓ) w hw0 (sessOpAnsCap ℓ) capTag fig8CapNat) where
  ans_at g x y hy := by
    rcases g with g₁ | (g₂ | g₀)
    · dsimp only [dfChalAnsA_opCap, sessAnsPred_opCap] at hy
      cases h : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) with
      | none => rw [h] at hy; exact le_trans hy (Nat.zero_le _)
      | some o => rw [h] at hy; exact le_trans hy (sessOpAnsCap_le_primCap ℓ o)
    · exact le_trans hy (sessOpAnsCap_le_primCap ℓ .samplePt)
    · exact hy
  xq_le g sh x hx := by
    have hcapEq : (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) =
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0) := by
      rw [sessOpOfBaseTagLocal_eq g]
      cases sessOpOfBaseTag g with
      | none => rfl
      | some o => exact (sessOpAnsCapLocal_eq ℓ o).symm
    have hxqEq : (dfSessQueryCodeAll_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag
          fig8CapNat).XQ g x =
        (dfSessQueryCodeAll_tight (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0)
          capTag fig8CapNat).XQ g x := by
      change (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0)
          (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight w hw0 capTag fig8CapNat)).XQ g x =
        (mkSessQueryCodeAll_cap (fig8SmDFWireBij ℓ Pt) w hw0
          (match sessOpOfBaseTagLocal g with | some o => sessOpAnsCapLocal ℓ o | none => 0)
          (Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift.dfChalQC_tight w hw0
            capTag fig8CapNat)).XQ g x
      rw [hcapEq]; rfl
    rw [hxqEq]
    exact dfSessQueryCodeAll_tight_XQ_le_of_sat hw0 hw192 capTag g sh x hx

/-! ## §2. Crypto Hook Discharges (`wireSnapMkPubDF_sessOK`, `parseRecvDF_sessOK`, `knownSeedDF_sessOK`) -/

section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w

private theorem wireSnapMkPubDF_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))) (qc : QueryCode dfBaseI)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega) A qc) :
    WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w (by omega) A qc := by
  intro Γ P inpE Be hinp
  exact (wireSnapMkPubAtomicC_sessOK hw64 hw192 hPt hℓ A qc hCrypto inpE
    (hinp.conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1.trans (by norm_num), h.2⟩) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ hy out hout => ⟨(hy out hout).2.1, (hy out hout).2.2.2.2⟩) (by omega)

private theorem parseRecvDF_sessOK {bW : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hbW : Fits w (400 * bW + 2 ^ 31)) (idA idB : IdentityKey)
    (A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))) (qc : QueryCode dfBaseI)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega) A qc) :
    ParseRecvDFSpec (hw0 := by omega) A qc idA idB bW (1650 * bW + 2 ^ 40) := by
  intro Γ P qBE pqE wE hqQ hqPq hqW hPost
  exact (parseRecvAtomicC_pw_sessOK hw64 hw192 hPt hℓ hbW A qc hCrypto idA idB (2 ^ 32) (by norm_num)
    (Pw := fun ρ w0 => w0 = wE.eval ρ) qBE pqE wE
    (noGrow_sessOK qBE hqQ fun _ _ _ => trivial)
    (noGrow_sessOK pqE hqPq fun ρ hp _ => pq_len_le_3600000_of_sat_pqShp hℓ _ (hPost ρ hp).1)
    (noGrow_sessOK wE hqW fun ρ hp _ => ⟨(hPost ρ hp).2, rfl⟩)).conseq (fun _ h => h)
    (fun _ _ _ hy parsed hparsed => by
      obtain ⟨_, hpq, hctrB, hpt, hctr, _, rfl, _, _⟩ := hy parsed hparsed
      exact ⟨hpq, hctrB, hpt, hctr, by omega⟩)
    (by omega)

private theorem knownSeedDF_sessOK {q j : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j ≤ q)
    (hbHon : Fits w (400 * (L_honest ℓ + 8) + 2 ^ 31)) (idA idB : IdentityKey)
    (A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))) (qc : QueryCode dfBaseI)
    (hCrypto : CryptoQuerySuite C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega) A qc) :
    KnownSeedDFSpec (hw0 := by omega) A qc idA idB q
      (25001 * q + 25000) (2 ^ 32) q j (2 ^ 40 * (q + 1)) := by
  intro Γ P snapsE qBE tE wE c'E hqSn hqQ hqT hqW hqC' hPost
  have hbW : Fits w (400 * L_honest ℓ + 2 ^ 31) := fits_mono (by omega) hbHon
  have hncLe62 : OuterDFSimDFSOKBase.natCap j ≤ 2 ^ 62 := (natCap_lt61 hq32 hj).le.trans (by norm_num)
  refine (knownSeedDecryptAtomicFastC_sessOK (bW := L_honest ℓ) (bC := L_honest ℓ)
    hw64 hw192 hPt hℓ hbW hbHon (by omega) (by omega) (by norm_num) A qc hCrypto idA idB
    snapsE qBE tE wE c'E
    (noGrow_sessOK snapsE hqSn fun ρ hp _ e he => by
      have hmem := List.mem_of_mem_take he; obtain ⟨hsat, hraw, _, _⟩ := hPost ρ hp
      exact ⟨(hsat.2 e hmem).2.1.trans hncLe62, hraw e hmem⟩)
    (noGrow_sessOK qBE hqQ fun _ _ _ => trivial) (noGrow_sessOK tE hqT fun _ _ _ => trivial)
    (noGrow_sessOK wE hqW fun ρ hp _ => (hPost ρ hp).2.2.1)
    (noGrow_sessOK c'E hqC' fun ρ hp _ => (hPost ρ hp).2.2.2)).conseq (fun _ h => h)
    (fun _ _ _ hy decOpt out hdec hout => ⟨(hy decOpt out hdec hout).1, (hy decOpt out hdec hout).2.1⟩) ?_
  have hLhBnd : 2500 * L_honest ℓ ≤ 26000000000 := by dsimp only [L_honest]; omega
  have hqSlope : q * (3 * w + 2 ^ 37) + (25001 * q + 25001) * (w + 2 ^ 20) ≤
      170000000000 * q + 27000000000 := by
    have hm1 := Nat.mul_le_mul_left q (by omega : 3 * w + 2 ^ 37 ≤ 137438954048)
    have hm2 := Nat.mul_le_mul_left (25001 * q + 25001) (by omega : w + 2 ^ 20 ≤ 1048768)
    linarith
  linarith

end AutoVars

/-! ## §3. Full `dfStepHaltedC_opCap_sessOK`, `simDeliverForge_outerSimPkg`, & `simDeliverForge_sessAdvSimHoles` (`#52`) -/

private theorem dfStepHaltedC_opCap_sessOK {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k < q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp) :
    let hw0 := pos_of_ramWordWindow hWin
    let A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) :=
      dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let qc := dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n) fig8CapNat
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] =>
        DFReach ℓ q (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q))
      (fun _ v => DFReach ℓ q k v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  intro hw0 A qc
  have hSuite := dfQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0 hWin.2 (fig8DFAnsCap ℓ q n)
  have hCrypto := dfCryptoQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam hw0 (fig8DFAnsCap ℓ q n)
  have hWire := fits_wire_of_ramWidthOK hℓ hW
  exact dfStepHaltedC_sessOK_succ (qep₀ := qep) hWin.1 hWin.2 hPt hℓ hq32 hk hW hqep
    idA idB (fig8DFAnsCap ℓ q n) (fits_fig8DFAnsCap hWin hℓ hq32 hW)
    ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, le_rfl⟩ le_rfl A qc hSuite
    (wireSnapMkPubDF_sessOK hWin.1 hWin.2 hPt hℓ A qc hCrypto)
    (parseRecvDF_sessOK hWin.1 hWin.2 hPt hℓ (fits_mono (by omega) hWire.1) idA idB A qc hCrypto)
    (knownSeedDF_sessOK hWin.1 hWin.2 hPt hℓ hq32 (Nat.sub_le q (k + 1)) hWire.2 idA idB A qc hCrypto)
    (by have := Nat.mul_le_mul_right (L_inj ℓ n) (by norm_num : 1650 ≤ 1800); linarith) inp hQ

/-- **Closed `OuterSimPkg` for `(v1SessionRedsHaltedClamped … qep q).simDeliverForge` (`0` residual
hypotheses).** -/
noncomputable def simDeliverForge_outerSimPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OuterSimPkg C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin)
        (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).simDeliverForge :=
  let hw0 := pos_of_ramWordWindow hWin
  let qep' := min qep (q + 4)
  let R_real : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fig8SmIfaceDF ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool :=
    { σ := dfHaltedT ℓ Pt, init := simDeliverForgeInitHaltedC C K Dh encPt encT decT lam,
      handle := dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep' q
      finish := simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam }
  have hRedEq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge = R_real := by
    rw [v1SessionRedsHaltedClamped_simDeliverForge_eq,
      Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted]
    unfold simDeliverForgeRedProgHalted; simp only [hℓ, ↓reduceDIte]; rfl
  have hW' := ramWidthOK_mono_qep (Nat.min_le_left qep (q + 4)) hW
  have hqepFit := fits_qep_min_succ hWin.1 hq32 (qep := qep)
  let A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) :=
    dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  let qc := dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
    (fig8DFAnsCap ℓ q n) fig8CapNat
  have hSz0 := simDeliverForgeClamped_size_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32
    C K idA idB Dh encPt encT decT lam
  have hCost0 := simDeliverForgeClamped_cost_le (ℓ := ℓ) (Pt := Pt) (qep := qep) hq32
    C K idA idB Dh encPt encT decT lam
  let pkgReal : OuterSimPkg C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n q A qc
        (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF (outerSessTS ℓ) R_real :=
    OuterSimPkg.of_sessOK (Ans := A) hWin.1 hWin.2
      (fun {_} oa => df_gsuppFiniteAll_opCap (w := w) (capNat := fig8CapNat) (capMax := outerPrimCap ℓ)
        hLawfulPt (fun o => (sessOpAnsCap_le_primCap ℓ o).trans
          (by dsimp only [outerPrimCap]; exact Nat.add_le_add_right (Nat.mul_le_mul_right ℓ (by decide)) _))
        (fig8DFAnsCap ℓ q n)
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega)) oa)
      qc R_real (by rwa [hRedEq] at hSz0) (by rwa [hRedEq] at hCost0) (DFReach ℓ q)
      (valFitsW_smQenc hWin.1 hℓ hW) (fun _ _ hk hR => dfReach_valFitsW hWin.1 hℓ hq32 hk hR)
      (simDeliverForgeInitHaltedC_sessOK hWin.1 hWin.2 hPt hℓ C K Dh encPt encT decT lam
        (fig8DFAnsCap ℓ q n) A qc
        (dfQuerySuite_opCap (ℓ := ℓ) C K Dh encPt encT decT lam (by omega) hWin.2 (fig8DFAnsCap ℓ q n)))
      (fun _ hk t ht =>
        dfStepHaltedC_opCap_sessOK hWin hPt hℓ hq32 hk hW' hqepFit
          C K idA idB Dh encPt encT decT lam t ht)
      (fun _ _ => simDeliverForgeFinishHaltedC_sessOK C K Dh encPt encT decT lam A qc)
  hRedEq ▸ pkgReal

/-- **Closed `SessAdvUnliftSimHoles` for `#52` (`SESS-ODF-2`: `simDeliverForge`, `0` residual
hypotheses).** -/
theorem simDeliverForge_sessAdvSimHoles {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    SessAdvUnliftSimHoles (sharedWF_df Pt ℓ w n q) (fig8SmDFWireBij ℓ Pt) (gameOf (SessG ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).sess
      (outerDFParams ℓ w (pos_of_ramWordWindow hWin) n (atomicSpqrStateSplitTbl ℓ Pt w)
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).simDeliverForge := by
  obtain ⟨k, hk, h⟩ := hPtF
  exact simDeliverForge_sessAdvSimHoles_of_pkg hWin hLawfulPt ⟨k, hk, h⟩ hℓ hq32 hW
    C K idA idB Dh encPt encT decT lam
    (simDeliverForge_outerSimPkg hWin hLawfulPt (fun p => (h p).le.trans hk) hℓ hq32 hW
      C K idA idB Dh encPt encT decT lam)

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOK
