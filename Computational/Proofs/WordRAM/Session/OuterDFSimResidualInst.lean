/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFRedNodes  -- proof-setup: allow-public-import OuterDFSliceInst/outerFB/outerHB/outerDst and v1Clamped_*_hLay appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import DFSimPkg, dfStepTD, dfStepTS appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import OuterDFUnliftSimHoles, SessAdvUnliftSimHoles, OuterDFRedParams appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap, ckaPrngAnsCap, and *_opCap AnsPreds/QueryCodes appear in exported signatures
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# `OuterDFUnliftSimHoles` Assembly: DF Families Reduced to `{pkg, hCost}` (`OuterDFSimResidualInst`)

**Not trusted.** Provides:
1. Class-derived DF query guard (`outerDFQinOf`, `outerDFQinOf_hQin`, `outerDFClass_hAdv`),
   `outerDF_qMaxFit`, `outerDFTS_ge_142`, and `dfStepTS_le_outerDFTS`.
2. `OuterDFHCost`, `outerDFParamsAt`, and `OuterDFBudgetOK`.
3. Per-family `DFPkg*` aliases, `outerDFInst_challSimDF`, and `OuterDFSimHCosts`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (CostedReduction GameCodec Iface Ty atomicFig8Ops atomicPureOps atomicSig
  ckaTargetIface fig8SmCodecDF fig8SmIfaceDF fsaeadHeaderIface prngTargetIface)
open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (healEpoch)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst

open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (OuterDFRedParams fig8ToSessOps
  liftSessBaseRed sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap fig8DFQueryFit fsAnsCap
  sessQueryMaxF8 sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48 sessSendMaxF8
  sessionClassesAbs sharedWF_df)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfDefault_chalAns_at
  sharedWF_df_imp_dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg dfStepTD dfStepTS)
open Computational.Proofs.WordRAM.Session.OuterDFRedNodes (v1Clamped_challSimDF_hLay)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (challSimDF_redGenOK1_session
  outerDFTS outerHB outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap dfChalAnsA_opCap dfSessQueryCode_opCap
  dfSimPkg_to_sessAdvSimHoles_opCap fsChalAnsA_opCap fsSessQueryCode_opCap prngChalAnsA_opCap
  prngSessQueryCode_opCap sessAnsPred_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (nativeRC_reSampR_eq)

/-! ## §1. Class-Derived DF Query Guard, `qMaxFit`, & `dfStepTS` -/

/-- Exact per-query guard implied by `(sessionClassesAbs Pt ℓ w n q).df`. -/
@[expose] def outerDFQinOf (Pt : Type) [BitCodec Pt] [Zero Pt] (ℓ w n : ℕ) :
    (Fig8DFG Pt ℓ).Domain → Prop :=
  fun t =>
    natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
    fig8DFQueryFit ℓ n t ∧
    natFieldsFit 60 (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t

/-- Discharges the `hQin` side condition for `outerDFQinOf`. -/
theorem outerDFQinOf_hQin {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} :
    ∀ t, outerDFQinOf Pt ℓ w n t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n := by
  rintro t ⟨h1, h2, _⟩
  refine ⟨h1, ?_⟩
  rcases t with (((((_ | _) | _) | _) | _) | _) <;>
    (simp only [fig8DFQueryFit, sessSendMaxF8, sessQueryMaxF8] at h2 ⊢; omega)

private theorem allGameQueries_and {κ α : Type} {G : OracleSpec κ}
    {P Q : G.Domain → Prop} {oa : OracleComp (unifSpec + G) α}
    (hp : AllGameQueries P oa) (hq : AllGameQueries Q oa) :
    AllGameQueries (fun t => P t ∧ Q t) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueries]
  | query_bind q _ ih =>
    rcases q with u | t
    · simp only [AllGameQueries, construct_query_bind] at hp hq ⊢
      exact fun v => ih v (hp v) (hq v)
    · simp only [AllGameQueries, construct_query_bind] at hp hq ⊢
      exact ⟨⟨hp.1, hq.1⟩, fun y => ih y (hp.2 y) (hq.2 y)⟩

/-- Discharges `hAdv` from `(sessionClassesAbs Pt ℓ w n q).df X`. -/
theorem outerDFClass_hAdv {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n q : ℕ} :
    ∀ X, (sessionClassesAbs Pt ℓ w n q).df X →
      IsQueryBoundP X (fun t => t.isRight = true) q ∧
        AllGameQueries (outerDFQinOf Pt ℓ w n) X := by
  intro X ⟨⟨hq, hnat⟩, hfit, hnat60⟩
  exact ⟨hq.of_imp fun t ht => by cases t <;> [cases ht; rfl],
    allGameQueries_and hnat (allGameQueries_and hfit hnat60)⟩

/-- `Fits w (sessQueryMaxF8 ℓ n)` from the `OuterDFSlice` width hypothesis. -/
theorem outerDF_qMaxFit {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) : Fits w (sessQueryMaxF8 ℓ n) := by
  have h48 := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hw64 : 64 ≤ w := hWin.1
  have hle : sessQueryMaxF8 ℓ n ≤ sessQueryMaxSlot ℓ n := by
    dsimp only [sessQueryMaxF8, sessQueryMaxSlot]; omega
  have hmul : sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤
      1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) :=
    Nat.le_mul_of_pos_left _ (by omega)
  show sessQueryMaxF8 ℓ n < 2 ^ w; omega

/-- `142 ≤ outerDFTS ℓ n q` for all `ℓ n q`. -/
theorem outerDFTS_ge_142 (ℓ n q : ℕ) : 142 ≤ outerDFTS ℓ n q := by
  unfold outerDFTS; split_ifs <;> omega

/-- `dfStepTS ℓ w n q ≤ outerDFTS ℓ n q` whenever `w ≤ 192`, `ℓ < 10 ^ 6`, and `0 < q`. -/
theorem dfStepTS_le_outerDFTS {ℓ w n q : ℕ} (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hq : 0 < q) : dfStepTS ℓ w n q ≤ outerDFTS ℓ n q := by
  simp only [dfStepTS, outerDFTS, show q ≠ 0 by omega, ↓reduceIte]
  have := Nat.mul_le_mul_right (48 * ℓ + 2 ^ 28 * (q + 2)) (show 2 * (9 * w + 160) ≤ 3776 by omega)
  linarith

/-! ## §2. `OuterDFHCost`, `outerDFParamsAt`, & `OuterDFBudgetOK` -/

/-- Per-phase static cost bound `≤ outerPhaseCostCap q` on the lifted re-sampled reduction. -/
abbrev OuterDFHCost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (q : ℕ) {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) : Prop :=
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
  R_re.init.cost ≤ outerPhaseCostCap q ∧ R_re.handle.cost ≤ outerPhaseCostCap q ∧
    R_re.finish.cost ≤ outerPhaseCostCap q

/-- Parametric `OuterDFRedParams` (forwards `OuterDFSliceInst.outerDFParamsAt`). -/
noncomputable abbrev outerDFParamsAt {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w : ℕ) (hw0 : 0 < w) (n : ℕ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q tD tS xDI xDS xDF : ℕ) :
    OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam :=
  OuterDFSliceInst.outerDFParamsAt ℓ w hw0 n extraTbl C K idA idB Dh encPt encT decT lam qep q
    tD tS xDI xDS xDF

/-- Frame-slack accounting helper for `nativeRC`-direct DF extra budgets `(xDI, xDS, xDF)`. -/
@[expose] def OuterDFBudgetOK (ℓ w n q tD tS xDI xDS xDF Δ : ℕ) : Prop :=
  dfStepTD ℓ w n ≤ tD ∧ 142 ≤ tS ∧ (0 < q → dfStepTS ℓ w n q ≤ tS) ∧
  Fits w (Hmax (outerHB ℓ n) Δ q + tS) ∧
  tD + (35 * outerPhaseCostCap q + xDI) ≤ Δ ∧
  tD + (35 * outerPhaseCostCap q + xDS) ≤ Δ ∧
  tD + (35 * outerPhaseCostCap q + xDF) ≤ Δ

/-! ## §3. Per-Field `DFPkg*` Aliases, `outerDFInst_challSimDF`, & `OuterDFSimHCosts` -/

/-- Canonical `DFSimPkg` alias for `#53` (`challSimDF`). -/
abbrev DFPkgChallSim {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q xDI xDS xDF : ℕ) :
    Type :=
  DFSimPkg C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (pos_of_ramWordWindow hWin) n q
    (dfChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    (dfSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n) fig8CapNat)
    (outerDFQinOf Pt ℓ w n) q xDI xDS xDF
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF

/-- Canonical `DFSimPkg` alias for `#54`/`#57` (`B_cka`, `B_cka_u`). -/
abbrev DFPkgCka {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (q xDI xDS xDF : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool) : Type :=
  DFSimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
    (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (outerDFQinOf Pt ℓ w n) q xDI xDS xDF R₀

/-- Canonical `DFSimPkg` alias for `#55`/`#58` (`B_prng`, `B_prng_u`). -/
abbrev DFPkgPrng {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q xDI xDS xDF : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool) : Type :=
  DFSimPkg C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
    (prngChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (prngSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (outerDFQinOf Pt ℓ w n) q xDI xDS xDF R₀

/-- Canonical `DFSimPkg` alias for `#56`/`#59` (`B_fs`, `B_fs_u`). -/
abbrev DFPkgFs {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ w n : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q xDI xDS xDF : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool) : Type :=
  DFSimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
    (fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
    (fsSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat)
    (outerDFQinOf Pt ℓ w n) q xDI xDS xDF R₀

/-- `#53` `SESS-ODF-3` (`challSimDF`) `SessAdvUnliftSimHoles` from `{pkg, hCost}`. -/
theorem outerDFInst_challSimDF {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q tD tS xDI xDS xDF Δ : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hBdg : OuterDFBudgetOK ℓ w n q tD tS xDI xDS xDF Δ)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop}
    (hWF : ∀ t y, WF_df t y → sharedWF_df Pt ℓ w n q t y)
    (pkg : DFPkgChallSim ℓ w n hWin C K idA idB Dh encPt encT decT lam qep q xDI xDS xDF)
    (hCost : OuterDFHCost hWin q (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF) :
    SessAdvUnliftSimHoles WF_df (fig8SmDFWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).df
      (outerDFParamsAt ℓ w (pos_of_ramWordWindow hWin) n extraTbl
        C K idA idB Dh encPt encT decT lam qep q tD tS xDI xDS xDF).challSimDF
      (fig8ToSessOps K decT (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT
        decT lam qep q).challSimDF) := by
  have hw0 := pos_of_ramWordWindow hWin
  obtain ⟨htD, htS_min, htS, hWidth, hΔI, hΔS, hΔF⟩ := hBdg
  have h512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hl⟩ := hPtF; exact fun p => (hl p).le.trans hk
  exact dfSimPkg_to_sessAdvSimHoles_opCap hWin.1 hWin.2 hLaw (ptBitsOf_spec hPtF).2 h512
    (fig8SmDFWireBij ℓ Pt) (sessionClassesAbs Pt ℓ w n q).df
    (dfSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat) _ _
    ⟨rfl, rfl, rfl, (nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm⟩ pkg
    (challSimDF_redGenOK1_session hWin hLaw hPtF C K idA idB Dh encPt encT decT lam hℓ hq32 hW)
    outerDFQinOf_hQin (outerDF_qMaxFit hWin hℓ hW) htD htS_min htS
    (v1Clamped_challSimDF_hLay C K idA idB Dh encPt encT decT lam hWin hW) hWidth
    ⟨by omega, by omega, by omega⟩
    (fun g' x' y o ho hy => by
      rcases g' with _ | (⟨s, h⟩ | _)
      · dsimp only [dfChalAnsA_opCap, sessAnsPred_opCap]; rw [ho]; exact hy
      · rcases s with _ | _ | (_ | _ | _ | _) <;> first
          | (injection ho with hEq; subst hEq; exact hy) | exact nomatch h
      · cases ho)
    (fun g₀ x' => dfDefault_chalAns_at (capPrim := 0)
      (fun g => by cases g <;> dsimp only [fig8DFAnsCap] <;> omega) g₀ x')
    (fun g₀ x' y hy => sharedWF_df_imp_dfChalAnsA_at (capPrim := 0) g₀ le_rfl x' y (hWF _ y hy))
    outerDFClass_hAdv

section SimHCostsDef

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (ℓ w : ℕ) (hWin : RAMWordWindow w) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)

local notation "v1R" => v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
local notation:max "hC" W:arg I:arg R:arg => OuterDFHCost hWin q W C K Dh encPt encT decT lam I R

/-- Per-field `OuterDFHCost` inputs for the 7 lifted DF families (`#53–#59`). -/
structure OuterDFSimHCosts : Prop where
  challSimDF : hC (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt) (v1R).challSimDF
  B_cka2 : ∀ t ∈ Finset.Ico 2 (qep + 1 + 2), hC (CkaG Pt) (ckaTargetIface ℓ Pt) ((v1R).B_cka (some (t - 2)) t)
  B_prng2 : ∀ t ∈ Finset.Ico 2 (qep + 1 + 2), hC (PrngG Pt) (prngTargetIface ℓ Pt) ((v1R).B_prng (some (t - 2)) t)
  B_fs2 : ∀ t ∈ Finset.Ico 2 (qep + 1 + 2), ∀ j < q, ∀ stage la : Bool,
    hC (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) ((v1R).B_fs stage la j (some (t - 2)) t)
  B_cka3 : ∀ t ∈ Finset.Ico 3 (qep + 1 + 2), hC (CkaG Pt) (ckaTargetIface ℓ Pt) ((v1R).B_cka (some (t - 3)) t)
  B_prng3 : ∀ t ∈ Finset.Ico 3 (qep + 1 + 2), hC (PrngG Pt) (prngTargetIface ℓ Pt) ((v1R).B_prng (some (t - 3)) t)
  B_fs3 : ∀ t ∈ Finset.Ico 3 (qep + 1 + 2), ∀ j < q, ∀ stage la : Bool,
    hC (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) ((v1R).B_fs stage la j (some (t - 3)) t)
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1), ∀ par : Bool,
    hC (CkaG Pt) (ckaTargetIface ℓ Pt) ((v1R).B_cka_u tL par)
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2),
      hC (PrngG Pt) (prngTargetIface ℓ Pt) ((v1R).B_prng_u tL par t)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2), ∀ j < q, ∀ stage la : Bool,
      hC (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) ((v1R).B_fs_u stage la j tL par t)

end SimHCostsDef

end Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst
