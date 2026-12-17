/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import DFPkgChallSim, outerDFParamsAt, outerDFParams, OuterDFBudgetOK, SessAdvUnliftSimHoles appear in exported signatures
import Computational.Proofs.WordRAM.Session.SessRestRegimeChallSimDF
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import ProofLib.Solvers

/-!
# `#53` (`SESS-ODF-3`, `challSimDF`) Concrete Instantiation (`ChallSimDFInst`)

**Not trusted.** Adapts `SessRestRegimeChallSimDF.challSimDF_dfSimPkg` from uniform `outerPrimCap ℓ`
to per-`SessOp` `sessOpAnsCap ℓ` and proves `outerDFBudgetOK_ruled`, `challSimDF_pkg`, and
`challSimDF_pkg_ruled`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Iface Ops SMTagDF Sig Ty atomicFig8Ops atomicSig
  fig8SmCodecDF fig8SmIfaceDF)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFInst

open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD_mono)
open Computational.Proofs.WordRAM.Session.SessRestRegimeChallSimDF (challSimDF_dfSimPkg)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (reSampEC sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeOfChal_cap primTagXQCap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg dfStepTD)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgChallSim OuterDFBudgetOK
  dfStepTS_le_outerDFTS outerDFQinOf outerDFTS_ge_142)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFTD outerDFTS outerDFXF outerDFXI
  outerDFXS outerFB outerHB outerPhaseCostCap outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfSessQueryCode_opCap
  sessAnsPred_opCap sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)

/-! ## §1. Monotonicity adapter: `outerPrimCap ℓ` → `sessOpAnsCap ℓ` on `DFSimPkg` -/

section OpCapAdapter

open Classical in
private theorem gsupp_mono {S : Sig} {ι' : Type} {T' : OracleSpec ι'} {J : Iface S T'}
    {A₁ A₂ : AnsPred J} (hA : ∀ g x y, A₁ g x y → A₂ g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec J) α) : gsupp J A₁ oa ⊆ gsupp J A₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ hz; exact hz
  | query_bind q _ ih =>
    intro z hz; rcases q with u | ⟨g, x⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl, support_bind, Set.mem_iUnion] at hz ⊢
      obtain ⟨v, hv, hmx⟩ := hz; exact ⟨v, hv, ih v hmx⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr, support_bind, Set.mem_iUnion] at hz ⊢
      obtain ⟨y, hy, hmx⟩ := hz; refine ⟨y, hy, ?_⟩
      by_cases h1 : A₁ g x y
      · rw [ite_eq_left h1] at hmx; rw [ite_eq_left (hA g x y h1)]; exact ih y hmx
      · rw [ite_eq_right h1] at hmx; simp at hmx

private theorem compFitsW_mono {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A₁ A₂ : AnsPred J} (hA : ∀ g x y, A₁ g x y → A₂ g x y) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O J Γ t) (ρ : Env Γ),
      compFitsW w enc A₂ cm ρ → compFitsW w enc A₁ cm ρ
  | _, _, .ret _, _, h | _, _, .sample _ _, _, h => h
  | _, _, .query g e, ρ, h => ⟨h.1, fun y hy => h.2 y (hA g (e.eval ρ) y hy)⟩
  | _, _, .bind c k, ρ, h =>
      ⟨compFitsW_mono hA c ρ h.1, fun x hx =>
        let hx2 := h.2 x (gsupp_mono hA _ hx); ⟨hx2.1, compFitsW_mono hA k (.cons x ρ) hx2.2⟩⟩
  | _, _, .ite b c d, ρ, h => by
      refine ⟨h.1, ?_⟩; have h2 := h.2
      cases hb : b.eval ρ <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2 ⊢ <;>
        exact compFitsW_mono hA _ ρ h2
  | _, _, .caseOpt e n s, ρ, h => by
      refine ⟨h.1, ?_⟩; have h2 := h.2
      cases he : e.eval ρ <;> rw [he] at h2 <;> exact compFitsW_mono hA _ _ h2
  | _, _, .caseSum e l r, ρ, h => by
      refine ⟨h.1, ?_⟩; have h2 := h.2
      cases he : e.eval ρ <;> rw [he] at h2 <;> exact compFitsW_mono hA _ _ h2
  | _, _, .iter _ _ body, ρ, h =>
      ⟨h.1, h.2.1, fun j hj a ha =>
        let ha2 := h.2.2 j hj a (gsupp_mono hA _ ha); ⟨ha2.1, compFitsW_mono hA body (.cons a ρ) ha2.2⟩⟩
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h | _, _, .mapM _ _ p, ρ, h =>
      ⟨h.1, h.2.1, fun x hx => compFitsW_mono hA p (.cons x ρ) (h.2.2 x hx)⟩
  | _, _, .consumeFirstM _ _ p _, ρ, h =>
      ⟨h.1, h.2.1, fun x hx => ⟨compFitsW_mono hA p (.cons x ρ) (h.2.2 x hx).1, (h.2.2 x hx).2⟩⟩
  | _, _, .foldM _ _ _ f, ρ, h =>
      ⟨h.1, h.2.1, h.2.2.1, fun j hj x hx acc hacc =>
        let ha2 := h.2.2.2 j hj x hx acc (gsupp_mono hA _ hacc)
        ⟨ha2.1, compFitsW_mono hA f (.cons x (.cons acc ρ)) ha2.2⟩⟩

private theorem compXB_mono {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {J : Iface S T'} {A₁ A₂ : AnsPred J} {E : ExtCode O} {EC₁ EC₂ : ExtCodeC O J}
    (hA : ∀ g x y, A₁ g x y → A₂ g x y) (hS : ∀ s x, EC₁.sampX s x ≤ EC₂.sampX s x)
    (hQ : ∀ g x, EC₁.queryX g x ≤ EC₂.queryX g x)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O J Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A₂ E EC₂ cm X) : CompXB A₁ E EC₁ cm X := by
  induction hX with
  | ret e X h => exact .ret e X h
  | bind c k Xc Xk X _ _ h ihc ihk =>
      exact .bind c k Xc Xk X ihc ihk fun ρ => ⟨(h ρ).1, fun x hx => (h ρ).2 x (gsupp_mono hA _ hx)⟩
  | ite b c d Xc Xd X _ _ h ihc ihd => exact .ite b c d Xc Xd X ihc ihd h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs => exact .caseOpt e n s Xn Xs X ihn ihs h
  | caseSum e l r Xl Xr X _ _ h ihl ihr => exact .caseSum e l r Xl Xr X ihl ihr h
  | sample s e X h => exact .sample s e X fun ρ => (Nat.add_le_add_left (hS s (e.eval ρ)) _).trans (h ρ)
  | query g e X h => exact .query g e X fun ρ => (Nat.add_le_add_left (hQ g (e.eval ρ)) _).trans (h ρ)
  | iter m e body Xb Y X _ hY h ihb =>
      exact .iter m e body Xb Y X ihb (fun ρ k hk a ha => hY ρ k hk a (gsupp_mono hA _ ha)) h
  | findM K l p Xp X _ h ihp => exact .findM K l p Xp X ihp h
  | anyM K l p Xp X _ h ihp => exact .anyM K l p Xp X ihp h
  | mapM K l f Xf X _ h ihf => exact .mapM K l f Xf X ihf h
  | consumeFirstM K l p mk Xp X _ h ihp => exact .consumeFirstM K l p mk Xp X ihp h
  | foldM K l z f Xf Y X _ hY h ihf =>
      exact .foldM K l z f Xf Y X ihf (fun ρ k hk x hx acc hacc => hY ρ k hk x hx acc (gsupp_mono hA _ hacc)) h

section DFMono

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private def dfSimPkg_mono {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w} {n q qFuel xI xS xF : ℕ}
    {Ans₁ Ans₂ : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc₁ qc₂ : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool}
    (hAns : ∀ g x y, Ans₁ g x y → Ans₂ g x y) (hXQ : ∀ g x, qc₁.XQ g x ≤ qc₂.XQ g x)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w hw0 n q Ans₂ qc₂ Q_in qFuel xI xS xF R₀) :
    DFSimPkg C K Dh encPt encT decT lam I w hw0 n q Ans₁ qc₁ Q_in qFuel xI xS xF R₀ where
  Reach := pkg.Reach
  qinVal := pkg.qinVal
  reachVal := pkg.reachVal
  reachInit v hv := pkg.reachInit v (gsupp_mono hAns _ hv)
  reachStep k s hk hr t ht v hv := pkg.reachStep k s hk hr t ht v (gsupp_mono hAns _ hv)
  fitsInit := compFitsW_mono hAns _ _ pkg.fitsInit
  fitsStep k t s hk ht hr hs hq := compFitsW_mono hAns _ _ (pkg.fitsStep k t s hk ht hr hs hq)
  fitsFin k s b hk hr hs := compFitsW_mono hAns _ _ (pkg.fitsFin k s b hk hr hs)
  xInit := let ⟨X, hX, hb⟩ := pkg.xInit; ⟨X, compXB_mono (EC₁ := reSampEC _ (sessBaseExtCodeC w hw0 qc₁))
    (EC₂ := reSampEC _ (sessBaseExtCodeC w hw0 qc₂)) hAns (fun _ _ => le_rfl) (fun g x => Nat.add_le_add_right (hXQ g x) 6) hX, hb⟩
  xStep := let ⟨X, hX, hb⟩ := pkg.xStep; ⟨X, compXB_mono (EC₁ := reSampEC _ (sessBaseExtCodeC w hw0 qc₁))
    (EC₂ := reSampEC _ (sessBaseExtCodeC w hw0 qc₂)) hAns (fun _ _ => le_rfl) (fun g x => Nat.add_le_add_right (hXQ g x) 6) hX, hb⟩
  xFin := let ⟨X, hX, hb⟩ := pkg.xFin; ⟨X, compXB_mono (EC₁ := reSampEC _ (sessBaseExtCodeC w hw0 qc₁))
    (EC₂ := reSampEC _ (sessBaseExtCodeC w hw0 qc₂)) hAns (fun _ _ => le_rfl) (fun g x => Nat.add_le_add_right (hXQ g x) 6) hX, hb⟩
  outMatch k t s hk ht hr hs hq v hv := pkg.outMatch k t s hk ht hr hs hq v (gsupp_mono hAns _ hv)

private theorem dfChalAnsA_opCap_imp_at {capNat : ℕ} [Inhabited Pt] (capTag : SMTagDF → ℕ) :
    ∀ g x y,
      dfChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag capNat g x y →
      dfChalAnsA_at (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (outerPrimCap ℓ) capTag capNat g x y
  | .inl g₁, _, _, hy => by
      dsimp only [dfChalAnsA_opCap, sessAnsPred_opCap, dfChalAnsA_at, outerPrimCap] at hy ⊢
      cases h : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) (.inl g₁) with
      | none => rw [h] at hy; exact le_trans hy (Nat.zero_le _)
      | some o => rw [h] at hy; exact le_trans hy (sessOpAnsCap_le_primCap ℓ o)
  | .inr (.inl _), _, _, hy => by
      dsimp only [dfChalAnsA_opCap, sessAnsPred_opCap, dfChalAnsA_at, outerPrimCap] at hy ⊢
      exact le_trans hy (sessOpAnsCap_le_primCap ℓ .samplePt)
  | .inr (.inr _), _, _, hy => hy

private theorem mkSessQueryCodeOfChal_cap_XQ_mono {cap₁ cap₂ : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hw0 : 0 < w) (hcap : cap₁ ≤ cap₂) (chalQC₁ chalQC₂ : QueryCode I)
    (hchal : ∀ g₀ x, chalQC₁.XQ g₀ x ≤ chalQC₂.XQ g₀ x) :
    ∀ g x,
      (mkSessQueryCodeOfChal_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap₁ chalQC₁).XQ g x ≤
      (mkSessQueryCodeOfChal_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI w hw0 cap₂ chalQC₂).XQ g x := by
  have hp : ∀ {g} S0 hcod x,
      primTagXQCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (g := g) hI w cap₁ S0 hcod x ≤
      primTagXQCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (g := g) hI w cap₂ S0 hcod x := fun S0 hcod x => by
    dsimp only [primTagXQCap]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.add_le_add_left hcap _) _) _) (ndesTD_mono _ w hcap)) _
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) x
  · exact nomatch h
  · exact hp _ _ x
  · exact hp _ _ x
  · exact hp _ _ x
  · exact hp _ _ x
  · cases o <;> exact hp _ _ x
  · dsimp only [mkSessQueryCodeOfChal_cap]; split_ifs; exact hp _ _ x; exact le_rfl
  · rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact hp _ _ x | cases h
  · exact hchal g₀ x

private theorem dfSessQueryCode_opCap_XQ_le_tight {capNat : ℕ} [Inhabited Pt]
    (hw0 : 0 < w) (capTag : SMTagDF → ℕ) :
    ∀ g x,
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag capNat).XQ g x ≤
      (OuterDFSliceInst.dfSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (outerPrimCap ℓ)
        capTag capNat).XQ g x := by
  intro g x
  have hcap : (match sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g with
      | some o => sessOpAnsCap ℓ o | none => 0) ≤ outerPrimCap ℓ := by
    dsimp only [outerPrimCap]
    cases sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g with
    | none => exact Nat.zero_le _ | some o => exact sessOpAnsCap_le_primCap ℓ o
  exact mkSessQueryCodeOfChal_cap_XQ_mono (fig8SmDFWireBij ℓ Pt) hw0 hcap _ _
    (fun g₀ _ => by cases g₀ <;> exact le_rfl) g x

end DFMono
end OpCapAdapter

/-! ## §2. Arithmetic lemmas for concrete `OuterDF` budgets -/

/-- `300006 ≤ outerDFXI ℓ q`. -/
theorem challSimDF_hxDI_outerDFXI (ℓ q : ℕ) : 300006 ≤ outerDFXI ℓ q := by
  dsimp only [outerDFXI]; bound_solve

/-- `330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) ≤ outerDFXS ℓ n q`. -/
theorem challSimDF_hxDS_ruled (ℓ n q : ℕ) :
    330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) ≤ outerDFXS ℓ n q := by
  dsimp only [outerDFXS]; bound_solve

/-- `dfStepTD ℓ w n ≤ outerDFTD ℓ n` for `w ≤ 192`. -/
theorem dfStepTD_le_ruled {ℓ w n : ℕ} (hw192 : w ≤ 192) :
    dfStepTD ℓ w n ≤ outerDFTD ℓ n := by
  dsimp only [dfStepTD, outerDFTD, sessQueryMaxF8]; bound_solve

/-- Unconditional `OuterDFBudgetOK` at the concrete `OuterDF` constants. -/
theorem outerDFBudgetOK_ruled {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let tD := outerDFTD ℓ n; let xDS := outerDFXS ℓ n q
    let Δ := tD + (35 * outerPhaseCostCap q + xDS)
    OuterDFBudgetOK ℓ w n q tD (outerDFTS ℓ n q) (outerDFXI ℓ q) xDS outerDFXF Δ := by
  dsimp only [OuterDFBudgetOK]
  refine ⟨dfStepTD_le_ruled hWin.2, outerDFTS_ge_142 ℓ n q,
    fun hq => dfStepTS_le_outerDFTS hWin.2 hℓ hq, ?_, ?_, le_rfl, ?_⟩
  · have h := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
    have hw64 : 64 ≤ w := hWin.1
    show Hmax (outerHB ℓ n) (outerDFTD ℓ n + (35 * outerPhaseCostCap q + outerDFXS ℓ n q)) q +
      outerDFTS ℓ n q < 2 ^ w
    have hTS : outerDFTS ℓ n q ≤ 200 * n + 8192 * ℓ + 2 ^ 40 * (q + 2) := by
      unfold outerDFTS; split_ifs <;> omega
    refine lt_of_le_of_lt (Nat.add_le_add_left hTS _) ?_
    dsimp only [Hmax, outerHB, outerFB, outerDFTD, outerPhaseCostCap, outerDFXS, sessQueryMaxF8]
    have hw' : 65 * ((q + 3) * (n + 1)) ≤ (w + 1) * ((q + 3) * (n + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hℓQ : ℓ * (q + 2) ≤ 10 ^ 6 * (q + 2) := Nat.mul_le_mul_right _ hℓ.le
    nlinarith [Nat.zero_le (q * q), Nat.zero_le q, Nat.zero_le ℓ, Nat.zero_le (q * ℓ),
      Nat.zero_le (q * n), Nat.zero_le n]
  · dsimp only [outerDFXI, outerDFXS, outerPhaseCostCap]; bound_solve
  · dsimp only [outerDFXF, outerDFXS, outerPhaseCostCap]; bound_solve

/-! ## §3. `DFPkgChallSim` wrappers -/

section Exports

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- Parametric `#53` (`SESS-ODF-3`, `challSimDF`) `DFPkgChallSim`. -/
noncomputable def challSimDF_pkg {xDI xDS xDF : ℕ}
    (hxDI : 300006 ≤ xDI) (hxDS : 330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2) ≤ xDS) :
    DFPkgChallSim (Pt := Pt) ℓ w n hWin C K idA idB Dh encPt encT decT lam qep q xDI xDS xDF :=
  dfSimPkg_mono (dfChalAnsA_opCap_imp_at (fig8DFAnsCap ℓ q n))
    (dfSessQueryCode_opCap_XQ_le_tight (pos_of_ramWordWindow hWin) (fig8DFAnsCap ℓ q n))
    (challSimDF_dfSimPkg hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam
      (outerDFQinOf Pt ℓ w n) (fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩) hxDI hxDS)

/-- Specialized `challSimDF` `DFPkgChallSim` at the concrete `OuterDF` constants. -/
noncomputable def challSimDF_pkg_ruled :
    DFPkgChallSim (Pt := Pt) ℓ w n hWin C K idA idB Dh encPt encT decT lam qep q
      (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF :=
  challSimDF_pkg hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam
    (challSimDF_hxDI_outerDFXI ℓ q) (challSimDF_hxDS_ruled ℓ n q)

end Exports

end Computational.Proofs.WordRAM.Session.ChallSimDFInst
