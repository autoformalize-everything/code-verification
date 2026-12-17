/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynHop2PrgRedKTier1 and dynHop2PrfRedKTier1 appear in exported size/cost/query theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import wOpSampNonPtEq appears in exported query-bound theorems
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import spkHopBudgetN and spkSwapHybridCount appear in exported theorems
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynSessionBounded
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.SpkHop2WOpBound
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Mathlib.Tactic.Linarith

/-!
# Dynamic `#28` & `#29` (`dynHop2PrgRedKTier1`, `dynHop2PrfRedKTier1`) Size, Cost & Query Bounds (`Session/SpkHop2PrfDynInst`)

**Not trusted.** Proves syntactic size preservation across `dynPatchInitOnlyRed`, tight
`size` / phase-`cost` bounds, game-query bounds, and `wOpSampNonPtEq` primitive-query bounds
for `dynHop2PrgRedKTier1` (`#28`) and `dynHop2PrfRedKTier1` (`#29`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes spkHopBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.RAM (PtPrfG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig Ty Var atomicSessionOps
  atomicSig bits coinOnlyIface extractPtPrfBaseIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  size_hop2StepTrackC spkHop2PrfProgHaltedReal spkHop2PrfProgHaltedTier1
  spkHop2PrgProgHaltedReal spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (cost_hop2InitBodyTrackC
  cost_hop2InitPrfTrackC hop2InitBodyTrackC hop2InitPrfTrackC hop2StepTrackC hstBase
  queries_hop2InitPrfTrackC queries_hop2StepTrackC size_hop2InitBodyTrackC_le
  size_hop2InitPrfTrackC_le)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed_totalQueries)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (auxBad prfOracleMode prgCoinMode
  stAux)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrfRedK_of_lt
  mkSpkCostedRedsHalted_hop2PrgRedK_of_lt qepClamp)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdKey dynExtOps dynIdKeyE
  elimDynComp elimDynExpr liftStaticC liftStaticE noLIdsC noLIdsE pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1
  dynHop2PrfRedKTier1_totalCost_le dynHop2PrgRedKTier1 dynHop2PrgRedKTier1_totalCost_le
  dynPatchInitOnlyRed elimDynInitOnlyRed liftRed_dynHop2PrfRedKTier1_totalQueries_eq
  liftRed_dynHop2PrgRedKTier1_totalQueries_eq mkInitOnlyDynRed noLIdsC_patchIdsInComp
  patchIdPairBound patchIdPairExpr patchIdsInComp patchIdsInExpr)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynPatchInitOnlyRed_totalQueries_eq)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb liftSessBaseRed
  liftSessBaseRed_totalQueries liftSessCoinBaseRed liftSessCoinBaseRed_totalQueries ptStbl ptStblC
  sessTblC withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (wOpSampNonPtEq)
open Computational.Proofs.WordRAM.Session.SpkHop2WOpBound (
  v1SpkHaltedTier1_hop2PrfRedK_wOpSampNonPtEq_le v1SpkHaltedTier1_hop2PrgRedK_wOpSampNonPtEq_le)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (session_q_and_bits_bounds
  v1SpkHaltedTier1_hop2PrfRedK_size_and_costs v1SpkHaltedTier1_hop2PrgRedK_size_and_costs)

namespace Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst

section DynSizeCostAndQueryBounds

private theorem expr_size_pos {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : 1 ≤ e.size := by
  induction e with
  | nat n => dsimp only [Expr.size, bits]; omega
  | _ => simp only [Expr.size]; omega

private theorem liftStaticE_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      (liftStaticE e).size = e.size := fun e => by
  induction e <;> simp [liftStaticE, Expr.size, *]

private theorem liftStaticC_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      (liftStaticC c).size = c.size := fun c => by
  induction c <;> simp [liftStaticC, Comp.size, liftStaticE_size, *]

private theorem patchIdPairBound_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t u v : Ty (atomicSig ℓ Pt)}
    (k₁ : Expr O Γ t) (k₂ : Expr O Γ u) (restE : Expr O Γ v) {e'}
    (h : patchIdPairBound k₁ k₂ restE = some e') :
    e'.size ≤ 18 * (Expr.pair (.pair k₁ k₂) restE).size := by
  cases t with
  | base b₁ =>
    cases b₁ with
    | idKey =>
      cases u with
      | base b₂ =>
        cases b₂ with
        | idKey =>
          cases h; have := expr_size_pos k₁; have := expr_size_pos k₂
          simp only [dynIdKeyE, Expr.size, liftStaticE_size, dynExtOps]; omega
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

private theorem patchIdsInExpr_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      (patchIdsInExpr e).size ≤ 18 * e.size := fun e => by
  induction e with
  | pair _ _ iha ihb | fst _ iha => simp only [patchIdsInExpr, Expr.size]; omega
  | letE a b iha ihb =>
    dsimp only [patchIdsInExpr]
    cases hp : patchIdPairExpr a with
    | none => simp only [Expr.size]; omega
    | some a' =>
      have hs : a'.size ≤ 18 * a.size := by
        cases a with
        | pair p restE =>
          cases p with
          | pair k₁ k₂ => exact patchIdPairBound_size k₁ k₂ restE hp
          | _ => cases hp
        | _ => cases hp
      simp only [Expr.size, liftStaticE_size]; omega
  | _ => simp only [patchIdsInExpr, liftStaticE_size]; omega

private theorem patchIdsInComp_size {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      (patchIdsInComp c).size ≤ 18 * c.size := fun c => by
  induction c with
  | ret e => have := patchIdsInExpr_size e; simp only [patchIdsInComp, Comp.size]; omega
  | bind _ _ ihc ihk => simp only [patchIdsInComp, Comp.size]; omega
  | _ => simp only [patchIdsInComp, liftStaticC_size]; omega

private theorem elimDynExpr_size_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (h : noLIdsE e = true) :
    (elimDynExpr L e).size ≤ e.size := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp [elimDynExpr, Expr.size]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      simp only [noLIdsE] at h; have := ih h; simp only [elimDynExpr, Expr.size]; omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      have := iha h.1; have := ihb h.2; simp only [elimDynExpr, Expr.size]; omega
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      have := iha h.1.1; have := ihb h.1.2; have := ihc h.2; simp only [elimDynExpr, Expr.size]; omega
  | op o _ ih =>
      rcases o with o | (b | _)
      · simp only [noLIdsE] at h; have := ih h; simp only [elimDynExpr, Expr.size]; omega
      · simp only [noLIdsE] at h; have := ih h
        cases b <;> simp only [elimDynExpr, ↓reduceIte, Bool.false_eq_true, Expr.size, dynExtOps] <;> omega
      · simp only [noLIdsE] at h; exact nomatch h

private theorem elimDynComp_size_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (L : PureOpLift ℓ Pt O) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (h : noLIdsC c = true) :
    (elimDynComp L c).size ≤ c.size := by
  induction c with
  | ret e | sample _ e | query _ e =>
      have := elimDynExpr_size_le_of_noLIds L e h; simp only [elimDynComp, Comp.size]; omega
  | bind _ _ ihc ihk =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := ihc h.1; have := ihk h.2; simp only [elimDynComp, Comp.size]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L b h.1.1
      have := ihc h.1.2; have := ihd h.2; simp only [elimDynComp, Comp.size]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L e h.1; have := ih h.2
      simp only [elimDynComp, Comp.size]; omega
  | consumeFirstM _ l _ mk ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L l h.1.1; have := ih h.1.2
      have := elimDynExpr_size_le_of_noLIds L mk h.2; simp only [elimDynComp, Comp.size]; omega
  | foldM _ l z _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      have := elimDynExpr_size_le_of_noLIds L l h.1.1
      have := elimDynExpr_size_le_of_noLIds L z h.1.2; have := ih h.2
      simp only [elimDynComp, Comp.size]; omega

private theorem comp_renameM_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty S} (c : Comp O I Γ t), (c.renameM ξ).size = c.size := fun {Γ Δ} ξ {t} c => by
  induction c generalizing Δ <;> simp [Comp.renameM, Comp.size, *]

/-- Syntactic `size` and phase `cost` preservation across `dynPatchInitOnlyRed`. -/
theorem dynPatchInitOnlyRed_size_le {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction O I G Cd rIn aIn aOut out) :
    (dynPatchInitOnlyRed L R₀).size ≤ R₀.size + 18 * R₀.init.size + 16 ∧
    (dynPatchInitOnlyRed L R₀).handle.cost = R₀.handle.cost ∧
    (dynPatchInitOnlyRed L R₀).finish.cost = R₀.finish.cost := by
  have hPsz := patchIdsInComp_size R₀.init
  have hEsz := elimDynComp_size_le_of_noLIds L (patchIdsInComp R₀.init) (noLIdsC_patchIdsInComp R₀.init)
  refine ⟨?_, rfl, rfl⟩
  simp only [dynPatchInitOnlyRed, elimDynInitOnlyRed, mkInitOnlyDynRed, CostedReduction.size,
    Comp.size, Expr.size, Expr.v0, Expr.v1, comp_renameM_size]; omega

private theorem dynHop2_size_and_costs_core {ℓ w n qep q k : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hk : k < spkSwapHybridCount)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I G Cd rIn aIn aOut out)
    (hTot : (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).totalCost q ≤
      R₀.totalCost q + 9)
    (hInitSz : R₀.init.size ≤ 6100)
    (hStepSz : R₀.handle.size ≤
      7540000 + 450 * bits q + 2 * bits (q + 1) + 36 * bits (qepClamp qep q) +
        45 * bits (qepClamp qep q + 1) + 6 * bits k)
    (hFinSz : R₀.finish.size ≤ 20)
    (hInitC : R₀.init.cost ≤ 2110100)
    (hStatHdl : R₀.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hStatFin : R₀.finish.cost ≤ 2 ^ 22) :
    let R := dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hbk : bits k ≤ 4 := (bits_mono (by omega : k ≤ 15)).trans (by decide : bits 15 ≤ 4)
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  obtain ⟨hSz, hcS, hcF⟩ := dynPatchInitOnlyRed_size_le
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
  have hcI : (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).init.cost ≤
      R₀.init.cost + 9 := by
    dsimp only [CostedReduction.totalCost, dynPatchInitOnlyRed, elimDynInitOnlyRed,
      mkInitOnlyDynRed] at hTot ⊢; omega
  have hR₀ : R₀.size = R₀.init.size + R₀.handle.size + R₀.finish.size := rfl
  have h25 : 7650000 + 18 * 6100 + 16 ≤ 2 ^ 25 := by decide
  have h29 : 2110100 + 9 ≤ 2 ^ 29 := by decide
  exact ⟨by omega, by nlinarith, hcS ▸ hStatHdl, hcF ▸ hStatFin⟩

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

theorem dynHop2PrgRedKTier1_size_and_costs {w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {k : ℕ} (hk : k < spkSwapHybridCount) :
    let R := dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hEq : spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) k =
    spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) k := by
    unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hk16, and_self, ↓reduceIte]
  obtain ⟨_, _, hHdl, hFin⟩ := v1SpkHaltedTier1_hop2PrgRedK_size_and_costs (Pt := Pt)
    hWin hW hℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam hk
  dsimp only [v1SpkHaltedTier1] at hHdl hFin
  rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk, hEq] at hHdl hFin
  have hTot := dynHop2PrgRedKTier1_totalCost_le (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k
  dsimp only [dynHop2PrgRedKTier1] at hTot ⊢; rw [hEq] at hTot ⊢
  let R₀ := spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q) k
  have hI : R₀.init = prgCoinMode.embedCoin (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT defaultIdKey defaultIdKey lam k) := rfl
  have hS : R₀.handle = hop2StepTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) k := rfl
  exact dynHop2_size_and_costs_core hWin hW hk R₀ hTot
    (by rw [hI]; exact (size_hop2InitBodyTrackC_le C K Dh encPt encT decT defaultIdKey defaultIdKey lam k).trans (by decide))
    (by rw [hS]; exact size_hop2StepTrackC C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) k)
    (by change (Comp.ret _).size ≤ 20
        dsimp only [auxBad, stAux, hstBase, Comp.size, Expr.size, Expr.v0]; decide)
    (by rw [hI]; exact (cost_hop2InitBodyTrackC C K Dh encPt encT decT defaultIdKey defaultIdKey lam k).trans (by decide))
    hHdl hFin

theorem dynHop2PrfRedKTier1_size_and_costs {w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {k : ℕ} (hk : k < spkSwapHybridCount) :
    let R := dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k
    R.size ≤ 2 ^ 25 ∧ R.init.cost ≤ 2 ^ 29 * (q + 1) ∧
      R.handle.cost ≤ 2 ^ 29 * (q + 1) ∧ R.finish.cost ≤ 2 ^ 22 := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hEq : spkHop2PrfProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) k =
    spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
      lam ℓ q (qepClamp qep q) k := by
    unfold spkHop2PrfProgHaltedTier1; simp only [hℓ, hk16, and_self, ↓reduceIte]
  obtain ⟨_, _, hHdl, hFin⟩ := v1SpkHaltedTier1_hop2PrfRedK_size_and_costs (Pt := Pt)
    hWin hW hℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam hk
  dsimp only [v1SpkHaltedTier1] at hHdl hFin
  rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk, hEq] at hHdl hFin
  have hTot := dynHop2PrfRedKTier1_totalCost_le (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k
  dsimp only [dynHop2PrfRedKTier1] at hTot ⊢; rw [hEq] at hTot ⊢
  let R₀ := spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q) k
  have hI : R₀.init = hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT defaultIdKey defaultIdKey lam k := rfl
  have hS : R₀.handle = hop2StepTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) k := rfl
  exact dynHop2_size_and_costs_core hWin hW hk R₀ hTot
    (by rw [hI]; exact size_hop2InitPrfTrackC_le C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)
    (by rw [hS]; exact size_hop2StepTrackC C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) k)
    (by change (Comp.ret _).size ≤ 20
        dsimp only [auxBad, stAux, hstBase, Comp.size, Expr.size, Expr.v0]; decide)
    (by rw [hI]; exact cost_hop2InitPrfTrackC C K Dh encPt encT decT defaultIdKey defaultIdKey lam k)
    hHdl hFin

theorem dynHop2PrfRedKTier1_totalQueries_le
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (_hk : k < spkSwapHybridCount) :
    (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k).totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q := by
  dsimp only [dynHop2PrfRedKTier1]; rw [dynPatchInitOnlyRed_totalQueries_eq]
  unfold spkHop2PrfProgHaltedTier1
  split_ifs
  · dsimp only [spkHop2PrfProgHaltedReal, CostedReduction.totalQueries]
    have hi := queries_hop2InitPrfTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT defaultIdKey defaultIdKey lam k
    have hs1 : (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
        prfOracleMode q (qepClamp qep q) k).queries (fun _ => 1) (fun _ => 0) ≤ 1 :=
      queries_hop2StepTrackC (ℓ := ℓ) (Pt := Pt)
        C K Dh encPt encT decT lam prfOracleMode q (qepClamp qep q) k
    change (hop2InitPrfTrackC _ _ _ _ _ _ _ _ _ _).queries (fun _ => 1) (fun _ => 0) +
      q * (hop2StepTrackC _ _ _ _ _ _ _ _ _ _ _).queries (fun _ => 1) (fun _ => 0) + 0 ≤ q
    rw [hi]
    generalize (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam
      prfOracleMode q (qepClamp qep q) k).queries (fun _ => 1) (fun _ => 0) = qs at hs1 ⊢
    nlinarith
  · rw [dummyBoolSessionRed_totalQueries]; exact Nat.zero_le q

theorem dynHop2PrgRedKTier1_wOpSampNonPtEq_le
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
      (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k)).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ := by
  rw [liftSessCoinBaseRed_totalQueries]
  have heq := liftRed_dynHop2PrgRedKTier1_totalQueries_eq (Pt := Pt) ℓ C K Dh encPt encT decT lam
    qep q k (TEmbed.inr _ _) (coinEmb (sessPrimSpec ℓ Pt)) (ptStblC ℓ Pt)
    (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)) (fun _ => 0) q
  have hstat := v1SpkHaltedTier1_hop2PrgRedK_wOpSampNonPtEq_le (ℓ := ℓ) (Pt := Pt)
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hk
  rw [liftSessCoinBaseRed_totalQueries] at hstat; dsimp only [v1SpkHaltedTier1] at hstat
  rw [mkSpkCostedRedsHalted_hop2PrgRedK_of_lt _ _ _ _ hk] at hstat
  exact heq.le.trans hstat

theorem dynHop2PrfRedKTier1_wOpSampNonPtEq_le
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) {k : ℕ} (hk : k < spkSwapHybridCount) :
    (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
      (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k)).totalQueries
      (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ spkHopBudgetN q qep ℓ := by
  rw [liftSessBaseRed_totalQueries]
  have heq := liftRed_dynHop2PrfRedKTier1_totalQueries_eq (Pt := Pt) ℓ C K Dh encPt encT decT lam
    qep q k (TEmbed.primL (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
    (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
      (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))) (fun _ => 0) q
  have hstat := v1SpkHaltedTier1_hop2PrfRedK_wOpSampNonPtEq_le (ℓ := ℓ) (Pt := Pt)
    C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q hk
  rw [liftSessBaseRed_totalQueries] at hstat; dsimp only [v1SpkHaltedTier1] at hstat
  rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hk] at hstat
  exact heq.le.trans hstat

end DynSizeCostAndQueryBounds

end Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst
