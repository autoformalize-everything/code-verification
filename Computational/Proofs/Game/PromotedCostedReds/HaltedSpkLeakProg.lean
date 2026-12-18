/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2 -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.E2E.HaltedSpkDefs
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SpkHop2Red
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.E2E.ComposedPrefixHelpers
import Mathlib.Tactic.Ring
public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
import Computational.Proofs.ReductionDsl.Bridge
import ProofLib.Solvers

/-!
# Tracker-Halted Promoted `CostedReduction` for `spkLeakRed`

Constructs `spkLeakRedRInProgHalted`, the `KemFailSessionTrack`-halted `CostedReduction` witness
for `spkLeakRedTrackHalted` over `atomicSessionOps` and `extractPtPrfIface`. Proves `GRedBounded`
cost and size bounds and exact evaluation agreement under `MakesAtMostQueries A q` and `ℓ < 10 ^ 6`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg

open OracleSpec OracleComp
open _root_.ReductionDsl (Expr Comp CostedReduction bits bits_mono reductionSizeBudget
  bind_congr_of_mem_support' atomicSessionOps atomicPrfIface extractPtPrfIface e2eSessionCodec BV256)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.MACScheme (prfSpec)
open CryptoGames.SM (GameState MakesAtMostQueries orE orE_eval boolEq boolEq_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.LibsignalSession (GRedBounded)
open CryptoVerification.E2E (Bytes paramsIdsWithSpqr SpkLeakRedProg spkTier1Budget
  spkTier2Budget spkHopBudget)
open CryptoVerification.E2E.Costed (gRedBounded_of_bounds gRedBounded_select_spkHopBudget_tier1First)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack initKemFailTrack)
open Computational.Proofs.E2E.HaltedSpkDefs (SpkTrackHaltedM liftSpkNoTrackM
  deliverSpkTrackHalted spkOracleImplTrackHalted spkLeakRedTrackHalted)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsEnc)
open Computational.Proofs.Game.PromotedCostedReds.AtomicOpsHonest
  (atomicSessionOps_sizeHonest atomicSamplers_sizeHonest)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftVal)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
  (eval_eq_simulateQ_of_enc isQueryBoundP_of_makesAtMostQueries
   e2eSessionCodec_rdec_liftVal_smRenc dummyBoolSessionRed
   dummyBoolSessionRed_totalQueries dummyBoolSessionRed_size_le)
open Computational.Proofs.Game.PromotedCostedReds.SpkLeakRedRInDefs
  (session_cost_le_spkTier1Budget q_add_eleven_le_spkTier1Budget)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
  (spkHaltedStTy spkInitHaltedC spkInitHaltedC_queries spkInitHaltedC_cost_tier1
   spkInitHaltedC_size_le)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep
  (spkStepHaltedC spkStepHaltedC_queries spkStepHaltedC_cost_tier1
   spkStepHaltedC_size_le spkHaltedEnc SpkHaltedStepInv deliverPostTrack
   spkStepTrackRef spkStepHaltedC_eval_and_inv spkInitHaltedImpl spkInitHaltedC_eval_and_inv)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2
  (spkLeakRedHaltedTier2 spkLeakRedHaltedTier2_gRedBounded spkLeakRedHaltedTier2_eval)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_succ_le size_le_budget_of_log_cost)

/-! ## Tracker-halted reduction and bounds -/

section TopReduction

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey) (lam : Pt)

local notation:max "InitC(" l ")" => spkInitHaltedC (ℓ := l) (Pt := Pt) C K Dh encPt encT decT idA idB lam
local notation:max "StepC(" l ")" => spkStepHaltedC (ℓ := l) (Pt := Pt) C K Dh encPt encT decT lam

@[expose] def spkLeakRedRInProgHaltedReal (ℓ q qep : ℕ) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (extractPtPrfIface ℓ Pt)
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) BV256 .unit .bool .bool where
  σ := spkHaltedStTy ℓ Pt
  init := spkInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
  handle := spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep
  finish :=
    let gs0 := Expr.snd (.fst .v0)
    .ret (orE (boolEq (.fst (.snd gs0)) .v1) (.fst (.snd (.snd gs0))))

local notation "RealRed" => spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam

theorem spkLeakRedRInProgHaltedReal_init_cost (ℓ q qep : ℕ) :
    (RealRed ℓ q qep).init.cost = (InitC(ℓ)).cost := rfl

theorem spkLeakRedRInProgHaltedReal_handle_cost (ℓ q qep : ℕ) :
    (RealRed ℓ q qep).handle.cost = (StepC(ℓ) q qep).cost := rfl

theorem spkLeakRedRInProgHaltedReal_init_size (ℓ q qep : ℕ) :
    (RealRed ℓ q qep).init.size = (InitC(ℓ)).size := rfl

theorem spkLeakRedRInProgHaltedReal_handle_size (ℓ q qep : ℕ) :
    (RealRed ℓ q qep).handle.size = (StepC(ℓ) q qep).size := rfl

@[expose] def spkLeakRedHaltedTier1 (ℓ q qep : ℕ) :
    SpkLeakRedProg Pt ℓ C K Dh encPt encT decT lam :=
  if ℓ < 10 ^ 6 then RealRed ℓ q qep else dummyBoolSessionRed (extractPtPrfIface ℓ Pt) BV256

local notation "T1Red" => spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam

private theorem spkLeakRedHaltedTier1_totalQueries_le (ℓ q qep : ℕ) :
    (T1Red ℓ q qep).totalQueries (fun _ => 1) (fun _ => 0) q ≤ q + 1 := by
  unfold spkLeakRedHaltedTier1; split_ifs with hℓ
  · simp only [spkLeakRedRInProgHaltedReal, CostedReduction.totalQueries,
      spkInitHaltedC_queries, spkStepHaltedC_queries, Comp.queries]; bound_solve
  · rw [dummyBoolSessionRed_totalQueries]; bound_solve

private theorem spkLeakRedHaltedTier1_totalCost_le_tier1 (ℓ q qep : ℕ) {qep' : ℕ} (hqep : qep ≤ qep') :
    (T1Red ℓ q qep).totalCost q ≤ spkTier1Budget q qep' := by
  unfold spkLeakRedHaltedTier1; split_ifs with hℓ
  · have hinit := spkInitHaltedC_cost_tier1 (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
    have hstep := spkStepHaltedC_cost_tier1 (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep
    have hb1 : bits qep ≤ bits qep' := bits_mono hqep
    have hb2 : bits (qep + 1) ≤ bits qep' + 1 := (bits_succ_le qep).trans (by bound_solve)
    have hfin : (RealRed ℓ q qep).finish.cost ≤ 100 := by
      dsimp only [spkLeakRedRInProgHaltedReal, orE, boolEq, Comp.cost, Expr.cost, Expr.v0, Expr.v1]; decide
    have hhandle : max 1 ((StepC(ℓ) q qep).cost + 16) ≤ 5450000 + 680 * q + 64 * bits qep' := by
      generalize (StepC(ℓ) q qep).cost = sc at hstep ⊢; bound_solve
    have hmul : q * max 1 ((StepC(ℓ) q qep).cost + 16) ≤ q * (5450000 + 680 * q + 64 * bits qep') :=
      Nat.mul_le_mul_left q hhandle
    have htot : (RealRed ℓ q qep).totalCost q ≤ 70000 + q * (5450000 + 680 * q + 64 * bits qep') + 100 := by
      dsimp only [CostedReduction.totalCost, extractPtPrfIface, atomicPrfIface, e2eSessionCodec]
      rw [spkLeakRedRInProgHaltedReal_init_cost, spkLeakRedRInProgHaltedReal_handle_cost]
      exact Nat.add_le_add (Nat.add_le_add hinit hmul) hfin
    exact htot.trans (session_cost_le_spkTier1Budget q qep' 70000 100 5450000 680 64
      (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hcost : (dummyBoolSessionRed (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (extractPtPrfIface ℓ Pt) BV256).totalCost q = 6 + q * 24 := by
      simp [dummyBoolSessionRed, CostedReduction.totalCost, extractPtPrfIface, atomicPrfIface,
        e2eSessionCodec, Comp.cost, Expr.cost]; bound_solve
    rw [hcost]
    simpa using session_cost_le_spkTier1Budget q qep' 6 0 24 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem spkLeakRedHaltedTier1_size_le_tier1 (ℓ q qep : ℕ) {qep' : ℕ} (hqep_q : qep ≤ q + 10) :
    (T1Red ℓ q qep).size ≤ reductionSizeBudget + 2 ^ 12 * bits (spkTier1Budget q qep') := by
  unfold spkLeakRedHaltedTier1; split_ifs with hℓ
  · have hinit := spkInitHaltedC_size_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
    have hstep := spkStepHaltedC_size_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep
    have hqB := q_add_eleven_le_spkTier1Budget q qep'
    have hbq : bits q ≤ bits (spkTier1Budget q qep') := bits_mono (by bound_solve)
    have hbq1 : bits (q + 1) ≤ bits (spkTier1Budget q qep') := bits_mono (by bound_solve)
    have hbqep : bits qep ≤ bits (spkTier1Budget q qep') := bits_mono (by bound_solve)
    have hbqep1 : bits (qep + 1) ≤ bits (spkTier1Budget q qep') := bits_mono (by bound_solve)
    have hfin : (RealRed ℓ q qep).finish.size ≤ 100 := by
      dsimp only [spkLeakRedRInProgHaltedReal, orE, boolEq, Comp.size, Expr.size, Expr.v0, Expr.v1]; decide
    have hsz : (RealRed ℓ q qep).size ≤ 1737000 + 160 * bits (spkTier1Budget q qep') := by
      dsimp only [CostedReduction.size]
      rw [spkLeakRedRInProgHaltedReal_init_size, spkLeakRedRInProgHaltedReal_handle_size]; bound_solve
    exact size_le_budget_of_log_cost (by decide) (by decide) hsz
  · exact (dummyBoolSessionRed_size_le (extractPtPrfIface ℓ Pt) BV256).trans (Nat.le_add_right _ _)

private theorem spkLeakRedHaltedTier1_gRedBounded (ℓ q qep : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (T1Red ℓ q qep) (fun _ => 1) (fun _ => 0) q (q + 1) (spkTier1Budget q qep) :=
  gRedBounded_of_bounds _ (fun _ => 1) (fun _ => 0) q (q + 1) (spkTier1Budget q qep)
    (spkLeakRedHaltedTier1_totalCost_le_tier1 C K Dh encPt encT decT idA idB lam ℓ q qep (Nat.le_refl qep))
    (spkLeakRedHaltedTier1_size_le_tier1 C K Dh encPt encT decT idA idB lam ℓ q qep hqep)
    (spkLeakRedHaltedTier1_totalQueries_le C K Dh encPt encT decT idA idB lam ℓ q qep)
    (atomicSessionOps_sizeHonest ℓ Pt C K Dh encPt encT decT lam)
    (atomicSamplers_sizeHonest ℓ Pt) (ReductionDsl.atomicSig_ioCapSound ℓ Pt)
    (ReductionDsl.atomicSessionOps_noTbl ℓ Pt C K Dh encPt encT decT lam)
    (ReductionDsl.extractPtPrfIface_session_ioHonest ℓ Pt C K Dh encPt encT decT lam)

/-- Tracker-halted `CostedReduction` for `spkLeakRedTrackHalted`, branching on `spkTier1Budget` vs
`spkTier2Budget`. -/
@[expose] def spkLeakRedRInProgHalted (ℓ q qep : ℕ) :
    SpkLeakRedProg Pt ℓ C K Dh encPt encT decT lam :=
  if spkTier1Budget q qep ≤ spkTier2Budget q qep ℓ then T1Red ℓ q qep
  else spkLeakRedHaltedTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ q qep

theorem spkLeakRedRInProgHalted_gRedBounded_tight (ℓ q qep : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (spkLeakRedRInProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep)
      (fun _ => 1) (fun _ => 0) q (q + 1) (spkHopBudget q qep ℓ) := by
  unfold spkLeakRedRInProgHalted
  exact gRedBounded_select_spkHopBudget_tier1First (T1Red ℓ q qep)
    (spkLeakRedHaltedTier2 (Pt := Pt) C K Dh encPt encT decT lam idA idB ℓ q qep)
    (fun _ => 1) (fun _ => 0) q (q + 1) qep ℓ
    (spkLeakRedHaltedTier1_gRedBounded C K Dh encPt encT decT idA idB lam ℓ q qep hqep)
    (spkLeakRedHaltedTier2_gRedBounded C K Dh encPt encT decT lam idA idB ℓ q qep hqep)

end TopReduction

/-! ## Evaluation agreement -/

section EvalAgreement

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey) (lam : Pt := 0)

open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakTier2 (
  uncurryStateT simulateQ_uncurryStateT_run simulateQ_spkOracleImplTrackHalted_preserves_b)

local notation "P_of" => paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB

private theorem spkOracleImplTrackHalted_run_inr (qep : ℕ) (s : BitVec 256)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (trk : KemFailSessionTrack C.F Bytes) :
    (((spkOracleImplTrackHalted P_of K ℓ Dh encT decT qep s (.inr sq)).run st).run trk) =
      spkStepTrackRef (ℓ := ℓ) (Pt := Pt) C K Dh encT decT idA idB qep s sq st trk := by
  set P := P_of; rcases trk with ⟨tk, hw⟩
  change (((spkOracleImplTrackHalted P K ℓ Dh encT decT qep s (.inr sq)).run st).run
      ((tk, hw) : KemFailSessionTrack P.C.F Bytes)) = _
  rcases sq with (((_ | _) | ⟨Q, w⟩) | _) | _
  · rfl
  · rfl
  · unfold spkOracleImplTrackHalted deliverSpkTrackHalted liftSpkNoTrackM spkStepTrackRef deliverPostTrack
    simp only [StateT.run_bind, StateT.run_mk, StateT.run_lift, StateT.run_get,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun ⟨res, _⟩ => ?_
    rcases res with _ | (_ | _) <;> try (simp; rfl)
    cases hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) <;> (simp; rfl)
  · simp only [spkOracleImplTrackHalted, liftSpkNoTrackM, spkStepTrackRef,
      StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def]; rfl
  · simp only [spkOracleImplTrackHalted, liftSpkNoTrackM, spkStepTrackRef,
      StateT.run_mk, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def]; rfl

private theorem spkLeakRedHaltedTier1_eval (ℓ q qep : ℕ) (s : BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep).eval
        (fun _ => A) s =
      spkLeakRedTrackHalted (Pt := Pt) (ℓ := ℓ) K P_of Dh encPt encT decT qep s A := by
  unfold spkLeakRedHaltedTier1; simp only [hℓ, ↓reduceIte]
  set P := P_of
  let spkImpl : QueryImpl (unifSpec +
      CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (SpkTrackHaltedM C.F Pt ℓ) := spkOracleImplTrackHalted P K ℓ Dh encT decT qep s
  let so := fun qy => uncurryStateT (spkImpl qy)
  let enc := spkHaltedEnc (ℓ := ℓ) (Pt := Pt) (F := C.F) s
  let Inv : ℕ → GameState (GhostState Bytes) (Plain ℓ) Bytes × KemFailSessionTrack C.F Bytes → Prop :=
    fun m gst => m ≤ q ∧ SpkHaltedStepInv (ℓ := ℓ) C K (q - m) gst
  have hinitBoth := spkInitHaltedC_eval_and_inv (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam s
  have hsim := eval_eq_simulateQ_of_enc
    (spkLeakRedRInProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep)
    enc Inv (spkInitHaltedImpl (ℓ := ℓ) (Pt := Pt) C K Dh idA idB) so
    (fun s₁ b' => pure (s₁.1.b == b' || s₁.1.win)) q s hinitBoth.1
    (fun r hr => ⟨Nat.le_refl q, by rw [Nat.sub_self]; exact hinitBoth.2 r hr⟩)
    (fun n ⟨gs, trk⟩ => by
      change (fun z : (Fin (n + 1) × GameState (GhostState Bytes) (Plain ℓ) Bytes) ×
          KemFailSessionTrack C.F Bytes => (z.1.1, (z.1.2, z.2))) <$>
        (((liftM (OracleSpec.query (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl n)) :
          OracleComp (unifSpec + prfSpec Pt (BitVec 256)) (Fin (n + 1))) >>=
            fun a => pure (a, trk)) >>= fun p => pure ((p.1, gs), p.2)) = _
      simp only [StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; rfl)
    (fun m sq ⟨gs, trk⟩ hs => by
      have hstep := spkStepHaltedC_eval_and_inv (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT idA idB lam
        q (q - (m + 1)) qep s gs trk sq (hs.2.mono (by bound_solve)) hs.2
      have hinr : (so (.inr sq)).run (gs, trk) = (fun z => (z.1.1, (z.1.2, z.2))) <$>
          spkStepTrackRef (ℓ := ℓ) (Pt := Pt) C K Dh encT decT idA idB qep s sq gs trk := by
        change (fun z => (z.1.1, (z.1.2, z.2))) <$>
          ((spkOracleImplTrackHalted P_of K ℓ Dh encT decT qep s (.inr sq)).run gs).run trk = _
        rw [spkOracleImplTrackHalted_run_inr C K Dh encT decT idA idB qep s sq gs trk]; rfl
      refine ⟨?_, fun r hr => ?_⟩
      · change ((spkStepHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam q qep).eval
              (.cons (enc (gs, trk)) (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)) >>=
            fun p => pure ((e2eSessionCodec ℓ Pt).rdec sq p.1, p.2)) = Prod.map id enc <$> (so (.inr sq)).run (gs, trk)
        rw [hstep.1, hinr]
        simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Prod.map, id_eq]
        exact bind_congr fun z => congrArg pure (Prod.ext (e2eSessionCodec_rdec_liftVal_smRenc Pt sq z.1.1) rfl)
      · rw [hinr, support_map, Set.mem_image] at hr
        rcases hr with ⟨z, hz, rfl⟩
        exact ⟨by bound_solve, (show q - (m + 1) + 1 = q - m by bound_solve) ▸ hstep.2 z hz⟩)
    (fun _ _ _ => by
      dsimp only [spkLeakRedRInProgHaltedReal, Comp.eval]
      simp [orE_eval, boolEq_eval, e2eGsEnc, liftVal, Expr.eval, Expr.v0, Expr.v1, enc, spkHaltedEnc])
    (fun {m n} _ hmn hn => ⟨by bound_solve, hn.2.mono (by bound_solve)⟩)
    (fun _ => A) (fun _ => isQueryBoundP_of_makesAtMostQueries hA)
  rw [hsim]; unfold spkLeakRedTrackHalted spkInitHaltedImpl
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun b => bind_congr fun ck0 => bind_congr fun rest => bind_congr fun stA => ?_
  let initSt : GameState (GhostState Bytes) (Plain ℓ) Bytes :=
    { st := fun Q => match Q with | .A => stA | .B => P.initB ⟨0, ck0, s, rest.1, rest.2⟩, b := b }
  let tr₀ : KemFailSessionTrack C.F Bytes := (initKemFailTrack C.F rest.2, [])
  change ((simulateQ (fun qy => uncurryStateT (spkImpl qy)) A).run (initSt, tr₀) >>=
      fun z => pure (z.2.1.b == z.1 || z.2.1.win)) = _
  rw [simulateQ_uncurryStateT_run spkImpl A initSt tr₀]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine bind_congr_of_mem_support' (((simulateQ spkImpl A).run initSt).run tr₀) fun ⟨⟨b', finalSt⟩, finalTr⟩ hr => ?_
  rw [simulateQ_spkOracleImplTrackHalted_preserves_b C K Dh encT decT idA idB qep s A initSt tr₀
    ((b', finalSt), finalTr) hr]

/-- Exact `.eval` agreement of `spkLeakRedRInProgHalted` with `spkLeakRedTrackHalted`. -/
theorem spkLeakRedRInProgHalted_eval (ℓ q qep : ℕ) (s : BitVec 256)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (spkLeakRedRInProgHalted (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q qep).eval
        (fun _ => A) s =
      spkLeakRedTrackHalted (Pt := Pt) (ℓ := ℓ) K P_of Dh encPt encT decT qep s A := by
  unfold spkLeakRedRInProgHalted; split_ifs
  · exact spkLeakRedHaltedTier1_eval C K Dh encPt encT decT idA idB lam ℓ q qep s A hA hℓ
  · exact spkLeakRedHaltedTier2_eval C K Dh encPt encT decT lam idA idB ℓ q qep s A hA hℓ

end EvalAgreement

end Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
