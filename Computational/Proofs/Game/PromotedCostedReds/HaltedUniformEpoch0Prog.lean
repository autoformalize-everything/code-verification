/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Tracker-Halted Promoted `CostedReduction` for `uniformStart`

Constructs `uniformStartRedHalted`, the `KemFailSessionTrack`-halted `CostedReduction` witness
for `uniformStartDistinguisherTrackHalted` over `atomicSessionOps` and `coinOnlyIface`. Proves
`GRedBounded` bounds and exact evaluation agreement with `KemFailTrackBridge.runRTrackHalted`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Expr Comp CostedReduction bits
  bind_congr_of_mem_support' atomicSessionOps coinOnlyIface e2eSessionCodec BV256)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.Ratchet (RootKey)
open CryptoGames.Ratchet.LibsignalInst (libsignalSessionSchemeFromEpoch0Keys ratchetKeyAdmissible
  configR1OnCurve)
open CryptoGames.SM (GameState Adversary initState spec MakesAtMostQueries
  orE boolEq letE_eval orE_eval boolEq_eval)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy e2eGsEnc e2eGsB e2eGsWin)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  liftVal liftExpr liftExpr_cost liftExpr_eval pullEnv renExpr renExpr_cost renExpr_eval)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (liftExpr_size_le renExpr_size
  session_cost_le_ratchetCostBudget dummyBoolSessionRed dummyBoolSessionRed_size)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init (KemFailSessionTrack
  initKemFailSessionTrack libsignalSessionPqrOf oracleImplRSessionTrackHalted
  runRSessionTrackHalted uniformStartDistinguisherTrackHalted
  kemSessionTrackT sessionHaltedStTy kemSessionTrackEnc sessionHaltedEnc
  initEpoch0GsTrackC initEpoch0GsTrackC_queries_zero initEpoch0GsTrackC_cost
  initEpoch0GsTrackC_size_le initEpoch0GsTrackC_eval
  oracleImplRSessionTrackHalted_preserves_b)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step (r1OracleStepTrackC
  r1OracleStepTrackC_queries_zero r1OracleStepTrackC_cost r1OracleStepTrackC_size_le
  r1OracleStepTrackC_eval)

export Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
  (uniformStartDistinguisherTrackHalted kemSessionTrackT sessionHaltedStTy
   kemSessionTrackEnc sessionHaltedEnc)

/-! ## Helpers -/

section Helpers

@[expose] def finRen {S : Sig} {s t u v : Ty S} : Var [s, u] v → Var [s, t, u] v
  | .zero => .zero
  | .succ .zero => .succ (.succ .zero)

variable (C : Crypto) (K : MlKem) {Pt : Type} [DecidableEq Pt] [Zero Pt]
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (ℓ : ℕ)

local notation "liftE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

@[expose] def uniformStartHaltedFinishE :
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [sessionHaltedStTy ℓ Pt, .bool] .bool :=
  .letE (.fst .v0)
    (renExpr finRen
      (liftE (orE (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) (Γ := [e2eGsTy ℓ, .bool])
        (boolEq (e2eGsB .v0) .v1) (e2eGsWin .v0))))

theorem cost_uniformStartHaltedFinishE_le :
    (uniformStartHaltedFinishE C K Dh encPt encT decT lam ℓ).cost ≤ 500 := by
  rdsl_ub [uniformStartHaltedFinishE, orE, boolEq, e2eGsB, e2eGsWin]
    using [renExpr_cost, liftExpr_cost]

theorem size_uniformStartHaltedFinishE_le :
    (uniformStartHaltedFinishE C K Dh encPt encT decT lam ℓ).size ≤ 500 := by
  rdsl_ub [uniformStartHaltedFinishE, orE, boolEq, e2eGsB, e2eGsWin]
    using [renExpr_size, liftExpr_size_le]

private theorem eval_uniformStartHaltedFinishE
    (s : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (ts : KemFailSessionTrack C.F Bytes) (b' : Bool) :
    (uniformStartHaltedFinishE C K Dh encPt encT decT lam ℓ).eval
      (.cons (sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (s, ts)) (.cons b' .nil)) =
      (s.b == b' || s.win) := by
  unfold uniformStartHaltedFinishE; rw [letE_eval, renExpr_eval]
  have hpull :
      pullEnv (finRen (u := .bool))
        (.cons ((Expr.fst (Expr.v0 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))).eval
          (.cons (sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (s, ts)) (ReductionDsl.Env.cons (t := .bool) b' .nil)))
          (.cons (sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (s, ts)) (.cons b' .nil))) =
      .cons (liftVal (Pt := Pt) (e2eGsEnc s)) (.cons b' .nil) := rfl
  rw [hpull]
  have hev := liftExpr_eval (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam)
    (orE (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT) (Γ := [e2eGsTy ℓ, .bool])
      (boolEq (e2eGsB .v0) .v1) (e2eGsWin .v0)) (.cons (e2eGsEnc s) (.cons b' .nil))
  change (liftExpr (orE (O' := e2eOps ℓ zeroPqxdhPrims C K decT encT)
      (Γ := [e2eGsTy ℓ, .bool]) (boolEq (e2eGsB .v0) .v1) (e2eGsWin .v0))).eval
      (.cons (liftVal (Pt := Pt) (e2eGsEnc s)) (.cons b' .nil)) = _ at hev
  rw [hev]
  simp [orE_eval, boolEq_eval, e2eGsB, e2eGsWin, e2eGsEnc, Expr.eval, Expr.v0, Expr.v1, liftVal]

end Helpers

/-! ## Tracker-halted reduction and bounds -/

section Reduction

variable (C : Crypto) (K : MlKem) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idA idB : IdentityKey) (lam : Pt) (ℓ q qep : ℕ)

@[expose] def uniformStartRedHaltedReal :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt)
      (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .bool where
  σ := sessionHaltedStTy ℓ Pt
  init := initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB
  handle := r1OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) qep
  finish := .ret (uniformStartHaltedFinishE C K Dh encPt encT decT lam ℓ)

/-- Tracker-halted `CostedReduction` witness for `uniformStartDistinguisherTrackHalted`. -/
@[expose] def uniformStartRedHalted :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt)
      (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .bool :=
  if ℓ < 10 ^ 6 then
    uniformStartRedHaltedReal C K Dh encPt encT decT idA idB lam ℓ q qep
  else
    dummyBoolSessionRed (coinOnlyIface ℓ Pt) (.prod BV256 BV256)

theorem uniformStartRedHalted_gRedBounded_succ (hqep : qep ≤ q + 10) :
    GRedBounded (uniformStartRedHalted C K Dh encPt encT decT idA idB lam ℓ q qep)
      Empty.elim (fun _ => 0) q 0 (ratchetCostBudget q (qep + 1)) := by
  have hb3 : bits (2 + 1) = 2 := by decide
  refine HaltedEpoch0Prog.haltedSessionRed_gRedBounded_succ_core C K Dh encPt encT decT lam ℓ q qep
    (uniformStartRedHaltedReal C K Dh encPt encT decT idA idB lam ℓ q qep) hqep
    (by simp [uniformStartRedHaltedReal, CostedReduction.totalQueries,
      initEpoch0GsTrackC_queries_zero, r1OracleStepTrackC_queries_zero, Comp.queries])
    (fun hℓ => ?_) ?_
  · have hinit := initEpoch0GsTrackC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB
    have hstep := r1OracleStepTrackC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) qep
    have hfin := cost_uniformStartHaltedFinishE_le C K Dh encPt encT decT lam ℓ
    have hbq := bits_mono (show qep ≤ qep + 1 by omega)
    dsimp only [uniformStartRedHaltedReal, CostedReduction.totalCost, coinOnlyIface,
      e2eSessionCodec, Comp.cost]
    generalize (initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB).cost = cInit at hinit ⊢
    generalize (r1OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) qep).cost = cStep at hstep ⊢
    generalize (uniformStartHaltedFinishE C K Dh encPt encT decT lam ℓ).cost = cFin at hfin ⊢
    have hmul := Nat.mul_le_mul_left q
      (show max 1 (cStep + 16) ≤ 175100000 + 15000 * q + 64 * bits (qep + 1) by omega)
    exact (show cInit + q * max 1 (cStep + 16) + (cFin + 1) ≤
        3100000 + q * (175100000 + 15000 * q + 64 * bits (qep + 1)) + 1000 by omega).trans
      (session_cost_le_ratchetCostBudget q (qep + 1) 3100000 1000 175100000 15000 64
        (by omega) (by omega) (by omega) (by omega) (by omega))
  · split_ifs with hℓ
    · have := initEpoch0GsTrackC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB
      have := r1OracleStepTrackC_size_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) q (2 + 1) qep
      have := size_uniformStartHaltedFinishE_le C K Dh encPt encT decT lam ℓ
      have := SessionProgCommon.bits_succ_le qep
      dsimp only [uniformStartRedHaltedReal, CostedReduction.size, Comp.size]; omega
    · rw [dummyBoolSessionRed_size]; omega

/-! ## Evaluation agreement -/

private theorem uniformStartRedHalted_eval
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (rc : RootKey × BitVec 256) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (uniformStartRedHalted C K Dh encPt encT decT idA idB lam ℓ q qep).eval (fun _ => A) rc =
      uniformStartDistinguisherTrackHalted (paramsV1 C K idA idB) K ℓ
        (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)) qep A rc := by
  unfold uniformStartRedHalted; simp only [hℓ, ↓reduceIte]
  rw [HaltedEpoch0Prog.haltedSessionRed_eval_core C K Dh encPt encT decT idA idB lam ℓ q qep
    (uniformStartRedHaltedReal C K Dh encPt encT decT idA idB lam ℓ q qep) rfl
    (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT))
    (fun s b' => s.b == b' || s.win) A rc hA
    (initEpoch0GsTrackC_eval idA idB rc)
    (fun st ts sq hR hT hH => by
      change (r1OracleStepTrackC q (2 + 1) qep).eval
        (.cons (sessionHaltedEnc (ℓ := ℓ) (Pt := Pt) (st, (ts.1, ts.2)))
          (.cons ((e2eSessionCodec ℓ Pt).qenc sq) .nil)) = _
      rw [r1OracleStepTrackC_eval q (2 + 1) qep idA idB 0 st ts.1 ts.2 sq hR hT hH]
      simp only [map_eq_bind_pure_comp, Function.comp_def]; rfl)
    (fun s b' _ => congrArg pure
      (eval_uniformStartHaltedFinishE C K Dh encPt encT decT lam ℓ s.1 s.2 b'))]
  unfold uniformStartDistinguisherTrackHalted runRSessionTrackHalted
  set cfg := configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)
  set sm := libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2
  simp only [bind_assoc]; refine bind_congr fun b => bind_congr fun k => ?_
  let MRef := StateT (GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (StateT (KemFailSessionTrack C.F Bytes) ProbComp)
  have hb_pres : ∀ {α : Type}
      {oa : OracleComp (unifSpec + spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) α}
      (s : GameState (GhostState Bytes) (Plain ℓ) Bytes) (ts : KemFailSessionTrack C.F Bytes)
      (r : (α × GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack C.F Bytes),
      r ∈ support (((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget MRef +
        oracleImplRSessionTrackHalted C.F K sm 3 qep cfg) oa).run s).run ts) → r.1.2.b = s.b := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ h0; simp at h0; subst h0; rfl
    | query_bind qy _ ih =>
      intro s ts r h0
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        LawfulFunctor.id_map, StateT.run_bind, mem_support_bind_iff] at h0
      obtain ⟨⟨⟨u, s'⟩, ts'⟩, hst, h0⟩ := h0; refine (ih u s' ts' r h0).trans ?_
      rcases qy with n | sq
      · change ((u, s'), ts') ∈ support
            (((StateT.lift (StateT.lift (QueryImpl.ofLift unifSpec ProbComp n))).run s).run ts) at hst
        simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hst
        obtain ⟨_, -, heq⟩ := hst; cases heq; rfl
      · exact oracleImplRSessionTrackHalted_preserves_b C.F K sm 3 qep cfg sq s ts hst
  exact bind_congr_of_mem_support' _ fun ⟨⟨b', s₁⟩, ts₁⟩ hr => by
    dsimp only; rw [hb_pres _ _ ((b', s₁), ts₁) hr]; rfl

theorem uniformStartRedHalted_eval_bridge
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (rc : RootKey × BitVec 256) (hA : MakesAtMostQueries A q) (hℓ : ℓ < 10 ^ 6) :
    (uniformStartRedHalted C K Dh encPt encT decT idA idB lam ℓ q qep).eval (fun _ => A) rc =
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let ((b', s), _) ←
          Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.runRTrackHalted
            Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.libsignalSessionPqrOf
            C.F K (libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2) 3 qep
            (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)) b A
        return (b == b' || s.win)) :=
  (uniformStartRedHalted_eval C K Dh encPt encT decT idA idB lam ℓ q qep A rc hA hℓ).trans
    (HaltedEpoch0Prog.runRSessionTrackHalted_eq_bridge C K idA idB ℓ qep _ rc A
      (fun b b' s => b == b' || s.win))

end Reduction

end Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
