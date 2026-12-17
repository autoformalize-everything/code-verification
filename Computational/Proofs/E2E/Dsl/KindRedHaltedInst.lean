/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.KindRedHalted -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.KindRedHaltedEval -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackEpochClamp -- proof-setup: allow-public-import

/-!
# Halted Multi-Session Handshake Reduction Instantiation

Connects `kindRedHalted` to `HaltedSimInv` and the clamped handshake subprograms from
`HaltedStartSessionSim`, providing `HaltedLocalSmKindStepInst`, `mkKindSubprogramsHaltedClamped`,
and its endpoint, step-cost, and syntax-size bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.KindRedHaltedInst

open scoped BigOperators
open OracleSpec OracleComp
open _root_.ReductionDsl (Env Expr Comp bits atomicE2EOps e2eKeyIndTargetIface smQT smQenc
  smRT GhostStT)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto PublicKey GhostState)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes BHE2EDrvState bhTargetGameSpec bhE2EMirror bhE2ECostBudget
  keyIndReductionBudget)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (bhE2EStepLocalSmSessionTracked)
open Computational.Proofs.E2E.Dsl.M3Interfaces (DrvMirrorBounded drvMetaAligned_mirror)
open Computational.Proofs.E2E.Dsl.KindRedHalted (HaltedKindSubprograms kindRedHalted
  haltedKindEndpointCost haltedKindStepCost haltedKindSizeBound)
open Computational.Proofs.E2E.Dsl.KindRedHaltedEval (packAtomicSmRespEnc)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (kemFailSessionTracker
  HaltedTargetAdvPerInstanceBounded HaltedSimInv e2ePerStepWeightedFactor e2eFreshScanInnerFactor
  params_bits_le_budget haltedLinearStep_le_weightedFactor)

/-! ## `KeyInd` mirroring invariant preservation -/

theorem kiSkip_preserves {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {TrackInv : ℕ → τ → Prop} {C : Crypto} {K : MlKem}
    {b : SignalPqxdh.QueryBudget} {qStart qDR qKiDone qStartDone qDrDone : ℕ}
    {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HaltedSimInv TrackInv C K b qStart qDR qKiDone qStartDone qDrDone σH)
    (hKiNext : qKiDone + 1 ≤ b.q_total) :
    HaltedSimInv TrackInv C K b qStart qDR (qKiDone + 1) qStartDone qDrDone σH where
  ki_le := hKiNext
  start_le := hInv.start_le
  dr_le := hInv.dr_le
  mirror := hInv.mirror.mono (Nat.le_succ _) (Nat.le_succ _) (Nat.le_succ _)
    (Nat.le_succ _) (Nat.le_succ _) (le_refl _)
  metaAligned := hInv.metaAligned
  sessions := hInv.sessions
  kiReach := hInv.kiReach.mono (Nat.le_succ _)
  tracks_len := hInv.tracks_len
  tracks_inv := hInv.tracks_inv

theorem kiMirror_preserves {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {TrackInv : ℕ → τ → Prop} {C : Crypto} {K : MlKem}
    {b : SignalPqxdh.QueryBudget} {qStart qDR qKiDone qStartDone qDrDone : ℕ}
    {σH : BHE2EDrvState S ℓ × List τ}
    (hInv : HaltedSimInv TrackInv C K b qStart qDR qKiDone qStartDone qDrDone σH)
    (hKiNext : qKiDone + 1 ≤ b.q_total)
    (kq : SignalPqxdh.KeyIndQuery S) (kr : SignalPqxdh.KeyIndResponse) :
    HaltedSimInv TrackInv C K b qStart qDR (qKiDone + 1) qStartDone qDrDone
      (bhE2EMirror σH.1 kq kr, σH.2) := by
  rcases σH with ⟨σ, tracks⟩
  have hInstsEq : (bhE2EMirror σ kq kr).insts = σ.insts := by
    cases kq <;> cases kr <;> rfl
  have hStEq : (bhE2EMirror σ kq kr).st = σ.st := by
    cases kq <;> cases kr <;> rfl
  exact {
    ki_le := hKiNext
    start_le := hInv.start_le
    dr_le := hInv.dr_le
    mirror := DrvMirrorBounded.mirror hInv.mirror kq kr
    metaAligned := drvMetaAligned_mirror hInv.metaAligned kq kr
    sessions := fun d hd gs0 hgs0 => by
      rw [hInstsEq] at hd
      exact hInv.sessions d hd gs0 hgs0
    kiReach := hStEq ▸ hInv.kiReach.mono (Nat.le_succ _)
    tracks_len := by dsimp only; rw [hInstsEq]; exact hInv.tracks_len
    tracks_inv := hInv.tracks_inv
  }

/-! ## Query-boundedness for `kindRedHalted` -/

theorem kindRedHalted_queryBounded_of_inst_gen
    {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {SessH : Type}
    (subs : HaltedKindSubprograms S (Pt := Pt) ℓ P C K decT encT SessH)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) (qs : ℕ → ℕ)
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : HaltedTargetAdvPerInstanceBounded B_A b qStart qs) :
    SignalPqxdh.QueryBounded
      (⟨(kindRedHalted subs b qStart qInst qep).eval
        (fun _ => B_A) ()⟩ : SignalPqxdh.KeyIndAdversary S)
      (keyIndReductionBudget S qStart b) :=
  Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted_queryBounded_inst
    subs b qStart (∑ k ∈ Finset.range qStart, qs k) qInst qep B_A hB.toKindTargetAdvBounded

/-! ## Clamped handshake subprograms -/

section ClampedHandshake

open Computational.Proofs.SpecLemmas.Session.KemFailTrackEpochClamp (SmEpochBounded)
open Computational.Proofs.E2E.Dsl.M3Interfaces (DrvMetaAligned DrvSessionsBounded)

structure HaltedLocalSmKindStepInst
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (TrackInv : ℕ → KemFailSessionTrack C.F Bytes → Prop) where
  stepC : SignalPqxdh.QueryBudget → ℕ → ℕ → ℕ → ∀ {Γ},
    Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (.prod (HaltedStartSessionSim.drvTy S ℓ Pt) (.list (HaltedStartSessionSim.sessHTy ℓ Pt))) →
    Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat →
    Expr (atomicE2EOps ℓ P C K decT encT) Γ (smQT (ℓ := ℓ) (Pt := Pt)) →
    Comp (atomicE2EOps ℓ P C K decT encT) (e2eKeyIndTargetIface S ℓ Pt) Γ
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
        (.prod (HaltedStartSessionSim.drvTy S ℓ Pt) (.list (HaltedStartSessionSim.sessHTy ℓ Pt))))
  stepCost : SignalPqxdh.QueryBudget → ℕ → ℕ → ℕ → ℕ
  stepSize : SignalPqxdh.QueryBudget → ℕ → ℕ → ℕ → ℕ
  stepC_cost : ∀ (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) {Γ}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (.prod (HaltedStartSessionSim.drvTy S ℓ Pt) (.list (HaltedStartSessionSim.sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (smQT (ℓ := ℓ) (Pt := Pt))),
    (stepC b qStart qInst qep σHE idxE sqE).cost ≤
      σHE.cost + idxE.cost + sqE.cost + stepCost b qStart qInst qep
  stepC_size : ∀ (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) {Γ}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (.prod (HaltedStartSessionSim.drvTy S ℓ Pt) (.list (HaltedStartSessionSim.sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (smQT (ℓ := ℓ) (Pt := Pt))),
    (stepC b qStart qInst qep σHE idxE sqE).size ≤
      σHE.size + idxE.size + sqE.size + stepSize b qStart qInst qep
  stepC_queries : ∀ (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) {Γ}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (.prod (HaltedStartSessionSim.drvTy S ℓ Pt) (.list (HaltedStartSessionSim.sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (smQT (ℓ := ℓ) (Pt := Pt)))
    (w : (e2eKeyIndTargetIface S ℓ Pt).Tag → ℕ),
    (stepC b qStart qInst qep σHE idxE sqE).queries w (fun _ => 0) = 0
  stepCost_bound : ∀ (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ),
    stepCost b qStart qInst qep ≤
      650 * b.q_total + 800 * qInst + 10 * ℓ + 4 * Nat.log 2 qep + 19000000
  stepSize_bound : ∀ (b : SignalPqxdh.QueryBudget) (qStart qDR qInst qep : ℕ),
    stepSize b qStart qInst qep ≤
      500000 + 500 * bits (bhE2ECostBudget S b qStart qDR qInst qep ℓ)
  stepC_eval : ∀ (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ)
    {σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)},
    σH.1.insts.length ≤ min qStart (min b.q_total S.N_send_tot) →
    DrvMetaAligned σH.1 →
    σH.1.corrPrins.length ≤ b.q_total →
    σH.1.revealedSpks.length ≤ b.q_total →
    σH.1.prins.length ≤ b.q_total →
    DrvSessionsBounded C K qInst σH.1 →
    (∀ d ∈ σH.1.insts, ∀ gs ∈ d.gs, SmEpochBounded qInst gs) →
    σH.2.length ≤ min qStart (min b.q_total S.N_send_tot) →
    (∀ st ∈ σH.2, TrackInv qInst st) →
    ∀ {Γ}
      (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
        (.prod (HaltedStartSessionSim.drvTy S ℓ Pt) (.list (HaltedStartSessionSim.sessHTy ℓ Pt))))
      (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
      (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (smQT (ℓ := ℓ) (Pt := Pt)))
      (ρ : Env Γ) (i : ℕ)
      (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain),
      σHE.eval ρ = (HaltedStartSessionSim.drvEnc σH.1, σH.2.map HaltedStartSessionSim.sessHEnc) →
      idxE.eval ρ = i →
      sqE.eval ρ = smQenc sq →
      (stepC b qStart qInst qep σHE idxE sqE).eval ρ =
        (e2eKeyIndTargetIface S ℓ Pt).liftP
          ((fun out => (packAtomicSmRespEnc out.1,
            (HaltedStartSessionSim.drvEnc out.2.1, out.2.2.map HaltedStartSessionSim.sessHEnc))) <$>
            bhE2EStepLocalSmSessionTracked (kemFailSessionTracker C.F K) C K qep decT encT σH i sq)

/-- `b₀`-clamped `HaltedKindSubprograms` bundle satisfying `bhE2ECostBudget` unconditionally. -/
@[expose] def mkKindSubprogramsHaltedClamped
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {TrackInv : ℕ → KemFailSessionTrack C.F Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt P C K decT encT TrackInv)
    (b₀ : SignalPqxdh.QueryBudget) :
    HaltedKindSubprograms S (Pt := Pt) ℓ P C K decT encT (KemFailSessionTrack C.F Bytes) where
  drvTy := HaltedStartSessionSim.drvTy S ℓ Pt
  sessHTy := HaltedStartSessionSim.sessHTy ℓ Pt
  drvEnc := HaltedStartSessionSim.drvEnc
  sessHEnc := HaltedStartSessionSim.sessHEnc
  initKindC := fun {_} => HaltedStartSessionSim.initKindC
  initKindCost := HaltedStartSessionSim.initKindCost
  initKindSize := HaltedStartSessionSim.initKindSize
  initKindC_cost := fun {_} => HaltedStartSessionSim.initKindC_cost
  initKindC_size := fun {_} => HaltedStartSessionSim.initKindC_size
  initKindC_queries := fun {_} w => HaltedStartSessionSim.initKindC_queries w
  drvBitE := fun {_} σE => HaltedStartSessionSim.drvBitE σE
  drvBitCost := HaltedStartSessionSim.drvBitCost
  drvBitSize := HaltedStartSessionSim.drvBitSize
  drvBitE_cost := fun {_} σE => HaltedStartSessionSim.drvBitE_cost σE
  drvBitE_size := fun {_} σE => HaltedStartSessionSim.drvBitE_size σE
  drvBitE_eval := fun {_} σE ρ σ hσ => HaltedStartSessionSim.drvBitE_eval σE ρ σ hσ
  kiQueryOkE := fun _b qSt {_} σE kqE => HaltedStartSessionSim.kiQueryOkClampedE b₀ qSt σE kqE
  kiQueryOkCost := fun _b qSt => HaltedStartSessionSim.kiQueryOkClampedCost S b₀ qSt
  kiQueryOkSize := fun _b _qSt => HaltedStartSessionSim.kiQueryOkClampedSize b₀
  kiQueryOkE_cost := fun _b qSt {_} σE kqE =>
    HaltedStartSessionSim.kiQueryOkClampedE_cost b₀ qSt σE kqE
  kiQueryOkE_size := fun _b qSt {_} σE kqE =>
    HaltedStartSessionSim.kiQueryOkClampedE_size b₀ qSt σE kqE
  mirrorE := fun {_} σE kqE krE => HaltedStartSessionSim.mirrorClampedE b₀ σE kqE krE
  mirrorCost := HaltedStartSessionSim.mirrorClampedCost b₀
  mirrorSize := HaltedStartSessionSim.mirrorClampedSize b₀
  mirrorE_cost := fun {_} σE kqE krE => HaltedStartSessionSim.mirrorClampedE_cost b₀ σE kqE krE
  mirrorE_size := fun {_} σE kqE krE => HaltedStartSessionSim.mirrorClampedE_size b₀ σE kqE krE
  prepStartSpkE := fun _b qSt {_} σE sidE => HaltedStartSessionSim.prepStartSpkClampedE b₀ qSt σE sidE
  prepStartSpkCost := fun _b qSt => HaltedStartSessionSim.prepStartSpkClampedCost S b₀ qSt
  prepStartSpkSize := fun _b _qSt => HaltedStartSessionSim.prepStartSpkClampedSize b₀
  prepStartSpkE_cost := fun _b qSt {_} σE sidE =>
    HaltedStartSessionSim.prepStartSpkClampedE_cost b₀ qSt σE sidE
  prepStartSpkE_size := fun _b qSt {_} σE sidE =>
    HaltedStartSessionSim.prepStartSpkClampedE_size b₀ qSt σE sidE
  finishStartSpkHaltedC := fun _b qSt {_} bmE σHE sidE kr1E kr2E acE =>
    HaltedStartSessionSim.finishStartSpkHaltedClampedC b₀ qSt bmE σHE sidE kr1E kr2E acE
  finishStartSpkHaltedCost := fun _b qSt =>
    HaltedStartSessionSim.finishStartSpkHaltedClampedCost S b₀ qSt
  finishStartSpkHaltedSize := fun _b _qSt => HaltedStartSessionSim.finishStartSpkHaltedClampedSize b₀
  finishStartSpkHaltedC_cost := fun _b qSt {_} bmE σHE sidE kr1E kr2E acE =>
    HaltedStartSessionSim.finishStartSpkHaltedClampedC_cost b₀ qSt bmE σHE sidE kr1E kr2E acE
  finishStartSpkHaltedC_size := fun _b qSt {_} bmE σHE sidE kr1E kr2E acE =>
    HaltedStartSessionSim.finishStartSpkHaltedClampedC_size b₀ qSt bmE σHE sidE kr1E kr2E acE
  finishStartSpkHaltedC_queries := fun _b qSt {_} bmE σHE sidE kr1E kr2E acE w =>
    HaltedStartSessionSim.finishStartSpkHaltedClampedC_queries b₀ qSt bmE σHE sidE kr1E kr2E acE w
  haltedStepLocalSmC := fun b qSt qInst qep {_} σHE idxE sqE =>
    smStep.stepC b qSt qInst qep σHE idxE sqE
  haltedStepLocalSmCost := smStep.stepCost
  haltedStepLocalSmSize := smStep.stepSize
  haltedStepLocalSmC_cost := fun b qSt qInst qep {_} σHE idxE sqE =>
    smStep.stepC_cost b qSt qInst qep σHE idxE sqE
  haltedStepLocalSmC_size := fun b qSt qInst qep {_} σHE idxE sqE =>
    smStep.stepC_size b qSt qInst qep σHE idxE sqE
  haltedStepLocalSmC_queries := fun b qSt qInst qep {_} σHE idxE sqE w =>
    smStep.stepC_queries b qSt qInst qep σHE idxE sqE w
  finishKindE := fun qSt {_} σE bOutE => HaltedStartSessionSim.finishKindClampedE b₀ qSt σE bOutE
  finishKindCost := HaltedStartSessionSim.finishKindClampedCost S b₀
  finishKindSize := fun _qSt => HaltedStartSessionSim.finishKindClampedSize b₀
  finishKindE_cost := fun qSt {_} σE bOutE =>
    HaltedStartSessionSim.finishKindClampedE_cost b₀ qSt σE bOutE
  finishKindE_size := fun qSt {_} σE bOutE =>
    HaltedStartSessionSim.finishKindClampedE_size b₀ qSt σE bOutE

theorem mkKindSubprogramsHaltedClamped_endpointCost_le
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {TrackInv : ℕ → KemFailSessionTrack C.F Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt P C K decT encT TrackInv)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) :
    haltedKindEndpointCost (mkKindSubprogramsHaltedClamped smStep b) qStart ≤
      2 ^ 10 * e2ePerStepWeightedFactor S b qStart qInst qep ℓ +
        2 ^ 13 * min qStart (min b.q_total S.N_send_tot) * e2eFreshScanInnerFactor S b := by
  have hw : haltedKindEndpointCost (mkKindSubprogramsHaltedClamped smStep b) qStart ≤
      2 ^ 10 * e2ePerStepWeightedFactor S b qStart qInst qep ℓ := by
    apply haltedLinearStep_le_weightedFactor
    dsimp only [haltedKindEndpointCost, mkKindSubprogramsHaltedClamped,
      HaltedStartSessionSim.initKindCost, HaltedStartSessionSim.finishKindClampedCost,
      FreshnessSim.finishKindCost, FreshnessSim.drvWonCost]
    omega
  omega

theorem mkKindSubprogramsHaltedClamped_stepCost_le
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {TrackInv : ℕ → KemFailSessionTrack C.F Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt P C K decT encT TrackInv)
    (b : SignalPqxdh.QueryBudget) (qStart qInst qep : ℕ) :
    haltedKindStepCost (mkKindSubprogramsHaltedClamped smStep b) b qStart qInst qep ≤
      2 ^ 10 * e2ePerStepWeightedFactor S b qStart qInst qep ℓ := by
  apply haltedLinearStep_le_weightedFactor
  have hsm := smStep.stepCost_bound b qStart qInst qep
  have hmin : min qStart (min b.q_total S.N_send_tot) ≤ b.q_total :=
    le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  dsimp only [haltedKindStepCost, mkKindSubprogramsHaltedClamped,
    HaltedStartSessionSim.kiQueryOkClampedCost, HaltedStartSessionSim.mirrorClampedCost,
    HaltedStartSessionSim.prepStartSpkClampedCost, HaltedStartSessionSim.drvBitCost,
    HaltedStartSessionSim.finishStartSpkHaltedClampedCost]
  refine Nat.add_le_of_le_sub (by omega) ?_
  refine max_le (max_le ?_ ?_) ?_
  · omega
  · omega
  · omega

theorem mkKindSubprogramsHaltedClamped_sizeBound_le
    {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {TrackInv : ℕ → KemFailSessionTrack C.F Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt P C K decT encT TrackInv)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qInst qep : ℕ) :
    haltedKindSizeBound (mkKindSubprogramsHaltedClamped smStep b) b qStart qInst qep ≤
      510000 + 530 * bits (bhE2ECostBudget S b qStart qDR qInst qep ℓ) := by
  have hsm := smStep.stepSize_bound b qStart qDR qInst qep
  obtain ⟨hbTot, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    params_bits_le_budget S b qStart qDR qInst qep ℓ
  dsimp only [haltedKindSizeBound, mkKindSubprogramsHaltedClamped,
    HaltedStartSessionSim.initKindSize, HaltedStartSessionSim.finishKindClampedSize,
    HaltedStartSessionSim.kiQueryOkClampedSize, HaltedStartSessionSim.mirrorClampedSize,
    HaltedStartSessionSim.prepStartSpkClampedSize, HaltedStartSessionSim.drvBitSize,
    HaltedStartSessionSim.finishStartSpkHaltedClampedSize]
  omega

end ClampedHandshake

end Computational.Proofs.E2E.Dsl.KindRedHaltedInst
