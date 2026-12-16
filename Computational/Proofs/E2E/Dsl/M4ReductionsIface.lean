/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Reductions.Pqxdh.StatementPqReds  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Composition.StatementModel  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.E2E.Dsl.E2ETablesIoHonest
public import Computational.Proofs.ReductionDsl.IoHonest -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.BinaryHarnessCostedRedsV1 -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.GenericGameModel
import Computational.Proofs.LibsignalCli.CliPqPrefixBridge
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
public import Computational.Proofs.LibsignalCli.KeyInd1RealReds -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Size -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.KeyInd1RealRedsCosted

/-!
# Honest Costed Reduction Interfaces and Statement Contracts for Multi-Session Composition

Defines the honest `ReductionDsl` reduction structures, closed-form step-cost budgets, and
`GRed2Bounded` discharge lemmas for multi-session composition (`kindRed` and `prefixRed`) and the
binary-harness adapter, together with target-game query bounds and composition bundle contracts.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators

namespace Computational.Proofs.E2E.Dsl.M4ReductionsIface

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Ops Samplers Iface GameCodec CostedReduction TwoStageCostedReduction
  OpsSizeHonest SampSizeHonest bits isGameQuery reductionSizeBudget SigIoCapSound OpsNoTbl IoHonest)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto PublicKey GhostState maxForwardJumps)
open CryptoGames.SM (MakesAtMostQueries gameR)
open CryptoVerification.LibsignalSession (CostedFits GRedBounded)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes BHDRCtlQuery bhGameSpec bhTargetGameSpec
  bhClassifyTarget keyIndReductionBudget bhE2ECostBudget GRed2Bounded stageOneAsProbComp
  paramsIdsWithSpqr sessionSchemeFixedSpk configRefuseEarlyBobCorr composedSpec modelAdvRun
  ModelAdversaryPerInstanceBounded KeyIndAdvantageForHandshake bhE2EExpWithKi
  isQueryBoundP_or_add_pq)
open CryptoVerification.E2E.KeyInd1RealRedsAux (isQueryBoundP_congr_pred_with)
open CryptoVerification.E2E.Costed (e2eSig prefixCtxT sidT sidV keyIndQT keyIndQenc
  smQT smQenc e2eSamplers e2eOps e2eAdapterOps e2eComposedGameSpec e2eKeyIndTargetIface
  e2eSessionTargetIface e2eAdapterIface e2eGameCodec e2eAdapterCodec costedFits_iff_fits
  costedOpsSizeHonest_of_opsSizeHonest costedSampSizeHonest_of_sampSizeHonest
  gRedBounded_of_bounds)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eSamplers_sizeHonest e2eOps_sizeHonest)
open Computational.Proofs.E2E.Dsl.E2ETablesIoHonest (e2eSig_ioCapSound e2eOps_noTbl
  e2eKeyInd_ioHonest e2eSession_ioHonest)

/-! ## Control-Query Projections, `BHPrefixCtx` Codec, and Game-Spec Bridges -/

@[expose] def bhCtlUnStart {S : SignalPqxdh.Setup} : BHDRCtlQuery S → SignalPqxdh.SessionId S
  | .startDR sid => sid

@[simp] theorem bhCtlUnStart_startDR {S : SignalPqxdh.Setup} (sid : SignalPqxdh.SessionId S) :
    bhCtlUnStart (BHDRCtlQuery.startDR sid) = sid := rfl

@[simp] theorem startDR_bhCtlUnStart {S : SignalPqxdh.Setup} (cq : BHDRCtlQuery S) :
    BHDRCtlQuery.startDR (bhCtlUnStart cq) = cq := by
  cases cq; rfl

@[expose, reducible] def e2eTargetGameCodec (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    GameCodec (e2eSig ℓ) (bhTargetGameSpec S ℓ (BitVec 512)) :=
  e2eGameCodec S ℓ bhCtlUnStart

@[expose, reducible] def e2eBhAdapterIface (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    Iface (e2eSig ℓ) (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) :=
  e2eAdapterIface S ℓ BHDRCtlQuery.startDR

@[expose, reducible] def e2eBhAdapterCodec (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    GameCodec (e2eSig ℓ) (bhGameSpec S ℓ (BitVec 512)) :=
  e2eAdapterCodec S ℓ bhCtlUnStart

/-! ## Honest Reduction Bundles, Query Projections, and Closed-Form Cost Budgets -/

/-- Honest multi-session composition costed reductions (`kindRed` and per-session `prefixRed`) over
`e2eOps` and coin-only `e2eSamplers`. -/
structure CompositionCostedReductionsHonest (S : SignalPqxdh.Setup) {Pt : Type} (ℓ : ℕ)
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) where
  kindRed :
    CostedReduction (e2eOps ℓ P C K decT encT)
      (e2eKeyIndTargetIface S ℓ)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ)
      .unit .unit .bool .bool
  prefixRed : (k : ℕ) →
    TwoStageCostedReduction (e2eOps ℓ P C K decT encT)
      (e2eSessionTargetIface ℓ)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ)
      .unit .unit .bool prefixCtxT .bool .bool

/-- Honest `CostedReduction` program type for the binary-harness to model-state adapter `L_bh`. -/
abbrev CliToModelAdapterProgHonest (S : SignalPqxdh.Setup) (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :=
  CostedReduction (e2eAdapterOps ℓ decT encT) (e2eBhAdapterIface S ℓ)
    (bhGameSpec S ℓ (BitVec 512)) (e2eBhAdapterCodec S ℓ) .unit .unit .bool .bool

@[expose] def twoStageTotalQueries₁ {S0 : Sig} {O : Ops S0} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S0 T} {G : OracleSpec κ}
    {C : GameCodec S0 G} {rIn aIn aOut ch rIn2 out : Ty S0}
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) : ℕ :=
  R.init.queries wTag wSamp + R.handlePre.queries wTag wSamp + R.chDone.queries wTag wSamp

@[expose] def twoStageTotalQueries₂ {S0 : Sig} {O : Ops S0} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S0 T} {G : OracleSpec κ}
    {C : GameCodec S0 G} {rIn aIn aOut ch rIn2 out : Ty S0}
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (q : ℕ) : ℕ :=
  R.totalQueries wTag wSamp q

@[simp] theorem twoStageTotalQueries₁_def {S0 : Sig} {O : Ops S0} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S0 T} {G : OracleSpec κ}
    {C : GameCodec S0 G} {rIn aIn aOut ch rIn2 out : Ty S0}
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) :
    twoStageTotalQueries₁ R wTag wSamp =
      R.init.queries wTag wSamp + R.handlePre.queries wTag wSamp + R.chDone.queries wTag wSamp :=
  rfl

@[simp] theorem twoStageTotalQueries₂_def {S0 : Sig} {O : Ops S0} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S0 T} {G : OracleSpec κ}
    {C : GameCodec S0 G} {rIn aIn aOut ch rIn2 out : Ty S0}
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (q : ℕ) :
    twoStageTotalQueries₂ R wTag wSamp q = R.totalQueries wTag wSamp q :=
  rfl

/-- Closed-form concrete step-cost budget for `CliToModelAdapterProgHonest`. -/
@[expose] def bhAdapterCostBudgetHonest (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR ℓ : ℕ) : ℕ :=
  2 ^ 8 * (b.q_total + qStart + qDR + 1) *
    (S.N_id + 16 * S.N_spk_tot + S.N_opk_tot + S.N_send_tot + qStart + ℓ + 2 ^ 10)

/-- Closed-form concrete step-cost budget for `CompositionCostedReductionsHonest`. -/
@[expose] def bhE2ECostBudgetHonest (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qep ℓ : ℕ) : ℕ :=
  2 ^ 10 * (b.q_total + qStart + qDR + 1) *
      (10 * b.q_total + qStart + qDR + qep + S.N_opk_tot +
        16 * (S.N_id + S.N_spk_tot + S.N_send_tot + S.N_recv_tot) +
        maxForwardJumps + ℓ + 1) +
    2 ^ 13 * (S.N_send_tot + S.N_recv_tot) *
      (S.N_id + S.N_spk_tot + S.N_send_tot + S.N_recv_tot + qStart + maxForwardJumps + 1)

/-- Boundedness predicate for `CompositionCostedReductionsHonest` against the clamped `bhE2ECostBudget`. -/
@[expose] def CompositionCostedReductionsBoundedHonestV2 {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (R : CompositionCostedReductionsHonest S ℓ P C K qep decT encT) : Prop :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let B := bhE2ECostBudget S b qStart qDR qInst qep ℓ
  GRedBounded R.kindRed (fun _ => 1) (fun _ => 0) qTot (2 * qTot) B ∧
  (∀ k < qStart,
    GRed2Bounded (R.prefixRed k) (fun _ => 1) (fun _ => 0) qTot qTot B false)

/-! ## Size-Honesty, `CostedFits`, and `GRedBounded` / `GRed2Bounded` Lemmas -/

@[simp] theorem costedFits_bool {S0 : Sig} (B : ℕ) (b : Bool) :
    CostedFits B (Ty.bool (S := S0)) b :=
  trivial

@[simp] theorem costedFits_e2eGameCodec_qenc_ki {S : SignalPqxdh.Setup} {ℓ B : ℕ}
    {Ctl : Type} (unStart : Ctl → SignalPqxdh.SessionId S)
    (kq : SignalPqxdh.KeyIndQuery S) :
    CostedFits B (e2eGameCodec S ℓ unStart).Q
        ((e2eGameCodec S ℓ unStart).qenc
          (t := ( .inl (.inl kq) : (e2eComposedGameSpec S Ctl (GhostState Bytes) ℓ).Domain))) ↔
      CostedFits B (keyIndQT (ℓ := ℓ) S) (keyIndQenc kq) :=
  Iff.rfl

@[simp] theorem costedFits_e2eGameCodec_qenc_ctl {S : SignalPqxdh.Setup} {ℓ B : ℕ}
    {Ctl : Type} (unStart : Ctl → SignalPqxdh.SessionId S) (cq : Ctl) :
    CostedFits B (e2eGameCodec S ℓ unStart).Q
        ((e2eGameCodec S ℓ unStart).qenc
          (t := ( .inl (.inr cq) : (e2eComposedGameSpec S Ctl (GhostState Bytes) ℓ).Domain))) ↔
      CostedFits B (sidT (ℓ := ℓ) S) (sidV (unStart cq)) :=
  Iff.rfl

@[simp] theorem costedFits_e2eGameCodec_qenc_sm {S : SignalPqxdh.Setup} {ℓ B : ℕ}
    {Ctl : Type} (unStart : Ctl → SignalPqxdh.SessionId S)
    (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    CostedFits B (e2eGameCodec S ℓ unStart).Q
        ((e2eGameCodec S ℓ unStart).qenc
          (t := ( .inr ⟨i, sq⟩ : (e2eComposedGameSpec S Ctl (GhostState Bytes) ℓ).Domain))) ↔
      (bits i ≤ B ∧ CostedFits B (smQT (ℓ := ℓ)) (smQenc (ℓ := ℓ) sq)) := by
  simp [costedFits_iff_fits, e2eGameCodec, Ty.Fits]

/-- Discharges `GRed2Bounded` for any boolean-output two-stage reduction from numeric cost, size,
and query bounds together with operator and sampler size honesty. -/
theorem gRed2Bounded_of_bounds {S0 : Sig} {O : Ops S0} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S0 T} {G : OracleSpec κ}
    {C : GameCodec S0 G} {rIn aIn ch rIn2 : Ty S0}
    (R : TwoStageCostedReduction O I G C rIn aIn .bool ch rIn2 .bool)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ)
    (q qOut costBudget : ℕ) (dflt : Bool)
    (hCost : R.totalCost q ≤ costBudget)
    (hSize : R.size ≤ reductionSizeBudget + 2 ^ 12 * bits costBudget)
    (hStage1Q : twoStageTotalQueries₁ R wTag wSamp = 0)
    (hQueries : twoStageTotalQueries₂ R wTag wSamp q ≤ qOut)
    (hO : OpsSizeHonest O)
    (hS : SampSizeHonest I.smp)
    (hSig : SigIoCapSound S0) (hNoTbl : OpsNoTbl O) (hIo : IoHonest O I C) :
    GRed2Bounded R wTag wSamp q qOut costBudget dflt := by
  refine ⟨hCost, hSize, hStage1Q, hQueries,
    costedOpsSizeHonest_of_opsSizeHonest hO,
    costedSampSizeHonest_of_sampSizeHonest hS, hSig, hNoTbl,
    fun B => R.time_le_timeBudget_of_ioHonest hIo hCost _,
    fun B _hout _A hfit x hx => ?_⟩
  have hx' : rIn.Fits B x := (costedFits_iff_fits B rIn x).1 hx
  refine R.runFits_of_bounds hCost hO hS (fun _ => trivial) hfit hx' dflt ?_
  have hEq : 2 * costBudget * (B + 1) + 2 * (q + 1) * B + 2 * (q + 1) =
      2 * (costBudget + q + 1) * (B + 1) := by ring
  omega

/-- Discharges `CompositionCostedReductionsBoundedHonestV2` from numeric step, size, and query
bounds against `bhE2ECostBudget`. -/
theorem compositionBoundedHonestV2_of_bounds {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (R : CompositionCostedReductionsHonest S ℓ P C K qep decT encT)
    (hKindCost :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      R.kindRed.totalCost qTot ≤ bhE2ECostBudget S b qStart qDR qInst qep ℓ)
    (hKindSize :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qInst := Finset.sup (Finset.range qStart) qs
      R.kindRed.size ≤
        reductionSizeBudget + 2 ^ 12 * bits (bhE2ECostBudget S b qStart qDR qInst qep ℓ))
    (hKindQ :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qTot := b.q_total + qStart + qDR
      R.kindRed.totalQueries (fun _ => 1) (fun _ => 0) qTot ≤ 2 * qTot)
    (hPrefCost :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      ∀ k < qStart,
        (R.prefixRed k).totalCost qTot ≤ bhE2ECostBudget S b qStart qDR qInst qep ℓ)
    (hPrefSize :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qInst := Finset.sup (Finset.range qStart) qs
      ∀ k < qStart,
        (R.prefixRed k).size ≤
          reductionSizeBudget + 2 ^ 12 * bits (bhE2ECostBudget S b qStart qDR qInst qep ℓ))
    (hPrefQ1 :
      ∀ k < qStart,
        twoStageTotalQueries₁ (R.prefixRed k) (fun _ => 1) (fun _ => 0) = 0)
    (hPrefQ2 :
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qTot := b.q_total + qStart + qDR
      ∀ k < qStart,
        twoStageTotalQueries₂ (R.prefixRed k) (fun _ => 1) (fun _ => 0) qTot ≤ qTot) :
    CompositionCostedReductionsBoundedHonestV2 P C K qep decT encT b qStart qs R := by
  refine ⟨?_, fun k hk => ?_⟩
  · exact gRedBounded_of_bounds R.kindRed (fun _ => 1) (fun _ => 0) _ _ _
      hKindCost hKindSize hKindQ (e2eOps_sizeHonest ℓ P C K decT encT) (e2eSamplers_sizeHonest ℓ)
      (e2eSig_ioCapSound ℓ) (e2eOps_noTbl ℓ P C K decT encT)
      (e2eKeyInd_ioHonest S ℓ P C K decT encT bhCtlUnStart)
  · exact gRed2Bounded_of_bounds (R.prefixRed k) (fun _ => 1) (fun _ => 0) _ _ _ false
      (hPrefCost k hk) (hPrefSize k hk) (hPrefQ1 k hk) (hPrefQ2 k hk)
      (e2eOps_sizeHonest ℓ P C K decT encT) (e2eSamplers_sizeHonest ℓ)
      (e2eSig_ioCapSound ℓ) (e2eOps_noTbl ℓ P C K decT encT)
      (e2eSession_ioHonest S ℓ P C K decT encT bhCtlUnStart)

/-! ## Target-Game Query Bounds, Equivalence Contracts, and Model Security Statements -/

/-- Target-game per-instance query-budget predicate on a reassociated adversary `B_A`. -/
structure BhTargetAdvPerInstanceBounded (S : SignalPqxdh.Setup) {ℓ : ℕ}
    (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) : Prop where
  ro : B_A.IsQueryBoundP
    (fun q => bhClassifyTarget (fun kq => kq matches .roQuery _) (fun _ => false) (fun _ => false) q = true)
    b.q_ro
  send : B_A.IsQueryBoundP
    (fun q => bhClassifyTarget
      (fun kq => kq matches .initiateOPK .. || kq matches .initiateNoOPK ..)
      (fun _ => false) (fun _ => false) q = true)
    S.N_send_tot
  recv : B_A.IsQueryBoundP
    (fun q => bhClassifyTarget
      (fun kq => kq matches .acceptOPK .. || kq matches .acceptNoOPK ..)
      (fun _ => false) (fun _ => false) q = true)
    S.N_recv_tot
  tot : B_A.IsQueryBoundP
    (fun q => bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q = true)
    b.q_total
  on : B_A.IsQueryBoundP
    (fun q => bhClassifyTarget (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false) q = true)
    b.q_on
  ctl : B_A.IsQueryBoundP
    (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
    S.N_send_tot
  start : B_A.IsQueryBoundP
    (fun q => bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
    qStart
  dr : B_A.IsQueryBoundP
    (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
    (∑ k ∈ Finset.range qStart, qs k)
  inst : ∀ k < qStart, B_A.IsQueryBoundP
    (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) q = true)
    (qs k)

theorem bhTargetAdvPerInstanceBounded_modelAdvRun {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool}
    {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hA : ModelAdversaryPerInstanceBounded A b qStart qs) :
    BhTargetAdvPerInstanceBounded S (modelAdvRun A) b qStart qs := by
  rcases hA with ⟨hRo, hSend, hRecv, hTot, hOn, hCtl, hDR, hStart, hInst⟩
  refine
    { ro := CryptoVerification.E2E.IsQueryBoundP.modelAdvRun (isQueryBoundP_congr_pred_with
        (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> [rfl; (cases kq <;> rfl); rfl; rfl]) hRo)
      send := CryptoVerification.E2E.IsQueryBoundP.modelAdvRun (isQueryBoundP_congr_pred_with
        (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> [rfl; (cases kq <;> rfl); rfl; rfl]) hSend)
      recv := CryptoVerification.E2E.IsQueryBoundP.modelAdvRun (isQueryBoundP_congr_pred_with
        (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> [rfl; (cases kq <;> rfl); rfl; rfl]) hRecv)
      tot := CryptoVerification.E2E.IsQueryBoundP.modelAdvRun (isQueryBoundP_congr_pred_with
        (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> rfl) hTot)
      on := CryptoVerification.E2E.IsQueryBoundP.modelAdvRun (isQueryBoundP_congr_pred_with
        (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> [rfl; (cases kq <;> rfl); rfl; rfl]) hOn)
      ctl := CryptoVerification.E2E.IsQueryBoundP.modelAdvRun (isQueryBoundP_congr_pred_with
        (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> rfl) hCtl)
      start := CryptoVerification.E2E.IsQueryBoundP.modelAdvRun (isQueryBoundP_congr_pred_with
        (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> rfl) hStart)
      dr := CryptoVerification.E2E.IsQueryBoundP.modelAdvRun (isQueryBoundP_congr_pred_with
        (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> rfl) hDR)
      inst := fun k hk => CryptoVerification.E2E.IsQueryBoundP.modelAdvRun
        (isQueryBoundP_congr_pred_with
          (by rintro (((m | kq) | cq) | ⟨i, sq⟩) <;> rfl) (hInst k hk)) }

theorem BhTargetAdvPerInstanceBounded.isGameQuery_bound {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool}
    {b : SignalPqxdh.QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hB : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    B_A.IsQueryBoundP (isGameQuery (G := bhTargetGameSpec S ℓ (BitVec 512)))
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) := by
  refine isQueryBoundP_or_add_pq
    (p₁ := fun q =>
      bhClassifyTarget (fun _ => true) (fun _ => false) (fun _ => false) q = true ∨
      bhClassifyTarget (fun _ => false) (fun _ => true) (fun _ => false) q = true)
    (p₂ := fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true)
    (fun q hq => by
      rcases q with n | ((kq | cq) | ⟨i, sq⟩)
      · exact absurd hq (by simp [isGameQuery])
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
    (isQueryBoundP_or_add_pq (fun q hq => hq) hB.tot hB.start) hB.dr

/-- Statement contract for the honest one-stage handshake reduction `kindRed` at budget `(b, qStart, qs)`. -/
structure M4KindRedSpec {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (kindRed : CostedReduction (e2eOps ℓ P C K decT encT)
      (e2eKeyIndTargetIface S ℓ)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ)
      .unit .unit .bool .bool) : Prop where
  totalCost_le :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    kindRed.totalCost qTot ≤ bhE2ECostBudgetHonest S b qStart qDR qep ℓ
  size_le :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    kindRed.size ≤
      reductionSizeBudget + 2 ^ 12 * bits (bhE2ECostBudgetHonest S b qStart qDR qep ℓ)
  totalQueries_le :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    kindRed.totalQueries (fun _ => 1) (fun _ => 0) qTot ≤ 2 * qTot
  queryBounded_of_target :
    ∀ (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs →
      SignalPqxdh.QueryBounded
        (⟨kindRed.eval (fun _ => B_A) ()⟩ : SignalPqxdh.KeyIndAdversary S)
        (keyIndReductionBudget S qStart b)
  advantage_le :
    ∀ (_hP : SignalPqxdh.WellFormedPrimitivesδ P)
      (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs →
      let ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
      let advK : SignalPqxdh.KeyIndAdversary S := ⟨kindRed.eval (fun _ => B_A) ()⟩
      𝒟[bhE2EExpWithKi true S P ki C K ℓ qep decT encT B_A].boolBias ≤
        2 * KeyIndAdvantageForHandshake S P ki advK +
          𝒟[bhE2EExpWithKi false S P ki C K ℓ qep decT encT B_A].boolBias

/-- Statement contract for the honest two-stage per-session prefix reduction family `prefixRed` at
budget `(b, qStart, qs)`. -/
structure M4PrefixRedSpec {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (prefixRed : (k : ℕ) → TwoStageCostedReduction (e2eOps ℓ P C K decT encT)
      (e2eSessionTargetIface ℓ)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ)
      .unit .unit .bool prefixCtxT .bool .bool) : Prop where
  totalCost_le :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    ∀ k < qStart,
      (prefixRed k).totalCost qTot ≤ bhE2ECostBudgetHonest S b qStart qDR qep ℓ
  size_le :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    ∀ k < qStart,
      (prefixRed k).size ≤
        reductionSizeBudget + 2 ^ 12 * bits (bhE2ECostBudgetHonest S b qStart qDR qep ℓ)
  totalQueries₁_eq_zero :
    ∀ k < qStart,
      twoStageTotalQueries₁ (prefixRed k) (fun _ => 1) (fun _ => 0) = 0
  totalQueries₂_le :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    ∀ k < qStart,
      twoStageTotalQueries₂ (prefixRed k) (fun _ => 1) (fun _ => 0) qTot ≤ qTot
  makesAtMostQueries_of_target :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    ∀ (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs →
      ∀ k < qStart,
        ∀ o ∈ support (stageOneAsProbComp ((prefixRed k).eval1 (fun _ => B_A) () qTot false)),
        ∀ flip,
          MakesAtMostQueries ((prefixRed k).eval2 o.2 flip qTot false) (qs k)
  advantage_le :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    ∀ (_hP : SignalPqxdh.WellFormedPrimitivesδ P)
      (B_A : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs →
      let ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
      𝒟[bhE2EExpWithKi false S P ki C K ℓ qep decT encT B_A].boolBias ≤
        ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          𝒟[stageOneAsProbComp ((prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
            fun o =>
              gameR
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) o.1.1 o.1.2.1)
                  ℓ o.1.2.2)
                3 qep (configRefuseEarlyBobCorr decT encT)
                ((prefixRed k).eval2 o.2 flip qTot false)].boolBias

/-- Combined composition reduction contract pairing `M4KindRedSpec` and `M4PrefixRedSpec`. -/
structure M4CompositionBundleSpec {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
    (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (R_e2e : CompositionCostedReductionsHonest S ℓ P C K qep decT encT) : Prop where
  kindSpec : M4KindRedSpec P C K qep decT encT b qStart qs R_e2e.kindRed
  prefixSpec : M4PrefixRedSpec P C K qep decT encT b qStart qs R_e2e.prefixRed


end Computational.Proofs.E2E.Dsl.M4ReductionsIface
