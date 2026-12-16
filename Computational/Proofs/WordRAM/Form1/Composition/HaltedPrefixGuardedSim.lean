/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
import Computational.Proofs.WordRAM.Compile.GuardInv
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Guarded 2-Stage Prefix Reduction & Semantic Simulation (`HaltedPrefixGuardedSim`)

Untrusted, proofs only (`Computational/Proofs/`). Re-exports `HaltedPrefixGuardedDefs`/`Qb`/
`BaseKeysKi` and proves the complete 2-stage semantic closer `haltedPrefixGuardedKernel_qb_and_joint`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim

export HaltedPrefixGuardedDefs (
  Bundle32OkProp instDecidableBundle32OkProp pbytesLen32PureOp bundle32OkPureE qEncBundle32OkPureE)
export HaltedPrefixGuardedDefs (
  bundle32OkPureE_eval qEncBundle32OkPureE_eval qEncBundle32OkPureE_cost_le
  qEncBundle32OkPureE_size_le qEncBundle32OkPureE_nodes_le)
export HaltedPrefixGuardedDefs (
  qEncBundle32OkPureE_exprOps_cap qEncBundle32OkPureE_roQuery_costAtL_le
  qEncBundle32OkPureE_exprExtra_le qEncBundle32OkPureE_roQuery_exprExtra_eq_zero
  qEncBundle32OkPureE_exprFitsW)
export HaltedPrefixGuardedDefs (
  guardPurePrefixRed2 haltedPurePrefixRed2Guarded guardPurePrefixRed2_handlePre_cost_le
  guardPurePrefixRed2_handlePost_cost_le guardPurePrefixRed2_size_le)
export HaltedPrefixGuardedDefs (
  guardPurePrefixRed2_nodes_le haltedPurePrefixRed2Guarded_opSize_le_cap
  haltedPurePrefixRed2Guarded_queriesIn_active haltedPurePrefixRed2Guarded_size_and_nodes_le
  bhE2ECostBudget_ge_qTot)
export HaltedPrefixGuardedDefs (
  bhE2ECostBudgetByKindN_ge_counts haltedPurePrefixRed2Guarded_totalCost_le
  haltedPurePrefixRed2Guarded_perKind_cost_le)

export HaltedPrefixGuardedQb (
  haltedPurePrefixRed2Guarded_modelCls_bounds haltedPurePrefixRed2Guarded_eval2_sess_isQueryBoundP)

export HaltedPrefixGuardedBaseKeysKi (BaseKeysInv)

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.MainSecurity (AllGameQueriesFit BitCodec RAMMacros RAMSnapshot RAMTransducerMid
  RAMWordWindow TwoStageRAMTransducer)
open _root_.ReductionDsl (GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty atomicPureOps
  atomicSig prefixCtxT)
open CryptoVerification.E2E (bhE2ECostBudgetMin bhIdKeyOf bhKindCounts bhModelSmDefault
  isSmTargetQuery stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG modelCls modelDflt
  prefixStage1 prefixStage2 prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted redsHalted_familyBounded)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval (mem_support_of_mem_support_stageOneAsProbComp)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireBridge)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval2_reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA run_eq_of_implA)
open Computational.Proofs.WordRAM.Compile.TwoStage (simulateQ_wireEval1 simulateQ_wireEval2
  wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (deqOnAnsPred restrictAnsPred
  specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst (eval1_prefixWire_eq_eval1Kernel
  eval2_prefixWire_eq_eval2Kernel exists_joint_run'_of_coup_implA)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (bridgeCompatJ_prefixLift₁
  bridgeCompatJ_prefixLift₂ e2eSessionReSampFn prefixLiftIface prefixWireBij stageOneModelImpl
  stageOne_reSampR2_deq support_stageOne_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest SessHonestAns
  modelSessChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (answersInSInv_capChal capChal capQ_eq_self
  simulateQ_capQ simulateQ_capQ_eq_of_stateful)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (eval1_transport eval2_transport)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling.Internal
  (guardOrigPrefixRed2 guardOrigPrefixRed2_eval1_and_eval2_eq
    guardOrig_withCodec2Sat_reSampR2_eval1_and_eval2 guardPure_liftPureRed2_eval1_and_eval2_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedQb.Internal
  (isQueryBoundP_simulateQ_of_imp isQueryBoundP_single_query)

section GuardedQueryBoundsAndSim

private theorem run'_lift_stateless {ι ιx : Type} {spec₀ : OracleSpec ι} {specX : OracleSpec ιx}
    (implX : QueryImpl spec₀ (OracleComp specX)) {α : Type} (X : OracleComp spec₀ α) :
    (simulateQ (fun q => StateT.lift (implX q) :
      QueryImpl spec₀ (StateT Unit (OracleComp specX))) X).run' () = simulateQ implX X := by
  have hrun : (simulateQ (fun q => StateT.lift (implX q) :
      QueryImpl spec₀ (StateT Unit (OracleComp specX))) X).run () =
      (fun a => (a, ())) <$> simulateQ implX X := by
    induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q kX ih =>
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, StateT.run_lift, bind_assoc,
        pure_bind, ih, map_bind]
  rw [StateT.run'_eq, hrun, Functor.map_map]; exact id_map _

private theorem answersInSInv_stateless {S₀ : Sig} {ι ιx : Type} {T : OracleSpec ι}
    {J : Iface S₀ T} {A : AnsPred J} {specX : OracleSpec ιx}
    (implX : QueryImpl T (OracleComp specX))
    (himplX : ∀ g z u, u ∈ support (implX (J.enc g z)) → A g z (J.dec g z u)) :
    AnswersInSInv ((fun q => StateT.lift (implX q) :
        QueryImpl T (StateT Unit (OracleComp specX))) ∘ₛ wireBridge J)
      A (fun _ => True) := by
  refine ⟨fun _ _ _ _ _ => trivial, fun g z _ _ p hp => ⟨?_, trivial⟩⟩
  change p ∈ support ((simulateQ (fun q => StateT.lift (implX q) :
      QueryImpl T (StateT Unit (OracleComp specX)))
    (J.dec g z <$> (liftM (T.query (J.enc g z)) : OracleComp T _))).run ()) at hp
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at hp
  obtain ⟨⟨u, ⟨⟩⟩, hu, rfl⟩ := hp
  change (u, ()) ∈ support ((StateT.lift (implX (J.enc g z)) :
    StateT Unit (OracleComp specX) _).run ()) at hu
  rw [StateT.run_lift, mem_support_bind_iff] at hu
  obtain ⟨u', hu', hPure⟩ := hu
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hPure
  obtain ⟨rfl, -⟩ := hPure; exact himplX g z u hu'

private theorem eval1_isSmTargetQuery_zero {Pt : Type} {ℓ qTot : ℕ}
    {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R0 : TwoStageCostedReduction O I G Cd .unit .unit .bool ch rIn2 out)
    (hU : ∀ m', (I.fwdU m').IsQueryBoundP (isSmTargetQuery ℓ) 0)
    (hq1 : R0.init.queries (fun _ => 1) (fun _ => 0) +
      R0.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R0.chDone.queries (fun _ => 1) (fun _ => 0) = 0)
    (B_A : OracleComp (unifSpec + G) Bool) :
    IsQueryBoundP (R0.eval1 (fun _ => B_A) () qTot false) (isSmTargetQuery ℓ) 0 := by
  have hi : R0.init.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
  have hp : R0.handlePre.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
  have hd : R0.chDone.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
  exact (TwoStageCostedReduction.eval1_queryBound R0 (isSmTargetQuery ℓ)
    (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) hU (fun _ => B_A) () qTot false).mono
    (by rw [hi, hp, hd]; simp)

private def chalPredB (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (j : Fin 2) :
    (unifSpec + specAnsPred (MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)).Domain → Bool :=
  Sum.elim (fun _ => false) (modelSessChalPreds ℓ Pt j)

private theorem restrict_step_qb0 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (j : Fin 2)
    (q : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Domain)
    (hqf : modelCls ℓ Pt (SessG ℓ).Domain j q ≠ true) :
    IsQueryBoundP (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) q)
      (fun q => chalPredB ℓ Pt j q = true) 0 := by
  rcases q with u | (pq | sq)
  · exact isQueryBoundP_single_query _ (Sum.inl u) 0 (by intro h; cases h)
  · simp only [restrictAnsPred, isQueryBoundP_map_iff]
    exact isQueryBoundP_single_query _ (Sum.inr (Sum.inl pq)) 0
      (fun h => by fin_cases j <;> simp_all [modelCls, chalPredB, modelSessChalPreds])
  · simp only [restrictAnsPred, isQueryBoundP_map_iff]
    exact isQueryBoundP_single_query _ (Sum.inr (Sum.inr sq)) 0
      (fun h => by fin_cases j <;> simp_all [modelCls, chalPredB, modelSessChalPreds])

private theorem restrict_step_qb1 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (j : Fin 2)
    (q : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Domain)
    (hqt : modelCls ℓ Pt (SessG ℓ).Domain j q = true) :
    IsQueryBoundP (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) q)
      (fun q => chalPredB ℓ Pt j q = true) 1 := by
  rcases q with u | (pq | sq)
  · simp [modelCls] at hqt
  · simp only [restrictAnsPred, isQueryBoundP_map_iff]
    exact isQueryBoundP_single_query _ (Sum.inr (Sum.inl pq)) 1 (fun _ => Nat.zero_lt_one)
  · simp only [restrictAnsPred, isQueryBoundP_map_iff]
    exact isQueryBoundP_single_query _ (Sum.inr (Sum.inr sq)) 1 (fun _ => Nat.zero_lt_one)

private theorem reSamp_guardOrig_stage1_queries {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : _root_.SignalPqxdh.Primitives} {C : _root_.CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt))
    (R0 : TwoStageCostedReduction (_root_.ReductionDsl.atomicE2EOps ℓ P C K decT encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt)
      (BhG S ℓ) (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (h0 : R0.init.queries (fun _ => 1) (fun _ => 0) +
      R0.handlePre.queries (fun _ => 1) (fun _ => 0) +
      R0.chDone.queries (fun _ => 1) (fun _ => 0) = 0) :
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl R0
    (reSampR2 f Rg).init.queries (fun _ => 1) (fun _ => 0) +
      (reSampR2 f Rg).handlePre.queries (fun _ => 1) (fun _ => 0) +
      (reSampR2 f Rg).chDone.queries (fun _ => 1) (fun _ => 0) = 0 := by
  intro Rg
  have h1 := queries_reSampC f (fun _ => 1) (fun _ => 0) Rg.init
  have h2 := queries_reSampC f (fun _ => 1) (fun _ => 0) Rg.handlePre
  have h3 := queries_reSampC f (fun _ => 1) (fun _ => 0) Rg.chDone
  dsimp only [reSampR2]
  erw [h1, h2, h3]
  dsimp only [Rg, guardOrigPrefixRed2, _root_.ReductionDsl.Comp.queries]
  rw [Nat.max_zero]; exact h0

/-- Complete 2-stage semantic closer for `haltedPurePrefixRed2Guarded`: discharges both uncapped
`IsQueryBoundP` `![0, c]` / `![qs k, c]` obligations and the explicit `ProbComp` joint coupling
`J_prob` against `reSampR2 (e2eSessionReSampFn …) (Re.prefixRed k)`. -/
theorem haltedPrefixGuardedKernel_qb_and_joint {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP_args.P)
    (qep w n : ℕ) (hw : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (R : TwoStageRAMTransducer)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP_args w (hwPos hw))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP_args qep w (hwPos hw) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k)
    (s_dflt : Rp'.σ.denote)
    (A : AnsPred (prefixLiftIface ℓ Pt MP_args w (hwPos hw)))
    (RelM : RAMTransducerMid (BhG S ℓ) Bool R.r →
      Mid (BhG S ℓ) Bool Rp'.π.denote Rp'.σ.denote PrefixCtx → Prop)
    (hd : ∀ g z, A g z ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).dec g z
      (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault
        ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).enc g z))))
    (himpl₁ : ∀ g z u,
      u ∈ support (stageOneModelImpl MP_args
        ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).enc g z)) →
        A g z ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).dec g z u))
    (hHonest : ∀ g z u,
      u ∈ support (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)
        ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).enc g z)) →
        A g z ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).dec g z u))
    (hSimHonest : ∀ g z u,
      u ∈ support ((restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ MP_args.sim (SessG ℓ))
        ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).enc g z)) →
        A g z ((prefixLiftIface ℓ Pt MP_args w (hwPos hw)).dec g z u))
    (hK1 :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let J := prefixLiftIface ℓ Pt MP_args w (hwPos hw)
      ∀ oa : OracleComp (unifSpec + BhG S ℓ) Bool,
        BhTargetAdvPerInstanceBounded S oa b qStart qs →
        AllGameQueriesFit (sessionIOBound ℓ qep n) oa →
        Coup (fun p q => p.1 = q.1 ∧ RelM p.2 q.2)
          (simulateQ (liftImpl (implA J A))
            (R.eval1Kernel w RAMMacros.none
              ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J))
              (fun _ => oa) () qTot))
          (simulateQ (liftImpl (implA J A)) (wireEval1 Rp' (fun _ => oa) () qTot false)))
    (hK2 :
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      let J := prefixLiftIface ℓ Pt MP_args w (hwPos hw)
      ∀ mid m, RelM mid m → ∀ flip : Bool,
        simulateQ (implA J A)
            (R.eval2Kernel w RAMMacros.none
              ((prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)) mid flip qTot) =
          simulateQ (implA J A) (wireEval2 Rp' m flip qTot false)) :
    let hw0 := hwPos hw
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let Re := redsHalted (Pt := Pt) S ℓ MP_args.P MP_args.sp.C MP_args.sp.K qep
      MP_args.sp.decT MP_args.sp.encT b qStart qDR qInst
    (∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S oa b qStart qs →
      AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO oa →
      (∀ j : Fin 2,
        IsQueryBoundP
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot))
          (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
          (![0, c] j)) ∧
      (∀ p ∈ support
          (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot)),
        ∀ (flip : Bool) (j : Fin 2),
          IsQueryBoundP
            (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
              (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
            (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
            (![qs k, c] j))) ∧
    (∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
      BhTargetAdvPerInstanceBounded S B_A b qStart qs →
      AllGameQueriesFit nIO B_A →
      ∀ flip : Bool,
        let MidT := Mid (BhG S ℓ) Bool (Re.prefixRed k).π.denote (Re.prefixRed k).σ.denote PrefixCtx
        let oa_raw : ProbComp (PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r) :=
          stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A)
        let oa_rs : ProbComp (PrefixCtx × MidT) := stageOneAsProbComp
          ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1
            (fun _ => B_A) () qTot false)
        ∃ J_prob : ProbComp ((PrefixCtx × MidT) × (PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r)),
          Prod.fst <$> J_prob =ᵈ oa_rs ∧
          Prod.snd <$> J_prob =ᵈ oa_raw ∧
          ∀ p ∈ support J_prob,
            p.1.1 = p.2.1 ∧
            deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
              ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2
                p.1.2 flip qTot false)
              (prefixStage2 (S := S) MP_args w qTot c R p.2.2 flip)) := by
  intro hw0 nIO qDR qInst qTot counts c Re
  let J := prefixLiftIface ℓ Pt MP_args w hw0
  let ws' := (prefixWire S ℓ Pt).withBridges (wireBridgeT J) (wireBridgeT J)
  have hMC0 := haltedPurePrefixRed2Guarded_modelCls_bounds S ℓ MP_args qep w hw0 b qStart qs hk
  have hMC1 : ∀ Adv x dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval1 Adv x qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![0, c] j) := by
    rw [hRp']; exact hMC0.1
  have hMC2 : ∀ m y dflt (j : Fin 2),
      IsQueryBoundP (Rp'.eval2 m y qTot dflt)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain j i = true) (![qTot, c] j) := by
    rw [hRp']; exact hMC0.2
  have hEv1W : ∀ oa, R.eval1 w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot =
      simulateQ (wireBridge J) (R.eval1Kernel w RAMMacros.none ws' (fun _ => oa) () qTot) := fun oa => by
    rw [eval1_transport (WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0)) (b₁ := wireBridgeT J)
      (b₂ := wireBridgeT J) (R := R) (wd := w) (M := RAMMacros.none) (w := prefixWire S ℓ Pt)
      (fun q => by rw [bridgeCompatJ_prefixLift₁ ℓ Pt S MP_args w hw0 q, wireBridgeT_toQueryImpl])
      (fun _ => oa) () qTot]
    change simulateQ (wireBridgeT J).toQueryImpl _ = _; rw [wireBridgeT_toQueryImpl]
  have hEv2W : ∀ mid flip, R.eval2 w RAMMacros.none (prefixWire S ℓ Pt) mid flip qTot =
      simulateQ (wireBridge J) (R.eval2Kernel w RAMMacros.none ws' mid flip qTot) := fun mid flip => by
    rw [eval2_transport (WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0)) (b₁ := wireBridgeT J)
      (b₂ := wireBridgeT J) (R := R) (wd := w) (M := RAMMacros.none) (w := prefixWire S ℓ Pt)
      (fun q => by rw [bridgeCompatJ_prefixLift₂ ℓ Pt S MP_args w hw0 q, wireBridgeT_toQueryImpl])
      mid flip qTot]
    change simulateQ (wireBridgeT J).toQueryImpl _ = _; rw [wireBridgeT_toQueryImpl]
  let dfltCtx : PrefixCtx := (bhIdKeyOf [], bhIdKeyOf [], 0)
  let dfltA : PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r := (dfltCtx, .done false (RAMSnapshot.empty R.r))
  let dfltB : PrefixCtx × Mid (BhG S ℓ) Bool Rp'.π.denote Rp'.σ.denote PrefixCtx := (dfltCtx, .done false s_dflt)
  refine ⟨fun oa hBh hAGB => ?_, fun B_A hBh hFit flip => ?_⟩
  · have hFitOa : AllGameQueriesFit nIO oa := by
      have hfit0 := hAGB.2.2; clear hBh hAGB
      induction oa using OracleComp.inductionOn with
      | pure _ => trivial
      | query_bind q _ ih => rcases q with _ | _ <;> [exact fun v => ih v (hfit0 v); exact ⟨hfit0.1, fun v => ih v (hfit0.2 v)⟩]
    let implH := restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ)
    let chalH : QueryImpl _ (StateT Unit _) := fun q => StateT.lift (implH q)
    obtain ⟨Jp, hJp1, hJp2, hJpRel⟩ := exists_joint_run'_of_coup_implA A
      (chalH ∘ₛ wireBridge J) (fun _ => True) (answersInSInv_stateless implH hHonest)
      dfltA dfltB (hK1 oa hBh hFitOa) () trivial
    rw [QueryImpl.simulateQ_compose, run'_lift_stateless, ← hEv1W oa,
      eval1_prefixWire_eq_eval1Kernel S ℓ R] at hJp1
    rw [QueryImpl.simulateQ_compose, run'_lift_stateless, simulateQ_wireEval1] at hJp2
    have hImplH_pres : ∀ (j : Fin 2) {α : Type}
        (X : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α) {m : ℕ},
        IsQueryBoundP X (fun q => modelCls ℓ Pt (SessG ℓ).Domain j q = true) m →
        IsQueryBoundP (simulateQ implH X) (fun q => chalPredB ℓ Pt j q = true) m := fun j _ X _ =>
      isQueryBoundP_simulateQ_of_imp implH _ _ (restrict_step_qb0 j) (restrict_step_qb1 j) X
    refine ⟨fun j => IsQueryBoundP.of_imp (p' := fun q => chalPredB ℓ Pt j q = true)
        (fun q hq => by cases q <;> exact hq) ?_,
      fun p hp flip j => IsQueryBoundP.of_imp (p' := fun q => chalPredB ℓ Pt j q = true)
        (fun q hq => by cases q <;> exact hq) ?_⟩
    · have hUnitEq : Prod.fst <$> simulateQ implH
          (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => oa) () qTot) =
        Prod.fst <$> simulateQ implH (Rp'.eval1 (fun _ => oa) () qTot false) := by
        rw [← hJp1, ← hJp2, Functor.map_map, Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
        exact OracleComp.bind_congr_of_forall_mem_support Jp fun pair hpair => congrArg pure (hJpRel pair hpair).1
      have hBnd := hImplH_pres j _ (hMC1 (fun _ => oa) () false j)
      rwa [← isQueryBoundP_map_iff (f := Prod.fst), ← hUnitEq, isQueryBoundP_map_iff] at hBnd
    · rw [← hJp1, support_map, Set.mem_image] at hp; obtain ⟨pair, hpair, rfl⟩ := hp
      have hPair2Mem : pair.2 ∈ support (simulateQ implH (Rp'.eval1 (fun _ => oa) () qTot false)) := by
        rw [← hJp2, support_map, Set.mem_image]; exact ⟨pair, hpair, rfl⟩
      have hRun2' := congrArg (Prod.fst <$> ·) (run_eq_of_implA A (chalH ∘ₛ wireBridge J)
        (fun _ => True) (answersInSInv_stateless implH hHonest) false
        (hK2 pair.1.2 pair.2.2 (hJpRel pair hpair).2 flip) () trivial)
      change (simulateQ (chalH ∘ₛ wireBridge J) _).run' () = (simulateQ (chalH ∘ₛ wireBridge J) _).run' () at hRun2'
      rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, run'_lift_stateless,
        run'_lift_stateless, simulateQ_wireEval2, ← hEv2W pair.1.2 flip,
        eval2_prefixWire_eq_eval2Kernel S ℓ R] at hRun2'
      rw [hRun2']
      fin_cases j
      · exact haltedPurePrefixRed2Guarded_eval2_sess_isQueryBoundP S ℓ MP_args qep w hw0 b qStart qs
          hk hwInst oa hBh implH _
          (fun q hqf => restrict_step_qb0 0 q (by rw [hqf]; exact Bool.false_ne_true))
          (restrict_step_qb1 0) Rp' hRp' pair.2 hPair2Mem flip
      · exact hImplH_pres 1 _ (hMC2 pair.2.2 flip false 1)
  · intro MidT oa_raw oa_rs
    let ps := modelCls ℓ Pt (SessG ℓ).Domain
    let dflt := modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault
    obtain ⟨Jp, hJp1, hJp2, hJpRel⟩ := exists_joint_run'_of_coup_implA A
      (capChal ps dflt (stageOneModelImpl MP_args) ∘ₛ wireBridge J) (fun _ => True)
      (answersInSInv_capChal ps dflt (stageOneModelImpl MP_args) A hd himpl₁)
      dfltA dfltB (hK1 B_A hBh hFit) ![0, c] trivial
    have hRawEq : oa_raw = Prod.fst <$> Jp := by
      rw [hJp1]; unfold oa_raw stageOneAsProbComp prefixStage1 ModelPrimArgs.run
      rw [← QueryImpl.simulateQ_compose]
      change simulateQ (stageOneModelImpl MP_args) _ = _
      rw [hEv1W B_A, simulateQ_capQ, ← QueryImpl.simulateQ_compose]
    have hJp2' : Prod.snd <$> Jp =
        simulateQ (stageOneModelImpl MP_args) (Rp'.eval1 (fun _ => B_A) () qTot false) := by
      rw [hJp2, QueryImpl.simulateQ_compose, simulateQ_wireEval1, ← simulateQ_capQ,
        capQ_eq_self ps ![0, c] dflt _ (hMC1 (fun _ => B_A) () false)]
    let impl2 := restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ MP_args.sim (SessG ℓ)
    have hEval2_raw : ∀ mRaw mDsl, RelM mRaw mDsl →
        simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ))
          (prefixStage2 (S := S) MP_args w qTot c R mRaw flip) =
        simulateQ impl2 (Rp'.eval2 mDsl flip qTot false) := fun mRaw mDsl hmRel => by
      have hRun2 := run_eq_of_implA A (capChal ps dflt impl2 ∘ₛ wireBridge J) (fun _ => True)
        (answersInSInv_capChal ps dflt impl2 A hd hSimHonest) false (hK2 mRaw mDsl hmRel flip)
        ![qTot, c] trivial
      rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireEval2] at hRun2
      unfold prefixStage2 ModelPrimArgs.run; rw [← QueryImpl.simulateQ_compose]
      change simulateQ impl2 _ = _
      rw [hEv2W mRaw flip, simulateQ_capQ_eq_of_stateful ps ![qTot, c] dflt impl2 _ _ hRun2
        (hMC2 mDsl flip false)]
    subst hRp'
    let Rg := guardOrigPrefixRed2 (S := S) (ℓ := ℓ) rfl rfl (Re.prefixRed k)
    let f := e2eSessionReSampFn ℓ Pt w hw0
    have hSatRg := guardOrig_withCodec2Sat_reSampR2_eval1_and_eval2 (Pt := Pt) S ℓ MP_args.P
      MP_args.sp.C MP_args.sp.K qep MP_args.sp.decT MP_args.sp.encT b qStart qDR qInst k w qTot
      hw0 hwInst (fun _ => B_A) false
    have hOrigRg := guardOrigPrefixRed2_eval1_and_eval2_eq (Pt := Pt) S ℓ MP_args.P
      MP_args.sp.C MP_args.sp.K qep MP_args.sp.decT MP_args.sp.encT hP b qStart qDR qInst k qTot
      (fun _ => B_A) false
    have hComm := guardPure_liftPureRed2_eval1_and_eval2_eq S ℓ MP_args w qTot hw0
      (Re.prefixRed k) (fun _ => B_A) false
    let oa_rs_guard : ProbComp (PrefixCtx × MidT) :=
      stageOneAsProbComp ((reSampR2 f Rg).eval1 (fun _ => B_A) () qTot false)
    let Jp0 : ProbComp ((PrefixCtx × RAMTransducerMid (BhG S ℓ) Bool R.r) × (PrefixCtx × MidT)) := Jp
    let RpG := guardPurePrefixRed2 S ℓ w (Inst2.liftPureRed2 MP_args
      (HaltedInst.withCodec2Sat w (reSampR2 f (Re.prefixRed k))))
    have hRsGuardEq : oa_rs_guard = Prod.snd <$> Jp0 := by
      change oa_rs_guard = Prod.snd <$> Jp
      rw [hJp2']; unfold oa_rs_guard stageOneAsProbComp stageOneModelImpl
      rw [QueryImpl.simulateQ_compose]
      change simulateQ _ _ = simulateQ _ (simulateQ (MP_args.sim (SessG ℓ)) (RpG.eval1 (fun _ => B_A) () qTot false))
      rw [hComm.1, hSatRg.1]
    refine ⟨Prod.swap <$> Jp0, ?_, ?_, ?_⟩
    · rw [Functor.map_map]; change Prod.snd <$> Jp0 =ᵈ oa_rs; rw [← hRsGuardEq]
      refine (stageOne_reSampR2_deq w hw0 Rg (fun _ => B_A) () qTot false).trans ?_
      rw [hOrigRg.1]; exact (stageOne_reSampR2_deq w hw0 (Re.prefixRed k) (fun _ => B_A) () qTot false).symm
    · rw [Functor.map_map]; change Prod.fst <$> Jp =ᵈ oa_raw; rw [← hRawEq]
    · intro p hp; rw [support_map, Set.mem_image] at hp; obtain ⟨⟨pRaw, pDsl⟩, hpJ0, rfl⟩ := hp
      have hRel := hJpRel (pRaw, pDsl) hpJ0
      refine ⟨hRel.1.symm, ?_⟩
      have hpGuardStage1 : pDsl ∈ support oa_rs_guard := by
        rw [hRsGuardEq, support_map, Set.mem_image]; exact ⟨(pRaw, pDsl), hpJ0, rfl⟩
      have hFam := (redsHalted_familyBounded (Pt := Pt) S ℓ MP_args.P MP_args.sp.C
        MP_args.sp.K qep MP_args.sp.decT MP_args.sp.encT b qStart qs).1.2 k hk
      let hU0 := fun m' =>
        (isQueryBoundP_query_iff (spec := unifSpec + SessG ℓ) (isSmTargetQuery ℓ) (.inl m') 0).2
          (by simp [isSmTargetQuery])
      have hpRsGuardRaw : pDsl ∈ support ((reSampR2 f Rg).eval1 (fun _ => B_A) () qTot false) :=
        mem_support_of_mem_support_stageOneAsProbComp _ hpGuardStage1
          (eval1_isSmTargetQuery_zero (reSampR2 f Rg) hU0 (reSamp_guardOrig_stage1_queries f (Re.prefixRed k) hFam.2.2.1) B_A)
      have hpOrigRaw : pDsl ∈ support ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) :=
        mem_support_of_mem_support_stageOneAsProbComp _
          (by have h1 : pDsl ∈ support (stageOneAsProbComp (Rg.eval1 (fun _ => B_A) () qTot false)) := by
                rwa [← support_stageOne_reSampR2 w hw0 Rg (fun _ => B_A) () qTot false]
              rwa [hOrigRg.1] at h1)
          (eval1_isSmTargetQuery_zero (Re.prefixRed k) hU0 hFam.2.2.1 B_A)
      refine (deqOnAnsPred.of_advEq (SessHonestAns ℓ)
        (eval2_reSampR2 f (atomicSampR_deq w hw0) (Re.prefixRed k) pDsl.2 flip qTot false)).trans ?_
      rw [← hOrigRg.2 pDsl hpOrigRaw flip]
      refine (deqOnAnsPred.of_advEq (SessHonestAns ℓ)
        (eval2_reSampR2 f (atomicSampR_deq w hw0) Rg pDsl.2 flip qTot false).symm).trans ?_
      unfold deqOnAnsPred; dsimp only [Prod.swap]
      rw [hEval2_raw pRaw.2 pDsl.2 hRel.2]; unfold impl2; rw [QueryImpl.simulateQ_compose]
      change DEqS _ (simulateQ _ ((reSampR2 f Rg).eval2 pDsl.2 flip qTot false))
        (simulateQ _ (simulateQ (MP_args.sim (SessG ℓ)) (RpG.eval2 pDsl.2 flip qTot false)))
      rw [hComm.2 pDsl.2 flip, hSatRg.2 pDsl hpRsGuardRaw flip]; exact DEqS.refl _

end GuardedQueryBoundsAndSim

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
