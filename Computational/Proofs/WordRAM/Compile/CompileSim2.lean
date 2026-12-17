/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import (ExtOKOn, compOpsB, compOps_of_compOpsB, compileComp_okOn)

/-!
# Packaged 2-stage simulation theorem (`compile_sim2`)

Untrusted. Packages the 2-stage `TwoStageCostedReduction` compiler (`CompileRed2.compileRed2` and
`CompileCodec2.compileCodec2`) at `B = 35` (`w ≤ 192`) into `compile_sim235` (plus `n`-uniform
`compile_sim2_atN35`, `compile_sim2_uniform35`, and `compile_sim2_codec35`). Trimmed port: the
`B = 28` (`w ≤ 154`) time bounds and packaged `compile_sim2*` deliverables are dropped.

* §1 **Guarded (`OptionT`) 2-stage simulation & target-guard elimination**: `AnswersInOpt`,
  coupling transport `coup_opt_of_implA`, `twoStage_eval_eq_optN`, `twoStage_bind_eq_optN`,
  `compileRed2_bind_eq_optN`, Stage-2 `YOK`-conditioned `RedHoles2NY`, and target-level
  `tGuard_elim_stateless` / `tGuard_elim_stateful`.
* §2 **Fuel-independence & `n`-uniform 6-fuel updates**: `PhaseCodeSameProg`, `RedCode2SameProg`,
  `RAMFuels2`, `withFuels2`, `compiledFuels2` (zeroing `tPre` at `q₁ = 0` and `tPost` at `q₂ = 0`),
  and `codecRC2_sameProg`.
* §3 **Word window & phase overhead**: `ramWordWindow`, `phaseOverhead`, and
  `fuels2_bits_le_of_ramWidthOK`.
* §4 **6-phase description-length & `ramDesc` / `< 2^63` / `< 2^64` bounds**: `CodecLayoutOK2`,
  `SimDescCaps2`, `compileRed2_descBits_add_le_ramDesc`, `compileRed2_descBits_le_ramDesc`, and
  `w ≤ 192` advice-budget corollaries.
* §5 **Parametric-`B` and `B = 35` (`w ≤ 192`) variants**: `compileRed2B` / `compileRed235`,
  `compileCodec2B` / `compileCodec235`, `RedHoles2NB` / `RedHoles2N35`, `RedHoles2NYB` /
  `RedHoles2NY35`, `CodecHoles2NB` / `CodecHoles2N35`, `CodecHoles2NYB` / `CodecHoles2NY35`, and
  `compile_sim235` (`compile_sim2_35`), `compile_sim2_atN35`, `compile_sim2_uniform35`,
  `compile_sim2_codec35`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileSim2

open _root_.MainSecurity (BitCodec RAMProgram RAMMacros RAMSnapshot GameWireCodec WireCodec
  TwoStageRAMTransducer TwoStageWireSpec RAMTransducerMid runRAMHandleLoop runRAMStage1Loop
  evalRAMPhase wordBits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec TwoStageCostedReduction Mid)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval wireBridge
  AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup optionT_bind_congr liftImpl
  simulateQ_liftImpl runRAMHandleLoop_inl map_some_inj)
open Computational.Proofs.WordRAM.Compile.Transducer (phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP DesSerOKG phaseOKG_of_genOKC
  phaseOKG_coup desSerOK_handle_gsupp)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.StatefulChal (wireSpecA queryA implA answersIn_implA
  map_inj_of_leftInv)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC ExtOKC compLen compReq CompXB
  compileComp GenOKC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax WidthOK LayoutOK InOK DesOK SerOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseFuel compilePhase
  phaseOK_of_genOKC DesSerOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC desSerOK_init)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (RAMFuels2 withFuels2 compiledFuels2
  RedCode2SameProg red2OpW CodecLayoutOK2)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel wireEval1 wireEval2
  simulateQ_wireEval1 simulateQ_wireEval2 runRAMStage1Loop_pure runRAMStage1Loop_inl
  runRAMStage1Loop_inr_zero mkTwoStage)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdPC resPC fin2PC prePC
  desSerOKG_of_V codecRC2 Inv1N Inv2N InvPN)
open OracleComp OracleSpec

/-! ## 1. Guarded (`OptionT`) 2-stage simulation and target-guard elimination -/

section Guarded

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

export Computational.Proofs.WordRAM.Compile.CompileSim (AnswersInOpt tGuard
  TargetQueriesWithin TargetAnswersInSInvQ AllGameQueries)

theorem answersInOpt_liftImpl {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec')) (A : AnsPred I)
    (hA : AnswersIn impl A) : AnswersInOpt (liftImpl impl) A :=
  CompileSim.answersInOpt_liftImpl impl A hA

theorem answersInOpt_comp_wireBridge {ι' : Type} {spec' : OracleSpec ι'}
    (gchal : QueryImpl T (OptionT (OracleComp spec'))) (A : AnsPred I)
    (h : ∀ (g : I.Tag) (x : (I.dom g).denote) (u : T (I.enc g x)),
      some u ∈ support (gchal (I.enc g x)).run → A g x (I.dec g x u)) :
    AnswersInOpt (gchal ∘ₛ wireBridge I) A :=
  CompileSim.answersInOpt_comp_wireBridge gchal A h

open Classical in
theorem run_simulateQ_tGuard (T : OracleSpec ι) (AT : ∀ i : ι, T i → Prop) {α : Type}
    (i : ι) (mx : T i → OracleComp T α) :
    (simulateQ (tGuard T AT) (liftM (T.query i) >>= mx)).run =
      liftM (T.query i) >>= fun u =>
        if AT i u then (simulateQ (tGuard T AT) (mx u)).run else pure none :=
  CompileSim.run_simulateQ_tGuard T AT i mx

open Classical in
theorem simulateQ_tGuard_run_qinv {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec')))
    (QT : ι → Prop) (wtT : ι → Nat) (AT : ∀ i : ι, T i → Prop) (Inv : Nat → σ → Prop)
    (hA : TargetAnswersInSInvQ chal QT wtT AT Inv)
    {α : Type} (oa : OracleComp T α) {rem : Nat}
    (hQ : TargetQueriesWithin T QT wtT (simulateQ (tGuard T AT) oa).run rem)
    (s : σ) (hs : Inv rem s) :
    (simulateQ chal (simulateQ (tGuard T AT) oa).run).run s =
      (fun p => (some p.1, p.2)) <$> (simulateQ chal oa).run s :=
  CompileSim.simulateQ_tGuard_run_qinv chal QT wtT AT Inv hA oa hQ s hs

theorem tGuard_elim_stateful {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec')))
    (QT : ι → Prop) (wtT : ι → Nat) (AT : ∀ i : ι, T i → Prop) (Inv : Nat → σ → Prop)
    (rem : Nat) (hA : TargetAnswersInSInvQ chal QT wtT AT Inv)
    {α : Type} (d : α) {X Y : OracleComp T α}
    (hEq : simulateQ (tGuard T AT) X = simulateQ (tGuard T AT) Y)
    (hQY : TargetQueriesWithin T QT wtT (simulateQ (tGuard T AT) Y).run rem)
    (s₀ : σ) (hs₀ : Inv rem s₀) :
    (simulateQ chal X).run s₀ = (simulateQ chal Y).run s₀ :=
  CompileSim.tGuard_elim_stateful chal QT wtT AT Inv rem hA d hEq hQY s₀ hs₀

theorem runRAMHandleLoop_zero_tStep {ιG ιW : Type} {G' : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {aOut' : Type} {r : Nat}
    (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep tStep' : ιG → Nat)
    (game : GameWireCodec G') (cAOut : WireCodec aOut')
    (oa : OracleComp (unifSpec + G') aOut') (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W) w M handleP tStep game cAOut oa 0 snap =
      runRAMHandleLoop (W_chal := W) w M handleP tStep' game cAOut oa 0 snap :=
  CompileSim.runRAMHandleLoop_zero_tStep w M handleP tStep tStep' game cAOut oa snap

theorem allGameQueries_true {κ : Type} {G : OracleSpec κ} {α : Type}
    (oa : OracleComp (unifSpec + G) α) :
    AllGameQueries (G := G) (fun _ => True) oa :=
  CompileSim.allGameQueries_true oa

open Classical in
/-- Attach a proof `P y` inside `Option`, turning violations into `none`. -/
@[expose] noncomputable def optAttach {β : Type} (P : β → Prop) : Option β → Option {y : β // P y}
  | none => none
  | some y => if h : P y then some ⟨y, h⟩ else none

/-- Restricted-wire `OptionT` implementation factoring `gd` through `implA I A`. -/
@[expose] noncomputable def gdA {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec'))) (A : AnsPred I) :
    QueryImpl (unifSpec + wireSpecA I A) (OptionT (OracleComp spec'))
  | .inl u => gd (.inl u)
  | .inr ⟨g, x⟩ => OptionT.mk (optAttach (A g x) <$> (gd (.inr ⟨g, x⟩)).run)

open Classical in
/-- `gdA gd A` composes with `implA I A` to recover `gd` whenever `AnswersInOpt gd A`. -/
theorem gdA_comp_implA {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec'))) (A : AnsPred I)
    (hA : AnswersInOpt gd A) :
    gdA gd A ∘ₛ implA I A = gd := by
  funext q
  rcases q with u | ⟨g, x⟩
  · simp [QueryImpl.apply_compose, implA, gdA]
  · have hq : simulateQ (gdA gd A) (queryA I A g x) = gdA gd A (.inr ⟨g, x⟩) :=
      simulateQ_spec_query (impl := gdA gd A) (Sum.inr ⟨g, x⟩)
    simp only [QueryImpl.apply_compose, implA]
    change simulateQ (gdA gd A) (Subtype.val <$> queryA I A g x) = gd (.inr ⟨g, x⟩)
    rw [simulateQ_map, hq]
    apply OptionT.ext
    let r : OracleComp spec' (Option (I.cod g).denote) := (gd (.inr ⟨g, x⟩)).run
    change (Subtype.val <$>
        (OptionT.mk (optAttach (A g x) <$> r) :
          OptionT (OracleComp spec') { y // A g x y })).run = r
    rw [OptionT.run_map, OptionT.run_mk, Functor.map_map, map_eq_bind_pure_comp]
    conv_rhs => rw [← bind_pure r]
    refine bind_congr_of_forall_mem_support _ fun o ho => ?_
    rcases o with _ | y
    · rfl
    · simp [optAttach, hA g x y ho]

/-- Any non-failing output of `simulateQ so oa` lies in `support oa`. -/
theorem support_simulateQ_opt_subset {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (so : QueryImpl spec₁ (OptionT (OracleComp spec₂)))
    {α : Type} (oa : OracleComp spec₁ α) {a : α}
    (ha : some a ∈ support (simulateQ so oa).run) : a ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure b => simpa [OptionT.run_pure] using ha
  | query_bind q mx ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      OptionT.run_bind, Option.elimM, mem_support_bind_iff] at ha
    obtain ⟨_ | u, _, hao⟩ := ha
    · simp at hao
    · rw [mem_support_bind_iff]; exact ⟨u, by simp, ih u hao⟩

/-- Push an `OptionT (OracleComp spec₁)` computation through
`so : QueryImpl spec₁ (OptionT ...)`. -/
@[expose] def simOpt {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (so : QueryImpl spec₁ (OptionT (OracleComp spec₂))) {α : Type}
    (J : OptionT (OracleComp spec₁) α) : OptionT (OracleComp spec₂) α :=
  OptionT.mk (Option.join <$> (simulateQ so J.run).run)

private theorem simOpt_map {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (so : QueryImpl spec₁ (OptionT (OracleComp spec₂))) {α β : Type} (f : α → β)
    (J : OptionT (OracleComp spec₁) α) :
    f <$> simOpt so J = simOpt so (f <$> J) := by
  apply OptionT.ext
  simp only [simOpt, OptionT.run_map, OptionT.run_mk, simulateQ_map, Functor.map_map]
  congr 1; funext o; rcases o with _ | (_ | a) <;> rfl

private theorem simOpt_lift {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (so : QueryImpl spec₁ (OptionT (OracleComp spec₂))) {α : Type} (X : OracleComp spec₁ α) :
    simOpt so (OptionT.lift X) = simulateQ so X := by
  apply OptionT.ext
  have hrl : (OptionT.lift X).run = some <$> X := by simp [OptionT.run_lift, map_eq_bind_pure_comp]
  rw [simOpt, OptionT.run_mk, hrl, simulateQ_map, OptionT.run_map, Functor.map_map]
  conv_rhs => rw [← id_map (simulateQ so X).run]
  congr 1; funext o; cases o <;> rfl

private theorem mem_support_simOpt {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (so : QueryImpl spec₁ (OptionT (OracleComp spec₂))) {α : Type}
    (J : OptionT (OracleComp spec₁) α) {p : α}
    (hp : some p ∈ support (simOpt so J).run) : some p ∈ support J.run := by
  simp only [simOpt, OptionT.run_mk, support_map, Set.mem_image] at hp
  obtain ⟨_ | (_ | p'), hoo, hjoin⟩ := hp <;> simp [Option.join] at hjoin
  subst hjoin; exact support_simulateQ_opt_subset so J.run hoo

/-- **Coupling transport to `OptionT` guards.** Any coupling under `liftImpl (implA I A)` holds
under every `OptionT` implementation `gd` answering inside `A`. -/
theorem coup_opt_of_implA (A : AnsPred I) {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec')))
    (hA : AnswersInOpt gd A) {α β : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y)) :
    Coup Rel (simulateQ gd X) (simulateQ gd Y) := by
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  refine ⟨simOpt (gdA gd A) J, ?_, ?_, fun p hp => hJR p (mem_support_simOpt (gdA gd A) J hp)⟩
  · rw [simOpt_map, hJ1, simOpt_lift, ← QueryImpl.simulateQ_compose, gdA_comp_implA gd A hA]
  · rw [simOpt_map, hJ2, simOpt_lift, ← QueryImpl.simulateQ_compose, gdA_comp_implA gd A hA]

end Guarded

/-! ## 2. Fuel-independence and `n`-uniform 6-fuel updates -/

export Computational.Proofs.WordRAM.Compile.CodeSizeFuel (RAMFuels2 withFuels2 RedCode2SameProg
  CodecLayoutOK2 red2OpW)

/-! ## 3. Word window, phase overhead, and 6-fuel bit bounds -/

section Time

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- Per-phase non-DSL overhead `tPre + tSuf + 1 + xMax` (`phaseFuel 28 pc cm = 28 * cm.cost +
phaseOverhead pc`). -/
@[expose] def phaseOverhead (pc : PhaseCode) : Nat :=
  pc.tPre + pc.tSuf + 1 + pc.xMax

/-- The `max`-combined 6-phase DSL cost is bounded by `R.totalCost q`. -/
theorem dsl_phase_cost_le_totalCost2
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (q : Nat) :
    R.init.cost + q * max R.handlePre.cost R.handlePost.cost +
        max R.chDone.cost R.resume.cost + R.finish.cost ≤
      R.totalCost q := by
  have h1 : max R.handlePre.cost R.handlePost.cost ≤
      max I.uCost (max R.handlePre.cost R.handlePost.cost + C.codecCost) :=
    (Nat.le_add_right _ _).trans (Nat.le_max_right _ _)
  have h2 : q * max R.handlePre.cost R.handlePost.cost ≤
      q * max I.uCost (max R.handlePre.cost R.handlePost.cost + C.codecCost) :=
    Nat.mul_le_mul_left q h1
  unfold TwoStageCostedReduction.totalCost
  omega

/-- Exact `phaseOverhead` values of `codecRC2` (`prePC` includes `shift1Code`:
`12 * cc.tS + 27`). -/
theorem codecRC2_phaseOverhead (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) :
    let rc := codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF
    phaseOverhead rc.init = cc.tD + cc.tS + 19 + xI ∧
    phaseOverhead rc.pre = cc.tD + 12 * cc.tS + 27 + xP ∧
    phaseOverhead rc.cd = cc.tD + cc.tS + 15 + xC ∧
    phaseOverhead rc.res = cc.tD + cc.tS + 24 + xR ∧
    phaseOverhead rc.post = cc.tD + cc.tS + 18 + xO ∧
    phaseOverhead rc.fin = cc.tD + cc.tS + 20 + xF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [codecRC2, phaseOverhead, initPC, prePC, cdPC, resPC, handlePC, fin2PC] <;> omega

/-- Closed-form upper bound on `codecRC2`'s `max`-combined `phaseOverhead` (`13 * (q + 1)` codec
multiples + `63 + 27 * q` glue steps + `opX` sum). For
`flatTD = 7 * (n + 1)` and `flatTS = 7 * (n + 1)`,
`(cc.tD + 12 * cc.tS) = 91 * (n + 1)` (`cW = 91 ≤ 1024`, `933` margin). -/
theorem codecRC2_phaseOverhead_le (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF q : Nat) :
    let rc := codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF
    phaseOverhead rc.init + q * max (phaseOverhead rc.pre) (phaseOverhead rc.post) +
        max (phaseOverhead rc.cd) (phaseOverhead rc.res) + phaseOverhead rc.fin ≤
      (q + 3) * cc.tD + (12 * q + 3) * cc.tS + (27 * q + 63) +
        (xI + q * max xP xO + max xC xR + xF) := by
  obtain ⟨hI, hP, hC, hR, hO, hF⟩ :=
    codecRC2_phaseOverhead w E EC R cc FB HB dst xI xP xC xR xO xF
  have hmS : max (cc.tD + 12 * cc.tS + 27 + xP) (cc.tD + cc.tS + 18 + xO) ≤
      cc.tD + 12 * cc.tS + 27 + max xP xO := by omega
  have hqS : q * max (phaseOverhead (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).pre)
        (phaseOverhead (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF).post) ≤
      q * (cc.tD + 12 * cc.tS + 27 + max xP xO) := by
    rw [hP, hO]; exact Nat.mul_le_mul_left q hmS
  have hmM : max (cc.tD + cc.tS + 15 + xC) (cc.tD + cc.tS + 24 + xR) ≤
      cc.tD + cc.tS + 24 + max xC xR := by omega
  dsimp only
  rw [hI, hC, hR, hF]
  nlinarith

end Time

/-! ## 4. Parametric-`B` and `B = 35` (`w ≤ 192`) 2-stage simulation (`*B` / `*35`) -/

section PackagedB35

open Computational.Proofs.WordRAM.Compile.TwoStage (wireRunFuel wireRunFuel_pure wireRunFuel_inl
  wireRunFuel_inr_zero wireRunFuel_inr_succ wireRun1 wireRun1_pure wireRun1_inl wireRun1_inr_zero
  wireRun1_inr_succ wireChDone runRAMHandleLoop_pure' runRAMHandleLoop_inl'
  runRAMHandleLoop_inr_zero runRAMHandleLoop_inr_succ runRAMStage1Loop_inr_succ
  optionT_lift_inj' optionT_lift_bind)
open Computational.Proofs.WordRAM.Compile.StatefulChal (run_eq_of_implA)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- **The compiled two-stage transducer** of `R` at word size `w` and body multiplier `B`. -/
@[expose] def compileRed2B (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2) :
    TwoStageRAMTransducer :=
  mkTwoStage (compilePhase w E EC rc.init R.init) (compilePhase w E EC rc.pre R.handlePre)
    (compilePhase w E EC rc.cd R.chDone) (compilePhase w E EC rc.res R.resume)
    (compilePhase w E EC rc.post R.handlePost) (compilePhase w E EC rc.fin R.finish)
    (phaseFuel B rc.init R.init) (phaseFuel B rc.pre R.handlePre) (phaseFuel B rc.cd R.chDone)
    (phaseFuel B rc.res R.resume) (phaseFuel B rc.post R.handlePost)
    (phaseFuel B rc.fin R.finish)

/-- **`B = 35` compiled two-stage transducer** (covers `CompMapM` / `CompConsumeFirst` and
`w ≤ 192`). -/
abbrev compileRed235 (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2) :
    TwoStageRAMTransducer :=
  compileRed2B 35 w E EC R rc

theorem compileRed2B_tInit (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2) :
    (compileRed2B B w E EC R rc).tInit =
      rc.init.tPre + (B * R.init.cost + rc.init.xMax) + rc.init.tSuf + 1 := rfl

theorem compileRed2B_tPre (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2) :
    (compileRed2B B w E EC R rc).tPre =
      rc.pre.tPre + (B * R.handlePre.cost + rc.pre.xMax) + rc.pre.tSuf + 1 := rfl

theorem compileRed2B_tCD (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2) :
    (compileRed2B B w E EC R rc).tCD =
      rc.cd.tPre + (B * R.chDone.cost + rc.cd.xMax) + rc.cd.tSuf + 1 := rfl

theorem compileRed2B_tRes (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2) :
    (compileRed2B B w E EC R rc).tRes =
      rc.res.tPre + (B * R.resume.cost + rc.res.xMax) + rc.res.tSuf + 1 := rfl

theorem compileRed2B_tPost (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2) :
    (compileRed2B B w E EC R rc).tPost =
      rc.post.tPre + (B * R.handlePost.cost + rc.post.xMax) + rc.post.tSuf + 1 := rfl

theorem compileRed2B_tFin (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2) :
    (compileRed2B B w E EC R rc).tFin =
      rc.fin.tPre + (B * R.finish.cost + rc.fin.xMax) + rc.fin.tSuf + 1 := rfl

structure ReachOK2QY (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Ans : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) : Prop where
  rInit : ∀ v ∈ gsupp I Ans (wireEval R.init (.cons x .nil)), Reach1 q₁ v.2
  rPre : ∀ n s, n < q₁ → Reach1 (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I Ans (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
      Sum.elim (fun u => Reach1 n u.2) (fun u => ReachP u.2.1 u.2.2) v
  rCD : ∀ n s, n ≤ q₁ → Reach1 n s → Reach2 q₂ s
  rRes : ∀ pv s, ReachP pv s → ∀ y, YOK y →
    ∀ v ∈ gsupp I Ans (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 q₂ v.2
  rPost : ∀ n s, n < q₂ → Reach2 (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I Ans (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 n v.2

section HolesB35

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Per-program compile correctness (`RedGenOK`).** For each of the six programs of `R`, every
extra-time derivation `CompXB A E EC cm X` yields `GenOKC` for `compileComp w E EC cm`. This is the
only consequence of `ExtOKC` used by the `B`-parametric holes, and unlike `ExtOKC` it can be
discharged per program (e.g. tag-relativized via `CompCompileOn.asmCompileComp_ok_on`). -/
structure RedGenOK (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : ∀ {X}, CompXB A E EC R.init X →
    GenOKC w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) X
      R.init
  handlePre : ∀ {X}, CompXB A E EC R.handlePre X →
    GenOKC w M enc A B (compileComp w E EC R.handlePre) (compLen E EC R.handlePre)
      (compReq E EC R.handlePre) X R.handlePre
  chDone : ∀ {X}, CompXB A E EC R.chDone X →
    GenOKC w M enc A B (compileComp w E EC R.chDone) (compLen E EC R.chDone)
      (compReq E EC R.chDone) X R.chDone
  resume : ∀ {X}, CompXB A E EC R.resume X →
    GenOKC w M enc A B (compileComp w E EC R.resume) (compLen E EC R.resume)
      (compReq E EC R.resume) X R.resume
  handlePost : ∀ {X}, CompXB A E EC R.handlePost X →
    GenOKC w M enc A B (compileComp w E EC R.handlePost) (compLen E EC R.handlePost)
      (compReq E EC R.handlePost) X R.handlePost
  finish : ∀ {X}, CompXB A E EC R.finish X →
    GenOKC w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish)
      (compReq E EC R.finish) X R.finish

/-- **`B`-parametric named holes of `compileRed2B` with game-query guard `Q_in` and Stage-2 input
guard `YOK`.** -/
structure RedHoles2NYB (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) : Prop where
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK B w M enc A E EC R
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ rc.init.xMax
  xPre : ∃ X, CompXB A E EC R.handlePre X ∧ ∀ n t snap s, Q_in t → n < q₁ → Inv1 (n + 1) snap s →
    Reach1 (n + 1) s → X (.cons s (.cons (Cd.qenc t) .nil)) ≤ rc.pre.xMax
  xCD : ∃ X, CompXB A E EC R.chDone X ∧ ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
    X (.cons s (.cons b .nil)) ≤ rc.cd.xMax
  xRes : ∃ X, CompXB A E EC R.resume X ∧ ∀ snap pv s y, YOK y → InvP snap pv s → ReachP pv s →
    X (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax
  xPost : ∃ X, CompXB A E EC R.handlePost X ∧ ∀ n t snap s, Q_in t → n < q₂ →
    Inv2 (n + 1) snap s → Reach2 (n + 1) s →
    X (.cons s (.cons (Cd.qenc t) .nil)) ≤ rc.post.xMax
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s →
    Reach2 n s → X (.cons s (.cons b (.cons y .nil)) ) ≤ rc.fin.xMax
  reqInit : compReq E EC R.init ≤ rc.init.room
  reqPre : compReq E EC R.handlePre ≤ rc.pre.room
  reqCD : compReq E EC R.chDone ≤ rc.cd.room
  reqRes : compReq E EC R.resume ≤ rc.res.room
  reqPost : compReq E EC R.handlePost ≤ rc.post.room
  reqFin : compReq E EC R.finish ≤ rc.fin.room
  dsInit : DesSerOK I w M enc rc.init (compilePhase w E EC rc.init R.init) (compLen E EC R.init)
    (B * R.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)
    (.prod aIn R.σ) (.cons x .nil : Env [rIn]) id
    (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
      ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 q₁ p.2 q.2)
  dsPre : ∀ n t snap s, Q_in t → n < q₁ → Inv1 (n + 1) snap s → Reach1 (n + 1) s →
    DesSerOKG I w M enc A rc.pre (compilePhase w E EC rc.pre R.handlePre)
      (compLen E EC R.handlePre) (B * R.handlePre.cost + rc.pre.xMax) snap (ws.game.encQ t)
      R.handlePre (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q]) id
      (PreRel R t ws.game ws.cCh (Inv1 n) InvP)
  dsCD : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
    DesSerOKG I w M enc A rc.cd (compilePhase w E EC rc.cd R.chDone) (compLen E EC R.chDone)
      (B * R.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode b) R.chDone
      (.cons s (.cons b .nil) : Env [R.σ, aOut]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
        ws.cCh.decodeOut p.1 = c ∧ Inv2 q₂ p.2 s)
  dsRes : ∀ snap pv s (t : κ) y, Q_in t → YOK y → InvP snap pv s → ReachP pv s →
    DesSerOKG I w M enc A rc.res (compilePhase w E EC rc.res R.resume) (compLen E EC R.resume)
      (B * R.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) R.resume
      (.cons s (.cons pv (.cons y .nil)) : Env [R.σ, R.π, rIn2]) (fun p => (Cd.rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
        ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2)
  dsPost : ∀ n t snap s, Q_in t → n < q₂ → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
    DesSerOKG I w M enc A rc.post (compilePhase w E EC rc.post R.handlePost)
      (compLen E EC R.handlePost) (B * R.handlePost.cost + rc.post.xMax) snap (ws.game.encQ t)
      R.handlePost (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q])
      (fun p => (Cd.rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
        ws.game.decR t p.1 = q.1 ∧ Inv2 n p.2 q.2)
  dsFin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
    DesSerOKG I w M enc A rc.fin (compilePhase w E EC rc.fin R.finish) (compLen E EC R.finish)
      (B * R.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode b ++ ws.cIn₂.encode y) R.finish
      (.cons s (.cons b (.cons y .nil)) : Env [R.σ, aOut, rIn2]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsPre : ∀ n t snap s, Q_in t → n < q₁ → Inv1 (n + 1) snap s → Reach1 (n + 1) s →
    compFitsW w enc A R.handlePre (.cons s (.cons (Cd.qenc t) .nil))
  fitsCD : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
    compFitsW w enc A R.chDone (.cons s (.cons b .nil))
  fitsRes : ∀ snap pv s y, YOK y → InvP snap pv s → ReachP pv s →
    compFitsW w enc A R.resume (.cons s (.cons pv (.cons y .nil)))
  fitsPost : ∀ n t snap s, Q_in t → n < q₂ → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
    compFitsW w enc A R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
  fitsFin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
    compFitsW w enc A R.finish (.cons s (.cons b (.cons y .nil)))
  reach : ReachOK2QY R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x

@[expose] def MidRelQ {r : Nat} (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Q_in : G.Domain → Prop)
    (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop) :
    RAMTransducerMid G aOut.denote r → Mid G aOut.denote R.π.denote R.σ.denote ch.denote → Prop
  | .done b snap, .done b' s => b = b' ∧ Inv2 snap s
  | .paused t snap k, .paused t' _ pv s k' =>
      t = t' ∧ HEq k k' ∧ InvP snap pv s ∧ Q_in t ∧ ∀ ans, AllGameQueries Q_in (k ans)
  | _, _ => False

@[expose] def Stage1RelQ {r : Nat} (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Q_in : G.Domain → Prop)
    (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop)
    (p : ch.denote × RAMTransducerMid G aOut.denote r)
    (q : ch.denote × Mid G aOut.denote R.π.denote R.σ.denote ch.denote) : Prop :=
  p.1 = q.1 ∧ MidRelQ R Q_in Inv2 InvP p.2 q.2

/-- Fuelled handle loop coupling conditioned on `AllGameQueries Q_in oa`. -/
theorem runRAMHandleLoop_coupNQ {r : Nat} (w : Nat) (M : RAMMacros) (game : GameWireCodec G)
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp D)))
    (Q_in : G.Domain → Prop) {σ : Ty S} (h : Comp O I [σ, Cd.Q] (.prod Cd.R σ))
    (hP : RAMProgram r) (tStep : Nat) {α : Type} (cA : WireCodec α)
    (Inv : Nat → RAMSnapshot r → σ.denote → Prop) (N : Nat)
    (hstep : ∀ n t snap s, Q_in t → n < N → Inv (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G.Range t × σ.denote) =>
          game.decR t p.1 = q.1 ∧ Inv n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M hP tStep snap (game.encQ t)))
        (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$>
          wireEval h (.cons s (.cons (Cd.qenc t) .nil)))))
    (oa : OracleComp (unifSpec + G) α) (hq : AllGameQueries Q_in oa) :
    ∀ (n : Nat) (snap : RAMSnapshot r) (s : σ.denote), n ≤ N → Inv n snap s →
      Coup (fun (p : α × RAMSnapshot r) (q : α × σ.denote) => p.1 = q.1 ∧ ∃ m ≤ N, Inv m p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := wireSpec I) w M hP tStep game cA oa n snap))
        (simulateQ gd (wireRunFuel h cA.defaultVal oa n s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s hn hInv
    rw [runRAMHandleLoop_pure', wireRunFuel_pure]
    simp only [simulateQ_pure]
    exact Coup.pure ⟨rfl, n, hn, hInv⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hq
    intro n snap s hn hInv
    rcases q with u | t
    · rw [runRAMHandleLoop_inl', wireRunFuel_inl]
      simp only [simulateQ_bind]
      exact (Coup.refl _).bind fun a b hab => by subst hab; exact ih a (hq a) n snap s hn hInv
    · cases n with
      | zero =>
        rw [runRAMHandleLoop_inr_zero, wireRunFuel_inr_zero]
        simp only [simulateQ_pure]
        exact Coup.pure ⟨rfl, 0, hn, hInv⟩
      | succ n =>
        rw [runRAMHandleLoop_inr_succ, wireRunFuel_inr_succ]
        simp only [simulateQ_bind]
        refine (hstep n t snap s hq.1 (by omega) hInv).bind fun p q hpq => ?_
        rw [hpq.1]
        exact ih q.1 (hq.2 q.1) n p.2 q.2 (by omega) hpq.2

/-- Stage-1 loop coupling conditioned on `AllGameQueries Q_in oa`, preserving `Q_in t` and
`∀ ans, AllGameQueries Q_in (k ans)` into `Stage1RelQ` on pause. -/
theorem runRAMStage1Loop_coupNQ {r : Nat} (w : Nat) (M : RAMMacros) (game : GameWireCodec G)
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp D)))
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Q_in : G.Domain → Prop)
    (hPre cdP : RAMProgram r) (tPre tCD : Nat) (cCh : WireCodec ch.denote)
    (cA : WireCodec aOut.denote)
    (Inv1 : Nat → RAMSnapshot r → R.σ.denote → Prop) (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : RAMSnapshot r → R.π.denote → R.σ.denote → Prop) (N : Nat)
    (hpre : ∀ n t snap s, Q_in t → n < N → Inv1 (n + 1) snap s →
      Coup (PreRel R t game cCh (Inv1 n) InvP)
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M hPre tPre snap (game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))))
    (hcd : ∀ n snap s b, n ≤ N → Inv1 n snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (c : ch.denote) =>
          cCh.decodeOut p.1 = c ∧ Inv2 p.2 s)
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M cdP tCD snap (cA.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))))
    (oa : OracleComp (unifSpec + G) aOut.denote) (hq : AllGameQueries Q_in oa) :
    ∀ (n : Nat) (snap : RAMSnapshot r) (s : R.σ.denote), n ≤ N → Inv1 n snap s →
      Coup (Stage1RelQ R Q_in Inv2 InvP)
        (simulateQ gd (runRAMStage1Loop (W_chal₁ := wireSpec I) w M hPre tPre cdP tCD game cCh cA
          oa n snap))
        (simulateQ gd (wireRun1 R cA.defaultVal oa n s) >>= fun m =>
          simulateQ gd (wireChDone R m)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s hn hInv
    rw [runRAMStage1Loop_pure, wireRun1_pure]
    simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
    exact (hcd n snap s b hn hInv).bind fun p c h => Coup.pure ⟨h.1, rfl, h.2⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hq
    intro n snap s hn hInv
    rcases q with u | t
    · rw [runRAMStage1Loop_inl, wireRun1_inl]
      simp only [simulateQ_bind, bind_assoc]
      exact (Coup.refl _).bind fun a b hab => by subst hab; exact ih a (hq a) n snap s hn hInv
    · cases n with
      | zero =>
        rw [runRAMStage1Loop_inr_zero, wireRun1_inr_zero]
        simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
        exact (hcd 0 snap s _ hn hInv).bind fun p c h => Coup.pure ⟨h.1, rfl, h.2⟩
      | succ n =>
        rw [runRAMStage1Loop_inr_succ, wireRun1_inr_succ]
        simp only [simulateQ_bind, bind_assoc]
        refine (hpre n t snap s hq.1 (by omega) hInv).bind fun p o hpo => ?_
        rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
        · obtain ⟨resp, hp, hdec, hI⟩ := hpo
          rw [hp]
          dsimp only
          rw [hdec]
          exact ih _ (hq.2 _) n p.2 s' (by omega) hI
        · obtain ⟨chBits, hp, hc, hI⟩ := hpo
          rw [hp]
          dsimp only
          simp only [simulateQ_pure, pure_bind, wireChDone]
          exact Coup.pure ⟨hc, rfl, HEq.rfl, hI, hq.1, hq.2⟩

/-- Wire-kernel form of `compileRed2B_eval1_coup_optNQ` (L5): the Stage-1 coupling of the RAM
kernel and the wire-level DSL Stage 1, under any `OptionT` wire implementation `gd` answering
inside `A` (no bridge). Used to transport Stage 1 to stateful (e.g. query-capped) challengers. -/
theorem compileRed2B_eval1Kernel_coup_optNQ {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYB B w M enc A Q_in YOK E EC R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec')))
    (hA₁ : AnswersInOpt gd A)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a)) :
    Coup (Stage1RelQ R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
        (fun snap pv s => InvP snap pv s ∧ ReachP pv s))
      (simulateQ gd ((compileRed2B B w E EC R rc).eval1Kernel w M ws Adv x q₁))
      (simulateQ gd (wireEval1 R Adv x q₁ ws.cAOut.defaultVal)) := by
  obtain ⟨XI, hXI, bXI⟩ := h.xInit
  obtain ⟨XP, hXP, bXP⟩ := h.xPre
  obtain ⟨XC, hXC, bXC⟩ := h.xCD
  have gI := (h.gen hB hw).init hXI
  have gP := (h.gen hB hw).handlePre hXP
  have gC := (h.gen hB hw).chDone hXC
  have hinit : Coup
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ (Inv1 q₁ p.2 q.2 ∧ Reach1 q₁ q.2))
      (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M
        (compileRed2B B w E EC R rc).initP (compileRed2B B w E EC R rc).tInit
        (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)))
      (simulateQ gd (wireEval R.init (.cons x .nil))) := by
    have hI0 := phaseOK_of_genOKC gI rc.init h.reqInit _ _ _ bXI _ _ h.dsInit h.fitsInit
    have hC0 := phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hI0 (implA I A) (answersIn_implA A)
    have hC1 := coup_restrict_map (implA I A) A (answersIn_implA A) _ _ _
      (fun q : aIn.denote × R.σ.denote => Reach1 q₁ q.2) (fun v hv => h.reach.rInit v hv) hC0
    have hm : (fun v : aIn.denote × R.σ.denote => v) = id := rfl
    rw [hm, id_map] at hC1
    exact coup_opt_of_implA A gd hA₁ (hC1.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hpre : ∀ n t snap s, Q_in t → n < q₁ → (Inv1 (n + 1) snap s ∧ Reach1 (n + 1) s) →
      Coup (PreRel R t ws.game ws.cCh (fun sn s' => Inv1 n sn s' ∧ Reach1 n s')
          (fun sn pv s' => InvP sn pv s' ∧ ReachP pv s'))
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M
          (compileRed2B B w E EC R rc).handlePreP (compileRed2B B w E EC R rc).tPre snap
          (ws.game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))) := by
    intro n t snap s ht hn hs
    have hP0 := phaseOKG_of_genOKC gP rc.pre h.reqPre _ _ _ (bXP n t snap s ht hn hs.1 hs.2) _ _
      (h.dsPre n t snap s ht hn hs.1 hs.2) (h.fitsPre n t snap s ht hn hs.1 hs.2)
    have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hP0 (implA I A) (answersIn_implA A)
    have hC1 := coup_restrict_map (implA I A) A (answersIn_implA A) _ _ _
      (Sum.elim (fun u : Cd.R.denote × R.σ.denote => Reach1 n u.2)
        (fun u : ch.denote × R.π.denote × R.σ.denote => ReachP u.2.1 u.2.2))
      (fun v hv => h.reach.rPre n s hn hs.2 t ht v hv) hC0
    have hm : (fun v : (Cd.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote) => v) =
      id := rfl
    rw [hm, id_map] at hC1
    refine coup_opt_of_implA A gd hA₁ (hC1.mono fun p o ho => ?_)
    rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
    · obtain ⟨⟨resp, hp, hdec, hI⟩, hr⟩ := ho; exact ⟨resp, hp, hdec, hI, hr⟩
    · obtain ⟨⟨chBits, hp, hc, hI⟩, hr⟩ := ho; exact ⟨chBits, hp, hc, hI, hr⟩
  have hcd : ∀ n snap s b, n ≤ q₁ → (Inv1 n snap s ∧ Reach1 n s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          ws.cCh.decodeOut p.1 = c ∧ (Inv2 q₂ p.2 s ∧ Reach2 q₂ s))
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M
          (compileRed2B B w E EC R rc).chDoneP (compileRed2B B w E EC R rc).tCD snap
          (ws.cAOut.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))) := by
    intro n snap s b hn hs
    have hCD0 := phaseOKG_of_genOKC gC rc.cd h.reqCD _ _ _ (bXC n snap s b hn hs.1 hs.2) _ _
      (h.dsCD n snap s b hn hs.1 hs.2) (h.fitsCD n snap s b hn hs.1 hs.2)
    have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hCD0 (implA I A) (answersIn_implA A)
    rw [id_map] at hC0
    exact coup_opt_of_implA A gd hA₁ (hC0.mono fun _ _ hq => ⟨hq.1, hq.2, h.reach.rCD n s hn hs.2⟩)
  change Coup (Stage1RelQ R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
        (fun snap pv s => InvP snap pv s ∧ ReachP pv s))
      (simulateQ gd
        (evalRAMPhase (spec := wireSpec I) w M
            (compileRed2B B w E EC R rc).initP (compileRed2B B w E EC R rc).tInit
            (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x) >>= fun p =>
          runRAMStage1Loop (W_chal₁ := wireSpec I) w M
            (compileRed2B B w E EC R rc).handlePreP (compileRed2B B w E EC R rc).tPre
            (compileRed2B B w E EC R rc).chDoneP (compileRed2B B w E EC R rc).tCD
            ws.game ws.cCh ws.cAOut (Adv (ws.cAIn.decodeOut p.1)) q₁ p.2))
      (simulateQ gd (wireEval R.init (.cons x .nil) >>= fun p =>
        wireRun1 R ws.cAOut.defaultVal (Adv p.1) q₁ p.2 >>= fun m =>
        wireChDone R m))
  simp only [simulateQ_bind]
  refine hinit.bind fun p q hpq => ?_
  rw [hpq.1]
  exact runRAMStage1Loop_coupNQ w M ws.game gd R Q_in _ _ _ _ ws.cCh ws.cAOut
    (fun n snap s => Inv1 n snap s ∧ Reach1 n s)
    (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
    (fun snap pv s => InvP snap pv s ∧ ReachP pv s) q₁ hpre hcd (Adv q.1) (hAdv q.1) q₁ p.2 q.2
    le_rfl hpq.2

theorem compileRed2B_eval2_eq_atQY {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYB B w M enc A Q_in YOK E EC R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) (_hbr₂ : ws.bridge₂.toQueryImpl = wireBridge I)
    {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec')))
    (hA : AnswersInOpt gd A)
    (mid : RAMTransducerMid G aOut.denote numRegs)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (hm : MidRelQ R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
      (fun snap pv s => InvP snap pv s ∧ ReachP pv s) mid m)
    (y : rIn2.denote) (hy : YOK y) :
    Coup (· = ·)
      (simulateQ gd ((compileRed2B B w E EC R rc).eval2Kernel w M ws mid y q₂))
      (simulateQ gd (wireEval2 R m y q₂ ws.cAOut.defaultVal)) := by
  obtain ⟨XR, hXR, bXR⟩ := h.xRes
  obtain ⟨XO, hXO, bXO⟩ := h.xPost
  obtain ⟨XF, hXF, bXF⟩ := h.xFin
  have gR := (h.gen hB hw).resume hXR
  have gO := (h.gen hB hw).handlePost hXO
  have gF := (h.gen hB hw).finish hXF
  have hpost : ∀ n t snap s, Q_in t → n < q₂ → (Inv2 (n + 1) snap s ∧ Reach2 (n + 1) s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ (Inv2 n p.2 q.2 ∧ Reach2 n q.2))
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M
          (compileRed2B B w E EC R rc).handlePostP (compileRed2B B w E EC R rc).tPost snap
          (ws.game.encQ t)))
        (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$>
          wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil)))) := by
    intro n t snap s ht hn hs
    have hPO := phaseOKG_of_genOKC gO rc.post h.reqPost _ _ _ (bXO n t snap s ht hn hs.1 hs.2) _ _
      (h.dsPost n t snap s ht hn hs.1 hs.2) (h.fitsPost n t snap s ht hn hs.1 hs.2)
    have hC := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPO (implA I A) (answersIn_implA A)
    have hC' := coup_restrict_map (implA I A) A (answersIn_implA A) _ _ _
      (fun q : G.Range t × R.σ.denote => Reach2 n q.2)
      (fun v hv => h.reach.rPost n s hn hs.2 t ht v hv) hC
    exact coup_opt_of_implA A gd hA (hC'.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hfin : ∀ n snap s b, n ≤ q₂ → (Inv2 n snap s ∧ Reach2 n s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M
          (compileRed2B B w E EC R rc).finishP (compileRed2B B w E EC R rc).tFin snap
          (ws.cAOut.encode b ++ ws.cIn₂.encode y)))
        (simulateQ gd (wireEval R.finish (.cons s (.cons b (.cons y .nil))))) := by
    intro n snap s b hn hs
    have hPF := phaseOKG_of_genOKC gF rc.fin h.reqFin _ _ _ (bXF n snap s b y hy hn hs.1 hs.2) _ _
      (h.dsFin n snap s b y hy hn hs.1 hs.2) (h.fitsFin n snap s b y hy hn hs.1 hs.2)
    have hC := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPF (implA I A) (answersIn_implA A)
    rw [id_map] at hC
    exact coup_opt_of_implA A gd hA hC
  rcases mid with ⟨b, snap⟩ | ⟨t, snap, k⟩ <;> rcases m with ⟨b', s⟩ | ⟨t', c, pv, s, k'⟩ <;>
    simp only [MidRelQ] at hm
  · obtain ⟨rfl, hI⟩ := hm
    simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, simulateQ_bind, simulateQ_pure,
      pure_bind]
    have := (hfin q₂ snap s b le_rfl hI).bind fun p o ho => Coup.pure (R := (· = ·)) ho
    rwa [bind_pure] at this
  · obtain ⟨rfl, hk, hI, ht, hkQ⟩ := hm
    obtain rfl := eq_of_heq hk
    have hPR := phaseOKG_of_genOKC gR rc.res h.reqRes _ _ _ (bXR snap pv s y hy hI.1 hI.2) _ _
      (h.dsRes snap pv s t y ht hy hI.1 hI.2) (h.fitsRes snap pv s y hy hI.1 hI.2)
    have hCR0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPR (implA I A) (answersIn_implA A)
    have hCR1 := coup_restrict_map (implA I A) A (answersIn_implA A) _ _ _
      (fun q : G.Range t × R.σ.denote => Reach2 q₂ q.2)
      (fun v hv => h.reach.rRes pv s hI.2 y hy v hv) hCR0
    have hCR2 : Coup
        (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2 ∧ Reach2 q₂ q.2) _ _ :=
      hCR1.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩
    have hres := coup_opt_of_implA A gd hA hCR2
    simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, simulateQ_bind]
    refine hres.bind fun p q hpq => ?_
    rw [hpq.1]
    refine (runRAMHandleLoop_coupNQ w M ws.game gd Q_in R.handlePost
      (compileRed2B B w E EC R rc).handlePostP (compileRed2B B w E EC R rc).tPost ws.cAOut
      (fun n snap s => Inv2 n snap s ∧ Reach2 n s) q₂ hpost (k q.1) (hkQ q.1) q₂ p.2 q.2 le_rfl
      hpq.2).bind fun p' q' hpq' => ?_
    rw [hpq'.1]
    simp only [simulateQ_pure]
    obtain ⟨m', hm', hI'⟩ := hpq'.2
    have := (hfin m' p'.2 q'.2 q'.1 hm' hI').bind fun p'' o h'' => Coup.pure (R := (· = ·)) h''
    rwa [bind_pure] at this

end HolesB35

/-- Upper bound on the `GRed2RAMBounded` §3.2 `max`-combined 2-stage time cap at body
multiplier `B`. -/
theorem compileRed2B_time_cap_le (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2) (q : Nat) :
    let P := compileRed2B B w E EC R rc
    P.tInit + q * max P.tPre P.tPost + max P.tCD P.tRes + P.tFin ≤
      B * R.totalCost q +
        (phaseOverhead rc.init + q * max (phaseOverhead rc.pre) (phaseOverhead rc.post) +
          max (phaseOverhead rc.cd) (phaseOverhead rc.res) + phaseOverhead rc.fin) := by
  have hadd : ∀ (pc : PhaseCode) c, pc.tPre + (B * c + pc.xMax) + pc.tSuf + 1 = B * c + phaseOverhead pc :=
    fun pc c => by unfold phaseOverhead; omega
  have hmax : ∀ a u b v : Nat, max (B * a + u) (B * b + v) ≤ B * max a b + max u v := fun a u b v =>
    Nat.max_le.2 ⟨Nat.add_le_add (Nat.mul_le_mul_left B (Nat.le_max_left a b)) (Nat.le_max_left u v),
      Nat.add_le_add (Nat.mul_le_mul_left B (Nat.le_max_right a b)) (Nat.le_max_right u v)⟩
  have hS := Nat.mul_le_mul_left q (hmax R.handlePre.cost (phaseOverhead rc.pre) R.handlePost.cost (phaseOverhead rc.post))
  have hM := hmax R.chDone.cost (phaseOverhead rc.cd) R.resume.cost (phaseOverhead rc.res)
  have hd := Nat.mul_le_mul_left B (dsl_phase_cost_le_totalCost2 R q)
  dsimp only; simp only [compileRed2B_tInit, compileRed2B_tPre, compileRed2B_tPost,
    compileRed2B_tCD, compileRed2B_tRes, compileRed2B_tFin, hadd]
  nlinarith

section SimB35

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

end SimB35

end PackagedB35

end Computational.Proofs.WordRAM.Compile.CompileSim2
