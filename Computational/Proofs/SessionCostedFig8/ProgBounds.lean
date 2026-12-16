/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Fig8WeightedParts -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.Bundles -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.ProgSizeBounds -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.ProgBoundsDefs
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.SM.RedCKAPotOK
import Computational.Proofs.ReductionDsl.SM.RedFSPotOK
import Computational.Proofs.ReductionDsl.SM.RedPRNGPrivQepPotOK
import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.ProgramLogic.Unary.HoareTriple
import Computational.Proofs.ReductionDsl.SessionIoFacts
import Computational.Proofs.SessionCostedFig8.CostWEngine
import Computational.Proofs.SessionCostedFig8.DFProgSizeBounds
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Cost Bounds for Atomic Figure 8 Reductions

Proves `GRedBounded` within `ratchetCostBudget` and semantic query bounds for the compiled atomic
Figure 8 reductions of `Bundles.fig8RedsInst`.-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.ProgBounds

open Computational.Proofs.SessionCostedFig8.ProgBoundsDefs (const_le_fig8AtomicStepBound
  linear_le_fig8AtomicStepBound compiled_le_ratchetCostBudget dummy_le_ratchetCostBudget
  ckaOpMacro_cost_le)
open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Ops Iface Expr Comp CostedReduction bits reductionSizeBudget
  AtomicUnifBase atomicSig atomicFig8Ops ckaTargetIface prngTargetIface atomicFig8Ops_sizeHonest
  atomicSamplers_sizeHonest atomicSig_ioCapSound atomicFig8Ops_noTbl bits_le_succ)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey SignalMessageProtoCodec
  maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalSession (ratchetCostBudget GRedBounded)
open Computational.Proofs.SessionCostedFig8.QuerySubsumes (QuerySubsumes)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_succ_le)
open Computational.Proofs.ReductionDsl.Fig8SourceCosts (HooksCostBounded hooksFSC_costBounded_linear
  initCKAEStateC_cost_le initFSEStateC_cost_le implEC_cost_le fig8StepBound thm1_simHandleC_cost_le
  bits_le_bits_qep_add targetsL_bounds v0_cost v1_cost cGsB_cost esG_cost privOutC_cost_le)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (HooksExcessBounded hooksFSC_excessBounded
  initCKAEStateC_excessUB_le initFSEStateC_excessUB_le implEC_excessUB_le smOpC smSampC smQueryC
  ckaOpC ckaSampC ckaQueryC prngQueryC fsQueryC exprExcessUB compExcessUB
  compCostW_le_cost_add_excessUB privOutC_excessUB_le thm1_simInitC_cost_le
  thm1_simInitC_excessUB_le thm1_simHandleC_excessUB_le compExcessUB_ret compExcessUB_sample
  exprExcessUB_v0 exprExcessUB_v1 exprExcessUB_unit exprExcessUB_not exprExcessUB_ite
  exprExcessUB_fst exprExcessUB_snd)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound bits_le_add_one
  compCostW_le_of_parts implEC_compCostW_le_fig8AtomicStepBound redCKAPrivProg_parts_le
  redPRNGPrivProg_parts_le redFSPrivCoinProg_parts_le)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compCostW compilePureAuxRed
  compilePureAuxRed_totalCost_le compilePureAuxRed_totalQueries_le)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed guardRed guardRed_gRedBounded)
open Computational.Proofs.SessionCostedFig8.Bundles (exprSizeW compSizeW smOpS smSampS smQueryS
  ckaOpS ckaSampS ckaQueryS)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded
  bits_B0_le_ratchetCostBudget bits_le_ratchetCostBudget_of_le_linear bits_qep_le_ratchetCostBudget
  bits_zero vSendC_sizeW_le compSizeW_bind compSizeW_ret compSizeW_sample exprSizeW_v0 exprSizeW_v1
  exprSizeW_unit exprSizeW_bool exprSizeW_not exprSizeW_ite exprSizeW_pair exprSizeW_fst
  exprSizeW_snd hooksCKAC_sizeBounded hooksFSC_sizeBounded hooksPRNGC_sizeBounded implEC_sizeW_le
  initCKAEStateC_sizeW_le initFSEStateC_sizeW_le initPRNGEStateC_sizeW_le privOutC_sizeW_le
  size_le_ratchetSizeBudget thm1_simHandleC_sizeW_le thm1_simInitC_sizeW_le)

/-! ## Query-bound lifting helpers -/

private theorem pureRetRed_isQueryBoundP
    {S : Sig} {O : Ops S} {ι κ : Type} {T₀ : OracleSpec.{0, 0} ι}
    {I : Iface S (unifSpec + T₀)} {G : OracleSpec.{0, 0} κ}
    {C : _root_.ReductionDsl.GameCodec S G} {rIn aIn aOut out σ : Ty S}
    (initE : Expr O [rIn] (.prod aIn σ)) (handleE : Expr O [σ, C.Q] (.prod C.R σ))
    (finishE : Expr O [σ, aOut] out)
    {P : (unifSpec + T₀).Domain → Prop} [DecidablePred P]
    (hFwdU : ∀ n, I.fwdU n = liftM (OracleSpec.query (spec := unifSpec + T₀) (.inl n)))
    (hP : ∀ n, ¬ P (.inl n))
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (k : ℕ) :
    (({ σ := σ, init := .ret initE, handle := .ret handleE, finish := .ret finishE } :
        CostedReduction O I G C rIn aIn aOut out).eval A x).IsQueryBoundP P k := by
  let R : CostedReduction O I G C rIn aIn aOut out :=
    { σ := σ, init := .ret initE, handle := .ret handleE, finish := .ret finishE }
  suffices hSim : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (s : σ.denote),
      (((simulateQ (_root_.ReductionDsl.handlerImpl (Comp.ret handleE)) oa).run s) >>= fun bs =>
        pure (finishE.eval (.cons bs.2 (.cons bs.1 .nil)))).IsQueryBoundP P k by
    change (R.eval A x).IsQueryBoundP P k
    unfold CostedReduction.eval
    simp only [R, CostedReduction.impl, Comp.eval, pure_bind]
    exact hSim (A (initE.eval (.cons x .nil)).1) (initE.eval (.cons x .nil)).2
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b => intro s; simp [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
    intro s
    rcases q with n | t
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        StateT.run_bind, StateT.run_lift, _root_.ReductionDsl.handlerImpl, hFwdU,
        map_eq_bind_pure_comp, bind_assoc, pure_bind]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (hP n), fun u => by simpa [hP n] using ih u s⟩
    · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        StateT.run_bind, _root_.ReductionDsl.handlerImpl, Comp.eval, pure_bind]
      exact ih _ _

private theorem guardRed_isQueryBoundP {S : Sig} {O : Ops S} {ι κ : Type}
    {T₀ : OracleSpec.{0, 0} ι} {I : Iface S (unifSpec + T₀)}
    {G : OracleSpec.{0, 0} κ} {C_game : ReductionDsl.GameCodec S G}
    {P : Prop} [Decidable P] {Q : (unifSpec + T₀).Domain → Prop} [DecidablePred Q]
    (R : CostedReduction O I G C_game .unit .unit .bool .bool)
    (dAIn : Expr O [] .unit) (dR : Expr O [] C_game.R) (dOut : Expr O [] .bool)
    (A : Unit → OracleComp (unifSpec + G) Bool) (x : Unit) (qOut : ℕ)
    (hFwdU : ∀ n, I.fwdU n = liftM (OracleSpec.query (spec := unifSpec + T₀) (.inl n)))
    (hQ : ∀ n, ¬ Q (.inl n))
    (hPos : P → (R.eval A x).IsQueryBoundP Q qOut) :
    ((guardRed P R dAIn dR dOut).eval A x).IsQueryBoundP Q qOut := by
  unfold guardRed dummyRed
  split_ifs with hP
  · exact hPos hP
  · exact pureRetRed_isQueryBoundP (C := C_game) (rIn := .unit) (aIn := .unit) (aOut := .bool)
      (out := .bool) (σ := .unit)
      (.pair (Expr.wkClosed dAIn) .unit) (.pair (Expr.wkClosed dR) .unit) (Expr.wkClosed dOut)
      hFwdU hQ A x qOut

/-! ## Secure-messaging reductions -/

section SMParts

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

local syntax:max "sms!" ident : term
local macro_rules
  | `(sms! $f) =>
    `($f (init := init) (send := send) (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt)
      (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ) (stSort := stSort)
      (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins))

private theorem thm1_sim_parts_core (q qep : ℕ) (iOpt : Option ℕ)
    (hiOpt : ∀ i, iOpt = some i → i < qep + 2) {Γf : List _}
    {finC : Comp (CryptoGames.SM.smOps init send receive eqMsg eqCt blank injOK stOK φ)
      (CryptoGames.SM.smIface Key St St₂ Msg Coins RCoins C stSort sampKey sampCoins sampRCoins)
      Γf .bool}
    (hf : compCostW smOpC smSampC smQueryC finC ≤ 50) :
    compCostW smOpC smSampC smQueryC (sms! CryptoGames.SM.simInitC) +
      compCostW smOpC smSampC smQueryC finC + 100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW smOpC smSampC smQueryC (sms! CryptoGames.SM.simHandleC q 3 qep iOpt) + 200000 ≤
      fig8AtomicStepBound q qep := by
  have hi : compCostW smOpC smSampC smQueryC (sms! CryptoGames.SM.simInitC) ≤ 700 :=
    compCostW_le_of_parts thm1_simInitC_cost_le thm1_simInitC_excessUB_le (by omega)
  have hbi : bits (iOpt.getD 0) ≤ bits qep + 5 := by
    cases iOpt with
    | none => simp
    | some i => exact (bits_le_bits_qep_add (x := i) (qep := qep) (by have := hiOpt i rfl; omega)).trans (by omega)
  have hh : compCostW smOpC smSampC smQueryC (sms! CryptoGames.SM.simHandleC q 3 qep iOpt) ≤
      25 * bits qep + 2000 * q + 1017060 :=
    compCostW_le_of_parts (thm1_simHandleC_cost_le q qep iOpt)
      (thm1_simHandleC_excessUB_le q qep iOpt) (by omega)
  refine ⟨(Nat.add_le_add_right (Nat.add_le_add hi hf) 100000).trans
    (const_le_fig8AtomicStepBound (by decide)),
    (Nat.add_le_add_right hh 200000).trans ((le_of_eq (by ring)).trans
      (linear_le_fig8AtomicStepBound (k := 25) (a := 2000) (b := 1215060)
        (q := q) (qep := qep) (by decide) (by decide) (by decide)))⟩

private theorem thm1_sim_size_core (q qep : ℕ) (iOpt : Option ℕ)
    (hiOpt : ∀ i, iOpt = some i → i < qep + 2) (hqep : qep ≤ 4096 * q + 100000000) {Γf : List _}
    {finC : Comp (CryptoGames.SM.smOps init send receive eqMsg eqCt blank injOK stOK φ)
      (CryptoGames.SM.smIface Key St St₂ Msg Coins RCoins C stSort sampKey sampCoins sampRCoins)
      Γf .bool}
    (hf : compSizeW smOpS smSampS smQueryS finC ≤ 50) :
    compSizeW smOpS smSampS smQueryS (sms! CryptoGames.SM.simInitC) +
      compSizeW smOpS smSampS smQueryS (sms! CryptoGames.SM.simHandleC q 3 qep iOpt) +
      compSizeW smOpS smSampS smQueryS finC + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  have hi : compSizeW smOpS smSampS smQueryS (sms! CryptoGames.SM.simInitC) ≤ 1000 := thm1_simInitC_sizeW_le
  have hh := sms! thm1_simHandleC_sizeW_le q qep iOpt
  have hbq := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q) (by omega)
  have hbqep := bits_qep_le_ratchetCostBudget hqep
  have hbi : bits (iOpt.getD 0) ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := iOpt.getD 0)
      (by cases iOpt with | none => simp | some i => have := hiOpt i rfl; simp; omega)
  exact size_le_ratchetSizeBudget (C₀ := 25000) (C₁ := 90) (by decide) (by decide) (by omega)

theorem challSimProg_parts_le (q qep : ℕ) :
    let P := sms! CryptoGames.SM.challSimProg q 3 qep
    compCostW smOpC smSampC smQueryC P.init + compCostW smOpC smSampC smQueryC P.finish +
        100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep :=
  thm1_sim_parts_core q qep none (fun _ h => nomatch h) <|
    compCostW_le_of_parts (a := 10) (b := 0)
      (by simp only [Comp.cost, v1_cost]; decide)
      (by simp only [compExcessUB_ret, exprExcessUB_v1]; decide) (by omega)

theorem privRedBProg_parts_le (q qep i : ℕ) (hi_ep : i < qep + 2) :
    let P := sms! CryptoGames.SM.privRedBProg q 3 qep i
    compCostW smOpC smSampC smQueryC P.init + compCostW smOpC smSampC smQueryC P.finish +
        100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW smOpC smSampC smQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep :=
  thm1_sim_parts_core q qep (some i) (fun _ h => by cases h; exact hi_ep) <|
    compCostW_le_of_parts (a := 30) (b := 0)
      (by simp only [CryptoGames.SM.boolEq, CryptoGames.SM.mB, Comp.cost, Expr.cost, v0_cost,
        v1_cost, Nat.reduceAdd]; decide)
      (by simp only [CryptoGames.SM.boolEq, CryptoGames.SM.mB, compExcessUB_ret, exprExcessUB_ite,
        exprExcessUB_not, exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_v0, exprExcessUB_v1,
        Nat.reduceAdd]; decide) (by omega)

private theorem challSimProg_size_le (q qep : ℕ) (hqep : qep ≤ 4096 * q + 100000000) :
    let P := sms! CryptoGames.SM.challSimProg q 3 qep
    compSizeW smOpS smSampS smQueryS P.init + compSizeW smOpS smSampS smQueryS P.handle +
      compSizeW smOpS smSampS smQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) :=
  thm1_sim_size_core q qep none (fun _ h => nomatch h) hqep
    (by simp only [compSizeW_ret, exprSizeW_v1, Nat.reduceAdd]; omega)

private theorem privRedBProg_size_le (q qep i : ℕ) (hi_ep : i < qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let P := sms! CryptoGames.SM.privRedBProg q 3 qep i
    compSizeW smOpS smSampS smQueryS P.init + compSizeW smOpS smSampS smQueryS P.handle +
      compSizeW smOpS smSampS smQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) :=
  thm1_sim_size_core q qep (some i) (fun _ h => by cases h; exact hi_ep) hqep
    (by simp only [CryptoGames.SM.boolEq, CryptoGames.SM.mB, compSizeW_ret, exprSizeW_ite,
      exprSizeW_not, exprSizeW_fst, exprSizeW_snd, exprSizeW_v0, exprSizeW_v1, Nat.reduceAdd]; omega)

end SMParts

/-! ## Compiled SM, CKA, PRNG, and FS-AEAD wrappers -/

section AtomicWrappers

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (lam : Pt)

local notation "Fig8Msg" => LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ
local notation "Fig8Ct" => ℕ × LibsignalCiphertextWithSalt32
local notation "Fig8DDH" => CryptoGames.CKA.DDH.State (BitVec 256) Pt
local notation "Fig8SS" => CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)
local notation "Fig8RS" => CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "Fig8Spec" => CryptoGames.SM.spec (Fig8St Pt) Fig8Msg (BitVec 256) (Fig8C Pt)
local notation "Fig8CkaCodec" => CryptoGames.CKA.ckaSMCodec (BitVec 256) Fig8DDH (BitVec 256)
  Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct
local notation "Fig8PrngCodec" => CryptoGames.PRFPRNG.prngSMCodec (BitVec 256) Fig8DDH
  (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct

local notation "Fig8Parts" opC:max sC:max qC:max R:max q:max qep:max =>
  compCostW opC sC qC (CostedReduction.init R) + compCostW opC sC qC (CostedReduction.finish R) +
      100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW opC sC qC (CostedReduction.handle R) + 200000 ≤ fig8AtomicStepBound q qep
local notation "Fig8Size" opS:max sS:max qS:max R:max q:max qep:max =>
  compSizeW opS sS qS (CostedReduction.init R) + compSizeW opS sS qS (CostedReduction.handle R) +
    compSizeW opS sS qS (CostedReduction.finish R) + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep)

private theorem compileFig8Atomic_gRedBounded
    {S₁ : Sig} {O₁ : Ops S₁} {ι κ : Type} {T₁ : OracleSpec.{0, 0} ι} {G : OracleSpec.{0, 0} κ}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    {C₁ : ReductionDsl.GameCodec S₁ G} {C₂ : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {auxT : Ty (atomicSig ℓ Pt)}
    (M : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxBundle S₁ (atomicSig ℓ Pt)
      O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ auxT)
    (A : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxAdapters M.fSort
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ auxT
      .unit .unit .bool .bool .unit .unit .bool .bool)
    (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool)
    (opC : O₁.Op → ℕ) (sC : I₁.smp.Samp → ℕ) (qC : I₁.Tag → ℕ)
    (opS : O₁.Op → ℕ) (sS : I₁.smp.Samp → ℕ) (qS : I₁.Tag → ℕ)
    (q qep qOut : ℕ)
    (hparts : Fig8Parts opC sC qC R q qep) (hSize : Fig8Size opS sS qS R q qep)
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (hOpC : ℓ < 10 ^ 6 → ∀ o, (M.opMacro o).cost + 1 ≤ opC o)
    (hSampC : ∀ s, (M.sampMacro s).cost + 2 ≤ sC s)
    (hQueryC : ℓ < 10 ^ 6 → ∀ g, (M.queryMacro g).cost + 2 ≤ qC g)
    (hOpS : ∀ o, (M.opMacro o).size + 1 ≤ opS o)
    (hSampS : ∀ s, (M.sampMacro s).size + 2 ≤ sS s)
    (hQueryS : ∀ g, (M.queryMacro g).size + 2 ≤ qS g)
    (hSampQ : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) ≤ 0)
    (hQueryQ : ∀ g, (M.queryMacro g).queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (hSplitC : A.splitIn.cost + A.adaptAIn.cost + A.adaptAOut.cost + A.adaptOut.cost ≤ 50000)
    (hAdaptC : A.adaptQ.cost + A.adaptR.cost + C₂.codecCost ≤ 100000)
    (hAdS : A.splitIn.size + A.adaptAIn.size + A.adaptQ.size + A.adaptR.size +
      A.adaptAOut.size + A.adaptOut.size + 74 ≤ 400)
    (hdfltR : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [] C₂.R)
    (hU : I₂.uCost ≤ 200000)
    (hSmpH : ReductionDsl.SampSizeHonest I₂.smp)
    (hIo : ReductionDsl.IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂ C₂)
    (hdC : hdfltR.cost + 3 + C₂.codecCost ≤ 200000)
    (hdS : hdfltR.size + 10 ≤ reductionSizeBudget) :
    GRedBounded (guardRed (ℓ < 10 ^ 6) (compilePureAuxRed M A R) .unit hdfltR (.bool false))
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  refine guardRed_gRedBounded _ _ _ _ _ _ q qOut _ (fun hℓ => ?_) ?_ (fun _ => ?_) ?_
    (fun _ => ?_) (atomicFig8Ops_sizeHonest ℓ Pt C Dh encPt encT lam) hSmpH
    (atomicSig_ioCapSound ℓ Pt) (atomicFig8Ops_noTbl ℓ Pt C Dh encPt encT lam) hIo
  · exact (compilePureAuxRed_totalCost_le M A R opC sC qC (hOpC hℓ) hSampC (hQueryC hℓ) q).trans
      (compiled_le_ratchetCostBudget hparts.1 hparts.2 hSplitC hU hAdaptC)
  · exact dummy_le_ratchetCostBudget (by simp [Expr.cost]) (max_le hU hdC)
  · exact (Bundles.compilePureAuxRed_size_le M A R opS sS qS hOpS hSampS hQueryS).trans (by omega)
  · simp [Expr.size]
    omega
  · exact (compilePureAuxRed_totalQueries_le M A R _ _ _ _ hSampQ hQueryQ q).trans hQ

private theorem fig8Adapters_bounds :
    let A := Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    (A.splitIn.cost + A.adaptAIn.cost + A.adaptAOut.cost + A.adaptOut.cost ≤ 50000) ∧
    (A.adaptQ.cost + A.adaptR.cost + (ReductionDsl.fig8SmCodec ℓ Pt).codecCost ≤ 100000) ∧
    (A.splitIn.size + A.adaptAIn.size + A.adaptQ.size + A.adaptR.size +
      A.adaptAOut.size + A.adaptOut.size + 74 ≤ 400) := by
  have := Bundles.fig8SplitIn_cost ℓ Pt C Dh encPt encT idOf lam
  have := Bundles.fig8AdaptQ_cost ℓ Pt C Dh encPt encT lam
  have := Bundles.fig8AdaptR_cost ℓ Pt C Dh encPt encT lam
  have := Bundles.fig8SplitIn_size ℓ Pt C Dh encPt encT idOf lam
  have := Bundles.fig8AdaptQ_size ℓ Pt C Dh encPt encT lam
  have := Bundles.fig8AdaptR_size ℓ Pt C Dh encPt encT lam
  exact ⟨by simp only [Expr.cost]; omega, by simp; omega, by simp only [Expr.size]; omega⟩

set_option maxRecDepth 100000 in
private theorem compileSmAtomic_gRedBounded
    (R : CostedReduction (Bundles.fig8SmOpsShallow ℓ Pt)
      (CryptoGames.SM.smIface Unit (Fig8St Pt) Unit Fig8Msg (BitVec 256) Unit (Fig8C Pt))
      Fig8Spec
      (CryptoGames.SM.smCodec Unit (Fig8St Pt) Unit Fig8Msg (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool)
    (q qep qOut : ℕ) (hparts : Fig8Parts smOpC smSampC smQueryC R q qep)
    (hSize : Fig8Size smOpS smSampS smQueryS R q qep)
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  have ⟨h1, h2, h3⟩ := fig8Adapters_bounds ℓ Pt C Dh encPt encT idOf lam
  unfold Bundles.compileSmAtomic
  refine compileFig8Atomic_gRedBounded ℓ Pt C Dh encPt encT lam
    (Bundles.smPureAuxBundle ℓ Pt C Dh encPt encT lam)
    (Bundles.smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    smOpC smSampC smQueryC smOpS smSampS smQueryS q qep qOut hparts hSize hQ
    (fun _ o => by
      have := Computational.Proofs.ReductionDsl.Fig8Atomic.eqMExpr_cost ℓ Pt C Dh encPt encT lam
      have := Computational.Proofs.ReductionDsl.Fig8Atomic.smEqCtExpr_cost ℓ Pt C Dh encPt encT lam
      have := Computational.Proofs.ReductionDsl.Fig8Atomic.smBlankExpr_cost ℓ Pt C Dh encPt encT lam
      cases o <;> simp only [Bundles.smPureAuxBundle, Bundles.smOpMacro, smOpC, Expr.cost] <;> omega)
    (fun s => by cases s <;> simp [Bundles.smPureAuxBundle, Bundles.smSampMacro, smSampC, Comp.cost, Expr.cost])
    (fun hℓ g => by cases g <;> simp [smQueryC, Comp.cost, Expr.cost] <;> omega)
    (Bundles.smOpMacro_size_le ℓ Pt C Dh encPt encT lam)
    (fun s => by cases s <;> simp [Bundles.smPureAuxBundle, Bundles.smSampMacro, smSampS, Comp.size, Expr.size])
    (fun g => by cases g <;> simp [smQueryS, Comp.size, Expr.size])
    (fun s => by cases s <;> simp [Bundles.smPureAuxBundle, Bundles.smSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries]) h1 h2 h3 (.inl .none)
    (by simp) (atomicSamplers_sizeHonest ℓ Pt) (by session_io)
    (by simp [Expr.cost]) (by simp [Expr.size, reductionSizeBudget])

set_option maxRecDepth 100000 in
private theorem compileCkaFamilyAtomic_gRedBounded {ι : Type} {T₁ : OracleSpec.{0, 0} ι}
    {I₁ : Iface _ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (B0 : ℕ)
    (sampM : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
      [ReductionDsl.MacroLift.mapTy (Bundles.fSortCKA ℓ Pt) (I₁.smp.sDom s),
        .prod (.base .idKey) (.base .idKey)]
      (ReductionDsl.MacroLift.mapTy (Bundles.fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryM : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
      [ReductionDsl.MacroLift.mapTy (Bundles.fSortCKA ℓ Pt) (I₁.dom g),
        .prod (.base .idKey) (.base .idKey)]
      (ReductionDsl.MacroLift.mapTy (Bundles.fSortCKA ℓ Pt) (I₁.cod g)))
    {sC : I₁.smp.Samp → ℕ} {qC : I₁.Tag → ℕ} {sS : I₁.smp.Samp → ℕ} {qS : I₁.Tag → ℕ}
    (hSampC : ∀ s, (sampM s).cost + 2 ≤ sC s)
    (hQueryC : ℓ < 10 ^ 6 → ∀ g, (queryM g).cost + 2 ≤ qC g)
    (hSampS : ∀ s, (sampM s).size + 2 ≤ sS s) (hQueryS : ∀ g, (queryM g).size + 2 ≤ qS g)
    (hSampQ : ∀ s, (sampM s).queries (fun _ => 1) (fun _ => 0) ≤ 0)
    (hQueryQ : ∀ g, (queryM g).queries (fun _ => 1) (fun _ => 0) ≤ 1)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      I₁ Fig8Spec Fig8CkaCodec .unit .unit .bool .bool)
    (q qep qOut : ℕ) (hparts : Fig8Parts (ckaOpC B0) sC qC R q qep)
    (hSize : Fig8Size (ckaOpS B0) sS qS R q qep)
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (hU : I₂.uCost ≤ 200000) (hSmpH : ReductionDsl.SampSizeHonest I₂.smp)
    (hIo : ReductionDsl.IoHonest (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
      (ReductionDsl.fig8SmCodec ℓ Pt)) :
    let M : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxBundle _ (atomicSig ℓ Pt)
        (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ (.prod (.base .idKey) (.base .idKey)) :=
      ⟨Bundles.fSortCKA ℓ Pt, Bundles.ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0, sampM, queryM⟩
    GRedBounded (guardRed (ℓ < 10 ^ 6)
        (compilePureAuxRed M (Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
        .unit (.inl .none) (.bool false))
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) := by
  intro M
  have hA := fig8Adapters_bounds ℓ Pt C Dh encPt encT idOf lam
  exact compileFig8Atomic_gRedBounded ℓ Pt C Dh encPt encT lam M
    (Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    (ckaOpC B0) sC qC (ckaOpS B0) sS qS q qep qOut hparts hSize hQ
    (fun hℓ => ckaOpMacro_cost_le ℓ Pt C Dh encPt encT idOf lam hℓ B0)
    hSampC hQueryC (Bundles.ckaOpMacro_size_le ℓ Pt C Dh encPt encT idOf lam B0)
    hSampS hQueryS hSampQ hQueryQ hA.1 hA.2.1 hA.2.2 (.inl .none) hU hSmpH hIo
    (by simp [Expr.cost]) (by simp [Expr.size, reductionSizeBudget])

set_option maxRecDepth 100000 in
private theorem compileCkaAtomic_gRedBounded (B0 : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.CKA.ckaIface (BitVec 256) Fig8DDH (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
        (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
        ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))) Fig8Spec Fig8CkaCodec .unit .unit .bool .bool)
    (q qep qOut : ℕ) (hparts : Fig8Parts (ckaOpC B0) ckaSampC ckaQueryC R q qep)
    (hSize : Fig8Size (ckaOpS B0) ckaSampS ckaQueryS R q qep)
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) :=
  compileCkaFamilyAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam B0 _ _
    (fun s => by cases s <;> simp [Bundles.ckaSampMacro, ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost])
    (fun _ g => by cases g <;> simp [ckaQueryC, Comp.cost, Expr.cost])
    (fun s => by cases s <;> simp [Bundles.ckaSampMacro, ckaSampS, Comp.size, Expr.size])
    (fun g => by cases g <;> simp [ckaQueryS, Comp.size, Expr.size])
    (fun s => by cases s <;> simp [Bundles.ckaSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries]) R q qep qOut hparts hSize hQ
    (by simp) (atomicSamplers_sizeHonest ℓ Pt) (by session_io)

set_option maxRecDepth 100000 in
theorem compilePrngAtomic_gRedBounded (B0 : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.PRFPRNG.prngIface (BitVec 256) Fig8DDH (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256))
        ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))) Fig8Spec Fig8PrngCodec .unit .unit .bool .bool)
    (q qep qOut : ℕ)
    (hparts : compCostW (ckaOpC B0) ckaSampC prngQueryC R.init +
        compCostW (ckaOpC B0) ckaSampC prngQueryC R.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC prngQueryC R.handle + 200000 ≤ fig8AtomicStepBound q qep)
    (hSize : compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.init +
      compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.handle +
      compSizeW (ckaOpS B0) ckaSampS ckaQueryS R.finish + 400 ≤
        reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) :=
  compileCkaFamilyAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam B0 _ _
    (fun s => by cases s <;> simp [Bundles.prngSampMacro, ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost])
    (fun _ g => by cases g <;> simp [prngQueryC, Comp.cost, Expr.cost])
    (fun s => by cases s <;> simp [Bundles.prngSampMacro, ckaSampS, Comp.size, Expr.size])
    (fun g => by cases g <;> simp [ckaQueryS, Comp.size, Expr.size])
    (fun s => by cases s <;> simp [Bundles.prngSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries]) R q qep qOut hparts hSize hQ
    (by simp) (atomicSamplers_sizeHonest ℓ Pt) (by session_io)

set_option maxRecDepth 100000 in
private theorem compileFsAtomic_gRedBounded (B0 : ℕ)
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (CryptoGames.PRFPRNG.fsaeadHeaderAdIface (BitVec 256) Fig8DDH (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct ($ᵗ (BitVec 256))
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      Fig8Spec Fig8PrngCodec .unit .unit .bool .bool)
    (q qep qOut : ℕ) (hparts : Fig8Parts (ckaOpC B0) ckaSampC fsQueryC R q qep)
    (hSize : Fig8Size (ckaOpS B0) ckaSampS ckaQueryS R q qep)
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut) :
    GRedBounded (Bundles.compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R)
      (fun _ => 1) (fun _ => 0) q qOut (ratchetCostBudget q qep) :=
  compileCkaFamilyAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam B0 _ _
    (fun s => by cases s <;> simp [Bundles.fsSampMacro, ckaSampC, Comp.cost, Expr.cost, AtomicUnifBase.cost])
    (fun hℓ g => by cases g <;> simp [fsQueryC, Comp.cost, Expr.cost] <;> omega)
    (fun s => by cases s <;> simp [Bundles.fsSampMacro, ckaSampS, Comp.size, Expr.size])
    (fun g => by cases g <;> simp [ckaQueryS, Comp.size, Expr.size])
    (fun s => by cases s <;> simp [Bundles.fsSampMacro, Comp.queries])
    (fun g => by cases g <;> simp [Comp.queries]) R q qep qOut hparts hSize hQ
    (by simp) (atomicSamplers_sizeHonest ℓ Pt) (by session_io)

private theorem liftP_congr {ι : Type} {T : OracleSpec.{0, 0} ι} {S₁' S₂' : Sig}
    (I₂ : Iface S₂' T) (I₁ : Iface S₁' T) (hFwdU : ∀ n, I₂.fwdU n = I₁.fwdU n)
    {α : Type} (p : ProbComp α) : I₂.liftP p = I₁.liftP p := by
  unfold Iface.liftP; rw [funext hFwdU]

private theorem compileCkaFamily_isQueryBoundP [Inhabited Pt] {ι : Type}
    {T₀ : OracleSpec.{0, 0} ι}
    {I₁ : Iface (CryptoGames.CKA.ckaSig (BitVec 256) Fig8DDH (BitVec 256) Pt Pt (BitVec 256)
      (BitVec 256) (BitVec 256) Fig8SS Fig8RS Fig8Msg Fig8Ct) (unifSpec + T₀)}
    {I₂ : Iface (atomicSig ℓ Pt) (unifSpec + T₀)} (B0 qOut : ℕ)
    (sampM : (s : I₁.smp.Samp) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
      [ReductionDsl.MacroLift.mapTy (Bundles.fSortCKA ℓ Pt) (I₁.smp.sDom s),
        .prod (.base .idKey) (.base .idKey)]
      (ReductionDsl.MacroLift.mapTy (Bundles.fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryM : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₂
      [ReductionDsl.MacroLift.mapTy (Bundles.fSortCKA ℓ Pt) (I₁.dom g),
        .prod (.base .idKey) (.base .idKey)]
      (ReductionDsl.MacroLift.mapTy (Bundles.fSortCKA ℓ Pt) (I₁.cod g)))
    (hSamp : ∀ s z,
      QuerySubsumes
        ((sampM s).eval
          (.cons (ReductionDsl.MacroLift.toVal (Bundles.fSortCKA ℓ Pt) (Bundles.toDenCKA ℓ Pt) (I₁.smp.sDom s) z)
            (.cons (idOf .A, idOf .B) .nil)))
        (ReductionDsl.MacroLift.toVal (Bundles.fSortCKA ℓ Pt) (Bundles.toDenCKA ℓ Pt) (I₁.smp.sTy s) <$>
          I₁.liftP (I₁.smp.samp s z)))
    (hQuery : ∀ g z,
      QuerySubsumes
        ((queryM g).eval
          (.cons (ReductionDsl.MacroLift.toVal (Bundles.fSortCKA ℓ Pt) (Bundles.toDenCKA ℓ Pt) (I₁.dom g) z)
            (.cons (idOf .A, idOf .B) .nil)))
        (ReductionDsl.MacroLift.toVal (Bundles.fSortCKA ℓ Pt) (Bundles.toDenCKA ℓ Pt) (I₁.cod g) <$>
          (I₁.dec g z <$> (liftM (OracleSpec.query (spec := unifSpec + T₀) (I₁.enc g z)) :
            OracleComp (unifSpec + T₀) _))))
    (hFwdU₁ : ∀ n, I₁.fwdU n = liftM (OracleSpec.query (spec := unifSpec + T₀) (.inl n)))
    (hFwdU₂ : ∀ n, I₂.fwdU n = liftM (OracleSpec.query (spec := unifSpec + T₀) (.inl n)))
    (R : CostedReduction (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      I₁ Fig8Spec Fig8CkaCodec .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + Fig8Spec) Bool)
    {P : (unifSpec + T₀).Domain → Prop} [DecidablePred P]
    (hP : ∀ q, P q ↔ (q matches .inr _))
    (hR : (R.eval (fun _ => A) ()).IsQueryBoundP P qOut) :
    let M : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxBundle _ (atomicSig ℓ Pt)
        (Bundles.fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ (.prod (.base .idKey) (.base .idKey)) :=
      ⟨Bundles.fSortCKA ℓ Pt, Bundles.ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0, sampM, queryM⟩
    ((guardRed (ℓ < 10 ^ 6)
        (compilePureAuxRed M (Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
        .unit (.inl .none) (.bool false)).eval
      (fun _ => A) ()).IsQueryBoundP P qOut := by
  intro M
  refine CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr (fun q => (hP q).symm) ?_
  refine guardRed_isQueryBoundP (P := ℓ < 10 ^ 6) _ _ _ _ (fun _ => A) () qOut hFwdU₂
    (fun _ => nofun) fun _ => ?_
  have hsub := QuerySubsumes.compilePureAuxRed_querySubsumes M
    (Bundles.ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R (Bundles.toDenCKA ℓ Pt) () ()
    (idOf .A, idOf .B) (Bundles.fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (Bundles.ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0) hSamp hQuery hFwdU₁ hFwdU₂
    (Bundles.fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam)
    (Bundles.fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam) (fun _ => A) (fun _ => A) id
    (fun _ => .of_eq (id_map A).symm) (fun _ => rfl) (outEq := id) (fun _ => rfl)
  rw [id_map] at hsub
  exact hsub.isQueryBoundP (fun _ => nofun)
    (CryptoGames.LibsignalSM.Proofs.QueryBounds.isQueryBoundP_congr hP hR)

end AtomicWrappers

/-! ## Size bounds and Stage-2 parts -/

section EngineSizeParts

open _root_.CryptoGames.SM (admissibleLastLeakGuesses)
open _root_.CryptoGames.SM.Construction (Header Mode healEpoch hooksCKAUC hooksCKABucketC
  redCKAPrivProg redPRNGPrivProg redCKAPrivUProg redCKAAuthBucketProg redFSPrivUniProg
  redFSPrivUniCoinProg implUniEC initCKAEStateC initFSEStateC initCKAEStateC_queries
  initFSEStateC_queries ckaStartSendUC ckaStartSendC ckaFsSendC ckaFsRecvC ckaCommitC ckaRevealC
  hooksFSC ckaVpTy ckaUHsTy ckaUEsTy fsEsTy)
open _root_.CryptoGames.SM.Engine (HooksC vpTblTy esTy cGsTy modeCfgEC esG cGsB implEC privOutC
  optNatLit cAuthOKE cEpMgmtE vSendC vSendStep1C vRecvC vRecvStep1C commitEC cRecordE deliverEC
  injectEC cCorrAllowedE cAfterCorrE transmitEC challEC corrEC)
open Computational.Proofs.SessionCostedFig8.CostWEngine (HooksCostWBounded optNatLit_costW_le
  cAuthOKE3_costW_le cEpMgmtE3_costW_le vSendC_costW_le cRecordE3_costW_le
  deliverEC_bucket_costW_le injectEC_bucket_costW_le cCorrAllowedE_costW_le cAfterCorrE_costW_le
  cAuthOKE3_sizeW_le cEpMgmtE3_sizeW_le cRecordE3_sizeW_le deliverEC_bucket_sizeW_le
  injectEC_bucket_sizeW_le cCorrAllowedE_sizeW_le cAfterCorrE_sizeW_le)

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation:max "vpT'" a:arg b:arg c:arg d:arg =>
  @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E a b c d

local syntax:max "ckas!" ident : term
local macro_rules
  | `(ckas! $f) =>
    `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK))

private theorem samp_bind_ret_pair_unit_sizeW_le {S' : Sig} {ι : Type}
    {TSpec : OracleSpec.{0, 0} ι} {O' : Ops S'} {I' : Iface S' TSpec} {opS : O'.Op → ℕ}
    {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ} {Γ' : List (Ty S')} {s : I'.smp.Samp}
    {u : Expr O' Γ' (I'.smp.sDom s)} {σ : Ty S'} {c : Comp O' I' ((I'.smp.sTy s) :: Γ') σ}
    {K M : ℕ} (hc : compSizeW opS sS qS c ≤ K) (hM : exprSizeW opS u + sS s + K + 6 ≤ M) :
    compSizeW opS sS qS
      (Comp.bind (Comp.sample s u) (Comp.bind c (Comp.ret (.pair .unit .v0)))) ≤ M := by
  simp only [compSizeW_bind, compSizeW_sample, compSizeW_ret, exprSizeW_pair, exprSizeW_unit,
    exprSizeW_v0]
  omega

private theorem implEC_any_sizeW_le_qep {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} {Γ' : List (Ty S_cka)}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep : ℕ) (mo : Mode)
    (es : Expr OO_cka Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (qe : Expr OO_cka Γ' (CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E))
    (hesS : exprSizeW (ckaOpS ((q + 1) * (maxForwardJumps + 1))) es ≤ 10)
    (hqeS : exprSizeW (ckaOpS ((q + 1) * (maxForwardJumps + 1))) qe ≤ 10)
    (htStar : mo.tStar < qep + 2) (htL : mo.tL.getD 0 ≤ qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000)
    (hhk : HooksSizeBounded ((q + 1) * (maxForwardJumps + 1)) sS qS hk
      (80 * bits (ratchetCostBudget q qep) + 15000) 2000
      (14 * bits (ratchetCostBudget q qep) + 5000)) :
    compSizeW (ckaOpS ((q + 1) * (maxForwardJumps + 1))) sS qS
      (implEC hk (q + 1) (2 + 1) qep maxForwardJumps (modeCfgEC OO_cka mo) mo.policy es qe) ≤
      800 * bits (ratchetCostBudget q qep) + 200200 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  have h0 := implEC_sizeW_le hk (80 * bits (ratchetCostBudget q qep) + 15000) 2000
    (14 * bits (ratchetCostBudget q qep) + 5000) (q + 1) qep maxForwardJumps mo hhk es qe
  have hbL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q + 1) (by omega)
  have hbqep := bits_qep_le_ratchetCostBudget hqep
  have hbm : bits maxForwardJumps ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by unfold maxForwardJumps; omega)
  have hbtS := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := mo.tStar)
    (by omega)
  have hbtL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := mo.tL.getD 0)
    (by omega)
  omega

private theorem privOutC_bit_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka TSpec} {vpT hsT : Ty S_cka} (B q qep : ℕ) (mo : Mode)
    (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ) (bitC : ∀ {Γ''}, Comp OO_cka I' Γ'' .bool)
    (hbit : ∀ {Γ''}, compSizeW (ckaOpS B) sS qS (bitC (Γ'' := Γ'')) ≤ 21)
    (hbL : bits (q + 1) ≤ bits (ratchetCostBudget q qep))
    (hbtS : bits mo.tStar ≤ bits (ratchetCostBudget q qep))
    (hbtL : bits (mo.tL.getD 0) ≤ bits (ratchetCostBudget q qep)) :
    compSizeW (ckaOpS B) sS qS
      (privOutC (O' := OO_cka) (I' := I') (vpT := vpT) (hsT := hsT) (q + 1) (2 + 1) mo.policy bitC
        (Γ' := [esTy vpT hsT, .bool]) (cGsB (esG .v0)) .v1 .v0) ≤
      20 * bits (ratchetCostBudget q qep) + 1000 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  refine (privOutC_sizeW_le (O' := OO_cka) (I' := I') (vpT := vpT) (hsT := hsT)
    (ckaOpS B) sS qS (q + 1) mo.policy bitC (Γ' := [esTy vpT hsT, .bool])
    (cGsB (esG .v0)) .v1 .v0).trans ?_
  have hpolL : mo.policy.tL = mo.tL := rfl
  have hpolS : mo.policy.tStar = mo.tStar := rfl
  rw [hpolL, hpolS]
  have hs0 := hbit (Γ'' := [esTy vpT hsT, .bool])
  simp only [cGsB, esG, exprSizeW_fst, exprSizeW_snd, exprSizeW_v0, exprSizeW_v1, Nat.reduceAdd]
  omega

private theorem redPrivProg_size_common {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) t)
    (hqep : qep ≤ 4096 * q + 100000000)
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (initC : Comp OO_cka I' [.unit] (.prod .unit (esTy (vpT' γvT svT ssvT rsvT) hsT)))
    (bitC : ∀ {Γ''}, Comp OO_cka I' Γ'' .bool)
    (hInit : let B := (q + 1) * (maxForwardJumps + 1)
      bits t ≤ bits (ratchetCostBudget q qep) →
      bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) →
      bits (healEpoch tL) ≤ bits (ratchetCostBudget q qep) →
      compSizeW (ckaOpS B) sS qS initC ≤ 45 * bits (ratchetCostBudget q qep) + 15000)
    (hHooks : let B := (q + 1) * (maxForwardJumps + 1)
      bits t ≤ bits (ratchetCostBudget q qep) →
      bits (tL.getD 0) ≤ bits (ratchetCostBudget q qep) →
      bits (healEpoch tL) ≤ bits (ratchetCostBudget q qep) →
      bits (q + 1) ≤ bits (ratchetCostBudget q qep) →
      bits B ≤ bits (ratchetCostBudget q qep) →
      HooksSizeBounded B sS qS hk
        (80 * bits (ratchetCostBudget q qep) + 15000) 2000
        (14 * bits (ratchetCostBudget q qep) + 5000))
    (hbit : ∀ {Γ''}, compSizeW (ckaOpS ((q + 1) * (maxForwardJumps + 1))) sS qS
      (bitC (Γ'' := Γ'')) ≤ 21) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let mo : Mode := ⟨false, tL, t⟩
    compSizeW (ckaOpS B) sS qS initC +
      compSizeW (ckaOpS B) sS qS
        (implEC hk (q + 1) (2 + 1) qep maxForwardJumps (modeCfgEC OO_cka mo) mo.policy
          (Γ' := [esTy (vpT' γvT svT ssvT rsvT) hsT,
            CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E]) .v0 .v1) +
      compSizeW (ckaOpS B) sS qS
        (privOutC (O' := OO_cka) (I' := I') (vpT := vpT' γvT svT ssvT rsvT) (hsT := hsT)
          (q + 1) (2 + 1) mo.policy bitC (Γ' := [esTy (vpT' γvT svT ssvT rsvT) hsT, .bool])
          (cGsB (esG .v0)) .v1 .v0) + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B mo
  obtain ⟨htL1, _⟩ := targetsL_bounds htL
  have hbt := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := t) (by omega)
  have hbtL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := tL.getD 0) (by omega)
  have hbtH := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := healEpoch tL) (by omega)
  have hbL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q + 1) (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hi := hInit hbt hbtL hbtH
  have hh := implEC_any_sizeW_le_qep hk q qep mo
    (Γ' := [esTy (vpT' γvT svT ssvT rsvT) hsT,
      CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E]) .v0 .v1
    (by simp [exprSizeW_v0]) (by simp [exprSizeW_v1]) ht (by dsimp [mo]; omega) hqep
    (hHooks hbt hbtL hbtH hbL hbB)
  have hf := privOutC_bit_sizeW_le (vpT := vpT' γvT svT ssvT rsvT) (hsT := hsT)
    B q qep mo sS qS bitC hbit hbL hbt hbtL
  dsimp only [B] at *
  exact size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1100) (by decide) (by decide) (by omega)

private theorem redCKAPrivProg_size_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! redCKAPrivProg (q + 1) B 1 qep maxForwardJumps tL t
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init + compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P
  dsimp only [P, redCKAPrivProg]
  exact redPrivProg_size_common q qep t tL ht htL hqep _ _ _
    (fun _ _ _ => samp_bind_ret_pair_unit_sizeW_le (initCKAEStateC_sizeW_le _ ⟨false, tL, t⟩ .v0)
      (by simp [ckaSampS, exprSizeW_unit, exprSizeW_v0]))
    (fun hbt _ hbtH _ hbB => (hooksCKAC_sizeBounded _ _ ⟨false, tL, t⟩).mono
      (by dsimp [Mode.tH] at *; omega) le_rfl (by dsimp [B]; omega))
    (fun {_} => by simp [ckaSampS, compSizeW_sample, exprSizeW_unit])

private theorem redPRNGPrivProg_size_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) t)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! redPRNGPrivProg (q + 1) B 1 qep maxForwardJumps tL t
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init + compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P
  dsimp only [P, redPRNGPrivProg]
  exact redPrivProg_size_common q qep t tL ht htL hqep _ _ _
    (fun hbt _ hbtH => samp_bind_ret_pair_unit_sizeW_le (initPRNGEStateC_sizeW_le _ ⟨false, tL, t⟩ .v0)
      (by simp only [ckaSampS, exprSizeW_unit, exprSizeW_v0]; dsimp [Mode.tH] at *; omega))
    (fun hbt _ hbtH _ hbB => (hooksPRNGC_sizeBounded _ _ ⟨false, tL, t⟩).mono
      (by dsimp [Mode.tH] at *; omega) le_rfl (by dsimp [B]; omega))
    (fun {_} => by simp [ckaSampS, compSizeW_sample, exprSizeW_unit])

private theorem init_finish_le_step {q qep k1 k2 a1 a2 b1 b2 x y : ℕ}
    (hx : x ≤ k1 * bits qep + a1 * (q + 1) + b1) (hy : y ≤ k2 * bits qep + a2 * (q + 1) + b2)
    (hk : k1 + k2 ≤ 200) (ha : a1 + a2 ≤ 15000) (hb : b1 + b2 + 100000 ≤ 25000000) :
    x + y + 100000 ≤ fig8AtomicStepBound q qep :=
  (Nat.add_le_add (Nat.add_le_add hx hy) le_rfl).trans <|
    (le_of_eq (by ring)).trans (linear_le_fig8AtomicStepBound hk ha hb)

private theorem hooksCKAUC_costBounded (B : ℕ) (mo : Mode) :
    HooksCostBounded (ckas! hooksCKAUC B 1 mo) (3 * bits mo.tH + 3 * bits mo.tStar + (B + 1) + 1200) where
  startSend_le _ _ _ _ _ _ _ := by have := bits_succ_le mo.tH; dsimp only [hooksCKAUC]; rdsl_ub! using [this]
  startRecv_le _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by have := bits_le_succ B; dsimp only [hooksCKAUC]; rdsl_ub! using [this]
  commit_le _ _ _ _ _ := by have := bits_succ_le mo.tH; dsimp only [hooksCKAUC]; rdsl_ub! using [this]
  reveal_le _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!

private theorem hooksCKAUC_excessBounded (B0 B : ℕ) (mo : Mode) :
    HooksExcessBounded B0 ckaSampC ckaQueryC (ckas! hooksCKAUC B 1 mo)
      3000 380000 (20 * B0 + 3 * bits B + 2710000) where
  startSend_le _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!
  startRecv_le _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!
  reveal_le _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!

private theorem hooksCKAUC_sizeBounded (B0 B : ℕ) (mo : Mode) :
    HooksSizeBounded B0 ckaSampS ckaQueryS (ckas! hooksCKAUC B 1 mo)
      (5 * bits mo.tH + 10 * bits mo.tStar + 6000) 2000 (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le _ _ _ _ _ _ _ := by have := bits_succ_le mo.tH; dsimp only [hooksCKAUC]; rdsl_ub! using [this]
  startRecv_le _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!
  commit_le _ _ _ _ _ := by have := bits_succ_le mo.tH; dsimp only [hooksCKAUC]; rdsl_ub! using [this]
  reveal_le _ _ _ _ := by dsimp only [hooksCKAUC]; rdsl_ub!

theorem redCKAPrivUProg_parts_le (q qep i : ℕ) (tL : Option ℕ)
    (hi : i < qep + 2) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! redCKAPrivUProg L B 1 qep maxForwardJumps tL i
    compCostW (ckaOpC B) ckaSampC ckaQueryC P.init +
        compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC ckaQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P
  obtain ⟨htL1, htL2⟩ := targetsL_bounds htL
  let mo : Mode := ⟨false, tL, i⟩
  let II := CryptoGames.CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
  have ht_bits := bits_le_bits_qep_add (x := i) (qep := qep) (by omega)
  have htL_bits := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have htH_bits := bits_le_bits_qep_add (x := healEpoch tL) (qep := qep) (by omega)
  have hhkC := (ckas! hooksCKAUC_costBounded B mo).mono
    (H' := 320 * L + 10 * bits qep + B + 2500) (by dsimp [mo, Mode.tH] at *; omega)
  have hhkE := (ckas! hooksCKAUC_excessBounded B B mo).mono
    (Ho' := 300 * L + 250000) (Hs' := 2000000)
    (Hr' := 500 * L + 40 * B + 6 * bits B + 5700000) (by omega) (by decide) (by omega)
  have hsmp : II.smp.sCost CryptoGames.CKA.CKASamp.bit = 1 := rfl
  refine ⟨?_, implEC_compCostW_le_fig8AtomicStepBound _ q qep mo hi htL1 hhkC hhkE⟩
  have hiW : compCostW (ckaOpC B) ckaSampC ckaQueryC P.init ≤ 0 * bits qep + 0 * (q + 1) + 2600 := by
    have hiC0 := ckas! initCKAEStateC_cost_le mo (Γ' := [.bool, .unit]) .v0
    have hiE0 := ckas! initCKAEStateC_excessUB_le B mo (Γ' := [.bool, .unit]) .v0
    dsimp only [P, redCKAPrivUProg, mo] at hiC0 hiE0 ⊢
    exact compCostW_le_of_parts (a := 560) (b := 1750)
      (by rdsl_ub! keeping [initCKAEStateC] using [hiC0])
      (by rdsl_ub! keeping [initCKAEStateC] using [hiE0]) (by simp)
  have hfW : compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish ≤ 5 * bits qep + 100 * (q + 1) + 1000 := by
    dsimp only [P, redCKAPrivUProg]
    rw [show (2 : ℕ) + 1 = 3 from rfl]
    let vpT := @ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E
    let hsT := @ckaUHsTy KC Γ CCoins T I KR RSt K SS RS M E
    let bitC : ∀ {Γ''}, Comp OO_cka II Γ'' .bool :=
      fun {Γ''} => @Comp.sample _ _ _ OO_cka II Γ'' CryptoGames.CKA.CKASamp.bit .unit
    have hfC0 := privOutC_cost_le (O' := OO_cka) (I' := II) (vpT := vpT) (hsT := hsT)
      L mo.policy bitC (Γ' := [ckaUEsTy, .bool]) (cGsB (esG .v0)) .v1 .v0
    have hfE0 := privOutC_excessUB_le (O' := OO_cka) (I' := II) (ckaOpC B) ckaSampC ckaQueryC
      (vpT := vpT) (hsT := hsT) L mo.policy bitC (Γ' := [ckaUEsTy, .bool]) (cGsB (esG .v0)) .v1 .v0
    dsimp only [mo, bitC] at hfC0 hfE0 ⊢
    refine compCostW_le_of_parts (a := 2 * (bits (tL.getD 0) + 3) + 2 * bits i + 50 * L + 260) (b := 250) ?_ ?_ (by omega)
    · exact hfC0.trans (by
        simp only [cGsB_cost, esG_cost, v0_cost, v1_cost, Comp.cost, Expr.cost, hsmp]
        dsimp only [mo, Mode.policy]
        omega)
    · exact hfE0.trans (by
        simp only [cGsB, esG, compExcessUB_sample, exprExcessUB_fst, exprExcessUB_snd,
          exprExcessUB_v0, exprExcessUB_v1, exprExcessUB_unit, ckaSampC]
        decide)
  exact init_finish_le_step hiW hfW (by decide) (by decide) (by decide)

private theorem redCKAPrivUProg_size_le (q qep i : ℕ) (tL : Option ℕ)
    (hi : i < qep + 2) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! redCKAPrivUProg (q + 1) B 1 qep maxForwardJumps tL i
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init + compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P
  dsimp only [P, redCKAPrivUProg]
  exact redPrivProg_size_common q qep i tL hi htL hqep _ _ _
    (fun _ _ _ => by
      have h0 := ckas! initCKAEStateC_sizeW_le ((q + 1) * (maxForwardJumps + 1))
        ⟨false, tL, i⟩ (Γ' := [.bool, .unit]) .v0
      rdsl_ub! keeping [initCKAEStateC] using [h0])
    (fun hbi _ hbtH _ hbB => (hooksCKAUC_sizeBounded _ _ ⟨false, tL, i⟩).mono
      (by dsimp [Mode.tH] at *; omega) le_rfl (by dsimp [B]; omega))
    (fun {_} => by simp [ckaSampS, compSizeW_sample, exprSizeW_unit])

private theorem redCKAPrivUProg_totalQueries_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (i q : ℕ) :
    (ckas! redCKAPrivUProg L B Δcka qep maxSkip tL i).totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  simp [CostedReduction.totalQueries, redCKAPrivUProg, initCKAEStateC_queries, privOutC, implEC,
    transmitEC, challEC, deliverEC, injectEC, corrEC, vSendC, vSendStep1C, vRecvC, vRecvStep1C,
    commitEC, hooksCKAUC, ckaStartSendUC, Comp.queries, Nat.mul_comm]

private theorem hooksCKABucketC_costWBounded (B0 B : ℕ) (tL : Option ℕ) :
    HooksCostWBounded B0 ckaSampC ckaQueryC (ckas! hooksCKABucketC B 1 tL)
      (3 * bits (healEpoch tL) + 3 * bits (tL.getD 0) + 2000) 380500
      (20 * B0 + 3 * bits B + 2710500) (3 * bits (healEpoch tL) + 2000) 1500 where
  startSend_le _ _ _ _ _ _ _ := by
    dsimp only [hooksCKABucketC]; have := bits_succ_le (healEpoch tL)
    rdsl_ub_step!; dsimp only [Mode.tH]; omega
  startRecv_le _ _ _ _ _ _ _ := by
    dsimp only [hooksCKABucketC]
    rdsl_ub! keeping [optNatLit] using [optNatLit_costW_le (O' := OO_cka) (ckaOpC B0) tL]
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [hooksCKABucketC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [hooksCKABucketC]; rdsl_ub!
  commit_le _ _ _ _ _ := by
    dsimp only [hooksCKABucketC]; have := bits_succ_le (healEpoch tL)
    rdsl_ub_step!; dsimp only [Mode.tH]; omega
  reveal_le _ _ _ _ := by dsimp only [hooksCKABucketC]; rdsl_ub!

private theorem optNatLit_sizeW_le_priv {B0 : ℕ} {Γ'} (tL : Option ℕ) :
    exprSizeW (ckaOpS B0) (optNatLit (O' := OO_cka) (Γ' := Γ') tL) ≤ bits (tL.getD 0) + 4 := by
  cases tL <;> simp [optNatLit, exprSizeW]

private theorem hooksCKABucketC_sizeBounded (B0 B : ℕ) (tL : Option ℕ) :
    HooksSizeBounded B0 ckaSampS ckaQueryS (ckas! hooksCKABucketC B 1 tL)
      (5 * bits (healEpoch tL) + 5 * bits (tL.getD 0) + 6000) 2000 (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le h c p t γ σ r :=
    ((hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).startSend_le h c p t γ σ r).trans (by dsimp [Mode.tH]; omega)
  startRecv_le _ _ _ _ _ _ _ := by
    dsimp only [hooksCKABucketC]; rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW_le_priv (B0 := B0) tL]
  fsSend_le := (hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).fsSend_le
  fsRecv_le := (hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).fsRecv_le
  commit_le h c p o n :=
    ((hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).commit_le h c p o n).trans (by dsimp [Mode.tH]; omega)
  reveal_le h c p vp :=
    ((hooksCKAC_sizeBounded B0 B ⟨true, tL, 0⟩).reveal_le h c p vp).trans (by dsimp [Mode.tH]; omega)

theorem redCKAAuthBucketProg_parts_le (q qep : ℕ) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1)) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! redCKAAuthBucketProg (q + 1) B 1 qep maxForwardJumps tL
    compCostW (ckaOpC B) ckaSampC ckaQueryC P.init +
      compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
    compCostW (ckaOpC B) ckaSampC ckaQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro B P
  let L := q + 1
  obtain ⟨htL1, htL2⟩ := targetsL_bounds htL
  have hbtL : bits (tL.getD 0) ≤ bits qep + 4 := (bits_mono htL1).trans ((bits_succ_le qep).trans (by omega))
  have hbtH : bits (healEpoch tL) ≤ bits qep + 4 := (bits_mono htL2).trans ((bits_succ_le qep).trans (by omega))
  let vpT := @ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E
  constructor
  · have hiC0 := ckas! initCKAEStateC_cost_le ⟨true, tL, 0⟩ (Γ' := [.unit]) (.bool false)
    have hiE0 := ckas! initCKAEStateC_excessUB_le B ⟨true, tL, 0⟩ (Γ' := [.unit]) (.bool false)
    have hiW : compCostW (ckaOpC B) ckaSampC ckaQueryC P.init ≤ 0 * bits qep + 0 * (q + 1) + 5000 := by
      dsimp only [P, redCKAAuthBucketProg]
      exact compCostW_le_of_parts (a := 800) (b := 2200)
        (by rdsl_ub! keeping [initCKAEStateC] using [hiC0])
        (by rdsl_ub! keeping [initCKAEStateC] using [hiE0]) (by omega)
    have hfW : compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish ≤ 2 * bits qep + 200 * (q + 1) + 600 := by
      dsimp only [P, redCKAAuthBucketProg]
      rdsl_ub! keeping [cAuthOKE, optNatLit]
        using [cAuthOKE3_costW_le (vpT := vpT) B (q + 1), optNatLit_costW_le (O' := OO_cka) (ckaOpC B) tL]
    exact init_finish_le_step hiW hfW (by decide) (by decide) (by decide)
  · have hhkW := ckas! hooksCKABucketC_costWBounded B B tL
    have hrv := @hhkW.reveal_le
    dsimp only [hooksCKABucketC] at hrv
    have hmfj : bits maxForwardJumps ≤ 20 := by decide
    have hbB := bits_le_succ B
    have h1 : ∀ a b c : ℕ, a + max b c = max (a + b) (a + c) := fun _ _ _ => by omega
    have h2 : ∀ a b c : ℕ, max a b + c = max (a + c) (b + c) := fun _ _ _ => by omega
    have hhW : compCostW (ckaOpC B) ckaSampC ckaQueryC P.handle ≤
        20 * B + 3 * bits B + 7000 * L + 20 * bits qep + 3000000 := by
      dsimp only [P, redCKAAuthBucketProg]
      rdsl_ub_step! keeping [cEpMgmtE, vSendC, cRecordE, deliverEC, injectEC, cCorrAllowedE, cAfterCorrE, ckaRevealC]
        using [cEpMgmtE3_costW_le (vpT := vpT) B qep, vSendC_costW_le _ hhkW,
          cRecordE3_costW_le (vpT := vpT) B (q + 1), deliverEC_bucket_costW_le _ (q + 1) maxForwardJumps tL hhkW,
          injectEC_bucket_costW_le _ (q + 1) qep tL hhkW, cCorrAllowedE_costW_le (vpT := vpT) B (q + 1),
          cAfterCorrE_costW_le (vpT := vpT) B (q + 1), hrv]
      simp only [h1, h2, max_le_iff]
      repeat' constructor <;> omega
    unfold fig8AtomicStepBound
    dsimp only [L, B] at hhW hbB ⊢
    generalize (q + 1) * (maxForwardJumps + 1) = B' at hhW hbB ⊢
    omega

private theorem redCKAAuthBucketProg_size_le (q qep : ℕ) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1)) (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! redCKAAuthBucketProg (q + 1) B 1 qep maxForwardJumps tL
    compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init + compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) := by
  intro B P
  let L := q + 1
  obtain ⟨htL1, htL2⟩ := targetsL_bounds htL
  have hbL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q + 1) (by omega)
  have hbqep := bits_qep_le_ratchetCostBudget hqep
  have hbm : bits maxForwardJumps ≤ bits (ratchetCostBudget q qep) :=
    bits_le_ratchetCostBudget_of_le_linear (by unfold maxForwardJumps; omega)
  have hbtL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := tL.getD 0) (by omega)
  have hbtH := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := healEpoch tL) (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  let vpT := @ckaVpTy KC Γ CCoins T I KR RSt K SS RS M E
  have hiS : compSizeW (ckaOpS B) ckaSampS ckaQueryS P.init ≤ 8500 := by
    dsimp only [P, redCKAAuthBucketProg]
    have h0 := ckas! initCKAEStateC_sizeW_le B ⟨true, tL, 0⟩ (Γ' := [.unit]) (.bool false)
    rdsl_ub! keeping [initCKAEStateC] using [h0]
  have hfS : compSizeW (ckaOpS B) ckaSampS ckaQueryS P.finish ≤ 50 * bits (ratchetCostBudget q qep) + 2000 := by
    dsimp only [P, redCKAAuthBucketProg]
    rdsl_ub! keeping [cAuthOKE, optNatLit]
      using [cAuthOKE3_sizeW_le (vpT := vpT) B (q + 1), optNatLit_sizeW_le_priv (B0 := B) tL]
  have hhS : compSizeW (ckaOpS B) ckaSampS ckaQueryS P.handle ≤ 900 * bits (ratchetCostBudget q qep) + 250000 := by
    let Ho := 80 * bits (ratchetCostBudget q qep) + 15000
    let Hs := 2000
    let Hr := 14 * bits (ratchetCostBudget q qep) + 5000
    have hhkS : HooksSizeBounded B ckaSampS ckaQueryS (ckas! hooksCKABucketC B 1 tL) Ho Hs Hr :=
      (hooksCKABucketC_sizeBounded B B tL).mono (by dsimp [Ho]; omega) le_rfl (by dsimp [Hr]; omega)
    have hrv := @hhkS.reveal_le
    dsimp only [hooksCKABucketC] at hrv
    have hsr := CostWEngine.HooksSizeBounded.strip_sr hhkS (by dsimp [Ho]; omega)
    have hcm := CostWEngine.HooksSizeBounded.strip_cm hhkS (by dsimp [Ho]; omega)
    dsimp only [P, redCKAAuthBucketProg]
    rdsl_ub! keeping [cEpMgmtE, vSendC, cRecordE, deliverEC, injectEC, cCorrAllowedE, cAfterCorrE, ckaRevealC]
      using [cEpMgmtE3_sizeW_le (vpT := vpT) B qep, vSendC_sizeW_le _ Ho Hs Hr hhkS,
        cRecordE3_sizeW_le (vpT := vpT) B (q + 1),
        deliverEC_bucket_sizeW_le _ Ho Ho Hs Hr (q + 1) maxForwardJumps tL hsr hcm,
        injectEC_bucket_sizeW_le _ Ho Ho Hs Hr (q + 1) qep tL hsr hcm,
        cCorrAllowedE_sizeW_le (vpT := vpT) B (q + 1), cAfterCorrE_sizeW_le (vpT := vpT) B (q + 1), hrv]
  exact size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1000) (by decide) (by decide) (by omega)

private theorem redCKAAuthBucketProg_totalQueries_le (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (q : ℕ) :
    (ckas! redCKAAuthBucketProg L B Δcka qep maxSkip tL).totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  simp only [CostedReduction.totalQueries, redCKAAuthBucketProg, initCKAEStateC_queries, deliverEC,
    injectEC, vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksCKABucketC, ckaStartSendC,
    ckaFsSendC, ckaFsRecvC, ckaCommitC, ckaRevealC, Comp.queries, zero_add, add_zero, max_self,
    Nat.zero_max, Nat.max_zero, Nat.reduceAdd]
  have hm21 : max 2 1 = 2 := rfl
  simp only [hm21]
  omega

private theorem implUniEC_compCostW_le (q qep i : ℕ) (hi : i < qep + 2) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let esT := fsEsTy KC Γ CCoins T I KR RSt K SS RS M E
    let smqT := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
    compCostW (ckaOpC B) ckaSampC fsQueryC
      (ckas! implUniEC L B 1 qep maxForwardJumps i (Γ' := [esT, smqT]) .v0 .v1) + 200000 ≤
      fig8AtomicStepBound q qep := by
  intro L B esT smqT
  let mo : Mode := ⟨false, none, i⟩
  let mo_pol : Mode := ⟨false, if 2 + 1 ≤ i then some (i - (2 + 1)) else none, i⟩
  have hi_bits := bits_le_bits_qep_add (x := i) (qep := qep) (by omega)
  have hhkC := (ckas! hooksFSC_costBounded_linear L B mo 0).mono
    (H' := 320 * L + 10 * bits qep + B + 2500) (by dsimp [mo, Mode.tH, healEpoch] at *; omega)
  have hhkE := (ckas! hooksFSC_excessBounded B L B mo 0).mono
    (Ho' := 300 * L + 250000) (Hs' := 2000000)
    (Hr' := 500 * L + 40 * B + 6 * bits B + 5700000) (by omega) (by decide) (by omega)
  have htL_pol : mo_pol.tL.getD 0 ≤ mo_pol.tStar := by
    dsimp only [mo_pol]
    split_ifs <;> simp
  exact implEC_compCostW_le_fig8AtomicStepBound _ q qep mo_pol hi htL_pol hhkC hhkE

private theorem implUniEC_sizeW_le (q qep i : ℕ) (hi : i < qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let esT := fsEsTy KC Γ CCoins T I KR RSt K SS RS M E
    let smqT := CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
    compSizeW (ckaOpS B) ckaSampS ckaQueryS
      (ckas! implUniEC L B 1 qep maxForwardJumps i (Γ' := [esT, smqT]) .v0 .v1) ≤
      960 * bits (ratchetCostBudget q qep) + 240000 := by
  intro L B esT smqT
  let mo : Mode := ⟨false, none, i⟩
  let mo_pol : Mode := ⟨false, if 2 + 1 ≤ i then some (i - (2 + 1)) else none, i⟩
  have hbL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q + 1) (by omega)
  have hb0 := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := 0) (by omega)
  have hbi := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := i) (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hhkS := (ckas! hooksFSC_sizeBounded B L B mo 0).mono
    (Ho' := 80 * bits (ratchetCostBudget q qep) + 15000) (Hs' := 2000)
    (Hr' := 14 * bits (ratchetCostBudget q qep) + 5000)
    (by dsimp [mo, L, Mode.tH, healEpoch] at *; omega) le_rfl (by dsimp [L] at *; omega)
  have htL_pol : mo_pol.tL.getD 0 ≤ qep + 2 := by
    dsimp only [mo_pol]
    split_ifs <;> simp
    omega
  exact (implEC_any_sizeW_le_qep (ckas! hooksFSC L B 1 mo 0)
    q qep mo_pol (Γ' := [esT, smqT]) .v0 .v1 (by simp [exprSizeW_v0]) (by simp [exprSizeW_v1])
    hi htL_pol hqep hhkS).trans (by omega)

theorem redFSPrivUniCoinProg_parts_le (q qep i : ℕ) (hi : i < qep + 2) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! redFSPrivUniCoinProg L B 1 qep maxForwardJumps i
    compCostW (ckaOpC B) ckaSampC fsQueryC P.init +
        compCostW (ckaOpC B) ckaSampC fsQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC fsQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep :=
  ⟨(ckas! redFSPrivCoinProg_parts_le q qep i none hi (by simp [admissibleLastLeakGuesses])).1,
    implUniEC_compCostW_le q qep i hi⟩

theorem redFSPrivUniProg_parts_le (q qep i : ℕ) (hi : i < qep + 2) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := ckas! redFSPrivUniProg L B 1 qep maxForwardJumps i
    compCostW (ckaOpC B) ckaSampC fsQueryC P.init +
        compCostW (ckaOpC B) ckaSampC fsQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC fsQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P
  refine ⟨?_, implUniEC_compCostW_le q qep i hi⟩
  let mo : Mode := ⟨false, none, i⟩
  have hi_bits := bits_le_bits_qep_add (x := i) (qep := qep) (by omega)
  have hiW : compCostW (ckaOpC B) ckaSampC fsQueryC P.init ≤ 4 * bits qep + 500 * L + 8000 := by
    have hiC0 := ckas! initFSEStateC_cost_le L mo 0 (Γ' := [.unit]) (.bool false)
    have hiE0 := ckas! initFSEStateC_excessUB_le B L mo 0 (Γ' := [.unit]) (.bool false)
    dsimp only [P, redFSPrivUniProg, mo, Mode.tH, healEpoch] at hiC0 hiE0 ⊢
    exact compCostW_le_of_parts (a := 200 * L + 2 * bits i + 2050) (b := 200 * L + 5100)
      (by rdsl_ub! keeping [initFSEStateC] using [hiC0])
      (by rdsl_ub! keeping [initFSEStateC] using [hiE0]) (by omega)
  have hfW : compCostW (ckaOpC B) ckaSampC fsQueryC P.finish ≤ 4 * bits qep + 100 * L + 500 := by
    dsimp only [P, redFSPrivUniProg]
    rw [show (2 : ℕ) + 1 = 3 from rfl]
    rdsl_ub!
  unfold fig8AtomicStepBound
  dsimp only [L, B] at hiW hfW ⊢
  omega

private theorem redFSPrivUni_size_le (q qep i : ℕ) (hi : i < qep + 2)
    (hqep : qep ≤ 4096 * q + 100000000) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let P1 := ckas! redFSPrivUniProg (q + 1) B 1 qep maxForwardJumps i
    let P2 := ckas! redFSPrivUniCoinProg (q + 1) B 1 qep maxForwardJumps i
    (compSizeW (ckaOpS B) ckaSampS ckaQueryS P1.init + compSizeW (ckaOpS B) ckaSampS ckaQueryS P1.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P1.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep)) ∧
    (compSizeW (ckaOpS B) ckaSampS ckaQueryS P2.init + compSizeW (ckaOpS B) ckaSampS ckaQueryS P2.handle +
      compSizeW (ckaOpS B) ckaSampS ckaQueryS P2.finish + 400 ≤
      reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep)) := by
  intro B P1 P2
  have hbL := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := q + 1) (by omega)
  have hb0 := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := 0) (by omega)
  have hbi := bits_le_ratchetCostBudget_of_le_linear (q := q) (qep := qep) (x := i) (by omega)
  have hbB : bits B ≤ bits (ratchetCostBudget q qep) := bits_B0_le_ratchetCostBudget q qep
  have hiS : compSizeW (ckaOpS B) ckaSampS ckaQueryS P1.init ≤ 45 * bits (ratchetCostBudget q qep) + 15000 := by
    let mo : Mode := ⟨false, none, i⟩
    refine DFProgSizeBounds.bind_ret_pair_unit_sizeW_le (initFSEStateC_sizeW_le B (q + 1) mo 0 (.bool false)) ?_
    have hmS : mo.tStar = i := rfl
    have hmH : mo.tH = 0 := rfl
    rw [hmS, hmH]
    simp only [exprSizeW_bool]
    omega
  have hhS := ckas! implUniEC_sizeW_le q qep i hi hqep
  have hf1 : compSizeW (ckaOpS B) ckaSampS ckaQueryS P1.finish ≤ 20 * bits (ratchetCostBudget q qep) + 1000 := by
    dsimp only [P1, redFSPrivUniProg]
    rw [show (2 : ℕ) + 1 = 3 from rfl]
    rdsl_ub!
  have hf2 : compSizeW (ckaOpS B) ckaSampS ckaQueryS P2.finish ≤ 20 := by
    dsimp only [P2, redFSPrivUniCoinProg]
    rdsl_ub!
  dsimp only [P1, P2, B, redFSPrivUniProg, redFSPrivUniCoinProg] at hiS hhS hf1 hf2 ⊢
  exact ⟨size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1100) (by decide) (by decide) (by omega),
    size_le_ratchetSizeBudget (C₀ := 300000) (C₁ := 1100) (by decide) (by decide) (by omega)⟩

private theorem redFSPrivUniProg_totalQueries_le (L B Δcka qep maxSkip i q : ℕ) :
    (ckas! redFSPrivUniProg L B Δcka qep maxSkip i).totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧
    (ckas! redFSPrivUniCoinProg L B Δcka qep maxSkip i).totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  constructor <;>
  · simp [CostedReduction.totalQueries, redFSPrivUniProg, redFSPrivUniCoinProg, implUniEC,
      initFSEStateC_queries, implEC, transmitEC, challEC, deliverEC, injectEC, corrEC, vSendC,
      vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksFSC, Comp.queries]
    omega

end EngineSizeParts

/-! ## `fig8RedsInst` boundedness and Stage-2 query bounds -/

section Fig8Instance

open CryptoGames.LibsignalSM (Fig8Adv)
open Computational.Proofs.ReductionDsl.SM.RedCKAPotOK (redCKAAuthBucketProg_makesAtMostQueries
  redCKAPrivProg_makesAtMostQueries redCKAPrivUProg_makesAtMostQueries)
open Computational.Proofs.ReductionDsl.SM.RedPRNGPrivQepPotOK (redPRNGPrivProg_makesAtMostQueries)
open Computational.Proofs.ReductionDsl.SM.RedFSPotOK (redFSPrivUniProg_makesAtMostQueries
  redFSPrivUniCoinProg_makesAtMostQueries)

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)

theorem fig8RedsInst_challSim_gRedBounded (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).challSim
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q qep) :=
  compileSmAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ q qep q
    (challSimProg_parts_le q qep) (challSimProg_size_le q qep hqep)
    (by rw [CryptoGames.SM.challSimProg_totalQueries])

theorem fig8RedsInst_privRedB_gRedBounded (i : ℕ) (hi : i < qep + 1)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).privRedB i)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q qep) :=
  compileSmAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ q qep q
    (privRedBProg_parts_le q qep i (by omega)) (privRedBProg_size_le q qep i (by omega) hqep)
    (by rw [CryptoGames.SM.privRedBProg_totalQueries])

theorem fig8RedsInst_redCKAAuth_gRedBounded (tL : Option ℕ)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) (qep + 1))
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAAuth tL)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) :=
  compileCkaAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redCKAAuthBucketProg_parts_le q qep tL htL) (redCKAAuthBucketProg_size_le q qep tL htL hqep)
    (redCKAAuthBucketProg_totalQueries_le _ _ _ _ _ _ _)

theorem fig8RedsInst_redCKAPriv_gRedBounded (i : ℕ) (hi : i < qep + 1) (tL : Option ℕ)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) i)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPriv tL i)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) :=
  compileCkaAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redCKAPrivProg_parts_le q qep i tL (by omega) htL)
    (redCKAPrivProg_size_le q qep i tL (by omega) htL hqep)
    (by rw [CryptoGames.SM.Construction.redCKAPrivProg_totalQueries]; omega)

theorem fig8RedsInst_redCKAPrivU_gRedBounded (i : ℕ) (hi : i < qep + 1) (tL : Option ℕ)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) i)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPrivU tL i)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) :=
  compileCkaAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redCKAPrivUProg_parts_le q qep i tL (by omega) htL)
    (redCKAPrivUProg_size_le q qep i tL (by omega) htL hqep)
    (redCKAPrivUProg_totalQueries_le _ _ _ _ _ _ _ _)

theorem fig8RedsInst_redPRNGPriv_gRedBounded (i : ℕ) (hi : i < qep + 1) (tL : Option ℕ)
    (htL : tL ∈ CryptoGames.SM.admissibleLastLeakGuesses (2 + 1) i)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redPRNGPriv tL i)
      (fun _ => 1) (fun _ => 0) q (2 + 2 * q) (ratchetCostBudget q qep) :=
  compilePrngAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redPRNGPrivProg_parts_le q qep i tL (by omega) htL)
    (redPRNGPrivProg_size_le q qep i tL (by omega) htL hqep)
    (by rw [CryptoGames.SM.Construction.redPRNGPrivProg_totalQueries]; omega)

theorem fig8RedsInst_redFSPriv_gRedBounded (i : ℕ) (hi : i < qep + 1)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPriv i)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) :=
  compileFsAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redFSPrivUniProg_parts_le q qep i (by omega)) (redFSPrivUni_size_le q qep i (by omega) hqep).1
    (redFSPrivUniProg_totalQueries_le _ _ _ _ _ _ _).1

theorem fig8RedsInst_redFSPrivCoin_gRedBounded (i : ℕ) (hi : i < qep + 1)
    (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded ((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPrivCoin i)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) :=
  compileFsAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam _ _ q qep _
    (redFSPrivUniCoinProg_parts_le q qep i (by omega))
    (redFSPrivUni_size_le q qep i (by omega) hqep).2
    (redFSPrivUniProg_totalQueries_le _ _ _ _ _ _ _).2

local instance : Inhabited Pt := ⟨0⟩

private theorem compileCka_queries (B0 qOut : ℕ) (R : _) (A : Fig8Adv Pt ℓ)
    (hR : CryptoGames.CKA.MakesAtMostQueries (R.eval (fun _ => A) ()) qOut) :
    CryptoGames.CKA.MakesAtMostQueries
      ((Bundles.compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ()) qOut :=
  compileCkaFamily_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam B0 qOut _ _
    (fun s _ => by cases s with
      | bit | i => exact QuerySubsumes.of_eq ((liftP_congr (ckaTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm)
      | kr | kc | ccoins | k =>
        exact Bundles.querySubsumes_liftP_of_support_subset (ckaTargetIface ℓ Pt) _
          (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp))
    (fun g z => .of_eq (Bundles.ckaPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fun _ => rfl) (fun _ => rfl) R A (by rintro (_ | _) <;> rfl) hR

private theorem compileFs_queries (B0 qOut : ℕ) (R : _) (A : Fig8Adv Pt ℓ)
    (hR : CryptoGames.FSAEAD.MakesAtMostQueries (R.eval (fun _ => A) ()) qOut) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      ((Bundles.compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R).eval (fun _ => A) ()) qOut :=
  compileCkaFamily_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam B0 qOut _ _
    (Bundles.fsPureAuxBundle_samp_querySubsumes ℓ Pt C Dh encPt encT idOf lam B0)
    (fun g z => .of_eq (Bundles.fsPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam B0 _ g z))
    (fun _ => rfl) (fun _ => rfl) R A (by rintro (_ | _) <;> rfl) hR

theorem fig8RedsInst_redCKAAuth_queries_stage2 (tL : Option ℕ)
    (A : Fig8Adv Pt ℓ) (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.CKA.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAAuth tL).eval (fun _ => A) ())
      (min (2 * q) (q + 2)) :=
  compileCka_queries Dh encPt C ℓ encT idOf lam _ _ _ A
    (redCKAAuthBucketProg_makesAtMostQueries (K := BitVec 256)
      (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps tL q A hA)

theorem fig8RedsInst_redCKAPriv_queries_stage2 (tL : Option ℕ) (i : ℕ)
    (A : Fig8Adv Pt ℓ) (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.CKA.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPriv tL i).eval (fun _ => A) ())
      (min (2 * q) (q + 2)) :=
  compileCka_queries Dh encPt C ℓ encT idOf lam _ _ _ A
    (redCKAPrivProg_makesAtMostQueries (K := BitVec 256)
      (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps tL i q A hA)

theorem fig8RedsInst_redCKAPrivU_queries_stage2 (tL : Option ℕ) (i : ℕ)
    (A : Fig8Adv Pt ℓ) (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.CKA.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redCKAPrivU tL i).eval (fun _ => A) ())
      (min (2 * q) (q + 2)) :=
  compileCka_queries Dh encPt C ℓ encT idOf lam _ _ _ A
    (redCKAPrivUProg_makesAtMostQueries (K := BitVec 256)
      (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps tL i q A hA)

theorem fig8RedsInst_redPRNGPriv_queries_stage2 (tL : Option ℕ) (i : ℕ)
    (A : Fig8Adv Pt ℓ) (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.PRFPRNG.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redPRNGPriv tL i).eval (fun _ => A) ())
      (min (2 + 2 * q) (min (q + 3) (2 * qep + 2))) :=
  compileCkaFamily_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam
    ((q + 1) * (maxForwardJumps + 1)) (min (2 + 2 * q) (min (q + 3) (2 * qep + 2))) _ _
    (fun s _ => by cases s with
      | bit | i => exact QuerySubsumes.of_eq ((liftP_congr (prngTargetIface ℓ Pt) _ (fun _ => rfl) _).trans (id_map _).symm)
      | kr | kc | ccoins | k =>
        exact Bundles.querySubsumes_liftP_of_support_subset (prngTargetIface ℓ Pt) _
          (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp))
    (fun g z => .of_eq (Bundles.prngPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam
      ((q + 1) * (maxForwardJumps + 1)) _ g z))
    (fun _ => rfl) (fun _ => rfl) _ A (by rintro (_ | _) <;> rfl)
    (redPRNGPrivProg_makesAtMostQueries (KC := BitVec 256) (CCoins := BitVec 256)
      (KR := BitVec 256) (K := BitVec 256)
      (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps tL i q A hA)

theorem fig8RedsInst_redFSPriv_queries_stage2 (i : ℕ)
    (A : Fig8Adv Pt ℓ) (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPriv i).eval (fun _ => A) ())
      (min (2 * q) (q + 2)) :=
  compileFs_queries Dh encPt C ℓ encT idOf lam _ _ _ A
    (redFSPrivUniProg_makesAtMostQueries (KC := BitVec 256) (CCoins := BitVec 256)
      (KR := BitVec 256) (K := BitVec 256)
      (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps i q A hA)

theorem fig8RedsInst_redFSPrivCoin_queries_stage2 (i : ℕ)
    (A : Fig8Adv Pt ℓ) (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      (((Bundles.fig8RedsInst Dh encPt C codec ℓ encT idOf lam qep q).redFSPrivCoin i).eval (fun _ => A) ())
      (min (2 * q) (q + 2)) :=
  compileFs_queries Dh encPt C ℓ encT idOf lam _ _ _ A
    (redFSPrivUniCoinProg_makesAtMostQueries (KC := BitVec 256) (CCoins := BitVec 256)
      (KR := BitVec 256) (K := BitVec 256)
      (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep maxForwardJumps i q A hA)

end Fig8Instance

end Computational.Proofs.SessionCostedFig8.ProgBounds

-- AUTO-BRIDGE BEGIN
export Computational.Proofs.SessionCostedFig8.ProgBoundsDefs (
  const_le_fig8AtomicStepBound
  linear_le_fig8AtomicStepBound
  compiled_totalCost_le_ratchetCostBudget
  compiled_le_ratchetCostBudget
  dummy_le_ratchetCostBudget
  ckaOpMacro_cost_le
)
-- AUTO-BRIDGE END
