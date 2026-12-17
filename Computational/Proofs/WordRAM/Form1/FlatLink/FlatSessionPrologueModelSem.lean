/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import restrictAnsPred, eqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import flatLiftStage1ToOut, flatR2QBufOK, advContOfCfg, RAMKindBudgetAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, hybImpl, hybS0CapBudget, hybLiftMP_adv, hybLiftMP_coin appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness -- proof-setup: allow-public-import AnswersFitAt appears in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch

/-! # Flat Bank-`0..3` Model → Session Query-Bound & Honest-Semantics Bridges (`FlatSessionPrologueModelSem`) -/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem
open OracleComp OracleSpec
open CryptoVerification.E2E (stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessGA mprimAnsBudget simMPrimAdv)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec RAMCfg RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep TwoStageRAMTransducer TwoStageWireSpec
  ShortAnsAt ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase packBits
  ramCanonQueriesWhere ramInstrPreCost ramLoad ramRunHaltsAt ramRunPhase ramRunWithin ramStep
  ramStepWithin restrictAnsAt specAnsAt stepFuel supportAnsAt unpackWords wordsFor)
open SessionPrim (sessPrimImpl)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (eqOnAnsPred
  restrictAnsAt_eq_restrictAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase (oracleComp_bind_congr_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessSem (adv_query_step_next
  isQueryBoundP_bind_zero_left isQueryBoundP_liftComp_unif_zero
  isQueryBoundP_ramStepWithin_nonquery pc_isSome_of_noFault ramKindBudgetAt_step_nonquery
  ramKindBudgetAt_step_query ramStepWithin_det_of_nonQueryNonRand ramStepWithin_query_classify
  ramStepWithin_rand_classify shortAnsNonemptyAt_sum simulateQ_restrictAnsAt_liftComp_unif
  simulateQ_restrictAnsPred_liftComp_unif supportAnsAt_ramStepWithin_nonquery_eq)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (capInrChal)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt clsPredTwoSum)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv simPrimCoin
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (sessPrimImpl_shortAnsAt_allCapBudget)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybImpl hybLiftMP_adv
  hybLiftMP_coin hybS0CapBudget liftMPrimToHybS0 shortAnsAt_hybAdv_inl_inl_iff
  shortAnsAt_hybCoin_inl_iff simPrimAdv_hybImpl_liftMPrimToHybS0)
open Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase (hybChainOfId hybChainOfSum)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  ramRunHaltsFlat relocQNextCfg)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatModelPausedAdvOKAt
  RAMKindBudgetAt advContOfCfg flatLiftStage1ToOut flatR2QBufOK)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A (decode_of_flatR2QBufOK_true
  support_evalRAMPhase_of_haltsFlat)
/-! ## §1. Generic `flatLiftStage1ToOut`, `ramRunHaltsFlat`, & Loop Query-Bound Bridges -/
/-- Decidable `MPrimGA`-only predicate on `unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)`. -/
abbrev flatMPrimPred {Pt : Type} [BitCodec Pt] {ℓ : ℕ} :
    (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain → Prop :=
  fun q => (match q with | .inr (.inl _) => true | _ => false) = true
/-- Decidable `SessGA`-only predicate on `unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)`. -/
abbrev flatSessPred {Pt : Type} [BitCodec Pt] {ℓ : ℕ} :
    (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain → Prop :=
  fun q => (match q with | .inr (.inr _) => true | _ => false) = true
/-- Unified query-bound predicate selector (`true`: `MPrimGA`, `false`: `SessGA`). -/
abbrev flatQBPred {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (isM : Bool) :
    (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain → Prop :=
  match isM with | true => flatMPrimPred | false => flatSessPred
instance instDecFlatQBPred {Pt : Type} [BitCodec Pt] {ℓ : ℕ} (isM : Bool) :
    DecidablePred (flatQBPred (Pt := Pt) (ℓ := ℓ) isM) :=
  match isM with
  | true => inferInstanceAs (DecidablePred flatMPrimPred)
  | false => inferInstanceAs (DecidablePred flatSessPred)
/-- Prefix-only predicate on `unifSpec + (HybS0 w ℓ Pt + G)` (`MPrimGA` queries only). -/
abbrev flatPrefPredSum (w ℓ : ℕ) (Pt : Type) {ιG : Type} (G : OracleSpec.{0, 0} ιG)
    [BitCodec Pt] [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)] :
    (unifSpec + (HybS0 w ℓ Pt + G)).Domain → Prop :=
  fun q => liftPred (fun t => match t with | .inl (.inl _) => true | _ => false) q = true
/-- Prefix-only predicate on `unifSpec + HybS0 w ℓ Pt` (`MPrimGA` queries only). -/
abbrev flatPrefPredCoin (w ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (unifSpec + HybS0 w ℓ Pt).Domain → Prop :=
  fun q => liftPred (fun t => match t with | .inl _ => true | _ => false) q = true
/-- Bind-zero helper: if `X` makes `0` `pred` queries and every `K a` makes `≤ B`, then `X >>= K`
makes `≤ B`. -/
theorem isQueryBoundP_bind_zero_left_flat {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {X : OracleComp spec α} {K : α → OracleComp spec β} {pred : spec.Domain → Prop}
    [DecidablePred pred] {B : ℕ}
    (hX : IsQueryBoundP X pred 0) (hK : ∀ a ∈ support X, IsQueryBoundP (K a) pred B) :
    IsQueryBoundP (X >>= K) pred B :=
  isQueryBoundP_bind_zero_left hX hK
section QBHelpers
variable {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
local notation "spMS" => MPrimGA ℓ Pt + SessGA ℓ
local notation "bdMS" aS:max => ansBudgetSum (mprimAnsBudget ℓ) aS
local notation "rsMS" aS:max X:max => simulateQ (restrictAnsAt (spec := spMS) (bdMS aS)) X
omit [BitCodec Pt] in
private theorem isQueryBoundP_flatLiftStage1ToOut_zero_single {ιOut : Type}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ}
    (embQ : (MPrimGA ℓ Pt).Domain → spec_out.Domain)
    (hRange : ∀ pq, (MPrimGA ℓ Pt).Range pq = spec_out.Range (embQ pq))
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLift : ∀ pq, simulateQ (restrictAnsAt (spec := spec_out) ansOut) (liftMP pq) =
      (fun a : (specAnsAt spec_out ansOut).Range (embQ pq) => (hRange pq).mpr a.1) <$>
        (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inr (embQ pq)) :
          OracleComp (unifSpec + specAnsAt spec_out ansOut)
            ((specAnsAt spec_out ansOut).Range (embQ pq))))
    {P : spec_out.Domain → Bool} (hP : ∀ pq, P (embQ pq) = false)
    {α : Type} (dflt : α) (X : OracleComp (unifSpec + spMS) α) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (flatLiftStage1ToOut liftMP dflt X))
      (fun q => liftPred P q = true) 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp [flatLiftStage1ToOut]
  | query_bind q _ ih =>
      rcases q with u | (pq | sq)
      · simp only [flatLiftStage1ToOut, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, restrictAnsAt]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2
          ⟨Or.inl (by simp [liftPred]), fun v => by simp only [liftPred, Bool.false_eq_true, ↓reduceIte]; exact ih v⟩
      · simp only [flatLiftStage1ToOut, OracleComp.construct_query_bind, simulateQ_bind]
        refine isQueryBoundP_bind_zero_left ?_ fun a _ => ih a
        rw [hLift pq, map_eq_bind_pure_comp]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2
          ⟨Or.inl (by simp [liftPred, hP pq]), fun _ => by simp⟩
      · simp [flatLiftStage1ToOut]
private theorem isQueryBoundP_flatLiftStage1ToOut_bind_single {ιOut : Type}
    {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSess : (SessGA ℓ).Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    (embQ : (MPrimGA ℓ Pt).Domain → spec_out.Domain)
    (hRange : ∀ pq, (MPrimGA ℓ Pt).Range pq = spec_out.Range (embQ pq))
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hLiftEq : ∀ pq {γ : Type} (k : (MPrimGA ℓ Pt).Range pq → OracleComp (unifSpec + spec_out) γ),
      (liftMP pq >>= k) =
        (liftM (OracleSpec.query (spec := unifSpec + spec_out) (.inr (embQ pq))) >>=
          fun a => k ((hRange pq).mpr a)))
    (pred : (unifSpec + specAnsAt spec_out ansOut).Domain → Prop) [DecidablePred pred]
    (hUnif : ∀ u, ¬ pred (.inl u)) (hPredT : ∀ pq, pred (.inr (embQ pq)))
    (hShort : ∀ pq (a : spec_out.Range (embQ pq)), ShortAnsAt spec_out ansOut (embQ pq) a →
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq ((hRange pq).mpr a))
    {α β γ : Type} (dflt : α) (X : OracleComp (unifSpec + spMS) α)
    (K₀ : α → OracleComp (unifSpec + spMS) β) (K₁ : α → OracleComp (unifSpec + spec_out) γ)
    {B : ℕ} (hX0 : IsQueryBoundP (rsMS ansSess X) flatSessPred 0)
    (hBind : IsQueryBoundP (rsMS ansSess (X >>= K₀)) flatMPrimPred B)
    (hK : ∀ a q_sub, IsQueryBoundP (rsMS ansSess (K₀ a)) flatMPrimPred q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (K₁ a)) pred q_sub) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (flatLiftStage1ToOut liftMP dflt X >>= K₁))
      pred B := by
  induction X using OracleComp.inductionOn generalizing B with
  | pure a =>
      simp only [flatLiftStage1ToOut, OracleComp.construct_pure, pure_bind] at hBind ⊢
      exact hK a B hBind
  | query_bind q _ ih =>
      rcases q with u | (pq | sq)
      · simp only [flatLiftStage1ToOut, OracleComp.construct_query_bind, bind_assoc,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hX0 hBind ⊢
        obtain ⟨_, hX0'⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hX0
        obtain ⟨_, hBind'⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hBind
        refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inl (hUnif u), fun v => ?_⟩
        simp only [hUnif u, ↓reduceIte]; rw [← simulateQ_bind]
        exact ih v (by simpa using hX0' v) (by simpa using hBind' v)
      · simp only [flatLiftStage1ToOut, OracleComp.construct_query_bind, bind_assoc, hLiftEq pq,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
          Function.comp_apply, pure_bind] at hX0 hBind ⊢
        obtain ⟨_, hX0'⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hX0
        obtain ⟨hB1, hBind'⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hBind
        refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr (hB1.resolve_left (by simp)), fun a => ?_⟩
        simp only [hPredT pq, ↓reduceIte]; rw [← simulateQ_bind]
        have hIn := (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ)
          (mprimAnsBudget ℓ) ansSess pq ((hRange pq).mpr a.1)).2 (hShort pq a.1 a.2)
        exact ih ((hRange pq).mpr a.1) (by simpa using hX0' ⟨_, hIn⟩) (by simpa using hBind' ⟨_, hIn⟩)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
          bind_assoc, Function.comp_apply, pure_bind] at hX0
        rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 hX0).1 with hF | hLt
        · simp at hF
        · omega
/-- Transfers a combined Stage-1 + Stage-2 `MPrimGA` query bound `B` through
`flatLiftStage1ToOut (hybLiftMP_adv w ℓ W_leaf)` to any Stage-2 continuation `K₁`. -/
theorem isQueryBoundP_flatLiftStage1ToOut_bind_adv {w : ℕ} {ιW : Type}
    (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansSess : (SessGA ℓ).Domain → ℕ} {bChal : W_leaf.Domain → ℕ} {α β γ : Type} (dflt : α)
    (X : OracleComp (unifSpec + spMS) α) (K₀ : α → OracleComp (unifSpec + spMS) β)
    (K₁ : α → OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) γ) {B : ℕ}
    (hX0 : IsQueryBoundP (rsMS ansSess X) flatSessPred 0)
    (hBind : IsQueryBoundP (rsMS ansSess (X >>= K₀)) flatMPrimPred B)
    (hK : ∀ a q_sub, IsQueryBoundP (rsMS ansSess (K₀ a)) flatMPrimPred q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) bChal)) (K₁ a))
        (flatPrefPredSum w ℓ Pt W_leaf) q_sub) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) bChal))
        (flatLiftStage1ToOut (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) dflt X >>= K₁))
      (flatPrefPredSum w ℓ Pt W_leaf) B :=
  isQueryBoundP_flatLiftStage1ToOut_bind_single (spec_out := HybS0 w ℓ Pt + W_leaf)
    (ansOut := ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) bChal)
    (fun pq => .inl (.inl ⟨pq⟩)) (fun _ => rfl) (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf)
    (fun _ _ _ => rfl) (flatPrefPredSum w ℓ Pt W_leaf) (fun _ => by simp [liftPred]) (fun _ => rfl)
    (fun pq a ha => (shortAnsAt_hybAdv_inl_inl_iff (Pt := Pt) (w := w) pq a).1 ha)
    dflt X K₀ K₁ hX0 hBind hK
/-- Coin-mode twin of `isQueryBoundP_flatLiftStage1ToOut_bind_adv`. -/
theorem isQueryBoundP_flatLiftStage1ToOut_bind_coin {w : ℕ} {ansSess : (SessGA ℓ).Domain → ℕ}
    {α β γ : Type} (dflt : α) (X : OracleComp (unifSpec + spMS) α)
    (K₀ : α → OracleComp (unifSpec + spMS) β) (K₁ : α → OracleComp (unifSpec + HybS0 w ℓ Pt) γ)
    {B : ℕ} (hX0 : IsQueryBoundP (rsMS ansSess X) flatSessPred 0)
    (hBind : IsQueryBoundP (rsMS ansSess (X >>= K₀)) flatMPrimPred B)
    (hK : ∀ a q_sub, IsQueryBoundP (rsMS ansSess (K₀ a)) flatMPrimPred q_sub →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt)
        (hybS0CapBudget (Pt := Pt) w ℓ)) (K₁ a)) (flatPrefPredCoin w ℓ Pt) q_sub) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ))
        (flatLiftStage1ToOut (hybLiftMP_coin (Pt := Pt) w ℓ) dflt X >>= K₁))
      (flatPrefPredCoin w ℓ Pt) B :=
  isQueryBoundP_flatLiftStage1ToOut_bind_single (spec_out := HybS0 w ℓ Pt)
    (ansOut := hybS0CapBudget (Pt := Pt) w ℓ) (fun pq => .inl ⟨pq⟩) (fun _ => rfl)
    (hybLiftMP_coin (Pt := Pt) w ℓ) (fun _ _ _ => rfl) (flatPrefPredCoin w ℓ Pt)
    (fun _ => by simp [liftPred]) (fun _ => rfl)
    (fun pq a ha => (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) pq a).1 ha)
    dflt X K₀ K₁ hX0 hBind hK
end QBHelpers
private theorem support_restrictAnsAt_nonempty {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansB : spec.Domain → ℕ} (hNE : ShortAnsNonemptyAt spec ansB)
    {α : Type} (mx : OracleComp (unifSpec + spec) α) :
    (supportAnsAt (spec := spec) ansB mx).Nonempty := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp [supportAnsAt]⟩
  | query_bind q _ ih =>
      rcases q with u | sq
      · obtain ⟨a, ha⟩ := ih ⟨0, Nat.zero_lt_succ u⟩
        unfold supportAnsAt at ha ⊢; rw [simulateQ_bind, simulateQ_spec_query]
        exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨⟨0, Nat.zero_lt_succ u⟩, by simp [restrictAnsAt], ha⟩⟩
      · obtain ⟨ans, hShort⟩ := hNE sq; obtain ⟨a, ha⟩ := ih ans
        unfold supportAnsAt at ha ⊢; rw [simulateQ_bind, simulateQ_spec_query]
        exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨ans, by
          simp only [restrictAnsAt, map_eq_bind_pure_comp]
          exact (mem_support_bind_iff _ _ _).2 ⟨⟨ans, hShort⟩, by simp, by simp⟩, ha⟩⟩
/-- From `ramRunHaltsFlat` and `ShortAnsNonemptyAt`, there is at least one reachable halting branch
satisfying `post` with `qP₀ ≤ qP` and `qG₀ ≤ qG`. -/
theorem ramRunHaltsFlat_exists_halt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hNE : ShortAnsNonemptyAt spec ansB) :
    ∀ {fuel qP₀ qG₀ wP₀ : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spec w p maxTime Q S ansB memOK post fuel qP₀ qG₀ wP₀ c →
      ∃ out snap tU qP qG wP, qP₀ ≤ qP ∧ qG₀ ≤ qG ∧ post out snap tU qP qG wP
  | 0, _, _, _, _, h => False.elim h
  | _ + 1, qP₀, qG₀, wP₀, c, ⟨_, _, _, _, _, hStep⟩ => by
      obtain ⟨st, hst⟩ := support_restrictAnsAt_nonempty hNE
        (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)
      have hNext := hStep st hst
      cases st with
      | fault => exact False.elim hNext
      | halt out c' => exact ⟨out, ⟨c'.data, c'.touched⟩, c'.time, qP₀, qG₀, wP₀, le_rfl, le_rfl,
          hNext.2.2.2.2⟩
      | next c' =>
          obtain ⟨out, snap, tU, qP, qG, wP, hqP, hqG, hPost⟩ := ramRunHaltsFlat_exists_halt hNE hNext
          exact ⟨out, snap, tU, qP, qG, wP, by split_ifs at hqP <;> omega,
            by split_ifs at hqG <;> omega, hPost⟩
private theorem ramStepWithin_query_eq {ιS : Type} (sp : OracleSpec ιS)
    [BitCodec sp.Domain] [BitCodec (Σ q : sp.Domain, sp.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {ptr len outR outLen : Fin r}
    {q : sp.Domain} {rem : List Bool} (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T)
    (hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := sp.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    ramStepWithin (spec := sp) w RAMMacros.none T p c =
      (liftM (OracleSpec.query (spec := unifSpec + sp) (.inr q)) >>= fun ans =>
        let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', sp.Range q')
        let c' := relocQNextCfg w c ptr len outR outLen bits
        if Fits w bits.length ∧ Fits w (c.data.regs outR + (packBits w bits).length) then
          if c'.time ≤ T then pure (RAMStep.next c') else pure RAMStep.fault
        else pure RAMStep.fault) := by
  unfold ramStepWithin ramStep; rw [hp]; dsimp only [ramInstrPreCost, relocQNextCfg]
  simp only [show c.time + (1 + wordsFor w (c.data.regs len)) ≤ T by omega,
    ↓reduceIte, hFit, hDec, bind_assoc]
  exact bind_congr fun _ => by split_ifs <;> simp_all [pure_bind, Finset.union_assoc]
section PhaseQB
variable {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
local notation "spMS" => MPrimGA ℓ Pt + SessGA ℓ
local notation "bdMS" aS:max => ansBudgetSum (mprimAnsBudget ℓ) aS
local notation "rsMS" aS:max X:max => simulateQ (restrictAnsAt (spec := spMS) (bdMS aS)) X
private theorem isQueryBoundP_bind_of_ramRunHaltsFlat
    {r w maxTime Q S n_sess : ℕ} {p : RAMProgram r}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {allowSess : Bool} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} {β : Type}
    (isM : Bool) (hAllow : isM = false → allowSess = false)
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNE : isM = true → ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) ∧
      ShortAnsNonemptyAt (SessGA ℓ) ansSess)
    (K : Option (List Bool × RAMCfg r) → OracleComp (unifSpec + specAnsAt spMS (bdMS ansSess)) β) :
    ∀ {fuel qP₀ qG₀ wP₀ qRem : ℕ} {c : RAMCfg r},
      ramRunHaltsFlat spMS w p maxTime Q S (bdMS ansSess) memOK post fuel qP₀ qG₀ wP₀ c →
      ramCanonQueriesWhere spMS w (flatR2QBufOK Pt ℓ n_sess qPredSess allowSess)
        p maxTime (bdMS ansSess) fuel c →
      (∀ out c' tU qP qG wP, post out ⟨c'.data, c'.touched⟩ tU qP qG wP → qP₀ ≤ qP →
        (isM = true → qP - qP₀ ≤ qRem) ∧
        IsQueryBoundP (K (some (out, c'))) (flatQBPred isM) (if isM then qRem - (qP - qP₀) else 0)) →
      IsQueryBoundP (rsMS ansSess (ramRunWithin (spec := spMS) w RAMMacros.none p maxTime fuel c) >>= K)
        (flatQBPred isM) (if isM then qRem else 0)
  | 0, _, _, _, _, _, hH, _, _ => False.elim hH
  | _ + 1, qP₀, qG₀, wP₀, qRem, c, hH, hC, hK => by
      obtain ⟨_, _, _, _, _, hStep⟩ := hH
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault spMS (hStep .fault)
      unfold ramRunWithin; rw [simulateQ_bind, bind_assoc]
      cases instr with
      | query ptr len outR outLen =>
          obtain ⟨hPre, hFit, q, rem, hDec, hNext⟩ := ramStepWithin_query_classify spMS hp (hStep .fault)
          have hC1 := hC.1; rw [hp] at hC1
          have hQBufT : flatR2QBufOK Pt ℓ n_sess qPredSess true (c.data.regs len)
              (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) :=
            (hC1 hPre).elim Or.inl fun h => Or.inr ⟨rfl, h.2⟩
          rw [ramStepWithin_query_eq spMS hp hPre hFit hDec, simulateQ_bind, simulateQ_spec_query]
          simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
          refine (isQueryBoundP_query_bind_iff _ _ _ _).2 ?_
          rcases decode_of_flatR2QBufOK_true hLawMP hLawS hQBufT hDec with
            ⟨pq, rfl, hBs, _⟩ | ⟨sq, rfl, _, _, _, hBs, _⟩
          · have hHeadF : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? =
                some false := by rw [hBs]; rfl
            have stepInl : ∀ (a : { x // ShortAnsAt spMS (bdMS ansSess) (.inl pq) x }),
                let bits := BitCodec.encode (⟨.inl pq, a.1⟩ : Σ q', (spMS).Range q')
                let c' := relocQNextCfg w c ptr len outR outLen bits
                Fits w bits.length ∧ Fits w (c.data.regs outR + (packBits w bits).length) ∧ c'.time ≤ maxTime ∧
                ramRunHaltsFlat spMS w p maxTime Q S (bdMS ansSess) memOK post _ (qP₀ + 1) qG₀
                  (wP₀ + (c'.time - c.time - 1)) c' ∧
                ramCanonQueriesWhere spMS w (flatR2QBufOK Pt ℓ n_sess qPredSess allowSess)
                  p maxTime (bdMS ansSess) _ c' := fun a => by
              obtain ⟨hF1, hF2, hT1, hIn⟩ := hNext a.1 a.2
              have hN := hStep (.next _) hIn
              simp only [hp, hHeadF, beq_self_eq_true, ↓reduceIte, Bool.not_true,
                Bool.and_false, Bool.false_eq_true] at hN
              exact ⟨hF1, hF2, hT1, hN, hC.2 (.next _) hIn⟩
            cases isM with
            | false =>
                refine ⟨Or.inl (by simp [flatQBPred]), fun a => ?_⟩
                obtain ⟨hF1, hF2, hT1, hN, hCN⟩ := stepInl a
                simp only [hF1, hF2, and_self, hT1, ↓reduceIte, simulateQ_pure,
                  pure_bind, flatQBPred, Bool.false_eq_true]
                exact isQueryBoundP_bind_of_ramRunHaltsFlat false hAllow hLawMP hLawS hNE K
                  (qRem := qRem) hN hCN fun out c'' tU qP qG wP hP _ =>
                    ⟨fun h => Bool.noConfusion h, (hK out c'' tU qP qG wP hP (by omega)).2⟩
            | true =>
                obtain ⟨hNEM, hNES⟩ := hNE rfl; obtain ⟨a0, ha0⟩ := hNEM pq
                obtain ⟨_, _, _, hN0, _⟩ := stepInl ⟨a0, (shortAnsAt_sum_inl_iff _ _ pq a0).2 ha0⟩
                obtain ⟨outH, snH, tUH, qPH, qGH, wPH, hqPH, _, hPostH⟩ :=
                  ramRunHaltsFlat_exists_halt (shortAnsNonemptyAt_sum hNEM hNES) hN0
                have := (hK outH ⟨0, snH.data, 0, 0, snH.touched⟩ tUH qPH qGH wPH hPostH (by omega)).1 rfl
                refine ⟨Or.inr (by simp; omega), fun a => ?_⟩
                obtain ⟨hF1, hF2, hT1, hN, hCN⟩ := stepInl a
                simp only [hF1, hF2, and_self, hT1, ↓reduceIte, simulateQ_pure,
                  pure_bind, flatQBPred]
                exact isQueryBoundP_bind_of_ramRunHaltsFlat true hAllow hLawMP hLawS hNE K
                  (qP₀ := qP₀ + 1) (qRem := qRem - 1) hN hCN fun out c'' tU qP qG wP hP _ =>
                    let hKP := hK out c'' tU qP qG wP hP (by omega)
                    ⟨fun _ => by have := hKP.1 rfl; omega,
                     isQueryBoundP_mono_nat hKP.2 (by simp only [↓reduceIte]; omega)⟩
          · cases isM with
            | false =>
                exfalso; have hAF := hAllow rfl
                rcases hC1 hPre with ⟨_, hBs'⟩ | ⟨hT, _⟩
                · rw [hBs'] at hBs; exact absurd (List.cons.inj hBs).1 (by decide)
                · rw [hAF] at hT; cases hT
            | true =>
                have hHeadT : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? =
                    some true := by rw [hBs]; rfl
                refine ⟨Or.inl (by simp [flatQBPred]), fun a => ?_⟩
                obtain ⟨hF1, hF2, hT1, hIn⟩ := hNext a.1 a.2
                simp only [flatQBPred, Bool.false_eq_true, ↓reduceIte, relocQNextCfg, hF1, hF2,
                  and_self, hT1, simulateQ_pure, pure_bind] at hT1 ⊢
                exact isQueryBoundP_bind_of_ramRunHaltsFlat true hAllow hLawMP hLawS hNE K
                  (by simpa [hp, hHeadT, AutoFlatlinkAdvLoop.AdvQueryNextCfg] using hStep (.next _) hIn)
                  (hC.2 (.next _) hIn) hK
      | _ =>
          refine isQueryBoundP_bind_zero_left
            (isQueryBoundP_ramStepWithin_nonquery _ (by intro u h; cases isM <;> simp [flatQBPred] at h)
              (by intro _ _ _ _; rw [hp]; simp)) fun st hst => ?_
          have hNext := hStep st hst
          cases st with
          | fault => exact False.elim hNext
          | halt out c' =>
              simp only [simulateQ_pure, pure_bind]
              simpa only [Nat.sub_self, Nat.sub_zero] using
                (hK out c' c'.time qP₀ qG₀ wP₀ hNext.2.2.2.2 le_rfl).2
          | next c' =>
              exact isQueryBoundP_bind_of_ramRunHaltsFlat isM hAllow hLawMP hLawS hNE K
                (by simpa [hp] using hNext) (hC.2 (.next c') hst) hK
/-- Phase-level `0` `SessGA`-query wrapper for `isQueryBoundP_bind_of_ramRunHaltsFlat`. -/
theorem isQueryBoundP_sess_zero_evalRAMPhase_of_flat {r w T Q S n_sess : ℕ} {p : RAMProgram r}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hH : RAMPhaseHaltsFlat spMS w p T Q S (bdMS ansSess) memOK post snap bs)
    (hC : RAMPhaseCanonQueriesWhere spMS w (flatR2QBufOK Pt ℓ n_sess qPredSess false) p T
      (bdMS ansSess) snap bs) :
    IsQueryBoundP (rsMS ansSess (evalRAMPhase (spec := spMS) w RAMMacros.none p T snap bs))
      flatSessPred 0 := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH
  unfold evalRAMPhase ramRunPhase; simp only [hLoad, simulateQ_bind]
  exact isQueryBoundP_bind_of_ramRunHaltsFlat false (fun _ => rfl) hLawMP hLawS
    (fun h => Bool.noConfusion h) _ (qRem := 0) hRun (hC c₀ hLoad)
    fun _ _ _ _ _ _ _ _ => ⟨fun h => Bool.noConfusion h, by simp [flatQBPred, simulateQ_pure]⟩
/-- Phase-level `MPrimGA`-query bind wrapper for `isQueryBoundP_bind_of_ramRunHaltsFlat`. -/
theorem isQueryBoundP_mprim_bind_evalRAMPhase_of_flat {r w T Q S n_sess qRem : ℕ} {p : RAMProgram r}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {allowSess : Bool} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {β : Type}
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNEM : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (hNES : ShortAnsNonemptyAt (SessGA ℓ) ansSess)
    (hH : RAMPhaseHaltsFlat spMS w p T Q S (bdMS ansSess) memOK post snap bs)
    (hC : RAMPhaseCanonQueriesWhere spMS w (flatR2QBufOK Pt ℓ n_sess qPredSess allowSess) p T
      (bdMS ansSess) snap bs)
    (K : List Bool × RAMSnapshot r → OracleComp (unifSpec + specAnsAt spMS (bdMS ansSess)) β)
    (hK : ∀ out snap' tU qP qG wP, post out snap' tU qP qG wP →
      qP ≤ qRem ∧ IsQueryBoundP (K (out, snap')) flatMPrimPred (qRem - qP)) :
    IsQueryBoundP (rsMS ansSess (evalRAMPhase (spec := spMS) w RAMMacros.none p T snap bs) >>= K)
      flatMPrimPred qRem := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH
  unfold evalRAMPhase ramRunPhase; simp only [hLoad, simulateQ_bind, bind_assoc]
  exact isQueryBoundP_bind_of_ramRunHaltsFlat true (fun h => Bool.noConfusion h) hLawMP hLawS
    (fun _ => ⟨hNEM, hNES⟩) _ (qRem := qRem) hRun (hC c₀ hLoad) fun out c' tU qP qG wP hP _ =>
      let ⟨h1, h2⟩ := hK out ⟨c'.data, c'.touched⟩ tU qP qG wP hP
      ⟨fun _ => by omega,
       by simpa only [flatQBPred, ↓reduceIte, Nat.sub_zero, simulateQ_pure, pure_bind] using h2⟩
/-- Unified `evalRAMPhase` bind query-bound helper. -/
theorem isQueryBoundP_r2_bind_flat {r w T₂ n_sess qP1_rem qP2 : ℕ} {p₂ : RAMProgram r}
    {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {sn₂ : RAMSnapshot r} {inp : List Bool} {γ : Type}
    {post₂ : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} (isM : Bool)
    (hLawMP : LawfulBitCodec (MPrimGA ℓ Pt).Domain) (hLawS : LawfulBitCodec (SessGA ℓ).Domain)
    (hNEM : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (hNES : ShortAnsNonemptyAt (SessGA ℓ) ansSess)
    (hHP : RAMPhaseHaltsFlat spMS w p₂ T₂ T₂ (bankSz w) (bdMS ansSess)
      (fun s => ∀ x ∈ s, x < bankSz w) post₂ sn₂ inp)
    (hC : RAMPhaseCanonQueriesWhere spMS w (flatR2QBufOK Pt ℓ n_sess qPredSess false) p₂ T₂
      (bdMS ansSess) sn₂ inp)
    (k : List Bool × RAMSnapshot r → OracleComp (unifSpec + spMS) γ)
    (hk : ∀ out sn tU qP' qG' wP', post₂ out sn tU qP' qG' wP' →
      (isM = true → qP' ≤ qP2) ∧
      IsQueryBoundP (rsMS ansSess (k (out, sn))) (flatQBPred isM)
        (if isM then qP1_rem + (qP2 - qP') else 0)) :
    IsQueryBoundP (rsMS ansSess (evalRAMPhase (spec := spMS) w RAMMacros.none p₂ T₂ sn₂ inp >>= k))
      (flatQBPred isM) (if isM then qP1_rem + qP2 else 0) := by
  rw [simulateQ_bind]
  cases isM with
  | false =>
      simp only [flatQBPred, Bool.false_eq_true, ↓reduceIte]
      refine isQueryBoundP_bind_zero_left
        (isQueryBoundP_sess_zero_evalRAMPhase_of_flat hLawMP hLawS hHP hC) fun ⟨out, sn⟩ hRes => ?_
      obtain ⟨tU, qP', qG', wP', hP⟩ := support_evalRAMPhase_of_haltsFlat hHP (out, sn) hRes
      simpa only [flatQBPred, Bool.false_eq_true, ↓reduceIte] using (hk out sn tU qP' qG' wP' hP).2
  | true =>
      simp only [flatQBPred, ↓reduceIte]
      refine isQueryBoundP_mprim_bind_evalRAMPhase_of_flat hLawMP hLawS hNEM hNES hHP hC _
        fun out sn tU qP' qG' wP' hP => ?_
      obtain ⟨hqLe, hK⟩ := hk out sn tU qP' qG' wP' hP
      simp only [flatQBPred, ↓reduceIte] at hK; have hq := hqLe rfl
      exact ⟨by omega, by rwa [show qP1_rem + qP2 - qP' = qP1_rem + (qP2 - qP') by omega]⟩
section FlatLiftZero
variable {w : ℕ} {ιL : Type} {W_leaf : OracleSpec.{0, 0} ιL}
  [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
  {ansLeaf : W_leaf.Domain → ℕ} {α : Type}
private theorem flatLiftStage1_noPred_adv {P : (HybS0 w ℓ Pt + W_leaf).Domain → Bool}
    (hP : ∀ pq, P (.inl (.inl ⟨pq⟩)) = false) (dflt : α) (X : OracleComp (unifSpec + spMS) α) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (flatLiftStage1ToOut (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) dflt X))
      (fun q => liftPred P q = true) 0 :=
  isQueryBoundP_flatLiftStage1ToOut_zero_single (spec_out := HybS0 w ℓ Pt + W_leaf)
    (fun pq => .inl (.inl ⟨pq⟩)) (fun _ => rfl) (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf)
    (fun pq => by
      change simulateQ _ (liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf))
        (.inr (.inl (.inl ⟨pq⟩))))) = _
      rw [simulateQ_spec_query]; rfl) hP dflt X
/-- Generic `flatLiftStage1ToOut (hybLiftMP_adv ...)` makes `0` challenge (`W_leaf`) queries. -/
theorem flatLiftStage1_noChal_adv (dflt : α) (X : OracleComp (unifSpec + spMS) α) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (flatLiftStage1ToOut (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) dflt X))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0 :=
  flatLiftStage1_noPred_adv (fun _ => rfl) dflt X
/-- Generic `flatLiftStage1ToOut (hybLiftMP_adv ...)` makes `0` chain (`SessPrim`) queries. -/
theorem flatLiftStage1_noChain_adv (dflt : α) (X : OracleComp (unifSpec + spMS) α) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansLeaf))
        (flatLiftStage1ToOut (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) dflt X))
      (fun q => liftPred (fun t => (hybChainOfSum w ℓ Pt W_leaf t).isSome) q = true) 0 :=
  flatLiftStage1_noPred_adv (fun _ => rfl) dflt X
/-- Generic `flatLiftStage1ToOut (hybLiftMP_coin ...)` makes `0` chain (`SessPrim`) queries. -/
theorem flatLiftStage1_noChain_coin (dflt : α) (X : OracleComp (unifSpec + spMS) α) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ))
        (flatLiftStage1ToOut (hybLiftMP_coin (Pt := Pt) w ℓ) dflt X))
      (fun q => liftPred (fun t => (hybChainOfId w ℓ Pt t).isSome) q = true) 0 :=
  isQueryBoundP_flatLiftStage1ToOut_zero_single (spec_out := HybS0 w ℓ Pt)
    (fun pq => .inl ⟨pq⟩) (fun _ => rfl) (hybLiftMP_coin (Pt := Pt) w ℓ)
    (fun pq => by
      change simulateQ _ (liftM (OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inr (.inl ⟨pq⟩)))) = _
      rw [simulateQ_spec_query]; rfl)
    (fun _ => rfl) dflt X
end FlatLiftZero
/-- Transfers a `ramStepWithin` non-query step across specs (`S₁ → MPrimGA ℓ Pt + SessGA ℓ`) inside
`IsQueryBoundP`. -/
theorem isQueryBoundP_ramStepWithin_nonquery_transfer {ι1 : Type}
    (S₁ : OracleSpec.{0, 0} ι1) [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {r w T B : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ans₁ : S₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ}
    {β : Type} {K : RAMStep r → OracleComp (unifSpec + spMS) β}
    {P : (unifSpec + specAnsAt spMS (bdMS ansSess)).Domain → Prop} [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u))
    (hNoQ : ∀ ptr len outR outLen, p[c.pc]? ≠ some (.query ptr len outR outLen))
    (hK : ∀ st, st ∈ supportAnsAt (spec := S₁) ans₁ (ramStepWithin (spec := S₁) w RAMMacros.none T p c) →
      IsQueryBoundP (rsMS ansSess (K st)) P B) :
    IsQueryBoundP (rsMS ansSess (ramStepWithin (spec := spMS) w RAMMacros.none T p c >>= K)) P B := by
  rw [simulateQ_bind]
  refine isQueryBoundP_bind_zero_left
    (isQueryBoundP_ramStepWithin_nonquery _ hPUnif hNoQ) fun st hst => hK st ?_
  rwa [supportAnsAt_ramStepWithin_nonquery_eq S₁ spMS _ _ hNoQ]
end PhaseQB
/-- Unified non-query (`rand` + deterministic) congruence step for `ramStepWithin` across specs `S₁`
and `S₂` under any two maps `F`, `G` that commute with uniform `.inl` queries. -/
theorem ramStepWithin_nonquery_bind_congr {ι1 ι2 ιOut : Type}
    (S₁ : OracleSpec ι1) (S₂ : OracleSpec ι2) {Out : OracleSpec ιOut}
    [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {instr : RAMInstr r}
    {ans₁ : S₁.Domain → ℕ} {α β γ : Type}
    (F : OracleComp (unifSpec + S₂) α → OracleComp (unifSpec + Out) γ)
    (G : OracleComp (unifSpec + S₁) β → OracleComp (unifSpec + Out) γ)
    (K₂ : RAMStep r → OracleComp (unifSpec + S₂) α)
    (K₁ : RAMStep r → OracleComp (unifSpec + S₁) β)
    (hp : p[c.pc]? = some instr) (hNQ : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen)
    (hNoFault : .fault ∉ supportAnsAt (spec := S₁) ans₁ (ramStepWithin (spec := S₁) w RAMMacros.none T p c))
    (hRand : ∀ (n : ℕ) (k₂ : Fin (n + 1) → OracleComp (unifSpec + S₂) α)
        (k₁ : Fin (n + 1) → OracleComp (unifSpec + S₁) β),
      (∀ v, F (k₂ v) = G (k₁ v)) →
      F (liftM (OracleSpec.query (spec := unifSpec + S₂) (.inl n)) >>= k₂) =
      G (liftM (OracleSpec.query (spec := unifSpec + S₁) (.inl n)) >>= k₁))
    (hNext : ∀ c', .next c' ∈ supportAnsAt (spec := S₁) ans₁
        (ramStepWithin (spec := S₁) w RAMMacros.none T p c) → F (K₂ (.next c')) = G (K₁ (.next c')))
    (hHalt : ∀ out c', .halt out c' ∈ supportAnsAt (spec := S₁) ans₁
        (ramStepWithin (spec := S₁) w RAMMacros.none T p c) → F (K₂ (.halt out c')) = G (K₁ (.halt out c'))) :
    F (ramStepWithin (spec := S₂) w RAMMacros.none T p c >>= K₂) =
    G (ramStepWithin (spec := S₁) w RAMMacros.none T p c >>= K₁) := by
  by_cases hR : ∃ dst lim, instr = .rand dst lim
  · rcases hR with ⟨dst, lim, rfl⟩
    obtain ⟨_, hAll, hStepR⟩ := ramStepWithin_rand_classify S₁ hp hNoFault
    rw [hStepR S₂, hStepR S₁, bind_assoc, bind_assoc]
    exact hRand _ _ _ fun v => by simp only [pure_bind]; exact hNext _ (hAll v).2
  · obtain ⟨st, hSt₁, hSt₂⟩ := ramStepWithin_det_of_nonQueryNonRand S₁ S₂ hp hNQ (fun d l h => hR ⟨d, l, h⟩)
    rw [hSt₁, hSt₂, pure_bind, pure_bind]
    have hIn : st ∈ supportAnsAt (spec := S₁) ans₁ (ramStepWithin (spec := S₁) w RAMMacros.none T p c) := by
      rw [hSt₁]; simp [supportAnsAt]
    cases st with
    | fault => exact False.elim (hNoFault hIn)
    | next c' => exact hNext c' hIn
    | halt out c' => exact hHalt out c' hIn
/-- Unified `fuelA` adversary-loop induction parameterized by `advEnd` (`2 * bankSz w` for Model,
`bankSz w` for CLI). -/
theorem flatAdvLoop_ind {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K w T_A Q_A Sp_A n_A advEnd : ℕ} {ans_A : G.Domain → ℕ}
    {p_A : RAMProgram r_A} {kindOf : G.Domain → Fin K}
    (hw0 : 0 < w) (hLawG : LawfulBitCodec G.Domain)
    (P : ℕ → (Fin K → ℕ) → RAMCfg r_A → Prop)
    (hQ : ∀ f rem c_A ptr len outR outLen gq,
      p_A[c_A.pc]? = some (.query ptr len outR outLen) →
      c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A →
      Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) →
      BitCodec.decode (α := G.Domain)
        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, []) →
      (BitCodec.encode gq).length ≤ n_A → 0 < rem (kindOf gq) →
      FlatModelPausedAdvOKAt G w T_A Q_A Sp_A n_A ans_A advEnd p_A kindOf gq
        c_A f ptr len outR outLen (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) →
      (∀ ans, ShortAnsAt G ans_A gq ans →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
        let c_A' := relocQNextCfg w c_A ptr len outR outLen bits
        Fits w bits.length ∧ Fits w (c_A.data.regs outR + (packBits w bits).length) ∧
          c_A'.time ≤ T_A ∧ P f (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) c_A') →
      P (f + 1) rem c_A)
    (hNQ : ∀ f rem c_A instr, p_A[c_A.pc]? = some instr →
      (∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen) →
      .fault ∉ supportAnsAt (spec := G) ans_A (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) →
      (∀ c_A', .next c_A' ∈ supportAnsAt (spec := G) ans_A
        (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) → P f rem c_A') →
      (∀ out c_A', .halt out c_A' ∈ supportAnsAt (spec := G) ans_A
        (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) →
        ∃ y r, BitCodec.decode (α := Bool) out = some (y, r)) →
      P (f + 1) rem c_A) :
    ∀ fuelA rem c_A,
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < advEnd)
        (fun out _ => ∃ y r, BitCodec.decode (α := Bool) out = some (y, r)) fuelA c_A ∧
      ramCanonQueriesWhere G w (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A ∧
      RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A →
      P fuelA rem c_A := by
  intro fuelA; induction fuelA with
  | zero => intro _ _ h; exact False.elim h.1
  | succ f ih =>
      intro rem c_A ⟨hH, hC, hK⟩
      obtain ⟨instr, hp⟩ := pc_isSome_of_noFault G (hH.2.2.2.2.2 .fault)
      by_cases hIsQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
      · rcases hIsQ with ⟨ptr, len, outR, outLen, rfl⟩
        obtain ⟨hPre, hFit, gq, hDec, hLen, hStep⟩ := adv_query_step_next hw0 hp hH hC hLawG
        obtain ⟨hRemPos, hKindNext⟩ := ramKindBudgetAt_step_query hK hp hPre hFit hDec
        exact hQ f rem c_A ptr len outR outLen gq hp hPre hFit hDec hLen hRemPos
          (fun ans hSh => let ⟨h1, h2, h3, h4, h5, h6⟩ := hStep ans hSh
            ⟨h1, h2, h3, h4, h5, h6, hKindNext ans hSh h1 h2 h3⟩)
          (fun ans hSh => let ⟨h1, h2, h3, _, h5, h6⟩ := hStep ans hSh
            ⟨h1, h2, h3, ih _ _ ⟨h5, h6, hKindNext ans hSh h1 h2 h3⟩⟩)
      · have hNoI : ∀ ptr len outR outLen, instr ≠ .query ptr len outR outLen :=
          fun a b c d h => hIsQ ⟨a, b, c, d, h⟩
        have hNoQ : ∀ ptr len outR outLen, p_A[c_A.pc]? ≠ some (.query ptr len outR outLen) :=
          fun a b c d h => by rw [hp] at h; cases h; exact hNoI _ _ _ _ rfl
        exact hNQ f rem c_A instr hp hNoI (hH.2.2.2.2.2 .fault)
          (fun c' hIn => ih rem c' ⟨hH.2.2.2.2.2 (.next c') hIn, hC.2 (.next c') hIn,
            ramKindBudgetAt_step_nonquery hK hNoQ hIn⟩)
          (fun out c' hIn => (hH.2.2.2.2.2 (.halt out c') hIn).2.2.2.2)
/-- Transfers `eqOnAnsAt ansSess (f <$> simulateQ (simMPrimAdv MP (SessGA ℓ)) X) Y` to equality of
`stageOneAsProbComp` whenever `X` emits `0` `SessGA` queries under `restrictAnsAt`. -/
theorem stageOneAsProbComp_map_eq_of_eqOnAnsAt
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ansSess : (SessGA ℓ).Domain → ℕ} {α β : Type} (dβ : β)
    (f : α → β) (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α)
    (Y : OracleComp (unifSpec + SessGA ℓ) β)
    (hX0 : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) X) flatSessPred 0)
    (hEq : eqOnAnsAt (spec := SessGA ℓ) ansSess
      (f <$> simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) Y) :
    f <$> stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) =
      stageOneAsProbComp Y := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  have hZero : IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) (fun q => q.isRight = true) 0 := by
    clear hEq; induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
        rw [simulateQ_bind, simulateQ_spec_query] at hX0
        rcases q with u | (pq | sq)
        · simp only [restrictAnsAt, simulateQ_bind, simulateQ_spec_query, simMPrimAdv] at hX0 ⊢
          exact (isQueryBoundP_query_bind_iff _ _ _ _).2
            ⟨Or.inl (by simp), fun v => by simpa using ih v (by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hX0).2 v)⟩
        · simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hX0
          obtain ⟨_, hX0'⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hX0
          rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
          refine isQueryBoundP_bind_zero_left (by rcases pq with p | p <;>
              simp only [simMPrimAdv, ← liftComp_eq_liftM, simulateQ_restrictAnsAt_liftComp_unif,
                isQueryBoundP_liftComp_unif_zero]) fun a ha =>
            ih a (by
              have hS : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a := by
                rcases pq with p | p
                · exact hMp (.inl p) a (by simpa [simMPrimAdv, ← liftComp_eq_liftM,
                    simulateQ_restrictAnsAt_liftComp_unif, support_liftComp] using ha)
                · exact hMp (.inr p) a (by simpa [simMPrimAdv, ← liftComp_eq_liftM,
                    simulateQ_restrictAnsAt_liftComp_unif, support_liftComp] using ha)
              simpa using hX0' ⟨a, (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt)
                (W₂ := SessGA ℓ) _ _ pq a).2 hS⟩)
        · simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hX0
          rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 hX0).1 with hF | hLt <;> [simp at hF; omega]
  have hProj : ∀ (Z : OracleComp (unifSpec + SessGA ℓ) β),
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess) Z)
        (fun q => q.isRight = true) 0 →
      stageOneAsProbComp Z = OracleComp.construct (C := fun _ => ProbComp β) pure
        (fun q _ rec => match q with
          | .inl u => (OracleSpec.query (spec := unifSpec) u : ProbComp (Fin (u + 1))) >>= rec
          | .inr _ => pure dβ)
        (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess) Z) := by
    intro Z hZ; induction Z using OracleComp.inductionOn with
    | pure _ => rfl
    | query_bind q _ ih =>
        rw [simulateQ_bind, simulateQ_spec_query] at hZ
        rcases q with u | sq
        · simp only [restrictAnsAt] at hZ
          unfold stageOneAsProbComp at ih ⊢; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
          exact bind_congr fun v => ih v (by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hZ).2 v)
        · simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hZ
          rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 hZ).1 with hF | hLt <;> [simp at hF; omega]
  have hZeroL : IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (f <$> simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) (fun q => q.isRight = true) 0 := by
    rw [map_eq_bind_pure_comp, simulateQ_bind]
    exact isQueryBoundP_bind_zero_left hZero fun _ _ => by simp
  unfold eqOnAnsAt at hEq
  rw [show f <$> stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) =
    stageOneAsProbComp (f <$> simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) by
      unfold stageOneAsProbComp; rw [simulateQ_map],
    hProj _ hZeroL, hProj _ (by rwa [← hEq]), hEq]
/-! ## §2. Syntactic Long-Query Clamping & Predicate-Guarded Answer Equivalence -/
section FlatAbortLongQueries
/-- Syntactically aborts (returning `dflt`) any `G`-query whose bit-encoding exceeds `n` bits. -/
@[expose] def flatAbortLongQueries {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {α : Type} (n : ℕ) (dflt : α) (mx : OracleComp (unifSpec + G) α) :
    OracleComp (unifSpec + G) α :=
  OracleComp.construct (C := fun _ => OracleComp (unifSpec + G) α) pure
    (fun q _ rec => match q with
      | .inl u => (OracleSpec.query (spec := unifSpec + G) (.inl u) :
          OracleComp (unifSpec + G) (Fin (u + 1))) >>= rec
      | .inr gq =>
          if (BitCodec.encode gq).length ≤ n then
            (OracleSpec.query (spec := unifSpec + G) (.inr gq) :
              OracleComp (unifSpec + G) (G.Range gq)) >>= rec
          else pure dflt) mx
/-- `flatAbortLongQueries n dflt mx` syntactically satisfies `AllGameQueriesFit n`. -/
theorem allGameQueriesFit_flatAbortLongQueries {ιG : Type} {G : OracleSpec ιG} [BitCodec G.Domain]
    {α : Type} (n : ℕ) (dflt : α) (mx : OracleComp (unifSpec + G) α) :
    AllGameQueriesFit n (flatAbortLongQueries n dflt mx) := by
  induction mx using OracleComp.inductionOn with
  | pure _ => simp [flatAbortLongQueries, AllGameQueriesFit]
  | query_bind q _ ih =>
      rcases q with u | gq
      · simp only [flatAbortLongQueries, OracleComp.construct_query_bind, AllGameQueriesFit]; exact ih
      · simp only [flatAbortLongQueries, OracleComp.construct_query_bind]
        by_cases h : (BitCodec.encode gq).length ≤ n
        · simp only [h, ↓reduceIte, AllGameQueriesFit]; exact ⟨h, ih⟩
        · simp only [h, ↓reduceIte, AllGameQueriesFit, OracleComp.construct_pure]
/-- `flatAbortLongQueries` preserves any `IsQueryBoundP` bound. -/
theorem isQueryBoundP_flatAbortLongQueries {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] {α : Type} (n : ℕ) (dflt : α)
    {P : (unifSpec + G).Domain → Prop} [DecidablePred P] {q : ℕ}
    (mx : OracleComp (unifSpec + G) α) (h : IsQueryBoundP mx P q) :
    IsQueryBoundP (flatAbortLongQueries n dflt mx) P q := by
  induction mx using OracleComp.inductionOn generalizing q with
  | pure _ => simp [flatAbortLongQueries]
  | query_bind t _ ih =>
      rw [isQueryBoundP_query_bind_iff] at h
      rcases t with u | gq
      · simp only [flatAbortLongQueries, OracleComp.construct_query_bind]
        rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun v => ih v (h.2 v)⟩
      · simp only [flatAbortLongQueries, OracleComp.construct_query_bind]
        by_cases hLen : (BitCodec.encode gq).length ≤ n
        · simp only [hLen, ↓reduceIte]; rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun a => ih a (h.2 a)⟩
        · simp only [hLen, ↓reduceIte, isQueryBoundP_pure]
/-- `simulateQ (simPrimAdv impl G) (capInrChal q X)` unconditionally makes `≤ q` `G`-queries. -/
theorem isQueryBoundP_simPrimAdv_capInrChal {ιP ιG : Type}
    {Prim : OracleSpec.{0, 0} ιP} {G : OracleSpec.{0, 0} ιG}
    (impl : QueryImpl Prim ProbComp) (q : ℕ)
    (X : OracleComp (unifSpec + (Prim + G)) Bool) :
    IsQueryBoundP (simulateQ (simPrimAdv impl G) (capInrChal q X))
      (fun t => t.isRight = true) q := by
  induction X using OracleComp.inductionOn generalizing q with
  | pure _ => simp [capInrChal]
  | query_bind t mx ih =>
      rcases t with u | (pq | gq)
      · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, simPrimAdv]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).2
          ⟨Or.inl (by simp), fun v => by simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]; exact ih v q⟩
      · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, simPrimAdv, ← liftComp_eq_liftM]
        exact isQueryBoundP_bind_zero_left (isQueryBoundP_liftComp_unif_zero (impl pq)) fun a _ => ih a q
      · cases q with
        | zero => simp [capInrChal]
        | succ q' =>
            simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind,
              simulateQ_spec_query, simPrimAdv]
            exact (isQueryBoundP_query_bind_iff _ _ _ _).2
              ⟨Or.inr (Nat.succ_pos q'), fun a => by simp only [Sum.isRight_inr, ↓reduceIte, Nat.add_sub_cancel]; exact ih a q'⟩
/-- `hybImpl MP` produces `hybS0CapBudget w ℓ`-short answers on every `HybS0 w ℓ Pt` query. -/
theorem hybImpl_shortAnsAt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] {w ℓ : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) :
    AnswersFitAt (hybS0CapBudget (Pt := Pt) w ℓ) (hybImpl (w := w) MP) := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  have hSp := sessPrimImpl_shortAnsAt_allCapBudget (ℓ := ℓ) (Pt := Pt) hPtLe
    MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam
  rintro (⟨p | p⟩ | spq) a ha
  · exact (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) (.inl p) a).2 (hMp (.inl p) a ha)
  · exact (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) (.inr p) a).2 (hMp (.inr p) a ha)
  · exact (shortAnsAt_sum_inr_iff _ _ spq a).2 (hSp spq a ha)
/-- `flatAbortLongQueries n_G dflt` is a no-op under `eqOnAnsAt ansG` whenever `X` satisfies
`AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred X` and `impl` fits `bPrim`. -/
theorem eqOnAnsAt_flatAbortLongQueries_of_shortWhere {ιP ιG : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (impl : QueryImpl Prim ProbComp)
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {n_G : ℕ} {qPred : G.Domain → Prop}
    (hImpl : AnswersFitAt bPrim impl) {α : Type} (dflt : α)
    (X : OracleComp (unifSpec + (Prim + G)) α)
    (hShort : AllGameQueriesShortWhere Prim G bPrim ansG n_G qPred X) :
    eqOnAnsAt (spec := G) ansG
      (simulateQ (simPrimAdv impl G) X)
      (flatAbortLongQueries n_G dflt (simulateQ (simPrimAdv impl G) X)) := by
  have hAbortLift : ∀ {β : Type} (u : ProbComp β) (k : β → OracleComp (unifSpec + G) α),
      flatAbortLongQueries n_G dflt (liftComp u (unifSpec + G) >>= k) =
        liftComp u (unifSpec + G) >>= fun b => flatAbortLongQueries n_G dflt (k b) := by
    intro β u k; induction u using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind n _ ihu =>
        rw [liftComp_bind, liftComp_query, bind_assoc]
        simp only [flatAbortLongQueries]; exact bind_congr ihu
  induction X using OracleComp.inductionOn with
  | pure _ => simp [eqOnAnsAt, flatAbortLongQueries]
  | query_bind q mx ih =>
      unfold eqOnAnsAt; rcases q with u | (pq | gq)
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, flatAbortLongQueries,
          OracleComp.construct_query_bind, restrictAnsAt]; exact bind_congr fun v => ih v (hShort v)
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, ← liftComp_eq_liftM]
        rw [hAbortLift, simulateQ_bind]
        refine oracleComp_bind_congr_support _ _ _ fun a ha => ?_
        rw [simulateQ_restrictAnsAt_liftComp_unif, support_liftComp] at ha
        exact ih a (hShort a (hImpl pq a ha))
      · obtain ⟨_, hLen, hCont⟩ := hShort
        simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, flatAbortLongQueries,
          OracleComp.construct_query_bind, hLen, ↓reduceIte, restrictAnsAt, map_eq_bind_pure_comp,
          bind_assoc, Function.comp_apply, pure_bind]
        exact bind_congr fun (a : { x : G.Range gq // ShortAnsAt G ansG gq x }) => ih a.1 (hCont a.1 a.2)
/-- Monotonicity from `eqOnAnsAt ansB` to `eqOnAnsPred P` whenever `P` implies `ShortAnsAt ansB`. -/
theorem eqOnAnsPred_of_eqOnAnsAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansB : spec.Domain → ℕ} {P : (q : spec.Domain) → spec.Range q → Prop}
    (hSub : ∀ q a, P q a → ShortAnsAt spec ansB q a)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + spec) α}
    (hEq : eqOnAnsAt (spec := spec) ansB oa₁ oa₂) :
    eqOnAnsPred (spec := spec) P oa₁ oa₂ := by
  let emb : QueryImpl (unifSpec + specAnsAt spec ansB) (OracleComp (unifSpec + specAnsPred spec P))
    | .inl u => liftM (OracleSpec.query (spec := unifSpec + specAnsPred spec P) (.inl u))
    | .inr q => (fun a => ⟨a.1, hSub q a.1 a.2⟩) <$>
        liftM (OracleSpec.query (spec := unifSpec + specAnsPred spec P) (.inr q))
  have hComp : ∀ (oa : OracleComp (unifSpec + spec) α),
      simulateQ emb (simulateQ (restrictAnsAt (spec := spec) ansB) oa) =
        simulateQ (restrictAnsPred (spec := spec) P) oa := fun oa => by
    induction oa using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
        rcases q with u | gq
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, restrictAnsPred, emb]
          exact bind_congr ih
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, restrictAnsPred,
            map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
          change simulateQ emb (liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec ansB) (.inr gq))) >>= _ = _
          simp only [simulateQ_spec_query, emb, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
          exact bind_congr fun a => ih a.1
  unfold eqOnAnsPred; rw [← hComp oa₁, ← hComp oa₂, hEq]
private theorem eqOnAnsPred_simPrimAdv_capInrChal_of_isQueryBoundP {ι₀ ιW : Type}
    {S₀ : OracleSpec.{0, 0} ι₀} {W_leaf : OracleSpec.{0, 0} ιW}
    (s0Impl : QueryImpl S₀ ProbComp) {P : (q : W_leaf.Domain) → W_leaf.Range q → Prop}
    {fuel : ℕ} {oa : OracleComp (unifSpec + (S₀ + W_leaf)) Bool}
    (hQB : IsQueryBoundP
      (simulateQ (restrictAnsPred (spec := W_leaf) P) (simulateQ (simPrimAdv s0Impl W_leaf) oa))
      (fun q => q.isRight = true) fuel) :
    eqOnAnsPred (spec := W_leaf) P
      (simulateQ (simPrimAdv s0Impl W_leaf) (capInrChal fuel oa))
      (simulateQ (simPrimAdv s0Impl W_leaf) oa) := by
  have hUnifBind : ∀ {β : Type} (u : ProbComp β) {k : β → OracleComp (unifSpec + specAnsPred W_leaf P) Bool}
      {st : ℕ}, IsQueryBoundP (liftComp u (unifSpec + specAnsPred W_leaf P) >>= k) (fun q => q.isRight = true) st →
      ∀ b ∈ support u, IsQueryBoundP (k b) (fun q => q.isRight = true) st := by
    intro β u; induction u using OracleComp.inductionOn with
    | pure b => intro k st h _ hb; simp at hb; subst hb; simpa [liftComp_pure] using h
    | query_bind n _ ihu =>
        intro k st h b hb
        rw [liftComp_bind, liftComp_query, bind_assoc] at h
        obtain ⟨r, _, hrb⟩ := (mem_support_bind_iff _ _ _).1 hb
        exact ihu r (by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 h).2 r) b hrb
  unfold eqOnAnsPred
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure _ => rfl
  | query_bind q _ ih =>
      rcases q with u | (pq | wq)
      · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, simPrimAdv, restrictAnsPred] at hQB ⊢
        exact bind_congr fun r => ih r (by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2 r)
      · simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, simPrimAdv, ← liftComp_eq_liftM,
          simulateQ_restrictAnsPred_liftComp_unif] at hQB ⊢
        exact oracleComp_bind_congr_support _ _ _ fun a ha =>
          ih a (hUnifBind (s0Impl pq) hQB a (by simpa [← liftComp_eq_liftM, support_liftComp] using ha))
      · simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hQB
        obtain ⟨hB, hCont⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
        cases fuel with
        | zero => exact hB.elim (fun h => absurd rfl h) (by omega)
        | succ fuel' =>
            simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_bind,
              simulateQ_spec_query, simPrimAdv, restrictAnsPred, map_eq_bind_pure_comp,
              bind_assoc, Function.comp_apply, pure_bind]
            exact bind_congr fun a => ih a.1 (by simpa using hCont a)
/-- Shared Stage-2 wrapper: drops `capInrChal Q_G` and `liftMPrimToHybS0` under `eqOnAnsPred`. -/
theorem eqOnAnsPred_cap_lift_of_raw {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {w ℓ Q_G : ℕ}
    (MP : ModelPrimBundle ℓ Pt)
    {ansPred : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop}
    {raw : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool}
    {tgt : OracleComp (unifSpec + SessGA ℓ) Bool}
    (hRaw : eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) raw) tgt)
    (hSessQB : IsQueryBoundP (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred) tgt)
      (fun q => q.isRight = true) Q_G) :
    eqOnAnsPred (spec := SessGA ℓ) ansPred
      (simulateQ (simPrimAdv (hybImpl (w := w) MP) (SessGA ℓ))
        (capInrChal Q_G (liftMPrimToHybS0 w ℓ raw))) tgt :=
  (eqOnAnsPred_simPrimAdv_capInrChal_of_isQueryBoundP (hybImpl (w := w) MP) (by
    rw [simPrimAdv_hybImpl_liftMPrimToHybS0]; unfold eqOnAnsPred at hRaw; rwa [hRaw])).trans
    (by rw [simPrimAdv_hybImpl_liftMPrimToHybS0]; exact hRaw)
end FlatAbortLongQueries
/-! ## §3. Honest-Support Inclusion, `flatLiftStage1ToOut` Identities, & `FlatModelNoAbortPred` -/
section SharedHonestBridges
/-- Honest-`MPrimGA` no-Catch-C-abort contract parameterized by an arbitrary `SessGA` answer
predicate `ansPred` and honest-path snapshot invariants `HPre` / `HPaused` / `HPost`. -/
structure FlatModelNoAbortPred {ιG ιT : Type} {G : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ K : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (w n_A : ℕ) (kindOf : G.Domain → Fin K) (counts : Fin K → ℕ)
    (R : TwoStageRAMTransducer)
    (ws : TwoStageWireSpec G (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T
      Unit PrefixCtx Bool Unit Bool Bool)
    (flip : Bool) (qFuel₁ qFuel₂ : ℕ) (ansSess : (SessGA ℓ).Domain → ℕ)
    (ansPred : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop)
    (InvPre : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvPaused : G.Domain → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (InvPost : ℕ → (Fin K → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R.r → Prop)
    (HPre : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (HPaused : G.Domain → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (HPost : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop) : Prop where
  hInitH : ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) []))),
    HPre qFuel₁ counts p.2
  hPreNoAbort : ∀ fuel rem tRem qPRem wPRem snap gq,
    InvPre (fuel + 1) rem tRem qPRem wPRem snap → HPre (fuel + 1) rem snap →
    0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n_A →
    ∀ p ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
          (stepFuel w R.tPre R.tPreK ws.game gq) snap (BitCodec.encode gq)))),
      match p.1 with
      | [] => False
      | true :: _ => HPaused gq (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2
      | false :: _ => HPre fuel (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2
  hResNoAbort : ∀ gq rem tRem qPRem wPRem snap,
    InvPaused gq rem tRem qPRem wPRem snap → HPaused gq rem snap →
    ∀ p ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes snap [flip]))),
      p.1 ≠ [] ∧ HPost qFuel₂ rem p.2
  hPostNoAbort : ∀ fuel rem tRem qPRem wPRem snap gq,
    InvPost (fuel + 1) rem tRem qPRem wPRem snap → HPost (fuel + 1) rem snap →
    0 < rem (kindOf gq) → (BitCodec.encode gq).length ≤ n_A →
    ∀ p ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
          (stepFuel w R.tPost R.tPostK ws.game gq) snap (BitCodec.encode gq)))),
      p.1 ≠ [] ∧ HPost fuel (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) p.2
section SupportAndLift
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] {ℓ : ℕ}
local notation "spMS" => MPrimGA ℓ Pt + SessGA ℓ
local notation "bdMS" aS:max => ansBudgetSum (mprimAnsBudget ℓ) aS
/-- Predicate-guarded support inclusion: whenever `ansPred` implies `ShortAnsAt (SessGA ℓ) ansSess`,
every element in the `restrictAnsPred ansPred` support lies in `supportAnsAt`. -/
theorem mem_supportAnsAt_of_mem_support_simMPrimAdv_pred (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ansSess : (SessGA ℓ).Domain → ℕ}
    {ansPred : (q : (SessGA ℓ).Domain) → (SessGA ℓ).Range q → Prop}
    (hPredShort : ∀ q a, ansPred q a → ShortAnsAt (SessGA ℓ) ansSess q a)
    {α : Type} {X : OracleComp (unifSpec + spMS) α} {a : α}
    (ha : a ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X))) :
    a ∈ supportAnsAt (spec := spMS) (bdMS ansSess) X := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  induction X using OracleComp.inductionOn with
  | pure _ => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ha; subst ha; simp [supportAnsAt]
  | query_bind q _ ih =>
      unfold supportAnsAt; rw [simulateQ_bind, simulateQ_spec_query]
      rcases q with u | (pq | sq)
      · simp only [simulateQ_bind, simulateQ_spec_query, simMPrimAdv, mem_support_bind_iff] at ha
        obtain ⟨v, _, hv⟩ := ha
        exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp [restrictAnsAt], ih v hv⟩
      · rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind] at ha
        obtain ⟨ans, hans, hv⟩ := (mem_support_bind_iff _ _ _).1 ha
        have hShort : ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq ans := by
          rcases pq with p | p
          · exact hMp (.inl p) ans (by
              simpa [simMPrimAdv, ← liftComp_eq_liftM, simulateQ_restrictAnsPred_liftComp_unif, support_liftComp] using hans)
          · exact hMp (.inr p) ans (by
              simpa [simMPrimAdv, ← liftComp_eq_liftM, simulateQ_restrictAnsPred_liftComp_unif, support_liftComp] using hans)
        exact (mem_support_bind_iff _ _ _).2 ⟨ans, by
          simp only [restrictAnsAt, map_eq_bind_pure_comp, mem_support_bind_iff]
          exact ⟨⟨ans, (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) _ _ pq ans).2 hShort⟩, by simp, by simp⟩,
          ih ans hv⟩
      · rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind] at ha
        obtain ⟨ans, hans, hv⟩ := (mem_support_bind_iff _ _ _).1 ha
        change ans ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) ansPred)
          (liftM (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq)))) at hans
        simp only [simulateQ_spec_query, restrictAnsPred, support_map, Set.mem_image] at hans
        obtain ⟨⟨ans', hPred⟩, _, rfl⟩ := hans
        exact (mem_support_bind_iff _ _ _).2 ⟨ans', by
          simp only [restrictAnsAt, map_eq_bind_pure_comp, mem_support_bind_iff]
          exact ⟨⟨ans', (shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) _ _ sq ans').2
            (hPredShort sq ans' hPred)⟩, by simp, by simp⟩, ih ans' hv⟩
/-- Support inclusion for `restrictAnsAt ansSess` after `simMPrimAdv`. -/
theorem mem_supportAnsAt_of_mem_support_simMPrimAdv (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ansSess : (SessGA ℓ).Domain → ℕ} {α : Type} {X : OracleComp (unifSpec + spMS) α} {a : α}
    (ha : a ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansSess)
      (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X))) :
    a ∈ supportAnsAt (spec := spMS) (bdMS ansSess) X :=
  mem_supportAnsAt_of_mem_support_simMPrimAdv_pred MP hPtLe hP hSpqr (fun _ _ h => h)
    (by simpa [restrictAnsAt_eq_restrictAnsPred] using ha)
private theorem simPrim_hybImpl_flatLiftStage1ToOut_eq (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ιOut ιTgt : Type} {spec_out : OracleSpec ιOut} {spec_tgt : OracleSpec ιTgt}
    (simImpl : QueryImpl (unifSpec + spec_out) (OracleComp spec_tgt))
    (wrap : ∀ {β : Type}, ProbComp β → OracleComp spec_tgt β)
    (hWrapPure : ∀ {β : Type} (b : β), wrap (pure b) = pure b)
    (hWrapBind : ∀ {β₁ β₂ : Type} (u : ProbComp β₁) (k : β₁ → ProbComp β₂),
      wrap (u >>= k) = wrap u >>= fun x => wrap (k x))
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (hSimInl : ∀ n, simImpl (.inl n) = wrap (OracleSpec.query (spec := unifSpec) n))
    (hSimLift : ∀ pq, simulateQ simImpl (liftMP pq) =
      wrap ((primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) pq))
    {ansSess : (SessGA ℓ).Domain → ℕ} {α : Type} (dflt : α) (X : OracleComp (unifSpec + spMS) α)
    (hZero : IsQueryBoundP (simulateQ (restrictAnsAt (spec := spMS) (bdMS ansSess)) X)
      flatSessPred 0) :
    simulateQ simImpl (flatLiftStage1ToOut liftMP dflt X) =
      wrap (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) := by
  have hMp := mprim_shortAnsAt ℓ Pt hPtLe MP hP hSpqr
  have hLiftProb : ∀ {β : Type} (u : ProbComp β)
      (k₁ : β → OracleComp spec_tgt α) (k₂ : β → OracleComp (unifSpec + SessGA ℓ) α),
      (∀ b ∈ support u, k₁ b = wrap (stageOneAsProbComp (k₂ b))) →
      (wrap u >>= k₁) =
        wrap (stageOneAsProbComp ((liftM u : OracleComp (unifSpec + SessGA ℓ) β) >>= k₂)) := by
    intro β u k₁ k₂ hk; rw [← liftComp_eq_liftM (mx := u)]
    induction u using OracleComp.inductionOn with
    | pure b => rw [hWrapPure, pure_bind, liftComp_pure, pure_bind]; exact hk b (by simp)
    | query_bind n mu ihu =>
        have hStep : stageOneAsProbComp
            (liftComp ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= mu)
                (unifSpec + SessGA ℓ) >>= k₂) =
            ((OracleSpec.query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun r =>
              stageOneAsProbComp (liftComp (mu r) (unifSpec + SessGA ℓ) >>= k₂)) := by
          rw [liftComp_bind, bind_assoc]; unfold stageOneAsProbComp
          simp only [simulateQ_bind, liftComp_query]; rfl
        rw [hStep, hWrapBind, hWrapBind, bind_assoc]
        exact bind_congr fun r => ihu r fun b hb => hk b ((mem_support_bind_iff _ _ _).2 ⟨r, by simp, hb⟩)
  induction X using OracleComp.inductionOn with
  | pure _ => simp [flatLiftStage1ToOut, stageOneAsProbComp, hWrapPure]
  | query_bind q _ ih =>
      rw [simulateQ_bind, simulateQ_spec_query] at hZero
      rcases q with u | (pq | sq)
      · simp only [restrictAnsAt] at hZero
        obtain ⟨_, hZ'⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hZero
        unfold stageOneAsProbComp
        simp only [flatLiftStage1ToOut, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_spec_query, simMPrimAdv, hSimInl]
        change (wrap (OracleSpec.query (spec := unifSpec) u) >>= _) =
          wrap ((OracleSpec.query (spec := unifSpec) u : ProbComp _) >>= _)
        rw [hWrapBind]; exact bind_congr fun v => ih v (by simpa using hZ' v)
      · simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hZero
        obtain ⟨_, hZ'⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hZero
        simp only [flatLiftStage1ToOut, OracleComp.construct_query_bind, simulateQ_bind,
          hSimLift pq, simulateQ_spec_query]
        rcases pq with p | p <;>
          exact hLiftProb _ _ _ fun a ha => ih a (by simpa using hZ' ⟨a,
            (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) _ _ _ a).2 (hMp _ a ha)⟩)
      · simp only [restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hZero
        rcases ((isQueryBoundP_query_bind_iff _ _ _ _).1 hZero).1 with hF | hLt <;> [simp at hF; omega]
/-- Challenger-mode Stage-1 lifting identity for `flatLiftStage1ToOut`. -/
theorem simPrimAdv_hybImpl_flatLiftStage1ToOut_adv_eq_liftM {w : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW) {ansSess : (SessGA ℓ).Domain → ℕ}
    {α : Type} (dflt : α) (X : OracleComp (unifSpec + spMS) α)
    (hZero : IsQueryBoundP (simulateQ (restrictAnsAt (spec := spMS) (bdMS ansSess)) X)
      flatSessPred 0) :
    simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf)
      (flatLiftStage1ToOut (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) dflt X) =
    (liftM (stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X)) :
      OracleComp (unifSpec + W_leaf) α) :=
  simPrim_hybImpl_flatLiftStage1ToOut_eq MP hPtLe hP hSpqr
    (simPrimAdv (hybImpl (w := w) MP) W_leaf) (fun u => liftM u)
    (fun _ => by simp) (fun _ _ => by simp only [← liftComp_eq_liftM, liftComp_bind])
    (hybLiftMP_adv (Pt := Pt) w ℓ W_leaf) (fun _ => rfl)
    (fun pq => by
      change simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf)
        (liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + W_leaf)) (.inr (.inl (.inl ⟨pq⟩))))) = _
      rw [simulateQ_spec_query]; rcases pq with _ | _ <;> rfl) dflt X hZero
/-- Coin-mode twin of `simPrimAdv_hybImpl_flatLiftStage1ToOut_adv_eq_liftM`. -/
theorem simPrimCoin_hybImpl_flatLiftStage1ToOut_coin_eq {w : ℕ} (MP : ModelPrimBundle ℓ Pt)
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {ansSess : (SessGA ℓ).Domain → ℕ} {α : Type} (dflt : α) (X : OracleComp (unifSpec + spMS) α)
    (hZero : IsQueryBoundP (simulateQ (restrictAnsAt (spec := spMS) (bdMS ansSess)) X)
      flatSessPred 0) :
    simulateQ (simPrimCoin (hybImpl (w := w) MP))
      (flatLiftStage1ToOut (hybLiftMP_coin (Pt := Pt) w ℓ) dflt X) =
    stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) X) :=
  simPrim_hybImpl_flatLiftStage1ToOut_eq MP hPtLe hP hSpqr
    (simPrimCoin (hybImpl (w := w) MP)) id (fun _ => rfl) (fun _ _ => rfl)
    (hybLiftMP_coin (Pt := Pt) w ℓ) (fun _ => rfl)
    (fun pq => by
      change simulateQ (simPrimCoin (hybImpl (w := w) MP))
        (liftM (OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inr (.inl ⟨pq⟩)))) = _
      rw [simulateQ_spec_query]; rcases pq with _ | _ <;> rfl) dflt X hZero
end SupportAndLift
/-- Helper: `advContOfCfg` at `ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0` equals `evalOracleRAM`. -/
theorem advContOfCfg_eq_evalOracleRAM {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A : ℕ} (p_A : RAMProgram r_A) (dOut : Bool) {c_A0 : RAMCfg r_A}
    (hLA : ramLoad w (RAMSnapshot.empty r_A) [] = some c_A0) :
    advContOfCfg (G := G) w T_A p_A dOut T_A c_A0 =
      evalOracleRAM (spec := G) w RAMMacros.none p_A dOut T_A () := by
  unfold advContOfCfg evalOracleRAM ramRunPhase
  rw [show BitCodec.encode () = [] from rfl, hLA]
  exact bind_congr fun res => by
    cases res with
    | none => rfl
    | some p => dsimp only [decodeOrDefault]; cases BitCodec.decode (α := Bool) p.1 <;> rfl
end SharedHonestBridges
end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem
