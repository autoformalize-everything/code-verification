/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Auxiliary lemmas for Lemma 11

**Checked by Lean.**

Defines the quantitative `ProbComp` coupling `LeComp`, the local `H2` reference game (`hooksLocal`,
`localAuth`, `localAuthAt`), and the session-index union bound used in ACD19 Lemma 11.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.AuthL11

open CryptoGames.SM.Construction
open Function (update update_self update_of_ne update_idem update_eq_self)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

local macro "srun" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
    StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, Bool.false_eq_true, ↓reduceIte])

local macro "srun" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$xs,*, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
    StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, Bool.false_eq_true, ↓reduceIte])

local macro "ssupp" h:ident : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
    StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at $h:ident)

local macro "ssupp" h:ident "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$xs,*, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
    StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at $h:ident)

/-! ## `ProbComp` and `LeComp` couplings -/

section ProbCompHelpers

variable {α β γ : Type}

theorem evalDist_le_one (x : ProbComp Bool) : 𝒟[x] {true} ≤ 1 := by
  calc 𝒟[x] {true} ≤ 𝒟[x] Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ

theorem evalDist_bind_mono (p : ProbComp α) (F₁ F₂ : α → ProbComp Bool)
    (h : ∀ a ∈ support p, 𝒟[F₁ a] {true} ≤ 𝒟[F₂ a] {true}) :
    𝒟[p >>= F₁] {true} ≤ 𝒟[p >>= F₂] {true} := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind t r ih =>
    simp only [bind_assoc, evalDist_bind_of_discrete,
      Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable]
    exact lintegral_mono fun u => ih u fun a ha => h a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)

theorem evalDist_bind_congr_true (p : ProbComp α) (F₁ F₂ : α → ProbComp Bool)
    (h : ∀ a ∈ support p, 𝒟[F₁ a] {true} = 𝒟[F₂ a] {true}) :
    𝒟[p >>= F₁] {true} = 𝒟[p >>= F₂] {true} :=
  le_antisymm (evalDist_bind_mono p F₁ F₂ fun a ha => (h a ha).le)
    (evalDist_bind_mono p F₂ F₁ fun a ha => (h a ha).ge)

theorem evalDist_bind_eq_zero (p : ProbComp α) (F : α → ProbComp Bool)
    (h : ∀ a ∈ support p, 𝒟[F a] {true} = 0) :
    𝒟[p >>= F] {true} = 0 := by
  rw [evalDist_bind_congr_true p F (fun _ => pure false) (fun a ha => by simp [h a ha]),
    OracleComp.evalDist_bind_const]; simp

theorem evalDist_bind_eq_one (p : ProbComp α) (F : α → ProbComp Bool)
    (h : ∀ a ∈ support p, 𝒟[F a] {true} = 1) :
    𝒟[p >>= F] {true} = 1 := by
  rw [evalDist_bind_congr_true p F (fun _ => pure true) (fun a ha => by simp [h a ha]),
    OracleComp.evalDist_bind_const]; simp

theorem evalDist_bind_le_sum (p : ProbComp α) (q : ℕ) (F : α → ProbComp Bool)
    (G : ℕ → α → ProbComp Bool)
    (h : ∀ a ∈ support p, 𝒟[F a] {true} ≤ ∑ j ∈ Finset.range q, 𝒟[G j a] {true}) :
    𝒟[p >>= F] {true} ≤ ∑ j ∈ Finset.range q, 𝒟[p >>= G j] {true} := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind t r ih =>
    simp only [bind_assoc, evalDist_bind_of_discrete,
      Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable]
    calc ∫⁻ u, 𝒟[r u >>= F] {true} ∂𝒟[query t]
        ≤ ∫⁻ u, (∑ j ∈ Finset.range q, 𝒟[r u >>= G j] {true}) ∂𝒟[query t] :=
          lintegral_mono fun u => ih u fun a ha => h a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)
      _ = ∑ j ∈ Finset.range q, ∫⁻ u, 𝒟[r u >>= G j] {true} ∂𝒟[query t] :=
          lintegral_finsetSum _ fun _ _ => Measurable.of_discrete

/-- Relational quantitative coupling for `{true}`-probabilities on `ProbComp`. -/
@[expose] def LeComp (R : α → β → Prop) (x : ProbComp α) (y : ProbComp β) : Prop :=
  ∀ (F₁ : α → ProbComp Bool) (F₂ : β → ProbComp Bool),
    (∀ a b, R a b → 𝒟[F₁ a] {true} ≤ 𝒟[F₂ b] {true}) →
    𝒟[x >>= F₁] {true} ≤ 𝒟[y >>= F₂] {true}

namespace LeComp

variable {R : α → β → Prop} {S : γ → β → Prop}

theorem pure {a : α} {b : β} (h : R a b) : LeComp R (Pure.pure a) (Pure.pure b) :=
  fun _ _ hF => by simpa only [pure_bind] using hF a b h

theorem bind {α' β' : Type} {S : α' → β' → Prop} {x : ProbComp α} {y : ProbComp β}
    {f : α → ProbComp α'} {g : β → ProbComp β'}
    (hx : LeComp R x y) (hf : ∀ a b, R a b → LeComp S (f a) (g b)) :
    LeComp S (x >>= f) (y >>= g) := fun F₁ F₂ hF => by
  simp only [bind_assoc]; exact hx _ _ fun a b hab => hf a b hab F₁ F₂ hF

theorem sample_bind {δ : Type} (p : ProbComp δ) {f : δ → ProbComp α} {g : δ → ProbComp β}
    (hf : ∀ d ∈ support p, LeComp R (f d) (g d)) :
    LeComp R (p >>= f) (p >>= g) := fun F₁ F₂ hF => by
  simp only [bind_assoc]; exact evalDist_bind_mono p _ _ fun d hd => hf d hd F₁ F₂ hF

theorem pure_left (a : α) (y : ProbComp β) (hy : ∀ b ∈ support y, R a b) :
    LeComp R (Pure.pure a) y := by
  induction y using OracleComp.inductionOn with
  | pure b => exact LeComp.pure (hy b (by simp))
  | query_bind t r ih =>
    intro F₁ F₂ hF
    rw [pure_bind, ← OracleComp.evalDist_bind_const (query t) (F₁ a), bind_assoc]
    exact evalDist_bind_mono (query t) _ _ fun u _ =>
      ih u (fun b hb => hy b (MonadAttach.mem_support_bind.mpr ⟨u, by simp, hb⟩)) F₁ F₂ hF

end LeComp

end ProbCompHelpers

/-! ## `FSAEAD.advantage` of a coin-ending adversary -/

section FSAEADCoin

variable {K SS RS AD M E : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq E]
  [SampleableType K]

abbrev implFS (fs : FSAEADScheme K SS RS AD M E) :
    QueryImpl (unifSpec + FSAEAD.spec SS RS AD M E)
      (StateT (FSAEAD.State SS RS AD M E) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (FSAEAD.State SS RS AD M E) ProbComp) + FSAEAD.oracleImpl fs

theorem simulateQ_liftM_run {ι : Type} {tspec : OracleSpec.{0, 0} ι} {σ α : Type}
    (oimpl : QueryImpl tspec (StateT σ ProbComp)) (p : ProbComp α) (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + oimpl)
      (liftM p : Engine.TComp tspec α)).run st =
    (p >>= fun a => pure (a, st)) := by
  rw [← liftComp_eq_liftM]
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t r ih =>
    rw [liftComp_bind, liftComp_liftM_query]
    have hq : (liftM (OracleSpec.query t) : Engine.TComp tspec _) =
        (liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl t)) : Engine.TComp tspec _) := rfl
    have hrun :
        ((liftM ((QueryImpl.liftTarget (StateT σ ProbComp) (QueryImpl.ofLift unifSpec ProbComp) + oimpl)
          (.inl t)) : StateT σ ProbComp (unifSpec.Range t))).run st =
        ((liftM (OracleSpec.query t) : ProbComp _) >>= fun u => pure (u, st)) := rfl
    rw [hq, simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]
    rw [hrun]
    simp only [bind_assoc, pure_bind, ih]

theorem simulateQ_sampleT_run {ι : Type} {tspec : OracleSpec.{0, 0} ι} {σ α : Type}
    [SampleableType α] (oimpl : QueryImpl tspec (StateT σ ProbComp)) (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + oimpl)
      (sampleT α)).run st =
    (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) :=
  simulateQ_liftM_run oimpl ($ᵗ α) st

@[expose] def fsWin {α : Type} (fs : FSAEADScheme K SS RS AD M E)
    (oa : FSAEAD.AdversaryComp SS RS AD M E α) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let k ← $ᵗ K
  let (_, st) ← (simulateQ (implFS fs) oa).run (FSAEAD.initState fs k b)
  return st.win

theorem evalDist_coin_or (b w : Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b' => pure (b == b' || w)] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun c => pure (c || w)] := by
  cases w
  · cases b
    · ext s hs
      rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
        Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
        Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
        lintegral_fintype, lintegral_fintype, Fintype.sum_bool, Fintype.sum_bool]
      simp [add_comm]
    · simp
  · simp

theorem boolBias_bind_coin_or (m : Bool → ProbComp Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => m b >>= fun w =>
      ($ᵗ Bool : ProbComp Bool) >>= fun b' => pure (b == b' || w)].boolBias =
    𝒟[($ᵗ Bool : ProbComp Bool) >>= m] {true} := by
  have heq : 𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => m b >>= fun w =>
      ($ᵗ Bool : ProbComp Bool) >>= fun b' => pure (b == b' || w)] =
    𝒟[(($ᵗ Bool : ProbComp Bool) >>= m) >>= fun w =>
      ($ᵗ Bool : ProbComp Bool) >>= fun c => pure (c || w)] := by
    rw [bind_assoc]
    exact evalDist_bind_congr ($ᵗ Bool) _ _ fun b =>
      evalDist_bind_congr (m b) _ _ fun w => evalDist_coin_or b w
  rw [heq]
  set W : ProbComp Bool := ($ᵗ Bool : ProbComp Bool) >>= m
  have hTF : ∀ v : Bool, 𝒟[W >>= fun w => ($ᵗ Bool : ProbComp Bool) >>= fun c => pure (c || w)] {v} =
      (if v then 𝒟[W] {true} else 0) + 𝒟[W] {false} * (1 / 2) := fun v => by
    rw [evalDist_bind_of_discrete,
      Measure.bind_apply (MeasurableSet.singleton v) Measurable.of_discrete.aemeasurable,
      lintegral_fintype, Fintype.sum_bool]
    simp only [Bool.or_true, Bool.or_false, OracleComp.evalDist_bind_const]
    cases v <;> simp <;> try ring
  rw [Measure.boolBias, hTF true, hTF false, ENNReal.absDiff]
  simp only [↓reduceIte, Bool.false_eq_true, zero_add]
  rw [ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)),
    tsub_eq_zero_of_le le_add_self, add_zero]

theorem advantage_bind_sampleT_bool {α : Type} (fs : FSAEADScheme K SS RS AD M E)
    (oa : FSAEAD.AdversaryComp SS RS AD M E α) :
    FSAEAD.advantage fs (show FSAEAD.AdversaryComp SS RS AD M E Bool from oa >>= fun _ => sampleT Bool) =
      𝒟[fsWin fs oa] {true} := by
  unfold FSAEAD.advantage FSAEAD.game fsWin
  rw [← boolBias_bind_coin_or (fun b => ($ᵗ K) >>= fun k =>
    (simulateQ (implFS fs) oa).run (FSAEAD.initState fs k b) >>= fun z => pure z.2.win)]
  congr 2
  simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind, simulateQ_sampleT_run]

end FSAEADCoin

/-! ## Game-state invariants and party helpers -/

section EraseStAndHelpers

open Engine

variable {St₁ St₂ Msg C : Type} [DecidableEq Msg] [DecidableEq C]
  {g₁ g₁' : SM.GameState St₁ Msg C} {g₂ g₂' : SM.GameState St₂ Msg C}

@[expose] def eraseSt {St Msg C : Type} (g : SM.GameState St Msg C) : SM.GameState Unit Msg C :=
  { st := fun _ => (), epoch := g.epoch, idx := g.idx, tL := g.tL, trans := g.trans,
    chall := g.chall, comp := g.comp, maxAcc := g.maxAcc, b := g.b, win := g.win,
    leaks := g.leaks, corrs := g.corrs }

theorem eraseSt_epoch (h : eraseSt g₁ = eraseSt g₂) : g₁.epoch = g₂.epoch := congrArg SM.GameState.epoch h
theorem eraseSt_idx (h : eraseSt g₁ = eraseSt g₂) : g₁.idx = g₂.idx := congrArg SM.GameState.idx h
theorem eraseSt_tL (h : eraseSt g₁ = eraseSt g₂) : g₁.tL = g₂.tL := congrArg SM.GameState.tL h
theorem eraseSt_trans (h : eraseSt g₁ = eraseSt g₂) : g₁.trans = g₂.trans := congrArg SM.GameState.trans h
theorem eraseSt_chall (h : eraseSt g₁ = eraseSt g₂) : g₁.chall = g₂.chall := congrArg SM.GameState.chall h
theorem eraseSt_comp (h : eraseSt g₁ = eraseSt g₂) : g₁.comp = g₂.comp := congrArg SM.GameState.comp h
theorem eraseSt_maxAcc (h : eraseSt g₁ = eraseSt g₂) : g₁.maxAcc = g₂.maxAcc := congrArg SM.GameState.maxAcc h
theorem eraseSt_b (h : eraseSt g₁ = eraseSt g₂) : g₁.b = g₂.b := congrArg SM.GameState.b h
theorem eraseSt_win (h : eraseSt g₁ = eraseSt g₂) : g₁.win = g₂.win := congrArg SM.GameState.win h
theorem eraseSt_leaks (h : eraseSt g₁ = eraseSt g₂) : g₁.leaks = g₂.leaks := congrArg SM.GameState.leaks h
theorem eraseSt_corrs (h : eraseSt g₁ = eraseSt g₂) : g₁.corrs = g₂.corrs := congrArg SM.GameState.corrs h

@[simp] theorem eraseSt_update_st (g : SM.GameState St₁ Msg C) (st' : Party → St₁) :
    eraseSt { g with st := st' } = eraseSt g := rfl

private theorem eraseSt_with_win (h : eraseSt g₁ = eraseSt g₂) (w : Bool) :
    eraseSt { g₁ with win := w } = eraseSt { g₂ with win := w } :=
  congrArg (fun g => { g with win := w }) h

theorem eraseSt_safeCh (h : eraseSt g₁ = eraseSt g₂) (Δ : ℕ) (P : Party) :
    g₁.safeCh Δ P = g₂.safeCh Δ P := by simp [SM.GameState.safeCh, eraseSt_tL h, eraseSt_epoch h]

theorem eraseSt_safeInj (h : eraseSt g₁ = eraseSt g₂) (Δ : ℕ) :
    g₁.safeInj Δ = g₂.safeInj Δ := by simp [SM.GameState.safeInj, eraseSt_tL h, eraseSt_epoch h]

theorem eraseSt_inTransit (h : eraseSt g₁ = eraseSt g₂) (Q : Party) (c : C) :
    g₁.inTransit Q c = g₂.inTransit Q c := by simp [SM.GameState.inTransit, eraseSt_trans h]

theorem eraseSt_trivial (h : eraseSt g₁ = eraseSt g₂) (Δ : ℕ) (pos : SM.Pos) :
    g₁.trivial Δ pos = g₂.trivial Δ pos := by
  simp [SM.GameState.trivial, eraseSt_comp h, eraseSt_trans h, eraseSt_tL h]

theorem eraseSt_corrAllowed (h : eraseSt g₁ = eraseSt g₂) (P : Party) :
    g₁.corrAllowed P = g₂.corrAllowed P := by
  simp [SM.GameState.corrAllowed, eraseSt_chall h, eraseSt_trans h, eraseSt_comp h]

theorem eraseSt_afterCorr (h : eraseSt g₁ = eraseSt g₂) (P : Party) :
    eraseSt (g₁.afterCorr P) = eraseSt (g₂.afterCorr P) := by
  cases g₁; cases g₂; simp_all [eraseSt, SM.GameState.afterCorr, SM.GameState.leak]

theorem eraseSt_record (h : eraseSt g₁ = eraseSt g₂) (Δ : ℕ) (P : Party) (st₁ : St₁) (st₂ : St₂)
    (r : SM.Record Msg C) (isCh : Bool) :
    eraseSt (g₁.record Δ P st₁ r isCh) = eraseSt (g₂.record Δ P st₂ r isCh) := by
  cases g₁; cases g₂; simp_all [eraseSt, SM.GameState.record, SM.GameState.safeCh]
  split <;> simp_all

theorem eraseSt_accept (h : eraseSt g₁ = eraseSt g₂) (P : Party) (st₁ : St₁) (st₂ : St₂)
    (pos : SM.Pos) :
    eraseSt (g₁.accept P st₁ pos) = eraseSt (g₂.accept P st₂ pos) := by
  cases g₁; cases g₂; simp_all [eraseSt, SM.GameState.accept, SM.GameState.delete]

theorem eraseSt_leakDoom (h : eraseSt g₁ = eraseSt g₂) (h' : eraseSt g₁' = eraseSt g₂') (π : Policy) :
    π.leakDoom g₁ g₁' = π.leakDoom g₂ g₂' := by simp [Policy.leakDoom, eraseSt_leaks h', eraseSt_epoch h]

theorem eraseSt_corrDoom (h : eraseSt g₁ = eraseSt g₂) (π : Policy) (P : Party) :
    π.corrDoom g₁ P = π.corrDoom g₂ P := by simp [Policy.corrDoom, eraseSt_epoch h]

theorem eraseSt_authOK (h : eraseSt g₁ = eraseSt g₂) (Δ : ℕ) (tL : Option ℕ) (tStar : ℕ) :
    SM.authLosingConditionsAvoided Δ tL tStar g₁ = SM.authLosingConditionsAvoided Δ tL tStar g₂ := by
  simp [SM.authLosingConditionsAvoided, SM.canon, eraseSt_leaks h, eraseSt_corrs h]

theorem healedBy_leak_false (tL : Option ℕ) (l Δ e : ℕ) (h : SM.healedBy tL Δ e = false) :
    SM.healedBy (some (SM.maxOpt tL l)) Δ e = false := by
  cases tL with
  | none => simp [SM.healedBy] at h
  | some l₀ =>
    dsimp only [SM.healedBy, SM.maxOpt] at h ⊢; rw [decide_eq_false_iff_not] at h ⊢; omega

theorem comp_inv_record {St Msg C : Type} (g : SM.GameState St Msg C) (Δ : ℕ) (P : Party)
    (st' : St) (r : SM.Record Msg C) (isCh : Bool) (hr : r.pos.epoch = g.epoch P)
    (hcomp : ∀ pos ∈ g.comp, SM.healedBy g.tL Δ pos.epoch = false) :
    ∀ pos ∈ (g.record Δ P st' r isCh).comp,
      SM.healedBy (g.record Δ P st' r isCh).tL Δ pos.epoch = false := fun pos hpos => by
  simp only [SM.GameState.record] at hpos ⊢
  split at hpos
  · exact hcomp pos hpos
  · rename_i hns; simp only [Bool.not_eq_true, SM.GameState.safeCh] at hns
    rcases List.mem_cons.mp hpos with rfl | hpos'
    · simpa [hr] using hns
    · exact hcomp pos hpos'

theorem comp_inv_accept {St Msg C : Type} (g : SM.GameState St Msg C) (Δ : ℕ) (P : Party)
    (st' : St) (p : SM.Pos)
    (hcomp : ∀ pos ∈ g.comp, SM.healedBy g.tL Δ pos.epoch = false) :
    ∀ pos ∈ (g.accept P st' p).comp,
      SM.healedBy (g.accept P st' p).tL Δ pos.epoch = false := fun pos hpos => by
  simp only [SM.GameState.accept, SM.GameState.delete, List.mem_filter] at hpos ⊢
  exact hcomp pos hpos.1

theorem comp_inv_afterCorr {St Msg C : Type} (g : SM.GameState St Msg C) (Δ : ℕ) (hΔ : 0 < Δ)
    (P : Party) (htrans : ∀ r ∈ g.trans, r.pos.epoch ≤ g.epoch r.pos.sender)
    (hcomp : ∀ pos ∈ g.comp, SM.healedBy g.tL Δ pos.epoch = false) :
    ∀ pos ∈ (g.afterCorr P).comp,
      SM.healedBy (g.afterCorr P).tL Δ pos.epoch = false := fun pos hpos => by
  simp only [SM.GameState.afterCorr, SM.GameState.leak, List.mem_append, List.mem_map, List.mem_filter] at hpos ⊢
  rcases hpos with ⟨r, ⟨hr_mem, _⟩, rfl⟩ | hpos'
  · have hle := htrans r hr_mem
    have h_max : g.epoch r.pos.sender ≤ max (g.epoch .A) (g.epoch .B) := by cases r.pos.sender <;> simp
    have h_opt : max (g.epoch .A) (g.epoch .B) ≤ SM.maxOpt g.tL (max (g.epoch .A) (g.epoch .B)) := by
      cases g.tL <;> simp [SM.maxOpt]
    simp only [SM.healedBy, decide_eq_false_iff_not]; omega
  · exact healedBy_leak_false g.tL _ Δ pos.epoch (hcomp pos hpos')

theorem trivial_false_of_safeInj {St Msg C : Type} (g : SM.GameState St Msg C) (Δ : ℕ)
    (P : Party) (i : ℕ) (hsafe : g.safeInj Δ = true)
    (hcomp : ∀ pos ∈ g.comp, SM.healedBy g.tL Δ pos.epoch = false) :
    g.trivial Δ ⟨P.other, g.epoch P + 1, i⟩ = false := by
  have hheal : SM.healedBy g.tL Δ (g.epoch P + 1) = true := by
    simp only [SM.GameState.safeInj] at hsafe
    have hmin : min (g.epoch .A) (g.epoch .B) ≤ g.epoch P := by cases P <;> simp
    cases htL : g.tL <;> (simp only [htL, SM.healedBy, decide_eq_true_eq] at hsafe ⊢; try omega)
  simp only [SM.GameState.trivial, hheal, Bool.not_true, Bool.and_false, Bool.or_false,
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  intro hmem; have := hcomp _ hmem; simp [hheal] at this

theorem sendsIn_senderOf (t : ℕ) : (Party.senderOf t).sendsIn t = true := by
  unfold Party.senderOf Party.sendsIn
  split <;> simp_all

theorem sendsIn_receiverOf (t : ℕ) : (Party.receiverOf t).sendsIn t = false := by
  have : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases this with h2 | h2 <;> simp [Party.receiverOf, Party.senderOf, Party.sendsIn, Party.other, h2]

theorem sendsIn_other (P : Party) (t : ℕ) : P.other.sendsIn t = !P.sendsIn t := by
  have : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases this with h2 | h2 <;> cases P <;> simp [Party.other, Party.sendsIn, h2]

theorem eq_senderOf_of_sendsIn {P : Party} {t : ℕ} (h : P.sendsIn t = true) :
    P = Party.senderOf t := by
  cases P <;> simp [Party.sendsIn, Party.senderOf] at h ⊢ <;> omega

theorem sendsIn_succ_false {P : Party} {t : ℕ} (h : P.sendsIn t = true) :
    P.sendsIn (t + 1) = false := by
  cases P <;> simp [Party.sendsIn] at h ⊢ <;> omega

@[simp] theorem senderOf_other (t : ℕ) : (Party.senderOf t).other = Party.receiverOf t := rfl

@[simp] theorem receiverOf_other (t : ℕ) : (Party.receiverOf t).other = Party.senderOf t :=
  Party.other_other _

@[simp]
lemma run_liftH {ι : Type} {tspec : OracleSpec.{0, 0} ι} {Γv T Sv SSv RSv M E HS α : Type}
    (x : HM tspec HS α) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (liftH x).run es = (x.run es.h >>= fun rh => pure (rh.1, { es with h := rh.2 })) := rfl

end EraseStAndHelpers

/-! ## Local `H2` reference game -/

section LocalGame

open Engine

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (mo : Mode)

@[expose] def nilSpec : OracleSpec.{0, 0} Empty := fun e => nomatch e

@[expose] def nilImpl : QueryImpl nilSpec ProbComp := fun e => nomatch e

@[expose] def lImpl : QueryImpl (unifSpec + nilSpec) ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp + nilImpl

@[simp]
theorem simulateQ_lImpl_liftM {α : Type} (p : ProbComp α) :
    simulateQ lImpl (liftM p : Engine.TComp nilSpec α) = p := by
  rw [← liftComp_eq_liftM]
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t r ih =>
    rw [liftComp_bind, liftComp_liftM_query]
    have hq : (liftM (OracleSpec.query t) : Engine.TComp nilSpec _) =
        (liftM (OracleSpec.query (spec := unifSpec + nilSpec) (.inl t)) : Engine.TComp nilSpec _) := rfl
    have hrun : (liftM (lImpl (.inl t)) : ProbComp (unifSpec.Range t)) = liftM (OracleSpec.query t) := rfl
    rw [hq, simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, hrun, ih]

@[simp]
theorem simulateQ_lImpl_sampleT {α : Type} [SampleableType α] :
    simulateQ lImpl (sampleT α : Engine.TComp nilSpec α) = ($ᵗ α : ProbComp α) :=
  simulateQ_lImpl_liftM ($ᵗ α)

/-- Bookkeeping state for the local `H2` game, tracking epoch-`t*` session keys and the last
accepted session index. -/
structure LState (T Sig K I : Type) where
  cache : ℕ → Option (T × Sig × K × Option ℕ) := fun _ => none
  table : List (I × K) := []
  sessions : List I := []
  lastIdx : Option ℕ := none

local notation "LS" => LState T Sig K I
local notation "PS" => PRNGState T Sig K
local notation "PG" => PRFPRNG.GameState Sig I K
local notation "VPL" => VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ)
local notation "VPP" => VP Γ T (Option Sig) SS RS
local notation "CtxL" => Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E
local notation "CtxP" => Ctx Γ T (Option Sig) SS RS M E
local notation "SimL" => simulateQ lImpl
local notation "LHM" => HM nilSpec (LState T Sig K I)

@[expose] def lookupFL (Ik : I) : LHM K := do
  match (← get).table.lookup Ik with
  | some k => return k
  | none =>
    let k ← StateT.lift (sampleT K)
    modify fun s => { s with table := (Ik, k) :: s.table }
    return k

@[expose] def regSess (Ik : I) : LHM ℕ := do
  let s ← get
  if Ik ∈ s.sessions then return s.sessions.idxOf Ik
  else
    set { s with sessions := s.sessions ++ [Ik] }
    return s.sessions.length

@[expose] def regSessOf (sid : Option I) : LHM (Option ℕ) :=
  match sid with
  | none => pure none
  | some Ik => some <$> regSess Ik

@[expose] def rootL (t : ℕ) (Ik : I) (σ : Sig) : LHM (Sig × K × Option I) := do
  if mo.tStar < t then
    let p := prng.up σ Ik
    return (p.1, p.2, none)
  else if t = mo.tStar then
    if mo.tL.isSome && t = mo.tH then
      let Ir ← StateT.lift (sampleT I)
      let k ← StateT.lift (sampleT K)
      return ((prng.up σ Ir).1, k, some Ir)
    else
      let k ← lookupFL Ik
      return ((prng.up σ Ik).1, k, some Ik)
  else if mo.tL.isSome && t = mo.tH then
    let Ir ← StateT.lift (sampleT I)
    let p := prng.up σ Ir
    return (p.1, p.2, none)
  else
    let p := prng.up σ Ik
    return (p.1, p.2, none)

@[expose] def hooksLocal : Hooks nilSpec LS Γ T Sig SS RS M E CCoins Γ Sig
    (SS × Option ℕ) (RS × Option ℕ) where
  startSend _ _ t γ σ r := do
    let coins ← match r with
      | some c => pure c
      | none => StateT.lift (sampleT CCoins)
    let c := cka.send γ coins
    let (σ', k, sid) ← rootL prng mo t c.2.2 σ
    let idx? ← regSessOf sid
    modify fun s => { s with cache := update s.cache t (some (c.2.1, σ', k, idx?)) }
    return some (c.1, c.2.1, σ', (fs.initSender k, idx?))
  startRecv _ _ t γ σ Tn := do
    let honest := match (← get).cache t with
      | some (Tc, σc, k, idx?) => if Tc = Tn then some (σc, k, idx?) else none
      | none => none
    match honest with
    | some (σc, k, idx?) =>
      return some (some ((cka.receive γ Tn).1, σc, (fs.initReceiver k, idx?)))
    | none =>
      if mo.auth && t = mo.tStar then
        if mo.tL.isSome && mo.tStar = mo.tH then return none
        let kk := cka.receive γ Tn
        let k' ← lookupFL kk.2
        let idx ← regSess kk.2
        return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
      else return some none
  fsSend _ _ _ ssv h m _ := do
    let o := fs.send ssv.1 h m
    return some ((o.1, ssv.2), o.2)
  fsRecv _ _ _ rsv h e _ := do
    match fs.receive rsv.1 h e with
    | none => return some none
    | some (rs', i, m) =>
      modify fun s => { s with lastIdx := rsv.2 }
      return some (some ((rs', rsv.2), i, m))
  commit _ _ _ new := pure (some new)
  reveal _ _ vp := do
    return some (realParty vp vp.γ vp.root (vp.vS.map Prod.fst) (fun t => (vp.vR t).map Prod.fst))

@[expose] def initLocal : LHM (Option (VPL ×
    VPL)) := do
  let kr ← StateT.lift (sampleT KR)
  let kc ← StateT.lift (sampleT KC)
  let (σ, k, sid) ← rootL prng mo 0 lam (prng.init kr)
  let idx? ← regSessOf sid
  return some (mkParties (cka.initA kc) (cka.initB kc) σ
    (fs.initSender k, idx?) (fs.initReceiver k, idx?))

abbrev EStateL (Γ T Sig SS RS M E K I : Type) :=
  EState (PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) M (Header T × E) (LState T Sig K I)

abbrev EStateP (Γ T Sig SS RS M E K : Type) :=
  EState (PartyState Γ T (Option Sig) SS RS) M (Header T × E) (PRNGState T Sig K)

abbrev SMSpec (Γ T Sig SS RS M CCoins E : Type) :=
  unifSpec + SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

abbrev SMComp (Γ T Sig SS RS M CCoins E : Type) :=
  OracleComp (SMSpec Γ T Sig SS RS M CCoins E)

local notation "ESL" => EStateL Γ T Sig SS RS M E K I
local notation "ESP" => EStateP Γ T Sig SS RS M E K
local notation "SMS" => SMSpec Γ T Sig SS RS M CCoins E
local notation "SMC" => SMComp Γ T Sig SS RS M CCoins E
local notation "HkL" => hooksLocal cka prng fs mo
local notation "HkP" => hooksPRNG cka prng fs mo

@[expose] def pImpl :
    QueryImpl (unifSpec + PRFPRNG.spec Sig I K) (StateT PG ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PG ProbComp)
    + PRFPRNG.oracleImpl prng

local notation "SimP" => simulateQ (pImpl prng)

@[expose] def stepP (q : (SMS).Domain)
    (esP : ESP) (sp : PG) :
    ProbComp (((SMS).Range q × ESP) ×
      PG) :=
  (SimP
    ((implE HkP (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run
      esP)).run sp

@[expose] def stepL (q : (SMS).Domain)
    (esL : ESL) :
    ProbComp ((SMS).Range q × ESL) :=
  SimL
    ((implE HkL (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run esL)

@[expose] def runP (oa : SMC Bool)
    (esP : ESP) (sp : PG) : ProbComp Bool := do
  let r ← (SimP ((simulateQ (implE HkP (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
      oa).run esP)).run sp
  pure (authOut (2 + Δcka) mo.policy r.1.2)

@[expose] def runLoc (oa : SMC Bool)
    (esL : ESL) : ProbComp Bool := do
  let r ← SimL
    ((simulateQ (implE HkL (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
      oa).run esL)
  pure (authOut (2 + Δcka) mo.policy r.2)

@[expose] def runLocAt (j : ℕ) (oa : SMC Bool)
    (esL : ESL) : ProbComp Bool := do
  let r ← SimL
    ((simulateQ (implE HkL (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
      oa).run esL)
  pure (authOut (2 + Δcka) mo.policy r.2 && (r.2.h.lastIdx == some j))

local notation "StepP" => stepP cka prng fs Δcka qep mo
local notation "StepL" => stepL cka prng fs Δcka qep mo
local notation "RunP" => runP cka prng fs Δcka qep mo
local notation "RunLoc" => runLoc cka prng fs Δcka qep mo
local notation "RunLocAt" => runLocAt cka prng fs Δcka qep mo

@[expose] def localAuth (tL : Option ℕ) (t : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← SimL ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : CtxL := { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLoc cka prng fs Δcka qep mo A { g, h }

@[expose] def localAuthAt (j : ℕ) (tL : Option ℕ) (t : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← SimL ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : CtxL := { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocAt cka prng fs Δcka qep mo j A { g, h }

theorem runP_pure (b' : Bool) (esP : ESP) (sp : PG) :
    RunP (pure b') esP sp = pure (authOut (2 + Δcka) mo.policy esP) := by
  simp [runP, map_eq_bind_pure_comp]

theorem runLoc_pure (b' : Bool) (esL : ESL) :
    RunLoc (pure b') esL = pure (authOut (2 + Δcka) mo.policy esL) := by
  simp [runLoc, map_eq_bind_pure_comp]

theorem runLocAt_pure (j : ℕ) (b' : Bool) (esL : ESL) :
    RunLocAt j (pure b') esL =
      pure (authOut (2 + Δcka) mo.policy esL && (esL.h.lastIdx == some j)) := by
  simp [runLocAt, map_eq_bind_pure_comp]

theorem runP_query_bind (q : (SMS).Domain) (k : (SMS).Range q → SMC Bool) (esP : ESP) (sp : PG) :
    RunP (liftM (OracleSpec.query q) >>= k) esP sp =
      StepP q esP sp >>= fun r => RunP (k r.1.1) r.1.2 r.2 := by
  simp [runP, stepP, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]

theorem runLoc_query_bind (q : (SMS).Domain) (k : (SMS).Range q → SMC Bool) (esL : ESL) :
    RunLoc (liftM (OracleSpec.query q) >>= k) esL =
      StepL q esL >>= fun r => RunLoc (k r.1) r.2 := by
  simp [runLoc, stepL, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]

theorem runLocAt_query_bind (j : ℕ) (q : (SMS).Domain) (k : (SMS).Range q → SMC Bool) (esL : ESL) :
    RunLocAt j (liftM (OracleSpec.query q) >>= k) esL =
      StepL q esL >>= fun r => RunLocAt j (k r.1) r.2 := by
  simp [runLocAt, stepL, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]

theorem stepP_coinsE (n : unifSpec.Domain) (esP : ESP) (sp : PG) :
    StepP (.inl n) esP sp =
      (fun u => ((u, esP), sp)) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) := by
  simp [stepP, implE, coinsE, pImpl, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_query, bind_assoc]

theorem stepL_coinsE (n : unifSpec.Domain) (esL : ESL) :
    StepL (.inl n) esL =
      (fun u => (u, esL)) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) := by
  simp [stepL, implE, coinsE, lImpl, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_query]

theorem stepP_abort (q : (SMS).Domain) (esP : ESP) (sp : PG) (hab : esP.abort = true) :
    ∀ r ∈ support (StepP q esP sp), r.1.2.abort = true := fun r hr => by
  rcases q with n | ((((q | q) | q) | q) | P)
  · rw [stepP_coinsE, support_map] at hr; rcases hr with ⟨_, _, rfl⟩; exact hab
  all_goals
    ssupp hr [stepP, implE, QueryImpl.add_apply, transmitE, challE, deliverE, injectE, corrE, hab, Bool.true_or]
    subst hr; exact hab

theorem runP_abort (oa : SMC Bool) {esP : ESP} {sp : PG} (hab : esP.abort = true) :
    𝒟[RunP oa esP sp] {true} = 0 := by
  induction oa using OracleComp.inductionOn generalizing esP sp with
  | pure b' => rw [runP_pure]; simp [authOut, hab]
  | query_bind q k ih =>
    rw [runP_query_bind]
    exact evalDist_bind_eq_zero _ _ fun r hr => ih r.1.1 (stepP_abort cka prng fs Δcka qep mo q esP sp hab r hr)

theorem runP_abort_le (oa : SMC Bool) {esP : ESP} {sp : PG} (hab : esP.abort = true) (rhs : ℝ≥0∞) :
    𝒟[RunP oa esP sp] {true} ≤ rhs := by
  rw [runP_abort cka prng fs Δcka qep mo oa hab]; exact zero_le

/-! ### Session indexing and union bound -/

@[simp]
theorem simulateQ_lImpl_run_lift_sampleT {HS α : Type} [SampleableType α] (s : HS) :
    SimL ((StateT.lift (sampleT α) : StateT HS (TComp nilSpec) α).run s) =
      (($ᵗ α : ProbComp α) >>= fun a => pure (a, s)) := by
  change SimL (sampleT α >>= fun a => pure (a, s)) = _
  simp

private theorem regSess_det (Ik : I) (s : LS) :
    ∃ (idx : ℕ) (s' : LS),
      SimL ((regSess (T := T) (Sig := Sig) (K := K) Ik).run s) = pure (idx, s') ∧
      s'.table = s.table ∧ s'.cache = s.cache := by
  unfold regSess; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact ⟨s.sessions.idxOf Ik, s, rfl, rfl, rfl⟩
  · exact ⟨s.sessions.length, { s with sessions := s.sessions ++ [Ik] }, rfl, rfl, rfl⟩

private theorem regSessOf_det (sid : Option I) (s : LS) :
    ∃ (idx? : Option ℕ) (s' : LS),
      SimL ((regSessOf (T := T) (Sig := Sig) (K := K) sid).run s) = pure (idx?, s') ∧
      s'.table = s.table ∧ s'.cache = s.cache := by
  cases sid with
  | none => exact ⟨none, s, rfl, rfl, rfl⟩
  | some Ik =>
    obtain ⟨idx, s', hq, ht, hc⟩ := regSess_det (T := T) (Sig := Sig) (K := K) Ik s
    exact ⟨some idx, s', by simp [regSessOf, StateT.run_map, simulateQ_map, hq], ht, hc⟩

theorem mem_support_lookupFL {Ik : I} {s : LS} {k : K} {s' : LS}
    (h : (k, s') ∈ support (SimL ((lookupFL Ik).run s))) :
    s'.sessions = s.sessions ∧ s'.cache = s.cache ∧ s'.lastIdx = s.lastIdx := by
  simp only [lookupFL, StateT.run_bind, StateT.run_get, pure_bind] at h
  split at h
  · ssupp h; rw [h.2]; exact ⟨rfl, rfl, rfl⟩
  · ssupp h [simulateQ_lImpl_run_lift_sampleT, MonadAttach.mem_support_bind]
    rcases h with ⟨_, _, _, rfl⟩; exact ⟨rfl, rfl, rfl⟩

theorem mem_support_regSess {Ik : I} {s : LS} {idx : ℕ} {s' : LS}
    (h : (idx, s') ∈ support (SimL ((regSess (T := T) (Sig := Sig) (K := K) Ik).run s))) :
    idx < s'.sessions.length ∧ s.sessions.length ≤ s'.sessions.length ∧
    s'.sessions.length ≤ s.sessions.length + 1 ∧ s'.cache = s.cache ∧ s'.lastIdx = s.lastIdx := by
  unfold regSess at h; simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  split at h
  · rename_i hmem; ssupp h; rcases h with ⟨rfl, rfl⟩
    exact ⟨List.idxOf_lt_length_of_mem hmem, le_rfl, Nat.le_succ _, rfl, rfl⟩
  · ssupp h; rcases h with ⟨rfl, rfl⟩; dsimp only; rw [List.length_append, List.length_singleton]
    exact ⟨Nat.lt_succ_self _, Nat.le_succ _, le_rfl, rfl, rfl⟩

theorem mem_support_regSessOf {sid : Option I} {s : LS} {idx? : Option ℕ} {s' : LS}
    (h : (idx?, s') ∈ support (SimL ((regSessOf (T := T) (Sig := Sig) (K := K) sid).run s))) :
    (sid = none → idx? = none ∧ s' = s) ∧
    (∀ Ik, sid = some Ik →
      (∃ idx, idx < s'.sessions.length ∧ idx? = some idx) ∧
      s.sessions.length ≤ s'.sessions.length ∧ s'.sessions.length ≤ s.sessions.length + 1 ∧
      s'.cache = s.cache ∧ s'.lastIdx = s.lastIdx) := by
  cases sid with
  | none => ssupp h [regSessOf]; rcases h with ⟨rfl, rfl⟩; exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ h => nomatch h⟩
  | some Ik =>
    simp only [regSessOf, StateT.run_map, simulateQ_map, support_map, Prod.map, id_eq] at h
    rcases h with ⟨⟨idx, s₁⟩, hreg, hpair⟩; rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_support_regSess hreg
    exact ⟨(fun h => nomatch h), fun _ _ => ⟨⟨idx, h1, rfl⟩, h2, h3, h4, h5⟩⟩

theorem mem_support_rootL {t : ℕ} {Ik : I} {σ : Sig} {s : LS}
    {out : Sig × K × Option I} {s' : LS}
    (h : (out, s') ∈ support (SimL ((rootL prng mo t Ik σ).run s))) :
    s'.sessions = s.sessions ∧ s'.cache = s.cache ∧ s'.lastIdx = s.lastIdx ∧
    (t = mo.tStar → ∃ Ik', out.2.2 = some Ik') ∧
    (t ≠ mo.tStar → out.2.2 = none) := by
  unfold rootL at h
  by_cases hgt : mo.tStar < t
  · ssupp h [hgt]; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl, fun heq => by omega, fun _ => rfl⟩
  · simp only [hgt, ↓reduceIte] at h
    by_cases heq : t = mo.tStar
    · simp only [heq, ↓reduceIte] at h
      split at h
      · ssupp h [simulateQ_lImpl_run_lift_sampleT, MonadAttach.mem_support_bind]
        rcases h with ⟨Ir, _, _, _, rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, fun _ => ⟨Ir, rfl⟩, fun hne => (hne heq).elim⟩
      · ssupp h [MonadAttach.mem_support_bind]
        rcases h with ⟨⟨_, _⟩, hlk, rfl, rfl⟩
        obtain ⟨h1, h2, h3⟩ := mem_support_lookupFL hlk
        exact ⟨h1, h2, h3, fun _ => ⟨Ik, rfl⟩, fun hne => (hne heq).elim⟩
    · simp only [heq, ↓reduceIte] at h
      split at h
      · ssupp h [simulateQ_lImpl_run_lift_sampleT, MonadAttach.mem_support_bind]
        rcases h with ⟨_, _, rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, fun h1 => (heq h1).elim, fun _ => rfl⟩
      · ssupp h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl, fun h1 => (heq h1).elim, fun _ => rfl⟩

abbrev CacheIdx (s : LS) : Prop :=
  ∀ Tc σk kk idx?, s.cache mo.tStar = some (Tc, σk, kk, idx?) → ∃ idx, idx < s.sessions.length ∧ idx? = some idx

abbrev VRIdx (s : LS) (vp : VPL) : Prop :=
  ∀ rsv, vp.vR mo.tStar = some rsv → ∃ idx, idx < s.sessions.length ∧ rsv.2 = some idx

private theorem mem_support_startSend_local {ctx : CtxL} {P : Party} {t : ℕ} {γ : Γ} {σ : Sig}
    {r : Option CCoins} {s : LS} {res : Option (Γ × T × Sig × (SS × Option ℕ))} {s' : LS}
    (h : (res, s') ∈ support (SimL (((HkL).startSend ctx P t γ σ r).run s))) :
    s.sessions.length ≤ s'.sessions.length ∧ s'.sessions.length ≤ s.sessions.length + 1 ∧
    (t ≠ mo.tStar → s'.sessions = s.sessions) ∧ s'.lastIdx = s.lastIdx ∧
    (CacheIdx mo s → CacheIdx mo s') := by
  have hcoins : ∃ coins, (res, s') ∈ support (SimL (((HkL).startSend ctx P t γ σ (some coins)).run s)) := by
    cases r with
    | some c => exact ⟨c, h⟩
    | none =>
      have hbind : ((HkL).startSend ctx P t γ σ none).run s =
          ((StateT.lift (sampleT CCoins) : LHM CCoins).run s >>= fun p =>
            ((HkL).startSend ctx P t γ σ (some p.1)).run p.2) := rfl
      rw [hbind, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT] at h
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at h
      rcases h with ⟨_, ⟨c, _, rfl⟩, hc⟩; exact ⟨c, hc⟩
  rcases hcoins with ⟨coins, h⟩
  ssupp h [hooksLocal, MonadAttach.mem_support_bind]
  rcases h with ⟨⟨⟨σ', k, sid⟩, s₁⟩, hroot, ⟨idx?, s₂⟩, hreg, _, rfl⟩
  obtain ⟨h1_sess, h1_cache, h1_last, h1_eq, h1_ne⟩ := mem_support_rootL prng mo hroot
  obtain ⟨h2_none, h2_some⟩ := mem_support_regSessOf hreg
  by_cases ht : t = mo.tStar
  · obtain ⟨Ik', hsid⟩ := h1_eq ht
    obtain ⟨⟨idx, hidx_lt, hidx_eq⟩, hlen_le, hlen_ub, _, h2_last⟩ := h2_some Ik' hsid
    rw [h1_sess] at hlen_le hlen_ub
    refine ⟨hlen_le, hlen_ub, fun hne => (hne ht).elim, h2_last.trans h1_last, fun _ Tc σk kk idx?' hc => ?_⟩
    dsimp only at hc; rw [← ht, update_self] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc; exact ⟨idx, hidx_lt, hc.2.2.2 ▸ hidx_eq⟩
  · obtain ⟨_, hs₂⟩ := h2_none (h1_ne ht); subst hs₂
    refine ⟨by rw [h1_sess], by rw [h1_sess]; omega, fun _ => h1_sess, h1_last, fun hc_inv Tc σk kk idx?' hc => ?_⟩
    dsimp only at hc; rw [update_of_ne (Ne.symm ht), h1_cache] at hc
    obtain ⟨idx, hlt, heq⟩ := hc_inv Tc σk kk idx?' hc; exact ⟨idx, by rwa [h1_sess], heq⟩

theorem mem_support_vSend_local {ctx : CtxL} {P : Party} {vp : VPL} {m : M}
    {pair : Option (M × M)} {r : Option CCoins} {s : LS} {res : Option (VPL × (Header T × E))}
    {s' : LS} (h : (res, s') ∈ support (SimL ((vSend HkL ctx P vp m pair r).run s))) :
    s.sessions.length ≤ s'.sessions.length ∧ s'.sessions.length ≤ s.sessions.length + 1 ∧
    (mo.tStar = 0 → s'.sessions = s.sessions) ∧ s'.lastIdx = s.lastIdx ∧
    (CacheIdx mo s → CacheIdx mo s') ∧
    (∀ vp' c, res = some (vp', c) → vp'.id = vp.id ∧ vp'.vR = vp.vR) := by
  unfold vSend at h
  split at h
  · simp only [StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at h
    rcases h with ⟨⟨res_ss, s_ss⟩, hss, h2⟩
    obtain ⟨hl1, hl2, hne, hlast, hc'⟩ := mem_support_startSend_local cka prng fs mo hss
    rcases res_ss with _ | ⟨γ', T', σ', ss⟩ <;> (ssupp h2 [hooksLocal]; rcases h2 with ⟨rfl, rfl⟩)
    · exact ⟨hl1, hl2, fun h0 => hne (by omega), hlast, hc', fun _ _ h => nomatch h⟩
    · exact ⟨hl1, hl2, fun h0 => hne (by omega), hlast, hc', fun _ _ heq => by
        simp only [Option.some.injEq, Prod.mk.injEq] at heq; rw [← heq.1]; exact ⟨rfl, rfl⟩⟩
  · simp only [pure_bind] at h
    cases hvS : vp.vS <;> (ssupp h [hvS, hooksLocal]; rcases h with ⟨rfl, rfl⟩) <;>
      exact ⟨le_rfl, Nat.le_succ _, fun _ => rfl, rfl, id, fun _ _ heq => by
        simp only [Option.some.injEq, Prod.mk.injEq] at heq; rw [← heq.1]; exact ⟨rfl, rfl⟩⟩

private theorem mem_support_startRecv_local {ctx : CtxL} {P : Party} {t : ℕ} {γ : Γ} {σ : Sig} {Tn : T}
    {s : LS} {res : Option (Option (Γ × Sig × (RS × Option ℕ)))} {s' : LS}
    (h : (res, s') ∈ support (SimL (((HkL).startRecv ctx P t γ σ Tn).run s))) :
    s.sessions.length ≤ s'.sessions.length ∧ s'.sessions.length ≤ s.sessions.length + 1 ∧
    (t ≠ mo.tStar → s'.sessions = s.sessions) ∧ s'.cache = s.cache ∧
    (CacheIdx mo s → ∀ γ' σ' rsv, res = some (some (γ', σ', rsv)) → t = mo.tStar →
        ∃ idx, idx < s'.sessions.length ∧ rsv.2 = some idx) := by
  simp only [hooksLocal, StateT.run_bind, StateT.run_get, pure_bind] at h
  suffices hmiss : (res, s') ∈ support (SimL
      ((if mo.auth && decide (t = mo.tStar) then
          if mo.tL.isSome && decide (mo.tStar = mo.tH) then return none
          else do
            let kk := cka.receive γ Tn; let k' ← lookupFL kk.2; let idx ← regSess kk.2
            return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
        else return some none : LHM _).run s)) → _ by
    cases hcache : s.cache t with
    | none => simp only [hcache] at h; exact hmiss h
    | some val =>
      rcases val with ⟨Tc, σc, k, idx?⟩; simp only [hcache] at h
      by_cases hTc : Tc = Tn
      · ssupp h [hTc]; rcases h with ⟨rfl, rfl⟩
        refine ⟨le_rfl, Nat.le_succ _, fun _ => rfl, rfl, fun hc_inv _ _ _ heq ht => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rw [← heq.2.2]; subst ht; exact hc_inv Tc σc k idx? hcache
      · simp only [hTc, ↓reduceIte] at h; exact hmiss h
  intro hm
  split at hm
  · rename_i hauth_t; simp only [Bool.and_eq_true, decide_eq_true_eq] at hauth_t
    split at hm
    · ssupp hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨le_rfl, Nat.le_succ _, fun _ => rfl, rfl, fun _ _ _ _ h => nomatch h⟩
    · ssupp hm [MonadAttach.mem_support_bind]
      rcases hm with ⟨⟨_, _⟩, hlk, ⟨idx, _⟩, hreg, rfl, rfl⟩
      obtain ⟨h1_sess, h1_cache, _⟩ := mem_support_lookupFL hlk
      obtain ⟨h2_lt, h2_le, h2_ub, h2_cache, _⟩ := mem_support_regSess hreg
      rw [h1_sess] at h2_le h2_ub
      refine ⟨h2_le, h2_ub, fun hne => (hne hauth_t.2).elim, h2_cache.trans h1_cache, fun _ _ _ _ heq _ => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at heq; exact ⟨idx, h2_lt, heq.2.2 ▸ rfl⟩
  · ssupp hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨le_rfl, Nat.le_succ _, fun _ => rfl, rfl, fun _ _ _ _ h => nomatch h⟩

theorem mem_support_vRecv_core {ctx : CtxL} {P : Party} {vp : VPL} {c : Header T × E}
    {rec : Option (SM.Record M (Header T × E))} {s : LS}
    {res : Option (Option (VPL × ℕ × ℕ × M))} {s' : LS}
    (h : (res, s') ∈ support (SimL ((vRecv HkL ctx P vp c rec).run s))) :
    s.sessions.length ≤ s'.sessions.length ∧ s'.sessions.length ≤ s.sessions.length + 1 ∧
    (mo.tStar = 0 → s'.sessions = s.sessions) ∧ s'.cache = s.cache ∧
    (VRIdx mo s vp → CacheIdx mo s →
     ∀ vp' t' i' m', res = some (some (vp', t', i', m')) → vp'.id = vp.id ∧
       VRIdx mo s' vp' ∧ (t' = mo.tStar → ∃ idx, idx < s'.sessions.length ∧ s'.lastIdx = some idx)) := by
  unfold vRecv at h; dsimp only at h
  split at h
  · ssupp h; rcases h with ⟨rfl, rfl⟩
    exact ⟨le_rfl, Nat.le_succ _, fun _ => rfl, rfl, fun _ _ _ _ _ _ h => nomatch h⟩
  · split at h
    · cases hc2 : c.1.2 with
      | none =>
        ssupp h [hc2]; rcases h with ⟨rfl, rfl⟩
        exact ⟨le_rfl, Nat.le_succ _, fun _ => rfl, rfl, fun _ _ _ _ _ _ h => nomatch h⟩
      | some Tn =>
        simp only [hc2, StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at h
        rcases h with ⟨⟨res_sr, s_sr⟩, hsr, h2⟩
        obtain ⟨hl1, hl2, hne, hcache_sr, hsr_idx⟩ := mem_support_startRecv_local cka prng fs mo hsr
        have h0_sr : mo.tStar = 0 → s_sr.sessions = s.sessions := fun h0 => hne (by omega)
        rcases res_sr with _ | (_ | ⟨γ', σ', rs⟩)
        · ssupp h2; rcases h2 with ⟨rfl, rfl⟩
          exact ⟨hl1, hl2, h0_sr, hcache_sr, fun _ _ _ _ _ _ h => nomatch h⟩
        · ssupp h2; rcases h2 with ⟨rfl, rfl⟩
          exact ⟨hl1, hl2, h0_sr, hcache_sr, fun _ _ _ _ _ _ h => nomatch h⟩
        · simp only [pure_bind, update_self, hooksLocal] at h2
          cases hfs : fs.receive rs.1 c.1 c.2 with
          | none =>
            ssupp h2 [hfs]; rcases h2 with ⟨rfl, rfl⟩
            exact ⟨hl1, hl2, h0_sr, hcache_sr, fun _ _ _ _ _ _ h => nomatch h⟩
          | some out =>
            rcases out with ⟨rs', i, m⟩; ssupp h2 [hfs]; rcases h2 with ⟨rfl, rfl⟩
            refine ⟨hl1, hl2, h0_sr, hcache_sr, fun hvR_inv hc_inv vp' t' i' m' heq => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩
            refine ⟨rfl, fun rsv hrsv => ?_, fun ht' => hsr_idx hc_inv γ' σ' rs rfl ht'⟩
            dsimp only at hrsv
            by_cases hct : c.1.1 = mo.tStar
            · rw [← hct, update_self] at hrsv; injection hrsv with hrsv; subst hrsv
              exact hsr_idx hc_inv γ' σ' rs rfl hct
            · rw [update_of_ne (Ne.symm hct), update_of_ne (Ne.symm hct)] at hrsv
              obtain ⟨idx, hlt, heq_idx⟩ := hvR_inv rsv hrsv; exact ⟨idx, lt_of_lt_of_le hlt hl1, heq_idx⟩
    · simp only [pure_bind] at h
      cases hvR : vp.vR c.1.1 with
      | none =>
        ssupp h [hvR]; rcases h with ⟨rfl, rfl⟩
        exact ⟨le_rfl, Nat.le_succ _, fun _ => rfl, rfl, fun _ _ _ _ _ _ h => nomatch h⟩
      | some v =>
        simp only [hvR, hooksLocal] at h
        cases hfs : fs.receive v.1 c.1 c.2 with
        | none =>
          ssupp h [hfs]; rcases h with ⟨rfl, rfl⟩
          exact ⟨le_rfl, Nat.le_succ _, fun _ => rfl, rfl, fun _ _ _ _ _ _ h => nomatch h⟩
        | some out =>
          rcases out with ⟨rs', i, m⟩; ssupp h [hfs]; rcases h with ⟨rfl, rfl⟩
          refine ⟨le_rfl, Nat.le_succ _, fun _ => rfl, rfl, fun hvR_inv _ vp' t' i' m' heq => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, _, _⟩
          refine ⟨rfl, fun rsv hrsv => ?_, fun ht' => hvR_inv v (ht' ▸ hvR)⟩
          dsimp only at hrsv
          by_cases hct : c.1.1 = mo.tStar
          · rw [← hct, update_self] at hrsv; injection hrsv with hrsv; subst hrsv
            exact hvR_inv v (hct ▸ hvR)
          · rw [update_of_ne (Ne.symm hct)] at hrsv; exact hvR_inv rsv hrsv

theorem mem_support_vRecv_local {ctx : CtxL} {P : Party} {vp : VPL} {c : Header T × E}
    {rec : Option (SM.Record M (Header T × E))} {s : LS}
    {res : Option (Option (VPL × ℕ × ℕ × M))} {s' : LS}
    (h : (res, s') ∈ support (SimL ((vRecv HkL ctx P vp c rec).run s)))
    (hvR_inv : VRIdx mo s vp) (hc_inv : CacheIdx mo s) :
    s.sessions.length ≤ s'.sessions.length ∧ s'.sessions.length ≤ s.sessions.length + 1 ∧
    (mo.tStar = 0 → s'.sessions = s.sessions) ∧ s'.cache = s.cache ∧
    (∀ vp' t' i' m', res = some (some (vp', t', i', m')) → vp'.id = vp.id ∧
      VRIdx mo s' vp' ∧ (t' = mo.tStar → ∃ idx, idx < s'.sessions.length ∧ s'.lastIdx = some idx)) :=
  let ⟨h1, h2, h3, h4, h5⟩ := mem_support_vRecv_core cka prng fs mo h
  ⟨h1, h2, h3, h4, h5 hvR_inv hc_inv⟩

/-- Invariant on `esL` bounding the number of epoch-`t*` sessions by the query budget `q`. -/
structure SessInv (q rem : ℕ) (esL : ESL) : Prop where
  vR_idx : ∀ P, VRIdx mo esL.h (esL.g.st P)
  cache_idx : CacheIdx mo esL.h
  bound :
    (esL.g.win = true ∧ ∃ j, j < q ∧ esL.h.lastIdx = some j) ∨
    (esL.g.win = false ∧
      ((mo.tStar = 0 ∧ esL.h.sessions.length ≤ 1 ∧ rem ≤ q) ∨
       (0 < mo.tStar ∧ esL.h.sessions.length + rem ≤ q)))

theorem SessInv.mono_sessions {q rem : ℕ} {esL : ESL} (hS : SessInv mo q rem esL) {P : Party}
    {vp' : VPL} {h' : LS} (hlen : esL.h.sessions.length ≤ h'.sessions.length)
    (hvR' : VRIdx mo h' vp') (Q : Party) (rsv : RS × Option ℕ)
    (hq : (update esL.g.st P vp' Q).vR mo.tStar = some rsv) :
    ∃ idx, idx < h'.sessions.length ∧ rsv.2 = some idx := by
  by_cases hQP : Q = P
  · subst hQP; rw [update_self] at hq; exact hvR' rsv hq
  · rw [update_of_ne hQP] at hq
    obtain ⟨idx, hlt, heq⟩ := hS.vR_idx Q rsv hq; exact ⟨idx, lt_of_lt_of_le hlt hlen, heq⟩

private theorem SessInv.vR_mono {q rem : ℕ} {esL : ESL} (hS : SessInv mo q rem esL) {n : ℕ}
    (hlen : esL.h.sessions.length ≤ n) (Q : Party) (rsv : RS × Option ℕ)
    (hq : (esL.g.st Q).vR mo.tStar = some rsv) : ∃ idx, idx < n ∧ rsv.2 = some idx :=
  let ⟨idx, hlt, heq⟩ := hS.vR_idx Q rsv hq; ⟨idx, lt_of_lt_of_le hlt hlen, heq⟩

private theorem SessInv.cache_mono {q rem : ℕ} {esL : ESL} (hS : SessInv mo q rem esL) {h' : LS}
    (hlen : esL.h.sessions.length ≤ h'.sessions.length) (hc : h'.cache = esL.h.cache) :
    CacheIdx mo h' := fun Tc σ k idx? hq =>
  let ⟨idx, hlt, heq⟩ := hS.cache_idx Tc σ k idx? (hc ▸ hq); ⟨idx, lt_of_lt_of_le hlt hlen, heq⟩

private theorem SessInv.bound_step {q rem : ℕ} {esL : ESL}
    (hS : SessInv mo q rem esL) (hnw : esL.g.win = false) (hrem : 0 < rem)
    {h' : LS} (hl2 : h'.sessions.length ≤ esL.h.sessions.length + 1)
    (h0 : mo.tStar = 0 → h'.sessions = esL.h.sessions) :
    (esL.g.win = true ∧ ∃ j, j < q ∧ h'.lastIdx = some j) ∨
    (esL.g.win = false ∧
      ((mo.tStar = 0 ∧ h'.sessions.length ≤ 1 ∧ rem - 1 ≤ q) ∨
       (0 < mo.tStar ∧ h'.sessions.length + (rem - 1) ≤ q))) := by
  rcases hS.bound with ⟨hwin, _⟩ | ⟨_, ⟨ht0, hle1, _⟩ | ⟨htpos, _⟩⟩
  · rw [hwin] at hnw; cases hnw
  · exact Or.inr ⟨hnw, Or.inl ⟨ht0, by rw [h0 ht0]; exact hle1, by omega⟩⟩
  · exact Or.inr ⟨hnw, Or.inr ⟨htpos, by omega⟩⟩

theorem stepL_sessInv (hauth : mo.auth = true) {q rem : ℕ} (q_sm : (SMS).Domain)
    (esL : ESL) (hS : SessInv mo q rem esL) :
    (∀ t, q_sm = .inl t → ∀ r ∈ support (StepL (.inl t) esL), SessInv mo q rem r.2) ∧
    (∀ q_inr, q_sm = .inr q_inr → 0 < rem →
      ∀ r ∈ support (StepL (.inr q_inr) esL), SessInv mo q (rem - 1) r.2) := by
  constructor
  · intro t _ r hr; rw [stepL_coinsE, support_map] at hr; rcases hr with ⟨_, _, rfl⟩; exact hS
  · intro q_inr _ hrem r hr
    have hS_noop : SessInv mo q (rem - 1) esL :=
      ⟨hS.vR_idx, hS.cache_idx, by
        rcases hS.bound with hwin | ⟨hnw, ⟨ht0, hle1, _⟩ | ⟨htpos, _⟩⟩
        · exact Or.inl hwin
        · exact Or.inr ⟨hnw, Or.inl ⟨ht0, hle1, by omega⟩⟩
        · exact Or.inr ⟨hnw, Or.inr ⟨htpos, by omega⟩⟩⟩
    have hS_acc : ∀ {P : Party} {st' : VPL} {pos : SM.Pos} {h' : LS},
        esL.h.sessions.length ≤ h'.sessions.length →
        (∀ rsv, st'.vR mo.tStar = some rsv → ∃ idx, idx < h'.sessions.length ∧ rsv.2 = some idx) →
        ∀ Q rsv, ({ esL.g.accept P st' pos with st := update (esL.g.accept P st' pos).st P st' }.st Q).vR mo.tStar = some rsv →
        ∃ idx, idx < h'.sessions.length ∧ rsv.2 = some idx := fun hl1 hvR' Q rsv hq => by
      dsimp only [SM.GameState.accept, SM.GameState.delete] at hq; rw [update_idem] at hq
      exact hS.mono_sessions mo hl1 hvR' Q rsv hq
    rcases q_inr with ((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · ssupp hr [stepL, implE, QueryImpl.add_apply, transmitE]
      split at hr
      · ssupp hr; subst hr; exact hS_noop
      · rename_i hnot; simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hnot
        cases hep : esL.g.epMgmt (2 + Δcka) qep P rc.isSome with
        | none => ssupp hr [hep]; subst hr; exact hS_noop
        | some s₁ =>
          have ⟨hs₁_st, hs₁_win⟩ : s₁.st = esL.g.st ∧ s₁.win = esL.g.win := by
            unfold SM.GameState.epMgmt at hep; split_ifs at hep <;> (injection hep with hep; subst hep; exact ⟨rfl, rfl⟩)
          simp only [hep] at hr; split at hr
          · ssupp hr [abortE]; subst hr; exact ⟨hS_noop.vR_idx, hS_noop.cache_idx, hS_noop.bound⟩
          · ssupp hr [run_liftH, MonadAttach.mem_support_bind]
            rcases hr with ⟨⟨res_vs, h'⟩, hvs, hr2⟩
            obtain ⟨hl1, hl2, h0, _, hc', hvp'⟩ := mem_support_vSend_local cka prng fs mo hvs
            have hc' := hc' hS.cache_idx; have hbound' := hS.bound_step mo hnot.2 hrem hl2 h0
            rcases res_vs with _ | ⟨st', c⟩
            · ssupp hr2 [abortE]; subst hr2; exact ⟨hS.vR_mono mo hl1, hc', hbound'⟩
            · ssupp hr2; subst hr2; obtain ⟨_, hvR_st'⟩ := hvp' st' c rfl
              refine ⟨fun Q rsv hq => ?_, hc', by dsimp only [SM.GameState.record]; rwa [hs₁_win]⟩
              dsimp only [SM.GameState.record] at hq; rw [hs₁_st] at hq hvR_st'
              exact hS.mono_sessions mo hl1 (fun rsv hr => hS.vR_mono mo hl1 P rsv (hvR_st' ▸ hr)) Q rsv hq
    · ssupp hr [stepL, implE, QueryImpl.add_apply, challE, Mode.cfg, hauth, SM.Config.auth, Bool.not_false, Bool.or_true]
      split at hr <;> [skip; split at hr] <;> (ssupp hr; subst hr; exact hS_noop)
    · ssupp hr [stepL, implE, QueryImpl.add_apply, deliverE, Mode.cfg, hauth, SM.Config.auth, Bool.false_and]
      split at hr
      · ssupp hr; subst hr; exact hS_noop
      · rename_i hnot; simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hnot
        split at hr
        · ssupp hr; subst hr; exact hS_noop
        · ssupp hr [run_liftH, MonadAttach.mem_support_bind]
          rcases hr with ⟨⟨res_vr, h'⟩, hvr, hr2⟩
          obtain ⟨hl1, hl2, h0, hcache', hvp'⟩ := mem_support_vRecv_local cka prng fs mo hvr (hS.vR_idx P) hS.cache_idx
          have hbound' := hS.bound_step mo hnot.2 hrem hl2 h0; have hc' := hS.cache_mono mo hl1 hcache'
          rcases res_vr with _ | (_ | ⟨st', t', i', m'⟩)
          · ssupp hr2 [abortE]; subst hr2; exact ⟨hS.vR_mono mo hl1, hc', hbound'⟩
          · ssupp hr2; subst hr2; exact ⟨hS.vR_mono mo hl1, hc', hbound'⟩
          · ssupp hr2 [commitE, hooksLocal, run_liftH]; subst hr2
            exact ⟨hS_acc hl1 (hvp' st' t' i' m' rfl).2.1, hc', hbound'⟩
    · ssupp hr [stepL, implE, QueryImpl.add_apply, injectE, Mode.cfg, hauth, SM.Config.auth]
      split at hr
      · ssupp hr; subst hr; exact hS_noop
      · rename_i hnot; simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hnot
        have hnw : esL.g.win = false := hnot.1.1.2
        ssupp hr [run_liftH, MonadAttach.mem_support_bind]
        rcases hr with ⟨⟨res_vr, h'⟩, hvr, hr2⟩
        obtain ⟨hl1, hl2, h0, hcache', hvp'⟩ := mem_support_vRecv_local cka prng fs mo hvr (hS.vR_idx P) hS.cache_idx
        have hbound' := hS.bound_step mo hnw hrem hl2 h0; have hc' := hS.cache_mono mo hl1 hcache'
        rcases res_vr with _ | (_ | ⟨st', t', i', m'⟩)
        · ssupp hr2 [abortE]; subst hr2; exact ⟨hS.vR_mono mo hl1, hc', hbound'⟩
        · ssupp hr2; subst hr2; exact ⟨hS.vR_mono mo hl1, hc', hbound'⟩
        · obtain ⟨_, hvR_st', hlast_tStar⟩ := hvp' st' t' i' m' rfl
          simp only [pure_bind] at hr2; split at hr2
          · ssupp hr2; subst hr2; exact ⟨hS.vR_mono mo hl1, hc', hbound'⟩
          · split at hr2
            · ssupp hr2 [commitE, hooksLocal, run_liftH]; subst hr2; exact ⟨hS_acc hl1 hvR_st', hc', hbound'⟩
            · split at hr2
              · rename_i ht'; ssupp hr2; subst hr2
                obtain ⟨idx, hidx_lt, hlast_eq⟩ := hlast_tStar (beq_iff_eq.mp ht')
                have hidx_q : idx < q := by
                  rcases hS.bound with ⟨hwin, _⟩ | ⟨_, ⟨ht0, _, _⟩ | ⟨_, _⟩⟩
                  · rw [hwin] at hnw; cases hnw
                  · rw [h0 ht0] at hidx_lt; omega
                  · omega
                exact ⟨hS.vR_mono mo hl1, hc', Or.inl ⟨rfl, ⟨idx, hidx_q, hlast_eq⟩⟩⟩
              · ssupp hr2; subst hr2; exact ⟨hS.vR_mono mo hl1, hc', hbound'⟩
    · ssupp hr [stepL, implE, QueryImpl.add_apply, corrE]
      split at hr
      · ssupp hr; subst hr; exact hS_noop
      · split at hr <;> (ssupp hr [abortE, hooksLocal, run_liftH]; subst hr; exact ⟨hS_noop.vR_idx, hS_noop.cache_idx, hS_noop.bound⟩)

theorem runLoc_le_sum_runLocAt (hauth : mo.auth = true) {q rem : ℕ}
    {p : (SMS).Domain → Prop} [DecidablePred p]
    (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : SMC Bool) (hq : oa.IsQueryBoundP p rem)
    (esL : ESL) (hS : SessInv mo q rem esL) :
    𝒟[RunLoc oa esL] {true} ≤
      ∑ j ∈ Finset.range q, 𝒟[RunLocAt j oa esL] {true} := by
  induction oa using OracleComp.inductionOn generalizing rem esL with
  | pure a =>
    simp only [runLoc, runLocAt, simulateQ_pure, StateT.run_pure, pure_bind, evalDist_pure]
    by_cases hwin : authOut (2 + Δcka) mo.policy esL = true
    · rw [hwin]; simp only [Bool.true_and, Set.mem_singleton_iff, ↓reduceIte]
      have hwin_g : esL.g.win = true := by unfold authOut at hwin; simp only [Bool.and_eq_true] at hwin; exact hwin.1.2
      rcases hS.bound with ⟨_, j, hj, hlast⟩ | ⟨hnw, _⟩
      · exact le_trans (by simp [hlast]) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hj))
      · rw [hwin_g] at hnw; cases hnw
    · simp [Bool.eq_false_iff.mpr hwin]
  | query_bind t r ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [runLoc_query_bind, runLocAt_query_bind]
    refine evalDist_bind_le_sum _ _ _ _ fun x hx => ?_
    have hstep := stepL_sessInv cka prng fs Δcka qep mo hauth t esL hS
    cases t with
    | inl c => exact ih x.1 (by simpa [hp_inl c] using hq.2 x.1) x.2 (hstep.1 c rfl x hx)
    | inr q_sm =>
      exact ih x.1 (by simpa [hp_inr q_sm] using hq.2 x.1) x.2
        (hstep.2 q_sm rfl (hq.1.resolve_left (not_not.mpr (hp_inr q_sm))) x hx)

theorem localAuth_le_sum_localAuthAt (tL : Option ℕ) (t q : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) (hq : SM.MakesAtMostQueries A q) :
    𝒟[localAuth cka prng fs lam Δcka qep tL t A] {true} ≤
      ∑ j ∈ Finset.range q, 𝒟[localAuthAt cka prng fs lam Δcka qep j tL t A] {true} := by
  rw [SM.MakesAtMostQueries] at hq; dsimp only [localAuth, localAuthAt]
  refine evalDist_bind_le_sum _ q _ _ fun ⟨vs, h⟩ hx => ?_
  rcases vs with _ | ⟨vA, vB⟩
  · simp
  · let mo : Mode := ⟨true, tL, t⟩
    refine runLoc_le_sum_runLocAt cka prng fs Δcka qep mo rfl (fun _ => by simp) (fun _ => by simp) A hq _ ?_
    ssupp hx [initLocal, simulateQ_lImpl_run_lift_sampleT, MonadAttach.mem_support_bind]
    rcases hx with ⟨kr, _, kc, _, ⟨⟨σ, k, sid⟩, s3⟩, hroot, ⟨idx?, s4⟩, hreg, hvAB, rfl⟩
    injection hvAB with hvAB; injection hvAB with hvA hvB; subst hvA hvB
    obtain ⟨hl_r, hc_r, _, hsid_r1, hsid_r2⟩ := mem_support_rootL prng mo hroot
    obtain ⟨hnone_reg, hsome_reg⟩ := mem_support_regSessOf hreg
    refine ⟨fun P rsv hrsv => ?_, fun Tc σ' k' idx' hc => ?_, Or.inr ⟨rfl, ?_⟩⟩
    · cases P <;> dsimp only [mkParties] at hrsv
      · split at hrsv
        · rename_i ht0; injection hrsv with hrsv; subst hrsv
          obtain ⟨I', hsid⟩ := hsid_r1 ht0.symm; exact (hsome_reg I' hsid).1
        · cases hrsv
      · cases hrsv
    · rcases sid with _ | Ik
      · rw [(hnone_reg rfl).2, hc_r] at hc; cases hc
      · rw [(hsome_reg Ik rfl).2.2.2.1, hc_r] at hc; cases hc
    · by_cases ht0 : mo.tStar = 0
      · obtain ⟨I', hsid⟩ := hsid_r1 ht0.symm
        exact Or.inl ⟨ht0, by dsimp only; have hle := (hsome_reg I' hsid).2.2.1; rw [hl_r] at hle; exact hle, le_rfl⟩
      · obtain ⟨_, hs4⟩ := hnone_reg (hsid_r2 (Ne.symm ht0))
        exact Or.inr ⟨Nat.pos_of_ne_zero ht0, by dsimp only; rw [hs4, hl_r]; exact Nat.zero_add _ ▸ le_rfl⟩

/-! ### Coupling `redPRNGAuth` with `localAuth` -/

@[simp] theorem simulateQ_pImpl_sampleT {α : Type} [SampleableType α] (sp : PG) :
    (SimP (sampleT α : Engine.TComp (PRFPRNG.spec Sig I K) α)).run sp =
      (($ᵗ α : ProbComp α) >>= fun a => pure (a, sp)) := simulateQ_sampleT_run _ sp

@[simp] theorem simulateQ_pImpl_run_lift_sampleT {HS α : Type} [SampleableType α] (s : HS) (sp : PG) :
    (SimP ((StateT.lift (sampleT α) : StateT HS (TComp (PRFPRNG.spec Sig I K)) α).run s)).run sp =
      (($ᵗ α : ProbComp α) >>= fun a => pure ((a, s), sp)) := by
  change (SimP (sampleT α >>= fun a => pure (a, s))).run sp = _; simp [StateT.run_bind]

@[simp] theorem simulateQ_pImpl_liftP {α : Type} (q : PRFPRNG.AdversaryComp Sig I K α) (s : PS) :
    SimP ((liftP q).run s) = (SimP q >>= fun a => pure (a, s)) := by
  change SimP (q >>= fun a => pure (a, s)) = _; simp

@[simp] theorem simulateQ_pImpl_processQuery (Ik : Option I) :
    SimP (PRFPRNG.processQuery (State := Sig) (Output := K) Ik) = PRFPRNG.processImpl prng Ik := by
  simp [PRFPRNG.processQuery, pImpl, PRFPRNG.oracleImpl]

@[simp] theorem simulateQ_pImpl_challPrngQuery (Ik : Option I) :
    SimP (PRFPRNG.challPrngQuery (State := Sig) (Output := K) Ik) = PRFPRNG.challPrngImpl prng Ik := by
  simp [PRFPRNG.challPrngQuery, pImpl, PRFPRNG.oracleImpl]

@[simp] theorem simulateQ_pImpl_challPrfQuery (Ik : I) :
    SimP (PRFPRNG.challPrfQuery (State := Sig) (Output := K) Ik) = PRFPRNG.challPrfImpl prng Ik := by
  simp [PRFPRNG.challPrfQuery, pImpl, PRFPRNG.oracleImpl]

@[simp] theorem simulateQ_pImpl_corrQuery :
    SimP (PRFPRNG.corrQuery (State := Sig) (Input := I) (Output := K)) = PRFPRNG.corrImpl () := by
  simp [PRFPRNG.corrQuery, pImpl, PRFPRNG.oracleImpl]

@[simp] theorem run_processImpl_some (Ik : I) (sp : PG) :
    (PRFPRNG.processImpl prng (some Ik)).run sp =
      if sp.prf then pure (none, sp)
      else pure (some (prng.up sp.σ Ik).2, { sp with σ := (prng.up sp.σ Ik).1 }) := by
  unfold PRFPRNG.processImpl PRFPRNG.samIfNec; by_cases hprf : sp.prf = true <;> simp [hprf, StateT.run_monadLift]

@[simp] theorem run_processImpl_none (sp : PG) :
    (PRFPRNG.processImpl prng (none : Option I)).run sp =
      if sp.prf then pure (none, sp)
      else (($ᵗ I : ProbComp I) >>= fun Ir =>
        pure (some (prng.up sp.σ Ir).2, { sp with σ := (prng.up sp.σ Ir).1, corr := false })) := by
  unfold PRFPRNG.processImpl PRFPRNG.samIfNec; by_cases hprf : sp.prf = true <;> simp [hprf, StateT.run_monadLift]

@[simp] theorem run_challPrngImpl_none (sp : PG) :
    (PRFPRNG.challPrngImpl prng (none : Option I)).run sp =
      (($ᵗ I : ProbComp I) >>= fun Ir =>
        if sp.prf then pure (none, sp)
        else if sp.b then
          (($ᵗ K : ProbComp K) >>= fun R' =>
            pure (some R', { sp with σ := (prng.up sp.σ Ir).1, corr := false, prng := true }))
        else
          pure (some (prng.up sp.σ Ir).2, { sp with σ := (prng.up sp.σ Ir).1, corr := false, prng := true })) := by
  rcases sp with ⟨σ, b, corr, prng_f, prf, table⟩
  cases prf <;> cases b <;> simp [PRFPRNG.challPrngImpl, PRFPRNG.samIfNec, StateT.run_monadLift]

@[simp] theorem run_challPrfImpl (Ik : I) (sp : PG) :
    (PRFPRNG.challPrfImpl prng Ik).run sp =
      if sp.corr || sp.prng then pure (none, sp)
      else if sp.b then
        match sp.table.lookup Ik with
        | some R' => pure (some ((prng.up sp.σ Ik).1, R'), { sp with prf := true })
        | none =>
          (($ᵗ K : ProbComp K) >>= fun R' =>
            pure (some ((prng.up sp.σ Ik).1, R'), { sp with prf := true, table := (Ik, R') :: sp.table }))
      else pure (some (prng.up sp.σ Ik), { sp with prf := true }) := by
  rcases sp with ⟨σ, b, corr, prng_f, prf, table⟩
  cases corr <;> cases prng_f <;> cases b <;> simp [PRFPRNG.challPrfImpl, StateT.run_monadLift]
  cases hlk : table.lookup Ik <;> simp [StateT.run_monadLift]

@[simp] theorem run_corrImpl (sp : PG) :
    (PRFPRNG.corrImpl (State := Sig) (Input := I) (Output := K) ()).run sp =
      if sp.prf then pure (none, sp) else pure (some sp.σ, { sp with corr := true }) := by
  unfold PRFPRNG.corrImpl; by_cases hprf : sp.prf = true <;> simp [hprf]

@[expose] def RelCache (cP : Option (T × Option Sig × K)) (cL : Option (T × Sig × K × Option ℕ)) : Prop :=
  (cP = none ∧ cL = none) ∨
  ∃ Tc σP σL k idx?,
    cP = some (Tc, σP, k) ∧ cL = some (Tc, σL, k, idx?) ∧ (∀ s, σP = some s → s = σL)

structure RelVP (e : ℕ) (P : Party) (vpP : VPP)
    (vpL : VPL) : Prop where
  id_P : vpP.id = P
  tcur_P : vpP.tcur = e
  id_L : vpL.id = P
  tcur_L : vpL.tcur = e
  γ_eq : vpP.γ = vpL.γ
  Tcur_eq : vpP.curCkaMsg = vpL.curCkaMsg
  vS_eq : vpP.vS = vpL.vS.map Prod.fst
  vR_eq : ∀ t, vpP.vR t = (vpL.vR t).map Prod.fst
  root_eq : ∀ s, vpP.root = some s → s = vpL.root

@[expose] def RootRel (t : ℕ) (hP : PS) (sp : PG) (hL : LS)
    (rP : (Option (Option Sig × K) × PS) × PG) (rL : (Sig × K × Option I) × LS) : Prop :=
  rP.1.1 = none ∨
  ∃ σP, rP.1.1 = some (σP, rL.1.2.1) ∧ rP.1.2 = hP ∧ rP.2.b = true ∧ rP.2.table = rL.2.table ∧
    (mo.tL.isSome = true → mo.tStar = mo.tH → rP.2.corr = true) ∧
    rL.2.cache = hL.cache ∧ rL.2.sessions = hL.sessions ∧ (∀ s, σP = some s → s = rL.1.1) ∧
    (t < mo.tStar → rP.2.σ = rL.1.1) ∧
    (t = mo.tStar → ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) → rP.2.σ = sp.σ)

theorem leComp_rootPRNG_rootL {t : ℕ} {Ik : I} {σv : Option Sig} {σ : Sig}
    {hP : PS} {sp : PG} {hL : LS} (hb : sp.b = true) (htable : sp.table = hL.table)
    (hcorr : mo.tL.isSome = true → mo.tStar = mo.tH → sp.corr = true ∨ t < mo.tH)
    (hσ_gt : mo.tStar < t → ∀ s, σv = some s → s = σ) (hσ_le : t ≤ mo.tStar → sp.σ = σ) :
    LeComp (RootRel mo t hP sp hL)
      ((SimP ((rootPRNG prng mo t Ik σv).run hP)).run sp) (SimL ((rootL prng mo t Ik σ).run hL)) := by
  unfold rootPRNG rootL
  by_cases hgt : mo.tStar < t
  · simp only [hgt, ↓reduceIte]
    rcases σv with _ | σ_P
    · srun; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · have hσ_eq := hσ_gt hgt σ_P rfl; subst hσ_eq; srun
      exact LeComp.pure (Or.inr ⟨some (prng.up σ_P Ik).1, rfl, rfl, hb, htable,
        fun h1 h2 => (hcorr h1 h2).resolve_right (by omega), rfl, rfl,
        fun _ hs => Option.some.inj hs.symm, fun _ => by omega, fun _ => by omega⟩)
  · simp only [hgt, ↓reduceIte]
    have hsp_σ : sp.σ = σ := hσ_le (Nat.le_of_not_lt hgt)
    by_cases heq : t = mo.tStar
    · simp only [heq, ↓reduceIte]
      by_cases hth : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true
      · srun [hth, simulateQ_pImpl_challPrngQuery, simulateQ_pImpl_liftP,
          simulateQ_lImpl_run_lift_sampleT, run_challPrngImpl_none]
        refine LeComp.sample_bind ($ᵗ I) fun Ir _ => ?_
        by_cases hprf : sp.prf = true
        · srun [hprf]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · srun [hprf, hb, simulateQ_pImpl_liftP, simulateQ_pImpl_corrQuery, run_corrImpl]
          exact LeComp.sample_bind ($ᵗ K) fun _ _ => by
            srun [hsp_σ]; exact LeComp.pure (Or.inr ⟨some (prng.up σ Ir).1, rfl, rfl, rfl, htable,
              fun _ _ => rfl, rfl, rfl, fun _ hs => Option.some.inj hs.symm, fun _ => by omega,
              fun _ hnot => False.elim (hnot (by simpa [Bool.and_eq_true, decide_eq_true_eq] using hth))⟩)
      · srun [hth, simulateQ_pImpl_liftP, simulateQ_pImpl_challPrfQuery, run_challPrfImpl, lookupFL]
        by_cases hcp : (sp.corr || sp.prng) = true
        · srun [hcp]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · srun [hcp, hb, htable, hsp_σ]
          have hca : mo.tL.isSome = true → mo.tStar = mo.tH → sp.corr = true := fun h1 h2 => by simp [h1, h2] at hth
          have hok : ∀ (k : K) (hL' : LS), hL'.cache = hL.cache → hL'.sessions = hL.sessions →
              RootRel mo mo.tStar hP sp hL
                ((some (some (prng.up σ Ik).1, k), hP), { sp with σ := σ, b := true, prf := true, table := hL'.table })
                (((prng.up σ Ik).1, k, some Ik), hL') := fun _ _ hc' hs' =>
            Or.inr ⟨some (prng.up σ Ik).1, rfl, rfl, rfl, rfl, hca, hc', hs',
              fun _ hs => Option.some.inj hs.symm, fun _ => by omega, fun _ _ => hsp_σ.symm⟩
          cases hlk : hL.table.lookup Ik with
          | some k => srun [hlk]; exact LeComp.pure (hok k hL rfl rfl)
          | none =>
            srun [hlk, simulateQ_lImpl_run_lift_sampleT]
            exact LeComp.sample_bind ($ᵗ K) fun k _ => LeComp.pure (hok k { hL with table := (Ik, k) :: hL.table } rfl rfl)
    · simp only [heq, ↓reduceIte]
      by_cases hth : (mo.tL.isSome && decide (t = mo.tH)) = true
      · srun [hth, simulateQ_pImpl_liftP, simulateQ_pImpl_processQuery, simulateQ_lImpl_run_lift_sampleT, run_processImpl_none]
        by_cases hprf : sp.prf = true
        · srun [hprf]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · srun [hprf, hsp_σ]
          exact LeComp.sample_bind ($ᵗ I) fun _ _ => LeComp.pure (Or.inr ⟨none, rfl, rfl, hb, htable,
            fun _ _ => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hth; omega,
            rfl, rfl, (by rintro _ ⟨⟩), fun _ => rfl, fun heq' => False.elim (heq heq')⟩)
      · simp only [hth, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt_h : (mo.tL.isSome && decide (t < mo.tH)) = true
        · srun [hlt_h, processCorr, simulateQ_pImpl_liftP, simulateQ_pImpl_processQuery, run_processImpl_some]
          by_cases hprf : sp.prf = true
          · srun [hprf]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
          · srun [hprf, simulateQ_pImpl_liftP, simulateQ_pImpl_corrQuery, run_corrImpl, hsp_σ]
            exact LeComp.pure (Or.inr ⟨some (prng.up σ Ik).1, rfl, rfl, hb, htable, fun _ _ => rfl,
              rfl, rfl, fun _ hs => Option.some.inj hs.symm, fun _ => rfl, fun heq' => False.elim (heq heq')⟩)
        · srun [hlt_h, simulateQ_pImpl_liftP, simulateQ_pImpl_processQuery, run_processImpl_some]
          by_cases hprf : sp.prf = true
          · srun [hprf]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
          · srun [hprf, hsp_σ]
            exact LeComp.pure (Or.inr ⟨none, rfl, rfl, hb, htable,
              fun h1 h2 => (hcorr h1 h2).resolve_right (fun h => by simp [h1, h] at hlt_h),
              rfl, rfl, (by rintro _ ⟨⟩), fun _ => rfl, fun heq' => False.elim (heq heq')⟩)

def VSendRel (e : ℕ) (P : Party) (vpL : VPL) (hP : PS) (sp : PG) (hL : LS)
    (rP : (Option (VPP × (Header T × E)) × PS) × PG) (rL : Option (VPL × (Header T × E)) × LS) : Prop :=
  let e' := if P.sendsIn (e + 1) then e + 1 else e
  rP.1.1 = none ∨
  ∃ vpP' vpL' c, rP.1.1 = some (vpP', c) ∧ rL.1 = some (vpL', c) ∧ c.1.1 = e' ∧ RelVP e' P vpP' vpL' ∧
    (∀ t', RelCache (rP.1.2.cache t') (rL.2.cache t')) ∧ rP.2.b = true ∧ rP.2.table = rL.2.table ∧
    (mo.tL.isSome = true → mo.tStar = mo.tH → rP.2.corr = true) ∧
    (P.sendsIn (e + 1) = true → (∀ t', t' ≠ e + 1 → rL.2.cache t' = hL.cache t') ∧
      (e + 1 < mo.tStar → rP.2.σ = vpL'.root ∧
        ∀ Tc σc k idx?, rL.2.cache (e + 1) = some (Tc, σc, k, idx?) → σc = rP.2.σ) ∧
      (e + 1 = mo.tStar → ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) → rP.2.σ = sp.σ)) ∧
    (P.sendsIn (e + 1) = false → rP.1.2 = hP ∧ rP.2 = sp ∧ rL.2 = hL ∧ vpL'.root = vpL.root)

private abbrev StartSendRel (e : ℕ) (sp : PG) (hL : LS)
    (rP : (Option (Γ × T × Option Sig × SS) × PS) × PG)
    (rL : Option (Γ × T × Sig × (SS × Option ℕ)) × LS) : Prop :=
  rP.1.1 = none ∨
  ∃ γ' T' σP σL k idx?,
    rP.1.1 = some (γ', T', σP, fs.initSender k) ∧
    rL.1 = some (γ', T', σL, (fs.initSender k, idx?)) ∧
    (∀ s, σP = some s → s = σL) ∧
    (∀ t', RelCache (rP.1.2.cache t') (rL.2.cache t')) ∧
    (∀ t', t' ≠ e + 1 → rL.2.cache t' = hL.cache t') ∧
    rP.2.b = true ∧ rP.2.table = rL.2.table ∧
    (mo.tL.isSome = true → mo.tStar = mo.tH → rP.2.corr = true) ∧
    (e + 1 < mo.tStar → rP.2.σ = σL ∧
      ∀ Tc σc k' idx', rL.2.cache (e + 1) = some (Tc, σc, k', idx') → σc = rP.2.σ) ∧
    (e + 1 = mo.tStar → ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) → rP.2.σ = sp.σ)

private theorem leComp_startSend_PRNG_local {e : ℕ} {P : Party} {gP : CtxP} {gL : CtxL}
    {vpP : VPP} {vpL : VPL} {r_coins : Option CCoins} {hP : PS} {sp : PG} {hL : LS}
    (hvp : RelVP e P vpP vpL) (hcache : ∀ t', RelCache (hP.cache t') (hL.cache t'))
    (hb : sp.b = true) (htable : sp.table = hL.table)
    (hcorr : mo.tL.isSome = true → mo.tStar = mo.tH → sp.corr = true)
    (hσ_le : e + 1 ≤ mo.tStar → sp.σ = vpL.root) :
    LeComp (StartSendRel fs mo e sp hL)
      ((SimP (((HkP).startSend gP P (e + 1) vpP.γ vpP.root r_coins).run hP)).run sp)
      (SimL
        (((HkL).startSend gL P (e + 1) vpL.γ vpL.root r_coins).run hL)) := by
  have hbody : ∀ (coins : CCoins),
      LeComp (StartSendRel fs mo e sp hL)
        ((SimP (((HkP).startSend gP P (e + 1) vpP.γ vpP.root (some coins)).run hP)).run sp)
        (SimL
          (((HkL).startSend gL P (e + 1) vpL.γ vpL.root (some coins)).run hL)) := by
    intro coins; unfold hooksPRNG hooksLocal; dsimp only; rw [hvp.γ_eq]; srun
    refine (leComp_rootPRNG_rootL prng mo hb htable (fun h1 h2 => Or.inl (hcorr h1 h2))
      (fun _ => hvp.root_eq) hσ_le).bind ?_
    rintro ⟨⟨res_root, hP1⟩, sp1⟩ ⟨⟨σL, kL, sid⟩, hL1⟩
      (hnone | ⟨σP, hres_P, hhP1, hb1, htab1, hcorr1, hc1, _, hσ_rel, hlt_σ, heq_σ⟩)
    · dsimp only at hnone; subst hnone; srun; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · dsimp only at hres_P hhP1; subst hres_P hhP1
      obtain ⟨idx?, hL2, hreg_eq, htab2, hc2⟩ := regSessOf_det (T := T) (Sig := Sig) (K := K) sid hL1
      srun [hreg_eq]
      refine LeComp.pure (Or.inr ⟨(cka.send vpL.γ coins).1, (cka.send vpL.γ coins).2.1,
        σP, σL, kL, idx?, rfl, rfl, hσ_rel, fun t' => ?_,
        fun t' ht' => by dsimp; rw [update_of_ne ht', hc2, hc1],
        hb1, (by dsimp; rw [htab1, ← htab2]), hcorr1, fun hlt => ⟨hlt_σ hlt, fun Tc σc k' idx' hc_eq => ?_⟩, heq_σ⟩)
      · dsimp only; by_cases ht' : t' = e + 1
        · subst ht'; simp only [update_self]; exact Or.inr ⟨_, σP, σL, kL, idx?, rfl, rfl, hσ_rel⟩
        · rw [update_of_ne ht', update_of_ne ht', hc2, hc1]; exact hcache t'
      · simp only [update_self, Option.some.injEq, Prod.mk.injEq] at hc_eq
        rw [← hc_eq.2.1, hlt_σ hlt]
  cases r_coins with
  | some coins => exact hbody coins
  | none =>
    unfold hooksPRNG hooksLocal; dsimp only
    rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind, simulateQ_bind,
      simulateQ_pImpl_run_lift_sampleT, simulateQ_lImpl_run_lift_sampleT, bind_assoc, bind_assoc]
    refine LeComp.sample_bind ($ᵗ CCoins) fun coins _ => ?_
    simpa only [hooksPRNG, hooksLocal, pure_bind] using hbody coins

private theorem leComp_vSend_PRNG_local {e : ℕ} {P : Party} {gP : CtxP} {gL : CtxL}
    {vpP : VPP} {vpL : VPL} {m : M} {r_coins : Option CCoins} {hP : PS} {sp : PG} {hL : LS}
    (hvp : RelVP e P vpP vpL) (hcache : ∀ t', RelCache (hP.cache t') (hL.cache t'))
    (hb : sp.b = true) (htable : sp.table = hL.table)
    (hcorr : mo.tL.isSome = true → mo.tStar = mo.tH → sp.corr = true)
    (hσ_le : P.sendsIn (e + 1) = true → e + 1 ≤ mo.tStar → sp.σ = vpL.root) :
    LeComp (VSendRel mo e P vpL hP sp hL)
      ((SimP ((vSend HkP gP P vpP m none r_coins).run hP)).run sp)
      (SimL
        ((vSend HkL gL P vpL m none r_coins).run hL)) := by
  unfold vSend; rw [hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L]
  by_cases hsends : P.sendsIn (e + 1) = true
  · srun [hsends]
    refine (leComp_startSend_PRNG_local cka prng fs mo hvp hcache hb htable hcorr (hσ_le hsends)).bind ?_
    rintro ⟨⟨res_ssP, hP1⟩, sp1⟩ ⟨res_ssL, hL1⟩
      (hnone | ⟨γ', T', σP, σL, k, idx?, hP_eq, hL_eq, hσ_rel, hc_rel, hc_other, hb1, htab1, hcorr1, hlt_σ, heq_σ⟩)
    · dsimp only at hnone; subst hnone; srun; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · dsimp only at hP_eq hL_eq; subst hP_eq hL_eq; srun [hooksPRNG, hooksLocal]
      exact LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (by simp [hsends]),
        by simp only [hsends, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvp.vR_eq, hσ_rel⟩,
        hc_rel, hb1, htab1, hcorr1, fun _ => ⟨hc_other, hlt_σ, heq_σ⟩, fun hns => by simp [hsends] at hns⟩)
  · have hns := Bool.eq_false_iff.mpr hsends
    simp only [hns, Bool.false_eq_true, ↓reduceIte, pure_bind]
    have hvS := hvp.vS_eq
    rcases hvSL : vpL.vS with _ | ⟨ss, idx?⟩ <;>
    · rw [hvSL] at hvS; simp only [Option.map_none, Option.map_some] at hvS
      srun [hvS, hvSL, hooksPRNG, hooksLocal, hvp.tcur_P, hvp.tcur_L, hvp.Tcur_eq]
      refine LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (by simp [hns]), ?_,
        hcache, hb, htable, hcorr, (fun hs => by simp [hns] at hs), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩)
      simp only [hns, Bool.false_eq_true, ↓reduceIte]
      first | exact hvp | exact ⟨hvp.id_P, rfl, hvp.id_L, rfl, hvp.γ_eq, rfl, rfl, hvp.vR_eq, hvp.root_eq⟩

private abbrev StartRecvRel (e : ℕ) (hP : PS) (sp : PG) (hL : LS)
    (rP : (Option (Option (Γ × Option Sig × RS)) × PS) × PG)
    (rL : Option (Option (Γ × Sig × (RS × Option ℕ))) × LS) : Prop :=
  rP.1.1 = none ∨
  (rP.1.1 = some none ∧ rL.1 = some none ∧ rP.1.2 = hP ∧ rP.2 = sp ∧ rL.2 = hL) ∨
  ∃ γ' σP σL k idx?,
    rP.1.1 = some (some (γ', σP, fs.initReceiver k)) ∧
    rL.1 = some (some (γ', σL, (fs.initReceiver k, idx?))) ∧
    (∀ s, σP = some s → s = σL) ∧ rP.1.2 = hP ∧ rL.2.cache = hL.cache ∧
    rP.2.b = true ∧ rP.2.table = rL.2.table ∧
    (mo.tL.isSome = true → mo.tStar = mo.tH → rP.2.corr = true) ∧ rP.2.σ = sp.σ ∧
    (e + 1 ≠ mo.tStar → ∃ Tc, hL.cache (e + 1) = some (Tc, σL, k, idx?))

private theorem leComp_startRecv_PRNG_local {e : ℕ} {P : Party} {gP : CtxP} {gL : CtxL}
    {vpP : VPP} {vpL : VPL} {Tn : T} {hP : PS} {sp : PG} {hL : LS}
    (hvp : RelVP e P vpP vpL) (hcache : ∀ t', RelCache (hP.cache t') (hL.cache t'))
    (hb : sp.b = true) (htable : sp.table = hL.table)
    (hcorr : mo.tL.isSome = true → mo.tStar = mo.tH → sp.corr = true)
    (hσ_tStar : e + 1 = mo.tStar → ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) → sp.σ = vpL.root) :
    LeComp (StartRecvRel fs mo e hP sp hL)
      ((SimP (((HkP).startRecv gP P (e + 1) vpP.γ vpP.root Tn).run hP)).run sp)
      (SimL
        (((HkL).startRecv gL P (e + 1) vpL.γ vpL.root Tn).run hL)) := by
  unfold hooksPRNG hooksLocal; dsimp only; rw [hvp.γ_eq]; srun
  let kk := cka.receive vpL.γ Tn
  have hforged :
      LeComp (StartRecvRel fs mo e hP sp hL)
        ((SimP ((if mo.auth && decide (e + 1 = mo.tStar) then do
              match ← liftP (PRFPRNG.challPrfQuery kk.2) with
              | none => return none
              | some (σ', k') => return some (some (kk.1, some σ', fs.initReceiver k'))
            else return some none : HM (PRFPRNG.spec Sig I K) PS _).run hP)).run sp)
        (SimL ((if mo.auth && decide (e + 1 = mo.tStar) then do
              if mo.tL.isSome && decide (mo.tStar = mo.tH) then return none
              let k' ← lookupFL kk.2; let idx ← regSess kk.2
              return some (some (kk.1, (prng.up vpL.root kk.2).1, (fs.initReceiver k', some idx)))
            else return some none : LHM _).run hL)) := by
    by_cases hauth_t : (mo.auth && decide (e + 1 = mo.tStar)) = true
    · srun [hauth_t, simulateQ_pImpl_liftP, simulateQ_pImpl_challPrfQuery, run_challPrfImpl]
      have ht_eq : e + 1 = mo.tStar := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hauth_t; exact hauth_t.2
      by_cases hth : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true
      · have hsp_corr : sp.corr = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hth; exact hcorr hth.1 hth.2
        srun [hth, hsp_corr]; exact LeComp.pure (Or.inl rfl)
      · simp only [hth, Bool.false_eq_true, ↓reduceIte]
        have hsp_σ : sp.σ = vpL.root := hσ_tStar ht_eq fun h => by simp [h.1, h.2] at hth
        by_cases hcp : (sp.corr || sp.prng) = true
        · srun [hcp]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · srun [hcp, hb, htable, hsp_σ, lookupFL]
          have hreg_done : ∀ (k' : K) (hL' : LS), hL'.cache = hL.cache →
              LeComp (StartRecvRel fs mo e hP sp hL)
                (pure ((some (some (kk.1, some (prng.up vpL.root kk.2).1, fs.initReceiver k')), hP),
                  { sp with σ := vpL.root, b := true, prf := true, table := hL'.table }))
                (SimL ((regSess kk.2).run hL') >>= fun x =>
                  pure (some (some (kk.1, (prng.up vpL.root kk.2).1, (fs.initReceiver k', some x.1))), x.2)) :=
            fun k' hL' hc' => by
              obtain ⟨idx, _, hreg_eq, htab2, hc2⟩ := regSess_det (T := T) (Sig := Sig) (K := K) kk.2 hL'
              srun [hreg_eq]
              exact LeComp.pure (Or.inr (Or.inr ⟨kk.1, some (prng.up vpL.root kk.2).1, (prng.up vpL.root kk.2).1,
                k', some idx, rfl, rfl, (fun _ hs => Option.some.inj hs.symm), rfl, hc2.trans hc', rfl,
                htab2.symm, hcorr, hsp_σ.symm, fun hne => False.elim (hne ht_eq)⟩))
          cases hlk : hL.table.lookup kk.2 with
          | some k' => srun [hlk]; exact hreg_done k' hL rfl
          | none =>
            srun [hlk, simulateQ_lImpl_run_lift_sampleT]
            exact LeComp.sample_bind ($ᵗ K) fun k' _ =>
              hreg_done k' { hL with table := (kk.2, k') :: hL.table } rfl
    · srun [hauth_t]; exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
  rcases hcache (e + 1) with ⟨hcP, hcL⟩ | ⟨Tc, σP, σL, k, idx?, hcP, hcL, hσ_rel⟩
  · simp only [hcP, hcL]; exact hforged
  · simp only [hcP, hcL]; by_cases hTc : Tc = Tn
    · subst hTc; srun
      exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ Tc).1, σP, σL, k, idx?,
        rfl, rfl, hσ_rel, rfl, rfl, hb, htable, hcorr, rfl, fun _ => ⟨Tc, hcL⟩⟩))
    · simp only [hTc, ↓reduceIte]; exact hforged

@[expose] def VRecvRel (e : ℕ) (P : Party) (c : Header T × E) (vpL : VPL) (hP : PS) (sp : PG)
    (hL : LS)
    (rP : (Option (Option (VPP × ℕ × ℕ × M)) × PS) ×
      PG)
    (rL : Option (Option (VPL × ℕ × ℕ × M)) ×
      LS) : Prop :=
  let t := c.1.1
  rP.1.1 = none ∨
  (rP.1.1 = some none ∧ rL.1 = some none ∧ rP.1.2 = hP ∧ rL.2.cache = hL.cache ∧ rP.2.b = true ∧
    rP.2.table = rL.2.table ∧ (mo.tL.isSome = true → mo.tStar = mo.tH → rP.2.corr = true) ∧ rP.2.σ = sp.σ) ∨
  ∃ vpP' vpL' i' m', rP.1.1 = some (some (vpP', t, i', m')) ∧ rL.1 = some (some (vpL', t, i', m')) ∧
    t ≤ e + 1 ∧ P.sendsIn t = false ∧ RelVP (max e t) P vpP' vpL' ∧ rP.1.2 = hP ∧ rL.2.cache = hL.cache ∧
    rP.2.b = true ∧ rP.2.table = rL.2.table ∧ (mo.tL.isSome = true → mo.tStar = mo.tH → rP.2.corr = true) ∧
    rP.2.σ = sp.σ ∧ (t ≤ e → vpL'.root = vpL.root) ∧
    (t = e + 1 → t ≠ mo.tStar → ∃ Tc k idx?, hL.cache (e + 1) = some (Tc, vpL'.root, k, idx?))

theorem leComp_vRecv_PRNG_local {e : ℕ} {P : Party} {gP : CtxP} {gL : CtxL}
    {vpP : VPP} {vpL : VPL} {c : Header T × E} {rec : Option (SM.Record M (Header T × E))}
    {hP : PS} {sp : PG} {hL : LS}
    (hvp : RelVP e P vpP vpL) (hcache : ∀ t', RelCache (hP.cache t') (hL.cache t'))
    (hb : sp.b = true) (htable : sp.table = hL.table)
    (hcorr : mo.tL.isSome = true → mo.tStar = mo.tH → sp.corr = true)
    (hσ_tStar : P.sendsIn (e + 1) = false → e + 1 = mo.tStar →
      ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) → sp.σ = vpL.root) :
    LeComp (VRecvRel mo e P c vpL hP sp hL)
      ((SimP ((vRecv HkP gP P vpP c rec).run hP)).run sp)
      (SimL
        ((vRecv HkL gL P vpL c rec).run hL)) := by
  have hrej : LeComp (VRecvRel (M := M) mo e P c vpL hP sp hL)
      (pure ((some none, hP), sp)) (pure (some none, hL)) :=
    LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, hb, htable, hcorr, rfl⟩))
  unfold vRecv; dsimp only; rw [hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L]
  by_cases hguard : (P.sendsIn c.1.1 || decide (e + 1 < c.1.1)) = true
  · srun [hguard]; exact hrej
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
    have hns : P.sendsIn c.1.1 = false := Bool.eq_false_iff.mpr hguard.1
    have htle : c.1.1 ≤ e + 1 := Nat.le_of_not_lt hguard.2
    by_cases hnew : c.1.1 = e + 1
    · simp only [hnew, ↓reduceIte]
      have hmax : max e (e + 1) = e + 1 := Nat.max_eq_right (Nat.le_succ e)
      cases hTn : c.1.2 with
      | none => srun; exact hrej
      | some Tn =>
        srun
        have hns_e1 : P.sendsIn (e + 1) = false := hnew ▸ hns
        refine (leComp_startRecv_PRNG_local cka prng fs mo hvp hcache hb htable hcorr (hσ_tStar hns_e1)).bind ?_
        rintro ⟨⟨res_srP, hP1⟩, sp1⟩ ⟨res_srL, hL1⟩
          (hnone | ⟨hP_none, hL_none, rfl, rfl, rfl⟩ |
            ⟨γ', σP, σL, k, idx?, hP_some, hL_some, hσ_rel, hhP1, hc1, hb1, htab1, hcorr1, hσ1, hcache_ne⟩)
        · dsimp only at hnone; subst hnone; srun; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · dsimp only at hP_none hL_none; subst hP_none hL_none; srun; exact hrej
        · dsimp only at hP_some hL_some hhP1; subst hP_some hL_some hhP1
          simp only [pure_bind, update_self, hooksPRNG, hooksLocal]
          cases hfs : fs.receive (fs.initReceiver k) c.1 c.2 with
          | none => srun [hfs]; exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, hc1, hb1, htab1, hcorr1, hσ1⟩))
          | some out =>
            rcases out with ⟨rs', i', m'⟩; srun [hfs]
            refine LeComp.pure ?_; dsimp only [VRecvRel]; rw [hnew, hmax]
            refine Or.inr (Or.inr ⟨_, _, i', m', rfl, rfl, le_rfl, hns_e1,
              ⟨rfl, rfl, rfl, rfl, rfl, hvp.Tcur_eq, hvp.vS_eq, fun t' => ?_, hσ_rel⟩,
              rfl, hc1, hb1, htab1, hcorr1, hσ1, fun _ => by omega,
              fun _ hne => let ⟨Tc, hc_eq⟩ := hcache_ne hne; ⟨Tc, k, idx?, hc_eq⟩⟩)
            dsimp only; rw [update_idem, update_idem]
            by_cases ht' : t' = e + 1 <;> simp [ht', hvp.vR_eq]
    · simp only [hnew, ↓reduceIte, pure_bind]
      have hmax : max e c.1.1 = e := Nat.max_eq_left (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew))
      have hvR := hvp.vR_eq c.1.1
      rcases hvRL : vpL.vR c.1.1 with _ | ⟨rs, idx?⟩
      · rw [hvRL, Option.map_none] at hvR; srun [hvR, hvRL]; exact hrej
      · rw [hvRL, Option.map_some] at hvR; simp only [hvR, hvRL, hooksPRNG, hooksLocal]
        cases hfs : fs.receive rs c.1 c.2 with
        | none => srun [hfs]; exact hrej
        | some out =>
          rcases out with ⟨rs', i', m'⟩; srun [hfs]
          refine LeComp.pure (Or.inr (Or.inr ⟨_, _, i', m', rfl, rfl, htle, hns, ?_,
            rfl, rfl, hb, htable, hcorr, rfl, fun _ => rfl, fun heq => False.elim (hnew heq)⟩))
          rw [hmax]
          exact ⟨hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L, hvp.γ_eq, hvp.Tcur_eq, hvp.vS_eq,
            fun t' => by dsimp only; by_cases ht' : t' = c.1.1 <;> simp [ht', hvp.vR_eq], hvp.root_eq⟩

/-- Synchronized invariant between `redPRNGAuth` (at `b = true`) and `hooksLocal`. -/
structure SyncPL (esP : ESP) (sp : PG)
    (esL : ESL) : Prop where
  abort_eq : esP.abort = esL.abort
  g_eq : eraseSt esP.g = eraseSt esL.g
  vp_rel : ∀ P, RelVP (esL.g.epoch P) P (esP.g.st P) (esL.g.st P)
  cache_rel : ∀ t', RelCache (esP.h.cache t') (esL.h.cache t')
  sp_b : sp.b = true
  table_eq : sp.table = esL.h.table
  corr_tH : mo.tL.isSome = true → mo.tStar = mo.tH → sp.corr = true
  comp_inv : ∀ pos ∈ esL.g.comp, SM.healedBy esL.g.tL (2 + Δcka) pos.epoch = false
  trans_epoch : ∀ r ∈ esL.g.trans,
    r.pos.epoch ≤ esL.g.epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch
  epoch_le : ∀ P, esL.g.epoch P ≤ esL.g.epoch P.other + 1
  epoch_sends : ∀ P, esL.g.epoch P.other < esL.g.epoch P → P.sendsIn (esL.g.epoch P) = true
  root_max : ∀ P, esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B) →
    esL.g.epoch P < mo.tStar → (esL.g.st P).root = sp.σ
  root_pred : 0 < mo.tStar → ∀ P, esL.g.epoch P = mo.tStar - 1 →
    ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) → (esL.g.st P).root = sp.σ
  cache_max : ∀ Tc σc k idx?,
    esL.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, σc, k, idx?) →
    max (esL.g.epoch .A) (esL.g.epoch .B) < mo.tStar → σc = sp.σ

@[expose] def StepRel {α : Type}
    (rP : (α × ESP) × PG) (rL : α × ESL) : Prop :=
  rP.1.2.abort = true ∨ (rP.1.1 = rL.1 ∧ SyncPL Δcka mo rP.1.2 rP.2 rL.2)

local notation "SPL" => SyncPL Δcka mo
local notation "SRel" => StepRel Δcka mo

theorem max_epoch_eq_of_eq {ep : Party → ℕ} {P : Party} (h : ep P = ep P.other) :
    max (ep .A) (ep .B) = ep P := by
  cases P <;> simp [Party.other] at h ⊢ <;> omega

theorem max_epoch_update_succ {ep : Party → ℕ} {P : Party} (h : ep P = ep P.other) :
    max (update ep P (ep P + 1) .A) (update ep P (ep P + 1) .B) = ep P + 1 := by
  cases P <;> simp [Party.other] at h ⊢ <;> omega

theorem max_epoch_accept_succ {ep : Party → ℕ} {P : Party} (hle : ep P.other ≤ ep P + 1)
    (hge : ep P + 1 ≤ ep P.other) :
    max (update ep P (max (ep P) (ep P + 1)) .A)
      (update ep P (max (ep P) (ep P + 1)) .B) = ep P + 1 := by
  have heq : ep P.other = ep P + 1 := by omega
  cases P <;> simp [Party.other] at heq ⊢ <;> omega

theorem epoch_eq_other_of_sendsIn_succ {ep : Party → ℕ} {P : Party}
    (hle : ∀ Q, ep Q ≤ ep Q.other + 1)
    (hsends_inv : ∀ Q, ep Q.other < ep Q → Q.sendsIn (ep Q) = true)
    (hsends : P.sendsIn (ep P + 1) = true) :
    ep P = ep P.other := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have heq : ep P.other = ep P + 1 := by
      have := hle P.other
      rw [Party.other_other] at this
      omega
    have hs_other := hsends_inv P.other (by rw [Party.other_other]; exact hlt)
    rw [heq, sendsIn_other, hsends] at hs_other
    cases hs_other
  · have hs_P := hsends_inv P hgt
    have := sendsIn_succ_false hs_P
    rw [hsends] at this
    cases this

theorem epMgmt_sync {St₁ St₂ Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    {g₁ : SM.GameState St₁ Msg C}
    {g₂ : SM.GameState St₂ Msg C} (h : eraseSt g₁ = eraseSt g₂) (Δ qep : ℕ) (P : Party)
    (bad : Bool) :
    (g₁.epMgmt Δ qep P bad = none ∧ g₂.epMgmt Δ qep P bad = none) ∨
    ∃ s₁ s₂,
      g₁.epMgmt Δ qep P bad = some s₁ ∧
      g₂.epMgmt Δ qep P bad = some s₂ ∧
      eraseSt s₁ = eraseSt s₂ ∧
      s₁.st = g₁.st ∧
      s₂.st = g₂.st ∧
      s₂.trans = g₂.trans ∧
      s₂.epoch = (if P.sendsIn (g₂.epoch P + 1) then
        update g₂.epoch P (g₂.epoch P + 1) else g₂.epoch) ∧
      ((∀ pos ∈ g₂.comp, SM.healedBy g₂.tL Δ pos.epoch = false) →
        ∀ pos ∈ s₂.comp, SM.healedBy s₂.tL Δ pos.epoch = false) := by
  unfold SM.GameState.epMgmt
  rw [eraseSt_epoch h, eraseSt_safeCh h]
  by_cases hsends : P.sendsIn (g₂.epoch P + 1) = true
  · simp only [hsends, ↓reduceIte]
    by_cases hqep : qep < g₂.epoch P + 1
    · simp [hqep]
    · simp only [hqep, ↓reduceIte]
      refine Or.inr ⟨_, _, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · split <;> (cases g₁; cases g₂; simp_all [eraseSt, SM.GameState.leak])
      · split <;> rfl
      · split <;> rfl
      · split <;> rfl
      · split <;> rfl
      · intro hcomp pos hpos; dsimp only at hpos ⊢
        by_cases hc : (bad && !g₂.safeCh Δ P) = true <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
        · exact healedBy_leak_false _ _ _ _ (hcomp pos hpos)
        · exact hcomp pos hpos
  · simp only [hsends, Bool.false_eq_true, ↓reduceIte]
    by_cases hqep : qep < g₂.epoch P
    · simp [hqep]
    · simp only [hqep, ↓reduceIte]
      exact Or.inr ⟨g₁, g₂, rfl, rfl, h, rfl, rfl, rfl, rfl, id⟩

private theorem SyncPL.with_h_sp {Δcka : ℕ} {mo : Mode} {esP : ESP}
    {sp sp1 : PG} {esL : ESL} {hL1 : LS} (hsync : SyncPL Δcka mo esP sp esL)
    (hc1 : hL1.cache = esL.h.cache) (hb1 : sp1.b = true) (htab1 : sp1.table = hL1.table)
    (hcorr1 : mo.tL.isSome = true → mo.tStar = mo.tH → sp1.corr = true) (hσ1 : sp1.σ = sp.σ) :
    SyncPL Δcka mo esP sp1 { esL with h := hL1 } :=
  ⟨hsync.abort_eq, hsync.g_eq, hsync.vp_rel, fun t' => hc1.symm ▸ hsync.cache_rel t', hb1, htab1,
    hcorr1, hsync.comp_inv, hsync.trans_epoch, hsync.epoch_le, hsync.epoch_sends,
    fun Q h1 h2 => (hsync.root_max Q h1 h2).trans hσ1.symm,
    fun hpos Q h1 h2 => (hsync.root_pred hpos Q h1 h2).trans hσ1.symm,
    fun Tc σc k idx? h1 h2 => (hsync.cache_max Tc σc k idx? (hc1 ▸ h1) h2).trans hσ1.symm⟩

private theorem SyncPL.with_win {Δcka : ℕ} {mo : Mode} {esP : ESP} {sp : PG} {esL : ESL}
    (hsync : SyncPL Δcka mo esP sp esL) (w : Bool) :
    SyncPL Δcka mo { esP with g := { esP.g with win := w } } sp { esL with g := { esL.g with win := w } } :=
  ⟨hsync.abort_eq, eraseSt_with_win hsync.g_eq w, hsync.vp_rel, hsync.cache_rel, hsync.sp_b,
    hsync.table_eq, hsync.corr_tH, hsync.comp_inv, hsync.trans_epoch, hsync.epoch_le,
    hsync.epoch_sends, hsync.root_max, hsync.root_pred, hsync.cache_max⟩

private theorem SyncPL.accept {Δcka : ℕ} {mo : Mode} {esP : ESP} {sp sp1 : PG} {esL : ESL} {hL1 : LS}
    (hsync : SyncPL Δcka mo esP sp esL) {P : Party} {pos : SM.Pos} {vpP' : VPP} {vpL' : VPL}
    (hpos_le : pos.epoch ≤ esL.g.epoch P + 1)
    (hpos_other : pos.epoch = esL.g.epoch P + 1 → pos.epoch ≤ esL.g.epoch P.other)
    (hvp' : RelVP (max (esL.g.epoch P) pos.epoch) P vpP' vpL')
    (hroot_le : pos.epoch ≤ esL.g.epoch P → vpL'.root = (esL.g.st P).root)
    (hcache_e1 : pos.epoch = esL.g.epoch P + 1 → pos.epoch ≠ mo.tStar →
      ∃ Tc k idx?, esL.h.cache (esL.g.epoch P + 1) = some (Tc, vpL'.root, k, idx?))
    (hc1 : hL1.cache = esL.h.cache) (hb1 : sp1.b = true) (htab1 : sp1.table = hL1.table)
    (hcorr1 : mo.tL.isSome = true → mo.tStar = mo.tH → sp1.corr = true) (hσ1 : sp1.σ = sp.σ) :
    SyncPL Δcka mo { esP with g := esP.g.accept P vpP' pos } sp1
      { esL with g := esL.g.accept P vpL' pos, h := hL1 } := by
  have hacc_ep : (esL.g.accept P vpL' pos).epoch = update esL.g.epoch P (max (esL.g.epoch P) pos.epoch) := rfl
  have hacc_old : pos.epoch ≠ esL.g.epoch P + 1 → (esL.g.accept P vpL' pos).epoch = esL.g.epoch := fun hne => by
    rw [hacc_ep, Nat.max_eq_left (by omega), update_eq_self]
  have hmax_old : pos.epoch = esL.g.epoch P + 1 → max (esL.g.epoch .A) (esL.g.epoch .B) = esL.g.epoch P + 1 := fun hnew => by
    have h0 := hpos_other hnew; have := hsync.epoch_le P.other
    cases P <;> simp [Party.other, hnew] at h0 this ⊢ <;> omega
  have hmax_eq : max ((esL.g.accept P vpL' pos).epoch .A) ((esL.g.accept P vpL' pos).epoch .B) =
      max (esL.g.epoch .A) (esL.g.epoch .B) := by
    by_cases hnew : pos.epoch = esL.g.epoch P + 1
    · rw [hacc_ep, hmax_old hnew]; have h0 := hpos_other hnew; have := hsync.epoch_le P.other
      cases P <;> simp [Party.other, hnew] at h0 this ⊢ <;> omega
    · rw [hacc_old hnew]
  have hroot_new : pos.epoch = esL.g.epoch P + 1 → pos.epoch < mo.tStar → vpL'.root = sp.σ := fun hnew hlt =>
    let ⟨Tc, k, idx?, hc_eq⟩ := hcache_e1 hnew (by omega)
    hsync.cache_max Tc vpL'.root k idx? ((hmax_old hnew).symm ▸ hc_eq) (by rw [hmax_old hnew]; omega)
  refine ⟨hsync.abort_eq, eraseSt_accept hsync.g_eq P vpP' vpL' pos, fun Q => by
    dsimp only; rw [hacc_ep]; dsimp only [SM.GameState.accept]
    by_cases hQ : Q = P
    · subst Q; simp only [update_self]; exact hvp'
    · simp only [update_of_ne hQ]; exact hsync.vp_rel Q,
    fun t' => hc1.symm ▸ hsync.cache_rel t', hb1, htab1, hcorr1,
    comp_inv_accept esL.g (2 + Δcka) P vpL' pos hsync.comp_inv,
    fun r hr => by
      dsimp only at hr ⊢; rw [hacc_ep]; simp only [SM.GameState.accept, SM.GameState.delete, List.mem_filter] at hr
      obtain ⟨h1, h2⟩ := hsync.trans_epoch r hr.1
      refine ⟨?_, h2⟩; by_cases hQ : r.pos.sender = P
      · rw [hQ, update_self]; rw [hQ] at h1; omega
      · rw [update_of_ne hQ]; exact h1,
    fun Q => by
      by_cases hnew : pos.epoch = esL.g.epoch P + 1
      · dsimp; rw [hacc_ep]; have h0 := hpos_other hnew; have h1 := hsync.epoch_le P; have h2 := hsync.epoch_le P.other
        cases Q <;> cases P <;> simp [Party.other, hnew] at h0 h1 h2 ⊢ <;> omega
      · dsimp; rw [hacc_old hnew]; exact hsync.epoch_le Q,
    fun Q hlt_Q => by
      by_cases hnew : pos.epoch = esL.g.epoch P + 1
      · dsimp only at hlt_Q ⊢; rw [hacc_ep] at hlt_Q ⊢; have h0 := hpos_other hnew; have := hsync.epoch_le P.other
        cases Q <;> cases P <;> simp [Party.other, hnew] at h0 this hlt_Q <;> omega
      · dsimp only at hlt_Q ⊢; rw [hacc_old hnew] at hlt_Q ⊢; exact hsync.epoch_sends Q hlt_Q,
    fun Q hQ_max hQ_lt => by
      dsimp only at hQ_max hQ_lt ⊢; rw [hmax_eq, hacc_ep] at hQ_max; rw [hacc_ep] at hQ_lt; rw [hσ1]; dsimp only [SM.GameState.accept]
      by_cases hQ : Q = P
      · subst Q; simp only [update_self] at hQ_max hQ_lt ⊢
        by_cases hnew : pos.epoch = esL.g.epoch P + 1
        · exact hroot_new hnew (by omega)
        · rw [Nat.max_eq_left (by omega)] at hQ_max hQ_lt; rw [hroot_le (by omega)]; exact hsync.root_max P hQ_max hQ_lt
      · simp only [update_of_ne hQ] at hQ_max hQ_lt ⊢; exact hsync.root_max Q hQ_max hQ_lt,
    fun hpos Q hQ_pred hnot_th => by
      dsimp only at hQ_pred ⊢; rw [hacc_ep] at hQ_pred; rw [hσ1]; dsimp only [SM.GameState.accept]
      by_cases hQ : Q = P
      · subst Q; simp only [update_self] at hQ_pred ⊢
        by_cases hnew : pos.epoch = esL.g.epoch P + 1
        · exact hroot_new hnew (by omega)
        · rw [Nat.max_eq_left (by omega)] at hQ_pred; rw [hroot_le (by omega)]; exact hsync.root_pred hpos P hQ_pred hnot_th
      · simp only [update_of_ne hQ] at hQ_pred ⊢; exact hsync.root_pred hpos Q hQ_pred hnot_th,
    fun Tc σc k idx? hc_max hmax_lt => by
      dsimp only at hc_max hmax_lt ⊢; rw [hmax_eq, hc1] at hc_max; rw [hmax_eq] at hmax_lt; rw [hσ1]
      exact hsync.cache_max Tc σc k idx? hc_max hmax_lt⟩

theorem leComp_transmitE_PRNG_local (_hauth : mo.auth = true) (arg : Party × M × Option CCoins)
    {esP : ESP} {sp : PG} {esL : ESL}
    (hsync : SPL esP sp esL) :
    LeComp (SRel)
      ((SimP ((transmitE HkP (2 + Δcka) qep mo.policy arg).run esP)).run sp)
      (SimL
        ((transmitE HkL (2 + Δcka) qep mo.policy arg).run esL)) := by
  rcases arg with ⟨P, m, rc⟩
  unfold transmitE; srun; rw [hsync.abort_eq, eraseSt_win hsync.g_eq]
  by_cases habw : (esL.abort || esL.g.win) = true
  · srun [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    rcases epMgmt_sync hsync.g_eq (2 + Δcka) qep P rc.isSome with ⟨h1, h2⟩ |
      ⟨s₁P, s₁L, h1, h2, hs₁_er, hs₁P_st, hs₁L_st, hs₁_trans, hs₁_ep_fn, hs₁_comp_imp⟩
    · srun [h1, h2]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    · simp only [h1, h2]; rw [eraseSt_leakDoom hsync.g_eq hs₁_er mo.policy]
      by_cases hdoom : mo.policy.leakDoom esL.g s₁L = true
      · srun [hdoom, abortE]; exact LeComp.pure (Or.inl rfl)
      · srun [hdoom, hs₁P_st, hs₁L_st, run_liftH]
        have hheq := epoch_eq_other_of_sendsIn_succ hsync.epoch_le hsync.epoch_sends (P := P)
        have hσ_le : P.sendsIn (esL.g.epoch P + 1) = true → esL.g.epoch P + 1 ≤ mo.tStar →
            sp.σ = (esL.g.st P).root := fun hsends hle =>
          (hsync.root_max P (max_epoch_eq_of_eq (hheq hsends)).symm (by omega)).symm
        refine (leComp_vSend_PRNG_local cka prng fs mo (hsync.vp_rel P) hsync.cache_rel
          hsync.sp_b hsync.table_eq hsync.corr_tH hσ_le).bind ?_
        rintro ⟨⟨res_vsP, hP1⟩, sp1⟩ ⟨res_vsL, hL1⟩
          (hnone | ⟨vpP', vpL', c, hP_eq, hL_eq, hc_ep, hvp', hc_rel, hb1, htab1, hcorr1, hsends_props, hns_props⟩)
        · dsimp only at hnone; subst hnone; srun [abortE]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · dsimp only at hP_eq hL_eq; subst hP_eq hL_eq; srun
          have hs₁_ep : s₁L.epoch P = if P.sendsIn (esL.g.epoch P + 1) then esL.g.epoch P + 1 else esL.g.epoch P := by
            rw [hs₁_ep_fn]; split <;> simp
          have hs₁_ep_other : ∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q := fun Q hQ => by
            rw [hs₁_ep_fn]; split <;> simp [update_of_ne hQ]
          refine LeComp.pure (Or.inr ⟨rfl, ⟨hsync.abort_eq,
            by rw [eraseSt_epoch hs₁_er, eraseSt_idx hs₁_er]; exact eraseSt_record hs₁_er (2 + Δcka) P vpP' vpL' _ false,
            fun Q => by
              dsimp only [SM.GameState.record]; by_cases hQ : Q = P
              · subst Q; simp only [update_self, hs₁_ep]; exact hvp'
              · simp only [update_of_ne hQ, hs₁_ep_other Q hQ, hs₁P_st, hs₁L_st]; exact hsync.vp_rel Q,
            hc_rel, hb1, htab1, hcorr1,
            comp_inv_record s₁L (2 + Δcka) P vpL' _ false rfl (hs₁_comp_imp hsync.comp_inv),
            fun r hr => by
              dsimp only [SM.GameState.record] at hr ⊢
              rcases List.mem_cons.mp hr with rfl | hr'
              · exact ⟨le_rfl, by dsimp; rw [hc_ep, hs₁_ep]⟩
              · obtain ⟨h1, h2⟩ := hsync.trans_epoch r (hs₁_trans ▸ hr')
                refine ⟨?_, h2⟩; by_cases hQ : r.pos.sender = P
                · rw [hQ, hs₁_ep]; rw [hQ] at h1; split <;> omega
                · rw [hs₁_ep_other _ hQ]; exact h1, ?_, ?_, ?_, ?_, ?_⟩⟩)
          all_goals
            by_cases hsends : P.sendsIn (esL.g.epoch P + 1) = true
            · have heq_other := hheq hsends
              simp only [SM.GameState.record, hs₁_ep_fn, hsends, ↓reduceIte]
              first
              | (intro Q; cases Q <;> cases P <;> simp [Party.other] at heq_other ⊢ <;> omega)
              | (intro Q hlt_Q; by_cases hQ : Q = P
                 · subst Q; simpa using hsends
                 · cases Q <;> cases P <;> simp [Party.other] at hQ heq_other hlt_Q <;> omega)
              | (intro Q hQ_max hQ_lt; rw [max_epoch_update_succ heq_other] at hQ_max
                 by_cases hQ : Q = P
                 · subst Q; simp only [update_self] at hQ_lt ⊢; exact ((hsends_props hsends).2.1 hQ_lt).1.symm
                 · rw [update_of_ne hQ] at hQ_max; cases Q <;> cases P <;> simp [Party.other] at hQ heq_other hQ_max <;> omega)
              | (intro hpos Q hQ_pred hnot_th; by_cases hQ : Q = P
                 · subst Q; rw [update_self] at hQ_pred ⊢; exact ((hsends_props hsends).2.1 (by omega)).1.symm
                 · rw [update_of_ne hQ] at hQ_pred ⊢; rw [hs₁L_st]
                   have : esL.g.epoch P = mo.tStar - 1 := by cases Q <;> cases P <;> simp [Party.other] at hQ heq_other hQ_pred <;> omega
                   rw [(hsends_props hsends).2.2 (by omega) hnot_th]; exact hsync.root_pred hpos Q hQ_pred hnot_th)
              | (intro Tc σc k idx? hc_max hmax_lt; rw [max_epoch_update_succ heq_other] at hc_max hmax_lt
                 exact ((hsends_props hsends).2.1 hmax_lt).2 Tc σc k idx? hc_max)
            · have hns := Bool.eq_false_iff.mpr hsends
              obtain ⟨_, hsp_eq, hhL_eq, hroot_eq⟩ := hns_props hns; dsimp only at hsp_eq hhL_eq
              simp only [SM.GameState.record, hs₁_ep_fn, hns, Bool.false_eq_true, ↓reduceIte]
              first
              | exact hsync.epoch_le
              | exact hsync.epoch_sends
              | (intro Q hQ_max hQ_lt; rw [hsp_eq]; by_cases hQ : Q = P
                 · subst Q; simp only [update_self, hroot_eq]; exact hsync.root_max P hQ_max hQ_lt
                 · simp only [update_of_ne hQ, hs₁L_st]; exact hsync.root_max Q hQ_max hQ_lt)
              | (intro hpos Q hQ_pred hnot_th; rw [hsp_eq]; by_cases hQ : Q = P
                 · subst Q; simp only [update_self, hroot_eq]; exact hsync.root_pred hpos P hQ_pred hnot_th
                 · simp only [update_of_ne hQ, hs₁L_st]; exact hsync.root_pred hpos Q hQ_pred hnot_th)
              | (intro Tc σc k idx? hc_max hmax_lt; rw [hhL_eq] at hc_max; rw [hsp_eq]; exact hsync.cache_max Tc σc k idx? hc_max hmax_lt)

theorem leComp_challE_PRNG_local (hauth : mo.auth = true) (arg : Party × M × M × Option CCoins)
    {esP : ESP} {sp : PG} {esL : ESL}
    (hsync : SPL esP sp esL) :
    LeComp (SRel)
      ((SimP ((challE HkP (2 + Δcka) qep mo.cfg mo.policy arg).run esP)).run sp)
      (SimL
        ((challE HkL (2 + Δcka) qep mo.cfg mo.policy arg).run esL)) := by
  rcases arg with ⟨P, m₀, m₁, rc⟩
  have hcfg : ∀ e, (mo.cfg : SM.Config M).challAllowedIn e = false := fun _ => by simp [Mode.cfg, hauth, SM.Config.auth]
  unfold challE; srun; rw [hsync.abort_eq, eraseSt_win hsync.g_eq]
  by_cases habw : (esL.abort || esL.g.win) = true
  · srun [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    rcases epMgmt_sync hsync.g_eq (2 + Δcka) qep P rc.isSome with ⟨h1, h2⟩ | ⟨_, _, h1, h2, _⟩ <;>
    · srun [h1, h2, hcfg, Bool.not_false, Bool.or_true]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)

@[simp] theorem run_commitE_PRNG (s : CtxP) (P : Party) (old new : VPP) (pos : SM.Pos)
    (es : ESP) :
    (commitE HkP s P old new pos).run es =
      pure (some (s.accept P new pos), es) := by
  unfold commitE; simp [hooksPRNG, SM.GameState.accept]

@[simp] theorem run_commitE_local (s : CtxL) (P : Party) (old new : VPL) (pos : SM.Pos)
    (es : ESL) :
    (commitE HkL s P old new pos).run es =
      pure (some (s.accept P new pos), es) := by
  unfold commitE; simp [hooksLocal, SM.GameState.accept]

private theorem SyncPL.bind_vRecv {α : Type} {esP : ESP} {sp : PG} {esL : ESL}
    (hsync : SPL esP sp esL) (P : Party) (c : Header T × E) (rec : Option (SM.Record M (Header T × E)))
    {kP : (Option (Option (VPP × ℕ × ℕ × M)) × PS) × PG → ProbComp ((α × ESP) × PG)}
    {kL : Option (Option (VPL × ℕ × ℕ × M)) × LS → ProbComp (α × ESL)}
    (hnone : ∀ hP1 sp1 rL, LeComp SRel (kP ((none, hP1), sp1)) (kL rL))
    (hrej : ∀ sp1 hL1, SPL esP sp1 { esL with h := hL1 } →
      LeComp SRel (kP ((some none, esP.h), sp1)) (kL (some none, hL1)))
    (hacc : ∀ sp1 hL1 vpP' vpL' i' m',
      SPL esP sp1 { esL with h := hL1 } →
      (∀ {pos : SM.Pos}, pos.epoch = c.1.1 →
        (pos.epoch = esL.g.epoch P + 1 → pos.epoch ≤ esL.g.epoch P.other) →
        SPL { esP with g := esP.g.accept P vpP' pos } sp1 { esL with g := esL.g.accept P vpL' pos, h := hL1 }) →
      LeComp SRel (kP ((some (some (vpP', c.1.1, i', m')), esP.h), sp1))
        (kL (some (some (vpL', c.1.1, i', m')), hL1))) :
    LeComp SRel
      (((SimP ((vRecv HkP esP.g P (esP.g.st P) c rec).run esP.h)).run sp) >>= kP)
      ((SimL ((vRecv HkL esL.g P (esL.g.st P) c rec).run esL.h)) >>= kL) := by
  refine (leComp_vRecv_PRNG_local cka prng fs mo (hsync.vp_rel P) hsync.cache_rel
    hsync.sp_b hsync.table_eq hsync.corr_tH
    (fun _ he1 hnot_th => (hsync.root_pred (by omega) P (by omega) hnot_th).symm)).bind ?_
  rintro ⟨⟨res_vrP, hP1⟩, sp1⟩ ⟨res_vrL, hL1⟩
    (hn | ⟨hPn, hLn, hhP1, hc1, hb1, htab1, hcorr1, hσ1⟩ |
      ⟨vpP', vpL', i', m', hPs, hLs, htle, _, hvp', hhP1, hc1, hb1, htab1, hcorr1, hσ1, hroot_le, hcache_e1⟩)
  · dsimp only at hn; subst hn; exact hnone hP1 sp1 (res_vrL, hL1)
  · dsimp only at hPn hLn hhP1 hc1 hb1 htab1 hcorr1 hσ1; subst hPn hLn hhP1
    exact hrej sp1 hL1 (hsync.with_h_sp hc1 hb1 htab1 hcorr1 hσ1)
  · dsimp only at hPs hLs hhP1 hc1 hb1 htab1 hcorr1 hσ1; subst hPs hLs hhP1
    exact hacc sp1 hL1 vpP' vpL' i' m' (hsync.with_h_sp hc1 hb1 htab1 hcorr1 hσ1)
      fun {pos} hep hother => hsync.accept (hep ▸ htle) hother (hep ▸ hvp') (hep ▸ hroot_le)
        (hep ▸ hcache_e1) hc1 hb1 htab1 hcorr1 hσ1

theorem leComp_deliverE_PRNG_local (arg : Party × (Header T × E)) {esP : ESP} {sp : PG}
    {esL : ESL} (hsync : SPL esP sp esL) :
    LeComp SRel
      ((SimP ((deliverE HkP fs.maxSkip mo.cfg arg).run esP)).run sp)
      (SimL ((deliverE HkL fs.maxSkip mo.cfg arg).run esL)) := by
  rcases arg with ⟨P, c⟩
  unfold deliverE; srun; rw [hsync.abort_eq, eraseSt_win hsync.g_eq, eraseSt_inTransit hsync.g_eq]
  by_cases habw : (esL.abort || esL.g.win) = true
  · srun [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    cases htr : esL.g.inTransit P.other c with
    | none => srun; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    | some r =>
      have hr_mem : r ∈ esL.g.trans ∧ r.pos.sender = P.other ∧ r.ct = c := by
        unfold SM.GameState.inTransit at htr
        have hfind := List.find?_some htr; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfind
        exact ⟨List.mem_of_find?_eq_some htr, hfind.1, hfind.2⟩
      have hmust_eq : esP.g.mustBeCorrect fs.maxSkip P r = esL.g.mustBeCorrect fs.maxSkip P r := by
        simp [SM.GameState.mustBeCorrect, eraseSt_comp hsync.g_eq, eraseSt_tL hsync.g_eq,
          eraseSt_epoch hsync.g_eq, eraseSt_maxAcc hsync.g_eq, eraseSt_trans hsync.g_eq]
      srun [hmust_eq, run_liftH]
      refine SyncPL.bind_vRecv cka prng fs Δcka mo hsync P c (some r)
        (fun _ _ _ => by srun [abortE]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl)
        (fun _ _ hs1 => by
          by_cases hmust : ((mo.cfg : SM.Config M).deliverWin && esL.g.mustBeCorrect fs.maxSkip P r) = true
          · srun [hmust]; exact LeComp.pure (Or.inr ⟨rfl, hs1.with_win true⟩)
          · srun [hmust]; exact LeComp.pure (Or.inr ⟨rfl, hs1⟩))
        (fun _ _ _ _ i' m' _ hmkAcc => by
          srun [run_commitE_PRNG, run_commitE_local]; rw [eraseSt_chall hsync.g_eq]
          have hr_ep := hsync.trans_epoch r hr_mem.1
          have hsync_acc := hmkAcc (by rw [← hr_ep.2, hr_mem.2.2]) (fun _ => hr_mem.2.1 ▸ hr_ep.1)
          refine LeComp.pure (Or.inr ⟨rfl, ?_⟩)
          by_cases hdw : ((mo.cfg : SM.Config M).deliverWin && esL.g.mustBeCorrect fs.maxSkip P r &&
              !decide ((c.1.1, i', m') = (r.pos.epoch, r.pos.idx, r.msg))) = true
          · simp only [hdw, ↓reduceIte]; exact hsync_acc.with_win true
          · simp only [hdw, Bool.false_eq_true, ↓reduceIte]; exact hsync_acc)

theorem leComp_injectE_PRNG_local (arg : Party × (Header T × E)) {esP : ESP} {sp : PG}
    {esL : ESL} (hsync : SPL esP sp esL) :
    LeComp SRel
      ((SimP ((injectE HkP (2 + Δcka) qep mo.cfg arg).run esP)).run sp)
      (SimL ((injectE HkL (2 + Δcka) qep mo.cfg arg).run esL)) := by
  rcases arg with ⟨P, c⟩
  unfold injectE; srun
  rw [hsync.abort_eq, eraseSt_win hsync.g_eq, eraseSt_inTransit hsync.g_eq, eraseSt_safeInj hsync.g_eq]
  by_cases hguard : (esL.abort || esL.g.win || (esL.g.inTransit P.other c).isSome || !esL.g.safeInj (2 + Δcka)) = true
  · srun [hguard]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · srun [hguard, run_liftH]
    have hsafe : esL.g.safeInj (2 + Δcka) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hguard; exact Bool.eq_true_of_not_eq_false hguard.2
    refine SyncPL.bind_vRecv cka prng fs Δcka mo hsync P c none
      (fun _ _ _ => by srun [abortE]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl)
      (fun _ _ hs1 => by srun; exact LeComp.pure (Or.inr ⟨rfl, hs1⟩))
      (fun _ _ _ _ i' _ hs1 hmkAcc => by
        srun
        by_cases hqep : qep + 1 < c.1.1
        · srun [hqep]; exact LeComp.pure (Or.inr ⟨rfl, hs1⟩)
        · simp only [hqep, ↓reduceIte]; rw [eraseSt_trivial hsync.g_eq]
          by_cases htriv : esL.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
          · have hne_e1 : c.1.1 ≠ esL.g.epoch P + 1 := fun heq => by
              rw [heq, trivial_false_of_safeInj esL.g (2 + Δcka) P i' hsafe hsync.comp_inv] at htriv; cases htriv
            srun [htriv, run_commitE_PRNG, run_commitE_local]
            exact LeComp.pure (Or.inr ⟨rfl, hmkAcc rfl (fun h => absurd h hne_e1)⟩)
          · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
            by_cases hfull : (mo.cfg : SM.Config M).injectFull c.1.1 = true
            · srun [hfull]; exact LeComp.pure (Or.inr ⟨rfl, hs1.with_win true⟩)
            · srun [hfull]; exact LeComp.pure (Or.inr ⟨rfl, hs1⟩))

theorem leComp_corrE_PRNG_local (P : Party) {esP : ESP} {sp : PG} {esL : ESL}
    (hsync : SPL esP sp esL) :
    LeComp (SRel)
      ((SimP ((corrE HkP mo.policy P).run esP)).run sp)
      (SimL
        ((corrE HkL mo.policy P).run esL)) := by
  unfold corrE; srun; rw [hsync.abort_eq, eraseSt_win hsync.g_eq, eraseSt_corrAllowed hsync.g_eq]
  by_cases hguard : (esL.abort || esL.g.win || !esL.g.corrAllowed P) = true
  · srun [hguard]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hac_er := eraseSt_afterCorr hsync.g_eq P
    rw [eraseSt_leakDoom hsync.g_eq hac_er mo.policy, eraseSt_corrDoom hsync.g_eq mo.policy P]
    by_cases hdoom : (mo.policy.leakDoom esL.g (esL.g.afterCorr P) || mo.policy.corrDoom esL.g P) = true
    · srun [hdoom, abortE]; exact LeComp.pure (Or.inl rfl)
    · srun [hdoom, run_liftH, hooksPRNG, hooksLocal]
      have hvp := hsync.vp_rel P
      rcases hrootP : (esP.g.st P).root with _ | σ
      · srun [abortE]; exact LeComp.pure (Or.inl rfl)
      · have hσ_eq := hvp.root_eq σ hrootP; subst hσ_eq; srun
        refine LeComp.pure (Or.inr ⟨?_, { hsync with
          g_eq := hac_er
          comp_inv := comp_inv_afterCorr esL.g (2 + Δcka) (by omega) P (fun r hr => (hsync.trans_epoch r hr).1) hsync.comp_inv }⟩)
        dsimp only [realParty]
        rw [hvp.id_P, hvp.id_L, hvp.γ_eq, hvp.Tcur_eq, hvp.tcur_P, hvp.tcur_L, hvp.vS_eq]
        congr 3; funext t'; exact hvp.vR_eq t'

theorem leComp_stepP_stepL (hauth : mo.auth = true) (q : (SMS).Domain) {esP : ESP} {sp : PG}
    {esL : ESL} (hsync : SPL esP sp esL) :
    LeComp (SRel) (StepP q esP sp) (StepL q esL) := by
  rcases q with n | ((((arg | arg) | arg) | arg) | P)
  · rw [stepP_coinsE, stepL_coinsE, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    exact LeComp.sample_bind _ fun _ _ => LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · exact leComp_transmitE_PRNG_local cka prng fs Δcka qep mo hauth arg hsync
  · exact leComp_challE_PRNG_local (cka := cka) (prng := prng) (fs := fs) Δcka qep mo hauth arg hsync
  · exact leComp_deliverE_PRNG_local (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (mo := mo) arg hsync
  · exact leComp_injectE_PRNG_local cka prng fs Δcka qep mo arg hsync
  · exact leComp_corrE_PRNG_local (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (mo := mo) P hsync

theorem runP_le_runLoc (hauth : mo.auth = true) (oa : SMC Bool) {esP : ESP} {sp : PG} {esL : ESL}
    (hsync : SPL esP sp esL) :
    𝒟[RunP oa esP sp] {true} ≤ 𝒟[RunLoc oa esL] {true} := by
  induction oa using OracleComp.inductionOn generalizing esP sp esL with
  | pure b' =>
    rw [runP_pure, runLoc_pure]
    have hout : authOut (2 + Δcka) mo.policy esP = authOut (2 + Δcka) mo.policy esL := by
      unfold authOut; rw [hsync.abort_eq, eraseSt_win hsync.g_eq,
        eraseSt_authOK hsync.g_eq (2 + Δcka) mo.policy.tL mo.policy.tStar]
    rw [hout]
  | query_bind q k ih =>
    rw [runP_query_bind, runLoc_query_bind]
    refine leComp_stepP_stepL cka prng fs Δcka qep mo hauth q hsync _ _ ?_
    rintro ⟨⟨uP, esP'⟩, sp'⟩ ⟨uL, esL'⟩ (hab | ⟨rfl, hsync'⟩)
    · exact runP_abort_le cka prng fs Δcka qep mo (k uP) hab _
    · exact ih uP hsync'

theorem branch_redPRNGAuth_le_localAuth (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuth cka prng fs lam Δcka qep tL t A)] {true} ≤
      𝒟[localAuth cka prng fs lam Δcka qep tL t A] {true} := by
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PG ProbComp) + prng.oracleImpl = pImpl prng := rfl
  unfold PRFPRNG.branch redPRNGAuth runPRNG engRun localAuth initPRNG initLocal
  srun [hpImpl, StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_apply,
    simulateQ_pImpl_sampleT, simulateQ_lImpl_sampleT, simulateQ_pImpl_run_lift_sampleT, simulateQ_lImpl_run_lift_sampleT]
  refine evalDist_bind_mono ($ᵗ KR) _ _ fun kr _ => evalDist_bind_mono ($ᵗ KC) _ _ fun kc _ => ?_
  refine leComp_rootPRNG_rootL prng ⟨true, tL, t⟩ (t := 0) (Ik := lam) (σv := none) (σ := prng.init kr)
    (hP := ({} : PS)) (sp := { σ := prng.init kr, b := true }) (hL := ({} : LS))
    rfl rfl (fun h1 _ => Or.inr (by cases tL <;> simp [Mode.tH, healEpoch] at h1 ⊢)) (by omega) (fun _ => rfl) _ _ ?_
  rintro ⟨⟨res0, hP0⟩, sp0⟩ ⟨⟨σL, kL, sid0⟩, hL0⟩ (hnone | ⟨σP, hres_eq, hhP0, hb0, htab0, hcorr0', hc0, _, hσ_rel, hlt0, _⟩)
  · dsimp only at hnone; subst hnone; simp
  · dsimp only at hres_eq hhP0; subst hres_eq hhP0
    obtain ⟨idx?, hL1, hreg_eq, htab1, hc1⟩ := regSessOf_det (T := T) (Sig := Sig) (K := K) sid0 hL0
    srun [hreg_eq, Function.comp_apply]
    refine runP_le_runLoc cka prng fs Δcka qep ⟨true, tL, t⟩ rfl A
      ⟨rfl, rfl, fun P => ?_, fun t' => by rw [hc1, hc0]; exact Or.inl ⟨rfl, rfl⟩,
       hb0, htab0.trans htab1.symm, hcorr0', (fun _ h => nomatch h), (fun _ h => nomatch h),
       (fun _ => by simp), (fun _ h => by simp at h), (fun P _ hlt => by cases P <;> exact (hlt0 hlt).symm),
       (fun hpos P _ _ => by cases P <;> exact (hlt0 hpos).symm),
       (fun _ _ _ _ hc_eq _ => by rw [hc1, hc0] at hc_eq; cases hc_eq)⟩
    cases P
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun t' => by dsimp only [mkParties]; split <;> rfl, hσ_rel⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, hσ_rel⟩

end LocalGame

end CryptoGames.SM.Construction.AuthL11
