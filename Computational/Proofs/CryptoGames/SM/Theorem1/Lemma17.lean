/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem1.Lemma17Aux -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure
import VCVio.EvalDist.Monad.Bool

/-!
# Proof of Lemma 17

**Checked by Lean.** Shared `H1`/`H2` authenticity coupling machinery for ACD19 Appendix A, Lemma 17
(parameterized over arbitrary finset-indexed authenticity oracles, serving both `CloseBySum` and
`BucketAuthBridge`).
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Thm1L17

open CryptoGames.SM.Thm1

set_option linter.unusedSectionVars false

variable {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]

local notation "Comp" => AdversaryComp St Msg Coins C

/-! ### Generic frozen-state and `CloseByFinset` combinators -/

section Generic

variable (Δ qep : ℕ) [SampleableType Coins]

@[simp] theorem StateT_run_lift {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (x : m α) (s : σ) : (StateT.lift x).run s = (x >>= fun a => pure (a, s)) := by
  simp

theorem mem_support_liftM_run {σ α : Type} {p : ProbComp α} {s s' : σ} {a : α}
    (h : (a, s') ∈ support ((liftM p : StateT σ ProbComp α).run s)) : s' = s := by
  rw [StateT.run_monadLift, MonadAttach.mem_support_bind] at h
  rcases h with ⟨_, _, h2⟩
  simp only [support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h2
  exact h2.2

theorem eq_of_mem_support_simulateQ_of_frozen {σ β : Type}
    (impl : QueryImpl (unifSpec + spec St Msg Coins C) (StateT σ ProbComp))
    {s : σ} (hfrozen : ∀ t (z : (unifSpec + spec St Msg Coins C).Range t × σ),
      z ∈ support ((impl t).run s) → z.2 = s)
    (c : Comp β) {z : β × σ} (hz : z ∈ support ((simulateQ impl c).run s)) :
    z.2 = s := by
  induction c using OracleComp.inductionOn generalizing z with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | query_bind t r ih =>
    rw [simulateQ_query_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨⟨u, s₁⟩, h₁, h₂⟩
    have hs₁ : s₁ = s := hfrozen t _ h₁
    subst hs₁
    exact ih u h₂

theorem evalDist_simulateQ_eq_one_of_frozen {σ β : Type}
    (impl : QueryImpl (unifSpec + spec St Msg Coins C) (StateT σ ProbComp))
    (c : Comp β) (f : β × σ → ProbComp Bool) {s : σ}
    (hfrozen : ∀ t (z : (unifSpec + spec St Msg Coins C).Range t × σ),
      z ∈ support ((impl t).run s) → z.2 = s)
    (hf : ∀ z : β × σ, z.2 = s → f z = pure true) :
    𝒟[(simulateQ impl c).run s >>= f] {true} = 1 := by
  have hcongr : 𝒟[(simulateQ impl c).run s >>= f] =
      𝒟[(simulateQ impl c).run s >>= fun _ => (pure true : ProbComp Bool)] :=
    evalDist_bind_congr_of_support _ _ _ fun z hz => by
      rw [hf z (eq_of_mem_support_simulateQ_of_frozen impl hfrozen c hz)]
  rw [hcongr, OracleComp.evalDist_bind_const]
  simp

theorem simulateQ_liftM_run {σ α : Type}
    (oracle : QueryImpl (spec St Msg Coins C) (StateT σ ProbComp))
    (p : ProbComp α) (s : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + oracle)
      (liftM p : Comp α)).run s = p >>= fun a => pure (a, s) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + oracle
    change (simulateQ impl
      ((liftM (OracleSpec.query (spec := unifSpec + spec St Msg Coins C) (.inl t)) : Comp _) >>=
        fun u => (liftM (k u) : Comp α))).run s = _
    rw [simulateQ_query_bind, StateT.run_bind]
    change ((liftM (OracleSpec.query (spec := unifSpec) t) : StateT σ ProbComp _).run s >>=
      fun z => (simulateQ impl (liftM (k z.1))).run z.2) = _
    simp only [StateT.run_monadLift, bind_assoc, pure_bind]
    exact bind_congr fun u => ih u

@[expose] def CloseByFinset {ι : Type} (S : Finset ι) (c1 c2 : ProbComp Bool)
    (cAuth : ι → ProbComp Bool) : Prop :=
  ∀ ev : Set Bool,
    𝒟[c1] ev ≤ 𝒟[c2] ev + ∑ i ∈ S, 𝒟[cAuth i] {true} ∧
    𝒟[c2] ev ≤ 𝒟[c1] ev + ∑ i ∈ S, 𝒟[cAuth i] {true}

theorem closeByFinset_of_eq {ι : Type} {S : Finset ι} {c1 c2 : ProbComp Bool}
    {cAuth : ι → ProbComp Bool} (h : c1 = c2) :
    CloseByFinset S c1 c2 cAuth := fun _ => by rw [h]; exact ⟨le_self_add, le_self_add⟩

theorem closeByFinset_of_evalDist_eq_one {ι : Type} {S : Finset ι} {c1 c2 : ProbComp Bool}
    {cAuth : ι → ProbComp Bool} {i₀ : ι} (hi₀ : i₀ ∈ S) (hone : 𝒟[cAuth i₀] {true} = 1) :
    CloseByFinset S c1 c2 cAuth := fun _ => by
  have h1 : (1 : ℝ≥0∞) ≤ ∑ i ∈ S, 𝒟[cAuth i] {true} :=
    hone.symm.le.trans (Finset.single_le_sum (f := fun i => 𝒟[cAuth i] {true})
      (fun _ _ => zero_le) hi₀)
  exact ⟨(prob_le_one.trans h1).trans le_add_self, (prob_le_one.trans h1).trans le_add_self⟩

theorem closeByFinset_bind {ι α : Type} {S : Finset ι} (oa : ProbComp α)
    {f1 f2 : α → ProbComp Bool} {fAuth : ι → α → ProbComp Bool}
    (h : ∀ a, CloseByFinset S (f1 a) (f2 a) (fun i => fAuth i a)) :
    CloseByFinset S (oa >>= f1) (oa >>= f2) (fun i => oa >>= fAuth i) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a
  | query_bind t k ih =>
    intro ev
    have h1 : ∀ (g : unifSpec.Range t → ProbComp Bool) (s : Set Bool),
        𝒟[(liftM (OracleSpec.query t) : ProbComp _) >>= g] s =
          ∫⁻ u, 𝒟[g u] s ∂𝒟[(liftM (OracleSpec.query t) : ProbComp _)] := fun g s => by
      rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]
    simp only [bind_assoc]
    rw [h1 (fun u => k u >>= f1) ev, h1 (fun u => k u >>= f2) ev]
    have hsum : (∑ i ∈ S,
        𝒟[(liftM (OracleSpec.query t) : ProbComp _) >>= fun x => k x >>= fAuth i] {true}) =
        ∫⁻ u, (∑ i ∈ S, 𝒟[k u >>= fAuth i] {true})
          ∂𝒟[(liftM (OracleSpec.query t) : ProbComp _)] := by
      rw [lintegral_finsetSum' _ (fun _ _ => Measurable.of_discrete.aemeasurable)]
      exact Finset.sum_congr rfl fun i _ => h1 (fun u => k u >>= fAuth i) {true}
    rw [hsum, ← lintegral_add_left Measurable.of_discrete,
        ← lintegral_add_left Measurable.of_discrete]
    exact ⟨lintegral_mono fun u => (ih u ev).1, lintegral_mono fun u => (ih u ev).2⟩

theorem boolBias_le_of_closeByFinset {ι : Type} {S : Finset ι} {c1 c2 : ProbComp Bool}
    {cAuth : ι → ProbComp Bool} (h : CloseByFinset S c1 c2 cAuth) :
    𝒟[c1].boolBias ≤ 𝒟[c2].boolBias + 2 * ∑ i ∈ S, 𝒟[cAuth i] {true} := by
  have hdiff : ENNReal.absDiff (𝒟[c1] {true}) (𝒟[c2] {true}) ≤ ∑ i ∈ S, 𝒟[cAuth i] {true} :=
    ENNReal.absDiff_le_iff.mpr (h {true})
  have htri : ENNReal.absDiff (𝒟[c1] {true}) (1 / 2) ≤
      ENNReal.absDiff (𝒟[c2] {true}) (1 / 2) + ∑ i ∈ S, 𝒟[cAuth i] {true} := by
    calc ENNReal.absDiff (𝒟[c1] {true}) (1 / 2)
        ≤ ENNReal.absDiff (𝒟[c1] {true}) (𝒟[c2] {true}) +
          ENNReal.absDiff (𝒟[c2] {true}) (1 / 2) := ENNReal.absDiff_triangle _ _ _
      _ ≤ (∑ i ∈ S, 𝒟[cAuth i] {true}) + ENNReal.absDiff (𝒟[c2] {true}) (1 / 2) := by gcongr
      _ = _ := add_comm _ _
  rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure,
      Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure, ← mul_add]
  gcongr

@[expose] def samCoins (r_opt : Option Coins) : ProbComp Coins :=
  match r_opt with
  | none => $ᵗ Coins
  | some c => pure c

theorem samIfNec_eq (r_opt : Option Coins) :
    samIfNec r_opt = samCoins r_opt >>= fun coins => pure (coins, r_opt.isSome) := by
  cases r_opt <;> simp [samIfNec, samCoins]

theorem closeByFinset_of_samCoins_const {ι : Type} {S : Finset ι} (r_opt : Option Coins)
    {c1 c2 : ProbComp Bool} {cAuth : ι → ProbComp Bool} (h : CloseByFinset S c1 c2 cAuth) :
    CloseByFinset S (samCoins r_opt >>= fun _ => c1) (samCoins r_opt >>= fun _ => c2) cAuth :=
  fun ev => by rw [OracleComp.evalDist_bind_const, OracleComp.evalDist_bind_const]; exact h ev

end Generic

/-! ### Oracle step unfolding and `CloseBySum` -/

section Coupling

variable (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) [SampleableType Coins]

abbrev fullImpl (cfg : Config Msg) :
    QueryImpl (unifSpec + spec St Msg Coins C) (StateT (GameState St Msg C) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg C) ProbComp) + oracleImpl sm Δ qep cfg

theorem eq_of_mem_support_fullImpl_of_win_true (cfg : Config Msg)
    (t : (unifSpec + spec St Msg Coins C).Domain)
    {sa : GameState St Msg C} (hwin : sa.win = true)
    {z : (unifSpec + spec St Msg Coins C).Range t × GameState St Msg C}
    (hz : z ∈ support ((fullImpl sm Δ qep cfg t).run sa)) :
    z.2 = sa := by
  rcases t with n | ((((q | q) | q) | q) | q)
  · exact mem_support_liftM_run hz
  · change z ∈ support ((transmitImpl sm Δ qep q).run sa) at hz
    unfold transmitImpl at hz; simp [hwin] at hz; rw [hz]
  · change z ∈ support ((challImpl sm Δ qep cfg q).run sa) at hz
    unfold challImpl at hz; simp [hwin] at hz; rw [hz]
  · change z ∈ support ((deliverImpl sm cfg q).run sa) at hz
    unfold deliverImpl at hz; simp [hwin] at hz; rw [hz]
  · change z ∈ support ((injectImpl sm Δ qep cfg q).run sa) at hz
    unfold injectImpl at hz; simp [hwin] at hz; rw [hz]
  · change z ∈ support ((corrImpl q).run sa) at hz
    unfold corrImpl at hz; simp [hwin] at hz; rw [hz]

@[expose] def CloseBySum (c1 c2 : ProbComp Bool) (cAuth : ℕ → Option ℕ → ProbComp Bool) : Prop :=
  ∀ ev : Set Bool,
    𝒟[c1] ev ≤ 𝒟[c2] ev +
      ∑ t ∈ Finset.range (qep + 2), ∑ tL ∈ admissibleLastLeakGuesses Δ t, 𝒟[cAuth t tL] {true} ∧
    𝒟[c2] ev ≤ 𝒟[c1] ev +
      ∑ t ∈ Finset.range (qep + 2), ∑ tL ∈ admissibleLastLeakGuesses Δ t, 𝒟[cAuth t tL] {true}

private abbrev authIndex (Δ qep : ℕ) : Finset (Σ _ : ℕ, Option ℕ) :=
  (Finset.range (qep + 2)).sigma (admissibleLastLeakGuesses Δ)

private theorem closeBySum_iff_finset {c1 c2 : ProbComp Bool}
    {cAuth : ℕ → Option ℕ → ProbComp Bool} :
    CloseBySum Δ qep c1 c2 cAuth ↔
      CloseByFinset (authIndex Δ qep) c1 c2 (fun p => cAuth p.1 p.2) := by
  simp only [CloseBySum, CloseByFinset, authIndex, Finset.sum_sigma]

theorem closeBySum_bind {α : Type} (oa : ProbComp α)
    {f1 f2 : α → ProbComp Bool} {fAuth : ℕ → Option ℕ → α → ProbComp Bool}
    (h : ∀ a, CloseBySum Δ qep (f1 a) (f2 a) (fun t tL => fAuth t tL a)) :
    CloseBySum Δ qep (oa >>= f1) (oa >>= f2) (fun t tL => oa >>= fAuth t tL) :=
  (closeBySum_iff_finset Δ qep).mpr
    (closeByFinset_bind oa fun a => (closeBySum_iff_finset Δ qep).mp (h a))

@[simp] theorem toAuth_st (s : GameState St Msg C) : (toAuth s).st = s.st := rfl
@[simp] private theorem toAuth_epoch (s : GameState St Msg C) : (toAuth s).epoch = s.epoch := rfl
@[simp] private theorem toAuth_idx (s : GameState St Msg C) : (toAuth s).idx = s.idx := rfl
@[simp] private theorem toAuth_chall (s : GameState St Msg C) : (toAuth s).chall = [] := rfl
@[simp] private theorem toMirror_epoch (s : GameState St Msg C) : (toMirror s).epoch = s.epoch := rfl
@[simp] private theorem toMirror_idx (s : GameState St Msg C) : (toMirror s).idx = s.idx := rfl
@[simp] theorem toMirror_b (s : GameState St Msg C) : (toMirror s).b = s.b := rfl
@[simp] private theorem toMirror_chall (s : GameState St Msg C) : (toMirror s).chall = s.chall := rfl

theorem epMgmt_win {s s₁ : GameState St Msg C} {P : Party} {fresh : Bool}
    (hep : s.epMgmt Δ qep P fresh = some s₁) : s₁.win = s.win := by
  unfold GameState.epMgmt at hep
  rcases h1 : P.sendsIn (s.epoch P + 1) <;> rcases h2 : decide (qep < s.epoch P) <;>
    rcases h3 : s.safeCh Δ P <;> rcases fresh <;> simp_all [GameState.leak] <;> rw [← hep.2]

theorem coins_step_h (cfg : Config Msg) (n : unifSpec.Domain) (s : GameState St Msg C) :
    (fullImpl sm Δ qep cfg (.inl n)).run s =
      (liftM (OracleSpec.query n) : ProbComp _) >>= fun u => pure (u, s) := by
  change (liftM (OracleSpec.query (spec := unifSpec) n) :
    StateT (GameState St Msg C) ProbComp _).run s = _
  rw [StateT.run_monadLift]

theorem transmit_step_h (cfg : Config Msg) (P : Party) (m_msg : Msg) (r_opt : Option Coins)
    (s : GameState St Msg C) (hwin : s.win = false) :
    (fullImpl sm Δ qep cfg (.inr (.inl (.inl (.inl (.inl ⟨P, m_msg, r_opt⟩)))))).run s =
      samCoins r_opt >>= fun coins =>
        match s.epMgmt Δ qep P r_opt.isSome with
        | none => pure (none, s)
        | some s₁ =>
          let out := sm.send (s₁.st P) m_msg coins
          pure (some out.2,
            s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m_msg, out.2⟩ false) := by
  change (transmitImpl sm Δ qep ⟨P, m_msg, r_opt⟩).run s = _
  unfold transmitImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hwin, Bool.false_eq_true, ↓reduceIte,
    StateT.run_monadLift, monadLift_self, samIfNec_eq, bind_assoc]
  refine congrArg (samCoins r_opt >>= ·) (funext fun coins => ?_)
  cases s.epMgmt Δ qep P r_opt.isSome <;> simp [StateT.run_set]

theorem chall_step_h (cfg : Config Msg) (hchallOK : cfg.challAllowedIn = fun _ => true)
    (hchallMsg : cfg.challMsg = fun _ => none)
    (P : Party) (m₀ m₁ : Msg) (r_opt : Option Coins)
    (s : GameState St Msg C) (hwin : s.win = false) :
    (fullImpl sm Δ qep cfg (.inr (.inl (.inl (.inl (.inr ⟨P, m₀, m₁, r_opt⟩)))))).run s =
      samCoins r_opt >>= fun coins =>
        match s.epMgmt Δ qep P r_opt.isSome with
        | none => pure (none, s)
        | some s₁ =>
          if !(s₁.safeCh Δ P) then pure (none, s)
          else
            let mb := if s.b then m₁ else m₀
            let out := sm.send (s₁.st P) mb coins
            pure (some out.2,
              s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, mb, out.2⟩ true) := by
  change (challImpl sm Δ qep cfg ⟨P, m₀, m₁, r_opt⟩).run s = _
  unfold challImpl
  rw [hchallOK, hchallMsg]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hwin, Bool.false_eq_true, ↓reduceIte,
    StateT.run_monadLift, monadLift_self, samIfNec_eq, bind_assoc, Bool.not_true, Bool.or_false,
    Option.getD_none]
  refine congrArg (samCoins r_opt >>= ·) (funext fun coins => ?_)
  cases s.epMgmt Δ qep P r_opt.isSome with
  | none => simp
  | some s₁ => by_cases hsafe : s₁.safeCh Δ P = true <;> simp [hsafe, StateT.run_set]

theorem deliver_step_h (cfg : Config Msg) (hdw : cfg.deliverWin = false)
    (P : Party) (c : C) (s : GameState St Msg C) (hwin : s.win = false) :
    (fullImpl sm Δ qep cfg (.inr (.inl (.inl (.inr ⟨P, c⟩))))).run s =
      match s.inTransit P.other c with
      | none => pure (none, s)
      | some r =>
        match sm.receive (s.st P) c with
        | none => pure (some .rejected, s)
        | some (st', t', i', m') =>
          pure (some (.accepted t' i' (if s.chall.contains r.pos then none else some m')),
                s.accept P st' r.pos) := by
  change (deliverImpl sm cfg ⟨P, c⟩).run s = _
  unfold deliverImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hwin, Bool.false_eq_true, ↓reduceIte,
    hdw, Bool.false_and]
  cases s.inTransit P.other c with
  | none => simp
  | some r =>
    cases sm.receive (s.st P) c with
    | none => simp
    | some res => rcases res with ⟨st', t', i', m'⟩; simp [StateT.run_set]

theorem inTransit_epoch_le_max {s : GameState St Msg C} {P : Party} {c : C} {r : Record Msg C}
    (hwf : WFState Δ s) (htr : s.inTransit P.other c = some r) :
    r.pos.epoch ≤ max (s.epoch P) (s.epoch P.other) := by
  unfold GameState.inTransit at htr
  have hpred := List.find?_some htr
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  have hle := hwf.trans_epoch_le r (List.mem_of_find?_eq_some htr)
  rw [hpred.1] at hle
  exact hle.trans (Nat.le_max_right _ _)

theorem corr_step_h (cfg : Config Msg) (P : Party) (s : GameState St Msg C)
    (hwin : s.win = false) :
    (fullImpl sm Δ qep cfg (.inr (.inr P))).run s =
      if !(s.corrAllowed P) then pure (none, s)
      else pure (some (s.st P), s.afterCorr P) := by
  change (corrImpl P).run s = _
  unfold corrImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hwin, Bool.false_or]
  split <;> simp [StateT.run_set]

theorem inject_step_h (cfg : Config Msg) (P : Party) (c : C)
    (s : GameState St Msg C) (hwin : s.win = false) :
    (fullImpl sm Δ qep cfg (.inr (.inl (.inr ⟨P, c⟩)))).run s =
      if (s.inTransit P.other c).isSome || !(s.safeInj Δ) then pure (none, s)
      else
        match sm.receive (s.st P) c with
        | none => pure (some .rejected, s)
        | some (st', t', i', m') =>
          if qep + 1 < t' then pure (some .rejected, s)
          else
            let pos : Pos := ⟨P.other, t', i'⟩
            if s.trivial Δ pos then
              pure (some (.accepted t' i' (some m')), s.accept P st' pos)
            else
              pure (some .rejected,
                if cfg.injectFull t' then { s with win := true } else s) := by
  change (injectImpl sm Δ qep cfg ⟨P, c⟩).run s = _
  unfold injectImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hwin, Bool.false_or]
  split
  · simp
  · cases sm.receive (s.st P) c with
    | none => simp
    | some res =>
      rcases res with ⟨st', t', i', m'⟩; dsimp only
      split
      · simp
      · split
        · simp [StateT.run_set]
        · split <;> simp [StateT.run_set]

/-! ### Generic lifted-oracle `challSim` coupling across `simulateQ` -/

private theorem simulateQ_sim_gen_query_bind {σ α : Type}
    (impl : QueryImpl (unifSpec + spec St Msg Coins C) (StateT σ ProbComp))
    (q : (unifSpec + spec St Msg Coins C).Domain)
    (r : (unifSpec + spec St Msg Coins C).Range q → Comp α) (m : Mirror Msg C) (st : σ) :
    (simulateQ impl ((simulateQ (simImpl Δ qep (fun _ => none) none)
        ((liftM (OracleSpec.query q) : Comp _) >>= r)).run m)).run st =
      (simulateQ impl ((simImpl Δ qep (fun _ => none) none q).run m)).run st >>=
        fun z => (simulateQ impl
          ((simulateQ (simImpl Δ qep (fun _ => none) none) (r z.1.1)).run z.1.2)).run z.2 := by
  rw [simulateQ_query_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self]

/-- Generic `H1`/`H2` coupling against any finset-indexed family `impl i` of lifted authenticity
oracles whose non-injection steps lift `fullImpl (cfg i)` via `emb`. -/
theorem closeByFinset_simulateQ {ι σ α : Type} (hΔ : 0 < Δ) (S : Finset ι)
    (emb : GameState St Msg C → σ) (cfg : ι → Config Msg)
    (impl : ι → QueryImpl (unifSpec + spec St Msg Coins C) (StateT σ ProbComp))
    (winSt : ι → GameState St Msg C → ℕ → σ)
    (hdw : ∀ i, (cfg i).deliverWin = false)
    (h_unl : ∀ i (n : unifSpec.Domain) s,
      (impl i (.inl n)).run (emb s) =
        (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun u => pure (u, emb s))
    (h_tr : ∀ i q s,
      (impl i (.inr (.inl (.inl (.inl (.inl q)))))).run (emb s) =
        (fullImpl sm Δ qep (cfg i) (.inr (.inl (.inl (.inl (.inl q)))))).run s >>=
          fun z => pure (z.1, emb z.2))
    (h_del : ∀ i q s,
      (impl i (.inr (.inl (.inl (.inr q))))).run (emb s) =
        (fullImpl sm Δ qep (cfg i) (.inr (.inl (.inl (.inr q))))).run s >>=
          fun z => pure (z.1, emb z.2))
    (h_cor : ∀ i P s,
      (impl i (.inr (.inr P))).run (emb s) =
        (fullImpl sm Δ qep (cfg i) (.inr (.inr P))).run s >>= fun z => pure (z.1, emb z.2))
    (h_inj : ∀ i P c s, s.win = false →
      (impl i (.inr (.inl (.inr ⟨P, c⟩)))).run (emb s) =
        if (s.inTransit P.other c).isSome || !(s.safeInj Δ) then pure (none, emb s)
        else match sm.receive (s.st P) c with
          | none => pure (some .rejected, emb s)
          | some (st', t', i', m') =>
            if qep + 1 < t' then pure (some .rejected, emb s)
            else
              let pos : Pos := ⟨P.other, t', i'⟩
              if s.trivial Δ pos then
                pure (some (.accepted t' i' (some m')), emb (s.accept P st' pos))
              else pure (some .rejected, winSt i s t'))
    (oa : Comp α) (f1 f2 : α × GameState St Msg C → ProbComp Bool)
    (fAuth : ι → (α × Mirror Msg C) × σ → ProbComp Bool)
    (hf12 : ∀ a s, s.win = false → f1 (a, s) = f2 (a, s))
    (h_win : ∀ {s : GameState St Msg C} {t' : ℕ},
      t' ≤ qep + 1 → authLosingConditionsAvoided Δ (canon t' s) t' s = true →
      canon t' s ∈ admissibleLastLeakGuesses Δ t' →
      ∃ i₀ ∈ S,
        (∀ t z, z ∈ support ((impl i₀ t).run (winSt i₀ (toAuth s) t')) →
          z.2 = winSt i₀ (toAuth s) t') ∧
        ∀ z : (α × Mirror Msg C) × σ, z.2 = winSt i₀ (toAuth s) t' → fAuth i₀ z = pure true) :
    ∀ {s : GameState St Msg C}, WFState Δ s → s.win = false →
      CloseByFinset S
        ((simulateQ (fullImpl sm Δ qep Config.h1) oa).run s >>= f1)
        ((simulateQ (fullImpl sm Δ qep Config.h2) oa).run s >>= f2)
        (fun i => (simulateQ (impl i)
          ((simulateQ (simImpl Δ qep (fun _ => none) none) oa).run (toMirror s))).run
            (emb (toAuth s)) >>= fAuth i) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s _ hwin
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact closeByFinset_of_eq (hf12 a s hwin)
  | query_bind q r ih =>
    intro s hwf hwin
    rw [simulateQ_query_bind, StateT.run_bind, simulateQ_query_bind, StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, monadLift_self]
    simp_rw [simulateQ_sim_gen_query_bind Δ qep]
    rcases q with n | ((((⟨P, m_msg, r_opt⟩ | ⟨P, m₀, m₁, r_opt⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · have hco : ∀ i, (simulateQ (impl i)
          ((simImpl Δ qep (fun _ => none) none (.inl n)).run (toMirror s))).run (emb (toAuth s)) =
          (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>=
            fun u => pure ((u, toMirror s), emb (toAuth s)) := fun i => by
        change (simulateQ (impl i) ((simCoins n).run (toMirror s))).run (emb (toAuth s)) = _
        unfold simCoins
        simp only [StateT_run_lift, simulateQ_bind, simulateQ_HasQuery_query,
          StateT.run_bind, simulateQ_pure, StateT.run_pure, h_unl, bind_assoc, pure_bind]
      rw [coins_step_h, coins_step_h]
      simp_rw [hco, bind_assoc, pure_bind]
      exact closeByFinset_bind (liftM (OracleSpec.query n)) fun u => ih u hwf hwin
    · have htr : ∀ i, (simulateQ (impl i)
          ((simImpl Δ qep (fun _ => none) none
            (.inr (.inl (.inl (.inl (.inl ⟨P, m_msg, r_opt⟩)))))).run (toMirror s))).run
              (emb (toAuth s)) =
          samCoins r_opt >>= fun coins =>
            match s.epMgmt Δ qep P r_opt.isSome with
            | none => pure ((none, toMirror s), emb (toAuth s))
            | some s₁ =>
              let out := sm.send (s₁.st P) m_msg coins
              let s' := s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m_msg, out.2⟩ false
              pure ((some out.2, toMirror s'), emb (toAuth s')) := fun i => by
        change (simulateQ (impl i) ((simTransmit Δ qep ⟨P, m_msg, r_opt⟩).run (toMirror s))).run
          (emb (toAuth s)) = _
        unfold simTransmit transmitQuery
        simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT_run_lift, simulateQ_bind,
          simulateQ_HasQuery_query, h_tr,
          transmit_step_h sm Δ qep (cfg i) P m_msg r_opt (toAuth s) hwin, bind_assoc]
        refine congrArg (samCoins r_opt >>= ·) (funext fun coins => ?_)
        rw [toAuth_epMgmt, toMirror_epMgmt]
        cases s.epMgmt Δ qep P r_opt.isSome with
        | none => simp [Option.map]
        | some s₁ =>
          simp [Option.map, StateT.run_set]
          exact ⟨toMirror_record s₁ Δ P _ _ _, congrArg emb (toAuth_record s₁ Δ P _ _ _)⟩
      rw [transmit_step_h sm Δ qep Config.h1 P m_msg r_opt s hwin,
          transmit_step_h sm Δ qep Config.h2 P m_msg r_opt s hwin]
      simp_rw [htr, bind_assoc]
      refine closeByFinset_bind (samCoins r_opt) fun coins => ?_
      cases hep : s.epMgmt Δ qep P r_opt.isSome with
      | none => simp only [pure_bind]; exact ih none hwf hwin
      | some s₁ =>
        simp only [pure_bind]
        have ⟨hwf₁, hsends₁⟩ := epMgmt_wf hwf hep
        exact ih (some (sm.send (s₁.st P) m_msg coins).2)
          (record_wf hΔ hwf₁ rfl rfl rfl hsends₁ (by intro h; cases h))
          ((epMgmt_win Δ qep hep).trans hwin)
    · rw [chall_step_h sm Δ qep Config.h1 rfl rfl P m₀ m₁ r_opt s hwin,
          chall_step_h sm Δ qep Config.h2 rfl rfl P m₀ m₁ r_opt s hwin]
      cases hep : s.epMgmt Δ qep P r_opt.isSome with
      | none =>
        have hch : ∀ i, (simulateQ (impl i)
            ((simImpl Δ qep (fun _ => none) none
              (.inr (.inl (.inl (.inl (.inr ⟨P, m₀, m₁, r_opt⟩)))))).run (toMirror s))).run
                (emb (toAuth s)) = pure ((none, toMirror s), emb (toAuth s)) := fun i => by
          change (simulateQ (impl i) ((simChall Δ qep (fun _ => none) none
            ⟨P, m₀, m₁, r_opt⟩).run (toMirror s))).run (emb (toAuth s)) = _
          unfold simChall; simp [toMirror_epMgmt, hep]
        simp_rw [hch, bind_assoc, pure_bind]
        exact closeByFinset_of_samCoins_const r_opt (ih none hwf hwin)
      | some s₁ =>
        by_cases hsafe : s₁.safeCh Δ P = true
        · have hch : ∀ i, (simulateQ (impl i)
              ((simImpl Δ qep (fun _ => none) none
                (.inr (.inl (.inl (.inl (.inr ⟨P, m₀, m₁, r_opt⟩)))))).run (toMirror s))).run
                  (emb (toAuth s)) =
              samCoins r_opt >>= fun coins =>
                let mb := if s.b then m₁ else m₀
                let out := sm.send (s₁.st P) mb coins
                let s' := s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, mb, out.2⟩ true
                pure ((some out.2, toMirror s'), emb (toAuth s')) := fun i => by
            change (simulateQ (impl i) ((simChall Δ qep (fun _ => none) none
              ⟨P, m₀, m₁, r_opt⟩).run (toMirror s))).run (emb (toAuth s)) = _
            unfold simChall simSend transmitQuery
            simp only [StateT.run_bind, StateT.run_get, pure_bind, toMirror_epMgmt, hep, Option.map,
              toMirror_safeCh, hsafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              StateT_run_lift, Option.getD_none, simulateQ_bind, simulateQ_HasQuery_query,
              simulateQ_pure, StateT.run_pure, h_tr,
              transmit_step_h sm Δ qep (cfg i) P (if (toMirror s).b then m₁ else m₀) r_opt
                (toAuth s) hwin, bind_assoc, toAuth_epMgmt]
            refine congrArg (samCoins r_opt >>= ·) (funext fun coins => ?_)
            simp [StateT.run_set, toMirror_b]
            exact ⟨⟨rfl, toMirror_record s₁ Δ P _ _ _⟩,
              congrArg emb (toAuth_record s₁ Δ P _ _ _)⟩
          simp_rw [hch]
          simp only [hsafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          refine closeByFinset_bind (samCoins r_opt) fun coins => ?_
          have ⟨hwf₁, hsends₁⟩ := epMgmt_wf hwf hep
          exact ih (some (sm.send (s₁.st P) (if s.b then m₁ else m₀) coins).2)
            (record_wf hΔ hwf₁ rfl rfl rfl hsends₁ (fun _ => hsafe))
            ((epMgmt_win Δ qep hep).trans hwin)
        · have hsafeF : s₁.safeCh Δ P = false := Bool.eq_false_iff.mpr hsafe
          have hch : ∀ i, (simulateQ (impl i)
              ((simImpl Δ qep (fun _ => none) none
                (.inr (.inl (.inl (.inl (.inr ⟨P, m₀, m₁, r_opt⟩)))))).run (toMirror s))).run
                  (emb (toAuth s)) = pure ((none, toMirror s), emb (toAuth s)) := fun i => by
            change (simulateQ (impl i) ((simChall Δ qep (fun _ => none) none
              ⟨P, m₀, m₁, r_opt⟩).run (toMirror s))).run (emb (toAuth s)) = _
            unfold simChall; simp [toMirror_epMgmt, hep, hsafeF]
          simp_rw [hch]
          simp only [hsafeF, Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
          exact closeByFinset_of_samCoins_const r_opt (ih none hwf hwin)
    · have hdel : ∀ i, (simulateQ (impl i)
          ((simImpl Δ qep (fun _ => none) none (.inr (.inl (.inl (.inr ⟨P, c⟩))))).run
            (toMirror s))).run (emb (toAuth s)) =
          match s.inTransit P.other c with
          | none => pure ((none, toMirror s), emb (toAuth s))
          | some rec_r =>
            match sm.receive (s.st P) c with
            | none => pure ((some .rejected, toMirror s), emb (toAuth s))
            | some (st', t', i', m') =>
              let s' := s.accept P st' rec_r.pos
              pure ((some (.accepted t' i' (if s.chall.contains rec_r.pos then none else some m')),
                toMirror s'), emb (toAuth s')) := fun i => by
        change (simulateQ (impl i) ((simDeliver ⟨P, c⟩).run (toMirror s))).run (emb (toAuth s)) = _
        unfold simDeliver deliverQuery
        simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT_run_lift, simulateQ_bind,
          simulateQ_HasQuery_query, h_del,
          deliver_step_h sm Δ qep (cfg i) (hdw i) P c (toAuth s) hwin, bind_assoc,
          toAuth_inTransit, toMirror_inTransit, toAuth_st]
        cases s.inTransit P.other c with
        | none => simp
        | some rec_r =>
          cases sm.receive (s.st P) c with
          | none => simp
          | some res =>
            rcases res with ⟨st', t', i', m'⟩
            simp [StateT.run_set, toAuth_accept]
            exact toMirror_accept _ _ _ _
      rw [deliver_step_h sm Δ qep Config.h1 rfl P c s hwin,
          deliver_step_h sm Δ qep Config.h2 rfl P c s hwin]
      simp_rw [hdel]
      cases htr : s.inTransit P.other c with
      | none => simp only [pure_bind]; exact ih none hwf hwin
      | some rec_r =>
        cases sm.receive (s.st P) c with
        | none => simp only [pure_bind]; exact ih (some .rejected) hwf hwin
        | some res =>
          rcases res with ⟨st', t', i', m'⟩
          simp only [pure_bind]
          exact ih (some (.accepted t' i' (if s.chall.contains rec_r.pos then none else some m')))
            (accept_wf hwf (inTransit_epoch_le_max Δ hwf htr)) hwin
    · have hinj : ∀ i, (simulateQ (impl i)
          ((simImpl Δ qep (fun _ => none) none (.inr (.inl (.inr ⟨P, c⟩)))).run
            (toMirror s))).run (emb (toAuth s)) =
          if (s.inTransit P.other c).isSome || !(s.safeInj Δ) then
            pure ((none, toMirror s), emb (toAuth s))
          else match sm.receive (s.st P) c with
            | none => pure ((some .rejected, toMirror s), emb (toAuth s))
            | some (st', t', i', m') =>
              if qep + 1 < t' then pure ((some .rejected, toMirror s), emb (toAuth s))
              else
                let pos : Pos := ⟨P.other, t', i'⟩
                if s.trivial Δ pos then
                  pure ((some (.accepted t' i' (some m')), toMirror (s.accept P st' pos)),
                    emb (toAuth (s.accept P st' pos)))
                else pure ((some .rejected, toMirror s), winSt i (toAuth s) t') := fun i => by
        change (simulateQ (impl i) ((simInject ⟨P, c⟩).run (toMirror s))).run (emb (toAuth s)) = _
        unfold simInject injectQuery
        simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT_run_lift, simulateQ_bind,
          simulateQ_HasQuery_query, simulateQ_pure, StateT.run_pure, h_inj i P c (toAuth s) hwin,
          toAuth_inTransit, toAuth_safeInj, toAuth_st]
        split
        · simp
        · cases sm.receive (s.st P) c with
          | none => simp
          | some res =>
            rcases res with ⟨st', t', i', m'⟩; dsimp only
            split
            · simp
            · rw [toAuth_trivial]
              split
              · simp [StateT.run_set, toAuth_accept]
                exact toMirror_accept _ _ _ _
              · simp
      rw [inject_step_h sm Δ qep Config.h1 P c s hwin,
          inject_step_h sm Δ qep Config.h2 P c s hwin]
      simp_rw [hinj]
      by_cases hguard : ((s.inTransit P.other c).isSome || !(s.safeInj Δ)) = true
      · simp only [hguard, ↓reduceIte, pure_bind]; exact ih none hwf hwin
      · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
        have hsafe : s.safeInj Δ = true := by
          revert hguard; cases (s.inTransit P.other c).isSome <;> cases s.safeInj Δ <;> simp
        cases sm.receive (s.st P) c with
        | none => simp only [pure_bind]; exact ih (some .rejected) hwf hwin
        | some res =>
          rcases res with ⟨st', t', i', m'⟩; dsimp only
          by_cases hqep : qep + 1 < t'
          · simp only [hqep, ↓reduceIte, pure_bind]; exact ih (some .rejected) hwf hwin
          · simp only [hqep, ↓reduceIte]
            by_cases htriv : s.trivial Δ ⟨P.other, t', i'⟩ = true
            · simp only [htriv, ↓reduceIte, pure_bind]
              exact ih (some (.accepted t' i' (some m')))
                (accept_wf hwf (pos_epoch_le_of_trivial hwf hsafe htriv)) hwin
            · have htrivF : s.trivial Δ ⟨P.other, t', i'⟩ = false := Bool.eq_false_iff.mpr htriv
              simp only [htrivF, Bool.false_eq_true, ↓reduceIte, pure_bind]
              have ⟨hok, htL⟩ := authOK_of_nontrivial_inject hΔ hwf htrivF
              obtain ⟨i₀, hi₀, hfr, hfa⟩ := h_win (by omega) hok htL
              exact closeByFinset_of_evalDist_eq_one hi₀
                (evalDist_simulateQ_eq_one_of_frozen (impl i₀) _ (fAuth i₀) hfr hfa)
    · have hcor : ∀ i, (simulateQ (impl i)
          ((simImpl Δ qep (fun _ => none) none (.inr (.inr P))).run (toMirror s))).run
            (emb (toAuth s)) =
          if !(s.corrAllowed P) then pure ((none, toMirror s), emb (toAuth s))
          else pure ((some (s.st P), toMirror (s.afterCorr P)),
            emb (toAuth (s.afterCorr P))) := fun i => by
        change (simulateQ (impl i) ((simCorr P).run (toMirror s))).run (emb (toAuth s)) = _
        unfold simCorr corrQuery
        simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT_run_lift, simulateQ_bind,
          simulateQ_HasQuery_query, h_cor,
          corr_step_h sm Δ qep (cfg i) P (toAuth s) hwin, bind_assoc]
        have hallow_eq : (toAuth s).corrAllowed P = s.corrAllowed P :=
          corrAllowed_eq_of_chall_in_trans P hwf.chall_in_trans rfl rfl rfl
        rw [hallow_eq]
        by_cases hallow : s.corrAllowed P = true <;>
          simp [hallow, StateT.run_set, toAuth_afterCorr, toMirror_afterCorr, toAuth_st]
      rw [corr_step_h sm Δ qep Config.h1 P s hwin, corr_step_h sm Δ qep Config.h2 P s hwin]
      simp_rw [hcor]
      by_cases hallow : s.corrAllowed P = true
      · simp only [hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact ih (some (s.st P)) (afterCorr_wf hΔ hwf hallow) hwin
      · have hallowF : s.corrAllowed P = false := Bool.eq_false_iff.mpr hallow
        simp only [hallowF, Bool.not_false, ↓reduceIte, pure_bind]
        exact ih none hwf hwin

theorem closeBySum_simulateQ (hΔ : 0 < Δ) {α : Type}
    (oa : AdversaryComp St Msg Coins C α)
    (f1 f2 : α × GameState St Msg C → ProbComp Bool)
    (fAuth : ℕ → Option ℕ → (α × Mirror Msg C) × GameState St Msg C → ProbComp Bool)
    (hf12 : ∀ a s, s.win = false → f1 (a, s) = f2 (a, s))
    (hfAuth : ∀ t tL (z : (α × Mirror Msg C) × GameState St Msg C),
      z.2.win = true → authLosingConditionsAvoided Δ tL t z.2 = true → fAuth t tL z = pure true) :
    ∀ {s : GameState St Msg C},
      WFState Δ s → s.win = false →
      CloseBySum Δ qep
        ((simulateQ (fullImpl sm Δ qep Config.h1) oa).run s >>= f1)
        ((simulateQ (fullImpl sm Δ qep Config.h2) oa).run s >>= f2)
        (fun t tL =>
          (simulateQ (fullImpl sm Δ qep (Config.auth t))
            ((simulateQ (simImpl Δ qep (fun _ => none) none) oa).run (toMirror s))).run
              (toAuth s) >>= fAuth t tL) := fun hwf hwin =>
  (closeBySum_iff_finset Δ qep).mpr <|
    closeByFinset_simulateQ sm Δ qep hΔ (authIndex Δ qep) id (fun p => Config.auth p.1)
      (fun p => fullImpl sm Δ qep (Config.auth p.1))
      (fun p s t' => if (Config.auth (Msg := Msg) p.1).injectFull t' then
        { s with win := true } else s)
      (fun _ => rfl)
      (fun p n s => coins_step_h sm Δ qep (Config.auth p.1) n s)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun p P c s hw => inject_step_h sm Δ qep (Config.auth p.1) P c s hw)
      oa f1 f2 (fun p => fAuth p.1 p.2) hf12
      (fun {s t'} ht' hok htL => by
        refine ⟨⟨t', canon t' s⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), htL⟩, ?_⟩
        have hinj : (Config.auth (Msg := Msg) t').injectFull t' = true := by simp [Config.auth]
        simp only [hinj, ↓reduceIte]
        exact ⟨fun t z hz => eq_of_mem_support_fullImpl_of_win_true sm Δ qep (Config.auth t')
            t rfl hz,
          fun z hz => hfAuth t' (canon t' s) z (by rw [hz])
            (by rw [hz, authOK_with_win, authOK_toAuth]; exact hok)⟩)
      hwf hwin

end Coupling

section Main

variable (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ)
  [SampleableType Key] [SampleableType Coins]

theorem challSim_evalDist_gen {σ : Type} (emb : GameState St Msg C → σ)
    (oracle : QueryImpl (spec St Msg Coins C) (StateT σ ProbComp))
    (post : σ → Bool) (A : Adversary St Msg Coins C) :
    let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + oracle
    𝒟[(($ᵗ Key : ProbComp Key) >>= fun k =>
        (simulateQ impl (challSim Δ qep A)).run (emb (initState sm k false))) >>=
        fun z => pure (post z.2)] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ Key : ProbComp Key) >>= fun k =>
        (simulateQ impl ((simulateQ (simImpl Δ qep (fun _ => none) none) A).run
          (toMirror (initState sm k b)))).run (emb (toAuth (initState sm k b))) >>=
          fun z => pure (post z.2)] := by
  intro impl
  unfold challSim simRun
  simp only [bind_assoc]
  rw [OracleComp.evalDist_bind_bind_swap (γ := Bool)
    ($ᵗ Bool : ProbComp Bool) ($ᵗ Key : ProbComp Key)]
  refine congrArg evalDist (congrArg (($ᵗ Key : ProbComp Key) >>= ·) (funext fun k => ?_))
  simp only [StateT.run', map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    simulateQ_bind, StateT.run_bind]
  rw [simulateQ_liftM_run]
  simp only [bind_assoc, pure_bind]
  refine congrArg (($ᵗ Bool : ProbComp Bool) >>= ·) (funext fun b => ?_)
  simp only [simulateQ_pure, StateT.run_pure, pure_bind, toMirror_initState, toAuth_initState]
  rfl

theorem authGame_challSim_evalDist (tLStar : Option ℕ) (tStar : ℕ)
    (A : Adversary St Msg Coins C) :
    𝒟[authGame sm Δ qep tLStar tStar (challSim Δ qep A)] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ Key : ProbComp Key) >>= fun k =>
        (simulateQ (fullImpl sm Δ qep (Config.auth tStar))
          ((simulateQ (simImpl Δ qep (fun _ => none) none) A).run
            (toMirror (initState sm k b)))).run (toAuth (initState sm k b)) >>=
          fun z => pure (z.2.win && authLosingConditionsAvoided Δ tLStar tStar z.2)] :=
  challSim_evalDist_gen sm Δ qep id (oracleImpl sm Δ qep (Config.auth tStar))
    (fun s => s.win && authLosingConditionsAvoided Δ tLStar tStar s) A

end Main

end CryptoGames.SM.Thm1L17
