/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure

/-!
# Auxiliary invariants and lemmas for Lemma 9

**Checked by Lean.**

Defines the doomed-run predicate `DoomedAuth` and the synchronization invariant `Sync9` between the
real authenticity game, the `redCKA` engine state, and the CKA game state.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory Function

namespace CryptoGames.SM.Construction.AuthL9

theorem evalDist_true_eq_zero_of_support {α : Type} (x : ProbComp α) (f : α → Bool)
    (h : ∀ a ∈ support x, f a = false) :
    𝒟[x >>= fun a => pure (f a)] {true} = 0 := by
  have heq : 𝒟[x >>= fun a => pure (f a)] = 𝒟[(pure false : ProbComp Bool)] :=
    (evalDist_bind_congr_of_support x _ (fun _ => pure false) fun a ha => by rw [h a ha]).trans
      (OracleComp.evalDist_bind_const x (pure false))
  rw [heq]; simp

theorem evalDist_bind_eq_pure_false {α : Type} (x : ProbComp α) (f : α → ProbComp Bool)
    (h : ∀ a ∈ support x, 𝒟[f a] = 𝒟[(pure false : ProbComp Bool)]) :
    𝒟[x >>= f] = 𝒟[(pure false : ProbComp Bool)] :=
  (evalDist_bind_congr_of_support x f (fun _ => pure false) h).trans
    (OracleComp.evalDist_bind_const x (pure false))

/-! ## Doomed authenticity states -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Doomed

open GameState

variable {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]

local notation "GSt" => GameState St Msg C

@[expose] def Doomed1 (tL : Option ℕ) (tStar : ℕ) (s : GSt) : Prop :=
  s.leaks.any (fun l => ltOpt tL l && decide (l < tStar)) = true

@[expose] def Doomed2 (tStar : ℕ) (s : GSt) : Prop :=
  s.win = false ∧ (∃ m, s.tL = some m ∧ tStar ≤ m) ∧
    ∀ r ∈ s.trans, r.pos.epoch = tStar → r.pos ∈ s.comp

@[expose] def Doomed3 (tL : Option ℕ) (tStar : ℕ) (s : GSt) : Prop :=
  s.corrs.any (fun pe => pe.1 == Party.receiverOf tStar && ltOpt tL pe.2) = true

@[expose] def Doomed4 (tL : Option ℕ) (s : GSt) : Prop :=
  ∃ l, tL = some l ∧ l ∉ s.leaks ∧
    l ≤ min (s.epoch .A) (s.epoch .B) ∧ l < max (s.epoch .A) (s.epoch .B)

/-- States in `Config.auth tStar` from which the authenticity winning condition can never hold. -/
@[expose] def DoomedAuth (tL : Option ℕ) (tStar : ℕ) (s : GSt) : Prop :=
  Doomed1 tL tStar s ∨ Doomed2 tStar s ∨ Doomed3 tL tStar s ∨ Doomed4 tL s

theorem list_max?_mem {l : List ℕ} : ∀ {m : ℕ}, l.max? = some m → m ∈ l := by
  induction l with
  | nil => intro _ h; simp at h
  | cons a as ih =>
    intro m h; simp only [List.max?_cons] at h
    cases hm : as.max? with
    | none => rw [hm] at h; simp only [Option.elim, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    | some k =>
      rw [hm] at h; simp only [Option.elim, Option.some.injEq] at h
      rcases max_choice a k with hmax | hmax <;> rw [← h, hmax]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hm)

theorem doomedAuth_not_win (Δ : ℕ) (tL : Option ℕ) (tStar : ℕ) (s : GSt)
    (hd : DoomedAuth tL tStar s) : (s.win && authLosingConditionsAvoided Δ tL tStar s) = false := by
  rcases hd with h1 | h2 | h3 | ⟨l, rfl, hnl, _⟩
  · rcases List.any_eq_true.mp h1 with ⟨l, hl, hlt⟩
    have hall : s.leaks.all (fun l => !(ltOpt tL l && decide (l < tStar))) = false :=
      List.all_eq_false.mpr ⟨l, hl, by simp [hlt]⟩
    simp only [authLosingConditionsAvoided, hall, Bool.and_false, Bool.false_and]
  · simp [h2.1]
  · rcases List.any_eq_true.mp h3 with ⟨pe, hpe, hlt⟩
    have hall : s.corrs.all (fun pe => !(pe.1 == Party.receiverOf tStar && ltOpt tL pe.2)) = false :=
      List.all_eq_false.mpr ⟨pe, hpe, by simp [hlt]⟩
    simp only [authLosingConditionsAvoided, hall, Bool.and_false]
  · have hcan : (canon tStar s == some l) = false := beq_eq_false_iff_ne.mpr fun hc =>
      hnl (List.mem_filter.mp (list_max?_mem hc)).1
    simp only [authLosingConditionsAvoided, hcan, Bool.and_false, Bool.false_and]

theorem le_maxOpt_right (tL : Option ℕ) (l : ℕ) : l ≤ maxOpt tL l := by cases tL <;> simp [maxOpt]

theorem le_maxOpt_left {tL : Option ℕ} {m : ℕ} (h : tL = some m) (l : ℕ) : m ≤ maxOpt tL l := by
  subst h; simp [maxOpt]

theorem update_epoch_ge (ep : Party → ℕ) (P Q : Party) (v : ℕ) (hv : ep P ≤ v) :
    ep Q ≤ update ep P v Q := by by_cases h : Q = P <;> simp [h, hv]

theorem doomed1_of_leaks_sub {tL : Option ℕ} {tStar : ℕ} {s s' : GSt}
    (h1 : Doomed1 tL tStar s) (hsub : ∀ x ∈ s.leaks, x ∈ s'.leaks) : Doomed1 tL tStar s' :=
  let ⟨l, hl, hlt⟩ := List.any_eq_true.mp h1; List.any_eq_true.mpr ⟨l, hsub l hl, hlt⟩

theorem doomed3_of_corrs_sub {tL : Option ℕ} {tStar : ℕ} {s s' : GSt}
    (h3 : Doomed3 tL tStar s) (hsub : ∀ x ∈ s.corrs, x ∈ s'.corrs) : Doomed3 tL tStar s' :=
  let ⟨pe, hpe, hlt⟩ := List.any_eq_true.mp h3; List.any_eq_true.mpr ⟨pe, hsub pe hpe, hlt⟩

theorem doomedAuth_epMgmt {Δ qep : ℕ} {tL : Option ℕ} {tStar : ℕ} {s s₁ : GSt}
    {P : Party} {bad : Bool} (hd : DoomedAuth tL tStar s) (hep : s.epMgmt Δ qep P bad = some s₁) :
    DoomedAuth tL tStar s₁ := by
  unfold epMgmt at hep
  have hA := update_epoch_ge s.epoch P .A (s.epoch P + 1) (by omega)
  have hB := update_epoch_ge s.epoch P .B (s.epoch P + 1) (by omega)
  split_ifs at hep with hs hq1 hb hq2
  · injection hep with hep; subst hep
    rcases hd with h1 | ⟨hw, ⟨m, hm, htm⟩, htr⟩ | h3 | ⟨l, rfl, hnl, hmin, hmax⟩
    · exact Or.inl (doomed1_of_leaks_sub h1 fun _ hx => by simp [leak, hx])
    · exact Or.inr (Or.inl ⟨hw, ⟨maxOpt s.tL (s.epoch P + 1), rfl, le_trans htm (le_maxOpt_left hm _)⟩, htr⟩)
    · exact Or.inr (Or.inr (Or.inl h3))
    · refine Or.inr (Or.inr (Or.inr ⟨l, rfl, ?_, by dsimp [leak]; omega, by dsimp [leak]; omega⟩))
      simp only [leak, List.mem_cons, not_or]
      have : l ≤ s.epoch P := by cases P <;> omega
      have := le_maxOpt_right s.tL (s.epoch P + 1); exact ⟨by omega, hnl⟩
  · injection hep with hep; subst hep
    rcases hd with h1 | h2 | h3 | ⟨l, rfl, hnl, hmin, hmax⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl, hnl, by dsimp; omega, by dsimp; omega⟩))
  · injection hep with hep; subst hep; exact hd

theorem doomedAuth_record {Δ : ℕ} (hΔ : 0 < Δ) {tL : Option ℕ} {tStar : ℕ} {s : GSt}
    (P : Party) (st' : St) (r : Record Msg C) (isChall : Bool)
    (hr : r.pos.epoch = s.epoch P) (hd : DoomedAuth tL tStar s) :
    DoomedAuth tL tStar (s.record Δ P st' r isChall) := by
  rcases hd with h1 | ⟨hw, ⟨m, hm, htm⟩, htr⟩ | h3 | h4
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨hw, ⟨m, hm, htm⟩, fun r' hr' heq => ?_⟩)
    simp only [record, List.mem_cons] at hr' ⊢
    rcases hr' with rfl | hr'
    · have hsafe : s.safeCh Δ P = false := by
        simp only [safeCh, healedBy, hm, ← hr, heq, decide_eq_false_iff_not]; omega
      simp [hsafe]
    · have hmem := htr r' hr' heq; split_ifs <;> simp [hmem]
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

theorem doomedAuth_accept {tL : Option ℕ} {tStar : ℕ} {s : GSt} (P : Party) (st' : St) (pos : Pos)
    (hd : DoomedAuth tL tStar s) : DoomedAuth tL tStar (s.accept P st' pos) := by
  have hA := update_epoch_ge s.epoch P .A (max (s.epoch P) pos.epoch) (Nat.le_max_left _ _)
  have hB := update_epoch_ge s.epoch P .B (max (s.epoch P) pos.epoch) (Nat.le_max_left _ _)
  rcases hd with h1 | ⟨hw, ⟨m, hm, htm⟩, htr⟩ | h3 | ⟨l, rfl, hnl, hmin, hmax⟩
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨hw, ⟨m, hm, htm⟩, fun r hr heq => ?_⟩)
    simp only [accept, delete, List.mem_filter] at hr ⊢; exact ⟨htr r hr.1 heq, hr.2⟩
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr ⟨l, rfl, hnl,
      by dsimp [accept, delete]; omega, by dsimp [accept, delete]; omega⟩))

theorem doomedAuth_afterCorr {tL : Option ℕ} {tStar : ℕ} {s : GSt} (P : Party)
    (hd : DoomedAuth tL tStar s) : DoomedAuth tL tStar (s.afterCorr P) := by
  rcases hd with h1 | ⟨hw, ⟨m, hm, htm⟩, htr⟩ | h3 | ⟨l, rfl, hnl, hmin, hmax⟩
  · exact Or.inl (doomed1_of_leaks_sub h1 fun _ hx => by simp [afterCorr, leak, hx])
  · refine Or.inr (Or.inl ⟨hw, ⟨maxOpt s.tL (max (s.epoch .A) (s.epoch .B)), rfl, le_trans htm (le_maxOpt_left hm _)⟩,
      fun r hr heq => by simp only [afterCorr, leak, List.mem_append] at hr ⊢; exact Or.inr (htr r hr heq)⟩)
  · exact Or.inr (Or.inr (Or.inl (doomed3_of_corrs_sub h3 fun _ hx => by simp [afterCorr, hx])))
  · refine Or.inr (Or.inr (Or.inr ⟨l, rfl, ?_, hmin, hmax⟩))
    simp only [afterCorr, leak, List.mem_cons, not_or]
    have := le_maxOpt_right s.tL (max (s.epoch .A) (s.epoch .B)); exact ⟨by omega, hnl⟩

theorem doomed2_trivial_tStar {Δ tStar : ℕ} (hΔ : 0 < Δ) {s : GSt}
    (h2 : Doomed2 tStar s) (pos : Pos) (hpos : pos.epoch = tStar) : s.trivial Δ pos = true := by
  rcases h2 with ⟨_, ⟨m, hm, htm⟩, htr⟩; unfold GameState.trivial
  by_cases hany : s.trans.any (fun r => r.pos == pos) = true
  · rcases List.any_eq_true.mp hany with ⟨r, hr, hreq⟩
    rw [beq_iff_eq] at hreq; subst hreq; simp [List.contains_iff_exists_mem_beq, htr r hr hpos]
  · have hnh : healedBy s.tL Δ pos.epoch = false := by
      simp only [healedBy, hm, hpos, decide_eq_false_iff_not]; omega
    simp [hany, hnh]

theorem mem_support_liftProb {α : Type} {p : ProbComp α} {s s' : GSt} {a : α}
    (h : (a, s') ∈ support ((liftM p : StateT GSt ProbComp α).run s)) : a ∈ support p ∧ s' = s := by
  simp only [StateT.run_monadLift, monadLift_self, MonadAttach.mem_support_bind,
    support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h
  rcases h with ⟨_, ha', rfl, rfl⟩; exact ⟨ha', rfl⟩

local macro "ssupp" h:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind,
    support_pure, Set.mem_singleton_iff, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, $ts,*] at $h:ident)

local macro "sdone" h:ident d:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (ssupp $h [$ts,*]; exact ($h).2 ▸ $d))

theorem doomedAuth_oracleImpl (sm : SMScheme Key St Msg Coins C) {Δ qep : ℕ} (hΔ : 0 < Δ)
    (tL : Option ℕ) (tStar : ℕ) (t : (unifSpec + spec St Msg Coins C).Domain)
    {s s' : GSt} {u : (unifSpec + spec St Msg Coins C).Range t} (hd : DoomedAuth tL tStar s)
    (hmem : (u, s') ∈ support
      ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT GSt ProbComp) +
        oracleImpl sm Δ qep (Config.auth tStar)) t).run s)) :
    DoomedAuth tL tStar s' := by
  rcases t with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · exact (mem_support_liftProb hmem).2 ▸ hd
  all_goals
    dsimp only [QueryImpl.add_apply, oracleImpl, transmitImpl, challImpl, deliverImpl, injectImpl,
      corrImpl, Config.auth] at hmem
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  · by_cases hw : s.win = true
    · sdone hmem hd [hw]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
      rcases hmem with ⟨⟨⟨_, bad⟩, _⟩, h₀, hmem⟩
      rw [(mem_support_liftProb h₀).2] at hmem; dsimp only at hmem
      cases hep : s.epMgmt Δ qep P bad with
      | none => sdone hmem hd [hep]
      | some _ => ssupp hmem [hep]; exact hmem.2 ▸ doomedAuth_record hΔ P _ _ false rfl (doomedAuth_epMgmt hd hep)
  · by_cases hw : s.win = true
    · sdone hmem hd [hw]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
      rcases hmem with ⟨⟨⟨_, bad⟩, _⟩, h₀, hmem⟩
      rw [(mem_support_liftProb h₀).2] at hmem; dsimp only at hmem
      cases hep : s.epMgmt Δ qep P bad <;> sdone hmem hd [hep, Bool.not_false, Bool.or_true]
  · by_cases hw : s.win = true
    · sdone hmem hd [hw]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hmem
      rcases hin : s.inTransit P.other c with _ | r
      · sdone hmem hd [hin]
      · rw [hin] at hmem
        rcases hrcv : sm.receive (s.st P) c with _ | ⟨st', _, _, _⟩
        · sdone hmem hd [hrcv, Bool.false_and]
        · ssupp hmem [hrcv, Bool.false_and]; exact hmem.2 ▸ doomedAuth_accept P st' r.pos hd
  · split_ifs at hmem with hcond
    · sdone hmem hd []
    · rcases hrcv : sm.receive (s.st P) c with _ | ⟨st', t', i', _⟩
      · sdone hmem hd [hrcv]
      · rw [hrcv] at hmem; dsimp only at hmem
        split_ifs at hmem with hqep htriv hfull
        · sdone hmem hd []
        · ssupp hmem []; exact hmem.2 ▸ doomedAuth_accept P st' ⟨P.other, t', i'⟩ hd
        · ssupp hmem []; rw [hmem.2]; simp only [beq_iff_eq] at hfull
          rcases hd with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact False.elim (htriv (doomed2_trivial_tStar hΔ h2 ⟨P.other, t', i'⟩ hfull))
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4))
        · sdone hmem hd []
  · split_ifs at hmem <;> (ssupp hmem []; rw [hmem.2]; first | exact hd | exact doomedAuth_afterCorr P hd)

theorem doomedAuth_simulateQ (sm : SMScheme Key St Msg Coins C) {Δ qep : ℕ} (hΔ : 0 < Δ)
    (tL : Option ℕ) (tStar : ℕ) {α : Type} (oa : AdversaryComp St Msg Coins C α) :
    ∀ {s s' : GSt} {a : α}, DoomedAuth tL tStar s →
      (a, s') ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT GSt ProbComp) +
          oracleImpl sm Δ qep (Config.auth tStar)) oa).run s) →
      DoomedAuth tL tStar s' := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ hd hm; ssupp hm [simulateQ_pure]; exact hm.2 ▸ hd
  | query_bind t k ih =>
    intro _ _ _ hd hm
    rw [simulateQ_query_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hm
    rcases hm with ⟨⟨u, _⟩, h₁, h₂⟩
    exact ih u (doomedAuth_oracleImpl sm hΔ tL tStar t hd h₁) h₂

end Doomed

/-! ## Engine abort preservation -/

section Abort

open Engine

variable {Γ T Sig SS RS M E CCoins : Type} {Γv Sv SSv RSv HS : Type} {ι : Type}
  {tspec : OracleSpec.{0, 0} ι} {S : Type}
  [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]

theorem abort_simulateQ
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (tImpl : QueryImpl tspec (StateT S ProbComp))
    {α : Type} (oa : AdversaryComp (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α) :
    ∀ {es es' : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS} {sc sc' : S} {a : α},
      es.abort = true →
      ((a, es'), sc') ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + tImpl)
        ((simulateQ (implE hk Δ qep maxSkip cfg π) oa).run es)).run sc) →
      es'.abort = true := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _ _ hab hm
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    exact hm.1.2 ▸ hab
  | query_bind t k ih =>
    intro _ _ _ _ _ hab hm
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, MonadAttach.mem_support_bind] at hm
    rcases hm with ⟨⟨⟨u, es₁⟩, sc₁⟩, h₁, h₂⟩
    rcases t with _ | ((((_ | _) | _) | _) | _)
    · dsimp only [implE, coinsE, QueryImpl.add_apply] at h₁
      simp only [StateT.run_lift, simulateQ_bind, simulateQ_query, QueryImpl.add_apply,
        QueryImpl.liftTarget, QueryImpl.ofLift, simulateQ_pure, StateT.run_bind,
        StateT.run_monadLift, monadLift_self, StateT.run_pure, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h₁
      rcases h₁ with ⟨_, _, ⟨_, rfl⟩, rfl⟩; exact ih u hab h₂
    all_goals
      dsimp only [implE, transmitE, challE, deliverE, injectE, corrE, QueryImpl.add_apply] at h₁
      simp only [hab, Bool.true_or, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h₁
      exact ih u (h₁.1.2 ▸ hab) h₂

theorem evalDist_runR_eq_pure_false_of_abort
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (tImpl : QueryImpl tspec (StateT S ProbComp))
    {α : Type} (oa : AdversaryComp (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (sc : S) (hab : es.abort = true) :
    𝒟[((simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + tImpl)
      ((simulateQ (implE hk Δ qep maxSkip cfg π) oa).run es)).run sc) >>=
        fun res => pure (authOut Δ π res.1.2)] = 𝒟[(pure false : ProbComp Bool)] :=
  evalDist_bind_eq_pure_false _ _ fun ⟨⟨_, _⟩, _⟩ hm => by
    simp [authOut, abort_simulateQ hk Δ qep maxSkip cfg π tImpl oa hab hm]

end Abort

/-! ## State projection and `Sync9` -/

section Sync9

open Engine GameState

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

local notation "PS" => PartyState Γ T Sig SS RS
local notation "PSv" => PartyState (Option Γ) T Sig SS RS
local notation "GS" => GameState (PartyState Γ T Sig SS RS) M (Header T × E)
local notation "GSv" => GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E)
local notation "ES" => EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)
local notation "SC" => CKA.GameState Γ T
local notation "Rec" => Record M (Header T × E)
local notation "maxEp" g:arg => max (GameState.epoch g Party.A) (GameState.epoch g Party.B)

@[expose] def realVP (γc : Γ) (vp : PSv) : PS :=
  { id := vp.id, root := vp.root, vS := vp.vS, vR := vp.vR,
    γ := vp.γ.getD γc, curCkaMsg := vp.curCkaMsg, tcur := vp.tcur }

@[expose] def realGS (sc : SC) (g : GSv) : GS :=
  { st := fun P => realVP (sc.st P) (g.st P), epoch := g.epoch, idx := g.idx, tL := g.tL,
    trans := g.trans, chall := g.chall, comp := g.comp, maxAcc := g.maxAcc,
    b := g.b, win := g.win, leaks := g.leaks, corrs := g.corrs }

theorem evalDist_runL_eq_pure_false_of_doomed
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (tStar : ℕ)
    {α : Type} (oa : AdversaryComp PS M CCoins (Header T × E) α) (s : GS)
    (hdoom : DoomedAuth tL tStar s) :
    𝒟[((simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT GS ProbComp) +
        oracleImpl (scheme cka prng fs lam) (2 + Δcka) qep (Config.auth tStar))
      oa).run s) >>= fun res => pure (res.2.win && authLosingConditionsAvoided (2 + Δcka) tL tStar res.2)] =
      𝒟[(pure false : ProbComp Bool)] :=
  evalDist_bind_eq_pure_false _ _ fun ⟨_, s'⟩ hm => by
    dsimp only; rw [doomedAuth_not_win (2 + Δcka) tL tStar s'
      (doomedAuth_simulateQ (scheme cka prng fs lam) (by omega) tL tStar oa hdoom hm)]

theorem sendsIn_other (P : Party) (t : ℕ) : P.other.sendsIn t = !(P.sendsIn t) := by
  rw [Bool.eq_iff_iff]; cases P <;> simp [Party.other, Party.sendsIn]

theorem sendsIn_succ (P : Party) (t : ℕ) : P.sendsIn (t + 1) = !(P.sendsIn t) := by
  rw [Bool.eq_iff_iff]; cases P <;> simp [Party.sendsIn] <;> omega

theorem eq_senderOf_of_sendsIn {P : Party} {t : ℕ} (h : P.sendsIn t = true) :
    P = Party.senderOf t := by
  cases P <;> unfold Party.senderOf <;> simp [Party.sendsIn] at h ⊢ <;> omega

theorem eq_receiverOf_of_sendsIn_false {P : Party} {t : ℕ} (h : P.sendsIn t = false) :
    P = Party.receiverOf t := by
  unfold Party.receiverOf
  have h' : P.other.sendsIn t = true := by rw [sendsIn_other, h]; rfl
  rw [← eq_senderOf_of_sendsIn h', Party.other_other]

@[expose] def isLocal (tL : Option ℕ) (Δcka t : ℕ) : Bool :=
  match tL with | none => true | some l => decide (l + 2 + Δcka ≤ t)

/-- Synchronization invariant between the `authGame` state `s`, the `redCKA` engine state `es`, and
the CKA game state `sc`. -/
structure Sync9 (cka : CKAScheme KC Γ CCoins T I) (Δcka : ℕ) (tL : Option ℕ) (tStar : ℕ)
    (s : GS) (es : ES) (sc : SC) : Prop where
  valid : lastLeakGuessAdmissible (2 + Δcka) tL tStar = true
  s_eq : s = realGS sc es.g
  no_abort : es.abort = false
  b_eq : es.g.b = false
  sc_b : sc.b = false
  st_id : ∀ P, (es.g.st P).id = P
  st_tcur : ∀ P, (es.g.st P).tcur = es.g.epoch P
  γ_eq : ∀ P, (es.g.st P).γ = if isLocal tL Δcka (es.g.epoch P) then some (s.st P).γ else none
  sc_epoch : ∀ l, tL = some l → ∀ P, sc.epoch P = min (es.g.epoch P) (l + 2 + Δcka)
  tL_none : es.g.tL = none → es.g.leaks = []
  tL_some : ∀ m, es.g.tL = some m → m ∈ es.g.leaks ∧ ∀ l ∈ es.g.leaks, l ≤ m
  leaks_ub : ∀ l ∈ es.g.leaks, l ≤ maxEp es.g
  comp_unhealed : ∀ pos ∈ es.g.comp, healedBy es.g.tL (2 + Δcka) pos.epoch = false
  epoch_le : ∀ P, es.g.epoch P ≤ es.g.epoch P.other + 1
  epoch_step_sends : ∀ P, es.g.epoch P = es.g.epoch P.other + 1 → P.sendsIn (es.g.epoch P) = true
  trans_inv : ∀ r ∈ es.g.trans,
    r.ct.1.1 = r.pos.epoch ∧ r.pos.sender.sendsIn r.pos.epoch = true ∧
    r.pos.epoch ≤ es.g.epoch r.pos.sender ∧
    (r.pos.epoch = es.g.epoch r.pos.sender → r.ct.1.2 = (es.g.st r.pos.sender).curCkaMsg)
  cache_gt : ∀ t', maxEp es.g < t' → es.h.cache t' = none
  cka_eq : ∀ P, es.g.epoch P = es.g.epoch P.other → P.sendsIn (es.g.epoch P + 1) = true →
    ∀ rs, cka.AgreesFrom (s.st P).γ (s.st P.other).γ rs
  cka_step : ∀ P, es.g.epoch P + 1 = es.g.epoch P.other →
    ∃ T_t I_t,
      es.h.cache (es.g.epoch P.other) = some (T_t, I_t) ∧
      (es.g.st P.other).curCkaMsg = some T_t ∧
      (∀ l, tL = some l → es.g.epoch P.other ≤ l + 2 + Δcka → sc.lastMsg = some T_t) ∧
      (cka.receive (s.st P).γ T_t).2 = I_t ∧
      ∀ rs, cka.AgreesFrom (cka.receive (s.st P).γ T_t).1 (s.st P.other).γ rs

namespace Sync9

variable {cka : CKAScheme KC Γ CCoins T I} {Δcka : ℕ} {tL : Option ℕ} {tStar : ℕ}
  {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
  {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)}
  {sc : CKA.GameState Γ T}

local notation "S9" => Sync9 (Sig := Sig) (SS := SS) (RS := RS) (M := M) (E := E) cka Δcka tL tStar

local macro "qupd" P:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro Q; by_cases hQP : Q = $P <;> simp [hQP, $ts,*]))

private theorem ne_eq_other {P Q : Party} (h : Q ≠ P) : Q = P.other := by
  cases P <;> cases Q <;> first | contradiction | rfl

private theorem leaks_some (hs : S9 s es sc) {l : ℕ} (hl : l ∈ es.g.leaks) :
    ∃ m₀, es.g.tL = some m₀ ∧ l ≤ m₀ := by
  cases hstL : es.g.tL with
  | none => rw [hs.tL_none hstL] at hl; nomatch hl
  | some m₀ => exact ⟨m₀, rfl, (hs.tL_some m₀ hstL).2 l hl⟩

private theorem tL_maxOpt_le (hs : S9 s es sc) (e : ℕ) {l : ℕ} (hl : l ∈ es.g.leaks) :
    l ≤ maxOpt es.g.tL e := by
  obtain ⟨m₀, hm₀, hle⟩ := hs.leaks_some hl; simp [hm₀, maxOpt]; omega

private theorem maxOpt_le_max (hs : S9 s es sc) (e : ℕ) :
    maxOpt es.g.tL e ≤ max (maxEp es.g) e := by
  cases hstL : es.g.tL with
  | none => simp [maxOpt]
  | some m₀ => have := hs.leaks_ub m₀ (hs.tL_some m₀ hstL).1; simp [maxOpt]; omega

private theorem unhealed_maxOpt (hs : S9 s es sc) (e : ℕ) {pos : Pos} (hpos : pos ∈ es.g.comp) :
    healedBy (some (maxOpt es.g.tL e)) (2 + Δcka) pos.epoch = false := by
  have hun := hs.comp_unhealed pos hpos
  cases hstL : es.g.tL with
  | none => simp [hstL, healedBy] at hun
  | some m₀ =>
    rw [hstL] at hun; dsimp only [healedBy, maxOpt] at hun ⊢
    rw [decide_eq_false_iff_not] at hun ⊢; have := Nat.le_max_left m₀ e; omega

private theorem trans_not_at_tStar (hs : S9 s es sc) (hlt : es.g.epoch (Party.senderOf tStar) < tStar)
    {r' : Rec} (hr' : r' ∈ es.g.trans) (hrt : r'.pos.epoch = tStar) : False := by
  have hinv := hs.trans_inv r' hr'
  have hsnd := eq_senderOf_of_sendsIn (hrt ▸ hinv.2.1)
  have hle := hinv.2.2.1; rw [hrt, hsnd] at hle; omega

private theorem getD_step_eq (tL : Option ℕ) (Δcka ep : ℕ) (γ_r' γ_c : Γ) :
    (if isLocal tL Δcka (ep + 1) then some γ_r' else none).getD
      (if isLocal tL Δcka ep then γ_c else γ_r') = γ_r' := by
  by_cases h1 : isLocal tL Δcka (ep + 1) = true <;> by_cases h2 : isLocal tL Δcka ep = true
  · simp [h1, h2]
  · simp [h1, h2]
  · cases tL <;> simp [isLocal] at h1 h2; omega
  · simp [h1, h2]

private theorem sc_epoch_step_eq (hs : S9 s es sc) {l : ℕ} (htL : tL = some l) (P : Party)
    (sc_next : SC) (hP : sc_next.epoch P = sc.epoch P + 1) (hPo : ∀ Q, Q ≠ P → sc_next.epoch Q = sc.epoch Q)
    (Q : Party) :
    (if isLocal tL Δcka (es.g.epoch P) then sc else sc_next).epoch Q =
      min (update es.g.epoch P (es.g.epoch P + 1) Q) (l + 2 + Δcka) := by
  by_cases hloc : isLocal tL Δcka (es.g.epoch P) = true
  · simp only [hloc, ↓reduceIte, hs.sc_epoch l htL Q]
    by_cases hQP : Q = P
    · subst Q; simp only [isLocal, htL, decide_eq_true_eq] at hloc; simp only [update_self]; omega
    · simp [update_of_ne hQP]
  · simp only [hloc, Bool.false_eq_true, ↓reduceIte]; simp only [isLocal, htL, decide_eq_true_eq] at hloc
    by_cases hQP : Q = P
    · subst Q; simp only [hP, update_self, hs.sc_epoch l htL P]; omega
    · simp [hPo Q hQP, update_of_ne hQP, hs.sc_epoch l htL Q]

private theorem realVP_step_eq (hs : S9 s es sc) (P : Party) (st_v' : PSv) (st_r' : PS)
    (sc_next : SC) (γ_r' : Γ) (hP_st : sc_next.st P = γ_r') (hPo_st : ∀ Q, Q ≠ P → sc_next.st Q = sc.st Q)
    (hγv : st_v'.γ = if isLocal tL Δcka (es.g.epoch P + 1) then some γ_r' else none)
    (hreal : { st_v' with γ := γ_r' } = st_r') (Q : Party) :
    realVP ((if isLocal tL Δcka (es.g.epoch P) then sc else sc_next).st Q) (update es.g.st P st_v' Q) =
      update s.st P st_r' Q := by
  by_cases hQP : Q = P
  · subst Q
    have hget := getD_step_eq tL Δcka (es.g.epoch P) γ_r' (sc.st P)
    rw [update_self, update_self, ← hreal]; dsimp only [realVP]; rw [hγv]
    split_ifs at hget ⊢ <;> simp_all
  · rw [update_of_ne hQP, update_of_ne hQP, hs.s_eq]
    split_ifs <;> simp [hPo_st Q hQP, realGS, realVP]

theorem epoch_eq_of_sendsIn_succ (hs : S9 s es sc) {P : Party}
    (hsend : P.sendsIn (es.g.epoch P + 1) = true) : es.g.epoch P = es.g.epoch P.other := by
  have hle1 := hs.epoch_le P; have hle2 := hs.epoch_le P.other; rw [Party.other_other] at hle2
  by_cases h1 : es.g.epoch P = es.g.epoch P.other + 1
  · have hs1 := hs.epoch_step_sends P h1; rw [sendsIn_succ, hs1] at hsend; contradiction
  · by_cases h2 : es.g.epoch P.other = es.g.epoch P + 1
    · have hs2 := hs.epoch_step_sends P.other (by rw [Party.other_other]; exact h2)
      rw [h2, sendsIn_other, hsend] at hs2; contradiction
    · omega

theorem epoch_eq_of_deliver_step (hs : S9 s es sc) {P : Party} {r : Rec}
    (hmem : r ∈ es.g.trans) (hsnd : r.pos.sender = P.other) (ht : r.ct.1.1 = es.g.epoch P + 1) :
    es.g.epoch P + 1 = es.g.epoch P.other := by
  have htr := hs.trans_inv r hmem
  have hle := hs.epoch_le P.other; rw [Party.other_other] at hle
  have h2 : r.pos.epoch ≤ es.g.epoch P.other := by rw [← hsnd]; exact htr.2.2.1
  omega

theorem trivial_false_of_safeInj (hs : S9 s es sc) (hsafe : es.g.safeInj (2 + Δcka) = true)
    {P : Party} {pos : Pos} (ht : es.g.epoch P < pos.epoch) :
    es.g.trivial (2 + Δcka) pos = false := by
  unfold safeInj at hsafe; unfold GameState.trivial; rw [Bool.or_eq_false_iff]
  have hmin : min (es.g.epoch .A) (es.g.epoch .B) ≤ es.g.epoch P := by cases P <;> simp
  have hheal : healedBy es.g.tL (2 + Δcka) pos.epoch = true := by
    cases htL : es.g.tL with
    | none => rfl
    | some m => simp only [htL, healedBy, decide_eq_true_eq] at hsafe ⊢; omega
  refine ⟨?_, by simp [hheal]⟩
  rw [List.contains_eq_mem, decide_eq_false_iff_not]
  exact fun hmem => by have hun := hs.comp_unhealed pos hmem; rw [hheal] at hun; contradiction

theorem doomed4_or_local_of_safeInj_tStar (hs : S9 s es sc) (hsafe : es.g.safeInj (2 + Δcka) = true)
    {P : Party} (ht : es.g.epoch P + 1 = tStar) :
    isLocal tL Δcka (es.g.epoch P) = true ∨ Doomed4 tL s := by
  cases htL : tL with
  | none => left; rfl
  | some l =>
    have hvg := hs.valid
    simp only [lastLeakGuessAdmissible, htL, healedBy, Bool.and_eq_true, decide_eq_true_eq] at hvg
    by_cases hmem : l ∈ es.g.leaks
    · left; simp only [isLocal, decide_eq_true_eq]
      obtain ⟨m, hstL, hle⟩ := hs.leaks_some hmem
      unfold safeInj at hsafe; simp only [hstL, healedBy, decide_eq_true_eq] at hsafe
      have hmin : min (es.g.epoch .A) (es.g.epoch .B) ≤ es.g.epoch P := by cases P <;> simp
      omega
    · right; rw [hs.s_eq]; have hle1 := hs.epoch_le P
      refine ⟨l, rfl, hmem, ?_, ?_⟩ <;> (cases P <;> simp [realGS, Party.other] at hle1 ⊢ <;> omega)

theorem epMgmt_tL_inv (hs : S9 s es sc) {qep : ℕ} {P : Party} {bad : Bool} {s₁ : GSv}
    (hep : es.g.epMgmt (2 + Δcka) qep P bad = some s₁) :
    s₁.win = es.g.win ∧ s₁.trans = es.g.trans ∧ s₁.comp = es.g.comp ∧
    (s₁.tL = none → s₁.leaks = []) ∧
    (∀ m, s₁.tL = some m → m ∈ s₁.leaks ∧ ∀ l ∈ s₁.leaks, l ≤ m) := by
  unfold epMgmt at hep
  split_ifs at hep with h1 h2 h3 h4
  · injection hep with hep; subst hep
    refine ⟨rfl, rfl, rfl, by simp [leak], fun m hm => ?_⟩
    simp only [leak, Option.some.injEq] at hm; subst hm
    refine ⟨by simp [leak], fun l hl => ?_⟩
    simp only [leak, List.mem_cons] at hl; exact hl.elim (fun h => h ▸ le_rfl) (hs.tL_maxOpt_le _)
  all_goals (injection hep with hep; subst hep; exact ⟨rfl, rfl, rfl, hs.tL_none, hs.tL_some⟩)

theorem doomed_of_leakDoom_epMgmt (hs : S9 s es sc) (hwin : es.g.win = false) {qep : ℕ} {P : Party}
    {bad : Bool} {s₁ : GSv} (hep : es.g.epMgmt (2 + Δcka) qep P bad = some s₁)
    (hld : (Policy.mk true tL tStar).leakDoom es.g s₁ = true)
    (st' : PS) (m : M) (c : Header T × E) (isChall : Bool) :
    DoomedAuth tL tStar
      ((realGS sc s₁).record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall) := by
  obtain ⟨hwin1, htr1, _, htL1, htL2⟩ := hs.epMgmt_tL_inv hep; rw [hwin] at hwin1
  rcases Bool.or_eq_true _ _ |>.mp hld with h1 | h2
  · exact Or.inl (by simpa [Doomed1, record, realGS] using h1)
  · right; left; simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨l, hl, htle⟩, hlt⟩
    cases hstL : s₁.tL with
    | none => rw [htL1 hstL] at hl; nomatch hl
    | some m' =>
      have hm' : tStar ≤ m' := le_trans htle ((htL2 m' hstL).2 l hl)
      refine ⟨by simp [record, realGS, hwin1], ⟨m', by simp [record, realGS, hstL], hm'⟩, fun r' hr' hrt => ?_⟩
      simp only [record, List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · dsimp only at hrt
        have hsafe : (realGS sc s₁).safeCh (2 + Δcka) P = false := by
          simp only [safeCh, realGS, hstL, hrt, healedBy, decide_eq_false_iff_not]; omega
        simp [record, hsafe]
      · simp only [realGS, htr1] at hr'; exact False.elim (hs.trans_not_at_tStar hlt hr' hrt)

theorem doomed_of_corr_doom (hs : S9 s es sc) (hwin : es.g.win = false) {P : Party}
    (hd : ((Policy.mk true tL tStar).leakDoom es.g (es.g.afterCorr P) ||
      (Policy.mk true tL tStar).corrDoom es.g P) = true) :
    DoomedAuth tL tStar (s.afterCorr P) := by
  rcases Bool.or_eq_true _ _ |>.mp hd with hld | hcd
  · rcases Bool.or_eq_true _ _ |>.mp hld with h1 | h2
    · left; rw [hs.s_eq]; simpa [Doomed1, afterCorr, leak, realGS] using h1
    · right; left; simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h2
      rcases h2 with ⟨⟨l, hl, htle⟩, hlt⟩; rw [hs.s_eq]
      let m' := maxOpt es.g.tL (maxEp es.g)
      have hm' : tStar ≤ m' := by
        simp only [afterCorr, leak, List.mem_cons] at hl
        exact hl.elim (fun h => by rw [h] at htle; exact htle) (fun hl => le_trans htle (hs.tL_maxOpt_le _ hl))
      refine ⟨by simp [afterCorr, leak, realGS, hwin], ⟨m', by simp [afterCorr, leak, realGS, m'], hm'⟩,
        fun r' hr' hrt => False.elim (hs.trans_not_at_tStar hlt hr' hrt)⟩
  · right; right; left; rw [hs.s_eq]; unfold Doomed3
    simp only [afterCorr, leak, realGS, List.any_cons, Bool.or_eq_true]
    exact Or.inl (by simpa [Policy.corrDoom] using hcd)

theorem allowCorr_of_corr (hs : S9 s es sc) {l : ℕ} (htL : tL = some l) {P : Party}
    (hloc : es.g.epoch P < l + 2 + Δcka)
    (hld : (Policy.mk true tL tStar).leakDoom es.g (es.g.afterCorr P) = false)
    (hcd : (Policy.mk true tL tStar).corrDoom es.g P = false) :
    sc.allowCorr (l + 2) = true := by
  unfold CKA.GameState.allowCorr; rw [decide_eq_true_eq]
  have hscA := hs.sc_epoch l htL .A; have hscB := hs.sc_epoch l htL .B
  suffices hmax : maxEp es.g ≤ l by omega
  by_contra hgt
  have hm'_eq : maxOpt es.g.tL (maxEp es.g) = maxEp es.g :=
    le_antisymm (by have := hs.maxOpt_le_max (maxEp es.g); omega) (le_maxOpt_right _ _)
  have hld1 : ¬(l < maxEp es.g ∧ maxEp es.g < tStar) := by
    intro ⟨h1, h2⟩; unfold Policy.leakDoom at hld; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hld
    have h3 := hld.1 (maxOpt es.g.tL (maxEp es.g)) (by simp [afterCorr, leak])
    rw [hm'_eq] at h3; simp [htL, ltOpt, h1, h2] at h3
  have hvg := hs.valid
  simp only [lastLeakGuessAdmissible, htL, healedBy, Bool.and_eq_true, decide_eq_true_eq] at hvg
  have hle_other := hs.epoch_le P.other; rw [Party.other_other] at hle_other
  have htStar_eq : es.g.epoch P + 1 = tStar ∧ es.g.epoch P.other = tStar ∧ l < es.g.epoch P := by
    cases P <;> simp [Party.other] at hle_other hgt hld1 ⊢ <;> omega
  have hsnd_other : P.other.sendsIn tStar = true :=
    htStar_eq.2.1 ▸ hs.epoch_step_sends P.other (by rw [Party.other_other, htStar_eq.1, htStar_eq.2.1])
  have hrcv : P = Party.receiverOf tStar := eq_receiverOf_of_sendsIn_false (by
    have h := sendsIn_other P.other tStar; rw [Party.other_other, hsnd_other] at h; exact h)
  unfold Policy.corrDoom at hcd; rw [← hrcv] at hcd; simp [htL, ltOpt, htStar_eq.2.2] at hcd

theorem doomed4_of_sendBad_gt (hs : S9 s es sc) {l qep : ℕ} (htL : tL = some l) {P : Party}
    (hloc : es.g.epoch P < l + 2 + Δcka) (hsend : P.sendsIn (es.g.epoch P + 1) = true)
    {s₁ : GSv} (hep : es.g.epMgmt (2 + Δcka) qep P true = some s₁)
    (hld : (Policy.mk true tL tStar).leakDoom es.g s₁ = false) (hgt : l < es.g.epoch P + 1)
    (st' : PS) (m : M) (c : Header T × E) (isChall : Bool) :
    DoomedAuth tL tStar
      ((realGS sc s₁).record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall) := by
  have heq := hs.epoch_eq_of_sendsIn_succ hsend
  have hvg := hs.valid
  simp only [lastLeakGuessAdmissible, htL, healedBy, Bool.and_eq_true, decide_eq_true_eq] at hvg
  have hq : ¬qep < es.g.epoch P + 1 := fun hq => by simp [epMgmt, hsend, hq] at hep
  have hsafe : es.g.safeCh (2 + Δcka) P = true := by
    by_contra hnsafe; simp only [Bool.not_eq_true] at hnsafe
    simp only [epMgmt, hsend, hq, hnsafe, Bool.not_false, Bool.and_self, ↓reduceIte,
      Option.some.injEq] at hep; subst hep
    have hm'_ge := le_maxOpt_right es.g.tL (es.g.epoch P + 1)
    unfold Policy.leakDoom at hld; rw [Bool.or_eq_false_iff] at hld
    by_cases hlt : maxOpt es.g.tL (es.g.epoch P + 1) < tStar
    · have h1' := List.any_eq_false.mp hld.1 (maxOpt es.g.tL (es.g.epoch P + 1)) (by simp [leak])
      simp [htL, ltOpt, show l < maxOpt es.g.tL (es.g.epoch P + 1) by omega, hlt] at h1'
    · have h3 : es.g.epoch (Party.senderOf tStar) < tStar := by
        cases P <;> cases Party.senderOf tStar <;> simp [Party.other] at heq ⊢ <;> omega
      have h2 := hld.2; simp only [h3, decide_true, Bool.and_true, List.any_eq_false] at h2
      have h2' := h2 (maxOpt es.g.tL (es.g.epoch P + 1)) (by simp [leak]); rw [decide_eq_true_eq] at h2'; omega
  have hnl : l ∉ es.g.leaks := fun hmem => by
    obtain ⟨m₀, hstL, hle⟩ := hs.leaks_some hmem
    unfold safeCh at hsafe; simp only [hstL, healedBy, decide_eq_true_eq] at hsafe; omega
  simp only [epMgmt, hsend, hq, hsafe, Bool.not_true, Bool.and_false, ↓reduceIte,
    Option.some.injEq] at hep; subst hep
  refine Or.inr (Or.inr (Or.inr ⟨l, htL, hnl, ?_, ?_⟩)) <;>
    (cases P <;> simp [record, realGS, Party.other] at heq ⊢ <;> omega)

theorem sync9_corr (hs : S9 s es sc) (P : Party) :
    S9 (s.afterCorr P) { es with g := es.g.afterCorr P } sc :=
  { hs with
    s_eq := by rw [hs.s_eq]; rfl
    tL_none := by simp [afterCorr, leak]
    tL_some := fun m hm => by
      simp only [afterCorr, leak, Option.some.injEq] at hm; subst hm
      refine ⟨by simp [afterCorr, leak], fun l hl => ?_⟩
      simp only [afterCorr, leak, List.mem_cons] at hl
      exact hl.elim (fun h => h ▸ le_rfl) (hs.tL_maxOpt_le _)
    leaks_ub := fun l hl => by
      simp only [afterCorr, leak, List.mem_cons] at hl ⊢
      exact hl.elim (fun h => h ▸ by have := hs.maxOpt_le_max (maxEp es.g); omega)
        (hs.leaks_ub l)
    comp_unhealed := fun pos hpos => by
      simp only [afterCorr, leak, List.mem_append, List.mem_map, List.mem_filter] at hpos
      rcases hpos with ⟨r, ⟨hr, _⟩, rfl⟩ | hpos
      · have hinv := hs.trans_inv r hr
        have hmax : es.g.epoch r.pos.sender ≤ maxEp es.g := by cases r.pos.sender <;> simp
        have := le_maxOpt_right es.g.tL (maxEp es.g)
        simp only [afterCorr, leak, healedBy, decide_eq_false_iff_not]; omega
      · exact hs.unhealed_maxOpt _ hpos }

private theorem of_same_epoch (hs : S9 s es sc) (P : Party) (vS' : Option SS) (vR' : ℕ → Option RS)
    {s' : GS} {g' : GSv} (hs_eq : s' = realGS sc g') (hb : g'.b = es.g.b)
    (hep : g'.epoch = es.g.epoch) (htL : g'.tL = es.g.tL) (hleaks : g'.leaks = es.g.leaks)
    (hst_v : g'.st = update es.g.st P { es.g.st P with vS := vS', vR := vR' })
    (hst_r : s'.st = update s.st P { s.st P with vS := vS', vR := vR' })
    (hcomp : ∀ pos ∈ g'.comp, healedBy g'.tL (2 + Δcka) pos.epoch = false)
    (htrans : ∀ r ∈ g'.trans, r.ct.1.1 = r.pos.epoch ∧ r.pos.sender.sendsIn r.pos.epoch = true ∧
      r.pos.epoch ≤ g'.epoch r.pos.sender ∧
      (r.pos.epoch = g'.epoch r.pos.sender → r.ct.1.2 = (g'.st r.pos.sender).curCkaMsg)) :
    S9 s' { es with g := g' } sc := by
  have hγ : ∀ Q, (s'.st Q).γ = (s.st Q).γ := fun Q => by by_cases hQP : Q = P <;> simp [hst_r, hQP]
  have hT : ∀ Q, (g'.st Q).curCkaMsg = (es.g.st Q).curCkaMsg := fun Q => by by_cases hQP : Q = P <;> simp [hst_v, hQP]
  exact
    { hs with
      s_eq := hs_eq, b_eq := hb.trans hs.b_eq
      st_id := by qupd P [hst_v, hs.st_id]
      st_tcur := by qupd P [hep, hst_v, hs.st_tcur]
      γ_eq := by qupd P [hep, hst_v, hst_r, hs.γ_eq]
      sc_epoch := fun l ht Q => by simpa [hep] using hs.sc_epoch l ht Q
      tL_none := by simpa [htL, hleaks] using hs.tL_none
      tL_some := by simpa [htL, hleaks] using hs.tL_some
      leaks_ub := by simpa [hep, hleaks] using hs.leaks_ub
      comp_unhealed := hcomp, epoch_le := by simpa [hep] using hs.epoch_le
      epoch_step_sends := by simpa [hep] using hs.epoch_step_sends
      trans_inv := htrans, cache_gt := by simpa [hep] using hs.cache_gt
      cka_eq := fun Q h1 h2 rs => by rw [hep] at h1 h2; rw [hγ Q, hγ Q.other]; exact hs.cka_eq Q h1 h2 rs
      cka_step := fun Q h1 => by
        rw [hep] at h1 ⊢; rw [hT Q.other, hγ Q, hγ Q.other]; exact hs.cka_step Q h1 }

theorem sync9_send_same (hs : S9 s es sc) {P : Party}
    (hnsend : P.sendsIn (es.g.epoch P + 1) = false) (vS' : Option SS) (m : M) (e : E)
    (isChall : Bool) :
    let h : Header T := (es.g.epoch P, (es.g.st P).curCkaMsg)
    let st_v' := { es.g.st P with vS := vS' }
    let st_r' := { s.st P with vS := vS' }
    let rec_P : Rec := ⟨⟨P, es.g.epoch P, es.g.idx P + 1⟩, m, (h, e)⟩
    S9 (s.record (2 + Δcka) P st_r' rec_P isChall)
      { es with g := es.g.record (2 + Δcka) P st_v' rec_P isChall } sc := by
  intro h st_v' st_r' rec_P
  have hsendP : P.sendsIn (es.g.epoch P) = true := by
    have h1 := sendsIn_succ P (es.g.epoch P); rw [hnsend] at h1
    cases hP : P.sendsIn (es.g.epoch P) <;> simp [hP] at h1 ⊢
  refine hs.of_same_epoch P vS' (es.g.st P).vR ?_ rfl rfl rfl rfl rfl
    (by simp [record, hs.s_eq, realGS, realVP, st_r']) ?_ ?_
  · rw [hs.s_eq]; simp only [record, realGS]; congr 1; funext Q
    by_cases hQP : Q = P <;> simp [update, hQP, realVP, realGS, st_v', st_r', hs.s_eq]
  · intro pos hpos; simp only [record] at hpos ⊢
    split_ifs at hpos with hsafe
    · exact hs.comp_unhealed pos hpos
    · simp only [List.mem_cons] at hpos
      exact hpos.elim (fun h => h ▸ by simpa [safeCh] using hsafe) (hs.comp_unhealed pos)
  · intro r hr; simp only [record, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨rfl, hsendP, le_rfl, fun _ => by simp [record, update, st_v', rec_P, h]⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hs.trans_inv r hr
      exact ⟨h1, h2, h3, fun heq => by
        rw [h4 heq]; by_cases hQP : r.pos.sender = P <;> simp [record, update, hQP, st_v']⟩

theorem sync9_send_new (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (hs : S9 s es sc) {qep : ℕ} {P : Party} {bad : Bool}
    (hsend : P.sendsIn (es.g.epoch P + 1) = true) {s₁ : GSv}
    (hep : es.g.epMgmt (2 + Δcka) qep P bad = some s₁) (coins : CCoins) (m : M) (isChall : Bool) :
    let t := es.g.epoch P + 1
    let c_cka := cka.send (s.st P).γ coins
    let p := prng.up (es.g.st P).root c_cka.2.2
    let ss := fs.initSender p.2
    let h : Header T := (t, some c_cka.2.1)
    let out_fs := fs.send ss h m
    let γv' : Option Γ := if isLocal tL Δcka t then some c_cka.1 else none
    let st_v' : PSv :=
      { es.g.st P with tcur := t, γ := γv', curCkaMsg := some c_cka.2.1, root := p.1, vS := some out_fs.1 }
    let st_r' : PS :=
      { s.st P with tcur := t, γ := c_cka.1, curCkaMsg := some c_cka.2.1, root := p.1, vS := some out_fs.1 }
    let rec_P : Rec := ⟨⟨P, t, 1⟩, m, (h, out_fs.2)⟩
    let h' : CKAState T I := { cache := update es.h.cache t (some (c_cka.2.1, c_cka.2.2)) }
    let sc' : SC := if isLocal tL Δcka (es.g.epoch P) then sc else sc.afterSend P c_cka.1 c_cka.2.1
    S9 ((realGS sc s₁).record (2 + Δcka) P st_r' rec_P isChall)
      { es with g := s₁.record (2 + Δcka) P st_v' rec_P isChall, h := h' } sc' := by
  intro t c_cka p ss h out_fs γv' st_v' st_r' rec_P h' sc'
  have heq := hs.epoch_eq_of_sendsIn_succ hsend
  have hq : ¬qep < es.g.epoch P + 1 := fun hq => by simp [epMgmt, hsend, hq] at hep
  obtain ⟨_, htr1, hcomp1, htL1, htL2⟩ := hs.epMgmt_tL_inv hep
  have ⟨hs₁_epoch, hs₁_st, hs₁_b, hs₁_leaks, hs₁_unhealed⟩ :
      s₁.epoch = update es.g.epoch P t ∧ s₁.st = es.g.st ∧ s₁.b = es.g.b ∧
      (∀ l ∈ s₁.leaks, l ≤ max (maxEp es.g) t) ∧
      (∀ pos ∈ es.g.comp, healedBy s₁.tL (2 + Δcka) pos.epoch = false) := by
    by_cases h3 : (bad && !(es.g.safeCh (2 + Δcka) P)) = true
    · simp only [epMgmt, hsend, hq, h3, ↓reduceIte, Option.some.injEq] at hep; subst hep
      refine ⟨rfl, rfl, rfl, fun l hl => ?_, fun pos hpos => hs.unhealed_maxOpt t hpos⟩
      simp only [leak, List.mem_cons] at hl
      exact hl.elim (fun h => h ▸ hs.maxOpt_le_max t) (fun hl => le_trans (hs.leaks_ub l hl) (Nat.le_max_left _ _))
    · simp only [Bool.not_eq_true] at h3; simp [epMgmt, hsend, hq, h3] at hep; subst hep
      exact ⟨rfl, rfl, rfl, fun l hl => le_trans (hs.leaks_ub l hl) (Nat.le_max_left _ _), hs.comp_unhealed⟩
  exact
    { hs with
      s_eq := by
        simp only [record, realGS, hs₁_st]; congr 1; funext Q
        simpa [sc', hs.s_eq, realGS] using
          (hs.realVP_step_eq P st_v' st_r' (sc.afterSend P c_cka.1 c_cka.2.1) c_cka.1
            (by simp [CKA.GameState.afterSend]) (fun Q hQP => by simp [CKA.GameState.afterSend, hQP])
            rfl (by simp [st_v', st_r', hs.s_eq, realGS, realVP]) Q).symm
      b_eq := by simp [record, hs₁_b, hs.b_eq]
      sc_b := by dsimp only [sc']; split_ifs <;> simp [CKA.GameState.afterSend, hs.sc_b]
      st_id := by qupd P [record, update, hs₁_st, st_v', hs.st_id]
      st_tcur := by qupd P [record, hs₁_epoch, update, hs₁_st, st_v', t, hs.st_tcur]
      γ_eq := by qupd P [record, hs₁_epoch, update, hs₁_st, st_v', st_r', γv', t, hs.γ_eq, hs.s_eq, realGS]
      sc_epoch := fun l htL Q => by
        simpa [record, hs₁_epoch, sc', t] using
          hs.sc_epoch_step_eq htL P (sc.afterSend P c_cka.1 c_cka.2.1)
            (by simp [CKA.GameState.afterSend]) (fun Q hQP => by simp [CKA.GameState.afterSend, hQP]) Q
      tL_none := htL1, tL_some := htL2
      leaks_ub := fun l hl => by
        simp only [record, hs₁_epoch] at hl ⊢
        have := hs₁_leaks l hl; cases P <;> simp [update, Party.other, t] at heq ⊢ <;> omega
      comp_unhealed := fun pos hpos => by
        simp only [record, hcomp1] at hpos ⊢
        split_ifs at hpos with hsafe
        · exact hs₁_unhealed pos hpos
        · simp only [List.mem_cons] at hpos
          exact hpos.elim (fun h => h ▸ by simpa [safeCh, realGS, hs₁_epoch, update_self, rec_P] using hsafe)
            (hs₁_unhealed pos)
      epoch_le := fun Q => by
        simp only [record, hs₁_epoch]; cases P <;> cases Q <;> simp [update, Party.other, t] at heq ⊢ <;> omega
      epoch_step_sends := fun Q hstep => by
        simp only [record, hs₁_epoch] at hstep ⊢
        by_cases hQP : Q = P
        · subst Q; simpa [update, t] using hsend
        · cases P <;> cases Q <;> simp [update, Party.other, t] at hQP heq hstep <;> omega
      trans_inv := fun r hr => by
        simp only [record, htr1, hs₁_epoch, List.mem_cons] at hr ⊢
        rcases hr with rfl | hr
        · exact ⟨rfl, hsend, by simp [update, rec_P], fun _ => by simp [update, st_v', rec_P, h]⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hs.trans_inv r hr
          refine ⟨h1, h2, ?_, fun heq' => ?_⟩
          · by_cases hP : r.pos.sender = P
            · rw [hP] at h3 ⊢; simp [update, t]; omega
            · simp [update_of_ne hP, h3]
          · by_cases hP : r.pos.sender = P
            · rw [hP, update_self] at heq'; rw [hP] at h3; omega
            · rw [update_of_ne hP] at heq' ⊢; rw [hs₁_st]; exact h4 heq'
      cache_gt := fun t' ht' => by
        simp only [record, hs₁_epoch] at ht'
        have ht'_ne : t' ≠ t := by cases P <;> simp [update, Party.other, t] at heq ht' <;> omega
        have ht'_gt : maxEp es.g < t' := by
          cases P <;> simp [update, Party.other, t] at heq ht' ⊢ <;> omega
        simp [h', update_of_ne ht'_ne, hs.cache_gt t' ht'_gt]
      cka_eq := fun Q h1 => by
        simp only [record, hs₁_epoch] at h1
        cases P <;> cases Q <;> simp [update, Party.other, t] at heq h1 <;> omega
      cka_step := fun Q h1 => by
        simp only [record, hs₁_epoch] at h1 ⊢
        have hQP : Q = P.other := by cases P <;> cases Q <;> simp [update, Party.other, t] at heq h1 ⊢ <;> omega
        subst Q; simp only [Party.other_other, update_self, update_of_ne (Party.other_ne P)]
        refine ⟨c_cka.2.1, c_cka.2.2, by simp [h'], by simp [st_v'], fun l htL htle => ?_, ?_, fun rs => ?_⟩
        · have hloc : isLocal tL Δcka (es.g.epoch P) = false := by
            simp only [isLocal, htL, decide_eq_false_iff_not, t] at htle ⊢; omega
          simp [sc', hloc, CKA.GameState.afterSend]
        · simpa [hs.s_eq, realGS, hs₁_st, c_cka] using (hs.cka_eq P heq hsend [coins]).1.symm
        · simpa [hs.s_eq, realGS, hs₁_st, st_r', c_cka] using (hs.cka_eq P heq hsend (coins :: rs)).2 }

theorem sync9_win (hs : S9 s es sc) (w : Bool) :
    S9 { s with win := w } { es with g := { es.g with win := w } } sc :=
  { hs with s_eq := by rw [hs.s_eq]; rfl }

theorem sync9_accept_same (hs : S9 s es sc) {P : Party}
    (vR' : ℕ → Option RS) {pos : Pos} (hpos_le : pos.epoch ≤ es.g.epoch P) :
    let st_v' := { es.g.st P with vR := vR' }
    let st_r' := { s.st P with vR := vR' }
    S9 (s.accept P st_r' pos) { es with g := es.g.accept P st_v' pos } sc := by
  intro st_v' st_r'
  have hep_eq : (es.g.accept P st_v' pos).epoch = es.g.epoch := by
    funext Q; by_cases hQP : Q = P <;> simp [accept, delete, update, hQP, Nat.max_eq_left hpos_le]
  refine hs.of_same_epoch P (es.g.st P).vS vR' ?_ rfl hep_eq rfl rfl rfl
    (by simp [accept, delete, hs.s_eq, realGS, realVP, st_r'])
    (fun pos' hpos' => by simp only [accept, delete, List.mem_filter] at hpos' ⊢; exact hs.comp_unhealed pos' hpos'.1)
    (fun r hr => by
      rw [hep_eq]; simp only [accept, delete, List.mem_filter] at hr
      obtain ⟨h1, h2, h3, h4⟩ := hs.trans_inv r hr.1
      exact ⟨h1, h2, h3, fun heq => by
        rw [h4 heq]; by_cases hQP : r.pos.sender = P <;> simp [accept, delete, update, hQP, st_v']⟩)
  rw [hs.s_eq]; simp only [accept, delete, realGS]; congr 1; funext Q
  by_cases hQP : Q = P <;> simp [update, hQP, realVP, realGS, st_v', st_r', hs.s_eq]

theorem sync9_accept_new (hs : S9 s es sc) {P : Party} (σ' : Sig) (vR' : ℕ → Option RS)
    {pos : Pos} (ht : pos.epoch = es.g.epoch P + 1) (heq_other : es.g.epoch P + 1 = es.g.epoch P.other)
    (hnsend : P.sendsIn pos.epoch = false) (T_t : T)
    (hagr_step : ∀ rs, cka.AgreesFrom (cka.receive (s.st P).γ T_t).1 (s.st P.other).γ rs) :
    let t := pos.epoch
    let γ_r' := (cka.receive (s.st P).γ T_t).1
    let γ_v' : Option Γ := if isLocal tL Δcka t then some γ_r' else none
    let st_v' : PSv := { es.g.st P with tcur := t, γ := γ_v', root := σ', vR := vR' }
    let st_r' : PS := { s.st P with tcur := t, γ := γ_r', root := σ', vR := vR' }
    let sc' : SC := if isLocal tL Δcka (es.g.epoch P) then sc else sc.afterReceive P γ_r'
    S9 (s.accept P st_r' pos) { es with g := es.g.accept P st_v' pos } sc' := by
  intro t γ_r' γ_v' st_v' st_r' sc'
  have hmax_t : max (es.g.epoch P) pos.epoch = es.g.epoch P + 1 := by omega
  have hep_upd : (es.g.accept P st_v' pos).epoch = update es.g.epoch P (es.g.epoch P + 1) := by
    simp [accept, delete, hmax_t]
  have hep_const : ∀ Q, (es.g.accept P st_v' pos).epoch Q = t := fun Q => by
    rw [hep_upd]; by_cases hQP : Q = P
    · subst Q; simp [t, ht]
    · rw [update_of_ne hQP, ne_eq_other hQP]; simp [t, ← heq_other, ht]
  have hmax_eq : max ((es.g.accept P st_v' pos).epoch .A) ((es.g.accept P st_v' pos).epoch .B) =
      maxEp es.g := by
    rw [hep_const .A, hep_const .B]; cases P <;> simp [Party.other, t] at ht heq_other ⊢ <;> omega
  exact
    { hs with
      s_eq := by
        simp only [accept, delete, realGS, hs.s_eq]; congr 1; funext Q
        simpa [sc', hs.s_eq, realGS] using
          (hs.realVP_step_eq P st_v' st_r' (sc.afterReceive P γ_r') γ_r'
            (by simp [CKA.GameState.afterReceive]) (fun Q hQP => by simp [CKA.GameState.afterReceive, hQP])
            (by simp [st_v', γ_v', t, ht]) (by simp [st_v', st_r', hs.s_eq, realGS, realVP]) Q).symm
      sc_b := by dsimp only [sc']; split_ifs <;> simp [CKA.GameState.afterReceive, hs.sc_b]
      st_id := by qupd P [accept, delete, update, st_v', hs.st_id]
      st_tcur := fun Q => by
        rw [hep_const Q]; by_cases hQP : Q = P
        · subst Q; simp [accept, delete, update, st_v']
        · simp [accept, delete, update_of_ne hQP, ne_eq_other hQP, Party.other_ne, hs.st_tcur, t, ← heq_other, ht]
      γ_eq := fun Q => by
        rw [hep_const Q]; by_cases hQP : Q = P
        · subst Q; simp [accept, delete, update, st_v', st_r', γ_v']
        · simp [accept, delete, update_of_ne hQP, ne_eq_other hQP, Party.other_ne, hs.γ_eq,
            show es.g.epoch P.other = t by dsimp only [t]; omega]
      sc_epoch := fun l htL Q => by
        simpa [hep_upd, sc'] using
          hs.sc_epoch_step_eq htL P (sc.afterReceive P γ_r')
            (by simp [CKA.GameState.afterReceive]) (fun Q hQP => by simp [CKA.GameState.afterReceive, hQP]) Q
      leaks_ub := fun l hl => hmax_eq ▸ hs.leaks_ub l hl
      comp_unhealed := fun pos' hpos' => by
        simp only [accept, delete, List.mem_filter] at hpos' ⊢; exact hs.comp_unhealed pos' hpos'.1
      epoch_le := fun Q => by rw [hep_const Q, hep_const Q.other]; omega
      epoch_step_sends := fun Q hstep => by rw [hep_const Q, hep_const Q.other] at hstep; omega
      trans_inv := fun r hr => by
        simp only [accept, delete, List.mem_filter] at hr
        obtain ⟨h1, h2, h3, h4⟩ := hs.trans_inv r hr.1; rw [hep_const r.pos.sender]
        refine ⟨h1, h2, ?_, fun heq' => ?_⟩
        · by_cases hQP : r.pos.sender = P
          · rw [hQP] at h3; dsimp only [t]; omega
          · rw [ne_eq_other hQP] at h3; dsimp only [t]; omega
        · by_cases hQP : r.pos.sender = P
          · rw [hQP] at h3; dsimp only [t] at heq'; omega
          · simp only [accept, delete, update_of_ne hQP]
            exact h4 (by rw [ne_eq_other hQP]; dsimp only [t] at heq'; omega)
      cache_gt := fun t' ht' => hs.cache_gt t' (hmax_eq ▸ ht')
      cka_eq := fun Q _ h2 rs => by
        rw [hep_const Q] at h2
        have hQP : Q = P := (eq_senderOf_of_sendsIn h2).trans
          (eq_senderOf_of_sendsIn (by rw [sendsIn_succ, hnsend]; rfl)).symm
        subst Q; simp only [accept, delete, update_self, update_of_ne (Party.other_ne P), st_r']
        exact hagr_step rs
      cka_step := fun Q h1 => by rw [hep_const Q, hep_const Q.other] at h1; omega }

theorem sync9_init (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (hc : cka.Correct) (hvg : lastLeakGuessAdmissible (2 + Δcka) tL tStar = true)
    (kr : KR) (kc : KC) :
    let out := prng.up (prng.init kr) lam
    let γv : PSv × PSv :=
      mkParties (match tL with | none => some (cka.initA kc) | some _ => none)
        (match tL with | none => some (cka.initB kc) | some _ => none)
        out.1 (fs.initSender out.2) (fs.initReceiver out.2)
    let g₀ : Ctx (Option Γ) T Sig SS RS M E :=
      { st := fun P => match P with | .A => γv.1 | .B => γv.2, b := false }
    S9 (initState (scheme cka prng fs lam) (kr, kc) false) { g := g₀, h := {} }
      (CKA.initState cka kc false) := by
  intro out γv g₀
  exact
    { valid := hvg
      s_eq := by simp only [initState, scheme, realGS, g₀]; congr 1; funext P; cases P <;> cases tL <;> rfl
      no_abort := rfl, b_eq := rfl, sc_b := rfl
      st_id := fun P => by cases P <;> rfl
      st_tcur := fun P => by cases P <;> rfl
      γ_eq := fun P => by dsimp only [g₀, γv, mkParties, initState, scheme, initParty]; cases P <;> cases tL <;> simp [isLocal]
      sc_epoch := fun _ _ P => by cases P <;> rfl
      tL_none := fun _ => rfl
      tL_some := fun _ hm => by nomatch hm
      leaks_ub := fun _ hl => by nomatch hl
      comp_unhealed := fun _ hpos => by nomatch hpos
      epoch_le := fun _ => by dsimp [g₀]; omega
      epoch_step_sends := fun _ h => by nomatch h
      trans_inv := fun _ hr => by nomatch hr
      cache_gt := fun _ _ => rfl
      cka_eq := fun P _ hsend rs => by cases P; exact hc kc rs; nomatch hsend
      cka_step := fun _ h => by nomatch h }

end Sync9

end Sync9

end CryptoGames.SM.Construction.AuthL9
