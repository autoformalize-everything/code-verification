/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import

/-!
# Query-Trace Emulation (`Emul`): Transferring Query Bounds Between Programs

`Emul skip r oa' oa` states that target `oa'` is emulated by source `oa` up to `skip`-queries with
result relation `r`. `Emul.isQueryBoundP` transfers any source `IsQueryBoundP` bound disjoint from
`skip` to the target. Also defines structural program relations `CRel` and `CElim`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Comp Ops Iface GameCodec handlerImpl CostedReduction findML anyML
  TwoStageCostedReduction Mid)

namespace Computational.Proofs.ReductionDsl.QueryEmul

section Generic

variable {ι : Type} {spec : OracleSpec.{0} ι}

/-- Trace emulation of target `oa'` by source `oa` up to `skip`-queries, with result relation `r`. -/
inductive Emul (skip : ι → Prop) {α' α : Type} (r : α' → α → Prop) :
    OracleComp spec α' → OracleComp spec α → Prop
  | pure {a' : α'} {a : α} : r a' a →
      Emul skip r (Pure.pure a' : OracleComp spec α') (Pure.pure a : OracleComp spec α)
  | both (t : ι) {k' : spec t → OracleComp spec α'} {k : spec t → OracleComp spec α} :
      (∀ u, Emul skip r (k' u) (k u)) →
      Emul skip r (liftM (spec.query t) >>= k') (liftM (spec.query t) >>= k)
  | left (t : ι) (hs : skip t) {k' : spec t → OracleComp spec α'} {oa : OracleComp spec α} :
      (∀ u, Emul skip r (k' u) oa) → Emul skip r (liftM (spec.query t) >>= k') oa
  | right (t : ι) (hs : skip t) {oa' : OracleComp spec α'} {k : spec t → OracleComp spec α}
      (u : spec t) : Emul skip r oa' (k u) → Emul skip r oa' (liftM (spec.query t) >>= k)

namespace Emul

variable {skip : ι → Prop}

/-- A source bound on `p`-queries is a target bound, for every `p` disjoint from `skip`. -/
theorem isQueryBoundP {α' α : Type} {r : α' → α → Prop} {oa' : OracleComp spec α'}
    {oa : OracleComp spec α} (h : Emul skip r oa' oa) (p : ι → Prop) [DecidablePred p]
    (hdisj : ∀ t, skip t → ¬ p t) {n : ℕ} (hb : IsQueryBoundP oa p n) :
    IsQueryBoundP oa' p n := by
  induction h generalizing n with
  | pure _ => trivial
  | both t _ ih => rw [isQueryBoundP_query_bind_iff] at hb ⊢; exact ⟨hb.1, fun u => ih u (hb.2 u)⟩
  | left t hs _ ih =>
    have hp := hdisj t hs
    rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl hp, fun u => by simpa [hp] using ih u hb⟩
  | right t hs u _ ih =>
    have hp := hdisj t hs
    rw [isQueryBoundP_query_bind_iff] at hb; exact ih (by simpa [hp] using hb.2 u)

theorem mono {α' α : Type} {r s : α' → α → Prop} {oa' : OracleComp spec α'}
    {oa : OracleComp spec α} (h : Emul skip r oa' oa) (hrs : ∀ a' a, r a' a → s a' a) :
    Emul skip s oa' oa := by
  induction h with
  | pure hr => exact .pure (hrs _ _ hr)
  | both t _ ih => exact .both t ih
  | left t hs _ ih => exact .left t hs ih
  | right t hs u _ ih => exact .right t hs u ih

theorem bind {α' α β' β : Type} {r : α' → α → Prop} {s : β' → β → Prop}
    {oa' : OracleComp spec α'} {oa : OracleComp spec α}
    {f' : α' → OracleComp spec β'} {f : α → OracleComp spec β}
    (h : Emul skip r oa' oa) (hf : ∀ a' a, r a' a → Emul skip s (f' a') (f a)) :
    Emul skip s (oa' >>= f') (oa >>= f) := by
  induction h with
  | pure hr => simpa only [pure_bind] using hf _ _ hr
  | both t _ ih => simpa only [bind_assoc] using Emul.both t ih
  | left t hs _ ih => simpa only [bind_assoc] using Emul.left t hs ih
  | right t hs u _ ih => simpa only [bind_assoc] using Emul.right t hs u ih

theorem map {α' α β' β : Type} {r : α' → α → Prop} {s : β' → β → Prop}
    {oa' : OracleComp spec α'} {oa : OracleComp spec α} {f' : α' → β'} {f : α → β}
    (h : Emul skip r oa' oa) (hf : ∀ a' a, r a' a → s (f' a') (f a)) :
    Emul skip s (f' <$> oa') (f <$> oa) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]; exact h.bind fun _ _ hr => .pure (hf _ _ hr)

theorem refl {α : Type} {r : α → α → Prop} (hr : ∀ a, r a a) (oa : OracleComp spec α) :
    Emul skip r oa oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact .pure (hr a)
  | query_bind t _ ih => exact .both t ih

theorem rfl' {α : Type} (oa : OracleComp spec α) : Emul skip (· = ·) oa oa :=
  refl (fun _ => rfl) oa

theorem of_eq {α' α : Type} {r : α' → α → Prop} {oa₁' oa₂' : OracleComp spec α'}
    {oa₁ oa₂ : OracleComp spec α} (h : Emul skip r oa₁' oa₁) (h' : oa₁' = oa₂')
    (h₀ : oa₁ = oa₂) : Emul skip r oa₂' oa₂ := h' ▸ h₀ ▸ h

/-- Programs that only make `skip`-queries. -/
inductive SkipOnly (skip : ι → Prop) {β : Type} : OracleComp spec β → Prop
  | pure (b : β) : SkipOnly skip (Pure.pure b : OracleComp spec β)
  | query_bind (t : ι) (hs : skip t) {k : spec t → OracleComp spec β} :
      (∀ u, SkipOnly skip (k u)) → SkipOnly skip (liftM (spec.query t) >>= k)

theorem SkipOnly.map {β γ : Type} {ob : OracleComp spec β} (h : SkipOnly skip ob) (f : β → γ) :
    SkipOnly skip (f <$> ob) := by
  induction h with
  | pure b => simpa using SkipOnly.pure (skip := skip) (f b)
  | query_bind t hs _ ih => simpa [map_bind] using SkipOnly.query_bind t hs ih

theorem SkipOnly.query {β : Type} (t : ι) (hs : skip t) (f : spec t → β) :
    SkipOnly skip (f <$> (liftM (spec.query t) : OracleComp spec (spec t))) := by
  rw [map_eq_bind_pure_comp]; exact .query_bind t hs fun _ => .pure _

theorem SkipOnly.bind {β γ : Type} {ob : OracleComp spec β} {g : β → OracleComp spec γ}
    (h : SkipOnly skip ob) (hg : ∀ b, SkipOnly skip (g b)) : SkipOnly skip (ob >>= g) := by
  induction h with
  | pure b => simpa using hg b
  | query_bind t hs _ ih => simpa only [bind_assoc] using SkipOnly.query_bind t hs ih

private theorem left_bind_mem {α' α β : Type} {r : α' → α → Prop} {ob : OracleComp spec β}
    {k' : β → OracleComp spec α'} {oa : OracleComp spec α} (h₀ : SkipOnly skip ob)
    (h : ∀ b ∈ support ob, Emul skip r (k' b) oa) : Emul skip r (ob >>= k') oa := by
  induction h₀ with
  | pure b => simpa using h b (by simp)
  | query_bind t hs _ ih =>
    simpa only [bind_assoc] using Emul.left t hs fun u => ih u fun b hb =>
      h b (by rw [mem_support_bind_iff]; exact ⟨u, by simp, hb⟩)

theorem left_bind {α' α β : Type} {r : α' → α → Prop} {ob : OracleComp spec β}
    {k' : β → OracleComp spec α'} {oa : OracleComp spec α} (h₀ : SkipOnly skip ob)
    (h : ∀ b, Emul skip r (k' b) oa) : Emul skip r (ob >>= k') oa :=
  left_bind_mem h₀ fun b _ => h b

theorem right_bind {α' α β : Type} {r : α' → α → Prop} {ob : OracleComp spec β}
    {k : β → OracleComp spec α} {oa' : OracleComp spec α'} (h₀ : SkipOnly skip ob) (b : β)
    (hb : b ∈ support ob) (h : Emul skip r oa' (k b)) : Emul skip r oa' (ob >>= k) := by
  induction h₀ with
  | pure _ => simp only [support_pure, Set.mem_singleton_iff] at hb; subst hb; simpa using h
  | query_bind t hs _ ih =>
    rw [mem_support_bind_iff] at hb; obtain ⟨u, -, hu⟩ := hb
    simpa only [bind_assoc] using Emul.right t hs u (ih u hu)

theorem ite {α' α : Type} {r : α' → α → Prop} (c : Prop) [Decidable c]
    {a' b' : OracleComp spec α'} {a b : OracleComp spec α}
    (ha : c → Emul skip r a' a) (hb : ¬ c → Emul skip r b' b) :
    Emul skip r (if c then a' else b') (if c then a else b) := by
  by_cases hc : c <;> simp [hc, ha, hb]

theorem findML {β' β : Type} {rel : β' → β → Prop} {p' : β' → OracleComp spec Bool}
    {p : β → OracleComp spec Bool} (hp : ∀ x' x, rel x' x → Emul skip (· = ·) (p' x') (p x))
    {l' : List β'} {l : List β} (hl : List.Forall₂ rel l' l) :
    Emul skip (Option.Rel rel) (ReductionDsl.findML p' l') (ReductionDsl.findML p l) := by
  induction hl with
  | nil => exact .pure Option.Rel.none
  | @cons x' x _ _ hx _ ih =>
    simp only [ReductionDsl.findML]
    refine (hp x' x hx).bind fun b' _ hbb => ?_; subst hbb
    cases b' <;> simpa using (by first | exact ih | exact Emul.pure (Option.Rel.some hx))

private theorem findML_same {β : Type} {p' p : β → OracleComp spec Bool}
    (hp : ∀ x, Emul skip (· = ·) (p' x) (p x)) (l : List β) :
    Emul skip (· = ·) (ReductionDsl.findML p' l) (ReductionDsl.findML p l) :=
  (findML (rel := (· = ·)) (fun _ _ h => h ▸ hp _) (List.forall₂_same.mpr fun _ _ => rfl)).mono
    fun _ _ h => by cases h with | none => rfl | some h => exact congrArg some h

theorem anyML {β' β : Type} {rel : β' → β → Prop} {p' : β' → OracleComp spec Bool}
    {p : β → OracleComp spec Bool} (hp : ∀ x' x, rel x' x → Emul skip (· = ·) (p' x') (p x))
    {l' : List β'} {l : List β} (hl : List.Forall₂ rel l' l) :
    Emul skip (· = ·) (ReductionDsl.anyML p' l') (ReductionDsl.anyML p l) := by
  induction hl with
  | nil => exact .pure rfl
  | @cons x' x _ _ hx _ ih =>
    simp only [ReductionDsl.anyML]
    refine (hp x' x hx).bind fun b' _ hbb => ?_; subst hbb
    cases b' <;> simpa using (by first | exact ih | exact Emul.pure (r := (· = ·)) rfl)

private theorem anyML_same {β : Type} {p' p : β → OracleComp spec Bool}
    (hp : ∀ x, Emul skip (· = ·) (p' x) (p x)) (l : List β) :
    Emul skip (· = ·) (ReductionDsl.anyML p' l) (ReductionDsl.anyML p l) :=
  anyML (rel := (· = ·)) (fun _ _ h => h ▸ hp _) (List.forall₂_same.mpr fun _ _ => rfl)

theorem hoist_findML {β γ : Type} {ob : OracleComp spec γ} (h₀ : SkipOnly skip ob)
    {p' : γ → β → OracleComp spec Bool} {p : β → OracleComp spec Bool}
    (hp : ∀ b ∈ support ob, ∀ x, Emul skip (· = ·) (p' b x) (p x)) {l : γ → List β}
    {l₀ : List β} (hl : ∀ b, l b = l₀) :
    Emul skip (· = ·) (ob >>= fun b => ReductionDsl.findML (p' b) (l b)) (ReductionDsl.findML p l₀) :=
  left_bind_mem h₀ fun b hb => hl b ▸ findML_same (hp b hb) l₀

theorem hoist_anyML {β γ : Type} {ob : OracleComp spec γ} (h₀ : SkipOnly skip ob)
    {p' : γ → β → OracleComp spec Bool} {p : β → OracleComp spec Bool}
    (hp : ∀ b ∈ support ob, ∀ x, Emul skip (· = ·) (p' b x) (p x)) {l : γ → List β}
    {l₀ : List β} (hl : ∀ b, l b = l₀) :
    Emul skip (· = ·) (ob >>= fun b => ReductionDsl.anyML (p' b) (l b)) (ReductionDsl.anyML p l₀) :=
  left_bind_mem h₀ fun b hb => hl b ▸ anyML_same (hp b hb) l₀

theorem right_bind_after {β γ δ : Type} {ob : OracleComp spec γ} (h₀ : SkipOnly skip ob)
    (b : γ) (hb : b ∈ support ob) {oc : OracleComp spec β} {k' : β → OracleComp spec δ}
    {k : β → γ → OracleComp spec δ} (hk : ∀ c, Emul skip (· = ·) (k' c) (k c b)) :
    Emul skip (· = ·) (oc >>= k') (oc >>= fun c => ob >>= fun b => k c b) :=
  (rfl' oc).bind fun c _ hc => hc ▸ right_bind h₀ b hb (hk c)

def StRel {σ' σ β : Type} (Rσ : σ' → σ → Prop) (p' : β × σ') (p : β × σ) : Prop :=
  p'.1 = p.1 ∧ Rσ p'.2 p.2

theorem StRel.mk {σ' σ β : Type} {Rσ : σ' → σ → Prop} {p' : β × σ'} {p : β × σ}
    (h1 : p'.1 = p.1) (h2 : Rσ p'.2 p.2) : StRel Rσ p' p := ⟨h1, h2⟩

theorem toStRel_eq {β σ : Type} {x' x : OracleComp spec (β × σ)} (h : Emul skip (· = ·) x' x) :
    Emul skip (StRel (· = ·)) x' x :=
  h.mono fun _ _ hp => hp ▸ ⟨rfl, rfl⟩

theorem simulateQ_run {ι₀ : Type} {spec₀ : OracleSpec.{0} ι₀} {σ' σ : Type}
    (impl' : QueryImpl spec₀ (StateT σ' (OracleComp spec)))
    (impl : QueryImpl spec₀ (StateT σ (OracleComp spec))) (Rσ : σ' → σ → Prop)
    (hstep : ∀ t s' s, Rσ s' s → Emul skip (StRel Rσ) ((impl' t).run s') ((impl t).run s))
    {α : Type} (oa : OracleComp spec₀ α) :
    ∀ s' s, Rσ s' s →
      Emul skip (StRel Rσ) ((simulateQ impl' oa).run s') ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s' s hs
    simpa [simulateQ_pure, StateT.run_pure] using
      Emul.pure (skip := skip) (r := StRel Rσ) (a' := (a, s')) (a := (a, s)) ⟨rfl, hs⟩
  | query_bind t _ ih =>
    intro s' s hs
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      monadLift_self, StateT.run_bind]
    exact (hstep t s' s hs).bind fun p' p ⟨h1, h2⟩ => by simpa [h1] using ih p.1 p'.2 p.2 h2

theorem simulateQ {ι₂ : Type} {spec₂ : OracleSpec.{0} ι₂} (ψ : QueryImpl spec (OracleComp spec₂))
    {skip₂ : ι₂ → Prop} (hSkip : ∀ t, skip t → SkipOnly skip₂ (ψ t))
    (hReach : ∀ t, skip t → ∀ u, u ∈ support (ψ t))
    {α' α : Type} {r : α' → α → Prop} {oa' : OracleComp spec α'} {oa : OracleComp spec α}
    (h : Emul skip r oa' oa) : Emul skip₂ r (simulateQ ψ oa') (simulateQ ψ oa) := by
  induction h with
  | pure hr => simpa using Emul.pure (skip := skip₂) hr
  | both t _ ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, monadLift_self]
    exact (rfl' (ψ t)).bind fun u' _ hu => hu ▸ ih u'
  | left t hs _ ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, monadLift_self]
    exact left_bind (hSkip t hs) ih
  | right t hs u _ ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, monadLift_self]
    exact right_bind (hSkip t hs) u (hReach t hs u) ih

end Emul

end Generic

section Costed

variable {S : Sig} {ι : Type} {T : OracleSpec.{0} ι} {κ : Type} {G : OracleSpec.{0} κ}
  {C : GameCodec S G} {rIn aIn aOut out : Ty S}

inductive MidRel {α π' π σ' σ χ : Type} (Rπ : π' → π → Prop) (Rσ : σ' → σ → Prop) :
    Mid G α π' σ' χ → Mid G α π σ χ → Prop
  | done (a : α) {s' : σ'} {s : σ} : Rσ s' s → MidRel Rπ Rσ (.done a s') (.done a s)
  | paused (t : κ) (c : χ) {p' : π'} {p : π} {s' : σ'} {s : σ}
      (k : G t → OracleComp (unifSpec + G) α) :
      Rπ p' p → Rσ s' s → MidRel Rπ Rσ (.paused t c p' s' k) (.paused t c p s k)

def PreRel {β χ π' π σ' σ : Type} (Rπ : π' → π → Prop) (Rσ : σ' → σ → Prop) :
    (β × σ') ⊕ (χ × π' × σ') → (β × σ) ⊕ (χ × π × σ) → Prop :=
  Sum.LiftRel (Emul.StRel Rσ) fun o' o => o'.1 = o.1 ∧ Rπ o'.2.1 o.2.1 ∧ Rσ o'.2.2 o.2.2

namespace Emul

variable {skip : ι → Prop}

theorem runFuel {O' O : Ops S} {I' I : Iface S T} {σ' σ : Ty S}
    (h' : Comp O' I' [σ', C.Q] (.prod C.R σ')) (h : Comp O I [σ, C.Q] (.prod C.R σ))
    (Rσ : σ'.denote → σ.denote → Prop)
    (hCoin : ∀ n, Emul skip (· = ·) (I'.fwdU n) (I.fwdU n))
    (hStep : ∀ s' s q, Rσ s' s →
      Emul skip (StRel Rσ) (h'.eval (.cons s' (.cons q .nil))) (h.eval (.cons s (.cons q .nil))))
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel s' s, Rσ s' s →
      Emul skip (StRel Rσ) (ReductionDsl.runFuel h' dflt oa fuel s')
        (ReductionDsl.runFuel h dflt oa fuel s) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ hs; simp only [ReductionDsl.runFuel, construct_pure]; exact .pure ⟨rfl, hs⟩
  | query_bind q _ ih =>
    intro fuel s' s hs
    cases q with
    | inl n =>
      simp only [ReductionDsl.runFuel, construct_query_bind]
      exact (hCoin n).bind fun _ _ hu => hu ▸ ih _ fuel s' s hs
    | inr t =>
      cases fuel with
      | zero => simp only [ReductionDsl.runFuel, construct_query_bind]; exact .pure ⟨rfl, hs⟩
      | succ f =>
        simp only [ReductionDsl.runFuel, construct_query_bind]
        exact (hStep s' s (C.qenc t) hs).bind fun _ _ ⟨h1, h2⟩ => h1 ▸ ih _ f _ _ h2

theorem run1 {O' O : Ops S} {I' I : Iface S T} {ch rIn2 : Ty S}
    (R' : TwoStageCostedReduction O' I' G C rIn aIn aOut ch rIn2 out)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (Rπ : R'.π.denote → R.π.denote → Prop) (Rσ : R'.σ.denote → R.σ.denote → Prop)
    (hCoin : ∀ n, Emul skip (· = ·) (I'.fwdU n) (I.fwdU n))
    (hPre : ∀ s' s q, Rσ s' s →
      Emul skip (PreRel Rπ Rσ) (R'.handlePre.eval (.cons s' (.cons q .nil)))
        (R.handlePre.eval (.cons s (.cons q .nil))))
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel s' s, Rσ s' s →
      Emul skip (MidRel Rπ Rσ) (R'.run1 dflt oa fuel s') (R.run1 dflt oa fuel s) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _ hs; simp only [TwoStageCostedReduction.run1, construct_pure]; exact .pure (.done a hs)
  | query_bind q mx ih =>
    intro fuel s' s hs
    cases q with
    | inl n =>
      simp only [TwoStageCostedReduction.run1, construct_query_bind]
      exact (hCoin n).bind fun _ _ hu => hu ▸ ih _ fuel s' s hs
    | inr t =>
      cases fuel with
      | zero => simp only [TwoStageCostedReduction.run1, construct_query_bind]; exact .pure (.done dflt hs)
      | succ f =>
        simp only [TwoStageCostedReduction.run1, construct_query_bind]
        refine (hPre s' s (C.qenc t) hs).bind fun _ _ hr => ?_
        cases hr with
        | inl h => obtain ⟨h1, h2⟩ := h; dsimp only at h1 ⊢; rw [h1]; exact ih _ f _ _ h2
        | inr h => obtain ⟨h1, h2, h3⟩ := h; dsimp only at h1 ⊢; rw [h1]; exact .pure (.paused t _ mx h2 h3)

theorem twoStageEval1 {O' O : Ops S} {I' I : Iface S T} {ch rIn2 : Ty S}
    (R' : TwoStageCostedReduction O' I' G C rIn aIn aOut ch rIn2 out)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (Rπ : R'.π.denote → R.π.denote → Prop) (Rσ : R'.σ.denote → R.σ.denote → Prop)
    (hCoin : ∀ n, Emul skip (· = ·) (I'.fwdU n) (I.fwdU n)) (x : rIn.denote)
    (hInit : Emul skip (StRel Rσ) (R'.init.eval (.cons x .nil)) (R.init.eval (.cons x .nil)))
    (hPre : ∀ s' s q, Rσ s' s →
      Emul skip (PreRel Rπ Rσ) (R'.handlePre.eval (.cons s' (.cons q .nil)))
        (R.handlePre.eval (.cons s (.cons q .nil))))
    (hChDone : ∀ s' s b, Rσ s' s →
      Emul skip (· = ·) (R'.chDone.eval (.cons s' (.cons b .nil)))
        (R.chDone.eval (.cons s (.cons b .nil))))
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (dflt : aOut.denote) :
    Emul skip (fun cm' cm => cm'.1 = cm.1 ∧ MidRel Rπ Rσ cm'.2 cm.2)
      (R'.eval1 A x fuel dflt) (R.eval1 A x fuel dflt) := by
  unfold TwoStageCostedReduction.eval1
  refine hInit.bind fun ⟨a', s'⟩ ⟨a, s⟩ ⟨h1, h2⟩ => ?_
  dsimp only at h1 h2 ⊢; subst h1
  refine (run1 R' R Rπ Rσ hCoin hPre dflt (A a') fuel s' s h2).bind fun _ _ hm => ?_
  cases hm with
  | done b hs => exact (hChDone _ _ b hs).bind fun _ _ hc => .pure ⟨hc, .done b hs⟩
  | paused t c k hp hs => exact .pure ⟨rfl, .paused t c k hp hs⟩

theorem twoStageEval2 {O' O : Ops S} {I' I : Iface S T} {ch rIn2 : Ty S}
    (R' : TwoStageCostedReduction O' I' G C rIn aIn aOut ch rIn2 out)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (Rπ : R'.π.denote → R.π.denote → Prop) (Rσ : R'.σ.denote → R.σ.denote → Prop)
    (hCoin : ∀ n, Emul skip (· = ·) (I'.fwdU n) (I.fwdU n))
    (hResume : ∀ s' s p' p y, Rσ s' s → Rπ p' p →
      Emul skip (StRel Rσ) (R'.resume.eval (.cons s' (.cons p' (.cons y .nil))))
        (R.resume.eval (.cons s (.cons p (.cons y .nil)))))
    (hPost : ∀ s' s q, Rσ s' s →
      Emul skip (StRel Rσ) (R'.handlePost.eval (.cons s' (.cons q .nil)))
        (R.handlePost.eval (.cons s (.cons q .nil))))
    (hFinish : ∀ s' s b y, Rσ s' s →
      Emul skip (· = ·) (R'.finish.eval (.cons s' (.cons b (.cons y .nil))))
        (R.finish.eval (.cons s (.cons b (.cons y .nil)))))
    {m' : Mid G aOut.denote R'.π.denote R'.σ.denote ch.denote}
    {m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote} (hm : MidRel Rπ Rσ m' m)
    (y : rIn2.denote) (fuel : ℕ) (dflt : aOut.denote) :
    Emul skip (· = ·) (R'.eval2 m' y fuel dflt) (R.eval2 m y fuel dflt) := by
  unfold TwoStageCostedReduction.eval2
  cases hm with
  | done b hs => simpa only [pure_bind] using hFinish _ _ b y hs
  | paused t _ k hp hs =>
    refine (hResume _ _ _ _ y hs hp).bind fun ⟨v', _⟩ ⟨v, _⟩ ⟨h1, h2⟩ => ?_
    dsimp only at h1 h2 ⊢; subst h1
    refine (runFuel R'.handlePost R.handlePost Rσ hCoin hPost dflt (k (C.rdec t v')) fuel _ _ h2).bind
      fun ⟨b', _⟩ ⟨b, _⟩ ⟨h3, h4⟩ => ?_
    dsimp only at h3 h4 ⊢; subst h3; exact hFinish _ _ b' y h4

end Emul

theorem PreRel.refl_eq {β χ π σ : Type} :
    ∀ a : (β × σ) ⊕ (χ × π × σ), PreRel (π' := π) (σ' := σ) (· = ·) (· = ·) a a
  | .inl _ => .inl ⟨rfl, rfl⟩
  | .inr _ => .inr ⟨rfl, rfl, rfl⟩

theorem MidRel.refl_eq {α π σ χ : Type} :
    ∀ m : Mid G α π σ χ, MidRel (· = ·) (· = ·) m m
  | .done a _ => .done a rfl
  | .paused t c _ _ k => .paused t c k rfl rfl

theorem MidRel.eq_of_eq {α π σ χ : Type} {m' m : Mid G α π σ χ}
    (h : MidRel (· = ·) (· = ·) m' m) : m' = m := by
  cases h with | done _ hs => subst hs; rfl | paused _ _ _ hp hs => subst hp; subst hs; rfl

theorem Emul.toPreRel_eq {skip : ι → Prop} {β χ π σ : Type}
    {x' x : OracleComp T ((β × σ) ⊕ (χ × π × σ))} (h : Emul skip (· = ·) x' x) :
    Emul skip (PreRel (· = ·) (· = ·)) x' x :=
  h.mono fun _ _ hp => hp ▸ PreRel.refl_eq _

variable {O : Ops S} {I : Iface S T}

namespace Emul

variable {skip : ι → Prop}

theorem iterM {α : Type} {f' f : α → OracleComp T α} (hf : ∀ a, Emul skip (· = ·) (f' a) (f a)) :
    ∀ (n : ℕ) (a : α), Emul skip (· = ·) (ReductionDsl.iterM f' n a) (ReductionDsl.iterM f n a)
  | 0, _ => .pure rfl
  | n + 1, a => (hf a).bind fun b' _ hb => hb ▸ iterM hf n b'

theorem mapML {β γ : Type} {f' f : β → OracleComp T γ} (hf : ∀ x, Emul skip (· = ·) (f' x) (f x)) :
    ∀ l : List β, Emul skip (· = ·) (ReductionDsl.mapML f' l) (ReductionDsl.mapML f l)
  | [] => .pure rfl
  | x :: xs => (hf x).bind fun _ _ hy => (mapML hf xs).bind fun _ _ hys => .pure (by rw [hy, hys])

theorem foldML {β γ : Type} {f' f : β → γ → OracleComp T γ}
    (hf : ∀ x acc, Emul skip (· = ·) (f' x acc) (f x acc)) :
    ∀ (b : γ) (l : List β), Emul skip (· = ·) (ReductionDsl.foldML f' b l) (ReductionDsl.foldML f b l)
  | _, [] => .pure rfl
  | b, x :: xs => (hf x b).bind fun b₁' _ hb => hb ▸ foldML hf b₁' xs

theorem consumeFirstML {β : Type} {p' p : β → OracleComp T Bool} (mark : β → β)
    (hp : ∀ x, Emul skip (· = ·) (p' x) (p x)) :
    ∀ l : List β, Emul skip (· = ·) (ReductionDsl.consumeFirstML p' mark l)
      (ReductionDsl.consumeFirstML p mark l)
  | [] => .pure rfl
  | x :: xs => by
    simp only [ReductionDsl.consumeFirstML]
    refine (hp x).bind fun b' _ hb => ?_; subst hb
    cases b'
    · simpa using (consumeFirstML mark hp xs).bind fun _ _ hr => Emul.pure (r := (· = ·)) (by rw [hr])
    · simpa using Emul.pure (skip := skip) (r := (· = ·)) rfl

end Emul

inductive CRel (skip : ι → Prop) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Comp O I Γ t → Prop
  | refl {Γ t} (c : Comp O I Γ t) : CRel skip c c
  | atom {Γ t} {c' c : Comp O I Γ t} :
      (∀ ρ, Emul skip (· = ·) (c'.eval ρ) (c.eval ρ)) → CRel skip c' c
  | bind {Γ t u} {c' c : Comp O I Γ t} {k' k : Comp O I (t :: Γ) u} :
      CRel skip c' c → CRel skip k' k → CRel skip (.bind c' k') (.bind c k)
  | ite {Γ t} (b : ReductionDsl.Expr O Γ .bool) {c' c d' d : Comp O I Γ t} :
      CRel skip c' c → CRel skip d' d → CRel skip (.ite b c' d') (.ite b c d)
  | caseOpt {Γ t u} (e : ReductionDsl.Expr O Γ (.opt t)) {n' n : Comp O I Γ u}
      {s' s : Comp O I (t :: Γ) u} :
      CRel skip n' n → CRel skip s' s → CRel skip (.caseOpt e n' s') (.caseOpt e n s)
  | caseSum {Γ t u v} (e : ReductionDsl.Expr O Γ (.sum t u)) {l' l : Comp O I (t :: Γ) v}
      {r' r : Comp O I (u :: Γ) v} :
      CRel skip l' l → CRel skip r' r → CRel skip (.caseSum e l' r') (.caseSum e l r)
  | iter {Γ t} (n : ℕ) (e : ReductionDsl.Expr O Γ t) {b' b : Comp O I (t :: Γ) t} :
      CRel skip b' b → CRel skip (.iter n e b') (.iter n e b)
  | findM {Γ t} (K : ℕ) (l : ReductionDsl.Expr O Γ (.list t)) {p' p : Comp O I (t :: Γ) .bool} :
      CRel skip p' p → CRel skip (.findM K l p') (.findM K l p)
  | anyM {Γ t} (K : ℕ) (l : ReductionDsl.Expr O Γ (.list t)) {p' p : Comp O I (t :: Γ) .bool} :
      CRel skip p' p → CRel skip (.anyM K l p') (.anyM K l p)
  | mapM {Γ t u} (K : ℕ) (l : ReductionDsl.Expr O Γ (.list t)) {f' f : Comp O I (t :: Γ) u} :
      CRel skip f' f → CRel skip (.mapM K l f') (.mapM K l f)
  | consumeFirstM {Γ t} (K : ℕ) (l : ReductionDsl.Expr O Γ (.list t))
      {p' p : Comp O I (t :: Γ) .bool} (mk : ReductionDsl.Expr O (t :: Γ) t) :
      CRel skip p' p → CRel skip (.consumeFirstM K l p' mk) (.consumeFirstM K l p mk)
  | foldM {Γ t u} (K : ℕ) (l : ReductionDsl.Expr O Γ (.list t)) (z : ReductionDsl.Expr O Γ u)
      {f' f : Comp O I (t :: u :: Γ) u} :
      CRel skip f' f → CRel skip (.foldM K l z f') (.foldM K l z f)

theorem CRel.eval {skip : ι → Prop} {Γ : List (Ty S)} {t : Ty S} {c' c : Comp O I Γ t}
    (h : CRel skip c' c) : ∀ ρ, Emul skip (· = ·) (c'.eval ρ) (c.eval ρ) := by
  induction h with
  | refl _ => exact fun _ => Emul.rfl' _
  | atom h => exact h
  | bind _ _ ihc ihk => exact fun ρ => (ihc ρ).bind fun _ _ hx => hx ▸ ihk (.cons _ ρ)
  | ite b _ _ ihc ihd => intro ρ; simp only [Comp.eval]; cases b.eval ρ <;> simpa using (by first | exact ihd ρ | exact ihc ρ)
  | caseOpt e _ _ ihn ihs => intro ρ; simp only [Comp.eval]; cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr => intro ρ; simp only [Comp.eval]; cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | iter n _ _ ih => exact fun ρ => Emul.iterM (fun a => ih (.cons a ρ)) n _
  | findM _ _ _ ih => exact fun ρ => Emul.findML_same (fun x => ih (.cons x ρ)) _
  | anyM _ _ _ ih => exact fun ρ => Emul.anyML_same (fun x => ih (.cons x ρ)) _
  | mapM _ _ _ ih => exact fun ρ => Emul.mapML (fun x => ih (.cons x ρ)) _
  | consumeFirstM _ _ _ _ ih => exact fun ρ => Emul.consumeFirstML _ (fun x => ih (.cons x ρ)) _
  | foldM _ _ _ _ ih => exact fun ρ => Emul.foldML (fun x acc => ih (.cons x (.cons acc ρ))) _ _

inductive CElim (φ : QueryImpl T (OracleComp T)) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Comp O I Γ t → Prop
  | refl {Γ t} (c : Comp O I Γ t) : CElim φ c c
  | atom {Γ t} {c' c : Comp O I Γ t} :
      (∀ ρ, simulateQ φ (c'.eval ρ) = simulateQ φ (c.eval ρ)) → CElim φ c' c
  | bind {Γ t u} {c' c : Comp O I Γ t} {k' k : Comp O I (t :: Γ) u} :
      CElim φ c' c → CElim φ k' k → CElim φ (.bind c' k') (.bind c k)
  | ite {Γ t} (b : ReductionDsl.Expr O Γ .bool) {c' c d' d : Comp O I Γ t} :
      CElim φ c' c → CElim φ d' d → CElim φ (.ite b c' d') (.ite b c d)
  | caseOpt {Γ t u} (e : ReductionDsl.Expr O Γ (.opt t)) {n' n : Comp O I Γ u}
      {s' s : Comp O I (t :: Γ) u} :
      CElim φ n' n → CElim φ s' s → CElim φ (.caseOpt e n' s') (.caseOpt e n s)
  | caseSum {Γ t u v} (e : ReductionDsl.Expr O Γ (.sum t u)) {l' l : Comp O I (t :: Γ) v}
      {r' r : Comp O I (u :: Γ) v} :
      CElim φ l' l → CElim φ r' r → CElim φ (.caseSum e l' r') (.caseSum e l r)

theorem CElim.eval {φ : QueryImpl T (OracleComp T)} {Γ : List (Ty S)} {t : Ty S}
    {c' c : Comp O I Γ t} (h : CElim φ c' c) :
    ∀ ρ, simulateQ φ (c'.eval ρ) = simulateQ φ (c.eval ρ) := by
  induction h with
  | refl _ => exact fun _ => rfl
  | atom h => exact h
  | bind _ _ ihc ihk =>
    intro ρ; simp only [Comp.eval, simulateQ_bind, ihc ρ]; congr 1; funext x; exact ihk (.cons x ρ)
  | ite b _ _ ihc ihd => intro ρ; simp only [Comp.eval]; cases b.eval ρ <;> simpa using (by first | exact ihd ρ | exact ihc ρ)
  | caseOpt e _ _ ihn ihs => intro ρ; simp only [Comp.eval]; cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr => intro ρ; simp only [Comp.eval]; cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)

end Costed

end Computational.Proofs.ReductionDsl.QueryEmul
