/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import

/-!
# `CoinSplit` Algebra and `NoAdjRng`

Provides `NoAdjRng`, head/append/existence inversions for `CoinSplit`, and `List.Forall₂` helpers.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.Coinsplit.S1

open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent)
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli

/-! ## `NoAdjRng` -/

/-- No two consecutive events in `σ` are `.rng` events. -/
@[expose] def NoAdjRng : List MachineEvent → Prop
  | [] => True
  | [_] => True
  | e₁ :: e₂ :: es => (eventKind e₁ ≠ .rng ∨ eventKind e₂ ≠ .rng) ∧ NoAdjRng (e₂ :: es)

/-- Appending `ys` whose head (if any) is non-`.rng` to `NoAdjRng xs` preserves `NoAdjRng`. -/
theorem noAdjRng_append_of_head_nonRng {xs ys : List MachineEvent}
    (hxs : NoAdjRng xs) (hys : NoAdjRng ys)
    (hhead : ∀ y, ys.head? = some y → eventKind y ≠ .rng) :
    NoAdjRng (xs ++ ys) := by
  induction xs with
  | nil => simpa using hys
  | cons x₁ tl ih =>
    cases tl with
    | nil =>
      cases ys with
      | nil => exact trivial
      | cons y₀ ytl => exact ⟨Or.inr (hhead y₀ rfl), hys⟩
    | cons x₂ tl' => exact ⟨hxs.1, ih hxs.2⟩

theorem noAdjRng_append_pair_rng {σ : List MachineEvent} {e : MachineEvent} {coins : HwBytes}
    (hσ : NoAdjRng σ) (he : eventKind e ≠ .rng) : NoAdjRng (σ ++ [e, .rng coins]) :=
  noAdjRng_append_of_head_nonRng hσ ⟨Or.inl he, trivial⟩
    (fun _ hy => Option.some.inj hy ▸ he)

theorem noAdjRng_append_triple_rng {σ : List MachineEvent} {e₁ e₂ : MachineEvent}
    {coins : HwBytes} (hσ : NoAdjRng σ) (he₁ : eventKind e₁ ≠ .rng) (he₂ : eventKind e₂ ≠ .rng) :
    NoAdjRng (σ ++ [e₁, .rng coins, e₂]) :=
  noAdjRng_append_of_head_nonRng hσ ⟨Or.inl he₁, Or.inr he₂, trivial⟩
    (fun _ hy => Option.some.inj hy ▸ he₁)

/-! ## `CoinSplit` Inversion and Closure -/

/-- Inversion of `CoinSplit` on a non-`.rng` head event. -/
theorem coinSplit_cons_nonRng_iff {e : MachineEvent} {σ τ : List MachineEvent}
    (he : eventKind e ≠ .rng) :
    CoinSplit (e :: σ) τ ↔ ∃ τ', τ = e :: τ' ∧ CoinSplit σ τ' := by
  constructor
  · intro h
    cases h with
    | keep _ hcs => exact ⟨_, rfl, hcs⟩
    | split => exact absurd rfl he
  · rintro ⟨τ', rfl, hcs⟩
    exact .keep (fun b hb => he (by subst hb; rfl)) hcs

/-- Inversion of `CoinSplit` on an `.rng coins` head event. -/
theorem coinSplit_cons_rng_iff {coins : HwBytes} {σ τ : List MachineEvent} :
    CoinSplit (.rng coins :: σ) τ ↔
      ∃ (pieces : List HwBytes) (τ' : List MachineEvent),
        (∀ p ∈ pieces, p ≠ []) ∧ pieces.flatten <+: coins ∧
        τ = pieces.map MachineEvent.rng ++ τ' ∧ CoinSplit σ τ' := by
  constructor
  · intro h
    cases h with
    | keep hne _ => exact absurd rfl (hne coins)
    | split hne hpref hcs => exact ⟨_, _, hne, hpref, rfl, hcs⟩
  · rintro ⟨pieces, τ', hne, hpref, rfl, hcs⟩
    exact .split hne hpref hcs

theorem coinSplit_append {σ₁ σ₂ τ₁ τ₂ : List MachineEvent}
    (h₁ : CoinSplit σ₁ τ₁) (h₂ : CoinSplit σ₂ τ₂) : CoinSplit (σ₁ ++ σ₂) (τ₁ ++ τ₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | keep hx _ ih => exact .keep hx ih
  | split hall hpref _ ih => rw [List.append_assoc]; exact .split hall hpref ih

theorem coinSplit_append_cons_nonRng {σ₁ σ₂ τ : List MachineEvent} {e : MachineEvent}
    (hne : eventKind e ≠ .rng) (hcs : CoinSplit (σ₁ ++ e :: σ₂) τ) :
    ∃ τ₁ τ₂, τ = τ₁ ++ e :: τ₂ ∧ CoinSplit σ₁ τ₁ ∧ CoinSplit σ₂ τ₂ := by
  induction σ₁ generalizing τ with
  | nil =>
    obtain ⟨τ₂, rfl, hcs₂⟩ := (coinSplit_cons_nonRng_iff hne).mp hcs
    exact ⟨[], τ₂, rfl, .nil, hcs₂⟩
  | cons x σ₁' ih =>
    cases hcs with
    | @keep _ _ _ hx hrest =>
      obtain ⟨τ₁, τ₂, rfl, h₁, h₂⟩ := ih hrest
      exact ⟨x :: τ₁, τ₂, rfl, .keep hx h₁, h₂⟩
    | @split _ pieces _ _ hall hpref hrest =>
      obtain ⟨τ₁, τ₂, rfl, h₁, h₂⟩ := ih hrest
      exact ⟨pieces.map .rng ++ τ₁, τ₂, by simp [List.append_assoc], .split hall hpref h₁, h₂⟩

private theorem coinSplit_eq_of_all_nonRng {ys τ : List MachineEvent}
    (hno : ∀ e ∈ ys, eventKind e ≠ .rng) (hcs : CoinSplit ys τ) : τ = ys := by
  induction ys generalizing τ with
  | nil => cases hcs; rfl
  | cons y ys' ih =>
    obtain ⟨τ', rfl, hcs'⟩ := (coinSplit_cons_nonRng_iff (hno y (List.mem_cons_self ..))).mp hcs
    rw [ih (fun e he => hno e (List.mem_cons_of_mem _ he)) hcs']

theorem coinSplit_append_of_all_nonRng {xs ys τ : List MachineEvent}
    (hno : ∀ e ∈ ys, eventKind e ≠ .rng) (hcs : CoinSplit (xs ++ ys) τ) :
    ∃ τ_pre, τ = τ_pre ++ ys ∧ CoinSplit xs τ_pre := by
  induction xs generalizing τ with
  | nil => exact ⟨[], by simpa using coinSplit_eq_of_all_nonRng hno hcs, .nil⟩
  | cons x xs' ih =>
    cases hcs with
    | keep hx hrest =>
      obtain ⟨τ_pre, rfl, hcs_pre⟩ := ih hrest
      exact ⟨x :: τ_pre, rfl, .keep hx hcs_pre⟩
    | split hne hpref hrest =>
      obtain ⟨τ_pre, rfl, hcs_pre⟩ := ih hrest
      exact ⟨_ ++ τ_pre, (List.append_assoc _ _ _).symm, .split hne hpref hcs_pre⟩

theorem coinSplit_pair_rng_inv {e : MachineEvent} {coins : HwBytes} {blk : List MachineEvent}
    (he : eventKind e ≠ .rng) (hcs : CoinSplit [e, .rng coins] blk) :
    ∃ pieces : List HwBytes, (∀ p ∈ pieces, p ≠ []) ∧ pieces.flatten <+: coins ∧
      blk = e :: pieces.map MachineEvent.rng := by
  obtain ⟨τ₁, rfl, hcs₁⟩ := (coinSplit_cons_nonRng_iff he).mp hcs
  obtain ⟨pieces, τ₂, hne, hpref, rfl, hnil⟩ := coinSplit_cons_rng_iff.mp hcs₁
  cases hnil
  exact ⟨pieces, hne, hpref, by simp⟩

theorem coinSplit_triple_rng_inv {e₁ e₂ : MachineEvent} {coins : HwBytes}
    {blk : List MachineEvent} (he₁ : eventKind e₁ ≠ .rng) (he₂ : eventKind e₂ ≠ .rng)
    (hcs : CoinSplit [e₁, .rng coins, e₂] blk) :
    ∃ pieces : List HwBytes, (∀ p ∈ pieces, p ≠ []) ∧ pieces.flatten <+: coins ∧
      blk = e₁ :: (pieces.map MachineEvent.rng ++ [e₂]) := by
  obtain ⟨τ₁, rfl, hcs₁⟩ := (coinSplit_cons_nonRng_iff he₁).mp hcs
  obtain ⟨pieces, τ₂, hne, hpref, rfl, hcs₂⟩ := coinSplit_cons_rng_iff.mp hcs₁
  obtain ⟨τ₃, rfl, hnil⟩ := (coinSplit_cons_nonRng_iff he₂).mp hcs₂
  cases hnil
  exact ⟨pieces, hne, hpref, rfl⟩

theorem coinSplit_tail_of_draw (draw : Bool) {coins out : HwBytes} (hne : coins ≠ []) :
    CoinSplit [.rng coins, .accept out]
      ((if draw then [MachineEvent.rng coins] else []) ++ [.accept out]) := by
  have hacc : CoinSplit [.accept out] [.accept out] :=
    .keep (fun _ h => by cases h) .nil
  cases draw
  · exact .split (pieces := []) (by simp) List.nil_prefix hacc
  · exact .split (pieces := [coins]) (by simpa using hne) (by simp) hacc

theorem coinSplit_blk_of_draw (draw : Bool) {w coins out : HwBytes} (hne : coins ≠ []) :
    CoinSplit [.recv w, .rng coins, .accept out]
      (.recv w :: ((if draw then [MachineEvent.rng coins] else []) ++ [.accept out])) :=
  .keep (fun _ h => by cases h) (coinSplit_tail_of_draw draw hne)

theorem coinSplit_drop_rng {e : MachineEvent} {coins : HwBytes} (he : eventKind e ≠ .rng) :
    CoinSplit [e, .rng coins] [e] :=
  (coinSplit_cons_nonRng_iff he).mpr
    ⟨[], rfl, by simpa using CoinSplit.split (pieces := []) (by simp) List.nil_prefix .nil⟩

theorem coinSplit_exists : ∀ (σ : List MachineEvent), ∃ τ, CoinSplit σ τ
  | [] => ⟨[], .nil⟩
  | ev :: rest => by
    obtain ⟨τ, hτ⟩ := coinSplit_exists rest
    cases ev with
    | rng _ => exact ⟨τ, .split (pieces := []) (by simp) List.nil_prefix hτ⟩
    | _ => exact ⟨_, .keep (fun _ h => by cases h) hτ⟩

theorem callStarts_eq_of_coinSplit {σ τ : List MachineEvent}
    (h : CoinSplit σ τ) : callStarts σ = callStarts τ := by
  induction h with
  | nil => rfl
  | keep _ _ ih => unfold callStarts at ih ⊢; simp only [List.filter_cons, ih]
  | @split _ pieces _ _ _ _ _ ih =>
    have hp : ∀ ps : List HwBytes, ∀ xs,
        callStarts (ps.map MachineEvent.rng ++ xs) = callStarts xs := by
      intro ps xs
      induction ps with
      | nil => rfl
      | cons _ _ ihp => exact ihp
    exact ih.trans (hp pieces _).symm

/-! ## Generic `List.Forall₂` Helpers -/

theorem forall2_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) :
    ∀ {k : Nat} {x : α} {y : β}, xs[k]? = some x → ys[k]? = some y → R x y := by
  induction h with
  | nil => intro _ _ _ hx _; cases hx
  | cons hr _ ih =>
    intro k x y hx hy
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx hy; exact hr
    | succ k' => exact ih hx hy

theorem forall2_snoc_inv {α β : Type} {R : α → β → Prop} {xs : List α} {x : α}
    {ys : List β} {y : β} (h : List.Forall₂ R (xs ++ [x]) (ys ++ [y])) :
    List.Forall₂ R xs ys ∧ R x y := by
  have hnilL : ∀ {l : List β}, List.Forall₂ R [] l → l = [] := fun h => by cases h; rfl
  have hnilR : ∀ {l : List α}, List.Forall₂ R l [] → l = [] := fun h => by cases h; rfl
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => cases h with | cons hxy hnil => cases hnil; exact ⟨.nil, hxy⟩
    | cons _ _ => cases h with | cons _ htl => exact absurd (hnilL htl) (by simp)
  | cons _ _ ih =>
    cases ys with
    | nil => cases h with | cons _ htl => exact absurd (hnilR htl) (by simp)
    | cons _ _ =>
      cases h with
      | cons hab htl =>
        obtain ⟨h1, h2⟩ := ih htl
        exact ⟨.cons hab h1, h2⟩

theorem snoc_of_ne_nil {α : Type} :
    ∀ (l : List α), l ≠ [] → ∃ (init : List α) (last : α), l = init ++ [last] ∧ last ∈ l
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl, List.mem_singleton.mpr rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨init, last, h_eq, h_mem⟩ := snoc_of_ne_nil (b :: rest) (by simp)
    exact ⟨a :: init, last, by simp [h_eq], List.mem_cons_of_mem a h_mem⟩

end Symbolic.Swarm.Coinsplit.S1
