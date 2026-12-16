/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.IPM.Core

/-!
# Architecture-Neutral Derived Separation-Logic Combinators (`ProofLib.Logic.SepPropCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific imports).
- **Purpose**: Provides list-indexed big separating conjunction (`sepBigG`) and derived
  persistence, pure-extraction, wand, quantifier, and basic-update combinators parameterized over
  any `[AtomSep.IPM.IpmLogic Prop_]` separation-logic carrier.
-/

public section

set_option autoImplicit false

namespace AtomSep

open AtomSep.IPM

section GenericSepProp

variable {Prop_ : Type} [L : IpmLogic Prop_]

/-! ## Persistence Extraction & Duplication Combinators -/

/-- Duplicate a leading persistent conjunct inside a separating conjunction. -/
theorem pers_dup_leftG (C P : Prop_) (hC : L.Persistent C) :
    L.sepConj C P = L.sepConj C (L.sepConj C P) := by
  have hdup := L.pers_dup_box C
  rw [L.pers_eq_self C hC] at hdup
  rw [← L.sepConj_assoc, ← hdup]

/-- Copy any persistent consequence `C` of `P` alongside `P` given `C ∧ₛ P ⊢ C ∗ P`. -/
theorem extract_persG {P C : Prop_}
    (hAnd : L.Entails (L.sepAnd C P) (L.sepConj C P))
    (h : L.Entails P C) :
    L.Entails P (L.sepConj C P) :=
  L.entails_trans (L.sepAnd_intro h (L.entails_refl P)) hAnd

/-- Propositional equality form of `extract_persG`. -/
theorem extract_pers_eqG {P C : Prop_}
    (hAnd : L.Entails (L.sepAnd C P) (L.sepConj C P))
    (h : L.Entails P C) :
    P = L.sepConj C P :=
  L.entails_antisymm (extract_persG hAnd h) (IpmLogic.sepConj_elim_right C P)

/-! ## Pure, Wand, Quantifier, & `bupd` Frame Helpers -/

/-- Commute a pure fact from the right of a separating conjunction to the left. -/
theorem sepConj_pure_swapG (P : Prop_) (φ : Prop) :
    L.sepConj P (L.pure φ) = L.sepConj (L.pure φ) P :=
  L.sepConj_comm P (L.pure φ)

/-- Introduce a pure fact on the right of a separating conjunction in the conclusion. -/
theorem pure_sepConj_intro_rightG {P Q : Prop_} {φ : Prop} (hφ : φ) (h : L.Entails P Q) :
    L.Entails P (L.sepConj Q (L.pure φ)) := by
  rw [L.sepConj_comm]
  exact L.pure_sepConj_intro_left hφ h

/-- Eliminate a pure fact from the right of a separating conjunction in the premise. -/
theorem pure_sepConj_elim_rightG {P Q : Prop_} {φ : Prop} (h : φ → L.Entails P Q) :
    L.Entails (L.sepConj P (L.pure φ)) Q := by
  rw [L.sepConj_comm]
  exact L.pure_sepConj_elim_left h

/-- Equivalence between entailing from a left-hand pure conjunct and assuming `φ`. -/
theorem pure_sepConj_left_iffG {P Q : Prop_} {φ : Prop} :
    L.Entails (L.sepConj (L.pure φ) P) Q ↔ (φ → L.Entails P Q) :=
  ⟨fun h hφ => L.entails_trans (L.pure_sepConj_intro_left hφ (L.entails_refl P)) h,
   L.pure_sepConj_elim_left⟩

/-- Equivalence between entailing from a right-hand pure conjunct and assuming `φ`. -/
theorem pure_sepConj_right_iffG {P Q : Prop_} {φ : Prop} :
    L.Entails (L.sepConj P (L.pure φ)) Q ↔ (φ → L.Entails P Q) := by
  rw [L.sepConj_comm]
  exact pure_sepConj_left_iffG

/-- Universe-polymorphic monotonicity for an existential quantifier combinator over `IpmLogic`. -/
theorem sepExists_monoG {α : Sort _} (ex : (α → Prop_) → Prop_)
    (hex_intro : ∀ (Ψ : α → Prop_) (x : α), L.Entails (Ψ x) (ex Ψ))
    (hex_elim : ∀ {Φ : α → Prop_} {Q : Prop_}, (∀ x, L.Entails (Φ x) Q) → L.Entails (ex Φ) Q)
    {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (ex Φ) (ex Ψ) :=
  hex_elim fun x => L.entails_trans (h x) (hex_intro Ψ x)

/-- Universe-polymorphic extensionality for an existential quantifier combinator over `IpmLogic`. -/
theorem sepExists_congrG {α : Sort _} (ex : (α → Prop_) → Prop_)
    (hex_intro : ∀ (Ψ : α → Prop_) (x : α), L.Entails (Ψ x) (ex Ψ))
    (hex_elim : ∀ {Φ : α → Prop_} {Q : Prop_}, (∀ x, L.Entails (Φ x) Q) → L.Entails (ex Φ) Q)
    {Φ Ψ : α → Prop_} (h : ∀ x, Φ x = Ψ x) :
    ex Φ = ex Ψ :=
  L.entails_antisymm
    (sepExists_monoG ex hex_intro hex_elim fun x => IpmLogic.entails_of_eq (h x))
    (sepExists_monoG ex hex_intro hex_elim fun x => IpmLogic.entails_of_eq (h x).symm)

/-- Universe-polymorphic monotonicity for a universal quantifier combinator over `IpmLogic`. -/
theorem sepForall_monoG {α : Sort _} (fa : (α → Prop_) → Prop_)
    (hfa_intro : ∀ {P : Prop_} {Ψ : α → Prop_}, (∀ x, L.Entails P (Ψ x)) → L.Entails P (fa Ψ))
    (hfa_elim : ∀ (Φ : α → Prop_) (x : α), L.Entails (fa Φ) (Φ x))
    {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (fa Φ) (fa Ψ) :=
  hfa_intro fun x => L.entails_trans (hfa_elim Φ x) (h x)

/-- Monotonicity of `Type 0` existential quantification (`L.sepExistsT`). -/
theorem sepExistsT_monoG {α : Type} {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (L.sepExistsT Φ) (L.sepExistsT Ψ) :=
  sepExists_monoG L.sepExistsT L.sepExistsT_intro L.sepExistsT_elim h

/-- Congruence of `Type 0` existential quantification (`L.sepExistsT`). -/
theorem sepExistsT_congrG {α : Type} {Φ Ψ : α → Prop_} (h : ∀ x, Φ x = Ψ x) :
    L.sepExistsT Φ = L.sepExistsT Ψ :=
  sepExists_congrG L.sepExistsT L.sepExistsT_intro L.sepExistsT_elim h

/-- Monotonicity of `Type 0` universal quantification (`L.sepForallT`). -/
theorem sepForallT_monoG {α : Type} {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (L.sepForallT Φ) (L.sepForallT Ψ) :=
  sepForall_monoG L.sepForallT L.sepForallT_intro L.sepForallT_elim h

/-- Reflexivity of magic wand (`L.sepImp`): `emp ⊢ (P -∗ P)`. -/
theorem sepImp_reflG (P : Prop_) : L.Entails L.emp (L.sepImp P P) := by
  apply L.sepImp_intro
  rw [L.emp_sepConj]
  exact L.entails_refl P

/-- Transitivity / vertical composition of magic wands (`L.sepImp`). -/
theorem sepImp_transG (P Q R : Prop_) :
    L.Entails (L.sepConj (L.sepImp P Q) (L.sepImp Q R)) (L.sepImp P R) := by
  apply L.sepImp_intro
  rw [L.sepConj_assoc, L.sepConj_comm (L.sepImp Q R) P, ← L.sepConj_assoc]
  exact L.entails_trans
    (IpmLogic.sepConj_mono_left (L.sepImp Q R) (IpmLogic.sepImp_mp P Q))
    (IpmLogic.sepImp_mp_symm Q R)

/-- Monadic bind for basic update / view shift (`L.bupd`). -/
theorem bupd_bindG {P Q : Prop_} (h : L.Entails P (L.bupd Q)) :
    L.Entails (L.bupd P) (L.bupd Q) :=
  L.entails_trans (L.bupd_mono h) (L.bupd_idemp Q)

/-- Frame left and right context assertions around a middle basic update (`L.bupd`). -/
theorem bupd_frame_midG {F1 P Q F2 : Prop_} (h : L.Entails P (L.bupd Q)) :
    L.Entails (L.sepConj F1 (L.sepConj P F2)) (L.bupd (L.sepConj F1 (L.sepConj Q F2))) := by
  have h1 : L.Entails (L.sepConj P F2) (L.bupd (L.sepConj Q F2)) :=
    L.entails_trans (IpmLogic.sepConj_mono_left F2 h) (L.bupd_frame_r Q F2)
  exact L.entails_trans (IpmLogic.sepConj_mono_right F1 h1) (IpmLogic.bupd_frame_l F1 (L.sepConj Q F2))

/-- Combine two basic updates across a separating conjunction. -/
theorem bupd_sep_pairG {P1 Q1 P2 Q2 : Prop_}
    (h1 : L.Entails P1 (L.bupd Q1)) (h2 : L.Entails P2 (L.bupd Q2)) :
    L.Entails (L.sepConj P1 P2) (L.bupd (L.sepConj Q1 Q2)) :=
  L.entails_trans (L.sepConj_mono h1 h2) (L.bupd_sepConj Q1 Q2)

/-! ## Big Separating Conjunction (`sepBigG`) -/

/-- Right-associated separating conjunction over a list of assertions in any `IpmLogic`. -/
@[expose] def sepBigG : List Prop_ → Prop_
  | [] => L.emp
  | P :: ps => L.sepConj P (sepBigG ps)

/-- Big separating conjunction over the empty list simplifies to `L.emp`. -/
@[simp]
theorem sepBigG_nil : sepBigG (L := L) [] = L.emp := rfl

/-- Unfold `sepBigG` over a cons list. -/
@[simp]
theorem sepBigG_cons (P : Prop_) (ps : List Prop_) :
    sepBigG (L := L) (P :: ps) = L.sepConj P (sepBigG ps) := rfl

/-- Big separating conjunction over a singleton list simplifies to its element. -/
@[simp]
theorem sepBigG_singleton (P : Prop_) :
    sepBigG (L := L) [P] = P := by
  simp [sepBigG, IpmLogic.sepConj_emp]

/-- Split or combine `sepBigG` across list append (`++`). -/
theorem sepBigG_append (ps qs : List Prop_) :
    sepBigG (L := L) (ps ++ qs) = L.sepConj (sepBigG ps) (sepBigG qs) := by
  induction ps with
  | nil => simp [sepBigG, L.emp_sepConj]
  | cons P ps ih => simp [sepBigG, ih, L.sepConj_assoc]

/-- Pointwise equality congruence for `sepBigG` over `List.map`. -/
theorem sepBigG_map_congr {α : Type _} {xs : List α} {f g : α → Prop_}
    (h : ∀ x ∈ xs, f x = g x) :
    sepBigG (L := L) (xs.map f) = sepBigG (L := L) (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sepBigG_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Pointwise entailment monotonicity for `sepBigG` over `List.map`. -/
theorem sepBigG_map_mono {α : Type _} {xs : List α} {f g : α → Prop_}
    (h : ∀ x ∈ xs, L.Entails (f x) (g x)) :
    L.Entails (sepBigG (L := L) (xs.map f)) (sepBigG (L := L) (xs.map g)) := by
  induction xs with
  | nil => exact L.entails_refl _
  | cons x xs ih =>
    simp only [List.map_cons, sepBigG_cons]
    exact L.sepConj_mono (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- `sepBigG` of persistent assertions is persistent (`L.Persistent`). -/
theorem persistent_sepBigG {ps : List Prop_}
    (h : ∀ P ∈ ps, L.Persistent P) :
    L.Persistent (sepBigG (L := L) ps) := by
  induction ps with
  | nil =>
    exact L.persistent_of_pers_eq L.emp L.pers_emp
  | cons P ps ih =>
    have hp : L.Persistent P := h P List.mem_cons_self
    have hps : L.Persistent (sepBigG (L := L) ps) := ih fun Q hQ => h Q (List.mem_cons_of_mem P hQ)
    exact L.persistent_of_pers_eq (L.sepConj P (sepBigG ps)) (by
      rw [L.pers_sepConj, L.pers_eq_self P hp, L.pers_eq_self (sepBigG ps) hps])

/-- `IsPersistent` instance for `sepBigG (xs.map f)`. -/
instance instIsPersistentSepBigGMap {α : Type _} (xs : List α) (f : α → Prop_)
    [hf : ∀ x, IsPersistent (L := L) (f x)] :
    IsPersistent (L := L) (sepBigG (L := L) (xs.map f)) where
  persistent := persistent_sepBigG fun _ hmem => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hmem
    exact (hf x).persistent

/-- Pull basic updates (`L.bupd`) out of `sepBigG`. -/
theorem bupd_sepBigG (ps : List Prop_) :
    L.Entails (sepBigG (L := L) (ps.map L.bupd)) (L.bupd (sepBigG (L := L) ps)) := by
  induction ps with
  | nil =>
    simp only [List.map_nil, sepBigG_nil]
    exact L.bupd_intro L.emp
  | cons P ps ih =>
    simp only [List.map_cons, sepBigG_cons]
    exact L.entails_trans (IpmLogic.sepConj_mono_right (L.bupd P) ih) (L.bupd_sepConj P (sepBigG ps))

end GenericSepProp

end AtomSep
