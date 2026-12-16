/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.Core
public import ProofLib.Logic.SepPropCore

/-!
# Derived Separation-Logic Combinators & Big Separating Conjunction (`ProofLib.Logic.SepProp`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib:Proof`, zero `Iris` imports).
- **Purpose**: Specializes the architecture-neutral combinators from `ProofLib.Logic.SepPropCore`
  to the sealed AArch64 `SepProp` carrier from `ProofLib.Logic.Core`, preserving `sepBig`,
  `SepNoStop` instances, and derived persistence/pure/wand/quantifier/`bupd` lemmas.
-/

public section

namespace AtomSep

/-- Local `IpmLogic` view of sealed AArch64 `SepProp` (kept non-instance so `ProofLib.IPM.Arm64`
    remains the sole global `IpmLogic SepProp` instance). -/
@[reducible] private def sepPropIpmLogic : AtomSep.IPM.IpmLogic SepProp where
  Entails := Entails
  emp := emp
  pure := pure
  sepConj := sepConj
  sepImp := sepImp
  sepAnd := sepAnd
  sepOr := sepOr
  pers := pers
  bupd := bupd
  sepExistsT := fun Φ => sepExists Φ
  sepForallT := fun Φ => sepForall Φ
  Persistent := SepPersistent
  ptsTo := ptsTo
  ptsToUninit := ptsToUninit
  entails_refl := Entails.refl
  entails_trans := Entails.trans
  entails_antisymm := Entails.antisymm
  sepConj_assoc := sepConj_assoc
  sepConj_comm := sepConj_comm
  emp_sepConj := emp_sepConj
  sepConj_mono := sepConj_mono
  sepConj_elim_left := sepConj_elim_left
  pure_true := pure_true
  pure_intro := pure_intro
  pure_elim := pure_elim
  pure_sepConj_elim_left := pure_sepConj_elim_left
  pure_sepConj_intro_left := pure_sepConj_intro_left
  assert_pure_left := assert_pure_left
  sepImp_intro := sepImp_intro
  sepImp_elim := sepImp_elim
  sepAnd_intro := sepAnd_intro
  sepAnd_elim_left := sepAnd_elim_left
  sepAnd_elim_right := sepAnd_elim_right
  sepOr_intro_left := sepOr_intro_left
  sepOr_intro_right := sepOr_intro_right
  sepOr_elim := sepOr_elim
  sepOr_sepConj_left := sepOr_sepConj_left
  sepOr_sepConj_right := sepOr_sepConj_right
  sepExistsT_intro := fun Φ x => sepExists_intro Φ x
  sepExistsT_elim := fun h => sepExists_elim h
  sepExistsT_sepConj_left := fun Φ Q => sepExists_sepConj_left Φ Q
  sepForallT_intro := fun h => sepForall_intro h
  sepForallT_elim := fun Φ x => sepForall_elim Φ x
  pers_elim := pers_elim
  pers_mono := pers_mono
  pers_idem := pers_idem
  pers_emp := pers_emp
  pers_pure := pers_pure
  pers_sepConj := pers_sepConj
  pers_dup_box := pers_dup_box
  pers_eq_self := fun P h => @pers_eq_self P h
  persistent_of_pers_eq := fun _ h => ⟨Entails.of_eq h.symm⟩
  bupd_intro := bupd_intro
  bupd_mono := bupd_mono
  bupd_idemp := fun P => Entails.of_eq (bupd_trans P)
  bupd_frame_r := bupd_frame_r
  bupd_sepConj := bupd_sepConj
  ptsTo_nil := ptsTo_nil
  ptsTo_append := ptsTo_append
  ptsTo_length_le := ptsTo_length_le
  ptsToUninit_zero := ptsToUninit_zero
  ptsToUninit_add := ptsToUninit_add
  ptsToUninit_length_le := ptsToUninit_length_le
  vaLimit := Arm64.USER_VA_LIMIT
  vaLimit_lt := by decide
  ptsTo_va_bound := ptsTo_va_bound
  ptsToUninit_va_bound := ptsToUninit_va_bound
  ptsTo_uninit_of_full := ptsTo_uninit_of_full
  ptsTo_persist := ptsTo_persist
  ptsTo_discarded_pers := fun addr bs => by infer_instance

/-! ## Persistence Extraction & Duplication Combinators -/

/-- Duplicate a leading persistent conjunct inside a separating conjunction. -/
theorem pers_dup_left (C P : SepProp) [hC : SepPersistent C] :
    (C ∗ P) = (C ∗ C ∗ P) :=
  @pers_dup_leftG SepProp sepPropIpmLogic C P hC

/-- Copy any persistent consequence `C` of `P` alongside `P` without consuming `P`. -/
theorem extract_pers {P C : SepProp} [SepPersistent C] (h : P ⊢ C) :
    P ⊢ (C ∗ P) :=
  @extract_persG SepProp sepPropIpmLogic P C (Entails.of_eq (pers_and_eq_sepConj C P)) h

/-- Propositional equality form of `extract_pers`. -/
theorem extract_pers_eq {P C : SepProp} [SepPersistent C] (h : P ⊢ C) :
    P = (C ∗ P) :=
  @extract_pers_eqG SepProp sepPropIpmLogic P C (Entails.of_eq (pers_and_eq_sepConj C P)) h

/-! ## Pure, Wand, Existential, & `bupd` Frame Helpers -/

/-- Commute a pure fact (`⌜φ⌝`) from the right of a separating conjunction (`∗`) to the left. -/
theorem sepConj_pure_swap (P : SepProp) (φ : Prop) :
    (P ∗ ⌜φ⌝) = (⌜φ⌝ ∗ P) :=
  @sepConj_pure_swapG SepProp sepPropIpmLogic P φ

/-- Introduce a pure fact (`⌜φ⌝`) on the right of a separating conjunction (`∗`) in the conclusion. -/
theorem pure_sepConj_intro_right {P Q : SepProp} {φ : Prop} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ (Q ∗ ⌜φ⌝) :=
  @pure_sepConj_intro_rightG SepProp sepPropIpmLogic P Q φ hφ h

/-- Eliminate a pure fact (`⌜φ⌝`) from the right of a separating conjunction (`∗`) in the premise. -/
theorem pure_sepConj_elim_right {P Q : SepProp} {φ : Prop} (h : φ → (P ⊢ Q)) :
    (P ∗ ⌜φ⌝) ⊢ Q :=
  @pure_sepConj_elim_rightG SepProp sepPropIpmLogic P Q φ h

/-- Equivalence between entailing from a right-hand pure conjunct (`P ∗ ⌜φ⌝ ⊢ Q`) and assuming `φ`. -/
theorem pure_sepConj_right_iff {P Q : SepProp} {φ : Prop} :
    ((P ∗ ⌜φ⌝) ⊢ Q) ↔ (φ → (P ⊢ Q)) :=
  @pure_sepConj_right_iffG SepProp sepPropIpmLogic P Q φ

/-- Monotonicity of separation-logic existential quantification (`∃ₛ` / `sepExists`). -/
theorem sepExists_mono {α : Sort _} {Φ Ψ : α → SepProp} (h : ∀ x, Φ x ⊢ Ψ x) :
    (∃ₛ x, Φ x) ⊢ (∃ₛ x, Ψ x) :=
  @sepExists_monoG SepProp sepPropIpmLogic α sepExists sepExists_intro sepExists_elim Φ Ψ h

/-- Congruence / extensionality for separation-logic existential quantification (`∃ₛ` / `sepExists`). -/
theorem sepExists_congr {α : Sort _} {Φ Ψ : α → SepProp} (h : ∀ x, Φ x = Ψ x) :
    (∃ₛ x, Φ x) = (∃ₛ x, Ψ x) :=
  @sepExists_congrG SepProp sepPropIpmLogic α sepExists sepExists_intro sepExists_elim Φ Ψ h

/-- Monotonicity of separation-logic universal quantification (`∀ₛ` / `sepForall`). -/
theorem sepForall_mono {α : Sort _} {Φ Ψ : α → SepProp} (h : ∀ x, Φ x ⊢ Ψ x) :
    (∀ₛ x, Φ x) ⊢ (∀ₛ x, Ψ x) :=
  @sepForall_monoG SepProp sepPropIpmLogic α sepForall sepForall_intro sepForall_elim Φ Ψ h

/-- Reflexivity of magic wand (`-∗` / `sepImp`): `emp ⊢ (P -∗ P)`. -/
theorem sepImp_refl (P : SepProp) : emp ⊢ (P -∗ P) :=
  @sepImp_reflG SepProp sepPropIpmLogic P

/-- Transitivity / vertical composition of magic wands (`-∗` / `sepImp`). -/
theorem sepImp_trans (P Q R : SepProp) :
    ((P -∗ Q) ∗ (Q -∗ R)) ⊢ (P -∗ R) :=
  @sepImp_transG SepProp sepPropIpmLogic P Q R

/-- Monadic bind for basic update / view shift (`|==>` / `bupd`). -/
theorem bupd_bind {P Q : SepProp} (h : P ⊢ |==> Q) :
    (|==> P) ⊢ (|==> Q) :=
  @bupd_bindG SepProp sepPropIpmLogic P Q h

/-- Frame left and right context assertions around a middle basic update / view shift (`|==>` / `bupd`). -/
theorem bupd_frame_mid {L P Q R : SepProp} (h : P ⊢ |==> Q) :
    (L ∗ P ∗ R) ⊢ |==> (L ∗ Q ∗ R) :=
  @bupd_frame_midG SepProp sepPropIpmLogic L P Q R h

/-- Combine two basic updates / view shifts (`|==>` / `bupd`) across a separating conjunction (`∗`). -/
theorem bupd_sep_pair {P1 Q1 P2 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  @bupd_sep_pairG SepProp sepPropIpmLogic P1 Q1 P2 Q2 h1 h2

/-- Combine two basic updates / view shifts (`|==>` / `bupd`) across a separating conjunction (`∗`) (alias of `bupd_sep_pair`). -/
theorem bupd_pair {P1 Q1 P2 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  bupd_sep_pair h1 h2

/-! ## Big Separating Conjunction (`sepBig`) -/

/-- Right-associated separating conjunction over a list of `SepProp`s. -/
@[expose] def sepBig : List SepProp → SepProp
  | [] => emp
  | P :: ps => P ∗ sepBig ps

private theorem sepBig_eq_sepBigG (ps : List SepProp) :
    sepBig ps = @sepBigG SepProp sepPropIpmLogic ps := by
  induction ps with
  | nil => rfl
  | cons P ps ih => exact congrArg (sepConj P) ih

/-- Big separating conjunction (`sepBig`) over the empty list simplifies to `emp`. -/
@[simp]
theorem sepBig_nil : sepBig [] = emp := rfl

/-- Unfold big separating conjunction (`sepBig`) over a cons list (`P :: ps`). -/
@[simp]
theorem sepBig_cons (P : SepProp) (ps : List SepProp) :
    sepBig (P :: ps) = (P ∗ sepBig ps) := rfl

/-- Big separating conjunction (`sepBig`) over a singleton list simplifies to its element. -/
@[simp]
theorem sepBig_singleton (P : SepProp) :
    sepBig [P] = P := by
  rw [sepBig_eq_sepBigG]
  exact @sepBigG_singleton SepProp sepPropIpmLogic P

/-- Split or combine big separating conjunction (`sepBig`) across list append (`++`). -/
theorem sepBig_append (ps qs : List SepProp) :
    sepBig (ps ++ qs) = (sepBig ps ∗ sepBig qs) := by
  rw [sepBig_eq_sepBigG, sepBig_eq_sepBigG, sepBig_eq_sepBigG]
  exact @sepBigG_append SepProp sepPropIpmLogic ps qs

/-- Pointwise equality congruence for big separating conjunction (`sepBig`) over `List.map`. -/
theorem sepBig_map_congr {α : Type _} {xs : List α} {f g : α → SepProp}
    (h : ∀ x ∈ xs, f x = g x) :
    sepBig (xs.map f) = sepBig (xs.map g) := by
  rw [sepBig_eq_sepBigG, sepBig_eq_sepBigG]
  exact @sepBigG_map_congr SepProp sepPropIpmLogic α xs f g h

/-- Pointwise entailment monotonicity for big separating conjunction (`sepBig`) over `List.map`. -/
theorem sepBig_map_mono {α : Type _} {xs : List α} {f g : α → SepProp}
    (h : ∀ x ∈ xs, f x ⊢ g x) :
    sepBig (xs.map f) ⊢ sepBig (xs.map g) := by
  rw [sepBig_eq_sepBigG, sepBig_eq_sepBigG]
  exact @sepBigG_map_mono SepProp sepPropIpmLogic α xs f g h

/-- Big separating conjunction (`sepBig`) of persistent assertions is persistent (`SepPersistent`). -/
theorem sepPersistent_sepBig {ps : List SepProp}
    (h : ∀ P ∈ ps, SepPersistent P) :
    SepPersistent (sepBig ps) := by
  rw [sepBig_eq_sepBigG]
  exact @persistent_sepBigG SepProp sepPropIpmLogic ps h

/-- `sepBig` of `SepNoStop` assertions satisfies `SepNoStop`. -/
theorem sepNoStop_sepBig {ps : List SepProp}
    (h : ∀ P ∈ ps, SepNoStop P) :
    SepNoStop (sepBig ps) := by
  induction ps with
  | nil => exact sepNoStop_emp
  | cons P ps ih =>
    have hp : SepNoStop P := h P List.mem_cons_self
    have hps : SepNoStop (sepBig ps) := ih fun Q hQ => h Q (List.mem_cons_of_mem P hQ)
    exact sepNoStop_sepConj P (sepBig ps)

/-- `SepNoStop` instance for `sepBig (xs.map f)`. -/
instance instSepNoStopSepBigMap {α : Type _} (xs : List α) (f : α → SepProp)
    [hf : ∀ x, SepNoStop (f x)] : SepNoStop (sepBig (xs.map f)) :=
  sepNoStop_sepBig fun _ hmem => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hmem
    exact hf x

/-- Pull basic updates / view shifts (`|==>` / `bupd`) out of a big separating conjunction (`sepBig`). -/
theorem bupd_sepBig (ps : List SepProp) :
    sepBig (ps.map bupd) ⊢ |==> sepBig ps := by
  rw [sepBig_eq_sepBigG, sepBig_eq_sepBigG]
  exact @bupd_sepBigG SepProp sepPropIpmLogic ps

end AtomSep
